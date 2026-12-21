//! Exercise the public manifest boundary. Only the external agent sees search requests.
//! Run from the repository root after lake build. Each stdout line is one complete record.
use anyhow::{Context, Result, bail, ensure};
use clap::Parser;
use problema::{Value, family, manifest_answer, read};
use serde_json::json;
use sha2::{Digest, Sha256};
use std::collections::HashSet;
use std::io::{BufRead, BufReader, Write};
use std::path::PathBuf;
use std::process::{Command, Stdio};

#[derive(Parser)]
struct Args {
    /// Total number of questions, divided evenly across the templates in order.
    #[arg(long, value_parser = clap::value_parser!(u64).range(1..))]
    count: u64,
    /// First integer parameter in each template.
    #[arg(long, default_value_t = 1, allow_negative_numbers = true)]
    start: i128,
    /// Installed Nietslov executable.
    #[arg(long, default_value = "nietslov")]
    nietslov: PathBuf,
    /// Override the sample with one-parameter families having one "all" question.
    #[arg(default_values = [
        "examples/polyroots.json", "examples/derivatives.json",
        "examples/matrices.json", "examples/coordinate.json",
        "examples/symmetry.json", "examples/summation.json",
        "examples/integrals.json", "examples/moments.json",
        "examples/regression.json", "examples/linsolve.json",
        "examples/generating.json", "examples/piecewise.json",
        "examples/triangles.json", "examples/recurrence.json",
        "examples/ratios.json", "examples/ode.json",
    ])]
    templates: Vec<PathBuf>,
}

fn evaluate(
    request: &mut impl FnMut(Value) -> Result<Value>,
    doc: &Value,
    source: &Value,
) -> Result<Value> {
    let inspection = request(json!({"operation":"compile_manifest", "manifest":doc}))?;
    let search = request(json!({"operation":"manifest", "manifest":doc}))?;
    let mut row =
        json!({"source":source, "manifest":doc, "inspection":inspection, "search":search});
    match search["status"].as_str() {
        Some("unknown") => return Ok(row),
        Some("found") => {}
        _ => bail!("unexpected discovery result: {search}"),
    }
    let replay = request(json!({
        "operation":"verify", "verifier":"native", "manifest":doc,
        "certificate":search["certificate"]
    }))?;
    ensure!(
        replay["valid"] == true
            && replay["binding"] == "against_input"
            && replay["answer"] == search["answer"],
        "verification failed or returned a different answer"
    );
    let answer = manifest_answer(&source["problem"], &replay["answer"])?;
    // Complete rational images are sets. The decoder returns distinct, reduced
    // pairs in numeric order. A valid source proof can enumerate them differently.
    let agrees = if doc["goal"].get("image").is_some() {
        let xs = answer.as_array().context("missing decoded image")?;
        let ys = source["answer"]
            .as_array()
            .context("missing source image")?;
        xs.len() == ys.len() && xs.iter().all(|x| ys.contains(x))
    } else {
        answer == source["answer"]
    };
    ensure!(
        agrees,
        "source disagreement: {answer} vs {}",
        source["answer"]
    );
    row["verification"] = replay;
    row["decoded"] = answer;
    Ok(row)
}

fn main() -> Result<()> {
    let args = Args::parse();
    let mut agent = Command::new(&args.nietslov)
        .args(["agent", "--jsonl"])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .spawn()?;
    let mut input = agent.stdin.take().unwrap();
    let mut output = BufReader::new(agent.stdout.take().unwrap());
    let mut request = |message: Value| -> Result<Value> {
        writeln!(input, "{message}")?;
        input.flush()?;
        let mut line = String::new();
        ensure!(output.read_line(&mut line)? > 0, "agent closed its stream");
        let mut response: Value = serde_json::from_str(&line)?;
        ensure!(response["ok"] == true, "agent failed: {response}");
        Ok(response["result"].take())
    };
    let mut distinct = HashSet::new();
    let mut verified = 0u64;
    let mut total = 0u64;
    let mut out = std::io::stdout().lock();
    let width = args.templates.len() as u64;
    for (i, path) in args.templates.iter().enumerate() {
        let count = args.count / width + u64::from((i as u64) < args.count % width);
        if count == 0 {
            break;
        }
        let template = read(path)?;
        for grid in family::series(&template, "all", args.start, count)? {
            // Freeze the declarations before generating independent Lean and Nanoda controls.
            let docs = family::manifests(&grid)?;
            let sources = family::certify(&grid, None, false)?;
            ensure!(docs.len() == sources.len(), "incomplete source batch");
            for (doc, source) in docs.iter().zip(sources) {
                // Ignore object key order for counting only. Keep the original on the wire.
                let mut key = doc.clone();
                key.sort_all_objects();
                distinct.insert(Sha256::digest(serde_json::to_vec(&key)?));
                let row = evaluate(&mut request, doc, &source)
                    .with_context(|| format!("{} at row {}", path.display(), total + 1))?;
                verified += u64::from(row.get("verification").is_some());
                total += 1;
                writeln!(out, "{row}")?;
            }
        }
    }
    drop(input);
    ensure!(agent.wait()?.success(), "agent failed");
    ensure!(total == args.count, "incomplete run");
    eprintln!(
        "{}",
        json!({"questions":total, "distinct_manifests":distinct.len(),
            "verified":verified, "unknown":total - verified})
    );
    Ok(())
}
