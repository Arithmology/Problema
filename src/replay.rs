//! The only proof release boundary. No user-provided Lean source or target
//! names are accepted by the public API.
use super::*;
use std::io::{Read, Seek, Write};
use std::process::Command;
use std::time::Duration;
use wait_timeout::ChildExt;

pub(crate) const HEADER: &str = "import Problema\nopen Problema\nset_option autoImplicit false\n";
pub(crate) fn root() -> &'static Path {
    Path::new(env!("CARGO_MANIFEST_DIR"))
}

// Files keep the subprocess pipes from deadlocking during large proof exports.
fn run(cmd: &mut Command, input: &[u8]) -> Result<Vec<u8>> {
    let mut stdin = tempfile::tempfile()?;
    stdin.write_all(input)?;
    stdin.rewind()?;
    let mut stdout = tempfile::tempfile()?;
    let mut stderr = tempfile::tempfile()?;
    let mut child = cmd
        .current_dir(root())
        .stdin(stdin)
        .stdout(stdout.try_clone()?)
        .stderr(stderr.try_clone()?)
        .spawn()
        .with_context(|| format!("starting {:?}", cmd.get_program()))?;
    let Some(status) = child.wait_timeout(Duration::from_secs(90))? else {
        let _ = child.kill();
        child.wait()?;
        bail!("{:?} timed out", cmd.get_program())
    };
    stdout.rewind()?;
    stderr.rewind()?;
    if !status.success() || stderr.metadata()?.len() != 0 {
        let mut detail = vec![];
        stderr.take(4000).read_to_end(&mut detail)?;
        if detail.is_empty() {
            stdout.take(4000).read_to_end(&mut detail)?;
        }
        bail!(
            "{:?} failed: {}",
            cmd.get_program(),
            String::from_utf8_lossy(&detail)
        )
    }
    let mut data = vec![];
    stdout.read_to_end(&mut data)?;
    Ok(data)
}
fn report_export(data: &[u8], lean: &V, theorems: &[String], axioms: &[String]) -> Result<()> {
    let mut lines = std::str::from_utf8(data)?.lines();
    let meta: V = serde_json::from_str(lines.next().context("missing export header")?)?;
    ensure!(
        &meta["meta"]["lean"] == lean,
        "Lean and proof exporter disagree on the toolchain"
    );
    let mut names = std::collections::HashMap::from([(0u64, String::new())]);
    let mut found = Set::new();
    let mut deps = Set::new();
    for line in lines {
        let field = if line.contains("\"str\":{") {
            "str"
        } else if line.contains("\"thm\":{") {
            "thm"
        } else if line.contains("\"axiom\":{") {
            "axiom"
        } else {
            continue;
        };
        let item: V = serde_json::from_str(line)?;
        let record = &item[field];
        let id = |k: &str| record[k].as_u64().context("invalid exported identifier");
        if field == "str" {
            if let Some(prefix) = names.get(&id("pre")?) {
                let s = string(&record["str"])?;
                let name = if prefix.is_empty() {
                    s.to_owned()
                } else {
                    format!("{prefix}.{s}")
                };
                names.insert(item["in"].as_u64().context("missing export index")?, name);
            }
        } else if field == "thm" {
            if let Some(name) = names.get(&id("name")?) {
                found.insert(name.clone());
            }
        } else {
            deps.insert(names.get(&id("name")?).context("unnamed axiom")?.clone());
        }
    }
    ensure!(
        theorems.iter().all(|n| found.contains(n)),
        "incomplete proof export"
    );
    ensure!(
        deps.into_iter().eq(axioms.iter().cloned()),
        "Lean and exported proof disagree on axioms"
    );
    Ok(())
}

fn release(
    module: &str,
    targets: &[String],
    extra: Option<&Path>,
    source: Option<&str>,
) -> Result<V> {
    let set: Set<_> = targets.iter().map(String::as_str).collect();
    ensure!(
        !set.is_empty() && set.len() == targets.len(),
        "empty or duplicate proof targets"
    );
    ensure!(
        set.iter()
            .copied()
            .chain([module])
            .all(|s| s.split('.').all(identifier)),
        "invalid proof name"
    );
    let prefix = run(Command::new("lean").arg("--print-prefix"), &[])?;
    let tools = Path::new(std::str::from_utf8(&prefix)?.trim()).join("bin");
    let base = root().join(".lake/build/lib/lean");
    let path = std::env::join_paths(extra.into_iter().chain([base.as_path()]))?;
    let tool = |name: &str| {
        let mut cmd = Command::new(tools.join(name));
        cmd.env("LEAN_PATH", &path);
        cmd
    };
    let names = targets
        .iter()
        .map(|n| format!("`{n}"))
        .collect::<Vec<_>>()
        .join(", ");
    let import = format!("import {module}");
    let input = source.unwrap_or(&import);
    let query = format!(
        r#"import Lean.Elab.Command
import Lean.Util.CollectAxioms
{input}
open Lean in
run_cmd do
  let mut entries := #[]
  for name in [{names}] do
    let used ← collectAxioms name
    entries := entries.push (name.toString, toJson (used.map Name.toString))
  let lean := Json.mkObj [("version", toJson versionString), ("githash", toJson githash)]
  IO.println (Json.mkObj [("lean", lean), ("axioms", Json.mkObj entries.toList)]).compress
"#
    );
    // Collect dependencies in the elaborating process. The exporter still
    // reads the resulting module independently and Nanoda checks every group.
    let output = if let Some(dir) = extra.filter(|_| source.is_some()) {
        let file = dir.join(format!("{module}.lean"));
        std::fs::write(&file, query)?;
        run(
            tool("lean")
                .args(["-DwarningAsError=true", "-R"])
                .arg(dir)
                .arg("-o")
                .arg(file.with_extension("olean"))
                .arg(&file),
            &[],
        )?
    } else {
        run(tool("lean").arg("--stdin"), query.as_bytes())?
    };
    let mut report: V = serde_json::from_slice(&output)?;
    ensure!(
        obj(&report["axioms"])?
            .keys()
            .map(String::as_str)
            .collect::<Set<_>>()
            == set,
        "incomplete axiom report"
    );
    let mut groups = Map::<Vec<String>, Vec<String>>::new();
    for name in targets {
        let mut deps: Vec<String> = serde_json::from_value(report["axioms"][name].clone())?;
        deps.sort();
        report["axioms"][name] = j!(deps);
        groups.entry(deps).or_default().push(name.clone());
    }
    for (deps, names) in groups {
        let export = run(tool("leanexport").args([module, "--"]).args(&names), &[])?;
        report_export(&export, &report["lean"], &names, &deps)?;
        let receipt = run(tool("nanoda_bin").arg("nanoda.json"), &export)?;
        let success = std::str::from_utf8(&receipt)?.lines().any(|s| {
            s.split_once("Checked ")
                .and_then(|(_, s)| s.split_once(" declarations with no errors"))
                .is_some_and(|(n, _)| n.parse::<u64>().is_ok_and(|v| v > 0))
        });
        ensure!(success, "missing external kernel confirmation");
    }
    Ok(report)
}

pub(crate) fn check(source: &str, targets: &[String]) -> Result<V> {
    let temp = tempfile::tempdir()?;
    release("Submission", targets, Some(temp.path()), Some(source))
}

#[cfg(test)]
pub(crate) fn independent(module: &str, targets: &[String], extra: Option<&Path>) -> Result<V> {
    release(module, targets, extra, None)
}

#[test]
fn live_and_imported_dependencies_agree() -> Result<()> {
    let tmp = tempfile::tempdir()?;
    let dir = Some(tmp.path());
    let names = ["Example.direct".into(), "Example.ext".into()];
    let source = "namespace Example\ntheorem direct : True := True.intro\ntheorem ext (p q : Prop) (h : p ↔ q) : p = q := propext h\nend Example\n";
    let report = release("Submission", &names, dir, Some(source))?;
    assert_eq!(report, independent("Submission", &names, dir)?);
    assert_ne!(report["axioms"][&names[0]], report["axioms"][&names[1]]);
    assert!(check("theorem missing : False := by sorry", &["missing".into()]).is_err());
    assert!(check(source, &["Example.absent".into()]).is_err());
    Ok(())
}
pub(crate) fn emit(path: Option<&Path>, mut source: String, targets: &[String]) -> Result<()> {
    if let Some(path) = path {
        for target in targets {
            source += &format!("#print axioms {target}\n");
        }
        write_new(path, &source)?;
    }
    Ok(())
}

#[test]
fn export_must_agree_on_targets_and_axioms() {
    let data = br#"{"meta":{"lean":1}}
{"in":1,"str":{"pre":0,"str":"verified"}}
{"in":2,"str":{"pre":0,"str":"propext"}}
{"thm":{"name":1}}
{"axiom":{"name":2}}"#;
    let targets = ["verified".to_owned()];
    let deps = ["propext".to_owned()];
    report_export(data, &j!(1), &targets, &deps).unwrap();
    assert!(report_export(data, &j!(1), &targets, &[]).is_err());
    assert!(report_export(data, &j!(2), &targets, &deps).is_err());
    assert!(report_export(data, &j!(1), &["absent".into()], &deps).is_err());
}

/// Reconstruct both facets before checking a generated research report.
pub(crate) fn report(
    input: &V,
    expected: Option<&V>,
    emit: Option<&Path>,
    answer: V,
    source: &str,
    names: &[String],
) -> Result<V> {
    ensure!(source.len() <= limits::BYTES, "proof source exceeds budget");
    let mut out = j!({"problem":input,"answer":answer});
    ensure!(
        out.to_string().len() < limits::BYTES,
        "report exceeds budget"
    );
    if let Some(v) = expected {
        fields(v, &["problem", "answer", "provenance"])?;
        ensure!(
            &v["problem"] == input && v["answer"] == out["answer"],
            "report mismatch"
        );
    }
    out["provenance"] = check(source, names)?;
    ensure!(
        out.to_string().len() < limits::BYTES,
        "proof report exceeds budget"
    );
    if let Some(v) = expected {
        ensure!(*v == out, "provenance mismatch");
    }
    if let Some(path) = emit {
        write_new(path, source)?;
    }
    Ok(out)
}
