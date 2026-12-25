use super::grade::{cells, matched};
use super::*;
use std::fmt::Write as _;

pub(super) fn machine(r: &V) -> Result<String> {
    let mut out = String::from("{\n");
    for key in [
        "edition",
        "levels",
        "operational",
        "reformulation",
        "proofs",
    ] {
        let text = serde_json::to_string_pretty(&r[key])?.replace('\n', "\n  ");
        writeln!(out, "  \"{key}\": {text},")?;
    }
    out += "  \"benchmarks\": {\n";
    out += &obj(&r["benchmarks"])?
        .iter()
        .map(|(name, data)| format!("    {}: {}", j!(name), spaced(data)))
        .collect::<Vec<_>>()
        .join(",\n");
    Ok(out + "\n  }\n}\n")
}

fn ratio(a: usize, b: usize) -> String {
    if b == 0 {
        "—".into()
    } else {
        format!("{a}/{b}")
    }
}
fn score<'a>(values: impl Iterator<Item = &'a str>) -> String {
    let (hits, total) = values.fold((0, 0), |(a, b), v| (a + usize::from(matched(v)), b + 1));
    ratio(hits, total)
}
/// How much of a family's target its completeness theorem covers.
fn reach(family: &str, scopes: &V, levels: &V) -> Result<&'static str> {
    let gaps = array(&scopes[family]["missing"])?;
    Ok(match (levels[family].as_u64(), gaps) {
        (Some(4..), []) => "whole",
        (Some(4..), _) => "part",
        _ => "—",
    })
}
pub(super) fn render(catalog: &V, scopes: &V, suites: &[V], r: &V) -> Result<String> {
    let levels = obj(&r["levels"])?;
    let records = obj(&r["benchmarks"])?;
    let domains = obj(&catalog["domains"])?;
    let totals = &r["operational"];
    let hits = &totals["matched"];
    let attempts = &totals["attempts"];
    let refuted = &totals["refutations"];
    let reformulated = &r["reformulation"]["verified"];
    let cross_family = &r["reformulation"]["cross_family"];
    let edition = &catalog["edition"];
    let size = levels.len();
    let (mut whole, mut part) = (0, 0);
    for family in levels.keys() {
        match reach(family, scopes, &r["levels"])? {
            "whole" => whole += 1,
            "part" => part += 1,
            _ => (),
        }
    }
    let unproved = size - whole - part;
    let composable = levels.values().filter(|v| **v == 5).count();
    let mut out = format!(
        r#"# Mathematical coverage · Edition {edition}

**Of {size} target families, {whole} are proved for the whole target, {part} for a part of it and {unproved} not at all.** [Targets and proofs](#targets-and-proofs) names each part and what is missing.

Lean and Nanoda check all eight question types for every input inside those parts. For {composable} families the proofs also cover every finite sequence of [reversible designs](../Problema/Composition.lean). These theorems concern the mathematical inputs. The JSON tools retain their resource limits.

**Operational results** · {hits}/{attempts} checks matched expectations, including {refuted} certified refutations. Each check is one question at one parameter value.

**Certified reformulations** · {reformulated}/{attempts} checks used a verified counting plan, including {cross_family} that translated between families. [Compare routes and replay solutions](../examples/reformulation/README.md).

These two counts describe the [fixed workload](../standard/benchmarks.json). A large input earns the same credit as a small one. See the [grading rules](../standard/README.md) and [machine-readable results](../standard/results.json).

## Targets and proofs

**Proved** is the input to the completeness theorem in the linked file. Some targets have more than one. **Missing** lists the pieces of the target outside that theorem. A target counts as whole only when nothing is missing. *Italics* mark questions no procedure can settle, or for which none is known. They never count as proved.

| Area | Target | Proved | Missing |
|---|---|---|---|
"#
    );
    let mut claims = Map::<&str, Vec<&str>>::new();
    for (area, group) in domains {
        let mut heading = area.as_str();
        for (family, title) in obj(group)? {
            let scope = &scopes[family];
            let mut gaps = vec![];
            for gap in array(&scope["missing"])? {
                gaps.push(string(gap)?.to_owned());
            }
            if gaps.is_empty() {
                gaps.push("—".into());
            }
            if let Some(limit) = scope["limit"].as_str() {
                gaps.push(format!("*{limit}*"));
            }
            let mut parts = vec![];
            for (file, part) in obj(&scope["proved"])? {
                parts.push(format!("[{}](../{file})", string(part)?));
            }
            writeln!(
                out,
                "| {heading} | {} (`{family}`) | {} | {} |",
                string(title)?,
                parts.join("<br>"),
                gaps.join("<br>")
            )?;
            claims
                .entry(string(&scope["claim"])?)
                .or_default()
                .push(family);
            heading = "";
        }
    }
    out += r#"
### Objectives and claims

Every proof also fixes what `min` and `max` optimize and which universal claims `prove` can settle.

| Objective and universal claim | Families |
|---|---|
"#;
    for (claim, families) in claims {
        writeln!(out, "| {claim} | {} |", families.join(", "))?;
    }
    out += r#"
## Evidence

[Levels](../standard/README.md#cumulative-levels) grade the evidence for the proved part. They don't say how much of the target it covers. Each stage shows successes over all planned checks, including probes beyond the qualification suite. A proposal can be an answer or a refutation. Only results replayed by Lean and Nanoda count as certified.

| Family | Reach | Level | Forms¹ | Generated | Proposed | Certified | Matched | Universal² | Composition probes |
|---|---|---|---:|---:|---:|---:|---:|---:|---:|
"#;
    let mut tested = vec![];
    for (family, n) in levels {
        let Some(n) = n.as_u64() else { continue };
        let label = [
            "Unsupported",
            "Demonstrated",
            "Systematic",
            "Measured",
            "Complete",
            "Composable",
        ][n as usize];
        let rs: Vec<_> = records
            .values()
            .filter(|v| v["family"] == *family)
            .collect();
        let stats = tally(&rs);
        let forms = |generated: bool| {
            rs.iter()
                .filter(|r| !generated || tally(&[r])["generated"] != 0)
                .map(|r| r["form"].as_str())
                .collect::<Set<_>>()
                .len()
        };
        let mut ratios = vec![ratio(forms(true), forms(false))];
        for k in ["generated", "proposed", "certified", "matched"] {
            ratios.push(format!("{}/{}", stats[k], stats["attempts"]));
        }
        ratios.push(ratio(
            rs.iter().filter(|r| r["proof"] == "verified").count(),
            rs.iter().filter(|r| !r["proof"].is_null()).count(),
        ));
        ratios.push(score(
            rs.iter()
                .filter(|r| r["tier"] == "composition")
                .flat_map(|r| cells(r)),
        ));
        writeln!(
            out,
            "| {family} | {} | {n} · {label} | {} |",
            reach(family, scopes, &r["levels"])?,
            ratios.join(" | ")
        )?;
        tested.push((family, rs));
    }
    out += r#"
¹ Distinct input forms generated over those specified. Changing integer values or the question does not add a form.

² Each universal check covers all integer parameters of one template. A dash means no check was specified. The two single-variable families test upper bounds in the Prove column.

Levels 4 and 5 require separate [proof replays](../src/standard/grade.rs). The last two columns count individual template proofs and concrete composition checks only.

### Matched by question

| Family | One | Unique | All | Count | Min | Max | Classify | Prove |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
"#;
    for (family, rs) in tested {
        write!(out, "| {family} |")?;
        for q in ROLES {
            let mut observed = vec![];
            for r in &rs {
                if let Some(i) = array(&r["roles"])?.iter().position(|v| v == q) {
                    for row in array(&r["rows"])? {
                        observed.push(string(&row[i])?);
                    }
                }
            }
            write!(out, " {} |", score(observed.into_iter()))?;
        }
        out.push('\n');
    }
    out += r#"
## Workload

Probes count toward operational results. Declined probes expose limits outside the measured scope. Input declined means the question could not be generated. Search declined means the solver could not propose an answer. A checked refutation counts as a match only when the benchmark expects one.

| Family | Tier | Benchmark | Matched | Other outcomes |
|---|---|---|---:|---|
"#;
    for s in suites {
        let record = &records[string(&s["id"])?];
        let mut issues = Map::new();
        for v in cells(record).filter(|v| !matched(v)) {
            *issues.entry(v).or_insert(0) += 1;
        }
        let mut notes = vec![];
        for (code, count) in issues {
            let label = match code {
                "input" => "Input declined",
                "search" => "Search declined",
                v => v,
            };
            notes.push(format!("{count} × {label}"));
        }
        if let Some(v) = record["proof"].as_str().filter(|s| *s != "verified") {
            notes.push(format!("family proof {v}"));
        }
        if notes.is_empty() {
            notes.push("—".into());
        }
        writeln!(
            out,
            "| {} | {} | {} | {} | {} |",
            string(&s["family"])?,
            string(&s["tier"])?,
            string(&s["scope"])?,
            score(cells(record)),
            notes.join(", ")
        )?;
    }
    out += r#"
Generated by `cargo run --locked -- measure --write`. CI replays the workload and checks this table on every pull request and on main.
"#;
    Ok(out)
}
