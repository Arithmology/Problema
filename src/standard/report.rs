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
pub(super) fn render(catalog: &V, suites: &[V], r: &V) -> Result<String> {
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
    let areas = domains.len();
    let size = levels.len();
    let at_least = |n| {
        levels
            .values()
            .filter(|v| v.as_u64().is_some_and(|x| x >= n))
            .count()
    };
    let (assessed, supported, complete, composable) =
        (at_least(0), at_least(3), at_least(4), at_least(5));
    let untested = size - assessed;
    let mut out = format!(
        r#"# Mathematical coverage · Edition {edition}

**{supported} of {size} target families meet the measured standard.** {assessed} have been assessed across the roadmap of {areas} areas. {untested} remain unassessed.

**{complete} complete · {composable} composable.** Lean and Nanoda check all eight question types for every input of the [declared family scopes](../standard/README.md#typed-proofs) and every finite sequence of [reversible designs](../Problema/Composition.lean). These theorems concern the mathematical inputs. The JSON tools retain their resource limits.

**Operational results** · {hits}/{attempts} checks matched expectations, including {refuted} certified refutations. Each check is one question at one parameter value.

**Certified reformulations** · {reformulated}/{attempts} checks used a verified counting plan, including {cross_family} that translated between families. [Compare routes and replay solutions](../examples/reformulation/README.md).

These counts describe the [project roadmap](../standard/catalog.json) and the [fixed workload](../standard/benchmarks.json). A large input earns the same credit as a small one. See the [grading rules](../standard/README.md) and [machine-readable results](../standard/results.json).

## Assessed families

Each stage shows successes over all planned checks, including probes beyond the qualification suite. A proposal can be an answer or a refutation. Only results replayed by Lean and Nanoda count as certified.

| Family | Level | Forms¹ | Generated | Proposed | Certified | Matched | Universal² | Composition probes |
|---|---|---:|---:|---:|---:|---:|---:|---:|
"#
    );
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
        writeln!(out, "| {family} | {n} · {label} | {} |", ratios.join(" | "))?;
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
## Canonical targets

The number beside each family is its cumulative level. **—** means unassessed. **0** means an attempted family has no demonstrated positive result here. Only levels **3–5** count toward the measured column.

| Area | Measured | Target families and levels |
|---|---:|---|
"#;
    for (area, group) in domains {
        let mut labels = vec![];
        let mut measured = 0;
        for (f, title) in obj(group)? {
            let n = levels[f].as_u64();
            if n.is_some_and(|n| n >= 3) {
                measured += 1;
            }
            labels.push(format!(
                "**{}** {} (`{f}`)",
                n.map_or_else(|| "—".into(), |x| x.to_string()),
                string(title)?
            ));
        }
        writeln!(
            out,
            "| {area} | {measured}/{} | {} |",
            labels.len(),
            labels.join("<br>")
        )?;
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
