//! The coverage register is rebuilt from the catalog, independent inputs and
//! live verification results. Its previous scores are never inputs to grading.
use super::*;
mod grade;
mod report;
use grade::{discharge, maturity, qualified, tally};
use std::fs;
use std::io::Write;

const ROLES: [&str; 8] = [
    "one", "unique", "all", "count", "min", "max", "classify", "prove",
];
fn roles(s: &V) -> Result<Vec<&str>> {
    collect(array(&s["template"]["questions"])?.iter().map(|q| {
        Ok(match string(&q["ask"])? {
            "prove-le" => "prove",
            x => x,
        })
    }))
}
fn indices(s: &V) -> Result<&[V]> {
    array(&s["template"]["parameters"]["n"])
}

fn replace(v: &mut V, from: &impl Fn(&V) -> bool, by: &V) {
    if from(v) {
        *v = by.clone();
        return;
    }
    match v {
        V::Array(xs) => {
            for x in xs {
                replace(x, from, by);
            }
        }
        V::Object(o) => {
            for x in o.values_mut() {
                replace(x, from, by);
            }
        }
        _ => (),
    }
}
// Independent of the public parameter and coordinate-change compiler.
fn public_questions(s: &V, n: &V) -> Result<Vec<V>> {
    let f = &s["template"];
    let mut base = obj(s.get("target").unwrap_or(f))?.clone();
    base.shift_remove("parameters");
    base.shift_remove("questions");
    collect(array(&f["questions"])?.iter().map(|q| {
        let mut p = base.clone();
        p.extend(obj(q)?.clone());
        let mut p = V::Object(p);
        replace(&mut p, &|x| x == "$n", n);
        Ok(p)
    }))
}
fn canonical(mut v: V) -> String {
    v.sort_all_objects();
    v.to_string()
}

// The repository workload is a collection of separate inputs. Keep the
// wire budget per suite and the common decoder for the entire collection.
fn workload() -> Result<V> {
    let source = fs::read_to_string(replay::root().join("standard/benchmarks.json"))?;
    wire::decode(&source)
}

fn validate(catalog: &V, suites: &[V]) -> Result<()> {
    fields(catalog, &["edition", "domains"])?;
    ensure!(
        catalog["edition"].as_u64().unwrap_or_default() > 0 && !suites.is_empty(),
        "empty edition"
    );
    let mut families = Set::new();
    for (title, group) in obj(&catalog["domains"])? {
        ensure!(!title.is_empty() && !obj(group)?.is_empty(), "empty domain");
        for (f, scope) in obj(group)? {
            ensure!(
                !f.is_empty() && families.insert(f.as_str()) && !string(scope)?.is_empty(),
                "invalid or duplicate family"
            );
        }
    }
    let (mut seen, mut core, mut cases) = (Set::new(), Set::new(), Set::new());
    for s in suites {
        ensure!(
            serde_json::to_vec(s)?.len() <= limits::BYTES,
            "benchmark suite exceeds 64 KiB"
        );
        let f = &s["template"];
        let mut keys = vec!["id", "family", "tier", "scope", "template", "expect"];
        if has(f, "steps") {
            keys.push("target");
        }
        fields(s, &keys)?;
        let (id, family, tier) = (
            string(&s["id"])?,
            string(&s["family"])?,
            string(&s["tier"])?,
        );
        ensure!(
            !id.is_empty() && seen.insert(id) && families.contains(family),
            "invalid benchmark identity"
        );
        ensure!(
            matches!(
                tier,
                "core" | "boundary" | "scale" | "composition" | "probe"
            ) && !string(&s["scope"])?.is_empty(),
            "invalid tier or scope"
        );
        fields(&f["parameters"], &["n"])?;
        let (ns, qs) = (indices(s)?, roles(s)?);
        let mut params = Set::new();
        ensure!(
            !ns.is_empty() && ns.len() == array(&s["expect"])?.len(),
            "missing expectation"
        );
        ensure!(
            !qs.is_empty()
                && qs.iter().all(|q| ROLES.contains(q))
                && qs.iter().collect::<Set<_>>().len() == qs.len(),
            "invalid roles"
        );
        if tier == "core" {
            ensure!(
                core.insert(family) && qs.len() == ROLES.len(),
                "one full core per family"
            );
        }
        for e in array(&s["expect"])? {
            fields(e, &["count", "refute"])?;
            let c = &e["count"];
            ensure!(c == "infinite" || !int(c)?.is_negative(), "invalid count");
            let mut negative = Set::new();
            for v in array(&e["refute"])? {
                let q = string(v)?;
                ensure!(
                    qs.contains(&q)
                        && !matches!(q, "count" | "classify" | "all")
                        && negative.insert(q),
                    "invalid refutation"
                );
            }
            for &q in &qs {
                let required = match q {
                    "one" => Some(c == 0),
                    "unique" => Some(c != 1),
                    "min" | "max" if c != "infinite" => Some(c == 0),
                    "prove" if c == 0 => Some(false),
                    _ => None,
                };
                if let Some(required) = required {
                    ensure!(negative.contains(q) == required, "inconsistent expectation");
                }
            }
        }
        for n in ns {
            ensure!(params.insert(int(n)?), "duplicate parameter");
            for p in public_questions(s, n)? {
                ensure!(cases.insert(canonical(p)), "duplicate concrete question");
            }
        }
    }
    Ok(())
}

fn outcome(bundle: &V, p: &V, q: &str, e: &V) -> &'static str {
    let negative = has(bundle, "refutation");
    let targets: &[&str] = if negative {
        &["faithful", "stated", "coverage", "refuted", "refused"]
    } else {
        &[
            "faithful", "stated", "coverage", "coherent", "correct", "released",
        ]
    };
    let mut targets = targets.to_vec();
    if matches!(
        bundle.get("refutation").unwrap_or(&bundle["validity"])[0].as_str(),
        Some("reformulate" | "arithmetic")
    ) {
        targets.push("counted");
    }
    if fields(&bundle["provenance"]["axioms"], &targets).is_err() || &bundle["problem"] != p {
        return "unverified";
    }
    let count = &e["count"];
    let shape = if count == 0 {
        "empty"
    } else if count == 1 {
        "singleton"
    } else if count == "infinite" {
        "unbounded"
    } else {
        "boundedMany"
    };
    if bundle["coverage"]["status"] != if count == 0 { "empty" } else { "inhabited" }
        || e["refute"]
            .as_array()
            .is_none_or(|a| a.contains(&j!(q)) != negative)
    {
        return "mismatch";
    }
    if negative {
        return "refuted";
    }
    let answer = &bundle["answer"];
    match q {
        "count" if answer != count => "mismatch",
        "classify" if answer != shape => "mismatch",
        "all" if has(p, "domains") && answer.as_array().is_none_or(|a| count != a.len()) => {
            "mismatch"
        }
        _ => "answer",
    }
}

fn proof(s: &V, len: usize) -> Result<()> {
    let f = &s["template"];
    let r = family::prove(f, None, None)?;
    let mut targets = vec!["faithful", "coverage", "resolved", "verified", "covered"];
    if has(f, "steps") {
        targets.push("designed");
    }
    ensure!(
        r["scope"] == "all integers" && r["parameters"] == j!(["n"]),
        "invalid proof scope"
    );
    for i in 0..len {
        for t in &targets {
            ensure!(
                has(&r["provenance"]["axioms"], &format!("Family{i}.{t}")),
                "missing family proof"
            );
        }
    }
    Ok(())
}

fn failed(error: &anyhow::Error, stage: &'static str) -> &'static str {
    if error.to_string().contains("timed out") {
        return match stage {
            "input" => "input-timeout",
            "search" => "search-timeout",
            _ => "timeout",
        };
    }
    if error.is::<std::io::Error>() {
        return match stage {
            "input" => "input-unverified",
            "search" => "search-unverified",
            _ => "unverified",
        };
    }
    stage
}

struct Entry {
    suite: usize,
    row: usize,
    col: usize,
    p: V,
}
#[derive(Default)]
struct Usage {
    verified: usize,
    cross_family: usize,
}

impl Usage {
    fn record(&mut self, status: &str, certificate: &V) {
        let rule = certificate
            .get("refutation")
            .unwrap_or(&certificate["validity"]);
        if grade::matched(status) && matches!(rule[0].as_str(), Some("reformulate" | "arithmetic"))
        {
            self.verified += 1;
            if rule[1]["steps"]
                .as_array()
                .is_some_and(|xs| xs.iter().any(|step| step == "positions"))
            {
                self.cross_family += 1;
            }
        }
    }
}

// Keep whole original batches together so a failed combined replay can
// retry exactly the same cases in isolation, using the same prepared proofs.
#[derive(Default)]
struct Batch {
    entries: Vec<Entry>,
    cases: Vec<verify::Case>,
    volume: usize,
    bytes: usize,
    cost: usize,
    ends: Vec<usize>,
}

#[derive(Default)]
struct Worker {
    results: Vec<(usize, V)>,
    batch: Batch,
    usage: Usage,
    next: usize,
}

// Every replay exports and rechecks the library lemmas its proofs rely on, so
// one replay shares them between this many full batches. A failed replay is
// split back into those batches by flush.
const MERGED: usize = 3;

// One Lean run holds checks whose costs (fragments::Family::cost, 1 for an
// ordinary check) add up to at most this. Expensive checks then run in
// smaller groups, well inside the time limit of one process. A check that
// costs more than this runs alone.
const RUN: usize = MERGED * limits::BATCH;

fn cost(p: &V) -> usize {
    fragments::find(&p["where"]).map_or(1, |f| (f.cost)(&p["where"]).min(RUN))
}

impl Worker {
    fn enqueue(&mut self, mut block: Batch) {
        if block.cases.is_empty() {
            return;
        }
        let b = &self.batch;
        if b.cases.len() + block.cases.len() > MERGED * limits::BATCH
            || b.cost + block.cost > RUN
            || b.volume + block.volume > MERGED * limits::STATES
            || b.bytes + block.bytes > MERGED * 128 * 1024
        {
            self.flush();
        }
        let b = &mut self.batch;
        b.entries.append(&mut block.entries);
        b.cases.append(&mut block.cases);
        b.volume += block.volume;
        b.bytes += block.bytes;
        b.cost += block.cost;
        b.ends.push(b.cases.len());
    }

    fn flush(&mut self) {
        let mut b = std::mem::take(&mut self.batch);
        if b.cases.is_empty() {
            return;
        }
        let combined = verify::release(&mut b.cases, Check::default());
        if b.ends.len() == 1 || combined.as_ref().is_ok_and(|v| v.len() == b.cases.len()) {
            self.record(&b.entries, combined);
        } else {
            let mut start = 0;
            for end in b.ends {
                let single = verify::release(&mut b.cases[start..end], Check::default());
                self.record(&b.entries[start..end], single);
                start = end;
            }
        }
    }

    fn record(&mut self, entries: &[Entry], checked: Result<Vec<Outcome>>) {
        match checked {
            Ok(checked) if checked.len() == entries.len() => {
                for (e, o) in entries.iter().zip(checked) {
                    let r = &mut self.results[e.suite].1;
                    let result = outcome(
                        &o.certificate,
                        &e.p,
                        r["roles"][e.col].as_str().unwrap(),
                        &r["expect"][e.row],
                    );
                    self.usage.record(result, &o.certificate);
                    r["rows"][e.row][e.col] = j!(result);
                }
            }
            Err(error) => {
                eprintln!("{error}");
                for e in entries {
                    self.results[e.suite].1["rows"][e.row][e.col] =
                        j!(failed(&error, "unverified"));
                }
            }
            _ => (), // Incomplete batches retain "unverified" in every cell.
        }
    }

    fn measure(&mut self, index: usize, s: &V, form: &str) -> Result<()> {
        let f = &s["template"];
        let (ns, qs) = (indices(s)?, roles(s)?);
        let status = if s["tier"] == "core" || has(f, "steps") {
            Some(match proof(s, qs.len()) {
                Ok(()) => "verified",
                Err(e) => {
                    eprintln!("{e}");
                    failed(&e, "unverified")
                }
            })
        } else {
            None
        };
        let suite = self.results.len();
        let rows = vec![vec!["unverified"; qs.len()]; ns.len()];
        self.results.push((index, j!({"form":form,"family":s["family"],"tier":s["tier"],"roles":qs,"n":ns,"expect":s["expect"],"proof":status,"rows":rows})));
        let mut block = Batch::default();
        for (i, n) in ns.iter().enumerate() {
            let mut grid = f.clone();
            grid["parameters"]["n"] = j!([n]);
            let questions = public_questions(s, n)?;
            let models = match family::grid(&grid, |p, m| Ok((p, m))) {
                Err(e) => {
                    self.results[suite].1["rows"][i] = j!(vec![failed(&e, "input"); qs.len()]);
                    continue;
                }
                Ok(actual) if !actual.iter().map(|(p, _)| p).eq(&questions) => {
                    self.results[suite].1["rows"][i] = j!(vec!["wrong-input"; qs.len()]);
                    continue;
                }
                Ok(actual) => actual,
            };
            for (col, (p, (_, m))) in questions.into_iter().zip(models).enumerate() {
                let candidate = match generate::candidate(&p, &m) {
                    Ok(v) => v,
                    Err(e) => {
                        self.results[suite].1["rows"][i][col] = j!(failed(&e, "search"));
                        continue;
                    }
                };
                let weight = cost(&p);
                if limits::flush(block.cases.len(), block.volume, m.volume)
                    || block.cost + weight > RUN
                {
                    self.enqueue(std::mem::take(&mut block));
                }
                let size = m.volume;
                let case = external(&p).and_then(|_| {
                    verify::prepare_model(&p, m, candidate, Judgment::All, self.next)
                });
                self.next += 1;
                let entry = Entry {
                    suite,
                    row: i,
                    col,
                    p,
                };
                match case {
                    Ok(case) => {
                        block.volume += size;
                        block.bytes += case.code.len();
                        block.cost += weight;
                        block.cases.push(case);
                        block.entries.push(entry);
                    }
                    Err(e) => self.record(&[entry], Err(e)),
                }
            }
        }
        self.enqueue(block);
        Ok(())
    }
}

/// Run the same job on a few threads that share one queue.
fn pool<T: Send>(job: impl Fn() -> Result<T> + Sync) -> Result<Vec<T>> {
    let count = std::thread::available_parallelism().map_or(2, |n| n.get().clamp(2, 4));
    std::thread::scope(|scope| {
        let threads: Vec<_> = (0..count).map(|_| scope.spawn(&job)).collect();
        threads
            .into_iter()
            .map(|t| t.join().expect("coverage worker panicked"))
            .collect()
    })
}

fn build(catalog: &V, suites: &[V]) -> Result<V> {
    validate(catalog, suites)?;
    let mut forms = Map::new();
    let mut jobs = Vec::new();
    for s in suites {
        let id = string(&s["id"])?;
        let mut p = public_questions(s, &indices(s)?[0])?.remove(0);
        p.as_object_mut().unwrap().retain(|k, _| {
            matches!(
                k.as_str(),
                "where" | "domains" | "integers" | "booleans" | "sets"
            )
        });
        replace(&mut p, &V::is_number, &j!("#"));
        let form = forms
            .entry((string(&s["family"])?, canonical(p)))
            .or_insert(id);
        jobs.push((s, *form));
    }
    // Suites vary widely in cost. Share the queue between the replay
    // workers, then restore catalog order before grading or writing.
    let pending = std::sync::Mutex::new(jobs.into_iter().enumerate());
    let replay = || -> Result<Worker> {
        let mut worker = Worker::default();
        for (i, (s, form)) in std::iter::from_fn(|| pending.lock().unwrap().next()) {
            worker.measure(i, s, form)?;
        }
        worker.flush();
        Ok(worker)
    };
    let mut usage = Usage::default();
    let mut results = vec![];
    for worker in pool(replay)? {
        usage.verified += worker.usage.verified;
        usage.cross_family += worker.usage.cross_family;
        results.extend(worker.results);
    }
    results.sort_unstable_by_key(|(i, _)| *i);
    ensure!(results.len() == suites.len(), "incomplete coverage replay");
    let mut records = j!({});
    for (i, r) in results {
        let id = string(&suites[i]["id"])?;
        eprintln!("{} {} {}", id, r["proof"], r["rows"]);
        records[id] = r;
    }
    let all: Vec<_> = obj(&records)?.values().collect();
    let mut levels = j!({});
    for group in obj(&catalog["domains"])?.values() {
        for name in obj(group)?.keys() {
            let rs: Vec<_> = all
                .iter()
                .copied()
                .filter(|r| r["family"] == *name)
                .collect();
            levels[name] = j!(maturity(&rs));
        }
    }
    let proofs = discharge(&mut levels)?;
    Ok(
        j!({"edition":catalog["edition"],"levels":levels,"operational":tally(&all),"reformulation":{"verified":usage.verified,"cross_family":usage.cross_family},"proofs":proofs,"benchmarks":records}),
    )
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Mode {
    Show,
    Json,
    Check,
    Write,
}

/// Replay the complete workload. Publication requires all mandatory cells
/// and allows only explicit input/search declines on out-of-scope probes.
pub fn run(mode: Mode, summary: Option<&Path>) -> Result<()> {
    let root = replay::root();
    let catalog = read(root.join("standard/catalog.json"))?;
    let scopes = read(root.join("standard/scopes.json"))?;
    let data = workload()?;
    let suites = array(&data)?;
    let result = build(&catalog, suites)?;
    let table = report::render(&catalog, &scopes, suites, &result)?;
    let json = report::machine(&result)?;
    if let Some(path) = summary {
        fs::OpenOptions::new()
            .create(true)
            .append(true)
            .open(path)?
            .write_all(table.as_bytes())?;
    }
    match mode {
        Mode::Show => print!("{table}"),
        Mode::Json => print!("{json}"),
        _ => (),
    }
    // The first 408 suites are frozen by the edition-twenty-one fingerprints.
    // Once solved, even exploratory probes in this baseline must stay solved.
    for suite in suites.iter().take(408) {
        let id = string(&suite["id"])?;
        ensure!(
            grade::cells(&result["benchmarks"][id]).all(grade::matched),
            "regression on {id}"
        );
    }
    for (name, r) in obj(&result["benchmarks"])? {
        ensure!(qualified(r), "unexpected results for {name}");
    }
    for (name, text) in [("docs/coverage.md", table), ("standard/results.json", json)] {
        let file = root.join(name);
        match mode {
            Mode::Write => fs::write(file, text)?,
            Mode::Check => ensure!(
                fs::read(file)? == text.as_bytes(),
                "stale {name}, run problema measure --write"
            ),
            _ => (),
        }
    }
    Ok(())
}
#[cfg(test)]
mod outside;
#[cfg(test)]
mod tests;
