use problema::{Value, read};
use std::fs;
use std::process::{Command, Output};

fn cli(args: &[&str], code: i32) -> Output {
    let output = Command::new(env!("CARGO_BIN_EXE_problema"))
        .args(args)
        .output()
        .unwrap();
    assert_eq!(
        output.status.code(),
        Some(code),
        "{args:?}: {}",
        String::from_utf8_lossy(&output.stderr)
    );
    if code == 1 {
        assert!(output.stdout.is_empty());
    }
    output
}

#[test]
fn manifest_before_search_and_atomic_family_failure() {
    let output = Command::new(env!("CARGO_BIN_EXE_problema"))
        .env("PATH", "")
        .args(["manifest", "examples/sum.json"])
        .output()
        .unwrap();
    assert!(output.status.success() && output.stderr.is_empty());
    let d: Value = serde_json::from_slice(&output.stdout).unwrap();
    assert_eq!(
        d,
        serde_json::json!({"version":1,"unknowns":{"x":"0..10","y":"0..10"},
        "constraints":["(x+y)=10"], "goal":{"count":"all"}})
    );
    let output = cli(&["manifest", "--family", "examples/split.json"], 0);
    assert_eq!(
        String::from_utf8(output.stdout).unwrap().lines().count(),
        24
    );
    let output = cli(
        &[
            "manifest",
            "--formula",
            "examples/reformulation/product.json",
        ],
        0,
    );
    let d: Value = serde_json::from_slice(&output.stdout).unwrap();
    assert_eq!(d["goal"], serde_json::json!({"count":"all"}));
    assert!(d["unknowns"].is_object() && d.get("formula").is_none());
    cli(&["manifest", "tests/roots-proof.json"], 1);
    let dir = tempfile::tempdir().unwrap();
    let file = dir.path().join("bad.json");
    fs::write(&file,r#"{"parameters":{},"where":["square",9],"questions":[{"ask":"count"},{"ask":"prove-le"}]}"#).unwrap();
    cli(&["manifest", "--family", file.to_str().unwrap()], 1);
}

#[test]
fn old_certificate_and_exclusive_emission() {
    let dir = tempfile::tempdir().unwrap();
    let proof = dir.path().join("Proof.lean");
    let path = proof.to_str().unwrap();
    let result = cli(&["generate", "examples/roots.json"], 0);
    let b: Value = serde_json::from_slice(&result.stdout).unwrap();
    assert_eq!(b, read("tests/roots-proof.json").unwrap());
    let args = [
        "verify",
        "examples/roots.json",
        "tests/roots-proof.json",
        "--emit",
        path,
    ];
    cli(&args, 0);
    let text = fs::read_to_string(path).unwrap();
    assert!(text.contains("theorem released"));
    for k in b["provenance"]["axioms"].as_object().unwrap().keys() {
        assert!(text.contains(&format!("#print axioms Case0.{k}")));
    }
    cli(&args, 1);
    assert_eq!(text, fs::read_to_string(path).unwrap());
    cli(
        &["verify", "examples/roots.json", "examples/missing.json"],
        2,
    );
}

#[test]
fn intent_and_atomic_failure() {
    let dir = tempfile::tempdir().unwrap();
    let file = dir.path().join("intent.txt");
    let path = file.to_str().unwrap();
    fs::write(&file, cli(&["language", "examples/sum.json"], 0).stdout).unwrap();
    let p: Value = serde_json::from_slice(&cli(&["language", "--parse", path], 0).stdout).unwrap();
    assert_eq!(p, read("examples/sum.json").unwrap());
    cli(
        &[
            "verify",
            "examples/sum.json",
            "--only",
            "fidelity",
            "--intent",
            path,
        ],
        0,
    );
    cli(
        &[
            "verify",
            "examples/diagonal.json",
            "--only",
            "fidelity",
            "--intent",
            path,
        ],
        1,
    );
    cli(&["family", "examples/family.json", "--require-coverage"], 1);
    cli(&["measure", "--check", "--write"], 1);
    let broken = Command::new(env!("CARGO_BIN_EXE_problema"))
        .env("PATH", dir.path())
        .args(["generate", "examples/roots.json"])
        .output()
        .unwrap();
    assert_eq!(broken.status.code(), Some(1));
    assert!(broken.stdout.is_empty());
}

#[test]
fn symbolic_replay_and_checked_grid() {
    let dir = tempfile::tempdir().unwrap();
    let file = dir.path().join("family.json");
    let path = file.to_str().unwrap();
    let output = cli(&["family", "examples/design.json", "--symbolic"], 0);
    assert!(String::from_utf8_lossy(&output.stderr).contains("UNPROVED wording"));
    fs::write(&file, output.stdout).unwrap();
    let mut report = read(path).unwrap();
    assert_eq!(report["scope"], "all integers");
    for i in 0..3 {
        assert!(report["provenance"]["axioms"][format!("Family{i}.designed")].is_array());
    }
    let args = ["family", "examples/design.json", "--check", path];
    let output = cli(&args, 0);
    let rows: Vec<Value> = std::str::from_utf8(&output.stdout)
        .unwrap()
        .lines()
        .map(|s| serde_json::from_str(s).unwrap())
        .collect();
    assert_eq!(rows.len(), 6);
    assert_eq!(rows[3]["answer"], 1000001);
    report["provenance"]["axioms"]["Family0.covered"] = serde_json::json!(["invented"]);
    fs::write(&file, report.to_string()).unwrap();
    cli(&args, 1);
}

#[test]
fn exact_fraction_roundtrip() {
    let dir = tempfile::tempdir().unwrap();
    let input = dir.path().join("fraction.json");
    let proof = dir.path().join("answer.json");
    let (p, b) = (input.to_str().unwrap(), proof.to_str().unwrap());
    fs::write(
        p,
        r#"{"where":["values",["add",["div",1,3],["div",1,6]],["div",-3,-6]],"ask":"unique"}"#,
    )
    .unwrap();
    let mut bundle: Value = serde_json::from_slice(&cli(&["generate", p], 0).stdout).unwrap();
    assert_eq!(bundle["answer"], serde_json::json!([1, 2]));
    fs::write(b, bundle.to_string()).unwrap();
    cli(&["verify", p, b, "--require-coverage"], 0);
    bundle["answer"] = serde_json::json!([2, 4]);
    fs::write(b, bundle.to_string()).unwrap();
    cli(&["verify", p, b], 1);
}

#[test]
fn recover_duration_from_rate() {
    let dir = tempfile::tempdir().unwrap();
    let input = dir.path().join("rate.json");
    let proof = dir.path().join("duration.json");
    let (p, b) = (input.to_str().unwrap(), proof.to_str().unwrap());
    fs::write(
        p,
        r#"{"where":["ratios",["eq",["div",180,["var","x"]],["div",135,2]]],"ask":"unique"}"#,
    )
    .unwrap();
    let mut bundle: Value =
        serde_json::from_slice(&cli(&["generate", p, "--require-coverage"], 0).stdout).unwrap();
    assert_eq!(bundle["answer"], serde_json::json!([8, 3]));
    fs::write(b, bundle.to_string()).unwrap();
    cli(&["verify", p, b], 0);
    bundle["answer"] = serde_json::json!([3, 8]);
    fs::write(b, bundle.to_string()).unwrap();
    cli(&["verify", p, b], 1);
}

#[test]
fn conditional_independence_roundtrip() {
    let dir = tempfile::tempdir().unwrap();
    let input = dir.path().join("coins.json");
    let proof = dir.path().join("indicator.json");
    let (p, b) = (input.to_str().unwrap(), proof.to_str().unwrap());
    fs::write(
        p,
        r#"{"where":["probabilities",["weights",1,1,1,1],
        ["independent",["event",0,1],["event",0,2],["event",0,1,2]]],"ask":"unique"}"#,
    )
    .unwrap();
    let mut bundle: Value =
        serde_json::from_slice(&cli(&["generate", p, "--require-coverage"], 0).stdout).unwrap();
    assert_eq!(bundle["answer"], serde_json::json!([0, 1]));
    fs::write(b, bundle.to_string()).unwrap();
    cli(&["verify", p, b], 0);
    bundle["answer"] = serde_json::json!([1, 1]);
    fs::write(b, bundle.to_string()).unwrap();
    cli(&["verify", p, b], 1);
}

#[test]
fn weighted_variance_roundtrip() {
    let dir = tempfile::tempdir().unwrap();
    let input = dir.path().join("payoff.json");
    let proof = dir.path().join("variance.json");
    let (p, b) = (input.to_str().unwrap(), proof.to_str().unwrap());
    fs::write(
        p,
        r#"{"where":["moments",["weights",1,3],["variance",["values",0,4]]],"ask":"unique"}"#,
    )
    .unwrap();
    let mut bundle: Value =
        serde_json::from_slice(&cli(&["generate", p, "--require-coverage"], 0).stdout).unwrap();
    assert_eq!(bundle["answer"], serde_json::json!([3, 1]));
    fs::write(b, bundle.to_string()).unwrap();
    cli(&["verify", p, b, "--require-coverage"], 0);
    bundle["answer"] = serde_json::json!([4, 1]);
    fs::write(b, bundle.to_string()).unwrap();
    cli(&["verify", p, b], 1);
}

#[test]
fn regression_residual_roundtrip() {
    let dir = tempfile::tempdir().unwrap();
    let input = dir.path().join("line.json");
    let proof = dir.path().join("residual.json");
    let (p, b) = (input.to_str().unwrap(), proof.to_str().unwrap());
    fs::write(
        p,
        r#"{"where":["regression",["weights",1,2,1],["values",0,1,2],
        ["values",0,0,3],["residual",1,0]],"ask":"unique"}"#,
    )
    .unwrap();
    let mut bundle: Value =
        serde_json::from_slice(&cli(&["generate", p, "--require-coverage"], 0).stdout).unwrap();
    assert_eq!(bundle["answer"], serde_json::json!([-3, 4]));
    fs::write(b, bundle.to_string()).unwrap();
    cli(&["verify", p, b, "--require-coverage"], 0);
    bundle["answer"] = serde_json::json!([3, 4]);
    fs::write(b, bundle.to_string()).unwrap();
    cli(&["verify", p, b], 1);
}

#[test]
fn estimation_point_probability_roundtrip() {
    let dir = tempfile::tempdir().unwrap();
    let input = dir.path().join("mean.json");
    let proof = dir.path().join("mass.json");
    let (p, b) = (input.to_str().unwrap(), proof.to_str().unwrap());
    fs::write(
        p,
        r#"{"where":["estimation",["average",2,["sample",["weights",1,1],
        ["values",0,1]]],["mass",["div",1,2]]],"ask":"unique"}"#,
    )
    .unwrap();
    let mut bundle: Value =
        serde_json::from_slice(&cli(&["generate", p, "--require-coverage"], 0).stdout).unwrap();
    assert_eq!(bundle["answer"], serde_json::json!([1, 2]));
    fs::write(b, bundle.to_string()).unwrap();
    cli(&["verify", p, b, "--require-coverage"], 0);
    // Treating the three reachable means as equally likely is incorrect.
    bundle["answer"] = serde_json::json!([1, 3]);
    fs::write(b, bundle.to_string()).unwrap();
    cli(&["verify", p, b], 1);
}

#[test]
fn manifest_series_continues_across_grids() {
    let file = "examples/coordinate.json";
    let args = ["manifest", file, "--series", "all", "--count"];
    let stream = cli(&[&args[..], &["514", "--start", "-1"]].concat(), 0);
    let lines = String::from_utf8(stream.stdout).unwrap();
    assert_eq!(lines.lines().count(), 514);
    let next = cli(&[&args[..], &["2", "--start", "511"]].concat(), 0);
    assert_eq!(
        lines.lines().skip(512).collect::<Vec<_>>(),
        String::from_utf8(next.stdout)
            .unwrap()
            .lines()
            .collect::<Vec<_>>()
    );
    cli(&args[..4], 1);
    cli(&["manifest", file, "--count", "1"], 1);
    cli(&["manifest", file, "--start", "1"], 1);
    cli(&[&args[..], &["2", "--family"]].concat(), 1);
}

#[test]
fn ordered_manifest_parts_round_trip() {
    let dir = tempfile::tempdir().unwrap();
    let input = dir.path().join("input.json");
    let records = dir.path().join("answers.jsonl");
    fs::write(&input, r#"{"where":["values",2,4],"ask":"count"}"#).unwrap();
    let f = input.to_str().unwrap();
    let file = records.to_str().unwrap();
    let out = String::from_utf8(cli(&["manifest", f, "--parts"], 0).stdout).unwrap();
    let lines = out
        .lines()
        .zip(["2", "4"])
        .map(|(line, x)| {
            let doc: Value = serde_json::from_str(line).unwrap();
            serde_json::json!({"manifest":doc,"answer":{"kind":"image","values":[x]}}).to_string()
        })
        .collect::<Vec<_>>();
    fs::write(file, lines.join("\n")).unwrap();
    let args = ["manifest", f, "--parts", "--answer", file];
    assert_eq!(cli(&args, 0).stdout, b"2\n");
    fs::write(file, &lines[0]).unwrap();
    cli(&args, 1);
    cli(&["manifest", f, "--parts", "--family"], 1);
}

#[test]
fn collatz_reports_can_be_replayed_and_refined() {
    let dir = tempfile::tempdir().unwrap();
    let input = "examples/collatz/late.json";
    let out = cli(&["collatz", input], 0);
    let receipt = dir.path().join("late.json");
    fs::write(&receipt, &out.stdout).unwrap();
    let data = read(&receipt).unwrap();
    let row = &data["answer"]["classes"][0];
    assert_eq!(row["base"], 27);
    assert_eq!(row["height"], 23);
    assert_eq!(row["steps"], 96);
    assert_eq!(row["first_drop"], true);
    let source = dir.path().join("Replay.lean");
    let again = cli(
        &[
            "collatz",
            input,
            "--check",
            receipt.to_str().unwrap(),
            "--emit",
            source.to_str().unwrap(),
        ],
        0,
    );
    assert_eq!(out.stdout, again.stdout);
    assert!(
        fs::read_to_string(source)
            .unwrap()
            .contains("theorem exact")
    );
    let next = dir.path().join("next.json");
    fs::write(&next, data["answer"]["classes"][1]["next"].to_string()).unwrap();
    cli(&["collatz", next.to_str().unwrap()], 0);
    cli(
        &[
            "collatz",
            next.to_str().unwrap(),
            "--check",
            receipt.to_str().unwrap(),
        ],
        1,
    );
    let bound = cli(&["collatz", "examples/collatz/bound.json"], 0);
    let parsed: Value = serde_json::from_slice(&bound.stdout).unwrap();
    assert_eq!(parsed["answer"]["ordinary_steps"], 164000);
    assert_eq!(parsed["answer"]["exception_fraction_at_most"], "10^-1000");
}

#[test]
fn dependencies_replay_only_the_verified_frontier() {
    let dir = tempfile::tempdir().unwrap();
    let report = dir.path().join("page.json");
    let file = report.to_str().unwrap();
    let request = "examples/dependencies/exhaustive.json";
    let out = cli(&["dependencies", request], 0);
    fs::write(file, &out.stdout).unwrap();
    let answer = read(file).unwrap();
    assert_eq!(answer["answer"]["excluded"], 16);
    let next = cli(
        &["dependencies", request, "--check", file, "--next", "2"],
        0,
    );
    let children: Vec<Value> = std::str::from_utf8(&next.stdout)
        .unwrap()
        .lines()
        .map(|s| problema::parse_json(s).unwrap())
        .collect();
    assert_eq!(children.len(), 16);
    assert_eq!(children[0]["stride"], 256);
    assert_eq!(children[0]["depth"], 2);
    for (child, base) in children
        .iter()
        .zip(answer["answer"]["pending"].as_array().unwrap())
    {
        assert_eq!(child["base"], *base);
    }
    cli(
        &[
            "dependencies",
            "examples/dependencies/other.json",
            "--check",
            file,
        ],
        1,
    );
    let mut fake = answer;
    fake["answer"]["pending"][0] = Value::from(2);
    fs::write(file, fake.to_string()).unwrap();
    cli(
        &["dependencies", request, "--check", file, "--next", "2"],
        1,
    );
}

#[test]
fn compression_replays_original_problems() {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("stored.json");
    let file = path.to_str().unwrap();
    let lean = dir.path().join("test.lean");
    for name in ["routing", "collatz"] {
        let q = format!("examples/compression/{name}.json");
        let out = cli(&["compress", &q], 0);
        fs::write(file, &out.stdout).unwrap();
        let mut v = read(file).unwrap();
        let checked = cli(&["compress", &q, "--check", file], 0);
        assert_eq!(checked.stdout, out.stdout);
        if name == "routing" {
            let a = &v["answer"];
            assert_eq!(a["count"], "18446744073709551616");
            assert_eq!(a["compressed"], 64);
            assert_eq!(a["minimum"]["cost"], 64);
            assert_eq!(a["maximum"]["cost"], 571);
            assert_eq!(a["selected"]["cost"], 435);
            v["answer"]["layers"][0]["references"][1][1] = Value::from(0);
        } else {
            assert_eq!(
                v["answer"]["histogram"],
                serde_json::json!([38, 60, 35, 10, 1])
            );
            assert_eq!(v["answer"]["count"].as_str().unwrap().len(), 290);
            v["answer"]["histogram"][0] = Value::from(39);
        }
        fs::write(file, v.to_string()).unwrap();
        cli(
            &[
                "compress",
                &q,
                "--check",
                file,
                "--emit",
                lean.to_str().unwrap(),
            ],
            1,
        );
        assert!(!lean.exists());
    }
}

#[test]
fn inductive_research_checks_both_outcomes_and_rejects_tampering() {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("report.json");
    let file = path.to_str().unwrap();
    let lean = dir.path().join("failure.lean");
    for name in [
        "escape", "cycle", "mixed", "window", "five", "resource", "pump", "small", "late",
    ] {
        let q = format!("examples/orbits/{name}.json");
        let out = cli(&["orbits", &q], 0);
        fs::write(file, &out.stdout).unwrap();
        let mut v = read(file).unwrap();
        assert_eq!(v["problem"], read(&q).unwrap());
        for claim in ["faithful", "coherent", "correct", "released"] {
            assert!(v["provenance"]["axioms"][format!("Synthesized.{claim}")].is_array());
        }
        let a = &v["answer"];
        let key = match name {
            "escape" => {
                assert_eq!(a["max_copies"], 6);
                "max_copies"
            }
            "cycle" => {
                assert_eq!(a["max_copies"], "infinite");
                "repeats_forever"
            }
            "mixed" => {
                assert_eq!(a["affine"], serde_json::json!(["27", "23", "16"]));
                "affine"
            }
            "window" => {
                assert_eq!(a, &serde_json::json!({"distinct_prefix":33}));
                "distinct_prefix"
            }
            "five" => {
                assert_eq!(a["loop_entry"], "13");
                assert!(a["visit_one"].is_null());
                "word"
            }
            "resource" => {
                assert_eq!(a["offsets"], serde_json::json!([9, 0, 6, 0, 0]));
                "invariant"
            }
            "pump" => {
                assert_eq!(a["gain"], 1);
                "loop"
            }
            "small" => {
                assert_eq!(a["start"], "575");
                assert_eq!(a["ordinary_first"], 16);
                "stride"
            }
            _ => {
                assert_eq!(a["accelerated_first"], 6483);
                assert_eq!(a["ordinary_first"], 10573);
                "endpoint"
            }
        };
        if ["late", "resource", "five"].contains(&name) {
            assert_eq!(cli(&["orbits", &q, "--check", file], 0).stdout, out.stdout);
        }
        v["answer"][key] = Value::from(false);
        fs::write(file, v.to_string()).unwrap();
        cli(
            &[
                "orbits",
                &q,
                "--check",
                file,
                "--emit",
                lean.to_str().unwrap(),
            ],
            1,
        );
        assert!(!lean.exists());
    }
    let mut v: Value =
        serde_json::from_slice(&cli(&["orbits", "examples/orbits/escape.json"], 0).stdout).unwrap();
    v["provenance"]["axioms"]["Synthesized.strict"] = serde_json::json!([]);
    fs::write(file, v.to_string()).unwrap();
    cli(
        &[
            "orbits",
            "examples/orbits/escape.json",
            "--check",
            file,
            "--emit",
            lean.to_str().unwrap(),
        ],
        1,
    );
    assert!(!lean.exists());
}

#[test]
fn repetition_at_the_word_limit_is_checked_without_unrolling() {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("long.json");
    let q = serde_json::json!({"mul":3,"add":1,"word":"OE".repeat(64),"at":"1"});
    fs::write(&path, q.to_string()).unwrap();
    let out = cli(&["orbits", path.to_str().unwrap()], 0);
    let v: Value = serde_json::from_slice(&out.stdout).unwrap();
    assert_eq!(v["answer"]["max_copies"], "infinite");
}

#[test]
fn matched_designs_replay_and_refuse_tampering() {
    let dir = tempfile::tempdir().unwrap();
    let proof = dir.path().join("Pair.lean");
    let file = dir.path().join("report.json");
    let path = proof.to_str().unwrap();
    let report = file.to_str().unwrap();
    for (name, key, expected) in [
        ("count", "/values", serde_json::json!([0, 1, 2, 0, 2, 2])),
        (
            "promises",
            "/pairs",
            serde_json::json!([[0, 2], [1, 3], [3, 5]]),
        ),
        ("transfer", "/late/ordinary_first", serde_json::json!(96)),
        (
            "survivors",
            "/late/accelerated_first",
            serde_json::json!(12977),
        ),
    ] {
        let input = format!("examples/relate/{name}.json");
        let out = cli(&["relate", &input], 0);
        let mut b: Value = serde_json::from_slice(&out.stdout).unwrap();
        assert_eq!(b["answer"].pointer(key), Some(&expected));
        assert!(b["provenance"]["axioms"]["Matched.transfer"].is_array());
        *b["answer"].pointer_mut(key).unwrap() = Value::Null;
        fs::write(&file, b.to_string()).unwrap();
        let args = ["relate", &input, "--check", report, "--emit", path];
        cli(&args, 1);
        assert!(!proof.exists());
        if name == "transfer" {
            *b["answer"].pointer_mut(key).unwrap() = expected;
            b["provenance"]["axioms"]["Matched.transfer"] = Value::Null;
            fs::write(&file, b.to_string()).unwrap();
            cli(&args, 1);
            assert!(!proof.exists());
            fs::write(&file, &out.stdout).unwrap();
            assert_eq!(cli(&args, 0).stdout, out.stdout);
            let source = fs::read_to_string(path).unwrap();
            assert!(source.contains("theorem neighbors"));
            cli(&args, 1);
            assert_eq!(fs::read_to_string(path).unwrap(), source);
            fs::remove_file(&proof).unwrap();
        }
    }
}

#[test]
fn history_replay_and_refusal() {
    let dir = tempfile::tempdir().unwrap();
    let report = dir.path().join("report.json");
    let source = dir.path().join("Generated.lean");
    let path = report.to_str().unwrap();
    let proof = source.to_str().unwrap();
    let tower = "examples/history/tower.json";
    let out = cli(&["history", tower], 0);
    let mut record: Value = serde_json::from_slice(&out.stdout).unwrap();
    assert_eq!(record["answer"]["residue"], "609");
    assert_eq!(record["answer"]["period"], "4096");
    fs::write(&report, &out.stdout).unwrap();
    assert_eq!(
        out.stdout,
        cli(&["history", tower, "--check", path], 0).stdout
    );
    record["answer"]["period"] = "2048".into();
    fs::write(&report, record.to_string()).unwrap();
    cli(&["history", tower, "--check", path, "--emit", proof], 1);
    assert!(!source.exists());
    let out = cli(
        &["history", "examples/history/complete.json", "--emit", proof],
        0,
    );
    let record: Value = serde_json::from_slice(&out.stdout).unwrap();
    assert_eq!(record["answer"]["base"], "27");
    assert_eq!(record["answer"]["endpoint"], "445");
    assert!(record["provenance"]["axioms"]["Designed.converges"].is_array());
    assert!(
        fs::read_to_string(source)
            .unwrap()
            .contains("theorem sufficient")
    );
}
