use super::*;
use sha2::{Digest, Sha256};

#[test]
fn failed_combination_replays_original_batches() -> Result<()> {
    let mut worker = Worker::default();
    for suite in 0..2 {
        let p = j!({"where":["square",9],"ask":"count"});
        let mut case = verify::prepare(&p, generate::propose(&p)?, Judgment::All, suite)?;
        if suite == 1 {
            case.code += "theorem not_valid : False := True.intro\n";
        }
        worker.results.push((
            suite,
            j!({"roles":["count"],"expect":[{"count":2,"refute":[]}],"rows":[["unverified"]]}),
        ));
        worker.enqueue(Batch {
            entries: vec![Entry {
                suite,
                row: 0,
                col: 0,
                p,
            }],
            bytes: case.code.len(),
            volume: 1,
            cost: 1,
            cases: vec![case],
            ends: vec![],
        });
    }
    assert_eq!(worker.batch.ends, [1, 2]);
    worker.flush();
    assert_eq!(worker.results[0].1["rows"][0][0], "answer");
    assert_eq!(worker.results[1].1["rows"][0][0], "unverified");
    Ok(())
}

#[test]
fn costly_checks_get_their_own_replay() -> Result<()> {
    let mut worker = Worker::default();
    for (suite, cost) in [(0, RUN), (1, 1)] {
        let p = j!({"where":["square",9],"ask":"count"});
        let case = verify::prepare(&p, generate::propose(&p)?, Judgment::All, suite)?;
        worker.results.push((
            suite,
            j!({"roles":["count"],"expect":[{"count":2,"refute":[]}],"rows":[["unverified"]]}),
        ));
        worker.enqueue(Batch {
            entries: vec![Entry {
                suite,
                row: 0,
                col: 0,
                p,
            }],
            bytes: case.code.len(),
            volume: 1,
            cost,
            cases: vec![case],
            ends: vec![],
        });
    }
    // The second check does not fit beside the first, so the first ran alone.
    assert_eq!(worker.results[0].1["rows"][0][0], "answer");
    assert_eq!(worker.batch.ends, [1]);
    worker.flush();
    assert_eq!(worker.results[1].1["rows"][0][0], "answer");
    Ok(())
}

// Like the workload, the register is a collection of separate inputs.
// Use the strict decoder without imposing the single-problem file limit.
fn published_results() -> Result<V> {
    wire::decode(&fs::read_to_string(
        replay::root().join("standard/results.json"),
    )?)
}

// Keep the original edition-one fingerprints, including ASCII escaping.
fn digest(v: &V) -> String {
    let mut text = String::new();
    for c in canonical(v.clone()).chars() {
        if c.is_ascii() {
            text.push(c);
        } else {
            for unit in c.encode_utf16(&mut [0; 2]) {
                text += &format!("\\u{unit:04x}");
            }
        }
    }
    format!("{:x}", Sha256::digest(text))
}

#[test]
fn frozen_editions_and_current_denominator() -> Result<()> {
    let catalog = read("standard/catalog.json")?;
    let data = workload()?;
    let mut original = catalog.clone();
    original["edition"] = j!(1);
    assert_eq!(
        digest(&original),
        "211b7e47f519d7c7d8bf13a97b91dae7e219dcd93c0c76c5c1c67e9bd352dc2a"
    );
    assert_eq!(
        digest(&j!(&array(&data)?[..22])),
        "429559b7a0c8b4c9bd1aa9e012dfb5a2523c06ab13cdd1e11e1dd46c84fba058"
    );
    let suites = array(&data)?;
    validate(&catalog, suites)?;
    let count: usize = suites
        .iter()
        .map(|s| indices(s).unwrap().len() * roles(s).unwrap().len())
        .sum();
    assert_eq!(count, 4596);
    assert_eq!(suites.len(), 448);
    let report = published_results()?;
    let baseline: Vec<_> = suites[..72]
        .iter()
        .map(|s| &report["benchmarks"][s["id"].as_str().unwrap()])
        .collect();
    assert_eq!(
        tally(&baseline),
        j!({"attempts":457,"generated":457,"proposed":457,"certified":457,"matched":457,"refutations":94})
    );
    original["edition"] = j!(2);
    assert_eq!(
        (digest(&original), digest(&j!(&suites[..27]))),
        (
            "7f5db644dc6f8ddca61d723312297e55d48f805d8f9ffbf4e290109528949300".into(),
            "e1bf668d174564b84a88cca59c2e786112dcc01c8bf9244a0d0f7fa01ec24f39".into()
        )
    );
    original["edition"] = j!(3);
    assert_eq!(
        (digest(&original), digest(&j!(&suites[..33]))),
        (
            "f8af67b0c68ad541959b08169ff44d10971322c94b607d674c02b6a70d2b3a88".into(),
            "f3e03f3f19eb4d4eee307416654362c52dd12bee08c88c21384fd3cc6ccdc93c".into()
        )
    );
    original["edition"] = j!(4);
    assert_eq!(
        (digest(&original), digest(&j!(&suites[..41]))),
        (
            "0938e9004f09a81164ecd1f237ca400b8ae910de86748b64c2f78cabbf6d4748".into(),
            "1a9c17ebeeebda5d90bcf69e1a6f8b3d2447f2e8317df5885dcf4f2c691b7da3".into()
        )
    );
    original["edition"] = j!(5);
    assert_eq!(
        (digest(&original), digest(&j!(&suites[..51]))),
        (
            "7a51af996ed19ab32bf9c4e1efbecb6e01e0ecb82b60c6e5e2f2570cd2a5f14d".into(),
            "dffa1ed3e37d0ed761424b5f5fa5d2e87355bb49e0ae6827d2c81d8f67e9d8c8".into()
        )
    );
    original["edition"] = j!(6);
    assert_eq!(
        (digest(&original), digest(&j!(&suites[..62]))),
        (
            "f593b77079023a5d16b19ade6513a8acb72e98e22f76783df95f1efb2ff1ce62".into(),
            "e54712a12910c490761e811c37e97234294203c81de3223bb8885d4f2e8a450d".into()
        )
    );
    original["edition"] = j!(7);
    assert_eq!(
        (digest(&original), digest(&j!(&suites[..72]))),
        (
            "3c5a08f92a0384b61c633cf41df668b7af9c90620a821c5164df09424d38d3f4".into(),
            "e36130a8c1b8e08fe7467bab1994d19027640df579db52984f2d7173942c6aa2".into()
        )
    );
    original["edition"] = j!(8);
    assert_eq!(
        (digest(&original), digest(&j!(&suites[..78]))),
        (
            "c3aaab27f4f32c507ee805ebc39799ddf44d12ed0c061e9f504df66c5ce1b64a".into(),
            "fb13844bd1cc9fdefcf498e5fc336e4a02e46545f7127a765cb7f5d131121b6d".into()
        )
    );
    original["edition"] = j!(9);
    assert_eq!(
        (digest(&original), digest(&j!(&suites[..85]))),
        (
            "0d8d920414df0aab5871b6f7627c42fa9ffd3eb235bf5fa6dbb4f882804fb2bb".into(),
            "3c375078c6d82766bf2fd6952a93cb8393a5aae9aceb743cf4ba8df687e6decc".into()
        )
    );
    let previous: Vec<_> = suites[..85]
        .iter()
        .map(|s| &report["benchmarks"][s["id"].as_str().unwrap()])
        .collect();
    assert_eq!(
        tally(&previous),
        j!({"attempts":645,"generated":645,"proposed":645,"certified":645,"matched":645,"refutations":137})
    );
    original["edition"] = j!(10);
    assert_eq!(
        (digest(&original), digest(&j!(&suites[..90]))),
        (
            "c473a02345b37fde1cdb0b81822c149e16fff60bf437b345a042bdc5bdc64c4a".into(),
            "f1a57217eee8f02617a7961978e91f1318d0bfeb555348e651f5d45368b2fd2c".into()
        )
    );
    let previous: Vec<_> = suites[..90]
        .iter()
        .map(|s| &report["benchmarks"][s["id"].as_str().unwrap()])
        .collect();
    assert_eq!(
        tally(&previous),
        j!({"attempts":723,"generated":723,"proposed":723,"certified":723,"matched":723,"refutations":159})
    );
    original["edition"] = j!(11);
    assert_eq!(
        (digest(&original), digest(&j!(&suites[..95]))),
        (
            "97ff8e103cc8a1fd2157dd18ffbc9efb164202ed38a110fae919956cf7425ca6".into(),
            "701f47aa5b0741765e92ed124cdd552cb7adc412cbd8fbdda47ff364783d1d1c".into()
        )
    );
    let previous: Vec<_> = suites[..95]
        .iter()
        .map(|s| &report["benchmarks"][s["id"].as_str().unwrap()])
        .collect();
    assert_eq!(
        tally(&previous),
        j!({"attempts":800,"generated":800,"proposed":800,"certified":800,"matched":800,"refutations":174})
    );
    original["edition"] = j!(12);
    assert_eq!(
        (digest(&original), digest(&j!(&suites[..101]))),
        (
            "68db28946d801aada9c2b4e4f6dc3935015f5fdcc4de26ac83910a66d3a4e761".into(),
            "7d14856248cd33909322f7b1bb151b57249fd69df70780900d0fa248efce6006".into()
        )
    );
    let previous: Vec<_> = suites[..101]
        .iter()
        .map(|s| &report["benchmarks"][s["id"].as_str().unwrap()])
        .collect();
    assert_eq!(
        tally(&previous),
        j!({"attempts":891,"generated":891,"proposed":891,"certified":891,"matched":891,"refutations":197})
    );
    original["edition"] = j!(13);
    assert_eq!(
        (digest(&original), digest(&j!(&suites[..107]))),
        (
            "3afe4981d6ce493104e419d3d962db47cfdcfbe1075b0e22d08969f17b4abde9".into(),
            "bb0fcd0cee8a9e28b7e971080d66340a4b41719227293b6022f8bc16fe710ced".into()
        )
    );
    let previous: Vec<_> = suites[..107]
        .iter()
        .map(|s| &report["benchmarks"][s["id"].as_str().unwrap()])
        .collect();
    assert_eq!(
        tally(&previous),
        j!({"attempts":969,"generated":969,"proposed":969,"certified":969,"matched":969,"refutations":214})
    );
    original["edition"] = j!(14);
    assert_eq!(
        (digest(&original), digest(&j!(&suites[..113]))),
        (
            "981e5b6013d7a8c58c1763568c1387d95497bcfaccb38355806c78cc0f997cc6".into(),
            "d25f11ae3f15d18d4d40b70122dfac4ab9ad98c537c62f742831666cdf926de9".into()
        )
    );
    let previous: Vec<_> = suites[..113]
        .iter()
        .map(|s| &report["benchmarks"][s["id"].as_str().unwrap()])
        .collect();
    assert_eq!(
        tally(&previous),
        j!({"attempts":1054,"generated":1054,"proposed":1054,"certified":1054,"matched":1054,"refutations":233})
    );
    original["edition"] = j!(15);
    assert_eq!(
        (digest(&original), digest(&j!(&suites[..120]))),
        (
            "3264107f69b44edb8b4d443219490f554609c09001c68c5b062df41602fc4f55".into(),
            "b3677c26428448195d0e576e49199aa67cd4a3b18f1c734e270a1e00b528cb5d".into()
        )
    );
    let previous: Vec<_> = suites[..120]
        .iter()
        .map(|s| &report["benchmarks"][s["id"].as_str().unwrap()])
        .collect();
    assert_eq!(
        tally(&previous),
        j!({"attempts":1144,"generated":1144,"proposed":1144,"certified":1144,"matched":1144,"refutations":251})
    );
    original["edition"] = j!(16);
    assert_eq!(
        (digest(&original), digest(&j!(&suites[..126]))),
        (
            "70fa2cab5a6ed2bde6b2992f8c4d252d42af324852d95f8a0e99568f922890c6".into(),
            "cb796130fcc19e9ba37c8fd24031b7a6da88380035deb3ca57850fe8baa6fa2a".into()
        )
    );
    let previous: Vec<_> = suites[..126]
        .iter()
        .map(|s| &report["benchmarks"][s["id"].as_str().unwrap()])
        .collect();
    assert_eq!(
        tally(&previous),
        j!({"attempts":1213,"generated":1213,"proposed":1213,"certified":1213,"matched":1213,"refutations":266})
    );
    original["edition"] = j!(17);
    assert_eq!(
        (digest(&original), digest(&j!(&suites[..186]))),
        (
            "de9124d8fde77a6a6d1eb6e82542fb7618da8256c5fa5ff6c0ee1ebc866d78ec".into(),
            "e0d272489973d9cc339d6bb37aad7effc9d77431f332eca3fe3b4128052c9949".into()
        )
    );
    let previous: Vec<_> = suites[..186]
        .iter()
        .map(|s| &report["benchmarks"][s["id"].as_str().unwrap()])
        .collect();
    assert_eq!(
        tally(&previous),
        j!({"attempts":1833,"generated":1833,"proposed":1833,"certified":1833,"matched":1833,"refutations":385})
    );
    original["edition"] = j!(18);
    assert_eq!(
        (digest(&original), digest(&j!(&suites[..246]))),
        (
            "e8b92a3452326e35aa42d0b820d77291ec6485a38f39216f440343959d67c6a2".into(),
            "c991609f8329a97187cd46542c9d4740950d93a749d1188cf3dd2f0089371b94".into()
        )
    );
    let previous: Vec<_> = suites[..246]
        .iter()
        .map(|s| &report["benchmarks"][s["id"].as_str().unwrap()])
        .collect();
    assert_eq!(
        tally(&previous),
        j!({"attempts":2418,"generated":2418,"proposed":2418,"certified":2418,"matched":2418,"refutations":502})
    );
    original["edition"] = j!(19);
    assert_eq!(
        (digest(&original), digest(&j!(&suites[..306]))),
        (
            "6d29d2a9d0bec6f2b092a0ccfeb70f440efe5de180cc33e086ca6fb1b7cb6bf8".into(),
            "5835099310faa54cfad883b421d971f9dc2725bf460651758a06a64bcdfbd4b4".into()
        )
    );
    let previous: Vec<_> = suites[..306]
        .iter()
        .map(|s| &report["benchmarks"][s["id"].as_str().unwrap()])
        .collect();
    assert_eq!(
        tally(&previous),
        j!({"attempts":3041,"generated":3041,"proposed":3041,"certified":3041,"matched":3041,"refutations":633})
    );
    original["edition"] = j!(20);
    assert_eq!(
        (digest(&original), digest(&j!(&suites[..366]))),
        (
            "56d3820d8896ddfd3d4fbe3f2c6fe857a489f6aea061a87ed2c99454d0a3d213".into(),
            "5af0d9d7c8d04edbfcaf826e0f5bb840de8f56ee9bd26d655bdc1ff2152249d5".into()
        )
    );
    let previous: Vec<_> = suites[..366]
        .iter()
        .map(|s| &report["benchmarks"][s["id"].as_str().unwrap()])
        .collect();
    assert_eq!(
        tally(&previous),
        j!({"attempts":3648,"generated":3648,"proposed":3648,"certified":3648,"matched":3648,"refutations":764})
    );
    original["edition"] = j!(21);
    assert_eq!(
        (digest(&original), digest(&j!(&suites[..408]))),
        (
            "3ae68e5366357538b89a4f3237c4516841caa1f71e675d194738b88762ad15a6".into(),
            "63e28e22c880f53fb86118933e3fa5700b56822e672e8be82ccccff5fc50eb79".into()
        )
    );
    let previous: Vec<_> = suites[..408]
        .iter()
        .map(|s| &report["benchmarks"][s["id"].as_str().unwrap()])
        .collect();
    assert_eq!(
        tally(&previous),
        j!({"attempts":4069,"generated":4069,"proposed":4069,"certified":4069,"matched":4069,"refutations":858})
    );
    original["edition"] = j!(22);
    assert_eq!(
        (digest(&original), digest(&j!(&suites[..422]))),
        (
            "5be636ec1c519ab8830076b948bef322424380d16b8d4265222d7aa92ca5ed90".into(),
            "7cd1ce17f1c1426ddcd8292bed7cceae91fa52ab1b6071b26bd46a4385bab2aa".into()
        )
    );
    let previous: Vec<_> = suites[..422]
        .iter()
        .map(|s| &report["benchmarks"][s["id"].as_str().unwrap()])
        .collect();
    assert_eq!(
        tally(&previous),
        j!({"attempts":4167,"generated":4167,"proposed":4167,"certified":4167,"matched":4167,"refutations":870})
    );
    assert_eq!(
        (digest(&catalog), digest(&data)),
        (
            "34d42bba05d9d4911a1ed3ba103cdcb44551be9c0b59c53eb7216d5dcc51421c".into(),
            "e3924310062d5c7cff298a11a645b2c3ccf280e57a0bcced16145fcb7683b291".into()
        )
    );
    let s = &suites[0];
    let mut oversized = s.clone();
    oversized["scope"] = j!("x".repeat(limits::BYTES));
    assert!(validate(&catalog, &[oversized]).is_err());
    let mut renamed = s.clone();
    renamed["id"] = j!("renamed");
    assert!(validate(&catalog, &[s.clone(), renamed]).is_err());
    for (key, bad) in [
        ("family", j!("unknown")),
        ("expect", j!([])),
        ("tier", j!("missing")),
    ] {
        let mut v = s.clone();
        v[key] = bad;
        assert!(validate(&catalog, &[v]).is_err());
    }
    let mut v = s.clone();
    v["expect"][0]["count"] = j!(true);
    assert!(validate(&catalog, &[v]).is_err());
    let mut v = s.clone();
    v["template"]["parameters"]["n"] = j!([1, 1, 1]);
    assert!(validate(&catalog, &[v]).is_err());
    let mut v = s.clone();
    v["template"]["questions"].as_array_mut().unwrap().pop();
    assert!(validate(&catalog, &[v]).is_err());
    let wide = suites.iter().find(|s| s["id"] == "wide").unwrap();
    assert_eq!(
        public_questions(wide, &value(10i128.pow(30)))?[0]["where"][2][2],
        value(10i128.pow(30))
    );
    Ok(())
}

#[test]
fn published_table_matches_workload_and_results() -> Result<()> {
    let catalog = read("standard/catalog.json")?;
    let data = workload()?;
    let snapshot = published_results()?;
    // Each catalog entry must retain both checked contracts. A matching
    // operational tally alone cannot detect a lost family-level proof.
    let proofs = &snapshot["proofs"];
    let (mut names, mut pairs) = (Set::new(), Set::new());
    for group in obj(&catalog["domains"])?.values() {
        for family in obj(group)?.keys() {
            assert_eq!(snapshot["levels"][family], 5, "{family}");
            let listed = array(&proofs["targets"][family])?;
            assert!(!listed.is_empty(), "{family}");
            for pair in listed.chunks(2) {
                assert_eq!(pair.len(), 2, "{family}");
                for (name, role) in pair.iter().zip([".complete", ".composable"]) {
                    let name = string(name)?;
                    assert!(name.ends_with(role), "{name}");
                    array(&proofs["axioms"][name])?;
                    names.insert(name);
                }
                assert!(pairs.insert((family, string(&pair[0])?)), "{family}");
            }
        }
    }
    // One proof serves both families of differential equations.
    assert_eq!((names.len(), pairs.len()), (138, 70));
    assert_eq!(obj(&proofs["axioms"])?.len(), names.len());
    let scopes = read("standard/scopes.json")?;
    let table = report::render(&catalog, &scopes, array(&data)?, &snapshot)?;
    assert_eq!(
        table,
        fs::read_to_string(replay::root().join("docs/coverage.md"))?
    );
    Ok(())
}

// A level says how strong the evidence is. The scopes say how much of each
// target it covers, so a broad name can never stand for a narrower proof.
#[test]
fn every_family_states_its_proof_and_its_gaps() -> Result<()> {
    let catalog = read("standard/catalog.json")?;
    let scopes = read("standard/scopes.json")?;
    let snapshot = published_results()?;
    let mut families = vec![];
    for group in obj(&catalog["domains"])?.values() {
        families.extend(obj(group)?.keys().map(String::as_str));
    }
    fields(&scopes, &families)?;
    let mut whole = vec![];
    for family in families {
        let scope = &scopes[family];
        let mut expected = vec!["proved", "claim", "missing"];
        if has(scope, "limit") {
            expected.push("limit");
        }
        fields(scope, &expected)?;
        for key in &expected {
            let values = match *key {
                "missing" => array(&scope[key])?.to_vec(),
                "proved" => obj(&scope[key])?.values().cloned().collect(),
                _ => vec![scope[key].clone()],
            };
            for v in &values {
                assert!(!string(v)?.trim().is_empty(), "{family}: empty {key}");
            }
        }
        // The linked files must contain exactly the theorems that the register
        // replays, one module in each.
        let mut modules = Set::new();
        for theorem in array(&snapshot["proofs"]["targets"][family])? {
            let module = string(theorem)?.split('.').nth(1);
            modules.insert(module.context("theorem without a module")?);
        }
        for file in obj(&scope["proved"])?.keys() {
            let source = fs::read_to_string(replay::root().join(file))?;
            let found = modules.iter().copied().find(|module| {
                source.lines().any(|line| {
                    line == format!("namespace {module}")
                        || line == format!("namespace Problema.Standard.{module}")
                })
            });
            let module = found.with_context(|| format!("{family}: no theorem in {file}"))?;
            modules.remove(module);
        }
        assert!(modules.is_empty(), "{family}: no file for {modules:?}");
        if array(&scope["missing"])?.is_empty() {
            whole.push(family);
        }
    }
    // Moving a family into this list claims its entire target. Do it only with
    // the theorem that closes its last gap.
    assert_eq!(
        whole,
        [
            "integer-bands",
            "integer-unions",
            "integer-squares",
            "integer-quadratics",
            "integer-powers",
            "finite-products",
            "finite-sets",
            "finite-permutations",
            "integer-lines",
            "rational-values",
            "graph-colorings",
            "graph-paths",
            "graph-flows",
            "logic-entailment",
        ]
    );
    Ok(())
}

#[test]
fn cumulative_and_nonvacuous_grades() -> Result<()> {
    let snapshot = published_results()?;
    assert_eq!(obj(&snapshot["levels"])?.len(), 66);
    let tests = &snapshot["benchmarks"];
    assert_eq!(tests["roots"]["form"], tests["large-square"]["form"]);
    assert_ne!(tests["bounds"]["form"], tests["translated"]["form"]);
    let mut core = tests["roots"].clone();
    let (edge, scale) = (&tests["neighbors"], &tests["large-square"]);
    assert_eq!(maturity(&[]), None);
    let mut unsolved = tests["triangle"].clone();
    assert_eq!(maturity(&[&unsolved]), Some(1));
    unsolved["rows"][0][0] = j!("search");
    assert_eq!(maturity(&[&unsolved]), Some(0));
    assert_eq!(maturity(&[scale; 100]), Some(1));
    assert_eq!(maturity(&[&core, edge]), Some(2));
    assert_eq!(maturity(&[&core, edge, scale]), Some(3));
    core["rows"][2][7] = j!("answer");
    assert_eq!(maturity(&[&core, edge, scale]), Some(2));
    core["proof"] = j!("timeout");
    assert_eq!(maturity(&[&core, edge, scale]), Some(1));
    assert!(!qualified(&core));
    let mut probe = tests["triangle"].clone();
    assert!(qualified(&probe));
    for failure in [
        "timeout",
        "unverified",
        "search-timeout",
        "input-unverified",
        "mismatch",
        "wrong-input",
    ] {
        probe["rows"][0][0] = j!(failure);
        assert!(!qualified(&probe));
        assert_eq!(tally(&[&probe])["attempts"], 1);
        assert_eq!(tally(&[&probe])["matched"], 0);
    }
    probe["rows"] = j!([]);
    assert!(!qualified(&probe));
    Ok(())
}

#[test]
fn require_exact_evidence_and_expected_count() {
    let p = j!({"ask":"count"});
    let oracle = j!({"count":1,"refute":[]});
    let mut b = j!({"problem":p,"coverage":{"status":"inhabited"},"answer":1,
    "provenance":{"axioms":{"faithful":[],"stated":[],"coverage":[],"coherent":[],"correct":[],
    "released":[]}}});
    assert_eq!(outcome(&b, &p, "count", &oracle), "answer");
    b["answer"] = j!(true);
    assert_eq!(outcome(&b, &p, "count", &oracle), "mismatch");
    b["answer"] = j!(1);
    // A check whose texts Lean did not read is not a published result.
    for target in ["stated", "released"] {
        let mut c = b.clone();
        c["provenance"]["axioms"]
            .as_object_mut()
            .unwrap()
            .shift_remove(target);
        assert_eq!(outcome(&c, &p, "count", &oracle), "unverified");
    }
}

#[test]
fn only_measured_families_advance() -> Result<()> {
    let mut levels = j!({"integer-bands":3,"integer-unions":3,"rational-values":3,"rational-ratios":3,"probability-events":3,"probability-moments":3,"statistics-regression":3,"statistics-estimation":3,"integer-lines":2,"integer-squares":null,"integer-quadratics":3,"integer-powers":3,"finite-products":3,"graph-colorings":3,"logic-entailment":3,"finite-sets":3,"finite-permutations":3,"graph-paths":3,"graph-flows":3});
    let added = [
        "statistics-inference",
        "sequence-sums",
        "geometry-coordinate",
        "linear-matrices",
        "polynomial-identities",
        "sequence-recurrences",
        "combinatorics-counting",
        "combinatorics-generating",
        "probability-distributions",
        "topology-spaces",
        "linear-systems",
        "linear-spaces",
        "linear-spectra",
        "polynomial-factors",
        "polynomial-roots",
        "combinatorics-symmetry",
        "topology-connectedness",
        "topology-equivalence",
        "logic-quantifiers",
        "geometry-solid",
        "integer-regions",
        "integer-quantifiers",
        "integer-divisibility",
        "integer-nonlinear-systems",
        "rational-equations",
        "polynomial-systems",
        "geometry-plane",
        "real-algebraic",
        "real-inequalities",
        "real-absolute",
        "trigonometry-triangles",
        "trigonometry-identities",
        "trigonometry-equations",
        "calculus-limits",
        "calculus-derivatives",
        "calculus-integrals",
        "sequence-convergence",
        "groups",
        "rings",
        "fields",
        "ode",
        "pde",
        "analysis-continuity",
        "analysis-compactness",
        "analysis-measure",
        "logic-induction",
        "logic-conjectures",
    ];
    for name in added {
        levels[name] = j!(3);
    }
    let evidence = discharge(&mut levels)?;
    for name in added {
        assert_eq!(levels[name], 5, "{name}");
    }
    assert_eq!(obj(&evidence["axioms"])?.len(), 138);
    let count = |family: &str| evidence["targets"][family].as_array().map(Vec::len);
    assert_eq!(
        [count("ode"), count("pde"), count("rings")],
        [Some(4), Some(4), Some(2)]
    );
    assert_eq!(levels["integer-powers"], 5);
    assert_eq!(levels["integer-quadratics"], 5);
    assert_eq!(levels["finite-sets"], 5);
    assert_eq!(levels["logic-entailment"], 5);
    assert_eq!(levels["integer-bands"], 5);
    assert_eq!(levels["integer-unions"], 5);
    assert_eq!(levels["rational-values"], 5);
    assert_eq!(levels["rational-ratios"], 5);
    assert_eq!(levels["probability-events"], 5);
    assert_eq!(levels["probability-moments"], 5);
    assert_eq!(levels["statistics-regression"], 5);
    assert_eq!(levels["statistics-estimation"], 5);
    assert_eq!(levels["integer-lines"], 2);
    assert_eq!(levels["graph-colorings"], 5);
    assert_eq!(levels["finite-permutations"], 5);
    assert_eq!(levels["graph-paths"], 5);
    assert_eq!(levels["graph-flows"], 5);
    assert!(levels["integer-squares"].is_null());
    Ok(())
}

#[test]
fn former_search_limits_require_certified_counts() -> Result<()> {
    let source = workload()?;
    let snapshot = published_results()?;
    for id in ["eight-symbols", "larger-assignments", "larger-acyclic"] {
        let suite = array(&source)?.iter().find(|s| s["id"] == id).unwrap();
        let p = public_questions(suite, &indices(suite)?[0])?.remove(0);
        assert_eq!(p, read(format!("examples/reformulation/{id}.json"))?);
        assert!(
            logic::propose_diagram(&p)
                .unwrap_err()
                .is::<logic::DiagramLimit>()
        );
        let b = generate::propose(&p)?;
        assert_eq!(b["validity"][0], "reformulate");
        assert_eq!(b["answer"], suite["expect"][0]["count"]);
        assert_eq!(snapshot["benchmarks"][id]["rows"], j!([["answer"]]));
    }
    Ok(())
}

/// Accept another valid answer to the same question: a different member, a
/// tied optimum, or the same complete listing in another form.
fn agrees(role: &str, ours: &V, theirs: &V, count: &V) -> bool {
    ours == theirs
        || match role {
            "one" => !ours.is_null() && !theirs.is_null(),
            // Numbers have one optimum. Only a choice of assignment can tie.
            "min" | "max" => ours.is_object() && theirs.is_object(),
            "all" => match (ours.as_array(), theirs.as_array()) {
                (Some(x), Some(y)) => x.len() == y.len() && x.iter().all(|v| y.contains(v)),
                (None, Some(y)) => count == y.len(),
                _ => count == "infinite",
            },
            _ => false,
        }
}

#[test]
fn agreement_accepts_other_witnesses_but_not_other_values() {
    let (one, two) = (j!({"x":1}), j!({"x":2}));
    assert!(agrees("one", &one, &two, &j!(2)));
    assert!(!agrees("one", &one, &V::Null, &j!(2)));
    assert!(agrees("max", &one, &two, &j!(2)));
    assert!(!agrees("max", &j!(1), &j!(2), &j!(2)));
    assert!(agrees("all", &j!([1, 2]), &j!([2, 1]), &j!(2)));
    assert!(!agrees("all", &j!([1, 2]), &j!([1, 3]), &j!(2)));
    assert!(!agrees("all", &j!({"root":0}), &j!([1]), &j!(2)));
    for role in ["count", "classify", "unique", "prove"] {
        assert!(!agrees(role, &j!(1), &j!(2), &j!(1)), "{role}");
    }
}

/// Start Nietslov and return a function that solves one question and replays
/// the certificate, or returns nothing if the question stays open.
pub(super) fn nietslov() -> Result<impl FnMut(&V) -> Result<Option<V>>> {
    use std::io::{BufRead, BufReader, Write};
    use std::process::{Command, Stdio};
    let tool = std::env::var_os("NIETSLOV").context("set NIETSLOV to its executable")?;
    let mut agent = Command::new(&tool)
        .args(["agent", "--jsonl"])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .spawn()?;
    let mut input = agent.stdin.take().unwrap();
    let mut lines = BufReader::new(agent.stdout.take().unwrap()).lines();
    let mut request = move |message: V| -> Result<V> {
        writeln!(input, "{message}")?;
        let line = lines.next().context("Nietslov closed its stream")??;
        let reply: V = serde_json::from_str(&line)?;
        ensure!(reply["ok"] == true, "Nietslov rejected a request: {reply}");
        Ok(reply["result"].clone())
    };
    Ok(move |p: &V| {
        let doc = manifest(p)?;
        request(j!({"operation":"compile_manifest","manifest":doc}))?;
        let found = request(j!({"operation":"manifest","manifest":doc}))?;
        if found["status"] == "unknown" {
            return Ok(None);
        }
        let replay = request(j!({"operation":"verify","verifier":"native","manifest":doc,
            "certificate":found["certificate"]}))?;
        ensure!(
            found["status"] == "found"
                && replay["valid"] == true
                && replay["binding"] == "against_input"
                && replay["answer"] == found["answer"],
            "unverified answer: {replay}"
        );
        manifest_answer(p, &replay["answer"]).map(Some)
    })
}

/// Nietslov is the consumer the manifests are written for. CI runs this test
/// against a pinned build. The coverage job certifies the same proposals, so
/// this one needs no Lean.
#[test]
#[ignore = "needs NIETSLOV, the path of a Nietslov executable"]
fn nietslov_reads_every_question_and_agrees_on_answers() -> Result<()> {
    let data = workload()?;
    let pending = std::sync::Mutex::new(array(&data)?.iter());
    let compare = || -> Result<(usize, usize)> {
        let mut solve = nietslov()?;
        let mut check = |p: &V, role: &str, e: &V| -> Result<bool> {
            let Some(theirs) = solve(p)? else {
                return Ok(false);
            };
            let ours = &generate::propose(p)?["answer"];
            ensure!(
                theirs.is_null() == array(&e["refute"])?.contains(&j!(role))
                    && agrees(role, ours, &theirs, &e["count"]),
                "Nietslov answers {theirs}, Problema {ours}"
            );
            Ok(true)
        };
        let (mut read, mut solved) = (0, 0);
        loop {
            let Some(s) = pending.lock().unwrap().next() else {
                return Ok((read, solved));
            };
            for (n, e) in indices(s)?.iter().zip(array(&s["expect"])?) {
                for (p, role) in public_questions(s, n)?.iter().zip(roles(s)?) {
                    read += 1;
                    solved += usize::from(
                        check(p, role, e).with_context(|| format!("{} n={n} {role}", s["id"]))?,
                    );
                }
            }
        }
    };
    let totals = pool(compare)?;
    let read: usize = totals.iter().map(|t| t.0).sum();
    let solved: usize = totals.iter().map(|t| t.1).sum();
    println!("Nietslov reads {read} published questions and solves {solved}");
    // Raise this floor when a newer pinned Nietslov solves more.
    ensure!(solved >= 3204, "Nietslov solves only {solved} questions");
    Ok(())
}
