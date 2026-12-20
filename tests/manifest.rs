use problema::{Value, family, manifest, read};
use serde_json::json;

#[test]
fn domains_predicates_and_goals_are_independent() {
    let rows = family::manifests(&read("examples/split.json").unwrap()).unwrap();
    assert_eq!(rows.len(), 24);
    for (row, n) in rows.as_chunks::<8>().0.iter().zip([0, 5, 10]) {
        let goals = json!([
            {"one":"all"}, {"unique":"all"}, {"solve":"all"}, {"count":"all"},
            {"minimizer":"max(x,y)"}, {"maximizer":"(x*y)"}, {"classify":"all"},
            {"prove":"x<=y"}
        ]);
        for (i, d) in row.iter().enumerate() {
            assert_eq!(
                d,
                &json!({
                    "version":1,"unknowns":{"x":format!("0..{n}"),"y":format!("0..{n}")},
                    "constraints":[format!("(x+y)={n}")],"goal":goals[i]
                })
            );
        }
    }
}

#[test]
fn scalar_domains_and_partial_operations() {
    assert_eq!(
        manifest(&read("examples/roots.json").unwrap()).unwrap(),
        json!({
            "version":1,"unknowns":{"x":"integer"},"constraints":["x^2=9"],"goal":{"solve":"all"}
        })
    );
    let export = |rule| manifest(&json!({"where":rule,"ask":"prove-le","bound":-1})).unwrap();
    let shifted = export(json!(["move", 3, ["reflect", ["le", 2, 4]]]));
    assert_eq!(shifted["constraints"], json!(["(2*(0-(x-3)))<=4"]));
    assert_eq!(shifted["goal"], json!({"prove":"x<=(-1)"}));
    assert_eq!(
        export(json!(["power", -3, 0]))["constraints"],
        json!(["(x^3*0)=1"])
    );
    let values = json!(["values", ["div", 1, 0], ["div", 1, 2], ["div", 2, 4]]);
    let d = manifest(&json!({"where":values,"ask":"count"})).unwrap();
    assert_eq!(d["unknowns"]["x"], "rational");
    assert_eq!(d["constraints"], json!([["in", ["var", "x"], values]]));
}

#[test]
fn preserve_labels_unused_coordinates_and_weight_bindings() {
    let p =
        json!({"domains":{"x":[],"λ":["x","a=b"]},"where":["eq",["var","λ"],"x"],"ask":"count"});
    let d = manifest(&p).unwrap();
    assert_eq!(d["unknowns"], p["domains"]);
    assert_eq!(d["constraints"][0], p["where"]);
    let p = json!({"booleans":["z","a"],"where":false,"ask":"min","cost":["weights",-2,3]});
    let d = manifest(&p).unwrap();
    assert_eq!(d["constraints"], json!([false]));
    assert_eq!(
        d["goal"]["minimizer"],
        json!(["weights", ["z", -2], ["a", 3]])
    );
    let d = &family::manifests(&read("examples/flows.json").unwrap()).unwrap()[4];
    assert_eq!(d["given"]["E"], json!(["a", "b", "c"]));
    assert_eq!(d["unknowns"]["f"], json!({"type":"set","over":["E"]}));
    assert_eq!(
        d["goal"]["minimizer"],
        json!(["weights", ["f", ["cells", 2, 3, -1]]])
    );
}

#[test]
fn every_concrete_question_exports_without_solution_material() {
    let suites: Value = serde_json::from_str(include_str!("../standard/benchmarks.json")).unwrap();
    for suite in suites.as_array().unwrap() {
        let template = &suite["template"];
        let questions = family::expand(template).unwrap();
        let docs = family::manifests(template).unwrap();
        assert_eq!(questions.len(), docs.len());
        for (p, d) in questions.iter().zip(docs) {
            assert_eq!(d, manifest(p).unwrap());
            assert_eq!(d["version"], 1);
            assert!(d["unknowns"].is_object() && d["constraints"].is_array());
            assert_eq!(d["goal"].as_object().unwrap().len(), 1);
            assert!(d.as_object().unwrap().keys().all(|k| matches!(
                k.as_str(),
                "version" | "given" | "unknowns" | "constraints" | "goal"
            )));
        }
    }
}
