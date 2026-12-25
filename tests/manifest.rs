use problema::{Value, family, manifest, manifest_answer, manifest_parts, read};
use serde_json::json;

#[test]
fn separate_feasibility_uniqueness_and_claims() {
    let rows = family::manifests(&read("examples/split.json").unwrap()).unwrap();
    assert_eq!(rows.len(), 24);
    for (row, n) in rows.as_chunks::<8>().0.iter().zip([0, 5, 10]) {
        assert_eq!(row[0]["goal"], json!({"minimizer":"0"}));
        assert_eq!(row[1]["goal"], json!({"maximizer":"(lx-rx)^2+(ly-ry)^2"}));
        assert_eq!(
            row[1]["constraints"],
            json!([format!("(lx+ly)={n}"), format!("(rx+ry)={n}")])
        );
        assert!(row[2]["goal"]["sum"].is_string());
        assert_eq!(
            row[3],
            json!({"version":1,"unknowns":{"x":format!("0..{n}"),"y":format!("0..{n}")},"constraints":[format!("(x+y)={n}")],"goal":{"count":"all"}})
        );
        assert_eq!(row[4]["goal"], json!({"minimizer":"max(x,y)"}));
        assert_eq!(row[5]["goal"], json!({"maximizer":"(x*y)"}));
        assert_eq!(row[6], row[3]);
        assert_eq!(row[7]["constraints"], json!([format!("(x+y)={n}"), "x>y"]));
    }
}

fn mask(p: &Value, n: u64) -> Value {
    manifest_answer(p, &json!({"kind":"value","value":n.to_string()})).unwrap()
}

#[test]
fn complete_integer_sets_and_unbounded_cells() {
    let roots = read("examples/roots.json").unwrap();
    let d = manifest(&roots).unwrap();
    assert_eq!(d["unknowns"]["x"], "-3..3");
    assert_eq!(d["constraints"][0], "x^2=9");
    assert_eq!(mask(&roots, 65), json!(["set", -3, 3]));
    assert!(manifest_answer(&roots, &json!({"kind":"value","value":"128"})).is_err());
    let mut p = json!({"where":["move",3,["reflect",["le",2,4]]],"ask":"count"});
    assert_eq!(mask(&p, 2), "infinite");
    p["ask"] = json!("min");
    assert_eq!(mask(&p, 2), 1);
    p["ask"] = json!("max");
    assert!(mask(&p, 2).is_null());
    let line = json!({"integers":["x","y"],"where":["eq",["add",["mul",4,["var","x"]],["mul",6,["var","y"]]],8],"ask":"all"});
    assert_eq!(
        mask(&line, 4096),
        json!({"origin":{"x":2,"y":0},"step":{"x":3,"y":-2},"lower":null,"upper":null})
    );
    let open = json!({"integers":["x","y"],"where":["ge",["var","y"],0],"ask":"count"});
    assert!(manifest(&open).is_err());
}

#[test]
fn original_coordinates_survive_encoding() {
    let p = json!({"domains":{"a":[false,true],"λ":["a=b","x"]},"where":["table",[["var","λ"],["var","a"]],[["x",false],["a=b",true]]],"ask":"all"});
    let d = manifest(&p).unwrap();
    assert_eq!(d["unknowns"], json!({"a":[0,1],"v1":[0,1]}));
    assert_eq!(
        mask(&p, 6),
        json!([{"a":false,"λ":"x"},{"a":true,"λ":"a=b"}])
    );
    let p = json!({"booleans":["z","a"],"where":["var","z"],"ask":"min","cost":["weights",-2,3]});
    let d = manifest(&p).unwrap();
    assert_eq!(d["goal"]["minimizer"], "(-2)*b0+(3)*b1");
    assert_eq!(
        manifest_answer(
            &p,
            &json!({"kind":"extremum","example":{"b0":"1","b1":"0"}})
        )
        .unwrap(),
        json!({"z":true,"a":false})
    );
    let f = read("examples/flows.json").unwrap();
    let p = &family::expand(&f).unwrap()[20];
    assert_eq!(
        manifest(p).unwrap()["goal"]["minimizer"],
        "(2)*b0+(3)*b1+(1)*b2"
    );
    assert_eq!(
        manifest_answer(
            p,
            &json!({"kind":"extremum","example":{"b0":"0","b1":"0","b2":"1"}})
        )
        .unwrap(),
        json!({"f":["c"]})
    );
}

#[test]
fn decoded_listings_use_the_certified_form() {
    // Neighbouring cells are one run, as in the published overlap-count suite.
    let union = json!({"where":["or",["and",["le",-1,0],["le",1,4]],
        ["move",4,["and",["le",-1,0],["le",1,3]]]],"ask":"all"});
    assert_eq!(mask(&union, 14), json!(["span", 0, 7]));
    assert_eq!(mask(&union, 6), json!(["span", 0, 4]));
    // Equations list points, as in the published separated-roots suite.
    let parse = |s: &str| serde_json::from_str::<Value>(s).unwrap();
    let roots =
        parse(r#"{"where":["quadratic",1,-1000000000000000000000000000000,0],"ask":"all"}"#);
    assert_eq!(
        mask(&roots, 6),
        parse(r#"["set",0,1000000000000000000000000000000]"#)
    );
}

#[test]
fn partial_terms_repetitions_and_failed_promises() {
    let mut p = json!({"where":["values",["div",0,0],["div",1,2],["div",2,4]],"ask":"unique"});
    let d = manifest(&p).unwrap();
    assert_eq!(d["constraints"], json!(["(x*2-1)*(x*4-2)=0"]));
    let image = json!({"kind":"image","values":["1/2"]});
    assert_eq!(manifest_answer(&p, &image).unwrap(), json!([1, 2]));
    assert!(manifest_answer(&p, &Value::Null).is_err());
    p["ask"] = json!("prove-le");
    p["bound"] = json!(["div", 1, 0]);
    assert!(manifest_answer(&p, &image).unwrap().is_null());
    let ratio = json!({"where":["ratios",["eq",["div",["var","x"],["var","x"]],1]],"ask":"count"});
    assert_eq!(manifest(&ratio).unwrap()["constraints"][1], "(a*x-1)=0");
    let empty = json!({"domains":{"nothing":[]},"where":true,"ask":"count"});
    assert_eq!(manifest(&empty).unwrap()["constraints"], json!(["0=1"]));
}

#[test]
fn all_published_questions_use_native_vocabulary() {
    let suites: Value = serde_json::from_str(include_str!("../standard/benchmarks.json")).unwrap();
    let mut count = 0;
    for suite in suites.as_array().unwrap() {
        let template = &suite["template"];
        let questions = family::expand(template).unwrap();
        let docs = family::manifests(template).unwrap();
        let expected = suite["expect"].as_array().unwrap().len()
            * template["questions"].as_array().unwrap().len();
        assert_eq!(docs.len(), expected, "{}", suite["id"]);
        assert_eq!(questions.len(), docs.len());
        for (p, d) in questions.iter().zip(docs) {
            assert_eq!(d, manifest(p).unwrap());
            assert_eq!(d["version"], 1);
            assert!(
                d["constraints"]
                    .as_array()
                    .unwrap()
                    .iter()
                    .all(Value::is_string)
            );
            assert!(d["unknowns"].as_object().unwrap().values().all(|v| {
                v == "rational"
                    || v == "natural"
                    || v.as_str().is_some_and(|s| s.contains(".."))
                    || v.as_array()
                        .is_some_and(|vs| !vs.is_empty() && vs.iter().all(Value::is_i64))
            }));
            let goal = d["goal"].as_object().unwrap();
            assert_eq!(goal.len(), 1);
            assert!(matches!(
                goal.keys().next().unwrap().as_str(),
                "count" | "minimizer" | "maximizer" | "sum" | "image"
            ));
            let defined = d.get("definitions").is_some();
            // Given tables hold integer entries.
            let given = d.get("given").map(|g| g.as_object().unwrap());
            assert!(given.into_iter().flatten().all(|(_, t)| {
                t["entries"].as_array().unwrap().iter().all(|r| {
                    r.as_array()
                        .is_some_and(|xs| !xs.is_empty() && xs.iter().all(Value::is_i64))
                })
            }));
            let fields = 4 + usize::from(defined) + usize::from(given.is_some());
            assert_eq!(d.as_object().unwrap().len(), fields);
            count += 1;
        }
    }
    assert!(count > 0);
}

#[test]
fn differential_equations_export_their_recurrence_unsolved() {
    // The solution of y' = 3 + y² from y(0) = 2 has y' = 7 and y″ = 28 at zero.
    let mut p = json!({"where":["evolution",
        ["system",["start",0],["equation",["d","y","t"],["add",3,["pow","y",2]],["initial",2]]],
        ["at","y",["d","y","t"],["d","y",["t",2]]]],"ask":"all"});
    let d = manifest(&p).unwrap();
    assert_eq!(d["constraints"], json!(["(x-(2))*(x-(c1))*(x-(c2*2))=0"]));
    let named = json!({"c1":{"value":"3+2^2"},"c2":{"value":"c1*2"}});
    assert_eq!(d["definitions"], named);
    let text = d.to_string();
    assert!(!text.contains('7') && !text.contains("28"));
    let parts = manifest_parts(&p).unwrap();
    assert_eq!(parts.len(), 3);
    assert!(parts.iter().all(|part| part["definitions"] == named));
    let image = json!({"kind":"image","values":["2","7","28"]});
    assert_eq!(
        manifest_answer(&p, &image).unwrap(),
        json!([[2, 1], [7, 1], [28, 1]])
    );
    // Away from the start one more constraint asks the later coefficients to
    // vanish. The sine never ends. A quadratic does, and needs no constraint.
    p["where"][1][2] = json!([
        "equation",
        ["d", "y", ["t", 2]],
        ["neg", "y"],
        ["initial", 0, 1]
    ]);
    p["where"][2] = json!(["at", ["t", 1], "y"]);
    let d = manifest(&p).unwrap();
    assert_eq!(d["constraints"].as_array().unwrap().len(), 2);
    assert_eq!(d["constraints"][1], "((-c8)^2)=0");
    assert_eq!(d["definitions"]["c8"]["value"], "-c7/272");
    p["where"][1][2] = json!(["equation", ["d", "y", "t"], ["mul", 2, "t"], ["initial", 5]]);
    let d = manifest(&p).unwrap();
    assert_eq!(d["constraints"].as_array().unwrap().len(), 1);
}

#[test]
fn registered_images_retain_equations_and_decode_all_roles() {
    let template = read("examples/polyroots.json").unwrap();
    let questions = family::expand(&template).unwrap();
    let docs = family::manifests(&template).unwrap();
    for row in docs.as_chunks::<8>().0 {
        assert!(row.iter().all(|d| d == &row[0]));
        assert_eq!(row[0]["goal"], json!({"image":"x"}));
        assert!(row[0]["constraints"][0].as_str().unwrap().contains("x^3"));
    }
    // With n=1 the cubic is (x-1)^2 (2x+1).
    let answer = json!({"kind":"image","values":["1","-1/2"]});
    let results = questions[16..]
        .iter()
        .map(|p| manifest_answer(p, &answer).unwrap())
        .collect::<Vec<_>>();
    assert_eq!(
        json!(results),
        json!([
            [-1, 2],
            null,
            [[-1, 2], [1, 1]],
            2,
            [-1, 2],
            [1, 1],
            "boundedMany",
            null
        ])
    );
    let undefined = json!({"where":["polyroots",["rational",["values",0,0]],["integral",["values",["div",0,0],1]]],"ask":"count"});
    assert_eq!(
        manifest(&undefined).unwrap()["constraints"],
        json!(["0*x+1=0"])
    );
    let p = json!({"where":["polyroots",["integral",["values",1,-3,2]]],"ask":"all"});
    let doc = manifest(&p).unwrap();
    let equation = doc["constraints"][0].as_str().unwrap();
    assert!(equation.contains("(2)*x^2") && equation.contains("(x^2-1^2)"));
}

#[test]
fn linear_systems_declare_the_minors_of_their_own_equations() {
    // x+y=2 and x+3y=3 have x=3/2 and y=1/2. Nietslov receives the rows
    // and the minors that decide uniqueness, never a reduced row or value.
    let p = json!({"where":["linsolve",2,["equations",["equation",2,1,1],["equation",3,1,3]],
        ["solution",0],["solution",1],["rank"]],"ask":"all"});
    let d = manifest(&p).unwrap();
    assert!(!d.to_string().contains('/'), "{d}");
    assert_eq!(
        d["constraints"],
        json!([
            "(un*(x-a)+1-un)*(un*(x-b)+1-un)*(x-(r2))=0",
            "a+b-2*un=0",
            "a+3*b-3*un=0"
        ])
    );
    assert_eq!(d["definitions"]["g1s2"], json!({"value":"(0-1+3)^2"}));
    assert_eq!(d["definitions"]["un"], json!({"value":"min(1,abs(g1s2))"}));
}

#[test]
fn subspaces_declare_the_minors_of_their_own_generators() {
    // (1,1) and (2,2) span a line with no second basis vector. (1,0)
    // projects to (1/2,1/2) and leaves (1/2,-1/2) at squared distance 1/2.
    // Nietslov receives the generators and their minors, never a basis
    // vector, dot product or rank.
    let v = json!(["vector", 1, 0]);
    let p = json!({"where":["subspaces",["span",2,["vector",1,1],["vector",2,2]],
        ["project",v,0],["residual",v,1],["distancesq",v],["basis",1,0],["dimension"]],"ask":"all"});
    let d = manifest(&p).unwrap();
    assert!(!d.to_string().contains('/'), "{d}");
    assert_eq!(
        d["constraints"],
        json!([
            "(x*gm-(gm-t2i0))*(x*gm-t2i1)*(x*gm-d2)*(x*b1-(min(1,abs(b1))*b1i0+max(0,1-abs(b1))))*(x-(r2))=0"
        ])
    );
    // Every set of generators counts, so no basis is chosen.
    let gram = json!({"value":"h0*(1)+h1*(g0s1+g1s1)+h2*(g1s2)"});
    assert_eq!(d["definitions"]["gm"], gram);
    assert_eq!(d["definitions"]["g1s2"], json!({"value":"(0-2+2)^2"}));
    let image = json!({"kind":"image","values":["-1/2","1/2","1"]});
    assert_eq!(
        manifest_answer(&p, &image).unwrap(),
        json!([[-1, 2], [1, 2], [1, 1]])
    );
}

#[test]
fn registered_systems_declare_auxiliary_coordinates() {
    let p = json!({"where":["polysys",["triangular",["monic",-2,0],["monic",["sparse",["term",-1,1]],0]],["zeros"],["sparse",["term",1,0,1]]],"ask":"all"});
    let d = manifest(&p).unwrap();
    assert_eq!(
        d["unknowns"],
        json!({"x":"rational","a":"rational","b":"rational"})
    );
    let equation = d["constraints"][0].as_str().unwrap();
    assert!(equation.contains("a^2") && equation.contains("b^2"));
    assert!(manifest_answer(&p, &json!({"kind":"unknown"})).is_err());

    let invalid = json!({"where":["polyroots",["rational",["values",1]],["invented"]],"ask":"one"});
    assert!(manifest(&invalid).is_err());
}

#[test]
fn last_component_representative_uses_an_unsigned_mask() {
    let p = json!({"where":["components",["space",32],["points",31],["clopencount"]],"ask":"all"});
    let doc = manifest(&p).unwrap();
    // The singleton subspace has one component and two clopen sets.
    assert!(
        doc["constraints"][0]
            .as_str()
            .unwrap()
            .contains("2147483648-2147483648")
    );
}

#[test]
fn empty_feasible_set_refutes_only_an_optimizer_promise() {
    let empty = json!({"kind":"empty"});
    for ask in ["one", "unique", "min", "max", "count", "all"] {
        let p = json!({"where":["square",-1],"ask":ask});
        let answer = manifest_answer(&p, &empty);
        if matches!(ask, "count" | "all") {
            assert!(answer.is_err());
        } else {
            assert_eq!(answer.unwrap(), Value::Null);
        }
        assert!(manifest_answer(&p, &json!({"kind":"unknown"})).is_err());
    }
}

#[test]
fn series_preserves_grid_order_and_question_fields() {
    let template = read("examples/polyroots.json").unwrap();
    let grids = family::series(&template, "prove-le", -2, 513)
        .unwrap()
        .collect::<Vec<_>>();
    assert_eq!(grids.len(), 2);
    assert_eq!(grids[0]["parameters"]["n"].as_array().unwrap().len(), 512);
    assert_eq!(grids[1]["parameters"]["n"], json!([510]));
    for grid in grids {
        assert_eq!(grid["questions"], json!([{"ask":"prove-le", "bound":0}]));
        assert_eq!(grid["where"], template["where"]);
    }
    // A very large request only constructs the grid being consumed.
    let first = family::series(&template, "all", 4, u64::MAX)
        .unwrap()
        .next()
        .unwrap();
    assert_eq!(first["parameters"]["n"][0], 4);
    assert_eq!(first["parameters"]["n"][511], 515);
}

#[test]
fn series_requires_unambiguous_parameters_and_safe_endpoints() {
    let mut template = read("examples/polyroots.json").unwrap();
    assert!(family::series(&template, "missing", 0, 1).is_err());
    assert!(family::series(&template, "all", 0, 0).is_err());
    assert!(family::series(&template, "all", 10_i128.pow(30), 2).is_err());
    assert!(family::series(&template, "all", i128::MAX, 1).is_err());
    template["questions"] = json!([{"ask":"all"},{"ask":"all"}]);
    assert!(family::series(&template, "all", 1, 1).is_err());
    template["parameters"]["m"] = json!([1]);
    assert!(family::series(&template, "one", 1, 1).is_err());
}

#[test]
fn mask_parts_reassemble_in_original_order_and_fail_closed() {
    use problema::{manifest_parts, manifest_parts_answer};
    let p =
        json!({"domains":{"a":["left","right"],"x":{"range":[-40,24]}},"where":true,"ask":"all"});
    let docs = manifest_parts(&p).unwrap();
    assert_eq!(docs.len(), 4);
    let mut rows: Vec<_> = docs
        .iter()
        .zip([u64::MAX, 1, u64::MAX, 1])
        .map(|(m, n)| json!({"manifest":m,"answer":{"kind":"value","value":n.to_string()}}))
        .collect();
    let result = manifest_parts_answer(&p, &rows).unwrap();
    assert_eq!(result.as_array().unwrap().len(), 130);
    assert_eq!(result[64], json!({"a":"left","x":24}));
    assert_eq!(result[65], json!({"a":"right","x":-40}));
    assert!(manifest_parts_answer(&p, &rows[..3]).is_err());
    rows.swap(1, 2);
    assert!(manifest_parts_answer(&p, &rows).is_err());
    rows.swap(1, 2);
    rows[1]["answer"]["value"] = json!("2");
    assert!(manifest_parts_answer(&p, &rows).is_err());
    rows[1]["answer"] = Value::Null;
    assert!(manifest_parts_answer(&p, &rows).is_err());
}

#[test]
fn image_parts_use_set_union_and_respect_undefined_values() {
    use problema::{manifest_parts, manifest_parts_answer};
    let p = json!({"where":["values",["div",0,0],["div",2,3],["div",4,6]],"ask":"unique"});
    let docs = manifest_parts(&p).unwrap();
    assert_eq!(docs.len(), 2);
    let records: Vec<_> = docs
        .iter()
        .map(|m| json!({"manifest":m,"answer":{"kind":"image","values":["2/3"]}}))
        .collect();
    assert_eq!(manifest_parts_answer(&p, &records).unwrap(), json!([2, 3]));
    assert!(manifest_parts_answer(&p, &[records.clone(), records.clone()].concat()).is_err());
}

#[test]
fn disjoint_count_parts_and_unrestricted_singletons() {
    use problema::{manifest_parts, manifest_parts_answer};
    let names = (0..15).map(|i| format!("x{i}")).collect::<Vec<_>>();
    let p = json!({"booleans":names,"where":true,"ask":"count"});
    let docs = manifest_parts(&p).unwrap();
    assert_eq!(docs.len(), 2);
    assert_eq!(docs[0]["unknowns"]["b0"], "0..0");
    assert_eq!(docs[1]["unknowns"]["b0"], "1..1");
    let mut records: Vec<_> = docs
        .iter()
        .zip([16384, 16384])
        .map(|(m, n)| json!({"manifest":m,"answer":{"kind":"count","count":n.to_string()}}))
        .collect();
    assert_eq!(manifest_parts_answer(&p, &records).unwrap(), 32768);
    records[0]["answer"]["count"] = json!("-1");
    assert!(manifest_parts_answer(&p, &records).is_err());
    let p = json!({"where":["ratios",["eq",["div",["var","x"],["var","x"]],1]],"ask":"all"});
    assert_eq!(manifest_parts(&p).unwrap(), [manifest(&p).unwrap()]);
    let outside = json!({"kind":"cofinite","excluded":["0"]});
    assert_eq!(
        manifest_answer(&p, &outside).unwrap(),
        json!(["rationals-except", [0, 1]])
    );
}

#[test]
fn preserve_free_inputs_and_exact_numerical_domains() {
    let p = json!({"booleans":["x","y"],"where":["or",["var","x"],true],"ask":"count"});
    let d = manifest(&p).unwrap();
    assert_eq!(d["unknowns"], json!({"b0":"0..1","b1":"0..1"}));
    assert_eq!(d["constraints"], json!(["1=1"]));
    let p = json!({"where":["square",12345678],"ask":"count"});
    assert_eq!(
        manifest(&p).unwrap()["constraints"],
        json!(["x^2=12345678"])
    );
    let p = json!({"domains":{"a":{"range":[-5000,2000]}},"where":true,"ask":"count"});
    assert_eq!(manifest(&p).unwrap()["constraints"], json!(["x+y=7000"]));
    let p = json!({"integers":["t"],"where":["and",["ge",["var","t"],-5],["le",["var","t"],5],["eq",["mod",["var","t"],3],1]],"ask":"count"});
    assert_eq!(
        manifest(&p).unwrap()["unknowns"]["t"],
        json!([-5, -2, 1, 4])
    );
}

#[test]
fn graph_and_relation_bijections_apply_only_to_counts() {
    let mut p = json!({"sets":{"universes":{"V":[0,1,2]},"variables":[["r","V","V"]]},"where":["acyclic",["var","r"]],"ask":"count"});
    let d = manifest(&p).unwrap();
    assert_eq!(d["unknowns"].as_object().unwrap().len(), 3);
    assert_eq!(d["constraints"], json!(["(e0v1+e1v2-e0v2)^2<9"]));
    p["where"] = json!(["tree", ["var", "r"]]);
    let tree = manifest(&p).unwrap();
    assert_eq!(tree["constraints"].as_array().unwrap().len(), 4);
    p["where"] = json!(["arrange", ["var", "r"], 1, 1, 1]);
    let ranks = manifest(&p).unwrap();
    assert_eq!(
        ranks["unknowns"],
        json!({"r0":"0..2","r1":"0..1","r2":"0..0"})
    );
    p["where"] = json!(["matching", ["var", "r"]]);
    let matching = manifest(&p).unwrap();
    assert_eq!(matching["constraints"][1], "r2+min(1,r0)+min(1,r1)<=3");
    p["ask"] = json!("one");
    let ordinary = manifest(&p).unwrap();
    assert!(ordinary["unknowns"].get("r0").is_none());
    assert_eq!(ordinary["unknowns"]["b8"], "0..1");
}

#[test]
fn integer_flow_keeps_unit_prefixes_and_vertex_balances() {
    let p = json!({"sets":{"universes":{"V":[1,2,3],"E":["a","b"],"U":[1,2]},"variables":[["f","E","U"]]},
        "where":["flow",["var","f"],["arcs","E","V",["pair",1,2],["pair",2,3]],1,3,1],"ask":"count"});
    let d = manifest(&p).unwrap();
    assert_eq!(
        d["constraints"],
        json!(["b1<=b0", "b3<=b2", "b0+b1=0+1", "b2+b3=b0+b1"])
    );
}

#[test]
fn signed_image_plans_keep_every_branch_and_the_original_export() {
    use problema::{manifest_parts, manifest_parts_answer};
    let plan = |e: Value| {
        let q = json!({"where":e,"ask":"all"});
        let docs = manifest_parts(&q).unwrap();
        let original = manifest(&q).unwrap();
        assert_eq!(original["constraints"].as_array().unwrap().len(), 1);
        assert!(
            docs.iter()
                .all(|d| d["unknowns"].as_object().unwrap().len() == 1)
        );
        (q, docs)
    };
    let (_, ds) = plan(json!([
        "spectrum",
        ["matrix", ["row", 7, 1], ["row", 0, 3]],
        ["diagonal", 0],
        ["diagonal", 1]
    ]));
    assert_eq!(ds.len(), 2);
    assert_eq!(ds[0]["constraints"][0], ds[1]["constraints"][0]);
    assert!(ds[0]["constraints"][1].as_str().unwrap().ends_with("<=0"));
    assert!(ds[1]["constraints"][1].as_str().unwrap().ends_with(">=0"));
    let (_, ds) = plan(json!(["radicals", 9, ["value", ["surd", 4, -2]]]));
    assert_eq!(ds.len(), 1);
    assert!(ds[0]["constraints"][1].as_str().unwrap().ends_with(">=0"));
    let (q, ds) = plan(json!([
        "piecewise",
        0,
        0,
        ["knots", ["absolute", 3, 7]],
        ["roots", 0]
    ]));
    assert_eq!(ds.len(), 2);
    assert_eq!(ds[0]["constraints"][1], "x*1<=7");
    assert_eq!(ds[1]["constraints"][1], "x*1>=7");
    // A shared endpoint is one answer. A missing branch or altered sign fails binding.
    let mut records = ds
        .iter()
        .map(|m| json!({"manifest":m,"answer":{"kind":"image","values":["7"]}}))
        .collect::<Vec<_>>();
    assert_eq!(
        manifest_parts_answer(&q, &records).unwrap(),
        json!([[7, 1]])
    );
    assert!(manifest_parts_answer(&q, &records[..1]).is_err());
    records[0]["manifest"]["constraints"][1] = json!("x*1<7");
    assert!(manifest_parts_answer(&q, &records).is_err());
    let (_, ds) = plan(json!([
        "piecewise",
        0,
        0,
        ["knots", ["bend", 0, 3, 2]],
        ["roots", 0],
        ["points", 0]
    ]));
    assert_eq!(ds.len(), 2);
    assert_eq!(ds[0]["constraints"].as_array().unwrap().len(), 3);
    assert_eq!(ds[1]["constraints"].as_array().unwrap().len(), 2);
    let (_, ds) = plan(json!([
        "triangles",
        ["triangle", ["xy", 1, 1], ["xy", 1, 1], ["xy", 2, 4]],
        ["cosine", 0]
    ]));
    assert_eq!(ds[0]["constraints"].as_array().unwrap().len(), 3);
    assert!(ds[0]["constraints"][2].as_str().unwrap().contains("abs("));
    let (q, ds) = plan(json!([
        "derivatives",
        ["values", 5, 0, 0, 0, 1],
        ["minvalues"],
        ["maxima"]
    ]));
    assert_eq!(ds.len(), 4);
    assert_eq!(ds[0]["unknowns"], json!({"y":"rational"}));
    assert_eq!(ds[1]["constraints"].as_array().unwrap().len(), 4);
    assert!(ds[1]["constraints"][3].as_str().unwrap().ends_with(">0"));
    assert!(ds[1]["goal"]["image"].as_str().unwrap().contains("y^4"));
    assert_eq!(ds[3]["goal"]["image"], "x");
    assert!(
        ds[3]["constraints"][3]
            .as_str()
            .unwrap()
            .starts_with("(-1)*")
    );
    assert_eq!(manifest(&q).unwrap()["unknowns"]["z"], "rational");
}
