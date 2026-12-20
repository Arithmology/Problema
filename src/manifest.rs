//! Formal declarations of the public question. Keep solutions, reductions,
//! proof material and execution settings outside the document.
use super::*;
use model::Model;

/// Export one concrete problem without generating an answer. See the guide for
/// the receiving compiler's supported domains and goals.
pub fn manifest(problem: &V) -> Result<V> {
    external(problem)?;
    Model::new(problem, false)?;
    declaration(problem)
}

// Both entry points validate the concrete problem with Model::new first.
pub(crate) fn declaration(p: &V) -> Result<V> {
    let rule = &p["where"];
    let x = j!(["var", "x"]);
    let mut doc = j!({"version":1});
    let mut unknowns = j!({});
    let predicate = if let Some(domains) = p.get("domains") {
        for name in sorted(domains)? {
            let d = &domains[name];
            unknowns[name] = if let Some(r) = d.get("range") {
                j!(format!("{}..{}", r[0], r[1]))
            } else {
                d.clone()
            };
        }
        rule.clone()
    } else if let Some(names) = p.get("integers").or_else(|| p.get("booleans")) {
        let domain = if has(p, "integers") {
            "integer"
        } else {
            "boolean"
        };
        for name in array(names)? {
            unknowns[string(name)?] = j!(domain);
        }
        rule.clone()
    } else if let Some(sets) = p.get("sets") {
        doc["given"] = sets["universes"].clone();
        for declaration in array(&sets["variables"])? {
            let fields = array(declaration)?;
            unknowns[string(&fields[0])?] = j!({"type":"set","over": &fields[1..]});
        }
        rule.clone()
    } else if fractions::finite(rule) {
        unknowns["x"] = j!("rational");
        j!(["in", x, rule])
    } else if rule[0] == "ratios" {
        unknowns["x"] = j!("rational");
        rule[1].clone()
    } else {
        unknowns["x"] = j!("integer");
        scalar(rule, &x)?
    };
    doc["unknowns"] = unknowns;
    let mut constraints = vec![];
    require(&predicate, &mut constraints)?;
    doc["constraints"] = V::Array(constraints);
    doc["goal"] = match string(&p["ask"])? {
        key @ ("one" | "unique" | "count" | "classify") => j!({(key):"all"}),
        "all" => j!({"solve":"all"}),
        "prove" => j!({"prove":formula(&p["claim"])}),
        "prove-le" => j!({"prove":formula(&j!(["le",x,p["bound"]]))}),
        role @ ("min" | "max") => {
            let key = if role == "min" {
                "minimizer"
            } else {
                "maximizer"
            };
            j!({(key):objective(p)?})
        }
        _ => bail!("unknown question"),
    };
    Ok(doc)
}

fn objective(p: &V) -> Result<V> {
    let Some(cost) = p.get("cost") else {
        return Ok(j!("x"));
    };
    if cost[0] != "weights" {
        return Ok(arithmetic(cost)
            .map(V::String)
            .unwrap_or_else(|| cost.clone()));
    }
    // JSON object order must not decide which variable a weight belongs to.
    let mut terms = vec![j!("weights")];
    let vars = p.get("booleans").unwrap_or(&p["sets"]["variables"]);
    for (v, w) in array(vars)?.iter().zip(op(cost)?.1) {
        let name = if v.is_array() { &v[0] } else { v };
        terms.push(j!([name, w]));
    }
    Ok(V::Array(terms))
}

// Scalar region operators act on the argument of a predicate. Substitute
// that argument explicitly so that shifts and reflections bind locally.
fn scalar(rule: &V, x: &V) -> Result<V> {
    Ok(match op(rule)? {
        ("free", []) => j!(true),
        ("le", [a, b]) => j!(["le", ["mul", a, x], b]),
        ("square", [n]) => j!(["eq", ["pow", x, 2], n]),
        ("power", [m, n]) => {
            let exponent = small(m)?;
            if exponent < 0 {
                j!(["eq", ["mul", ["pow", x, -exponent], n], 1])
            } else {
                j!(["eq", ["pow", x, m], n])
            }
        }
        ("quadratic", [a, b, c]) => j!(["eq", ["add", ["mul", a, x, x], ["mul", b, x], c], 0]),
        (op @ ("and" | "or"), [a, b]) => j!([op, scalar(a, x)?, scalar(b, x)?]),
        ("except", [a, b]) => j!(["and", scalar(a, x)?, ["not", scalar(b, x)?]]),
        ("not", [a]) => j!(["not", scalar(a, x)?]),
        ("move", [k, a]) => scalar(a, &j!(["sub", x, k]))?,
        ("reflect", [a]) => scalar(a, &j!(["sub", 0, x]))?,
        _ => bail!("unknown integer rule"),
    })
}

// Render the common arithmetic fragment in the compiler's compact notation.
// Retain typed terms as a whole whenever a subexpression needs structure.
fn arithmetic(e: &V) -> Option<String> {
    if let V::Number(n) = e {
        return Some(if n.as_str().starts_with('-') {
            format!("({n})")
        } else {
            n.to_string()
        });
    }
    let (op, args) = op(e).ok()?;
    if let ("var", [v]) = (op, args) {
        let name = v.as_str()?;
        // Model validation has already checked that this is an identifier.
        return (name.len() <= 24 && name.is_ascii() && !name.starts_with('_'))
            .then(|| name.to_owned());
    }
    let xs = args.iter().map(arithmetic).collect::<Option<Vec<_>>>()?;
    match (op, xs.as_slice()) {
        ("add", _) => Some(format!("({})", xs.join("+"))),
        ("mul", _) => Some(format!("({})", xs.join("*"))),
        ("sub", [a, b]) => Some(format!("({a}-{b})")),
        ("pow", [a, b]) => Some(format!("{a}^{b}")),
        ("min" | "max" | "abs", _) => Some(format!("{op}({})", xs.join(","))),
        _ => None,
    }
}

fn formula(e: &V) -> V {
    if let Ok((op, [a, b])) = op(e)
        && let Some(lhs) = arithmetic(a)
        && let Some(rhs) = arithmetic(b)
    {
        let sign = match op {
            "eq" => "=",
            "ne" => "!=",
            "le" => "<=",
            "lt" => "<",
            "ge" => ">=",
            "gt" => ">",
            _ => return e.clone(),
        };
        return j!(format!("{lhs}{sign}{rhs}"));
    }
    e.clone()
}

fn require(e: &V, out: &mut Vec<V>) -> Result<()> {
    if e[0] == "and" {
        for v in op(e)?.1 {
            require(v, out)?;
        }
    } else if e != true {
        out.push(formula(e));
    }
    Ok(())
}
