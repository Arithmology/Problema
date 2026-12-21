//! Compile validated finite expressions once. Each traversal reuses its
//! operand stack and materializes JSON objects only for returned witnesses.
use super::*;

enum Instruction<'a> {
    Literal(&'a V),
    Axis(usize),
    Table(&'a [V], usize),
    Apply(&'a str, usize),
}

struct Program<'a> {
    code: Vec<Instruction<'a>>,
    depth: usize,
    stack: Vec<V>,
}

impl<'a> Program<'a> {
    fn new(e: &'a V, m: &Model) -> Result<Self> {
        let mut plan = Self {
            code: vec![],
            depth: 0,
            stack: vec![],
        };
        plan.compile(e, m)?;
        Ok(plan)
    }

    fn compile(&mut self, e: &'a V, m: &Model) -> Result<()> {
        if !e.is_array() {
            self.code.push(Instruction::Literal(e));
            return Ok(());
        }
        let (tag, args) = op(e)?;
        let step = match (tag, args) {
            ("var", [x]) => {
                let i = m
                    .axes
                    .iter()
                    .position(|(k, _)| k == x)
                    .context("missing coordinate")?;
                self.depth = self.depth.max(i + 1);
                Instruction::Axis(i)
            }
            ("table", [cols, rows]) => {
                let cols = array(cols)?;
                for col in cols {
                    self.compile(col, m)?;
                }
                Instruction::Table(array(rows)?, cols.len())
            }
            _ => {
                for arg in args {
                    self.compile(arg, m)?;
                }
                Instruction::Apply(tag, args.len())
            }
        };
        self.code.push(step);
        Ok(())
    }

    fn run(&mut self, row: &[&V]) -> Result<V> {
        let stack = &mut self.stack;
        for step in &self.code {
            let v = match *step {
                Instruction::Literal(v) => v.clone(),
                Instruction::Axis(i) => row[i].clone(),
                Instruction::Table(rows, n) => {
                    let start = stack.len() - n;
                    let hit = rows
                        .iter()
                        .any(|r| r.as_array().unwrap().as_slice() == &stack[start..]);
                    stack.truncate(start);
                    V::Bool(hit)
                }
                Instruction::Apply(tag, n) => {
                    let start = stack.len() - n;
                    let result = apply(tag, &stack[start..])?;
                    stack.truncate(start);
                    result
                }
            };
            stack.push(v);
        }
        Ok(stack.pop().unwrap())
    }
}

fn object(m: &Model, row: &[&V]) -> V {
    V::Object(
        m.axes
            .iter()
            .zip(row)
            .map(|((k, _), v)| (k.clone(), (*v).clone()))
            .collect(),
    )
}

// Check each conjunct as soon as its last input becomes available. Rejecting
// a prefix skips its whole suffix without changing the order of the survivors.
fn visit(e: &V, m: &Model, mut accept: impl FnMut(&[&V]) -> Result<bool>) -> Result<()> {
    fn walk<'a>(
        m: &'a Model,
        row: &mut Vec<&'a V>,
        tests: &mut [Vec<Program<'_>>],
        accept: &mut impl FnMut(&[&V]) -> Result<bool>,
    ) -> Result<bool> {
        for test in &mut tests[row.len()] {
            if test.run(row)? != true {
                return Ok(false);
            }
        }
        let Some((_, axis)) = m.axes.get(row.len()) else {
            return accept(row);
        };
        for x in axis {
            row.push(x);
            if walk(m, row, tests, accept)? {
                return Ok(true);
            }
            row.pop();
        }
        Ok(false)
    }
    let mut tests = (0..=m.axes.len()).map(|_| vec![]).collect::<Vec<_>>();
    let terms = if e[0] == "and" {
        op(e)?.1
    } else {
        std::slice::from_ref(e)
    };
    for term in terms {
        let test = Program::new(term, m)?;
        tests[test.depth].push(test);
    }
    walk(
        m,
        &mut Vec::with_capacity(m.axes.len()),
        &mut tests,
        &mut accept,
    )?;
    Ok(())
}

pub(super) fn support(e: &V, m: &Model) -> Result<Option<V>> {
    let mut first = None;
    visit(e, m, |row| {
        first = Some(object(m, row));
        Ok(true)
    })?;
    Ok(first)
}

pub(super) fn search(p: &V, m: &Model, q: &str) -> Result<V> {
    if m.kind == Kind::Rational {
        let xs = m.rational.as_ref().unwrap().values()?;
        let first = xs.first().map(fractions::Fraction::pair);
        let other = match q {
            "prove-le" => {
                let bound = fractions::eval(&p["bound"])?;
                xs.iter().find(|x| bound.as_ref().is_none_or(|b| *x > b))
            }
            "min" => xs.iter().min(),
            "max" => xs.iter().max(),
            "unique" | "classify" => xs.get(1),
            _ => None,
        }
        .map(fractions::Fraction::pair);
        let all = if q == "all" {
            xs.iter().map(fractions::Fraction::pair).collect()
        } else {
            vec![]
        };
        return issue(p, q, first, other, xs.len(), all);
    }
    let mut cost = p.get("cost").map(|e| Program::new(e, m)).transpose()?;
    let mut claim = p.get("claim").map(|e| Program::new(e, m)).transpose()?;
    let (mut first, mut other, mut best) = (None, None, None);
    let mut count = 0;
    let mut all = vec![];
    visit(&p["where"], m, |row| {
        count += 1;
        if count == 1 {
            first = Some(object(m, row));
        }
        if q == "one" {
            return Ok(true);
        }
        if count == 2 && matches!(q, "unique" | "classify") {
            other = Some(object(m, row));
            return Ok(true);
        }
        if q == "all" {
            all.push(object(m, row));
        }
        if let Some(cost) = &mut cost {
            let v = int(&cost.run(row)?)?;
            if best
                .as_ref()
                .is_none_or(|b| if q == "min" { v < *b } else { v > *b })
            {
                best = Some(v);
                other = Some(object(m, row));
            }
        }
        if let Some(claim) = &mut claim
            && claim.run(row)? != true
        {
            other = Some(object(m, row));
            return Ok(true);
        }
        Ok(false)
    })?;
    issue(p, q, first, other, count, all)
}

fn issue(
    p: &V,
    q: &str,
    first: Option<V>,
    other: Option<V>,
    count: usize,
    all: Vec<V>,
) -> Result<V> {
    let out = Proposal::new(p, first.clone());
    Ok(match q {
        "one" | "unique" | "min" | "max" if count == 0 => out.refute(j!(["empty"])),
        "one" => out.issue(
            first.clone().unwrap(),
            j!(["member"]),
            j!(["exists", first]),
        ),
        "unique" if count > 1 => out.refute(j!(["two", first, other])),
        "unique" => out.issue(first.unwrap(), j!(["member"]), j!(["unique"])),
        "count" => out.total(j!(count), j!(["count"])),
        "all" => out.total(
            V::Array(all),
            if count > limits::LIST {
                j!(["blocks", limits::LIST])
            } else {
                j!(["extensional"])
            },
        ),
        "classify" => match count {
            0 => out.total(j!("empty"), j!(["empty"])),
            1 => out.total(j!("singleton"), j!(["unique"])),
            _ => out.total(j!("boundedMany"), j!(["two", first, other])),
        },
        "min" | "max" => out.issue(
            other.clone().unwrap(),
            j!(["optimal"]),
            j!(["optimum", other]),
        ),
        _ if other.is_some() => out.refute(j!(["counterexample", other])),
        _ => out.issue(j!(true), j!(["universal"]), j!(["universal"])),
    })
}

#[test]
fn streamed_rows_agree_with_enumeration() -> Result<()> {
    let rule = j!([
        "and",
        ["gt", ["var", "a"], -1],
        [
            "table",
            [["mod", ["var", "a"], 2], ["var", "b"]],
            [[1, "red"], [0, "blue"]]
        ],
        ["implies", ["var", "c"], ["eq", ["var", "b"], "blue"]]
    ]);
    let mut p = j!({"domains":{"a":{"range":[-3,4]},"b":["red","blue"],"c":[false,true]},"where":rule,"ask":"all"});
    let m = Model::new(&p, false)?;
    let expected = cartesian(&m.axes)
        .into_iter()
        .filter(|row| evaluate(&rule, row).unwrap() == true)
        .collect::<Vec<_>>();
    assert_eq!(search(&p, &m, "all")?["answer"], j!(expected));
    assert_eq!(support(&rule, &m)?.as_ref(), expected.first());
    p["ask"] = j!("min");
    p["cost"] = j!(["if", ["var", "c"], ["sub", 0, ["var", "a"]], 42]);
    let best = expected
        .iter()
        .min_by_key(|r| int(&evaluate(&p["cost"], r).unwrap()).unwrap())
        .unwrap();
    assert_eq!(generate::propose(&p)?["answer"], *best);
    p["domains"]["b"] = j!([]);
    p["where"] = j!(true);
    p["ask"] = j!("count");
    p.as_object_mut().unwrap().shift_remove("cost");
    assert_eq!(generate::propose(&p)?["answer"], 0);
    Ok(())
}
