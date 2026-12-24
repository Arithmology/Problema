//! Compile registered families into branches of a rational image.
//! Each residual describes one branch. Their product vanishes on the union.
use super::*;
use fractions::Fraction;
mod algebra;
mod analysis;
mod equations;
mod geometry;
mod horn;
mod intervals;
mod probability;
mod series;
mod spaces;
mod systems;
mod tables;

// A factor retains its one-document residual. When a polynomial branch
// has sign conditions, it can also expose an equivalent union of systems.
#[derive(Default)]
pub(crate) struct Factors {
    pub(in crate::manifest) factors: Vec<Factor>,
    // Named expressions, and one that must vanish for conditional factors.
    pub(in crate::manifest) definitions: serde_json::Map<String, V>,
    pub(in crate::manifest) condition: Option<String>,
    // Integer tables that definitions name, and equations that hold
    // beside the product.
    pub(in crate::manifest) given: serde_json::Map<String, V>,
    pub(in crate::manifest) equations: Vec<String>,
}

pub(in crate::manifest) struct Factor {
    pub residual: String,
    pub branches: Vec<Branch>,
    pub conditional: bool,
}

pub(in crate::manifest) struct Branch {
    pub coordinate: &'static str,
    pub constraints: Vec<String>,
    pub image: String,
}

impl Branch {
    pub(in crate::manifest) fn new(constraints: Vec<String>) -> Self {
        Self {
            coordinate: "x",
            constraints,
            image: "x".into(),
        }
    }
}

impl Factors {
    fn push(&mut self, residual: String) {
        self.split(residual, vec![]);
    }

    // A scalar factor in a product that may also bind auxiliary coordinates.
    fn scalar(&mut self, residual: String) {
        let branch = Branch::new(vec![format!("{residual}=0")]);
        self.split(residual, vec![branch]);
    }

    fn split(&mut self, residual: String, branches: Vec<Branch>) {
        self.factors.push(Factor {
            residual,
            branches,
            conditional: false,
        });
    }
}

impl From<Vec<String>> for Factors {
    fn from(residuals: Vec<String>) -> Self {
        let mut out = Self::default();
        for r in residuals {
            out.push(r);
        }
        out
    }
}

fn lit(n: &Z) -> String {
    number_text(&value(n))
}
fn expression(s: String) -> Q {
    Q(format!("({s})"), "1".into())
}
fn undefined() -> Q {
    Q("0".into(), "0".into())
}
fn unit() -> Fraction {
    Fraction(Z::one(), Z::one())
}
fn fixed(v: &V) -> Result<usize> {
    v.as_u64()
        .map(|n| n as usize)
        .context("expected a fixed index")
}

// The registry names these functions directly. A missing translator is a
// compile error. Each receives only the closed family input, never the ask.
pub(crate) fn estimation(e: &V, _: &mut V) -> Result<Vec<String>> {
    image_factors(statistics::observations(e)?)
}
pub(crate) fn inference(e: &V, _: &mut V) -> Result<Vec<String>> {
    probability::inference(op(e)?.1)
}
pub(crate) fn summation(e: &V, _: &mut V) -> Result<Vec<String>> {
    image_factors(collect(op(e)?.1.iter().map(series::summation))?)
}
pub(crate) fn coordinate(e: &V, _: &mut V) -> Result<Vec<String>> {
    image_factors(collect(op(e)?.1.iter().map(geometry::coordinate))?)
}
pub(crate) fn matrices(e: &V, vars: &mut V) -> Result<Factors> {
    algebra::matrices(op(e)?.1, vars)
}
pub(crate) fn polynomial(e: &V, _: &mut V) -> Result<Vec<String>> {
    algebra::polynomial(op(e)?.1)
}
pub(crate) fn ringpoly(e: &V, _: &mut V) -> Result<Vec<String>> {
    algebra::ring_polynomial(e)
}
pub(crate) fn recurrence(e: &V, _: &mut V) -> Result<Vec<String>> {
    series::recurrence(op(e)?.1)
}
pub(crate) fn counting(e: &V, _: &mut V) -> Result<Vec<String>> {
    series::counting(op(e)?.1)
}
pub(crate) fn generating(e: &V, _: &mut V) -> Result<Vec<String>> {
    algebra::generating(op(e)?.1)
}
pub(crate) fn distribution(e: &V, _: &mut V) -> Result<Vec<String>> {
    probability::distribution(op(e)?.1)
}
pub(crate) fn topology(e: &V, _: &mut V) -> Result<Vec<String>> {
    spaces::topology(op(e)?.1)
}
pub(crate) fn ode(e: &V, vars: &mut V) -> Result<Vec<String>> {
    analysis::ode(op(e)?.1, vars)
}
pub(crate) fn pde(e: &V, _: &mut V) -> Result<Vec<String>> {
    analysis::pde(op(e)?.1)
}
pub(crate) fn evolution(e: &V, _: &mut V) -> Result<Factors> {
    analysis::evolution(e)
}
pub(crate) fn continuity(e: &V, _: &mut V) -> Result<Vec<String>> {
    analysis::continuity(op(e)?.1)
}
pub(crate) fn compactness(e: &V, _: &mut V) -> Result<Vec<String>> {
    analysis::compactness(op(e)?.1)
}
pub(crate) fn measure(e: &V, _: &mut V) -> Result<Vec<String>> {
    analysis::measure(op(e)?.1)
}
pub(crate) fn induction(e: &V, _: &mut V) -> Result<Vec<String>> {
    horn::induction(e)
}
pub(crate) fn conjectures(e: &V, _: &mut V) -> Result<Vec<String>> {
    horn::conjectures(op(e)?.1)
}
pub(crate) fn triangles(e: &V, _: &mut V) -> Result<Factors> {
    geometry::triangles(op(e)?.1)
}
pub(crate) fn trigpoly(e: &V, _: &mut V) -> Result<Vec<String>> {
    algebra::trigpoly(op(e)?.1)
}
pub(crate) fn rotations(e: &V, _: &mut V) -> Result<Vec<String>> {
    systems::rotations(op(e)?.1)
}
pub(crate) fn approach(e: &V, _: &mut V) -> Result<Vec<String>> {
    equations::limits(op(e)?.1)
}
pub(crate) fn derivatives(e: &V, vars: &mut V) -> Result<Factors> {
    equations::derivatives(op(e)?.1, vars)
}
pub(crate) fn integrals(e: &V, _: &mut V) -> Result<Vec<String>> {
    image_factors(collect(op(e)?.1.iter().map(integral))?)
}
pub(crate) fn convergence(e: &V, _: &mut V) -> Result<Vec<String>> {
    image_factors(collect(op(e)?.1.iter().map(series::convergence))?)
}
pub(crate) fn finitegroups(e: &V, _: &mut V) -> Result<Vec<String>> {
    tables::groups(op(e)?.1)
}
pub(crate) fn rings(e: &V, _: &mut V) -> Result<Vec<String>> {
    tables::rings(e)
}
pub(crate) fn extensions(e: &V, _: &mut V) -> Result<Vec<String>> {
    tables::fields(op(e)?.1)
}
pub(crate) fn regions(e: &V, _: &mut V) -> Result<Vec<String>> {
    intervals::regions(op(e)?.1)
}
pub(crate) fn projections(e: &V, _: &mut V) -> Result<Vec<String>> {
    intervals::projections(op(e)?.1)
}
pub(crate) fn divisors(e: &V, _: &mut V) -> Result<Vec<String>> {
    equations::divisors(op(e)?.1)
}
pub(crate) fn nonlinear(e: &V, _: &mut V) -> Result<Vec<String>> {
    systems::conics(op(e)?.1)
}
pub(crate) fn equations(e: &V, vars: &mut V) -> Result<Vec<String>> {
    equations::quotients(op(e)?.1, vars)
}
pub(crate) fn polysys(e: &V, vars: &mut V) -> Result<Vec<String>> {
    systems::triangular(e, vars)
}
pub(crate) fn plane(e: &V, _: &mut V) -> Result<Vec<String>> {
    image_factors(collect(op(e)?.1.iter().map(geometry::plane))?)
}
pub(crate) fn radicals(e: &V, _: &mut V) -> Result<Factors> {
    equations::radicals(op(e)?.1)
}
pub(crate) fn signs(e: &V, _: &mut V) -> Result<Vec<String>> {
    intervals::signs(op(e)?.1)
}
pub(crate) fn piecewise(e: &V, _: &mut V) -> Result<Factors> {
    equations::piecewise(op(e)?.1)
}
pub(crate) fn fieldsolve(e: &V, vars: &mut V) -> Result<Factors> {
    systems::field(e, vars)
}
pub(crate) fn linsolve(e: &V, vars: &mut V) -> Result<Factors> {
    systems::linear(op(e)?.1, vars)
}
pub(crate) fn subspaces(e: &V, _: &mut V) -> Result<Vec<String>> {
    systems::subspaces(e)
}
pub(crate) fn spectrum(e: &V, _: &mut V) -> Result<Factors> {
    equations::spectrum(op(e)?.1)
}
pub(crate) fn factors(e: &V, _: &mut V) -> Result<Vec<String>> {
    algebra::factors_of(op(e)?.1)
}
pub(crate) fn polyroots(e: &V, _: &mut V) -> Result<Vec<String>> {
    roots(op(e)?.1)
}
pub(crate) fn symmetry(e: &V, _: &mut V) -> Result<Vec<String>> {
    image_factors(collect(op(e)?.1.iter().map(orbit))?)
}
pub(crate) fn components(e: &V, _: &mut V) -> Result<Vec<String>> {
    spaces::components(op(e)?.1)
}
pub(crate) fn homeomorphism(e: &V, _: &mut V) -> Result<Vec<String>> {
    spaces::homeomorphism(op(e)?.1)
}
pub(crate) fn quantified(e: &V, _: &mut V) -> Result<Vec<String>> {
    tables::theories(e)
}
pub(crate) fn solids(e: &V, _: &mut V) -> Result<Vec<String>> {
    image_factors(collect(op(e)?.1.iter().map(geometry::solid))?)
}

fn scalar(f: &Fraction) -> String {
    if f.1.is_one() {
        number_text(&value(&f.0))
    } else {
        format!("({}/{})", f.0, f.1)
    }
}

fn coefficients(v: &V) -> Result<Option<Vec<Fraction>>> {
    op(v)?.1.iter().map(fractions::eval).collect()
}

fn roots(qs: &[V]) -> Result<Vec<String>> {
    let mut out = vec![];
    for q in qs {
        let Some(row) = coefficients(&q[1])? else {
            continue;
        };
        let d = row.iter().fold(Z::one(), |d, c| d.lcm(&c.1));
        let cs: Vec<_> = row.iter().map(|c| &c.0 * (&d / &c.1)).collect();
        if q[0] == "infinite" {
            let norm = sum(cs.iter().map(|a| format!("({a})^2")).collect());
            out.push(format!("(x-{})", zero(&norm)));
            continue;
        }
        let Some(low) = cs.iter().find(|c| !c.is_zero()) else {
            continue;
        };
        let p = sum(cs
            .iter()
            .enumerate()
            .filter(|(_, c)| !c.is_zero())
            .map(|(i, c)| match i {
                0 => format!("({c})"),
                1 => format!("({c})*x"),
                _ => format!("({c})*x^{i}"),
            })
            .collect());
        if q[0] == "integral" {
            // Any nonzero integer root divides the first nonzero coefficient.
            // Intersect this finite superset with the original equation.
            let mut candidates = vec!["x".into()];
            for a in polyroots::divisors(low, &mut 0)? {
                candidates.push(format!("(x^2-{a}^2)"));
            }
            out.push(format!("(({p})^2+({})^2)", candidates.join("*")));
        } else {
            out.push(format!("({p}+0*x)"));
        }
    }
    Ok(out)
}

fn orbit(q: &V) -> Result<Q> {
    let (kind, [a, b]) = op(q)? else {
        bail!("invalid symmetry query")
    };
    if matches!(kind, "add" | "mul") {
        return orbit(a)?.combine(kind, &orbit(b)?);
    }
    let Some(Fraction(k, d)) = fractions::eval(b)? else {
        return Ok(Q("0".into(), "0".into()));
    };
    if !d.is_one() || k.is_negative() {
        return Ok(Q("0".into(), "0".into()));
    }
    let n = a.as_u64().context("missing ring length")?;
    if n == 0 {
        return Ok(Q("1".into(), "1".into()));
    }
    // Burnside's lemma. Each fixed coloring chooses a color per cycle.
    let mut terms = vec![];
    for r in 0..n {
        terms.push(format!("{k}^{}", n.gcd(&r)));
        if kind == "bracelets" {
            terms.push(format!(
                "{k}^{}",
                n.div_ceil(2) + u64::from(n.is_multiple_of(2) && r.is_multiple_of(2))
            ));
        }
    }
    let d = terms.len();
    Ok(Q(format!("({})", sum(terms)), d.to_string()))
}

fn integral(q: &V) -> Result<Q> {
    let (kind, args) = op(q)?;
    if let [a, b] = args {
        return integral(a)?.combine(kind, &integral(b)?);
    }
    let [a, b, p] = args else {
        bail!("missing integrand")
    };
    let (Some(a), Some(b), Some(cs)) = (fractions::eval(a)?, fractions::eval(b)?, coefficients(p)?)
    else {
        return Ok(Q("0".into(), "0".into()));
    };
    let mut terms = vec![];
    let lo = if kind == "primitive" {
        terms.push(scalar(&a));
        "0".into()
    } else {
        scalar(&a)
    };
    let hi = scalar(&b);
    for (i, c) in cs.iter().enumerate() {
        if c.0.is_zero() {
            continue;
        }
        let k = i + 1;
        terms.push(format!("{}*({hi}^{k}-{lo}^{k})/{k}", scalar(c)));
    }
    Ok(Q(format!("({})", sum(terms)), "1".into()))
}
