//! Finite rational families share the eight question operators and the
//! release boundary. Registration requires a native manifest translation.
use super::*;

pub(crate) struct Family {
    tag: &'static str,
    pub wording: &'static str,
    pub operators: &'static [&'static str],
    pub manifest: fn(&V, &mut V) -> Result<manifest::registered::Factors>,
    pub raw: fn(&V) -> Result<String>,
    pub reading: fn(&V) -> Result<String>,
    pub values: fn(&V) -> Result<Vec<Option<fractions::Fraction>>>,
    pub check_size: Option<fn(&V) -> Result<()>>,
    pub options: &'static str,
    pub exact: &'static str,
    pub fidelity: &'static str,
    /// Lean and Nanoda work of one check, counted in checks of an ordinary
    /// family. `measure` caps the total of one Lean run.
    pub cost: fn(&V) -> usize,
}

// Keep elaboration from expanding the original problem before rewriting it
// with the equivalence theorem. Kernel decisions evaluate the compiled form.
// All proof names come from this closed list, never from input text.
macro_rules! family {
    ($module:ident, $namespace:ident, $check:expr) => {
        family!($module, $namespace, $check, |_| 1)
    };
    ($module:ident, $namespace:ident, $check:expr, $cost:expr) => {
        Family {
            tag: stringify!($module),
            wording: $module::WORDING,
            operators: $module::OPERATORS,
            manifest: |e, vars| manifest::registered::$module(e, vars).map(Into::into),
            raw: $module::raw,
            reading: $module::reading,
            values: $module::values,
            check_size: $check,
            options: concat!(
                "attribute [local irreducible] ",
                stringify!($namespace),
                ".solve ",
                stringify!($namespace),
                ".reading\n"
            ),
            exact: concat!(stringify!($namespace), ".exact"),
            fidelity: concat!(
                "by simp only [reference, ",
                stringify!($namespace),
                ".exact]; exact ⟨rfl, rfl, rfl, rfl⟩"
            ),
            cost: $cost,
        }
    };
}

pub(crate) const FAMILIES: &[Family] = &[
    family!(estimation, Estimation, None),
    family!(inference, Inference, None),
    family!(summation, Summation, None),
    family!(coordinate, Coordinate, None),
    family!(matrices, Matrix, Some(matrices::check_size)),
    family!(polynomial, Polynomial, None),
    family!(recurrence, Recurrence, Some(recurrence::check_size)),
    family!(counting, Counting, None),
    family!(generating, Generating, Some(generating::check_size)),
    family!(distribution, Distribution, None),
    family!(topology, Topology, None),
    family!(ode, ODE, Some(ode::check_size)),
    family!(pde, PDE, Some(pde::check_size)),
    family!(evolution, Evolution, Some(evolution::check_size)),
    family!(continuity, Continuous, None),
    family!(compactness, Compact, None),
    family!(measure, Measure, None),
    family!(induction, Induction, None),
    family!(conjectures, Conjecture, None),
    family!(triangles, Triangle, None),
    family!(trigpoly, TrigIdentity, None),
    family!(rotations, Rotation, Some(rotations::check_size)),
    family!(approach, FunctionLimit, None),
    family!(derivatives, Derivative, Some(derivatives::check_size)),
    family!(integrals, Integral, None),
    family!(convergence, Convergence, None),
    family!(finitegroups, Group, None),
    family!(rings, Ring, None),
    family!(extensions, Field, None),
    family!(regions, IntegerRegion, None),
    family!(projections, IntProjection, None),
    family!(divisors, Divisors, None),
    family!(nonlinear, Nonlinear, None),
    family!(equations, Equation, Some(equations::check_size)),
    family!(polysys, PolySystem, Some(polysys::check_size)),
    family!(plane, Plane, None),
    family!(radicals, Radical, None),
    family!(signs, SignChart, None),
    family!(piecewise, Piecewise, None),
    family!(linsolve, LinearSystem, Some(linsolve::check_size)),
    family!(
        fieldsolve,
        FieldSystem,
        Some(fieldsolve::check_size),
        adjoined
    ),
    family!(
        ringpoly,
        RingPolynomial,
        Some(ringpoly::check_size),
        adjoined
    ),
    family!(subspaces, Subspace, Some(subspaces::check_size)),
    family!(spectrum, Spectrum, None),
    family!(factors, Factors, Some(factors::check_size)),
    family!(polyroots, PolynomialRoot, Some(polyroots::check_size)),
    family!(symmetry, Symmetry, Some(symmetry::check_size)),
    family!(components, Connected, None),
    family!(homeomorphism, Homeomorphism, None),
    family!(quantified, Quantified, None),
    family!(solids, Solid, None),
];

/// Measured: a check over a ring with a root of a degree-d polynomial adjoined
/// costs Lean and Nanoda about d(d - 1) ordinary checks, 12 at degree 4 and 56
/// at degree 8. Roots added by `extend` cost little.
fn adjoined(e: &V) -> usize {
    fn degree(ring: &V) -> usize {
        match ring[0].as_str() {
            Some("adjoin") => ring
                .as_array()
                .map_or(1, |a| a.len().saturating_sub(2))
                .saturating_mul(degree(&ring[1])),
            Some("extend") => degree(&ring[1]),
            _ => 1,
        }
    }
    let d = degree(&e[1]);
    d.saturating_mul(d.saturating_sub(1)).max(1)
}

pub(crate) fn find(e: &V) -> Option<&'static Family> {
    let name = e[0].as_str()?;
    FAMILIES.iter().find(|f| f.tag == name)
}

#[cfg(test)]
#[test]
fn adjoined_roots_set_the_cost_of_a_check() {
    let cost = |e: V| (find(&e).unwrap().cost)(&e);
    let field = |ring: V| j!(["fieldsolve", ring, ["part", 0], 1]);
    assert_eq!(cost(field(j!(["rationals"]))), 1);
    assert_eq!(cost(field(j!(["adjoin", ["modulo", 2], 1, 1]))), 2);
    assert_eq!(cost(field(j!(["adjoin", ["rationals"], 1, 0, 0, 0]))), 12);
    let tower = j!(["extend", ["extend", ["integers"], 1, 0], -2, 0]);
    assert_eq!(cost(j!(["ringpoly", tower, ["part", 3], 0])), 1);
    let degree8 = j!(["adjoin", ["modulo", 2], 1, 1, 0, 1, 1, 0, 0, 0]);
    assert_eq!(cost(j!(["ringpoly", degree8, ["part", 0], 1])), 56);
    assert_eq!(cost(j!(["linsolve", 1])), 1);
}

#[cfg(test)]
#[test]
fn registered_examples_roundtrip() -> Result<()> {
    let mut names = Set::new();
    let mut introductions = Set::new();
    for f in FAMILIES {
        assert!(names.insert(f.tag) && introductions.insert(f.wording));
        // Lean reads letters beyond ASCII only on its slow path, so openings stay ASCII.
        assert!(
            f.wording.is_ascii(),
            "{} opening has letters beyond ASCII",
            f.tag
        );
        assert!(f.operators.contains(&f.tag));
        let example = tests::example(f.tag);
        assert_eq!(example["where"][0], f.tag);
        for p in family::expand(&example)? {
            let doc = manifest(&p)?;
            assert_eq!(doc["goal"], j!({"image": "x"}), "{}", f.tag);
            let text = language::render(&p)?;
            assert_eq!(language::parse(&text)?, p);
            for other in FAMILIES.iter().filter(|g| g.tag != f.tag) {
                assert!(language::parse(&text.replacen(f.wording, other.wording, 1)).is_err());
            }
        }
    }
    Ok(())
}
