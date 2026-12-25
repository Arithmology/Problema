import Problema.Text
/-!
The opening line of a statement whose rule lists rational results, by the first
word of the rule. A statement with another opening line is not read, so nobody
can put a rule under the description of another family.
-/

namespace Problema.Wording

def openings : List (Nat × Nat) := [
  (w!"values", w!"Choose $x from the distinct defined rational values. Division by zero gives no \
    value."),
  (w!"probabilities", w!"Choose $x from distinct defined probabilities and independence \
    indicators (1 if true, 0 if false). Weights must be defined and nonnegative. Conditioning \
    requires positive mass."),
  (w!"moments", w!"Choose $x from distinct defined population moments. Weights must be defined \
    and nonnegative with positive total. Values must be defined at every positive weight."),
  (w!"regression", w!"Fit an affine line by weighted least squares. Choose $x from distinct \
    defined results shared by every minimizing line. Weights must be defined and nonnegative with \
    positive total. Both measurements must be defined at every positive weight."),
  (w!"estimation", w!"Choose $x from distinct defined results for the sampling distribution. \
    Repeated draws and combined samples are independent. Weights must be defined and nonnegative \
    with positive total. Estimates must be defined at every positive weight."),
  (w!"inference", w!"Choose $x from distinct defined test results and confidence labels or \
    endpoints. Models use nonnegative weights of positive total and independent repeated draws. \
    Include ties in each tail and reject when the p-value is at most the level. Model indices \
    start at zero."),
  (w!"summation", w!"Choose $x from distinct defined finite sums. Sum the first n terms from i = \
    0. powers(a,h,values(...)) uses ascending coefficients at a + h times i. \
    geometric(q,a,h,values(...)) multiplies by q to the power i. delta takes the next term minus \
    the current one. Each sum requires all its scalars to be defined."),
  (w!"coordinate", w!"Choose $x from distinct defined rational results in the coordinate plane. \
    A line satisfies ax + by = c. Intersections require a unique point. Circle arguments are \
    squared radii. Incidence gives 1 if true and 0 if false."),
  (w!"matrices", w!"Choose $x from distinct defined rational matrix results. Entry indices start \
    at zero. An undefined operand or singular inverse makes its expression undefined."),
  (w!"polynomial", w!"Choose $x from distinct defined polynomial results over the rationals. A \
    monomial lists exponents in coordinate order. The coefficients query returns all nonzero \
    coefficients. Identity is 1 for equality at every rational point and 0 otherwise. Undefined \
    scalars invalidate their expression."),
  (w!"recurrence", w!"Choose $x from the distinct defined observations of the recurrence \
    starting at index zero. Each step updates all coordinates simultaneously. Each affine row \
    lists the constant first. The initial state and every step coefficient must be defined."),
  (w!"counting", w!"Choose $x from distinct defined counts of ordered words on the letters from \
    zero up to the alphabet size, excluding the upper endpoint. Injections forbid repeated \
    letters. Each query gives the length and the exact number of listed groups met by at least one \
    letter. Sizes, labels and hit counts must be nonnegative integers."),
  (w!"generating", w!"Choose $x from the distinct requested coefficients of the ordinary \
    generating function. Read each series from its constant term upward and fill higher degrees \
    with zero. Every input coefficient must be defined. Every divisor must have nonzero constant \
    term."),
  (w!"distribution", w!"Choose $x from distinct defined results for the mixture of atoms and \
    continuous uniforms. Weights must be defined and nonnegative with positive total. Positive \
    components need defined locations and uniforms need increasing endpoints. Quantiles are the \
    first points reaching levels in (0,1]."),
  (w!"topology", w!"Choose $x from the distinct defined point indices, sizes and indicators (1 \
    if true, 0 if false) of a finite topology. Each space lists its point count and subbasic \
    opens. Points start at zero. Sublevels include equality and require every height and the \
    threshold to be defined."),
  (w!"ode", w!"Choose $x from distinct defined observations of a rational polynomial y. Start \
    with y. For the current derivative f, pin(a,u) sets f(a) = u and advances one derivative. \
    ends(a,u,b,v) sets f(a) = u and f(b) = v at distinct points and advances two derivatives. The \
    final derivative equals the polynomial in values, constant coefficient first. An undefined \
    coefficient or condition, or coincident points within ends, gives no observations. An \
    undefined query argument omits that observation. differentiate(k,t) evaluates derivative k of \
    y at t, starting at zero for y. integral(a,b) integrates y from a to b with sign."),
  (w!"pde", w!"Choose $x from distinct defined observations of the polynomial solution on the \
    rational plane. transport(v,q) means u_t + v(t) u_x = q(t), and initial(a,p) means u(x,a) = \
    p(x). Coefficients start at degree zero. All equation and initial data must be defined. At \
    (x,t), value gives u, partialx gives u_x and partialt gives u_t."),
  (w!"evolution", w!"Choose $x from distinct defined observations of a polynomial system in time \
    t and the listed space variables. The solution at a point is the unique formal power series \
    around it at the start. In d the first argument is an unknown and the rest are the variables \
    to differentiate by, where t(k) repeats t k times. Each equation gives one time derivative of \
    an unknown, using only lower time derivatives on its right side. Its initial expressions are \
    the unknown and its lower time derivatives at the start. An undefined start or constant in the \
    system gives no observations. Each group under at has a time, or the start if none is written, \
    and a point with one coordinate per space variable. An undefined time or coordinate omits the \
    group. At the start the group observes any system. At another time each unknown must be a \
    polynomial in t, of degree less than its order plus 16, or the group gives no observations. An \
    undefined constant omits its observation."),
  (w!"continuity", w!"Choose $x from the distinct defined rational results. A values list gives \
    a polynomial starting at its constant term. over divides two polynomials. extendat(a,f) gives \
    the unique value at a making f continuous there. continuousat(a,z,f) tests the assignment z. \
    Two formulas instead of f give the left and right branches. pointwise(a,b,p) and \
    uniformly(a,b,p) test convergence of p(t) times t to the power k as k tends to infinity on all \
    rationals in [a,b]. An optional polynomial q adds q(t) at every k. pointvalue(a,b,p,q,t) and \
    uniformvalue(a,b,p,q,t) give the limit at t in the interval only if the corresponding \
    convergence holds throughout. Tests give 1 for true and 0 for false. Undefined scalars and \
    reversed intervals give no result."),
  (w!"compactness", w!"Choose $x from the distinct defined rational results. In the rational \
    line with its usual metric, tails is a union of points and sequences. tail(a,b) contributes \
    a+b/k for each positive integer k. iscompact tests compactness and missinglimits gives points \
    in the closure absent from the union. ball(c,r) contains y when the distance from y to c is \
    strictly less than r. covers tests whether the balls cover the union. gaps gives the first \
    uncovered value of each sequence in increasing k and each uncovered point. Tests return 1 for \
    true and 0 for false. Undefined set data suppress all results and undefined ball data suppress \
    that query."),
  (w!"measure", w!"Choose $x from the distinct defined results on the finite sigma algebra \
    generated by the listed sets. Points start at zero. Weights must be defined and nonnegative. \
    Event and measurable give 1 for yes and 0 for no. Mass and integrate require measurability. \
    Inner and outer give the greatest contained and least covering event masses. Atom gives the \
    mass of the smallest event containing a point. Every function value must be defined, even at \
    zero weight."),
  (w!"induction", w!"Choose $x from the distinct defined results of the inductive rules. Atoms \
    start at zero. Each rule gives its conclusion, required premises and an optional guard. Guards \
    and positive predicates require a defined positive value. Members form the least set closed \
    under the rules. Project reads their labels. Invariant tests inclusion of all members, closed \
    tests closure and fixed tests equality with the immediate consequences. Proof requires \
    justified steps in order including the goal. Tests give 1 if true and 0 otherwise."),
  (w!"conjectures", w!"Choose $x from the distinct defined results in a definite Horn theory. \
    Atoms start at zero. Each horn clause lists a guard, a head and all required premises. Only \
    defined positive guards enable clauses. Use theorems to list all atoms implied by the given \
    assumptions. Follows returns 1 for entailment and 0 otherwise. Height gives the shortest proof \
    height, with assumptions at zero and facts at one. Refute gives the least countermodel. \
    Explain generates all inclusion-minimal subsets of the given pool that imply the goal. Sets \
    use bit i for atom i."),
  (w!"triangles", w!"Choose $x from distinct defined rational triangle measurements. Number \
    vertices from zero. Measure the interior angle and altitude at the indexed vertex and the side \
    opposite it. Quadrance is squared length and spread is squared sine. Counterclockwise area is \
    positive. All coordinates must be defined. Angles require nonzero rays, altitudes require a \
    nonzero base and circumradii require a unique center. Omit irrational results and zero \
    divisors."),
  (w!"trigpoly", w!"Choose $x from distinct defined trigonometric results. Angles range \
    independently over rational unit-circle points (cosine, sine). Each sine or cosine takes the \
    listed integer linear combination of angles. Identity returns 1 for equality everywhere and 0 \
    otherwise. Offset gives the source minus the comparison when constant. Evaluation requires \
    unit points. Undefined scalars invalidate their expression."),
  (w!"rotations", w!"Choose $x from the rational turns in the indicated interval satisfying \
    every equation. sin(a,b) and cos(a,b) take the angle a times $x plus b turns. leftopen \
    excludes only the left endpoint and rightopen only the right. Every scalar must be defined."),
  (w!"approach", w!"Choose $x from the distinct finite limits on the rational line. Each query \
    gives the point, then one formula or a left and right pair. A values list starts with the \
    constant coefficient. Use over to divide polynomials. The leftlimit and rightlimit queries use \
    only the indicated side. A limit requires both sides to agree. Required coefficients must be \
    defined and denominators must be nonzero sufficiently close to the point on the requested \
    side, excluding the point itself."),
  (w!"derivatives", w!"Choose $x from distinct defined rational polynomial results. Coefficients \
    start with the constant term and must all be defined. differentiate(k,a) gives the order k \
    derivative at a, with order zero giving the polynomial. tangent(a,b) gives the height at b of \
    the line tangent to the graph at a. stationary lists rational stationary points unless the \
    polynomial is constant. minima and maxima list rational strict local extrema by location. \
    minvalues and maxvalues give their values."),
  (w!"integrals", w!"Choose $x from the distinct defined results. integral(a,b,values(...)) \
    integrates a polynomial from a to b with sign. primitive(c,t,values(...)) evaluates its \
    antiderivative at t with value c at zero. Coefficients start with the constant term. Every \
    operand of a result must be defined."),
  (w!"convergence", w!"Choose $x from the distinct defined rational results. Add terms at each \
    index i starting at zero. limit takes the sequence limit and infinitesum takes the limit of \
    partial sums. mode(a,q) is a times q to the power i. reciprocal(a,b,k) is a divided by (i+b) \
    to the power k. telescope(a,b,k) is that reciprocal term minus the next one. Divergence gives \
    no value. converges returns 1 for convergence and 0 for divergence. Every scalar must be \
    defined and each b positive."),
  (w!"finitegroups", w!"Choose $x from distinct defined element labels, sizes and indicators (1 \
    if true, 0 if false) of finite groups. Cayley tables use zero-based row and column labels. \
    Only isgroup returns a value for a nongroup. Each element or map entry must be a defined \
    label. Kernels and images require a homomorphism."),
  (w!"rings", w!"Choose $x from the distinct defined results for the given ring tables and \
    subset. Labels start at zero. Check the ring with identity and the two-sided ideal by \
    indicators (1 if true, 0 if false). Only a valid pair gives a quotient order, cosets, units or \
    equation solutions. Cosets list every label. Units and roots use the least label in each \
    quotient class."),
  (w!"extensions", w!"Choose $x from distinct defined element labels and indicators (1 for true, \
    0 for false) of finite fields. Addition and multiplication tables are row-major with \
    identities 0 and 1. Embeddings point into the enclosing field. Invalid fields give false tests \
    and no values. Lifts require embeddings, labels must be in range and division requires a \
    nonzero divisor."),
  (w!"regions", w!"Choose $x from distinct defined results for integer tuples. The lower and \
    upper coordinate lists and the next two bounds on the sum are inclusive. Population counts \
    feasible tuples. Position gives the lexicographic rank of a feasible tuple. Unrank gives the \
    indicated coordinate at a rank. Ranks and axes start at zero. Least and greatest optimize the \
    sum of axes marked 1. Bounds, coordinates and ranks must be integers."),
  (w!"projections", w!"Choose $x from the distinct defined results for the projection onto \
    integer t. Quantifiers range over all integers. Bound indices count outwards from zero. Axis \
    is t, affine(a,b) is a*t+b and offset(i,a,b) adds bound(i) to it. Every formula scalar must be \
    defined and slopes must be integral. Least, greatest and finite size apply to feasible t. \
    Above and below give the nearest feasible integers on the indicated side including equality. \
    Among keeps feasible entries. Possible and necessary return 1 for some or every t \
    respectively, 0 otherwise."),
  (w!"divisors", w!"Choose $x from distinct defined integer results. commondivisors(s,w,...) \
    searches s through s+w-1 for integers dividing every remaining argument. commonmultiples \
    searches the same range for multiples of every remaining argument. Each query requires \
    integral operands. gcd and lcm are nonnegative. divides(a,b) means b = a times some integer. \
    divides and coprime give 1 if true and 0 otherwise. exactdiv(a,b) gives a/b only for nonzero b \
    and an integral quotient."),
  (w!"nonlinear", w!"Choose $x from distinct defined results for ordered integer pairs (u,v). \
    For z=m*u+v, line(m,t) requires z=t and split(m,b,c) requires z*z+b*z=c. Each \
    conic(a,b,c,d,e,f) requires a*u*u+b*u*v+c*v*v+d*u+e*v=f. Equations and contains require \
    integer arguments. For finite solution sets, project(a,b,c) gives a*u+b*v+c and pairs gives \
    the number of pairs. infinite and contains(u,v) give 1 if true and 0 otherwise."),
  (w!"equations", w!"Choose $x from distinct defined equation results. Each query equates two \
    quotients over(numerator, denominator). Each values list starts with the constant coefficient. \
    A solution must leave both original denominators nonzero. Rational and integral list all \
    solutions over the rationals and integers respectively when finite. Infinite gives 1 for \
    infinitely many rational solutions and 0 otherwise. A query with an undefined coefficient \
    gives no results."),
  (w!"polysys", w!"Choose $x from the distinct values of the last polynomial on rational \
    solutions. Each monic row sets a polynomial in the next coordinate to zero. It lists \
    coefficients from the constant term up to but excluding the leading one. A sparse sum lists \
    terms with coefficient first, then exponents in coordinate order. Row coefficients use only \
    earlier coordinates. Every polynomial under zeros must vanish. An undefined scalar gives no \
    results."),
  (w!"plane", w!"Choose $x from distinct defined rational plane results. Compare triangles in \
    vertex order, allowing reflections. Congruent and similar give 1 if true and 0 if false. \
    Squared scale from first to second requires a unique value. Direct and opposite copies send \
    the first edge to the given segment, both nonzero, and return the third vertex. Reflection \
    requires a line and circumcenter requires a unique center."),
  (w!"radicals", w!"Choose $x from distinct defined rational results for one nonnegative \
    radicand d. Use surd(a,b) for a + bT with T squared equal to d. Conjugation negates T. \
    Constant and coefficient refer to the formal basis 1,T even for square d. Trace is the sum \
    with the conjugate, norm the product. For sign, compare and value take the nonnegative root. \
    Compare gives the sign of the first minus the second. Value requires a rational result. \
    Undefined inputs propagate."),
  (w!"signs", w!"Choose $x from distinct defined results of the real sign queries. A sign tests \
    the scale times the first product divided by the second. root(r,n) means (z-r) to power n. A \
    pole fails the test. Each query restricts z to its region. possible and every give 1 for true \
    and 0 for false. Only finite bounds contribute and least and greatest require attainment. Each \
    predicate requires all its scalars."),
  (w!"piecewise", w!"Choose $x from distinct defined rational observations of real level sets. \
    Start with ax + b. Add w times the distance to c for absolute(w,c), and the broken line \
    through (c,0) with slopes l and r for bend(l,c,r). The roots query requires a finite level \
    set. Points are solutions on nonconstant cells. Starts and ends are finite bounds of flat \
    solution cells. Flat and the two unbounded tail tests give 1 if present and 0 otherwise."),
  (w!"linsolve", w!"Choose $x from the distinct defined results of the rational linear system. \
    Each equation lists its right-hand side first. Coordinates start at zero. Indicators are 1 for \
    true and 0 for false. The solution query requires a unique solution. Particular solutions set \
    free coordinates to zero. Specified solutions use the supplied free coordinates. Kernel \
    entries name a free column then a coordinate."),
  (w!"subspaces", w!"Choose $x from distinct defined results for the rational span. The ambient \
    dimension precedes the generators. All generators must be defined. Use the usual dot product \
    and zero-based indices. Take orthogonal remainders in input order, dropping zeros without \
    normalizing. Missing basis vectors give no value. Indicators are 1 for true and 0 for false."),
  (w!"spectrum", w!"Choose $x from distinct defined rational spectral results for the two-by-two \
    matrix. Indices start at zero. Tests give 1 if true and 0 if false. For rows (a,b), (c,d) and \
    eigenvalue t, use the first nonzero vector among (b,t-a), (t-d,c), (1,0). Order columns by \
    increasing eigenvalue and use the standard basis for scalar matrices. A missing matrix entry \
    makes every result undefined."),
  (w!"factors", w!"Choose $x from distinct defined rational results for the first polynomial. \
    Each values list starts with the constant coefficient. Quotient and remainder give the \
    coefficient at the specified power after Euclidean division by the given nonzero polynomial. \
    Divisible tests zero remainder. Residue at a gives the remainder on division by X minus a. \
    Multiplicity at a counts factors X minus a and excludes the zero polynomial. Reconstruct tests \
    equality to the product of the listed polynomials. Tests give 1 if true and 0 otherwise. Each \
    result requires defined operands."),
  (w!"polyroots", w!"Choose $x from distinct defined polynomial results. Coefficients start with \
    the constant term. rational and integral list all roots over the rationals and integers \
    respectively. These lists are undefined for the zero polynomial. infinite gives 1 for \
    infinitely many roots in either domain and 0 otherwise. Every query requires all coefficients \
    to be defined."),
  (w!"symmetry", w!"Choose $x from distinct defined counts of ring colorings and their sums and \
    products. Necklaces identify rotations. Bracelets also identify reflections. Each ring gives \
    its length and a nonnegative integer number of colors. The empty ring has one coloring. Each \
    count requires all its inputs to be defined."),
  (w!"components", w!"Choose $x from the distinct defined results for connected components of a \
    finite subspace. Points start at zero. The space lists its size and subbasic opens. Sublevels \
    include equality and require defined thresholds and heights. Representatives are least \
    indices. Tests give 1 for true and 0 for false. The empty space is connected."),
  (w!"homeomorphism", w!"Choose $x from the distinct defined results for homeomorphisms of \
    finite spaces generated by the listed sets. Images are all possible target indices, starting \
    at zero. Profile lists minimal open neighborhood sizes and frequency counts points with the \
    given size. Kolmogorov tests T0. Tests return 1 for true and 0 for false. Sublevels include \
    equality. An undefined sublevel makes its space undefined."),
  (w!"quantified", w!"Choose $x from the distinct results for the finite first-order theory. \
    Points and relations start at zero. Each relation lists its arity then its cells in row-major \
    order. Positive cells are true, holes vary independently and an undefined cell invalidates the \
    input tables. Bound indices count binders outwards from zero. Models satisfy every theory \
    sentence. Codes are binary with the first hole most significant. Possible and witnesses range \
    over some model, entails and forced over every model. Witnesses and forced bind one point. \
    Indicators are 1 for true and 0 for false."),
  (w!"solids", w!"Choose $x from distinct defined volumes, surface areas and containment \
    indicators (1 if true, 0 if false). A box lists the lower corner then the upper corner in xyz \
    order. Lower faces are included and upper faces excluded. Surface counts cavity walls and \
    omits internal seams. Each query requires every coordinate to be defined."),
  (w!"fieldsolve", w!"Choose $x from the distinct defined results of the linear system over the \
    stated field. The field is the rationals, the integers modulo a prime, or one of these with a \
    root r of a monic irreducible polynomial adjoined; adjoin lists the polynomial's coefficients \
    of 1, r, r^2, ... below its leading 1. Field elements are written in the basis 1, r, r^2, ..., \
    and part names the reported coordinate, counted from zero; residues are reported from 0 to \
    p - 1. Each equation lists its right-hand side first. Coordinates start at zero. Indicators \
    are 1 for true and 0 for false. The solution query requires a unique solution. Particular \
    solutions set free coordinates to zero. Specified solutions use the supplied free coordinates. \
    Kernel entries name a free column then a coordinate."),
  (w!"ringpoly", w!"Choose $x from the distinct defined results of the polynomial over the stated \
    commutative ring. The ring is the integers, the residues modulo n for n at least 2, the \
    rationals, the field of integers modulo a prime, either of these with a root r of a monic \
    irreducible polynomial adjoined, or any of these rings extended by a root r of any monic \
    polynomial; adjoin and extend list the polynomial's integer coefficients of 1, r, r^2, ... \
    below its leading 1. Elements are written by their coefficients of 1, r, r^2, ..., each in the \
    coordinates of the ring it extends, and part names the reported coordinate, counted from zero; \
    residues are reported from 0 to n - 1. Root names the last adjoined root, and root k the root \
    adjoined k steps before it. A monomial lists exponents in coordinate order. The coefficients \
    query reports that coordinate of every nonzero coefficient. Identity is 1 when every \
    coefficient agrees and 0 otherwise. Functional is 1 when the two polynomials agree at every \
    point of a finite ring and 0 otherwise. Division is defined only in fields. Undefined scalars \
    invalidate their expression.")]

/-- The opening line of a regression on a list of predictors. -/
def design : Nat := w!"Fit an affine function of the listed predictors by weighted least squares. \
  Choose $x from distinct defined results shared by every minimizing fit. Coefficient j multiplies \
  the j-th listed predictor. Weights must be defined and nonnegative with positive total. Every \
  measurement must be defined at every positive weight."

end Problema.Wording
