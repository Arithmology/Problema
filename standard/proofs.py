"""Bind advanced coverage grades to checked, universally quantified Lean types."""

from replay import check

# Fixed signatures for the typed entry points. Neither a catalog label nor
# the name of a theorem is evidence that it has the required type.
CONTRACTS = {
    "integer-bands": ("Bands", "", "Bands.reference"),
    "integer-squares": ("Squares", "", "Squares.reference"),
    "finite-products": ("Products", "∀ X : Type, ", "(Products.reference (X := X))"),
    "integer-lines": ("Lines", "∀ n m : Nat, ", "(Lines.reference (n := n) (m := m))"),
}


def discharge(levels):
    """Require both proofs in this edition, retaining the existing benchmark gate."""
    source = "import Problema.Standard\nopen Problema.Standard\nset_option autoImplicit false\n"
    targets = {}
    for family, (module, binders, reference) in CONTRACTS.items():
        targets[family] = []
        for obligation in ("Complete", "Composable"):
            name = f"Register.{module}.{obligation.lower()}"
            source += (
                f"theorem {name} : {binders}{obligation} {reference} {module}.run := "
                f"Problema.Standard.{module}.{obligation.lower()}\n"
            )
            targets[family].append(name)
    names = [name for pair in targets.values() for name in pair]
    receipt = check(source, names)
    if set(receipt["axioms"]) != set(names):
        raise ValueError("incomplete coverage proof replay")
    earned = levels.copy()
    for family, obligations in targets.items():
        for level, name in enumerate(obligations, start=4):
            if earned[family] == level - 1 and name in receipt["axioms"]:
                earned[family] = level
    return earned, {"targets": targets, **receipt}
