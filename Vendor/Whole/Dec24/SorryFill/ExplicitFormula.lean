import Vendor.Whole.Nov12.ThesisUnit11Layout.RiemannHypothesis.Assembly

/-!
# The thesis layout's explicit formula on windows

`RiemannHypothesis.explicit_formula_windows_weighted`
(`Vendor/Whole/Nov12/ThesisUnit11Layout/RiemannHypothesis/ExplicitFormula.lean`, left as `sorry`, "this copy is stale")
states the weighted explicit formula on windows: for every level `x > 1` and window `g`,
`W_x(g) = Σ'_ρ m_ρ · Re ĝ(ρ)` over the zeros of `ξ` with their multiplicities, the sum summable. The same layout proves
the same statement, `RiemannHypothesis.Assembly.explicit_formula_windows_weighted` (`Assembly.lean`, from the Hadamard
factorisation and the contour shift). This module is the join. It does not use RH: it assumes no off-line zero and none
is excluded; the sum runs over every zero of `ξ`.
-/

set_option autoImplicit false

namespace RH.SorryFill.ExplicitFormula

/-- **The weighted explicit formula on windows (`RiemannHypothesis.explicit_formula_windows_weighted`).** For `x > 1` and
a window `g` of level `x`, `ρ ↦ m_ρ Re ĝ(ρ)` is summable over the zeros of `ξ` and its sum is `weilForm x g`:
`RiemannHypothesis.Assembly.explicit_formula_windows_weighted`. Not RH. -/
theorem explicit_formula_windows_weighted : type_of% @RiemannHypothesis.explicit_formula_windows_weighted :=
  RiemannHypothesis.Assembly.explicit_formula_windows_weighted

end RH.SorryFill.ExplicitFormula

#print axioms RH.SorryFill.ExplicitFormula.explicit_formula_windows_weighted
