import Vendor.Whole.Dec14.ERHBridge.ERHBridge

/-!
# Hooley's hypothesis holds for every `a`

Formal Conjectures (@dafc97c4), `FormalConjectures/Wikipedia/ArtinPrimitiveRootsConjecture.lean`, states the first half of
Artin's primitive root conjecture (one of its 100 headline open problems) and, as a solved theorem with a Lean proof on record,
the same conditional on `HooleyHypothesis a`: the extended Riemann hypothesis for the Kummer fields `ℚ(ζ_k, a^{1/k})`, `k`
squarefree. Hooley proved Artin's conjecture under that hypothesis in 1967.

The tree has the extended Riemann hypothesis for every number field in Formal Conjectures' own form
(`RH.ERHBridge.fc_of_openai`, from OpenAI's ERH). So Hooley's hypothesis holds for every integer `a` (`hooleyHypothesis`), and
Artin's conjecture is Hooley's theorem away. The statement is copied from Formal Conjectures with its `ExtendedRiemannHypothesis`
taken from the tree's copy of the same file (`RH.ERHBridge.FC.ERH`).
-/

set_option autoImplicit false

namespace RH.FormalConjectures

open RH.ERHBridge.FC.ERH

namespace FC.Artin

open Polynomial in
/-- Formal Conjectures' **Hooley's hypothesis** for `a`: the extended Riemann hypothesis for the splitting field of `X^k − a` over
`ℚ`, for every squarefree `k`. -/
def HooleyHypothesis (a : ℤ) : Prop :=
  ∀ k : ℕ, Squarefree k →
    letI := NumberField.of_module_finite ℚ (X ^ k - C (a : ℚ)).SplittingField
    ExtendedRiemannHypothesis (X ^ k - C (a : ℚ)).SplittingField

end FC.Artin

/-- **Hooley's hypothesis holds for every integer `a`**: the tree's extended Riemann hypothesis, at each Kummer field. -/
theorem hooleyHypothesis (a : ℤ) : FC.Artin.HooleyHypothesis a := by
  intro k _
  letI := NumberField.of_module_finite ℚ (Polynomial.X ^ k - Polynomial.C (a : ℚ)).SplittingField
  exact RH.ERHBridge.fc_of_openai _

end RH.FormalConjectures

#print axioms RH.FormalConjectures.hooleyHypothesis
