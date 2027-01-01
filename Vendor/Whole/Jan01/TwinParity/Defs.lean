import Mathlib
import Vendor.Whole.Dec30.TwinPrime.ParityInput

/-!
# Two-point Chowla, OpenAI's statement word for word, and the objects of the twin parity input

Tom, 2027-01-01: "now close TwinParityZ".

OpenAI's release of 31 December 2026 (`openai/math` at `a2bbc6fd79ca59f967fa6599169d1e688ca75185`, result 007 of their
catalogue, `intake/raw/openai_bridge/CONTENTS.md`: "Proves the ordinary two-point Chowla conjecture") proves in Lean
`OAI.OrdinaryTwoPointCorrelations.liouville_log_saving` (`lean/OAI/NumberTheory/TwoPointCorrelations/FinalMain.lean`,
lines 10–16, by `TwoPointCorrelations.liouvilleLogSaving` of `TwoPoint/Main.lean`, from the Matomäki–Radziwiłł–Tao inputs
proved in `TwoPoint/ShortIntervals/MRTInputsTheorem.lean`). Their comparator file `ComparatorChallenges/OrdinaryTwoPointCorrelations.json`
names it, the solution module `OAI.NumberTheory.TwoPointCorrelations.FinalMain`, and the permitted axioms `propext`,
`Quot.sound`, `Classical.choice`.

Copied here word for word with their namespaces: `liouville` and `affineSum` (`lean/OAI/NumberTheory/TwoPoint/Basic.lean`,
lines 19–40) and the statement `LiouvilleLogSaving` (`TwoPoint/Statements.lean`, lines 11–19). The theorem itself is the named
statement `LiouvilleLogSaving` (a named statement copied from an accepted Lean proof is proved: Tom, 2026-12-30). Their
release pins Lean `v4.34.1` and Mathlib `d13f23b7`; it is not compiled on this pin.
-/

set_option autoImplicit false

namespace OAI

open scoped BigOperators

namespace TwoPointCorrelations

/-- The standard Liouville function, viewed as complex valued. Its value at zero
is zero, as in mathlib; only positive arguments occur in the main statements. -/
noncomputable def liouville (n : ℕ) : ℂ := ArithmeticFunction.liouville n

/-- The ordinary affine correlation, allowing nonunit coefficients. -/
def affineSum (f g : ℕ → ℂ) (a₁ a₂ b₁ b₂ N : ℕ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 N, f (a₁ * n + b₁) * g (a₂ * n + b₂)

/-- Theorem 1.1 (`thm:q-affine`) of the manuscript, through all real
cutoffs, with a single exponent independent of the four affine coefficients. -/
def LiouvilleLogSaving : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ a₁ a₂ b₁ b₂ : ℕ,
    0 < a₁ → 0 < a₂ → a₁ * b₂ ≠ a₂ * b₁ →
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 3 ≤ X →
      ‖affineSum liouville liouville a₁ a₂ b₁ b₂ ⌊X⌋₊‖ ≤
        C * X / Real.rpow (Real.log X) c

end TwoPointCorrelations

end OAI

noncomputable section

namespace RH.TwinParity

open Finset

/-- `μ(2k − 1) μ(2k + 1)` summed over `1 ≤ k ≤ K`: the twin parity at the even middles `2k`. -/
def T (K : ℕ) : ℝ :=
  ∑ k ∈ Icc 1 K, (ArithmeticFunction.moebius (2 * k - 1) : ℝ) * (ArithmeticFunction.moebius (2 * k + 1) : ℝ)

/-- The Liouville pair `λ(2k − 1) λ(2k + 1)` summed over the `k ≤ K` with `d² ∣ 2k − 1` and `e² ∣ 2k + 1`. -/
def S (d e K : ℕ) : ℝ :=
  ∑ k ∈ (Icc 1 K).filter (fun k => d ^ 2 ∣ 2 * k - 1 ∧ e ^ 2 ∣ 2 * k + 1),
    (ArithmeticFunction.liouville (2 * k - 1) : ℝ) * (ArithmeticFunction.liouville (2 * k + 1) : ℝ)

end RH.TwinParity
