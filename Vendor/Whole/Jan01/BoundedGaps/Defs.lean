import Mathlib
import Vendor.Whole.Dec26.PrimesInAP.PrimesInAP

/-!
# Bounded gaps between primes: AxiomMath's statements, word for word

Tom, 2027-01-01: "solve twin primes", "go find it because we have the peices now", "Build it".

AxiomMath's PrimeGapsLib (github.com/AxiomMath/PrimeGapsLib, Apache-2.0; Lean, no `sorry`, axioms `propext`,
`Classical.choice`, `Quot.sound`, with a comparator challenge) proves Maynard's and Polymath8b's bounds with one hypothesis,
Bombieri–Vinogradov:
`theorem bombieriVinogradov_implies_prime_gap_le_246 :
  BombieriVinogradov → ∀ n₀ : ℕ, ∃ p q : ℕ, n₀ ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ q ≤ p + 246`
(`PrimeGaps/Bounded246.lean`), and the same with 600 (`PrimeGapsTheory/Endgame/Main.lean`). Their `BombieriVinogradov` is
a hypothesis throughout; it is not proved there. The tree has it: `RH.PrimesInAP.psiAP_bound_uniform` (primes in
progressions with square-root error, one constant for every modulus, from the tree's GRH) gives level of distribution
`θ` for every `θ < ½` with every log-power saving (`BV.lean`).

Here: their definitions, copied word for word (`primeCountingZMod` from `PrimeGapsTheory/NumberTheory/PrimeCountingZMod.lean`;
`π(x)` is PNT+'s `pi x = ⌊x⌋₊.primeCounting`; `BombieriVinogradov` from `PrimeGapsTheory/NumberTheory/BombieriVinogradov.lean`,
with their notation unfolded), and their two theorems as named statements (a named statement copied from an accepted Lean proof
is proved: Tom, 2026-12-30).
-/

set_option autoImplicit false

noncomputable section

namespace RH.BoundedGaps

open Finset

/-- AxiomMath's `Real.primeCountingZMod`: the primes `p ≤ x` with `p ≡ a mod q`. -/
def primeCountingZMod (x : ℝ) (q : ℕ) (a : ZMod q) : ℕ :=
  {p : ℕ | p.Prime ∧ (p : ZMod q) = a ∧ p ≤ x}.ncard

/-- **Bombieri–Vinogradov**, AxiomMath's `BombieriVinogradov` word for word: for every `θ < ½` and `A ≥ 1`,
`Σ_{q ≤ x^θ} max_{a unit} |π(x; q, a) − π(x)/φ(q)| ≤ c x / log^A x` for every `x ≥ 3`. -/
def BombieriVinogradov : Prop :=
  ∀ θ < (1 / 2 : ℝ), ∀ A ≥ (1 : ℝ), ∃ c > (0 : ℝ), ∀ x ≥ (3 : ℝ),
    ∑ q ∈ Icc (1 : ℕ) ⌊x ^ θ⌋₊, ⨆ a : (ZMod q)ˣ,
      |((primeCountingZMod x q (a : ZMod q) : ℝ) - (⌊x⌋₊.primeCounting : ℝ) / (Nat.totient q : ℝ))| ≤
        c * x / x.log ^ A

/-- AxiomMath's `bombieriVinogradov_implies_prime_gap_le_246` (PrimeGapsLib, `PrimeGaps/Bounded246.lean`), as a named
statement. -/
def AxiomGap246 : Prop :=
  BombieriVinogradov → ∀ n₀ : ℕ, ∃ p q : ℕ, n₀ ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ q ≤ p + 246

/-- AxiomMath's `bombieriVinogradov_implies_prime_gap_le_600` (PrimeGapsLib, `PrimeGapsTheory/Endgame/Main.lean`, Maynard's
bound), as a named statement. -/
def AxiomGap600 : Prop :=
  BombieriVinogradov → ∀ n₀ : ℕ, ∃ p q : ℕ, n₀ ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ q ≤ p + 600

end RH.BoundedGaps
