import Vendor.Whole.Dec29.DeuringCount.Multiplier

/-!
# The orientation statements consumed by the lattice classification

Tom, 2026-12-29: "close Deuring's count".

`LiftAt.exists_multiplier` makes the endomorphism `β'` of a lift at the one place into `z ↦ a z` on a uniformization
`C • E_Λ = E'_ℂ` through `σ : Ω ≃ ℂ`. `LiftAt.HasMultiplier σ L a` records that. The lattice classification needs one
multiplier for all classes of a trace; the two orientation statements below give it:

* **`MultiplierMemMaximal p`**: `σ⁻¹(a) − n` lies in the maximal ideal of the one place `V`, for every lift of
  `(E_k, π + n)` (`π` acts by `0` on the invariant differential of the reduction);
* **`SwapLift p`**: at trace `0`, a lift of `(E_k, π + n)` with multiplier `a` can be replaced by one with multiplier
  `2n − a`, the other root of `X² − 2nX + n² + p` (an element of `Aut(Ω/Frac W(𝔽̄_p))` sending `√−p` to `−√−p` fixes the
  one place and acts trivially on its residue field).
-/

set_option autoImplicit false

noncomputable section

open WeierstrassCurve RH.LefschetzTau RH.WeilES
open P2MW.S_WeierstrassCurve_exists_valuationSubring_residueField_equiv_and_reduceHom_comp_eq_of_isAlgClosed_of_comp_self_add_smul_eq_smul.WeierstrassCurve.DeuringTransport
  (vcAddEquiv mapEquiv conj)

open scoped Classical

namespace RH.DeuringCount

variable {p : ℕ} [hp : Fact p.Prime]

/-- **`β'` is multiplication by `a`** on a uniformization of `E'_ℂ` through `σ`. -/
def LiftAt.HasMultiplier (σ : Omega p ≃+* ℂ) {W : WeierstrassCurve (kbar p)}
    {β₀ : W.toAffine.Point →+ W.toAffine.Point} (L : LiftAt p W β₀) (a : ℂ) : Prop :=
  ∃ (Λ : PeriodPair) (C : VariableChange ℂ)
    (hC : C • Λ.weierstrassCurve = (L.E'.map (place p).V.subtype).map σ.toRingHom),
    ∀ z, conj ((mapEquiv σ (L.E'.map (place p).V.subtype)).trans (vcAddEquiv hC)) L.β (toPointHom Λ z) =
      toPointHom Λ (a * z)

variable (p)

/-- **(O2) The multiplier of a lift of `π + n` is `n` modulo the maximal ideal of the one place.** -/
def MultiplierMemMaximal : Prop :=
  ∀ (x : Model p) (n : ℤ) (L : LiftAt p ((curve p x).baseChange (kbar p)) (frobShift p x n))
    (σ : Omega p ≃+* ℂ) (a : ℂ), L.HasMultiplier σ a → σ.symm a - n ∈ (place p).V.nonunits

/-- **(O3) At trace `0` the multiplier of a lift can be swapped for the other root.** -/
def SwapLift : Prop :=
  ∀ (x : Model p), trace p x = 0 → ∀ (n : ℤ) (L : LiftAt p ((curve p x).baseChange (kbar p)) (frobShift p x n))
    (σ : Omega p ≃+* ℂ) (a : ℂ), L.HasMultiplier σ a →
      ∃ L' : LiftAt p ((curve p x).baseChange (kbar p)) (frobShift p x n), L'.HasMultiplier σ (2 * n - a)

end RH.DeuringCount
