import Vendor.Whole.Nov16.LightCone
import Vendor.Whole.Nov19.BoundGivesHeat

/-!
# `q^s + q^{1−s}`: the light cone's eigenvalue and the Hecke eigenvalue of a zero

Defined twice, and no file named both:
* `RH.LightCone.lam` (`Vendor/Whole/Nov16/LightCone.lean`; also `YangMills.TwoThreads.lam` in ym_gap): `Re s = ½` exactly when the
  value is real with square at most `4p`; Theorem 6.1 of Connes and van Suijlekom puts its zeros there.
* `RH.BoundGivesHeat.heckePair` (`Vendor/Whole/Nov19/BoundGivesHeat.lean`): the factor by which the Hecke step multiplies a window's
  transform at a zero (`lap_heckeW`), and `PairWithin`, the bound alone, which no single prime can decide
  (`exists_offLine_pairWithin`).

**The same object**: `lam_eq_heckePair`.

**From both.**
* `re_half_iff`: at one prime, `Re ρ = ½` exactly when the pair is real and within the bound. So what the bound alone lacks at one
  prime is the reality of the pair (`exists_within_not_real`).
* `rh_iff_pair`: the Riemann hypothesis said with the pair at any one `q ≥ 2` (`LightCone.rh_iff_zeros_confined` had `q = 2`).
* **`connes_hecke_step`**: under the hypotheses of Theorem 6.1, at every zero of the ground state's transform the Hecke step at every
  `q ≥ 2` multiplies every window's transform by one real number in `[−2√q, 2√q]`: the ground state's zeros are tempered at every
  prime. Conditional on those hypotheses, as `LightCone.connes_zeros_confined` is.

The identification is a renaming; the last theorem composes a theorem of each side.
-/

set_option autoImplicit false

noncomputable section

namespace RH.TwinObjects

open RH.LightCone RH.BoundGivesHeat

/-- **One eigenvalue.** -/
theorem lam_eq_heckePair (q : ℕ) (ρ : ℂ) : lam (q : ℝ) ρ = heckePair q ρ := by
  simp [lam, heckePair]

/-- **At one prime, the line is the bound together with reality.** -/
theorem re_half_iff {q : ℕ} (hq : 1 < q) (ρ : ℂ) : ρ.re = 1 / 2 ↔ (heckePair q ρ).im = 0 ∧ PairWithin q ρ := by
  rw [re_half_iff_confined (p := (q : ℝ)) (by exact_mod_cast hq) ρ, lam_eq_heckePair]
  refine and_congr_right fun h => ?_
  rw [PairWithin, Complex.normSq_apply, h, mul_zero, add_zero, sq]

/-- Off the line and within the bound: the pair is then not real. -/
theorem exists_within_not_real {q : ℕ} (hq : 1 < q) : ∃ ρ : ℂ, PairWithin q ρ ∧ (heckePair q ρ).im ≠ 0 := by
  obtain ⟨ρ, h1, h2⟩ := exists_offLine_pairWithin hq
  exact ⟨ρ, h2, fun h => h1 ((re_half_iff hq ρ).2 ⟨h, h2⟩)⟩

/-- **The Riemann hypothesis, per zero, at any one `q ≥ 2`.** -/
theorem rh_iff_pair {q : ℕ} (hq : 1 < q) :
    RiemannHypothesis ↔ ∀ s : ℂ, riemannZeta s = 0 → (¬∃ n : ℕ, s = -2 * (n + 1)) → s ≠ 1 →
      (heckePair q s).im = 0 ∧ PairWithin q s := by
  unfold RiemannHypothesis
  exact forall_congr' fun s => forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun _ => re_half_iff hq s

open RH.ConnesVS Finset Matrix in
/-- **The zeros of the ground state are tempered at every prime.** Under the hypotheses of Theorem 6.1 of Connes and van Suijlekom,
at every zero `z` of `ftl2 ξ` and every `q ≥ 2`, the Hecke step multiplies the transform of every window at `iz` by one real `μ`
with `|μ| ≤ 2√q`. -/
theorem connes_hecke_step {q : ℤ → ℤ → ℝ} {a b : ℤ → ℝ} (hq : SpecialQ q a b) (lam' δ : ℝ) (hδ : 0 < δ)
    (ξ : ℤ → ℝ) (hξ : Summable fun k => ξ k ^ 2)
    (H1 : ∀ (N : ℕ) (v : Idx N → ℝ), lam' * (v ⬝ᵥ v) ≤ v ⬝ᵥ trunc q N *ᵥ v)
    (H2 : ∀ (N : ℕ) (v : Idx N → ℝ), (∑ i, v i * ξ i.1) = 0 → (lam' + δ) * (v ⬝ᵥ v) ≤ v ⬝ᵥ trunc q N *ᵥ v)
    (H3 : ∀ ε : ℝ, 0 < ε → ∃ (N : ℕ) (u : Idx N → ℝ), (∀ i, u i.neg = u i) ∧ u ⬝ᵥ u = 1 ∧
      ∑' k, (extZ u k - ξ k) ^ 2 < ε ^ 2 ∧ u ⬝ᵥ trunc q N *ᵥ u < lam' + ε)
    (hev : ∀ k, ξ (-k) = ξ k) (hU : ∃ z₁ : ℂ, 0 < z₁.im ∧ ftl2 ξ z₁ ≠ 0) {ℓ : ℕ} (hℓ : 1 < ℓ) :
    ∀ z : ℂ, ftl2 ξ z = 0 → ∃ μ : ℝ, |μ| ≤ 2 * √(ℓ : ℝ) ∧
      ∀ (α β : ℝ) (g : ℝ → ℝ), RH.LevinsonStep.IsBump α β g →
        RH.OneSided.lap (RH.NaturalHodge.heckeW ℓ g) (Complex.I * z) =
          (μ : ℂ) * RH.OneSided.lap g (Complex.I * z) := by
  intro z hz
  obtain ⟨h1, h2⟩ := connes_zeros_confined hq lam' δ hδ ξ hξ H1 H2 H3 hev hU (p := (ℓ : ℝ)) (by exact_mod_cast hℓ) z hz
  rw [lam_eq_heckePair] at h1 h2
  refine ⟨(heckePair ℓ (1 / 2 + Complex.I * z)).re, ?_, fun α β g hg => ?_⟩
  · refine abs_le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg ℓ)]
    linarith
  · have h := lap_heckeW hg (q := ℓ) (by omega) (1 / 2 + Complex.I * z)
    rw [add_sub_cancel_left] at h
    rw [h]
    congr 1
    exact Complex.ext rfl h1

end RH.TwinObjects

#print axioms RH.TwinObjects.lam_eq_heckePair
#print axioms RH.TwinObjects.re_half_iff
#print axioms RH.TwinObjects.exists_within_not_real
#print axioms RH.TwinObjects.rh_iff_pair
#print axioms RH.TwinObjects.connes_hecke_step
