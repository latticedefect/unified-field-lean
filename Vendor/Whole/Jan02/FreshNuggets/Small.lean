import Vendor.Whole.Jan01.ThesisCh12.Stencil
import Vendor.Whole.Dec14.Jitterbug.Jitterbug
import Vendor.Whole.Dec26.JitterbugPhase.LightRung
import Vendor.Whole.Dec29.SpinSlip.SpinSlip
import Vendor.Whole.Dec28.RadiationEntropy.ModeSums
import Vendor.Whole.Dec30.OpenEnd.Resonances167
import Theorems.Thm_RH_ErgoTemp_ergo_outside_iff_ramanujan

/-!
# fresh_start's small nuggets, batch 1: six of them in Lean

Tom, 2027-01-02: "there was a lot of little nuggets", "can't you run through them and see". The list and its checks:
`dag/plans/2027-01-02_fresh_start_nuggets.md`; the statements are the readers' (`intake/raw/plans_2027-01-01/fresh_start_second/`).

* **`e8_split`** (reader A 3): for unit vectors `e₁, …, e_k` each orthogonal to unit vectors `f₁, …, f_m` in ℝ⁸,
  `Σ_{roots} (Σᵢ (x·eᵢ)²)(Σⱼ (x·fⱼ)²) = 12 k m`, from the tree's `mixed_sq`. With orthonormal frames of a `k`-plane and its complement
  this is `Σ |Px|²|(1 − P)x|² = 12k(8 − k)`. **`e8_split_scaled`**: frames of squared lengths `s`, `t` give `12 k m s t`; the golden
  frames of note 00 have `s t = (1 + φ²)(1 + ψ²) = 5`, so `5·192 = 960` at `k = m = 4`. Only the 4-design property is used, not `φ`.
* **`trace_sq_mod_two`**, **`no_trace_one_sq_neg_two`** (C 5b): `Tr M² ≡ Tr M (mod 2)` for an integer matrix of any size, so none
  has `Tr M = 1` and `Tr M² = −2`. From Frobenius over `𝔽₂`, `Tr(A²) = (Tr A)²` (Mathlib's `ZMod.trace_pow_card`).
* **`square_faces`** (B N5): the four contacts `(1, ±t, 0)`, `(t, 0, ±1)` of the tree's jitterbug `RH.Jitterbug.P t` lie in one plane
  iff `t = 0` or `t = 1`: the determinant is `4t(1 − t)`.
* **`schwinger_is_turn`** (E N3): `RH.JitterbugPhase.magnet (−α/4) = RH.SpinSlip.magnet α`. Schwinger's magnet `2(1 + α/2π)` is the
  jitterbug turned by `−α/4`. `α` is an input.
* **`kernel_bose_fermi`**, **`kernel_odd_bose_fermi`** (G, note 77:88–91): `e^{x/2}/(eˣ − e^{−x}) = ¼(csch + sech)(x/2)
  = ½e^{x/2}(bose + fermi)(x)` and `e^{−x/2}/(eˣ − e^{−x}) = ¼(csch − sech)(x/2) = ½e^{x/2}(bose − fermi)(x)`, with the tree's
  `bose` (`RootIILimit/PlanckMode.lean`) and `fermi` (`RadiationEntropy/ModeSums.lean`). The note's `ρ(−x) = ½(B − F)` has the sign
  wrong: `ρ(−x)` is minus the second kernel.
* **`matter_in_ergoregion`** (F N6): for every eigenvalue `λ ≠ 3` of the network at 167, the ergosurface of the hole of `2` at
  `λ/(2√2)` is at or outside its outer horizon: `RH.OpenEnd.Resonances.cusp_ramanujan` and `RH.ErgoTemp.ergo_outside_iff_ramanujan`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.FreshNuggets

open Real Finset Matrix

/-! ## Every split of E₈ -/

open RH.ThesisCh12.Stencil RH.ThesisCh12.Moments in
/-- **Every split of E₈, scaled frames**: `Σ_roots (Σᵢ (x·eᵢ)²)(Σⱼ (x·fⱼ)²) = 12 k m s t` when `|eᵢ|² = s`, `|fⱼ|² = t`, `eᵢ ⊥ fⱼ`. -/
theorem e8_split_scaled {k m : ℕ} (e : Fin k → Fin 8 → ℝ) (f : Fin m → Fin 8 → ℝ) {s t : ℝ}
    (he : ∀ i, nn (e i) (e i) = s) (hf : ∀ j, nn (f j) (f j) = t) (hef : ∀ i j, nn (e i) (f j) = 0) :
    ∑ x ∈ RH.GluedGenus.e8Roots, (∑ i, dt x (e i) ^ 2) * (∑ j, dt x (f j) ^ 2) = 12 * k * m * s * t := by
  simp_rw [Finset.sum_mul_sum]
  rw [Finset.sum_comm]
  have h : ∀ i j, ∑ x ∈ RH.GluedGenus.e8Roots, dt x (e i) ^ 2 * dt x (f j) ^ 2 = 12 * s * t := fun i j => by
    rw [mixed_sq, he, hf, hef]
    ring
  simp_rw [Finset.sum_comm (s := RH.GluedGenus.e8Roots), h, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  ring

open RH.ThesisCh12.Stencil in
/-- **Every split of E₈**: with unit vectors, `12 k m`; for a `k`-plane and its complement, `12k(8 − k)`. -/
theorem e8_split {k m : ℕ} (e : Fin k → Fin 8 → ℝ) (f : Fin m → Fin 8 → ℝ)
    (he : ∀ i, nn (e i) (e i) = 1) (hf : ∀ j, nn (f j) (f j) = 1) (hef : ∀ i j, nn (e i) (f j) = 0) :
    ∑ x ∈ RH.GluedGenus.e8Roots, (∑ i, dt x (e i) ^ 2) * (∑ j, dt x (f j) ^ 2) = 12 * k * m := by
  rw [e8_split_scaled e f he hf hef]
  ring

/-! ## No integer matrix with `Tr M = 1`, `Tr M² = −2` -/

/-- **`Tr M² ≡ Tr M (mod 2)`** for an integer matrix of any size. -/
theorem trace_sq_mod_two {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n ℤ) :
    ((M ^ 2).trace : ZMod 2) = (M.trace : ZMod 2) := by
  have h1 := AddMonoidHom.map_trace (Int.castRingHom (ZMod 2)) (M ^ 2)
  have h2 := AddMonoidHom.map_trace (Int.castRingHom (ZMod 2)) M
  rw [Matrix.map_pow] at h1
  simp only [eq_intCast] at h1 h2
  rw [h1, h2, ZMod.trace_pow_card]
  generalize (M.map (Int.castRingHom (ZMod 2))).trace = x
  fin_cases x <;> rfl

/-- **No integer matrix has `Tr M = 1` and `Tr M² = −2`.** -/
theorem no_trace_one_sq_neg_two {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n ℤ) :
    ¬ (M.trace = 1 ∧ (M ^ 2).trace = -2) := by
  rintro ⟨h1, h2⟩
  have h := trace_sq_mod_two M
  rw [h1, h2, ZMod.intCast_eq_intCast_iff] at h
  unfold Int.ModEq at h
  omega

/-! ## The jitterbug's square faces -/

/-- The triple product of three vectors of ℝ³. -/
def triple (u v w : Fin 3 → ℝ) : ℝ :=
  u 0 * (v 1 * w 2 - v 2 * w 1) - u 1 * (v 0 * w 2 - v 2 * w 0) + u 2 * (v 0 * w 1 - v 1 * w 0)

/-- **The four contacts `(1, ±t, 0)`, `(t, 0, ±1)` of `P t` span a volume `4t(1 − t)`**, so they lie in one plane iff `t ∈ {0, 1}`. -/
theorem square_faces (t : ℝ) :
    ((![1, t, 0] : Fin 3 → ℝ) ∈ RH.Jitterbug.P t ∧ (![1, -t, 0] : Fin 3 → ℝ) ∈ RH.Jitterbug.P t ∧
      (![t, 0, 1] : Fin 3 → ℝ) ∈ RH.Jitterbug.P t ∧ (![t, 0, -1] : Fin 3 → ℝ) ∈ RH.Jitterbug.P t) ∧
    triple (![1, -t, 0] - ![1, t, 0]) (![t, 0, 1] - ![1, t, 0]) (![t, 0, -1] - ![1, t, 0]) = 4 * t * (1 - t) ∧
    (triple (![1, -t, 0] - ![1, t, 0]) (![t, 0, 1] - ![1, t, 0]) (![t, 0, -1] - ![1, t, 0]) = 0 ↔ t = 0 ∨ t = 1) := by
  have hd : triple (![1, -t, 0] - ![1, t, 0]) (![t, 0, 1] - ![1, t, 0]) (![t, 0, -1] - ![1, t, 0]) = 4 * t * (1 - t) := by
    simp [triple]
    ring
  refine ⟨⟨?_, ?_, ?_, ?_⟩, hd, ?_⟩
  · simp [RH.Jitterbug.P]
  · simp [RH.Jitterbug.P]
  · simp [RH.Jitterbug.P]
  · simp [RH.Jitterbug.P]
  · rw [hd]
    constructor
    · intro h
      rcases mul_eq_zero.1 h with h | h
      · left; linarith
      · right; linarith
    · rintro (h | h) <;> simp [h]

/-! ## Schwinger's term is a turn of the jitterbug -/

/-- **`RH.JitterbugPhase.magnet (−α/4) = RH.SpinSlip.magnet α`**: the magnet `2 + α/π` is the jitterbug turned by `−α/4`. -/
theorem schwinger_is_turn (α : ℝ) : RH.JitterbugPhase.magnet (-(α / 4)) = RH.SpinSlip.magnet α := by
  have h := RH.SpinSlip.angle_at_rest α
  rw [RH.RunningElectron.angle] at h
  have hp := pi_pos.ne'
  rw [RH.JitterbugPhase.magnet]
  have : RH.SpinSlip.magnet α = 2 + α / π := by
    field_simp at h
    field_simp
    linarith
  rw [this]
  field_simp
  ring

/-! ## The archimedean kernel is Bose ± Fermi -/

theorem alg_even {E : ℝ} (h : 1 < E) :
    E / (E ^ 2 - (E ^ 2)⁻¹) = (1 / ((E - E⁻¹) / 2) + 1 / ((E + E⁻¹) / 2)) / 4 ∧
      E / (E ^ 2 - (E ^ 2)⁻¹) = E / 2 * (1 / (E ^ 2 - 1) + 1 / (E ^ 2 + 1)) := by
  have h0 : E ≠ 0 := by positivity
  have h1 : E ^ 2 - 1 ≠ 0 := by nlinarith
  have h2 : E ^ 2 + 1 ≠ 0 := by positivity
  have h4 : E ^ 4 - 1 ≠ 0 := by have := one_lt_pow₀ h (by norm_num : (4 : ℕ) ≠ 0); linarith
  constructor <;> field_simp <;> ring

theorem alg_odd {E : ℝ} (h : 1 < E) :
    E⁻¹ / (E ^ 2 - (E ^ 2)⁻¹) = (1 / ((E - E⁻¹) / 2) - 1 / ((E + E⁻¹) / 2)) / 4 ∧
      E⁻¹ / (E ^ 2 - (E ^ 2)⁻¹) = E / 2 * (1 / (E ^ 2 - 1) - 1 / (E ^ 2 + 1)) := by
  have h0 : E ≠ 0 := by positivity
  have h1 : E ^ 2 - 1 ≠ 0 := by nlinarith
  have h2 : E ^ 2 + 1 ≠ 0 := by positivity
  have h4 : E ^ 4 - 1 ≠ 0 := by have := one_lt_pow₀ h (by norm_num : (4 : ℕ) ≠ 0); linarith
  constructor <;> field_simp <;> ring

theorem exp_forms {x : ℝ} :
    exp x = exp (x / 2) ^ 2 ∧ exp (-x) = (exp (x / 2) ^ 2)⁻¹ ∧ exp (-(x / 2)) = (exp (x / 2))⁻¹ ∧
      sinh (x / 2) = (exp (x / 2) - (exp (x / 2))⁻¹) / 2 ∧ cosh (x / 2) = (exp (x / 2) + (exp (x / 2))⁻¹) / 2 := by
  have ex : exp x = exp (x / 2) ^ 2 := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  refine ⟨ex, by rw [Real.exp_neg, ex], Real.exp_neg _, ?_, ?_⟩
  · rw [sinh_eq, Real.exp_neg]
  · rw [cosh_eq, Real.exp_neg]

/-- **`e^{x/2}/(eˣ − e^{−x}) = ¼(csch + sech)(x/2) = ½e^{x/2}(bose + fermi)(x)`.** -/
theorem kernel_bose_fermi {x : ℝ} (hx : 0 < x) :
    exp (x / 2) / (exp x - exp (-x)) = (1 / sinh (x / 2) + 1 / cosh (x / 2)) / 4 ∧
      exp (x / 2) / (exp x - exp (-x)) =
        exp (x / 2) / 2 * (RH.GravityLaw.RootIILimit.Planck.bose x + RH.RadiationEntropy.fermi x) := by
  obtain ⟨ex, emx, -, hs, hc⟩ := exp_forms (x := x)
  have hE : 1 < exp (x / 2) := one_lt_exp_iff.2 (by linarith)
  rw [RH.GravityLaw.RootIILimit.Planck.bose, RH.RadiationEntropy.fermi, hs, hc, emx, ex]
  exact alg_even hE

/-- **`e^{−x/2}/(eˣ − e^{−x}) = ¼(csch − sech)(x/2) = ½e^{x/2}(bose − fermi)(x)`**; the note's `ρ(−x)` is minus this. -/
theorem kernel_odd_bose_fermi {x : ℝ} (hx : 0 < x) :
    exp (-(x / 2)) / (exp x - exp (-x)) = (1 / sinh (x / 2) - 1 / cosh (x / 2)) / 4 ∧
      exp (-(x / 2)) / (exp x - exp (-x)) =
        exp (x / 2) / 2 * (RH.GravityLaw.RootIILimit.Planck.bose x - RH.RadiationEntropy.fermi x) ∧
      exp (-x / 2) / (exp (-x) - exp x) = -(exp (-(x / 2)) / (exp x - exp (-x))) := by
  obtain ⟨ex, emx, emh, hs, hc⟩ := exp_forms (x := x)
  have hE : 1 < exp (x / 2) := one_lt_exp_iff.2 (by linarith)
  refine ⟨?_, ?_, ?_⟩
  · rw [hs, hc, emh, emx, ex]
    exact (alg_odd hE).1
  · rw [RH.GravityLaw.RootIILimit.Planck.bose, RH.RadiationEntropy.fermi, emh, emx, ex]
    exact (alg_odd hE).2
  · rw [show -x / 2 = -(x / 2) by ring, show exp (-x) - exp x = -(exp x - exp (-x)) by ring, div_neg]

/-! ## The matter modes of 167 sit in the ergoregion of the hole of 2 -/

/-- **For every eigenvalue `λ ≠ 3` of the network at 167, the ergosurface of the hole of `2` at `λ/(2√2)` is at or outside its
outer horizon.** -/
theorem matter_in_ergoregion (i : Fin 15) (h3 : RH.GapSurvival.spec167 i ≠ 3) :
    ((2 + 1) / 4) ^ 2 - (√2 / 2) ^ 2 * (RH.GapSurvival.spec167 i / (2 * √2)) ^ 2 ≥ ((2 + 1) / 4) ^ 2 - (√2 / 2) ^ 2 := by
  refine (RH.ErgoTemp.ergo_outside_iff_ramanujan (p := 2) two_pos _).2 ?_
  have h := RH.OpenEnd.Resonances.cusp_ramanujan i h3
  have h8 : (2 * √2) ^ 2 = 8 := by rw [mul_pow, sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  have habs : RH.GapSurvival.spec167 i ^ 2 = |RH.GapSurvival.spec167 i| ^ 2 := (sq_abs _).symm
  nlinarith [abs_nonneg (RH.GapSurvival.spec167 i)]

end RH.FreshNuggets

end
