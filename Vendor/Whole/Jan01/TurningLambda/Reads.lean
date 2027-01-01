import Vendor.Whole.Jan01.TurningLambda.Hole
import Vendor.Whole.Jan01.ClosedSums.MassSpin

/-!
# What the curvature of a turning hole with `Λ` reads

**In plain words.** The curvature of the hole is the curvature of empty expanding space, the same in every plane, plus the tide of the hole. The tide is the one of Kerr's hole without `Λ`, to the letter: `Ψ₂ = −M/(r − i a cos θ)³`. So `Λ` is not seen in the tide, and mass and spin are not seen in the rest.

* **`four_numbers`**: the whole curvature, all planes: along time and radius and along the sphere `k − 2 Re Ψ₂`, in the four mixed planes `k + Re Ψ₂`, and the twist `−Im Ψ₂`.
* **`reads_both`**: read off the metric: `meridian + i · turning = k + Ψ₂`. With `k = 0` it is `RH.ClosedSums.reads_weyl`.
* **`same_hole_lambda`**: outside `|a|`, off the equator, at one place: two such holes with the same Ricci tensor and the same two components of curvature have the same `Λ`, the same mass and the same spin.

**What it teaches.** For the hole at rest this is the splitting in `Derivations/MassReading.lean` of github.com/emad-ii/physics (`static`): constant curvature plus `M/r³` times a fixed tide. With spin the same sentence holds with `r` replaced by the complex distance `r − i a cos θ`, and nothing else changes, although the metric itself changes in
two places.

**Triviality check.** `four_numbers` is four identities of rational functions; the curvature itself is `curvature_turn`. That the Weyl tensor is conformally and `Λ`-blind in this sense is known for this metric.
-/

set_option autoImplicit false

noncomputable section

namespace RH.TurningLambda

open RH.GravityLaw RH.GravityLaw.KerrVacuum RH.GravityLaw.Covariance Matrix
open RH.HoleComplexTime (weyl)
open RH.ClosedSums (meridian sect weyl_parts cube_reads dist_ne)

variable {a M k : ℝ} {Q P : ℝ → ℝ} {q : Coord 4}

/-- The meridian's own curvature, for any two functions. -/
theorem meridian_turn (hq : q ∈ turnDomain a Q P) (hQ : ContDiffAt ℝ 2 Q (q 1)) (hP : ContDiffAt ℝ 2 P (q 2)) :
    meridian (turn a Q P) q = nC a (q 1) (q 2) (Sg a q) (Q (q 1)) (P (q 2)) (deriv Q (q 1)) (deriv P (q 2)) := by
  have S0 := hq.1
  have Q0 := hq.2.1
  have P0 := hq.2.2
  obtain ⟨-, -, -, -, -, s12, -, -⟩ := planes_sum a (q 1) (q 2) (turnC a Q P q) (curvF_anti _ _ _ _ _ _ _ _)
  have g11 : turn a Q P q 1 1 = Sg a q / Q (q 1) := rfl
  have g22 : turn a Q P q 2 2 = Sg a q / P (q 2) := rfl
  have g12 : turn a Q P q 1 2 = 0 := rfl
  have h : riemM (turn a Q P) 1 2 q 1 2 = nC a (q 1) (q 2) (Sg a q) (Q (q 1)) (P (q 2)) (deriv Q (q 1)) (deriv P (q 2)) * (Sg a q / P (q 2)) := by
    rw [curvature_turn hq hQ hP, s12]
    simp only [Matrix.mul_apply, turnC, phi, curvF, tE, tEi]
    entries; ring
  rw [meridian, sect, Identities.riemannLow_eq, Matrix.mul_apply, Fin.sum_univ_four, h, g11, g22, g12]
  have g10 : turn a Q P q 1 0 = 0 := rfl
  have g13 : turn a Q P q 1 3 = 0 := rfl
  rw [g10, g13]
  field_simp; ring

/-- The twist, for any two functions. -/
theorem turning_turn (hq : q ∈ turnDomain a Q P) (hQ : ContDiffAt ℝ 2 Q (q 1)) (hP : ContDiffAt ℝ 2 P (q 2)) :
    RH.ClosedSums.turning (turn a Q P) q = -nT a (q 1) (q 2) (Sg a q) (Q (q 1)) (P (q 2)) (deriv Q (q 1)) (deriv P (q 2)) := by
  have S0 := hq.1
  have Q0 := hq.2.1
  have P0 := hq.2.2
  have Sp : 0 < Sg a q := lt_of_le_of_ne (by unfold Sg; positivity) (Ne.symm S0)
  obtain ⟨-, -, -, -, s03, -, -, -⟩ := planes_sum a (q 1) (q 2) (turnC a Q P q) (curvF_anti _ _ _ _ _ _ _ _)
  have hS : q 1 ^ 2 + a ^ 2 * q 2 ^ 2 = Sg a q := rfl
  have g11 : turn a Q P q 1 1 = Sg a q / Q (q 1) := rfl
  have g12 : turn a Q P q 1 2 = 0 := rfl
  have g10 : turn a Q P q 1 0 = 0 := rfl
  have g13 : turn a Q P q 1 3 = 0 := rfl
  have h : riemM (turn a Q P) 0 3 q 1 2 = Sg a q * (-(nT a (q 1) (q 2) (Sg a q) (Q (q 1)) (P (q 2)) (deriv Q (q 1)) (deriv P (q 2)) * (-Q (q 1) / Sg a q))) := by
    rw [curvature_turn hq hQ hP, s03, hS]
    simp only [Matrix.mul_apply, turnC, phi, curvF, tE, tEi, Matrix.smul_apply, smul_eq_mul]
    entries; ring
  rw [RH.ClosedSums.turning, Identities.riemannLow_eq, Matrix.mul_apply, Fin.sum_univ_four, h, g11, g12, g10, g13, det_turn hq, neg_neg, Real.sqrt_sq Sp.le]
  field_simp; ring

/-- The real and the imaginary part of the tide. -/
def tideRe (M a : ℝ) (q : Coord 4) : ℝ := -(M * q 1 * (q 1 ^ 2 - 3 * (a * q 2) ^ 2)) / (q 1 ^ 2 + (a * q 2) ^ 2) ^ 3
def tideIm (M a : ℝ) (q : Coord 4) : ℝ := -(M * (a * q 2) * (3 * q 1 ^ 2 - (a * q 2) ^ 2)) / (q 1 ^ 2 + (a * q 2) ^ 2) ^ 3

/-- **The whole curvature is that of empty space plus the tide of Kerr's hole.** -/
theorem four_numbers (hS : Sg a q ≠ 0) :
    nA a (q 1) (q 2) (Sg a q) (QL M a k (q 1)) (PL a k (q 2)) (deriv (QL M a k) (q 1)) (deriv (deriv (QL M a k)) (q 1)) = k - 2 * tideRe M a q ∧
    nB a (q 1) (q 2) (Sg a q) (QL M a k (q 1)) (PL a k (q 2)) (deriv (PL a k) (q 2)) (deriv (deriv (PL a k)) (q 2)) = k - 2 * tideRe M a q ∧
    nC a (q 1) (q 2) (Sg a q) (QL M a k (q 1)) (PL a k (q 2)) (deriv (QL M a k) (q 1)) (deriv (PL a k) (q 2)) = k + tideRe M a q ∧
    nT a (q 1) (q 2) (Sg a q) (QL M a k (q 1)) (PL a k (q 2)) (deriv (QL M a k) (q 1)) (deriv (PL a k) (q 2)) = -tideIm M a q := by
  have e : q 1 ^ 2 + (a * q 2) ^ 2 = Sg a q := by rw [Sg]; ring
  have hs : Sg a q = q 1 ^ 2 + a ^ 2 * q 2 ^ 2 := rfl
  rw [deriv2_QL, deriv2_PL, deriv_QL, deriv_PL]
  simp only [nA, nB, nC, nT, tideRe, tideIm, QL, PL, e]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> field_simp <;> rw [hs] <;> ring

/-- **Read off the metric**: `meridian + i · turning = k + Ψ₂`, `Ψ₂ = −M/(r − i a cos θ)³` as without `Λ`. -/
theorem reads_both {p : Coord 4} (hp : cosChart p ∈ holeDomain M a k) :
    (meridian (turning M a k) (cosChart p) : ℂ) + (RH.ClosedSums.turning (turning M a k) (cosChart p) : ℂ) * Complex.I = k + weyl M a (p 1) (p 2) := by
  obtain ⟨-, -, c, t⟩ := four_numbers (M := M) (k := k) hp.1
  have hS : p 1 ^ 2 + (a * Real.cos (p 2)) ^ 2 ≠ 0 := by have := hp.1; rw [Sg] at this; rwa [mul_pow]
  rw [turning, meridian_turn hp (smooth_QL M a k).contDiffAt (smooth_PL a k).contDiffAt, turning_turn hp (smooth_QL M a k).contDiffAt (smooth_PL a k).contDiffAt, c, t, neg_neg, weyl_parts _ _ _ _ hS]
  have e1 : tideRe M a (cosChart p) = -(M * p 1 * (p 1 ^ 2 - 3 * (a * Real.cos (p 2)) ^ 2)) / (p 1 ^ 2 + (a * Real.cos (p 2)) ^ 2) ^ 3 := rfl
  have e2 : tideIm M a (cosChart p) = -(M * (a * Real.cos (p 2)) * (3 * p 1 ^ 2 - (a * Real.cos (p 2)) ^ 2)) / (p 1 ^ 2 + (a * Real.cos (p 2)) ^ 2) ^ 3 := rfl
  rw [e1, e2, Complex.ofReal_add, add_assoc]

/-- **One place tells all three**: `Λ` from Ricci, and then the mass and the spin from the tide. -/
theorem same_hole_lambda {M' a' k' : ℝ} {p : Coord 4} (hM : 0 < M) (hM' : 0 < M') (ha : |a| ≤ p 1) (ha' : |a'| ≤ p 1) (hr : 0 < p 1) (hc : Real.cos (p 2) ≠ 0) (hp : cosChart p ∈ holeDomain M a k) (hp' : cosChart p ∈ holeDomain M' a' k')
    (hR : scalarCurvature (turning M a k) (cosChart p) = scalarCurvature (turning M' a' k') (cosChart p)) (h1 : meridian (turning M a k) (cosChart p) = meridian (turning M' a' k') (cosChart p))
    (h2 : RH.ClosedSums.turning (turning M a k) (cosChart p) = RH.ClosedSums.turning (turning M' a' k') (cosChart p)) : k = k' ∧ M = M' ∧ a = a' := by
  have sc : ∀ {M a k : ℝ}, cosChart p ∈ holeDomain M a k → scalarCurvature (turning M a k) (cosChart p) = 12 * k := fun {M a k} h => by
    have hd : IsUnit (turning M a k (cosChart p)).det := by rw [turning, det_turn h]; exact isUnit_iff_ne_zero.2 (neg_ne_zero.2 (pow_ne_zero 2 h.1))
    have := AdsHole.scalarCurvature_of_einstein (c := 3 * k) (turn_symm a (QL M a k) (PL a k) (cosChart p)) hd (isEinstein_turning M a k _ h)
    refine this.trans ?_
    push_cast; ring
  rw [sc hp, sc hp'] at hR
  have hk : k = k' := by linarith
  have e := reads_both hp
  have e' := reads_both hp'
  rw [h1, h2, e', hk] at e
  have w : weyl M a (p 1) (p 2) = weyl M' a' (p 1) (p 2) := (add_left_cancel e).symm
  have b : ∀ {a : ℝ}, |a| ≤ p 1 → |a * Real.cos (p 2)| ≤ p 1 := fun {a} h => by
    rw [abs_mul]; nlinarith [Real.abs_cos_le_one (p 2), abs_nonneg a, abs_nonneg (Real.cos (p 2))]
  rw [weyl, weyl, div_eq_div_iff (pow_ne_zero 3 (dist_ne hr.ne' _)) (pow_ne_zero 3 (dist_ne hr.ne' _))] at w
  obtain ⟨m, s⟩ := cube_reads hr hM hM' (b ha) (b ha') (by linear_combination -w)
  exact ⟨hk, m, mul_right_cancel₀ hc s⟩

end RH.TurningLambda
