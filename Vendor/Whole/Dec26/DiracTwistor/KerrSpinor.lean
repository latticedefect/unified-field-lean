import Vendor.Whole.Dec26.DiracTwistor.DiracTwistor

/-!
# The Dirac field of a spinning hole is one over its complex distance, along its light

Tom, 2026-12-26: "we don't have dirac twistor in here".

`Φ` is Kerr's quadric (`RH.PenroseTwistor.kerrFun`), whose zeros are the two principal light directions `Y₁`, `Y₂` of the hole. Here the twistor function is `1/Φ` and the
path is a circle that separates them.

* `kerr_weyl`: the field solves Dirac's equation wherever the circle misses the zeros.
* **`kerr_value`**: by Cauchy's formula its components are `Y₁ᵏ/(r − i a cos θ)`, up to `−√2 π i`.
* **`kerr_spinor`**: so off the ring and the axis `(1, Y₁)/(r − i a cos θ)` is a solution of Dirac's equation: a spinor along the hole's light, with the strength
  one over the complex distance (`RH.PenroseTwistor.complex_distance`).
* **`kerr_potential_is_spinor`**: the first component is the hole's gravity: `g_tt + 1` of the tree's Kerr metric is its real part, times `√2 M i/π` before the real part is taken.

**What it teaches.** The zeros of one twistor function are the hole's light, and the residue of its inverse is at once the potential `2M/r` at the complex distance and
the neutrino's first component; the second component is that potential times the light direction.

**Triviality check.** Neither the equation nor the value is put in: the equation is `weyl_field`, the value is Cauchy's formula with the discriminant `complex_distance`.
`kerr_potential_is_spinor` is `kerr_dt_eq_re` with that value.

What is not here: Dirac's equation in the curved Kerr metric (this is flat space, with the hole as a source at a complex place); `1/Φ` has the homogeneity of spin `0`,
so for spin `½` the field depends on the axis chosen, and it grows without bound at the half axis where `Y₁` is infinite. The photon and the graviton of the hole,
from `1/Φ²` and `1/Φ³`, are in `HoleFields.lean`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.DiracTwistor

open Complex Filter Topology MeasureTheory Set Metric RH.PenroseTwistor

/-- The contour field of the twistor function `1/Φ`, `Φ` Kerr's quadric: `∮ Yᵏ/Φ(twistor p Y) dY` on the circle `|Y − c| = R`. -/
def kerrField (a : ℝ) (c : ℂ) (R : ℝ) (k : ℕ) (p : Pt) : ℂ :=
  field (fun T => (kerrFun a T)⁻¹) (fun θ => circleMap c R θ ^ k * deriv (circleMap c R) θ) (circleMap c R) 0 (2 * Real.pi) p

theorem kerrField_eq (a : ℝ) (c : ℂ) (R : ℝ) (k : ℕ) : kerrField a c R k =
    field (fun T => (kerrFun a T)⁻¹) (fun θ => circleMap c R θ ^ k * deriv (circleMap c R) θ) (circleMap c R) 0 (2 * Real.pi) := rfl

theorem kerrField_eq_circleIntegral (a : ℝ) (c : ℂ) (R : ℝ) (k : ℕ) (p : Pt) :
    kerrField a c R k p = ∮ Y in C(c, R), Y ^ k * (kerrFun a (twistor p Y))⁻¹ := by
  unfold kerrField field circleIntegral
  refine intervalIntegral.integral_congr fun θ _ => ?_
  simp only [smul_eq_mul]; ring

theorem contDiffAt_inv_kerrFun {a : ℝ} {T : ℂ × ℂ × ℂ} (h : kerrFun a T ≠ 0) (n : WithTop ℕ∞) :
    ContDiffAt ℂ n (fun T => (kerrFun a T)⁻¹) T := by
  refine ContDiffAt.inv ?_ h
  unfold kerrFun
  fun_prop

theorem kerr_weyl {a : ℝ} {c : ℂ} {R : ℝ} {p : Pt} (h : ∀ Y ∈ sphere c |R|, kerrFun a (twistor p Y) ≠ 0) (k : ℕ) :
    Weyl (kerrField a c R k) (kerrField a c R (k + 1)) p := by
  have hg : Continuous fun θ => circleMap c R θ ^ k * deriv (circleMap c R) θ := by
    simp only [deriv_circleMap]
    fun_prop
  have e : kerrField a c R (k + 1) = field (fun T => (kerrFun a T)⁻¹)
      (fun θ => circleMap c R θ * (circleMap c R θ ^ k * deriv (circleMap c R) θ)) (circleMap c R) 0 (2 * Real.pi) := by
    rw [kerrField_eq]
    congr 1
    funext θ
    ring
  have hf : ∀ θ ∈ uIcc 0 (2 * Real.pi), ContDiffAt ℂ 1 (fun T => (kerrFun a T)⁻¹) (twistor p (circleMap c R θ)) := fun θ _ =>
    contDiffAt_inv_kerrFun (h _ (circleMap_mem_sphere' c R θ)) 1
  have key := weyl_field hg (continuous_circleMap c R) hf
  rw [e, kerrField_eq]
  exact key

section Real

variable {a t x y z r θ : ℝ} {Y₁ Y₂ : ℂ}

theorem quadric_factor (hxy : x ^ 2 + y ^ 2 = (r ^ 2 + a ^ 2) * Real.sin θ ^ 2) (hz : z = r * Real.cos θ)
    (h0 : (x : ℂ) - I * y ≠ 0) (h1 : (x - I * y) * Y₁ + (z - I * a) = r - I * (a * Real.cos θ : ℝ))
    (h2 : (x - I * y) * Y₂ + (z - I * a) = -(r - I * (a * Real.cos θ : ℝ))) (Y : ℂ) :
    quadric a x y z Y = (x - I * y) * ((Y - Y₁) * (Y - Y₂)) := by
  have hd := complex_distance hxy hz
  generalize (r : ℂ) - I * (a * Real.cos θ : ℝ) = ρ at *
  apply mul_left_cancel₀ h0
  unfold quadric
  linear_combination ((x - I * y) * (Y - Y₂)) * h1 + ((x - I * y) * Y + (z - I * a) - ρ) * h2 - hd + (y : ℂ) ^ 2 * I_sq

variable {c : ℂ} {R : ℝ}

/-- Where the circle separates the two principal light directions, Kerr's function has no zero on it. -/
theorem kerrFun_ne_zero (hxy : x ^ 2 + y ^ 2 = (r ^ 2 + a ^ 2) * Real.sin θ ^ 2) (hz : z = r * Real.cos θ)
    (h0 : (x : ℂ) - I * y ≠ 0) (h1 : (x - I * y) * Y₁ + (z - I * a) = r - I * (a * Real.cos θ : ℝ))
    (h2 : (x - I * y) * Y₂ + (z - I * a) = -(r - I * (a * Real.cos θ : ℝ))) (hin : Y₁ ∈ ball c R) (hout : Y₂ ∉ closedBall c R) :
    ∀ Y ∈ sphere c R, kerrFun a (twistor (nullPt t x y z) Y) ≠ 0 := by
  intro Y hY
  rw [kerrFun_eq_quadric, quadric_factor hxy hz h0 h1 h2]
  have n1 : Y - Y₁ ≠ 0 := sub_ne_zero.2 fun h => by
    rw [mem_sphere, h] at hY; rw [mem_ball, hY] at hin; exact lt_irrefl _ hin
  have n2 : Y - Y₂ ≠ 0 := sub_ne_zero.2 fun h => hout (h ▸ sphere_subset_closedBall hY)
  exact div_ne_zero (neg_ne_zero.2 (mul_ne_zero h0 (mul_ne_zero n1 n2))) sqrt_two_ne

/-- **The value of the field**: `Yᵏ` over the complex distance, times `−√2 π i`, at the light direction `Y₁` inside the circle. -/
theorem kerr_value (hxy : x ^ 2 + y ^ 2 = (r ^ 2 + a ^ 2) * Real.sin θ ^ 2) (hz : z = r * Real.cos θ)
    (h0 : (x : ℂ) - I * y ≠ 0) (h1 : (x - I * y) * Y₁ + (z - I * a) = r - I * (a * Real.cos θ : ℝ))
    (h2 : (x - I * y) * Y₂ + (z - I * a) = -(r - I * (a * Real.cos θ : ℝ))) (hin : Y₁ ∈ ball c R) (hout : Y₂ ∉ closedBall c R)
    (k : ℕ) : kerrField a c R k (nullPt t x y z) = -((√2 : ℝ) * Real.pi * I) * (Y₁ ^ k / (r - I * (a * Real.cos θ : ℝ))) := by
  have hR : 0 ≤ R := (dist_nonneg.trans_lt (mem_ball.1 hin)).le
  have hden : ((x : ℂ) - I * y) * (Y₁ - Y₂) = 2 * (r - I * (a * Real.cos θ : ℝ)) := by linear_combination h1 - h2
  have e : (∮ Y in C(c, R), Y ^ k * (kerrFun a (twistor (nullPt t x y z) Y))⁻¹) =
      ∮ Y in C(c, R), (Y - Y₁)⁻¹ • (-(√2 : ℝ) * Y ^ k * ((x - I * y) * (Y - Y₂))⁻¹) := by
    refine circleIntegral.integral_congr hR fun Y _ => ?_
    simp only [kerrFun_eq_quadric, quadric_factor hxy hz h0 h1 h2, smul_eq_mul]
    generalize Y - Y₁ = A
    generalize Y - Y₂ = B
    generalize (x : ℂ) - I * y = w
    rw [inv_div]
    ring
  have hd : DifferentiableOn ℂ (fun Y : ℂ => -(√2 : ℝ) * Y ^ k * ((x - I * y) * (Y - Y₂))⁻¹) (closedBall c R) := by
    intro Y hY
    have n2 : ((x : ℂ) - I * y) * (Y - Y₂) ≠ 0 := mul_ne_zero h0 (sub_ne_zero.2 fun h => hout (h ▸ hY))
    refine DifferentiableAt.differentiableWithinAt (DifferentiableAt.mul (by fun_prop) (DifferentiableAt.inv (by fun_prop) n2))
  rw [kerrField_eq_circleIntegral, e, hd.circleIntegral_sub_inv_smul hin, hden, smul_eq_mul]
  generalize (r : ℂ) - I * (a * Real.cos θ : ℝ) = ρ
  ring

/-- **The Dirac field of Kerr's hole.** Off the ring and the axis take the circle about the light direction `Y₁` that stops half way to the other
one. The twistor function `1/Φ` gives there a solution of Dirac's equation, and its two components are `(1, Y₁)/(r − i a cos θ)`, up to
`−√2 π i`: one over the complex distance, along the hole's light. -/
theorem kerr_spinor (hxy : x ^ 2 + y ^ 2 = (r ^ 2 + a ^ 2) * Real.sin θ ^ 2) (hz : z = r * Real.cos θ)
    (h0 : (x : ℂ) - I * y ≠ 0) (h1 : (x - I * y) * Y₁ + (z - I * a) = r - I * (a * Real.cos θ : ℝ))
    (h2 : (x - I * y) * Y₂ + (z - I * a) = -(r - I * (a * Real.cos θ : ℝ))) (hρ : (r : ℂ) - I * (a * Real.cos θ : ℝ) ≠ 0) :
    ∃ R > 0, (∀ k, Weyl (kerrField a Y₁ R k) (kerrField a Y₁ R (k + 1)) (nullPt t x y z)) ∧
      kerrField a Y₁ R 0 (nullPt t x y z) = -((√2 : ℝ) * Real.pi * I) * (1 / (r - I * (a * Real.cos θ : ℝ))) ∧
      kerrField a Y₁ R 1 (nullPt t x y z) = -((√2 : ℝ) * Real.pi * I) * (Y₁ / (r - I * (a * Real.cos θ : ℝ))) := by
  have hne : Y₁ ≠ Y₂ := by
    rintro rfl
    exact hρ (by linear_combination (h2 - h1) / 2)
  have hpos : 0 < dist Y₂ Y₁ := dist_pos.2 hne.symm
  have hin : Y₁ ∈ ball Y₁ (dist Y₂ Y₁ / 2) := mem_ball_self (by positivity)
  have hout : Y₂ ∉ closedBall Y₁ (dist Y₂ Y₁ / 2) := by rw [mem_closedBall]; linarith
  refine ⟨dist Y₂ Y₁ / 2, by positivity, fun k => kerr_weyl ?_ k, ?_, ?_⟩
  · rw [abs_of_pos (by positivity)]
    exact kerrFun_ne_zero hxy hz h0 h1 h2 hin hout
  · rw [kerr_value hxy hz h0 h1 h2 hin hout, pow_zero]
  · rw [kerr_value hxy hz h0 h1 h2 hin hout, pow_one]

/-- **The hole's gravity is the first component of its Dirac field**: `g_tt + 1`, for the tree's Kerr metric, is the real part of `√2 M i/π` times it. -/
theorem kerr_potential_is_spinor (M : ℝ) (hxy : x ^ 2 + y ^ 2 = (r ^ 2 + a ^ 2) * Real.sin θ ^ 2) (hz : z = r * Real.cos θ)
    (h0 : (x : ℂ) - I * y ≠ 0) (h1 : (x - I * y) * Y₁ + (z - I * a) = r - I * (a * Real.cos θ : ℝ))
    (h2 : (x - I * y) * Y₂ + (z - I * a) = -(r - I * (a * Real.cos θ : ℝ))) (hin : Y₁ ∈ ball c R) (hout : Y₂ ∉ closedBall c R) :
    RH.QueensKerr.kerr M a r θ 1 0 0 0 = ((√2 : ℝ) * M * I / Real.pi * kerrField a c R 0 (nullPt t x y z)).re - 1 := by
  rw [kerr_dt_eq_re, kerr_value hxy hz h0 h1 h2 hin hout]
  congr 2
  have hs := sqrt_two_sq
  have hp : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  push_cast
  generalize (r : ℂ) - I * (a * Complex.cos θ) = ρ
  rw [show ((√2 : ℝ) : ℂ) * M * I / Real.pi * (-((√2 : ℝ) * Real.pi * I) * (Y₁ ^ 0 / ρ)) =
    -(((√2 : ℝ) : ℂ) ^ 2 * I ^ 2) * M * (Real.pi / Real.pi) / ρ by ring, hs, I_sq, div_self hp]
  ring

end Real

end RH.DiracTwistor
