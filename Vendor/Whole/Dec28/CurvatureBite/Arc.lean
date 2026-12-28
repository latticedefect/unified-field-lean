import Mathlib

/-!
# The parallelogram on a sphere falls short, by what the curvature is

Tom, 2026-12-28: "prove the mass gap"; "opens up the curvature gap"; "how many inflation unfolds its done".

On a flat plane the two diagonals of a parallelogram have `ρ₊² + ρ₋² = 2ρ² + 2s²`. On the unit three-sphere, the group SU(2), they are shorter. With `cos ρ₊ = cos ρ cos s - t`, `cos ρ₋ = cos ρ cos s + t`:

* **`arc_convex`**: `arccos² x - x²/3` is convex on `[-1, 1]`.
* **`four_point`**: `ρ₊² + ρ₋² ≤ 2ρ² + 2s² - (2/3)(sin² ρ sin² s - t²)`. The bracket is the square of the cross product of the two vector parts: it is zero when the two elements commute.
-/

set_option autoImplicit false

noncomputable section

namespace RH.CurvatureBite

open Real Set

/-- `sin r - r cos r ≥ sin³ r/3` on `[0, π]`. -/
lemma sin_cube_le {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ π) : sin r ^ 3 / 3 ≤ sin r - r * cos r := by
  have hd : ∀ x : ℝ, HasDerivAt (fun r => sin r - r * cos r - sin r ^ 3 / 3) (sin x * (x - sin x * cos x)) x := fun x => by
    have h := ((hasDerivAt_sin x).sub ((hasDerivAt_id x).mul (hasDerivAt_cos x))).sub (((hasDerivAt_sin x).pow 3).div_const 3)
    refine h.congr_deriv ?_
    simp; ring
  have hm : MonotoneOn (fun r => sin r - r * cos r - sin r ^ 3 / 3) (Icc 0 π) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 π) (fun x _ => (hd x).continuousAt.continuousWithinAt) (fun x _ => (hd x).differentiableAt.differentiableWithinAt) fun x hx => ?_
    rw [interior_Icc] at hx
    rw [(hd x).deriv]
    refine mul_nonneg (sin_nonneg_of_nonneg_of_le_pi hx.1.le hx.2.le) ?_
    have h2 := sin_le (by linarith [hx.1] : 0 ≤ 2 * x)
    rw [sin_two_mul] at h2; linarith
  have h := hm (left_mem_Icc.2 pi_pos.le) ⟨h0, h1⟩ h0
  simp at h; linarith

/-- `r/sin r + cos r/3` grows on `(0, π)`. -/
lemma turn_mono : MonotoneOn (fun r => r / sin r + cos r / 3) (Ioo 0 π) := by
  have hd : ∀ x ∈ Ioo 0 π, HasDerivAt (fun r => r / sin r + cos r / 3) ((sin x - x * cos x) / sin x ^ 2 - sin x / 3) x := fun x hx => by
    have hs := (sin_pos_of_mem_Ioo hx).ne'
    refine (((hasDerivAt_id x).div (hasDerivAt_sin x) hs).add ((hasDerivAt_cos x).div_const 3)).congr_deriv ?_
    simp; ring
  refine monotoneOn_of_deriv_nonneg (convex_Ioo 0 π) (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
    (fun x hx => by rw [interior_Ioo] at hx; exact (hd x hx).differentiableAt.differentiableWithinAt) fun x hx => ?_
  rw [interior_Ioo] at hx
  have hs := sin_pos_of_mem_Ioo hx
  rw [(hd x hx).deriv, sub_nonneg, le_div_iff₀ (by positivity)]
  have := sin_cube_le hx.1.le hx.2.le
  calc sin x / 3 * sin x ^ 2 = sin x ^ 3 / 3 := by ring
    _ ≤ _ := this

/-- **The square of the arc, less a third of the square of the cosine, is convex.** -/
theorem arc_convex : ConvexOn ℝ (Icc (-1) 1) fun x => arccos x ^ 2 - x ^ 2 / 3 := by
  have hd : ∀ x ∈ Ioo (-1 : ℝ) 1, HasDerivAt (fun x => arccos x ^ 2 - x ^ 2 / 3) (-2 * (arccos x / sin (arccos x) + cos (arccos x) / 3)) x := fun x hx => by
    have h := ((hasDerivAt_arccos hx.1.ne' hx.2.ne).pow 2).sub (((hasDerivAt_id x).pow 2).div_const 3)
    refine h.congr_deriv ?_
    rw [sin_arccos, cos_arccos hx.1.le hx.2.le]
    simp; ring
  refine MonotoneOn.convexOn_of_deriv (convex_Icc _ _) (((continuous_arccos.pow 2).sub ((continuous_id.pow 2).div_const 3)).continuousOn) (fun x hx => ?_) fun x hx y hy hxy => ?_
  · rw [interior_Icc] at hx; exact (hd x hx).differentiableAt.differentiableWithinAt
  · rw [interior_Icc] at hx hy
    rw [(hd x hx).deriv, (hd y hy).deriv]
    have hmem : ∀ z ∈ Ioo (-1 : ℝ) 1, arccos z ∈ Ioo 0 π := fun z hz => ⟨arccos_pos.2 hz.2, lt_of_le_of_ne (arccos_le_pi z) fun h => absurd (arccos_eq_pi.1 h) (not_le.2 hz.1)⟩
    have h := turn_mono (hmem y hy) (hmem x hx) (antitone_arccos hxy)
    simp only at h
    linarith

/-- **The two diagonals on the sphere**, for sides `ρ, s ≤ π/2`. -/
theorem four_point {ρ s t : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ π / 2) (h2 : 0 ≤ s) (h3 : s ≤ π / 2) (ht : |t| ≤ sin ρ * sin s) :
    arccos (cos ρ * cos s - t) ^ 2 + arccos (cos ρ * cos s + t) ^ 2 ≤ 2 * ρ ^ 2 + 2 * s ^ 2 - 2 / 3 * ((sin ρ * sin s) ^ 2 - t ^ 2) := by
  set c := cos ρ * cos s with hc
  set T := sin ρ * sin s with hT
  have hT0 : 0 ≤ T := (abs_nonneg t).trans ht
  have e1 : c - T = cos (ρ + s) := by rw [cos_add]
  have e2 : c + T = cos (ρ - s) := by rw [cos_sub]
  have a1 : arccos (c - T) ^ 2 = (ρ + s) ^ 2 := by rw [e1, arccos_cos (by linarith) (by linarith)]
  have a2 : arccos (c + T) ^ 2 = (ρ - s) ^ 2 := by
    rw [e2, ← cos_abs, arccos_cos (abs_nonneg _) (abs_le.2 ⟨by linarith, by linarith⟩), sq_abs]
  have m1 : c - T ∈ Icc (-1 : ℝ) 1 := by rw [e1]; exact ⟨neg_one_le_cos _, cos_le_one _⟩
  have m2 : c + T ∈ Icc (-1 : ℝ) 1 := by rw [e2]; exact ⟨neg_one_le_cos _, cos_le_one _⟩
  have hb := abs_le.1 ht
  have key : (arccos (c - t) ^ 2 - (c - t) ^ 2 / 3) + (arccos (c + t) ^ 2 - (c + t) ^ 2 / 3) ≤ (arccos (c - T) ^ 2 - (c - T) ^ 2 / 3) + (arccos (c + T) ^ 2 - (c + T) ^ 2 / 3) := by
    rcases hT0.eq_or_lt with hz | hpos
    · have : t = 0 := by rw [← abs_eq_zero]; exact le_antisymm (by rw [hz]; exact ht) (abs_nonneg t)
      rw [this, ← hz]
    · set l := (1 + t / T) / 2 with hl
      have l0 : 0 ≤ l := by
        have : -1 ≤ t / T := by rw [le_div_iff₀ hpos]; linarith
        rw [hl]; linarith
      have l1 : 0 ≤ 1 - l := by
        have : t / T ≤ 1 := by rw [div_le_one hpos]; exact hb.2
        rw [hl]; linarith
      have p1 := arc_convex.2 m2 m1 l0 l1 (by ring)
      have p2 := arc_convex.2 m2 m1 l1 l0 (by ring)
      simp only [smul_eq_mul] at p1 p2
      have q1 : l * (c + T) + (1 - l) * (c - T) = c + t := by rw [hl]; field_simp; ring
      have q2 : (1 - l) * (c + T) + l * (c - T) = c - t := by rw [hl]; field_simp; ring
      rw [q1] at p1; rw [q2] at p2
      linarith
  rw [a1, a2] at key
  nlinarith

/-- The diagonals lie between the difference and the sum of the sides. -/
theorem diag_between {ρ s t : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ π / 2) (h2 : 0 ≤ s) (h3 : s ≤ π / 2) (ht : |t| ≤ sin ρ * sin s) :
    ρ - s ≤ arccos (cos ρ * cos s + t) ∧ arccos (cos ρ * cos s + t) ≤ ρ + s := by
  have hb := abs_le.1 ht
  constructor
  · rcases le_total ρ s with h | h
    · exact (by linarith : ρ - s ≤ 0).trans (arccos_nonneg _)
    · rw [← arccos_cos (by linarith : 0 ≤ ρ - s) (by linarith), cos_sub]
      exact antitone_arccos (by linarith)
  · rw [← arccos_cos (by linarith : 0 ≤ ρ + s) (by linarith), cos_add]
    exact antitone_arccos (by linarith)

end RH.CurvatureBite

end
