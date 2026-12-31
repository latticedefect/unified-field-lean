import Vendor.Whole.Dec30.FreeString.Defs

/-!
# The height, invariant under the reflections of the table

* `exists_height`: the largest value of `log Im` on the orbit of a point under the reflection group `W`. It is `W`-invariant, 1-Lipschitz for the
  distance of `ℍ`, and equal to `log Im z` on the tile, because `|cz + d| ≥ 1` there.
* `height`: this function. `cosObs M p`: the observable `M cos(p · height z)`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.GravityLaw.FreeString

open MeasureTheory Set UpperHalfPlane Filter RH.BilliardBound RH.GravityLaw.ManyPoints RH.GravityLaw.RootIILimit RH.GravityLaw.CircleTime

open scoped Topology InnerProductSpace NNReal ComplexConjugate Real MatrixGroups

/-- The height after an element of `W` is `y/|cz + d|²` with integers `c, d`, not both zero. -/
theorem im_W_smul (g : W) (z : ℍ) : ∃ c d : ℤ, (c ≠ 0 ∨ d ≠ 0) ∧
    (g • z).im = z.im / ((c * z.re + d) ^ 2 + (c * z.im) ^ 2) := by
  obtain ⟨s, h⟩ := W_cases g
  have him : (g • z).im = (s • z).im := by
    rcases h with h | h
    · rw [h.2]
    · rw [h.2, J_im]
  refine ⟨s 1 0, s 1 1, ?_, ?_⟩
  · by_contra hc
    push Not at hc
    have h2 : s.1 0 0 * s.1 1 1 - s.1 0 1 * s.1 1 0 = 1 := (Matrix.det_fin_two s.1).symm.trans s.2
    have h3 : s.1 1 0 = 0 := hc.1
    have h4 : s.1 1 1 = 0 := hc.2
    rw [h3, h4] at h2
    simp at h2
  · rw [him, ModularGroup.im_smul_eq_div_normSq, ModularGroup.denom_apply, Complex.normSq_apply]
    congr 1
    simp
    ring

theorem im_W_smul_le (g : W) (z : ℍ) : (g • z).im ≤ max z.im (z.im)⁻¹ := by
  obtain ⟨c, d, hcd, h⟩ := im_W_smul g z
  have hy := z.im_pos
  rw [h]
  by_cases hc : c = 0
  · have hd : (1 : ℝ) ≤ (d : ℝ) ^ 2 := by
      have : (1 : ℤ) ≤ d ^ 2 := by
        have := hcd.resolve_left (not_not.2 hc)
        have := sq_pos_of_ne_zero this
        omega
      exact_mod_cast this
    refine le_max_of_le_left (div_le_self hy.le ?_)
    rw [hc]; simpa using hd
  · have hc1 : (1 : ℝ) ≤ (c : ℝ) ^ 2 := by
      have : (1 : ℤ) ≤ c ^ 2 := by
        have := sq_pos_of_ne_zero hc
        omega
      exact_mod_cast this
    refine le_max_of_le_right ?_
    have h1 : z.im ^ 2 ≤ (c * z.re + d) ^ 2 + (c * z.im) ^ 2 := by
      nlinarith [sq_nonneg ((c : ℝ) * z.re + d), sq_nonneg z.im]
    calc z.im / ((c * z.re + d) ^ 2 + (c * z.im) ^ 2) ≤ z.im / z.im ^ 2 := by gcongr
      _ = (z.im)⁻¹ := by field_simp

/-- **No element of `W` raises a point of the tile.** -/
theorem im_W_smul_le_of_tile (g : W) {z : ℍ} (hz : z ∈ tile) : (g • z).im ≤ z.im := by
  obtain ⟨c, d, hcd, h⟩ := im_W_smul g z
  rw [h]
  refine div_le_self z.im_pos.le ?_
  obtain ⟨h0, h1, h2⟩ := hz
  rw [Complex.normSq_apply] at h2
  have h2' : 1 < z.re * z.re + z.im * z.im := h2
  have key : (1 : ℤ) ≤ c ^ 2 - |c * d| + d ^ 2 := by
    have : 0 < c ^ 2 - |c * d| + d ^ 2 := by
      rw [abs_mul, ← sq_abs c, ← sq_abs d]
      have hc := abs_nonneg c
      have hd := abs_nonneg d
      rcases hcd with h | h
      · have := abs_pos.2 h
        nlinarith [sq_nonneg (|c| - |d|), sq_nonneg (|c| - 2 * |d|)]
      · have := abs_pos.2 h
        nlinarith [sq_nonneg (|c| - |d|), sq_nonneg (|d| - 2 * |c|)]
    omega
  have key' : (1 : ℝ) ≤ (c : ℝ) ^ 2 - |(c : ℝ) * d| + (d : ℝ) ^ 2 := by exact_mod_cast key
  have h3 : -|(c : ℝ) * d| ≤ 2 * (c * d) * z.re := by
    have := neg_abs_le ((c : ℝ) * d)
    have h4 := abs_nonneg ((c : ℝ) * d)
    nlinarith
  nlinarith [sq_nonneg (c : ℝ)]

/-- **The height as a function on the orbits of the reflection group.** -/
theorem exists_height : ∃ h : ℍ → ℝ, Continuous h ∧ (∀ (g : W) (z : ℍ), h (g • z) = h z) ∧ ∀ z ∈ tile, h z = Real.log z.im := by
  have hbdd : ∀ z : ℍ, BddAbove (range fun g : W => Real.log (g • z).im) := by
    intro z
    refine ⟨Real.log (max z.im (z.im)⁻¹), ?_⟩
    rintro _ ⟨g, rfl⟩
    exact Real.log_le_log (g • z).im_pos (im_W_smul_le g z)
  refine ⟨fun z => ⨆ g : W, Real.log (g • z).im, ?_, ?_, ?_⟩
  · have hle : ∀ z w : ℍ, (⨆ g : W, Real.log (g • z).im) ≤ (⨆ g : W, Real.log (g • w).im) + dist z w := by
      intro z w
      refine ciSup_le fun g => ?_
      have h1 := (abs_le.1 ((Real.dist_eq _ _).symm.le.trans (dist_log_im_le (g • z) (g • w)))).2
      rw [dist_smul] at h1
      have h2 := le_ciSup (hbdd w) g
      linarith
    refine (LipschitzWith.of_dist_le_mul (K := 1) fun z w => ?_).continuous
    rw [NNReal.coe_one, one_mul, Real.dist_eq, abs_le]
    have h1 := hle z w
    have h2 := hle w z
    rw [dist_comm w z] at h2
    constructor <;> linarith
  · intro g z
    show (⨆ k : W, Real.log (k • g • z).im) = ⨆ k : W, Real.log (k • z).im
    rw [← (Equiv.mulRight g).iSup_comp (g := fun k : W => Real.log (k • z).im)]
    exact iSup_congr fun k => by rw [Equiv.coe_mulRight, mul_smul]
  · intro z hz
    refine le_antisymm (ciSup_le fun g => Real.log_le_log (g • z).im_pos (im_W_smul_le_of_tile g hz)) ?_
    have h2 := le_ciSup (hbdd z) 1
    simpa only [one_smul] using h2

/-- The largest value of `log Im` on the orbit of a point under the reflection group of the table. -/
def height : ℍ → ℝ := exists_height.choose

theorem continuous_height : Continuous height := exists_height.choose_spec.1

theorem height_smul (g : W) (z : ℍ) : height (g • z) = height z := exists_height.choose_spec.2.1 g z

theorem height_of_tile {z : ℍ} (hz : z ∈ tile) : height z = Real.log z.im := exists_height.choose_spec.2.2 z hz

/-- **The observable `M cos(p · height z)`**: a kick of one table by the momenta `±p` in the direction of its height. -/
def cosObs (M p : ℝ) : Obs :=
  ⟨BoundedContinuousFunction.ofNormedAddCommGroup (fun z => M * Real.cos (p * height z))
    (continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_height))) |M| fun z => by
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _), fun g z => by
    show M * Real.cos (p * height (g • z)) = M * Real.cos (p * height z)
    rw [height_smul]⟩

theorem cosObs_apply (M p : ℝ) (z : ℍ) : (cosObs M p).1 z = M * Real.cos (p * height z) := rfl

end RH.GravityLaw.FreeString
