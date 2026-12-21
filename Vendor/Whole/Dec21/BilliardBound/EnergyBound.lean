import Vendor.Whole.Dec21.BilliardBound.Slice
import Vendor.Whole.Dec21.BilliardBound.Table

/-!
# The energy bound on Hartnoll–Yang's billiard table

Hartnoll–Yang (arXiv:2502.02661 eq. 4–6): near a spacelike singularity Einstein's equations at one point of space are a
particle on the table `0 ≤ x ≤ ½`, `x² + y² ≥ 1` of the upper half plane, and the Wheeler–DeWitt wave `ψ` solves
`−y²(ψ_xx + ψ_yy) = λψ` with `ψ = 0` on the three walls. Its energy is `∫ (|ψ_x|² + |ψ_y|²) dx dy` and its norm is
`∫ |ψ|² dx dy/y²`.

* `width_le`: the slice of the table at height `y` has width at most `y/2`.
* `energy_bound`: `4π² ∫ |ψ|² dx dy/y² ≤ ∫ |ψ_x|² dx dy` over the table, for every `C¹` function that vanishes on the
  walls; an inequality in `[0, ∞]`, with no integrability assumed. `mass_bound`: the same without the weight `1/y²`.
* `integrableOn_mass`, `integrableOn_norm`, `energy_bound_integral`: at finite energy the norm is finite and
  `4π² · norm ≤ energy`. `energy_bound_three`: the same with `3π²`.

On the proof path: the lower bound that `RH.SelbergHalf.selberg_iff` asks of an eigenvalue on this table (above
`spinAxis(2)² = ¼`); applied in `RH.BilliardBound.wave_on_half_line`.
-/

set_option autoImplicit false

namespace RH.BilliardBound

open Real MeasureTheory Set Filter Topology

variable {ψ : ℂ → ℂ}

/-- **The slice at height `y` has width at most `y/2`.** -/
theorem width_le {y : ℝ} (hy : 0 < y) (h : √(1 - y ^ 2) < 1 / 2) : 1 / 2 - √(1 - y ^ 2) ≤ y / 2 := by
  have h0 := Real.sqrt_nonneg (1 - y ^ 2)
  rcases le_or_gt (1 - y ^ 2) 0 with h1 | h1
  · have : 1 ≤ y := by nlinarith
    linarith
  · have hs := Real.sq_sqrt h1.le
    nlinarith

/-- The slice inequality on the table, at height `y`, with any constant the width allows. -/
theorem slice_table (h : ContDiffOn ℝ 1 ψ upper) (hw : Walls ψ) {y c : ℝ} (hy : 0 < y) (hc0 : 0 ≤ c)
    (hc : √(1 - y ^ 2) < 1 / 2 → c ≤ (π / (1 / 2 - √(1 - y ^ 2))) ^ 2) :
    ∫⁻ x in Ioo (√(1 - y ^ 2)) (1 / 2), ENNReal.ofReal (c * ‖ψ (x + y * Complex.I)‖ ^ 2) ≤
      ∫⁻ x in Ioo (√(1 - y ^ 2)) (1 / 2), ENNReal.ofReal (‖px ψ (x, y)‖ ^ 2) := by
  rcases lt_or_ge (√(1 - y ^ 2)) (1 / 2) with hlt | hge
  · have h0 := Real.sqrt_nonneg (1 - y ^ 2)
    have hge1 : 1 ≤ √(1 - y ^ 2) ^ 2 + y ^ 2 := by
      rcases le_or_gt (1 - y ^ 2) 0 with h1 | h1
      · nlinarith
      · rw [Real.sq_sqrt h1.le]; linarith
    refine slice_lintegral hlt hc0 (hc hlt) (f := fun x : ℝ => ψ (x + y * Complex.I)) (f' := fun x => px ψ (x, y))
      (fun x _ => hasDerivAt_px h hy x) ?_ ?_ ?_
    · exact (continuousOn_px h).comp (by fun_prop) fun x _ => hy
    · refine hw _ y h0 hlt.le hy hge1 ?_
      rcases le_or_gt (1 - y ^ 2) 0 with h1 | h1
      · exact Or.inl (Real.sqrt_eq_zero_of_nonpos h1)
      · exact Or.inr (Or.inr (by rw [Real.sq_sqrt h1.le]; ring))
    · refine hw (1 / 2) y (by norm_num) le_rfl hy ?_ (Or.inr (Or.inl rfl))
      nlinarith
  · rw [Ioo_eq_empty_of_le hge]
    simp

theorem aemeasurable_table {F : ℝ × ℝ → ℝ} (hF : ContinuousOn F {p | 0 < p.2}) :
    AEMeasurable (fun p => ENNReal.ofReal (F p)) (volume.restrict table) :=
  ((hF.mono table_subset_upper).aemeasurable measurableSet_table).ennreal_ofReal

theorem continuousOn_normSq (h : ContDiffOn ℝ 1 ψ upper) :
    ContinuousOn (fun p : ℝ × ℝ => ‖ψ (p.1 + p.2 * Complex.I)‖ ^ 2) {p | 0 < p.2} :=
  (continuousOn_pt h.continuousOn).norm.pow 2

theorem continuousOn_pxSq (h : ContDiffOn ℝ 1 ψ upper) : ContinuousOn (fun p => ‖px ψ p‖ ^ 2) {p | 0 < p.2} :=
  (continuousOn_px h).norm.pow 2

theorem continuousOn_weighted (h : ContDiffOn ℝ 1 ψ upper) :
    ContinuousOn (fun p : ℝ × ℝ => ‖ψ (p.1 + p.2 * Complex.I)‖ ^ 2 / p.2 ^ 2) {p | 0 < p.2} :=
  (continuousOn_normSq h).div (by fun_prop) fun p hp => pow_ne_zero 2 (ne_of_gt hp)

theorem width_const {y : ℝ} (hy : 0 < y) (h : √(1 - y ^ 2) < 1 / 2) :
    4 * π ^ 2 / y ^ 2 ≤ (π / (1 / 2 - √(1 - y ^ 2))) ^ 2 := by
  have hw : 0 < 1 / 2 - √(1 - y ^ 2) := sub_pos.2 h
  have e : 4 * π ^ 2 / y ^ 2 = (π / (y / 2)) ^ 2 := by field_simp; ring
  rw [e]
  exact pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_left pi_pos.le hw (width_le hy h)) 2

/-- **The energy bound on the table**: `4π² ∫ |ψ|² dx dy/y² ≤ ∫ |ψ_x|² dx dy` for every `C¹` function on the upper half
plane that vanishes on the three walls, in `[0, ∞]`. -/
theorem energy_bound (h : ContDiffOn ℝ 1 ψ upper) (hw : Walls ψ) :
    ∫⁻ p in table, ENNReal.ofReal (4 * π ^ 2 * (‖ψ (p.1 + p.2 * Complex.I)‖ ^ 2 / p.2 ^ 2)) ≤
      ∫⁻ p in table, ENNReal.ofReal (‖px ψ p‖ ^ 2) := by
  rw [lintegral_table (aemeasurable_table ((continuousOn_weighted h).const_mul _)),
    lintegral_table (aemeasurable_table (continuousOn_pxSq h))]
  refine setLIntegral_mono' measurableSet_Ioi fun y hy => ?_
  have hy : 0 < y := hy
  refine le_trans (le_of_eq ?_) (slice_table h hw (c := 4 * π ^ 2 / y ^ 2) hy (by positivity) (width_const hy))
  refine lintegral_congr fun x => ?_
  congr 1
  ring

/-- `4π² ∫ |ψ|² dx dy ≤ ∫ |ψ_x|² dx dy` on the table, in `[0, ∞]`. -/
theorem mass_bound (h : ContDiffOn ℝ 1 ψ upper) (hw : Walls ψ) :
    ∫⁻ p in table, ENNReal.ofReal (4 * π ^ 2 * ‖ψ (p.1 + p.2 * Complex.I)‖ ^ 2) ≤
      ∫⁻ p in table, ENNReal.ofReal (‖px ψ p‖ ^ 2) := by
  rw [lintegral_table (aemeasurable_table ((continuousOn_normSq h).const_mul _)),
    lintegral_table (aemeasurable_table (continuousOn_pxSq h))]
  refine setLIntegral_mono' measurableSet_Ioi fun y hy => ?_
  refine slice_table h hw (c := 4 * π ^ 2) hy (by positivity) fun hlt => ?_
  have h0 := Real.sqrt_nonneg (1 - y ^ 2)
  have hd : 0 < 1 / 2 - √(1 - y ^ 2) := sub_pos.2 hlt
  have e : 4 * π ^ 2 = (π / (1 / 2)) ^ 2 := by ring
  rw [e]
  exact pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_left pi_pos.le hd (by linarith)) 2

/-- The energy density `|ψ_x|² + |ψ_y|²`. -/
noncomputable def energy (ψ : ℂ → ℂ) (p : ℝ × ℝ) : ℝ := ‖px ψ p‖ ^ 2 + ‖py ψ p‖ ^ 2

theorem energy_nonneg (ψ : ℂ → ℂ) (p : ℝ × ℝ) : 0 ≤ energy ψ p := by unfold energy; positivity

theorem lintegral_energy_ne_top (hE : IntegrableOn (energy ψ) table) :
    ∫⁻ p in table, ENNReal.ofReal (energy ψ p) ≠ ⊤ :=
  (lintegral_ofReal_ne_top_iff_integrable hE.aestronglyMeasurable (ae_of_all _ (energy_nonneg ψ))).2 hE

theorem lintegral_px_ne_top (hE : IntegrableOn (energy ψ) table) :
    ∫⁻ p in table, ENNReal.ofReal (‖px ψ p‖ ^ 2) ≠ ⊤ := by
  refine ne_top_of_le_ne_top (lintegral_energy_ne_top hE) (lintegral_mono fun p => ENNReal.ofReal_le_ofReal ?_)
  unfold energy
  nlinarith [sq_nonneg ‖py ψ p‖]

theorem integrableOn_of_bound {F : ℝ × ℝ → ℝ} (hF : ContinuousOn F {p | 0 < p.2}) (h0 : ∀ p, 0 ≤ F p)
    (hE : IntegrableOn (energy ψ) table)
    (hb : ∫⁻ p in table, ENNReal.ofReal (4 * π ^ 2 * F p) ≤ ∫⁻ p in table, ENNReal.ofReal (‖px ψ p‖ ^ 2)) :
    IntegrableOn F table := by
  have hm : AEStronglyMeasurable (fun p => 4 * π ^ 2 * F p) (volume.restrict table) :=
    ((hF.const_mul _).mono table_subset_upper).aestronglyMeasurable measurableSet_table
  have hi := (lintegral_ofReal_ne_top_iff_integrable hm
    (ae_of_all _ fun p => mul_nonneg (by positivity) (h0 p))).1 (ne_top_of_le_ne_top (lintegral_px_ne_top hE) hb)
  exact (integrable_const_mul_iff (IsUnit.mk0 _ (by positivity)) F).1 hi

/-- At finite energy, `|ψ|²` is integrable for `dx dy` on the table. -/
theorem integrableOn_mass (h : ContDiffOn ℝ 1 ψ upper) (hw : Walls ψ) (hE : IntegrableOn (energy ψ) table) :
    IntegrableOn (fun p : ℝ × ℝ => ‖ψ (p.1 + p.2 * Complex.I)‖ ^ 2) table :=
  integrableOn_of_bound (continuousOn_normSq h) (fun p => by positivity) hE (mass_bound h hw)

/-- At finite energy, the norm `∫ |ψ|² dx dy/y²` is finite. -/
theorem integrableOn_norm (h : ContDiffOn ℝ 1 ψ upper) (hw : Walls ψ) (hE : IntegrableOn (energy ψ) table) :
    IntegrableOn (fun p : ℝ × ℝ => ‖ψ (p.1 + p.2 * Complex.I)‖ ^ 2 / p.2 ^ 2) table :=
  integrableOn_of_bound (continuousOn_weighted h) (fun p => by positivity) hE (energy_bound h hw)

/-- **The energy bound at finite energy**: `4π² ∫ |ψ|² dx dy/y² ≤ ∫ (|ψ_x|² + |ψ_y|²) dx dy`. -/
theorem energy_bound_integral (h : ContDiffOn ℝ 1 ψ upper) (hw : Walls ψ) (hE : IntegrableOn (energy ψ) table) :
    4 * π ^ 2 * ∫ p in table, ‖ψ (p.1 + p.2 * Complex.I)‖ ^ 2 / p.2 ^ 2 ≤ ∫ p in table, energy ψ p := by
  rw [← integral_const_mul,
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun p => by positivity)
      ((integrableOn_norm h hw hE).const_mul _).aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (energy_nonneg ψ)) hE.aestronglyMeasurable]
  refine ENNReal.toReal_mono (lintegral_energy_ne_top hE) (le_trans (energy_bound h hw) ?_)
  refine lintegral_mono fun p => ENNReal.ofReal_le_ofReal ?_
  unfold energy
  nlinarith [sq_nonneg ‖py ψ p‖]

/-- The energy bound with the constant `3π²`. -/
theorem energy_bound_three (h : ContDiffOn ℝ 1 ψ upper) (hw : Walls ψ) (hE : IntegrableOn (energy ψ) table) :
    3 * π ^ 2 * ∫ p in table, ‖ψ (p.1 + p.2 * Complex.I)‖ ^ 2 / p.2 ^ 2 ≤ ∫ p in table, energy ψ p := by
  refine le_trans (mul_le_mul_of_nonneg_right ?_ ?_) (energy_bound_integral h hw hE)
  · nlinarith [sq_nonneg π]
  · exact integral_nonneg fun p => by positivity

end RH.BilliardBound
