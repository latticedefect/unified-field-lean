import Vendor.Whole.Dec30.WaveSystem.TrackC2.GreenNeumann

/-!
# Track L2 (L6b), module 5: Green's first identity on the table with a Neumann wall condition

The found table for Track L2 is in `TrackL2/Packet.lean`. This module follows `TrackC2/GreenNeumann.lean` (Green's second
identity) slice by slice, with the field `∇F · Ḡ` in place of `∇F · Ḡ − F ∇Ḡ`; only `F` needs the Neumann conditions.
Used by name: `TrackC2.Neu`, `fv`, `continuousOn_fv`, `continuousOn_cfv`, `ftc_Ioo`, `sqrt_three_quarters_nonneg`,
`sqrt_pos_of_half`, `continuousOn_arc`, `integrableOn_arc`, `integrableOn_top`; `RH.BilliardBound.trunc`,
`integral_trunc_x`, `integral_trunc_y`, `integrableOn_trunc`, `px`, `py`, `pxx`, `pyy`, `hasDerivAt_px`, `hasDerivAt_py`,
`hasDerivAt_pxx`, `hasDerivAt_pyy`, `continuousOn_px`, `continuousOn_py`, `continuousOn_pxx`, `continuousOn_pyy`.

## Here

* `uX = F_x Ḡ`, `uY = F_y Ḡ`; `eX = F_xx Ḡ + F_x Ḡ_x`, `eY = F_yy Ḡ + F_y Ḡ_y` their partial derivatives.
* `uX_zero`, `uX_half`, `arc_combU`: on the walls `x = 0`, `x = ½` the field `uX` vanishes, on the round wall the radial
  component `x uX + y uY` vanishes (Neumann for `F` alone).
* **`green1_trunc`**: `∫_{table, y < Y} (F_x Ḡ_x + F_y Ḡ_y + (F_xx + F_yy) Ḡ) = ∫₀^{½} F_y Ḡ (x, Y) dx`, `Y ≥ 1`.

**What it teaches.** On the table with mirror walls the Dirichlet form is the Laplacian's quadratic form with no boundary term
on the walls: a reflection-invariant function meets every wall at a right angle, so no flux leaves through them; the only
boundary is the horocycle at height `Y`, and for functions of bounded height it is not there.
-/

set_option autoImplicit false

noncomputable section

namespace RH.WaveSystem.TrackL2

open MeasureTheory Set Filter
open scoped Topology ComplexConjugate
open RH.BilliardBound (px py pxx pyy upper table trunc integral_trunc_x integral_trunc_y integrableOn_trunc
  hasDerivAt_px hasDerivAt_py hasDerivAt_pxx hasDerivAt_pyy continuousOn_px continuousOn_py continuousOn_pxx
  continuousOn_pyy)
open RH.WaveSystem.TrackC2 (Neu fv continuousOn_fv continuousOn_cfv ftc_Ioo sqrt_three_quarters_nonneg sqrt_pos_of_half
  continuousOn_arc integrableOn_arc integrableOn_top)

variable {F G : ℂ → ℂ}

/-- `F_x Ḡ`. -/
def uX (F G : ℂ → ℂ) (p : ℝ × ℝ) : ℂ := px F p * conj (fv G p)

/-- `F_y Ḡ`. -/
def uY (F G : ℂ → ℂ) (p : ℝ × ℝ) : ℂ := py F p * conj (fv G p)

/-- `F_xx Ḡ + F_x Ḡ_x`. -/
def eX (F G : ℂ → ℂ) (p : ℝ × ℝ) : ℂ := pxx F p * conj (fv G p) + px F p * conj (px G p)

/-- `F_yy Ḡ + F_y Ḡ_y`. -/
def eY (F G : ℂ → ℂ) (p : ℝ × ℝ) : ℂ := pyy F p * conj (fv G p) + py F p * conj (py G p)

/-! ## 1. Continuity and derivatives -/

theorem continuousOn_uX (hF : ContDiffOn ℝ 1 F upper) (hG : ContinuousOn G upper) :
    ContinuousOn (uX F G) {p | 0 < p.2} :=
  (continuousOn_px hF).mul (continuousOn_cfv hG)

theorem continuousOn_uY (hF : ContDiffOn ℝ 1 F upper) (hG : ContinuousOn G upper) :
    ContinuousOn (uY F G) {p | 0 < p.2} :=
  (continuousOn_py hF).mul (continuousOn_cfv hG)

theorem continuousOn_eX (hF : ContDiffOn ℝ 2 F upper) (hG : ContDiffOn ℝ 1 G upper) :
    ContinuousOn (eX F G) {p | 0 < p.2} :=
  ((continuousOn_pxx hF).mul (continuousOn_cfv hG.continuousOn)).add
    ((continuousOn_px (hF.of_le (by norm_num))).mul (Complex.continuous_conj.comp_continuousOn (continuousOn_px hG)))

theorem continuousOn_eY (hF : ContDiffOn ℝ 2 F upper) (hG : ContDiffOn ℝ 1 G upper) :
    ContinuousOn (eY F G) {p | 0 < p.2} :=
  ((continuousOn_pyy hF).mul (continuousOn_cfv hG.continuousOn)).add
    ((continuousOn_py (hF.of_le (by norm_num))).mul (Complex.continuous_conj.comp_continuousOn (continuousOn_py hG)))

theorem hasDerivAt_uX (hF : ContDiffOn ℝ 2 F upper) (hG : ContDiffOn ℝ 1 G upper) {y : ℝ} (hy : 0 < y) (x : ℝ) :
    HasDerivAt (fun x : ℝ => uX F G (x, y)) (eX F G (x, y)) x := by
  have h := (hasDerivAt_pxx hF hy x).mul (hasDerivAt_px hG hy x).star
  refine h.congr_deriv ?_
  simp only [eX, fv]
  change _ * conj _ + _ * conj _ = _
  ring

theorem hasDerivAt_uY (hF : ContDiffOn ℝ 2 F upper) (hG : ContDiffOn ℝ 1 G upper) {y : ℝ} (hy : 0 < y) (x : ℝ) :
    HasDerivAt (fun y : ℝ => uY F G (x, y)) (eY F G (x, y)) y := by
  have h := (hasDerivAt_pyy hF hy x).mul (hasDerivAt_py hG hy x).star
  refine h.congr_deriv ?_
  simp only [eY, fv]
  change _ * conj _ + _ * conj _ = _
  ring

/-! ## 2. The walls -/

theorem uX_zero (NF : Neu F) {y : ℝ} (hy : 0 < y) : uX F G (0, y) = 0 := by
  rw [uX, NF.zero y hy, zero_mul]

theorem uX_half (NF : Neu F) {y : ℝ} (hy : 0 < y) : uX F G (1 / 2, y) = 0 := by
  rw [uX, NF.half y hy, zero_mul]

theorem arc_combU (NF : Neu F) {x y : ℝ} (hy : 0 < y) (hxy : x ^ 2 + y ^ 2 = 1) :
    (x : ℂ) * uX F G (x, y) + (y : ℂ) * uY F G (x, y) = 0 := by
  have h1 := NF.arc x y hy hxy
  have e : (x : ℂ) * uX F G (x, y) + (y : ℂ) * uY F G (x, y) =
      ((x : ℂ) * px F (x, y) + (y : ℂ) * py F (x, y)) * conj (fv G (x, y)) := by
    simp only [uX, uY]
    ring
  rw [e, h1, zero_mul]

/-! ## 3. The horizontal and vertical slices -/

theorem integral_eX (hF : ContDiffOn ℝ 2 F upper) (hG : ContDiffOn ℝ 1 G upper) (NF : Neu F) {Y : ℝ} (hY : 1 ≤ Y) :
    ∫ p in trunc Y, eX F G p = -∫ y in Ioo (Real.sqrt (3 / 4)) 1, uX F G (Real.sqrt (1 - y ^ 2), y) := by
  rw [integral_trunc_x (integrableOn_trunc (continuousOn_eX hF hG) Y)]
  have key : ∀ y ∈ Ioo (0 : ℝ) Y, ∫ x in Ioo (Real.sqrt (1 - y ^ 2)) (1 / 2), eX F G (x, y) =
      (Ioo (Real.sqrt (3 / 4)) 1).indicator (fun y => -uX F G (Real.sqrt (1 - y ^ 2), y)) y := by
    intro y hy
    have hy0 : 0 < y := hy.1
    rcases le_or_gt (1 / 2) (Real.sqrt (1 - y ^ 2)) with hle | hlt
    · rw [Ioo_eq_empty_of_le hle, Measure.restrict_empty, integral_zero_measure]
      refine (indicator_of_notMem (show y ∉ Ioo (Real.sqrt (3 / 4)) 1 from ?_)
        (fun y : ℝ => -uX F G (Real.sqrt (1 - y ^ 2), y))).symm
      rintro ⟨h1, -⟩
      have h0 : 0 < 1 - y ^ 2 := Real.sqrt_pos.1 (by linarith)
      have hs := Real.sq_sqrt h0.le
      have h3 : y ^ 2 ≤ 3 / 4 := by nlinarith
      have := (Real.le_sqrt hy0.le (by norm_num)).2 h3
      linarith
    · rw [ftc_Ioo hlt.le (v := fun x => uX F G (x, y)) (d := fun x => eX F G (x, y))
        (fun x _ => hasDerivAt_uX hF hG hy0 x) ((continuousOn_eX hF hG).comp (by fun_prop) fun x _ => hy0),
        uX_half NF hy0, zero_sub]
      by_cases hy1 : y < 1
      · refine (indicator_of_mem (show y ∈ Ioo (Real.sqrt (3 / 4)) 1 from ⟨?_, hy1⟩)
          (fun y : ℝ => -uX F G (Real.sqrt (1 - y ^ 2), y))).symm
        have h0 : 0 < 1 - y ^ 2 := by nlinarith
        have hs := Real.sq_sqrt h0.le
        have h3 : 3 / 4 < y ^ 2 := by nlinarith [Real.sqrt_nonneg (1 - y ^ 2)]
        exact (Real.sqrt_lt' hy0).2 h3
      · have h0 : 1 - y ^ 2 ≤ 0 := by nlinarith
        rw [Real.sqrt_eq_zero_of_nonpos h0, uX_zero NF hy0, neg_zero,
          indicator_of_notMem (show y ∉ Ioo (Real.sqrt (3 / 4)) 1 from fun h => hy1 h.2)
            (fun y : ℝ => -uX F G (Real.sqrt (1 - y ^ 2), y))]
  have hsub : Ioo (Real.sqrt (3 / 4)) 1 ⊆ Ioo (0 : ℝ) Y := fun y hy =>
    ⟨lt_of_le_of_lt sqrt_three_quarters_nonneg hy.1, lt_of_lt_of_le hy.2 hY⟩
  rw [setIntegral_congr_fun measurableSet_Ioo key, setIntegral_indicator measurableSet_Ioo, inter_eq_right.2 hsub,
    integral_neg]

theorem integral_eY (hF : ContDiffOn ℝ 2 F upper) (hG : ContDiffOn ℝ 1 G upper) {Y : ℝ} (hY : 1 ≤ Y) :
    ∫ p in trunc Y, eY F G p =
      (∫ x in Ioo (0 : ℝ) (1 / 2), uY F G (x, Y)) - ∫ x in Ioo (0 : ℝ) (1 / 2), uY F G (x, Real.sqrt (1 - x ^ 2)) := by
  have hF1 : ContDiffOn ℝ 1 F upper := hF.of_le (by norm_num)
  rw [integral_trunc_y (integrableOn_trunc (continuousOn_eY hF hG) Y),
    ← integral_sub (integrableOn_top (Y := Y) (continuousOn_uY hF1 hG.continuousOn) (by linarith))
      (integrableOn_arc (continuousOn_uY hF1 hG.continuousOn))]
  refine setIntegral_congr_fun measurableSet_Ioo fun x hx => ?_
  have hpos := sqrt_pos_of_half (Ioo_subset_Icc_self hx)
  have hle : Real.sqrt (1 - x ^ 2) ≤ Y := le_trans (Real.sqrt_le_one.2 (by nlinarith [hx.1])) hY
  exact ftc_Ioo hle (v := fun y => uY F G (x, y)) (d := fun y => eY F G (x, y))
    (fun y hy => hasDerivAt_uY hF hG (lt_of_lt_of_le hpos hy.1) x)
    ((continuousOn_eY hF hG).comp (by fun_prop) fun y hy => lt_of_lt_of_le hpos hy.1)

/-! ## 4. The round wall -/

/-- The change of variables `y = √(1 − x²)` on the round wall (as `TrackC2.arc_subst`, for `uX`). -/
theorem arc_substU (hF : ContDiffOn ℝ 1 F upper) (hG : ContinuousOn G upper) :
    ∫ y in Ioo (Real.sqrt (3 / 4)) 1, uX F G (Real.sqrt (1 - y ^ 2), y) =
      ∫ x in Ioo (0 : ℝ) (1 / 2), (x / Real.sqrt (1 - x ^ 2)) • uX F G (x, Real.sqrt (1 - x ^ 2)) := by
  set g : ℝ → ℂ := fun y => uX F G (Real.sqrt (1 - y ^ 2), y) with hgdef
  set f : ℝ → ℝ := fun x => Real.sqrt (1 - x ^ 2) with hfdef
  set f' : ℝ → ℝ := fun x => -x / Real.sqrt (1 - x ^ 2) with hf'def
  have hI : uIcc (0 : ℝ) (1 / 2) = Icc 0 (1 / 2) := uIcc_of_le (by norm_num)
  have hf : ∀ x ∈ uIcc (0 : ℝ) (1 / 2), HasDerivAt f (f' x) x := by
    intro x hx
    rw [hI] at hx
    have h0 : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
    have hs : Real.sqrt (1 - x ^ 2) ≠ 0 := (Real.sqrt_pos.2 h0).ne'
    have hin : HasDerivAt (fun x : ℝ => 1 - x ^ 2) (-(2 * x)) x := by
      simpa using (hasDerivAt_pow 2 x).const_sub 1
    refine (hin.sqrt h0.ne').congr_deriv ?_
    simp only [hf'def]
    field_simp
  have hf' : ContinuousOn f' (uIcc (0 : ℝ) (1 / 2)) := by
    rw [hI]
    exact ContinuousOn.div (by fun_prop) (by fun_prop) fun x hx => (sqrt_pos_of_half hx).ne'
  have hg : ContinuousOn g (f '' uIcc (0 : ℝ) (1 / 2)) := by
    have hc : ContinuousOn g (Ioi 0) :=
      (continuousOn_uX hF hG).comp (by fun_prop) fun y (hy : 0 < y) => hy
    refine hc.mono ?_
    rintro _ ⟨x, hx, rfl⟩
    rw [hI] at hx
    exact sqrt_pos_of_half hx
  have h := intervalIntegral.integral_deriv_smul_comp' hf hf' hg
  have hf0 : f 0 = 1 := by simp [hfdef]
  have hf1 : f (1 / 2) = Real.sqrt (3 / 4) := by simp only [hfdef]; norm_num
  rw [hf0, hf1, intervalIntegral.integral_symm (a := Real.sqrt (3 / 4)) (b := 1)] at h
  have h34 : Real.sqrt (3 / 4) ≤ 1 := Real.sqrt_le_one.2 (by norm_num)
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le h34, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  have h2 : ∫ y in Real.sqrt (3 / 4)..1, g y = -∫ x in (0 : ℝ)..1 / 2, f' x • (g ∘ f) x := by rw [h, neg_neg]
  rw [h2, ← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_congr fun x hx => ?_
  rw [hI] at hx
  have h0 : 0 ≤ 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
  have hfx : Real.sqrt (1 - f x ^ 2) = x := by
    simp only [hfdef]
    rw [Real.sq_sqrt h0, sub_sub_cancel, Real.sqrt_sq hx.1]
  simp only [Function.comp_apply, hgdef, hf'def]
  rw [hfx]
  simp only [hfdef]
  rw [neg_div, neg_smul, neg_neg]

/-! ## 5. Green's first identity -/

/-- **Green's first identity on the table below height `Y ≥ 1`**, with Neumann walls for `F`:
`∫ (F_x Ḡ_x + F_y Ḡ_y + (F_xx + F_yy) Ḡ) = ∫₀^{½} F_y Ḡ (x, Y) dx`. -/
theorem green1_trunc (hF : ContDiffOn ℝ 2 F upper) (hG : ContDiffOn ℝ 1 G upper) (NF : Neu F) {Y : ℝ} (hY : 1 ≤ Y) :
    ∫ p in trunc Y, (eX F G p + eY F G p) = ∫ x in Ioo (0 : ℝ) (1 / 2), uY F G (x, Y) := by
  have hF1 : ContDiffOn ℝ 1 F upper := hF.of_le (by norm_num)
  rw [integral_add (integrableOn_trunc (continuousOn_eX hF hG) Y) (integrableOn_trunc (continuousOn_eY hF hG) Y),
    integral_eX hF hG NF hY, integral_eY hF hG hY, arc_substU hF1 hG.continuousOn]
  have harc : ∫ x in Ioo (0 : ℝ) (1 / 2), (x / Real.sqrt (1 - x ^ 2)) • uX F G (x, Real.sqrt (1 - x ^ 2)) =
      -∫ x in Ioo (0 : ℝ) (1 / 2), uY F G (x, Real.sqrt (1 - x ^ 2)) := by
    rw [← integral_neg]
    refine setIntegral_congr_fun measurableSet_Ioo fun x hx => ?_
    have hy := sqrt_pos_of_half (Ioo_subset_Icc_self hx)
    have h0 : 0 ≤ 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
    have hxy : x ^ 2 + Real.sqrt (1 - x ^ 2) ^ 2 = 1 := by rw [Real.sq_sqrt h0]; ring
    have hc := arc_combU (G := G) NF hy hxy
    have hY0 : (Real.sqrt (1 - x ^ 2) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hy.ne'
    rw [Complex.real_smul, Complex.ofReal_div, div_mul_eq_mul_div, div_eq_iff hY0]
    linear_combination hc
  rw [harc]
  ring

theorem eX_add_eY (p : ℝ × ℝ) :
    eX F G p + eY F G p = (px F p * conj (px G p) + py F p * conj (py G p)) + (pxx F p + pyy F p) * conj (fv G p) := by
  simp only [eX, eY]
  ring

end RH.WaveSystem.TrackL2
