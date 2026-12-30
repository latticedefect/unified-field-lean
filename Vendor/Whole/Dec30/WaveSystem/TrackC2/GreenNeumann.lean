import Vendor.Whole.Dec21.BilliardBound.Green
import Vendor.Whole.Dec30.WaveSystem.TrackC2.Symmetry

/-!
# Green's second identity on the truncated table with Neumann walls

Track C2 of the wave system, layer L2b.

**Tree hits used by name.**

| file | name | statement |
|---|---|---|
| `Vendor/Whole/Dec21/BilliardBound/Green.lean` | `trunc`, `integral_trunc_x`, `integral_trunc_y`, `integrableOn_trunc` | the table below height `Y`, integrated along horizontal or vertical slices |
| `Vendor/Whole/Dec21/BilliardBound/Table.lean` | `px`, `py`, `pxx`, `pyy`, `hasDerivAt_px`, `hasDerivAt_py`, `hasDerivAt_pxx`, `hasDerivAt_pyy`, `continuousOn_p*`, `continuousOn_pt` | partial derivatives at `x + iy` |
| `TrackC2/Symmetry.lean` | `Sym`, `px_zero`, `px_half`, `radial_zero` | the Neumann conditions of a `W`-invariant function |

`B/Green.lean`'s `green_trunc` is Green's first identity for functions that vanish on the walls (Dirichlet); every boundary term
there is zero. Here the boundary terms on the round wall do not vanish one by one: the horizontal slices end on it at
`x = √(1 − y²)` and the vertical slices at `y = √(1 − x²)`. Changing variables `y = √(1 − x²)` on the first family turns their
sum into `∫₀^{½} (x ∂ₓ + y ∂ᵧ)(…)/y dx`, the flux of the radial derivative, which the Neumann condition kills.

**Here.** For `F`, `G` that are `C²` on the upper half plane with the three Neumann conditions (`Neu`):
* `vX`, `vY`: the two components of `∇F · Ḡ − F ∇Ḡ`; `dX`, `dY`: their partial derivatives.
* `arc_subst`: the change of variables on the round wall.
* **`green2_trunc`**: `∫_{table, y < Y} (ΔₑF Ḡ − F ΔₑḠ) dx dy = ∫₀^{½} (F_y Ḡ − F Ḡ_y)(x, Y) dx`, `Y ≥ 1`.
* `neu_of_sym`: a `W`-invariant `C¹` function satisfies `Neu`.

**What is not here.** The cusp, the eigen-equation, the constant term (`MSAbstract.lean`).
-/

set_option autoImplicit false

noncomputable section

namespace RH.WaveSystem.TrackC2

open MeasureTheory Set Filter
open scoped Topology ComplexConjugate
open RH.BilliardBound (px py pxx pyy upper table trunc integral_trunc_x integral_trunc_y integrableOn_trunc
  hasDerivAt_px hasDerivAt_py hasDerivAt_pxx hasDerivAt_pyy continuousOn_px continuousOn_py continuousOn_pxx
  continuousOn_pyy continuousOn_pt mem_upper)

variable {F G : ℂ → ℂ}

/-- `F` at `x + iy`. -/
def fv (F : ℂ → ℂ) (p : ℝ × ℝ) : ℂ := F (p.1 + p.2 * Complex.I)

/-- `F_x Ḡ − F Ḡ_x`. -/
def vX (F G : ℂ → ℂ) (p : ℝ × ℝ) : ℂ := px F p * conj (fv G p) - fv F p * conj (px G p)

/-- `F_y Ḡ − F Ḡ_y`. -/
def vY (F G : ℂ → ℂ) (p : ℝ × ℝ) : ℂ := py F p * conj (fv G p) - fv F p * conj (py G p)

/-- `F_xx Ḡ − F Ḡ_xx`. -/
def dX (F G : ℂ → ℂ) (p : ℝ × ℝ) : ℂ := pxx F p * conj (fv G p) - fv F p * conj (pxx G p)

/-- `F_yy Ḡ − F Ḡ_yy`. -/
def dY (F G : ℂ → ℂ) (p : ℝ × ℝ) : ℂ := pyy F p * conj (fv G p) - fv F p * conj (pyy G p)

/-- The three Neumann conditions of the table. -/
structure Neu (F : ℂ → ℂ) : Prop where
  zero : ∀ y : ℝ, 0 < y → px F (0, y) = 0
  half : ∀ y : ℝ, 0 < y → px F (1 / 2, y) = 0
  arc : ∀ x y : ℝ, 0 < y → x ^ 2 + y ^ 2 = 1 → (x : ℂ) * px F (x, y) + (y : ℂ) * py F (x, y) = 0

theorem neu_of_sym (hc : ContDiffOn ℝ 1 F upper) (h : Sym F) : Neu F :=
  ⟨fun _ hy => px_zero hc h hy, fun _ hy => px_half hc h hy, fun _ _ hy hxy => radial_zero hc h hy hxy⟩

/-! ## 1. Continuity and derivatives -/

theorem continuousOn_fv (h : ContinuousOn F upper) : ContinuousOn (fv F) {p | 0 < p.2} := continuousOn_pt h

theorem continuousOn_cfv (h : ContinuousOn G upper) : ContinuousOn (fun p => conj (fv G p)) {p | 0 < p.2} :=
  Complex.continuous_conj.comp_continuousOn (continuousOn_fv h)

theorem continuousOn_vX (hF : ContDiffOn ℝ 1 F upper) (hG : ContDiffOn ℝ 1 G upper) :
    ContinuousOn (vX F G) {p | 0 < p.2} :=
  ((continuousOn_px hF).mul (continuousOn_cfv hG.continuousOn)).sub
    ((continuousOn_fv hF.continuousOn).mul (Complex.continuous_conj.comp_continuousOn (continuousOn_px hG)))

theorem continuousOn_vY (hF : ContDiffOn ℝ 1 F upper) (hG : ContDiffOn ℝ 1 G upper) :
    ContinuousOn (vY F G) {p | 0 < p.2} :=
  ((continuousOn_py hF).mul (continuousOn_cfv hG.continuousOn)).sub
    ((continuousOn_fv hF.continuousOn).mul (Complex.continuous_conj.comp_continuousOn (continuousOn_py hG)))

theorem continuousOn_dX (hF : ContDiffOn ℝ 2 F upper) (hG : ContDiffOn ℝ 2 G upper) :
    ContinuousOn (dX F G) {p | 0 < p.2} :=
  ((continuousOn_pxx hF).mul (continuousOn_cfv hG.continuousOn)).sub
    ((continuousOn_fv hF.continuousOn).mul (Complex.continuous_conj.comp_continuousOn (continuousOn_pxx hG)))

theorem continuousOn_dY (hF : ContDiffOn ℝ 2 F upper) (hG : ContDiffOn ℝ 2 G upper) :
    ContinuousOn (dY F G) {p | 0 < p.2} :=
  ((continuousOn_pyy hF).mul (continuousOn_cfv hG.continuousOn)).sub
    ((continuousOn_fv hF.continuousOn).mul (Complex.continuous_conj.comp_continuousOn (continuousOn_pyy hG)))

theorem hasDerivAt_vX (hF : ContDiffOn ℝ 2 F upper) (hG : ContDiffOn ℝ 2 G upper) {y : ℝ} (hy : 0 < y) (x : ℝ) :
    HasDerivAt (fun x : ℝ => vX F G (x, y)) (dX F G (x, y)) x := by
  have hF1 : ContDiffOn ℝ 1 F upper := hF.of_le (by norm_num)
  have hG1 : ContDiffOn ℝ 1 G upper := hG.of_le (by norm_num)
  have h := ((hasDerivAt_pxx hF hy x).mul (hasDerivAt_px hG1 hy x).star).sub
    ((hasDerivAt_px hF1 hy x).mul (hasDerivAt_pxx hG hy x).star)
  refine h.congr_deriv ?_
  simp only [dX, fv, star_trivial]
  change _ * conj _ + _ * conj _ - (_ * conj _ + _ * conj _) = _
  ring

theorem hasDerivAt_vY (hF : ContDiffOn ℝ 2 F upper) (hG : ContDiffOn ℝ 2 G upper) {y : ℝ} (hy : 0 < y) (x : ℝ) :
    HasDerivAt (fun y : ℝ => vY F G (x, y)) (dY F G (x, y)) y := by
  have hF1 : ContDiffOn ℝ 1 F upper := hF.of_le (by norm_num)
  have hG1 : ContDiffOn ℝ 1 G upper := hG.of_le (by norm_num)
  have h := ((hasDerivAt_pyy hF hy x).mul (hasDerivAt_py hG1 hy x).star).sub
    ((hasDerivAt_py hF1 hy x).mul (hasDerivAt_pyy hG hy x).star)
  refine h.congr_deriv ?_
  simp only [dY, fv, star_trivial]
  change _ * conj _ + _ * conj _ - (_ * conj _ + _ * conj _) = _
  ring

/-- The fundamental theorem of calculus on an open interval. -/
theorem ftc_Ioo {a b : ℝ} (hab : a ≤ b) {v d : ℝ → ℂ} (hv : ∀ x ∈ Icc a b, HasDerivAt v (d x) x)
    (hd : ContinuousOn d (Icc a b)) : ∫ x in Ioo a b, d x = v b - v a := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x hx => hv x (by rwa [uIcc_of_le hab] at hx))
    (ContinuousOn.intervalIntegrable (by rwa [uIcc_of_le hab]))

/-! ## 2. The walls -/

theorem vX_zero (NF : Neu F) (NG : Neu G) {y : ℝ} (hy : 0 < y) : vX F G (0, y) = 0 := by
  rw [vX, NF.zero y hy, NG.zero y hy]; simp

theorem vX_half (NF : Neu F) (NG : Neu G) {y : ℝ} (hy : 0 < y) : vX F G (1 / 2, y) = 0 := by
  rw [vX, NF.half y hy, NG.half y hy]; simp

theorem arc_comb (NF : Neu F) (NG : Neu G) {x y : ℝ} (hy : 0 < y) (hxy : x ^ 2 + y ^ 2 = 1) :
    (x : ℂ) * vX F G (x, y) + (y : ℂ) * vY F G (x, y) = 0 := by
  have h1 := NF.arc x y hy hxy
  have h2 := NG.arc x y hy hxy
  have e : (x : ℂ) * vX F G (x, y) + (y : ℂ) * vY F G (x, y) =
      ((x : ℂ) * px F (x, y) + (y : ℂ) * py F (x, y)) * conj (fv G (x, y)) -
        fv F (x, y) * conj ((x : ℂ) * px G (x, y) + (y : ℂ) * py G (x, y)) := by
    simp only [vX, vY, map_add, map_mul, Complex.conj_ofReal]
    ring
  rw [e, h1, h2]
  simp

/-! ## 3. The horizontal slices -/

theorem sqrt_three_quarters_nonneg : 0 ≤ Real.sqrt (3 / 4) := Real.sqrt_nonneg _

/-- The horizontal part: only the slices that end on the round wall contribute. -/
theorem integral_dX (hF : ContDiffOn ℝ 2 F upper) (hG : ContDiffOn ℝ 2 G upper) (NF : Neu F) (NG : Neu G)
    {Y : ℝ} (hY : 1 ≤ Y) :
    ∫ p in trunc Y, dX F G p = -∫ y in Ioo (Real.sqrt (3 / 4)) 1, vX F G (Real.sqrt (1 - y ^ 2), y) := by
  rw [integral_trunc_x (integrableOn_trunc (continuousOn_dX hF hG) Y)]
  have key : ∀ y ∈ Ioo (0 : ℝ) Y, ∫ x in Ioo (Real.sqrt (1 - y ^ 2)) (1 / 2), dX F G (x, y) =
      (Ioo (Real.sqrt (3 / 4)) 1).indicator (fun y => -vX F G (Real.sqrt (1 - y ^ 2), y)) y := by
    intro y hy
    have hy0 : 0 < y := hy.1
    rcases le_or_gt (1 / 2) (Real.sqrt (1 - y ^ 2)) with hle | hlt
    · rw [Ioo_eq_empty_of_le hle, Measure.restrict_empty, integral_zero_measure]
      refine (indicator_of_notMem (show y ∉ Ioo (Real.sqrt (3 / 4)) 1 from ?_) (fun y : ℝ => -vX F G (Real.sqrt (1 - y ^ 2), y))).symm
      rintro ⟨h1, -⟩
      have h0 : 0 < 1 - y ^ 2 := Real.sqrt_pos.1 (by linarith)
      have hs := Real.sq_sqrt h0.le
      have h3 : y ^ 2 ≤ 3 / 4 := by nlinarith
      have := (Real.le_sqrt hy0.le (by norm_num)).2 h3
      linarith
    · rw [ftc_Ioo hlt.le (v := fun x => vX F G (x, y)) (d := fun x => dX F G (x, y))
        (fun x _ => hasDerivAt_vX hF hG hy0 x) ((continuousOn_dX hF hG).comp (by fun_prop) fun x _ => hy0),
        vX_half NF NG hy0, zero_sub]
      by_cases hy1 : y < 1
      · refine (indicator_of_mem (show y ∈ Ioo (Real.sqrt (3 / 4)) 1 from ⟨?_, hy1⟩) (fun y : ℝ => -vX F G (Real.sqrt (1 - y ^ 2), y))).symm
        have h0 : 0 < 1 - y ^ 2 := by nlinarith
        have hs := Real.sq_sqrt h0.le
        have h3 : 3 / 4 < y ^ 2 := by nlinarith [Real.sqrt_nonneg (1 - y ^ 2)]
        exact (Real.sqrt_lt' hy0).2 h3
      · have h0 : 1 - y ^ 2 ≤ 0 := by nlinarith
        rw [Real.sqrt_eq_zero_of_nonpos h0, vX_zero NF NG hy0, neg_zero,
          indicator_of_notMem (show y ∉ Ioo (Real.sqrt (3 / 4)) 1 from fun h => hy1 h.2) (fun y : ℝ => -vX F G (Real.sqrt (1 - y ^ 2), y))]
  have hsub : Ioo (Real.sqrt (3 / 4)) 1 ⊆ Ioo (0 : ℝ) Y := fun y hy =>
    ⟨lt_of_le_of_lt sqrt_three_quarters_nonneg hy.1, lt_of_lt_of_le hy.2 hY⟩
  rw [setIntegral_congr_fun measurableSet_Ioo key, setIntegral_indicator measurableSet_Ioo, inter_eq_right.2 hsub,
    integral_neg]

/-! ## 4. The vertical slices -/

theorem sqrt_pos_of_half {x : ℝ} (hx : x ∈ Icc (0 : ℝ) (1 / 2)) : 0 < Real.sqrt (1 - x ^ 2) :=
  Real.sqrt_pos.2 (by nlinarith [hx.1, hx.2])

theorem continuousOn_arc {V : ℝ × ℝ → ℂ} (hV : ContinuousOn V {p | 0 < p.2}) :
    ContinuousOn (fun x : ℝ => V (x, Real.sqrt (1 - x ^ 2))) (Icc 0 (1 / 2)) :=
  hV.comp (by fun_prop) fun x hx => sqrt_pos_of_half hx

theorem integrableOn_arc {V : ℝ × ℝ → ℂ} (hV : ContinuousOn V {p | 0 < p.2}) :
    IntegrableOn (fun x : ℝ => V (x, Real.sqrt (1 - x ^ 2))) (Ioo 0 (1 / 2)) :=
  ((continuousOn_arc hV).integrableOn_Icc).mono_set Ioo_subset_Icc_self

theorem integrableOn_top {V : ℝ × ℝ → ℂ} (hV : ContinuousOn V {p | 0 < p.2}) {Y : ℝ} (hY : 0 < Y) :
    IntegrableOn (fun x : ℝ => V (x, Y)) (Ioo 0 (1 / 2)) :=
  ((hV.comp (by fun_prop) fun _ _ => hY : ContinuousOn (fun x : ℝ => V (x, Y)) (Icc 0 (1 / 2))).integrableOn_Icc).mono_set
    Ioo_subset_Icc_self

/-- The vertical part: from the round wall to height `Y`. -/
theorem integral_dY (hF : ContDiffOn ℝ 2 F upper) (hG : ContDiffOn ℝ 2 G upper) {Y : ℝ} (hY : 1 ≤ Y) :
    ∫ p in trunc Y, dY F G p =
      (∫ x in Ioo (0 : ℝ) (1 / 2), vY F G (x, Y)) - ∫ x in Ioo (0 : ℝ) (1 / 2), vY F G (x, Real.sqrt (1 - x ^ 2)) := by
  have hF1 : ContDiffOn ℝ 1 F upper := hF.of_le (by norm_num)
  have hG1 : ContDiffOn ℝ 1 G upper := hG.of_le (by norm_num)
  rw [integral_trunc_y (integrableOn_trunc (continuousOn_dY hF hG) Y),
    ← integral_sub (integrableOn_top (Y := Y) (continuousOn_vY hF1 hG1) (by linarith))
      (integrableOn_arc (continuousOn_vY hF1 hG1))]
  refine setIntegral_congr_fun measurableSet_Ioo fun x hx => ?_
  have hpos := sqrt_pos_of_half (Ioo_subset_Icc_self hx)
  have hle : Real.sqrt (1 - x ^ 2) ≤ Y := le_trans (Real.sqrt_le_one.2 (by nlinarith [hx.1])) hY
  exact ftc_Ioo hle (v := fun y => vY F G (x, y)) (d := fun y => dY F G (x, y))
    (fun y hy => hasDerivAt_vY hF hG (lt_of_lt_of_le hpos hy.1) x)
    ((continuousOn_dY hF hG).comp (by fun_prop) fun y hy => lt_of_lt_of_le hpos hy.1)

/-! ## 5. The round wall -/

/-- **The change of variables on the round wall**, `y = √(1 − x²)`. -/
theorem arc_subst (hF : ContDiffOn ℝ 1 F upper) (hG : ContDiffOn ℝ 1 G upper) :
    ∫ y in Ioo (Real.sqrt (3 / 4)) 1, vX F G (Real.sqrt (1 - y ^ 2), y) =
      ∫ x in Ioo (0 : ℝ) (1 / 2), (x / Real.sqrt (1 - x ^ 2)) • vX F G (x, Real.sqrt (1 - x ^ 2)) := by
  set g : ℝ → ℂ := fun y => vX F G (Real.sqrt (1 - y ^ 2), y) with hgdef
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
      (continuousOn_vX hF hG).comp (by fun_prop) fun y (hy : 0 < y) => hy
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

/-! ## 6. Green's second identity -/

/-- **Green's second identity on the table below height `Y ≥ 1`**, with Neumann walls:
`∫ (F_xx + F_yy) Ḡ − F (Ḡ_xx + Ḡ_yy) = ∫₀^{½} (F_y Ḡ − F Ḡ_y)(x, Y) dx`. -/
theorem green2_trunc (hF : ContDiffOn ℝ 2 F upper) (hG : ContDiffOn ℝ 2 G upper) (NF : Neu F) (NG : Neu G)
    {Y : ℝ} (hY : 1 ≤ Y) :
    ∫ p in trunc Y, (dX F G p + dY F G p) = ∫ x in Ioo (0 : ℝ) (1 / 2), vY F G (x, Y) := by
  have hF1 : ContDiffOn ℝ 1 F upper := hF.of_le (by norm_num)
  have hG1 : ContDiffOn ℝ 1 G upper := hG.of_le (by norm_num)
  rw [integral_add (integrableOn_trunc (continuousOn_dX hF hG) Y) (integrableOn_trunc (continuousOn_dY hF hG) Y),
    integral_dX hF hG NF NG hY, integral_dY hF hG hY, arc_subst hF1 hG1]
  have harc : ∫ x in Ioo (0 : ℝ) (1 / 2), (x / Real.sqrt (1 - x ^ 2)) • vX F G (x, Real.sqrt (1 - x ^ 2)) =
      -∫ x in Ioo (0 : ℝ) (1 / 2), vY F G (x, Real.sqrt (1 - x ^ 2)) := by
    rw [← integral_neg]
    refine setIntegral_congr_fun measurableSet_Ioo fun x hx => ?_
    have hy := sqrt_pos_of_half (Ioo_subset_Icc_self hx)
    have h0 : 0 ≤ 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
    have hxy : x ^ 2 + Real.sqrt (1 - x ^ 2) ^ 2 = 1 := by rw [Real.sq_sqrt h0]; ring
    have hc := arc_comb NF NG hy hxy
    have hY0 : (Real.sqrt (1 - x ^ 2) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hy.ne'
    rw [Complex.real_smul, Complex.ofReal_div, div_mul_eq_mul_div, div_eq_iff hY0]
    linear_combination hc
  rw [harc]
  ring

/-- The density of Green's second identity in terms of `Δₑ = ∂ₓ² + ∂ᵧ²`. -/
theorem dX_add_dY (p : ℝ × ℝ) :
    dX F G p + dY F G p = (pxx F p + pyy F p) * conj (fv G p) - fv F p * conj (pxx G p + pyy G p) := by
  simp only [dX, dY, map_add]
  ring

end RH.WaveSystem.TrackC2
