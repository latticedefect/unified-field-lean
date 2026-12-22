import Theorems.Thm_RH_Bessel_ArchBessel_hasDerivAt_besselKernel_and_hasDerivAt_deriv_besselKernel
import Theorems.Thm_RH_Bessel_ArchBessel_integrableOn_exp_neg_mul_add_inv_mul_cpow
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# The decaying solution of the Whittaker equation is unique

`WhitSol L c f f'` says that `f` has derivative `f'` on `y > 0` and that `f'` has a derivative `f''` there with
`y² f'' + (L − c² y²) f = 0`. This is the equation of the `n`-th Fourier coefficient of an eigenfunction of the hyperbolic
Laplacian with `s(1 − s) = L`, at `c = 2π|n|`.

* `wron_const`: the Wronskian `f g' − f' g` of two solutions is constant on `y > 0`.
* `whitSol_unique`: if it vanishes and `g(y₀) ≠ 0`, then `f = (f(y₀)/g(y₀)) g` on `y > 0` (uniqueness for the first-order
  system, `ODE_solution_unique_of_mem_Ioo`).
* `wron_eq_zero`: it vanishes when `g`, `g'` are bounded on `y > Y₀` and `|f|² + |f'|²` is integrable there.
* `norm_besselKernel_le`, `norm_besselKernel_deriv_le`: `besselKernel ν x = 2K_ν(x)` and its derivative are at most
  `e^{1−x}` times constants for `x ≥ 1`.

On the proof path: a square-integrable Fourier coefficient of the wave is then a multiple `c_n` of the Bessel profile
`√y K_ν(2π|n|y)`, which turns the Hecke relation on the coefficient functions (`coeffLine_hecke`) into the Hecke recursion
of the numbers `c_n`, the Euler product of the wave's `L`-function.
-/

set_option autoImplicit false

namespace RH.BilliardBound

open Complex Set Filter MeasureTheory

/-! ## 1. The Wronskian -/

/-- `f` has derivative `f'` on `y > 0`, and `f'` has a derivative `f''` with `y² f'' + (L − c² y²) f = 0`. -/
def WhitSol (L : ℂ) (c : ℝ) (f f' : ℝ → ℂ) : Prop :=
  ∀ y : ℝ, 0 < y → HasDerivAt f (f' y) y ∧
    ∃ f'' : ℂ, HasDerivAt f' f'' y ∧ (y : ℂ) ^ 2 * f'' + (L - (c : ℂ) ^ 2 * (y : ℂ) ^ 2) * f y = 0

/-- The Wronskian `f g' − f' g`. -/
noncomputable def wron (f f' g g' : ℝ → ℂ) (y : ℝ) : ℂ := f y * g' y - f' y * g y

theorem second_eq {L : ℂ} {c y : ℝ} (hy : 0 < y) {f'' F : ℂ}
    (h : (y : ℂ) ^ 2 * f'' + (L - (c : ℂ) ^ 2 * (y : ℂ) ^ 2) * F = 0) :
    f'' = ((c : ℂ) ^ 2 - L / (y : ℂ) ^ 2) * F := by
  have hy0 : (y : ℂ) ≠ 0 := by exact_mod_cast hy.ne'
  field_simp
  linear_combination h

/-- **The Wronskian is constant.** -/
theorem wron_const {L : ℂ} {c : ℝ} {f f' g g' : ℝ → ℂ} (hf : WhitSol L c f f') (hg : WhitSol L c g g')
    {y z : ℝ} (hy : 0 < y) (hz : 0 < z) : wron f f' g g' y = wron f f' g g' z := by
  have hd : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt (wron f f' g g') 0 t := by
    intro t ht
    obtain ⟨hf1, f2, hf2, ef⟩ := hf t ht
    obtain ⟨hg1, g2, hg2, eg⟩ := hg t ht
    have h := (hf1.mul hg2).sub (hf2.mul hg1)
    rw [second_eq ht ef, second_eq ht eg] at h
    show HasDerivAt (fun t => f t * g' t - f' t * g t) 0 t
    have h' : HasDerivAt (fun t => f t * g' t - f' t * g t)
        (f' t * g' t + f t * (((c : ℂ) ^ 2 - L / (t : ℂ) ^ 2) * g t) -
          (((c : ℂ) ^ 2 - L / (t : ℂ) ^ 2) * f t * g t + f' t * g' t)) t := h
    exact h'.congr_deriv (by ring)
  exact isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi
    (fun t ht => (hd t ht).differentiableAt.differentiableWithinAt) (fun t ht => (hd t ht).deriv) hy hz

/-! ## 2. Uniqueness -/

/-- The first-order system `(u, w)' = (w, q u)`. -/
def whitField (q : ℂ) (X : ℂ × ℂ) : ℂ × ℂ := (X.2, q * X.1)

theorem lipschitz_whitField (q : ℂ) : LipschitzWith (max 1 ‖q‖₊) (whitField q) := by
  refine LipschitzWith.of_dist_le_mul fun X Y => ?_
  simp only [whitField, Prod.dist_eq, NNReal.coe_max, NNReal.coe_one, coe_nnnorm]
  have h1 : dist X.2 Y.2 ≤ max (dist X.1 Y.1) (dist X.2 Y.2) := le_max_right _ _
  have h2 : dist X.1 Y.1 ≤ max (dist X.1 Y.1) (dist X.2 Y.2) := le_max_left _ _
  have h0 : 0 ≤ max (dist X.1 Y.1) (dist X.2 Y.2) := le_trans dist_nonneg h1
  refine max_le ?_ ?_
  · calc dist X.2 Y.2 ≤ 1 * max (dist X.1 Y.1) (dist X.2 Y.2) := by linarith
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) h0
  · rw [dist_eq_norm, ← mul_sub, norm_mul, ← dist_eq_norm]
    calc ‖q‖ * dist X.1 Y.1 ≤ ‖q‖ * max (dist X.1 Y.1) (dist X.2 Y.2) :=
          mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) h0

/-- A solution with zero value and zero derivative at one point vanishes on `y > 0`. -/
theorem whitSol_zero {L : ℂ} {c : ℝ} {h h' : ℝ → ℂ} (hh : WhitSol L c h h') {y₀ : ℝ} (hy₀ : 0 < y₀)
    (h0 : h y₀ = 0) (h1 : h' y₀ = 0) {y : ℝ} (hy : 0 < y) : h y = 0 := by
  set a := min y y₀ / 2 with ha
  set b := max y y₀ + 1 with hb
  have ha0 : 0 < a := by positivity
  have hmem : ∀ t ∈ Ioo a b, 0 < t := fun t ht => ha0.trans ht.1
  set K : NNReal := max 1 ⟨(c : ℝ) ^ 2 + ‖L‖ / a ^ 2, by positivity⟩ with hK
  have hv : ∀ t ∈ Ioo a b, LipschitzOnWith K (fun X => whitField ((c : ℂ) ^ 2 - L / (t : ℂ) ^ 2) X) univ := by
    intro t ht
    refine ((lipschitz_whitField _).weaken ?_).lipschitzOnWith
    refine max_le_max le_rfl ?_
    show ‖(c : ℂ) ^ 2 - L / (t : ℂ) ^ 2‖ ≤ (c : ℝ) ^ 2 + ‖L‖ / a ^ 2
    have ht0 : 0 < t := hmem t ht
    calc ‖(c : ℂ) ^ 2 - L / (t : ℂ) ^ 2‖ ≤ ‖(c : ℂ) ^ 2‖ + ‖L / (t : ℂ) ^ 2‖ := norm_sub_le _ _
      _ = (c : ℝ) ^ 2 + ‖L‖ / t ^ 2 := by
          rw [norm_div, norm_pow, norm_pow, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
            Real.norm_eq_abs, sq_abs, sq_abs]
      _ ≤ (c : ℝ) ^ 2 + ‖L‖ / a ^ 2 := by
          gcongr
          exact ht.1.le
  have hX : ∀ t ∈ Ioo a b, HasDerivAt (fun t => (h t, h' t))
      (whitField ((c : ℂ) ^ 2 - L / (t : ℂ) ^ 2) (h t, h' t)) t ∧ (h t, h' t) ∈ (univ : Set (ℂ × ℂ)) := by
    intro t ht
    obtain ⟨d1, h2, d2, e⟩ := hh t (hmem t ht)
    refine ⟨?_, mem_univ _⟩
    rw [second_eq (hmem t ht) e] at d2
    exact d1.prodMk d2
  have hZ : ∀ t ∈ Ioo a b, HasDerivAt (fun _ : ℝ => ((0 : ℂ), (0 : ℂ)))
      (whitField ((c : ℂ) ^ 2 - L / (t : ℂ) ^ 2) ((0 : ℂ), (0 : ℂ))) t ∧
        ((0 : ℂ), (0 : ℂ)) ∈ (univ : Set (ℂ × ℂ)) := by
    intro t _
    refine ⟨?_, mem_univ _⟩
    exact (hasDerivAt_const t ((0 : ℂ), (0 : ℂ))).congr_deriv (by simp [whitField]; rfl)
  have hy₀m : y₀ ∈ Ioo a b := ⟨by
      have := min_le_right y y₀
      linarith, by
      have := le_max_right y y₀
      linarith⟩
  have hym : y ∈ Ioo a b := ⟨by
      have := min_le_left y y₀
      linarith, by
      have := le_max_left y y₀
      linarith⟩
  have heq := ODE_solution_unique_of_mem_Ioo (v := fun t X => whitField ((c : ℂ) ^ 2 - L / (t : ℂ) ^ 2) X)
    (s := fun _ => univ) hv hy₀m hX hZ (by simp [h0, h1]) hym
  exact congrArg Prod.fst heq

/-- **Uniqueness**: if the Wronskian of two solutions vanishes at `y₀` and `g(y₀) ≠ 0`, then `f = (f(y₀)/g(y₀)) g`. -/
theorem whitSol_unique {L : ℂ} {c : ℝ} {f f' g g' : ℝ → ℂ} (hf : WhitSol L c f f') (hg : WhitSol L c g g')
    {y₀ : ℝ} (hy₀ : 0 < y₀) (hg0 : g y₀ ≠ 0) (hw : wron f f' g g' y₀ = 0) {y : ℝ} (hy : 0 < y) :
    f y = f y₀ / g y₀ * g y := by
  set C := f y₀ / g y₀ with hC
  have hh : WhitSol L c (fun t => f t - C * g t) (fun t => f' t - C * g' t) := by
    intro t ht
    obtain ⟨df, f2, df2, ef⟩ := hf t ht
    obtain ⟨dg, g2, dg2, eg⟩ := hg t ht
    refine ⟨df.sub (dg.const_mul C), f2 - C * g2, df2.sub (dg2.const_mul C), ?_⟩
    linear_combination ef - C * eg
  have h0 : f y₀ - C * g y₀ = 0 := by
    rw [hC]
    field_simp
    ring
  have h1 : f' y₀ - C * g' y₀ = 0 := by
    unfold wron at hw
    rw [hC]
    field_simp
    linear_combination -hw
  have := whitSol_zero hh hy₀ h0 h1 hy
  linear_combination this

/-! ## 3. The Wronskian vanishes for a square-integrable solution -/

/-- A nonnegative function integrable on `y > a` takes values below any `δ > 0` beyond any point. -/
theorem exists_lt_of_integrableOn {h : ℝ → ℝ} {a : ℝ} (hi : IntegrableOn h (Ioi a)) {δ : ℝ} (hδ : 0 < δ) (Y : ℝ) :
    ∃ y, max a Y < y ∧ h y < δ := by
  by_contra hcon
  push Not at hcon
  have hsub : IntegrableOn h (Ioi (max a Y)) := hi.mono_set (Ioi_subset_Ioi (le_max_left _ _))
  have hc : IntegrableOn (fun _ : ℝ => δ) (Ioi (max a Y)) := by
    refine Integrable.mono' hsub aestronglyMeasurable_const ?_
    refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun y hy => ?_)
    rw [Real.norm_eq_abs, abs_of_pos hδ]
    exact hcon y hy
  rw [integrableOn_const_iff] at hc
  rcases hc with h0 | hfin
  · exact hδ.ne' (by simpa using h0)
  · simp at hfin

/-- **The Wronskian vanishes** when `g`, `g'` are bounded beyond `Y₀` and `|f|² + |f'|²` is integrable there. -/
theorem wron_eq_zero {L : ℂ} {c : ℝ} {f f' g g' : ℝ → ℂ} (hf : WhitSol L c f f') (hg : WhitSol L c g g')
    {Y₀ M : ℝ} (hY₀ : 0 < Y₀) (hbd : ∀ y, Y₀ < y → ‖g y‖ ≤ M ∧ ‖g' y‖ ≤ M)
    (hint : IntegrableOn (fun y => ‖f y‖ ^ 2 + ‖f' y‖ ^ 2) (Ioi Y₀)) {y : ℝ} (hy : 0 < y) :
    wron f f' g g' y = 0 := by
  by_contra hne
  have hM : 0 ≤ M := le_trans (norm_nonneg _) (hbd (Y₀ + 1) (by linarith)).1
  set w := ‖wron f f' g g' y‖ with hw
  have hw0 : 0 < w := norm_pos_iff.2 hne
  set ε := w / (2 * M + 1) with hε
  have hε0 : 0 < ε := by positivity
  obtain ⟨t, ht, hsmall⟩ := exists_lt_of_integrableOn hint (pow_pos hε0 2) Y₀
  have htY : Y₀ < t := lt_of_le_of_lt (le_max_left _ _) ht
  have ht0 : 0 < t := hY₀.trans htY
  have hft : ‖f t‖ < ε := by
    have : ‖f t‖ ^ 2 < ε ^ 2 := by nlinarith [sq_nonneg ‖f' t‖]
    exact lt_of_pow_lt_pow_left₀ 2 hε0.le this
  have hf't : ‖f' t‖ < ε := by
    have : ‖f' t‖ ^ 2 < ε ^ 2 := by nlinarith [sq_nonneg ‖f t‖]
    exact lt_of_pow_lt_pow_left₀ 2 hε0.le this
  obtain ⟨hgt, hg't⟩ := hbd t htY
  have hconst := wron_const hf hg hy ht0
  have hle : w ≤ 2 * M * ε := by
    rw [hw, hconst, wron]
    calc ‖f t * g' t - f' t * g t‖ ≤ ‖f t‖ * ‖g' t‖ + ‖f' t‖ * ‖g t‖ := by
          refine (norm_sub_le _ _).trans ?_
          rw [norm_mul, norm_mul]
      _ ≤ ε * M + ε * M := by
          gcongr
      _ = 2 * M * ε := by ring
  have : 2 * M * ε < w := by
    rw [hε]
    rw [show 2 * M * (w / (2 * M + 1)) = w * (2 * M / (2 * M + 1)) by ring]
    have : 2 * M / (2 * M + 1) < 1 := by rw [div_lt_one (by positivity)]; linarith
    nlinarith
  linarith

/-! ## 4. The Bessel kernel decays -/

open RH.Bessel.ArchBessel

/-- The constant `∫_{t>0} e^{−(t + 1/t)/2} t^{σ − 1} dt`. -/
noncomputable def besselConst (σ : ℝ) : ℝ := ∫ t in Ioi (0 : ℝ), Real.exp (-((t + t⁻¹) / 2)) * t ^ (σ - 1)

theorem integrableOn_besselConst (σ : ℝ) :
    IntegrableOn (fun t : ℝ => Real.exp (-((t + t⁻¹) / 2)) * t ^ (σ - 1)) (Ioi 0) := by
  have h := (integrableOn_exp_neg_mul_add_inv_mul_cpow (σ : ℂ) 1 one_pos).norm
  refine IntegrableOn.congr_fun h (fun t ht => ?_) measurableSet_Ioi
  have ht0 : 0 < t := ht
  simp only [one_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  rw [Complex.norm_cpow_eq_rpow_re_of_pos ht0]
  simp

/-- **`besselKernel ν x ≤ e^{1−x} C(Re ν)` for `x ≥ 1`.** -/
theorem norm_besselKernel_le (ν : ℂ) {x : ℝ} (hx : 1 ≤ x) :
    ‖besselKernel ν x‖ ≤ Real.exp (1 - x) * besselConst ν.re := by
  rw [besselKernel_def, besselConst, ← integral_const_mul]
  refine norm_integral_le_of_norm_le ((integrableOn_besselConst ν.re).const_mul _) ?_
  refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht => ?_)
  have ht0 : 0 < t := ht
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
    Complex.norm_cpow_eq_rpow_re_of_pos ht0]
  simp only [sub_re, one_re]
  rw [← mul_assoc, ← Real.exp_add]
  gcongr
  have hu : 2 ≤ t + t⁻¹ := by
    have h1 : 0 < t⁻¹ := inv_pos.2 ht0
    have h2 : t * t⁻¹ = 1 := mul_inv_cancel₀ ht0.ne'
    nlinarith [sq_nonneg (t - 1), sq_nonneg (t - t⁻¹)]
  nlinarith

/-- The derivative of `besselKernel ν` is `−besselKernel (ν + 1) + (ν/x) besselKernel ν`. -/
theorem deriv_besselKernel (ν : ℂ) {x : ℝ} (hx : 0 < x) :
    deriv (fun x : ℝ => besselKernel ν x) x = -besselKernel (ν + 1) x + ν / (x : ℂ) * besselKernel ν x :=
  (hasDerivAt_besselKernel_and_hasDerivAt_deriv_besselKernel ν x hx).1.deriv

/-- **The derivative decays too**: `|K'(x)| ≤ e^{1−x}(C(Re ν + 1) + |ν| C(Re ν))` for `x ≥ 1`. -/
theorem norm_besselKernel_deriv_le (ν : ℂ) {x : ℝ} (hx : 1 ≤ x) :
    ‖deriv (fun x : ℝ => besselKernel ν x) x‖ ≤
      Real.exp (1 - x) * (besselConst (ν.re + 1) + ‖ν‖ * besselConst ν.re) := by
  have hx0 : 0 < x := lt_of_lt_of_le one_pos hx
  rw [deriv_besselKernel ν hx0]
  have h1 := norm_besselKernel_le (ν + 1) hx
  have h2 := norm_besselKernel_le ν hx
  simp only [add_re, one_re] at h1
  calc ‖-besselKernel (ν + 1) x + ν / (x : ℂ) * besselKernel ν x‖
      ≤ ‖besselKernel (ν + 1) x‖ + ‖ν / (x : ℂ)‖ * ‖besselKernel ν x‖ := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_neg, norm_mul]
    _ ≤ Real.exp (1 - x) * besselConst (ν.re + 1) + ‖ν‖ * (Real.exp (1 - x) * besselConst ν.re) := by
        gcongr
        rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx0]
        exact div_le_self (norm_nonneg _) hx
    _ = _ := by ring

end RH.BilliardBound
