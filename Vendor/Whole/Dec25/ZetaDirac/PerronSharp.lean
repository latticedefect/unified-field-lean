import Vendor.Whole.Dec25.ZetaDirac.MertensExplicit
import Vendor.Whole.Dec25.ZetaDirac.MertensResidue

/-!
# The truncated Perron formula for `1/ζ`, and Mertens' explicit formula at the sharp cutoff (2026-12-26)

Tom: "Prove truncated Perron", "Sharp-cutoff Perron so explicit_formula_of_limits gives M(x) at non-integer x".

* **`perron_one_term`**: for `y > 0`, `y ≠ 1`, `b > 0`, `T > 0`,
  `|(1/2π) ∫_{−T}^{T} y^{b+it}/(b+it) dt − [y > 1]| ≤ y^b/(π T |log y|)`. Two rectangles of OpenAI's `Rectangle.residues`:
  `[−R, b] × [−T, T]` around the pole at `0` (residue `1`) for `y > 1`, `[b, R] × [−T, T]` with no pole for `y < 1`, the far
  edge `≤ T/(πR)` and each horizontal edge `≤ y^b/(2πT|log y|)`, then `R → ∞`;
* **`norm_perronInvZeta_sub_le`, `tendsto_perronInvZeta`** (truncated Perron for `1/ζ`): for `x > 1` not an integer and
  `b > 1`, `|(1/2π) ∫_{−T}^{T} x^s/(s ζ(s)) dt − M(x)| ≤ K/T` on `Re s = b`: `1/ζ = ∑ μ(n) n^{−s}` termwise
  (`hasSum_perronInvZeta`, dominated convergence), each term by `perron_one_term` at `y = x/n`, with `|log(x/n)|` bounded
  below because `x` is not an integer;
* **`mertens_explicit_sharp`**: if every zero is simple, along the good heights `T_j` of `inv_zeta_good_heights_strip`, for
  every non-integer `x > 1`, `∑_{|γ| < T_j} x^ρ/(ρ ζ′(ρ)) → M(x) + 2 − L(x)`, `L(x) = (1/2π) ∫ x^s/(s ζ(s))` on
  `Re s = −½`. This discharges the three hypotheses of `explicit_formula_of_limits`: the right edge by truncated Perron, the
  horizontal edges by the good heights, the left edge by `inv_zeta_left_line_decay`
  (`|1/ζ(−½ + it)| = O(|t|^{−1/2})`, from `Γ(3/2 + iτ) = (½ + iτ) Γ(½ + iτ)`).
-/

namespace RH.ZetaDirac

open Complex MeasureTheory Filter Topology Set
open SelbergZeros.Zeta (height)
open OAI.NumberTheory.ExtendedRiemannHypothesis.Rectangle (boundaryIntegral closedRect innerRect residues
  verticalEdge horizontalEdge xy)
open scoped ArithmeticFunction.Moebius

noncomputable section

/-! ### One term: `(1/2πi) ∫ y^s/s ds` -/

/-- `y^s/s`. -/
def perronKernel (y : ℝ) (s : ℂ) : ℂ := (y : ℂ) ^ s / s

theorem differentiableAt_perronKernel {y : ℝ} (hy : 0 < y) {s : ℂ} (hs : s ≠ 0) :
    DifferentiableAt ℂ (perronKernel y) s :=
  (DifferentiableAt.const_cpow differentiableAt_id (Or.inl (ofReal_ne_zero.mpr hy.ne'))).div
    differentiableAt_id hs

theorem norm_perronKernel {y : ℝ} (hy : 0 < y) (s : ℂ) : ‖perronKernel y s‖ = y ^ s.re / ‖s‖ := by
  rw [perronKernel, norm_div, Complex.norm_cpow_eq_rpow_re_of_pos hy]

/-- `∫_a^c y^σ dσ = (y^c − y^a)/log y`. -/
theorem integral_const_rpow {y : ℝ} (hy : 0 < y) (hy1 : y ≠ 1) (a c : ℝ) :
    ∫ σ in a..c, y ^ σ = (y ^ c - y ^ a) / Real.log y := by
  have hl : Real.log y ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one hy hy1
  have hcont : Continuous fun σ : ℝ => y ^ σ := continuous_const.rpow continuous_id fun _ => Or.inl hy.ne'
  have hd : ∀ σ, HasDerivAt (fun σ : ℝ => y ^ σ / Real.log y) (y ^ σ) σ := fun σ => by
    have := ((Real.hasStrictDerivAt_const_rpow hy σ).hasDerivAt).div_const (Real.log y)
    rwa [mul_div_assoc, div_self hl, mul_one] at this
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun σ _ => hd σ) (hcont.intervalIntegrable _ _)]
  ring

theorem norm_two_pi_I : ‖(2 * (Real.pi : ℂ) * I)‖ = 2 * Real.pi := by
  rw [norm_mul, Complex.norm_I, mul_one, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos Real.pi_pos]; norm_num

theorem norm_two_pi : ‖(2 * (Real.pi : ℂ))‖ = 2 * Real.pi := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]; norm_num

/-- A horizontal edge of `y^s/s` at height `η`, `|η| = T`: at most `((y^c − y^a)/log y)/(2πT)`. -/
theorem norm_horizontal_perron_le {y : ℝ} (hy : 0 < y) (hy1 : y ≠ 1) {T : ℝ} (hT : 0 < T) {η : ℝ}
    (hη : |η| = T) {a c : ℝ} (hac : a ≤ c) :
    ‖horizontalEdge (perronKernel y) η a c‖ ≤ (y ^ c - y ^ a) / Real.log y / (2 * Real.pi * T) := by
  have hcont : Continuous fun σ : ℝ => y ^ σ := continuous_const.rpow continuous_id fun _ => Or.inl hy.ne'
  unfold horizontalEdge
  rw [norm_div, norm_two_pi_I]
  have hb : ‖∫ σ in a..c, perronKernel y (xy σ η)‖ ≤ ∫ σ in a..c, y ^ σ / T := by
    refine intervalIntegral.norm_integral_le_of_norm_le hac (Eventually.of_forall fun σ _ => ?_)
      ((hcont.div_const T).intervalIntegrable _ _)
    rw [norm_perronKernel hy]
    have hre : (xy σ η).re = σ := by simp
    have hn : T ≤ ‖xy σ η‖ := by
      have := Complex.abs_im_le_norm (xy σ η)
      rw [OAI.NumberTheory.ExtendedRiemannHypothesis.Rectangle.xy_im, hη] at this
      exact this
    rw [hre]
    exact div_le_div_of_nonneg_left (by positivity) hT hn
  rw [intervalIntegral.integral_div, integral_const_rpow hy hy1] at hb
  calc ‖∫ σ in a..c, perronKernel y (xy σ η)‖ / (2 * Real.pi)
      ≤ (y ^ c - y ^ a) / Real.log y / T / (2 * Real.pi) := by gcongr
    _ = (y ^ c - y ^ a) / Real.log y / (2 * Real.pi * T) := by rw [div_div, mul_comm T]

/-- The far vertical edge `Re s = r`, `y^r ≤ 1`: at most `T/(π|r|)`. -/
theorem norm_vertical_perron_le {y : ℝ} (hy : 0 < y) {r : ℝ} (hr : r ≠ 0) (hyr : y ^ r ≤ 1) {T : ℝ}
    (hT : 0 < T) : ‖verticalEdge (perronKernel y) r (-T) T‖ ≤ T / (Real.pi * |r|) := by
  unfold verticalEdge
  rw [norm_div, norm_two_pi]
  have hr0 : 0 < |r| := abs_pos.mpr hr
  have hb : ‖∫ t in (-T)..T, perronKernel y (xy r t)‖ ≤ 1 / |r| * |T - (-T)| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun t _ => by
      rw [norm_perronKernel hy]
      have hre : (xy r t).re = r := by simp
      have hn : |r| ≤ ‖xy r t‖ := by have := Complex.abs_re_le_norm (xy r t); rwa [hre] at this
      rw [hre]
      calc y ^ r / ‖xy r t‖ ≤ 1 / ‖xy r t‖ := by gcongr
        _ ≤ 1 / |r| := by gcongr
  rw [show |T - -T| = 2 * T by rw [sub_neg_eq_add, abs_of_pos (by linarith)]; ring] at hb
  calc ‖∫ t in (-T)..T, perronKernel y (xy r t)‖ / (2 * Real.pi) ≤ 1 / |r| * (2 * T) / (2 * Real.pi) := by
        gcongr
    _ = T / (Real.pi * |r|) := by field_simp

theorem tendsto_div_mul_atTop {T : ℝ} : Tendsto (fun R : ℝ => T / (Real.pi * R)) atTop (𝓝 0) := by
  have := tendsto_inv_atTop_zero.const_mul (T / Real.pi)
  rw [mul_zero] at this
  refine this.congr fun R => ?_
  rw [← div_eq_mul_inv, div_div]

/-- **`y > 1`**: `|(1/2πi) ∫_{b−iT}^{b+iT} y^s/s ds − 1| ≤ y^b/(πT log y)`. -/
theorem perron_gt_one {y : ℝ} (hy : 1 < y) {b : ℝ} (hb : 0 < b) {T : ℝ} (hT : 0 < T) :
    ‖verticalEdge (perronKernel y) b (-T) T - 1‖ ≤ y ^ b / (Real.pi * T * Real.log y) := by
  have hy0 : 0 < y := by linarith
  have hl : 0 < Real.log y := Real.log_pos hy
  have key : ∀ R : ℝ, 1 ≤ R → ‖verticalEdge (perronKernel y) b (-T) T - 1‖ ≤
      T / (Real.pi * R) + y ^ b / (Real.pi * T * Real.log y) := by
    intro R hR
    have hres := residues (f := perronKernel y) (s := {0}) (r := fun _ => 1) (a := -R) (b := b) (c := -T) (d := T)
      (fun p hp => by
        rw [Finset.mem_singleton] at hp; subst hp
        simp only [innerRect, mem_reProdIm, Complex.zero_re, Complex.zero_im, mem_Ioo]
        exact ⟨⟨by linarith, hb⟩, ⟨by linarith, hT⟩⟩)
      (fun s hs => (differentiableAt_perronKernel hy0 (fun h => hs.2 (by simp [h]))).differentiableWithinAt)
      (fun p hp => by
        rw [Finset.mem_singleton] at hp; subst hp
        have hc : ContinuousAt (fun z : ℂ => (y : ℂ) ^ z) 0 :=
          (continuous_id.const_cpow (Or.inl (ofReal_ne_zero.mpr hy0.ne'))).continuousAt
        have ht := hc.tendsto
        rw [cpow_zero] at ht
        refine (ht.mono_left nhdsWithin_le_nhds).congr' ?_
        filter_upwards [self_mem_nhdsWithin] with z hz
        have hz0 : z ≠ 0 := hz
        simp only [perronKernel, sub_zero]
        field_simp)
    rw [Finset.sum_singleton] at hres
    unfold boundaryIntegral at hres
    have e : verticalEdge (perronKernel y) b (-T) T - 1 = verticalEdge (perronKernel y) (-R) (-T) T -
        (horizontalEdge (perronKernel y) (-T) (-R) b - horizontalEdge (perronKernel y) T (-R) b) := by
      linear_combination hres
    rw [e]
    have h1 := norm_vertical_perron_le hy0 (r := -R) (by linarith)
      (Real.rpow_le_one_of_one_le_of_nonpos hy.le (by linarith)) hT
    rw [abs_neg, abs_of_pos (by linarith : (0 : ℝ) < R)] at h1
    have hbnd : ∀ η : ℝ, |η| = T → ‖horizontalEdge (perronKernel y) η (-R) b‖ ≤
        y ^ b / Real.log y / (2 * Real.pi * T) := by
      intro η hη
      refine (norm_horizontal_perron_le hy0 hy.ne' hT hη (by linarith)).trans ?_
      have : 0 ≤ y ^ (-R) := by positivity
      gcongr
      linarith
    have h2 := hbnd (-T) (by rw [abs_neg, abs_of_pos hT])
    have h3 := hbnd T (abs_of_pos hT)
    calc ‖verticalEdge (perronKernel y) (-R) (-T) T -
          (horizontalEdge (perronKernel y) (-T) (-R) b - horizontalEdge (perronKernel y) T (-R) b)‖
        ≤ ‖verticalEdge (perronKernel y) (-R) (-T) T‖ +
          (‖horizontalEdge (perronKernel y) (-T) (-R) b‖ + ‖horizontalEdge (perronKernel y) T (-R) b‖) :=
          (norm_sub_le _ _).trans (add_le_add le_rfl (norm_sub_le _ _))
      _ ≤ T / (Real.pi * R) + (y ^ b / Real.log y / (2 * Real.pi * T) + y ^ b / Real.log y / (2 * Real.pi * T)) := by
          gcongr
      _ = T / (Real.pi * R) + y ^ b / (Real.pi * T * Real.log y) := by field_simp; ring
  have hlim : Tendsto (fun R : ℝ => T / (Real.pi * R) + y ^ b / (Real.pi * T * Real.log y)) atTop
      (𝓝 (y ^ b / (Real.pi * T * Real.log y))) := by
    simpa using (tendsto_div_mul_atTop (T := T)).add_const (y ^ b / (Real.pi * T * Real.log y))
  exact ge_of_tendsto hlim (eventually_atTop.mpr ⟨1, key⟩)

/-- **`y < 1`**: `|(1/2πi) ∫_{b−iT}^{b+iT} y^s/s ds| ≤ y^b/(πT |log y|)`. -/
theorem perron_lt_one {y : ℝ} (hy0 : 0 < y) (hy : y < 1) {b : ℝ} (hb : 0 < b) {T : ℝ} (hT : 0 < T) :
    ‖verticalEdge (perronKernel y) b (-T) T‖ ≤ y ^ b / (Real.pi * T * |Real.log y|) := by
  have hl : Real.log y < 0 := Real.log_neg hy0 hy
  have habs : |Real.log y| = -Real.log y := abs_of_neg hl
  have key : ∀ R : ℝ, b + 1 ≤ R → ‖verticalEdge (perronKernel y) b (-T) T‖ ≤
      T / (Real.pi * R) + y ^ b / (Real.pi * T * |Real.log y|) := by
    intro R hR
    have hres := residues (f := perronKernel y) (s := ∅) (r := fun _ => 0) (a := b) (b := R) (c := -T) (d := T)
      (fun p hp => by simp at hp)
      (fun s hs => by
        have hre := (mem_reProdIm.mp hs.1).1
        rw [Set.uIcc_of_le (by linarith)] at hre
        have hs0 : s ≠ 0 := fun h => by rw [h] at hre; simp at hre; linarith [hre.1]
        exact (differentiableAt_perronKernel hy0 hs0).differentiableWithinAt)
      (fun p hp => by simp at hp)
    rw [Finset.sum_empty] at hres
    unfold boundaryIntegral at hres
    have e : verticalEdge (perronKernel y) b (-T) T = verticalEdge (perronKernel y) R (-T) T +
        (horizontalEdge (perronKernel y) (-T) b R - horizontalEdge (perronKernel y) T b R) := by
      linear_combination -hres
    rw [e]
    have h1 := norm_vertical_perron_le hy0 (r := R) (by linarith)
      (Real.rpow_le_one hy0.le hy.le (by linarith)) hT
    rw [abs_of_pos (by linarith : (0 : ℝ) < R)] at h1
    have hbnd : ∀ η : ℝ, |η| = T → ‖horizontalEdge (perronKernel y) η b R‖ ≤
        y ^ b / |Real.log y| / (2 * Real.pi * T) := by
      intro η hη
      refine (norm_horizontal_perron_le hy0 hy.ne hT hη (by linarith)).trans ?_
      have h4 : (y ^ R - y ^ b) / Real.log y = (y ^ b - y ^ R) / |Real.log y| := by
        rw [habs, div_neg, ← neg_div, neg_sub]
      rw [h4]
      have : 0 ≤ y ^ R := by positivity
      have : 0 < |Real.log y| := by rw [habs]; linarith
      gcongr
      linarith
    have h2 := hbnd (-T) (by rw [abs_neg, abs_of_pos hT])
    have h3 := hbnd T (abs_of_pos hT)
    calc ‖verticalEdge (perronKernel y) R (-T) T +
          (horizontalEdge (perronKernel y) (-T) b R - horizontalEdge (perronKernel y) T b R)‖
        ≤ ‖verticalEdge (perronKernel y) R (-T) T‖ +
          (‖horizontalEdge (perronKernel y) (-T) b R‖ + ‖horizontalEdge (perronKernel y) T b R‖) :=
          (norm_add_le _ _).trans (add_le_add le_rfl (norm_sub_le _ _))
      _ ≤ T / (Real.pi * R) + (y ^ b / |Real.log y| / (2 * Real.pi * T) + y ^ b / |Real.log y| / (2 * Real.pi * T)) := by
          gcongr
      _ = T / (Real.pi * R) + y ^ b / (Real.pi * T * |Real.log y|) := by
          have : 0 < |Real.log y| := by rw [habs]; linarith
          field_simp; ring
  have hlim : Tendsto (fun R : ℝ => T / (Real.pi * R) + y ^ b / (Real.pi * T * |Real.log y|)) atTop
      (𝓝 (y ^ b / (Real.pi * T * |Real.log y|))) := by
    simpa using (tendsto_div_mul_atTop (T := T)).add_const (y ^ b / (Real.pi * T * |Real.log y|))
  exact ge_of_tendsto hlim (eventually_atTop.mpr ⟨b + 1, key⟩)

/-- **The truncated Perron integral of one term**:
`|(1/2π) ∫_{−T}^{T} y^{b+it}/(b+it) dt − [y > 1]| ≤ y^b/(πT|log y|)` for `y > 0`, `y ≠ 1`, `b > 0`. -/
theorem perron_one_term {y : ℝ} (hy : 0 < y) (hy1 : y ≠ 1) {b : ℝ} (hb : 0 < b) {T : ℝ} (hT : 0 < T) :
    ‖verticalEdge (perronKernel y) b (-T) T - (if 1 < y then 1 else 0)‖ ≤
      y ^ b / (Real.pi * T * |Real.log y|) := by
  rcases lt_or_gt_of_ne hy1 with h | h
  · rw [if_neg (not_lt.mpr h.le), sub_zero]; exact perron_lt_one hy h hb hT
  · rw [if_pos h, abs_of_pos (Real.log_pos h)]; exact perron_gt_one h hb hT

/-! ### Truncated Perron for `1/ζ` -/

theorem term_mul_perronKernel {x : ℝ} (hx : 0 < x) {n : ℕ} (hn : 0 < n) (s : ℂ) :
    LSeries.term (fun n => (μ n : ℂ)) s n * perronKernel x s = (μ n : ℂ) * perronKernel (x / n) s := by
  have hp : (0 : ℝ) < n := by exact_mod_cast hn
  have he : (((x / (n : ℝ)) : ℝ) : ℂ) ^ s = (x : ℂ) ^ s / (n : ℂ) ^ s := by
    rw [cpow_def_of_ne_zero (ofReal_ne_zero.mpr (div_pos hx hp).ne'),
      ← ofReal_log (div_pos hx hp).le, Real.log_div hx.ne' hp.ne', ofReal_sub,
      ofReal_log hx.le, ofReal_log hp.le, ofReal_natCast, sub_mul, exp_sub,
      cpow_def_of_ne_zero (ofReal_ne_zero.mpr hx.ne'),
      cpow_def_of_ne_zero (by exact_mod_cast hn.ne' : (n : ℂ) ≠ 0)]
  rw [LSeries.term_of_ne_zero hn.ne', perronKernel, perronKernel, he]
  ring

/-- The Perron integral of `x^s/(s ζ(s))` on `Re s = b`, truncated at height `T`. -/
def perronInvZeta (x b T : ℝ) : ℂ := verticalEdge (fun s => (x : ℂ) ^ s / (s * riemannZeta s)) b (-T) T

/-- **`1/ζ = ∑ μ(n) n^{−s}` under the truncated integral** (dominated convergence on `[−T, T]`). -/
theorem hasSum_perronInvZeta {x : ℝ} (hx : 0 < x) {b : ℝ} (hb : 1 < b) (T : ℝ) :
    HasSum (fun n : ℕ => if n = 0 then (0 : ℂ) else (μ n : ℂ) * verticalEdge (perronKernel (x / n)) b (-T) T)
      (perronInvZeta x b T) := by
  have hμ : LSeriesSummable (fun n => (μ n : ℂ)) b :=
    ArithmeticFunction.LSeriesSummable_moebius_iff.mpr (by simpa using hb)
  set F : ℕ → ℝ → ℂ := fun n t =>
    LSeries.term (fun n => (μ n : ℂ)) (xy b t) n * perronKernel x (xy b t) with hF
  have hs0 : ∀ t : ℝ, xy b t ≠ 0 := fun t h => by
    have := congrArg Complex.re h; simp at this; linarith
  have hFeq : ∀ n t, F n t = if n = 0 then 0 else (μ n : ℂ) * perronKernel (x / n) (xy b t) := by
    intro n t
    rcases n.eq_zero_or_pos with rfl | hn
    · simp [hF, LSeries.term]
    · rw [if_neg hn.ne', hF]; exact term_mul_perronKernel hx hn _
  have hxy : Continuous fun t : ℝ => xy b t := by unfold xy; fun_prop
  have hpc : ∀ y : ℝ, 0 < y → Continuous fun t : ℝ => perronKernel y (xy b t) := fun y hy =>
    continuous_iff_continuousAt.mpr fun t =>
      (differentiableAt_perronKernel hy (hs0 t)).continuousAt.comp hxy.continuousAt
  have hFc : ∀ n, Continuous (F n) := by
    intro n
    have e : F n = fun t => if n = 0 then 0 else (μ n : ℂ) * perronKernel (x / n) (xy b t) := funext (hFeq n)
    rw [e]
    rcases n.eq_zero_or_pos with rfl | hn
    · simp only [if_pos rfl]; exact continuous_const
    · simp only [if_neg hn.ne']
      exact continuous_const.mul (hpc _ (div_pos hx (by exact_mod_cast hn)))
  set bound : ℕ → ℝ → ℝ := fun n _ => ‖LSeries.term (fun n => (μ n : ℂ)) (b : ℂ) n‖ * (x ^ b / b) with hbound
  have hbd : ∀ n t, ‖F n t‖ ≤ bound n t := by
    intro n t
    simp only [hF, hbound, norm_mul]
    have h1 : ‖LSeries.term (fun n => (μ n : ℂ)) (xy b t) n‖ = ‖LSeries.term (fun n => (μ n : ℂ)) (b : ℂ) n‖ := by
      simp only [LSeries.norm_term_eq]; simp
    rw [h1, norm_perronKernel hx]
    have hre : (xy b t).re = b := by simp
    rw [hre]
    have hn : b ≤ ‖xy b t‖ := by
      have := Complex.abs_re_le_norm (xy b t); rwa [hre, abs_of_pos (by linarith)] at this
    gcongr
  have hsumb : ∀ t : ℝ, Summable fun n => bound n t := fun t => (Summable.norm hμ).mul_right _
  have hlim : ∀ t, HasSum (fun n => F n t) ((x : ℂ) ^ (xy b t) / (xy b t * riemannZeta (xy b t))) := by
    intro t
    have hs : LSeriesSummable (fun n => (μ n : ℂ)) (xy b t) :=
      (LSeriesSummable_iff_of_re_eq_re (by simp)).mp hμ
    have h := hs.LSeriesHasSum.mul_right (perronKernel x (xy b t))
    have hL : LSeries (fun n => (μ n : ℂ)) (xy b t) = (riemannZeta (xy b t))⁻¹ := by
      rw [← RH.PrimeErrors.recip_eq_LSeries (by simp; linarith), RH.PrimeErrors.recip_eq]
      intro h1; have := congrArg Complex.re h1; simp at this; linarith
    rw [hL] at h
    have e : (x : ℂ) ^ (xy b t) / (xy b t * riemannZeta (xy b t)) =
        (riemannZeta (xy b t))⁻¹ * perronKernel x (xy b t) := by
      unfold perronKernel; ring
    rw [e]
    exact h
  have hint := intervalIntegral.hasSum_integral_of_dominated_convergence (a := -T) (b := T)
    (F := F) (f := fun t => (x : ℂ) ^ (xy b t) / (xy b t * riemannZeta (xy b t))) bound
    (fun n => (hFc n).aestronglyMeasurable) (fun n => Eventually.of_forall fun t _ => hbd n t)
    (Eventually.of_forall fun t _ => hsumb t)
    (show IntervalIntegrable (fun t => ∑' n, bound n t) volume (-T) T by
      simp only [hbound]; exact intervalIntegrable_const)
    (Eventually.of_forall fun t _ => hlim t)
  have h2 := hint.div_const (2 * (Real.pi : ℂ))
  have hfun : (fun n : ℕ => if n = 0 then (0 : ℂ) else (μ n : ℂ) * verticalEdge (perronKernel (x / n)) b (-T) T) =
      fun n => (∫ t in (-T)..T, F n t) / (2 * (Real.pi : ℂ)) := by
    funext n
    rcases n.eq_zero_or_pos with rfl | hn
    · simp [hFeq]
    · rw [if_neg hn.ne']
      simp only [hFeq, if_neg hn.ne']
      rw [intervalIntegral.integral_const_mul, verticalEdge, mul_div_assoc]
  rw [hfun]
  exact h2

/-- **The truncated Perron formula for `1/ζ`**: for `x > 1` not an integer and `b > 1` there is `K` with
`|(1/2π) ∫_{−T}^{T} x^s/(s ζ(s)) dt − M(x)| ≤ K/T` on `Re s = b`, for every `T > 0`. -/
theorem norm_perronInvZeta_sub_le {x : ℝ} (hx : 1 < x) (hxn : ∀ n : ℕ, x ≠ n) {b : ℝ} (hb : 1 < b) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ T : ℝ, 0 < T →
      ‖perronInvZeta x b T - ((RH.Thesis.MoebiusDoor.mertens x : ℤ) : ℂ)‖ ≤ K / T := by
  have hx0 : 0 < x := by linarith
  set N := ⌊x⌋₊ with hN
  have hN1 : 1 ≤ N := Nat.le_floor (by norm_num; linarith)
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN1
  have hNx : (N : ℝ) < x := lt_of_le_of_ne (Nat.floor_le hx0.le) (fun h => hxn N h.symm)
  have hxN1 : x < N + 1 := Nat.lt_floor_add_one x
  set c := min (Real.log (x / N)) (Real.log ((N + 1) / x)) with hc
  have hc0 : 0 < c := lt_min (Real.log_pos (by rw [lt_div_iff₀ hN0]; linarith))
    (Real.log_pos (by rw [lt_div_iff₀ hx0]; linarith))
  have hlog : ∀ n : ℕ, 1 ≤ n → c ≤ |Real.log (x / n)| := by
    intro n hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    rcases le_or_gt n N with h | h
    · have hle : x / N ≤ x / n := div_le_div_of_nonneg_left hx0.le hn0 (by exact_mod_cast h)
      have h1 : 1 < x / N := by rw [lt_div_iff₀ hN0]; linarith
      rw [abs_of_pos (Real.log_pos (lt_of_lt_of_le h1 hle))]
      exact (min_le_left _ _).trans (Real.log_le_log (by positivity) hle)
    · have hn' : (N : ℝ) + 1 ≤ n := by exact_mod_cast h
      have hlt : x / n < 1 := by rw [div_lt_one hn0]; linarith
      rw [abs_of_neg (Real.log_neg (by positivity) hlt), ← Real.log_inv, inv_div]
      exact (min_le_right _ _).trans (Real.log_le_log (by positivity) (div_le_div_of_nonneg_right hn' hx0.le))
  set B : ℕ → ℝ := fun n => x ^ b / (Real.pi * c) * ((n : ℝ) ^ b)⁻¹ with hB
  have hBs : Summable B := (Real.summable_nat_rpow_inv.mpr hb).mul_left _
  have hB0 : ∀ n, 0 ≤ B n := fun n => by simp only [hB]; positivity
  refine ⟨∑' n, B n, tsum_nonneg hB0, fun T hT => ?_⟩
  -- the Möbius sum, as a sum over all `n`
  set G : ℕ → ℂ := fun n => if n = 0 then 0 else (μ n : ℂ) * (if 1 < x / n then 1 else 0) with hG
  have hGM : HasSum G ((RH.Thesis.MoebiusDoor.mertens x : ℤ) : ℂ) := by
    have hzero : ∀ n ∉ Finset.range (N + 1), G n = 0 := by
      intro n hn
      have hn' : N + 1 ≤ n := by simpa using hn
      have hn0 : n ≠ 0 := by omega
      have hlt : ¬ 1 < x / n := by
        rw [not_lt, div_le_one (by exact_mod_cast Nat.pos_of_ne_zero hn0)]
        have : (N : ℝ) + 1 ≤ n := by exact_mod_cast hn'
        linarith
      simp [hG, hn0, hlt]
    have hsum : ∑ n ∈ Finset.range (N + 1), G n = ((RH.Thesis.MoebiusDoor.mertens x : ℤ) : ℂ) := by
      unfold RH.Thesis.MoebiusDoor.mertens
      push_cast
      rw [← hN]
      symm
      rw [← Finset.sum_subset (s₁ := Finset.Icc 1 N) (s₂ := Finset.range (N + 1))
        (fun n hn => by simp at hn ⊢; omega)
        (fun n hn hnot => by
          have : n = 0 := by simp at hn hnot; omega
          simp [hG, this])]
      refine Finset.sum_congr rfl fun n hn => ?_
      obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hn
      have hn0 : n ≠ 0 := by omega
      have hgt : 1 < x / n := by
        rw [one_lt_div (by exact_mod_cast Nat.pos_of_ne_zero hn0)]
        have : (n : ℝ) ≤ N := by exact_mod_cast h2
        linarith
      simp [hG, hn0, hgt]
    rw [← hsum]
    exact hasSum_sum_of_ne_finset_zero hzero
  have hV := hasSum_perronInvZeta hx0 hb T
  have hdiff := hV.sub hGM
  refine hdiff.norm_le_of_bounded ((hBs.hasSum).div_const T) fun n => ?_
  rcases n.eq_zero_or_pos with rfl | hn
  · simp [hG, hB, Real.zero_rpow (by linarith : b ≠ 0)]
  · have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have hy : 0 < x / n := div_pos hx0 hn0
    have hy1 : x / n ≠ 1 := fun h => hxn n (by field_simp at h; linarith)
    have hone := perron_one_term hy hy1 (by linarith : (0 : ℝ) < b) hT
    have hl := hlog n hn
    simp only [hG, if_neg hn.ne']
    rw [← mul_sub, norm_mul, Complex.norm_intCast]
    have hμ1 : |((μ n : ℤ) : ℝ)| ≤ 1 := by exact_mod_cast ArithmeticFunction.abs_moebius_le_one
    have hdiv : (x / n) ^ b = x ^ b * ((n : ℝ) ^ b)⁻¹ := by
      rw [Real.div_rpow hx0.le hn0.le, div_eq_mul_inv]
    calc |((μ n : ℤ) : ℝ)| * ‖verticalEdge (perronKernel (x / n)) b (-T) T - (if 1 < x / n then 1 else 0)‖
        ≤ 1 * ((x / n) ^ b / (Real.pi * T * |Real.log (x / n)|)) := by
          gcongr
      _ ≤ (x / n) ^ b / (Real.pi * T * c) := by
          rw [one_mul]
          gcongr
      _ = B n / T := by
          simp only [hB]; rw [hdiv]; field_simp

theorem tendsto_perronInvZeta {x : ℝ} (hx : 1 < x) (hxn : ∀ n : ℕ, x ≠ n) {b : ℝ} (hb : 1 < b) :
    Tendsto (fun T => perronInvZeta x b T) atTop (𝓝 ((RH.Thesis.MoebiusDoor.mertens x : ℤ) : ℂ)) := by
  obtain ⟨K, hK, hbd⟩ := norm_perronInvZeta_sub_le hx hxn hb
  refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
    ((eventually_gt_atTop 0).mono fun T hT => hbd T hT) ?_)
  have := tendsto_inv_atTop_zero.const_mul K
  rw [mul_zero] at this
  exact this.congr fun T => (div_eq_mul_inv K T).symm

/-! ### The left edge and the horizontal edges of `x^s/(sζ(s))` -/

theorem mertensKernel_eq_of_Gammaℝ {x : ℝ} {s : ℂ} (hs0 : s ≠ 0) (hs1 : s ≠ 1) (hG : Gammaℝ s ≠ 0) :
    mertensKernel x s = (x : ℂ) ^ s / (s * riemannZeta s) := by
  have hxi := RH.Thesis.Xi.xi_eq_completed hs0 hs1
  unfold mertensKernel
  rw [riemannZeta_def_of_ne_zero hs0, hxi]
  have h1 : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  by_cases hΛ : completedRiemannZeta s = 0
  · simp [hΛ]
  · field_simp

theorem Gammaℝ_ne_zero_of_im_ne_zero {s : ℂ} (h : s.im ≠ 0) : Gammaℝ s ≠ 0 := fun h0 => by
  obtain ⟨n, hn⟩ := Complex.Gammaℝ_eq_zero_iff.mp h0
  apply h; rw [hn]; simp

theorem Gammaℝ_ne_zero_of_re_eq {s : ℂ} (h : s.re = -1 / 2) : Gammaℝ s ≠ 0 := fun h0 => by
  obtain ⟨n, hn⟩ := Complex.Gammaℝ_eq_zero_iff.mp h0
  rw [hn] at h; simp at h
  have h2 : (4 : ℝ) * n = 1 := by linarith
  have h3 : (4 * n : ℕ) = 1 := by exact_mod_cast h2
  omega

/-- **`|Γ(3/2 + iτ) cos(π(3/2 + iτ)/2)| ≥ |τ| √π/√3`** for `|τ| ≥ 1`: `Γ(3/2 + iτ) = (½ + iτ) Γ(½ + iτ)`. -/
theorem norm_Gamma_three_halves_mul_cos_ge {τ : ℝ} (hτ : 1 ≤ |τ|) :
    |τ| * (Real.sqrt Real.pi / Real.sqrt 3) ≤
      ‖Complex.Gamma (((3 / 2 : ℝ) : ℂ) + τ * I) * Complex.cos (Real.pi * (((3 / 2 : ℝ) : ℂ) + τ * I) / 2)‖ := by
  set z : ℂ := 1 / 2 + τ * I with hz
  have hz0 : z ≠ 0 := fun h => by have := congrArg Complex.re h; simp [hz] at this
  have hw : ((3 / 2 : ℝ) : ℂ) + τ * I = z + 1 := by rw [hz]; push_cast; ring
  have hhalf := CohnElkies.norm_gamma_half_add_imaginary_sq τ
  rw [show (1 / 2 : ℂ) + I * τ = z by rw [hz]; ring] at hhalf
  have hc := abs_sinh_le_norm_cos (Real.pi * (3 / 2) / 2) (Real.pi * τ / 2)
  rw [show ((Real.pi * (3 / 2) / 2 : ℝ) : ℂ) + ((Real.pi * τ / 2 : ℝ) : ℂ) * I =
    Real.pi * (((3 / 2 : ℝ) : ℂ) + τ * I) / 2 by push_cast; ring] at hc
  rw [hw, Complex.Gamma_add_one z hz0, ← hw, norm_mul, norm_mul]
  set g := ‖Complex.Gamma z‖ with hgdef
  have hcosh : 0 < Real.cosh (Real.pi * τ) := Real.cosh_pos _
  set Q := Real.sqrt (Real.cosh (Real.pi * τ)) with hQ
  have hQ0 : 0 < Q := Real.sqrt_pos.mpr hcosh
  have hg0 : 0 ≤ g := norm_nonneg _
  have hgQ : g * Q = Real.sqrt Real.pi := by
    have hsq : (g * Q) ^ 2 = Real.pi := by
      rw [mul_pow, hQ, Real.sq_sqrt hcosh.le, hhalf]; field_simp
    rw [← hsq, Real.sqrt_sq (by positivity)]
  set S := |Real.sinh (Real.pi * τ / 2)| with hS
  have hS1 : 1 ≤ S := by
    rw [hS, Real.abs_sinh]
    have h1 : 1 ≤ |Real.pi * τ / 2| := by
      rw [abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_two]
      have := Real.pi_gt_three
      nlinarith
    exact h1.trans ((Real.self_le_sinh_iff).mpr (abs_nonneg _))
  have hch : Real.cosh (Real.pi * τ) = 1 + 2 * S ^ 2 := by
    rw [hS, sq_abs, show Real.pi * τ = 2 * (Real.pi * τ / 2) by ring, Real.cosh_two_mul, Real.cosh_sq]; ring
  have hQS : Q ≤ Real.sqrt 3 * S := by
    have h1 : Real.sqrt (1 + 2 * S ^ 2) ≤ Real.sqrt (3 * S ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
    have h2 : Real.sqrt (3 * S ^ 2) = Real.sqrt 3 * S := by
      rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by positivity)]
    rw [hQ, hch]
    exact h1.trans (le_of_eq h2)
  have hgS : Real.sqrt Real.pi / Real.sqrt 3 ≤ g * S := by
    rw [div_le_iff₀ (by positivity)]
    calc Real.sqrt Real.pi = g * Q := hgQ.symm
      _ ≤ g * (Real.sqrt 3 * S) := mul_le_mul_of_nonneg_left hQS hg0
      _ = g * S * Real.sqrt 3 := by ring
  have hzn : |τ| ≤ ‖z‖ := by
    have := Complex.abs_im_le_norm z
    rwa [show z.im = τ by simp [hz]] at this
  calc |τ| * (Real.sqrt Real.pi / Real.sqrt 3) ≤ |τ| * (g * S) := by gcongr
    _ = |τ| * g * S := by ring
    _ ≤ ‖z‖ * g * ‖Complex.cos (Real.pi * (((3 / 2 : ℝ) : ℂ) + τ * I) / 2)‖ :=
        mul_le_mul (mul_le_mul_of_nonneg_right hzn hg0) hc (abs_nonneg _) (by positivity)

/-- **`|1/ζ(−½ + it)| ≤ C (1 + |t|)^{−1/2}`**: the functional equation with the gain `|t|` of
`norm_Gamma_three_halves_mul_cos_ge`, and InvZeta's bound on `Re s = 3/2`. -/
theorem inv_zeta_left_line_decay : ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ,
    ‖(riemannZeta (((-1 / 2 : ℝ) : ℂ) + t * I))⁻¹‖ ≤ C * (1 + |t|) ^ (-(1 / 2 : ℝ)) := by
  obtain ⟨CI, hCI, hI⟩ := RH.PrimeErrors.inv_zeta_bound (δ := 1) (ε := 1 / 2) one_pos le_rfl (by norm_num)
  have hcont : Continuous fun t : ℝ => (riemannZeta (((-1 / 2 : ℝ) : ℂ) + t * I))⁻¹ := by
    refine continuous_iff_continuousAt.mpr fun t => ?_
    have hne1 : ((-1 / 2 : ℝ) : ℂ) + t * I ≠ 1 := fun h => by
      have := congrArg Complex.re h; simp at this; norm_num at this
    have h1 : ContinuousAt riemannZeta (((-1 / 2 : ℝ) : ℂ) + t * I) :=
      (differentiableAt_riemannZeta hne1).continuousAt
    have h2 : Continuous fun t : ℝ => ((-1 / 2 : ℝ) : ℂ) + t * I := by fun_prop
    exact (ContinuousAt.comp (f := fun t : ℝ => ((-1 / 2 : ℝ) : ℂ) + t * I) (x := t) h1
      h2.continuousAt).inv₀ (zeta_ne_zero_left_line t)
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn hcont.continuousOn
  set c0 : ℝ := 2 * (2 * Real.pi) ^ (-(3 / 2 : ℝ)) * (Real.sqrt Real.pi / Real.sqrt 3) with hc0def
  have hc0 : 0 < c0 := by positivity
  refine ⟨max (2 * max B 1) (2 * CI / c0), by positivity, fun t => ?_⟩
  have hM : 0 ≤ max (2 * max B 1) (2 * CI / c0) := by positivity
  rcases le_or_gt |t| 1 with ht | ht
  · have hmem : t ∈ Icc (-1 : ℝ) 1 := ⟨(abs_le.mp ht).1, (abs_le.mp ht).2⟩
    have h1 := hB t hmem
    have hp : 1 / 2 ≤ (1 + |t|) ^ (-(1 / 2 : ℝ)) := by
      have a : (2 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ (1 + |t|) ^ (-(1 / 2 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by norm_num)
      have b : (1 / 2 : ℝ) ≤ (2 : ℝ) ^ (-(1 / 2 : ℝ)) := by
        have := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (-1 : ℝ) ≤ -(1 / 2))
        rw [Real.rpow_neg_one] at this
        linarith
      linarith
    calc ‖(riemannZeta (((-1 / 2 : ℝ) : ℂ) + t * I))⁻¹‖ ≤ B := h1
      _ ≤ 2 * max B 1 * (1 / 2) := by have := le_max_left B 1; linarith
      _ ≤ max (2 * max B 1) (2 * CI / c0) * (1 + |t|) ^ (-(1 / 2 : ℝ)) := by
          gcongr
          · exact le_max_left _ _
  · set w : ℂ := ((3 / 2 : ℝ) : ℂ) + ((-t : ℝ) : ℂ) * I with hw
    have hs : 1 - w = ((-1 / 2 : ℝ) : ℂ) + t * I := by rw [hw]; push_cast; ring
    have hwre : w.re = 3 / 2 := by simp [hw]
    have hwim : w.im = -t := by simp [hw]
    have hw1 : w ≠ 1 := fun h => by rw [h] at hwre; norm_num at hwre
    have hwn : ∀ n : ℕ, w ≠ -n := fun n h => by
      rw [h] at hwre; simp at hwre; linarith [Nat.cast_nonneg (α := ℝ) n]
    have hfe := riemannZeta_one_sub hwn hw1
    rw [hs] at hfe
    have hn1 : ‖(2 * (Real.pi : ℂ)) ^ (-w)‖ = (2 * Real.pi) ^ (-(3 / 2 : ℝ)) := by
      rw [show (2 * (Real.pi : ℂ)) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_cpow_eq_rpow_re_of_pos (by positivity), neg_re, hwre]
    have hgc := norm_Gamma_three_halves_mul_cos_ge (τ := -t) (by rw [abs_neg]; exact ht.le)
    rw [abs_neg, ← hw] at hgc
    have hzw : riemannZeta w ≠ 0 := riemannZeta_ne_zero_of_one_lt_re (by rw [hwre]; norm_num)
    have hlow : c0 * |t| * ‖riemannZeta w‖ ≤ ‖riemannZeta (((-1 / 2 : ℝ) : ℂ) + t * I)‖ := by
      rw [hfe]
      simp only [norm_mul, hn1]
      rw [show ‖(2 : ℂ)‖ = 2 by norm_num]
      have hz0 := norm_nonneg (riemannZeta w)
      calc c0 * |t| * ‖riemannZeta w‖ =
          2 * (2 * Real.pi) ^ (-(3 / 2 : ℝ)) * (|t| * (Real.sqrt Real.pi / Real.sqrt 3)) * ‖riemannZeta w‖ := by
            rw [hc0def]; ring
        _ ≤ 2 * (2 * Real.pi) ^ (-(3 / 2 : ℝ)) *
            (‖Complex.Gamma w‖ * ‖Complex.cos (Real.pi * w / 2)‖) * ‖riemannZeta w‖ := by
            have a : |t| * (Real.sqrt Real.pi / Real.sqrt 3) ≤
                ‖Complex.Gamma w‖ * ‖Complex.cos (Real.pi * w / 2)‖ := by rw [← norm_mul]; exact hgc
            have h2 : 0 ≤ 2 * (2 * Real.pi) ^ (-(3 / 2 : ℝ)) := by positivity
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left a h2) hz0
        _ = _ := by ring
    have hI' : ‖(riemannZeta w)⁻¹‖ ≤ CI * (1 + |t|) ^ (1 / 2 : ℝ) := by
      have := hI w (by rw [hwre]; norm_num) (by rw [hwre]; norm_num) hw1
      rwa [hwim, abs_neg] at this
    have ht0 : 0 < |t| := by linarith
    have hpos : 0 < c0 * |t| * ‖riemannZeta w‖ := by have := norm_pos_iff.mpr hzw; positivity
    have h1t : 0 < 1 + |t| := by linarith
    rw [norm_inv]
    calc ‖riemannZeta (((-1 / 2 : ℝ) : ℂ) + t * I)‖⁻¹ ≤ (c0 * |t| * ‖riemannZeta w‖)⁻¹ := inv_anti₀ hpos hlow
      _ = (c0 * |t|)⁻¹ * ‖(riemannZeta w)⁻¹‖ := by rw [norm_inv, mul_inv]
      _ ≤ (2 / (c0 * (1 + |t|))) * (CI * (1 + |t|) ^ (1 / 2 : ℝ)) := by
          gcongr
          rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith
      _ = 2 * CI / c0 * ((1 + |t|) ^ (1 / 2 : ℝ) / (1 + |t|)) := by field_simp
      _ = 2 * CI / c0 * (1 + |t|) ^ (-(1 / 2 : ℝ)) := by
          rw [← Real.rpow_sub_one h1t.ne']; norm_num
      _ ≤ max (2 * max B 1) (2 * CI / c0) * (1 + |t|) ^ (-(1 / 2 : ℝ)) := by
          gcongr
          exact le_max_right _ _

/-- On `Re s = −½`, `x^s/(s ζ(s)) = O((1 + |t|)^{−3/2})`: the left edge is integrable. -/
theorem integrable_mertensKernel_left {x : ℝ} (hx : 1 < x) :
    Integrable fun t : ℝ => mertensKernel x (xy (-1 / 2) t) := by
  obtain ⟨C, hC, hb⟩ := inv_zeta_left_line_decay
  have hx0 : 0 < x := by linarith
  have hxy : Continuous fun t : ℝ => xy (-1 / 2) t := by unfold xy; fun_prop
  have hre : ∀ t, (xy (-1 / 2) t).re = -1 / 2 := fun t => by simp
  have hs0 : ∀ t, xy (-1 / 2) t ≠ 0 := fun t h => by have := hre t; rw [h] at this; norm_num at this
  have hs1 : ∀ t, xy (-1 / 2) t ≠ 1 := fun t h => by have := hre t; rw [h] at this; norm_num at this
  have hc : Continuous fun t : ℝ => mertensKernel x (xy (-1 / 2) t) := by
    refine continuous_iff_continuousAt.mpr fun t => ?_
    have hxi : RH.Thesis.Xi.xi (xy (-1 / 2) t) ≠ 0 := fun h => by
      have := ((RH.Thesis.Xi.xi_zero_iff _).mp h).2.1
      rw [hre t] at this; norm_num at this
    exact (differentiableAt_mertensKernel hx0 (by rw [hre t]; norm_num) (hs0 t) hxi).continuousAt.comp
      hxy.continuousAt
  refine ((SelbergZeros.Perron.height_int (by norm_num : (1 : ℝ) < 3 / 2)).const_mul
    (3 * C * x ^ (-(1 / 2 : ℝ)))).mono' hc.aestronglyMeasurable (Eventually.of_forall fun t => ?_)
  set s := xy (-1 / 2) t with hsdef
  have hp := SelbergZeros.Zeta.height_pos t
  have hn1 : height t ≤ 3 * ‖s‖ := by
    have a := Complex.abs_im_le_norm s
    have b := Complex.abs_re_le_norm s
    rw [hre t] at b
    have him : s.im = t := by simp [hsdef]
    rw [him] at a
    unfold height; norm_num at b; linarith
  have hsn : 0 < ‖s‖ := norm_pos_iff.mpr (hs0 t)
  have hz : ‖(riemannZeta s)⁻¹‖ ≤ C * height t ^ (-(1 / 2 : ℝ)) := by
    have := hb t
    simpa [hsdef, xy, height] using this
  rw [mertensKernel_eq_of_Gammaℝ (hs0 t) (hs1 t) (Gammaℝ_ne_zero_of_re_eq (hre t)), norm_div, norm_mul,
    Complex.norm_cpow_eq_rpow_re_of_pos hx0, hre t]
  have hsinv : ‖s‖⁻¹ ≤ 3 * (height t)⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ hp, inv_mul_le_iff₀ hsn]; linarith
  calc x ^ (-1 / 2 : ℝ) / (‖s‖ * ‖riemannZeta s‖) = x ^ (-(1 / 2) : ℝ) * (‖s‖⁻¹ * ‖(riemannZeta s)⁻¹‖) := by
        rw [norm_inv, div_eq_mul_inv, mul_inv]; norm_num
    _ ≤ x ^ (-(1 / 2) : ℝ) * (3 * (height t)⁻¹ * (C * height t ^ (-(1 / 2 : ℝ)))) := by gcongr
    _ = 3 * C * x ^ (-(1 / 2 : ℝ)) * ((height t)⁻¹ * height t ^ (-(1 / 2 : ℝ))) := by ring
    _ = 3 * C * x ^ (-(1 / 2 : ℝ)) * height t ^ (-(3 / 2 : ℝ)) := by
        rw [← Real.rpow_neg_one, ← Real.rpow_add hp]; norm_num

/-- **The left edge converges**, to `L(x) = (1/2π) ∫ x^s/(s ζ(s))` on `Re s = −½`. -/
theorem tendsto_left_edge_sharp {x : ℝ} (hx : 1 < x) {T : ℕ → ℝ} (hT : Tendsto T atTop atTop) :
    Tendsto (fun k => verticalEdge (mertensKernel x) (-1 / 2) (-T k) (T k)) atTop
      (𝓝 ((∫ t, mertensKernel x (xy (-1 / 2) t)) / (2 * Real.pi))) := by
  unfold verticalEdge
  exact (MeasureTheory.intervalIntegral_tendsto_integral (integrable_mertensKernel_left hx)
    (tendsto_neg_atTop_atBot.comp hT) hT).div_const _

/-- **The horizontal edges vanish at the good heights**, like `T^{−1/2}`. -/
theorem tendsto_horizontal_sharp {x : ℝ} (hx : 1 < x) {C : ℝ} (hC : 0 < C) {T : ℕ → ℝ}
    (hT8 : ∀ j, (8 : ℝ) ≤ T j) (hTtop : Tendsto T atTop atTop)
    (hb : ∀ j, ∀ σ : ℝ, -1 / 2 ≤ σ → σ ≤ 2 →
      ‖(riemannZeta (σ + T j * I))⁻¹‖ ≤ C * (T j + 6) ^ (1 / 2 : ℝ) ∧
      ‖(riemannZeta (σ - T j * I))⁻¹‖ ≤ C * (T j + 6) ^ (1 / 2 : ℝ)) :
    Tendsto (fun j => horizontalEdge (mertensKernel x) (-T j) (-1 / 2) 2 -
      horizontalEdge (mertensKernel x) (T j) (-1 / 2) 2) atTop (𝓝 0) := by
  have hx0 : 0 < x := by linarith
  set K : ℝ := 2 * C * x ^ (2 : ℝ) with hK
  have hK0 : 0 ≤ K := by positivity
  have hpt : ∀ j, ∀ y : ℝ, (y = T j ∨ y = -T j) → ∀ σ : ℝ, -1 / 2 ≤ σ → σ ≤ 2 →
      ‖mertensKernel x (xy σ y)‖ ≤ K * T j ^ (-(1 / 2 : ℝ)) := by
    intro j y hy σ h1 h2
    have hTj := hT8 j
    have hT0 : 0 < T j := by linarith
    set s := xy σ y with hsdef
    have hre : s.re = σ := by simp [hsdef]
    have him : |s.im| = T j := by rcases hy with rfl | rfl <;> simp [hsdef] <;> linarith
    have hsim : s.im ≠ 0 := fun h => by rw [h] at him; simp at him; linarith
    have hs0 : s ≠ 0 := fun h => hsim (by rw [h]; simp)
    have hs1 : s ≠ 1 := fun h => hsim (by rw [h]; simp)
    have hz : ‖(riemannZeta s)⁻¹‖ ≤ C * (T j + 6) ^ (1 / 2 : ℝ) := by
      rcases hy with rfl | rfl
      · have := (hb j σ h1 h2).1; simpa [hsdef, xy] using this
      · have := (hb j σ h1 h2).2
        rw [show (σ : ℂ) - T j * I = xy σ (-T j) by simp [xy]; ring] at this
        exact this
    have hns : T j ≤ ‖s‖ := him ▸ Complex.abs_im_le_norm s
    have hsq : (T j + 6) ^ (1 / 2 : ℝ) ≤ 2 * T j ^ (1 / 2 : ℝ) := by
      calc (T j + 6) ^ (1 / 2 : ℝ) ≤ (4 * T j) ^ (1 / 2 : ℝ) := Real.rpow_le_rpow (by linarith) (by linarith) (by norm_num)
        _ = 2 * T j ^ (1 / 2 : ℝ) := by
            rw [Real.mul_rpow (by norm_num) hT0.le, show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
            norm_num
    have hxs : x ^ σ ≤ x ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx.le h2
    rw [mertensKernel_eq_of_Gammaℝ hs0 hs1 (Gammaℝ_ne_zero_of_im_ne_zero hsim), norm_div, norm_mul,
      Complex.norm_cpow_eq_rpow_re_of_pos hx0, hre]
    have hsn : 0 < ‖s‖ := by linarith
    calc x ^ σ / (‖s‖ * ‖riemannZeta s‖) = x ^ σ * (‖s‖⁻¹ * ‖(riemannZeta s)⁻¹‖) := by
          rw [norm_inv, div_eq_mul_inv, mul_inv]
      _ ≤ x ^ (2 : ℝ) * ((T j)⁻¹ * (C * (2 * T j ^ (1 / 2 : ℝ)))) := by
          have a : ‖s‖⁻¹ ≤ (T j)⁻¹ := inv_anti₀ hT0 hns
          have b : ‖(riemannZeta s)⁻¹‖ ≤ C * (2 * T j ^ (1 / 2 : ℝ)) := hz.trans (by gcongr)
          exact mul_le_mul hxs (mul_le_mul a b (norm_nonneg _) (by positivity)) (by positivity) (by positivity)
      _ = K * (T j ^ (1 / 2 : ℝ) / T j) := by rw [hK]; ring
      _ = K * T j ^ (-(1 / 2 : ℝ)) := by
          rw [← Real.rpow_sub_one hT0.ne']; norm_num
  have hedge : ∀ j, ∀ y : ℝ, (y = T j ∨ y = -T j) →
      ‖horizontalEdge (mertensKernel x) y (-1 / 2) 2‖ ≤ K * T j ^ (-(1 / 2 : ℝ)) := by
    intro j y hy
    have hTj := hT8 j
    unfold horizontalEdge
    rw [norm_div, norm_two_pi_I]
    have hint : ‖∫ t in (-1 / 2 : ℝ)..2, mertensKernel x (xy t y)‖ ≤ K * T j ^ (-(1 / 2 : ℝ)) * |2 - (-1 / 2)| :=
      intervalIntegral.norm_integral_le_of_norm_le_const fun t ht => by
        rw [Set.uIoc_of_le (by norm_num)] at ht
        exact hpt j y hy t ht.1.le ht.2
    rw [div_le_iff₀ (by positivity)]
    have hK1 : 0 ≤ K * T j ^ (-(1 / 2 : ℝ)) := by positivity
    have := Real.pi_gt_three
    norm_num at hint
    nlinarith
  have hbound : ∀ j, ‖horizontalEdge (mertensKernel x) (-T j) (-1 / 2) 2 -
      horizontalEdge (mertensKernel x) (T j) (-1 / 2) 2‖ ≤ 2 * (K * T j ^ (-(1 / 2 : ℝ))) := by
    intro j
    refine (norm_sub_le _ _).trans ?_
    have a := hedge j (-T j) (Or.inr rfl)
    have b := hedge j (T j) (Or.inl rfl)
    linarith
  have hlim : Tendsto (fun j => 2 * (K * T j ^ (-(1 / 2 : ℝ)))) atTop (𝓝 0) := by
    have := (((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp hTtop).const_mul K).const_mul 2
    simpa using this
  exact squeeze_zero_norm hbound hlim

/-- On `Re s = b > 1` OpenAI's right edge of Mertens' kernel is the truncated Perron integral. -/
theorem verticalEdge_mertensKernel_eq {x b : ℝ} (hb : 1 < b) (T : ℝ) :
    verticalEdge (mertensKernel x) b (-T) T = perronInvZeta x b T := by
  unfold perronInvZeta verticalEdge
  congr 1
  refine intervalIntegral.integral_congr fun t _ => ?_
  have hre : (xy b t).re = b := by simp
  exact mertensKernel_eq (fun h => by rw [h] at hre; simp at hre; linarith)
    (fun h => by rw [h] at hre; simp at hre; linarith) (by rw [hre]; linarith)

/-- **Mertens' explicit formula at the sharp cutoff.** If every zero is simple, along the good heights `T_j`, for every
`x > 1` not an integer, `∑_{|γ| < T_j} x^ρ/(ρ ζ′(ρ)) → M(x) + 2 − L(x)`, `L(x) = (1/2π) ∫ x^s/(s ζ(s))` on `Re s = −½`:
`explicit_formula_of_limits` with its three inputs proved. -/
theorem mertens_explicit_sharp (hsimple : AllZerosSimple) :
    ∃ T : ℕ → ℝ, (∀ j : ℕ, (j : ℝ) + 8 ≤ T j ∧ T j ≤ j + 9) ∧ ∀ x : ℝ, 1 < x → (∀ n : ℕ, x ≠ n) →
      Tendsto (fun j => ∑ ρ ∈ zerosBelow (T j), (x : ℂ) ^ ρ / (ρ * deriv riemannZeta ρ)) atTop
        (𝓝 (((RH.Thesis.MoebiusDoor.mertens x : ℤ) : ℂ) + 2 -
          (∫ t, mertensKernel x (xy (-1 / 2) t)) / (2 * Real.pi))) := by
  obtain ⟨C, hC, T, hTb, hord, hbd⟩ := inv_zeta_good_heights_strip
  refine ⟨T, hTb, fun x hx hxn => ?_⟩
  have hT8 : ∀ j, (8 : ℝ) ≤ T j := fun j => by linarith [(hTb j).1, (Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
  have hTtop : Tendsto T atTop atTop :=
    tendsto_atTop_mono (fun j => by linarith [(hTb j).1]) tendsto_natCast_atTop_atTop
  have hSprops : ∀ j, ∀ ρ ∈ zerosBelow (T j), riemannZeta ρ = 0 ∧ ρ.re = 1 / 2 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧
      -T j < ρ.im ∧ ρ.im < T j := by
    intro j ρ hρ
    obtain ⟨hz, h1, h2, h3, h4⟩ := mem_zerosBelow.mp hρ
    have hρ1 : ρ ≠ 1 := fun h => by rw [h] at h2; simp at h2
    exact ⟨hz, re_eq_half_of_zero hz (by linarith) hρ1, h1, h2, h3, lt_of_le_of_ne h4 (hord j ρ hz).1⟩
  have hPerron : Tendsto (fun k => verticalEdge (mertensKernel x) 2 (-T k) (T k)) atTop
      (𝓝 ((RH.Thesis.MoebiusDoor.mertens x : ℤ) : ℂ)) := by
    simp_rw [verticalEdge_mertensKernel_eq (x := x) (by norm_num : (1 : ℝ) < 2)]
    exact (tendsto_perronInvZeta hx hxn (by norm_num)).comp hTtop
  exact explicit_formula_of_limits (a := -1 / 2) (b := 2) (by linarith) (by norm_num) (by norm_num) (by norm_num)
    (fun k => by linarith [hT8 k])
    (fun k ρ hρ => by
      obtain ⟨_, hre, _, _, h3, h4⟩ := hSprops k ρ hρ
      simp only [innerRect, mem_reProdIm, mem_Ioo, hre]
      exact ⟨⟨by norm_num, by norm_num⟩, ⟨h3, h4⟩⟩)
    (fun k ρ hρ => by
      obtain ⟨hz, hre, h1, h2, _, _⟩ := hSprops k ρ hρ
      exact ⟨⟨hz, h1, h2⟩, hsimple ρ hz hre⟩)
    (fun k s hs hxi => by
      have hnt := (RH.Thesis.Xi.xi_zero_iff s).mp hxi
      obtain ⟨_, him⟩ := mem_reProdIm.mp hs
      rw [Set.uIcc_of_le (by linarith [hT8 k])] at him
      exact mem_zerosBelow.mpr ⟨hnt.1, hnt.2.1, hnt.2.2,
        lt_of_le_of_ne him.1 (fun h => (hord k s hnt.1).2 h.symm), him.2⟩)
    hPerron (tendsto_horizontal_sharp hx hC hT8 hTtop hbd) (tendsto_left_edge_sharp hx hTtop)

end

end RH.ZetaDirac
