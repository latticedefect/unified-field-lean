import Vendor.Whole.Dec26.PrimesInAP.DirichletZeros
import Vendor.Whole.Dec26.NFExplicit.RieszVonKoch

/-!
# The Riesz explicit formula for `ψ(x, χ)`, `χ ≠ 1` (2026-12-26)

Tom: "do primes in progressions from the tree's GRH".

For a nontrivial Dirichlet character `χ` mod `Q`, `ψ₁(y, χ) = Σ_{n ≤ y} χ(n) Λ(n)(y − n)` (`psi1Chi`):
**`riesz_error_chi`**: `|ψ₁(x + h, χ) − ψ₁(x, χ)| ≤ C (h √y log² y + √h y^{3/4} + 1)`, `y = x + h`, `x ≥ 2`, `0 < h ≤ x`.

The proof of `RieszVonKoch.riesz_error` with `L(s, χ)` for `(s − 1) ζ_K`: Perron for the Riesz mean
(`RH.PrimeErrors.riesz_perron`), `L(χΛ, s) = −L′/L(s, χ)` on `Re s > 1` (Mathlib's `LSeries_twist_vonMangoldt_eq`),
OpenAI's `Rectangle.residues` on `[¼, 2] × [−T, T]`, now with no pole at `s = 1` (`L(s, χ)` is entire): only the zeros,
all on `Re s = ½` (`zero_re_L`), each with residue `−m_ρ κ(ρ)((x + h)^{ρ+1} − x^{ρ+1})`. The edges are bounded once for
any kernel `Φ(s) κ(s)((x + h)^{s+1} − x^{s+1})` (`fKernel`), from the bounds on `Φ = −L′/L` in `DirichletZeros`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.PrimesInAP

open Complex MeasureTheory Filter Topology Set RH.NFExplicit
open SelbergZeros.Perron (line line_re line_im line_cont κ κ_diff factor avg factor_int factor_norm height_int
  avg_sub avg_const)
open SelbergZeros.Zeta (height height_pos)
open OAI.NumberTheory.ExtendedRiemannHypothesis.Rectangle (boundaryIntegral closedRect innerRect residues
  verticalEdge horizontalEdge xy)
open scoped ArithmeticFunction.vonMangoldt

variable {Q : ℕ} [NeZero Q]

/-! ### `χΛ` and `−L′/L` -/

open scoped LSeries.notation in
/-- `χ(n) Λ(n)`. -/
def chiLam (χ : DirichletCharacter ℂ Q) : ℕ → ℂ := ↗χ * ↗Λ

theorem chiLam_apply (χ : DirichletCharacter ℂ Q) (n : ℕ) : chiLam χ n = χ n * (Λ n : ℂ) := rfl

theorem chiLam_summable (χ : DirichletCharacter ℂ Q) {s : ℂ} (hs : 1 < s.re) : LSeriesSummable (chiLam χ) s :=
  DirichletCharacter.LSeriesSummable_twist_vonMangoldt χ hs

/-- `L(χΛ, s) = −L′/L(s, χ)` on `Re s > 1`. -/
theorem LSeries_chiLam_eq (χ : DirichletCharacter ℂ Q) {s : ℂ} (hs : 1 < s.re) :
    LSeries (chiLam χ) s = -logDeriv (DirichletCharacter.LFunction χ) s := by
  rw [logDeriv_apply, DirichletCharacter.deriv_LFunction_eq_deriv_LSeries χ hs,
    DirichletCharacter.LFunction_eq_LSeries χ hs, chiLam, DirichletCharacter.LSeries_twist_vonMangoldt_eq χ hs]
  ring

/-- The Riesz mean `ψ₁(y, χ) = Σ_{n ≤ y} χ(n) Λ(n)(y − n)`. -/
def psi1Chi (χ : DirichletCharacter ℂ Q) (y : ℝ) : ℂ := ∑ n ∈ Finset.Icc 1 ⌊y⌋₊, chiLam χ n * ((y : ℂ) - n)

theorem psi1Chi_perron (χ : DirichletCharacter ℂ Q) {y : ℝ} (hy : 0 < y) :
    psi1Chi χ y = (y : ℂ) * avg (fun t => LSeries (chiLam χ) (line 2 t) * factor y (line 2 t)) :=
  (RH.PrimeErrors.riesz_perron _ (chiLam_summable χ (by norm_num)) hy).symm

/-! ### Integrability on `Re s = 2`, for any series absolutely convergent at `3/2` -/

theorem norm_LSeries_le_of (a : ℕ → ℂ) (ha : LSeriesSummable a 2) (t : ℝ) :
    ‖LSeries a (line 2 t)‖ ≤ ∑' n, ‖LSeries.term a 2 n‖ := by
  have heq : (fun n => ‖LSeries.term a (line 2 t) n‖) = fun n => ‖LSeries.term a 2 n‖ := by
    funext n; simp only [LSeries.norm_term_eq, line_re]; simp
  unfold LSeries
  calc ‖∑' n, LSeries.term a (line 2 t) n‖ ≤ ∑' n, ‖LSeries.term a (line 2 t) n‖ :=
        norm_tsum_le_tsum_norm (by rw [heq]; exact ha.norm)
    _ = ∑' n, ‖LSeries.term a 2 n‖ := by rw [heq]

theorem integrable_LSeries_factor_of (a : ℕ → ℂ) (ha : LSeriesSummable a ((3 / 2 : ℝ) : ℂ)) {y : ℝ} (hy : 0 < y) :
    Integrable fun t => LSeries a (line 2 t) * factor y (line 2 t) := by
  have ha2 : LSeriesSummable a 2 := LSeriesSummable.of_re_le_re (by simp; norm_num) ha
  have hab : ∀ t : ℝ, LSeries.abscissaOfAbsConv a < ((line 2 t).re : EReal) := by
    intro t
    refine lt_of_le_of_lt ha.abscissaOfAbsConv_le ?_
    simp only [Complex.ofReal_re, line_re]
    exact_mod_cast (by norm_num : (3 / 2 : ℝ) < 2)
  have hc : Continuous fun t => LSeries a (line 2 t) * factor y (line 2 t) :=
    continuous_iff_continuousAt.mpr fun t =>
      ((((LSeries_analyticOnNhd a) (line 2 t) (hab t)).continuousAt.mul
        (SelbergZeros.Perron.factor_diff hy (by rw [line_re]; norm_num)).continuousAt).comp
          (line_cont 2).continuousAt : _)
  refine ((factor_int hy (by norm_num : (11 : ℝ) / 20 ≤ 2)).norm.const_mul
    (∑' n, ‖LSeries.term a 2 n‖)).mono' hc.aestronglyMeasurable (Eventually.of_forall fun t => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (norm_LSeries_le_of a ha2 t) (norm_nonneg _)

/-! ### Kernels `Φ(s) κ(s)((x + h)^{s+1} − x^{s+1})` and their edges -/

/-- The kernel with factor `Φ`. -/
def fKernel (Φ : ℂ → ℂ) (x h : ℝ) (s : ℂ) : ℂ := Φ s * (κ s * rieszDiff x h s)

/-- The left edge for any `Φ` with `‖Φ(¼ + it)‖ ≤ C (1 + |t|)^{1/4}`: `O(√h (x + h)^{3/4})`, uniformly in `T`. -/
theorem norm_left_edge_f (Φ : ℂ → ℂ) {C : ℝ} (hC : 0 ≤ C)
    (hΦ : ∀ t : ℝ, ‖Φ ((1 / 4 : ℝ) + t * I)‖ ≤ C * height t ^ (1 / 4 : ℝ)) :
    ∃ C' : ℝ, 0 ≤ C' ∧ ∀ x h : ℝ, 0 < x → 0 ≤ h → ∀ T : ℝ, 0 ≤ T →
      ‖verticalEdge (fKernel Φ x h) (1 / 4) (-T) T‖ ≤ C' * Real.sqrt h * (x + h) ^ (3 / 4 : ℝ) := by
  have hint : Integrable fun t : ℝ => height t ^ (-(5 / 4 : ℝ)) := height_int (by norm_num)
  set I₀ := ∫ t : ℝ, height t ^ (-(5 / 4 : ℝ)) with hI₀
  have hI₀0 : 0 ≤ I₀ := integral_nonneg fun t => (Real.rpow_pos_of_pos (height_pos t) _).le
  refine ⟨10 * C * I₀ / (2 * Real.pi), by positivity, fun x h hx hh T hT => ?_⟩
  set M : ℝ := 10 * C * Real.sqrt h * (x + h) ^ (3 / 4 : ℝ) with hM
  have hM0 : 0 ≤ M := by positivity
  have hb : ∀ t : ℝ, ‖fKernel Φ x h (xy (1 / 4) t)‖ ≤ M * height t ^ (-(5 / 4 : ℝ)) := by
    intro t
    have hu0 : 0 < height t := height_pos t
    have hK := norm_kappa_rieszDiff_left hx hh t
    have hpow : height t ^ (1 / 4 : ℝ) * height t ^ (-(3 / 2 : ℝ)) = height t ^ (-(5 / 4 : ℝ)) := by
      rw [← Real.rpow_add hu0]; norm_num
    show ‖Φ ((1 / 4 : ℝ) + t * I) * (κ ((1 / 4 : ℝ) + t * I) * rieszDiff x h ((1 / 4 : ℝ) + t * I))‖ ≤ _
    rw [norm_mul]
    calc ‖Φ ((1 / 4 : ℝ) + t * I)‖ * ‖κ ((1 / 4 : ℝ) + t * I) * rieszDiff x h ((1 / 4 : ℝ) + t * I)‖
        ≤ (C * height t ^ (1 / 4 : ℝ)) * (10 * Real.sqrt h * (x + h) ^ (3 / 4 : ℝ) * height t ^ (-(3 / 2 : ℝ))) :=
          mul_le_mul (hΦ t) hK (norm_nonneg _) (by positivity)
      _ = M * (height t ^ (1 / 4 : ℝ) * height t ^ (-(3 / 2 : ℝ))) := by rw [hM]; ring
      _ = M * height t ^ (-(5 / 4 : ℝ)) := by rw [hpow]
  have hle : ‖∫ t in -T..T, fKernel Φ x h (xy (1 / 4) t)‖ ≤ M * I₀ := by
    calc ‖∫ t in -T..T, fKernel Φ x h (xy (1 / 4) t)‖ ≤ ∫ t in -T..T, M * height t ^ (-(5 / 4 : ℝ)) :=
          intervalIntegral.norm_integral_le_of_norm_le (by linarith)
            (Eventually.of_forall fun t _ => hb t) ((hint.const_mul M).intervalIntegrable)
      _ ≤ ∫ t, M * height t ^ (-(5 / 4 : ℝ)) := by
          rw [intervalIntegral.integral_of_le (by linarith)]
          exact setIntegral_le_integral (hint.const_mul M)
            (Eventually.of_forall fun t => mul_nonneg hM0 (Real.rpow_pos_of_pos (height_pos t) _).le)
      _ = M * I₀ := by rw [integral_const_mul]
  rw [verticalEdge, norm_div, norm_two_pi_complex, div_le_iff₀ Real.two_pi_pos]
  calc ‖∫ t in -T..T, fKernel Φ x h (xy (1 / 4) t)‖ ≤ M * I₀ := hle
    _ = 10 * C * I₀ / (2 * Real.pi) * Real.sqrt h * (x + h) ^ (3 / 4 : ℝ) * (2 * Real.pi) := by
        rw [hM]; field_simp

/-- On a horizontal edge: `‖fKernel‖ ≤ ‖Φ‖ · 2 (x + h)³/T²`. -/
theorem norm_fKernel_horizontal (Φ : ℂ → ℂ) {x h T : ℝ} (hx : 0 < x) (hh : 0 ≤ h) (hxh1 : 1 ≤ x + h) (hT : 1 ≤ T)
    {s : ℂ} (hs1 : 1 / 4 ≤ s.re) (hs2 : s.re ≤ 2) (hsT : T ≤ |s.im|) :
    ‖fKernel Φ x h s‖ ≤ ‖Φ s‖ * (2 * (x + h) ^ (3 : ℝ) / T ^ 2) := by
  have hs0 : T ≤ ‖s‖ := hsT.trans (Complex.abs_im_le_norm s)
  have hs1' : T ≤ ‖s + 1‖ := hsT.trans (by simpa using Complex.abs_im_le_norm (s + 1))
  have hκ : ‖κ s‖ ≤ 1 / T ^ 2 := by
    rw [κ, norm_inv, norm_mul, ← one_div]
    exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
  have hD : ‖rieszDiff x h s‖ ≤ 2 * (x + h) ^ (3 : ℝ) :=
    (norm_rieszDiff_le' hx hh (by linarith)).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hxh1 (by linarith)) (by norm_num))
  rw [fKernel, norm_mul, norm_mul]
  calc ‖Φ s‖ * (‖κ s‖ * ‖rieszDiff x h s‖) ≤ ‖Φ s‖ * (1 / T ^ 2 * (2 * (x + h) ^ (3 : ℝ))) := by gcongr
    _ = ‖Φ s‖ * (2 * (x + h) ^ (3 : ℝ) / T ^ 2) := by ring

/-- **The horizontal edges** where `‖Φ‖ ≤ B`: `≤ B · 2 (x + h)³/T²`. -/
theorem norm_horizontal_f (Φ : ℂ → ℂ) {x h T B : ℝ} (hx : 0 < x) (hh : 0 ≤ h) (hxh1 : 1 ≤ x + h) (hT : 1 ≤ T)
    (hb : ∀ σ : ℝ, 1 / 4 ≤ σ → σ ≤ 2 → ‖Φ (σ + T * I)‖ ≤ B ∧ ‖Φ (σ - T * I)‖ ≤ B) :
    ‖horizontalEdge (fKernel Φ x h) (-T) (1 / 4) 2 - horizontalEdge (fKernel Φ x h) T (1 / 4) 2‖ ≤
      B * (2 * (x + h) ^ (3 : ℝ) / T ^ 2) := by
  set W : ℝ := B * (2 * (x + h) ^ (3 : ℝ) / T ^ 2) with hW
  have hone : ∀ y : ℝ, |y| = T → (∀ σ : ℝ, 1 / 4 ≤ σ → σ ≤ 2 → ‖Φ (xy σ y)‖ ≤ B) →
      ‖horizontalEdge (fKernel Φ x h) y (1 / 4) 2‖ ≤ W / 2 := by
    intro y hy hby
    have hbound : ∀ σ ∈ Set.uIoc (1 / 4 : ℝ) 2, ‖fKernel Φ x h (xy σ y)‖ ≤ W := by
      intro σ hσ
      rw [Set.uIoc_of_le (by norm_num)] at hσ
      have h1 := norm_fKernel_horizontal Φ hx hh hxh1 hT (s := xy σ y) (by simp; linarith [hσ.1])
        (by simp; linarith [hσ.2]) (by simp [hy])
      calc ‖fKernel Φ x h (xy σ y)‖ ≤ ‖Φ (xy σ y)‖ * (2 * (x + h) ^ (3 : ℝ) / T ^ 2) := h1
        _ ≤ W := by
            rw [hW]
            gcongr
            exact hby σ (by linarith [hσ.1]) hσ.2
    have hint := intervalIntegral.norm_integral_le_of_norm_le_const hbound
    have hW0 : 0 ≤ W := le_trans (norm_nonneg _) (hbound 2 (by rw [Set.uIoc_of_le (by norm_num)]; norm_num))
    rw [horizontalEdge, norm_div, norm_two_pi_I, div_le_iff₀ Real.two_pi_pos]
    refine hint.trans ?_
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 2 - 1 / 4)]
    nlinarith [Real.pi_gt_three]
  have hm := hone (-T) (by rw [abs_neg, abs_of_pos (by linarith)]) fun σ h1 h2 => by
    have e : xy σ (-T) = (σ : ℂ) - T * I := by simp [xy]; ring
    rw [e]; exact (hb σ h1 h2).2
  have hp := hone T (abs_of_pos (by linarith)) fun σ h1 h2 => (hb σ h1 h2).1
  calc _ ≤ ‖horizontalEdge (fKernel Φ x h) (-T) (1 / 4) 2‖ + ‖horizontalEdge (fKernel Φ x h) T (1 / 4) 2‖ :=
        norm_sub_le _ _
    _ ≤ W / 2 + W / 2 := add_le_add hm hp
    _ = W := by ring

/-- **The tail of the right edge** for any `Φ` bounded by `A₀` on `Re s = 2`: `≤ 2 A₀ (x + h)³/T`. -/
theorem norm_tail_f (Φ : ℂ → ℂ) {A₀ : ℝ} (hA₀ : 0 ≤ A₀) (hΦ : ∀ t : ℝ, ‖Φ (line 2 t)‖ ≤ A₀) {x h : ℝ}
    (hx : 0 < x) (hh : 0 ≤ h) (hfi : Integrable fun t => fKernel Φ x h (line 2 t)) {T : ℝ} (hT : 1 ≤ T) :
    ‖avg (fun t => fKernel Φ x h (line 2 t)) - verticalEdge (fKernel Φ x h) 2 (-T) T‖ ≤
      2 * A₀ * (x + h) ^ (3 : ℝ) / T := by
  have hT0 : 0 < T := by linarith
  set f : ℝ → ℂ := fun t => fKernel Φ x h (line 2 t) with hf
  set M : ℝ := 2 * A₀ * (x + h) ^ (3 : ℝ) with hM
  have hM0 : 0 ≤ M := by positivity
  have hker : ∀ t : ℝ, 1 ≤ |t| → ‖f t‖ ≤ M / t ^ 2 := by
    intro t ht
    set s := line 2 t with hs
    have hsre : s.re = 2 := line_re 2 t
    have hsim : s.im = t := line_im 2 t
    have ht2 : 0 < t ^ 2 := by
      have : t ≠ 0 := fun h => by rw [h, abs_zero] at ht; linarith
      positivity
    have hn1 : |t| ≤ ‖s‖ := by rw [← hsim]; exact Complex.abs_im_le_norm s
    have hn2 : |t| ≤ ‖s + 1‖ := by
      have := Complex.abs_im_le_norm (s + 1); rw [add_im, one_im, add_zero, hsim] at this; exact this
    have hκ : ‖κ s‖ ≤ 1 / t ^ 2 := by
      rw [κ, norm_inv, norm_mul, ← one_div]
      refine one_div_le_one_div_of_le ht2 ?_
      rw [← sq_abs]
      nlinarith [abs_nonneg t]
    have hD : ‖rieszDiff x h s‖ ≤ 2 * (x + h) ^ (3 : ℝ) := by
      have := norm_rieszDiff_le' hx hh (s := s) (by rw [hsre]; norm_num)
      rw [hsre, show (2 : ℝ) + 1 = 3 by norm_num] at this
      exact this
    show ‖Φ s * (κ s * rieszDiff x h s)‖ ≤ _
    rw [norm_mul, norm_mul]
    calc ‖Φ s‖ * (‖κ s‖ * ‖rieszDiff x h s‖) ≤ A₀ * (1 / t ^ 2 * (2 * (x + h) ^ (3 : ℝ))) := by
          gcongr; exact hΦ t
      _ = M / t ^ 2 := by rw [hM]; ring
  have hIoi : ∀ φ : ℝ → ℂ, (∀ t : ℝ, T < t → ‖φ t‖ ≤ M * t ^ (-2 : ℝ)) → ‖∫ t in Ioi T, φ t‖ ≤ M / T := by
    intro φ hφ
    have hint : IntegrableOn (fun t : ℝ => M * t ^ (-2 : ℝ)) (Ioi T) :=
      (integrableOn_Ioi_rpow_of_lt (by norm_num) hT0).const_mul M
    calc ‖∫ t in Ioi T, φ t‖ ≤ ∫ t in Ioi T, M * t ^ (-2 : ℝ) :=
          norm_integral_le_of_norm_le hint
            ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t ht => hφ t ht))
      _ = M / T := by
          rw [integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num) hT0]
          norm_num
          rw [Real.rpow_neg_one, div_eq_mul_inv]
  have hbd : ∀ t : ℝ, T < t → ‖f t‖ ≤ M * t ^ (-2 : ℝ) := by
    intro t ht
    have ht1 : 1 ≤ |t| := by rw [abs_of_pos (by linarith)]; linarith
    rw [Real.rpow_neg (by linarith), Real.rpow_two, ← div_eq_mul_inv]
    exact hker t ht1
  have hbd' : ∀ t : ℝ, T < t → ‖f (-t)‖ ≤ M * t ^ (-2 : ℝ) := by
    intro t ht
    have ht1 : 1 ≤ |-t| := by rw [abs_neg, abs_of_pos (by linarith)]; linarith
    rw [Real.rpow_neg (by linarith), Real.rpow_two, ← div_eq_mul_inv, ← neg_sq]
    exact hker (-t) ht1
  have hsplit : (∫ t, f t) - ∫ t in -T..T, f t = (∫ t in Ioi T, f (-t)) + ∫ t in Ioi T, f t := by
    rw [← intervalIntegral.integral_Iic_add_Ioi (b := T) hfi.integrableOn hfi.integrableOn,
      ← intervalIntegral.integral_Iic_sub_Iic (a := -T) (b := T) hfi.integrableOn hfi.integrableOn,
      integral_comp_neg_Ioi T f]
    ring
  have hve : verticalEdge (fKernel Φ x h) 2 (-T) T = (∫ t in -T..T, f t) / (2 * Real.pi) := rfl
  rw [avg_eq_div', hve, ← sub_div, hsplit, norm_div, norm_two_pi_complex, div_le_iff₀ Real.two_pi_pos]
  calc ‖(∫ t in Ioi T, f (-t)) + ∫ t in Ioi T, f t‖ ≤ M / T + M / T :=
        (norm_add_le _ _).trans (add_le_add (hIoi _ hbd') (hIoi _ hbd))
    _ ≤ 2 * A₀ * (x + h) ^ (3 : ℝ) / T * (2 * Real.pi) := by
        rw [hM]
        have : 0 ≤ 2 * A₀ * (x + h) ^ (3 : ℝ) / T := by positivity
        nlinarith [Real.pi_gt_three]

/-! ### The kernel of `χ` -/

/-- The kernel of `ψ₁(x + h, χ) − ψ₁(x, χ)`: `−L′/L(s, χ) κ(s)((x + h)^{s+1} − x^{s+1})`. -/
def chiKernel (χ : DirichletCharacter ℂ Q) (x h : ℝ) : ℂ → ℂ :=
  fKernel (fun s => -logDeriv (DirichletCharacter.LFunction χ) s) x h

theorem chiKernel_eq (χ : DirichletCharacter ℂ Q) {x h : ℝ} (hx : 0 < x) (hxh : 0 < x + h) {s : ℂ}
    (hs : 1 < s.re) :
    chiKernel χ x h s = ((x + h : ℝ) : ℂ) * (LSeries (chiLam χ) s * factor (x + h) s) -
      (x : ℂ) * (LSeries (chiLam χ) s * factor x s) := by
  rw [chiKernel, fKernel, ← LSeries_chiLam_eq χ hs, rieszDiff, factor, factor,
    Complex.cpow_add _ _ (ofReal_ne_zero.mpr hxh.ne'), Complex.cpow_add _ _ (ofReal_ne_zero.mpr hx.ne'), cpow_one,
    cpow_one]
  ring

theorem summable_chiLam_three_halves (χ : DirichletCharacter ℂ Q) : LSeriesSummable (chiLam χ) ((3 / 2 : ℝ) : ℂ) :=
  chiLam_summable χ (by simp; norm_num)

/-- **The Riesz difference of `χ` is the kernel's mean on `Re s = 2`.** -/
theorem psi1Chi_sub_eq (χ : DirichletCharacter ℂ Q) {x h : ℝ} (hx : 0 < x) (hh : 0 ≤ h) :
    psi1Chi χ (x + h) - psi1Chi χ x = avg (fun t => chiKernel χ x h (line 2 t)) := by
  have hxh : 0 < x + h := by linarith
  have e : (fun t => chiKernel χ x h (line 2 t)) = fun t =>
      ((x + h : ℝ) : ℂ) * (LSeries (chiLam χ) (line 2 t) * factor (x + h) (line 2 t)) -
        (x : ℂ) * (LSeries (chiLam χ) (line 2 t) * factor x (line 2 t)) := by
    funext t; exact chiKernel_eq χ hx hxh (by rw [line_re]; norm_num)
  rw [e, avg_sub ((integrable_LSeries_factor_of _ (summable_chiLam_three_halves χ) hxh).const_mul _)
    ((integrable_LSeries_factor_of _ (summable_chiLam_three_halves χ) hx).const_mul _),
    avg_const, avg_const, ← psi1Chi_perron χ hxh, ← psi1Chi_perron χ hx]

theorem integrable_chiKernel_two (χ : DirichletCharacter ℂ Q) {x h : ℝ} (hx : 0 < x) (hh : 0 ≤ h) :
    Integrable fun t => chiKernel χ x h (line 2 t) := by
  have hxh : 0 < x + h := by linarith
  refine (((integrable_LSeries_factor_of _ (summable_chiLam_three_halves χ) hxh).const_mul
    (((x + h : ℝ) : ℂ))).sub ((integrable_LSeries_factor_of _ (summable_chiLam_three_halves χ) hx).const_mul
      (x : ℂ))).congr (Eventually.of_forall fun t => ?_)
  simp only [Pi.sub_apply]
  exact (chiKernel_eq χ hx hxh (by rw [line_re]; norm_num)).symm

/-- **The residue at a zero `ρ` of order `m`**: `−m κ(ρ)((x + h)^{ρ+1} − x^{ρ+1})`. -/
theorem chiKernel_residue (χ : DirichletCharacter ℂ Q) (hχ : χ ≠ 1) {x h : ℝ} (hx : 0 < x) (hxh : 0 < x + h)
    {ρ : ℂ} (hρ0 : 0 < ρ.re) :
    Tendsto (fun z => chiKernel χ x h z * (z - ρ)) (𝓝[≠] ρ)
      (𝓝 (-(analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℂ) * (κ ρ * rieszDiff x h ρ))) := by
  set g := DirichletCharacter.LFunction χ with hgdef
  have hg := entireOne_L χ hχ
  have hord : meromorphicOrderAt g ρ = ((analyticOrderNatAt g ρ : ℤ) : WithTop ℤ) := by
    rw [(hg.1.analyticAt ρ).meromorphicOrderAt_eq, ← Nat.cast_analyticOrderNatAt (order_ne_top_of hg ρ)]
    rfl
  have hL := RH.DensityFunctional.tendsto_sub_mul_logDeriv_of_order (hg.1.analyticAt ρ).meromorphicAt hord
  have hk : ContinuousAt (fun z => κ z * rieszDiff x h z) ρ :=
    (κ_diff hρ0).continuousAt.mul (differentiable_rieszDiff hx hxh).continuous.continuousAt
  have hlim := hL.neg.mul (hk.tendsto.mono_left nhdsWithin_le_nhds)
  have hv : -((analyticOrderNatAt g ρ : ℤ) : ℂ) * (κ ρ * rieszDiff x h ρ) =
      -(analyticOrderNatAt g ρ : ℂ) * (κ ρ * rieszDiff x h ρ) := by push_cast; ring
  rw [hv] at hlim
  refine hlim.congr' (Eventually.of_forall fun z => ?_)
  simp only [chiKernel, fKernel]
  ring

/-- **The explicit formula of `χ` on `[¼, 2] × [−T, T]`**, `T` a height with `L(σ ± iT, χ) ≠ 0` on `¼ ≤ σ ≤ 2`: the
poles inside are the zeros of the box, on `Re s = ½`. -/
theorem chi_rect (χ : DirichletCharacter ℂ Q) (hχ : χ ≠ 1) {x h T : ℝ} (hx : 0 < x) (hxh : 0 < x + h) (hT : 0 < T)
    (hgood : ∀ σ : ℝ, 1 / 4 ≤ σ → σ ≤ 2 →
      DirichletCharacter.LFunction χ (σ + T * I) ≠ 0 ∧ DirichletCharacter.LFunction χ (σ - T * I) ≠ 0) :
    boundaryIntegral (chiKernel χ x h) (1 / 4) 2 (-T) T =
      -∑ ρ ∈ (zerosBox_finite_of _ (entireOne_L χ hχ) T).toFinset,
        (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℂ) * (κ ρ * rieszDiff x h ρ) := by
  set g := DirichletCharacter.LFunction χ with hgdef
  set Zs := (zerosBox_finite_of _ (entireOne_L χ hχ) T).toFinset with hZs
  have hZprops : ∀ ρ ∈ Zs, g ρ = 0 ∧ ρ.re = 1 / 2 ∧ -T < ρ.im ∧ ρ.im < T := by
    intro ρ hρ
    rw [hZs, Set.Finite.mem_toFinset] at hρ
    obtain ⟨hz, h0, -, him⟩ := hρ
    have hre := zero_re_L χ hχ h0 hz
    refine ⟨hz, hre, lt_of_le_of_ne (neg_le_of_abs_le him) fun he => ?_,
      lt_of_le_of_ne (le_of_abs_le him) fun he => ?_⟩
    · have e : ρ = ((1 / 2 : ℝ) : ℂ) - T * I := by
        apply Complex.ext <;> simp [hre, ← he]
      rw [e] at hz
      exact (hgood (1 / 2) (by norm_num) (by norm_num)).2 hz
    · have e : ρ = ((1 / 2 : ℝ) : ℂ) + T * I := by
        apply Complex.ext <;> simp [hre, he]
      rw [e] at hz
      exact (hgood (1 / 2) (by norm_num) (by norm_num)).1 hz
  set r : ℂ → ℂ := fun p => -(analyticOrderNatAt g p : ℂ) * (κ p * rieszDiff x h p) with hr
  have hres := residues (f := chiKernel χ x h) (s := Zs) (r := r) (a := 1 / 4) (b := 2) (c := -T) (d := T)
    (fun p hp => by
      obtain ⟨_, hre, h3, h4⟩ := hZprops p hp
      simp only [innerRect, mem_reProdIm, mem_Ioo, hre]
      exact ⟨⟨by norm_num, by norm_num⟩, ⟨h3, h4⟩⟩)
    (by
      intro z hz
      have hzrect := hz.1
      have hzZ : z ∉ Zs := hz.2
      obtain ⟨hre, him⟩ := mem_reProdIm.mp hzrect
      rw [Set.uIcc_of_le (by norm_num)] at hre
      rw [Set.uIcc_of_le (by linarith)] at him
      have hre0 : 0 < z.re := by linarith [hre.1]
      have hgz : g z ≠ 0 := by
        intro h0
        have hhalf := zero_re_L χ hχ hre0 h0
        refine hzZ ?_
        rw [hZs, Set.Finite.mem_toFinset]
        exact ⟨h0, by rw [hhalf]; norm_num, by rw [hhalf]; norm_num, abs_le.mpr ⟨him.1, him.2⟩⟩
      have hd2 : DifferentiableAt ℂ (logDeriv g) z := by
        unfold logDeriv
        exact (((entireOne_L χ hχ).1.analyticAt z).deriv.differentiableAt).div ((entireOne_L χ hχ).1 z) hgz
      have hd3 : DifferentiableAt ℂ κ z := κ_diff hre0
      have hd4 := differentiable_rieszDiff hx hxh z
      exact ((hd2.neg).mul (hd3.mul hd4)).differentiableWithinAt)
    (by
      intro p hp
      obtain ⟨_, hre, _, _⟩ := hZprops p hp
      exact chiKernel_residue χ hχ hx hxh (by rw [hre]; norm_num))
  rw [hres, hr, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  ring

/-! ### The Riesz difference of `χ` -/

/-- **The Riesz explicit formula of `χ ≠ 1`, bounded**: for `x ≥ 2`, `0 < h ≤ x`,
`|ψ₁(x + h, χ) − ψ₁(x, χ)| ≤ C (h √(x + h) log²(x + h) + √h (x + h)^{3/4} + 1)`. -/
theorem riesz_error_chi (χ : DirichletCharacter ℂ Q) (hχ : χ ≠ 1) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ x h : ℝ, 2 ≤ x → 0 < h → h ≤ x →
      ‖psi1Chi χ (x + h) - psi1Chi χ x‖ ≤
        C * (h * Real.sqrt (x + h) * Real.log (x + h) ^ 2 + Real.sqrt h * (x + h) ^ (3 / 4 : ℝ) + 1) := by
  set g := DirichletCharacter.LFunction χ with hgdef
  set Φ : ℂ → ℂ := fun s => -logDeriv g s with hΦ
  obtain ⟨Cg, hCg, hgood⟩ := good_height_L χ hχ
  obtain ⟨Cr, hr⟩ := recip_bound_of_density_of g (entireOne_L χ hχ) (zero_density_L χ hχ)
  obtain ⟨Cℓ, hCℓ, hℓ⟩ := logDeriv_left_line_L χ hχ
  obtain ⟨Cl, hCl, hl⟩ := norm_left_edge_f Φ (C := 8 * Cℓ) (by positivity) (fun t => by
    rw [hΦ, norm_neg]
    calc ‖logDeriv g ((1 / 4 : ℝ) + t * I)‖ ≤ Cℓ * Real.log (|t| + 2) := (hℓ t).2
      _ ≤ Cℓ * (8 * height t ^ (1 / 4 : ℝ)) := mul_le_mul_of_nonneg_left (log_le_height t) hCℓ
      _ = 8 * Cℓ * height t ^ (1 / 4 : ℝ) := by ring)
  set A₀ := ∑' n, ‖LSeries.term (chiLam χ) 2 n‖ with hA₀
  have hA₀0 : 0 ≤ A₀ := tsum_nonneg fun n => norm_nonneg _
  have hΦ2 : ∀ t : ℝ, ‖Φ (line 2 t)‖ ≤ A₀ := by
    intro t
    show ‖-logDeriv g (line 2 t)‖ ≤ A₀
    rw [hgdef, ← LSeries_chiLam_eq χ (s := line 2 t) (by rw [line_re]; norm_num)]
    exact norm_LSeries_le_of _ (chiLam_summable χ (by norm_num)) t
  obtain ⟨Cr', hCr'⟩ : ∃ c, c = max Cr 0 := ⟨_, rfl⟩
  have hCr0 : 0 ≤ Cr' := by rw [hCr']; exact le_max_right _ _
  have hCrle : Cr ≤ Cr' := by rw [hCr']; exact le_max_left _ _
  refine ⟨16 * Cr' + Cl + 32 * Cg + 2 * A₀, by positivity, fun x h hx hh0 hhx => ?_⟩
  have hx0 : 0 < x := by linarith
  have hh : 0 ≤ h := hh0.le
  have hy2 : 2 ≤ x + h := by linarith
  have hy1 : 1 ≤ x + h := by linarith
  have hy0 : 0 < x + h := by linarith
  have hY2 : 2 ≤ (x + h) ^ 3 := by nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hy2 3]
  obtain ⟨T, hT1, hT2, hTb⟩ := hgood ((x + h) ^ 3) hY2
  have hT0 : 0 < T := by linarith
  have hT1' : 1 ≤ T := by linarith
  have hTn : ∀ σ : ℝ, 1 / 4 ≤ σ → σ ≤ 2 → g (σ + T * I) ≠ 0 ∧ g (σ - T * I) ≠ 0 := fun σ h1 h2 =>
    ⟨(hTb σ h1 h2).1.1, (hTb σ h1 h2).2.1⟩
  have hrect := chi_rect χ hχ (h := h) hx0 hy0 hT0 hTn
  rw [boundaryIntegral] at hrect
  have hpsi := psi1Chi_sub_eq χ hx0 hh
  set S := ∑ ρ ∈ (zerosBox_finite_of _ (entireOne_L χ hχ) T).toFinset,
    (analyticOrderNatAt g ρ : ℂ) * (κ ρ * rieszDiff x h ρ) with hS
  set V₂ := verticalEdge (chiKernel χ x h) 2 (-T) T with hV₂
  set V₁ := verticalEdge (chiKernel χ x h) (1 / 4) (-T) T with hV₁
  set H := horizontalEdge (chiKernel χ x h) (-T) (1 / 4) 2 - horizontalEdge (chiKernel χ x h) T (1 / 4) 2 with hH
  set Av := avg (fun t => chiKernel χ x h (line 2 t)) with hAv
  have hid : psi1Chi χ (x + h) - psi1Chi χ x = -S + V₁ - H + (Av - V₂) := by
    rw [hpsi]
    linear_combination hrect
  -- the zero sum
  have hSb : ‖S‖ ≤ 16 * Cr' * (h * Real.sqrt (x + h) * Real.log (x + h) ^ 2) := by
    have h1 : ‖S‖ ≤ h * (x + h) ^ (1 / 2 : ℝ) * zsumR g T (fun ρ => 1 / ‖ρ‖) := by
      rw [hS, zsumR_eq_of g (entireOne_L χ hχ), Finset.mul_sum]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun ρ hρ => ?_)
      have hmem := (Set.Finite.mem_toFinset _).mp hρ
      have hre := zero_re_L χ hχ hmem.2.1 hmem.1
      rw [norm_mul, Complex.norm_natCast]
      calc (analyticOrderNatAt g ρ : ℝ) * ‖κ ρ * rieszDiff x h ρ‖
          ≤ (analyticOrderNatAt g ρ : ℝ) * (h * (x + h) ^ (1 / 2 : ℝ) * (1 / ‖ρ‖)) :=
            mul_le_mul_of_nonneg_left (norm_kappa_rieszDiff_half hx0 hh hre) (Nat.cast_nonneg _)
        _ = h * (x + h) ^ (1 / 2 : ℝ) * ((analyticOrderNatAt g ρ : ℝ) * (1 / ‖ρ‖)) := by ring
    have h2 := hr T (by linarith)
    have hlogT := log_le_four_log hy2 hT0 (by linarith)
    have hlogT0 : 0 ≤ Real.log T := Real.log_nonneg hT1'
    have h4 : Real.log T ^ 2 ≤ 16 * Real.log (x + h) ^ 2 := by
      calc Real.log T ^ 2 ≤ (4 * Real.log (x + h)) ^ 2 := pow_le_pow_left₀ hlogT0 hlogT 2
        _ = 16 * Real.log (x + h) ^ 2 := by ring
    have h3 : zsumR g T (fun ρ => 1 / ‖ρ‖) ≤ Cr' * (16 * Real.log (x + h) ^ 2) := by
      refine h2.trans ?_
      calc Cr * Real.log T ^ 2 ≤ Cr' * Real.log T ^ 2 := mul_le_mul_of_nonneg_right hCrle (sq_nonneg _)
        _ ≤ Cr' * (16 * Real.log (x + h) ^ 2) := mul_le_mul_of_nonneg_left h4 hCr0
    rw [← Real.sqrt_eq_rpow] at h1
    calc ‖S‖ ≤ h * Real.sqrt (x + h) * zsumR g T (fun ρ => 1 / ‖ρ‖) := h1
      _ ≤ h * Real.sqrt (x + h) * (Cr' * (16 * Real.log (x + h) ^ 2)) :=
          mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = 16 * Cr' * (h * Real.sqrt (x + h) * Real.log (x + h) ^ 2) := by ring
  -- the left edge
  have hV₁b : ‖V₁‖ ≤ Cl * (Real.sqrt h * (x + h) ^ (3 / 4 : ℝ)) := by
    have := hl x h hx0 hh T hT0.le
    calc ‖V₁‖ ≤ Cl * Real.sqrt h * (x + h) ^ (3 / 4 : ℝ) := this
      _ = Cl * (Real.sqrt h * (x + h) ^ (3 / 4 : ℝ)) := by ring
  -- the horizontal edges
  have hHb : ‖H‖ ≤ 32 * Cg := by
    obtain ⟨B, hB⟩ : ∃ B, B = Cg * Real.log ((x + h) ^ 3 + 3) ^ 2 := ⟨_, rfl⟩
    have hb : ∀ σ : ℝ, 1 / 4 ≤ σ → σ ≤ 2 → ‖Φ (σ + T * I)‖ ≤ B ∧ ‖Φ (σ - T * I)‖ ≤ B := by
      intro σ h1 h2
      rw [hΦ, norm_neg, norm_neg, hB]
      exact ⟨(hTb σ h1 h2).1.2, (hTb σ h1 h2).2.2⟩
    have h1 := norm_horizontal_f Φ hx0 hh hy1 hT1' hb
    have hpow4 : (x + h) ^ 3 + 3 ≤ (x + h) ^ 4 := by
      have h8 : 8 ≤ (x + h) ^ 3 := by nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hy2 3]
      have e : (x + h) ^ 4 = (x + h) * (x + h) ^ 3 := by ring
      nlinarith [mul_nonneg (sub_nonneg.mpr hy2) (by positivity : (0 : ℝ) ≤ (x + h) ^ 3)]
    have hlog : Real.log ((x + h) ^ 3 + 3) ≤ 4 * Real.log (x + h) := by
      rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, ← Real.log_pow]
      exact Real.log_le_log (by positivity) hpow4
    have hlog2 : Real.log (x + h) ≤ x + h := (Real.log_le_sub_one_of_pos hy0).trans (by linarith)
    have hlog0 : 0 ≤ Real.log ((x + h) ^ 3 + 3) := Real.log_nonneg (by linarith)
    have hBb : B ≤ 16 * Cg * (x + h) ^ 2 := by
      have h5 : Real.log ((x + h) ^ 3 + 3) ≤ 4 * (x + h) := by linarith
      have h6 : Real.log ((x + h) ^ 3 + 3) ^ 2 ≤ 16 * (x + h) ^ 2 := by
        calc _ ≤ (4 * (x + h)) ^ 2 := pow_le_pow_left₀ hlog0 h5 2
          _ = 16 * (x + h) ^ 2 := by ring
      calc B = Cg * Real.log ((x + h) ^ 3 + 3) ^ 2 := hB
        _ ≤ Cg * (16 * (x + h) ^ 2) := mul_le_mul_of_nonneg_left h6 hCg
        _ = 16 * Cg * (x + h) ^ 2 := by ring
    have hB0 : 0 ≤ B := by rw [hB]; positivity
    have hy3 : (x + h) ^ (3 : ℝ) = (x + h) ^ 3 := by
      rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rw [hy3] at h1
    have hpos3 : 0 < (x + h) ^ 3 := by positivity
    have hfrac : 2 * (x + h) ^ 3 / T ^ 2 ≤ 2 / (x + h) ^ 3 := by
      rw [div_le_div_iff₀ (by positivity) hpos3]
      have : (x + h) ^ 3 * (x + h) ^ 3 ≤ T * T := mul_le_mul hT1 hT1 hpos3.le hT0.le
      nlinarith
    calc ‖H‖ ≤ B * (2 * (x + h) ^ 3 / T ^ 2) := h1
      _ ≤ (16 * Cg * (x + h) ^ 2) * (2 / (x + h) ^ 3) :=
          mul_le_mul hBb hfrac (by positivity) (by positivity)
      _ = 32 * Cg * (1 / (x + h)) := by field_simp; ring
      _ ≤ 32 * Cg * 1 := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [div_le_iff₀ hy0]; linarith
      _ = 32 * Cg := by ring
  -- the tail
  have hTlb : ‖Av - V₂‖ ≤ 2 * A₀ := by
    have := norm_tail_f Φ hA₀0 hΦ2 hx0 hh (integrable_chiKernel_two χ hx0 hh) hT1'
    have hy3 : (x + h) ^ (3 : ℝ) ≤ T := by
      rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; exact hT1
    calc ‖Av - V₂‖ ≤ 2 * A₀ * (x + h) ^ (3 : ℝ) / T := this
      _ ≤ 2 * A₀ := by rw [div_le_iff₀ hT0]; exact mul_le_mul_of_nonneg_left hy3 (by positivity)
  -- together
  have hP0 : 0 ≤ h * Real.sqrt (x + h) * Real.log (x + h) ^ 2 := by positivity
  have hQ0 : 0 ≤ Real.sqrt h * (x + h) ^ (3 / 4 : ℝ) := by positivity
  rw [hid]
  calc ‖-S + V₁ - H + (Av - V₂)‖ ≤ ‖S‖ + ‖V₁‖ + ‖H‖ + ‖Av - V₂‖ := by
        have e1 := norm_add_le (-S + V₁ - H) (Av - V₂)
        have e2 := norm_sub_le (-S + V₁) H
        have e3 := norm_add_le (-S) V₁
        rw [norm_neg] at e3
        linarith
    _ ≤ 16 * Cr' * (h * Real.sqrt (x + h) * Real.log (x + h) ^ 2) + Cl * (Real.sqrt h * (x + h) ^ (3 / 4 : ℝ)) +
          32 * Cg + 2 * A₀ := by linarith
    _ ≤ _ := combine_le (by positivity) hCl (by positivity) (by positivity) hP0 hQ0

end RH.PrimesInAP

end
