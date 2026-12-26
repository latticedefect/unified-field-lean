import Vendor.Whole.Dec26.PrimesInAP.DirichletZeros
import Vendor.Whole.Dec26.NFExplicit.RieszVonKoch

/-!
# The Riesz explicit formula for `ψ(x, χ)`, `χ ≠ 1` (2026-12-26)

Tom: "do primes in progressions from the tree's GRH".

For a nontrivial Dirichlet character `χ` mod `Q`, `ψ₁(y, χ) = Σ_{n ≤ y} χ(n) Λ(n)(y − n)` (`psi1Chi`):
**`riesz_error_chi`**: `|ψ₁(x + h, χ) − ψ₁(x, χ)| ≤ C (1 + log(Q + 1))² (h √y log² y + √h y^{3/4} + 1)`, `y = x + h`,
`x ≥ 2`, `0 < h ≤ x`, with one `C` for every modulus `Q` and every `χ ≠ 1` mod `Q`. The reciprocal sum over the zeros is
bounded with its constant written out (`recip_bound_explicit`), so the `log Q` of the density is carried to the end.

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
theorem norm_left_edge_f : ∃ K₀ : ℝ, 0 ≤ K₀ ∧ ∀ (Φ : ℂ → ℂ) (C : ℝ), 0 ≤ C →
    (∀ t : ℝ, ‖Φ ((1 / 4 : ℝ) + t * I)‖ ≤ C * height t ^ (1 / 4 : ℝ)) → ∀ x h : ℝ, 0 < x → 0 ≤ h → ∀ T : ℝ, 0 ≤ T →
      ‖verticalEdge (fKernel Φ x h) (1 / 4) (-T) T‖ ≤ K₀ * C * Real.sqrt h * (x + h) ^ (3 / 4 : ℝ) := by
  have hint : Integrable fun t : ℝ => height t ^ (-(5 / 4 : ℝ)) := height_int (by norm_num)
  set I₀ := ∫ t : ℝ, height t ^ (-(5 / 4 : ℝ)) with hI₀
  have hI₀0 : 0 ≤ I₀ := integral_nonneg fun t => (Real.rpow_pos_of_pos (height_pos t) _).le
  refine ⟨10 * I₀ / (2 * Real.pi), by positivity, fun Φ C hC hΦ x h hx hh T hT => ?_⟩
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
    _ = 10 * I₀ / (2 * Real.pi) * C * Real.sqrt h * (x + h) ^ (3 / 4 : ℝ) * (2 * Real.pi) := by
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

/-- `‖Σ χΛ(n) n^{−s}‖ ≤ Σ Λ(n)/n²` on `Re s = 2`, for every character. -/
theorem norm_LSeries_chiLam_le (χ : DirichletCharacter ℂ Q) (t : ℝ) :
    ‖LSeries (chiLam χ) (line 2 t)‖ ≤ ∑' n, ‖LSeries.term (fun n => (Λ n : ℂ)) 2 n‖ := by
  have hΛ : LSeriesSummable (fun n => (Λ n : ℂ)) 2 := ArithmeticFunction.LSeriesSummable_vonMangoldt (by norm_num)
  have hle : ∀ n, ‖LSeries.term (chiLam χ) 2 n‖ ≤ ‖LSeries.term (fun n => (Λ n : ℂ)) 2 n‖ := by
    intro n
    rw [LSeries.norm_term_eq, LSeries.norm_term_eq]
    split_ifs
    · exact le_rfl
    · refine div_le_div_of_nonneg_right ?_ (by positivity)
      rw [chiLam_apply, norm_mul]
      have h1 := DirichletCharacter.norm_le_one χ (n : ZMod Q)
      calc ‖χ n‖ * ‖(Λ n : ℂ)‖ ≤ 1 * ‖(Λ n : ℂ)‖ := mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
        _ = ‖(Λ n : ℂ)‖ := one_mul _
  have hsum : Summable fun n => ‖LSeries.term (chiLam χ) 2 n‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hle hΛ.norm
  exact (norm_LSeries_le_of _ (chiLam_summable χ (by norm_num)) t).trans (hsum.tsum_le_tsum hle hΛ.norm)

/-- Arithmetic for `y ≥ 2`: `y³ ≥ 8`, `y³ + 3 ≤ y⁴`. -/
theorem cube_facts {y : ℝ} (hy : 2 ≤ y) : 8 ≤ y ^ 3 ∧ y ^ 3 + 3 ≤ y ^ 4 := by
  have h8 : 8 ≤ y ^ 3 := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hy 3; norm_num at this; linarith
  refine ⟨h8, ?_⟩
  have e : y ^ 4 = y * y ^ 3 := by ring
  nlinarith [mul_nonneg (sub_nonneg.mpr hy) (by positivity : (0 : ℝ) ≤ y ^ 3)]

theorem frac_cube_le {y T : ℝ} (hy : 2 ≤ y) (hT : y ^ 3 ≤ T) : 2 * y ^ 3 / T ^ 2 ≤ 2 / y ^ 3 := by
  have hpos3 : 0 < y ^ 3 := by positivity
  have hT0 : 0 < T := lt_of_lt_of_le hpos3 hT
  rw [div_le_div_iff₀ (by positivity) hpos3]
  have : y ^ 3 * y ^ 3 ≤ T * T := mul_le_mul hT hT hpos3.le hT0.le
  nlinarith

theorem weight_facts {ℓ : ℝ} (hℓ : 0 ≤ ℓ) :
    1 + ℓ ≤ (1 + ℓ) ^ 2 ∧ 1 ≤ (1 + ℓ) ^ 2 ∧ ℓ + 8 ≤ 8 * (1 + ℓ) ^ 2 ∧ 4 * ℓ ^ 2 + 32 ≤ 32 * (1 + ℓ) ^ 2 := by
  refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩

theorem sq_add_le_two {a b : ℝ} : (a + b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by nlinarith [sq_nonneg (a - b)]

set_option maxHeartbeats 1600000 in
/-- **The Riesz explicit formula of `χ ≠ 1`, bounded, with one constant for every modulus**: for `x ≥ 2`, `0 < h ≤ x`,
`|ψ₁(x + h, χ) − ψ₁(x, χ)| ≤ C (1 + log(Q + 1))² (h √(x + h) log²(x + h) + √h (x + h)^{3/4} + 1)`. -/
theorem riesz_error_chi : ∃ C : ℝ, 0 ≤ C ∧ ∀ (Q : ℕ) [NeZero Q] (χ : DirichletCharacter ℂ Q), χ ≠ 1 →
    ∀ x h : ℝ, 2 ≤ x → 0 < h → h ≤ x →
      ‖psi1Chi χ (x + h) - psi1Chi χ x‖ ≤ C * (1 + Real.log (Q + 1)) ^ 2 *
        (h * Real.sqrt (x + h) * Real.log (x + h) ^ 2 + Real.sqrt h * (x + h) ^ (3 / 4 : ℝ) + 1) := by
  obtain ⟨Cg, hCg, hgood⟩ := good_height_L
  obtain ⟨Cd, hCd, hdens⟩ := zero_density_L
  obtain ⟨Cℓ, hCℓ, hℓ⟩ := logDeriv_left_line_L
  obtain ⟨K₀, hK₀, hl⟩ := norm_left_edge_f
  set AΛ := ∑' n, ‖LSeries.term (fun n => (Λ n : ℂ)) 2 n‖ with hAΛ
  have hAΛ0 : 0 ≤ AΛ := tsum_nonneg fun n => norm_nonneg _
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl21 : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
  set cr := Cd / Real.log 2 * (8 / Real.log 2 + 6) with hcr
  have hcr0 : 0 ≤ cr := by positivity
  refine ⟨16 * cr + 8 * K₀ * Cℓ + 32 * Cg + 2 * AΛ, by positivity, fun Q _ χ hχ x h hx hh0 hhx => ?_⟩
  have hQ1 : (1 : ℝ) ≤ Q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne Q)
  set ℓ := Real.log (Q + 1) with hℓdef
  have hℓ0 : 0 ≤ ℓ := Real.log_nonneg (by linarith)
  set W := (1 + ℓ) ^ 2 with hW
  obtain ⟨hW1, hW1', hW8, hW32⟩ := weight_facts hℓ0
  set g := DirichletCharacter.LFunction χ with hgdef
  have hg := entireOne_L χ hχ
  set Φ : ℂ → ℂ := fun s => -logDeriv g s with hΦ
  -- the zero density as `C' log(|t| + 2)`
  set C' := Cd * (ℓ / Real.log 2 + 1) with hC'
  have hC'0 : 0 ≤ C' := by positivity
  have hdens' : ∀ t : ℝ, countNear g t ≤ C' * Real.log (|t| + 2) := by
    intro t
    have hlt : Real.log 2 ≤ Real.log (|t| + 2) := Real.log_le_log (by norm_num) (by linarith [abs_nonneg t])
    have e : Real.log ((Q + 1) * (|t| + 2)) = ℓ + Real.log (|t| + 2) := Real.log_mul (by positivity) (by positivity)
    have h1 : ℓ ≤ ℓ / Real.log 2 * Real.log (|t| + 2) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hl2]; exact mul_le_mul_of_nonneg_left hlt hℓ0
    calc countNear g t ≤ Cd * Real.log ((Q + 1) * (|t| + 2)) := hdens Q χ hχ t
      _ = Cd * (ℓ + Real.log (|t| + 2)) := by rw [e]
      _ ≤ Cd * (ℓ / Real.log 2 * Real.log (|t| + 2) + Real.log (|t| + 2)) :=
          mul_le_mul_of_nonneg_left (by linarith) hCd
      _ = C' * Real.log (|t| + 2) := by rw [hC']; ring
  -- the low zeros: `Σ_{|γ| ≤ 1} 1/|ρ| ≤ 2 countNear(0)`, every zero on `Re ρ = ½`
  have hset : zerosBox g 1 = zerosNear g 0 := by
    ext ρ; simp only [zerosBox, zerosNear, Set.mem_setOf_eq, sub_zero]
  have hcount1 : zsumR g 1 (fun _ => 1) = countNear g 0 := by
    unfold zsumR countNear; rw [hset]; simp only [mul_one]
  have hle2 : zsumR g 1 (fun ρ => 1 / ‖ρ‖) ≤ 2 * zsumR g 1 (fun _ => 1) := by
    rw [zsumR_eq_of g hg, zsumR_eq_of g hg, Finset.mul_sum]
    refine Finset.sum_le_sum fun ρ hρ => ?_
    have hmem := (Set.Finite.mem_toFinset _).mp hρ
    have hre := zero_re_L χ hχ hmem.2.1 hmem.1
    have hn : 1 / 2 ≤ ‖ρ‖ := by have := Complex.re_le_norm ρ; linarith
    have h2 : 1 / ‖ρ‖ ≤ 2 := by rw [div_le_iff₀ (by linarith)]; linarith
    calc (analyticOrderNatAt g ρ : ℝ) * (1 / ‖ρ‖) ≤ (analyticOrderNatAt g ρ : ℝ) * 2 :=
          mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)
      _ = 2 * ((analyticOrderNatAt g ρ : ℝ) * 1) := by ring
  have hlow : zsumR g 1 (fun ρ => 1 / ‖ρ‖) ≤ 2 * (C' * Real.log 2) := by
    have h0 := hdens' 0
    rw [abs_zero, zero_add] at h0
    calc _ ≤ 2 * zsumR g 1 (fun _ => 1) := hle2
      _ = 2 * countNear g 0 := by rw [hcount1]
      _ ≤ 2 * (C' * Real.log 2) := by linarith
  -- the reciprocal sum: `Σ_{|γ| ≤ T} 1/|ρ| ≤ cr (1 + ℓ) log² T`
  have hrec : ∀ T : ℝ, 2 ≤ T → zsumR g T (fun ρ => 1 / ‖ρ‖) ≤ cr * (1 + ℓ) * Real.log T ^ 2 := by
    intro T hT
    have h1 := recip_bound_explicit g hg hC'0 hdens' T hT
    have hlogT : 0 ≤ Real.log T ^ 2 := sq_nonneg _
    have hconst : zsumR g 1 (fun ρ => 1 / ‖ρ‖) / Real.log 2 ^ 2 + 6 * C' * (1 / Real.log 2 + 1) ≤
        cr * (1 + ℓ) := by
      have h2 : zsumR g 1 (fun ρ => 1 / ‖ρ‖) / Real.log 2 ^ 2 ≤ 2 * C' / Real.log 2 := by
        rw [div_le_iff₀ (by positivity)]
        calc zsumR g 1 (fun ρ => 1 / ‖ρ‖) ≤ 2 * (C' * Real.log 2) := hlow
          _ = 2 * C' / Real.log 2 * Real.log 2 ^ 2 := by field_simp
      have h3 : C' ≤ Cd / Real.log 2 * (1 + ℓ) := by
        rw [hC']
        have : ℓ / Real.log 2 + 1 ≤ (1 + ℓ) / Real.log 2 := by
          rw [div_add_one hl2.ne', div_le_div_iff_of_pos_right hl2]; linarith
        calc Cd * (ℓ / Real.log 2 + 1) ≤ Cd * ((1 + ℓ) / Real.log 2) := mul_le_mul_of_nonneg_left this hCd
          _ = Cd / Real.log 2 * (1 + ℓ) := by ring
      have e : 2 * C' / Real.log 2 + 6 * C' * (1 / Real.log 2 + 1) = C' * (8 / Real.log 2 + 6) := by ring
      calc _ ≤ 2 * C' / Real.log 2 + 6 * C' * (1 / Real.log 2 + 1) := by linarith
        _ = C' * (8 / Real.log 2 + 6) := e
        _ ≤ Cd / Real.log 2 * (1 + ℓ) * (8 / Real.log 2 + 6) := mul_le_mul_of_nonneg_right h3 (by positivity)
        _ = cr * (1 + ℓ) := by rw [hcr]; ring
    exact h1.trans (mul_le_mul_of_nonneg_right hconst hlogT)
  -- the factor `Φ = −L′/L` on the left line and on `Re s = 2`
  set CΦ := Cℓ * (ℓ + 8) with hCΦ
  have hCΦ0 : 0 ≤ CΦ := by positivity
  have hΦleft : ∀ t : ℝ, ‖Φ ((1 / 4 : ℝ) + t * I)‖ ≤ CΦ * height t ^ (1 / 4 : ℝ) := by
    intro t
    have hq1 : 1 ≤ height t ^ (1 / 4 : ℝ) :=
      Real.one_le_rpow (by unfold height; linarith [abs_nonneg t]) (by norm_num)
    have e : Real.log ((Q + 1) * (|t| + 2)) = ℓ + Real.log (|t| + 2) := Real.log_mul (by positivity) (by positivity)
    rw [hΦ, norm_neg]
    calc ‖logDeriv g ((1 / 4 : ℝ) + t * I)‖ ≤ Cℓ * Real.log ((Q + 1) * (|t| + 2)) := (hℓ Q χ hχ t).2
      _ = Cℓ * (ℓ + Real.log (|t| + 2)) := by rw [e]
      _ ≤ Cℓ * (ℓ * height t ^ (1 / 4 : ℝ) + 8 * height t ^ (1 / 4 : ℝ)) := by
          refine mul_le_mul_of_nonneg_left (add_le_add ?_ (log_le_height t)) hCℓ
          calc ℓ = ℓ * 1 := (mul_one _).symm
            _ ≤ ℓ * height t ^ (1 / 4 : ℝ) := mul_le_mul_of_nonneg_left hq1 hℓ0
      _ = CΦ * height t ^ (1 / 4 : ℝ) := by rw [hCΦ]; ring
  have hΦ2 : ∀ t : ℝ, ‖Φ (line 2 t)‖ ≤ AΛ := by
    intro t
    show ‖-logDeriv g (line 2 t)‖ ≤ AΛ
    rw [hgdef, ← LSeries_chiLam_eq χ (s := line 2 t) (by rw [line_re]; norm_num)]
    exact norm_LSeries_chiLam_le χ t
  have hx0 : 0 < x := by linarith
  have hh : 0 ≤ h := hh0.le
  have hy2 : 2 ≤ x + h := by linarith
  have hy1 : 1 ≤ x + h := by linarith
  have hy0 : 0 < x + h := by linarith
  obtain ⟨h8y, hpow4⟩ := cube_facts hy2
  have hY2 : 2 ≤ (x + h) ^ 3 := by linarith
  obtain ⟨T, hT1, hT2, hTb⟩ := hgood Q χ hχ ((x + h) ^ 3) hY2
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
  have hSb : ‖S‖ ≤ 16 * cr * W * (h * Real.sqrt (x + h) * Real.log (x + h) ^ 2) := by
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
    have h2 := hrec T (by linarith)
    have hlogT := log_le_four_log hy2 hT0 (by linarith)
    have hlogT0 : 0 ≤ Real.log T := Real.log_nonneg hT1'
    have h4 : Real.log T ^ 2 ≤ 16 * Real.log (x + h) ^ 2 := by
      calc Real.log T ^ 2 ≤ (4 * Real.log (x + h)) ^ 2 := pow_le_pow_left₀ hlogT0 hlogT 2
        _ = 16 * Real.log (x + h) ^ 2 := by ring
    have h3 : zsumR g T (fun ρ => 1 / ‖ρ‖) ≤ cr * W * (16 * Real.log (x + h) ^ 2) := by
      refine h2.trans ?_
      calc cr * (1 + ℓ) * Real.log T ^ 2 ≤ cr * W * Real.log T ^ 2 :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hW1 hcr0) (sq_nonneg _)
        _ ≤ cr * W * (16 * Real.log (x + h) ^ 2) := mul_le_mul_of_nonneg_left h4 (by positivity)
    rw [← Real.sqrt_eq_rpow] at h1
    calc ‖S‖ ≤ h * Real.sqrt (x + h) * zsumR g T (fun ρ => 1 / ‖ρ‖) := h1
      _ ≤ h * Real.sqrt (x + h) * (cr * W * (16 * Real.log (x + h) ^ 2)) :=
          mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = 16 * cr * W * (h * Real.sqrt (x + h) * Real.log (x + h) ^ 2) := by ring
  -- the left edge
  have hV₁b : ‖V₁‖ ≤ 8 * K₀ * Cℓ * W * (Real.sqrt h * (x + h) ^ (3 / 4 : ℝ)) := by
    have h1 := hl Φ CΦ hCΦ0 hΦleft x h hx0 hh T hT0.le
    have hCΦW : CΦ ≤ 8 * Cℓ * W := by
      rw [hCΦ]
      have : ℓ + 8 ≤ 8 * W := hW8
      calc Cℓ * (ℓ + 8) ≤ Cℓ * (8 * W) := mul_le_mul_of_nonneg_left this hCℓ
        _ = 8 * Cℓ * W := by ring
    have hQ0 : 0 ≤ Real.sqrt h * (x + h) ^ (3 / 4 : ℝ) := by positivity
    calc ‖V₁‖ ≤ K₀ * CΦ * Real.sqrt h * (x + h) ^ (3 / 4 : ℝ) := h1
      _ = K₀ * CΦ * (Real.sqrt h * (x + h) ^ (3 / 4 : ℝ)) := by ring
      _ ≤ K₀ * (8 * Cℓ * W) * (Real.sqrt h * (x + h) ^ (3 / 4 : ℝ)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hCΦW hK₀) hQ0
      _ = 8 * K₀ * Cℓ * W * (Real.sqrt h * (x + h) ^ (3 / 4 : ℝ)) := by ring
  -- the horizontal edges
  have hHb : ‖H‖ ≤ 32 * Cg * W := by
    obtain ⟨B, hB⟩ : ∃ B, B = Cg * Real.log ((Q + 1) * ((x + h) ^ 3 + 3)) ^ 2 := ⟨_, rfl⟩
    have hb : ∀ σ : ℝ, 1 / 4 ≤ σ → σ ≤ 2 → ‖Φ (σ + T * I)‖ ≤ B ∧ ‖Φ (σ - T * I)‖ ≤ B := by
      intro σ h1 h2
      rw [hΦ, norm_neg, norm_neg, hB]
      exact ⟨(hTb σ h1 h2).1.2, (hTb σ h1 h2).2.2⟩
    have h1 := norm_horizontal_f Φ hx0 hh hy1 hT1' hb
    have hlog : Real.log ((x + h) ^ 3 + 3) ≤ 4 * Real.log (x + h) := by
      rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, ← Real.log_pow]
      exact Real.log_le_log (by positivity) hpow4
    have hlog2 : Real.log (x + h) ≤ x + h := (Real.log_le_sub_one_of_pos hy0).trans (by linarith)
    have hlog0 : 0 ≤ Real.log ((Q + 1) * ((x + h) ^ 3 + 3)) :=
      Real.log_nonneg (one_le_mul_of_one_le_of_one_le (by linarith) (by linarith))
    have hsplit : Real.log ((Q + 1) * ((x + h) ^ 3 + 3)) = ℓ + Real.log ((x + h) ^ 3 + 3) :=
      Real.log_mul (by positivity) (by positivity)
    have hBb : B ≤ 2 * Cg * (ℓ ^ 2 + 16 * (x + h) ^ 2) := by
      have h5 : Real.log ((Q + 1) * ((x + h) ^ 3 + 3)) ≤ ℓ + 4 * (x + h) := by rw [hsplit]; linarith
      have h6 : Real.log ((Q + 1) * ((x + h) ^ 3 + 3)) ^ 2 ≤ 2 * (ℓ ^ 2 + 16 * (x + h) ^ 2) := by
        calc _ ≤ (ℓ + 4 * (x + h)) ^ 2 := pow_le_pow_left₀ hlog0 h5 2
          _ ≤ 2 * (ℓ ^ 2 + (4 * (x + h)) ^ 2) := sq_add_le_two
          _ = 2 * (ℓ ^ 2 + 16 * (x + h) ^ 2) := by ring
      calc B = Cg * Real.log ((Q + 1) * ((x + h) ^ 3 + 3)) ^ 2 := hB
        _ ≤ Cg * (2 * (ℓ ^ 2 + 16 * (x + h) ^ 2)) := mul_le_mul_of_nonneg_left h6 hCg
        _ = 2 * Cg * (ℓ ^ 2 + 16 * (x + h) ^ 2) := by ring
    have hy3 : (x + h) ^ (3 : ℝ) = (x + h) ^ 3 := by
      rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rw [hy3] at h1
    have hpos3 : 0 < (x + h) ^ 3 := by positivity
    have hfrac := frac_cube_le hy2 hT1
    have hy31 : 1 ≤ (x + h) ^ 3 := by linarith
    calc ‖H‖ ≤ B * (2 * (x + h) ^ 3 / T ^ 2) := h1
      _ ≤ (2 * Cg * (ℓ ^ 2 + 16 * (x + h) ^ 2)) * (2 / (x + h) ^ 3) :=
          mul_le_mul hBb hfrac (by positivity) (by positivity)
      _ = 4 * Cg * ℓ ^ 2 * (1 / (x + h) ^ 3) + 64 * Cg * (1 / (x + h)) := by field_simp; ring
      _ ≤ 4 * Cg * ℓ ^ 2 * 1 + 64 * Cg * (1 / 2) := by
          gcongr
          rw [div_le_iff₀ hpos3]; linarith
      _ = Cg * (4 * ℓ ^ 2 + 32) := by ring
      _ ≤ Cg * (32 * W) := mul_le_mul_of_nonneg_left hW32 hCg
      _ = 32 * Cg * W := by ring
  -- the tail
  have hTlb : ‖Av - V₂‖ ≤ 2 * AΛ := by
    have := norm_tail_f Φ hAΛ0 hΦ2 hx0 hh (integrable_chiKernel_two χ hx0 hh) hT1'
    have hy3 : (x + h) ^ (3 : ℝ) ≤ T := by
      rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; exact hT1
    calc ‖Av - V₂‖ ≤ 2 * AΛ * (x + h) ^ (3 : ℝ) / T := this
      _ ≤ 2 * AΛ := by rw [div_le_iff₀ hT0]; exact mul_le_mul_of_nonneg_left hy3 (by positivity)
  -- together
  have hP0 : 0 ≤ h * Real.sqrt (x + h) * Real.log (x + h) ^ 2 := by positivity
  have hQ0 : 0 ≤ Real.sqrt h * (x + h) ^ (3 / 4 : ℝ) := by positivity
  have hAW : 2 * AΛ ≤ 2 * AΛ * W := le_mul_of_one_le_right (by positivity) hW1'
  rw [hid]
  calc ‖-S + V₁ - H + (Av - V₂)‖ ≤ ‖S‖ + ‖V₁‖ + ‖H‖ + ‖Av - V₂‖ := by
        have e1 := norm_add_le (-S + V₁ - H) (Av - V₂)
        have e2 := norm_sub_le (-S + V₁) H
        have e3 := norm_add_le (-S) V₁
        rw [norm_neg] at e3
        linarith
    _ ≤ 16 * cr * W * (h * Real.sqrt (x + h) * Real.log (x + h) ^ 2) +
          8 * K₀ * Cℓ * W * (Real.sqrt h * (x + h) ^ (3 / 4 : ℝ)) + 32 * Cg * W + 2 * AΛ * W := by linarith
    _ ≤ (16 * cr * W + 8 * K₀ * Cℓ * W + 32 * Cg * W + 2 * AΛ * W) *
          (h * Real.sqrt (x + h) * Real.log (x + h) ^ 2 + Real.sqrt h * (x + h) ^ (3 / 4 : ℝ) + 1) :=
        combine_le (by positivity) (by positivity) (by positivity) (by positivity) hP0 hQ0
    _ = (16 * cr + 8 * K₀ * Cℓ + 32 * Cg + 2 * AΛ) * (1 + Real.log (Q + 1)) ^ 2 *
          (h * Real.sqrt (x + h) * Real.log (x + h) ^ 2 + Real.sqrt h * (x + h) ^ (3 / 4 : ℝ) + 1) := by
        rw [hW]; ring

end RH.PrimesInAP

end
