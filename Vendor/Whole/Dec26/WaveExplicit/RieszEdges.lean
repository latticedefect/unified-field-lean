import Vendor.Whole.Dec26.PrimesInAP.DirichletRiesz

/-!
# The Riesz kernel left of `Re s = 0`: the edges of `[−⅛, 2] × [−T, T]` for any factor `Φ` (2026-12-26)

The kernel of the Riesz difference is `Φ(s) κ(s)((x + h)^{s+1} − x^{s+1})` (`RH.PrimesInAP.fKernel`,
`Vendor/Whole/Dec26/PrimesInAP/DirichletRiesz.lean`), with `κ(s) = 1/(s(s + 1))`. The tree bounds its edges on the rectangle
`[¼, 2] × [−T, T]` (`norm_left_edge_f`, `norm_horizontal_f`). Here the left edge is moved to `Re s = −⅛`, past the pole of
`κ` at `0`:

* **`norm_rieszDiff_le_neg`**: the mean value bound `‖(x + h)^{s+1} − x^{s+1}‖ ≤ ‖s + 1‖ h x^{Re s}` for `−1 < Re s ≤ 0`
  (the tree's `RH.NFExplicit.norm_rieszDiff_le` has `Re s ≥ 0`, with `(x + h)^{Re s}`);
* **`norm_kappa_rieszDiff_neg`**: on `Re s = −⅛`, `h ≤ x`,
  `‖κ(s)((x + h)^{s+1} − x^{s+1})‖ ≤ 32 √h (x + h)^{3/8} (1 + |t|)^{−3/2}`, the geometric mean of the mean value bound and the
  trivial one `2 (x + h)^{7/8}` (`RH.NFExplicit.norm_rieszDiff_le'`), with `x^{−1/8} ≤ 2 (x + h)^{−1/8}`;
* **`norm_left_edge_neg`**: for `‖Φ(−⅛ + it)‖ ≤ C (1 + |t|)^{1/4}`, the left edge is `≤ K₀ C √h (x + h)^{3/8}`, uniformly in `T`;
* **`norm_horizontal_neg`**: the horizontal edges, `−⅛ ≤ σ ≤ 2`, where `‖Φ‖ ≤ B`: `≤ B · 2(x + h)³/T²`;
* **`kappa_differentiableAt`**: `κ` is holomorphic off `{0, −1}` (`SelbergZeros.Perron.κ_diff` has `Re s > 0`);
* **`integrable_LSeries_factor_of'`**: the integrand of Perron's formula on `Re s = 2` is integrable when the series converges
  absolutely at some `σ₀ < 2` (the tree's `integrable_LSeries_factor_of` asks `σ₀ = 3/2`, which the wave's
  `Λ_ψ(n) = O(√n log n)` misses).

Used by name: `RH.PrimesInAP.fKernel`, `RH.PrimesInAP.norm_LSeries_le_of`; `RH.NFExplicit.rieszDiff`, `norm_rieszDiff_le'`,
`norm_two_pi_complex`, `norm_two_pi_I`; `SelbergZeros.Perron.κ`, `factor`, `factor_int`, `factor_diff`, `line`;
`SelbergZeros.Zeta.height`, `height_int`; OpenAI's `Rectangle.verticalEdge`, `horizontalEdge`, `xy`.

**Triviality check.** The statements are bounds on integrals of an arbitrary `Φ` against the kernel; they do not mention
the wave and are not definitions restated. The exponent `3/8 = −⅛ + ½` is what moving the left edge buys: on `Re s = ¼` the
tree's bound has `3/4`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.WaveExplicit

open Complex MeasureTheory Filter Topology Set RH.NFExplicit RH.PrimesInAP
open SelbergZeros.Perron (line line_re line_im line_cont κ factor factor_int factor_diff)
open SelbergZeros.Zeta (height height_pos)
open OAI.NumberTheory.ExtendedRiemannHypothesis.Rectangle (verticalEdge horizontalEdge xy)

/-- **The mean value bound left of `0`**: `‖(x + h)^{s+1} − x^{s+1}‖ ≤ ‖s + 1‖ h x^{Re s}` for `−1 < Re s ≤ 0`. -/
theorem norm_rieszDiff_le_neg {x h : ℝ} (hx : 0 < x) (hh : 0 ≤ h) {s : ℂ} (hs1 : -1 < s.re) (hs0 : s.re ≤ 0) :
    ‖rieszDiff x h s‖ ≤ ‖s + 1‖ * h * x ^ s.re := by
  have hs1' : s + 1 ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    rw [add_re, one_re, zero_re] at this
    linarith
  have key := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (𝕜 := ℝ) (f := fun u : ℝ => (u : ℂ) ^ (s + 1))
    (f' := fun u : ℝ => (s + 1) * (u : ℂ) ^ (s + 1 - 1)) (s := Set.Icc x (x + h)) (x := x) (y := x + h)
    (C := ‖s + 1‖ * x ^ s.re)
    (fun u hu => (hasDerivAt_ofReal_cpow_const (hx.trans_le hu.1).ne' hs1').hasDerivWithinAt)
    (fun u hu => by
      have hu0 : 0 < u := hx.trans_le hu.1
      rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hu0, add_sub_cancel_right]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hx hu.1 hs0) (norm_nonneg _))
    (convex_Icc _ _) (Set.left_mem_Icc.mpr (by linarith)) (Set.right_mem_Icc.mpr (by linarith))
  have e : ‖(x + h : ℝ) - x‖ = h := by rw [add_sub_cancel_left, Real.norm_eq_abs, abs_of_nonneg hh]
  rw [e] at key
  unfold rieszDiff
  calc _ ≤ ‖s + 1‖ * x ^ s.re * h := key
    _ = ‖s + 1‖ * h * x ^ s.re := by ring

/-- **The kernel on `Re s = −⅛`**: `‖κ(s)((x + h)^{s+1} − x^{s+1})‖ ≤ 32 √h (x + h)^{3/8} (1 + |t|)^{−3/2}`, `h ≤ x`. -/
theorem norm_kappa_rieszDiff_neg {x h : ℝ} (hx : 0 < x) (hh : 0 ≤ h) (hhx : h ≤ x) (t : ℝ) :
    ‖κ ((-1 / 8 : ℝ) + t * I) * rieszDiff x h ((-1 / 8 : ℝ) + t * I)‖ ≤
      32 * Real.sqrt h * (x + h) ^ (3 / 8 : ℝ) * height t ^ (-(3 / 2 : ℝ)) := by
  set s : ℂ := (-1 / 8 : ℝ) + t * I with hs
  have hxh : 0 < x + h := by linarith
  have hsre : s.re = -1 / 8 := by simp [hs]
  have hsim : s.im = t := by simp [hs]
  have hu : height t = 1 + |t| := rfl
  have hu1 : 1 ≤ height t := by rw [hu]; linarith [abs_nonneg t]
  have hn1 : height t ≤ 9 * ‖s‖ := by
    have h1 := Complex.abs_im_le_norm s
    have h2 := Complex.abs_re_le_norm s
    rw [hsim] at h1
    rw [hsre, abs_of_neg (by norm_num : (-1 / 8 : ℝ) < 0)] at h2
    rw [hu]; linarith
  have hn2 : height t ≤ 3 * ‖s + 1‖ := by
    have h1 := Complex.abs_im_le_norm (s + 1)
    have h2 := Complex.abs_re_le_norm (s + 1)
    rw [add_im, one_im, add_zero, hsim] at h1
    rw [add_re, one_re, hsre, abs_of_pos (by norm_num : (0 : ℝ) < -1 / 8 + 1)] at h2
    rw [hu]; linarith
  have hs0 : 0 < ‖s‖ := by linarith
  have hs1 : 0 < ‖s + 1‖ := by linarith
  have hP := norm_rieszDiff_le_neg hx hh (s := s) (by rw [hsre]; norm_num) (by rw [hsre]; norm_num)
  have hQ := norm_rieszDiff_le' hx hh (s := s) (by rw [hsre]; norm_num)
  rw [hsre] at hP hQ
  -- `x^{−1/8} ≤ 2 (x + h)^{−1/8}`
  have hx8 : x ^ (-1 / 8 : ℝ) ≤ 2 * (x + h) ^ (-1 / 8 : ℝ) := by
    have h1 : x ^ (-1 / 8 : ℝ) ≤ ((x + h) / 2) ^ (-1 / 8 : ℝ) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by norm_num)
    have h2 : ((x + h) / 2) ^ (-1 / 8 : ℝ) = (x + h) ^ (-1 / 8 : ℝ) * 2 ^ (1 / 8 : ℝ) := by
      rw [Real.div_rpow hxh.le (by norm_num), div_eq_mul_inv, ← Real.rpow_neg (by norm_num)]; norm_num
    have h3 : (2 : ℝ) ^ (1 / 8 : ℝ) ≤ 2 := by
      calc (2 : ℝ) ^ (1 / 8 : ℝ) ≤ 2 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 2 := Real.rpow_one 2
    rw [h2] at h1
    nlinarith [Real.rpow_pos_of_pos hxh (-1 / 8 : ℝ)]
  set D := ‖rieszDiff x h s‖ with hD
  have hD0 : 0 ≤ D := norm_nonneg _
  have hXp : (x + h) ^ (-1 / 8 : ℝ) * (x + h) ^ (-1 / 8 + 1 : ℝ) = (x + h) ^ (3 / 4 : ℝ) := by
    rw [← Real.rpow_add hxh]; norm_num
  have hD2 : D ^ 2 ≤ 4 * ‖s + 1‖ * h * (x + h) ^ (3 / 4 : ℝ) := by
    have hP' : D ≤ ‖s + 1‖ * h * (2 * (x + h) ^ (-1 / 8 : ℝ)) :=
      hP.trans (mul_le_mul_of_nonneg_left hx8 (by positivity))
    calc D ^ 2 = D * D := sq D
      _ ≤ (‖s + 1‖ * h * (2 * (x + h) ^ (-1 / 8 : ℝ))) * (2 * (x + h) ^ (-1 / 8 + 1 : ℝ)) :=
          mul_le_mul hP' hQ hD0 (by positivity)
      _ = 4 * ‖s + 1‖ * h * ((x + h) ^ (-1 / 8 : ℝ) * (x + h) ^ (-1 / 8 + 1 : ℝ)) := by ring
      _ = 4 * ‖s + 1‖ * h * (x + h) ^ (3 / 4 : ℝ) := by rw [hXp]
  have hκ : ‖κ s‖ = 1 / (‖s‖ * ‖s + 1‖) := by rw [κ, norm_inv, norm_mul, one_div]
  have hu3 : height t ^ (-(3 : ℝ)) = 1 / height t ^ 3 := by
    rw [Real.rpow_neg (by linarith), show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, one_div]
  have hcube : height t ^ 3 / 243 ≤ ‖s‖ ^ 2 * ‖s + 1‖ := by
    have := mul_le_mul (mul_le_mul hn1 hn1 (by linarith) (by linarith)) hn2 (by linarith) (by positivity)
    nlinarith
  have hsq : (‖κ s‖ * D) ^ 2 ≤ 1024 * h * (x + h) ^ (3 / 4 : ℝ) * height t ^ (-(3 : ℝ)) := by
    rw [mul_pow, hκ, hu3]
    have hp3 : 0 < height t ^ 3 / 243 := by positivity
    calc (1 / (‖s‖ * ‖s + 1‖)) ^ 2 * D ^ 2
        ≤ (1 / (‖s‖ * ‖s + 1‖)) ^ 2 * (4 * ‖s + 1‖ * h * (x + h) ^ (3 / 4 : ℝ)) :=
          mul_le_mul_of_nonneg_left hD2 (by positivity)
      _ = 4 * h * (x + h) ^ (3 / 4 : ℝ) / (‖s‖ ^ 2 * ‖s + 1‖) := by field_simp
      _ ≤ 4 * h * (x + h) ^ (3 / 4 : ℝ) / (height t ^ 3 / 243) := by gcongr
      _ = 972 * h * (x + h) ^ (3 / 4 : ℝ) * (1 / height t ^ 3) := by field_simp; ring
      _ ≤ 1024 * h * (x + h) ^ (3 / 4 : ℝ) * (1 / height t ^ 3) := by gcongr; norm_num
  have hR0 : 0 ≤ 32 * Real.sqrt h * (x + h) ^ (3 / 8 : ℝ) * height t ^ (-(3 / 2 : ℝ)) := by positivity
  have e1 : ((x + h) ^ (3 / 8 : ℝ)) ^ 2 = (x + h) ^ (3 / 4 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hxh.le]; norm_num
  have e2 : (height t ^ (-(3 / 2 : ℝ))) ^ 2 = height t ^ (-(3 : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
  have hRsq : (32 * Real.sqrt h * (x + h) ^ (3 / 8 : ℝ) * height t ^ (-(3 / 2 : ℝ))) ^ 2 =
      1024 * h * (x + h) ^ (3 / 4 : ℝ) * height t ^ (-(3 : ℝ)) := by
    rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hh, e1, e2]; norm_num
  rw [norm_mul]
  exact (pow_le_pow_iff_left₀ (by positivity) hR0 (by norm_num)).mp (hsq.trans hRsq.symm.le)

/-- **The left edge `Re s = −⅛`** for any `Φ` with `‖Φ(−⅛ + it)‖ ≤ C (1 + |t|)^{1/4}`: `O(√h (x + h)^{3/8})`, uniformly in
`T`. -/
theorem norm_left_edge_neg : ∃ K₀ : ℝ, 0 ≤ K₀ ∧ ∀ (Φ : ℂ → ℂ) (C : ℝ), 0 ≤ C →
    (∀ t : ℝ, ‖Φ ((-1 / 8 : ℝ) + t * I)‖ ≤ C * height t ^ (1 / 4 : ℝ)) →
    ∀ x h : ℝ, 0 < x → 0 ≤ h → h ≤ x → ∀ T : ℝ, 0 ≤ T →
      ‖verticalEdge (fKernel Φ x h) (-1 / 8) (-T) T‖ ≤ K₀ * C * Real.sqrt h * (x + h) ^ (3 / 8 : ℝ) := by
  have hint : Integrable fun t : ℝ => height t ^ (-(5 / 4 : ℝ)) := SelbergZeros.Perron.height_int (by norm_num)
  set I₀ := ∫ t : ℝ, height t ^ (-(5 / 4 : ℝ)) with hI₀
  have hI₀0 : 0 ≤ I₀ := integral_nonneg fun t => (Real.rpow_pos_of_pos (height_pos t) _).le
  refine ⟨32 * I₀ / (2 * Real.pi), by positivity, fun Φ C hC hΦ x h hx hh hhx T hT => ?_⟩
  set M : ℝ := 32 * C * Real.sqrt h * (x + h) ^ (3 / 8 : ℝ) with hM
  have hM0 : 0 ≤ M := by positivity
  have hb : ∀ t : ℝ, ‖fKernel Φ x h (xy (-1 / 8) t)‖ ≤ M * height t ^ (-(5 / 4 : ℝ)) := by
    intro t
    have hu0 : 0 < height t := height_pos t
    have hK := norm_kappa_rieszDiff_neg hx hh hhx t
    have hpow : height t ^ (1 / 4 : ℝ) * height t ^ (-(3 / 2 : ℝ)) = height t ^ (-(5 / 4 : ℝ)) := by
      rw [← Real.rpow_add hu0]; norm_num
    show ‖Φ ((-1 / 8 : ℝ) + t * I) * (κ ((-1 / 8 : ℝ) + t * I) * rieszDiff x h ((-1 / 8 : ℝ) + t * I))‖ ≤ _
    rw [norm_mul]
    calc ‖Φ ((-1 / 8 : ℝ) + t * I)‖ * ‖κ ((-1 / 8 : ℝ) + t * I) * rieszDiff x h ((-1 / 8 : ℝ) + t * I)‖
        ≤ (C * height t ^ (1 / 4 : ℝ)) * (32 * Real.sqrt h * (x + h) ^ (3 / 8 : ℝ) * height t ^ (-(3 / 2 : ℝ))) :=
          mul_le_mul (hΦ t) hK (norm_nonneg _) (by positivity)
      _ = M * (height t ^ (1 / 4 : ℝ) * height t ^ (-(3 / 2 : ℝ))) := by rw [hM]; ring
      _ = M * height t ^ (-(5 / 4 : ℝ)) := by rw [hpow]
  have hle : ‖∫ t in -T..T, fKernel Φ x h (xy (-1 / 8) t)‖ ≤ M * I₀ := by
    calc ‖∫ t in -T..T, fKernel Φ x h (xy (-1 / 8) t)‖ ≤ ∫ t in -T..T, M * height t ^ (-(5 / 4 : ℝ)) :=
          intervalIntegral.norm_integral_le_of_norm_le (by linarith)
            (Eventually.of_forall fun t _ => hb t) ((hint.const_mul M).intervalIntegrable)
      _ ≤ ∫ t, M * height t ^ (-(5 / 4 : ℝ)) := by
          rw [intervalIntegral.integral_of_le (by linarith)]
          exact setIntegral_le_integral (hint.const_mul M)
            (Eventually.of_forall fun t => mul_nonneg hM0 (Real.rpow_pos_of_pos (height_pos t) _).le)
      _ = M * I₀ := by rw [integral_const_mul]
  rw [verticalEdge, norm_div, norm_two_pi_complex, div_le_iff₀ Real.two_pi_pos]
  calc ‖∫ t in -T..T, fKernel Φ x h (xy (-1 / 8) t)‖ ≤ M * I₀ := hle
    _ = 32 * I₀ / (2 * Real.pi) * C * Real.sqrt h * (x + h) ^ (3 / 8 : ℝ) * (2 * Real.pi) := by
        rw [hM]; field_simp

/-- On a horizontal edge, `−⅛ ≤ Re s ≤ 2`, `|Im s| ≥ T ≥ 1`: `‖fKernel‖ ≤ ‖Φ‖ · 2 (x + h)³/T²`. -/
theorem norm_fKernel_horizontal_neg (Φ : ℂ → ℂ) {x h T : ℝ} (hx : 0 < x) (hh : 0 ≤ h) (hxh1 : 1 ≤ x + h)
    (hT : 1 ≤ T) {s : ℂ} (hs1 : -1 / 8 ≤ s.re) (hs2 : s.re ≤ 2) (hsT : T ≤ |s.im|) :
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

/-- **The horizontal edges** of `[−⅛, 2] × [−T, T]` where `‖Φ‖ ≤ B`: `≤ B · 2 (x + h)³/T²`. -/
theorem norm_horizontal_neg (Φ : ℂ → ℂ) {x h T B : ℝ} (hx : 0 < x) (hh : 0 ≤ h) (hxh1 : 1 ≤ x + h) (hT : 1 ≤ T)
    (hb : ∀ σ : ℝ, -1 / 8 ≤ σ → σ ≤ 2 → ‖Φ (σ + T * I)‖ ≤ B ∧ ‖Φ (σ - T * I)‖ ≤ B) :
    ‖horizontalEdge (fKernel Φ x h) (-T) (-1 / 8) 2 - horizontalEdge (fKernel Φ x h) T (-1 / 8) 2‖ ≤
      B * (2 * (x + h) ^ (3 : ℝ) / T ^ 2) := by
  set W : ℝ := B * (2 * (x + h) ^ (3 : ℝ) / T ^ 2) with hW
  have hone : ∀ y : ℝ, |y| = T → (∀ σ : ℝ, -1 / 8 ≤ σ → σ ≤ 2 → ‖Φ (xy σ y)‖ ≤ B) →
      ‖horizontalEdge (fKernel Φ x h) y (-1 / 8) 2‖ ≤ W / 2 := by
    intro y hy hby
    have hbound : ∀ σ ∈ Set.uIoc (-1 / 8 : ℝ) 2, ‖fKernel Φ x h (xy σ y)‖ ≤ W := by
      intro σ hσ
      rw [Set.uIoc_of_le (by norm_num)] at hσ
      have h1 := norm_fKernel_horizontal_neg Φ hx hh hxh1 hT (s := xy σ y) (by simp; linarith [hσ.1])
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
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 2 - -1 / 8)]
    nlinarith [Real.pi_gt_three]
  have hm := hone (-T) (by rw [abs_neg, abs_of_pos (by linarith)]) fun σ h1 h2 => by
    have e : xy σ (-T) = (σ : ℂ) - T * I := by simp [xy]; ring
    rw [e]; exact (hb σ h1 h2).2
  have hp := hone T (abs_of_pos (by linarith)) fun σ h1 h2 => (hb σ h1 h2).1
  calc _ ≤ ‖horizontalEdge (fKernel Φ x h) (-T) (-1 / 8) 2‖ + ‖horizontalEdge (fKernel Φ x h) T (-1 / 8) 2‖ :=
        norm_sub_le _ _
    _ ≤ W / 2 + W / 2 := add_le_add hm hp
    _ = W := by ring

/-- **`κ` is holomorphic off `{0, −1}`.** -/
theorem kappa_differentiableAt {s : ℂ} (h0 : s ≠ 0) (h1 : s ≠ -1) : DifferentiableAt ℂ κ s := by
  have hp : s + 1 ≠ 0 := fun h => h1 (eq_neg_of_add_eq_zero_left h)
  unfold κ
  fun_prop (disch := exact mul_ne_zero h0 hp)

/-- **Perron's integrand on `Re s = 2` is integrable** when the series converges absolutely at some `σ₀ < 2`. -/
theorem integrable_LSeries_factor_of' (a : ℕ → ℂ) {σ₀ : ℝ} (hσ₀ : σ₀ < 2) (ha : LSeriesSummable a σ₀) {y : ℝ}
    (hy : 0 < y) : Integrable fun t => LSeries a (line 2 t) * factor y (line 2 t) := by
  have ha2 : LSeriesSummable a 2 := LSeriesSummable.of_re_le_re (by simp; linarith) ha
  have hab : ∀ t : ℝ, LSeries.abscissaOfAbsConv a < ((line 2 t).re : EReal) := by
    intro t
    refine lt_of_le_of_lt ha.abscissaOfAbsConv_le ?_
    simp only [Complex.ofReal_re, line_re]
    exact_mod_cast hσ₀
  have hc : Continuous fun t => LSeries a (line 2 t) * factor y (line 2 t) :=
    continuous_iff_continuousAt.mpr fun t =>
      ((((LSeries_analyticOnNhd a) (line 2 t) (hab t)).continuousAt.mul
        (factor_diff hy (by rw [line_re]; norm_num)).continuousAt).comp
          (line_cont 2).continuousAt : _)
  refine ((factor_int hy (by norm_num : (11 : ℝ) / 20 ≤ 2)).norm.const_mul
    (∑' n, ‖LSeries.term a 2 n‖)).mono' hc.aestronglyMeasurable (Eventually.of_forall fun t => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (norm_LSeries_le_of a ha2 t) (norm_nonneg _)

end RH.WaveExplicit

end

#print axioms RH.WaveExplicit.norm_rieszDiff_le_neg
#print axioms RH.WaveExplicit.norm_kappa_rieszDiff_neg
#print axioms RH.WaveExplicit.norm_left_edge_neg
#print axioms RH.WaveExplicit.norm_horizontal_neg
#print axioms RH.WaveExplicit.kappa_differentiableAt
#print axioms RH.WaveExplicit.integrable_LSeries_factor_of'
