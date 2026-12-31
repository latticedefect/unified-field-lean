import Mathlib

/-!
# Phragmén–Lindelöf on a vertical strip with polynomial edge bounds

Alpöge's `v648205.w838313.w251896` (`Ports/AlpogeZeros/AlpogeZeros/P/M30782.lean`, used by
`Vendor/Whole/Dec26/WaveExplicit/Growth.lean`) asks for the polynomial bound on the whole half-plane right of the strip.
The Rankin–Selberg function times `π^u/Γ(u)` is not polynomially bounded there (it grows like `Γ(u)` as `Re u → ∞`), so
this module states the strip version: polynomial bounds on the two edges and order-two growth inside give the polynomial
bound inside. The proof follows Alpöge's: divide by `(s − a + 1)^N` and apply Mathlib's `PhragmenLindelof.vertical_strip`.

**Hits used by name.** The argument of `v648205.w838313.w251896` (its private helpers rewritten here); Mathlib:
`PhragmenLindelof.vertical_strip`, `DifferentiableOn.diffContOnCl`.

**New.** `one_le_norm_shift`, `one_add_norm_le`, `norm_shift_le`, `sq_le_exp`, **`pl_strip`**.
-/

set_option autoImplicit false

noncomputable section

namespace RH.QueEisenstein

open Complex Filter Asymptotics

theorem one_le_norm_shift {a : ℝ} {s : ℂ} (hs : a ≤ s.re) : 1 ≤ ‖s - (a : ℂ) + 1‖ := by
  have h1 : (s - (a : ℂ) + 1).re = s.re - a + 1 := by simp
  linarith [Complex.re_le_norm (s - (a : ℂ) + 1)]

theorem one_add_norm_le {a : ℝ} {s : ℂ} (hs : a ≤ s.re) : 1 + ‖s‖ ≤ (2 + |a - 1|) * ‖s - (a : ℂ) + 1‖ := by
  have h1 := one_le_norm_shift hs
  have h2 : ‖s‖ ≤ ‖s - (a : ℂ) + 1‖ + |a - 1| := by
    have e : s = (s - (a : ℂ) + 1) + ((a - 1 : ℝ) : ℂ) := by push_cast; ring
    calc ‖s‖ = ‖(s - (a : ℂ) + 1) + ((a - 1 : ℝ) : ℂ)‖ := congrArg norm e
      _ ≤ ‖s - (a : ℂ) + 1‖ + ‖((a - 1 : ℝ) : ℂ)‖ := norm_add_le _ _
      _ = _ := by rw [Complex.norm_real, Real.norm_eq_abs]
  have h3 : 0 ≤ |a - 1| := abs_nonneg _
  nlinarith [mul_nonneg h3 (sub_nonneg.2 h1)]

theorem norm_shift_le {a : ℝ} {s : ℂ} : ‖s - (a : ℂ) + 1‖ ≤ (1 + |a - 1|) * (1 + ‖s‖) := by
  have e : s - (a : ℂ) + 1 = s - ((a - 1 : ℝ) : ℂ) := by push_cast; ring
  rw [e]
  calc ‖s - ((a - 1 : ℝ) : ℂ)‖ ≤ ‖s‖ + |a - 1| := by
        refine (norm_sub_le _ _).trans ?_; rw [Complex.norm_real, Real.norm_eq_abs]
    _ ≤ (1 + |a - 1|) * (1 + ‖s‖) := by nlinarith [norm_nonneg s, abs_nonneg (a - 1)]

theorem sq_le_exp {c x : ℝ} (hc : 0 < c) (hx : 0 ≤ x) : x ^ 2 ≤ 2 / c ^ 2 * Real.exp (c * x) := by
  have h := Real.quadratic_le_exp_of_nonneg (mul_nonneg hc.le hx)
  have h2 : (c * x) ^ 2 / 2 ≤ Real.exp (c * x) := by nlinarith [mul_nonneg hc.le hx]
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  nlinarith [show (c * x) ^ 2 = c ^ 2 * x ^ 2 by ring]

/-- **Phragmén–Lindelöf on `a ≤ Re s ≤ b`**: an entire `F` of order two in the strip with `‖F‖ ≤ C (1 + ‖s‖)^N` on both edges
satisfies `‖F‖ ≤ C' (1 + ‖s‖)^N` in the strip. -/
theorem pl_strip {F : ℂ → ℂ} (hF : Differentiable ℂ F) {a b C₀ C : ℝ} {N : ℕ} (hab : a < b)
    (hgr : ∀ s : ℂ, a ≤ s.re → s.re ≤ b → ‖F s‖ ≤ C₀ * Real.exp (C₀ * ‖s‖ ^ 2))
    (ha : ∀ s : ℂ, s.re = a → ‖F s‖ ≤ C * (1 + ‖s‖) ^ N)
    (hb : ∀ s : ℂ, s.re = b → ‖F s‖ ≤ C * (1 + ‖s‖) ^ N) :
    ∃ C' : ℝ, ∀ s : ℂ, a ≤ s.re → s.re ≤ b → ‖F s‖ ≤ C' * (1 + ‖s‖) ^ N := by
  set G : ℂ → ℂ := fun s => F s / (s - (a : ℂ) + 1) ^ N with hG
  have hne : ∀ s : ℂ, a ≤ s.re → (s - (a : ℂ) + 1) ^ N ≠ 0 := fun s hs =>
    pow_ne_zero _ (norm_pos_iff.1 (by linarith [one_le_norm_shift hs]))
  have hGle : ∀ s : ℂ, a ≤ s.re → ‖G s‖ ≤ ‖F s‖ := fun s hs => by
    rw [hG, norm_div, norm_pow]
    exact div_le_self (norm_nonneg _) (one_le_pow₀ (one_le_norm_shift hs))
  have hedge : ∀ s : ℂ, a ≤ s.re → ‖F s‖ ≤ C * (1 + ‖s‖) ^ N → ‖G s‖ ≤ max C 0 * (2 + |a - 1|) ^ N := by
    intro s hs hFs
    have h1 := one_le_norm_shift hs
    rw [hG, norm_div, norm_pow, div_le_iff₀ (by positivity)]
    calc ‖F s‖ ≤ max C 0 * (1 + ‖s‖) ^ N :=
          hFs.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
      _ ≤ max C 0 * ((2 + |a - 1|) * ‖s - (a : ℂ) + 1‖) ^ N :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (one_add_norm_le hs) N) (le_max_right _ _)
      _ = _ := by rw [mul_pow]; ring
  have hdiff : DiffContOnCl ℂ G (Complex.re ⁻¹' Set.Ioo a b) := by
    refine DifferentiableOn.diffContOnCl fun z hz => ?_
    have hz' : a ≤ z.re := by
      have : closure (Complex.re ⁻¹' Set.Ioo a b) ⊆ {w : ℂ | a ≤ w.re} :=
        closure_minimal (fun w hw => hw.1.le) (isClosed_le continuous_const Complex.continuous_re)
      exact this hz
    exact ((hF z).div (by fun_prop) (hne z hz')).differentiableWithinAt
  set c : ℝ := Real.pi / (2 * (b - a)) with hc
  have hc0 : 0 < c := by have := Real.pi_pos; rw [hc]; exact div_pos this (by linarith)
  have hcl : c < Real.pi / (b - a) := by
    rw [hc, show Real.pi / (2 * (b - a)) = Real.pi / (b - a) / 2 by field_simp]
    exact half_lt_self (div_pos Real.pi_pos (by linarith))
  set M : ℝ := |a| + |b| with hM
  have hB : ∃ c' < Real.pi / (b - a), ∃ B, G =O[comap (_root_.abs ∘ Complex.im) atTop ⊓
      Filter.principal (Complex.re ⁻¹' Set.Ioo a b)] fun z => Real.exp (B * Real.exp (c' * |z.im|)) := by
    refine ⟨c, hcl, |C₀| * (2 * M ^ 2 + 2 * (2 / c ^ 2)), ?_⟩
    refine IsBigO.of_bound |C₀| ?_
    rw [eventually_inf_principal]
    refine Eventually.of_forall fun z hz => ?_
    have hza : a ≤ z.re := hz.1.le
    have hzb : z.re ≤ b := hz.2.le
    have hre : |z.re| ≤ M := by
      rw [hM, abs_le]; constructor <;> cases abs_cases a <;> cases abs_cases b <;> linarith
    have hn : ‖z‖ ^ 2 ≤ 2 * M ^ 2 + 2 * (2 / c ^ 2) * Real.exp (c * |z.im|) := by
      have h1 : ‖z‖ ≤ |z.re| + |z.im| := Complex.norm_le_abs_re_add_abs_im z
      have h2 := sq_le_exp hc0 (abs_nonneg z.im)
      have h3 : ‖z‖ ^ 2 ≤ (|z.re| + |z.im|) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      have h4 : (|z.re| + |z.im|) ^ 2 ≤ 2 * |z.re| ^ 2 + 2 * |z.im| ^ 2 := by
        nlinarith [sq_nonneg (|z.re| - |z.im|)]
      have h5 : |z.re| ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hre 2
      linarith
    have hE1 : 1 ≤ Real.exp (c * |z.im|) := Real.one_le_exp (by positivity)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    refine (hGle z hza).trans ((hgr z hza hzb).trans ?_)
    calc C₀ * Real.exp (C₀ * ‖z‖ ^ 2) ≤ |C₀| * Real.exp (|C₀| * ‖z‖ ^ 2) :=
          mul_le_mul (le_abs_self _) (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (le_abs_self _)
            (by positivity))) (Real.exp_pos _).le (abs_nonneg _)
      _ ≤ |C₀| * Real.exp (|C₀| * (2 * M ^ 2 + 2 * (2 / c ^ 2)) * Real.exp (c * |z.im|)) := by
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (abs_nonneg _)
          rw [mul_assoc]
          refine mul_le_mul_of_nonneg_left (hn.trans ?_) (abs_nonneg _)
          nlinarith [sq_nonneg M]
  have hbound : ∀ s : ℂ, a ≤ s.re → s.re ≤ b → ‖G s‖ ≤ max C 0 * (2 + |a - 1|) ^ N := fun s hsa hsb =>
    PhragmenLindelof.vertical_strip hdiff hB (fun z hz => hedge z hz.ge (ha z hz))
      (fun z hz => hedge z (by linarith) (hb z hz)) hsa hsb
  refine ⟨max C 0 * (2 + |a - 1|) ^ N * (1 + |a - 1|) ^ N, fun s hsa hsb => ?_⟩
  have hFs : F s = G s * (s - (a : ℂ) + 1) ^ N := (div_mul_cancel₀ _ (hne s hsa)).symm
  rw [hFs, norm_mul, norm_pow]
  calc ‖G s‖ * ‖s - (a : ℂ) + 1‖ ^ N
      ≤ (max C 0 * (2 + |a - 1|) ^ N) * ((1 + |a - 1|) * (1 + ‖s‖)) ^ N :=
        mul_le_mul (hbound s hsa hsb) (pow_le_pow_left₀ (norm_nonneg _) norm_shift_le N) (by positivity)
          (by positivity)
    _ = _ := by rw [mul_pow]; ring

end RH.QueEisenstein
