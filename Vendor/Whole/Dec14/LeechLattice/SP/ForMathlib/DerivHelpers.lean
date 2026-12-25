-- PORT: from the math.inc Sphere-Packing-Lean corpus, as ported to this pin on 2026-11-02, `intake/raw/plans_2026-11-02/sphere_packing_mathinc/port/SpherePacking/ForMathlib/DerivHelpers.lean`
-- (Lean v4.33.1 / Mathlib 0df444a there and here). Tom, 2026-12-24: "Viazovska packing", "Move it in".
-- PORT: every `-- PORT:` line below marks a change from that file; nothing else differs.
-- PORT: `module` dropped (the tree's Vendor files are not on the module system)
import Mathlib.Analysis.Calculus.Deriv.Mul  -- PORT: was `public import Mathlib.Analysis.Calculus.Deriv.Mul`
import Mathlib.Analysis.Complex.Exponential  -- PORT: was `public import Mathlib.Analysis.Complex.Exponential`
import Mathlib.Analysis.Complex.RealDeriv  -- PORT: was `public import Mathlib.Analysis.Complex.RealDeriv`
import Mathlib.Analysis.SpecialFunctions.ExpDeriv  -- PORT: was `public import Mathlib.Analysis.SpecialFunctions.ExpDeriv`
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic  -- PORT: was `public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic`

namespace SPPort  -- PORT: every name of this file is under `SPPort` (no clash with OpenAI's sphere-packing file or the tree)


/-!
# Derivative helpers

This file collects small `HasDerivAt` and norm/inequality lemmas that get duplicated across the
project.
-/

namespace SpherePacking.ForMathlib

open scoped Complex _root_.Complex  -- PORT: also opens the root namespace (inside `SPPort` a bare name opens only `SPPort.<name>`)

/-- Derivative of `y ↦ (y : ℂ) * c` is the constant `c`. -/
lemma hasDerivAt_ofReal_mul_const (c : ℂ) (x : ℝ) :  -- PORT: dropped `public`
    HasDerivAt (fun y : ℝ ↦ (y : ℂ) * c) c x := by
  simpa using (hasDerivAt_mul_const (x := (x : ℂ)) c).comp_ofReal

/-- Derivative of `y ↦ exp((y : ℂ) * c)` is `exp((x : ℂ) * c) * c`. -/
lemma hasDerivAt_cexp_ofReal_mul_const (c : ℂ) (x : ℝ) :  -- PORT: dropped `public`
    HasDerivAt (fun y : ℝ ↦ Complex.exp ((y : ℂ) * c)) (Complex.exp ((x : ℂ) * c) * c) x := by
  simpa using (hasDerivAt_ofReal_mul_const c x).cexp

/-- Derivative of `y ↦ a * exp((y : ℂ) * c)`. -/
lemma hasDerivAt_mul_cexp_ofReal_mul_const (a c : ℂ) (x : ℝ) :  -- PORT: dropped `public`
    HasDerivAt (fun y : ℝ ↦ a * Complex.exp ((y : ℂ) * c))
      (c * (a * Complex.exp ((x : ℂ) * c))) x := by
  have h := (hasDerivAt_cexp_ofReal_mul_const c x).const_mul a
  simpa [mul_assoc, mul_left_comm, mul_comm] using h

/-- Derivative of `y ↦ (c ^ n) * (a * exp((y : ℂ) * c))`. -/
lemma hasDerivAt_pow_mul_mul_cexp_ofReal_mul_const (a c : ℂ) (n : ℕ) (x : ℝ) :  -- PORT: dropped `public`
    HasDerivAt (fun y : ℝ ↦ (c ^ n) * (a * Complex.exp ((y : ℂ) * c)))
      ((c ^ (n + 1)) * (a * Complex.exp ((x : ℂ) * c)))
      x := by
  simpa [pow_succ, mul_assoc] using
    (hasDerivAt_mul_cexp_ofReal_mul_const a c x).const_mul (c ^ n)

/-- If `x ∈ ball x₀ ε`, then `|x| ≤ |x₀| + ε`. -/
lemma abs_le_abs_add_of_mem_ball {x x₀ ε : ℝ} (hx : x ∈ Metric.ball x₀ ε) :  -- PORT: dropped `public`
    |x| ≤ |x₀| + ε := by
  have hdist : |x - x₀| ≤ ε := le_of_lt (by simpa [Metric.mem_ball, Real.dist_eq] using hx)
  have hx' : |x| ≤ |x₀| + |x - x₀| := by simpa [add_sub_cancel] using abs_add_le x₀ (x - x₀)
  exact hx'.trans (add_le_add_right hdist |x₀|)

/-- If `‖z‖ ≤ 2`, then `‖(π * I) * z‖ ≤ 2 * π`. -/
lemma norm_mul_pi_I_le_two_pi {z : ℂ} (hz : ‖z‖ ≤ 2) :  -- PORT: dropped `public`
    ‖((Real.pi : ℂ) * (Complex.I : ℂ)) * z‖ ≤ 2 * Real.pi := by
  simpa [mul_assoc, abs_of_nonneg Real.pi_pos.le, mul_comm] using
    mul_le_mul_of_nonneg_left hz Real.pi_pos.le

/-- If `‖z‖ ≤ B`, then `‖(-2) * z‖ ≤ 2 * B`. -/
lemma norm_neg_two_mul_le {z : ℂ} {B : ℝ} (hz : ‖z‖ ≤ B) :  -- PORT: dropped `public`
    ‖(-2 : ℂ) * z‖ ≤ 2 * B := by
  simpa [norm_mul, mul_assoc] using (mul_le_mul_of_nonneg_left hz (by positivity : (0 : ℝ) ≤ 2))

/--
Bound `‖exp((x : ℂ) * c)‖` when `x ∈ ball x₀ 1` and `‖c‖ ≤ B`, by `exp((|x₀| + 1) * B)`.
-/
lemma norm_cexp_ofReal_mul_le_exp_mul_of_norm_le {x x₀ : ℝ} {c : ℂ} {B : ℝ}  -- PORT: dropped `public`
    (hc : ‖c‖ ≤ B) (hx : x ∈ Metric.ball x₀ (1 : ℝ)) :
    ‖cexp ((x : ℂ) * c)‖ ≤ Real.exp ((|x₀| + 1) * B) := by
  have hxabs : |x| ≤ |x₀| + 1 := abs_le_abs_add_of_mem_ball hx
  have hre : ((x : ℂ) * c).re ≤ (|x₀| + 1) * B :=
    (Complex.re_le_norm _).trans <| by
      have : |x| * ‖c‖ ≤ (|x₀| + 1) * B := by gcongr
      simpa [norm_mul, Complex.norm_real, mul_assoc] using this
  simpa [Complex.norm_exp] using Real.exp_le_exp.2 hre

/-- Norm bound for an iterated sum of six terms. -/
lemma norm_add₆_le {E} [SeminormedAddCommGroup E] (a₁ a₂ a₃ a₄ a₅ a₆ : E) :  -- PORT: dropped `public`
    ‖(((((a₁ + a₂) + a₃) + a₄) + a₅) + a₆)‖ ≤
      ‖a₁‖ + ‖a₂‖ + ‖a₃‖ + ‖a₄‖ + ‖a₅‖ + ‖a₆‖ := by
  linarith [norm_add_le a₁ a₂, norm_add_le (a₁ + a₂) a₃, norm_add_le ((a₁ + a₂) + a₃) a₄,
    norm_add_le (((a₁ + a₂) + a₃) + a₄) a₅, norm_add_le ((((a₁ + a₂) + a₃) + a₄) + a₅) a₆]

/--
If `a ≤ a₁ + ... + a₆` and each `x * aᵢ` is bounded by `Cᵢ` (with `0 ≤ x`), then `x * a` is
bounded by `C₁ + ... + C₆`.
-/
lemma mul_le_add₆_of_le_add₆  -- PORT: dropped `public`
    {x a a₁ a₂ a₃ a₄ a₅ a₆ C₁ C₂ C₃ C₄ C₅ C₆ : ℝ}
    (hx : 0 ≤ x)
    (ha : a ≤ a₁ + a₂ + a₃ + a₄ + a₅ + a₆)
    (h1 : x * a₁ ≤ C₁) (h2 : x * a₂ ≤ C₂) (h3 : x * a₃ ≤ C₃)
    (h4 : x * a₄ ≤ C₄) (h5 : x * a₅ ≤ C₅) (h6 : x * a₆ ≤ C₆) :
    x * a ≤ C₁ + C₂ + C₃ + C₄ + C₅ + C₆ := by
  linarith [mul_le_mul_of_nonneg_left ha hx, h1, h2, h3, h4, h5, h6]

/-- If `0 ≤ a ≤ C * b` with `0 < b`, then `0 ≤ C`. -/
lemma nonneg_of_nonneg_le_mul {a b C : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (h : a ≤ C * b) :  -- PORT: dropped `public`
    0 ≤ C :=
  nonneg_of_mul_nonneg_left (ha.trans h) hb

end SpherePacking.ForMathlib

end SPPort  -- PORT: see the namespace line
