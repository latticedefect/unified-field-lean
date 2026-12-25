import Vendor.Whole.Nov16.BlowupReader.WardLine
import Vendor.Whole.Dec24.RankCircuitsRH.VonKochConverse

/-!
# The prime number theorem with error `O(x/log² x)`, and the line `Re s = 1` without hypotheses

`RH.BlowupReader.Line.PNTError`, `∃ C, ∀ x ≥ 3, |θ(x) − x| ≤ C x/log² x`, was the one input of the Ward line
(`Vendor/Whole/Nov16/BlowupReader/WardLine.lean`). It is a theorem here (`pntError`), from
`RH.RankCircuitsRH.theta_effective` (OpenAI's effective prime number theorem `PNT.Effective`, read on Mathlib's
`Chebyshev.theta`, with its `RH ℚ` supplied by the root `RH.riemann_hypothesis`). The same input gives the sharp form
`|θ(x) − x| ≤ C √x (log x)²` for `x ≥ 2` (`theta_sharp`).

With `pntError` the theorems of the Ward line hold with no hypothesis: `prime_tail_bound`, `euler_bound_right`,
`euler_bound_line`, `euler_line_tendsto`, `corrected_line_tendsto`. With `RH.RankCircuitsRH.psiBound` so does
`RH.VonKoch.err0_le_of_psiBound` (`err0_le`), and the sharp one-sided bounds of the von Koch doors are read forwards
(`psi_sub_le`, `sub_psi_le`).
-/

set_option autoImplicit false

namespace RH.PrimeErrors

open Filter Topology Complex
open RH.BlowupReader.Line (partialDet PNTError)

/-- **The sharp prime number theorem for `θ`**: `|θ(x) − x| ≤ C √x (log x)²` for all `x ≥ 2`. It is
`RH.RankCircuitsRH.theta_effective` with `(1 + log x)² ≤ 9 (log x)²`, from `log 2 ≥ 1/2`. -/
theorem theta_sharp :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 2 ≤ x → |Chebyshev.theta x - x| ≤ C * Real.sqrt x * Real.log x ^ 2 := by
  obtain ⟨C, hC, hb⟩ := RH.RankCircuitsRH.theta_effective
  refine ⟨9 * C, by positivity, fun x hx => (hb x (by linarith)).trans ?_⟩
  have hL : 1 / 2 ≤ Real.log x :=
    le_trans (by linarith [Real.log_two_gt_d9]) (Real.log_le_log (by norm_num) hx)
  have h9 : (1 + Real.log x) ^ 2 ≤ 9 * Real.log x ^ 2 := by nlinarith
  calc C * Real.sqrt x * (1 + Real.log x) ^ 2 ≤ C * Real.sqrt x * (9 * Real.log x ^ 2) := by gcongr
    _ = 9 * C * Real.sqrt x * Real.log x ^ 2 := by ring

/-- `(1 + log x)⁴ ≤ 4096 √x` for `x ≥ 1`: the elementary comparison between the sharp error and `x/log² x`. -/
theorem one_add_log_pow_four_le {x : ℝ} (hx : 1 ≤ x) : (1 + Real.log x) ^ 4 ≤ 4096 * Real.sqrt x := by
  have hx0 : 0 < x := by linarith
  have hL : 0 ≤ Real.log x := Real.log_nonneg hx
  have h1 : 1 + Real.log x ≤ 8 * Real.exp (Real.log x / 8) := by
    linarith [Real.add_one_le_exp (Real.log x / 8)]
  have h2 : (8 * Real.exp (Real.log x / 8)) ^ 4 = 4096 * Real.sqrt x := by
    rw [mul_pow, ← Real.exp_nat_mul, Real.sqrt_eq_rpow, Real.rpow_def_of_pos hx0]
    norm_num
    ring_nf
  rw [← h2]
  exact pow_le_pow_left₀ (by linarith) h1 4

/-- **`PNTError` is a theorem**: `∃ C, ∀ x ≥ 3, |θ(x) − x| ≤ C x/log² x` (de la Vallée Poussin's error term). From
`RH.RankCircuitsRH.theta_effective`, `|θ(x) − x| ≤ C √x (1 + log x)²`, and `(1 + log x)⁴ ≤ 4096 √x`. -/
theorem pntError : PNTError := by
  obtain ⟨C, hC, hb⟩ := RH.RankCircuitsRH.theta_effective
  refine ⟨4096 * C, fun x hx => (hb x (by linarith)).trans ?_⟩
  have hL : 0 < Real.log x := Real.log_pos (by linarith)
  have h4 := one_add_log_pow_four_le (by linarith : (1 : ℝ) ≤ x)
  have hs : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt (by linarith)
  have hs0 : 0 ≤ Real.sqrt x := Real.sqrt_nonneg x
  rw [le_div_iff₀ (by positivity)]
  have hle : (1 + Real.log x) ^ 2 * Real.log x ^ 2 ≤ (1 + Real.log x) ^ 4 := by
    have : Real.log x ^ 2 ≤ (1 + Real.log x) ^ 2 := by nlinarith
    calc (1 + Real.log x) ^ 2 * Real.log x ^ 2 ≤ (1 + Real.log x) ^ 2 * (1 + Real.log x) ^ 2 := by gcongr
      _ = (1 + Real.log x) ^ 4 := by ring
  calc C * Real.sqrt x * (1 + Real.log x) ^ 2 * Real.log x ^ 2
      = C * Real.sqrt x * ((1 + Real.log x) ^ 2 * Real.log x ^ 2) := by ring
    _ ≤ C * Real.sqrt x * (4096 * Real.sqrt x) := by
        exact mul_le_mul_of_nonneg_left (hle.trans h4) (by positivity)
    _ = 4096 * C * (Real.sqrt x * Real.sqrt x) := by ring
    _ = 4096 * C * x := by rw [hs]

/-! ### The Ward line with no hypothesis -/

/-- The prime tail on the line `Re s = 1`: for `t ≠ 0` there is `K` with `‖∑_{P<p≤Q} p^{−s}‖ ≤ K/log P` for all
`3 ≤ P ≤ Q` and all `s` with `Im s = t`, `1 ≤ Re s ≤ 2`. `RH.BlowupReader.Line.prime_tail_bound` at `pntError`. -/
theorem prime_tail_bound {t : ℝ} (ht : t ≠ 0) :
    ∃ K : ℝ, ∀ s : ℂ, s.im = t → 1 ≤ s.re → s.re ≤ 2 → ∀ P Q : ℕ, 3 ≤ P → P ≤ Q →
      ‖∑ p ∈ (Finset.Ioc P Q).filter Nat.Prime, (p : ℂ) ^ (-s)‖ ≤ K * (Real.log P)⁻¹ :=
  RH.BlowupReader.Line.prime_tail_bound pntError ht

/-- The Euler product to the right of the line: for `t ≠ 0` there is `K` such that for `Im s = t`, `1 < Re s ≤ 2`,
`P ≥ 3` and `δ = K/log P + 1/P ≤ 1`, `‖ζ(s) ∏_{p≤P}(1 − p^{−s}) − 1‖ ≤ 2δ`.
`RH.BlowupReader.Line.euler_bound_right` at `pntError`. -/
theorem euler_bound_right {t : ℝ} (ht : t ≠ 0) :
    ∃ K : ℝ, ∀ s : ℂ, s.im = t → 1 < s.re → s.re ≤ 2 → ∀ P : ℕ, 3 ≤ P →
      K * (Real.log P)⁻¹ + (P : ℝ)⁻¹ ≤ 1 →
        ‖riemannZeta s * partialDet P s - 1‖ ≤ 2 * (K * (Real.log P)⁻¹ + (P : ℝ)⁻¹) :=
  RH.BlowupReader.Line.euler_bound_right pntError ht

/-- The Euler product on the line: for `t ≠ 0` there is `K` with
`‖ζ(1 + it) ∏_{p≤P}(1 − p^{−1−it}) − 1‖ ≤ 2δ` whenever `P ≥ 3` and `δ = K/log P + 1/P ≤ 1`.
`RH.BlowupReader.Line.euler_bound_line` at `pntError`. -/
theorem euler_bound_line {t : ℝ} (ht : t ≠ 0) :
    ∃ K : ℝ, ∀ P : ℕ, 3 ≤ P → K * (Real.log P)⁻¹ + (P : ℝ)⁻¹ ≤ 1 →
      ‖riemannZeta (1 + t * I) * partialDet P (1 + t * I) - 1‖ ≤ 2 * (K * (Real.log P)⁻¹ + (P : ℝ)⁻¹) :=
  RH.BlowupReader.Line.euler_bound_line pntError ht

/-- **The Euler product converges on the line `Re s = 1`:** `ζ(1 + it) ∏_{p≤P}(1 − p^{−1−it}) → 1` for `t ≠ 0`.
`RH.BlowupReader.Line.euler_line_tendsto` at `pntError`. -/
theorem euler_line_tendsto {t : ℝ} (ht : t ≠ 0) :
    Tendsto (fun P : ℕ => riemannZeta (1 + t * I) * partialDet P (1 + t * I)) atTop (𝓝 1) :=
  RH.BlowupReader.Line.euler_line_tendsto pntError ht

/-- **Ward convergence on the line, any correction:** for `t ≠ 0`, if `W P (1 + it) → 1` then
`ζ(1 + it) ∏_{p≤P}(1 − p^{−1−it}) W P (1 + it) → 1`. `RH.BlowupReader.Line.corrected_line_tendsto` at `pntError`. -/
theorem corrected_line_tendsto {t : ℝ} (ht : t ≠ 0) (W : ℕ → ℂ → ℂ)
    (hW : Tendsto (fun P => W P (1 + t * I)) atTop (𝓝 1)) :
    Tendsto (fun P : ℕ => riemannZeta (1 + t * I) * partialDet P (1 + t * I) * W P (1 + t * I)) atTop (𝓝 1) :=
  RH.BlowupReader.Line.corrected_line_tendsto pntError ht W hW

/-! ### Von Koch's input, filled -/

/-- The sharp door's input: `ψ(x) − ⌊x⌋ ≤ C x^(½ + ε)` for all large `x`, for every `ε > 0`.
`RH.VonKoch.err0_le_of_psiBound` at `RH.RankCircuitsRH.psiBound`. -/
theorem err0_le : ∀ ε : ℝ, 0 < ε → ∃ C X0 : ℝ, ∀ x : ℝ, X0 ≤ x →
    1 * RH.OneSided.err0 x ≤ C * x ^ (1 / 2 + ε) :=
  RH.VonKoch.err0_le_of_psiBound RH.RankCircuitsRH.psiBound

/-- `|ψ(x) − x| ≤ C x^(½ + ε)` for all large `x`, for every `ε > 0`: `RH.RankCircuitsRH.psiBound` with
`(log x)² ≤ x^ε` (`RH.VonKoch.exists_log_sq_le_rpow`). -/
theorem abs_psi_sub_le : ∀ ε : ℝ, 0 < ε → ∃ C X0 : ℝ, ∀ x : ℝ, X0 ≤ x →
    |Chebyshev.psi x - x| ≤ C * x ^ (1 / 2 + ε) := by
  intro ε hε
  obtain ⟨C, X₀, hC⟩ := RH.RankCircuitsRH.psiBound
  obtain ⟨X₂, hX₂⟩ := RH.VonKoch.exists_log_sq_le_rpow hε
  refine ⟨|C|, max (max X₀ X₂) 1, fun x hx => ?_⟩
  have hx1 : 1 ≤ x := le_trans (le_max_right _ _) hx
  have hxX₀ : X₀ ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hxX₂ : X₂ ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  rw [← RH.VonKoch.sqrt_mul_rpow (by linarith : 0 < x)]
  calc |Chebyshev.psi x - x| ≤ C * Real.sqrt x * Real.log x ^ 2 := hC x hxX₀
    _ = C * (Real.sqrt x * Real.log x ^ 2) := by ring
    _ ≤ |C| * (Real.sqrt x * Real.log x ^ 2) := by gcongr; exact le_abs_self C
    _ ≤ |C| * (Real.sqrt x * x ^ ε) := by gcongr; exact hX₂ x hxX₂

/-- The input of `RH.VonKoch.riemannHypothesis_of_psi_sub_le`, read forwards: `ψ(x) − x ≤ C x^(½ + ε)`. -/
theorem psi_sub_le : ∀ ε : ℝ, 0 < ε → ∃ C X0 : ℝ, ∀ x : ℝ, X0 ≤ x → Chebyshev.psi x - x ≤ C * x ^ (1 / 2 + ε) :=
  fun ε hε => (abs_psi_sub_le ε hε).imp fun _ h => h.imp fun _ h x hx => (le_abs_self _).trans (h x hx)

/-- The input of `RH.VonKoch.riemannHypothesis_of_sub_psi_le`, read forwards: `x − ψ(x) ≤ C x^(½ + ε)`. -/
theorem sub_psi_le : ∀ ε : ℝ, 0 < ε → ∃ C X0 : ℝ, ∀ x : ℝ, X0 ≤ x → x - Chebyshev.psi x ≤ C * x ^ (1 / 2 + ε) :=
  fun ε hε => (abs_psi_sub_le ε hε).imp fun _ h => h.imp fun _ h x hx => by
    have := (abs_le.mp (h x hx)).1
    linarith

end RH.PrimeErrors

#print axioms RH.PrimeErrors.theta_sharp
#print axioms RH.PrimeErrors.pntError
#print axioms RH.PrimeErrors.prime_tail_bound
#print axioms RH.PrimeErrors.euler_bound_right
#print axioms RH.PrimeErrors.euler_bound_line
#print axioms RH.PrimeErrors.euler_line_tendsto
#print axioms RH.PrimeErrors.corrected_line_tendsto
#print axioms RH.PrimeErrors.err0_le
#print axioms RH.PrimeErrors.abs_psi_sub_le
#print axioms RH.PrimeErrors.psi_sub_le
#print axioms RH.PrimeErrors.sub_psi_le
