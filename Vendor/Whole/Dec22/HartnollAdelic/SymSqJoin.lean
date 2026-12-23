import Vendor.Whole.Dec22.HartnollAdelic.RankinAverage

/-!
# The Rankin–Selberg integral in the normalized coefficients

For an odd Hecke wave, the coefficients of `HeckeWave.coeff_numbers` (`a_n = C_n √y K_{s−½}(2π|n|y)` for `n ∈ ℤ`) and
of `HeckeWave.euler` (`a_n = C₁ b(n) √y K_{s−½}(2πny)` for `n ≥ 1`, `b(1) = 1`) agree:

* `coeff_eq_of_prof`, `coeff_neg_eq_of_prof`: `C_n = C₁ b(n)` and `C_{−n} = −C₁ b(n)` for `n ≥ 1` (`prof_ne_zero`);
* `HeckeWave.symSq_bridge`: so `∑_n |b(n)|² n^{−σ}` converges for every `σ > 1` (from `HeckeWave.rankin_average`), and
  `2 ∫_tile |ψ|² E(·, σ) dμ = (2π)^{−σ} (∫₀^∞ t^{σ−1}|K_{s−½}|² dt) · 2|C₁|² ∑_{n ≥ 1} |b(n)|² n^{−σ}` for `σ > 1`.

On the proof path: the right side is `2|C₁|²` times the Dirichlet series `∑ b(n)² n^{−σ}` that `WaveSymSq.lean` writes
as `ζ(σ) L(Sym² b, σ)/ζ(2σ)` for any `b` with Hecke's recursion; with the convergence here on `σ > 1`, that identity
carries the Rankin–Selberg integral to `L(Sym², σ)` on `σ > 1`.
-/

set_option autoImplicit false

namespace RH.BilliardBound

open MeasureTheory Set UpperHalfPlane Real

open scoped ENNReal MatrixGroups ContDiff

/-- Two coefficient formulas for the same function agree: `C_n = C₁ b(n)` for `n ≥ 1`. -/
theorem coeff_eq_of_prof {ψ : ℂ → ℂ} {s : ℂ} {C : ℤ → ℂ} {C₁ : ℂ} {b : ℕ → ℂ}
    (hC : ∀ n : ℤ, n ≠ 0 → ∀ y : ℝ, 0 < y → coeffLine ψ n y = C n * RH.BilliardBound.prof (s - 1 / 2) (freq n) y)
    (hb : ∀ n : ℕ, 0 < n → ∀ y : ℝ, 0 < y → coeffLine ψ n y = C₁ * b n * RH.BilliardBound.prof (s - 1 / 2) (freq n) y)
    {n : ℕ} (hn : 0 < n) : C n = C₁ * b n := by
  have hn' : (n : ℤ) ≠ 0 := by exact_mod_cast hn.ne'
  obtain ⟨y₀, hy₀, hP⟩ := prof_ne_zero (s - 1 / 2) (freq_pos hn')
  exact mul_right_cancel₀ hP ((hC n hn' y₀ hy₀).symm.trans (hb n hn y₀ hy₀))

/-- `C_{−n} = −C₁ b(n)` for `n ≥ 1`, the coefficients being odd. -/
theorem coeff_neg_eq_of_prof {ψ : ℂ → ℂ} {s : ℂ} {C : ℤ → ℂ} {C₁ : ℂ} {b : ℕ → ℂ}
    (hsm : ∀ n : ℕ, ContDiffOn ℝ n ψ upper) (hinv : ∀ (γ : SL(2, ℤ)) (z : ℍ), ψ (γ • z : ℍ) = ψ z)
    (hodd : ∀ z : ℍ, ψ (-(starRingEnd ℂ) (z : ℂ)) = -ψ z)
    (hC : ∀ n : ℤ, n ≠ 0 → ∀ y : ℝ, 0 < y → coeffLine ψ n y = C n * RH.BilliardBound.prof (s - 1 / 2) (freq n) y)
    (hb : ∀ n : ℕ, 0 < n → ∀ y : ℝ, 0 < y → coeffLine ψ n y = C₁ * b n * RH.BilliardBound.prof (s - 1 / 2) (freq n) y)
    {n : ℕ} (hn : 0 < n) : C (-(n : ℤ)) = -(C₁ * b n) := by
  have hn' : (n : ℤ) ≠ 0 := by exact_mod_cast hn.ne'
  have hfreq : freq (-(n : ℤ)) = freq n := by simp [freq]
  obtain ⟨y₀, hy₀, hP⟩ := prof_ne_zero (s - 1 / 2) (freq_pos hn')
  have e1 := hC (-(n : ℤ)) (neg_ne_zero.2 hn') y₀ hy₀
  rw [wave_coeff_odd hsm hinv hodd hy₀, hb n hn y₀ hy₀, hfreq] at e1
  apply mul_right_cancel₀ hP
  rw [← e1]
  ring

/-- **The Rankin–Selberg integral of an odd Hecke wave in its normalized coefficients**: with `HeckeWave.euler`'s
`C₁ ≠ 0` and `b` (Hecke's recursion, `b(0) = 0`, `b(p) = λ_p/√p`, `|b(n)| ≤ n³`), `∑_n |b(n)|² n^{−σ}` converges for every
`σ > 1` and
`2 ∫_tile |ψ|² E(·, σ) dμ = (2π)^{−σ} besselSq (s − ½) σ · 2|C₁|² ∑_n |b(n)|² n^{−σ}` there. -/
theorem HeckeWave.symSq_bridge {ψ : ℂ → ℂ} {s : ℂ} {lam : ℕ → ℂ} (h : HeckeWave ψ s lam) :
    ∃ (C₁ : ℂ) (b : ℕ → ℂ), C₁ ≠ 0 ∧ HeckeRec b ∧ b 0 = 0 ∧
      (∀ n : ℕ, 0 < n → ∀ y : ℝ, 0 < y →
        coeffLine ψ n y = C₁ * b n * RH.BilliardBound.prof (s - 1 / 2) (freq n) y) ∧
      (∀ p : ℕ, p.Prime → b p = lam p / (√(p : ℝ) : ℂ)) ∧ (∀ n : ℕ, 0 < n → ‖b n‖ ≤ (n : ℝ) ^ 3) ∧
      (∀ σ : ℝ, 1 < σ → Summable fun n : ℕ => ‖b n‖ ^ 2 * (n : ℝ) ^ (-σ)) ∧
      ∀ σ : ℝ, 1 < σ → 2 * ∫⁻ z in tile, ‖ψ z‖ₑ ^ 2 * eisW σ z =
        ENNReal.ofReal ((2 * π) ^ (-σ) * besselSq (s - 1 / 2) σ *
          (2 * ‖C₁‖ ^ 2 * ∑' n : ℕ, ‖b n‖ ^ 2 * (n : ℝ) ^ (-σ))) := by
  obtain ⟨C₁, b, hC1, hHR, hb0, hcoef, hbp, hbn, -⟩ := h.euler
  obtain ⟨C, hC, -, -, hsumC, -⟩ := h.rankin_average
  have hC1' : ‖C₁‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hC1)
  -- the terms over `ℤ` in terms of `b`
  have hgn : ∀ (σ : ℝ), 0 < σ → ∀ n : ℕ,
      ‖C n‖ ^ 2 * |((n : ℤ) : ℝ)| ^ (-σ) = ‖C₁‖ ^ 2 * (‖b n‖ ^ 2 * (n : ℝ) ^ (-σ)) := by
    intro σ hσ n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [Real.zero_rpow (neg_ne_zero.2 hσ.ne')]
    · rw [coeff_eq_of_prof hC hcoef hn, norm_mul, mul_pow, Int.cast_natCast, Nat.abs_cast]
      ring
  have hgneg : ∀ (σ : ℝ), 0 < σ → ∀ n : ℕ,
      ‖C (-(n : ℤ))‖ ^ 2 * |((-(n : ℤ) : ℤ) : ℝ)| ^ (-σ) = ‖C₁‖ ^ 2 * (‖b n‖ ^ 2 * (n : ℝ) ^ (-σ)) := by
    intro σ hσ n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [Real.zero_rpow (neg_ne_zero.2 hσ.ne')]
    · rw [coeff_neg_eq_of_prof h.smooth h.inv h.odd hC hcoef hn, norm_neg, norm_mul, mul_pow, Int.cast_neg,
        Int.cast_natCast, abs_neg, Nat.abs_cast]
      ring
  have hsumB : ∀ σ : ℝ, 1 < σ → Summable fun n : ℕ => ‖b n‖ ^ 2 * (n : ℝ) ^ (-σ) := by
    intro σ hσ
    have hσ0 : 0 < σ := by linarith
    have hg : Summable fun n : ℕ => ‖C₁‖ ^ 2 * (‖b n‖ ^ 2 * (n : ℝ) ^ (-σ)) :=
      ((hsumC σ hσ).comp_injective Nat.cast_injective).congr fun n => hgn σ hσ0 n
    exact (hg.mul_left (‖C₁‖ ^ 2)⁻¹).congr fun n => inv_mul_cancel_left₀ hC1' _
  refine ⟨C₁, b, hC1, hHR, hb0, hcoef, hbp, hbn, hsumB, fun σ hσ => ?_⟩
  have hσ0 : 0 < σ := by linarith
  rw [rankin_selberg_of_coeff h.smooth h.inv h.odd h.half hC hσ0]
  have e : ∀ n : ℤ, ‖C n‖ₑ ^ 2 * ENNReal.ofReal (|(n : ℝ)| ^ (-σ)) =
      ENNReal.ofReal (‖C n‖ ^ 2 * |(n : ℝ)| ^ (-σ)) := fun n => by
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_mul (by positivity)]
  simp only [e]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) (hsumC σ hσ),
    ← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg (by positivity) _) (besselSq_nonneg _ _))]
  congr 2
  have hpair := (hsumC σ hσ).hasSum.nat_add_neg
  have h2 : HasSum (fun n : ℕ => ‖C n‖ ^ 2 * |((n : ℤ) : ℝ)| ^ (-σ) +
      ‖C (-(n : ℤ))‖ ^ 2 * |((-(n : ℤ) : ℤ) : ℝ)| ^ (-σ))
      (2 * ‖C₁‖ ^ 2 * ∑' n : ℕ, ‖b n‖ ^ 2 * (n : ℝ) ^ (-σ)) := by
    refine ((hsumB σ hσ).hasSum.mul_left (2 * ‖C₁‖ ^ 2)).congr_fun fun n => ?_
    rw [hgn σ hσ0 n, hgneg σ hσ0 n]
    ring
  have hu := hpair.unique h2
  have h0 : ‖C 0‖ ^ 2 * |((0 : ℤ) : ℝ)| ^ (-σ) = 0 := by
    simp [Real.zero_rpow (neg_ne_zero.2 hσ0.ne')]
  rw [h0, add_zero] at hu
  exact hu

end RH.BilliardBound
