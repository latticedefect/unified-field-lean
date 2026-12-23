import Vendor.Whole.Dec22.HartnollAdelic.WaveSymSq
import Vendor.Whole.Dec22.HartnollAdelic.SymSqJoin

/-!
# The Rankin–Selberg integral of an odd Hecke wave is `ζ L(Sym²)/ζ(2σ)`

For every odd Hecke wave, with `C₁ ≠ 0` and `b` of `HeckeWave.symSq_bridge` (Hecke's recursion, `b(p) = λ_p/√p`),
`HeckeWave.rankin_symSq` gives:

* `b(n)` is real (`HeckeWave.lam_real`, `HeckeRec.im_eq_zero`);
* `∑ |b(n)|² n^{−w} = ζ(w) L(Sym² b, w)/ζ(2w)` for `Re w > 1`, with the Euler product `symSqL` converging there
  (`HeckeRec.sq_eq_zeta_of_summable`, on the convergence of `∑ |b(n)|² n^{−σ}` for `σ > 1` from `HeckeWave.symSq_bridge`);
* `2 ∫_tile |ψ|² E(·, σ) dμ = (2π)^{−σ} besselSq (s − ½) σ · 2|C₁|² ζ(σ) L(Sym² b, σ)/ζ(2σ)` for `σ > 1`.

On the proof path: this is the Rankin–Selberg unfolding of the wave against the Eisenstein series of its table, carried
to the symmetric square: the integral `HeckeWave.rankin_selberg` unfolds, as an Euler product on `σ > 1`.
-/

set_option autoImplicit false

namespace RH.BilliardBound

open MeasureTheory Set Real

open scoped ENNReal

/-- **The Rankin–Selberg integral of an odd Hecke wave is `ζ(σ) L(Sym², σ)/ζ(2σ)`.** There are `C₁ ≠ 0` and real `b` with
Hecke's recursion, `a_n(y) = C₁ b(n) √y K_{s−½}(2πny)` and `b(p) = λ_p/√p`, such that
`∑ |b(n)|² n^{−w} = ζ(w) L(Sym² b, w)/ζ(2w)` for `Re w > 1` and
`2 ∫_tile |ψ|² E(·, σ) dμ = (2π)^{−σ} besselSq (s − ½) σ · 2|C₁|² ζ(σ) L(Sym² b, σ)/ζ(2σ)` for `σ > 1`. -/
theorem HeckeWave.rankin_symSq {ψ : ℂ → ℂ} {s : ℂ} {lam : ℕ → ℂ} (h : HeckeWave ψ s lam) :
    ∃ (C₁ : ℂ) (b : ℕ → ℂ), C₁ ≠ 0 ∧ HeckeRec b ∧
      (∀ n : ℕ, 0 < n → ∀ y : ℝ, 0 < y → coeffLine ψ n y = C₁ * b n * prof (s - 1 / 2) (freq n) y) ∧
      (∀ p : ℕ, p.Prime → b p = lam p / (√(p : ℝ) : ℂ)) ∧ (∀ n : ℕ, (b n).im = 0) ∧
      (∀ w : ℂ, 1 < w.re →
        ∑' n : ℕ, ((‖b n‖ ^ 2 : ℝ) : ℂ) * (n : ℂ) ^ (-w) = riemannZeta w * symSqL b w / riemannZeta (2 * w)) ∧
      ∀ σ : ℝ, 1 < σ → 2 * ∫⁻ z in tile, ‖ψ z‖ₑ ^ 2 * eisW σ z =
        ENNReal.ofReal ((2 * π) ^ (-σ) * besselSq (s - 1 / 2) σ *
          (2 * ‖C₁‖ ^ 2 * (riemannZeta σ * symSqL b σ / riemannZeta (2 * σ)).re)) := by
  obtain ⟨C₁, b, hC1, hHR, hb0, hcoef, hbp, -, hsum, hint⟩ := h.symSq_bridge
  have hreal : ∀ n : ℕ, (b n).im = 0 := hHR.im_eq_zero hb0 fun p hp => by
    rw [hbp p hp]
    simp [Complex.div_ofReal_im, h.lam_real hp]
  have hsq : ∀ n : ℕ, ((‖b n‖ ^ 2 : ℝ) : ℂ) = b n ^ 2 := fun n => by
    have e : b n = ((b n).re : ℂ) := Complex.ext (by simp) (by simp [hreal n])
    rw [e, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    push_cast
    ring
  have hL : ∀ w : ℂ, 1 < w.re →
      ∑' n : ℕ, ((‖b n‖ ^ 2 : ℝ) : ℂ) * (n : ℂ) ^ (-w) = riemannZeta w * symSqL b w / riemannZeta (2 * w) := by
    intro w hw
    simp_rw [hsq]
    exact hHR.sq_eq_zeta_of_summable hb0 hw (hsum w.re hw)
  refine ⟨C₁, b, hC1, hHR, hcoef, hbp, hreal, hL, fun σ hσ => ?_⟩
  have hc : ((∑' n : ℕ, ‖b n‖ ^ 2 * (n : ℝ) ^ (-σ) : ℝ) : ℂ) =
      ∑' n : ℕ, ((‖b n‖ ^ 2 : ℝ) : ℂ) * (n : ℂ) ^ (-(σ : ℂ)) := by
    rw [Complex.ofReal_tsum]
    refine tsum_congr fun n => ?_
    rw [Complex.ofReal_mul, Complex.ofReal_cpow (Nat.cast_nonneg n), Complex.ofReal_neg, Complex.ofReal_natCast]
  have hre : ∑' n : ℕ, ‖b n‖ ^ 2 * (n : ℝ) ^ (-σ) = (riemannZeta σ * symSqL b σ / riemannZeta (2 * σ)).re := by
    rw [← hL σ (by simpa using hσ), ← hc, Complex.ofReal_re]
  rw [hint σ hσ, hre]

end RH.BilliardBound
