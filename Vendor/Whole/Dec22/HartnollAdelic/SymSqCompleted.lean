import Vendor.Whole.Dec22.HartnollAdelic.RankinTheta
import Vendor.Whole.Dec22.HartnollAdelic.WaveSymSqJoin

/-!
# The Rankin–Selberg integral is `ξ` times the completed symmetric square

For an odd Hecke wave, `ν = s − ½`, with `C₁`, `b` of `HeckeWave.rankin_symSq`:

* `gamma_besselSq`: `Γ_ℝ(2σ) (2π)^{−σ} ∫₀^∞ t^{σ−1}|K_ν(t)|² dt = Γ_ℝ(σ) Γ_ℝ(σ) Γ_ℝ(σ + 2ν) Γ_ℝ(σ − 2ν)/2` (`besselSq_eq`).
* `HeckeWave.rsR_eq_symSq`: the continued Rankin–Selberg integral `R` of `HeckeWave.rsR` is
  `R(σ) = (|C₁|²/2) ξ(σ) Λ(Sym², σ)` for `σ > 1`, with `Λ(Sym², s) = Γ_ℝ(s) Γ_ℝ(s + 2ν) Γ_ℝ(s − 2ν) L(Sym² b, s)`.
* `HeckeWave.symSq_completed`: so `Λ(Sym², s) := 2R(s)/(|C₁|² ξ(s))` continues `Γ_ℝ(s) Γ_ℝ(s + 2ν) Γ_ℝ(s − 2ν) L(Sym², s)`
  to `ℂ`, holomorphic off `0`, `1` and the zeros of `ξ`, with `Λ(Sym², 1 − s) = Λ(Sym², s)` and
  `Λ(Sym², s) → ‖ψ‖²_tile/|C₁|²` as `s → 1`.

On the proof path: the continuation of the Rankin–Selberg integral (`RankinTheta.lean`) and the Euler product of the
symmetric square (`WaveSymSq.lean`) are one function: the integral is `ξ(s)` times the completed `L(Sym², s)`. Its functional
equation and its value at `1`, the wave's mass on the table, come from the integral side.
-/

set_option autoImplicit false

namespace RH.BilliardBound

open Complex Real Filter Topology MeasureTheory Set

/-- `Γ_ℝ(s) Γ_ℝ(s + 2ν) Γ_ℝ(s − 2ν)`, the archimedean factor of the symmetric square of a wave with `ν = s − ½`. -/
noncomputable def gammaSym (ν s : ℂ) : ℂ := Gammaℝ s * Gammaℝ (s + 2 * ν) * Gammaℝ (s - 2 * ν)

/-- **The Gamma factors**: `Γ_ℝ(2σ) (2π)^{−σ} ∫₀^∞ t^{σ−1}|K_ν(t)|² dt = Γ_ℝ(σ) · Γ_ℝ(σ) Γ_ℝ(σ + 2ν) Γ_ℝ(σ − 2ν)/2` for
`Re ν = 0`, `σ > 0`. -/
theorem gamma_besselSq {ν : ℂ} (hν : ν.re = 0) {σ : ℝ} (hσ : 0 < σ) :
    Gammaℝ (2 * σ) * (((2 * π) ^ (-σ) : ℝ) : ℂ) * (besselSq ν σ : ℂ) = Gammaℝ σ * gammaSym ν σ / 2 := by
  obtain ⟨-, hB⟩ := besselSq_eq hν hσ
  have hc : (starRingEnd ℂ) ν = -ν := Complex.ext (by simp [hν]) (by simp)
  rw [hB, hc]
  have e1 : ((σ : ℂ) + ν + -ν) / 2 = (σ : ℂ) / 2 := by ring
  have e2 : ((σ : ℂ) + ν - -ν) / 2 = ((σ : ℂ) + 2 * ν) / 2 := by ring
  have e3 : ((σ : ℂ) - ν + -ν) / 2 = ((σ : ℂ) - 2 * ν) / 2 := by ring
  have e4 : ((σ : ℂ) - ν - -ν) / 2 = (σ : ℂ) / 2 := by ring
  have e5 : (2 * (σ : ℂ)) / 2 = σ := by ring
  rw [e1, e2, e3, e4]
  simp only [gammaSym, Gammaℝ_def]
  rw [e5]
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hΓ : Complex.Gamma σ ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by simpa using hσ)
  have h2π : (((2 * π) ^ (-σ) : ℝ) : ℂ) = (2 : ℂ) ^ (-(σ : ℂ)) * (π : ℂ) ^ (-(σ : ℂ)) := by
    rw [Complex.ofReal_cpow (by positivity), Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg (by norm_num)
      (by positivity)]
    push_cast
    ring_nf
  rw [h2π]
  have hpL : (π : ℂ) ^ (-(2 * (σ : ℂ)) / 2) * (π : ℂ) ^ (-(σ : ℂ)) = (π : ℂ) ^ (-(2 * (2 * (σ : ℂ))) / 2) := by
    rw [← Complex.cpow_add _ _ hπ]
    ring_nf
  have hpR : (π : ℂ) ^ (-(σ : ℂ) / 2) * (π : ℂ) ^ (-(σ : ℂ) / 2) * (π : ℂ) ^ (-((σ : ℂ) + 2 * ν) / 2) *
      (π : ℂ) ^ (-((σ : ℂ) - 2 * ν) / 2) = (π : ℂ) ^ (-(2 * (2 * (σ : ℂ))) / 2) := by
    rw [← Complex.cpow_add _ _ hπ, ← Complex.cpow_add _ _ hπ, ← Complex.cpow_add _ _ hπ]
    ring_nf
  have h2 : (2 : ℂ) ^ (-(σ : ℂ)) * (2 : ℂ) ^ ((σ : ℂ) - 1) = 2⁻¹ := by
    rw [← Complex.cpow_add _ _ two_ne_zero, show -(σ : ℂ) + ((σ : ℂ) - 1) = -1 by ring, Complex.cpow_neg_one]
  calc (π : ℂ) ^ (-(2 * (σ : ℂ)) / 2) * Complex.Gamma σ * ((2 : ℂ) ^ (-(σ : ℂ)) * (π : ℂ) ^ (-(σ : ℂ))) *
        ((2 : ℂ) ^ ((σ : ℂ) - 1) * (Complex.Gamma ((σ : ℂ) / 2) * Complex.Gamma (((σ : ℂ) + 2 * ν) / 2) *
          Complex.Gamma (((σ : ℂ) - 2 * ν) / 2) * Complex.Gamma ((σ : ℂ) / 2)) / Complex.Gamma σ)
      = ((π : ℂ) ^ (-(2 * (σ : ℂ)) / 2) * (π : ℂ) ^ (-(σ : ℂ))) *
          ((2 : ℂ) ^ (-(σ : ℂ)) * (2 : ℂ) ^ ((σ : ℂ) - 1)) *
          (Complex.Gamma ((σ : ℂ) / 2) * Complex.Gamma (((σ : ℂ) + 2 * ν) / 2) *
            Complex.Gamma (((σ : ℂ) - 2 * ν) / 2) * Complex.Gamma ((σ : ℂ) / 2)) *
          (Complex.Gamma σ / Complex.Gamma σ) := by ring
    _ = (π : ℂ) ^ (-(2 * (2 * (σ : ℂ))) / 2) * 2⁻¹ *
          (Complex.Gamma ((σ : ℂ) / 2) * Complex.Gamma (((σ : ℂ) + 2 * ν) / 2) *
            Complex.Gamma (((σ : ℂ) - 2 * ν) / 2) * Complex.Gamma ((σ : ℂ) / 2)) := by
        rw [hpL, h2, div_self hΓ, mul_one]
    _ = ((π : ℂ) ^ (-(σ : ℂ) / 2) * (π : ℂ) ^ (-(σ : ℂ) / 2) * (π : ℂ) ^ (-((σ : ℂ) + 2 * ν) / 2) *
          (π : ℂ) ^ (-((σ : ℂ) - 2 * ν) / 2)) * 2⁻¹ *
          (Complex.Gamma ((σ : ℂ) / 2) * Complex.Gamma (((σ : ℂ) + 2 * ν) / 2) *
            Complex.Gamma (((σ : ℂ) - 2 * ν) / 2) * Complex.Gamma ((σ : ℂ) / 2)) := by rw [hpR]
    _ = _ := by ring

/-- **The Rankin–Selberg integral is `ξ` times the completed symmetric square** on `σ > 1`:
`R(σ) = (|C₁|²/2) ξ(σ) Γ_ℝ(σ) Γ_ℝ(σ + 2ν) Γ_ℝ(σ − 2ν) L(Sym² b, σ)`, `ν = s − ½`. -/
theorem HeckeWave.rsR_eq_symSq {ψ : ℂ → ℂ} {s : ℂ} {lam : ℕ → ℂ} (h : HeckeWave ψ s lam) :
    ∃ (C₁ : ℂ) (b : ℕ → ℂ), C₁ ≠ 0 ∧ HeckeRec b ∧
      (∀ n : ℕ, 0 < n → ∀ y : ℝ, 0 < y → coeffLine ψ n y = C₁ * b n * prof (s - 1 / 2) (freq n) y) ∧
      (∀ p : ℕ, p.Prime → b p = lam p / (√(p : ℝ) : ℂ)) ∧ (∀ n : ℕ, (b n).im = 0) ∧
      ∀ σ : ℝ, 1 < σ → h.rsR σ =
        ((‖C₁‖ ^ 2 / 2 : ℝ) : ℂ) * completedRiemannZeta σ * gammaSym (s - 1 / 2) σ * symSqL b σ := by
  obtain ⟨C₁, b, hC1, hHR, hcoef, hbp, hreal, hL, hint⟩ := h.rankin_symSq
  refine ⟨C₁, b, hC1, hHR, hcoef, hbp, hreal, fun σ hσ => ?_⟩
  have hσ0 : (0 : ℝ) < σ := by linarith
  set S : ℝ := ∑' n : ℕ, ‖b n‖ ^ 2 * (n : ℝ) ^ (-σ) with hS
  have hS0 : 0 ≤ S := tsum_nonneg fun n => by positivity
  set A : ℂ := riemannZeta σ * symSqL b σ / riemannZeta (2 * σ) with hA
  have hSA : (S : ℂ) = A := by
    rw [hS, Complex.ofReal_tsum, hA, ← hL σ (by simpa using hσ)]
    refine tsum_congr fun n => ?_
    rw [Complex.ofReal_mul, Complex.ofReal_cpow (Nat.cast_nonneg n), Complex.ofReal_neg, Complex.ofReal_natCast]
  have hAre : A.re = S := by rw [← hSA, Complex.ofReal_re]
  have hν : (s - 1 / 2).re = 0 := by simp [h.half]
  have hint' := hint σ hσ
  rw [hAre] at hint'
  have hX0 : 0 ≤ (2 * π) ^ (-σ) * besselSq (s - 1 / 2) σ := mul_nonneg (by positivity) (besselSq_nonneg _ _)
  have hI : (∫⁻ z in tile, ‖ψ z‖ₑ ^ 2 * eisW σ z).toReal =
      (2 * π) ^ (-σ) * besselSq (s - 1 / 2) σ * ‖C₁‖ ^ 2 * S := by
    have hpos : 0 ≤ (2 * π) ^ (-σ) * besselSq (s - 1 / 2) σ * (2 * ‖C₁‖ ^ 2 * S) := by positivity
    have := congrArg ENNReal.toReal hint'
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hpos] at this
    simp only [ENNReal.toReal_ofNat] at this
    linarith
  rw [h.rsR_eq hσ, hI]
  have h2σ0 : (2 * (σ : ℂ)) ≠ 0 := by
    intro h0; have := congrArg Complex.re h0; simp at this; linarith
  have hσc0 : (σ : ℂ) ≠ 0 := by exact_mod_cast hσ0.ne'
  have hΓ2 : Gammaℝ (2 * σ) ≠ 0 := Gammaℝ_ne_zero_of_re_pos (by simp; linarith)
  have hΓ1 : Gammaℝ σ ≠ 0 := Gammaℝ_ne_zero_of_re_pos (by simpa using hσ0)
  have hζ2 : riemannZeta (2 * σ) ≠ 0 := riemannZeta_ne_zero_of_one_lt_re (by simp; linarith)
  have hξ2 : completedRiemannZeta (2 * σ) = Gammaℝ (2 * σ) * riemannZeta (2 * σ) := by
    rw [riemannZeta_def_of_ne_zero h2σ0, mul_div_cancel₀ _ hΓ2]
  have hζσ : riemannZeta σ = completedRiemannZeta σ / Gammaℝ σ := riemannZeta_def_of_ne_zero hσc0
  have hG := gamma_besselSq hν hσ0
  push_cast
  rw [hSA, hA, hξ2, hζσ]
  calc Gammaℝ (2 * ↑σ) * riemannZeta (2 * ↑σ) *
        ((((2 * π) ^ (-σ) : ℝ) : ℂ) * ↑(besselSq (s - 1 / 2) σ) * ↑‖C₁‖ ^ 2 *
          (completedRiemannZeta ↑σ / Gammaℝ ↑σ * symSqL b ↑σ / riemannZeta (2 * ↑σ)))
      = (Gammaℝ (2 * σ) * (((2 * π) ^ (-σ) : ℝ) : ℂ) * (besselSq (s - 1 / 2) σ : ℂ)) * ↑‖C₁‖ ^ 2 *
          completedRiemannZeta σ * symSqL b σ * (riemannZeta (2 * σ) / riemannZeta (2 * σ)) / Gammaℝ σ := by
        ring
    _ = (Gammaℝ σ * gammaSym (s - 1 / 2) σ / 2) * ↑‖C₁‖ ^ 2 * completedRiemannZeta σ * symSqL b σ / Gammaℝ σ := by
        rw [hG, div_self hζ2, mul_one]
    _ = _ := by
        field_simp

/-- `Λ(Sym², w) = 2R(w)/(|C₁|² ξ(w))`, the completed symmetric square of an odd Hecke wave, read off its continued
Rankin–Selberg integral `R` (`HeckeWave.rsR`). -/
noncomputable def HeckeWave.symSqΛ {ψ : ℂ → ℂ} {s : ℂ} {lam : ℕ → ℂ} (h : HeckeWave ψ s lam) (C₁ w : ℂ) : ℂ :=
  2 * h.rsR w / (((‖C₁‖ ^ 2 : ℝ) : ℂ) * completedRiemannZeta w)

/-- **The completed symmetric square of an odd Hecke wave**, `ν = s − ½`: `Λ(Sym², σ) = Γ_ℝ(σ) Γ_ℝ(σ + 2ν) Γ_ℝ(σ − 2ν)
L(Sym² b, σ)` for `σ > 1`; it is holomorphic off `0`, `1` and the zeros of `ξ`, with `Λ(Sym², 1 − w) = Λ(Sym², w)`, and
`Λ(Sym², w) → ‖ψ‖²_tile/|C₁|²` as `w → 1`. -/
theorem HeckeWave.symSq_completed {ψ : ℂ → ℂ} {s : ℂ} {lam : ℕ → ℂ} (h : HeckeWave ψ s lam) :
    ∃ (C₁ : ℂ) (b : ℕ → ℂ), C₁ ≠ 0 ∧ HeckeRec b ∧
      (∀ n : ℕ, 0 < n → ∀ y : ℝ, 0 < y → coeffLine ψ n y = C₁ * b n * prof (s - 1 / 2) (freq n) y) ∧
      (∀ p : ℕ, p.Prime → b p = lam p / (√(p : ℝ) : ℂ)) ∧ (∀ n : ℕ, (b n).im = 0) ∧
      (∀ σ : ℝ, 1 < σ → h.symSqΛ C₁ σ = gammaSym (s - 1 / 2) σ * symSqL b σ) ∧
      (∀ w : ℂ, h.symSqΛ C₁ (1 - w) = h.symSqΛ C₁ w) ∧
      (∀ w : ℂ, w ≠ 0 → w ≠ 1 → completedRiemannZeta w ≠ 0 → DifferentiableAt ℂ (h.symSqΛ C₁) w) ∧
      Tendsto (h.symSqΛ C₁) (𝓝[≠] 1) (𝓝 ((rsM ψ : ℂ) / ((‖C₁‖ ^ 2 : ℝ) : ℂ))) := by
  obtain ⟨C₁, b, hC1, hHR, hcoef, hbp, hreal, hR⟩ := h.rsR_eq_symSq
  have hc0 : ((‖C₁‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast pow_ne_zero 2 (norm_ne_zero_iff.2 hC1)
  refine ⟨C₁, b, hC1, hHR, hcoef, hbp, hreal, fun σ hσ => ?_, fun w => ?_, fun w hw0 hw1 hξ => ?_, ?_⟩
  · have hσ0 : (0 : ℝ) < σ := by linarith
    have hξ : completedRiemannZeta σ ≠ 0 := by
      have hζ := riemannZeta_ne_zero_of_one_lt_re (s := (σ : ℂ)) (by simpa using hσ)
      have hσc0 : (σ : ℂ) ≠ 0 := by exact_mod_cast hσ0.ne'
      rw [riemannZeta_def_of_ne_zero hσc0] at hζ
      exact fun h0 => hζ (by rw [h0, zero_div])
    rw [HeckeWave.symSqΛ, hR σ hσ]
    field_simp
    push_cast
    ring
  · rw [HeckeWave.symSqΛ, HeckeWave.symSqΛ, h.rsR_one_sub, completedRiemannZeta_one_sub]
  · exact ((differentiableAt_const _).mul (h.differentiableAt_rsR hw0 hw1)).div
      ((differentiableAt_const _).mul (differentiableAt_completedZeta hw0 hw1)) (mul_ne_zero hc0 hξ)
  · have hnum : Tendsto (fun w : ℂ => 2 * ((w - 1) * h.rsR w)) (𝓝[≠] 1) (𝓝 (2 * ((rsM ψ : ℂ) / 2))) :=
      h.rsR_residue_one.const_mul 2
    have hden : Tendsto (fun w : ℂ => ((‖C₁‖ ^ 2 : ℝ) : ℂ) * ((w - 1) * completedRiemannZeta w)) (𝓝[≠] 1)
        (𝓝 (((‖C₁‖ ^ 2 : ℝ) : ℂ) * 1)) := completedRiemannZeta_residue_one.const_mul _
    have hq := hnum.div hden (by simpa using hc0)
    have hlim : 2 * ((rsM ψ : ℂ) / 2) / (((‖C₁‖ ^ 2 : ℝ) : ℂ) * 1) = (rsM ψ : ℂ) / ((‖C₁‖ ^ 2 : ℝ) : ℂ) := by
      field_simp
    rw [hlim] at hq
    refine hq.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with w hw
    have hw1 : w - 1 ≠ 0 := sub_ne_zero.2 hw
    simp only [Pi.div_apply, HeckeWave.symSqΛ]
    rw [show 2 * ((w - 1) * h.rsR w) / (((‖C₁‖ ^ 2 : ℝ) : ℂ) * ((w - 1) * completedRiemannZeta w)) =
      (w - 1) * (2 * h.rsR w) / ((w - 1) * (((‖C₁‖ ^ 2 : ℝ) : ℂ) * completedRiemannZeta w)) by ring,
      mul_div_mul_left _ _ hw1]

end RH.BilliardBound
