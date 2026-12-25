import Vendor.Whole.Dec25.SymSqEntire.Shimura.Interface

/-!
# The join of Shimura's integral, I: the value on `Re u > 4`

* `gamma_shimura`: `Γ_ℝ(4u) · 4 (8π)^{−u} · √π 2^{1−u} Γ(u+ν)Γ(u−ν)/Γ(u+½) = 4^{1−u} Γ_ℝ(2u)Γ_ℝ(2u+2ν)Γ_ℝ(2u−2ν)` for `Re u > 0`
  (the duplication formula).
* `folded_eis_eq`: for a family `Es(z, u)` equal to `ξ(4u) E(z, u)` on the upper half plane, the folded integral against `Es`
  is `ξ(4u)` times the folded integral against `E`.
* `folded_value`: from `ThetaMultiplier`, `Unfolding`, `ZeroMode`, `LocalFactors`: for every odd Hecke wave there are
  `C₁ ≠ 0` and `b` with `b(p) = λ_p/√p`, such that `ξ(4u) ∫ ψ(4z) θ̄ E(z,u) y^{1/2} dμ = C₁ 4^{1−u} gammaSym(ν, 2u) symSqL b (2u)`
  for `Re u > 4`, `ν = s − ½`.

**Used by name.** The objects and pieces of `Interface.lean` (this folder); `gammaSym`
(`Vendor/Whole/Dec22/HartnollAdelic/SymSqCompleted.lean:28`), `symSqL` (`WaveSymSq.lean:36`); Mathlib's
`Complex.Gamma_mul_Gamma_add_half`, `riemannZeta_def_of_ne_zero`, `riemannZeta_ne_zero_of_one_lt_re`.
**New.** The three statements. `gamma_shimura` and `folded_eis_eq` assume nothing; `folded_value` takes four of the
interface's pieces as hypotheses.
-/

set_option autoImplicit false

namespace RH.GravityLaw.SymSqEntireProof.Shimura

open Complex RH.BilliardBound RH.Bessel.ArchBessel MeasureTheory

/-- The Gamma factors of Shimura's integral are those of the symmetric square at `2u`. -/
theorem gamma_shimura (ν : ℂ) {u : ℂ} (hu : 0 < u.re) :
    Gammaℝ (4 * u) * (4 * (8 * (Real.pi : ℂ)) ^ (-u) *
      ((Real.sqrt Real.pi : ℂ) * (2 : ℂ) ^ (1 - u) * Complex.Gamma (u + ν) * Complex.Gamma (u - ν) /
        Complex.Gamma (u + 1 / 2))) = (4 : ℂ) ^ (1 - u) * gammaSym ν (2 * u) := by
  have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hΓ : Complex.Gamma (u + 1 / 2) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by simp; linarith)
  have hdup := Complex.Gamma_mul_Gamma_add_half u
  have e8 : (8 * (Real.pi : ℂ)) ^ (-u) = (8 : ℂ) ^ (-u) * (Real.pi : ℂ) ^ (-u) := by
    have := Complex.mul_cpow_ofReal_nonneg (a := 8) (b := Real.pi) (by norm_num) Real.pi_pos.le (-u)
    simpa using this
  have e4 : (4 : ℂ) ^ (-u) = (2 : ℂ) ^ (-u) * (2 : ℂ) ^ (-u) := by
    have := Complex.mul_cpow_ofReal_nonneg (a := 2) (b := 2) (by norm_num) (by norm_num) (-u)
    rw [show ((2 : ℝ) : ℂ) = 2 by norm_num] at this
    rw [← this]; norm_num
  have e8' : (8 : ℂ) ^ (-u) = (2 : ℂ) ^ (-u) * (4 : ℂ) ^ (-u) := by
    have := Complex.mul_cpow_ofReal_nonneg (a := 2) (b := 4) (by norm_num) (by norm_num) (-u)
    have h2 : ((2 : ℝ) : ℂ) = 2 := by norm_num
    have h4 : ((4 : ℝ) : ℂ) = 4 := by norm_num
    rw [h2, h4] at this
    rw [← this]; norm_num
  have e2 : (2 : ℂ) ^ (1 - u) = 2 * (2 : ℂ) ^ (-u) := by
    rw [sub_eq_add_neg, Complex.cpow_add _ _ two_ne_zero, Complex.cpow_one]
  have e22 : (2 : ℂ) ^ (1 - 2 * u) = 2 * ((2 : ℂ) ^ (-u) * (2 : ℂ) ^ (-u)) := by
    rw [show 1 - 2 * u = 1 + (-u + -u) by ring, Complex.cpow_add _ _ two_ne_zero, Complex.cpow_one,
      Complex.cpow_add _ _ two_ne_zero]
  have e41 : (4 : ℂ) ^ (1 - u) = 4 * (4 : ℂ) ^ (-u) := by
    rw [sub_eq_add_neg, Complex.cpow_add _ _ (by norm_num), Complex.cpow_one]
  have eπ : (Real.pi : ℂ) ^ (-(4 * u) / 2) * (Real.pi : ℂ) ^ (-u) =
      (Real.pi : ℂ) ^ (-(2 * u) / 2) * (Real.pi : ℂ) ^ (-(2 * u + 2 * ν) / 2) *
        (Real.pi : ℂ) ^ (-(2 * u - 2 * ν) / 2) := by
    rw [← Complex.cpow_add _ _ hπ, ← Complex.cpow_add _ _ hπ, ← Complex.cpow_add _ _ hπ]
    ring_nf
  simp only [gammaSym, Gammaℝ_def]
  rw [show 4 * u / 2 = 2 * u by ring, show 2 * u / 2 = u by ring, show (2 * u + 2 * ν) / 2 = u + ν by ring,
    show (2 * u - 2 * ν) / 2 = u - ν by ring, e8, e8', e41, e4, e2]
  rw [e22] at hdup
  set P := (2 : ℂ) ^ (-u)
  set q4 := (Real.pi : ℂ) ^ (-(4 * u) / 2)
  set q1 := (Real.pi : ℂ) ^ (-u)
  set a := (Real.pi : ℂ) ^ (-(2 * u) / 2)
  set b := (Real.pi : ℂ) ^ (-(2 * u + 2 * ν) / 2)
  set c := (Real.pi : ℂ) ^ (-(2 * u - 2 * ν) / 2)
  set r : ℂ := (Real.sqrt Real.pi : ℂ)
  set G2 := Complex.Gamma (2 * u)
  set G1 := Complex.Gamma u
  set Gh := Complex.Gamma (u + 1 / 2)
  set Gp := Complex.Gamma (u + ν)
  set Gm := Complex.Gamma (u - ν)
  rw [mul_div_assoc', mul_div_assoc', div_eq_iff hΓ]
  linear_combination (8 * P ^ 4 * r * G2 * Gp * Gm) * eπ - (4 * P ^ 2 * a * b * c * Gp * Gm) * hdup

theorem measurableSet_F4 : MeasurableSet (toC ⁻¹' F4) := by
  have hc : Continuous toC := by unfold toC; fun_prop
  have h1 : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
  have h2 : IsClosed {z : ℂ | |z.re| ≤ 1 / 2} := isClosed_le (by fun_prop) continuous_const
  have h3 : IsClosed {z : ℂ | 1 ≤ Complex.normSq (4 * z - 1)} :=
    isClosed_le continuous_const (Complex.continuous_normSq.comp (by fun_prop))
  have h4 : IsClosed {z : ℂ | 1 ≤ Complex.normSq (4 * z + 1)} :=
    isClosed_le continuous_const (Complex.continuous_normSq.comp (by fun_prop))
  exact hc.measurable (h1.measurableSet.inter (h2.measurableSet.inter (h3.measurableSet.inter h4.measurableSet)))

/-- A factor independent of `z` comes out of the folded integral. -/
theorem folded_eis_eq (ψ : ℂ → ℂ) {F E : ℂ → ℂ} {c : ℂ} (hF : ∀ z : ℂ, 0 < z.im → F z = c * E z) :
    foldedIntegral ψ F = c * foldedIntegral ψ E := by
  unfold foldedIntegral
  rw [← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_F4 fun p hp => ?_
  have hz : 0 < (toC p).im := hp.1
  simp only [shimuraIntegrand]
  rw [hF _ hz]
  ring

/-- **The value of Shimura's integral on `Re u > 4`**: `ξ(4u)` times the integral of `ψ(4z) θ̄(z) E(z, u) y^{1/2}` over
`Γ₀(4)\ℍ` is `C₁ 4^{1−u}` times the completed symmetric square at `2u`. -/
theorem folded_value (h1 : ThetaMultiplier) (h2 : Unfolding) (h3 : ZeroMode) (h4 : LocalFactors)
    {ψ : ℂ → ℂ} {s : ℂ} {lam : ℕ → ℂ} (h : HeckeWave ψ s lam) :
    ∃ (C₁ : ℂ) (b : ℕ → ℂ), C₁ ≠ 0 ∧ (∀ p : ℕ, p.Prime → b p = lam p / (√(p : ℝ) : ℂ)) ∧
      ∀ u : ℂ, 4 < u.re → completedRiemannZeta (4 * u) * foldedIntegral ψ (fun z => eisHalf z u) =
        C₁ * (4 : ℂ) ^ (1 - u) * (gammaSym (s - 1 / 2) (2 * u) * symSqL b (2 * u)) := by
  obtain ⟨C₁, b, hC1, hrec, hb0, hbp, hbn, hval⟩ := h3 ψ s lam h
  refine ⟨C₁, b, hC1, hbp, fun u hu => ?_⟩
  have hν : (s - 1 / 2).re = 0 := by simp [h.half]
  have hu0 : 0 < u.re := by linarith
  have h4u : (4 * u).re = 4 * u.re := by simp
  have hne : 4 * u ≠ 0 := fun h0 => by rw [h0] at h4u; simp at h4u; linarith
  have hζ : riemannZeta (4 * u) ≠ 0 := riemannZeta_ne_zero_of_one_lt_re (by rw [h4u]; linarith)
  have hΓ : Gammaℝ (4 * u) ≠ 0 := Gammaℝ_ne_zero_of_re_pos (by rw [h4u]; linarith)
  have hξ : completedRiemannZeta (4 * u) = Gammaℝ (4 * u) * riemannZeta (4 * u) := by
    rw [riemannZeta_def_of_ne_zero hne, mul_div_cancel₀ _ hΓ]
  have hser := h4.2.1 b hrec hb0 hbn (2 * u) (by simp; linarith)
  rw [h2 h1 ψ s lam h u (by linarith), hval u hu, hser, h4.1 _ u hν hu0, hξ,
    show 2 * (2 * u) = 4 * u by ring]
  have hG := gamma_shimura (s - 1 / 2) hu0
  calc _ = C₁ * (Gammaℝ (4 * u) * (4 * (8 * (Real.pi : ℂ)) ^ (-u) *
        ((Real.sqrt Real.pi : ℂ) * (2 : ℂ) ^ (1 - u) * Complex.Gamma (u + (s - 1 / 2)) *
          Complex.Gamma (u - (s - 1 / 2)) / Complex.Gamma (u + 1 / 2)))) * symSqL b (2 * u) *
        (riemannZeta (4 * u) / riemannZeta (4 * u)) := by ring
    _ = _ := by rw [hG, div_self hζ]; ring

end RH.GravityLaw.SymSqEntireProof.Shimura

#print axioms RH.GravityLaw.SymSqEntireProof.Shimura.gamma_shimura
#print axioms RH.GravityLaw.SymSqEntireProof.Shimura.folded_eis_eq
#print axioms RH.GravityLaw.SymSqEntireProof.Shimura.folded_value
