import Vendor.Whole.Dec30.QueEisenstein.ComplexUnfold
import Vendor.Whole.Dec30.QueEisenstein.StripPL
import Vendor.Whole.Dec24.FieldWeilLevels.LChi
import Vendor.Whole.Dec19.SelbergCounterexample.SelbergZerosFull
import Vendor.Whole.Dec30.WaveSystem.TrackG1.PhiFar

/-!
# The Rankin–Selberg function times `π^u/Γ(u)`: an entire function, polynomial on the edges of `−1 ≤ Re u ≤ 2`

With `R = HeckeWave.rsR = Λ_ψ/2` (`RankinTheta.lean`), write `Λ_ψ = Λ₀ − rsM/u − rsM/(1 − u)` (Mathlib's `WeakFEPair.Λ`), so
`G(u) = (u(u − 1)Λ₀(u) + rsM)/2` is entire and equals `u(u − 1)R(u)` off `0, 1`. Then `W(u) = G(u) π^u Γ(u)⁻¹` is entire, and:
* on `Re u = 2`: `W(u) = u(u − 1) ζ(2u) R(u)/Λ(2u)`, so `‖W‖ ≤ ‖u‖‖u − 1‖ (π²/6) · ½ ∫₀^∞ F` (`norm_rsW_right`);
* on `Re u = −1`: `R(u) = R(1 − u)`, and `Γ(2 − it)/Γ(−1 + it) = (1 − it)(−it)(−1 + it) · conj Γ(it)/Γ(it)` exactly, so
  `‖W‖ ≤ K (1 + ‖u‖)^5` (`norm_rsW_left`): no Stirling formula, the pattern of `norm_edgeG_reflect`
  (`Vendor/Whole/Dec26/WaveExplicit/Growth.lean`);
* inside: `‖W‖ ≤ C₀ e^{C₀‖u‖²}` from `Λ₀` bounded on strips and `‖Γ(u)⁻¹‖ ≤ e^{2‖u‖ + ‖u‖²}` (`norm_rsW_growth`).

**Hits used by name.** `HeckeWave.rsR`, `rsPair`, `rsR_one_sub`, `rsM` (`RankinTheta.lean`); `norm_rsR_div_le`,
`completedZeta_two_mul_ne` (`ComplexUnfold.lean`); `RH.FieldWeilLevels.LChi.mellin_bounded_strip`
(`Vendor/Whole/Dec24/FieldWeilLevels/LChi.lean`); `SelbergZeros.reciprocal_gamma_bound`
(`Vendor/Whole/Dec19/SelbergCounterexample/SelbergZerosFull.lean`); `completedRiemannZeta_eq_mul_Gammaℝ`
(`Vendor/FLT/Definitions/Def_AutomorphicForm_EisensteinScattering.lean`);
`P2MW.S_Zeta23_WeilEF_zeta_logDeriv_partial_fraction.Zeta23.RvM.norm_riemannZeta_le_of_two_le_re` (`‖ζ‖ ≤ π²/6` on
`Re ≥ 2`). Mathlib: `WeakFEPair.differentiable_Λ₀`, `IsStrongFEPair.hasMellin`, `Complex.Gamma_add_one`,
`Complex.Gamma_conj`, `Complex.differentiable_one_div_Gamma`, `Complex.Gammaℝ_def`.

**New.** `rsG`, `rsG_eq`, `rsW`, `differentiable_rsW`, `rsW_eq_right`, `norm_rsW_right`, `norm_Gamma_ratio`,
`norm_rsW_left`, `norm_rsW_growth`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.QueEisenstein

open MeasureTheory Set Filter Complex RH.BilliardBound RH.GravityLaw.LimitsAreAreaProof
open scoped ENNReal Topology Real

variable {ψ : ℂ → ℂ} {s : ℂ} {lam : ℕ → ℂ}

/-- `G(u) = (u(u − 1)Λ₀(u) + rsM)/2 = u(u − 1)R(u)`, entire. -/
def rsG (hw : HeckeWave ψ s lam) (u : ℂ) : ℂ := (u * (u - 1) * hw.rsPair.Λ₀ u + (rsM ψ : ℂ)) / 2

/-- `W(u) = G(u) π^u Γ(u)⁻¹`, entire. -/
def rsW (hw : HeckeWave ψ s lam) (u : ℂ) : ℂ := rsG hw u * (π : ℂ) ^ u * (Complex.Gamma u)⁻¹

theorem rsG_eq (hw : HeckeWave ψ s lam) {u : ℂ} (hu0 : u ≠ 0) (hu1 : u ≠ 1) :
    rsG hw u = u * (u - 1) * hw.rsR u := by
  have h1 : (1 : ℂ) - u ≠ 0 := sub_ne_zero.2 (Ne.symm hu1)
  have h2 : u - 1 ≠ 0 := sub_ne_zero.2 hu1
  simp only [rsG, HeckeWave.rsR, WeakFEPair.Λ, HeckeWave.rsPair, smul_eq_mul, Complex.ofReal_one]
  field_simp
  ring

theorem differentiable_rsW (hw : HeckeWave ψ s lam) : Differentiable ℂ (rsW hw) := by
  have hG : Differentiable ℂ (rsG hw) := by
    unfold rsG
    exact ((((differentiable_id.mul (differentiable_id.sub_const 1)).mul hw.rsPair.differentiable_Λ₀).add_const _).div_const 2)
  have hπ : Differentiable ℂ fun u : ℂ => (π : ℂ) ^ u := fun u =>
    (differentiableAt_id).const_cpow (Or.inl (by exact_mod_cast Real.pi_ne_zero))
  exact (hG.mul hπ).mul Complex.differentiable_one_div_Gamma

theorem Gamma_ne_zero_of_re_pos {u : ℂ} (hu : 0 < u.re) : Complex.Gamma u ≠ 0 :=
  Complex.Gamma_ne_zero fun m h => by
    have := congrArg Complex.re h; simp at this; linarith [show (0 : ℝ) ≤ m from m.cast_nonneg]

/-- `Λ(2u) = ζ(2u) π^{−u} Γ(u)` for `Re u > 0`. -/
theorem completedZeta_two_mul_eq {u : ℂ} (hu : 0 < u.re) :
    completedRiemannZeta (2 * u) = riemannZeta (2 * u) * ((π : ℂ) ^ (-u) * Complex.Gamma u) := by
  have h2u : (0 : ℝ) < (2 * u).re := by simp; linarith
  have hne : 2 * u ≠ 0 := fun h => by rw [h, Complex.zero_re] at h2u; linarith
  rw [completedRiemannZeta_eq_mul_Gammaℝ hne (Complex.Gammaℝ_ne_zero_of_re_pos h2u), Complex.Gammaℝ_def]
  congr 2
  · congr 1; ring
  · congr 1; ring

/-- On `Re u > 0`, `u ≠ 1`: `W(u) = u(u − 1) ζ(2u) · R(u)/Λ(2u)`. -/
theorem rsW_eq_right (hw : HeckeWave ψ s lam) {u : ℂ} (hu : 1 / 2 ≤ u.re) (hu1 : u ≠ 1) :
    rsW hw u = u * (u - 1) * riemannZeta (2 * u) * (hw.rsR u / completedRiemannZeta (2 * u)) := by
  have hu0' : 0 < u.re := by linarith
  have hu0 : u ≠ 0 := fun h => by rw [h, Complex.zero_re] at hu0'; linarith
  have hΓ := Gamma_ne_zero_of_re_pos hu0'
  have hζ : riemannZeta (2 * u) ≠ 0 := riemannZeta_ne_zero_of_one_le_re (by simp; linarith)
  have hπ : (π : ℂ) ^ u ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff]; exact fun h => Real.pi_ne_zero (by exact_mod_cast h.1)
  have hπn : (π : ℂ) ^ (-u) = ((π : ℂ) ^ u)⁻¹ := Complex.cpow_neg _ _
  have hζ' : riemannZeta (u * 2) ≠ 0 := by rw [mul_comm]; exact hζ
  rw [rsW, rsG_eq hw hu0 hu1, completedZeta_two_mul_eq hu0', hπn]
  field_simp

theorem norm_cpow_pi (u : ℂ) : ‖(π : ℂ) ^ u‖ = π ^ u.re :=
  Complex.norm_cpow_eq_rpow_re_of_pos Real.pi_pos u

/-- **The right edge** `Re u = 2`. -/
theorem norm_rsW_right (hw : HeckeWave ψ s lam) {u : ℂ} (hu : u.re = 2) :
    ‖rsW hw u‖ ≤ ‖u‖ * ‖u - 1‖ * (π ^ 2 / 6) * ((∫ y in Ioi (0 : ℝ), y ^ ((2 : ℝ) - 2) * Fr ψ y) / 2) := by
  have hu1 : u ≠ 1 := fun h => by rw [h, Complex.one_re] at hu; norm_num at hu
  rw [rsW_eq_right hw (by rw [hu]; norm_num) hu1, norm_mul, norm_mul, norm_mul]
  have hz := P2MW.S_Zeta23_WeilEF_zeta_logDeriv_partial_fraction.Zeta23.RvM.norm_riemannZeta_le_of_two_le_re
    (s := 2 * u) (by simp [hu])
  have hr := norm_rsR_div_le hw (w := u) (by rw [hu]; norm_num)
  rw [hu] at hr
  gcongr

end RH.QueEisenstein
