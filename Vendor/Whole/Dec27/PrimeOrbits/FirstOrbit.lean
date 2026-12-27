import Vendor.Whole.Dec27.PrimeOrbits.OrbitMass
import Vendor.Whole.Dec24.OneLinkSphere.QuarkLink
import Vendor.Whole.Dec24.CentreFlux.GaussVacuum
import Vendor.Whole.Dec24.CentreFlux.FluxDuality

/-!
# `SU(2)`: the lightest orbit has mass `-4 log (I₂/I₁)`

Spin `(N - 1)/2`. One link in the state `N` costs `E_N = -log ĉ_{N-1}`, `ĉ_k = I_{k+1}(β)/I_1(β)` (`YMCentre.Toy2D.cHat`). `N = 1` is the empty link; the first spin above it is `N = 2`, spin `½`, and it costs `E₂ = -log ĉ₁`.

* `wt β`: Wilson's weight of one link, normalised. **`one_su2`**: on functions of mean zero the step contracts by `ĉ₁`, from the tree's `linkKer_hasRatio_exact`; the top vector is the constant function (`integral_top_ne_zero`, `eq_smul_top`).
* `letter_su2`: the character of spin `½` is a letter with `u = ĉ₁`, from `act_linkKer_chiC`.
* `orbitMass β = -4 log ĉ₁ > 0`. **`first_orbit`**: every gauge invariant state of mean zero falls by at least `e^{-orbitMass}` a step, and the plaquette by exactly that, in every volume `L ≥ 4`.
* **`first_twist`**: every gauge invariant state that is odd under the centre flip falls by at least `e^{-L · E₂}`, and the straight line around the torus by exactly that.

These are the masses of the part of the step that turns the links (`steps`). The spatial plaquettes are not in it.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.PrimeOrbits

open MeasureTheory Function RH.PatchGap StatementsV3 YMCentre.Toy2D RH.OneLinkSphere
open RH.TransferOperator (L2 kerOp cls HasRatio SliceSite)

/-- Wilson's weight of one link, normalised to mean `1`. -/
def wt (β : ℝ) : C(SUN 2, ℝ) := ⟨fun g => plaqWeight β g / Zβ β, (continuous_plaqWeight β).div_const _⟩

theorem wt_apply (β : ℝ) (g : SUN 2) : wt β g = plaqWeight β g / Zβ β := rfl

theorem integral_wt (β : ℝ) : ∫ g, wt β g ∂sunHaar 2 = 1 := by
  simp only [wt_apply, integral_div]
  exact div_self (Zβ_pos β).ne'

theorem wt_inv (β : ℝ) (g : SUN 2) : wt β g⁻¹ = wt β g := by rw [wt_apply, wt_apply, plaqWeight_inv]

/-- A step of the weight is the one-link kernel. -/
theorem step_eq_act (β : ℝ) (φ : C(SUN 2, ℝ)) (x : SUN 2) : ∫ g, wt β g * φ (g * x) ∂sunHaar 2 = (Zβ β)⁻¹ * RH.TransferOperator.act (sunHaar 2) (linkKer β) φ x := by
  rw [RH.TransferOperator.act_apply, ← integral_const_mul, ← integral_mul_right_eq_self (μ := sunHaar 2) (fun y => (Zβ β)⁻¹ * (linkKer β (x, y) * φ y)) x]
  refine integral_congr_ae (Filter.Eventually.of_forall fun g => ?_)
  show plaqWeight β g / Zβ β * φ (g * x) = (Zβ β)⁻¹ * (plaqWeight β (x * (g * x)⁻¹) * φ (g * x))
  rw [show x * (g * x)⁻¹ = g⁻¹ by group, plaqWeight_inv]; ring

/-- **One link: nothing between the empty link and spin `½`.** -/
theorem one_su2 {β : ℝ} (hβ : 0 < β) : One (sunHaar 2) (wt β) (cHat β 1) := by
  intro φ h0
  have : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by norm_num⟩
  have hr := RH.TwoDTransfer.cHat_one_lt_one hβ
  have hr0 := cHat_pos hβ 1
  have hZ := Zβ_pos β
  obtain ⟨lam, Ω, hl, hΩ, hT, hf⟩ := linkKer_hasRatio_exact hβ
  have hs := RH.TransferOperator.kerOp_symm (sunHaar 2) (linkKer_symm β)
  have hle := RH.TransferOperator.norm_le_of_ratio hs hl hr.le hΩ hT hf
  set e := cls (sunHaar 2) (chiC 0) with he
  have hTe : kerOp (sunHaar 2) (linkKer β) e = Zβ β • e := by rw [he, kerOp_linkKer_chiC, kappa_zero, one_mul]
  have hie : ∀ v : L2 (sunHaar 2), inner ℝ e v = ∫ x, v x ∂sunHaar 2 := fun v => by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [RH.TransferOperator.cls_ae (sunHaar 2) (chiC 0)] with x hx
    rw [he, hx]
    show inner ℝ (chiK 0 x) (v x) = v x
    rw [chiK_zero]; simp
  have hne : inner ℝ e Ω ≠ 0 := by
    rw [hie]; exact RH.CentreFlux.integral_top_ne_zero (fun p => plaqWeight_pos β _) hle hΩ hT
  have hlam : lam = Zβ β := by
    have h1 : inner ℝ (kerOp (sunHaar 2) (linkKer β) e) Ω = inner ℝ e (kerOp (sunHaar 2) (linkKer β) Ω) := hs e Ω
    rw [hTe, hT, inner_smul_left, inner_smul_right] at h1
    exact (mul_right_cancel₀ hne (by simpa using h1)).symm
  have heΩ : e = inner ℝ Ω e • Ω := RH.CentreFlux.eq_smul_top hl hr hT hΩ hf (by rw [hTe, hlam])
  have ho : inner ℝ Ω (cls (sunHaar 2) φ) = 0 := by
    have h1 : inner ℝ e (cls (sunHaar 2) φ) = 0 := by
      rw [he, RH.TransferOperator.inner_cls]
      show ∫ x, chiK 0 x * φ x ∂sunHaar 2 = 0
      simpa only [chiK_zero, one_mul] using h0
    rw [heΩ, inner_smul_left] at h1
    refine (mul_eq_zero.1 h1).resolve_left fun h2 => hne ?_
    rw [heΩ, show inner ℝ Ω e = 0 by simpa using h2]; simp
  have hb := hf _ ho
  rw [← RH.TransferOperator.cls_act, hlam] at hb
  have hsq : ∀ θ : C(SUN 2, ℝ), ‖cls (sunHaar 2) θ‖ ^ 2 = ∫ x, θ x ^ 2 ∂sunHaar 2 := fun θ => by
    rw [← real_inner_self_eq_norm_sq, RH.TransferOperator.inner_cls]; simp only [sq]
  have hb2 := pow_le_pow_left₀ (norm_nonneg _) hb 2
  rw [mul_pow, mul_pow, hsq, hsq] at hb2
  simp only [step_eq_act, mul_pow]
  rw [integral_const_mul]
  calc (Zβ β)⁻¹ ^ 2 * ∫ x, RH.TransferOperator.act (sunHaar 2) (linkKer β) φ x ^ 2 ∂sunHaar 2 ≤ (Zβ β)⁻¹ ^ 2 * (cHat β 1 ^ 2 * Zβ β ^ 2 * ∫ x, φ x ^ 2 ∂sunHaar 2) := mul_le_mul_of_nonneg_left hb2 (sq_nonneg _)
    _ = cHat β 1 ^ 2 * ∫ x, φ x ^ 2 ∂sunHaar 2 := by field_simp

/-- **The character of spin `½` is a letter.** -/
theorem letter_su2 (β : ℝ) : Letter (sunHaar 2) (wt β) (chiC 1) (cHat β 1) := by
  have key : ∀ a b : SUN 2, ∫ g, wt β g * chiC 1 (a * g * b) ∂sunHaar 2 = cHat β 1 * chiC 1 (a * b) := fun a b => by
    have e : ∀ g, chiC 1 (a * g * b) = chiC 1 (g * (b * a)) := fun g => by
      show chiK 1 (a * g * b) = chiK 1 (g * (b * a))
      rw [mul_assoc, chiK_mul_comm, mul_assoc]
    simp only [e]
    rw [step_eq_act, act_linkKer_chiC, ContinuousMap.smul_apply, smul_eq_mul, kappa_eq_cHat openSU2CharacterStatements]
    show (Zβ β)⁻¹ * (cHat β 1 * Zβ β * chiK 1 (b * a)) = cHat β 1 * chiK 1 (a * b)
    rw [chiK_mul_comm 1 b a]
    have := (Zβ_pos β).ne'
    field_simp
  refine ⟨key, fun a b => ?_⟩
  rw [← key a b, ← integral_inv_eq_self (fun g => wt β g * chiC 1 (a * g * b)) (sunHaar 2)]
  simp only [wt_inv]

theorem chi_one : (chiC 1 : C(SUN 2, ℝ)) 1 ≠ 0 := by
  show chiK 1 1 ≠ 0
  simp [chiK, YMCentre.Compactified.halfReTr]

/-- The mass of the lightest orbit: four links of spin `½`. -/
def orbitMass (β : ℝ) : ℝ := -(4 * Real.log (cHat β 1))

theorem orbitMass_pos {β : ℝ} (hβ : 0 < β) : 0 < orbitMass β := by
  have := Real.log_neg (cHat_pos hβ 1) (RH.TwoDTransfer.cHat_one_lt_one hβ)
  unfold orbitMass; linarith

theorem exp_orbitMass {β : ℝ} (hβ : 0 < β) : Real.exp (-orbitMass β) = cHat β 1 ^ 4 := by
  rw [orbitMass, neg_neg, show (4 : ℝ) * Real.log (cHat β 1) = Real.log (cHat β 1 ^ 4) by rw [Real.log_pow]; norm_num, Real.exp_log (pow_pos (cHat_pos hβ 1) 4)]

variable {L : ℕ} [NeZero L]

/-- **The lightest orbit has a definite mass**, at every coupling and in every volume. -/
theorem first_orbit (hL : 4 ≤ L) {β : ℝ} (hβ : 0 < β) :
    0 < orbitMass β ∧
    (∀ f : C(Lk L → SUN 2, ℝ), GaugeInv f → ∫ z, f z ∂pr (sunHaar 2) (Lk L) = 0 → nrm (sunHaar 2) (steps (sunHaar 2) (wt β) Finset.univ.toList f) ≤ Real.exp (-orbitMass β) ^ 2 * nrm (sunHaar 2) f) ∧
    ∃ f : C(Lk L → SUN 2, ℝ), GaugeInv f ∧ ∫ z, f z ∂pr (sunHaar 2) (Lk L) = 0 ∧ 0 < nrm (sunHaar 2) f ∧ steps (sunHaar 2) (wt β) Finset.univ.toList f = Real.exp (-orbitMass β) • f := by
  have hr := RH.TwoDTransfer.cHat_one_lt_one hβ
  rw [exp_orbitMass hβ]
  refine ⟨orbitMass_pos hβ, fun f hg h0 => orbit_floor hL (integral_wt β) (cHat_pos hβ 1).le hr.le (one_su2 hβ) hg h0, _, plaq_loop (by omega) (integral_wt β) (letter_su2 β) hr.ne (chiK_conj 1) chi_one 0 (show (0 : Fin 3) ≠ 1 by decide)⟩

/-- **The lightest twisted orbit** has one link of spin `½` in every layer. -/
theorem first_twist {β : ℝ} (hβ : 0 < β) :
    (∀ f : C(Lk L → SUN 2, ℝ), GaugeInv f → (∀ z, f (flip RH.OneBox.negOne z) = -1 * f z) → nrm (sunHaar 2) (steps (sunHaar 2) (wt β) Finset.univ.toList f) ≤ (cHat β 1 ^ L) ^ 2 * nrm (sunHaar 2) f) ∧
    ∃ f : C(Lk L → SUN 2, ℝ), GaugeInv f ∧ (∀ z, f (flip RH.OneBox.negOne z) = -1 * f z) ∧ 0 < nrm (sunHaar 2) f ∧ steps (sunHaar 2) (wt β) Finset.univ.toList f = cHat β 1 ^ L • f := by
  have hr := RH.TwoDTransfer.cHat_one_lt_one hβ
  refine ⟨fun f hg hf => twist_floor (integral_wt β) (cHat_pos hβ 1).le hr.le (one_su2 hβ) RH.OneBox.negOne_central (by norm_num) hg hf, _, line_loop (integral_wt β) (letter_su2 β) (chiK_conj 1) chi_one fun g => ?_⟩
  show chiK 1 (RH.OneBox.negOne * g) = -1 * chiK 1 g
  have h : YMCentre.Compactified.halfReTr (RH.OneBox.negOne * g) = -YMCentre.Compactified.halfReTr g := by
    simp [YMCentre.Compactified.halfReTr, RH.OneBox.negOne, Matrix.trace_fin_two]; ring
  simp [chiK, h]

end RH.PrimeOrbits

end
