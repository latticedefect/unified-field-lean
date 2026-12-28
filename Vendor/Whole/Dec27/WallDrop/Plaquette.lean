import Vendor.Whole.Dec27.DefectClimb.TypicalFlat
import Vendor.Whole.Dec25.WeakCoupling.NextSpacing

/-!
# The mean plaquette of SU(2) at weak coupling, with the right power: `1 - (12 + log β)/β`

Tom, 2026-12-27: "Start the wall twist. Prove its drop at the fourth doubling; the full 4β count stays open".

`RH.SharedLink.meanPlaquette_ge` has `1 - 8/√β`. The nearly flat fields of `RH.DefectClimb.cube_typical` (Dec27) count the volume with `log β` and no power of `β`; with Jensen's inequality this is a bound of the mean.

* `Z_typical`: the partition function of `(ℤ/L)⁴` is at least `exp (−L⁴ (72 + 6 log β))`, for `β ≥ 1`.
* **`mean_sharp`**: on every `L` the mean of `½tr` over a plaquette is at least `1 − (12 + log β)/β`.
* **`big_sharp`**: so the big plaquette of side `2ᵏ` has a mean of at least `1 − 4ᵏ (12 + log β)/β`: near one up to `k` of the size `½ log₂ (β/log β)`, where `NextSpacing` had `¼ log₂ β`.
* `rate_small`: `(12 + log β)/β ≤ 1/25000` for every `β ≥ 650000`, where OpenAI's family runs.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.WallDrop

open MeasureTheory Filter StatementsV3 YMCentre.Toy2D YMCentre.Twist YMCentre.Twist.ElectricRP RH.SharedLink Finset
open RH.FixedBox RH.OneBox
open RH.DefectClimb (ball_vol box_near twisted_near qr qr_pow one_le_qr)

attribute [-instance] Classical.decEq Classical.propDecidable
attribute [local instance 10000] instDecidableEqFin

variable {L : ℕ} [NeZero L] {β : ℝ}

/-- **The partition function by its nearly flat fields.** -/
theorem Z_typical (hβ : 1 ≤ β) : Real.exp (-((L : ℝ) ^ 4 * (72 + 6 * Real.log β))) ≤ wilsonPartitionFunction 2 L β := by
  have hβ0 : 0 ≤ β := by linarith
  have hp : twistedAction 0 (1 : LatticeConfig 2 L) = 0 := by
    unfold twistedAction sgnAction
    refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun μ _ => Finset.sum_eq_zero fun ν _ => ?_
    have h1 : plaquetteHolonomy (1 : LatticeConfig 2 L) x μ ν = 1 := by simp [plaquetteHolonomy]
    have h2 : twBit (0 : Tw) x μ ν = 0 := by unfold twBit; split_ifs <;> rfl
    rw [h1, h2]
    simp [rtr]
  have hw0 : 0 < qr β := by linarith [one_le_qr hβ]
  have hbr : β * (1 / qr β ^ 2) ^ 2 = 1 := by rw [div_pow, one_pow, ← pow_mul, (qr_pow hβ0).2]; field_simp
  obtain ⟨hBm, hBv⟩ := box_near (1 / qr β ^ 2) (1 : LatticeConfig 2 L)
  set B := {U : LatticeConfig 2 L | ∀ x μ, sz (((1 : LatticeConfig 2 L) x μ)⁻¹ * U x μ) ≤ 1 / qr β ^ 2} with hB
  have hi := RH.TwinObjects.integrable_weight L β 0
  rw [← boxZ_wilson, RH.YmChainJoins.boxZ_eq_twistedZ]
  calc Real.exp (-((L : ℝ) ^ 4 * (72 + 6 * Real.log β))) = Real.exp (-(6 + 3 / 2 * Real.log β)) ^ (4 * L ^ 4) * Real.exp (-(48 * (L : ℝ) ^ 4)) := by
        rw [← Real.exp_nat_mul, ← Real.exp_add]; push_cast; congr 1; ring
    _ ≤ (sunHaar 2).real (ball (1 / qr β ^ 2)) ^ (4 * L ^ 4) * Real.exp (-(48 * (L : ℝ) ^ 4)) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Real.exp_pos _).le (ball_vol hβ) _) (Real.exp_pos _).le
    _ = ∫ _U in B, Real.exp (-(48 * (L : ℝ) ^ 4)) ∂latticeHaar 2 L := by rw [setIntegral_const, smul_eq_mul, hBv]
    _ ≤ ∫ U in B, Real.exp (-(β * twistedAction 0 U)) ∂latticeHaar 2 L :=
        setIntegral_mono_on (integrable_const _).integrableOn hi.integrableOn hBm fun U hU => Real.exp_le_exp.2 (neg_le_neg (by
          calc β * twistedAction 0 U ≤ β * (48 * (L : ℝ) ^ 4 * (1 / qr β ^ 2) ^ 2) := mul_le_mul_of_nonneg_left (twisted_near hp hU) hβ0
            _ = 48 * (L : ℝ) ^ 4 * (β * (1 / qr β ^ 2) ^ 2) := by ring
            _ = _ := by rw [hbr, mul_one]))
    _ ≤ _ := setIntegral_le_integral hi (Eventually.of_forall fun U => (Real.exp_pos _).le)

lemma plaqSum_mean : ∫ U, plaqSum U ∂(wilsonLaw L β) = 6 * sites L * meanFull L β 0 0 1 := by
  have := wilsonLaw_prob (L := L) β
  unfold plaqSum
  have i1 : ∀ (y : LatticeSite L) (a b : Fin 4), Integrable (fun U : LatticeConfig 2 L => c0 (plaquetteHolonomy U y a b)) (wilsonLaw L β) := fun y a b =>
    cfg_integrable (continuous_c0.comp (plaquetteHolonomy_continuous y a b)) _
  have i2 : ∀ (y : LatticeSite L) (a : Fin 4), Integrable (fun U : LatticeConfig 2 L => ∑ b ∈ univ.filter (fun b : Fin 4 => a < b),
      c0 (plaquetteHolonomy U y a b)) (wilsonLaw L β) := fun y a => integrable_finsetSum _ fun b _ => i1 y a b
  have i3 : ∀ y : LatticeSite L, Integrable (fun U : LatticeConfig 2 L => ∑ a : Fin 4, ∑ b ∈ univ.filter (fun b : Fin 4 => a < b),
      c0 (plaquetteHolonomy U y a b)) (wilsonLaw L β) := fun y => integrable_finsetSum _ fun a _ => i2 y a
  have h2 : ∀ y : LatticeSite L, ∫ U, ∑ a : Fin 4, ∑ b ∈ univ.filter (fun b : Fin 4 => a < b), c0 (plaquetteHolonomy U y a b) ∂(wilsonLaw L β) =
      6 * meanFull L β 0 0 1 := fun y => by
    rw [integral_finsetSum _ fun a _ => i2 y a, ← pairs_const]
    refine sum_congr rfl fun a _ => ?_
    rw [integral_finsetSum _ fun b _ => i1 y a b]
    refine sum_congr rfl fun b hb => ?_
    have hab : a ≠ b := (mem_filter.mp hb).2.ne
    rw [← meanFull_eq β y hab]; rfl
  rw [integral_finsetSum _ fun y _ => i3 y]
  simp only [h2, sum_const, card_univ, nsmul_eq_mul, sites]; ring

/-- **The mean plaquette at weak coupling**, on every size of lattice: `1 − (12 + log β)/β`. -/
theorem mean_sharp (hβ : 1 ≤ β) : 1 - (12 + Real.log β) / β ≤ meanFull L β 0 0 1 := by
  have := wilsonLaw_prob (L := L) β
  have hβ0 : 0 < β := by linarith
  have hZ := wilsonPartitionFunction_pos 2 L β
  have hs : sites L = (L : ℝ) ^ 4 := by simp [sites, LatticeSite, ZMod.card]
  have hs0 := sites_pos (L := L)
  -- Jensen: the mean action is at most `-log Z`
  have j1 : Real.exp (∫ U, wilsonAction 2 L β U ∂(wilsonLaw L β)) ≤ 1 / wilsonPartitionFunction 2 L β := by
    have h := exp_mean_le (μ := wilsonLaw L β) (cfg_integrable (wilsonAction_continuous 2 L β) _)
      (cfg_integrable (Real.continuous_exp.comp (wilsonAction_continuous 2 L β)) _)
    refine h.trans (le_of_eq ?_)
    rw [wilsonLaw, integral_tilted]
    calc _ = ∫ _U, 1 / wilsonPartitionFunction 2 L β ∂(latticeHaar 2 L) := by
          congr 1; ext U; rw [smul_eq_mul, div_mul_eq_mul_div, ← Real.exp_add]; simp [wilsonPartitionFunction]
      _ = _ := by simp
  have k1 : ∫ U, wilsonAction 2 L β U ∂(wilsonLaw L β) = β * (6 * sites L * (1 - meanFull L β 0 0 1)) := by
    simp only [action_eq]
    rw [integral_const_mul, integral_sub (integrable_const _) (cfg_integrable continuous_plaqSum _), plaqSum_mean]
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]; ring
  have j2 : 1 / wilsonPartitionFunction 2 L β ≤ Real.exp ((L : ℝ) ^ 4 * (72 + 6 * Real.log β)) := by
    rw [div_le_iff₀ hZ]
    calc 1 = Real.exp ((L : ℝ) ^ 4 * (72 + 6 * Real.log β)) * Real.exp (-((L : ℝ) ^ 4 * (72 + 6 * Real.log β))) := by rw [← Real.exp_add]; simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (Z_typical hβ) (Real.exp_pos _).le
  have h := Real.exp_le_exp.1 (j1.trans j2)
  rw [k1, ← hs] at h
  have h2 : 6 * sites L * (β * (1 - meanFull L β 0 0 1)) ≤ 6 * sites L * (12 + Real.log β) := by linarith
  have h3 := le_of_mul_le_mul_left h2 (by positivity)
  have h4 : 1 - meanFull L β 0 0 1 ≤ (12 + Real.log β) / β := by rw [le_div_iff₀ hβ0]; linarith
  linarith

/-- **The big plaquette of side `2ᵏ`** has a mean of at least `1 − 4ᵏ (12 + log β)/β`, in size. -/
theorem big_sharp (hβ : 1 ≤ β) {k : ℕ} (hk : 2 ^ (k + 1) ∣ L) (x : LatticeSite L) {ρ σ : Fin 4} (hσ : σ ≠ ρ) :
    1 - 4 ^ k * ((12 + Real.log β) / β) ≤ |∫ U, c0 (bigB x ρ σ (2 ^ k) U) ∂(wilsonLaw L β)| := by
  have h1 := big_mean_ge (l := ⟨L, Nat.pos_of_ne_zero (NeZero.ne L)⟩) (β := β) hk x hσ
  refine le_trans ?_ h1
  have hm := mean_sharp (L := L) hβ
  have hb := one_add_mul_le_pow (a := |meanFull L β 0 0 1| - 1) (by linarith [abs_nonneg (meanFull L β 0 0 1)]) (4 ^ k)
  rw [add_sub_cancel] at hb
  refine le_trans ?_ hb
  have h4 : (0 : ℝ) ≤ 4 ^ k := by positivity
  have h5 := mul_le_mul_of_nonneg_left (hm.trans (le_abs_self _)) h4
  push_cast
  linarith

/-- Where OpenAI's family runs, `β ≥ 650000`, the rate is at most `1/25000`. -/
theorem rate_small (hβ : 650000 ≤ β) : (12 + Real.log β) / β ≤ 1 / 25000 := by
  have h0 : (0 : ℝ) < β := by linarith
  have h1 : Real.log 650000 ≤ 20 * (694 / 1000) := by
    have h2 : (650000 : ℝ) ≤ 2 ^ 20 := by norm_num
    calc Real.log 650000 ≤ Real.log (2 ^ 20) := Real.log_le_log (by norm_num) h2
      _ = 20 * Real.log 2 := by rw [Real.log_pow]; norm_num
      _ ≤ _ := by linarith [Real.log_two_lt_d9]
  have h3 : Real.log β ≤ Real.log 650000 + (β / 650000 - 1) := by
    have h4 := Real.log_le_sub_one_of_pos (show 0 < β / 650000 by positivity)
    rw [Real.log_div h0.ne' (by norm_num)] at h4
    linarith
  rw [div_le_iff₀ h0]
  linarith

end RH.WallDrop

end
