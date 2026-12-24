import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35OneCycle.PairTransfer
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35OneCycle.PairNorm

set_option autoImplicit false

open MeasureTheory StatementsV3 YMCentre.Toy2D YMIRBasin.ConcreteLink

namespace R35.Pair

variable {L : ℕ} [NeZero L] {β p : ℝ} {μ ν ρ : Fin 4}

/-- The scalar residual under the full Wilson law. Integrating the private
μ link leaves the entire neighboring density to power p under that law. -/
theorem wilson_scalar_exterior (hL : 2 ≤ L) (hβ : 0 < β) (hp : p = 3 ∨ p = 4)
    (x : LatticeSite L) (hμν : μ ≠ ν) (hμρ : μ ≠ ρ) :
    Integrable (fun U => |residual β x μ ν ρ U| ^ p *
      Real.exp (-wilsonAction 2 L β U)) (latticeHaar 2 L) ∧
    wilsonExpectation 2 L β (fun U => |residual β x μ ν ρ U| ^ p) ≤
      Real.exp (6 * β) / Zβ (6 * β) * wilsonLp1c β p ^ p *
        wilsonExpectation 2 L β (fun U => Face.density β x ρ ν U ^ p) := by
  have hp0 : 0 < p := by rcases hp with rfl | rfl <;> norm_num
  let f := wilsonFaceMagnitude β x μ ν
  let b := Face.density β x ρ ν
  have hb : Continuous b :=
    ((continuous_plaqWeight β).comp (plaquetteHolonomy_continuous x ρ ν)).div_const _
  have hc := (continuous_wilsonFaceMagnitude β x μ ν).rpow_const (fun _ => Or.inr hp0.le)
  have hd := hb.rpow_const (fun _ => Or.inr hp0.le)
  have hn (U : LatticeConfig 2 L) : 0 ≤ b U :=
    div_nonneg (plaqWeight_pos _ _).le (Zβ_pos β).le
  have he (U : LatticeConfig 2 L) :
      |residual β x μ ν ρ U| ^ p = f U ^ p * b U ^ p := by
    rw [residual_eq hL β x hμν hμρ, abs_mul, abs_of_nonneg (hn U),
      Real.mul_rpow (abs_nonneg _) (hn U)]
    rfl
  simp_rw [he]
  refine ⟨integrable_config_of_continuous ((hc.mul hd).mul
    (Real.continuous_exp.comp (wilsonAction_continuous 2 L β).neg)), ?_⟩
  let k := wilsonLp1c β p ^ p
  have hj : wilsonExpectation 2 L β (fun U => k * b U ^ p) =
      k * wilsonExpectation 2 L β (fun U => b U ^ p) := by
    simp_rw [wilsonExpectation, mul_assoc, integral_const_mul, mul_div_assoc]
  rw [mul_assoc, ← hj]
  refine wilson_link_exterior_le hL hβ.le x μ (hc.mul hd)
    (fun U => mul_nonneg (Real.rpow_nonneg (abs_nonneg _) p) (Real.rpow_nonneg (hn U) p))
    (continuous_const.mul hd) ?_ ?_
  · intro U g
    simp only [b, density_update β x hμν hμρ]
  · intro U
    have ht : (∫ g, f (linkUpdate U x μ g) ^ p ∂(sunHaar 2)) ≤ k := by
      let a := fun g => |plaqWeight β g / Zβ β - 1|
      have ha := link_moment_pow_le (f := a) hp0 (fun _ => abs_nonneg _)
        (wilson_plaquette_lp1c hβ hp).2
      exact (congrFun (Face.erase_plaquette hL x hμν (fun g => a g ^ p)).1 U).trans_le ha
    simp only [b, density_update β x hμν hμρ, integral_mul_const]
    exact mul_le_mul_of_nonneg_right ht (Real.rpow_nonneg (hn U) p)

/-- Refill the second private link too, paying one local density factor for
each link. No conditional independence under the Wilson law is required. -/
theorem wilson_scalar_moment (hL : 2 ≤ L) (hβ : 0 < β) (hp : p = 3 ∨ p = 4)
    (x : LatticeSite L) (hμν : μ ≠ ν) (hμρ : μ ≠ ρ) (hρν : ρ ≠ ν) :
    wilsonExpectation 2 L β (fun U => |residual β x μ ν ρ U| ^ p) ≤
      (Real.exp (6 * β) / Zβ (6 * β)) ^ 2 * wilsonLp1c β p ^ p *
        (1 + wilsonLp1c β p) ^ p := by
  have hp0 : 0 < p := by rcases hp with rfl | rfl <;> norm_num
  have ha : 0 ≤ wilsonLp1c β p := le_trans
    (Real.rpow_nonneg (integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _) _)
    (wilson_plaquette_lp1c hβ hp).2
  let D := Real.exp (6 * β) / Zβ (6 * β)
  have hD : 0 ≤ D := div_nonneg (Real.exp_pos _).le (Zβ_pos _).le
  have hc : Continuous (Face.density β x ρ ν) :=
    ((continuous_plaqWeight β).comp (plaquetteHolonomy_continuous x ρ ν)).div_const _
  have hb : wilsonExpectation 2 L β (fun U => Face.density β x ρ ν U ^ p) ≤
      D * (1 + wilsonLp1c β p) ^ p := by
    refine wilson_link_upper hL hβ.le x ρ (hc.rpow_const (fun _ => Or.inr hp0.le))
      (fun _ => Real.rpow_nonneg (div_nonneg (plaqWeight_pos _ _).le (Zβ_pos β).le) p) ?_
    intro U
    exact (congrFun (Face.erase_plaquette hL x hρν
      (fun V => (plaqWeight β V / Zβ β) ^ p)).1 U).trans_le (wilson_density_moment hβ hp)
  apply (wilson_scalar_exterior hL hβ hp x hμν hμρ).2.trans
  apply (mul_le_mul_of_nonneg_left hb (mul_nonneg hD (Real.rpow_nonneg ha p))).trans
  unfold D
  exact le_of_eq (by ring)

end R35.Pair
