import Vendor.Whole.Dec24.GravityLaw.GaussErgodic.Return
import Vendor.Whole.Dec24.GravityLaw.GaussErgodic.Eras
import Vendor.Whole.Dec24.GravityLaw.TwoDim.Area

/-!
# The classical billiard is ergodic

The Gauss map, the eras of `bkl` and the billiard flow on `RH.BilliardBound.table`, each with its invariant measure.

* `gauss_ergodic`, `gauss_mixing`, `gauss_decay`: the Gauss map is ergodic and mixing for `gaussMeasure`, with rate `5/6`
  on Lipschitz functions.
* `levy_orbit`, `levy_denominators`: Lévy's constants along almost every orbit.
* `era_frequency`: the Gauss–Kuzmin law for the lengths of the eras of almost every history of `bkl`.
* `billiardFlow_law`, `returnMap_conjugate`, `billiardFlow_ergodic`: the billiard flow is the motion given by the law of
  specular reflection for the half-plane metric; its return map to the wall `x = 0` is the two-sided epoch map; it is
  ergodic for Liouville measure.
* `liouville_univ`: Liouville measure of the table is `π²/3`, so the zero–one law is not about the zero measure.

On the path: it is the classical side of the billiard whose quantum side is the record's Hecke waves.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.GaussErgodic

open MeasureTheory Set Filter Topology RH.BilliardBound
open scoped ENNReal NNReal

/-- The directions at a point have total measure `2π`. -/
theorem angM_univ : angM univ = ENNReal.ofReal (2 * Real.pi) := by
  have hm : Measurable fun α : ℝ => Real.tan (α / 2) := by
    have : (fun α : ℝ => Real.tan (α / 2)) = fun α => Real.sin (α / 2) / Real.cos (α / 2) :=
      funext fun α => Real.tan_eq_sin_div_cos _
    rw [this]; fun_prop
  rw [← angle_measure, Measure.map_apply hm MeasurableSet.univ, preimage_univ, Measure.restrict_apply MeasurableSet.univ,
    univ_inter, Real.volume_Ioo]
  congr 1; ring

/-- **Liouville measure of the billiard's phase space is `π²/3`**: the area `π/6` of the table times `2π`. -/
theorem liouville_univ : liouville univ = ENNReal.ofReal (Real.pi ^ 2 / 3) := by
  have e : ({s : BState | s.1 ∈ table} : Set BState) = table ×ˢ univ := by ext s; simp
  rw [liouville, Measure.restrict_apply MeasurableSet.univ, univ_inter, e, liouvilleAll, Measure.prod_prod, angM_univ,
    withDensity_apply _ measurableSet_table]
  have h : ∫⁻ z in table, ENNReal.ofReal (1 / z.2 ^ 2) = ENNReal.ofReal (Real.pi / 6) := by
    rw [← TwoDim.lintegral_table_density]
    refine lintegral_congr fun q => ?_
    rw [ENNReal.ofReal, ENNReal.coe_inj]
    apply NNReal.coe_injective
    rw [Real.coe_toNNReal _ (by positivity)]
    push_cast
    rw [Real.norm_eq_abs, div_pow, one_pow, sq_abs]
  rw [h, ← ENNReal.ofReal_mul (by positivity)]
  congr 1; ring

instance : IsFiniteMeasure liouville := ⟨by rw [liouville_univ]; exact ENNReal.ofReal_lt_top⟩

theorem liouville_ne_zero : liouville ≠ 0 := by
  intro h
  have h1 := liouville_univ
  rw [h] at h1
  have : 0 < Real.pi ^ 2 / 3 := by positivity
  exact (ENNReal.ofReal_pos.2 this).ne h1

/-- **The classical billiard is ergodic**: for almost every state of the table there is exactly one path through it with the
law `IsBilliardPath`, and it is `billiardFlow`; the flow is ergodic for Liouville measure, whose mass is `π²/3`; and its
return map to the wall `x = 0` is conjugate to the two-sided extension of `bkl`, itself ergodic for `da db/(b − a)²`. -/
theorem billiard_ergodic :
    (∀ᵐ z ∂liouville, ∀ γ : ℝ → BState, (IsBilliardPath γ ∧ γ 0 = z) ↔ γ = fun t => billiardFlow t z) ∧
    IsErgodicFlow billiardFlow liouville ∧ liouville univ = ENNReal.ofReal (Real.pi ^ 2 / 3) ∧
    (BijOn returnMap goodSec goodSec ∧ BijOn bklTwo goodEp goodEp ∧ BijOn secC goodSec goodEp ∧
      ∀ z ∈ goodSec, secC (returnMap z) = bklTwo (secC z)) ∧
    (∀ z, (bklTwo z).2 = bkl z.2) ∧ Ergodic bklTwo (pm.restrict epDom) := by
  refine ⟨?_, billiardFlow_ergodic, liouville_univ, returnMap_conjugate, bklTwo_snd, bklTwo_ergodic⟩
  filter_upwards [billiardFlow_law, billiardFlow_unique] with z hz hu γ
  refine ⟨fun h => hu γ h.1 h.2, ?_⟩
  rintro rfl
  exact hz

end RH.GravityLaw.GaussErgodic
