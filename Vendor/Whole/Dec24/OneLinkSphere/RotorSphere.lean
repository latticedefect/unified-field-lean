import Vendor.Whole.Dec24.OneLinkSphere.OneLink
import Vendor.Whole.Dec23.RotorLeeYang.SU2Rotor

/-!
# The SU(2) spin chain on a cycle is the SU(2) sphere

`RH.RotorLeeYang.su2Z J h E` is the partition function of `SU(2)` spins on a finite set, coupled by
`J x y · ½ Re tr (U_x U_y⁻¹)`. On the cycle `ℤ/T` with the nearest-neighbour coupling `cycleJ T β` and no field it is the
cyclic integral of `T` one-link kernels, hence the sphere of `T` plaquettes.

* `su2Pair_cycleJ` (`T ≥ 3`): the pair energy is `∑ₜ β · ½ Re tr (U_t U_{t+1}⁻¹)`.
* `su2Z_cycle` (`T ≥ 3`): `su2Z (cycleJ T β) 0 E = genusZ β 0 (T − 1) 0`.
* `sphere_leeYang`: in a field `z c_x · ½ Re tr (U_x E⁻¹)` with `c ≥ 0`, every zero of the chain on the cycle has
  `Re z = 0`; at `z = 0` the chain is the sphere.
-/

set_option autoImplicit false

noncomputable section

namespace RH.OneLinkSphere

open MeasureTheory StatementsV3 YMCentre.Toy2D
open YMCentre.Compactified (halfReTr)
open RH.YangMillsTheta (genusZ)

/-- The nearest-neighbour coupling `β` on the cycle `ℤ/T`. -/
def cycleJ (T : ℕ) (β : ℝ) (x y : ZMod T) : ℝ := if y = x + 1 ∨ x = y + 1 then β else 0

theorem cycleJ_symm (T : ℕ) (β : ℝ) (x y : ZMod T) : cycleJ T β x y = cycleJ T β y x := by
  simp only [cycleJ, or_comm]

theorem cycleJ_nonneg (T : ℕ) {β : ℝ} (hβ : 0 ≤ β) (x y : ZMod T) : 0 ≤ cycleJ T β x y := by
  unfold cycleJ
  split_ifs
  · exact hβ
  · exact le_rfl

theorem one_ne_zero_of_three_le {T : ℕ} (hT : 3 ≤ T) : (1 : ZMod T) ≠ 0 := by
  intro h
  have h' : ((1 : ℕ) : ZMod T) = 0 := by exact_mod_cast h
  rw [ZMod.natCast_eq_zero_iff] at h'
  have := Nat.le_of_dvd one_pos h'
  omega

theorem two_ne_zero_of_three_le {T : ℕ} (hT : 3 ≤ T) : (2 : ZMod T) ≠ 0 := by
  intro h
  have h' : ((2 : ℕ) : ZMod T) = 0 := by exact_mod_cast h
  rw [ZMod.natCast_eq_zero_iff] at h'
  have := Nat.le_of_dvd two_pos h'
  omega

/-- For `T ≥ 3` a site of the cycle has the two neighbours `x + 1 ≠ x − 1`. -/
theorem sum_cycleJ {T : ℕ} [NeZero T] (hT : 3 ≤ T) (β : ℝ) (U : ZMod T → SUN 2) (x : ZMod T) :
    (∑ y, if x = y then 0 else cycleJ T β x y / 2 * halfReTr (U x * (U y)⁻¹)) =
      β / 2 * halfReTr (U x * (U (x + 1))⁻¹) + β / 2 * halfReTr (U x * (U (x - 1))⁻¹) := by
  have h1 := one_ne_zero_of_three_le hT
  have h2 := two_ne_zero_of_three_le hT
  have hne : x + 1 ≠ x - 1 := fun h => h2 (by linear_combination h)
  have hz : ∀ y, y ≠ x + 1 ∧ y ≠ x - 1 →
      (if x = y then 0 else cycleJ T β x y / 2 * halfReTr (U x * (U y)⁻¹)) = 0 := fun y hy => by
    have j : cycleJ T β x y = 0 :=
      if_neg fun h => h.elim (fun h' => hy.1 h') (fun h' => hy.2 (eq_sub_of_add_eq h'.symm))
    rw [j]
    split_ifs <;> simp
  rw [Fintype.sum_eq_add (x + 1) (x - 1) hne hz]
  have a1 : x ≠ x + 1 := fun h => h1 (by linear_combination -h)
  have a2 : x ≠ x - 1 := fun h => h1 (by linear_combination h)
  have j1 : cycleJ T β x (x + 1) = β := if_pos (Or.inl rfl)
  have j2 : cycleJ T β x (x - 1) = β := if_pos (Or.inr (sub_add_cancel x 1).symm)
  rw [if_neg a1, if_neg a2, j1, j2]

/-- **The pair energy of the chain on the cycle** (`T ≥ 3`): `∑ₜ β · ½ Re tr (U_t U_{t+1}⁻¹)`, each bond once. -/
theorem su2Pair_cycleJ {T : ℕ} [NeZero T] (hT : 3 ≤ T) (β : ℝ) (U : ZMod T → SUN 2) :
    RH.RotorLeeYang.su2Pair (cycleJ T β) U = ∑ t, β * halfReTr (U t * (U (t + 1))⁻¹) := by
  unfold RH.RotorLeeYang.su2Pair
  simp only [sum_cycleJ hT β U, Finset.sum_add_distrib]
  rw [← Equiv.sum_comp (Equiv.addRight (1 : ZMod T)) (fun x => β / 2 * halfReTr (U x * (U (x - 1))⁻¹))]
  simp only [Equiv.coe_addRight, add_sub_cancel_right]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [show U (t + 1) * (U t)⁻¹ = (U t * (U (t + 1))⁻¹)⁻¹ by group, halfReTr_inv]
  ring

/-- **The SU(2) spin chain on the cycle is the SU(2) sphere** (`T ≥ 3`, every `β`): `RH.RotorLeeYang.su2Z` with the
nearest-neighbour coupling `β` on `ℤ/T` and no field is `genusZ β 0 (T − 1) 0`, the closed surface of genus `0` with
`T` plaquettes. It joins `RH.RotorLeeYang.su2Z` (where `su2_leeYang` and `su2_decay` live) with
`RH.YangMillsTheta.genusZ`, through the trace of the one-link transfer operator (`cyclic_linkKer`). -/
theorem su2Z_cycle (β : ℝ) (T : ℕ) [NeZero T] (hT : 3 ≤ T) (E : SUN 2) :
    RH.RotorLeeYang.su2Z (V := ZMod T) (cycleJ T β) (fun _ => 0) E = ((genusZ β 0 (T - 1) 0 : ℝ) : ℂ) := by
  have h1 : RH.RotorLeeYang.su2Z (V := ZMod T) (cycleJ T β) (fun _ => 0) E =
      ∫ U : ZMod T → SUN 2, ((∏ t : ZMod T, linkKer β (U t, U (t + 1)) : ℝ) : ℂ) ∂(RH.RotorLeeYang.su2Haar (ZMod T)) := by
    unfold RH.RotorLeeYang.su2Z
    refine integral_congr_ae (ae_of_all _ fun U => ?_)
    simp only [zero_mul, Finset.sum_const_zero, add_zero]
    rw [su2Pair_cycleJ hT β U, ← Complex.ofReal_exp, Real.exp_sum]
    rfl
  rw [h1, integral_complex_ofReal]
  congr 1
  obtain ⟨n, rfl⟩ : ∃ n, T = n + 1 := ⟨T - 1, by omega⟩
  rw [Nat.add_sub_cancel, ← cyclic_linkKer β n]
  rfl

/-- **Lee–Yang for the chain on the cycle** (`β ≥ 0`, `c ≥ 0`): in the field `z c_x · ½ Re tr (U_x E⁻¹)` every zero of
`su2Z (cycleJ T β)` has `Re z = 0`. At `z = 0` this partition function is the sphere (`su2Z_cycle`); it applies
`RH.RotorLeeYang.su2_leeYang` to the coupling of the sphere. -/
theorem sphere_leeYang {T : ℕ} [NeZero T] {β : ℝ} (hβ : 0 ≤ β) {c : ZMod T → ℝ} (hc : ∀ x, 0 ≤ c x) (E : SUN 2)
    {z : ℂ} (h0 : RH.RotorLeeYang.su2Z (cycleJ T β) (fun x => z * c x) E = 0) : z.re = 0 :=
  RH.RotorLeeYang.su2_leeYang (cycleJ_symm T β) (cycleJ_nonneg T hβ) hc E h0

end RH.OneLinkSphere
