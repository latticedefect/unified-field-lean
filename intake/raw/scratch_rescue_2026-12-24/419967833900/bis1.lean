import Mathlib
import Vendor.Whole.Dec18.TurokCmHartnollMp.E8HarmonicTheta
import Vendor.Whole.Dec14.AbsoluteShtuka.AbsoluteShtuka
import Vendor.Whole.Dec15.HurwitzShtuka.HurwitzShtuka

/-!
# The jitterbug on `E8` with a harmonic weight is the Hecke operator `T(p²)`
-/

namespace RH.E8Jitterbug

open RH.AbsoluteShtuka

/-! ## The roots of a Kneser neighbour -/

section Neighbour

variable {V : Type*} [AddCommGroup V] [Module ℚ V] {B : LinearMap.BilinForm ℚ V} (K : KneserData B)

theorem zsmul_cancel {x y : V} (h : (K.p : ℤ) • x = (K.p : ℤ) • y) : x = y := by
  rw [← Int.cast_smul_eq_zsmul ℚ, ← Int.cast_smul_eq_zsmul ℚ] at h
  exact smul_right_injective V (by exact_mod_cast K.p_ne_zero) h

/-- **The roots of a Kneser neighbour.** A vector `w` with `B(w, w) = 2` lies in the neighbour `L'` iff it is an old
root (`w ∈ L` with `B(w, v) ∈ pℤ`) or a new root: `w ∉ L` and `pw ∈ pL + ℤv`. -/
theorem mem_L'_root_iff {w : V} (hw : B w w = 2) :
    w ∈ K.L' ↔ (w ∈ K.L ∧ ∃ z : ℤ, B w K.v = K.p * z) ∨
      (w ∉ K.L ∧ ∃ m ∈ K.L, ∃ k : ℤ, (K.p : ℤ) • w = (K.p : ℤ) • m + k • K.v) := by
  constructor
  · intro hw'
    by_cases hL : w ∈ K.L
    · left
      have hM : w ∈ K.M := by rw [← K.inf_eq]; exact AddSubgroup.mem_inf.mpr ⟨hL, hw'⟩
      exact ⟨hL, hM.2⟩
    · right
      obtain ⟨m, hm, k, rfl⟩ := K.mem_L'_iff.mp hw'
      refine ⟨hL, m, K.M_le_L hm, k, ?_⟩
      rw [smul_add, smul_smul, K.zsmul_w]
  · rintro (⟨hL, z, hz⟩ | ⟨hL, m, hm, k, hk⟩)
    · exact K.M_le_L' ⟨hL, z, hz⟩
    · have hwk : w = m + k • K.w := by
        refine zsmul_cancel K ?_
        rw [hk, smul_add, smul_smul, K.zsmul_w]
      have hq : (K.p : ℚ) • w = (K.p : ℚ) • m + (k : ℚ) • K.v := by
        rw [hwk, KneserData.w, ← Int.cast_smul_eq_zsmul ℚ, smul_add, smul_smul, smul_smul,
          mul_comm (K.p : ℚ) (k : ℚ), mul_assoc, mul_inv_cancel₀ K.p_ne_zero, mul_one]
      obtain ⟨z1, hz1⟩ := K.even m hm
      obtain ⟨z0, hz0⟩ := K.hvv
      obtain ⟨z2, hz2⟩ := K.integral m hm K.v K.hv
      have hB := congrArg (fun x ↦ B x x) hq
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hw, hz1, hz2,
        hz0, K.symm K.v m] at hB
      have hp0 : (K.p : ℚ) ≠ 0 := K.p_ne_zero
      have hkey : ((k * z2 : ℤ) : ℚ) = ((K.p * (1 - z1 - k ^ 2 * z0) : ℤ) : ℚ) := by
        push_cast
        have : (K.p : ℚ) * (2 * (k * z2 - K.p * (1 - z1 - k ^ 2 * z0))) = 0 := by linear_combination -hB
        have h2 := (mul_eq_zero.mp this).resolve_left hp0
        linear_combination h2 / 2
      have hdiv : (K.p : ℤ) ∣ k * z2 := ⟨_, by exact_mod_cast hkey⟩
      rcases (Int.Prime.dvd_mul' K.hp hdiv) with ⟨j, hj⟩ | ⟨j, hj⟩
      · exact absurd (by rw [hwk, hj, K.zsmul_w]; exact K.L.add_mem hm (K.L.zsmul_mem K.hv j)) hL
      · have hmM : m ∈ K.M := ⟨hm, j, by rw [hz2, hj]; push_cast; ring⟩
        exact K.mem_L'_iff.mpr ⟨m, hmM, k, hwk.symm⟩

end Neighbour
end RH.E8Jitterbug
