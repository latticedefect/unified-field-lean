import Vendor.Whole.Dec31.GLnSatoTate.Statement
import Vendor.Whole.Dec25.HurwitzGauge.WeightKernel

/-!
# `SU(N)` is a maximal compact subgroup of `SL(N, ℂ)`

* `suGL N`: `SU(N)` inside `GL(N, ℂ)`. **`isMaximalCompact_su`**: it is maximal among the compact subgroups of the matrices of determinant one.

Proof: an element `g` of a compact group that contains `SU(N)` is `U P` with `P = |g|` positive. The determinant of `U` is one, so `P` is in the group with all its powers; they are bounded, so `P = 1`.
-/

set_option autoImplicit false

noncomputable section

open Matrix Filter Topology
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace RH.GLnSatoTate

variable {N : ℕ}

/-- `SU(N)` as a subgroup of `GL(N, ℂ)`. -/
def suGL (N : ℕ) : Subgroup (GL (Fin N) ℂ) where
  carrier := {g | g.val ∈ specialUnitaryGroup (Fin N) ℂ}
  mul_mem' := fun {a b} ha hb => by
    show (a * b).val ∈ specialUnitaryGroup (Fin N) ℂ
    rw [Units.val_mul]; exact mul_mem (show a.val ∈ specialUnitaryGroup (Fin N) ℂ from ha) hb
  one_mem' := by
    show (1 : GL (Fin N) ℂ).val ∈ specialUnitaryGroup (Fin N) ℂ
    rw [Units.val_one]; exact one_mem _
  inv_mem' := fun {g} hg => by
    have hg : g.val ∈ specialUnitaryGroup (Fin N) ℂ := hg
    have h1 : (g⁻¹).val = star g.val := by
      have h2 : star g.val * g.val = 1 := (mem_unitaryGroup_iff').1 hg.1
      calc (g⁻¹).val = (star g.val * g.val) * (g⁻¹).val := by rw [h2, one_mul]
        _ = star g.val := by rw [mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one]
    show (g⁻¹).val ∈ specialUnitaryGroup (Fin N) ℂ
    rw [h1]; exact (star (⟨g.val, hg⟩ : specialUnitaryGroup (Fin N) ℂ)).2

theorem mem_suGL {g : GL (Fin N) ℂ} : g ∈ suGL N ↔ g.val ∈ specialUnitaryGroup (Fin N) ℂ := Iff.rfl

/-- The inclusion of `SU(N)`. -/
def toGL (N : ℕ) : specialUnitaryGroup (Fin N) ℂ →* GL (Fin N) ℂ where
  toFun U := ⟨U.1, star U.1, (mem_unitaryGroup_iff).1 U.2.1, (mem_unitaryGroup_iff').1 U.2.1⟩
  map_one' := Units.ext rfl
  map_mul' _ _ := Units.ext rfl

theorem continuous_toGL (N : ℕ) : Continuous (toGL N) :=
  Units.continuous_iff.2 ⟨continuous_subtype_val, continuous_star.comp continuous_subtype_val⟩

theorem toGL_mem (U : specialUnitaryGroup (Fin N) ℂ) : toGL N U ∈ suGL N := U.2

theorem range_toGL (N : ℕ) : (suGL N : Set (GL (Fin N) ℂ)) = Set.range (toGL N) := by
  ext g; exact ⟨fun h => ⟨⟨g.val, h⟩, Units.ext rfl⟩, by rintro ⟨U, rfl⟩; exact U.2⟩

theorem isCompact_suGL (N : ℕ) : IsCompact (suGL N : Set (GL (Fin N) ℂ)) := by
  rw [range_toGL]; exact isCompact_range (continuous_toGL N)

/-- A positive matrix whose powers stay bounded has norm at most one. -/
theorem norm_le_one_of_pow {P : Matrix (Fin N) (Fin N) ℂ} (hP : IsSelfAdjoint P) {M : ℝ} (h : ∀ k : ℕ, ‖P ^ k‖ ≤ M) : ‖P‖ ≤ 1 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt M hcon
  have h1 : ‖P‖ ^ k ≤ ‖P‖ ^ 2 ^ k := pow_le_pow_right₀ hcon.le Nat.lt_two_pow_self.le
  have h2 : ‖P ^ 2 ^ k‖ = ‖P‖ ^ 2 ^ k := by
    have := hP.nnnorm_pow_two_pow k
    exact congrArg NNReal.toReal this
  linarith [h (2 ^ k)]

/-- **`SU(N)` is maximal among the compact subgroups of `SL(N, ℂ)`.** -/
theorem isMaximalCompact_su (N : ℕ) : IsMaximalCompact {g : GL (Fin N) ℂ | g.val.det = 1} (suGL N) := by
  refine ⟨⟨fun g hg => (mem_specialUnitaryGroup_iff.1 (mem_suGL.1 hg)).2, isCompact_suGL N⟩, fun C hC hle g hg => ?_⟩
  obtain ⟨hdet, hcpt⟩ := hC
  set A := g.val with hA
  set P := CFC.abs A with hPd
  have hPP : P * P = star A * A := CFC.abs_mul_abs A
  have hP0 : 0 ≤ P := CFC.abs_nonneg A
  have hPs : IsSelfAdjoint P := hP0.isSelfAdjoint
  have hdA : A.det = 1 := hdet hg
  have hdP : P.det * P.det = 1 := by rw [← det_mul, hPP, det_mul, star_eq_conjTranspose, det_conjTranspose, hdA]; simp
  have hu : IsUnit P.det := IsUnit.of_mul_eq_one _ hdP
  have hd1 : P.det = 1 := by
    have h1 : 0 ≤ P.det := (nonneg_iff_posSemidef.1 hP0).det_nonneg
    rcases mul_self_eq_one_iff.1 hdP with h2 | h2
    · exact h2
    · rw [h2] at h1
      have := (Complex.le_def.1 h1).1
      norm_num at this
  set p : GL (Fin N) ℂ := GeneralLinearGroup.mk'' P hu with hp
  have hpv : p.val = P := rfl
  have hUval : (g * p⁻¹).val ∈ specialUnitaryGroup (Fin N) ℂ := by
    have hi : p.val * (p⁻¹).val = 1 := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    have hi' : (p⁻¹).val * p.val = 1 := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
    have hs : star (p⁻¹).val = (p⁻¹).val := by
      have h1 : star (p⁻¹).val * p.val = 1 := by
        have h2 := congrArg star hi
        rw [star_mul, star_one, hpv, hPs.star_eq] at h2
        exact h2
      calc star (p⁻¹).val = star (p⁻¹).val * (p.val * (p⁻¹).val) := by rw [hi, mul_one]
        _ = _ := by rw [← mul_assoc, h1, one_mul]
    refine mem_specialUnitaryGroup_iff.2 ⟨(mem_unitaryGroup_iff').2 ?_, ?_⟩
    · rw [Units.val_mul, star_mul, hs]
      calc (p⁻¹).val * star A * (A * (p⁻¹).val) = (p⁻¹).val * (star A * A) * (p⁻¹).val := by simp only [mul_assoc]
        _ = ((p⁻¹).val * p.val) * (p.val * (p⁻¹).val) := by rw [← hPP, ← hpv]; simp only [mul_assoc]
        _ = 1 := by rw [hi, hi', one_mul]
    · have h1 : (g * p⁻¹).val.det * p.val.det = 1 := by
        rw [← det_mul, ← Units.val_mul, inv_mul_cancel_right]; exact hdA
      rwa [hpv, hd1, mul_one] at h1
  have hpC : p ∈ C := by
    have h1 : (g * p⁻¹)⁻¹ * g ∈ C := C.mul_mem (C.inv_mem (hle hUval)) hg
    have h2 : (g * p⁻¹)⁻¹ * g = p := by group
    rwa [h2] at h1
  obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ c ∈ C, ‖c.val‖ ≤ M := by
    have h1 : Continuous fun c : GL (Fin N) ℂ => ‖c.val‖ := continuous_norm.comp Units.continuous_val
    obtain ⟨M, hM⟩ := (hcpt.image h1).bddAbove
    exact ⟨M, fun c hc => hM ⟨c, hc, rfl⟩⟩
  have hn1 : ‖P‖ ≤ 1 := norm_le_one_of_pow hPs (M := M) fun k => by
    have := hM _ (C.pow_mem hpC k); rwa [Units.val_pow_eq_pow_val] at this
  have hQs : IsSelfAdjoint (p⁻¹).val := by
    have hi : p.val * (p⁻¹).val = 1 := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    have h1 : star (p⁻¹).val * p.val = 1 := by
      have h2 := congrArg star hi
      rw [star_mul, star_one, hpv, hPs.star_eq] at h2
      exact h2
    show star (p⁻¹).val = (p⁻¹).val
    calc star (p⁻¹).val = star (p⁻¹).val * (p.val * (p⁻¹).val) := by rw [hi, mul_one]
      _ = _ := by rw [← mul_assoc, h1, one_mul]
  have hn2 : ‖(p⁻¹).val‖ ≤ 1 := norm_le_one_of_pow hQs (M := M) fun k => by
    have := hM _ (C.pow_mem (C.inv_mem hpC) k); rwa [Units.val_pow_eq_pow_val] at this
  have sq_le : ∀ T : Matrix (Fin N) (Fin N) ℂ, IsSelfAdjoint T → ‖T‖ ≤ 1 → T * T ≤ 1 := fun T hT h => by
    have h1 : star T * T ≤ algebraMap ℝ _ (‖T‖ ^ 2) := CStarAlgebra.star_mul_le_algebraMap_norm_sq
    rw [hT.star_eq] at h1
    refine h1.trans ?_
    rw [← map_one (algebraMap ℝ (Matrix (Fin N) (Fin N) ℂ))]
    exact algebraMap_mono _ (pow_le_one₀ (norm_nonneg _) h)
  have h1 := sq_le P hPs hn1
  have h2 : 1 ≤ P * P := by
    have h3 := star_left_conjugate_le_conjugate (sq_le _ hQs hn2) P
    rw [hPs.star_eq, mul_one] at h3
    have hi : P * (p⁻¹).val = 1 := by rw [← hpv, ← Units.val_mul, mul_inv_cancel, Units.val_one]
    have hi' : (p⁻¹).val * P = 1 := by rw [← hpv, ← Units.val_mul, inv_mul_cancel, Units.val_one]
    have e : P * ((p⁻¹).val * (p⁻¹).val) * P = 1 := by
      calc _ = (P * (p⁻¹).val) * ((p⁻¹).val * P) := by simp only [mul_assoc]
        _ = 1 := by rw [hi, hi', one_mul]
    rwa [e] at h3
  have h3 : star A * A = 1 := by rw [← hPP]; exact le_antisymm h1 h2
  exact mem_specialUnitaryGroup_iff.2 ⟨(mem_unitaryGroup_iff').2 h3, hdA⟩

end RH.GLnSatoTate

end

#print axioms RH.GLnSatoTate.isMaximalCompact_su
