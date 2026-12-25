import Mathlib
import Vendor.Whole.Dec24.ThetaEveryRank.Instances

/-!
# The code lattices, at every length

Tom, 2026-12-25. Construction A of a Type II code of length `8l` (`RH.PlaneJoins.TypeII`) is an even unimodular lattice of `ℝ^{8l}`
(`evenUni_typeII`), and the theta function `thetaA` of `RH.PlaneJoins` is its `Theta` (`theta_typeII`). So `RH.PlaneJoins.thetaMF`, made there from
MacWilliams' identity, is the form of Hecke's theorem (`thetaMF_eq_latMF`), and `thetaMF_sub_isCuspForm` is the code case of
`latMF_sub_isCuspForm` (`thetaMF_sub_instance`, `thetaMF_eq_of_lt_instance`).
-/

set_option autoImplicit false

noncomputable section

namespace RH.ThetaEveryRank

open Matrix RH.D16Rung RH.PlaneJoins RH.OpenAIERH.Tensor RH.CodeLadder UpperHalfPlane
open scoped MatrixGroups

variable {n k l : ℕ} {gen : Matrix (Fin k) (Fin n) (ZMod 2)}

/-- Construction A of a Type II code is even unimodular. -/
theorem evenUni_typeII (h : TypeII gen l) : EvenUni (realOf (latA gen)) := by
  refine evenUni_realOf ⟨?_, fun x => ?_⟩
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := mem_latA.1 hx
    obtain ⟨t, ht⟩ := constrA_even_of_doublyEven gen h.dbl hy
    exact ⟨t, by rw [toQ_dot, ht]; push_cast; ring⟩
  · obtain ⟨R, hR⟩ := h.rinv
    have hd := constrA_dual_eq gen R h.orth hR (by rw [h.len, h.dim]; ring) x
    constructor
    · intro hx
      obtain ⟨y, hy, hxy⟩ := hd.1 fun y hy => hx _ (mem_latA.2 ⟨y, hy, rfl⟩)
      exact mem_latA.2 ⟨y, hy, hxy.symm⟩
    · intro hx y' hy'
      obtain ⟨y, hy, hxy⟩ := mem_latA.1 hx
      obtain ⟨z, hz, rfl⟩ := mem_latA.1 hy'
      exact hd.2 ⟨y, hy, hxy.symm⟩ z hz

theorem theta_typeII (gen : Matrix (Fin k) (Fin n) (ZMod 2)) (τ : ℂ) : Theta (realOf (latA gen)) τ = thetaA gen τ :=
  (theta_realOf _ τ).trans (thetaL_latA gen τ)

/-- **`thetaMF` is the form of Hecke's theorem.** -/
theorem thetaMF_eq_latMF (h : TypeII gen l) {w : ℤ} (hw : w = 4 * l) :
    thetaMF h hw = latMF (evenUni_typeII h) (by rw [hw, h.len]; push_cast; ring) := by
  ext τ
  rw [latMF_apply, theta_typeII, thetaMF_apply]

theorem thetaMF_sub_instance : type_of% @RH.PlaneJoins.thetaMF_sub_isCuspForm := by
  intro n k n' k' gen gen' l h h' w hw
  obtain rfl : n' = n := h'.len.trans h.len.symm
  rw [thetaMF_eq_latMF h hw, thetaMF_eq_latMF h' hw]
  exact latMF_sub_isCuspForm _ _ _

theorem thetaMF_eq_of_lt_instance : type_of% @RH.PlaneJoins.thetaMF_eq_of_lt := by
  intro n k n' k' gen gen' l h h' w hw h12
  obtain rfl : n' = n := h'.len.trans h.len.symm
  have hn : n' < 24 := by
    have := h.len
    omega
  ext τ
  rw [thetaMF_apply, thetaMF_apply, ← theta_typeII, ← theta_typeII]
  exact (theta_eq_of_lt hn (evenUni_typeII h) (evenUni_typeII h')).1 τ

end RH.ThetaEveryRank

#print axioms RH.ThetaEveryRank.evenUni_typeII
#print axioms RH.ThetaEveryRank.theta_typeII
#print axioms RH.ThetaEveryRank.thetaMF_eq_latMF
#print axioms RH.ThetaEveryRank.thetaMF_sub_instance
#print axioms RH.ThetaEveryRank.thetaMF_eq_of_lt_instance
