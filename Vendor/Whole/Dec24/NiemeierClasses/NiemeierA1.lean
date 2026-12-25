import Mathlib
import Vendor.Whole.Dec24.NiemeierClasses.NiemeierE8
import Vendor.Whole.Dec24.NiemeierClasses.RootSys22
import Vendor.Whole.Dec24.NiemeierClasses.GolayCode

/-!
# Niemeier's theorem for the class `A₁²⁴`, and isometric images of lattices

Tom, 2026-12-24 (the Niemeier job, item 4, step 3).

* `goodLatN_map`: the image of an even unimodular lattice under a linear isometry is even unimodular.
* **`niemeier_class22`**: a lattice of class 22 has 24 mutually orthogonal roots (`relab_class`: its diagram is
  `diagOf (A₁)²⁴`, Cartan matrix `2 · 1`); the isometry `exists_frame_equivK` (`WittEight/Frame.lean`) sends them to the
  frame `2eᵢ`, so the image is a `FrameLat` with 48 roots, and `frameLat_isIsom_golay` (`GolayCode.lean`) makes it
  isometric to `N(A₁²⁴) = latA golayLeech`.
-/

set_option autoImplicit false

namespace RH.NiemeierClasses

open Matrix RH.WittRoots RH.WittRoots.Diagram RH.Rank24Ladder RH.Rank24Ladder.RootComp RH.D16Rung RH.PlaneJoins
open RH.PlaneJoins (rL)

variable {A : AddSubgroup V24}

/-- **The image under a linear isometry is even unimodular.** -/
theorem goodLatN_map (hA : GoodLatN A) (g : V24 ≃ₗ[ℚ] V24) (hg : ∀ x y, g x ⬝ᵥ g y = x ⬝ᵥ y) :
    GoodLatN (A.map g.toLinearMap.toAddMonoidHom) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    simp only [LinearMap.toAddMonoidHom_coe, LinearEquiv.coe_coe, hg]
    exact hA.integral x hx y hy
  · rintro _ ⟨x, hx, rfl⟩
    simp only [LinearMap.toAddMonoidHom_coe, LinearEquiv.coe_coe, hg]
    exact hA.even x hx
  · intro x hx
    refine ⟨g.symm x, hA.dual _ fun y hy => ?_, by simp⟩
    have := hx (g y) ⟨y, hy, rfl⟩
    rwa [← hg, g.apply_symm_apply]

theorem rk22 : rkL C22.csC = 24 := by decide

theorem cartan22 : ∀ i j : Fin 24, (diagOf C22.csC).cartan (Fin.cast rk22.symm i) (Fin.cast rk22.symm j) =
    if i = j then 2 else 0 := by decide +kernel

/-- **Niemeier's theorem for `A₁²⁴`.** -/
theorem niemeier_class22 (hA : GoodLatN A) (h : rootClass A 22) : IsIsom A (latA RH.LeechLattice.golayLeech) := by
  obtain ⟨S, e, he⟩ := relab_class_of hA h C22.comps_eq
  let c : Fin 24 → Fin (rkL C22.csC) := Fin.cast rk22.symm
  let G : Matrix (Fin 24) (Fin 24) ℚ := (2 : ℚ) • 1
  have hG : G * ((1 / 2 : ℚ) • 1) = 1 := by
    simp only [G, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul]; norm_num
  have hGe : ∀ i j, G i j = if i = j then 2 else 0 := fun i j => by
    simp only [G, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]; split_ifs <;> norm_num
  have hα : ∀ i j, S.α (e (c i)) ⬝ᵥ S.α (e (c j)) = 2 * G i j := fun i j => by
    rw [S.gram, he.cartan, cartan22, hGe]
    split_ifs <;> norm_num
  have hβ : ∀ i j, twoE i ⬝ᵥ twoE j = 2 * G i j := fun i j => by
    rw [hGe]
    simp only [twoE, single_dotProduct, Pi.single_apply]
  obtain ⟨g, hg, hgα⟩ := RH.WittEight.exists_frame_equivK (K := ℚ) (n := 24) hG hα hβ
  have hB := goodLatN_map hA g hg
  have hiso : IsIsom A (A.map g.toLinearMap.toAddMonoidHom) := ⟨g.toLinearMap, hg, rfl⟩
  have h48 : rL (A.map g.toLinearMap.toAddMonoidHom) 1 = 48 := by
    rw [(invariants_isIsom hiso).1, h.2.1]; decide
  have hF : FrameLat (A.map g.toLinearMap.toAddMonoidHom) :=
    ⟨hB, fun i => ⟨S.α (e (c i)), (S.mem (e (c i))).1, hgα i⟩⟩
  exact hiso.trans (frameLat_isIsom_golay hF h48)

end RH.NiemeierClasses

#print axioms RH.NiemeierClasses.goodLatN_map
#print axioms RH.NiemeierClasses.rk22
#print axioms RH.NiemeierClasses.cartan22
#print axioms RH.NiemeierClasses.niemeier_class22
