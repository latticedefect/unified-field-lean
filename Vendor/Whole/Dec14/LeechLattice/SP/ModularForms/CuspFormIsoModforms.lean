-- PORT: from the math.inc Sphere-Packing-Lean corpus, as ported to this pin on 2026-11-02, `intake/raw/plans_2026-11-02/sphere_packing_mathinc/port/SpherePacking/ModularForms/CuspFormIsoModforms.lean`
-- (Lean v4.33.1 / Mathlib 0df444a there and here). Tom, 2026-12-24: "Viazovska packing", "Move it in".
-- PORT: every `-- PORT:` line below marks a change from that file; nothing else differs.
-- PORT: `module` dropped (the tree's Vendor files are not on the module system)
import Mathlib.LinearAlgebra.Dimension.Localization
import Mathlib.NumberTheory.ModularForms.LevelOne
import Vendor.Whole.Dec14.LeechLattice.SP.ModularForms.Delta.ImagAxis  -- PORT: was `public import SpherePacking.ModularForms.Delta.ImagAxis`
import Vendor.Whole.Dec14.LeechLattice.SP.ModularForms.IsCuspForm  -- PORT: was `public import SpherePacking.ModularForms.IsCuspForm`
import Vendor.Whole.Dec14.LeechLattice.SP.ModularForms.QExpansionLemmas.QExpansionAlgebra  -- PORT: was `public import SpherePacking.ModularForms.QExpansionLemmas.QExpansionAlgebra`

namespace SPPort  -- PORT: every name of this file is under `SPPort` (no clash with OpenAI's sphere-packing file or the tree)


/-!
# Cusp forms vs. modular forms

This file defines `mul_Delta_map`, `Modform_mul_Delta`, `CuspForms_iso_Modforms`, and lemmas.
-/

open scoped MatrixGroups CongruenceSubgroup

open UpperHalfPlane Complex _root_.UpperHalfPlane _root_.Complex  -- PORT: also opens the root namespace (inside `SPPort` a bare name opens only `SPPort.<name>`)
open _root_.ModularForm hiding E₄ E₆  -- PORT: was `open ModularForm hiding E₄ E₆`; Mathlib's `ModularForm` is `_root_.ModularForm` inside `SPPort`

noncomputable section

def mul_Delta_map (k : ℤ) (f : ModularForm (CongruenceSubgroup.Gamma 1) (k - 12)) :
    ModularForm (CongruenceSubgroup.Gamma 1) k :=
  ModularForm.mcast (by ring) (f.mul (ModForm_mk _ 12 Delta))

lemma mul_Delta_map_eq_mul (k : ℤ) (f : ModularForm (CongruenceSubgroup.Gamma 1) (k - 12)) :
    ((mul_Delta_map k f) : ℍ → ℂ) = (f.mul (ModForm_mk _ 12 Delta)) := by rfl

lemma mul_Delta_IsCuspForm (k : ℤ) (f : ModularForm (CongruenceSubgroup.Gamma 1) (k - 12)) :
    IsCuspForm (CongruenceSubgroup.Gamma 1) k (mul_Delta_map k f) := by
  rw [IsCuspForm_iff_coeffZero_eq_zero, qExpansion_ext2 _ _ (mul_Delta_map_eq_mul k f)]
  rw [show (UpperHalfPlane.qExpansion (1 : ℝ) (f.mul (ModForm_mk Γ(1) 12 Delta))).coeff 0 =
      (UpperHalfPlane.qExpansion (1 : ℝ) f).coeff 0 *
        (UpperHalfPlane.qExpansion (1 : ℝ) (ModForm_mk Γ(1) 12 Delta)).coeff 0 by
    simpa [PowerSeries.coeff_mul] using
      congrArg (fun p : PowerSeries ℂ => p.coeff 0)
        (qExpansion_mul_coeff (n := 1) (a := k - 12) (b := 12) f (ModForm_mk Γ(1) 12 Delta))]
  have hDelta0 :
      (UpperHalfPlane.qExpansion (1 : ℝ) (ModForm_mk Γ(1) 12 Delta)).coeff 0 = 0 :=
    (IsCuspForm_iff_coeffZero_eq_zero (k := 12) (f := ModForm_mk Γ(1) 12 Delta)).1 (by
      rw [IsCuspForm, CuspFormSubmodule, LinearMap.mem_range]
      exact ⟨Delta, rfl⟩)
  simp [hDelta0]

def Modform_mul_Delta' (k : ℤ) (f : ModularForm (CongruenceSubgroup.Gamma 1) (k - 12)) :
    CuspForm (CongruenceSubgroup.Gamma 1) k :=
  IsCuspForm_to_CuspForm _ k (mul_Delta_map k f) (mul_Delta_IsCuspForm k f)

lemma Modform_mul_Delta_apply (k : ℤ) (f : ModularForm (CongruenceSubgroup.Gamma 1) (k - 12))
    (z : ℍ) : (Modform_mul_Delta' k f) z = f z * Delta z := by
  simpa [Modform_mul_Delta'] using! congrFun (CuspForm_to_ModularForm_Fun_coe _ _ _ _) z

/-- Division by the discriminant yields a linear equivalence between cusp forms of weight `k` and
modular forms of weight `k - 12`. -/
def CuspForms_iso_Modforms (k : ℤ) : CuspForm (CongruenceSubgroup.Gamma 1) k ≃ₗ[ℂ]  -- PORT: dropped `public`
    ModularForm (CongruenceSubgroup.Gamma 1) (k - 12) where
  toFun f := CuspForm_div_Discriminant k f
  map_add' a b := CuspForm_div_Discriminant_Add k a b
  map_smul' := by
    intro m a
    ext z
    simp [CuspForm_div_Discriminant_apply, mul_div_assoc]
  invFun := Modform_mul_Delta' k
  left_inv := by
    intro f
    ext z
    simp [Modform_mul_Delta_apply, CuspForm_div_Discriminant_apply, Delta_apply, Δ_ne_zero]
  right_inv := by
    intro f
    ext z
    simp [Modform_mul_Delta_apply, CuspForm_div_Discriminant_apply, Delta_apply, Δ_ne_zero]

lemma cuspform_weight_lt_12_zero (k : ℤ) (hk : k < 12) :
    Module.rank ℂ (CuspForm Γ(1) k) = 0 := by
  have hΓ : Subgroup.map (Matrix.SpecialLinearGroup.mapGL (R := ℤ) ℝ) Γ(1) =
      (Matrix.SpecialLinearGroup.mapGL (R := ℤ) ℝ).range := by
    rw [CongruenceSubgroup.Gamma_one_top, MonoidHom.range_eq_map]
  have h := ModularForm.levelOne_neg_weight_rank_zero (k := k - 12) (by linarith)
  have hcongr : ∀ (G G' : Subgroup (GL (Fin 2) ℝ)) [G.HasDetOne] [G'.HasDetOne] (hG : G = G')
      (w : ℤ), Module.rank ℂ (ModularForm G w) = Module.rank ℂ (ModularForm G' w) := by
    intro G G' _ _ hG w
    subst hG
    rfl
  exact (LinearEquiv.rank_eq (CuspForms_iso_Modforms k)).trans
    ((hcongr _ _ hΓ (k - 12)).trans h)

/-- A modular form of level `Γ(1)` and weight `< 12` which is a cusp form is identically zero. -/
lemma IsCuspForm_weight_lt_eq_zero (k : ℤ) (hk : k < 12) (f : ModularForm Γ(1) k)  -- PORT: dropped `public`
    (hf : IsCuspForm Γ(1) k f) : f = 0 := by
  have hzero : IsCuspForm_to_CuspForm Γ(1) k f hf = 0 :=
    rank_zero_iff_forall_zero.mp (cuspform_weight_lt_12_zero k hk)
      (IsCuspForm_to_CuspForm Γ(1) k f hf)
  ext z
  simpa [hzero] using
    (congr_fun (CuspForm_to_ModularForm_Fun_coe (Γ := Γ(1)) (k := k) f hf) z).symm
end  -- PORT: closes a section left open at the end of the source file, before `end SPPort`

end SPPort  -- PORT: see the namespace line
