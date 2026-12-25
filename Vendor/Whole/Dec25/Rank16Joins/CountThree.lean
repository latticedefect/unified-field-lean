import Mathlib
import Vendor.Whole.Dec25.Rank16Joins.ThreeWords
import Vendor.Whole.Dec25.Rank16Joins.ThreeCerts

/-!
# `CountCL` at `p = 3`, from the lattices

Tom, 2026-12-25: "you should be putting a bunch of agents to stitch all this stuff together"; the rank-16 rung's count
`CountCL` was "open at odd `p`" (`LIVE_PROOF.md` §4). This file proves it at `p = 3` from `E8 ⊕ E8` and `D16⁺` themselves:
**`E8 ⊕ E8` has exactly `4147200` 3-neighbours isometric to `D16⁺`**, the value
`405 (1 + 3 + 9 + 27)(1 + 3¹¹ − τ(3))/691` predicted by Chenevier and Lannes (`RH.GluedGenus.count_three_vendored`).

The line `(u, w)` of `(E8 ⊕ E8)/3 = 𝔽₃⁸ × 𝔽₃⁸` has a 3-neighbour isometric to `D16⁺` exactly when one half is a class
`u · u = 1` that is not a root and the other a class `u · u = 2` (`lineVecs_D_iff`): `2 · 1920 · 2160` vectors, `4147200`
lines. Every other isotropic line (both halves isotropic, one half zero, or a root with a class `u · u = 2`) has a
3-neighbour isometric to `E8 ⊕ E8`.

Used by name: `ty`, `ty_spec`, `class_rep`, `card_ty3`, `card_ty4`, `rep8` (`ThreeWords.lean`); the seven certificates
(`ThreeCerts.lean`);
`RH.D16Rung.genusNbr_eq`, `lineVecs`, `vecCount`, `InClass`, `classGen_zero` (`D16Rung/Neighbours.lean`,
`Reciprocity.lean`); `RH.WittSixteen.genusNbr_zero_one'` (`WittSixteen/Witt.lean`); `RH.D16Rung.gap_eq_691`
(`D16Rung/Gap.lean`); `RH.GluedGenus.count_three_vendored`, `RH.Rank16Holonomy.tau_three_vendored`.

New: `class_pair`, `lineVecs_D_iff`, `vecCount_three`, **`genusNbr_three`**. The joins to `CountCL`, `τ(3)` and the walk's
ratio are in `ThreeJoins.lean`.
-/

set_option autoImplicit false
set_option maxRecDepth 20000
set_option linter.constructorNameAsVariable false

namespace RH.Rank16Joins

open Finset Matrix RH.OpenAIERH.Tensor RH.CodeLadder RH.D16Rung RH.GluedGenus RH.Rank16Holonomy

/-! ## 1. The seven representative lines -/

theorem rep_01 : (Fin.append (rep8 0) (rep8 1) : Fin 16 → ZMod 3) = c01_vb := by
  funext i; fin_cases i <;> rfl
theorem rep_10 : (Fin.append (rep8 1) (rep8 0) : Fin 16 → ZMod 3) = c10_vb := by
  funext i; fin_cases i <;> rfl
theorem rep_11 : (Fin.append (rep8 1) (rep8 1) : Fin 16 → ZMod 3) = c11_vb := by
  funext i; fin_cases i <;> rfl
theorem rep_24 : (Fin.append (rep8 2) (rep8 4) : Fin 16 → ZMod 3) = c24_vb := by
  funext i; fin_cases i <;> rfl
theorem rep_42 : (Fin.append (rep8 4) (rep8 2) : Fin 16 → ZMod 3) = c42_vb := by
  funext i; fin_cases i <;> rfl
theorem rep_34 : (Fin.append (rep8 3) (rep8 4) : Fin 16 → ZMod 3) = c34_vb := by
  funext i; fin_cases i <;> rfl
theorem rep_43 : (Fin.append (rep8 4) (rep8 3) : Fin 16 → ZMod 3) = c43_vb := by
  funext i; fin_cases i <;> rfl

/-- The pairs of classes whose line has a `D16⁺`-neighbour. -/
def PairD (a b : Fin 5) : Prop := (a = 3 ∧ b = 4) ∨ (a = 4 ∧ b = 3)

instance (a b : Fin 5) : Decidable (PairD a b) := by unfold PairD; infer_instance

theorem cls01 : ClassE8E8 3 H2 (Fin.append (rep8 0) (rep8 1)) := by rw [rep_01]; exact classE8E8_c01
theorem cls10 : ClassE8E8 3 H2 (Fin.append (rep8 1) (rep8 0)) := by rw [rep_10]; exact classE8E8_c10
theorem cls11 : ClassE8E8 3 H2 (Fin.append (rep8 1) (rep8 1)) := by rw [rep_11]; exact classE8E8_c11
theorem cls24 : ClassE8E8 3 H2 (Fin.append (rep8 2) (rep8 4)) := by rw [rep_24]; exact classE8E8_c24
theorem cls42 : ClassE8E8 3 H2 (Fin.append (rep8 4) (rep8 2)) := by rw [rep_42]; exact classE8E8_c42
theorem ncls34 : ¬ ClassE8E8 3 H2 (Fin.append (rep8 3) (rep8 4)) := by rw [rep_34]; exact not_classE8E8_c34
theorem ncls43 : ¬ ClassE8E8 3 H2 (Fin.append (rep8 4) (rep8 3)) := by rw [rep_43]; exact not_classE8E8_c43

/-- **The class of each isotropic pair of classes.** -/
theorem class_pair (a b : Fin 5) (hab : ¬ (a = 0 ∧ b = 0)) (hq : qOf a + qOf b = 0) :
    ClassE8E8 3 H2 (Fin.append (rep8 a) (rep8 b)) ↔ ¬ PairD a b := by
  fin_cases a <;> fin_cases b
  · exact absurd ⟨rfl, rfl⟩ hab
  · exact iff_of_true cls01 (by decide)
  · exact absurd hq (by decide)
  · exact absurd hq (by decide)
  · exact absurd hq (by decide)
  · exact iff_of_true cls10 (by decide)
  · exact iff_of_true cls11 (by decide)
  · exact absurd hq (by decide)
  · exact absurd hq (by decide)
  · exact absurd hq (by decide)
  · exact absurd hq (by decide)
  · exact absurd hq (by decide)
  · exact absurd hq (by decide)
  · exact absurd hq (by decide)
  · exact iff_of_true cls24 (by decide)
  · exact absurd hq (by decide)
  · exact absurd hq (by decide)
  · exact absurd hq (by decide)
  · exact absurd hq (by decide)
  · exact iff_of_false ncls34 (by decide)
  · exact absurd hq (by decide)
  · exact absurd hq (by decide)
  · exact iff_of_true cls42 (by decide)
  · exact iff_of_false ncls43 (by decide)
  · exact absurd hq (by decide)

/-! ## 2. The lines with a `D16⁺`-neighbour -/

theorem append_eq_zero (u w : Fin 8 → ZMod 3) : (Fin.append u w : Fin 16 → ZMod 3) = 0 ↔ u = 0 ∧ w = 0 := by
  constructor
  · intro h
    refine ⟨funext fun i => ?_, funext fun i => ?_⟩
    · simpa only [Fin.append_left, Pi.zero_apply] using congrFun h (Fin.castAdd 8 i)
    · simpa only [Fin.append_right, Pi.zero_apply] using congrFun h (Fin.natAdd 8 i)
  · rintro ⟨rfl, rfl⟩
    funext i
    refine Fin.addCases (m := 8) (n := 8) (fun j => ?_) (fun j => ?_) i <;>
      simp only [Fin.append_left, Fin.append_right, Pi.zero_apply]

/-- **The isotropic lines of `(E8 ⊕ E8)/3` whose 3-neighbour is `D16⁺`**: one half of class `3` (`u · u = 1`, not a
root), the other of class `4` (`u · u = 2`). -/
theorem lineVecs_D_iff (u w : Fin 8 → ZMod 3) :
    (Fin.append u w ∈ lineVecs 3 ∧ InClass 3 H2 (Fin.append u w) 1) ↔ PairD (ty u) (ty w) := by
  obtain ⟨hu0, hu⟩ := ty_spec u
  obtain ⟨hw0, hw⟩ := ty_spec w
  have hmem : Fin.append u w ∈ lineVecs 3 ↔ ¬ (ty u = 0 ∧ ty w = 0) ∧ qOf (ty u) + qOf (ty w) = 0 := by
    simp only [lineVecs, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [Ne, append_eq_zero, dot_append, hu, hw, hu0, hw0]
  have hcls : InClass 3 H2 (Fin.append u w) 1 ↔ ¬ ClassE8E8 3 H2 (Fin.append u w) := by
    simp [InClass]
  rw [hmem, hcls, class_rep]
  constructor
  · rintro ⟨⟨hab, hq⟩, hc⟩
    rw [class_pair _ _ hab hq, not_not] at hc
    exact hc
  · intro hD
    have hv : ¬ (ty u = 0 ∧ ty w = 0) ∧ qOf (ty u) + qOf (ty w) = 0 := by
      rcases hD with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] <;> decide
    refine ⟨hv, ?_⟩
    rw [class_pair _ _ hv.1 hv.2, not_not]
    exact hD

/-! ## 3. The count -/

/-- **The vectors of `(E8 ⊕ E8)/3` on lines with a `D16⁺`-neighbour: `2 · 1920 · 2160 = 8294400`.** -/
theorem vecCount_three : vecCount 3 H2 1 = 8294400 := by
  classical
  set S3 := (univ : Finset (Fin 8 → ZMod 3)).filter fun u => ty u = 3
  set S4 := (univ : Finset (Fin 8 → ZMod 3)).filter fun u => ty u = 4
  have hdisj : Disjoint (S3 ×ˢ S4) (S4 ×ˢ S3) := by
    rw [Finset.disjoint_left]
    rintro ⟨u, w⟩ h1 h2
    simp only [Finset.mem_product, S3, S4, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    rw [h1.1] at h2
    exact absurd h2.1 (by decide)
  have hcard : ((S3 ×ˢ S4) ∪ (S4 ×ˢ S3)).card = 8294400 := by
    have h3 : S3.card = 1920 := card_ty3
    have h4 : S4.card = 2160 := card_ty4
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_product, Finset.card_product, h3, h4]
  rw [← hcard]
  unfold vecCount
  refine Finset.card_bij' (fun vb _ => ((fun i : Fin 8 => vb (Fin.castAdd 8 i)), (fun i : Fin 8 => vb (Fin.natAdd 8 i))))
    (fun q _ => Fin.append q.1 q.2) ?_ ?_ ?_ ?_
  · intro vb hvb
    have hvb' : Fin.append (fun i : Fin 8 => vb (Fin.castAdd 8 i)) (fun i : Fin 8 => vb (Fin.natAdd 8 i)) ∈ lineVecs 3 ∧
        InClass 3 H2 (Fin.append (fun i : Fin 8 => vb (Fin.castAdd 8 i)) (fun i : Fin 8 => vb (Fin.natAdd 8 i))) 1 := by
      rw [Fin.append_castAdd_natAdd]
      exact Finset.mem_filter.1 hvb
    have hD := (lineVecs_D_iff _ _).1 hvb'
    simp only [Finset.mem_union, Finset.mem_product, S3, S4, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hD
  · rintro ⟨u, w⟩ hq
    have hD : PairD (ty u) (ty w) := by
      simp only [Finset.mem_union, Finset.mem_product, S3, S4, Finset.mem_filter, Finset.mem_univ, true_and] at hq
      exact hq
    exact Finset.mem_filter.2 ((lineVecs_D_iff u w).2 hD)
  · intro vb _
    exact Fin.append_castAdd_natAdd
  · rintro ⟨u, w⟩ _
    exact Prod.ext (funext fun i => Fin.append_left u w i) (funext fun i => Fin.append_right u w i)

/-- **`E8 ⊕ E8` has `4147200` 3-neighbours in the class of `D16⁺`**, from the lattices. -/
theorem genusNbr_three : genusNbr 3 0 1 = 4147200 := by
  rw [genusNbr_eq, classGen_zero, vecCount_three]

end RH.Rank16Joins

#print axioms RH.Rank16Joins.class_pair
#print axioms RH.Rank16Joins.lineVecs_D_iff
#print axioms RH.Rank16Joins.vecCount_three
#print axioms RH.Rank16Joins.genusNbr_three
