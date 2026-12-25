/-
  Vendor/Whole/Dec25/AmplituhedronABL/WhatItStates.lean

  What the Lean library `AmplituhedronABL` states, as two theorems about it.

  Source of the six modules beside this file: Kias Henry, "Proof of the Unrestricted m = 4
  Arkani-Hamed–Bai–Lam Positive Geometry Conjecture", Zenodo 10.5281/zenodo.25606793, version 2.0,
  2026-12-24, CC-BY-4.0 (`m4_abl_positive_geometry_verification.zip`, md5
  8ddc25e4d1271ab37f54ca4229ed0936, folder `lean/`, Lean 4.37.1, no Mathlib). They are his files; the only
  change is the module prefix of the `import` lines of `MasterAssembly.lean`. They compile unchanged at
  this tree's Lean v4.33.1. The paper and the archive are in `literature/papers/`
  (`henry2026m4ablpositivegeometry.*`).

  1. `simplicialPeelable_iff`. The library's predicate `FaceTree.SimplicialPeelable t` is the inequality
     `t.dim ≤ 3 * t.rank` and nothing else. Its `step` constructor asks for some tree `t'` with one less
     rank and up to three less dimension; it does not ask that `t'` come from `t` by a peel. So the
     library's Theorem 5.3 (`FaceTree.thm_5_3_peel_to_zero`) says that a tree whose nodes each add at most
     3 to the dimension and 1 to the rank has `dim ≤ 3 * rank`.

  2. `exists_foundations_iff`. The headline theorem
     `theorem_1_1_unrestricted_m4_ABL (E : ExternalFoundations) : E.IsStrictPositiveGeometry` has its
     conclusion as a field of the record `E`, an arbitrary proposition. For every proposition `P`, a record
     with `IsStrictPositiveGeometry ↔ P` exists exactly when `P` holds. The Grassmannian, the
     amplituhedron, positroid varieties, canonical forms and `H⁰(ω)` are not defined in the library; the
     record's fields `partI_reduction`, `topLeaf_stripping` and `kempf_hartogs_sp` are the paper's own
     Theorem 4.3 with Corollary 4.4, Theorem 5.2, and Theorems 5.6, 6.1, 6.3 and 7.1, taken as
     hypotheses. The Lean theorem is the chain of those three implications.

  What the library does prove about objects it defines: bounded affine permutations and their interval
  ranks (`BoundedAffinePerm`: Lemma 2.3 and the four Case 5 statements of Theorem 6.3), the homotopy
  identity of an abstract finite complex with `∂² = 0` and assumed Bruhat diamonds (`CellularHomotopy`),
  and three statements of linear algebra over a field (`thm_7_1_P2_regularity`,
  `thm_7_1_zero_coloop_H0`, `thm_7_1_zero_coloop_H1`).
-/

import Vendor.Whole.Dec25.AmplituhedronABL.MasterAssembly

namespace RH.AmplituhedronCheck

open AmplituhedronABL

/-- A tree of rank `r` and, when `d ≤ 3 * r`, dimension `d`: a chain of Case I nodes. -/
def chain : Nat → Nat → FaceTree
  | 0, _ => .empty
  | r + 1, d => if d ≤ 3 then .caseINode (d + 1) (chain r 0) else .caseINode 4 (chain r (d - 3))

theorem chain_rank : ∀ (r d : Nat), (chain r d).rank = r
  | 0, _ => rfl
  | r + 1, d => by
    unfold chain
    split
    · simp only [FaceTree.rank, chain_rank r]; omega
    · simp only [FaceTree.rank, chain_rank r]; omega

theorem chain_dim : ∀ (r d : Nat), d ≤ 3 * r → (chain r d).dim = d
  | 0, d, h => by simp only [chain, FaceTree.dim]; omega
  | r + 1, d, h => by
    unfold chain
    split
    · simp only [FaceTree.dim, chain_dim r 0 (by omega)]; omega
    · simp only [FaceTree.dim, chain_dim r (d - 3) (by omega)]; omega

/-- A tree of rank zero has dimension zero. -/
theorem dim_eq_zero_of_rank_eq_zero : ∀ t : FaceTree, t.rank = 0 → t.dim = 0
  | .empty, _ => rfl
  | .topLeaf _, h => by simp only [FaceTree.rank] at h; simp only [FaceTree.dim]; omega
  | .simplexLeaf _, h => by simp only [FaceTree.rank] at h; omega
  | .caseINode _ _, h => by simp only [FaceTree.rank] at h; omega
  | .caseIINode _ _ _, h => by simp only [FaceTree.rank] at h; omega

theorem simplicialPeelable_of_dim_le : ∀ (r : Nat) (t : FaceTree), t.rank = r → t.dim ≤ 3 * r →
    FaceTree.SimplicialPeelable t
  | 0, _, hr, _ => .base hr
  | r + 1, t, hr, hd => by
    by_cases h3 : t.dim ≤ 3
    · exact .step (t' := chain r 0) (t.dim + 1) ⟨by omega, by omega⟩
        (by rw [chain_rank]; omega) (by rw [chain_dim r 0 (by omega)]; omega)
        (simplicialPeelable_of_dim_le r _ (chain_rank r 0) (by rw [chain_dim r 0 (by omega)]; omega))
    · exact .step (t' := chain r (t.dim - 3)) 4 ⟨by omega, by omega⟩
        (by rw [chain_rank]; omega) (by rw [chain_dim r _ (by omega)]; omega)
        (simplicialPeelable_of_dim_le r _ (chain_rank r _) (by rw [chain_dim r _ (by omega)]; omega))

theorem dim_le_of_simplicialPeelable {t : FaceTree} (h : FaceTree.SimplicialPeelable t) :
    t.dim ≤ 3 * t.rank := by
  induction h with
  | base hr => rw [dim_eq_zero_of_rank_eq_zero _ hr]; omega
  | step sz hsz hrk hdim _ ih =>
    have h1 := hsz.1
    have h2 := hsz.2
    omega

/-- **The library's `SimplicialPeelable` is the inequality `dim ≤ 3 * rank`.** -/
theorem simplicialPeelable_iff (t : FaceTree) :
    FaceTree.SimplicialPeelable t ↔ t.dim ≤ 3 * t.rank :=
  ⟨dim_le_of_simplicialPeelable, simplicialPeelable_of_dim_le t.rank t rfl⟩

/-- **The headline theorem's conclusion is any true proposition.** A record `E : ExternalFoundations`
whose field `IsStrictPositiveGeometry` is equivalent to `P` exists exactly when `P` holds: from left to
right by the library's `theorem_1_1_unrestricted_m4_ABL`, from right to left by a record with one face,
the empty tree and every predicate `True`. -/
theorem exists_foundations_iff (P : Prop) :
    (∃ E : ExternalFoundations, E.IsStrictPositiveGeometry ↔ P) ↔ P := by
  constructor
  · intro ⟨E, hE⟩
    exact hE.mp (theorem_1_1_unrestricted_m4_ABL E)
  · intro hP
    exact ⟨{ ActualFace := Unit
             SPUniformPair := Unit
             treeOf := fun _ => .empty
             treeOf_valid := fun _ => trivial
             stripFace := fun _ => ()
             stripFace_tree := fun _ => .empty
             stripFace_matches := fun _ => rfl
             CanonicalVanishesFace := fun _ => True
             CanonicalVanishesSP := fun _ => True
             IsStrictPositiveGeometry := P
             partI_reduction := fun _ => hP
             topLeaf_stripping := fun _ _ => trivial
             kempf_hartogs_sp := fun _ _ => trivial }, Iff.rfl⟩

end RH.AmplituhedronCheck

#print axioms RH.AmplituhedronCheck.simplicialPeelable_iff
#print axioms RH.AmplituhedronCheck.exists_foundations_iff
#print axioms AmplituhedronABL.theorem_1_1_unrestricted_m4_ABL
