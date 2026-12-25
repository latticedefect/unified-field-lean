import Vendor.Whole.Dec24.WittRoots.Interface

/-!
# WittRoots: the simple roots of the roots of an integral lattice of `ℚ¹⁶`

Target of this file: `SimpleRootsExist` (`Interface.lean`). For a subgroup `A` of `ℚ¹⁶` with `x · y ∈ 2ℤ` and finitely many
roots (`x · x = 4`), the simple roots are Mathlib's indecomposable positive roots for a functional `f` nonzero on every root,
`IsAddIndecomposable.baseOf` (Serre, *Complex semisimple Lie algebras*, Ch. V §9), used by name:

* `Module.exists_dual_forall_apply_ne_zero`: a functional `f` nonzero on the finitely many roots.
* `AddSubgroup.closure_image_isAddIndecomposable_baseOf` (Serre's Lemma 2): the simple roots generate the group the roots
  generate, so every root is an integer combination of them.
* `IsAddIndecomposable.pairwise_baseOf_sub_notMem`: for simple roots `r ≠ s`, `r − s` is not a root.
* `LinearMap.BilinForm.linearIndependent_of_pairwise_le_zero` (Serre's Lemma 4): vectors on one side of `f` with pairwise
  non-positive products under a positive-definite form are linearly independent.

The one new step is `dot_root_root` (Serre's Lemma 3 in this lattice): two roots `r ≠ ± s` with `r − s` not a root have
`r · s ∈ {0, −2}`. Since `r · s = 2t` with `t ∈ ℤ`, and `(r ∓ s) · (r ∓ s) = 8 ∓ 2 r · s ≥ 0`, `t ∈ {−2, …, 2}`; `t = 2`
gives `r = s`, `t = −2` gives `r = −s`, and `t = 1` makes `r − s` a root. So the diagram `adj i j ↔ α i · α j = −2` has
Gram matrix `2 (2I − A)`.
-/

set_option autoImplicit false

namespace RH.WittRoots

open Matrix RH.WittSixteen Module Set

/-- `x · x ≥ 0` on `ℚ¹⁶`. -/
theorem dot_self_nonneg (x : Fin 16 → ℚ) : 0 ≤ x ⬝ᵥ x :=
  Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)

/-- **Serre's Lemma 3 in the lattice.** Two roots `r ≠ s`, `r ≠ −s`, of a lattice with `x · y ∈ 2ℤ`, with `r − s` not a
root, have `r · s = 0` or `r · s = −2`. -/
theorem dot_root_root {A : AddSubgroup (Fin 16 → ℚ)} (hA : ∀ x ∈ A, ∀ y ∈ A, ∃ t : ℤ, x ⬝ᵥ y = 2 * t)
    {r s : Fin 16 → ℚ} (hr : r ∈ rootsOf A) (hs : s ∈ rootsOf A) (hne : r ≠ s) (hneg : r ≠ -s)
    (hsub : r - s ∉ rootsOf A) : r ⬝ᵥ s = 0 ∨ r ⬝ᵥ s = -2 := by
  obtain ⟨t, ht⟩ := hA r hr.1 s hs.1
  have h1 : (r - s) ⬝ᵥ (r - s) = 8 - 2 * (r ⬝ᵥ s) := by
    rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, hr.2, hs.2, dotProduct_comm s r]; ring
  have h2 : (r + s) ⬝ᵥ (r + s) = 8 + 2 * (r ⬝ᵥ s) := by
    rw [add_dotProduct, dotProduct_add, dotProduct_add, hr.2, hs.2, dotProduct_comm s r]; ring
  have n1 := dot_self_nonneg (r - s)
  have n2 := dot_self_nonneg (r + s)
  have hle : t ≤ 2 := by
    have : (t : ℚ) ≤ 2 := by linarith
    exact_mod_cast this
  have hge : -2 ≤ t := by
    have : (-2 : ℚ) ≤ t := by linarith
    exact_mod_cast this
  have h4 : t ≠ 2 := by
    rintro rfl
    apply hne
    have : (r - s) ⬝ᵥ (r - s) = 0 := by rw [h1, ht]; norm_num
    exact sub_eq_zero.1 (dotProduct_self_eq_zero.1 this)
  have hm4 : t ≠ -2 := by
    rintro rfl
    apply hneg
    have : (r + s) ⬝ᵥ (r + s) = 0 := by rw [h2, ht]; norm_num
    exact add_eq_zero_iff_eq_neg.1 (dotProduct_self_eq_zero.1 this)
  have h1' : t ≠ 1 := by
    rintro rfl
    apply hsub
    refine ⟨A.sub_mem hr.1 hs.1, ?_⟩
    rw [h1, ht]; norm_num
  have : t = 0 ∨ t = -1 := by omega
  rcases this with rfl | rfl
  · left; rw [ht]; norm_num
  · right; rw [ht]; norm_num

/-- Negation on the roots of `A`. -/
@[reducible] def rootsNeg (A : AddSubgroup (Fin 16 → ℚ)) : InvolutiveNeg (rootsOf A) where
  neg r := ⟨-r.1, neg_mem_rootsOf r.2⟩
  neg_neg r := Subtype.ext (neg_neg r.1)

/-- **Simple roots exist.** For every subgroup `A` of `ℚ¹⁶` with `x · y ∈ 2ℤ` and finitely many roots, the indecomposable
positive roots for a functional nonzero on every root are a `SimpleSystem A`. -/
theorem simpleRootsExist : SimpleRootsExist := by
  intro A hA hfin
  classical
  let _ : InvolutiveNeg (rootsOf A) := rootsNeg A
  have : Finite (rootsOf A) := hfin.to_subtype
  let v : rootsOf A → Fin 16 → ℚ := Subtype.val
  have hv0 : ∀ i, v i ≠ 0 := fun i h => by
    have h4 : (i : Fin 16 → ℚ) ⬝ᵥ (i : Fin 16 → ℚ) = 4 := i.2.2
    have h0 : (i : Fin 16 → ℚ) = 0 := h
    rw [h0, dotProduct_zero] at h4
    norm_num at h4
  have hvneg : ∀ i, v (-i) = -(v i) := fun _ => rfl
  obtain ⟨f, hf⟩ := Module.exists_dual_forall_apply_ne_zero (K := ℚ) v hv0
  let g : (Fin 16 → ℚ) →+ ℚ := f.toAddMonoidHom
  have hg : ∀ i, g (v i) ≠ 0 := hf
  let S := IsAddIndecomposable.baseOf v g
  let e : S ≃ Fin (Nat.card S) := Finite.equivFin S
  let α : Fin (Nat.card S) → Fin 16 → ℚ := fun k => v (e.symm k)
  have hmem : ∀ k, α k ∈ rootsOf A := fun k => (e.symm k).1.2
  have hnorm : ∀ k, α k ⬝ᵥ α k = 4 := fun k => (hmem k).2
  have hpos : ∀ k, 0 < f (α k) := fun k => IsAddIndecomposable.baseOf_subset_pos v g (e.symm k).2
  have hpair : ∀ k l, k ≠ l → α k ⬝ᵥ α l = 0 ∨ α k ⬝ᵥ α l = -2 := by
    intro k l hkl
    have hne' : ((e.symm k : rootsOf A)) ≠ e.symm l := fun h => hkl (e.symm.injective (Subtype.ext h))
    have hsub := IsAddIndecomposable.pairwise_baseOf_sub_notMem v hvneg g hg (e.symm k).2 (e.symm l).2 hne'
    refine dot_root_root hA (hmem k) (hmem l) (fun h => hne' (Subtype.ext h)) (fun h => ?_) (fun h => hsub ⟨⟨_, h⟩, rfl⟩)
    have hk := hpos k
    have hl := hpos l
    have : f (α k) = - f (α l) := by rw [h, map_neg]
    linarith
  let D : Diagram (Nat.card S) :=
    { adj := fun k l => decide (α k ⬝ᵥ α l = -2)
      symm := fun k l => by simp only [dotProduct_comm (α k) (α l)]
      irrefl := fun k => decide_eq_false (by rw [hnorm k]; norm_num) }
  have hgram : ∀ k l, α k ⬝ᵥ α l = 2 * (D.cartan k l : ℚ) := by
    intro k l
    simp only [Diagram.cartan, Matrix.of_apply]
    by_cases hkl : k = l
    · subst hkl
      rw [if_pos rfl, hnorm k]; norm_num
    · rw [if_neg hkl]
      by_cases h2 : α k ⬝ᵥ α l = -2
      · have hadj : D.adj k l = true := decide_eq_true h2
        rw [if_pos hadj, h2]; norm_num
      · have hadj : D.adj k l = false := decide_eq_false h2
        rw [if_neg (by rw [hadj]; exact Bool.false_ne_true)]
        rcases hpair k l hkl with h | h
        · rw [h]; norm_num
        · exact absurd h h2
  let B : LinearMap.BilinForm ℚ (Fin 16 → ℚ) := dotProductBilin ℚ ℚ
  have hB : B.toQuadraticMap.PosDef := by
    intro x hx
    rw [LinearMap.BilinMap.toQuadraticMap_apply]
    show 0 < x ⬝ᵥ x
    exact lt_of_le_of_ne (dot_self_nonneg x) (Ne.symm (mt dotProduct_self_eq_zero.1 hx))
  have hn : Pairwise fun k l => B (α k) (α l) ≤ 0 := by
    intro k l hkl
    show α k ⬝ᵥ α l ≤ 0
    rcases hpair k l hkl with h | h <;> linarith
  have hindep : LinearIndependent ℚ α :=
    LinearMap.BilinForm.linearIndependent_of_pairwise_le_zero B hB f α hpos hn
  have hspan : ∀ r ∈ rootsOf A, ∃ c : Fin (Nat.card S) → ℤ, r = ∑ i, (c i : ℚ) • α i := by
    intro r hr
    have hcl := AddSubgroup.closure_image_isAddIndecomposable_baseOf v hvneg g hg
    have h1 : r ∈ AddSubgroup.closure (range v) := AddSubgroup.subset_closure ⟨⟨r, hr⟩, rfl⟩
    rw [← hcl] at h1
    have h2 : v '' S = range α := by
      ext x
      constructor
      · rintro ⟨i, hi, rfl⟩
        exact ⟨e ⟨i, hi⟩, show v (e.symm (e ⟨i, hi⟩)).1 = v i by rw [Equiv.symm_apply_apply]⟩
      · rintro ⟨k, rfl⟩
        exact ⟨_, (e.symm k).2, rfl⟩
    rw [h2] at h1
    obtain ⟨c, hc⟩ := AddSubgroup.exists_of_mem_closure_range α r h1
    exact ⟨c, by rw [hc]; simp only [Int.cast_smul_eq_zsmul]⟩
  exact ⟨{ n := Nat.card S, α := α, mem := hmem, D := D, gram := hgram, indep := hindep, span := hspan }⟩

end RH.WittRoots

#print axioms RH.WittRoots.simpleRootsExist
