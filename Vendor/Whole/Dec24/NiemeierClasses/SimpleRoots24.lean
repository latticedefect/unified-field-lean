import Mathlib
import Vendor.Whole.Dec24.NiemeierClasses.Venkov24
import Vendor.Whole.Dec24.WittRoots.Classify
import Vendor.Whole.Dec24.WittRoots.RootBound

/-!
# The simple roots of an even unimodular lattice of `ℚ²⁴`

Tom, 2026-12-24 (the Niemeier job, item 4, first step). The rank-16 root side (`RH.WittRoots.simpleRootsExist`) is stated on
`ℚ¹⁶`, and `ℚ²⁴` does not pad into `ℚ¹⁶`; so its proof is run again here on `ℚ²⁴`, with the same Mathlib names
(`Module.exists_dual_forall_apply_ne_zero`, `IsAddIndecomposable.baseOf`, `AddSubgroup.closure_image_isAddIndecomposable_baseOf`,
`IsAddIndecomposable.pairwise_baseOf_sub_notMem`, `LinearMap.BilinForm.linearIndependent_of_pairwise_le_zero`) and the
tree's `RH.WittRoots.Diagram` (so `RH.WittRoots.Diagram.good_of_connected_posDef`, the ADE list for every number of nodes,
applies to the diagram).

* `SimpleSystem24`, **`simpleRoots24`**: linearly independent roots `α i` with Gram matrix `2 (2I − A)`, every root an
  integer combination of them.
* `SimpleSystem24.posDef`, `n_le`: the diagram is positive definite, with at most 24 nodes.
* **`SimpleSystem24.roots_eq`, `rL_eq`**: the roots of the lattice are the images of the roots of the diagram, one to one;
  so `r(1)` of the lattice is the number of roots of the diagram.
* **`SimpleSystem24.n_eq`**: an even unimodular lattice with a root has 24 simple roots (`roots_span`).
-/

set_option autoImplicit false

namespace RH.NiemeierClasses

open Matrix Module Set RH.WittRoots
open RH.PlaneJoins (rL)

theorem dot_self_nonneg24 (x : V24) : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)

/-- Serre's Lemma 3 in the lattice, on `ℚ²⁴`. -/
theorem dot_root_root24 {A : AddSubgroup V24} (hA : ∀ x ∈ A, ∀ y ∈ A, ∃ t : ℤ, x ⬝ᵥ y = 2 * t)
    {r s : V24} (hr : r ∈ rootsOf24 A) (hs : s ∈ rootsOf24 A) (hne : r ≠ s) (hneg : r ≠ -s)
    (hsub : r - s ∉ rootsOf24 A) : r ⬝ᵥ s = 0 ∨ r ⬝ᵥ s = -2 := by
  obtain ⟨t, ht⟩ := hA r hr.1 s hs.1
  have h1 : (r - s) ⬝ᵥ (r - s) = 8 - 2 * (r ⬝ᵥ s) := by
    rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, hr.2, hs.2, dotProduct_comm s r]; ring
  have h2 : (r + s) ⬝ᵥ (r + s) = 8 + 2 * (r ⬝ᵥ s) := by
    rw [add_dotProduct, dotProduct_add, dotProduct_add, hr.2, hs.2, dotProduct_comm s r]; ring
  have n1 := dot_self_nonneg24 (r - s)
  have n2 := dot_self_nonneg24 (r + s)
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

theorem neg_mem_rootsOf24 {A : AddSubgroup V24} {r : V24} (hr : r ∈ rootsOf24 A) : -r ∈ rootsOf24 A :=
  ⟨A.neg_mem hr.1, by rw [neg_dotProduct_neg]; exact hr.2⟩

/-- Negation on the roots. -/
@[reducible] def rootsNeg24 (A : AddSubgroup V24) : InvolutiveNeg (rootsOf24 A) where
  neg r := ⟨-r.1, neg_mem_rootsOf24 r.2⟩
  neg_neg r := Subtype.ext (neg_neg r.1)

/-- **Simple roots** of the roots of a lattice of `ℚ²⁴`. -/
structure SimpleSystem24 (A : AddSubgroup V24) where
  n : ℕ
  α : Fin n → V24
  mem : ∀ i, α i ∈ rootsOf24 A
  D : Diagram n
  gram : ∀ i j, α i ⬝ᵥ α j = 2 * (D.cartan i j : ℚ)
  indep : LinearIndependent ℚ α
  span : ∀ r ∈ rootsOf24 A, ∃ c : Fin n → ℤ, r = ∑ i, (c i : ℚ) • α i

/-- **Simple roots exist** for every lattice of `ℚ²⁴` with `x · y ∈ 2ℤ` and finitely many roots. -/
theorem simpleRoots24 (A : AddSubgroup V24) (hA : ∀ x ∈ A, ∀ y ∈ A, ∃ t : ℤ, x ⬝ᵥ y = 2 * t)
    (hfin : (rootsOf24 A).Finite) : Nonempty (SimpleSystem24 A) := by
  classical
  let _ : InvolutiveNeg (rootsOf24 A) := rootsNeg24 A
  have : Finite (rootsOf24 A) := hfin.to_subtype
  let v : rootsOf24 A → V24 := Subtype.val
  have hv0 : ∀ i, v i ≠ 0 := fun i h => by
    have h4 : (i : V24) ⬝ᵥ (i : V24) = 4 := i.2.2
    have h0 : (i : V24) = 0 := h
    rw [h0, dotProduct_zero] at h4
    norm_num at h4
  have hvneg : ∀ i, v (-i) = -(v i) := fun _ => rfl
  obtain ⟨f, hf⟩ := Module.exists_dual_forall_apply_ne_zero (K := ℚ) v hv0
  let g : V24 →+ ℚ := f.toAddMonoidHom
  have hg : ∀ i, g (v i) ≠ 0 := hf
  let S := IsAddIndecomposable.baseOf v g
  let e : S ≃ Fin (Nat.card S) := Finite.equivFin S
  let α : Fin (Nat.card S) → V24 := fun k => v (e.symm k)
  have hmem : ∀ k, α k ∈ rootsOf24 A := fun k => (e.symm k).1.2
  have hnorm : ∀ k, α k ⬝ᵥ α k = 4 := fun k => (hmem k).2
  have hpos : ∀ k, 0 < f (α k) := fun k => IsAddIndecomposable.baseOf_subset_pos v g (e.symm k).2
  have hpair : ∀ k l, k ≠ l → α k ⬝ᵥ α l = 0 ∨ α k ⬝ᵥ α l = -2 := by
    intro k l hkl
    have hne' : ((e.symm k : rootsOf24 A)) ≠ e.symm l := fun h => hkl (e.symm.injective (Subtype.ext h))
    have hsub := IsAddIndecomposable.pairwise_baseOf_sub_notMem v hvneg g hg (e.symm k).2 (e.symm l).2 hne'
    refine dot_root_root24 hA (hmem k) (hmem l) (fun h => hne' (Subtype.ext h)) (fun h => ?_)
      (fun h => hsub ⟨⟨_, h⟩, rfl⟩)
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
  let B : LinearMap.BilinForm ℚ V24 := dotProductBilin ℚ ℚ
  have hB : B.toQuadraticMap.PosDef := by
    intro x hx
    rw [LinearMap.BilinMap.toQuadraticMap_apply]
    show 0 < x ⬝ᵥ x
    exact lt_of_le_of_ne (dot_self_nonneg24 x) (Ne.symm (mt dotProduct_self_eq_zero.1 hx))
  have hn : Pairwise fun k l => B (α k) (α l) ≤ 0 := by
    intro k l hkl
    show α k ⬝ᵥ α l ≤ 0
    rcases hpair k l hkl with h | h <;> linarith
  have hindep : LinearIndependent ℚ α :=
    LinearMap.BilinForm.linearIndependent_of_pairwise_le_zero B hB f α hpos hn
  have hspan : ∀ r ∈ rootsOf24 A, ∃ c : Fin (Nat.card S) → ℤ, r = ∑ i, (c i : ℚ) • α i := by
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

namespace SimpleSystem24

variable {A : AddSubgroup V24} (S : SimpleSystem24 A)

/-- The vector of a coefficient vector. -/
def vec (c : Fin S.n → ℤ) : V24 := ∑ i, (c i : ℚ) • S.α i

theorem dot_vec (c : Fin S.n → ℤ) : S.vec c ⬝ᵥ S.vec c = 2 * ((c ⬝ᵥ (S.D.cartan *ᵥ c) : ℤ) : ℚ) := by
  simp only [vec, sum_dotProduct, dotProduct_sum, smul_dotProduct, dotProduct_smul, S.gram, smul_eq_mul]
  simp only [dotProduct, mulVec, Int.cast_sum, Int.cast_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [S.D.cartan_symm j i]
  ring

theorem vec_injective : Function.Injective S.vec := by
  intro c d h
  have h0 : ∑ i, (((c i - d i : ℤ)) : ℚ) • S.α i = 0 := by
    simp only [Int.cast_sub, sub_smul, Finset.sum_sub_distrib]
    exact sub_eq_zero.2 h
  funext i
  have := (Fintype.linearIndependent_iff.1 S.indep) (fun i => ((c i - d i : ℤ) : ℚ)) h0 i
  have : ((c i - d i : ℤ) : ℚ) = 0 := this
  have : c i - d i = 0 := by exact_mod_cast this
  omega

theorem vec_mem (c : Fin S.n → ℤ) : S.vec c ∈ A :=
  AddSubgroup.sum_mem _ fun i _ => by
    rw [Int.cast_smul_eq_zsmul]
    exact A.zsmul_mem (S.mem i).1 (c i)

/-- **The diagram of a simple system is positive definite.** -/
theorem posDef : S.D.PosDef := by
  intro c hc
  have hv : S.vec c ≠ 0 := fun h0 => hc (S.vec_injective (by rw [h0]; simp [vec]))
  have hpos : 0 < S.vec c ⬝ᵥ S.vec c :=
    lt_of_le_of_ne (dot_self_nonneg24 _) (Ne.symm (mt dotProduct_self_eq_zero.1 hv))
  rw [S.dot_vec] at hpos
  have : (0 : ℚ) < ((c ⬝ᵥ (S.D.cartan *ᵥ c) : ℤ) : ℚ) := by linarith
  exact_mod_cast this

/-- At most 24 simple roots. -/
theorem n_le : S.n ≤ 24 := by
  have := S.indep.fintype_card_le_finrank
  simpa using this

/-- **The roots of the lattice are the images of the roots of the diagram.** -/
theorem roots_eq : rootsOf24 A = S.vec '' S.D.roots := by
  ext r
  constructor
  · intro hr
    obtain ⟨c, rfl⟩ := S.span r hr
    refine ⟨c, ?_, rfl⟩
    have h4 := hr.2
    rw [show (∑ i, (c i : ℚ) • S.α i) = S.vec c from rfl, S.dot_vec] at h4
    show c ⬝ᵥ (S.D.cartan *ᵥ c) = 2
    have : (((c ⬝ᵥ (S.D.cartan *ᵥ c) : ℤ)) : ℚ) = 2 := by linarith
    exact_mod_cast this
  · rintro ⟨c, hc, rfl⟩
    refine ⟨S.vec_mem c, ?_⟩
    rw [S.dot_vec]
    have : c ⬝ᵥ (S.D.cartan *ᵥ c) = 2 := hc
    rw [this]
    norm_num

/-- **`r(1)` of the lattice is the number of roots of the diagram.** -/
theorem rL_eq : rL A 1 = S.D.roots.ncard := by
  rw [← ncard_rootsOf24, S.roots_eq, Set.ncard_image_of_injective _ S.vec_injective]

/-- **An even unimodular lattice with a root has 24 simple roots**: the roots span `ℚ²⁴` (`roots_span`). -/
theorem n_eq (hA : GoodLatN A) (hN : 0 < rL A 1) : S.n = 24 := by
  refine le_antisymm S.n_le ?_
  have htop : Submodule.span ℚ (Set.range S.α) = ⊤ := by
    by_contra hne
    obtain ⟨φ, hφ0, hφ⟩ : ∃ φ : Module.Dual ℚ V24, φ ≠ 0 ∧ ∀ x ∈ Submodule.span ℚ (Set.range S.α), φ x = 0 := by
      obtain ⟨φ, hφ1, hφ2⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 hne)
      exact ⟨φ, hφ1, fun x hx => hφ2 hx⟩
    let x : V24 := fun j => φ (Pi.single j 1)
    have hφx : ∀ y : V24, φ y = y ⬝ᵥ x := by
      intro y
      conv_lhs => rw [show y = ∑ j, y j • Pi.single j (1 : ℚ) by
        funext k; simp [Finset.sum_apply, Pi.single_apply]]
      simp [map_sum, dotProduct, x, smul_eq_mul]
    have hx : x = 0 := by
      refine roots_span hA hN fun r hr => ?_
      obtain ⟨c, rfl⟩ := S.span r hr
      rw [← hφx]
      exact hφ _ (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))
    apply hφ0
    refine LinearMap.ext fun y => ?_
    rw [hφx, hx, dotProduct_zero]
    rfl
  have h := finrank_span_eq_card S.indep
  rw [htop, finrank_top] at h
  simp at h
  omega

end SimpleSystem24

end RH.NiemeierClasses

#print axioms RH.NiemeierClasses.dot_root_root24
#print axioms RH.NiemeierClasses.simpleRoots24
#print axioms RH.NiemeierClasses.SimpleSystem24.dot_vec
#print axioms RH.NiemeierClasses.SimpleSystem24.vec_injective
#print axioms RH.NiemeierClasses.SimpleSystem24.posDef
#print axioms RH.NiemeierClasses.SimpleSystem24.n_le
#print axioms RH.NiemeierClasses.SimpleSystem24.roots_eq
#print axioms RH.NiemeierClasses.SimpleSystem24.rL_eq
#print axioms RH.NiemeierClasses.SimpleSystem24.n_eq
