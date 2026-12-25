import Vendor.Whole.Dec24.NiemeierClasses.DiagramDesign

/-!
# Simple roots and the design property over `ℝ`

Tom, 2026-12-25 (the Niemeier job, item 4, step 4: over `ℝ`). The root side of `SimpleRoots24.lean` and the frames of
`DiagramDesign.lean` with `ℚ²⁴` replaced by `ℝ²⁴`, the proofs word for word (as `WittRoots/WittReal.lean` does at rank 16).
What does not mention the lattice is used by name: `Decomp`, `roots_compDiag`, `good_of_connected_posDef`, `roots_eq_rank_mul`.

* `simpleRoots24`: simple roots of a lattice of `ℝ²⁴` with `x · y ∈ 2ℤ` and finitely many roots.
* **`coxeter_of_design`**: a frame with the design property splits into components of one Coxeter number `t / 4`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.NiemeierClasses.Real24

/-- The roots of a lattice of `ℝ²⁴`. -/
def rootsR24 (L : AddSubgroup (Fin 24 → ℝ)) : Set (Fin 24 → ℝ) := {r | r ∈ L ∧ r ⬝ᵥ r = 4}

section Simple

open Matrix Module Set RH.WittRoots

theorem dot_self_nonneg24 (x : (Fin 24 → ℝ)) : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)

/-- Serre's Lemma 3 in the lattice, on `ℝ²⁴`. -/
theorem dot_root_root24 {A : AddSubgroup (Fin 24 → ℝ)} (hA : ∀ x ∈ A, ∀ y ∈ A, ∃ t : ℤ, x ⬝ᵥ y = 2 * t)
    {r s : (Fin 24 → ℝ)} (hr : r ∈ rootsR24 A) (hs : s ∈ rootsR24 A) (hne : r ≠ s) (hneg : r ≠ -s)
    (hsub : r - s ∉ rootsR24 A) : r ⬝ᵥ s = 0 ∨ r ⬝ᵥ s = -2 := by
  obtain ⟨t, ht⟩ := hA r hr.1 s hs.1
  have h1 : (r - s) ⬝ᵥ (r - s) = 8 - 2 * (r ⬝ᵥ s) := by
    rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, hr.2, hs.2, dotProduct_comm s r]; ring
  have h2 : (r + s) ⬝ᵥ (r + s) = 8 + 2 * (r ⬝ᵥ s) := by
    rw [add_dotProduct, dotProduct_add, dotProduct_add, hr.2, hs.2, dotProduct_comm s r]; ring
  have n1 := dot_self_nonneg24 (r - s)
  have n2 := dot_self_nonneg24 (r + s)
  have hle : t ≤ 2 := by
    have : (t : ℝ) ≤ 2 := by linarith
    exact_mod_cast this
  have hge : -2 ≤ t := by
    have : (-2 : ℝ) ≤ t := by linarith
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

theorem neg_mem_rootsR24 {A : AddSubgroup (Fin 24 → ℝ)} {r : (Fin 24 → ℝ)} (hr : r ∈ rootsR24 A) : -r ∈ rootsR24 A :=
  ⟨A.neg_mem hr.1, by rw [neg_dotProduct_neg]; exact hr.2⟩

/-- Negation on the roots. -/
@[reducible] def rootsNeg24 (A : AddSubgroup (Fin 24 → ℝ)) : InvolutiveNeg (rootsR24 A) where
  neg r := ⟨-r.1, neg_mem_rootsR24 r.2⟩
  neg_neg r := Subtype.ext (neg_neg r.1)

/-- **Simple roots** of the roots of a lattice of `ℝ²⁴`. -/
structure SimpleSystem24 (A : AddSubgroup (Fin 24 → ℝ)) where
  n : ℕ
  α : Fin n → (Fin 24 → ℝ)
  mem : ∀ i, α i ∈ rootsR24 A
  D : Diagram n
  gram : ∀ i j, α i ⬝ᵥ α j = 2 * (D.cartan i j : ℝ)
  indep : LinearIndependent ℝ α
  span : ∀ r ∈ rootsR24 A, ∃ c : Fin n → ℤ, r = ∑ i, (c i : ℝ) • α i

/-- **Simple roots exist** for every lattice of `ℝ²⁴` with `x · y ∈ 2ℤ` and finitely many roots. -/
theorem simpleRoots24 (A : AddSubgroup (Fin 24 → ℝ)) (hA : ∀ x ∈ A, ∀ y ∈ A, ∃ t : ℤ, x ⬝ᵥ y = 2 * t)
    (hfin : (rootsR24 A).Finite) : Nonempty (SimpleSystem24 A) := by
  classical
  let _ : InvolutiveNeg (rootsR24 A) := rootsNeg24 A
  have : Finite (rootsR24 A) := hfin.to_subtype
  let v : rootsR24 A → (Fin 24 → ℝ) := Subtype.val
  have hv0 : ∀ i, v i ≠ 0 := fun i h => by
    have h4 : (i : (Fin 24 → ℝ)) ⬝ᵥ (i : (Fin 24 → ℝ)) = 4 := i.2.2
    have h0 : (i : (Fin 24 → ℝ)) = 0 := h
    rw [h0, dotProduct_zero] at h4
    norm_num at h4
  have hvneg : ∀ i, v (-i) = -(v i) := fun _ => rfl
  obtain ⟨f, hf⟩ := Module.exists_dual_forall_apply_ne_zero (K := ℝ) v hv0
  let g : (Fin 24 → ℝ) →+ ℝ := f.toAddMonoidHom
  have hg : ∀ i, g (v i) ≠ 0 := hf
  let S := IsAddIndecomposable.baseOf v g
  let e : S ≃ Fin (Nat.card S) := Finite.equivFin S
  let α : Fin (Nat.card S) → (Fin 24 → ℝ) := fun k => v (e.symm k)
  have hmem : ∀ k, α k ∈ rootsR24 A := fun k => (e.symm k).1.2
  have hnorm : ∀ k, α k ⬝ᵥ α k = 4 := fun k => (hmem k).2
  have hpos : ∀ k, 0 < f (α k) := fun k => IsAddIndecomposable.baseOf_subset_pos v g (e.symm k).2
  have hpair : ∀ k l, k ≠ l → α k ⬝ᵥ α l = 0 ∨ α k ⬝ᵥ α l = -2 := by
    intro k l hkl
    have hne' : ((e.symm k : rootsR24 A)) ≠ e.symm l := fun h => hkl (e.symm.injective (Subtype.ext h))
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
  have hgram : ∀ k l, α k ⬝ᵥ α l = 2 * (D.cartan k l : ℝ) := by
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
  let B : LinearMap.BilinForm ℝ (Fin 24 → ℝ) := dotProductBilin ℝ ℝ
  have hB : B.toQuadraticMap.PosDef := by
    intro x hx
    rw [LinearMap.BilinMap.toQuadraticMap_apply]
    show 0 < x ⬝ᵥ x
    exact lt_of_le_of_ne (dot_self_nonneg24 x) (Ne.symm (mt dotProduct_self_eq_zero.1 hx))
  have hn : Pairwise fun k l => B (α k) (α l) ≤ 0 := by
    intro k l hkl
    show α k ⬝ᵥ α l ≤ 0
    rcases hpair k l hkl with h | h <;> linarith
  have hindep : LinearIndependent ℝ α :=
    LinearMap.BilinForm.linearIndependent_of_pairwise_le_zero B hB f α hpos hn
  have hspan : ∀ r ∈ rootsR24 A, ∃ c : Fin (Nat.card S) → ℤ, r = ∑ i, (c i : ℝ) • α i := by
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

variable {A : AddSubgroup (Fin 24 → ℝ)} (S : SimpleSystem24 A)

/-- The vector of a coefficient vector. -/
def vec (c : Fin S.n → ℤ) : (Fin 24 → ℝ) := ∑ i, (c i : ℝ) • S.α i

theorem dot_vec (c : Fin S.n → ℤ) : S.vec c ⬝ᵥ S.vec c = 2 * ((c ⬝ᵥ (S.D.cartan *ᵥ c) : ℤ) : ℝ) := by
  simp only [vec, sum_dotProduct, dotProduct_sum, smul_dotProduct, dotProduct_smul, S.gram, smul_eq_mul]
  simp only [dotProduct, mulVec, Int.cast_sum, Int.cast_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [S.D.cartan_symm j i]
  ring

theorem vec_injective : Function.Injective S.vec := by
  intro c d h
  have h0 : ∑ i, (((c i - d i : ℤ)) : ℝ) • S.α i = 0 := by
    simp only [Int.cast_sub, sub_smul, Finset.sum_sub_distrib]
    exact sub_eq_zero.2 h
  funext i
  have := (Fintype.linearIndependent_iff.1 S.indep) (fun i => ((c i - d i : ℤ) : ℝ)) h0 i
  have : ((c i - d i : ℤ) : ℝ) = 0 := this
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
  have : (0 : ℝ) < ((c ⬝ᵥ (S.D.cartan *ᵥ c) : ℤ) : ℝ) := by linarith
  exact_mod_cast this

/-- At most 24 simple roots. -/
theorem n_le : S.n ≤ 24 := by
  have := S.indep.fintype_card_le_finrank
  simpa using this

/-- **The roots of the lattice are the images of the roots of the diagram.** -/
theorem roots_eq : rootsR24 A = S.vec '' S.D.roots := by
  ext r
  constructor
  · intro hr
    obtain ⟨c, rfl⟩ := S.span r hr
    refine ⟨c, ?_, rfl⟩
    have h4 := hr.2
    rw [show (∑ i, (c i : ℝ) • S.α i) = S.vec c from rfl, S.dot_vec] at h4
    show c ⬝ᵥ (S.D.cartan *ᵥ c) = 2
    have : (((c ⬝ᵥ (S.D.cartan *ᵥ c) : ℤ)) : ℝ) = 2 := by linarith
    exact_mod_cast this
  · rintro ⟨c, hc, rfl⟩
    refine ⟨S.vec_mem c, ?_⟩
    rw [S.dot_vec]
    have : c ⬝ᵥ (S.D.cartan *ᵥ c) = 2 := hc
    rw [this]
    norm_num

end SimpleSystem24

end Simple

section Design

open Matrix RH.WittRoots RH.WittRoots.Diagram RH.Rank24Ladder RH.Rank24Ladder.RootComp

/-- Vectors of `ℝ²⁴` with the Gram matrix `2 (2I − A)` of a diagram. -/
structure Frame24 (m : ℕ) where
  α : Fin m → Fin 24 → ℝ
  D : Diagram m
  gram : ∀ i j, α i ⬝ᵥ α j = 2 * (D.cartan i j : ℝ)
  indep : LinearIndependent ℝ α

namespace Frame24

variable {m : ℕ} (F : Frame24 m)

def vec (c : Fin m → ℤ) : Fin 24 → ℝ := ∑ i, (c i : ℝ) • F.α i

/-- The roots of the frame. -/
def R : Set (Fin 24 → ℝ) := F.vec '' F.D.roots

/-- The span of the frame. -/
def W : Submodule ℝ (Fin 24 → ℝ) := Submodule.span ℝ (Set.range F.α)

/-- **The design property** with constant `t`. -/
def Design (t : ℝ) : Prop := ∀ x ∈ F.W, ∑ᶠ r ∈ F.R, (r ⬝ᵥ x) ^ 2 = t * (x ⬝ᵥ x)

theorem dot_vec (c : Fin m → ℤ) : F.vec c ⬝ᵥ F.vec c = 2 * ((c ⬝ᵥ (F.D.cartan *ᵥ c) : ℤ) : ℝ) := by
  simp only [vec, sum_dotProduct, dotProduct_sum, smul_dotProduct, dotProduct_smul, F.gram, smul_eq_mul]
  simp only [dotProduct, mulVec, Int.cast_sum, Int.cast_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [F.D.cartan_symm j i]
  ring

theorem vec_injective : Function.Injective F.vec := by
  intro c d h
  have h0 : ∑ i, (((c i - d i : ℤ)) : ℝ) • F.α i = 0 := by
    simp only [Int.cast_sub, sub_smul, Finset.sum_sub_distrib]
    exact sub_eq_zero.2 h
  funext i
  have := (Fintype.linearIndependent_iff.1 F.indep) (fun i => ((c i - d i : ℤ) : ℝ)) h0 i
  have : ((c i - d i : ℤ) : ℝ) = 0 := this
  have : c i - d i = 0 := by exact_mod_cast this
  omega

theorem vec_mem_W (c : Fin m → ℤ) : F.vec c ∈ F.W :=
  Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

theorem posDef : F.D.PosDef := by
  intro c hc
  have hv : F.vec c ≠ 0 := fun h0 => hc (F.vec_injective (by rw [h0]; simp [vec]))
  have hpos : 0 < F.vec c ⬝ᵥ F.vec c :=
    lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg _) (Ne.symm (mt dotProduct_self_eq_zero.1 hv))
  rw [F.dot_vec] at hpos
  have : (0 : ℝ) < ((c ⬝ᵥ (F.D.cartan *ᵥ c) : ℤ) : ℝ) := by linarith
  exact_mod_cast this

theorem norm_of_mem_R {r : Fin 24 → ℝ} (hr : r ∈ F.R) : r ⬝ᵥ r = 4 := by
  obtain ⟨c, hc, rfl⟩ := hr
  rw [F.dot_vec]
  have : c ⬝ᵥ (F.D.cartan *ᵥ c) = 2 := hc
  rw [this]
  norm_num

theorem ncard_R : F.R.ncard = F.D.roots.ncard := Set.ncard_image_of_injective _ F.vec_injective

/-- **The trace of the design property**: `4 #roots = t m`. -/
theorem trace (t : ℝ) (hfin : F.D.roots.Finite) (hd : F.Design t) : 4 * (F.D.roots.ncard : ℝ) = t * m := by
  classical
  have hRfin : F.R.Finite := hfin.image _
  set Rf := hRfin.toFinset with hRf
  have hmemR : ∀ r, r ∈ Rf ↔ r ∈ F.R := fun r => Set.Finite.mem_toFinset hRfin
  have hd' : ∀ x ∈ F.W, ∑ r ∈ Rf, (r ⬝ᵥ x) ^ 2 = t * (x ⬝ᵥ x) := fun x hx => by
    rw [← finsum_mem_eq_finite_toFinset_sum _ hRfin]; exact hd x hx
  have hpol : ∀ x ∈ F.W, ∀ y ∈ F.W, ∑ r ∈ Rf, (r ⬝ᵥ x) * (r ⬝ᵥ y) = t * (x ⬝ᵥ y) := by
    intro x hx y hy
    have h1 := hd' (x + y) (F.W.add_mem hx hy)
    have h2 := hd' x hx
    have h3 := hd' y hy
    have e1 : ∑ r ∈ Rf, (r ⬝ᵥ (x + y)) ^ 2 =
        ∑ r ∈ Rf, (r ⬝ᵥ x) ^ 2 + 2 * ∑ r ∈ Rf, (r ⬝ᵥ x) * (r ⬝ᵥ y) + ∑ r ∈ Rf, (r ⬝ᵥ y) ^ 2 := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [dotProduct_add]; ring
    have e2 : (x + y) ⬝ᵥ (x + y) = x ⬝ᵥ x + 2 * (x ⬝ᵥ y) + y ⬝ᵥ y := by
      rw [add_dotProduct, dotProduct_add, dotProduct_add, dotProduct_comm y x]; ring
    rw [e1, e2, h2, h3] at h1
    linarith
  -- the dual basis of the span
  let φ : F.W →ₗ[ℝ] (Fin m → ℝ) :=
    { toFun := fun w k => (w : Fin 24 → ℝ) ⬝ᵥ F.α k
      map_add' := fun a b => by funext k; simp [add_dotProduct]
      map_smul' := fun c a => by funext k; simp [smul_dotProduct] }
  have hinj : Function.Injective φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro w hw
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 w.2
    have hz : ∀ k, (w : Fin 24 → ℝ) ⬝ᵥ F.α k = 0 := fun k => congrFun hw k
    have : (w : Fin 24 → ℝ) ⬝ᵥ (w : Fin 24 → ℝ) = 0 := by
      conv_lhs => arg 2; rw [← hc]
      simp [dotProduct_sum, dotProduct_smul, hz]
    exact Subtype.ext (dotProduct_self_eq_zero.1 this)
  have hdim : Module.finrank ℝ F.W = Module.finrank ℝ (Fin m → ℝ) := by
    rw [W, finrank_span_eq_card F.indep]; simp
  have hsurj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).1 hinj
  choose β hβ using fun j => hsurj (Pi.single j 1)
  have hβα : ∀ j k, (β j : Fin 24 → ℝ) ⬝ᵥ F.α k = if k = j then 1 else 0 := fun j k => by
    have := congrFun (hβ j) k
    simpa [φ, Pi.single_apply] using this
  have hexp : ∀ r ∈ F.W, r ⬝ᵥ r = ∑ j, (r ⬝ᵥ (β j : Fin 24 → ℝ)) * (r ⬝ᵥ F.α j) := by
    intro r hr
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hr
    have hc : ∀ l, (∑ i, c i • F.α i) ⬝ᵥ (β l : Fin 24 → ℝ) = c l := by
      intro l
      rw [sum_dotProduct]
      simp only [smul_dotProduct, dotProduct_comm (F.α _) (β l : Fin 24 → ℝ), hβα, smul_eq_mul, mul_ite, mul_one,
        mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    simp only [hc]
    conv_lhs => arg 2; skip
    rw [dotProduct_comm, sum_dotProduct]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [smul_dotProduct, smul_eq_mul, dotProduct_comm]
  have hRW : ∀ r ∈ Rf, r ∈ F.W := fun r hr => by
    obtain ⟨c, -, rfl⟩ := (hmemR r).1 hr
    exact F.vec_mem_W c
  have hsum : ∑ r ∈ Rf, r ⬝ᵥ r = t * m := by
    calc ∑ r ∈ Rf, r ⬝ᵥ r = ∑ r ∈ Rf, ∑ j, (r ⬝ᵥ (β j : Fin 24 → ℝ)) * (r ⬝ᵥ F.α j) :=
          Finset.sum_congr rfl fun r hr => hexp r (hRW r hr)
      _ = ∑ j, ∑ r ∈ Rf, (r ⬝ᵥ (β j : Fin 24 → ℝ)) * (r ⬝ᵥ F.α j) := Finset.sum_comm
      _ = ∑ j : Fin m, t * ((β j : Fin 24 → ℝ) ⬝ᵥ F.α j) :=
          Finset.sum_congr rfl fun j _ => hpol _ (β j).2 _ (Submodule.subset_span ⟨j, rfl⟩)
      _ = t * m := by simp [hβα, mul_comm]
  have h4 : ∑ r ∈ Rf, r ⬝ᵥ r = 4 * (Rf.card : ℝ) := by
    rw [Finset.sum_congr rfl fun r hr => F.norm_of_mem_R ((hmemR r).1 hr)]
    simp [mul_comm]
  have hcard : (Rf.card : ℝ) = F.D.roots.ncard := by
    rw [← F.ncard_R, Set.ncard_eq_toFinset_card _ hRfin]
  rw [← hcard, ← h4, hsum]

/-! ## Relabelling and blocks -/

/-- The frame relabelled along `e`. -/
def relab {m' : ℕ} (D' : Diagram m') (e : Fin m' ≃ Fin m) (h : Relab F.D D' e) : Frame24 m' where
  α := F.α ∘ e
  D := D'
  gram i j := by simp only [Function.comp, F.gram, h.cartan]
  indep := F.indep.comp e e.injective

variable {F}

theorem relab_R {m' : ℕ} {D' : Diagram m'} {e : Fin m' ≃ Fin m} (h : Relab F.D D' e) : (F.relab D' e h).R = F.R := by
  ext r
  simp only [R, relab, h.roots_eq, Set.mem_image, exists_exists_and_eq_and]
  refine exists_congr fun c => and_congr_right fun _ => ?_
  change (∑ i, ((c (e i) : ℤ) : ℝ) • F.α (e i)) = r ↔ (∑ i, (c i : ℝ) • F.α i) = r
  rw [Equiv.sum_comp e (fun j => (c j : ℝ) • F.α j)]

theorem relab_W {m' : ℕ} {D' : Diagram m'} {e : Fin m' ≃ Fin m} (h : Relab F.D D' e) : (F.relab D' e h).W = F.W := by
  simp only [W, relab, e.surjective.range_comp]

theorem relab_design {m' : ℕ} {D' : Diagram m'} {e : Fin m' ≃ Fin m} (h : Relab F.D D' e) {t : ℝ} (hd : F.Design t) :
    (F.relab D' e h).Design t := by
  intro x hx
  rw [relab_R h]
  exact hd x (by rwa [relab_W h] at hx)

variable {a b : ℕ}

/-- The left block of a frame on an orthogonal sum. -/
def left (F : Frame24 (a + b)) (D1 : Diagram a) (D2 : Diagram b) (hD : F.D = sumD D1 D2) : Frame24 a where
  α := F.α ∘ Fin.castAdd b
  D := D1
  gram i j := by
    have := F.gram (Fin.castAdd b i) (Fin.castAdd b j)
    rw [hD, cartan_sumD_ll] at this
    exact this
  indep := F.indep.comp _ (Fin.castAdd_injective a b)

/-- The right block. -/
def right (F : Frame24 (a + b)) (D1 : Diagram a) (D2 : Diagram b) (hD : F.D = sumD D1 D2) : Frame24 b where
  α := F.α ∘ Fin.natAdd a
  D := D2
  gram i j := by
    have := F.gram (Fin.natAdd a i) (Fin.natAdd a j)
    rw [hD, cartan_sumD_rr] at this
    exact this
  indep := F.indep.comp _ (Fin.natAdd_injective b a)

section Blocks

variable (F : Frame24 (a + b)) (D1 : Diagram a) (D2 : Diagram b) (hD : F.D = sumD D1 D2)

theorem vec_left (c : Fin a → ℤ) : F.vec (Fin.append c 0) = (F.left D1 D2 hD).vec c := by
  simp [vec, left, Fin.sum_univ_add, Fin.append_left, Fin.append_right]

theorem vec_right (c : Fin b → ℤ) : F.vec (Fin.append 0 c) = (F.right D1 D2 hD).vec c := by
  simp [vec, right, Fin.sum_univ_add, Fin.append_left, Fin.append_right]

theorem R_split : F.R = (F.left D1 D2 hD).R ∪ (F.right D1 D2 hD).R := by
  have h : (sumD D1 D2).roots = (fun c => Fin.append c 0) '' D1.roots ∪ (fun c => Fin.append 0 c) '' D2.roots :=
    roots_sumD (D1 := D1) (D2 := D2) (F.left D1 D2 hD).posDef (F.right D1 D2 hD).posDef
  simp only [R]
  rw [hD, h, Set.image_union, Set.image_image, Set.image_image]
  simp only [vec_left F D1 D2 hD, vec_right F D1 D2 hD]
  rfl

theorem orth_right (j : Fin b) : ∀ x ∈ (F.left D1 D2 hD).W, F.α (Fin.natAdd a j) ⬝ᵥ x = 0 := by
  intro x hx
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨i, rfl⟩ := hy
    show F.α (Fin.natAdd a j) ⬝ᵥ F.α (Fin.castAdd b i) = 0
    rw [F.gram, hD, cartan_sumD_rl]; simp
  | zero => simp
  | add x y _ _ hx hy => rw [dotProduct_add, hx, hy, add_zero]
  | smul c x _ hx => rw [dotProduct_smul, hx, smul_zero]

theorem orth_left (i : Fin a) : ∀ x ∈ (F.right D1 D2 hD).W, F.α (Fin.castAdd b i) ⬝ᵥ x = 0 := by
  intro x hx
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨j, rfl⟩ := hy
    show F.α (Fin.castAdd b i) ⬝ᵥ F.α (Fin.natAdd a j) = 0
    rw [F.gram, hD, cartan_sumD_lr]; simp
  | zero => simp
  | add x y _ _ hx hy => rw [dotProduct_add, hx, hy, add_zero]
  | smul c x _ hx => rw [dotProduct_smul, hx, smul_zero]

theorem R_right_orth {r : Fin 24 → ℝ} (hr : r ∈ (F.right D1 D2 hD).R) {x : Fin 24 → ℝ}
    (hx : x ∈ (F.left D1 D2 hD).W) : r ⬝ᵥ x = 0 := by
  obtain ⟨c, -, rfl⟩ := hr
  simp only [vec, right, Function.comp, sum_dotProduct, smul_dotProduct, orth_right F D1 D2 hD _ x hx, smul_zero,
    Finset.sum_const_zero]

theorem R_left_orth {r : Fin 24 → ℝ} (hr : r ∈ (F.left D1 D2 hD).R) {x : Fin 24 → ℝ}
    (hx : x ∈ (F.right D1 D2 hD).W) : r ⬝ᵥ x = 0 := by
  obtain ⟨c, -, rfl⟩ := hr
  simp only [vec, left, Function.comp, sum_dotProduct, smul_dotProduct, orth_left F D1 D2 hD _ x hx, smul_zero,
    Finset.sum_const_zero]

theorem R_disjoint : Disjoint (F.left D1 D2 hD).R (F.right D1 D2 hD).R := by
  rw [Set.disjoint_left]
  intro r hl hr
  obtain ⟨c, -, rfl⟩ := hl
  have h1 := R_right_orth F D1 D2 hD hr ((F.left D1 D2 hD).vec_mem_W c)
  have h2 := (F.right D1 D2 hD).norm_of_mem_R hr
  rw [h1] at h2
  norm_num at h2

theorem left_W_le : (F.left D1 D2 hD).W ≤ F.W :=
  Submodule.span_mono (by rintro _ ⟨i, rfl⟩; exact ⟨_, rfl⟩)

theorem right_W_le : (F.right D1 D2 hD).W ≤ F.W :=
  Submodule.span_mono (by rintro _ ⟨i, rfl⟩; exact ⟨_, rfl⟩)

theorem left_fin (hfin : F.D.roots.Finite) : (F.left D1 D2 hD).D.roots.Finite := by
  have hR : F.R.Finite := hfin.image _
  rw [R_split F D1 D2 hD] at hR
  exact (hR.subset Set.subset_union_left).of_finite_image (F.left D1 D2 hD).vec_injective.injOn

theorem right_fin (hfin : F.D.roots.Finite) : (F.right D1 D2 hD).D.roots.Finite := by
  have hR : F.R.Finite := hfin.image _
  rw [R_split F D1 D2 hD] at hR
  exact (hR.subset Set.subset_union_right).of_finite_image (F.right D1 D2 hD).vec_injective.injOn

theorem left_design (hfin : F.D.roots.Finite) {t : ℝ} (hd : F.Design t) : (F.left D1 D2 hD).Design t := by
  intro x hx
  have h := hd x (left_W_le F D1 D2 hD hx)
  rw [R_split F D1 D2 hD, finsum_mem_union (R_disjoint F D1 D2 hD) ((left_fin F D1 D2 hD hfin).image _)
    ((right_fin F D1 D2 hD hfin).image _)] at h
  have hz : ∑ᶠ r ∈ (F.right D1 D2 hD).R, (r ⬝ᵥ x) ^ 2 = 0 :=
    finsum_mem_eq_zero_of_forall_eq_zero fun r hr => by rw [R_right_orth F D1 D2 hD hr hx]; ring
  rw [hz, add_zero] at h
  exact h

theorem right_design (hfin : F.D.roots.Finite) {t : ℝ} (hd : F.Design t) : (F.right D1 D2 hD).Design t := by
  intro x hx
  have h := hd x (right_W_le F D1 D2 hD hx)
  rw [R_split F D1 D2 hD, finsum_mem_union (R_disjoint F D1 D2 hD) ((left_fin F D1 D2 hD hfin).image _)
    ((right_fin F D1 D2 hD hfin).image _)] at h
  have hz : ∑ᶠ r ∈ (F.left D1 D2 hD).R, (r ⬝ᵥ x) ^ 2 = 0 :=
    finsum_mem_eq_zero_of_forall_eq_zero fun r hr => by rw [R_left_orth F D1 D2 hD hr hx]; ring
  rw [hz, zero_add] at h
  exact h

end Blocks

end Frame24

/-! ## The decomposition -/

theorem single_conclusion {m : ℕ} (F : Frame24 m) (t : ℝ) (hfin : F.D.roots.Finite) (hd : F.Design t)
    (c : RootComp) (hcv : compValid c) (σ : Fin c.rank ≃ Fin m) (hσ : Relab F.D (compDiag c) σ) :
    ∃ cs : List RootComp, Decomp F.D cs ∧ (∀ c ∈ cs, compValid c ∧ 4 * (c.roots : ℝ) = t * c.rank) ∧
      (cs.map RootComp.rank).sum = m ∧ F.D.roots.ncard = (cs.map RootComp.roots).sum := by
  have hm : c.rank = m := by simpa using Fintype.card_congr σ
  have hne : c ≠ D 0 ∧ c ≠ D 1 := by
    constructor <;> rintro rfl <;> simp [compValid] at hcv
  have hc := roots_compDiag c hne (hσ.posDef F.posDef)
  have htr := F.trace t hfin hd
  refine ⟨[c], Decomp.single F.D c σ hσ, ?_, by simp [hm], ?_⟩
  · intro c' hc'
    rw [List.mem_singleton] at hc'
    subst hc'
    refine ⟨hcv, ?_⟩
    rw [← hc.2, hσ.ncard, htr, hm]
  · rw [← hσ.ncard, hc.2]
    simp

/-- **A frame with the design property decomposes into components with `4 · roots = t · rank`.** -/
theorem decomp_of_design : ∀ (m : ℕ) (F : Frame24 m) (t : ℝ), F.D.roots.Finite → F.Design t →
    ∃ cs : List RootComp, Decomp F.D cs ∧ (∀ c ∈ cs, compValid c ∧ 4 * (c.roots : ℝ) = t * c.rank) ∧
      (cs.map RootComp.rank).sum = m ∧ F.D.roots.ncard = (cs.map RootComp.roots).sum := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro F t hfin hd
  rcases Nat.eq_zero_or_pos m with rfl | hpos
  · exact ⟨[], Decomp.nil _, by simp, rfl, by rw [roots_empty]; simp⟩
  by_cases hconn : F.D.Connected
  · obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    rcases good_of_connected_posDef k F.D hconn F.posDef with h | ⟨h4, h⟩ | ⟨hk, h⟩
    · obtain ⟨σ, hσ⟩ := relab_of_iso h
      exact single_conclusion F t hfin hd (A (k + 1)) (by simp [compValid]) σ hσ
    · obtain ⟨σ, hσ⟩ := relab_of_iso h
      exact single_conclusion F t hfin hd (D (k + 1)) (by simp [compValid]; omega) σ hσ
    · obtain ⟨σ, hσ⟩ := relab_of_iso h
      rcases hk with hk | hk | hk
      · obtain rfl : k = 5 := by omega
        exact single_conclusion F t hfin hd E6 trivial σ hσ
      · obtain rfl : k = 6 := by omega
        exact single_conclusion F t hfin hd E7 trivial σ hσ
      · obtain rfl : k = 7 := by omega
        exact single_conclusion F t hfin hd E8 trivial σ hσ
  · obtain ⟨a, b, ha, hb, hab, D1, D2, e, he⟩ := exists_split F.D hconn
    subst hab
    let F' := F.relab (sumD D1 D2) e he
    have hfin' : F'.D.roots.Finite := he.finite_iff.2 hfin
    have hd' : F'.Design t := Frame24.relab_design he hd
    have hD : F'.D = sumD D1 D2 := rfl
    obtain ⟨cs1, h1, v1, r1, n1⟩ := ih a (by omega) (F'.left D1 D2 hD) t (Frame24.left_fin F' D1 D2 hD hfin')
      (Frame24.left_design F' D1 D2 hD hfin' hd')
    obtain ⟨cs2, h2, v2, r2, n2⟩ := ih b (by omega) (F'.right D1 D2 hD) t (Frame24.right_fin F' D1 D2 hD hfin')
      (Frame24.right_design F' D1 D2 hD hfin' hd')
    refine ⟨cs1 ++ cs2, Decomp.split F.D D1 D2 e he cs1 cs2 h1 h2, fun c hc => ?_, ?_, ?_⟩
    · rcases List.mem_append.1 hc with hc | hc
      · exact v1 c hc
      · exact v2 c hc
    · simp only [List.map_append, List.sum_append]
      rw [r1, r2]
    · have hP := (Frame24.left F' D1 D2 hD).posDef
      have hQ := (Frame24.right F' D1 D2 hD).posDef
      have hS := card_sumD (D1 := D1) (D2 := D2) hP hQ (Frame24.left_fin F' D1 D2 hD hfin') (Frame24.right_fin F' D1 D2 hD hfin')
      rw [← he.ncard, hS.2]
      simp only [List.map_append, List.sum_append]
      rw [← n1, ← n2]
      rfl

/-- **Every component of a frame with the design property has Coxeter number `t / 4`.** -/
theorem coxeter_of_design {m : ℕ} (F : Frame24 m) (t : ℝ) (hfin : F.D.roots.Finite) (hd : F.Design t) :
    ∃ cs : List RootComp, Decomp F.D cs ∧ (∀ c ∈ cs, compValid c ∧ 4 * (c.coxeter : ℝ) = t) ∧
      (cs.map RootComp.rank).sum = m ∧ F.D.roots.ncard = (cs.map RootComp.roots).sum := by
  obtain ⟨cs, h1, h2, h3, h4⟩ := decomp_of_design m F t hfin hd
  refine ⟨cs, h1, fun c hc => ⟨(h2 c hc).1, ?_⟩, h3, h4⟩
  have h := (h2 c hc).2
  rw [roots_eq_rank_mul c (h2 c hc).1] at h
  have hr : (0 : ℝ) < c.rank := by exact_mod_cast rank_pos (h2 c hc).1
  push_cast at h
  nlinarith [h]

end Design

end RH.NiemeierClasses.Real24

#print axioms RH.NiemeierClasses.Real24.simpleRoots24
#print axioms RH.NiemeierClasses.Real24.SimpleSystem24.roots_eq
#print axioms RH.NiemeierClasses.Real24.Frame24.trace
#print axioms RH.NiemeierClasses.Real24.decomp_of_design
#print axioms RH.NiemeierClasses.Real24.coxeter_of_design
