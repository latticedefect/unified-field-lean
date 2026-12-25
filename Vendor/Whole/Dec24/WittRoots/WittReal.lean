import Vendor.Whole.Dec24.WittRoots.RealInterface
import Vendor.Whole.Dec24.WittRoots.RootSide

/-!
# Witt's classification in rank 16 over `ℝ`: `WittR`

Target of this file: `WittR` (`RealInterface.lean`). Every even unimodular lattice `L` of `ℝ¹⁶` (form `½ x · y`,
`RH.GlobalShtuka.IsEvenUnimodular` at `n = 16`) with finitely many roots, 480 of them, is isometric to
`e8e8R = (latA H2).map realOf` or to `d16R = (latA d16Gen).map realOf`.

Found in the tree and used by name:

* the rational root side (`RootSide.lean`, `SimpleRoots.lean`): its proofs carry over to `ℝ` word for word, and are
  repeated here over `ℝ` (`dot_root_rootR`, `simpleRootsR`, `SimpleSystemR.posDef`, `SimpleSystemR.ncard_le`,
  `gram_of_isoR`), with the Mathlib lemmas named there (`Module.exists_dual_forall_apply_ne_zero`,
  `IsAddIndecomposable.baseOf`, `AddSubgroup.closure_image_isAddIndecomposable_baseOf`,
  `IsAddIndecomposable.pairwise_baseOf_sub_notMem`, `LinearMap.BilinForm.linearIndependent_of_pairwise_le_zero`);
* `rootBound`, `rootBound480` on `classifyConnected` (`RootBound.lean`, `Classify.lean`): the diagram is `E₈ + E₈` or `D₁₆`;
* `identify_e8e8`, `identify_d16` (`Identify.lean`) on the rational lattice, with the rational frames `ME B`, `MD B`
  (`Identify.ME_gram`, `Identify.MD_gram`, `Cert.hgram`) and the inverses `CiE`, `½ K2` of the Cartan matrices
  (`Identify.CE_CiE`, `Identify.qCD_K2`); the frame calculus is `Identify.frame_mul`, `frame_expand`, `exists_isom` over `ℝ`.

The new step is the passage from `ℝ` to `ℚ` (`isometricR_of_frame`): with `α` real simple roots in `L` of Cartan matrix
`K` and `F` a rational frame of Gram matrix `2 K`, the real isometry `f` with `f αᵢ = Fᵢ` carries `L` onto a lattice `L'`
containing the frame `F`. An integral lattice containing a frame lies in its `ℚ`-span: `x · Fᵢ ∈ 2ℤ` gives
`x = (½ F x) K⁻¹ F` (`eq_realOf`), rational. So `L' = A'.map realOf` with `A' = L'.comap realOf` an even unimodular
lattice of `ℚ¹⁶` containing `F` (`GoodLat A'`); the rational identification gives `ψ` with `A'.map ψ = latA gen`, and `ψ`
acts on `ℝ¹⁶` by its own rational matrix (`extendR`), so `L.map (ψ_ℝ ∘ f) = (latA gen).map realOf`.
-/

set_option autoImplicit false

namespace RH.WittRoots

open Matrix Module Set RH.D16Rung RH.CodeLadder

namespace WittReal

/-! ## 1. Simple roots over `ℝ` -/

theorem dot_self_nonneg_real (x : Fin 16 → ℝ) : 0 ≤ x ⬝ᵥ x :=
  Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)

/-- `x · y ∈ 2ℤ` on an even unimodular lattice of `ℝ¹⁶`: the dual clause read from right to left. -/
theorem integral_of {L : AddSubgroup (Fin 16 → ℝ)} (hL : EvenUnimodR L) :
    ∀ x ∈ L, ∀ y ∈ L, ∃ z : ℤ, x ⬝ᵥ y = 2 * z :=
  fun x hx => (hL.2 x).2 hx

theorem neg_mem_rootsR {L : AddSubgroup (Fin 16 → ℝ)} {r : Fin 16 → ℝ} (h : r ∈ rootsR L) : -r ∈ rootsR L :=
  ⟨L.neg_mem h.1, by rw [neg_dotProduct_neg]; exact h.2⟩

/-- **Serre's Lemma 3 in a lattice of `ℝ¹⁶`** (`dot_root_root` over `ℝ`). -/
theorem dot_root_rootR {L : AddSubgroup (Fin 16 → ℝ)} (hA : ∀ x ∈ L, ∀ y ∈ L, ∃ t : ℤ, x ⬝ᵥ y = 2 * t)
    {r s : Fin 16 → ℝ} (hr : r ∈ rootsR L) (hs : s ∈ rootsR L) (hne : r ≠ s) (hneg : r ≠ -s)
    (hsub : r - s ∉ rootsR L) : r ⬝ᵥ s = 0 ∨ r ⬝ᵥ s = -2 := by
  obtain ⟨t, ht⟩ := hA r hr.1 s hs.1
  have h1 : (r - s) ⬝ᵥ (r - s) = 8 - 2 * (r ⬝ᵥ s) := by
    rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, hr.2, hs.2, dotProduct_comm s r]; ring
  have h2 : (r + s) ⬝ᵥ (r + s) = 8 + 2 * (r ⬝ᵥ s) := by
    rw [add_dotProduct, dotProduct_add, dotProduct_add, hr.2, hs.2, dotProduct_comm s r]; ring
  have n1 := dot_self_nonneg_real (r - s)
  have n2 := dot_self_nonneg_real (r + s)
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
    refine ⟨L.sub_mem hr.1 hs.1, ?_⟩
    rw [h1, ht]; norm_num
  have : t = 0 ∨ t = -1 := by omega
  rcases this with rfl | rfl
  · left; rw [ht]; norm_num
  · right; rw [ht]; norm_num

/-- Negation on the roots of `L`. -/
@[reducible] def rootsNegR (L : AddSubgroup (Fin 16 → ℝ)) : InvolutiveNeg (rootsR L) where
  neg r := ⟨-r.1, neg_mem_rootsR r.2⟩
  neg_neg r := Subtype.ext (neg_neg r.1)

/-- **Simple roots of a lattice of `ℝ¹⁶`** (`SimpleSystem` over `ℝ`): linearly independent roots `α i` with Gram matrix
`2 (2I − A)` for a diagram `D`, every root an integer combination of them. -/
structure SimpleSystemR (L : AddSubgroup (Fin 16 → ℝ)) where
  n : ℕ
  α : Fin n → Fin 16 → ℝ
  mem : ∀ i, α i ∈ rootsR L
  D : Diagram n
  gram : ∀ i j, α i ⬝ᵥ α j = 2 * (D.cartan i j : ℝ)
  indep : LinearIndependent ℝ α
  span : ∀ r ∈ rootsR L, ∃ c : Fin n → ℤ, r = ∑ i, (c i : ℝ) • α i

/-- **Simple roots exist over `ℝ`** (`simpleRootsExist` over `ℝ`): for every subgroup `L` of `ℝ¹⁶` with `x · y ∈ 2ℤ`
and finitely many roots, the indecomposable positive roots for a functional nonzero on every root. -/
theorem simpleRootsR {L : AddSubgroup (Fin 16 → ℝ)} (hA : ∀ x ∈ L, ∀ y ∈ L, ∃ t : ℤ, x ⬝ᵥ y = 2 * t)
    (hfin : (rootsR L).Finite) : Nonempty (SimpleSystemR L) := by
  classical
  let _ : InvolutiveNeg (rootsR L) := rootsNegR L
  have : Finite (rootsR L) := hfin.to_subtype
  let v : rootsR L → Fin 16 → ℝ := Subtype.val
  have hv0 : ∀ i, v i ≠ 0 := fun i h => by
    have h4 : (i : Fin 16 → ℝ) ⬝ᵥ (i : Fin 16 → ℝ) = 4 := i.2.2
    have h0 : (i : Fin 16 → ℝ) = 0 := h
    rw [h0, dotProduct_zero] at h4
    norm_num at h4
  have hvneg : ∀ i, v (-i) = -(v i) := fun _ => rfl
  obtain ⟨f, hf⟩ := Module.exists_dual_forall_apply_ne_zero (K := ℝ) v hv0
  let g : (Fin 16 → ℝ) →+ ℝ := f.toAddMonoidHom
  have hg : ∀ i, g (v i) ≠ 0 := hf
  let S := IsAddIndecomposable.baseOf v g
  let e : S ≃ Fin (Nat.card S) := Finite.equivFin S
  let α : Fin (Nat.card S) → Fin 16 → ℝ := fun k => v (e.symm k)
  have hmem : ∀ k, α k ∈ rootsR L := fun k => (e.symm k).1.2
  have hnorm : ∀ k, α k ⬝ᵥ α k = 4 := fun k => (hmem k).2
  have hpos : ∀ k, 0 < f (α k) := fun k => IsAddIndecomposable.baseOf_subset_pos v g (e.symm k).2
  have hpair : ∀ k l, k ≠ l → α k ⬝ᵥ α l = 0 ∨ α k ⬝ᵥ α l = -2 := by
    intro k l hkl
    have hne' : ((e.symm k : rootsR L)) ≠ e.symm l := fun h => hkl (e.symm.injective (Subtype.ext h))
    have hsub := IsAddIndecomposable.pairwise_baseOf_sub_notMem v hvneg g hg (e.symm k).2 (e.symm l).2 hne'
    refine dot_root_rootR hA (hmem k) (hmem l) (fun h => hne' (Subtype.ext h)) (fun h => ?_)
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
  let B : LinearMap.BilinForm ℝ (Fin 16 → ℝ) := dotProductBilin ℝ ℝ
  have hB : B.toQuadraticMap.PosDef := by
    intro x hx
    rw [LinearMap.BilinMap.toQuadraticMap_apply]
    show 0 < x ⬝ᵥ x
    exact lt_of_le_of_ne (dot_self_nonneg_real x) (Ne.symm (mt dotProduct_self_eq_zero.1 hx))
  have hn : Pairwise fun k l => B (α k) (α l) ≤ 0 := by
    intro k l hkl
    show α k ⬝ᵥ α l ≤ 0
    rcases hpair k l hkl with h | h <;> linarith
  have hindep : LinearIndependent ℝ α :=
    LinearMap.BilinForm.linearIndependent_of_pairwise_le_zero B hB f α hpos hn
  have hspan : ∀ r ∈ rootsR L, ∃ c : Fin (Nat.card S) → ℤ, r = ∑ i, (c i : ℝ) • α i := by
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

/-! ## 2. The diagram: positive definite, at most 16 nodes, at least as many roots as `L` -/

theorem SimpleSystemR.dot_sum {L : AddSubgroup (Fin 16 → ℝ)} (S : SimpleSystemR L) (c : Fin S.n → ℤ) :
    (∑ i, (c i : ℝ) • S.α i) ⬝ᵥ (∑ i, (c i : ℝ) • S.α i) = 2 * ((c ⬝ᵥ (S.D.cartan *ᵥ c) : ℤ) : ℝ) := by
  simp only [sum_dotProduct, dotProduct_sum, smul_dotProduct, dotProduct_smul, S.gram, smul_eq_mul]
  simp only [dotProduct, mulVec, Int.cast_sum, Int.cast_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [S.D.cartan_symm j i]
  ring

/-- **The diagram of a real simple system is positive definite.** -/
theorem SimpleSystemR.posDef {L : AddSubgroup (Fin 16 → ℝ)} (S : SimpleSystemR L) : S.D.PosDef := by
  intro c hc
  have hv : (∑ i, (c i : ℝ) • S.α i) ≠ 0 := by
    intro h0
    apply hc
    funext i
    have := (Fintype.linearIndependent_iff.1 S.indep) (fun i => (c i : ℝ)) h0 i
    exact_mod_cast this
  have hpos : 0 < (∑ i, (c i : ℝ) • S.α i) ⬝ᵥ (∑ i, (c i : ℝ) • S.α i) := by
    rcases (dot_self_nonneg_real (∑ i, (c i : ℝ) • S.α i)).lt_or_eq with h | h
    · exact h
    · exact absurd (dotProduct_self_eq_zero.1 h.symm) hv
  rw [S.dot_sum] at hpos
  have : (0 : ℝ) < ((c ⬝ᵥ (S.D.cartan *ᵥ c) : ℤ) : ℝ) := by linarith
  exact_mod_cast this

/-- At most 16 simple roots in `ℝ¹⁶`. -/
theorem SimpleSystemR.n_le {L : AddSubgroup (Fin 16 → ℝ)} (S : SimpleSystemR L) : S.n ≤ 16 := by
  have := S.indep.fintype_card_le_finrank
  simpa using this

/-- **The lattice's roots inject into the diagram's roots.** -/
theorem SimpleSystemR.ncard_le {L : AddSubgroup (Fin 16 → ℝ)} (S : SimpleSystemR L) (hfin : S.D.roots.Finite) :
    (rootsR L).ncard ≤ S.D.roots.ncard := by
  classical
  let co : (Fin 16 → ℝ) → (Fin S.n → ℤ) := fun r =>
    if h : r ∈ rootsR L then Classical.choose (S.span r h) else 0
  have hco : ∀ r ∈ rootsR L, r = ∑ i, ((co r i : ℤ) : ℝ) • S.α i := by
    intro r hr
    simp only [co, dif_pos hr]
    exact Classical.choose_spec (S.span r hr)
  refine Set.ncard_le_ncard_of_injOn co (fun r hr => ?_) (fun r hr s hs hrs => ?_) hfin
  · show co r ⬝ᵥ (S.D.cartan *ᵥ co r) = 2
    have h4 := hr.2
    rw [hco r hr, S.dot_sum] at h4
    have : (((co r ⬝ᵥ (S.D.cartan *ᵥ co r) : ℤ)) : ℝ) = 2 := by linarith
    exact_mod_cast this
  · rw [hco r hr, hco s hs, hrs]

/-- Relabelling a real simple system along a diagram isomorphism (`gram_of_iso` over `ℝ`). -/
theorem gram_of_isoR {n : ℕ} {D D' : Diagram n} (σ : Equiv.Perm (Fin n)) (hσ : ∀ i j, D.adj (σ i) (σ j) = D'.adj i j)
    (α : Fin n → Fin 16 → ℝ) (hg : ∀ i j, α i ⬝ᵥ α j = 2 * (D.cartan i j : ℝ)) :
    ∀ i j, α (σ i) ⬝ᵥ α (σ j) = 2 * (D'.cartan i j : ℝ) := by
  intro i j
  rw [hg]
  simp only [Diagram.cartan, Matrix.of_apply, σ.injective.eq_iff, hσ]

/-- **The roots of `L` are those of `E₈ + E₈` or of `D₁₆`**: real simple roots in `L` with the Cartan matrix of `e8e8`
or of `dDiag 16`. -/
theorem frame_of {L : AddSubgroup (Fin 16 → ℝ)} (hL : EvenUnimodR L) (hfin : (rootsR L).Finite)
    (hcard : (rootsR L).ncard = 480) :
    (∃ α : Fin 16 → Fin 16 → ℝ, (∀ i, α i ∈ L) ∧ ∀ i j, α i ⬝ᵥ α j = 2 * (e8e8.cartan i j : ℝ)) ∨
      (∃ α : Fin 16 → Fin 16 → ℝ, (∀ i, α i ∈ L) ∧ ∀ i j, α i ⬝ᵥ α j = 2 * ((dDiag 16).cartan i j : ℝ)) := by
  obtain ⟨S⟩ := simpleRootsR (integral_of hL) hfin
  have hn := S.n_le
  obtain ⟨hDfin, hle⟩ := rootBound classifyConnected S.n hn S.D S.posDef
  have h480 : 480 ≤ S.D.roots.ncard := hcard ▸ S.ncard_le hDfin
  have hn16 : S.n = 16 := by omega
  obtain ⟨n, α, mem, D, gram, indep, span⟩ := S
  simp only at hn16 hDfin hle h480
  subst hn16
  have hPD : D.PosDef := SimpleSystemR.posDef ⟨16, α, mem, D, gram, indep, span⟩
  rcases rootBound480 classifyConnected D hPD h480 with ⟨σ, hσ⟩ | ⟨σ, hσ⟩
  · exact Or.inl ⟨fun i => α (σ i), fun i => (mem (σ i)).1, gram_of_isoR σ hσ α gram⟩
  · exact Or.inr ⟨fun i => α (σ i), fun i => (mem (σ i)).1, gram_of_isoR σ hσ α gram⟩

/-! ## 3. Frames over `ℝ` (`Identify.frame_mul`, `frame_expand`, `exists_isom` over `ℝ`) -/

/-- An integer matrix, in `ℝ`. -/
abbrev rM (M : Matrix (Fin 16) (Fin 16) ℤ) : Matrix (Fin 16) (Fin 16) ℝ := M.map (Int.cast : ℤ → ℝ)

/-- A rational matrix, in `ℝ`. -/
abbrev rQ (M : Matrix (Fin 16) (Fin 16) ℚ) : Matrix (Fin 16) (Fin 16) ℝ := M.map (Rat.cast : ℚ → ℝ)

theorem rM_mul (M N : Matrix (Fin 16) (Fin 16) ℤ) : rM (M * N) = rM M * rM N := by
  ext i j
  simp [Matrix.mul_apply]

theorem rM_transpose (M : Matrix (Fin 16) (Fin 16) ℤ) : rM Mᵀ = (rM M)ᵀ := rfl

theorem rM_smul (c : ℤ) (M : Matrix (Fin 16) (Fin 16) ℤ) : rM (c • M) = (c : ℝ) • rM M := by
  ext i j
  simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, Int.cast_mul]

theorem rQ_mul (M N : Matrix (Fin 16) (Fin 16) ℚ) : rQ (M * N) = rQ M * rQ N := by
  ext i j
  simp [Matrix.mul_apply]

theorem rQ_one : rQ 1 = 1 := Matrix.map_one _ Rat.cast_zero Rat.cast_one

theorem rQ_transpose (M : Matrix (Fin 16) (Fin 16) ℚ) : rQ Mᵀ = (rQ M)ᵀ := rfl

theorem rQ_qM (M : Matrix (Fin 16) (Fin 16) ℤ) : rQ (Identify.qM M) = rM M := by
  ext i j
  simp

section Frame

variable {P G Gi : Matrix (Fin 16) (Fin 16) ℝ}

theorem frame_mulR (hP : P * Pᵀ = (2 : ℝ) • G) (hG : G * Gi = 1) : P * (Pᵀ * ((1 / 2 : ℝ) • Gi)) = 1 := by
  rw [← Matrix.mul_assoc, hP, Matrix.mul_smul, Matrix.smul_mul, hG, smul_smul]
  norm_num

/-- Every vector of `ℝ¹⁶` in the coordinates of a frame: `y = (½ P y) G⁻¹ P`. -/
theorem frame_expandR (hP : P * Pᵀ = (2 : ℝ) • G) (hG : G * Gi = 1) (y : Fin 16 → ℝ) :
    y = ((1 / 2 : ℝ) • (P *ᵥ y)) ᵥ* Gi ᵥ* P := by
  have h : (Pᵀ * ((1 / 2 : ℝ) • Gi)) * P = 1 := mul_eq_one_comm.1 (frame_mulR hP hG)
  calc y = y ᵥ* ((Pᵀ * ((1 / 2 : ℝ) • Gi)) * P) := by rw [h, vecMul_one]
    _ = ((1 / 2 : ℝ) • (P *ᵥ y)) ᵥ* Gi ᵥ* P := by
      rw [← vecMul_vecMul, ← vecMul_vecMul, vecMul_transpose]
      simp only [vecMul_smul, smul_vecMul]

/-- **Two real frames with the same Gram matrix**: a linear isometry of `ℝ¹⁶` carries the one onto the other. -/
theorem exists_isomR (hP : P * Pᵀ = (2 : ℝ) • G) (hG : G * Gi = 1) {Q : Matrix (Fin 16) (Fin 16) ℝ}
    (hQ : Q * Qᵀ = (2 : ℝ) • G) :
    ∃ f : (Fin 16 → ℝ) →ₗ[ℝ] (Fin 16 → ℝ), (∀ x y, f x ⬝ᵥ f y = x ⬝ᵥ y) ∧ ∀ t, f (t ᵥ* P) = t ᵥ* Q := by
  set R := Pᵀ * ((1 / 2 : ℝ) • Gi) with hR
  have hPR : P * R = 1 := frame_mulR hP hG
  have hRP : R * P = 1 := mul_eq_one_comm.1 hPR
  refine ⟨Matrix.vecMulLinear (R * Q), fun x y => ?_, fun t => ?_⟩
  · simp only [Matrix.vecMulLinear_apply]
    rw [← dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec]
    have h1 : (R * Q) * (R * Q)ᵀ = (R * P) * (R * P)ᵀ := by
      simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Q Qᵀ Rᵀ, hQ, ← hP, Matrix.mul_assoc P Pᵀ Rᵀ]
    rw [h1, hRP, Matrix.transpose_one, Matrix.one_mul, one_mulVec]
  · simp only [Matrix.vecMulLinear_apply]
    rw [vecMul_vecMul, ← Matrix.mul_assoc, hPR, Matrix.one_mul]

end Frame

/-- The Gram matrix of a real family is the matrix of its frame. -/
theorem gram_ofR {α : Fin 16 → Fin 16 → ℝ} {K : Matrix (Fin 16) (Fin 16) ℤ}
    (hg : ∀ i j, α i ⬝ᵥ α j = 2 * (K i j : ℝ)) : Matrix.of α * (Matrix.of α)ᵀ = (2 : ℝ) • rM K := by
  ext i j
  rw [Matrix.mul_apply]
  simpa [dotProduct] using hg i j

/-- A linear map of `ℝ¹⁶` keeping the dot product is injective. -/
theorem dot_injectiveR {f : (Fin 16 → ℝ) →ₗ[ℝ] (Fin 16 → ℝ)} (hf : ∀ x y, f x ⬝ᵥ f y = x ⬝ᵥ y) :
    Function.Injective f := by
  intro x y hxy
  have : (x - y) ⬝ᵥ (x - y) = 0 := by rw [← hf, map_sub, hxy, sub_self, zero_dotProduct]
  exact sub_eq_zero.1 (dotProduct_self_eq_zero.1 this)

/-! ## 4. `ℚ¹⁶` inside `ℝ¹⁶` -/

theorem realOf_dot (x y : Fin 16 → ℚ) : realOf x ⬝ᵥ realOf y = ((x ⬝ᵥ y : ℚ) : ℝ) := by
  simp only [dotProduct, realOf_apply, Rat.cast_sum, Rat.cast_mul]

theorem realOf_vecMul (u : Fin 16 → ℚ) (M : Matrix (Fin 16) (Fin 16) ℚ) :
    realOf (u ᵥ* M) = realOf u ᵥ* rQ M := by
  funext j
  simp only [realOf_apply, vecMul, dotProduct, Rat.cast_sum, Rat.cast_mul, Matrix.map_apply]

theorem realOf_row (F : Matrix (Fin 16) (Fin 16) ℤ) (i : Fin 16) : realOf (Identify.qM F i) = rM F i := by
  funext j
  simp [realOf_apply]

/-- **An integral lattice containing a frame lies in its `ℚ`-span**: if `Fᵢ · x ∈ 2ℤ` for the rows of an integer frame
`F` with Gram matrix `2 K` (`K` invertible over `ℚ`), then `x = (½ F x) K⁻¹ F` is rational. -/
theorem eq_realOf {F K : Matrix (Fin 16) (Fin 16) ℤ} {Ki : Matrix (Fin 16) (Fin 16) ℚ}
    (hF : rM F * (rM F)ᵀ = (2 : ℝ) • rM K) (hK : rM K * rQ Ki = 1) (x : Fin 16 → ℝ) (z : Fin 16 → ℤ)
    (hz : ∀ i, rM F i ⬝ᵥ x = 2 * z i) :
    x = realOf ((fun i => (z i : ℚ)) ᵥ* Ki ᵥ* Identify.qM F) := by
  have hx := frame_expandR hF hK x
  have hzv : (1 / 2 : ℝ) • (rM F *ᵥ x) = fun i => (z i : ℝ) := by
    funext i
    have h1 : (rM F *ᵥ x) i = rM F i ⬝ᵥ x := rfl
    rw [Pi.smul_apply, h1, hz, smul_eq_mul]
    ring
  rw [hzv] at hx
  rw [realOf_vecMul, realOf_vecMul, rQ_qM]
  have hzr : realOf (fun i => (z i : ℚ)) = fun i => (z i : ℝ) := by
    funext i
    simp [realOf_apply]
  rw [hzr]
  exact hx

/-- **A rational isometry acts on `ℝ¹⁶`** by its own rational matrix. -/
theorem extendR (ψ : (Fin 16 → ℚ) →ₗ[ℚ] (Fin 16 → ℚ)) (hψ : ∀ x y, ψ x ⬝ᵥ ψ y = x ⬝ᵥ y) :
    ∃ ψR : (Fin 16 → ℝ) →ₗ[ℝ] (Fin 16 → ℝ), (∀ x y, ψR x ⬝ᵥ ψR y = x ⬝ᵥ y) ∧
      ∀ x, ψR (realOf x) = realOf (ψ x) := by
  set M := LinearMap.toMatrix' ψ with hM
  have hMx : ∀ x, ψ x = M *ᵥ x := fun x => (LinearMap.toMatrix'_mulVec ψ x).symm
  have hMM : Mᵀ * M = 1 := by
    refine Matrix.ext_of_mulVec_single fun j => dotProduct_eq _ _ fun u => ?_
    rw [one_mulVec, dotProduct_comm, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, ← hMx, ← hMx, hψ,
      dotProduct_comm]
  have hRR : (rQ M)ᵀ * rQ M = 1 := by
    rw [← rQ_transpose, ← rQ_mul, hMM, rQ_one]
  refine ⟨Matrix.mulVecLin (rQ M), fun x y => ?_, fun x => ?_⟩
  · simp only [Matrix.mulVecLin_apply]
    rw [dotProduct_mulVec, ← vecMul_transpose, vecMul_vecMul, hRR, vecMul_one]
  · simp only [Matrix.mulVecLin_apply]
    rw [hMx]
    funext i
    simp only [realOf_apply, mulVec, dotProduct, Rat.cast_sum, Rat.cast_mul, Matrix.map_apply]

/-- An isometry of `ℝ¹⁶` carries an even unimodular lattice to an even unimodular lattice. -/
theorem evenUnimodR_map {L : AddSubgroup (Fin 16 → ℝ)} (hL : EvenUnimodR L)
    (e : (Fin 16 → ℝ) ≃ₗ[ℝ] (Fin 16 → ℝ)) (he : ∀ x y, e x ⬝ᵥ e y = x ⬝ᵥ y) :
    EvenUnimodR (L.map (e : (Fin 16 → ℝ) →+ (Fin 16 → ℝ))) := by
  refine ⟨fun y hy => ?_, fun x => ⟨fun h => ?_, fun hx y hy => ?_⟩⟩
  · obtain ⟨x, hx, rfl⟩ := AddSubgroup.mem_map.1 hy
    obtain ⟨z, hz⟩ := hL.1 x hx
    exact ⟨z, by rw [AddMonoidHom.coe_coe, he, hz]⟩
  · refine AddSubgroup.mem_map.2 ⟨e.symm x, (hL.2 _).1 fun y hy => ?_, by
      rw [AddMonoidHom.coe_coe, LinearEquiv.apply_symm_apply]⟩
    obtain ⟨z, hz⟩ := h (e y) (AddSubgroup.mem_map_of_mem _ hy)
    exact ⟨z, by rw [← he, LinearEquiv.apply_symm_apply, hz]⟩
  · obtain ⟨w, hw, rfl⟩ := AddSubgroup.mem_map.1 hx
    obtain ⟨v, hv, rfl⟩ := AddSubgroup.mem_map.1 hy
    obtain ⟨z, hz⟩ := integral_of hL w hw v hv
    exact ⟨z, by rw [AddMonoidHom.coe_coe, he, hz]⟩

/-- The real-frame identity `(M B)(M B)ᵀ = 2 K` of a certified basis. -/
theorem cert_gram {gen : Matrix (Fin 8) (Fin 16) (ZMod 2)} (C : Cert gen) (M K : Matrix (Fin 16) (Fin 16) ℤ)
    (hM : M * C.G * Mᵀ = K) : (M * C.B) * (M * C.B)ᵀ = (2 : ℤ) • K := by
  rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc C.B, C.hgram, Matrix.smul_mul,
    Matrix.mul_smul, ← Matrix.mul_assoc, hM]

/-! ## 5. From `ℝ` to `ℚ` and back -/

/-- **The passage from `ℝ` to `ℚ`.** `L` even unimodular in `ℝ¹⁶` with real simple roots `α` of Cartan matrix `K`;
`F` an integer frame with Gram matrix `2 K`; every even unimodular lattice of `ℚ¹⁶` containing a frame of Gram matrix
`2 K` isometric to `B`. Then `L` is isometric to the real points of `B`. -/
theorem isometricR_of_frame {B : AddSubgroup (Fin 16 → ℚ)} {K : Matrix (Fin 16) (Fin 16) ℤ}
    (Ki : Matrix (Fin 16) (Fin 16) ℚ) (hK : Identify.qM K * Ki = 1) (F : Matrix (Fin 16) (Fin 16) ℤ)
    (hF : F * Fᵀ = (2 : ℤ) • K)
    (hId : ∀ A : AddSubgroup (Fin 16 → ℚ), GoodLat A → ∀ β : Fin 16 → Fin 16 → ℚ, (∀ i, β i ∈ A) →
      (∀ i j, β i ⬝ᵥ β j = 2 * (K i j : ℚ)) → IsIsom A B)
    {L : AddSubgroup (Fin 16 → ℝ)} (hL : EvenUnimodR L) (α : Fin 16 → Fin 16 → ℝ) (hα : ∀ i, α i ∈ L)
    (hg : ∀ i j, α i ⬝ᵥ α j = 2 * (K i j : ℝ)) : IsometricR L (B.map realOf) := by
  -- the two real frames and the real isometry `f αᵢ = Fᵢ`
  have hP : Matrix.of α * (Matrix.of α)ᵀ = (2 : ℝ) • rM K := gram_ofR hg
  have hQ : rM F * (rM F)ᵀ = (2 : ℝ) • rM K := by
    rw [← rM_transpose, ← rM_mul, hF, rM_smul]
    norm_num
  have hKr : rM K * rQ Ki = 1 := by
    rw [← rQ_qM, ← rQ_mul, hK, rQ_one]
  obtain ⟨f, hf, hfP⟩ := exists_isomR hP hKr hQ
  have hfα : ∀ i, f (α i) = rM F i := fun i => by
    have h := hfP (Pi.single i 1)
    rwa [single_one_vecMul, single_one_vecMul] at h
  let e := LinearEquiv.ofInjectiveEndo f (dot_injectiveR hf)
  have he : ∀ x, e x = f x := fun x => congrFun (LinearEquiv.coe_ofInjectiveEndo f _) x
  have heI : ∀ x y, e x ⬝ᵥ e y = x ⬝ᵥ y := fun x y => by rw [he, he, hf]
  set L' := L.map (e : (Fin 16 → ℝ) →+ (Fin 16 → ℝ)) with hL'def
  have hL' : EvenUnimodR L' := evenUnimodR_map hL e heI
  have hint' := integral_of hL'
  have hFmem : ∀ i, rM F i ∈ L' := fun i => by
    rw [← hfα, ← he]
    exact AddSubgroup.mem_map_of_mem _ (hα i)
  -- `L'` lies in `ℚ¹⁶`
  have hrat : ∀ x ∈ L', ∃ y : Fin 16 → ℚ, realOf y = x := by
    intro x hx
    have hz : ∀ i, ∃ t : ℤ, rM F i ⬝ᵥ x = 2 * t := fun i => hint' _ (hFmem i) x hx
    choose z hz using hz
    exact ⟨_, (eq_realOf hQ hKr x z hz).symm⟩
  -- the rational lattice `A'`
  set A' := L'.comap realOf with hA'def
  have hA' : GoodLat A' :=
    { integral := fun x hx y hy => by
        obtain ⟨t, ht⟩ := hint' _ hx _ hy
        rw [realOf_dot] at ht
        exact ⟨t, by exact_mod_cast ht⟩
      even := fun x hx => by
        obtain ⟨t, ht⟩ := hL'.1 _ hx
        rw [realOf_dot] at ht
        exact ⟨t, by exact_mod_cast ht⟩
      dual := fun x hx => by
        show realOf x ∈ L'
        refine (hL'.2 _).1 fun y hy => ?_
        obtain ⟨y', rfl⟩ := hrat y hy
        obtain ⟨t, ht⟩ := hx y' hy
        exact ⟨t, by rw [realOf_dot, ht]; push_cast; ring⟩ }
  have hβ : ∀ i, Identify.qM F i ∈ A' := fun i => by
    show realOf (Identify.qM F i) ∈ L'
    rw [realOf_row]
    exact hFmem i
  have hβg : ∀ i j, Identify.qM F i ⬝ᵥ Identify.qM F j = 2 * (K i j : ℚ) := by
    have h1 : Identify.qM F * (Identify.qM F)ᵀ = (2 : ℚ) • Identify.qM K := by
      rw [← Identify.qM_transpose, ← Identify.qM_mul, hF, Identify.qM_smul]
      norm_num
    intro i j
    have h2 := congrFun (congrFun h1 i) j
    rw [Matrix.mul_apply] at h2
    simpa [dotProduct] using h2
  obtain ⟨ψ, hψ, hψB⟩ := hId A' hA' (fun i => Identify.qM F i) hβ hβg
  obtain ⟨ψR, hψR, hψRr⟩ := extendR ψ hψ
  -- the composite `ψ_ℝ ∘ e`
  have hgI : ∀ x y, (ψR ∘ₗ (e : (Fin 16 → ℝ) →ₗ[ℝ] (Fin 16 → ℝ))) x ⬝ᵥ
      (ψR ∘ₗ (e : (Fin 16 → ℝ) →ₗ[ℝ] (Fin 16 → ℝ))) y = x ⬝ᵥ y := fun x y => by
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, hψR, heI]
  let G := LinearEquiv.ofInjectiveEndo _ (dot_injectiveR hgI)
  have hG : ∀ x, G x = ψR (e x) := fun x => congrFun (LinearEquiv.coe_ofInjectiveEndo _ _) x
  refine ⟨G, fun x y => by rw [hG, hG, hψR, heI], ?_⟩
  ext x
  rw [AddSubgroup.mem_map, AddSubgroup.mem_map]
  constructor
  · rintro ⟨b, hb, rfl⟩
    rw [← hψB] at hb
    obtain ⟨a, ha, rfl⟩ := AddSubgroup.mem_map.1 hb
    obtain ⟨w, hw, hwa⟩ := AddSubgroup.mem_map.1 (show realOf a ∈ L' from ha)
    refine ⟨w, hw, ?_⟩
    rw [AddMonoidHom.coe_coe, hG, LinearMap.toAddMonoidHom_coe, ← hψRr, ← hwa, AddMonoidHom.coe_coe]
  · rintro ⟨w, hw, rfl⟩
    have hew : e w ∈ L' := AddSubgroup.mem_map_of_mem _ hw
    obtain ⟨a, ha⟩ := hrat _ hew
    refine ⟨ψ a, ?_, ?_⟩
    · rw [← hψB]
      exact AddSubgroup.mem_map_of_mem _ (show realOf a ∈ L' by rw [ha]; exact hew)
    · rw [AddMonoidHom.coe_coe, hG, ← ha, hψRr]

end WittReal

open WittReal Identify

/-- **Witt's classification in rank 16 over `ℝ`**: every even unimodular lattice of `ℝ¹⁶` with finitely many roots, 480
of them, is isometric to `E8 ⊕ E8` (`e8e8R`) or to `D16⁺` (`d16R`). -/
theorem wittR : WittR := by
  intro L hL hfin hcard
  rcases frame_of hL hfin hcard with ⟨α, hα, hg⟩ | ⟨α, hα, hg⟩
  · left
    refine isometricR_of_frame (K := e8e8.cartan) (qM CiE) (by rw [cartan_e8e8, ← qM_mul, CE_CiE, qM_one])
      (ME * certH.B) (by rw [cartan_e8e8]; exact cert_gram certH ME CE ME_gram)
      (fun A hA β hβ hgβ => identify_e8e8 hA β hβ hgβ) hL α hα hg
  · right
    refine isometricR_of_frame (K := (dDiag 16).cartan) ((1 / 2 : ℚ) • qM K2) (by rw [cartan_d16]; exact qCD_K2)
      (MD * certD.B) (by rw [cartan_d16]; exact cert_gram certD MD CD MD_gram)
      (fun A hA β hβ hgβ => identify_d16 hA β hβ hgβ) hL α hα hg

end RH.WittRoots

#print axioms RH.WittRoots.wittR
