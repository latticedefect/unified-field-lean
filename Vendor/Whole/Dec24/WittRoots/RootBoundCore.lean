import Vendor.Whole.Dec24.WittRoots.Interface

/-!
# WittRoots: the root counts of `A_k` and `D_k`, and the tools for counting roots

Part of `RootBound.lean` (the target `RootBound`, `RootBound480` of `Interface.lean`). This file has

* `Diagram.quad`: the form `cᵀ (2I − A) c`, with `quad_even` (it is even) and `quad_ge_two` (at least 2 off `0` when the
  diagram is positive definite);
* `Diagram.Relab D D' e`: `D'` is `D` relabelled along `e : Fin m ≃ Fin n` (an `Iso` is a `Relab` along a permutation),
  with `Relab.ncard`, `Relab.finite_iff`, `Relab.posDef`: roots, their number and positive definiteness do not see the
  labels;
* `roots_bound_of_model`: a diagram whose Cartan matrix is the Gram matrix of vectors `V i` for a form `B` has its roots
  inside `{y | yᵀ B y = 2}` on the span; the map is one-to-one because the diagram is positive definite;
* `card_shellA`, `mem_shellA`, `card_shellD`, `mem_shellD`: the vectors of `ℤᴺ` with `y · y = 2` are `± eᵢ ± eⱼ`, at most
  `2N(N − 1)` of them, and those with coordinate sum `0` are `eᵢ − eⱼ`, at most `N(N − 1)`;
* **`roots_aDiag`**: `A_k`, through `eᵢ − eᵢ₊₁` in `ℤᵏ⁺¹`, has at most `k(k + 1)` roots;
* **`roots_dDiag`**: `D_k` (`k ≥ 2`), through `eᵢ − eᵢ₊₁` and `e_{k−2} + e_{k−1}` in `ℤᵏ`, has at most `2k(k − 1)`.
-/

set_option autoImplicit false

namespace RH.WittRoots

open Matrix Finset

namespace Diagram

variable {k n m : ℕ}

/-- The form of the diagram's lattice, `cᵀ (2I − A) c`. -/
def quad (D : Diagram k) (c : Fin k → ℤ) : ℤ := c ⬝ᵥ (D.cartan *ᵥ c)

theorem mem_roots {D : Diagram k} {c : Fin k → ℤ} : c ∈ D.roots ↔ D.quad c = 2 := Iff.rfl

theorem quad_eq (D : Diagram k) (c : Fin k → ℤ) : D.quad c = ∑ i, ∑ j, c i * D.cartan i j * c j := by
  simp only [quad, dotProduct, mulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

@[simp] theorem quad_zero (D : Diagram k) : D.quad 0 = 0 := by simp [quad]

@[simp] theorem quad_zero' (D : Diagram k) : D.quad (fun _ => 0) = 0 := D.quad_zero

theorem cartan_diag (D : Diagram k) (i : Fin k) : D.cartan i i = 2 := by simp [cartan]

theorem cartan_symm (D : Diagram k) (i j : Fin k) : D.cartan i j = D.cartan j i := by
  by_cases h : i = j
  · subst h; rfl
  · simp [cartan, h, Ne.symm h, D.symm i j]

/-- A double sum of a symmetric array with even diagonal is even. -/
theorem even_sum_symm {N : ℕ} (g : Fin N → Fin N → ℤ) (hs : ∀ i j, g i j = g j i) (hd : ∀ i, Even (g i i)) :
    Even (∑ i, ∑ j, g i j) := by
  have h1 : ∀ i j, g i j = ((if i < j then g i j else 0) + (if j < i then g i j else 0)) +
      (if i = j then g i j else 0) := by
    intro i j
    rcases lt_trichotomy i j with h | rfl | h
    · simp [h, h.ne, not_lt.2 h.le]
    · simp
    · simp [h, h.ne', not_lt.2 h.le]
  have h2 : ∑ i, ∑ j, (if j < i then g i j else 0) = ∑ i, ∑ j, (if i < j then g i j else 0) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hs]
  rw [Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => h1 i j]
  simp only [Finset.sum_add_distrib, h2, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  have he : Even (∑ i, g i i) := by
    induction (Finset.univ : Finset (Fin N)) using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => rw [Finset.sum_insert ha]; exact (hd a).add ih
  rw [← two_mul, add_comm]
  exact he.add (even_two_mul _)

/-- **The form is even.** -/
theorem quad_even (D : Diagram k) (c : Fin k → ℤ) : Even (D.quad c) := by
  rw [quad_eq]
  refine even_sum_symm _ (fun i j => by rw [cartan_symm]; ring) fun i => ?_
  rw [cartan_diag]
  exact ⟨c i * c i, by ring⟩

theorem quad_nonneg {D : Diagram k} (hD : D.PosDef) (c : Fin k → ℤ) : 0 ≤ D.quad c := by
  by_cases h : c = 0
  · subst h; simp
  · exact (hD c h).le

theorem eq_zero_of_quad {D : Diagram k} (hD : D.PosDef) {c : Fin k → ℤ} (h : D.quad c = 0) : c = 0 := by
  by_contra hc
  have := hD c hc
  change 0 < D.quad c at this
  omega

/-- **At least 2 off `0`.** -/
theorem quad_ge_two {D : Diagram k} (hD : D.PosDef) {c : Fin k → ℤ} (hc : c ≠ 0) : 2 ≤ D.quad c := by
  have h1 := hD c hc
  change 0 < D.quad c at h1
  obtain ⟨r, hr⟩ := D.quad_even c
  omega

/-! ## Relabelling -/

/-- `D'` is `D` relabelled along `e`: `D'.adj i j = D.adj (e i) (e j)`. An `Iso D D'` is a `Relab D D' σ`. -/
def Relab (D : Diagram n) (D' : Diagram m) (e : Fin m ≃ Fin n) : Prop := ∀ i j, D.adj (e i) (e j) = D'.adj i j

theorem relab_of_iso {D D' : Diagram k} (h : D.Iso D') : ∃ σ : Fin k ≃ Fin k, Relab D D' σ := h

theorem Relab.trans {p : ℕ} {D : Diagram n} {D' : Diagram m} {D'' : Diagram p} {e : Fin m ≃ Fin n}
    {e' : Fin p ≃ Fin m} (h : Relab D D' e) (h' : Relab D' D'' e') : Relab D D'' (e'.trans e) := fun i j =>
  (h _ _).trans (h' i j)

theorem Relab.cartan {D : Diagram n} {D' : Diagram m} {e : Fin m ≃ Fin n} (h : Relab D D' e) (i j : Fin m) :
    D.cartan (e i) (e j) = D'.cartan i j := by
  simp only [Diagram.cartan, Matrix.of_apply, e.apply_eq_iff_eq, h i j]

theorem Relab.quad {D : Diagram n} {D' : Diagram m} {e : Fin m ≃ Fin n} (h : Relab D D' e) (c : Fin n → ℤ) :
    D'.quad (c ∘ e) = D.quad c := by
  rw [quad_eq, quad_eq]
  refine Fintype.sum_equiv e _ _ fun i => ?_
  refine Fintype.sum_equiv e _ _ fun j => ?_
  simp only [Function.comp_apply, h.cartan]

theorem comp_equiv_injective (e : Fin m ≃ Fin n) : Function.Injective fun c : Fin n → ℤ => c ∘ e := by
  intro c c' h
  funext x
  simpa using congrFun h (e.symm x)

theorem Relab.roots_eq {D : Diagram n} {D' : Diagram m} {e : Fin m ≃ Fin n} (h : Relab D D' e) :
    D'.roots = (fun c => c ∘ e) '' D.roots := by
  ext c'
  constructor
  · intro hc
    refine ⟨c' ∘ e.symm, ?_, by funext x; simp⟩
    rw [mem_roots, ← h.quad]
    have hce : (c' ∘ e.symm) ∘ e = c' := by funext x; simp
    rw [hce]
    exact hc
  · rintro ⟨c, hc, rfl⟩
    rw [mem_roots, h.quad]
    exact hc

theorem Relab.ncard {D : Diagram n} {D' : Diagram m} {e : Fin m ≃ Fin n} (h : Relab D D' e) :
    D'.roots.ncard = D.roots.ncard := by
  rw [h.roots_eq, Set.ncard_image_of_injective _ (comp_equiv_injective e)]

theorem Relab.finite_iff {D : Diagram n} {D' : Diagram m} {e : Fin m ≃ Fin n} (h : Relab D D' e) :
    D'.roots.Finite ↔ D.roots.Finite := by
  rw [h.roots_eq]
  exact Set.finite_image_iff (comp_equiv_injective e).injOn

theorem Relab.posDef {D : Diagram n} {D' : Diagram m} {e : Fin m ≃ Fin n} (h : Relab D D' e) (hD : D.PosDef) :
    D'.PosDef := by
  intro c' hc'
  change 0 < D'.quad c'
  have hc : c' ∘ e.symm ≠ 0 := by
    intro h0
    apply hc'
    funext i
    simpa using congrFun h0 (e i)
  have h1 := hD _ hc
  change 0 < D.quad (c' ∘ e.symm) at h1
  rw [← h.quad] at h1
  simpa [Function.comp_def] using h1

/-! ## Models -/

/-- The Gram identity behind a model: if `V i ᵀ B V j = A i j`, the map `c ↦ Σ cᵢ Vᵢ` carries `cᵀ A c` to `yᵀ B y`. -/
theorem bilin {N : ℕ} (B : Matrix (Fin N) (Fin N) ℤ) (V : Fin k → Fin N → ℤ) (A : Matrix (Fin k) (Fin k) ℤ)
    (hV : ∀ i j, V i ⬝ᵥ (B *ᵥ V j) = A i j) (c : Fin k → ℤ) :
    (∑ i, c i • V i) ⬝ᵥ (B *ᵥ ∑ i, c i • V i) = c ⬝ᵥ (A *ᵥ c) := by
  simp only [mulVec_sum, mulVec_smul, sum_dotProduct, dotProduct_sum, smul_dotProduct, dotProduct_smul, hV,
    smul_eq_mul]
  simp only [dotProduct, mulVec, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- **Roots through a model.** If the Cartan matrix of a positive-definite diagram is the Gram matrix of vectors `V i` for a
form `B`, and every `y = Σ cᵢ Vᵢ` with `yᵀ B y = 2` lies in a finite set `T`, the diagram has finitely many roots, at most
`|T|`. -/
theorem roots_bound_of_model {N : ℕ} (D : Diagram k) (hD : D.PosDef) (B : Matrix (Fin N) (Fin N) ℤ)
    (V : Fin k → Fin N → ℤ) (hV : ∀ i j, V i ⬝ᵥ (B *ᵥ V j) = D.cartan i j) (T : Set (Fin N → ℤ)) (hT : T.Finite)
    (hS : ∀ c : Fin k → ℤ, (∑ i, c i • V i) ⬝ᵥ (B *ᵥ ∑ i, c i • V i) = 2 → ∑ i, c i • V i ∈ T) :
    D.roots.Finite ∧ D.roots.ncard ≤ T.ncard := by
  have hq : ∀ c, (∑ i, c i • V i) ⬝ᵥ (B *ᵥ ∑ i, c i • V i) = D.quad c := fun c => bilin B V D.cartan hV c
  have hinj : Function.Injective fun c : Fin k → ℤ => ∑ i, c i • V i := by
    intro c c' h
    have h0 : (∑ i, (c - c') i • V i) = 0 := by
      simp only [Pi.sub_apply, sub_smul, Finset.sum_sub_distrib]
      exact sub_eq_zero.2 h
    have h2 := hq (c - c')
    rw [h0] at h2
    simp only [mulVec_zero, dotProduct_zero] at h2
    exact sub_eq_zero.1 (eq_zero_of_quad hD h2.symm)
  have hmaps : Set.MapsTo (fun c : Fin k → ℤ => ∑ i, c i • V i) D.roots T := fun c hc =>
    hS c (by rw [hq]; exact hc)
  exact ⟨Set.Finite.of_injOn hmaps hinj.injOn hT, Set.ncard_le_ncard_of_injOn _ hmaps hinj.injOn hT⟩

/-- The Gram entries of vectors `eₐ + s e_b`. -/
theorem gram_shape {N : ℕ} (a b a' b' : Fin N) (s s' : ℤ) :
    (Pi.single a 1 + s • Pi.single b 1 : Fin N → ℤ) ⬝ᵥ (Pi.single a' 1 + s' • Pi.single b' 1) =
      (if a = a' then 1 else 0) + s' * (if a = b' then 1 else 0) + s * (if b = a' then 1 else 0) +
        s * s' * (if b = b' then 1 else 0) := by
  simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, single_dotProduct, Pi.single_apply,
    smul_eq_mul, one_mul]
  split_ifs <;> simp_all <;> ring

/-! ## The norm-2 vectors of `ℤᴺ` -/

section Shell

variable {N : ℕ}

theorem norm_two_cases {y : Fin N → ℤ} (h : y ⬝ᵥ y = 2) (i : Fin N) : y i = 0 ∨ y i = 1 ∨ y i = -1 := by
  have h1 : y i * y i ≤ 2 := by
    rw [← h, dotProduct]
    exact Finset.single_le_sum (f := fun j => y j * y j) (fun j _ => mul_self_nonneg _) (Finset.mem_univ i)
  have h2 : -1 ≤ y i ∧ y i ≤ 1 := by constructor <;> nlinarith
  omega

theorem norm_two_count {y : Fin N → ℤ} (h : y ⬝ᵥ y = 2) :
    ((univ.filter fun i => y i = 1).card : ℤ) + (univ.filter fun i => y i = -1).card = 2 := by
  have hc : ∀ i, y i * y i = (if y i = 1 then 1 else 0) + (if y i = -1 then 1 else 0) := by
    intro i
    rcases norm_two_cases h i with h0 | h0 | h0 <;> simp [h0]
  rw [← h, dotProduct, Finset.sum_congr rfl fun i _ => hc i, Finset.sum_add_distrib, Finset.sum_boole,
    Finset.sum_boole]

theorem sum_of_cases {y : Fin N → ℤ} (h : ∀ i, y i = 0 ∨ y i = 1 ∨ y i = -1) :
    ∑ i, y i = ((univ.filter fun i => y i = 1).card : ℤ) - (univ.filter fun i => y i = -1).card := by
  have hc : ∀ i, y i = (if y i = 1 then 1 else 0) - (if y i = -1 then 1 else 0) := by
    intro i
    rcases h i with h0 | h0 | h0 <;> simp [h0]
  rw [Finset.sum_congr rfl fun i _ => hc i, Finset.sum_sub_distrib, Finset.sum_boole, Finset.sum_boole]

/-- The vectors `eₚ − e_q`, `p ≠ q`. -/
def shellA (N : ℕ) : Finset (Fin N → ℤ) :=
  (univ : Finset (Fin N)).offDiag.image fun p => Pi.single p.1 1 - Pi.single p.2 1

theorem card_shellA : (shellA N).card ≤ N * (N - 1) := by
  refine Finset.card_image_le.trans ?_
  rw [Finset.offDiag_card, Finset.card_univ, Fintype.card_fin, Nat.mul_sub_one]

/-- **The norm-2 vectors of coordinate sum 0 are `eₚ − e_q`.** -/
theorem mem_shellA {y : Fin N → ℤ} (h : y ⬝ᵥ y = 2) (h0 : ∑ i, y i = 0) : y ∈ shellA N := by
  have hcnt := norm_two_count h
  have hsum := sum_of_cases (norm_two_cases h)
  rw [h0] at hsum
  have hP : (univ.filter fun i => y i = 1).card = 1 := by omega
  have hM : (univ.filter fun i => y i = -1).card = 1 := by omega
  obtain ⟨p, hp⟩ := Finset.card_eq_one.1 hP
  obtain ⟨q, hq⟩ := Finset.card_eq_one.1 hM
  have hp' : ∀ i, y i = 1 ↔ i = p := fun i => by
    have := congrArg (i ∈ ·) hp
    simpa using this
  have hq' : ∀ i, y i = -1 ↔ i = q := fun i => by
    have := congrArg (i ∈ ·) hq
    simpa using this
  have hpq : p ≠ q := by
    intro hpq
    have h1 := (hp' p).2 rfl
    have h2 := (hq' p).2 hpq
    omega
  refine Finset.mem_image.2 ⟨(p, q), by simpa using hpq, ?_⟩
  funext i
  simp only [Pi.sub_apply, Pi.single_apply]
  by_cases hip : i = p
  · subst hip; simp [hpq, (hp' i).2 rfl]
  · by_cases hiq : i = q
    · subst hiq; simp [hip, (hq' i).2 rfl]
    · rw [if_neg hip, if_neg hiq]
      rcases norm_two_cases h i with h1 | h1 | h1
      · rw [h1]; rfl
      · exact absurd ((hp' i).1 h1) hip
      · exact absurd ((hq' i).1 h1) hiq

/-- The vector that is `−1` on `U`, `1` on the rest of `T` and `0` off `T`. -/
def sv (T U : Finset (Fin N)) : Fin N → ℤ := fun i => if i ∈ T then (if i ∈ U then -1 else 1) else 0

/-- The vectors `± eᵢ ± eⱼ`, `i ≠ j`. -/
def shellD (N : ℕ) : Finset (Fin N → ℤ) :=
  ((univ : Finset (Fin N)).powersetCard 2).biUnion fun T => T.powerset.image (sv T)

theorem two_mul_choose_two (N : ℕ) : 2 * N.choose 2 = N * (N - 1) := by
  rw [Nat.choose_two_right]
  have := Nat.div_two_mul_two_of_even (Nat.even_mul_pred_self N)
  omega

theorem card_shellD : (shellD N).card ≤ 2 * N * (N - 1) := by
  refine Finset.card_biUnion_le.trans ?_
  have h : ∀ T ∈ (univ : Finset (Fin N)).powersetCard 2, (T.powerset.image (sv T)).card ≤ 4 := by
    intro T hT
    refine Finset.card_image_le.trans ?_
    rw [Finset.card_powerset, (Finset.mem_powersetCard.1 hT).2]
    norm_num
  refine (Finset.sum_le_sum h).trans ?_
  rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have := two_mul_choose_two N
  rw [mul_assoc, ← this]
  ring_nf
  exact le_refl _

/-- **The norm-2 vectors of `ℤᴺ` are `± eᵢ ± eⱼ`.** -/
theorem mem_shellD {y : Fin N → ℤ} (h : y ⬝ᵥ y = 2) : y ∈ shellD N := by
  have hcnt := norm_two_count h
  set P := univ.filter fun i => y i = 1
  set M := univ.filter fun i => y i = -1
  have hdisj : Disjoint P M := by
    rw [Finset.disjoint_left]
    intro i hi hi'
    simp only [P, M, Finset.mem_filter, Finset.mem_univ, true_and] at hi hi'
    omega
  have hcard : (P ∪ M).card = 2 := by
    rw [Finset.card_union_of_disjoint hdisj]
    omega
  refine Finset.mem_biUnion.2 ⟨P ∪ M, Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, hcard⟩, ?_⟩
  refine Finset.mem_image.2 ⟨M, Finset.mem_powerset.2 Finset.subset_union_right, ?_⟩
  funext i
  simp only [sv, P, M, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
  rcases norm_two_cases h i with h1 | h1 | h1 <;> simp [h1]

end Shell

/-! ## `A_k` and `D_k` -/

/-- The model of `A_k`: `eᵢ − eᵢ₊₁` in `ℤᵏ⁺¹`. -/
def aVec (k : ℕ) (i : Fin k) : Fin (k + 1) → ℤ := Pi.single i.castSucc 1 + (-1 : ℤ) • Pi.single i.succ 1

theorem aVec_gram (k : ℕ) (i j : Fin k) : aVec k i ⬝ᵥ ((1 : Matrix _ _ ℤ) *ᵥ aVec k j) = (aDiag k).cartan i j := by
  rw [one_mulVec, aVec, aVec, gram_shape]
  simp only [Diagram.cartan, aDiag, Diagram.ofRel, Matrix.of_apply, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ,
    Bool.or_eq_true, decide_eq_true_eq]
  split_ifs <;> omega

/-- **`A_k` has at most `k(k + 1)` roots.** -/
theorem roots_aDiag (k : ℕ) (hA : (aDiag k).PosDef) :
    (aDiag k).roots.Finite ∧ (aDiag k).roots.ncard ≤ k * (k + 1) := by
  have h := roots_bound_of_model (aDiag k) hA 1 (aVec k) (aVec_gram k) (↑(shellA (k + 1)))
    (Finset.finite_toSet _) (fun c hc => by
      rw [one_mulVec] at hc
      refine mem_shellA hc ?_
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [← Finset.mul_sum]
      simp [aVec, Finset.sum_add_distrib])
  refine ⟨h.1, h.2.trans ?_⟩
  rw [Set.ncard_coe_finset]
  refine card_shellA.trans ?_
  rw [Nat.add_sub_cancel, mul_comm]

/-- The first node of `D_k`'s model vector `i`. -/
def dA (k : ℕ) (i : Fin k) : Fin k := ⟨if i.val + 1 < k then i.val else k - 2, by have := i.isLt; split_ifs <;> omega⟩

/-- The second node of `D_k`'s model vector `i`. -/
def dB (k : ℕ) (i : Fin k) : Fin k :=
  ⟨if i.val + 1 < k then i.val + 1 else k - 1, by have := i.isLt; split_ifs <;> omega⟩

/-- The sign of `D_k`'s model vector `i`. -/
def dS (k : ℕ) (i : Fin k) : ℤ := if i.val + 1 < k then -1 else 1

/-- The model of `D_k`: `eᵢ − eᵢ₊₁` for `i ≤ k − 2` and `e_{k−2} + e_{k−1}`. -/
def dVec (k : ℕ) (i : Fin k) : Fin k → ℤ := Pi.single (dA k i) 1 + dS k i • Pi.single (dB k i) 1

theorem dVec_gram (k : ℕ) (hk : 2 ≤ k) (i j : Fin k) :
    dVec k i ⬝ᵥ ((1 : Matrix _ _ ℤ) *ᵥ dVec k j) = (dDiag k).cartan i j := by
  rw [one_mulVec, dVec, dVec, gram_shape]
  have hi := i.isLt
  have hj := j.isLt
  simp only [Diagram.cartan, dDiag, Diagram.ofRel, Matrix.of_apply, Fin.ext_iff, dA, dB, dS, Bool.or_eq_true,
    decide_eq_true_eq]
  split_ifs <;> omega

/-- **`D_k` has at most `2k(k − 1)` roots.** -/
theorem roots_dDiag (k : ℕ) (hk : 2 ≤ k) (hD : (dDiag k).PosDef) :
    (dDiag k).roots.Finite ∧ (dDiag k).roots.ncard ≤ 2 * k * (k - 1) := by
  have h := roots_bound_of_model (dDiag k) hD 1 (dVec k) (dVec_gram k hk) (↑(shellD k))
    (Finset.finite_toSet _) (fun c hc => by
      rw [one_mulVec] at hc
      exact mem_shellD hc)
  refine ⟨h.1, h.2.trans ?_⟩
  rw [Set.ncard_coe_finset]
  exact card_shellD

end Diagram

end RH.WittRoots
