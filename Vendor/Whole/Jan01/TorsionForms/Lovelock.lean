import Vendor.Whole.Jan01.TorsionForms.Every

/-!
# Lovelock's tensor of every order, and the contraction of two volumes

* `gdet u v`: the sign of the order in which `v` lists the directions of `u`, for any index type; `gd` of `OnlyFour.lean` at `Fin k`.
* **`lovR n k`**: Lovelock's tensor of order `k` in `n` dimensions, as a response. `lovR_one`, `lovR_two`: the tree's `lov1`, `lov2`.
* `gdet_contract`: a direction that both lists share can be added up.
* `pairing_normal`: a pairing written as `j` directions alone and `k` pairs.
* **`pair_volumes`**: the volume of `d` and the axes `r`, times the volume of `a` and the axes `s`, with the single directions shared and a curvature on each pair, is Lovelock's tensor of the order of the number of pairs.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.TorsionForms

open Finset Matrix RH.CascadeBoxes RH.FromSymmetry

variable {m n : ℕ} {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- The antisymmetric delta on any index type. -/
def gdet (u v : ι → Fin n) : ℝ := Matrix.det (Matrix.of fun i j => dl (u i) (v j))

theorem gdet_equiv (e : κ ≃ ι) (u v : ι → Fin n) : gdet (fun i => u (e i)) (fun i => v (e i)) = gdet u v := Matrix.det_submatrix_equiv_self e (Matrix.of fun i j => dl (u i) (v j))

theorem gdet_not_inj {u : ι → Fin n} (v : ι → Fin n) (h : ¬Function.Injective u) : gdet u v = 0 := by
  rw [Function.not_injective_iff] at h
  obtain ⟨i, j, h1, h2⟩ := h
  exact Matrix.det_zero_of_row_eq h2 (funext fun l => by show dl (u i) (v l) = dl (u j) (v l); rw [h1])

/-- **Lovelock's tensor of order `k`.** -/
def lovR (n k : ℕ) : Resp n k where
  coef a c c' b d d' := gdet (dirs a c c') (dirs b d d')
  alt _ _ _ _ _ _ h := gdet_not_inj _ h

theorem lovR_one (R : Cu n) : (lovR n 1).val R = lov1 R := by
  rw [← lovResp1_val]; funext a b
  let e : Option (Fin 1 ⊕ Fin 1) ≃ Fin 3 := ⟨fun o => o.elim 0 (Sum.elim ![1] ![2]), ![none, some (Sum.inl 0), some (Sum.inr 0)], fun o => by rcases o with _ | i | i <;> [rfl; (fin_cases i; rfl); (fin_cases i; rfl)], fun i => by fin_cases i <;> rfl⟩
  have h : ∀ (a : Fin n) (c c' : Fin 1 → Fin n), dirs a c c' = fun o => (Matrix.vecCons a (split1 (c, c')) : Fin 3 → Fin n) (e o) := fun a c c' => by
    funext o; rcases o with _ | i | i <;> [rfl; (fin_cases i; rfl); (fin_cases i; rfl)]
  simp only [Resp.val, lovR, lovResp1, h, gdet_equiv]; rfl

theorem lovR_two (R : Cu n) : (lovR n 2).val R = lov2 R := by
  rw [← lovResp2_val]; funext a b
  let e : Option (Fin 2 ⊕ Fin 2) ≃ Fin 5 := ⟨fun o => o.elim 0 (Sum.elim ![1, 3] ![2, 4]), ![none, some (Sum.inl 0), some (Sum.inr 0), some (Sum.inl 1), some (Sum.inr 1)],
    fun o => by rcases o with _ | i | i <;> [rfl; (fin_cases i <;> rfl); (fin_cases i <;> rfl)], fun i => by fin_cases i <;> rfl⟩
  have h : ∀ (a : Fin n) (c c' : Fin 2 → Fin n), dirs a c c' = fun o => (Matrix.vecCons a (split2 (c, c')) : Fin 5 → Fin n) (e o) := fun a c c' => by
    funext o; rcases o with _ | i | i <;> [rfl; (fin_cases i <;> rfl); (fin_cases i <;> rfl)]
  simp only [Resp.val, lovR, lovResp2, h, gdet_equiv]; rfl

/-- One shared direction. -/
theorem gdet_step (u v : ι → Fin n) (i : Fin n) : gdet (fun o : Option ι => o.elim i u) (fun o => o.elim i v) = if i ∈ univ.image u then 0 else gdet u v := by
  split_ifs with h
  · obtain ⟨j, -, hj⟩ := mem_image.1 h
    exact gdet_not_inj _ fun hi => by have := @hi none (some j) hj.symm; simp at this
  · have z : ∀ j, dl (u j) i = 0 := fun j => if_neg fun e => h (mem_image.2 ⟨j, mem_univ j, e⟩)
    unfold gdet
    rw [← Matrix.det_submatrix_equiv_self (Equiv.optionEquivSumPUnit.{0} ι).symm]
    have : (Matrix.of fun a b : Option ι => dl (a.elim i u) (b.elim i v)).submatrix (Equiv.optionEquivSumPUnit.{0} ι).symm (Equiv.optionEquivSumPUnit.{0} ι).symm =
        Matrix.fromBlocks (Matrix.of fun a b => dl (u a) (v b)) 0 (Matrix.of fun _ b => dl i (v b)) (1 : Matrix PUnit.{1} PUnit.{1} ℝ) := by
      ext a b; rcases a with a | a <;> rcases b with b | b
      · rfl
      · exact z a
      · rfl
      · show dl i i = (1 : Matrix PUnit.{1} PUnit.{1} ℝ) a b; rw [Subsingleton.elim a b, one_apply_eq]; exact if_pos rfl
    rw [this, Matrix.det_fromBlocks_zero₁₂, det_one, mul_one]

/-- **Shared directions are added up.** -/
theorem gdet_contract : ∀ j : ℕ, j + Fintype.card ι ≤ n → ∃ c : ℝ, 0 < c ∧ ∀ w : ι → Fin n, ∀ u : ι → Fin n,
    ∑ h : Fin j → Fin n, gdet (Sum.elim h u) (Sum.elim h w) = c * gdet u w := by
  intro j
  induction j with
  | zero =>
    refine fun _ => ⟨1, one_pos, fun w u => ?_⟩
    rw [Fintype.sum_unique, one_mul, ← gdet_equiv (Equiv.emptySum (Fin 0) ι) u w]
    congr 1 <;> (funext i; rcases i with i | i <;> [exact i.elim0; rfl])
  | succ j ih =>
    intro hj
    obtain ⟨c, hc, h⟩ := ih (by omega)
    refine ⟨(n - (j + Fintype.card ι) : ℕ) * c, mul_pos (Nat.cast_pos.2 (by omega)) hc, fun w u => ?_⟩
    let e : Option (Fin j ⊕ ι) ≃ Fin (j + 1) ⊕ ι :=
      ⟨fun o => o.elim (Sum.inl 0) (Sum.elim (fun i => Sum.inl i.succ) Sum.inr), Sum.elim (Fin.cases none fun i => some (Sum.inl i)) fun i => some (Sum.inr i),
        fun o => by rcases o with _ | i | i <;> rfl, fun o => by
          rcases o with i | i
          · refine Fin.cases rfl (fun i => rfl) i
          · rfl⟩
    have s1 : ∀ (i : Fin n) (h : Fin j → Fin n), gdet (Sum.elim (Fin.cons i h : Fin (j + 1) → Fin n) u) (Sum.elim (Fin.cons i h : Fin (j + 1) → Fin n) w) = if i ∈ univ.image (Sum.elim h u) then 0 else gdet (Sum.elim h u) (Sum.elim h w) := fun i h => by
      rw [← gdet_step, ← gdet_equiv e]
      congr 1 <;> (funext o; rcases o with _ | k | k <;> rfl)
    rw [← (Fin.consEquiv fun _ => Fin n).sum_comp, Fintype.sum_prod_type, sum_comm]
    have s2 : ∀ h : Fin j → Fin n, ∑ i, gdet (Sum.elim (Fin.cons i h : Fin (j + 1) → Fin n) u) (Sum.elim (Fin.cons i h : Fin (j + 1) → Fin n) w) = (n - (j + Fintype.card ι) : ℕ) * gdet (Sum.elim h u) (Sum.elim h w) := fun h => by
      simp only [s1]
      by_cases hi : Function.Injective (Sum.elim h u)
      · rw [sum_ite, sum_const_zero, zero_add, sum_const, nsmul_eq_mul]
        congr 2
        rw [filter_not, card_sdiff_of_subset (filter_subset _ _), card_univ, Fintype.card_fin]
        congr 1
        rw [show (univ.filter fun i => i ∈ univ.image (Sum.elim h u)) = univ.image (Sum.elim h u) by ext; simp, card_image_of_injective _ hi, card_univ, Fintype.card_sum, Fintype.card_fin]
      · rw [gdet_not_inj _ hi]; simp
    refine (sum_congr rfl fun h _ => s2 h).trans ?_
    rw [← mul_sum, h, mul_assoc]

/-- **A pairing in order**: `j` directions alone and `k` pairs. -/
theorem pairing_normal {π : Fin m → Fin m} (hπ : ∀ l, π (π l) = l) : ∃ j, ∃ θ : Fin j ⊕ (Fin (firsts π).card ⊕ Fin (firsts π).card) ≃ Fin m,
    (∀ i, π (θ (Sum.inl i)) = θ (Sum.inl i)) ∧ ∀ i, π (θ (Sum.inr (Sum.inl i))) = θ (Sum.inr (Sum.inr i)) ∧ θ (Sum.inr (Sum.inl i)) < θ (Sum.inr (Sum.inr i)) := by
  let J := univ.filter fun l => π l = l
  let e1 : Fin J.card ≃ J := (J.equivFinOfCardEq rfl).symm
  let e2 : Fin (firsts π).card ≃ firsts π := ((firsts π).equivFinOfCardEq rfl).symm
  have h1 : ∀ i, π (e1 i).1 = (e1 i).1 := fun i => (mem_filter.1 (e1 i).2).2
  have h2 : ∀ i, (e2 i).1 < π (e2 i).1 := fun i => (mem_filter.1 (e2 i).2).2
  let f : Fin J.card ⊕ (Fin (firsts π).card ⊕ Fin (firsts π).card) → Fin m := Sum.elim (fun i => (e1 i).1) (Sum.elim (fun i => (e2 i).1) fun i => π (e2 i).1)
  have bij : Function.Bijective f := by
    constructor
    · rintro (i | i | i) (j | j | j) h
      · exact congrArg Sum.inl (e1.injective (Subtype.ext h))
      · have a : (e1 i).1 = (e2 j).1 := h
        have b := h2 j; rw [← a, h1] at b; exact absurd b (lt_irrefl _)
      · have a : (e1 i).1 = π (e2 j).1 := h
        have c : (e2 j).1 = (e1 i).1 := by rw [← hπ (e2 j).1, ← a, h1]
        have b := h2 j; rw [← a, c] at b; exact absurd b (lt_irrefl _)
      · have a : (e2 i).1 = (e1 j).1 := h
        have b := h2 i; rw [a, h1] at b; exact absurd b (lt_irrefl _)
      · exact congrArg (Sum.inr ∘ Sum.inl) (e2.injective (Subtype.ext h))
      · have a : (e2 i).1 = π (e2 j).1 := h
        have b := h2 i; have c := h2 j; rw [a, hπ] at b; exact absurd b (lt_asymm c)
      · have a : π (e2 i).1 = (e1 j).1 := h
        have c : (e2 i).1 = (e1 j).1 := by rw [← hπ (e2 i).1, a, h1]
        have b := h2 i; rw [a, c] at b; exact absurd b (lt_irrefl _)
      · have a : π (e2 i).1 = (e2 j).1 := h
        have b := h2 i; have c := h2 j; rw [← a, hπ] at c; exact absurd b (lt_asymm c)
      · have a : π (e2 i).1 = π (e2 j).1 := h
        have := congrArg π a; rw [hπ, hπ] at this
        exact congrArg (Sum.inr ∘ Sum.inr) (e2.injective (Subtype.ext this))
    · intro l
      rcases lt_trichotomy l (π l) with h | h | h
      · obtain ⟨i, hi⟩ := e2.surjective ⟨l, mem_filter.2 ⟨mem_univ l, h⟩⟩
        exact ⟨Sum.inr (Sum.inl i), congrArg Subtype.val hi⟩
      · obtain ⟨i, hi⟩ := e1.surjective ⟨l, mem_filter.2 ⟨mem_univ l, h.symm⟩⟩
        exact ⟨Sum.inl i, congrArg Subtype.val hi⟩
      · obtain ⟨i, hi⟩ := e2.surjective ⟨π l, mem_filter.2 ⟨mem_univ _, by rw [hπ]; exact h⟩⟩
        exact ⟨Sum.inr (Sum.inr i), by show π (e2 i).1 = l; rw [hi, hπ]⟩
  exact ⟨J.card, Equiv.ofBijective f bij, h1, fun i => ⟨rfl, h2 i⟩⟩

/-- The product of two volumes. -/
theorem volN_mul (d a : Fin (m + 1)) (r s : Fin m → Fin (m + 1)) : volN d r * volN a s = gdet (Matrix.vecCons d r : Fin (m + 1) → Fin (m + 1)) (Matrix.vecCons a s) := by
  rw [volN, volN, ← det_transpose (Matrix.of (Matrix.vecCons (ax a) fun i => ax (s i))), ← det_mul]
  refine congrArg Matrix.det ?_
  have e : ∀ (d : Fin (m + 1)) (r : Fin m → Fin (m + 1)) i, (Matrix.vecCons (ax d) fun i => ax (r i) : Fin (m + 1) → Fin (m + 1) → ℝ) i = ax ((Matrix.vecCons d r : Fin (m + 1) → Fin (m + 1)) i) := fun d r i => by refine Fin.cases rfl (fun i => rfl) i
  ext i j
  rw [Matrix.mul_apply]; simp only [transpose_apply, Matrix.of_apply, e]
  simp [ax, dl, eq_comm]

/-- The components in the normal order. -/
theorem wt_normal {π : Fin m → Fin m} {j k : ℕ} (θ : Fin j ⊕ (Fin k ⊕ Fin k) ≃ Fin m) (h1 : ∀ i, π (θ (Sum.inl i)) = θ (Sum.inl i))
    (h2 : ∀ i, π (θ (Sum.inr (Sum.inl i))) = θ (Sum.inr (Sum.inr i)) ∧ θ (Sum.inr (Sum.inl i)) < θ (Sum.inr (Sum.inr i))) (hπ : ∀ l, π (π l) = l)
    (x : Fin m → Fin n → ℝ) (y : Fin m → Fin m → Mat n) (s : Fin m → Fin n) : wt π x y s =
      (∏ i, x (θ (Sum.inl i)) (s (θ (Sum.inl i)))) * ∏ i, y (θ (Sum.inr (Sum.inl i))) (θ (Sum.inr (Sum.inr i))) (s (θ (Sum.inr (Sum.inl i)))) (s (θ (Sum.inr (Sum.inr i)))) := by
  have h3 : ∀ i, π (θ (Sum.inr (Sum.inr i))) = θ (Sum.inr (Sum.inl i)) := fun i => by rw [← (h2 i).1, hπ]
  rw [wt, ← θ.prod_comp, Fintype.prod_sum_type, Fintype.prod_sum_type]
  congr 1
  · exact prod_congr rfl fun i _ => if_pos (h1 i)
  · rw [show (∏ i : Fin k, if π (θ (Sum.inr (Sum.inr i))) = θ (Sum.inr (Sum.inr i)) then x (θ (Sum.inr (Sum.inr i))) (s (θ (Sum.inr (Sum.inr i)))) else if θ (Sum.inr (Sum.inr i)) < π (θ (Sum.inr (Sum.inr i))) then y (θ (Sum.inr (Sum.inr i))) (π (θ (Sum.inr (Sum.inr i)))) (s (θ (Sum.inr (Sum.inr i)))) (s (π (θ (Sum.inr (Sum.inr i))))) else 1) = 1 from
      prod_eq_one fun i _ => by rw [h3, if_neg (h2 i).2.ne, if_neg (lt_asymm (h2 i).2)], mul_one]
    exact prod_congr rfl fun i _ => by rw [(h2 i).1, if_neg (h2 i).2.ne', if_pos (h2 i).2]

/-- Axes on the directions, in the normal order. -/
def split3 {j k : ℕ} (θ : Fin j ⊕ (Fin k ⊕ Fin k) ≃ Fin m) : (Fin j → Fin n) × (Fin k → Fin n) × (Fin k → Fin n) ≃ (Fin m → Fin n) :=
  ((Equiv.prodCongr (Equiv.refl _) (Equiv.sumArrowEquivProdArrow _ _ _).symm).trans (Equiv.sumArrowEquivProdArrow _ _ _).symm).trans (Equiv.arrowCongr θ (Equiv.refl _))

theorem split3_apply {j k : ℕ} (θ : Fin j ⊕ (Fin k ⊕ Fin k) ≃ Fin m) (z : (Fin j → Fin n) × (Fin k → Fin n) × (Fin k → Fin n)) (o) : split3 θ z (θ o) = Sum.elim z.1 (Sum.elim z.2.1 z.2.2) o := by
  show Sum.elim z.1 (Sum.elim z.2.1 z.2.2) (θ.symm (θ o)) = _; rw [θ.symm_apply_apply]

/-- **Two volumes with a pairing between them are Lovelock's tensor.** -/
theorem pair_volumes {π : Fin m → Fin m} (hπ : ∀ l, π (π l) = l) : ∃ c : ℝ, 0 < c ∧ ∀ (Q : Fin (m + 1) → Fin (m + 1) → Mat (m + 1)) (d a : Fin (m + 1)),
    ∑ r : Fin m → Fin (m + 1), ∑ s : Fin m → Fin (m + 1), volN d r * volN a s * wt π (fun l => ax (r l)) (fun l k => Q (r l) (r k)) s = c * (lovR (m + 1) (firsts π).card).val (fun x x' b b' => Q x x' b b') d a := by
  obtain ⟨j, θ, h1, h2⟩ := pairing_normal hπ
  generalize (firsts π).card = k at θ h1 h2
  have card : j + (k + k) = m := by have := Fintype.card_congr θ; simpa using this
  obtain ⟨c, hc, con⟩ := gdet_contract (n := m + 1) (ι := Option (Fin k ⊕ Fin k)) j (by simp; omega)
  refine ⟨c, hc, fun Q d a => ?_⟩
  let Ξ : Fin j ⊕ Option (Fin k ⊕ Fin k) ≃ Fin (m + 1) :=
    ⟨Sum.elim (fun i => (θ (Sum.inl i)).succ) fun o => o.elim 0 fun x => (θ (Sum.inr x)).succ, Fin.cases (Sum.inr none) fun l => Sum.elim Sum.inl (fun x => Sum.inr (some x)) (θ.symm l),
      fun o => by rcases o with i | _ | x <;> simp, fun l => by
        refine Fin.cases rfl (fun l => ?_) l
        obtain ⟨o, rfl⟩ := θ.surjective l
        rcases o with i | x <;> simp⟩
  have g : ∀ z z' : (Fin j → Fin (m + 1)) × (Fin k → Fin (m + 1)) × (Fin k → Fin (m + 1)), volN d (split3 θ z) * volN a (split3 θ z') = gdet (Sum.elim z.1 (dirs d z.2.1 z.2.2)) (Sum.elim z'.1 (dirs a z'.2.1 z'.2.2)) := fun z z' => by
    rw [volN_mul, ← gdet_equiv Ξ]
    congr 1 <;> (funext o; rcases o with i | _ | i | i <;> first | rfl | exact split3_apply θ _ _)
  have inner : ∀ z : (Fin j → Fin (m + 1)) × (Fin k → Fin (m + 1)) × (Fin k → Fin (m + 1)),
      ∑ s, volN d (split3 θ z) * volN a s * wt π (fun l => ax (split3 θ z l)) (fun l k => Q (split3 θ z l) (split3 θ z k)) s =
      ∑ z' : (Fin j → Fin (m + 1)) × (Fin k → Fin (m + 1)) × (Fin k → Fin (m + 1)), gdet (Sum.elim z.1 (dirs d z.2.1 z.2.2)) (Sum.elim z'.1 (dirs a z'.2.1 z'.2.2)) * ((∏ i, ax (z.1 i) (z'.1 i)) * ∏ i, Q (z.2.1 i) (z.2.2 i) (z'.2.1 i) (z'.2.2 i)) := fun z => by
    rw [← (split3 θ).sum_comp]; refine sum_congr rfl fun z' _ => ?_
    rw [g, wt_normal θ h1 h2 hπ]; simp only [split3_apply, Sum.elim_inl, Sum.elim_inr]
  rw [← (split3 θ).sum_comp, sum_congr rfl fun z _ => inner z]
  simp only [Fintype.sum_prod_type]
  -- the single directions are shared
  have sh : ∀ (h : Fin j → Fin (m + 1)) (G : (Fin j → Fin (m + 1)) → ℝ), ∑ h', G h' * ∏ i, ax (h i) (h' i) = G h := fun h G => by
    rw [sum_eq_single h (fun h' _ hne => ?_) (by simp)]
    · simp [ax]
    · obtain ⟨i, hi⟩ := Function.ne_iff.1 hne
      rw [prod_eq_zero (mem_univ i) (show ax (h i) (h' i) = 0 from if_neg (Ne.symm hi)), mul_zero]
  have e : ∀ h c0 c0', ∑ h' : Fin j → Fin (m + 1), ∑ p : Fin k → Fin (m + 1), ∑ p' : Fin k → Fin (m + 1), gdet (Sum.elim h (dirs d c0 c0')) (Sum.elim h' (dirs a p p')) * ((∏ i, ax (h i) (h' i)) * ∏ i, Q (c0 i) (c0' i) (p i) (p' i)) =
      ∑ p : Fin k → Fin (m + 1), ∑ p' : Fin k → Fin (m + 1), gdet (Sum.elim h (dirs d c0 c0')) (Sum.elim h (dirs a p p')) * ∏ i, Q (c0 i) (c0' i) (p i) (p' i) := fun h c0 c0' => by
    rw [← sh h fun h' => ∑ p : Fin k → Fin (m + 1), ∑ p' : Fin k → Fin (m + 1), gdet (Sum.elim h (dirs d c0 c0')) (Sum.elim h' (dirs a p p')) * ∏ i, Q (c0 i) (c0' i) (p i) (p' i)]
    refine sum_congr rfl fun h' _ => ?_
    rw [sum_mul]; refine sum_congr rfl fun p _ => ?_
    rw [sum_mul]; exact sum_congr rfl fun p' _ => by ring
  simp only [e]
  rw [sum_comm]
  show _ = c * ∑ _, _
  rw [mul_sum]; refine sum_congr rfl fun c0 _ => ?_
  rw [sum_comm, mul_sum]; refine sum_congr rfl fun c0' _ => ?_
  rw [sum_comm, mul_sum]; refine sum_congr rfl fun p _ => ?_
  rw [sum_comm, mul_sum]; refine sum_congr rfl fun p' _ => ?_
  rw [← sum_mul, con]; show _ = c * (gdet _ _ * _); ring

end RH.TorsionForms
