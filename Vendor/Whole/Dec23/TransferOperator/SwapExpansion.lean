import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Two copies of a local weight, and the chains that join two sets of sites

`I` is a finite set of sites, each carrying a point of a probability space `(G, ν)`; `P` is a finite set of cells, the cell
`p` with its sites `s p` and a weight `c ≤ w p ≤ 1` that depends on the sites of `p` only. On two independent copies
`x : I → G × G` the weight is `∏_p dw p`, `dw p x = w p x₁ · w p x₂ = c² + rem p x` with `0 ≤ rem p ≤ (1 - c²) dw p`.

* `swapOn C`: exchange the two copies at the sites of `C`; it preserves the measure.
* `reach s A S k`: the sites reached from `S` by `k` steps through the cells of `A`.
* `chains s k`: the lists of `k + 1` cells, each sharing a site with the next.
* `swap_bound`: let `F` change sign under every `swapOn C` with `S₀ ⊆ C` and `C` disjoint from `S₁`, and let every chain of
  cells from `S₀` to `S₁` have at least `k + 1` cells. Then
  `|∫ F ∏ dw| ≤ M |P| D^k (1 - c²)^(k + 1) ∫ ∏ dw`, for `|F| ≤ M` and at most `D` cells sharing a site with a given one.

Why it is here: with the plaquettes of the 4D lattice as cells and two time slices as `S₀`, `S₁`, it bounds the second
eigenvalue of the transfer operator at small coupling by a number that does not depend on the volume.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RH.TransferOperator

open MeasureTheory Finset

variable {I P G : Type*} [Fintype I] [DecidableEq I] [Fintype P] [DecidableEq P] [MeasurableSpace G]

/-! ## The swap -/

/-- Exchange the two copies at the sites of `C`. -/
def swapOn (C : Finset I) (x : I → G × G) : I → G × G := fun i => if i ∈ C then (x i).swap else x i

theorem measurePreserving_swapOn (ν : Measure G) [IsProbabilityMeasure ν] (C : Finset I) :
    MeasurePreserving (swapOn C) (Measure.pi fun _ : I => ν.prod ν) (Measure.pi fun _ : I => ν.prod ν) := by
  have h : ∀ i : I, MeasurePreserving (fun y : G × G => if i ∈ C then y.swap else y) (ν.prod ν) (ν.prod ν) := fun i => by
    by_cases hi : i ∈ C
    · simp only [hi, if_true]; exact Measure.measurePreserving_swap
    · simp only [hi, if_false]; exact MeasurePreserving.id _
  exact measurePreserving_pi _ _ h

theorem swapOn_swapOn (C : Finset I) (x : I → G × G) : swapOn C (swapOn C x) = x := by
  funext i
  unfold swapOn
  split_ifs <;> simp

theorem measurable_swapOn (C : Finset I) : Measurable (swapOn (G := G) C) := by
  refine measurable_pi_lambda _ fun i => ?_
  unfold swapOn
  by_cases hi : i ∈ C
  · simp only [hi, if_true]; exact measurable_swap.comp (measurable_pi_apply i)
  · simp only [hi, if_false]; exact measurable_pi_apply i

/-- The swap as a measurable equivalence. -/
def swapEquiv (C : Finset I) : (I → G × G) ≃ᵐ (I → G × G) where
  toFun := swapOn C
  invFun := swapOn C
  left_inv := swapOn_swapOn C
  right_inv := swapOn_swapOn C
  measurable_toFun := measurable_swapOn C
  measurable_invFun := measurable_swapOn C

/-! ## Local weights -/

/-- Weights in `[c, 1]`, the weight of a cell depending on its sites only. -/
structure LocalWeight (s : P → Finset I) (w : P → (I → G) → ℝ) (c : ℝ) : Prop where
  meas : ∀ p, Measurable (w p)
  dep : ∀ p x y, (∀ i ∈ s p, x i = y i) → w p x = w p y
  pos : 0 < c
  lo : ∀ p x, c ≤ w p x
  hi : ∀ p x, w p x ≤ 1

/-- The weight of a cell on two copies. -/
def dw (w : P → (I → G) → ℝ) (p : P) (x : I → G × G) : ℝ := w p (fun i => (x i).1) * w p (fun i => (x i).2)

/-- The part of the weight above its lower bound. -/
def rem (w : P → (I → G) → ℝ) (c : ℝ) (p : P) (x : I → G × G) : ℝ := dw w p x - c ^ 2

section weights

variable {s : P → Finset I} {w : P → (I → G) → ℝ} {c : ℝ}

theorem LocalWeight.measurable_dw (h : LocalWeight s w c) (p : P) : Measurable (dw w p) :=
  ((h.meas p).comp (measurable_pi_lambda _ fun i => measurable_fst.comp (measurable_pi_apply i))).mul
    ((h.meas p).comp (measurable_pi_lambda _ fun i => measurable_snd.comp (measurable_pi_apply i)))

theorem LocalWeight.dw_pos (h : LocalWeight s w c) (p : P) (x : I → G × G) : 0 < dw w p x :=
  mul_pos (h.pos.trans_le (h.lo p _)) (h.pos.trans_le (h.lo p _))

theorem LocalWeight.dw_le_one (h : LocalWeight s w c) (p : P) (x : I → G × G) : dw w p x ≤ 1 :=
  mul_le_one₀ (h.hi p _) (h.pos.le.trans (h.lo p _)) (h.hi p _)

theorem LocalWeight.rem_nonneg (h : LocalWeight s w c) (p : P) (x : I → G × G) : 0 ≤ rem w c p x := by
  have := mul_le_mul (h.lo p fun i => (x i).1) (h.lo p fun i => (x i).2) h.pos.le (h.pos.le.trans (h.lo p _))
  unfold rem dw
  nlinarith

theorem LocalWeight.rem_le (h : LocalWeight s w c) (p : P) (x : I → G × G) : rem w c p x ≤ (1 - c ^ 2) * dw w p x := by
  have h1 := h.dw_le_one p x
  unfold rem
  nlinarith [sq_nonneg c]

theorem LocalWeight.dw_swap (h : LocalWeight s w c) {C : Finset I} {p : P} (hp : s p ⊆ C ∨ Disjoint (s p) C)
    (x : I → G × G) : dw w p (swapOn C x) = dw w p x := by
  unfold dw
  rcases hp with hp | hp
  · rw [h.dep p (fun i => (swapOn C x i).1) (fun i => (x i).2) fun i hi => by simp [swapOn, hp hi],
      h.dep p (fun i => (swapOn C x i).2) (fun i => (x i).1) fun i hi => by simp [swapOn, hp hi], mul_comm]
  · have hn : ∀ i ∈ s p, i ∉ C := fun i hi => Finset.disjoint_left.1 hp hi
    rw [h.dep p (fun i => (swapOn C x i).1) (fun i => (x i).1) fun i hi => by simp [swapOn, hn i hi],
      h.dep p (fun i => (swapOn C x i).2) (fun i => (x i).2) fun i hi => by simp [swapOn, hn i hi]]

/-- The term of the set `A` of cells in the expansion of `∏_p (rem p + c²)`. -/
def term (w : P → (I → G) → ℝ) (c : ℝ) (A : Finset P) (x : I → G × G) : ℝ :=
  (∏ p ∈ A, rem w c p x) * ∏ _p ∈ univ \ A, c ^ 2

theorem sum_term (w : P → (I → G) → ℝ) (c : ℝ) (x : I → G × G) :
    ∏ p, dw w p x = ∑ A ∈ (univ : Finset P).powerset, term w c A x := by
  unfold term
  rw [← Finset.prod_add]
  exact Finset.prod_congr rfl fun p _ => by unfold rem; ring

theorem LocalWeight.term_nonneg (h : LocalWeight s w c) (A : Finset P) (x : I → G × G) : 0 ≤ term w c A x :=
  mul_nonneg (Finset.prod_nonneg fun p _ => h.rem_nonneg p x) (Finset.prod_nonneg fun _ _ => sq_nonneg c)

theorem LocalWeight.term_le (h : LocalWeight s w c) (A : Finset P) (x : I → G × G) : term w c A x ≤ 1 := by
  have h1 : term w c A x ≤ ∏ p, dw w p x := by
    rw [sum_term w c]
    exact Finset.single_le_sum (f := fun A => term w c A x) (fun B _ => h.term_nonneg B x)
      (Finset.mem_powerset.2 (Finset.subset_univ A))
  exact h1.trans (Finset.prod_le_one (fun p _ => (h.dw_pos p x).le) fun p _ => h.dw_le_one p x)

theorem LocalWeight.measurable_term (h : LocalWeight s w c) (A : Finset P) : Measurable (term w c A) :=
  (Finset.measurable_fun_prod _ fun p _ => (h.measurable_dw p).sub_const _).mul_const _

/-- The terms that contain the cells of `l` add up to at most `(1 - c²)^|l|` of the whole weight. -/
theorem LocalWeight.sum_term_le (h : LocalWeight s w c) (hc : c ≤ 1) (l : Finset P) (x : I → G × G) :
    ∑ A ∈ (univ : Finset P).powerset, (if l ⊆ A then term w c A x else 0) ≤ (1 - c ^ 2) ^ l.card * ∏ p, dw w p x := by
  have hq : 0 ≤ 1 - c ^ 2 := by nlinarith [h.pos]
  have h1 : ∑ A ∈ (univ : Finset P).powerset, (if l ⊆ A then term w c A x else 0) =
      ∏ p, (rem w c p x + if p ∈ l then 0 else c ^ 2) := by
    rw [Finset.prod_add]
    refine Finset.sum_congr rfl fun A _ => ?_
    by_cases hA : l ⊆ A
    · rw [if_pos hA]
      unfold term
      congr 1
      refine Finset.prod_congr rfl fun p hp => ?_
      rw [if_neg fun hl => (Finset.mem_sdiff.1 hp).2 (hA hl)]
    · rw [if_neg hA]
      obtain ⟨p, hpl, hpA⟩ := Finset.not_subset.1 hA
      have h0 : ∏ p ∈ univ \ A, (if p ∈ l then 0 else c ^ 2) = 0 :=
        Finset.prod_eq_zero (i := p) (Finset.mem_sdiff.2 ⟨Finset.mem_univ p, hpA⟩) (if_pos hpl)
      rw [h0, mul_zero]
  have h2 : (1 - c ^ 2) ^ l.card * ∏ p, dw w p x = ∏ p, ((if p ∈ l then 1 - c ^ 2 else 1) * dw w p x) := by
    rw [Finset.prod_mul_distrib, Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const]
  rw [h1, h2]
  refine Finset.prod_le_prod (fun p _ => ?_) fun p _ => ?_
  · split_ifs
    · simpa using h.rem_nonneg p x
    · exact add_nonneg (h.rem_nonneg p x) (sq_nonneg c)
  · split_ifs
    · simpa using h.rem_le p x
    · unfold rem; linarith

end weights

/-! ## Reach and chains -/

/-- The sites reached from `S` in `k` steps through the cells of `A`. -/
def reach (s : P → Finset I) (A : Finset P) (S : Finset I) : ℕ → Finset I
  | 0 => S
  | k + 1 => reach s A S k ∪ (A.filter fun p => (s p ∩ reach s A S k).Nonempty).biUnion s

/-- The lists of `k + 1` cells, each sharing a site with the next. -/
def chains (s : P → Finset I) : ℕ → Finset (List P)
  | 0 => univ.image fun p => [p]
  | k + 1 => (chains s k).biUnion fun l =>
      (univ.filter fun p => ∃ q ∈ l.head?, (s p ∩ s q).Nonempty).image fun p => p :: l

theorem card_chains (s : P → Finset I) {D : ℕ} (hD : ∀ q, (univ.filter fun p => (s p ∩ s q).Nonempty).card ≤ D) (k : ℕ) :
    (chains s k).card ≤ Fintype.card P * D ^ k := by
  induction k with
  | zero => simpa [chains] using Finset.card_image_le (s := (univ : Finset P)) (f := fun p => [p])
  | succ k ih =>
    refine (Finset.card_biUnion_le_card_mul _ _ D fun l _ => ?_).trans
      ((Nat.mul_le_mul_right D ih).trans (by rw [pow_succ, mul_assoc]))
    refine Finset.card_image_le.trans ?_
    cases l with
    | nil => simp
    | cons q l => simpa using hD q

theorem reach_mono (s : P → Finset I) (A : Finset P) (S : Finset I) (k : ℕ) : reach s A S k ⊆ reach s A S (k + 1) :=
  Finset.subset_union_left

theorem subset_reach (s : P → Finset I) (A : Finset P) (S : Finset I) (k : ℕ) : S ⊆ reach s A S k := by
  induction k with
  | zero => exact Finset.Subset.refl _
  | succ k ih => exact ih.trans (reach_mono s A S k)

/-- A site first reached at step `k + 1` ends a chain of `k + 1` distinct cells of `A`. -/
theorem exists_chain (s : P → Finset I) (A : Finset P) (S : Finset I) (k : ℕ) {i : I} (hi : i ∈ reach s A S (k + 1))
    (hi' : i ∉ reach s A S k) :
    ∃ l ∈ chains s k, l.Nodup ∧ l.length = k + 1 ∧ (∀ p ∈ l, p ∈ A ∧ (s p ∩ reach s A S k).Nonempty) ∧
      ∃ q ∈ l.head?, i ∈ s q := by
  induction k generalizing i with
  | zero =>
    rcases Finset.mem_union.1 hi with h | h
    · exact absurd h hi'
    · obtain ⟨p, hp, hip⟩ := Finset.mem_biUnion.1 h
      rw [Finset.mem_filter] at hp
      exact ⟨[p], by simp [chains], by simp, rfl, by simpa using hp, p, by simp, hip⟩
  | succ k ih =>
    rcases Finset.mem_union.1 hi with h | h
    · exact absurd h hi'
    · obtain ⟨p, hp, hip⟩ := Finset.mem_biUnion.1 h
      rw [Finset.mem_filter] at hp
      have hno : ¬ (s p ∩ reach s A S k).Nonempty := fun hne =>
        hi' (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨p, Finset.mem_filter.2 ⟨hp.1, hne⟩, hip⟩))
      obtain ⟨j, hj⟩ := hp.2
      rw [Finset.mem_inter] at hj
      have hj' : j ∉ reach s A S k := fun h => hno ⟨j, Finset.mem_inter.2 ⟨hj.1, h⟩⟩
      obtain ⟨l, hl, hnd, hlen, hall, q, hq, hjq⟩ := ih hj.2 hj'
      refine ⟨p :: l, ?_, ?_, by simp [hlen], ?_, p, by simp, hip⟩
      · rw [chains, Finset.mem_biUnion]
        refine ⟨l, hl, Finset.mem_image.2 ⟨p, ?_, rfl⟩⟩
        rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ p, q, hq, j, Finset.mem_inter.2 ⟨hj.1, hjq⟩⟩
      · exact List.nodup_cons.2 ⟨fun hpl => hno (hall p hpl).2, hnd⟩
      · intro p' hp'
        rcases List.mem_cons.1 hp' with rfl | hp'
        · exact hp
        · obtain ⟨h1, h2⟩ := hall p' hp'
          exact ⟨h1, h2.mono (Finset.inter_subset_inter_left (reach_mono s A S k))⟩

theorem level_reach (s : P → Finset I) (A : Finset P) {S : Finset I} (h : I → ℕ) (h0 : ∀ i ∈ S, h i = 0)
    (hs : ∀ p, ∀ i ∈ s p, ∀ j ∈ s p, h j ≤ h i + 1) (k : ℕ) : ∀ i ∈ reach s A S k, h i ≤ k := by
  induction k with
  | zero => exact fun i hi => (h0 i hi).le
  | succ k ih =>
    intro i hi
    rcases Finset.mem_union.1 hi with hi | hi
    · exact (ih i hi).trans (Nat.le_succ k)
    · obtain ⟨p, hp, hip⟩ := Finset.mem_biUnion.1 hi
      obtain ⟨j, hj⟩ := (Finset.mem_filter.1 hp).2
      rw [Finset.mem_inter] at hj
      exact (hs p j hj.1 i hip).trans (Nat.succ_le_succ (ih j hj.2))

/-! ## The bound -/

/-- **The swap bound.** -/
theorem swap_bound (ν : Measure G) [IsProbabilityMeasure ν] {s : P → Finset I} {w : P → (I → G) → ℝ} {c : ℝ}
    (hw : LocalWeight s w c) (hc : c ≤ 1) {S₀ S₁ : Finset I} (h : I → ℕ) (h0 : ∀ i ∈ S₀, h i = 0) {k : ℕ}
    (h1 : ∀ i ∈ S₁, k + 1 ≤ h i) (hs : ∀ p, ∀ i ∈ s p, ∀ j ∈ s p, h j ≤ h i + 1) {D : ℕ}
    (hD : ∀ q, (univ.filter fun p => (s p ∩ s q).Nonempty).card ≤ D) {F : (I → G × G) → ℝ} (hFm : Measurable F) {M : ℝ}
    (hFb : ∀ x, |F x| ≤ M) (hF : ∀ C, S₀ ⊆ C → Disjoint C S₁ → ∀ x, F (swapOn C x) = -F x) :
    |∫ x, F x * ∏ p, dw w p x ∂(Measure.pi fun _ : I => ν.prod ν)| ≤
      M * (Fintype.card P * D ^ k : ℕ) * (1 - c ^ 2) ^ (k + 1) *
        ∫ x, ∏ p, dw w p x ∂(Measure.pi fun _ : I => ν.prod ν) := by
  set m := Measure.pi fun _ : I => ν.prod ν with hm
  have hM : 0 ≤ M := by
    obtain ⟨x⟩ : Nonempty (I → G × G) := by
      have : Nonempty G := ν.nonempty_of_neZero
      infer_instance
    exact (abs_nonneg _).trans (hFb x)
  have hq : 0 ≤ 1 - c ^ 2 := by nlinarith [hw.pos]
  have hti : ∀ A, Integrable (term w c A) m := fun A =>
    Integrable.of_bound (hw.measurable_term A).aestronglyMeasurable 1 (Filter.Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hw.term_nonneg A x)]; exact hw.term_le A x)
  have hFti : ∀ A, Integrable (fun x => F x * term w c A x) m := fun A =>
    (hti A).bdd_mul (c := M) hFm.aestronglyMeasurable (Filter.Eventually.of_forall fun x => hFb x)
  have hWi : Integrable (fun x => ∏ p, dw w p x) m := by
    simp only [sum_term w c]
    exact integrable_finsetSum _ fun A _ => hti A
  -- each term is bounded by the chains it contains
  have hA : ∀ A : Finset P, |∫ x, F x * term w c A x ∂m| ≤
      M * ∑ l ∈ (chains s k).filter (fun l => l.Nodup ∧ l.length = k + 1),
        (if l.toFinset ⊆ A then ∫ x, term w c A x ∂m else 0) := fun A => by
    have hnn : 0 ≤ ∫ x, term w c A x ∂m := integral_nonneg fun x => hw.term_nonneg A x
    have hsn : ∀ l ∈ (chains s k).filter (fun l => l.Nodup ∧ l.length = k + 1),
        0 ≤ (if l.toFinset ⊆ A then ∫ x, term w c A x ∂m else 0) := fun l _ => by split_ifs; exacts [hnn, le_rfl]
    by_cases hr : reach s A S₀ (k + 1) ⊆ reach s A S₀ k
    · -- the reach is closed and misses `S₁`: the swap kills the term
      set C := reach s A S₀ k with hC
      have hcl : ∀ p ∈ A, s p ⊆ C ∨ Disjoint (s p) C := fun p hp => by
        by_cases hne : (s p ∩ C).Nonempty
        · exact Or.inl fun i hi => hr (Finset.mem_union_right _
            (Finset.mem_biUnion.2 ⟨p, Finset.mem_filter.2 ⟨hp, hne⟩, hi⟩))
        · exact Or.inr (Finset.disjoint_iff_inter_eq_empty.2 (Finset.not_nonempty_iff_eq_empty.1 hne))
      have hdis : Disjoint C S₁ := Finset.disjoint_left.2 fun i hi hi1 => by
        have h2 := level_reach s A h h0 hs k i hi
        have h3 := h1 i hi1
        omega
      have hsw : ∀ x, F (swapOn C x) * term w c A (swapOn C x) = -(F x * term w c A x) := fun x => by
        have ht : term w c A (swapOn C x) = term w c A x := by
          unfold term
          congr 1
          refine Finset.prod_congr rfl fun p hp => ?_
          unfold rem
          rw [hw.dw_swap (hcl p hp)]
        rw [hF C (subset_reach s A S₀ k) hdis, ht, neg_mul]
      have h4 : ∫ x, F (swapOn C x) * term w c A (swapOn C x) ∂m = ∫ x, F x * term w c A x ∂m :=
        (measurePreserving_swapOn ν C).integral_comp' (f := swapEquiv C) fun x => F x * term w c A x
      simp only [hsw, integral_neg] at h4
      have h5 : ∫ x, F x * term w c A x ∂m = 0 := by linarith
      rw [h5, abs_zero]
      exact mul_nonneg hM (Finset.sum_nonneg hsn)
    · obtain ⟨i, hi, hi'⟩ := Finset.not_subset.1 hr
      obtain ⟨l, hl, hnd, hlen, hall, -⟩ := exists_chain s A S₀ k hi hi'
      have hlA : l.toFinset ⊆ A := fun p hp => (hall p (List.mem_toFinset.1 hp)).1
      have h6 : |∫ x, F x * term w c A x ∂m| ≤ M * ∫ x, term w c A x ∂m := by
        rw [← integral_const_mul]
        refine (abs_integral_le_integral_abs).trans (integral_mono (hFti A).abs ((hti A).const_mul M) fun x => ?_)
        simp only
        rw [abs_mul, abs_of_nonneg (hw.term_nonneg A x)]
        exact mul_le_mul_of_nonneg_right (hFb x) (hw.term_nonneg A x)
      refine h6.trans (mul_le_mul_of_nonneg_left ?_ hM)
      have h7 := Finset.single_le_sum hsn (Finset.mem_filter.2 ⟨hl, hnd, hlen⟩)
      simpa only [hlA, if_true] using h7
  -- the terms that contain one chain
  have hl : ∀ l ∈ (chains s k).filter (fun l => l.Nodup ∧ l.length = k + 1),
      ∑ A ∈ (univ : Finset P).powerset, (if l.toFinset ⊆ A then ∫ x, term w c A x ∂m else 0) ≤
        (1 - c ^ 2) ^ (k + 1) * ∫ x, ∏ p, dw w p x ∂m := fun l hl => by
    obtain ⟨-, hnd, hlen⟩ := Finset.mem_filter.1 hl
    have h8 : ∑ A ∈ (univ : Finset P).powerset, (if l.toFinset ⊆ A then ∫ x, term w c A x ∂m else 0) =
        ∫ x, ∑ A ∈ (univ : Finset P).powerset, (if l.toFinset ⊆ A then term w c A x else 0) ∂m := by
      rw [integral_finsetSum _ fun A _ => by split_ifs; exacts [hti A, integrable_zero _ _ _]]
      exact Finset.sum_congr rfl fun A _ => by split_ifs <;> simp
    rw [h8, ← integral_const_mul]
    refine integral_mono (integrable_finsetSum _ fun A _ => by split_ifs; exacts [hti A, integrable_zero _ _ _])
      (hWi.const_mul _) fun x => ?_
    have h9 := hw.sum_term_le hc l.toFinset x
    rwa [List.toFinset_card_of_nodup hnd, hlen] at h9
  have hsplit : ∫ x, F x * ∏ p, dw w p x ∂m = ∑ A ∈ (univ : Finset P).powerset, ∫ x, F x * term w c A x ∂m := by
    rw [← integral_finsetSum _ fun A _ => hFti A]
    simp only [sum_term w c, Finset.mul_sum]
  have hWn : 0 ≤ ∫ x, ∏ p, dw w p x ∂m := integral_nonneg fun x => Finset.prod_nonneg fun p _ => (hw.dw_pos p x).le
  rw [hsplit]
  calc |∑ A ∈ (univ : Finset P).powerset, ∫ x, F x * term w c A x ∂m|
      ≤ ∑ A ∈ (univ : Finset P).powerset, |∫ x, F x * term w c A x ∂m| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ A ∈ (univ : Finset P).powerset, M * ∑ l ∈ (chains s k).filter (fun l => l.Nodup ∧ l.length = k + 1),
        (if l.toFinset ⊆ A then ∫ x, term w c A x ∂m else 0) := Finset.sum_le_sum fun A _ => hA A
    _ = M * ∑ l ∈ (chains s k).filter (fun l => l.Nodup ∧ l.length = k + 1),
        ∑ A ∈ (univ : Finset P).powerset, (if l.toFinset ⊆ A then ∫ x, term w c A x ∂m else 0) := by
        rw [← Finset.mul_sum, Finset.sum_comm]
    _ ≤ M * ∑ _l ∈ (chains s k).filter (fun l => l.Nodup ∧ l.length = k + 1),
        (1 - c ^ 2) ^ (k + 1) * ∫ x, ∏ p, dw w p x ∂m :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hl) hM
    _ = M * (((chains s k).filter (fun l => l.Nodup ∧ l.length = k + 1)).card : ℝ) *
        ((1 - c ^ 2) ^ (k + 1) * ∫ x, ∏ p, dw w p x ∂m) := by
        rw [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ M * (Fintype.card P * D ^ k : ℕ) * ((1 - c ^ 2) ^ (k + 1) * ∫ x, ∏ p, dw w p x ∂m) := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hM) (mul_nonneg (pow_nonneg hq _) hWn)
        exact_mod_cast (Finset.card_filter_le _ _).trans (card_chains s hD k)
    _ = _ := by ring

end RH.TransferOperator
