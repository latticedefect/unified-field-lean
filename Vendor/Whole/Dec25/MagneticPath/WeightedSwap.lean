import Vendor.Whole.Dec23.TransferOperator.SwapExpansion

/-!
# The swap expansion with a floor for each cell, and chains that do not turn back

Tom, 2026-12-25: "Go straight to 4D. Try it on the 4D transfer step at strong coupling; skip the 2D case".

`RH.TransferOperator.swap_bound` bounds what two copies of a local weight remember of a boundary by chains of cells, every cell with the
same floor `c`; it needs `40 (1 - c²) < 1`, so every plaquette must be near constant. Here each cell has its own floor.

* `straight`: the chains in which a cell meets the one before it and misses the one before that. **`exists_straight`**: a site first
  reached at a step ends such a chain (it is a shortest one).
* **`sum_straight_le`**: their weights add up geometrically when one step that does not turn back has weight at most `α`.
* **`weighted_swap_bound`**: the swap bound with those weights. A cell with a small floor costs nothing as long as it leads one way
  only: that is a link followed through time.

The first part repeats `SwapExpansion.lean` with `c` depending on the cell. Used by name: `dw`, `swapOn`, `swapEquiv`,
`measurePreserving_swapOn`, `reach`, `level_reach`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RH.MagneticPath

open MeasureTheory Finset RH.TransferOperator

variable {I P G : Type*} [Fintype I] [DecidableEq I] [Fintype P] [DecidableEq P] [MeasurableSpace G]

/-! ## Weights with a floor for each cell -/

/-- Weights in `[c p, 1]`, the weight of a cell depending on its sites only. -/
structure CellWeight (s : P → Finset I) (w : P → (I → G) → ℝ) (c : P → ℝ) : Prop where
  meas : ∀ p, Measurable (w p)
  dep : ∀ p x y, (∀ i ∈ s p, x i = y i) → w p x = w p y
  pos : ∀ p, 0 < c p
  lo : ∀ p x, c p ≤ w p x
  hi : ∀ p x, w p x ≤ 1

/-- The part of the weight of two copies above its lower bound. -/
def rest (w : P → (I → G) → ℝ) (c : P → ℝ) (p : P) (x : I → G × G) : ℝ := dw w p x - c p ^ 2

section weights

variable {s : P → Finset I} {w : P → (I → G) → ℝ} {c : P → ℝ}

theorem CellWeight.measurable_dw (h : CellWeight s w c) (p : P) : Measurable (dw w p) :=
  ((h.meas p).comp (measurable_pi_lambda _ fun i => measurable_fst.comp (measurable_pi_apply i))).mul
    ((h.meas p).comp (measurable_pi_lambda _ fun i => measurable_snd.comp (measurable_pi_apply i)))

theorem CellWeight.dw_pos (h : CellWeight s w c) (p : P) (x : I → G × G) : 0 < dw w p x :=
  mul_pos ((h.pos p).trans_le (h.lo p _)) ((h.pos p).trans_le (h.lo p _))

theorem CellWeight.dw_le_one (h : CellWeight s w c) (p : P) (x : I → G × G) : dw w p x ≤ 1 :=
  mul_le_one₀ (h.hi p _) ((h.pos p).le.trans (h.lo p _)) (h.hi p _)

theorem CellWeight.rest_nonneg (h : CellWeight s w c) (p : P) (x : I → G × G) : 0 ≤ rest w c p x := by
  have := mul_le_mul (h.lo p fun i => (x i).1) (h.lo p fun i => (x i).2) (h.pos p).le ((h.pos p).le.trans (h.lo p _))
  unfold rest dw
  nlinarith

theorem CellWeight.rest_le (h : CellWeight s w c) (p : P) (x : I → G × G) :
    rest w c p x ≤ (1 - c p ^ 2) * dw w p x := by
  have h1 := h.dw_le_one p x
  unfold rest
  nlinarith [sq_nonneg (c p)]

theorem CellWeight.dw_swap (h : CellWeight s w c) {C : Finset I} {p : P} (hp : s p ⊆ C ∨ Disjoint (s p) C)
    (x : I → G × G) : dw w p (swapOn C x) = dw w p x := by
  unfold dw
  rcases hp with hp | hp
  · rw [h.dep p (fun i => (swapOn C x i).1) (fun i => (x i).2) fun i hi => by simp [swapOn, hp hi],
      h.dep p (fun i => (swapOn C x i).2) (fun i => (x i).1) fun i hi => by simp [swapOn, hp hi], mul_comm]
  · have hn : ∀ i ∈ s p, i ∉ C := fun i hi => Finset.disjoint_left.1 hp hi
    rw [h.dep p (fun i => (swapOn C x i).1) (fun i => (x i).1) fun i hi => by simp [swapOn, hn i hi],
      h.dep p (fun i => (swapOn C x i).2) (fun i => (x i).2) fun i hi => by simp [swapOn, hn i hi]]

/-- The term of the set `A` of cells in the expansion of `∏_p (rest p + (c p)²)`. -/
def part (w : P → (I → G) → ℝ) (c : P → ℝ) (A : Finset P) (x : I → G × G) : ℝ :=
  (∏ p ∈ A, rest w c p x) * ∏ p ∈ univ \ A, c p ^ 2

theorem sum_part (w : P → (I → G) → ℝ) (c : P → ℝ) (x : I → G × G) :
    ∏ p, dw w p x = ∑ A ∈ (univ : Finset P).powerset, part w c A x := by
  unfold part
  rw [← Finset.prod_add]
  exact Finset.prod_congr rfl fun p _ => by unfold rest; ring

theorem CellWeight.part_nonneg (h : CellWeight s w c) (A : Finset P) (x : I → G × G) : 0 ≤ part w c A x :=
  mul_nonneg (Finset.prod_nonneg fun p _ => h.rest_nonneg p x) (Finset.prod_nonneg fun p _ => sq_nonneg (c p))

theorem CellWeight.part_le (h : CellWeight s w c) (A : Finset P) (x : I → G × G) : part w c A x ≤ 1 := by
  have h1 : part w c A x ≤ ∏ p, dw w p x := by
    rw [sum_part w c]
    exact Finset.single_le_sum (f := fun A => part w c A x) (fun B _ => h.part_nonneg B x)
      (Finset.mem_powerset.2 (Finset.subset_univ A))
  exact h1.trans (Finset.prod_le_one (fun p _ => (h.dw_pos p x).le) fun p _ => h.dw_le_one p x)

theorem CellWeight.measurable_part (h : CellWeight s w c) (A : Finset P) : Measurable (part w c A) :=
  (Finset.measurable_fun_prod _ fun p _ => (h.measurable_dw p).sub_const _).mul_const _

theorem CellWeight.eps_nonneg (h : CellWeight s w c) (x : I → G) (p : P) : 0 ≤ 1 - c p ^ 2 := by
  have h1 := (h.lo p x).trans (h.hi p x)
  nlinarith [h.pos p]

/-- The terms that contain the cells of `l` add up to at most `∏_{p ∈ l} (1 - (c p)²)` of the whole weight. -/
theorem CellWeight.sum_part_le (h : CellWeight s w c) (l : Finset P) (x : I → G × G) :
    ∑ A ∈ (univ : Finset P).powerset, (if l ⊆ A then part w c A x else 0) ≤
      (∏ p ∈ l, (1 - c p ^ 2)) * ∏ p, dw w p x := by
  have h1 : ∑ A ∈ (univ : Finset P).powerset, (if l ⊆ A then part w c A x else 0) =
      ∏ p, (rest w c p x + if p ∈ l then 0 else c p ^ 2) := by
    rw [Finset.prod_add]
    refine Finset.sum_congr rfl fun A _ => ?_
    by_cases hA : l ⊆ A
    · rw [if_pos hA]
      unfold part
      congr 1
      refine Finset.prod_congr rfl fun p hp => ?_
      rw [if_neg fun hl => (Finset.mem_sdiff.1 hp).2 (hA hl)]
    · rw [if_neg hA]
      obtain ⟨p, hpl, hpA⟩ := Finset.not_subset.1 hA
      have h0 : ∏ p ∈ univ \ A, (if p ∈ l then 0 else c p ^ 2) = 0 :=
        Finset.prod_eq_zero (i := p) (Finset.mem_sdiff.2 ⟨Finset.mem_univ p, hpA⟩) (if_pos hpl)
      rw [h0, mul_zero]
  have h2 : (∏ p ∈ l, (1 - c p ^ 2)) * ∏ p, dw w p x = ∏ p, ((if p ∈ l then 1 - c p ^ 2 else 1) * dw w p x) := by
    rw [Finset.prod_mul_distrib, Finset.prod_ite_mem, Finset.univ_inter]
  rw [h1, h2]
  refine Finset.prod_le_prod (fun p _ => ?_) fun p _ => ?_
  · split_ifs
    · simpa using h.rest_nonneg p x
    · exact add_nonneg (h.rest_nonneg p x) (sq_nonneg _)
  · split_ifs
    · simpa using h.rest_le p x
    · unfold rest; linarith

end weights

/-! ## Chains that do not turn back -/

/-- Two cells share a site. -/
def Meet (s : P → Finset I) (p q : P) : Prop := (s p ∩ s q).Nonempty

instance (s : P → Finset I) (p q : P) : Decidable (Meet s p q) := inferInstanceAs (Decidable (s p ∩ s q).Nonempty)

/-- `p` may be put on the chain `l`: it meets the last cell and misses the one before. -/
def Next (s : P → Finset I) (l : List P) (p : P) : Prop :=
  (∃ q ∈ l.head?, Meet s p q) ∧ ∀ q ∈ l.tail.head?, ¬ Meet s p q

instance (s : P → Finset I) (l : List P) (p : P) : Decidable (Next s l p) := by
  unfold Next; infer_instance

/-- The chains of `k + 1` cells, last cell first, each meeting the one before and missing the one before that. -/
def straight (s : P → Finset I) : ℕ → Finset (List P)
  | 0 => univ.image fun p => [p]
  | k + 1 => (straight s k).biUnion fun l => (univ.filter fun p => Next s l p).image fun p => p :: l

theorem straight_succ_form (s : P → Finset I) (k : ℕ) {l : List P} (hl : l ∈ straight s (k + 1)) :
    ∃ p q t, l = p :: q :: t ∧ Meet s p q := by
  rw [straight, Finset.mem_biUnion] at hl
  obtain ⟨m, -, hm⟩ := hl
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hm
  obtain ⟨q, hq, hpq⟩ := (Finset.mem_filter.1 hp).2.1
  cases m with
  | nil => simp at hq
  | cons a t => simp at hq; subst hq; exact ⟨p, _, t, rfl, hpq⟩

/-- The weight of a chain, with a factor for its last cell. -/
def chainWt (ε φ : P → ℝ) (l : List P) : ℝ := (l.map ε).prod * (l.head?.elim 0 φ)

theorem sum_straight_succ (s : P → Finset I) (ε φ : P → ℝ) (k : ℕ) :
    ∑ l ∈ straight s (k + 1), chainWt ε φ l =
      ∑ l ∈ straight s k, (l.map ε).prod * ∑ p ∈ univ.filter fun p => Next s l p, ε p * φ p := by
  rw [straight, Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.sum_image fun p _ q _ h => (List.cons.inj h).1, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [chainWt, List.map_cons, List.prod_cons, List.head?_cons, Option.elim_some]
    ring
  · intro l _ l' _ hne
    refine Finset.disjoint_left.2 fun x hx hx' => hne ?_
    obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨p', -, h⟩ := Finset.mem_image.1 hx'
    exact (List.cons.inj h).2.symm

/-- **The chains that do not turn back add up geometrically.** If one step from a cell `q` met by `q'` that misses `q'` has weight at
most `α φ(q)`, and any step from `q` at most `B φ(q)`, the chains of `k + 2` cells weigh at most `(∑ ε φ) B α^k`. -/
theorem sum_straight_le (s : P → Finset I) {ε φ : P → ℝ} (hε : ∀ p, 0 ≤ ε p) {α B : ℝ} (hα : 0 ≤ α)
    (h0 : ∀ q, ∑ p ∈ univ.filter fun p => Meet s p q, ε p * φ p ≤ B * φ q) (_hφ : ∀ p, 0 ≤ φ p)
    (h1 : ∀ q q', Meet s q q' → ∑ p ∈ univ.filter fun p => Meet s p q ∧ ¬ Meet s p q', ε p * φ p ≤ α * φ q) (k : ℕ) :
    ∑ l ∈ straight s (k + 1), chainWt ε φ l ≤ (∑ p, ε p * φ p) * B * α ^ k := by
  have hw : ∀ l : List P, 0 ≤ (l.map ε).prod := fun l => List.prod_nonneg fun a ha => by
    obtain ⟨p, -, rfl⟩ := List.mem_map.1 ha; exact hε p
  induction k with
  | zero =>
    rw [sum_straight_succ, straight, Finset.sum_image fun p _ q _ h => (List.cons.inj h).1, pow_zero, mul_one, Finset.sum_mul]
    refine Finset.sum_le_sum fun q _ => ?_
    have e : (univ.filter fun p => Next s [q] p) = univ.filter fun p => Meet s p q := by
      ext p; simp [Next]
    rw [e]
    calc ([q].map ε).prod * ∑ p ∈ univ.filter fun p => Meet s p q, ε p * φ p ≤ ε q * (B * φ q) := by
          simpa using mul_le_mul_of_nonneg_left (h0 q) (hε q)
      _ = _ := by ring
  | succ k ih =>
    rw [sum_straight_succ]
    calc ∑ l ∈ straight s (k + 1), (l.map ε).prod * ∑ p ∈ univ.filter fun p => Next s l p, ε p * φ p
        ≤ ∑ l ∈ straight s (k + 1), α * chainWt ε φ l := by
          refine Finset.sum_le_sum fun l hl => ?_
          obtain ⟨q, q', t, rfl, hqq⟩ := straight_succ_form s k hl
          have e : (univ.filter fun p => Next s (q :: q' :: t) p) = univ.filter fun p => Meet s p q ∧ ¬ Meet s p q' := by
            ext p; simp [Next]
          rw [e]
          calc _ ≤ ((q :: q' :: t).map ε).prod * (α * φ q) := mul_le_mul_of_nonneg_left (h1 q q' hqq) (hw _)
            _ = _ := by simp only [chainWt, List.head?_cons, Option.elim_some]; ring
      _ = α * ∑ l ∈ straight s (k + 1), chainWt ε φ l := by rw [Finset.mul_sum]
      _ ≤ α * ((∑ p, ε p * φ p) * B * α ^ k) := mul_le_mul_of_nonneg_left ih hα
      _ = _ := by ring

/-- A site first reached at step `k + 1` ends a chain of `k + 1` distinct cells of `A` that does not turn back. -/
theorem exists_straight (s : P → Finset I) (A : Finset P) (S : Finset I) (k : ℕ) {i : I} (hi : i ∈ reach s A S (k + 1))
    (hi' : i ∉ reach s A S k) :
    ∃ l ∈ straight s k, l.Nodup ∧ l.length = k + 1 ∧ (∀ p ∈ l, p ∈ A ∧ (s p ∩ reach s A S k).Nonempty) ∧
      (∀ p ∈ l.tail, s p ⊆ reach s A S k) ∧ ∃ q ∈ l.head?, i ∈ s q := by
  induction k generalizing i with
  | zero =>
    rcases Finset.mem_union.1 hi with h | h
    · exact absurd h hi'
    · obtain ⟨p, hp, hip⟩ := Finset.mem_biUnion.1 h
      rw [Finset.mem_filter] at hp
      exact ⟨[p], by simp [straight], by simp, rfl, by simpa using hp, by simp, p, by simp, hip⟩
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
      obtain ⟨l, hl, hnd, hlen, hall, htl, q, hq, hjq⟩ := ih hj.2 hj'
      refine ⟨p :: l, ?_, ?_, by simp [hlen], ?_, ?_, p, by simp, hip⟩
      · rw [straight, Finset.mem_biUnion]
        refine ⟨l, hl, Finset.mem_image.2 ⟨p, ?_, rfl⟩⟩
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ p, ⟨q, hq, j, Finset.mem_inter.2 ⟨hj.1, hjq⟩⟩, fun q' hq' hm => ?_⟩
        exact hno (hm.mono (Finset.inter_subset_inter_left (htl q' (List.mem_of_mem_head? hq'))))
      · exact List.nodup_cons.2 ⟨fun hpl => hno (hall p hpl).2, hnd⟩
      · intro p' hp'
        rcases List.mem_cons.1 hp' with rfl | hp'
        · exact hp
        · obtain ⟨h1, h2⟩ := hall p' hp'
          exact ⟨h1, h2.mono (Finset.inter_subset_inter_left (reach_mono s A S k))⟩
      · intro p' hp' i' hi'
        obtain ⟨h1, h2⟩ := hall p' hp'
        exact Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨p', Finset.mem_filter.2 ⟨h1, h2⟩, hi'⟩)

/-! ## The bound -/

/-- **The swap bound with a floor for each cell.** As `RH.TransferOperator.swap_bound`, for weights whose floors differ from cell to
cell: the chains are weighed by `ε p = 1 - (c p)²` and may not turn back, so a cell with a small floor costs nothing as long as it only
leads one way. -/
theorem weighted_swap_bound (ν : Measure G) [IsProbabilityMeasure ν] {s : P → Finset I} {w : P → (I → G) → ℝ} {c : P → ℝ}
    (hw : CellWeight s w c) {S₀ S₁ : Finset I} (h : I → ℕ) (h0 : ∀ i ∈ S₀, h i = 0) {k : ℕ}
    (h1 : ∀ i ∈ S₁, k + 2 ≤ h i) (hs : ∀ p, ∀ i ∈ s p, ∀ j ∈ s p, h j ≤ h i + 1) {φ : P → ℝ} (hφ : ∀ p, 1 ≤ φ p) {α B : ℝ}
    (hα : 0 ≤ α) (hB : ∀ q, ∑ p ∈ univ.filter fun p => Meet s p q, (1 - c p ^ 2) * φ p ≤ B * φ q)
    (hstep : ∀ q q', Meet s q q' →
      ∑ p ∈ univ.filter fun p => Meet s p q ∧ ¬ Meet s p q', (1 - c p ^ 2) * φ p ≤ α * φ q)
    {F : (I → G × G) → ℝ} (hFm : Measurable F) {M : ℝ} (hFb : ∀ x, |F x| ≤ M)
    (hF : ∀ C, S₀ ⊆ C → Disjoint C S₁ → ∀ x, F (swapOn C x) = -F x) :
    |∫ x, F x * ∏ p, dw w p x ∂(Measure.pi fun _ : I => ν.prod ν)| ≤
      M * ((∑ p, (1 - c p ^ 2) * φ p) * B * α ^ k) * ∫ x, ∏ p, dw w p x ∂(Measure.pi fun _ : I => ν.prod ν) := by
  set m := Measure.pi fun _ : I => ν.prod ν with hm
  obtain ⟨x₀⟩ : Nonempty (I → G × G) := by
    have : Nonempty G := ν.nonempty_of_neZero
    infer_instance
  have hM : 0 ≤ M := (abs_nonneg _).trans (hFb x₀)
  have hε : ∀ p, 0 ≤ 1 - c p ^ 2 := hw.eps_nonneg fun i => (x₀ i).1
  have hti : ∀ A, Integrable (part w c A) m := fun A =>
    Integrable.of_bound (hw.measurable_part A).aestronglyMeasurable 1 (Filter.Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hw.part_nonneg A x)]; exact hw.part_le A x)
  have hFti : ∀ A, Integrable (fun x => F x * part w c A x) m := fun A =>
    (hti A).bdd_mul (c := M) hFm.aestronglyMeasurable (Filter.Eventually.of_forall fun x => hFb x)
  have hWi : Integrable (fun x => ∏ p, dw w p x) m := by
    simp only [sum_part w c]
    exact integrable_finsetSum _ fun A _ => hti A
  have hA : ∀ A : Finset P, |∫ x, F x * part w c A x ∂m| ≤
      M * ∑ l ∈ (straight s (k + 1)).filter (fun l => l.Nodup),
        (if l.toFinset ⊆ A then ∫ x, part w c A x ∂m else 0) := fun A => by
    have hnn : 0 ≤ ∫ x, part w c A x ∂m := integral_nonneg fun x => hw.part_nonneg A x
    have hsn : ∀ l ∈ (straight s (k + 1)).filter (fun l => l.Nodup),
        0 ≤ (if l.toFinset ⊆ A then ∫ x, part w c A x ∂m else 0) := fun l _ => by split_ifs; exacts [hnn, le_rfl]
    by_cases hr : reach s A S₀ (k + 2) ⊆ reach s A S₀ (k + 1)
    · set C := reach s A S₀ (k + 1) with hC
      have hcl : ∀ p ∈ A, s p ⊆ C ∨ Disjoint (s p) C := fun p hp => by
        by_cases hne : (s p ∩ C).Nonempty
        · exact Or.inl fun i hi => hr (Finset.mem_union_right _
            (Finset.mem_biUnion.2 ⟨p, Finset.mem_filter.2 ⟨hp, hne⟩, hi⟩))
        · exact Or.inr (Finset.disjoint_iff_inter_eq_empty.2 (Finset.not_nonempty_iff_eq_empty.1 hne))
      have hdis : Disjoint C S₁ := Finset.disjoint_left.2 fun i hi hi1 => by
        have h2 := level_reach s A h h0 hs (k + 1) i hi
        have h3 := h1 i hi1
        omega
      have hsw : ∀ x, F (swapOn C x) * part w c A (swapOn C x) = -(F x * part w c A x) := fun x => by
        have ht : part w c A (swapOn C x) = part w c A x := by
          unfold part
          congr 1
          refine Finset.prod_congr rfl fun p hp => ?_
          unfold rest
          rw [hw.dw_swap (hcl p hp)]
        rw [hF C (subset_reach s A S₀ (k + 1)) hdis, ht, neg_mul]
      have h4 : ∫ x, F (swapOn C x) * part w c A (swapOn C x) ∂m = ∫ x, F x * part w c A x ∂m :=
        (measurePreserving_swapOn ν C).integral_comp' (f := swapEquiv C) fun x => F x * part w c A x
      simp only [hsw, integral_neg] at h4
      have h5 : ∫ x, F x * part w c A x ∂m = 0 := by linarith
      rw [h5, abs_zero]
      exact mul_nonneg hM (Finset.sum_nonneg hsn)
    · obtain ⟨i, hi, hi'⟩ := Finset.not_subset.1 hr
      obtain ⟨l, hl, hnd, -, hall, -, -⟩ := exists_straight s A S₀ (k + 1) hi hi'
      have hlA : l.toFinset ⊆ A := fun p hp => (hall p (List.mem_toFinset.1 hp)).1
      have h6 : |∫ x, F x * part w c A x ∂m| ≤ M * ∫ x, part w c A x ∂m := by
        rw [← integral_const_mul]
        refine (abs_integral_le_integral_abs).trans (integral_mono (hFti A).abs ((hti A).const_mul M) fun x => ?_)
        simp only
        rw [abs_mul, abs_of_nonneg (hw.part_nonneg A x)]
        exact mul_le_mul_of_nonneg_right (hFb x) (hw.part_nonneg A x)
      refine h6.trans (mul_le_mul_of_nonneg_left ?_ hM)
      have h7 := Finset.single_le_sum hsn (Finset.mem_filter.2 ⟨hl, hnd⟩)
      simpa only [hlA, if_true] using h7
  have hWn : 0 ≤ ∫ x, ∏ p, dw w p x ∂m := integral_nonneg fun x => Finset.prod_nonneg fun p _ => (hw.dw_pos p x).le
  have hl : ∀ l ∈ (straight s (k + 1)).filter (fun l => l.Nodup),
      ∑ A ∈ (univ : Finset P).powerset, (if l.toFinset ⊆ A then ∫ x, part w c A x ∂m else 0) ≤
        chainWt (fun p => 1 - c p ^ 2) φ l * ∫ x, ∏ p, dw w p x ∂m := fun l hl => by
    obtain ⟨hl1, hnd⟩ := Finset.mem_filter.1 hl
    have h8 : ∑ A ∈ (univ : Finset P).powerset, (if l.toFinset ⊆ A then ∫ x, part w c A x ∂m else 0) =
        ∫ x, ∑ A ∈ (univ : Finset P).powerset, (if l.toFinset ⊆ A then part w c A x else 0) ∂m := by
      rw [integral_finsetSum _ fun A _ => by split_ifs; exacts [hti A, integrable_zero _ _ _]]
      exact Finset.sum_congr rfl fun A _ => by split_ifs <;> simp
    have h9 : ∑ A ∈ (univ : Finset P).powerset, (if l.toFinset ⊆ A then ∫ x, part w c A x ∂m else 0) ≤
        (∏ p ∈ l.toFinset, (1 - c p ^ 2)) * ∫ x, ∏ p, dw w p x ∂m := by
      rw [h8, ← integral_const_mul]
      exact integral_mono (integrable_finsetSum _ fun A _ => by split_ifs; exacts [hti A, integrable_zero _ _ _])
        (hWi.const_mul _) fun x => hw.sum_part_le l.toFinset x
    refine h9.trans (mul_le_mul_of_nonneg_right ?_ hWn)
    obtain ⟨p, q, t, rfl, -⟩ := straight_succ_form s k hl1
    rw [List.prod_toFinset _ hnd]
    simp only [chainWt, List.head?_cons, Option.elim_some]
    refine le_mul_of_one_le_right (List.prod_nonneg fun a ha => ?_) (hφ p)
    obtain ⟨p', -, rfl⟩ := List.mem_map.1 ha; exact hε p'
  have hsplit : ∫ x, F x * ∏ p, dw w p x ∂m = ∑ A ∈ (univ : Finset P).powerset, ∫ x, F x * part w c A x ∂m := by
    rw [← integral_finsetSum _ fun A _ => hFti A]
    simp only [sum_part w c, Finset.mul_sum]
  have hcw : ∀ l ∈ straight s (k + 1), 0 ≤ chainWt (fun p => 1 - c p ^ 2) φ l := fun l hl => by
    obtain ⟨p, q, t, rfl, -⟩ := straight_succ_form s k hl
    simp only [chainWt, List.head?_cons, Option.elim_some]
    refine mul_nonneg (List.prod_nonneg fun a ha => ?_) (zero_le_one.trans (hφ p))
    obtain ⟨p', -, rfl⟩ := List.mem_map.1 ha; exact hε p'
  rw [hsplit]
  calc |∑ A ∈ (univ : Finset P).powerset, ∫ x, F x * part w c A x ∂m|
      ≤ ∑ A ∈ (univ : Finset P).powerset, |∫ x, F x * part w c A x ∂m| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ A ∈ (univ : Finset P).powerset, M * ∑ l ∈ (straight s (k + 1)).filter (fun l => l.Nodup),
        (if l.toFinset ⊆ A then ∫ x, part w c A x ∂m else 0) := Finset.sum_le_sum fun A _ => hA A
    _ = M * ∑ l ∈ (straight s (k + 1)).filter (fun l => l.Nodup),
        ∑ A ∈ (univ : Finset P).powerset, (if l.toFinset ⊆ A then ∫ x, part w c A x ∂m else 0) := by
        rw [← Finset.mul_sum, Finset.sum_comm]
    _ ≤ M * ∑ l ∈ (straight s (k + 1)).filter (fun l => l.Nodup),
        chainWt (fun p => 1 - c p ^ 2) φ l * ∫ x, ∏ p, dw w p x ∂m :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hl) hM
    _ ≤ M * ((∑ l ∈ straight s (k + 1), chainWt (fun p => 1 - c p ^ 2) φ l) * ∫ x, ∏ p, dw w p x ∂m) := by
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun l hl _ => hcw l hl) hWn) hM
    _ ≤ M * (((∑ p, (1 - c p ^ 2) * φ p) * B * α ^ k) * ∫ x, ∏ p, dw w p x ∂m) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (sum_straight_le s hε hα hB (fun p => zero_le_one.trans (hφ p)) hstep k) hWn) hM
    _ = _ := by ring

end RH.MagneticPath

#print axioms RH.MagneticPath.weighted_swap_bound
