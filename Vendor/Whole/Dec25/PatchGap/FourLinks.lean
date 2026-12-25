import Vendor.Whole.Dec25.PatchGap.PatchCriterion

/-!
# The loss of four links from the correlations of two

`V A`, for `A` a set of the four links, is the closed subspace of the functions that read, of these four, only the links of `A`; `Q A` is the
projection on it (the conditional mean given `A` and everything outside the four).

`PairCor V c ε c₂`: a function of the links `A ∪ {i}` whose mean given `A` is zero and a function of `A ∪ {j}` have correlation at most `c`,
`ε`, `c₂` when `A` has two, one, no elements: the other links are held, or averaged over.

* `chain_step`, `chain_three`: adding links one at a time bounds the correlation of one link with several.
* `two_angles`: `(1 - c) ‖x - Q_W x‖² ≤ ‖x - Q_U x‖² + ‖x - Q_{U'} x‖²` for two subspaces at correlation `c` over `W`.
* `pair_sum`: a function `h` orthogonal to the functions of one link has `∑ ‖D_i h‖² ≥ (1 - c)(2 - (1 + 4ε + c₁)/3) ‖h‖²`.
* **`four_links`**: with `c = 0.1395`, `ε = 0.0555`, `c₂ = 0.026`: `0.82 ‖x - Q_∅ x‖² ≤ ∑ ‖x - Q_{i^c} x‖²`.

A sum of functions of single links loses only through `c₂` and the square of `c`; the rest `h` has at least `1.33` in place of `1`; and the two parts
are joined only through the conditional means of the first, which are of size `c`. So `c` enters by its square, where charging pair by
pair it enters as `3 c`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.PatchGap

open Finset
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- A closed subspace for each set of links. -/
structure Reads (ι E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] where
  V : Finset ι → Submodule ℝ E
  closed : ∀ A, IsClosed (V A : Set E)
  mono : ∀ {A B}, A ⊆ B → V A ≤ V B

namespace Reads

section general

variable {ι : Type*} [DecidableEq ι] (R : Reads ι E)

instance (A : Finset ι) : CompleteSpace (R.V A) := (R.closed A).completeSpace_coe

/-- The projection on the functions that read only `A`. -/
def Q (A : Finset ι) : E →L[ℝ] E := (R.V A).starProjection

theorem Q_mem (A : Finset ι) (x : E) : R.Q A x ∈ R.V A := (R.V A).starProjection_apply_mem x

theorem Q_of_mem {A : Finset ι} {x : E} (h : x ∈ R.V A) : R.Q A x = x := (R.V A).starProjection_eq_self_iff.2 h

theorem Q_symm (A : Finset ι) (x y : E) : ⟪R.Q A x, y⟫_ℝ = ⟪x, R.Q A y⟫_ℝ := (R.V A).starProjection_isSymmetric x y

theorem Q_Q {A B : Finset ι} (h : A ⊆ B) (x : E) : R.Q A (R.Q B x) = R.Q A x := by
  refine ext_inner_right ℝ fun y => ?_
  rw [R.Q_symm, R.Q_symm, R.Q_symm, R.Q_of_mem (R.mono h (R.Q_mem A y))]

theorem inner_Q (A : Finset ι) (x : E) : ⟪R.Q A x, x⟫_ℝ = ‖R.Q A x‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, R.Q_symm A x (R.Q A x), R.Q_of_mem (R.Q_mem A x), real_inner_comm]

theorem inner_Q_mem {A : Finset ι} (x : E) {y : E} (hy : y ∈ R.V A) : ⟪R.Q A x, y⟫_ℝ = ⟪x, y⟫_ℝ := by
  rw [R.Q_symm, R.Q_of_mem hy]

theorem norm_sub_Q (A : Finset ι) (x : E) : ‖x - R.Q A x‖ ^ 2 = ‖x‖ ^ 2 - ‖R.Q A x‖ ^ 2 := by
  rw [norm_sub_sq_real, real_inner_comm, inner_Q]; ring

theorem norm_Q_le (A : Finset ι) (x : E) : ‖R.Q A x‖ ≤ ‖x‖ := (R.V A).norm_starProjection_apply_le x

theorem norm_sub_Q_le (A : Finset ι) (x : E) : ‖x - R.Q A x‖ ≤ ‖x‖ :=
  le_of_sq_le_sq (by rw [R.norm_sub_Q]; linarith [sq_nonneg ‖R.Q A x‖]) (norm_nonneg _)

/-- The correlation constant when `n` links are held. -/
def kap (c ε c₂ : ℝ) (n : ℕ) : ℝ := if n = 0 then c₂ else if n = 1 then ε else c

/-- **The correlations of two links**, the others held or averaged over. -/
def PairCor (c ε c₂ : ℝ) : Prop :=
  ∀ (A : Finset ι) (i j : ι), i ≠ j → i ∉ A → j ∉ A → ∀ u ∈ R.V (insert i A), ∀ v ∈ R.V (insert j A), R.Q A u = 0 →
    |⟪u, v⟫_ℝ| ≤ kap c ε c₂ A.card * (‖u‖ * ‖v‖)

variable {R} {c ε c₂ : ℝ}

/-- One more link in the conditional mean. -/
theorem chain_step (H : R.PairCor c ε c₂) {A : Finset ι} {i j : ι} (hij : i ≠ j) (hi : i ∉ A) (hj : j ∉ A)
    (hk : 0 ≤ kap c ε c₂ A.card) {u : E} (hu : u ∈ R.V (insert i A)) :
    ‖R.Q (insert j A) u‖ ^ 2 ≤ ‖R.Q A u‖ ^ 2 + kap c ε c₂ A.card ^ 2 * ‖u‖ ^ 2 := by
  set u' := u - R.Q A u with hu'
  have h0 : R.Q A u' = 0 := by rw [hu', map_sub, R.Q_of_mem (R.Q_mem A u), sub_self]
  have hm : u' ∈ R.V (insert i A) := sub_mem hu (R.mono (subset_insert i A) (R.Q_mem A u))
  set w := R.Q (insert j A) u' with hw
  have hwm : w ∈ R.V (insert j A) := R.Q_mem _ _
  have h1 : ‖w‖ ^ 2 ≤ kap c ε c₂ A.card * (‖u'‖ * ‖w‖) := by
    rw [← R.inner_Q, real_inner_comm]; exact (le_abs_self _).trans (H A i j hij hi hj u' hm w hwm h0)
  have h2 : ‖w‖ ≤ kap c ε c₂ A.card * ‖u'‖ := by
    rcases (norm_nonneg w).eq_or_lt with h | h
    · rw [← h]; positivity
    · exact le_of_mul_le_mul_right (by nlinarith) h
  have h3 : ‖u'‖ ≤ ‖u‖ := R.norm_sub_Q_le A u
  have e : R.Q (insert j A) u = R.Q A u + w := by
    rw [hw, hu', map_sub, R.Q_of_mem (R.mono (subset_insert j A) (R.Q_mem A u))]; abel
  have hort : ⟪R.Q A u, w⟫_ℝ = 0 := by
    rw [R.Q_symm, hw, R.Q_Q (subset_insert j A), h0, inner_zero_right]
  rw [e, norm_add_sq_real, hort]
  have h4 : ‖w‖ ^ 2 ≤ (kap c ε c₂ A.card * ‖u‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (h2.trans (mul_le_mul_of_nonneg_left h3 hk)) 2
  rw [mul_pow] at h4
  linarith

/-- **Two subspaces at a correlation `c`** over a common one. -/
theorem two_angles {A B C : Finset ι} (hB : A ⊆ B) (hC : A ⊆ C) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ u ∈ R.V B, ∀ v ∈ R.V C, R.Q A u = 0 → |⟪u, v⟫_ℝ| ≤ c * (‖u‖ * ‖v‖)) (x : E) :
    (1 - c) * ‖x - R.Q A x‖ ^ 2 ≤ ‖x - R.Q B x‖ ^ 2 + ‖x - R.Q C x‖ ^ 2 := by
  set y := x - R.Q A x with hy
  have hy0 : R.Q A y = 0 := by rw [hy, map_sub, R.Q_of_mem (R.Q_mem A x), sub_self]
  have eB : x - R.Q B x = y - R.Q B y := by
    rw [hy, map_sub, R.Q_of_mem (R.mono hB (R.Q_mem A x))]; abel
  have eC : x - R.Q C x = y - R.Q C y := by
    rw [hy, map_sub, R.Q_of_mem (R.mono hC (R.Q_mem A x))]; abel
  rw [eB, eC, R.norm_sub_Q B y, R.norm_sub_Q C y]
  set u := R.Q B y with hu
  set v := R.Q C y with hv
  have h1 := h u (R.Q_mem B y) v (R.Q_mem C y) (by rw [hu, R.Q_Q hB, hy0])
  have h2 : ‖u‖ ^ 2 + ‖v‖ ^ 2 = ⟪u + v, y⟫_ℝ := by rw [inner_add_left, hu, hv, R.inner_Q, R.inner_Q]
  have h3 : ‖u + v‖ ^ 2 ≤ (1 + c) * (‖u‖ ^ 2 + ‖v‖ ^ 2) := by
    rw [norm_add_sq_real]
    have := le_abs_self ⟪u, v⟫_ℝ
    nlinarith [mul_nonneg hc (sq_nonneg (‖u‖ - ‖v‖))]
  have h4 : (‖u‖ ^ 2 + ‖v‖ ^ 2) ^ 2 ≤ (1 + c) * (‖u‖ ^ 2 + ‖v‖ ^ 2) * ‖y‖ ^ 2 := by
    calc _ ≤ (‖u + v‖ * ‖y‖) ^ 2 := by
          rw [h2, ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) 2
      _ = ‖u + v‖ ^ 2 * ‖y‖ ^ 2 := mul_pow _ _ _
      _ ≤ _ := mul_le_mul_of_nonneg_right h3 (sq_nonneg _)
  have h5 : ‖u‖ ^ 2 + ‖v‖ ^ 2 ≤ (1 + c) * ‖y‖ ^ 2 := by
    rcases (by positivity : 0 ≤ ‖u‖ ^ 2 + ‖v‖ ^ 2).eq_or_lt with h | h
    · rw [← h]; positivity
    · exact le_of_mul_le_mul_left (by linarith) h
  linarith

end general

variable {R : Reads (Fin 4) E} {c ε c₂ : ℝ}

/-! ## Six functions of two links -/

theorem six_sum (a : Fin 6 → E) (h : E) {m : ℝ} (hm : 0 ≤ m) (hin : ∀ e, ⟪a e, h⟫_ℝ = ‖a e‖ ^ 2) {s : Fin 6 → Fin 6 → ℝ}
    (hs0 : ∀ e f, 0 ≤ s e f) (hsym : ∀ e f, s e f = s f e) (hs : ∀ e f, ⟪a e, a f⟫_ℝ ≤ s e f * (‖a e‖ * ‖a f‖)) (hrow : ∀ e, ∑ f, s e f ≤ m) :
    ∑ e, ‖a e‖ ^ 2 ≤ m * ‖h‖ ^ 2 := by
  set T := ∑ e, ‖a e‖ ^ 2 with hT
  have hT0 : 0 ≤ T := sum_nonneg fun _ _ => sq_nonneg _
  have h1 : T = ⟪∑ e, a e, h⟫_ℝ := by rw [sum_inner]; exact sum_congr rfl fun e _ => (hin e).symm
  have h2 : ‖∑ e, a e‖ ^ 2 ≤ m * T := by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    simp only [inner_sum]
    calc _ ≤ ∑ e, ∑ f, s e f * ((‖a e‖ ^ 2 + ‖a f‖ ^ 2) / 2) := sum_le_sum fun e _ => sum_le_sum fun f _ =>
          (hs e f).trans (mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (‖a e‖ - ‖a f‖)]) (hs0 e f))
      _ = (∑ e, ∑ f, s e f * ‖a e‖ ^ 2) / 2 + (∑ e, ∑ f, s e f * ‖a f‖ ^ 2) / 2 := by
          rw [← add_div, ← sum_add_distrib, sum_div]
          refine sum_congr rfl fun e _ => ?_
          rw [← sum_add_distrib, sum_div]
          exact sum_congr rfl fun f _ => by ring
      _ = ∑ e, ∑ f, s e f * ‖a e‖ ^ 2 := by
          have : ∑ e, ∑ f, s e f * ‖a f‖ ^ 2 = ∑ e, ∑ f, s e f * ‖a e‖ ^ 2 := by
            rw [sum_comm]; exact sum_congr rfl fun e _ => sum_congr rfl fun f _ => by rw [hsym]
          rw [this]; ring
      _ ≤ ∑ e, m * ‖a e‖ ^ 2 := sum_le_sum fun e _ => by
          rw [← sum_mul]; exact mul_le_mul_of_nonneg_right (hrow e) (sq_nonneg _)
      _ = _ := by rw [← mul_sum]
  have h3 : T ^ 2 ≤ m * T * ‖h‖ ^ 2 := by
    calc T ^ 2 ≤ (‖∑ e, a e‖ * ‖h‖) ^ 2 := by
          conv_lhs => rw [h1]
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) 2
      _ = ‖∑ e, a e‖ ^ 2 * ‖h‖ ^ 2 := mul_pow _ _ _
      _ ≤ _ := mul_le_mul_of_nonneg_right h2 (sq_nonneg _)
  rcases hT0.eq_or_lt with h | h
  · rw [← h]; positivity
  · exact le_of_mul_le_mul_left (by linarith) h

/-- The six pairs of links. -/
def prs : Fin 6 → Finset (Fin 4) := ![{0, 1}, {2, 3}, {0, 2}, {1, 3}, {0, 3}, {1, 2}]

/-- The bound of the correlation of two functions of two links. -/
def gram (ε c₁ : ℝ) (e f : Fin 6) : ℝ := if e = f then 1 else if Disjoint (prs e) (prs f) then c₁ else ε

theorem gram_row {ε c₁ : ℝ} (e : Fin 6) : ∑ f, gram ε c₁ e f = 1 + 4 * ε + c₁ := by
  have h : ∀ e f : Fin 6, Disjoint (prs e) (prs f) ↔ (e, f) ∈ ({(0, 1), (1, 0), (2, 3), (3, 2), (4, 5), (5, 4)} : Finset (Fin 6 × Fin 6)) := by
    decide +kernel
  unfold gram
  simp only [h, Fin.sum_univ_six]
  fin_cases e <;> simp <;> ring

theorem share : ∀ e f : Fin 6, e ≠ f → ¬ Disjoint (prs e) (prs f) → ∃ k i j : Fin 4, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
    prs e = insert i {k} ∧ prs f = insert j {k} := by decide +kernel

theorem apart : ∀ e f : Fin 6, e ≠ f → Disjoint (prs e) (prs f) → ∃ k l i j : Fin 4, l ≠ k ∧ i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l ∧ i ≠ j ∧
    prs e = insert l {k} ∧ prs f = {i, j} := by decide +kernel

/-- **A function orthogonal to the functions of one link.** -/
theorem pair_sum (H : R.PairCor c ε c₂) (hc : 0 ≤ c) (hc1 : c ≤ 1) (hε : 0 ≤ ε) {c₁ : ℝ} (hc₁ : 0 ≤ c₁) (hc₁' : ε ^ 2 + c ^ 2 ≤ c₁ ^ 2) {h : E}
    (hh : ∀ i, R.Q {i} h = 0) :
    (1 - c) * (6 - (1 + 4 * ε + c₁)) * ‖h‖ ^ 2 ≤ 3 * ∑ i, ‖h - R.Q (univ.erase i) h‖ ^ 2 := by
  -- the two-link means of `h`
  have hg : ∑ e, ‖R.Q (prs e) h‖ ^ 2 ≤ (1 + 4 * ε + c₁) * ‖h‖ ^ 2 := by
    refine six_sum (fun e => R.Q (prs e) h) h (by positivity) (fun e => R.inner_Q _ _) (s := gram ε c₁)
      (fun e f => by unfold gram; split_ifs <;> positivity)
      (fun e f => by unfold gram; simp only [eq_comm (a := e), disjoint_comm (a := prs e)]) (fun e f => ?_) fun e => (gram_row e).le
    unfold gram
    split_ifs with h1 h2
    · subst h1; rw [real_inner_self_eq_norm_sq]; linarith [sq (‖R.Q (prs e) h‖)]
    · obtain ⟨k, l, i, j, hlk, hik, hil, hjk, hjl, hij, e1, e2⟩ := apart e f h1 h2
      rw [e1, e2]
      set g := R.Q (insert l {k}) h with hgdef
      have hg0 : R.Q {k} g = 0 := by rw [hgdef, R.Q_Q (subset_insert _ _), hh]
      have s1 := chain_step H (A := {k}) (i := l) (j := i) (Ne.symm hil) (by simpa using hlk) (by simpa using hik)
        (by simpa [kap] using hε) (u := g) (R.Q_mem _ _)
      have s2 := chain_step H (A := insert i {k}) (i := l) (j := j) (Ne.symm hjl) (by simp [hlk, Ne.symm hil])
        (by simp [hjk, Ne.symm hij]) (by rw [card_insert_of_notMem (by simpa using hik)]; simpa [kap] using hc) (u := g)
        (R.mono (by intro a ha; simp only [mem_insert, mem_singleton] at ha ⊢; tauto) (R.Q_mem _ _))
      rw [hg0] at s1
      rw [card_insert_of_notMem (by simpa using hik)] at s2
      simp only [kap, card_singleton, norm_zero] at s1 s2
      norm_num at s1 s2
      have s3 : ‖R.Q (insert j (insert i {k})) g‖ ≤ c₁ * ‖g‖ := by
        refine le_of_sq_le_sq ?_ (by positivity)
        rw [mul_pow]
        nlinarith [mul_le_mul_of_nonneg_right hc₁' (sq_nonneg ‖g‖)]
      have hm : R.Q {i, j} h ∈ R.V (insert j (insert i {k})) :=
        R.mono (by intro a ha; simp only [mem_insert, mem_singleton] at ha ⊢; tauto) (R.Q_mem _ _)
      rw [← R.inner_Q_mem g hm, ← mul_assoc]
      exact (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right s3 (norm_nonneg _))
    · obtain ⟨k, i, j, hij, hik, hjk, e1, e2⟩ := share e f h1 h2
      rw [e1, e2]
      have := H {k} i j hij (by simpa using hik) (by simpa using hjk) _ (R.Q_mem (insert i {k}) h) _ (R.Q_mem (insert j {k}) h)
        (by rw [R.Q_Q (subset_insert _ _), hh])
      simp only [kap, card_singleton] at this
      norm_num at this
      exact (le_abs_self _).trans this
  -- each pair of losses
  have hp : ∀ (i j : Fin 4) (A : Finset (Fin 4)), i ≠ j → i ∉ A → j ∉ A → A.card = 2 → univ.erase i = insert j A → univ.erase j = insert i A →
      (1 - c) * (‖h‖ ^ 2 - ‖R.Q A h‖ ^ 2) ≤ ‖h - R.Q (univ.erase i) h‖ ^ 2 + ‖h - R.Q (univ.erase j) h‖ ^ 2 := by
    intro i j A hij hi hj hA e1 e2
    rw [e1, e2, ← R.norm_sub_Q]
    refine two_angles (subset_insert _ _) (subset_insert _ _) hc (fun u hu v hv h0 => ?_) h
    have := H A j i hij.symm hj hi u hu v hv h0
    rw [hA] at this
    simpa [kap] using this
  have p01 := hp 0 1 {2, 3} (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have p23 := hp 2 3 {0, 1} (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have p02 := hp 0 2 {1, 3} (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have p13 := hp 1 3 {0, 2} (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have p03 := hp 0 3 {1, 2} (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have p12 := hp 1 2 {0, 3} (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  simp only [Fin.sum_univ_six, prs] at hg
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hg
  rw [Fin.sum_univ_four]
  nlinarith [mul_le_mul_of_nonneg_left hg (by linarith : 0 ≤ 1 - c)]

/-! ## The four links -/

/-- The means of a function of one link given one, two, three others. -/
theorem chain_three (H : R.PairCor c ε c₂) (hc : 0 ≤ c) (hε : 0 ≤ ε) (h2 : 0 ≤ c₂) {i j k l : Fin 4} (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l)
    (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l) {g : E} (hg : g ∈ R.V {i}) (h0 : R.Q ∅ g = 0) :
    ‖R.Q {k, j} g‖ ^ 2 ≤ (c₂ ^ 2 + ε ^ 2) * ‖g‖ ^ 2 ∧ ‖R.Q {l, k, j} g‖ ^ 2 ≤ (c₂ ^ 2 + ε ^ 2 + c ^ 2) * ‖g‖ ^ 2 := by
  have m : ∀ A : Finset (Fin 4), g ∈ R.V (insert i A) := fun A =>
    R.mono (by intro a ha; rw [mem_singleton] at ha; rw [ha]; exact mem_insert_self _ _) hg
  have c1 : ({j} : Finset (Fin 4)).card = 1 := card_singleton j
  have c2 : ({k, j} : Finset (Fin 4)).card = 2 := card_pair hjk.symm
  have s1 := chain_step H (A := ∅) hij (notMem_empty i) (notMem_empty j) (by simpa [kap] using h2) (m ∅)
  have s2 := chain_step H (A := {j}) hik (by simpa using hij) (by simpa using hjk.symm) (by rw [c1]; simpa [kap] using hε) (m {j})
  have s3 := chain_step H (A := {k, j}) hil (by simp [hij, hik]) (by simp [hjl.symm, hkl.symm]) (by rw [c2]; simpa [kap] using hc) (m {k, j})
  rw [c1] at s2
  rw [c2] at s3
  rw [h0, card_empty, LawfulSingleton.insert_empty_eq] at s1
  simp only [kap, norm_zero] at s1 s2 s3
  norm_num at s1 s2 s3
  constructor <;> nlinarith

theorem four_sq (a : Fin 4 → E) (r : Fin 4 → ℝ) {p q : ℝ} (hq : 0 ≤ q) (hd : ∀ i, ‖a i‖ ^ 2 ≤ p * r i ^ 2)
    (ho : ∀ i j, i ≠ j → ⟪a i, a j⟫_ℝ ≤ q * (r i * r j)) : ‖∑ i, a i‖ ^ 2 ≤ (p + 3 * q) * ∑ i, r i ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  simp only [Fin.sum_univ_four, inner_add_right, real_inner_self_eq_norm_sq]
  have d0 := hd 0; have d1 := hd 1; have d2 := hd 2; have d3 := hd 3
  have o01 := ho 0 1 (by decide); have o02 := ho 0 2 (by decide); have o03 := ho 0 3 (by decide)
  have o10 := ho 1 0 (by decide); have o12 := ho 1 2 (by decide); have o13 := ho 1 3 (by decide)
  have o20 := ho 2 0 (by decide); have o21 := ho 2 1 (by decide); have o23 := ho 2 3 (by decide)
  have o30 := ho 3 0 (by decide); have o31 := ho 3 1 (by decide); have o32 := ho 3 2 (by decide)
  have t : ∀ x y : ℝ, q * (x * y) ≤ q * ((x ^ 2 + y ^ 2) / 2) := fun x y =>
    mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (x - y)]) hq
  have t01 := t (r 0) (r 1); have t02 := t (r 0) (r 2); have t03 := t (r 0) (r 3)
  have t12 := t (r 1) (r 2); have t13 := t (r 1) (r 3); have t23 := t (r 2) (r 3)
  linarith

theorem others : ∀ i j : Fin 4, i ≠ j → ∃ k l : Fin 4, i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l ∧ k ≠ l ∧
    univ.erase i = {l, k, j} ∧ univ.erase j = {l, k, i} ∧ univ.erase i = insert j {l, k} ∧ univ.erase j = insert i {l, k} := by
  decide +kernel

/-- The inequality for `∑ g_i + h`, `g_i` a centred function of the link `i` and `h` orthogonal to the functions of one link. -/
theorem four_core (H : R.PairCor (1395 / 10000) (555 / 10000) (26 / 1000)) (g : Fin 4 → E) (hg : ∀ i, g i ∈ R.V {i})
    (h0 : ∀ i, R.Q ∅ (g i) = 0) {h : E} (hh : ∀ i, R.Q {i} h = 0) :
    82 / 100 * ‖∑ i, g i + h‖ ^ 2 ≤ ∑ i, ‖(∑ i, g i + h) - R.Q (univ.erase i) (∑ i, g i + h)‖ ^ 2 := by
  set r : Fin 4 → ℝ := fun i => ‖g i‖ with hr
  set w : Fin 4 → E := fun i => R.Q (univ.erase i) (g i) with hw
  have hgh : ∀ i, ⟪g i, h⟫_ℝ = 0 := fun i => by
    rw [← R.Q_of_mem (hg i), R.Q_symm, hh, inner_zero_right]
  have sub : ∀ i j : Fin 4, i ≠ j → ({j} : Finset (Fin 4)) ⊆ univ.erase i := fun i j hij => by
    intro a ha
    rw [mem_singleton] at ha
    rw [ha]; exact mem_erase.2 ⟨hij.symm, mem_univ _⟩
  have hexp : ∀ i, (∑ j, g j + h) - R.Q (univ.erase i) (∑ j, g j + h) = (g i - w i) + (h - R.Q (univ.erase i) h) := fun i => by
    have e1 : ∀ j ∈ univ.erase i, R.Q (univ.erase i) (g j) = g j := fun j hj =>
      R.Q_of_mem (R.mono (sub i j (mem_erase.1 hj).1.symm) (hg j))
    have e2 : ∑ j, g j = g i + ∑ j ∈ univ.erase i, g j := (add_sum_erase _ _ (mem_univ i)).symm
    rw [e2, map_add, map_add, map_sum, sum_congr rfl e1]
    simp only [hw]; abel
  have hterm : ∀ i, ‖(∑ j, g j + h) - R.Q (univ.erase i) (∑ j, g j + h)‖ ^ 2 =
      r i ^ 2 - ‖w i‖ ^ 2 - 2 * ⟪w i, h⟫_ℝ + ‖h - R.Q (univ.erase i) h‖ ^ 2 := fun i => by
    rw [hexp, norm_add_sq_real, R.norm_sub_Q (univ.erase i) (g i)]
    have e3 : ⟪g i - w i, h - R.Q (univ.erase i) h⟫_ℝ = -⟪w i, h⟫_ℝ := by
      have e4 : ⟪g i - w i, R.Q (univ.erase i) h⟫_ℝ = 0 := by
        rw [← R.Q_symm, map_sub, hw]
        simp only
        rw [R.Q_of_mem (R.Q_mem _ (g i)), sub_self, inner_zero_left]
      rw [inner_sub_right, e4, inner_sub_left, hgh]; ring
    rw [e3]; ring
  -- the means
  have hwb : ∀ i, ‖w i‖ ^ 2 ≤ ((26 / 1000) ^ 2 + (555 / 10000) ^ 2 + (1395 / 10000) ^ 2) * r i ^ 2 := fun i => by
    obtain ⟨j, hj⟩ : ∃ j : Fin 4, i ≠ j := ⟨i + 1, by fin_cases i <;> decide⟩
    obtain ⟨k, l, hik, hil, hjk, hjl, hkl, e, -⟩ := others i j hj
    have := (chain_three H (by norm_num) (by norm_num) (by norm_num) hj hik hil hjk hjl hkl (hg i) (h0 i)).2
    rw [← e] at this
    exact this
  have hwo : ∀ i j, i ≠ j → ⟪w i, w j⟫_ℝ ≤ ((26 / 1000) ^ 2 + (555 / 10000) ^ 2 +
      1395 / 10000 * ((26 / 1000) ^ 2 + (555 / 10000) ^ 2 + (1395 / 10000) ^ 2)) * (r i * r j) := fun i j hij => by
    obtain ⟨k, l, hik, hil, hjk, hjl, hkl, -, -, e1, e2⟩ := others i j hij
    set A : Finset (Fin 4) := {l, k} with hA
    have hA' : A = {k, l} := by rw [hA, pair_comm]
    have cA : A.card = 2 := card_pair hkl.symm
    have hiA : i ∉ A := by simp [hA, hik, hil]
    have hjA : j ∉ A := by simp [hA, hjk, hjl]
    have qi : R.Q A (w i) = R.Q A (g i) := by rw [hw]; simp only; rw [e1, R.Q_Q (subset_insert _ _)]
    have qj : R.Q A (w j) = R.Q A (g j) := by rw [hw]; simp only; rw [e2, R.Q_Q (subset_insert _ _)]
    have b1 := (chain_three H (by norm_num) (by norm_num) (by norm_num) hij.symm.symm hik hil hjk hjl hkl (hg i) (h0 i)).1
    have mi : w i ∈ R.V (insert j A) := by rw [← e1]; exact R.Q_mem _ _
    have mj : w j ∈ R.V (insert i A) := by rw [← e2]; exact R.Q_mem _ _
    -- the part read from the two common links
    have ci : ‖R.Q A (g i)‖ ^ 2 ≤ ((26 / 1000) ^ 2 + (555 / 10000) ^ 2) * r i ^ 2 := by
      rw [hA']
      obtain ⟨-, -⟩ := (⟨trivial, trivial⟩ : True ∧ True)
      exact (chain_three H (by norm_num) (by norm_num) (by norm_num) hil hik hij hkl.symm hjl.symm hjk.symm (hg i) (h0 i)).1
    have cj : ‖R.Q A (g j)‖ ^ 2 ≤ ((26 / 1000) ^ 2 + (555 / 10000) ^ 2) * r j ^ 2 := by
      rw [hA']
      exact (chain_three H (by norm_num) (by norm_num) (by norm_num) hjl hjk hij.symm hkl.symm hil.symm hik.symm (hg j) (h0 j)).1
    have p1 : ‖R.Q A (g i)‖ * ‖R.Q A (g j)‖ ≤ ((26 / 1000) ^ 2 + (555 / 10000) ^ 2) * (r i * r j) := by
      refine le_of_sq_le_sq ?_ (mul_nonneg (by norm_num) (mul_nonneg (norm_nonneg _) (norm_nonneg _)))
      rw [mul_pow]
      exact (mul_le_mul ci cj (sq_nonneg _) (mul_nonneg (by norm_num) (sq_nonneg _))).trans (le_of_eq (by ring))
    have p2 : ‖w i‖ * ‖w j‖ ≤ ((26 / 1000) ^ 2 + (555 / 10000) ^ 2 + (1395 / 10000) ^ 2) * (r i * r j) := by
      refine le_of_sq_le_sq ?_ (mul_nonneg (by norm_num) (mul_nonneg (norm_nonneg _) (norm_nonneg _)))
      rw [mul_pow]
      exact (mul_le_mul (hwb i) (hwb j) (sq_nonneg _) (mul_nonneg (by norm_num) (sq_nonneg _))).trans (le_of_eq (by ring))
    have s1 : ⟪R.Q A (w i), w j⟫_ℝ ≤ ‖R.Q A (g i)‖ * ‖R.Q A (g j)‖ := by
      rw [← R.Q_of_mem (R.Q_mem A (w i)), R.Q_symm, qi, qj]; exact real_inner_le_norm _ _
    have s2 : ⟪w i - R.Q A (w i), w j⟫_ℝ ≤ 1395 / 10000 * (‖w i‖ * ‖w j‖) := by
      have := H A j i hij.symm hjA hiA (w i - R.Q A (w i)) (sub_mem mi (R.mono (subset_insert _ _) (R.Q_mem A _))) (w j) mj
        (by rw [map_sub, R.Q_of_mem (R.Q_mem A _), sub_self])
      rw [cA] at this
      simp only [kap] at this
      norm_num at this
      refine (le_abs_self _).trans (this.trans ?_)
      have := mul_le_mul_of_nonneg_right (R.norm_sub_Q_le A (w i)) (norm_nonneg (w j))
      linarith
    have e3 : ⟪w i, w j⟫_ℝ = ⟪R.Q A (w i), w j⟫_ℝ + ⟪w i - R.Q A (w i), w j⟫_ℝ := by rw [← inner_add_left]; congr 1; abel
    rw [e3]
    linarith
  have hW := four_sq w r (by norm_num) hwb hwo
  have hG := four_sq g r (p := 1) (q := 26 / 1000) (by norm_num) (fun i => by simp [hr]) fun i j hij => by
    have := H ∅ i j hij (notMem_empty _) (notMem_empty _) (g i) (by simpa using hg i) (g j) (by simpa using hg j) (h0 i)
    simp only [kap, card_empty] at this
    norm_num at this
    exact (le_abs_self _).trans (by linarith)
  have hP := pair_sum H (by norm_num) (by norm_num) (by norm_num) (c₁ := 1502 / 10000) (by norm_num) (by norm_num) hh
  have hN : ‖∑ i, g i + h‖ ^ 2 = ‖∑ i, g i‖ ^ 2 + ‖h‖ ^ 2 := by
    rw [norm_add_sq_real, sum_inner, sum_eq_zero fun i _ => hgh i]; ring
  rw [sum_congr rfl fun i _ => hterm i, hN, sum_add_distrib, sum_sub_distrib, sum_sub_distrib, ← mul_sum, ← sum_inner]
  have hS : ∑ i, ‖w i‖ ^ 2 ≤ ((26 / 1000) ^ 2 + (555 / 10000) ^ 2 + (1395 / 10000) ^ 2) * ∑ i, r i ^ 2 := by
    rw [mul_sum]; exact sum_le_sum fun i _ => hwb i
  have hcr := real_inner_le_norm (∑ i, w i) h
  have hS0 : 0 ≤ ∑ i, r i ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  set S := ∑ i, r i ^ 2
  set a := ‖∑ i, w i‖
  set b := ‖h‖
  have ha : 0 ≤ a := norm_nonneg _
  have hy : 2 * (a * b) ≤ a ^ 2 * (1000 / 507) + 507 / 1000 * b ^ 2 := by nlinarith [sq_nonneg (a * 1000 - 507 * b)]
  nlinarith

/-- The defect of the inequality is continuous. -/
theorem continuous_defect (R : Reads (Fin 4) E) (h : E) : Continuous fun g : E =>
    ∑ i : Fin 4, ‖(g + h) - R.Q (univ.erase i) (g + h)‖ ^ 2 - 82 / 100 * ‖(g + h) - R.Q ∅ (g + h)‖ ^ 2 := by
  have hc : ∀ A : Finset (Fin 4), Continuous fun g : E => ‖(g + h) - R.Q A (g + h)‖ ^ 2 := fun A => by
    have h1 : Continuous fun g : E => g + h := continuous_id.add continuous_const
    exact ((h1.sub ((R.Q A).continuous.comp h1)).norm).pow 2
  exact (continuous_finsetSum _ fun i _ => hc _).sub (continuous_const.mul (hc ∅))

theorem four_dense (H : R.PairCor (1395 / 10000) (555 / 10000) (26 / 1000)) {g : E} (hg : g ∈ ⨆ i : Fin 4, R.V {i}) {h : E}
    (hh : ∀ i, R.Q {i} h = 0) :
    82 / 100 * ‖(g + h) - R.Q ∅ (g + h)‖ ^ 2 ≤ ∑ i, ‖(g + h) - R.Q (univ.erase i) (g + h)‖ ^ 2 := by
  obtain ⟨v, hv, hvg⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ _).1 hg
  have hsum : ∑ i, v i = g := by
    rw [← hvg]
    exact (Finsupp.sum_fintype v (fun _ x => x) fun _ => rfl).symm
  have hh0 : R.Q ∅ h = 0 := by rw [← R.Q_Q (empty_subset {0}), hh, map_zero]
  set y : E := ∑ i, (v i - R.Q ∅ (v i)) + h with hy
  have e : (g + h) - R.Q ∅ (g + h) = y := by
    rw [hy, map_add, hh0, ← hsum, map_sum, sum_sub_distrib]; abel
  have e' : ∀ i, (g + h) - R.Q (univ.erase i) (g + h) = y - R.Q (univ.erase i) y := fun i => by
    rw [← e, map_sub, R.Q_of_mem (R.mono (empty_subset _) (R.Q_mem ∅ (g + h)))]; abel
  have hs : ∑ i, ‖(g + h) - R.Q (univ.erase i) (g + h)‖ ^ 2 = ∑ i, ‖y - R.Q (univ.erase i) y‖ ^ 2 :=
    sum_congr rfl fun i _ => by rw [e' i]
  rw [e, hs]
  exact four_core H (fun i => v i - R.Q ∅ (v i)) (fun i => sub_mem (hv i) (R.mono (empty_subset _) (R.Q_mem ∅ _)))
    (fun i => by rw [map_sub, R.Q_of_mem (R.Q_mem ∅ _), sub_self]) hh

/-- **The loss of four links from the correlations of two.** -/
theorem four_links (H : R.PairCor (1395 / 10000) (555 / 10000) (26 / 1000)) (x : E) :
    82 / 100 * ‖x - R.Q ∅ x‖ ^ 2 ≤ ∑ i, ‖x - R.Q (univ.erase i) x‖ ^ 2 := by
  set W : Submodule ℝ E := ⨆ i : Fin 4, R.V {i} with hW
  set P := W.topologicalClosure with hP
  have : CompleteSpace P := (W.isClosed_topologicalClosure).completeSpace_coe
  set h := x - P.starProjection x with hh
  have hh0 : ∀ i, R.Q {i} h = 0 := fun i => by
    refine ((R.V {i}).starProjection_apply_eq_zero_iff).2 ?_
    have h1 : h ∈ Pᗮ := P.sub_starProjection_mem_orthogonal x
    exact Submodule.orthogonal_le ((le_iSup (fun i : Fin 4 => R.V {i}) i).trans W.le_topologicalClosure) h1
  have hcl := isClosed_le (continuous_const (y := (0 : ℝ))) (continuous_defect R h)
  have hmem : P.starProjection x ∈ closure (W : Set E) := P.starProjection_apply_mem x
  have hsub : (W : Set E) ⊆ {g : E | (0 : ℝ) ≤ ∑ i : Fin 4, ‖(g + h) - R.Q (univ.erase i) (g + h)‖ ^ 2 -
      82 / 100 * ‖(g + h) - R.Q ∅ (g + h)‖ ^ 2} := fun g hg => sub_nonneg.2 (four_dense H hg hh0)
  have h2 := closure_minimal hsub hcl hmem
  have e : P.starProjection x + h = x := by rw [hh]; abel
  rw [Set.mem_ofPred_eq, e] at h2
  linarith

end Reads

end RH.PatchGap

#print axioms RH.PatchGap.Reads.two_angles
#print axioms RH.PatchGap.Reads.four_links
