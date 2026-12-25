import Definitions.Def_U64_Rank16Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic.Ring

/-!
# SpectralTau: a fast certificate for the tree's `τ`, and Δ past 20

The tree's `RH.Rank16Holonomy.tau n` reads the coefficient of `q^n` in `q ∏_{k ≤ n} (1 − q^k)^{24}`, computed by
`etaPow24`: `24 n` truncated products `mulTrunc`, each a full convolution with list indexing, about `24 n⁴` steps; the
kernel needed 11 GB for `τ(23)`, …, `τ(37)` (Tom: "fix the thing use sage or something"). Multiplying by `1 − X^k` only
subtracts a shifted copy: `mulTrunc N a (1 − X^k) = (aₙ − aₙ₋ₖ)ₙ` (`mulTrunc_oneSubXPow`), so `etaPow24 = fastEta`, the
same product by shifted subtractions (`etaPow24_eq_fastEta`), and `τ` is read off `fastEta` (`tau_eq_fast`), about
`24 n³` steps. The values are Sage's (`CuspForms(1, 12)`, checked against a NumPy product to stdout); the kernel checks
them on `fastEta`.
-/

set_option autoImplicit false

namespace RH.SpectralShtuka

open RH.Rank16Holonomy

/-! ## 26. A fast certificate for `τ` -/

section Fast

theorem list_sum_range (f : ℕ → ℤ) (n : ℕ) : ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp

theorem getD_oneSubXPow {N k j : ℕ} (hj : j ≤ N) :
    (oneSubXPow N k).getD j 0 = if j = 0 then 1 else if j = k then -1 else 0 := by
  have hj' : j < N + 1 := by omega
  simp [oneSubXPow, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj']

/-- The `n`-th coefficient of `a · (1 − X^k)` is `aₙ − aₙ₋ₖ`. -/
theorem coeff_mul_oneSubXPow (a : List ℤ) {N k n : ℕ} (hk : 1 ≤ k) (hn : n ≤ N) :
    ∑ i ∈ Finset.range (n + 1), a.getD i 0 * (oneSubXPow N k).getD (n - i) 0 =
      a.getD n 0 - if k ≤ n then a.getD (n - k) 0 else 0 := by
  have h : ∀ i ∈ Finset.range (n + 1), a.getD i 0 * (oneSubXPow N k).getD (n - i) 0 =
      (if i = n then a.getD n 0 else 0) - (if k ≤ n ∧ i = n - k then a.getD (n - k) 0 else 0) := by
    intro i hi
    rw [Finset.mem_range] at hi
    rw [getD_oneSubXPow (by omega)]
    by_cases h1 : i = n
    · subst h1
      have : ¬ (k ≤ i ∧ i = i - k) := by omega
      simp [this]
    · by_cases h2 : k ≤ n ∧ i = n - k
      · obtain ⟨h2a, h2b⟩ := h2
        subst h2b
        have e2 : n - (n - k) = k := by omega
        have hk0 : k ≠ 0 := by omega
        simp [e2, h1, h2a, hk0]
      · have e1 : n - i ≠ 0 := by omega
        have e2 : n - i ≠ k := by omega
        simp [e1, e2, h1, h2]
  rw [Finset.sum_congr rfl h, Finset.sum_sub_distrib, Finset.sum_ite_eq' (Finset.range (n + 1)) n]
  simp only [Finset.mem_range, lt_add_iff_pos_right, if_true, Nat.lt_succ_self]
  by_cases hkn : k ≤ n
  · have hs : ∑ i ∈ Finset.range (n + 1), (if k ≤ n ∧ i = n - k then a.getD (n - k) 0 else 0) =
        a.getD (n - k) 0 := by
      simp only [hkn, true_and]
      rw [Finset.sum_ite_eq' (Finset.range (n + 1)) (n - k)]
      simp only [Finset.mem_range, show n - k < n + 1 by omega, if_true]
    rw [hs, if_pos hkn]
  · simp [hkn]

/-- Subtract the copy shifted by `k`: `(aₙ − aₙ₋ₖ)ₙ`, `n ≤ N`. -/
def shiftSub (N k : ℕ) (a : List ℤ) : List ℤ :=
  (List.range (N + 1)).map fun n => a.getD n 0 - if k ≤ n then a.getD (n - k) 0 else 0

/-- **Multiplying by `1 − X^k` is a shifted subtraction.** -/
theorem mulTrunc_oneSubXPow (N : ℕ) {k : ℕ} (hk : 1 ≤ k) (a : List ℤ) :
    mulTrunc N a (oneSubXPow N k) = shiftSub N k a := by
  unfold mulTrunc shiftSub
  refine List.map_congr_left fun n hn => ?_
  rw [List.mem_range] at hn
  rw [list_sum_range, coeff_mul_oneSubXPow a hk (by omega)]

theorem foldl_replicate {α β : Type*} (f : α → β → α) (b : β) (m : ℕ) (acc : α) :
    (List.replicate m b).foldl f acc = (fun x => f x b)^[m] acc := by
  induction m generalizing acc with
  | zero => rfl
  | succ m ih => rw [List.replicate_succ, List.foldl_cons, ih, Function.iterate_succ_apply]

/-- `∏_{k ≤ N} (1 − X^k)^{24}` up to degree `N` by shifted subtractions. -/
def fastEta (N : ℕ) : List ℤ :=
  (List.range N).foldl (fun acc k => (shiftSub N (k + 1))^[24] acc)
    ((List.range (N + 1)).map fun i => if i = 0 then 1 else 0)

/-- **The tree's product is the fast one.** -/
theorem etaPow24_eq_fastEta (N : ℕ) : etaPow24 N = fastEta N := by
  unfold etaPow24 fastEta
  congr 1
  funext acc k
  rw [foldl_replicate]
  congr 1
  funext x
  exact mulTrunc_oneSubXPow N (by omega) x

/-- **`τ` from the fast product.** -/
theorem tau_eq_fast (n : ℕ) : tau n = (fastEta n).getD (n - 1) 0 := by
  rw [tau, etaPow24_eq_fastEta]

end Fast

/-! ## 27. A checked chain of steps, and truncation -/

section Chain

/-- The factors of `fastEta N` one at a time: `k = 1` twenty-four times, then `k = 2`, …, then `k = N`. -/
def etaSteps (N : ℕ) : List ℕ := (List.range N).flatMap fun k => List.replicate 24 (k + 1)

/-- The constant `1`, up to degree `N`. -/
def etaInit (N : ℕ) : List ℤ := (List.range (N + 1)).map fun i => if i = 0 then 1 else 0

theorem fastEta_eq_foldl (N : ℕ) : fastEta N = (etaSteps N).foldl (fun a k => shiftSub N k a) (etaInit N) := by
  unfold fastEta etaSteps etaInit
  rw [List.foldl_flatMap]
  congr 1

/-- **The checker**: each listed state is the previous one after its step. -/
def checkSteps (N : ℕ) : List ℕ → List ℤ → List (List ℤ) → Bool
  | [], _, [] => true
  | k :: ks, a, b :: bs => shiftSub N k a == b && checkSteps N ks b bs
  | _, _, _ => false

/-- **The checker is sound**: the fold of the steps ends at the last listed state. -/
theorem foldl_of_checkSteps (N : ℕ) :
    ∀ (ks : List ℕ) (a : List ℤ) (bs : List (List ℤ)), checkSteps N ks a bs = true →
      ks.foldl (fun a k => shiftSub N k a) a = (a :: bs).getLast (List.cons_ne_nil _ _)
  | [], a, [], _ => rfl
  | [], _, _ :: _, h => by simp [checkSteps] at h
  | _ :: _, _, [], h => by simp [checkSteps] at h
  | k :: ks, a, b :: bs, h => by
    simp only [checkSteps, Bool.and_eq_true, beq_iff_eq] at h
    rw [List.foldl_cons, h.1, foldl_of_checkSteps N ks b bs h.2, List.getLast_cons (List.cons_ne_nil _ _)]

/-- The step on sequences: `g ↦ (gₙ − gₙ₋ₖ)ₙ`. -/
def seqS (k : ℕ) (g : ℕ → ℤ) : ℕ → ℤ := fun n => g n - if k ≤ n then g (n - k) else 0

/-- The steps on sequences. -/
def seqFold (ks : List ℕ) (g : ℕ → ℤ) : ℕ → ℤ := ks.foldl (fun g k => seqS k g) g

theorem getD_shiftSub {N k m : ℕ} (a : List ℤ) (hm : m ≤ N) :
    (shiftSub N k a).getD m 0 = a.getD m 0 - if k ≤ m then a.getD (m - k) 0 else 0 := by
  have hm' : m < N + 1 := by omega
  simp [shiftSub, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hm']

/-- **The lists follow the sequences below degree `N`.** -/
theorem getD_foldl_shiftSub (N : ℕ) :
    ∀ (ks : List ℕ) (a : List ℤ) (g : ℕ → ℤ), (∀ m ≤ N, a.getD m 0 = g m) →
      ∀ m ≤ N, (ks.foldl (fun a k => shiftSub N k a) a).getD m 0 = seqFold ks g m
  | [], _, _, h => h
  | k :: ks, a, g, h => by
    refine getD_foldl_shiftSub N ks (shiftSub N k a) (seqS k g) fun m hm => ?_
    rw [getD_shiftSub a hm, seqS, h m hm]
    split_ifs with hk
    · rw [h (m - k) (by omega)]
    · rfl

/-- Steps at `k > n` do not touch the coefficient of degree `n`. -/
theorem seqFold_of_lt {n : ℕ} : ∀ (ks : List ℕ) (g : ℕ → ℤ), (∀ k ∈ ks, n < k) → seqFold ks g n = g n
  | [], _, _ => rfl
  | k :: ks, g, h => by
    have e := seqFold_of_lt ks (seqS k g) fun k' hk' => h k' (List.mem_cons_of_mem _ hk')
    simp only [seqFold, List.foldl_cons] at e ⊢
    rw [e, seqS, if_neg (by have := h k (List.mem_cons_self ..); omega), sub_zero]

theorem seqFold_append (ks ks' : List ℕ) (g : ℕ → ℤ) : seqFold (ks ++ ks') g = seqFold ks' (seqFold ks g) := by
  simp [seqFold, List.foldl_append]

/-- The unit sequence. -/
def seqOne : ℕ → ℤ := fun i => if i = 0 then 1 else 0

theorem fastEta_getD (N : ℕ) {n : ℕ} (hn : n ≤ N) : (fastEta N).getD n 0 = seqFold (etaSteps N) seqOne n := by
  rw [fastEta_eq_foldl]
  refine getD_foldl_shiftSub N _ _ _ (fun m hm => ?_) n hn
  have hm' : m < N + 1 := by omega
  simp [etaInit, seqOne, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hm']

theorem etaSteps_add (N d : ℕ) :
    etaSteps (N + d) = etaSteps N ++ (List.range' N d).flatMap fun k => List.replicate 24 (k + 1) := by
  rw [etaSteps, etaSteps, List.range_add, List.flatMap_append]
  congr 1
  rw [List.range'_eq_map_range, List.flatMap_map]

/-- **Truncation does not move a coefficient**: below `N`, `fastEta N` and `fastEta M` agree for `N ≤ M`. -/
theorem fastEta_getD_mono {n N M : ℕ} (hn : n ≤ N) (hNM : N ≤ M) :
    (fastEta N).getD n 0 = (fastEta M).getD n 0 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hNM
  rw [fastEta_getD N hn, fastEta_getD (N + d) (by omega), etaSteps_add, seqFold_append]
  refine (seqFold_of_lt _ _ fun k hk => ?_).symm
  obtain ⟨j, hj, hk⟩ := List.mem_flatMap.1 hk
  rw [List.mem_range'_1] at hj
  rw [(List.mem_replicate.1 hk).2]
  omega

/-- **`τ(p)` from one product at any degree `N ≥ p`.** -/
theorem tau_eq_fastEta {p N : ℕ} (hpN : p ≤ N) : tau p = (fastEta N).getD (p - 1) 0 := by
  rw [tau_eq_fast, fastEta_getD_mono (by omega) hpN]

end Chain

/-! ## 28. Chaining checked blocks -/

section Blocks

/-- **Checked blocks give the product**: if `S 0` is the constant `1` and each block `B (k + 1)` lists the 24 states of
the factor `(1 − X^{k+1})^{24}` from `S k`, ending at `S (k + 1)`, then `fastEta N = S N`. -/
theorem fastEta_eq_of_blocks (N : ℕ) (S : ℕ → List ℤ) (B : ℕ → List (List ℤ)) (h0 : S 0 = etaInit N)
    (hB : ∀ k < N, checkSteps N (List.replicate 24 (k + 1)) (S k) (B (k + 1)) = true)
    (hS : ∀ k < N, (S k :: B (k + 1)).getLast (List.cons_ne_nil _ _) = S (k + 1)) :
    fastEta N = S N := by
  have key : ∀ m ≤ N, (List.range m).foldl (fun acc k => (shiftSub N (k + 1))^[24] acc) (etaInit N) = S m := by
    intro m
    induction m with
    | zero => intro _; exact h0.symm
    | succ m ih =>
      intro hm
      rw [List.range_succ (n := m), List.foldl_append, ih (by omega), List.foldl_cons, List.foldl_nil]
      have h := foldl_of_checkSteps N _ _ _ (hB m (by omega))
      rw [foldl_replicate, hS m (by omega)] at h
      exact h
  exact key N le_rfl

end Blocks

end RH.SpectralShtuka
