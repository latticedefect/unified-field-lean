import Vendor.Whole.Dec30.ShannonGravity.ShannonGravity
import OAI.NumberTheory.HeckeWeil.Information.Info

/-!
# What a fold loses, exactly

**In plain words.** A list of states has a law `p`, and a map `f` gives each state a name. What the names still tell is Shannon's entropy of the names, `kept f p`. What they no longer tell is the entropy that is left among the
states of one name, averaged over the names, `lost f p`. The two add up to what there was.

* **`shannon_eq_kept_add_lost`**: `shannon p = kept f p + lost f p`, for every law, every map.
* **`lost_eq_zero_iff`**: nothing is lost exactly when no two states that occur have one name.
* **`lost_le_log`**: if the name and one more label out of `k` tell the state, at most `log k` is lost.
* `shannon_unif`, `lost_unif`, `kept_unif`: equally likely states, `c` to each name: `log c` is lost.
* **`kept_unif_eq_info`**: for equally likely states `kept f` is OpenAI's `info f`.
* **`lost_ge_card`**: from `W'` equally likely states to `W` names at least `log W' − log W` is lost, whatever the map. **`exists_lost_le`**: and some map loses at most `log 2` more.

**Triviality check.** `shannon_eq_kept_add_lost` is Shannon's chain rule (1948), classical. In the tree before: OpenAI's `info_map_le`, `info_map` (`HeckeWeil/Information/Info.lean`) have the inequality and the injective case, for
the uniform law only; the amount lost, and a law that is not uniform, were not found (searched: chain rule, conditional entropy, fibre, negMulLog, entropy of a map, klDiv, mutual information, lossless). `kept` and `lost` are different
expressions: one is the entropy of the sums over the fibres, the other the mean of entropies of laws on the fibres.

**What it is not.** Nothing here is about gravity. The counts of the hole are in `Squeeze.lean`, the points of space in `Points.lean`.

Used by name: `shannon`, `Law`, `shannon_le`, `shannon_eq_iff`, `card_pos'` (`ShannonGravity.lean`); `info_eq_expect`, `mass`, `prob_def` (`HeckeWeil/Information`).
-/

set_option autoImplicit false

noncomputable section

namespace RH.CompressionJoin

open Finset RH.ShannonGravity
open scoped Classical

variable {ι α β : Type*} [Fintype ι]

/-- The law of the names. -/
def push (f : ι → α) (p : ι → ℝ) (j : α) : ℝ := ∑ i, if f i = j then p i else 0

/-- **What a map keeps**: Shannon's entropy of the names. -/
def kept (f : ι → α) (p : ι → ℝ) : ℝ := ∑ j ∈ univ.image f, Real.negMulLog (push f p j)

/-- The law of the states of one name. -/
def fibre (f : ι → α) (p : ι → ℝ) (j : α) (i : ι) : ℝ := if f i = j then p i / push f p j else 0

/-- **What a map loses**: the mean, over the names, of Shannon's entropy of the states of one name. -/
def lost (f : ι → α) (p : ι → ℝ) : ℝ := ∑ j ∈ univ.image f, push f p j * shannon (fibre f p j)

theorem push_nonneg (f : ι → α) {p : ι → ℝ} (hp : ∀ i, 0 ≤ p i) (j : α) : 0 ≤ push f p j :=
  sum_nonneg fun i _ => by split_ifs <;> [exact hp i; exact le_rfl]

theorem le_push (f : ι → α) {p : ι → ℝ} (hp : ∀ i, 0 ≤ p i) (i : ι) : p i ≤ push f p (f i) := by
  have h := single_le_sum (f := fun k => if f k = f i then p k else 0) (fun k _ => by split_ifs <;> [exact hp k; exact le_rfl]) (mem_univ i)
  simpa [push] using h

/-- A sum over the states, name by name. -/
theorem sum_names (f : ι → α) (g : ι → ℝ) : ∑ j ∈ univ.image f, ∑ i, (if f i = j then g i else 0) = ∑ i, g i := by
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_ite_eq, if_pos (mem_image_of_mem f (mem_univ i))]

theorem sum_push (f : ι → α) (p : ι → ℝ) : ∑ j ∈ univ.image f, push f p j = ∑ i, p i := sum_names f p

theorem push_eq_zero (f : ι → α) (p : ι → ℝ) {j : α} (hj : j ∉ univ.image f) : push f p j = 0 :=
  sum_eq_zero fun i _ => if_neg fun h => hj (mem_image.2 ⟨i, mem_univ i, h⟩)

/-- With finitely many names it is the Shannon entropy of the tree, of the law of the names. -/
theorem kept_eq_shannon [Fintype α] (f : ι → α) (p : ι → ℝ) : kept f p = shannon (push f p) :=
  sum_subset (subset_univ _) fun j _ hj => by rw [push_eq_zero f p hj, Real.negMulLog_zero]

theorem law_push [Fintype α] (f : ι → α) {p : ι → ℝ} (hp : Law p) : Law (push f p) :=
  ⟨push_nonneg f hp.nonneg, by rw [← hp.sum, ← sum_push f p]; exact (sum_subset (subset_univ _) fun j _ hj => push_eq_zero f p hj).symm⟩

theorem kept_eq (f : ι → α) (p : ι → ℝ) : kept f p = ∑ i, p i * -Real.log (push f p (f i)) := by
  rw [← sum_names f, kept]
  refine sum_congr rfl fun j _ => ?_
  rw [Real.negMulLog, neg_mul, ← mul_neg]
  conv_lhs => rw [push]
  rw [sum_mul]
  refine sum_congr rfl fun i _ => ?_
  by_cases h : f i = j
  · rw [if_pos h, if_pos h, h]; rfl
  · rw [if_neg h, if_neg h, zero_mul]

theorem lost_eq (f : ι → α) {p : ι → ℝ} (hp : ∀ i, 0 ≤ p i) : lost f p = ∑ i, p i * Real.log (push f p (f i) / p i) := by
  rw [← sum_names f, lost]
  refine sum_congr rfl fun j _ => ?_
  rw [shannon, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  by_cases h : f i = j
  · subst h
    rw [fibre, if_pos rfl, if_pos rfl]
    rcases (hp i).eq_or_lt with h0 | h0
    · simp [← h0]
    · have hP := (h0.trans_le (le_push f hp i)).ne'
      rw [Real.negMulLog, ← inv_div (push f p (f i)), Real.log_inv]
      field_simp
  · rw [fibre, if_neg h, if_neg h, Real.negMulLog_zero, mul_zero]

/-- **What there was is what the map keeps and what it loses.** -/
theorem shannon_eq_kept_add_lost (f : ι → α) {p : ι → ℝ} (hp : ∀ i, 0 ≤ p i) : shannon p = kept f p + lost f p := by
  rw [kept_eq, lost_eq f hp, ← sum_add_distrib, shannon]
  refine sum_congr rfl fun i _ => ?_
  rcases (hp i).eq_or_lt with h0 | h0
  · simp [← h0]
  · rw [Real.log_div (h0.trans_le (le_push f hp i)).ne' h0.ne', Real.negMulLog]; ring

theorem lost_term_nonneg (f : ι → α) {p : ι → ℝ} (hp : ∀ i, 0 ≤ p i) (i : ι) : 0 ≤ p i * Real.log (push f p (f i) / p i) := by
  rcases (hp i).eq_or_lt with h0 | h0
  · simp [← h0]
  · exact mul_nonneg h0.le (Real.log_nonneg ((one_le_div h0).2 (le_push f hp i)))

theorem lost_nonneg (f : ι → α) {p : ι → ℝ} (hp : ∀ i, 0 ≤ p i) : 0 ≤ lost f p := by
  rw [lost_eq f hp]; exact sum_nonneg fun i _ => lost_term_nonneg f hp i

/-- **A fold loses nothing exactly when no two states that occur have one name.** -/
theorem lost_eq_zero_iff (f : ι → α) {p : ι → ℝ} (hp : ∀ i, 0 ≤ p i) : lost f p = 0 ↔ Set.InjOn f {i | 0 < p i} := by
  rw [lost_eq f hp, sum_eq_zero_iff_of_nonneg fun i _ => lost_term_nonneg f hp i]
  constructor
  · intro h i (hi : 0 < p i) k (hk : 0 < p k) hik
    by_contra hne
    have h1 : p i + p k ≤ push f p (f i) := by
      have h2 := sum_le_sum_of_subset_of_nonneg (subset_univ ({i, k} : Finset ι)) (f := fun l => if f l = f i then p l else 0)
        fun l _ _ => by split_ifs <;> [exact hp l; exact le_rfl]
      rw [sum_pair hne, if_pos rfl, if_pos hik.symm] at h2
      exact h2
    have h3 : 0 < Real.log (push f p (f i) / p i) := Real.log_pos ((one_lt_div hi).2 (by linarith))
    exact (mul_pos hi h3).ne' (h i (mem_univ i))
  · intro h i _
    rcases (hp i).eq_or_lt with h0 | h0
    · simp [← h0]
    · have e : push f p (f i) = p i := by
        rw [push, sum_eq_single i, if_pos rfl]
        · intro k _ hk
          split_ifs with h1
          · rcases (hp k).eq_or_lt with h2 | h2
            · exact h2.symm
            · exact absurd (h h2 h0 h1) hk
          · rfl
        · exact fun h1 => absurd (mem_univ i) h1
      rw [e, div_self h0.ne', Real.log_one, mul_zero]

/-- **If the name and one more label out of `k` tell the state, at most `log k` is lost.** -/
theorem lost_le_log (f : ι → α) {p : ι → ℝ} (hp : Law p) (g : ι → β) {s : Finset β} (hg : ∀ i, g i ∈ s) (hfg : ∀ i k, f i = f k → g i = g k → i = k) :
    lost f p ≤ Real.log s.card := by
  have hι : Nonempty ι := by
    by_contra h
    rw [not_nonempty_iff] at h
    have := hp.sum
    simp at this
  have hs : (0 : ℝ) < s.card := by exact_mod_cast card_pos.2 ⟨_, hg hι.some⟩
  have h1 : ∀ i, p i * Real.log (push f p (f i) / p i) - p i * Real.log s.card ≤ push f p (f i) / s.card - p i := fun i => by
    rcases (hp.nonneg i).eq_or_lt with h0 | h0
    · simp only [← h0, zero_mul, sub_zero]
      exact div_nonneg (push_nonneg f hp.nonneg _) hs.le
    · have hP := h0.trans_le (le_push f hp.nonneg i)
      have h2 := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (show 0 < push f p (f i) / p i / s.card by positivity)) h0.le
      rw [Real.log_div (by positivity) hs.ne'] at h2
      have e : p i * (push f p (f i) / p i / s.card - 1) = push f p (f i) / s.card - p i := by field_simp
      linarith
  have h2 := sum_le_sum fun i (_ : i ∈ univ) => h1 i
  rw [sum_sub_distrib, sum_sub_distrib, ← sum_mul, hp.sum, ← lost_eq f hp.nonneg, ← sum_div] at h2
  have h3 : ∑ i, push f p (f i) ≤ s.card := by
    rw [← sum_names f]
    calc ∑ j ∈ univ.image f, ∑ i, (if f i = j then push f p (f i) else 0) ≤ ∑ j ∈ univ.image f, s.card * push f p j := by
          refine sum_le_sum fun j _ => ?_
          have e : ∀ i, (if f i = j then push f p (f i) else 0) = if f i = j then push f p j else 0 := fun i => by
            by_cases h : f i = j
            · rw [if_pos h, if_pos h, h]
            · rw [if_neg h, if_neg h]
          rw [sum_congr rfl fun i _ => e i, ← sum_filter, sum_const, nsmul_eq_mul]
          refine mul_le_mul_of_nonneg_right ?_ (push_nonneg f hp.nonneg j)
          exact_mod_cast card_le_card_of_injOn g (fun i _ => hg i) fun i hi k hk h => by
            have hi : i ∈ univ.filter fun i => f i = j := hi
            have hk : k ∈ univ.filter fun i => f i = j := hk
            exact hfg i k ((mem_filter.1 hi).2.trans (mem_filter.1 hk).2.symm) h
      _ = s.card := by rw [← mul_sum, sum_push, hp.sum, mul_one]
  have h4 := (div_le_one hs).2 h3
  linarith

/-! ## Equally likely states -/

/-- The law of equally likely states. -/
def unif (ι : Type*) [Fintype ι] : ι → ℝ := fun _ => 1 / (Fintype.card ι : ℝ)

theorem law_unif [Nonempty ι] : Law (unif ι) := by
  have h := card_pos' (ι := ι)
  exact ⟨fun _ => (one_div_pos.2 h).le, by simp only [unif]; rw [sum_const, card_univ, nsmul_eq_mul, mul_one_div_cancel h.ne']⟩

theorem shannon_unif [Nonempty ι] : shannon (unif ι) = Real.log (Fintype.card ι) := (shannon_eq_iff law_unif).2 fun _ => rfl

/-- **With `c` states to each name `log c` is lost.** -/
theorem lost_unif [Nonempty ι] (f : ι → α) {c : ℕ} (hc : ∀ i, (univ.filter fun k => f k = f i).card = c) : lost f (unif ι) = Real.log c := by
  have h := (card_pos' (ι := ι)).ne'
  have e : ∀ i, push f (unif ι) (f i) / unif ι i = c := fun i => by
    rw [push, ← sum_filter]
    simp only [unif]
    rw [sum_const, hc i, nsmul_eq_mul, mul_div_assoc, div_self (one_div_ne_zero h), mul_one]
  rw [lost_eq f law_unif.nonneg, sum_congr rfl fun i _ => by rw [e i], ← sum_mul, law_unif.sum, one_mul]

theorem kept_unif [Nonempty ι] (f : ι → α) {c : ℕ} (hc : ∀ i, (univ.filter fun k => f k = f i).card = c) :
    kept f (unif ι) = Real.log (Fintype.card ι) - Real.log c := by
  rw [← lost_unif f hc, ← shannon_unif (ι := ι), shannon_eq_kept_add_lost f law_unif.nonneg]; ring

/-- **For equally likely states what is kept is OpenAI's `info`**, so `info_map_le` and `info_map` are about `kept`. -/
theorem kept_unif_eq_info [Nonempty ι] (f : ι → α) : kept f (unif ι) = OAI.NumberTheory.HeckeWeil.Information.info f := by
  have e : ∀ i, push f (unif ι) (f i) = OAI.NumberTheory.HeckeWeil.Information.mass f (f i) := fun i => by
    rw [OAI.NumberTheory.HeckeWeil.Information.mass, OAI.NumberTheory.HeckeWeil.Information.prob_def, push, ← sum_filter]
    simp only [unif]
    rw [sum_const, nsmul_eq_mul, mul_one_div, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [OAI.NumberTheory.HeckeWeil.Information.info_eq_expect, Fintype.expect_eq_sum_div_card, kept_eq, sum_div]
  refine sum_congr rfl fun i _ => ?_
  rw [e i, unif, one_div, inv_mul_eq_div]

/-- **From more states to fewer names the difference of the logarithms is lost, whatever the map.** -/
theorem lost_ge_card [Nonempty ι] [Fintype α] [Nonempty α] (f : ι → α) : Real.log (Fintype.card ι) - Real.log (Fintype.card α) ≤ lost f (unif ι) := by
  have h1 := shannon_eq_kept_add_lost f (law_unif (ι := ι)).nonneg
  have h2 := shannon_le (law_push f (law_unif (ι := ι)))
  rw [shannon_unif, kept_eq_shannon] at h1
  linarith

/-- **And some map loses at most one bit more.** -/
theorem exists_lost_le {m n : ℕ} (hn : 0 < n) (h : n ≤ m) : ∃ f : Fin m → Fin n, lost f (unif (Fin m)) ≤ Real.log m - Real.log n + Real.log 2 := by
  have hm : 0 < m := hn.trans_le h
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  refine ⟨fun i => ⟨i % n, Nat.mod_lt _ hn⟩, (lost_le_log _ law_unif (fun i : Fin m => (i : ℕ) / n) (s := range (m / n + 1))
    (fun i => mem_range.2 (Nat.lt_succ_of_le (Nat.div_le_div_right i.2.le))) fun i k h1 h2 => ?_).trans ?_⟩
  · have h1 : (i : ℕ) % n = k % n := congrArg Fin.val h1
    have h2 : (i : ℕ) / n = k / n := h2
    refine Fin.ext ?_
    rw [← Nat.div_add_mod (i : ℕ) n, ← Nat.div_add_mod (k : ℕ) n, h1, h2]
  · have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hm' : (0 : ℝ) < m := by exact_mod_cast hm
    have h3 : ((m / n : ℕ) : ℝ) ≤ m / n := Nat.cast_div_le
    have h4 : (1 : ℝ) ≤ m / n := (one_le_div hn').2 (by exact_mod_cast h)
    rw [card_range, ← Real.log_div hm'.ne' hn'.ne', ← Real.log_mul (by positivity) two_ne_zero]
    refine Real.log_le_log (by positivity) ?_
    push_cast
    linarith

end RH.CompressionJoin
