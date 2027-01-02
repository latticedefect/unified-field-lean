import Vendor.Whole.Jan02.NightSpace.DefectLevel
import Vendor.Whole.Dec25.AbcStacking.ColourStack
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.PSeries

/-!
# In one flat layer of the crystal the weakest defect holds a wave

**In plain words.** The close packing is a stack of flat layers, and six of the twelve contacts of a place stay in its layer. Take one layer by itself and put a defect at one place. However weak it is, it holds a wave. In the whole crystal it does not: there the defect needs a least strength (`RH.NightSpace.CrystalDefect.defect`). The reason is a count: a walk in the layer comes home so often that the returns, each step divided by six, have no finite sum; with the six steps between layers added they have one.

* **`six_steps`**: the steps of the layer are the contacts of height 0, `RH.ColourStack.steps` and `height`.
* **`returns`**: of the `36ⁿ` walks of `2n` steps in the layer at least `36ⁿ/(108 n)` come home. **`never_finite`**: so `Σ back n/6^(n+1)` is not finite.
* **`weakest`**: for any crystal where that sum is not finite, every `V > 0` holds a wave above the crystal's levels.
* **`flat_layer`**: in the layer there is for every `V > 0` exactly one level above 6 with a held wave, and for `V ≤ 0` none.

**What it teaches.** That a weak defect is free in space and bound in a layer is a property of the number of directions, and it is the same property as whether a walk comes home. Of the crystal's twelve contacts the six that leave the layer make the difference.

**The idea of the count.** After `n` steps the mean square distance is `2n`, so at least half of the walks are within the square of side about `2√(3n)`; the numbers of walks to its places squared and added are the walks of `2n` steps that come home.

**What it is not.** It is a theorem on one wave and one defect, with no force between waves. The constant 108 is not the best. Classical (Pólya for the walk).

**Triviality check.** `returns` is the work: a second moment and one use of Cauchy and Schwarz.
-/

set_option autoImplicit false

noncomputable section

namespace RH.NightSpace.FlatLayer

open scoped BigOperators Topology
open Filter Set RH.NightSpace.DefectLevel

/-! ## When the walks that come home have no finite sum -/

section General

variable {G : Type*} [AddCommGroup G] [DecidableEq G] {S : Finset G}

/-- **Where the returns have no finite sum every defect holds a wave.** -/
theorem weakest (hS : ∀ s ∈ S, -s ∈ S) (hN : 0 < S.card) (hr : ¬ Summable fun n : ℕ => back S n / (S.card : ℝ) ^ (n + 1)) {V : ℝ} (hV : 0 < V) :
    ∃ E, (S.card : ℝ) < E ∧ Bound S V E := by
  have hN' : (0 : ℝ) < S.card := Nat.cast_pos.2 hN
  obtain ⟨K, hK⟩ : ∃ K, 1 / V < ∑ n ∈ Finset.range K, back S n / (S.card : ℝ) ^ (n + 1) := by
    by_contra h
    push Not at h
    exact hr (summable_of_sum_range_le (fun n => div_nonneg (back_nonneg n) (by positivity)) h)
  have c : Tendsto (fun E : ℝ => ∑ n ∈ Finset.range K, back S n / E ^ (n + 1)) (𝓝[>] (S.card : ℝ)) (𝓝 (∑ n ∈ Finset.range K, back S n / (S.card : ℝ) ^ (n + 1))) := by
    refine Tendsto.mono_left ?_ nhdsWithin_le_nhds
    exact tendsto_finsetSum _ fun n _ => tendsto_const_nhds.div ((continuous_pow (n + 1)).tendsto _) (by positivity)
  obtain ⟨A, hA1, hA2⟩ := ((c.eventually (lt_mem_nhds hK)).and self_mem_nhdsWithin).exists
  have hA : (S.card : ℝ) < A := hA2
  have gA : 1 / V < green S A 0 := by
    have hp := hN'.trans hA
    exact hA1.trans_le ((green_terms hA 0).sum_le_tsum _ fun n _ => div_nonneg (walk_nonneg n 0) (by positivity))
  let B : ℝ := max A (S.card + V)
  have hAB : A ≤ B := le_max_left _ _
  have hB : (S.card : ℝ) < B := hA.trans_le hAB
  have gB : green S B 0 ≤ 1 / V := by
    refine (green_far hB).trans (one_div_le_one_div_of_le hV ?_)
    have := le_max_right A (S.card + V)
    show V ≤ max A (S.card + V) - S.card
    linarith
  have hc : ContinuousOn (fun E => green S E 0) (Icc A B) := by
    refine continuousOn_tsum (u := fun n : ℕ => walk S n 0 / A ^ (n + 1)) (fun n => ?_) (green_terms hA 0) fun n E hE => ?_
    · exact continuousOn_const.div (continuousOn_pow _) fun E hE => pow_ne_zero _ ((hN'.trans hA).trans_le hE.1).ne'
    · have a0 := hN'.trans hA
      have e0 := a0.trans_le hE.1
      rw [Real.norm_of_nonneg (div_nonneg (walk_nonneg n 0) (pow_pos e0 _).le)]
      exact div_le_div_of_nonneg_left (walk_nonneg n 0) (by positivity) (pow_le_pow_left₀ a0.le hE.1 _)
  obtain ⟨E, hE, he⟩ := intermediate_value_Icc' hAB hc ⟨gB, gA.le⟩
  have lt := hA.trans_le hE.1
  refine ⟨E, lt, (bound_iff hS lt).2 ?_⟩
  have he' : green S E 0 = 1 / V := he
  rw [he', mul_one_div_cancel hV.ne']

/-- There is never more than one level. -/
theorem same_level (hS : ∀ s ∈ S, -s ∈ S) (hN : 0 < S.card) {V E F : ℝ} (hE : (S.card : ℝ) < E) (hF : (S.card : ℝ) < F) (h : Bound S V E) (k : Bound S V F) : E = F := by
  have a := (bound_iff hS hE).1 h
  have b := (bound_iff hS hF).1 k
  have v : V ≠ 0 := fun z => by rw [z, zero_mul] at a; exact zero_ne_one a
  have e : green S E 0 = green S F 0 := mul_left_cancel₀ v (a.trans b.symm)
  rcases lt_trichotomy E F with h | h | h
  · exact absurd e (green_falls hN hE h).ne'
  · exact h
  · exact absurd e (green_falls hN hF h).ne

/-- A defect that does not attract holds nothing. -/
theorem needs_pull (hS : ∀ s ∈ S, -s ∈ S) {V E : ℝ} (hE : (S.card : ℝ) < E) (h : Bound S V E) : 0 < V :=
  pos_of_mul_pos_left (by rw [(bound_iff hS hE).1 h]; exact one_pos) (green_pos hE).le

theorem walk_finite (n : ℕ) : (walk S n).support.Finite := by
  induction n with
  | zero =>
    refine (Set.finite_singleton (0 : G)).subset fun x hx => ?_
    by_contra h
    exact hx (if_neg h)
  | succ n ih =>
    refine (S.finite_toSet.biUnion fun s _ => ih.image fun y => y - s).subset fun x hx => ?_
    obtain ⟨s, hs, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero (show ∑ s ∈ S, walk S n (x + s) ≠ 0 from hx)
    exact Set.mem_biUnion hs ⟨x + s, h, by simp⟩

theorem walk_sum (n : ℕ) (f : G → ℝ) : Summable fun x => walk S n x * f x :=
  summable_of_hasFiniteSupport ((walk_finite (S := S) n).subset fun x hx h => hx (by simp [h]))

/-- A step can be taken by the walk or by what it is weighed with. -/
theorem weigh_step (hS : ∀ s ∈ S, -s ∈ S) (n : ℕ) (f : G → ℝ) : ∑' x, walk S (n + 1) x * f x = ∑' x, walk S n x * hop S f x := by
  have sh : ∀ s, Summable fun x => walk S n (x + s) * f x := fun s => by
    have h := shift_sum (walk_sum (S := S) n fun x => f (x + -s)) s
    simpa using h
  have a : ∑' x, walk S (n + 1) x * f x = ∑ s ∈ S, ∑' x, walk S n (x + s) * f x := by
    rw [← Summable.tsum_finsetSum fun s _ => sh s]
    exact tsum_congr fun x => by rw [walk, hop, Finset.sum_mul]
  have b : ∑' x, walk S n x * hop S f x = ∑ s ∈ S, ∑' x, walk S n x * f (x + s) := by
    rw [← Summable.tsum_finsetSum fun s _ => walk_sum (S := S) n fun x => f (x + s)]
    exact tsum_congr fun x => by rw [hop, Finset.mul_sum]
  rw [a, b, ← over_neg hS fun s => ∑' x, walk S n x * f (x + s)]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← shift_total (fun x => walk S n x * f (x + -s)) s]
  exact tsum_congr fun x => by simp

/-- **The walks of `m + n` steps that come home**: to some place in `m`, and on. -/
theorem meet (hS : ∀ s ∈ S, -s ∈ S) (m n : ℕ) : ∑' x, walk S m x * walk S n x = back S (m + n) := by
  induction m generalizing n with
  | zero =>
    rw [zero_add, back, tsum_eq_single (0 : G)]
    · simp [walk]
    · intro x hx; simp [walk, hx]
  | succ m ih =>
    rw [weigh_step hS]
    exact (ih (n + 1)).trans (by rw [show m + (n + 1) = m + 1 + n by omega])

end General

/-! ## The layer -/

/-- The six steps of the layer. -/
def six : Finset (ℤ × ℤ) := {(1, 0), (-1, 0), (0, 1), (0, -1), (1, 1), (-1, -1)}

/-- A place of the layer in the crystal. -/
def inLayer (x : ℤ × ℤ) : RH.ColourStack.Disp := ![x.1, x.2 - x.1, -x.2]

/-- **They are the contacts of the crystal that stay in the layer.** -/
theorem six_steps : six.card = 6 ∧ six.image inLayer = RH.ColourStack.steps.filter (fun x => RH.ColourStack.height x = 0) := by decide

theorem six_neg : ∀ s ∈ six, -s ∈ six := by decide

/-- The square of the distance from the origin. -/
def dist2 (x : ℤ × ℤ) : ℝ := (x.1 : ℝ) ^ 2 + ((x.2 : ℝ) - x.1) ^ 2 + (x.2 : ℝ) ^ 2

theorem dist2_nonneg (x : ℤ × ℤ) : 0 ≤ dist2 x := by unfold dist2; positivity

theorem dist2_hop (x : ℤ × ℤ) : hop six dist2 x = 6 * dist2 x + 12 := by
  obtain ⟨a, b⟩ := x
  rw [hop, six]
  repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]
  simp only [dist2, Prod.mk_add_mk]
  push_cast; ring

theorem total (n : ℕ) : ∑' x, walk six n x = 6 ^ n := by
  rw [(walk_total n).tsum_eq, six_steps.1]; norm_num

/-- **The mean square distance after `n` steps is `2n`.** -/
theorem spread (n : ℕ) : ∑' x, walk six n x * dist2 x = 2 * n * 6 ^ n := by
  induction n with
  | zero =>
    rw [tsum_eq_single (0 : ℤ × ℤ)]
    · simp [walk, dist2]
    · intro x hx; simp [walk, hx]
  | succ n ih =>
    have e : ∀ x, walk six n x * hop six dist2 x = 6 * (walk six n x * dist2 x) + 12 * walk six n x := fun x => by rw [dist2_hop]; ring
    rw [weigh_step six_neg]
    simp only [e]
    rw [((walk_sum n dist2).mul_left 6).tsum_add ((walk_total n).summable.mul_left 12), tsum_mul_left, tsum_mul_left, ih, total]
    push_cast; ring

/-- The square in which at least half of the walks end. -/
def room (m : ℕ) : Finset (ℤ × ℤ) := Finset.Icc (-(m : ℤ)) m ×ˢ Finset.Icc (-(m : ℤ)) m

theorem room_card (m : ℕ) : (room m).card = (2 * m + 1) ^ 2 := by
  rw [room, Finset.card_product, Int.card_Icc, sq]
  have : ((m : ℤ) + 1 - -(m : ℤ)).toNat = 2 * m + 1 := by omega
  rw [this]

theorem outside {n : ℕ} {x : ℤ × ℤ} (h : x ∉ room (Nat.sqrt (3 * n))) : 4 * (n : ℝ) ≤ dist2 x := by
  have big : ∀ a : ℤ, ¬(-(Nat.sqrt (3 * n) : ℤ) ≤ a ∧ a ≤ Nat.sqrt (3 * n)) → (3 * n : ℤ) < a ^ 2 := fun a ha => by
    have h1 : (3 * n : ℕ) < (Nat.sqrt (3 * n) + 1) * (Nat.sqrt (3 * n) + 1) := Nat.lt_succ_sqrt _
    have h1' : (3 * n : ℤ) < ((Nat.sqrt (3 * n) : ℤ) + 1) * ((Nat.sqrt (3 * n) : ℤ) + 1) := by exact_mod_cast h1
    have h0 : (0 : ℤ) ≤ Nat.sqrt (3 * n) := Int.natCast_nonneg _
    generalize (Nat.sqrt (3 * n) : ℤ) = m at ha h1' h0
    rcases lt_or_ge a (-m) with k | k
    · nlinarith
    · have k2 : m + 1 ≤ a := by by_contra k2; exact ha ⟨k, by omega⟩
      nlinarith
  have either : (3 * n : ℤ) < x.1 ^ 2 ∨ (3 * n : ℤ) < x.2 ^ 2 := by
    by_contra k
    push Not at k
    refine h (Finset.mem_product.2 ⟨Finset.mem_Icc.2 ?_, Finset.mem_Icc.2 ?_⟩)
    · by_contra c; exact absurd (big _ c) (not_lt.2 k.1)
    · by_contra c; exact absurd (big _ c) (not_lt.2 k.2)
  have n0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  rcases either with k | k
  · have k' : (3 * n : ℝ) < (x.1 : ℝ) ^ 2 := by exact_mod_cast k
    unfold dist2; nlinarith [sq_nonneg (2 * (x.2 : ℝ) - x.1)]
  · have k' : (3 * n : ℝ) < (x.2 : ℝ) ^ 2 := by exact_mod_cast k
    unfold dist2; nlinarith [sq_nonneg (2 * (x.1 : ℝ) - x.2)]

theorem half_inside {n : ℕ} (hn : 1 ≤ n) : (6 : ℝ) ^ n / 2 ≤ ∑ x ∈ room (Nat.sqrt (3 * n)), walk six n x := by
  have n1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  let R := room (Nat.sqrt (3 * n))
  have a : ∀ x, walk six n x ≤ (if x ∈ R then walk six n x else 0) + walk six n x * dist2 x / (4 * n) := fun x => by
    have w := walk_nonneg (S := six) n x
    split_ifs with h
    · have := dist2_nonneg x
      have : 0 ≤ walk six n x * dist2 x / (4 * n) := by positivity
      linarith
    · have o := outside (n := n) (x := x) h
      rw [zero_add, le_div_iff₀ (by positivity)]
      exact mul_le_mul_of_nonneg_left o w
  have b : HasSum (fun x => if x ∈ R then walk six n x else 0) (∑ x ∈ R, walk six n x) := by
    have k := hasSum_sum_of_ne_finset_zero (s := R) (f := fun x => if x ∈ R then walk six n x else 0) (L := SummationFilter.unconditional _) fun x hx => if_neg hx
    rwa [Finset.sum_congr rfl fun x hx => if_pos hx] at k
  have c := (walk_sum (S := six) n dist2).hasSum.div_const (4 * (n : ℝ))
  have d := hasSum_le a (walk_total (S := six) n) (b.add c)
  rw [spread, six_steps.1] at d
  have e : 2 * (n : ℝ) * 6 ^ n / (4 * n) = 6 ^ n / 2 := by field_simp; ring
  rw [e] at d
  push_cast at d
  show (6 : ℝ) ^ n / 2 ≤ ∑ x ∈ R, walk six n x
  linarith

/-- **How often a walk in the layer comes home.** -/
theorem returns {n : ℕ} (hn : 1 ≤ n) : (36 : ℝ) ^ n / (108 * n) ≤ back six (n + n) := by
  have n1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h := half_inside hn
  let R := room (Nat.sqrt (3 * n))
  have cs : (∑ x ∈ R, walk six n x) ^ 2 ≤ R.card * ∑ x ∈ R, walk six n x ^ 2 := sq_sum_le_card_mul_sum_sq
  have sub : ∑ x ∈ R, walk six n x ^ 2 ≤ back six (n + n) := by
    rw [← meet six_neg]
    have k := (walk_sum (S := six) n (walk six n)).sum_le_tsum R fun x _ => mul_nonneg (walk_nonneg n x) (walk_nonneg n x)
    simpa only [sq] using k
  have card : (R.card : ℝ) ≤ 27 * n := by
    have m2 : Nat.sqrt (3 * n) * Nat.sqrt (3 * n) ≤ 3 * n := Nat.sqrt_le _
    have m1 : 1 ≤ Nat.sqrt (3 * n) := Nat.le_sqrt.2 (by omega)
    have : R.card ≤ 27 * n := by
      show (room (Nat.sqrt (3 * n))).card ≤ 27 * n
      rw [room_card]; nlinarith
    exact_mod_cast this
  have low : ((6 : ℝ) ^ n / 2) ^ 2 ≤ (∑ x ∈ R, walk six n x) ^ 2 := pow_le_pow_left₀ (by positivity) h 2
  have pos : 0 ≤ back six (n + n) := back_nonneg _
  have all : ((6 : ℝ) ^ n / 2) ^ 2 ≤ 27 * n * back six (n + n) :=
    low.trans (cs.trans (mul_le_mul card sub (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)))
  have p36 : ((6 : ℝ) ^ n / 2) ^ 2 = 36 ^ n / 4 := by rw [div_pow, ← pow_mul, mul_comm n 2, pow_mul]; norm_num
  rw [p36] at all
  rw [div_le_iff₀ (by positivity)]
  linarith

/-- **The returns have no finite sum.** -/
theorem never_finite : ¬ Summable fun n : ℕ => back six n / ((six.card : ℕ) : ℝ) ^ (n + 1) := by
  intro h
  have h2 : Summable fun n : ℕ => back six (n + n) / ((six.card : ℕ) : ℝ) ^ (n + n + 1) :=
    h.comp_injective (i := fun n : ℕ => n + n) fun a b k => by have : a + a = b + b := k; omega
  refine Real.not_summable_one_div_natCast ?_
  refine (h2.mul_left 648).of_nonneg_of_le (fun n => by positivity) fun n => ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have := back_nonneg (S := six) (0 + 0)
    simp only [Nat.cast_zero, div_zero]; positivity
  · have n1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have r := returns hn
    rw [six_steps.1]
    have e : ((6 : ℕ) : ℝ) ^ (n + n + 1) = 6 * 36 ^ n := by rw [pow_succ, ← two_mul, pow_mul]; norm_num; ring
    rw [e, mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
    rw [div_le_iff₀ (by positivity)] at r
    nlinarith

/-- **In one layer every attracting defect holds a wave**, at exactly one level above 6; and no other defect does. -/
theorem flat_layer (V : ℝ) : ((∃ E, 6 < E ∧ Bound six V E) ↔ 0 < V) ∧ (0 < V → ∃! E, 6 < E ∧ Bound six V E) := by
  have c : ((six.card : ℕ) : ℝ) = 6 := by rw [six_steps.1]; norm_num
  have a : 0 < V → ∃ E, 6 < E ∧ Bound six V E := fun hV => by
    have h := weakest six_neg (by rw [six_steps.1]; norm_num) never_finite hV
    rwa [c] at h
  refine ⟨⟨fun ⟨E, hE, h⟩ => needs_pull six_neg (by rw [c]; exact hE) h, a⟩, fun hV => ?_⟩
  obtain ⟨E, hE, h⟩ := a hV
  exact ⟨E, ⟨hE, h⟩, fun F ⟨hF, k⟩ => same_level six_neg (by rw [six_steps.1]; norm_num) (by rw [c]; exact hF) (by rw [c]; exact hE) k h⟩

end RH.NightSpace.FlatLayer

#print axioms RH.NightSpace.FlatLayer.weakest
#print axioms RH.NightSpace.FlatLayer.meet
#print axioms RH.NightSpace.FlatLayer.six_steps
#print axioms RH.NightSpace.FlatLayer.spread
#print axioms RH.NightSpace.FlatLayer.returns
#print axioms RH.NightSpace.FlatLayer.never_finite
#print axioms RH.NightSpace.FlatLayer.flat_layer
