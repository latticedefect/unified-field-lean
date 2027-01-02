import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic

/-!
# A defect holds a wave only above a least strength

**In plain words.** A wave hops on a crystal: at each place it adds up its values at the neighbours. Put a defect of strength `V` at one place. Can the defect hold a wave, one whose squares add up, at a level above all the levels of the crystal? Count the walks that come back to where they began. If their number, with each step divided by the number of neighbours, has a finite sum, then the defect needs a least strength, and the least strength is read from that sum. Nothing here asks what the crystal is: any commutative group of places, any finite set of steps that holds each step's reverse.

* `hop S u`: the sum over the neighbours. `Bound S V E`: a wave `u ≠ 0` with `Σ u² < ∞` and `hop S u + V δ₀ u = E u`. `back S n`: the number of walks of `n` steps that come back.
* **`bound_iff`**: for `E` above the number `N` of steps: `Bound S V E` exactly when `V · Σ back n / E^(n+1) = 1`.
* **`hardy`**: a positive function `h` with `hop S h ≤ N h` everywhere, and `hop S h ≤ (N − ε) h` at the defect, bounds what hopping can gain: `Σ u · hop u ≤ N Σ u² − ε u(0)²`. **`too_weak`**: so a defect with `V ≤ ε` holds nothing.
* **`comes_home`**: with such an `h`, `ε > 0`, the sum `Σ back n / N^(n+1)` is finite.
* **`least`**: then there is a bound wave above `N` exactly when `V > strength S = 1 / Σ back n / N^(n+1)`, and **`one_level`**: it has one level only. **`strength_bounds`**: `ε ≤ strength S < N`.

**What it teaches.** The least strength of a defect and whether a random walk comes home for certain are one number. No Fourier integral is needed: one function that hopping makes smaller is enough.

**What it is not.** The value of `strength S` is not computed. That it is `1/∫ dk/(N − λ(k))` is classical (Watson, Koster and Slater) and not proved here. Waves below the crystal's levels (`V < 0`) are not treated. On the tree of a prime the same law is `RH.TreeTrapping.bound_state_iff_green`.

**Triviality check.** On the line and in the plane no such `h` exists, and every `V > 0` holds a wave (classical, not proved here); the hypothesis is what the third dimension gives (`RH.NightSpace.CrystalDefect`).
-/

set_option autoImplicit false

noncomputable section

namespace RH.NightSpace.DefectLevel

open scoped BigOperators Topology
open Filter Set

variable {G : Type*} [AddCommGroup G] [DecidableEq G] {S : Finset G}

/-- The sum over the neighbours. -/
def hop (S : Finset G) (u : G → ℝ) (x : G) : ℝ := ∑ s ∈ S, u (x + s)

/-- **A wave held by the defect** of strength `V` at the place 0, at the level `E`. -/
def Bound (S : Finset G) (V E : ℝ) : Prop :=
  ∃ u : G → ℝ, u ≠ 0 ∧ (Summable fun x => u x ^ 2) ∧ ∀ x, hop S u x + (if x = 0 then V * u 0 else 0) = E * u x

/-- The number of walks of `n` steps from 0 to `x`. -/
def walk (S : Finset G) : ℕ → G → ℝ
  | 0 => fun x => if x = 0 then 1 else 0
  | n + 1 => hop S (walk S n)

/-- The number of walks of `n` steps that come back. -/
def back (S : Finset G) (n : ℕ) : ℝ := walk S n 0

theorem walk_nonneg (n : ℕ) (x : G) : 0 ≤ walk S n x := by
  induction n generalizing x with
  | zero => simp only [walk]; split_ifs <;> norm_num
  | succ n ih => exact Finset.sum_nonneg fun s _ => ih _

theorem back_nonneg (n : ℕ) : 0 ≤ back S n := walk_nonneg n 0

omit [DecidableEq G] in
theorem shift_sum {f : G → ℝ} (h : Summable f) (s : G) : Summable fun x => f (x + s) := h.comp_injective (add_left_injective s)

omit [DecidableEq G] in
theorem shift_total (f : G → ℝ) (s : G) : ∑' x, f (x + s) = ∑' x, f x := (Equiv.addRight s).tsum_eq f

/-- All walks of `n` steps together. -/
theorem walk_total (n : ℕ) : HasSum (walk S n) ((S.card : ℝ) ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact hasSum_ite_eq (0 : G) (1 : ℝ)
  | succ n ih =>
    have h : HasSum (fun x => ∑ s ∈ S, walk S n (x + s)) (∑ _s ∈ S, (S.card : ℝ) ^ n) :=
      hasSum_sum fun s _ => (Equiv.addRight s).hasSum_iff.2 ih
    rw [Finset.sum_const, nsmul_eq_mul] at h
    rw [pow_succ, mul_comm]; exact h

theorem walk_le (n : ℕ) (x : G) : walk S n x ≤ (S.card : ℝ) ^ n := by
  rw [← (walk_total n).tsum_eq]
  exact (walk_total n).summable.le_tsum x fun y _ => walk_nonneg n y

/-! ## The wave round the defect -/

variable {E : ℝ}

omit [AddCommGroup G] [DecidableEq G] in
theorem geometric (hE : (S.card : ℝ) < E) : Summable fun n : ℕ => (S.card : ℝ) ^ n / E ^ (n + 1) := by
  have h0 : (0 : ℝ) ≤ S.card := Nat.cast_nonneg _
  have hp : 0 < E := h0.trans_lt hE
  have g := (summable_geometric_of_lt_one (div_nonneg h0 hp.le) ((div_lt_one hp).2 hE)).mul_right (1 / E)
  refine g.congr fun n => ?_
  rw [div_pow, pow_succ]; field_simp

/-- The wave that a push at 0 makes, at the level `E`. -/
def green (S : Finset G) (E : ℝ) (x : G) : ℝ := ∑' n : ℕ, walk S n x / E ^ (n + 1)

theorem green_terms (hE : (S.card : ℝ) < E) (x : G) : Summable fun n : ℕ => walk S n x / E ^ (n + 1) := by
  have hp : 0 < E := (Nat.cast_nonneg _).trans_lt hE
  exact (geometric hE).of_nonneg_of_le (fun n => div_nonneg (walk_nonneg n x) (by positivity)) fun n => div_le_div_of_nonneg_right (walk_le n x) (by positivity)

theorem green_nonneg (hE : (S.card : ℝ) < E) (x : G) : 0 ≤ green S E x := by
  have hp : 0 < E := (Nat.cast_nonneg _).trans_lt hE
  exact tsum_nonneg fun n => div_nonneg (walk_nonneg n x) (by positivity)

theorem green_pos (hE : (S.card : ℝ) < E) : 0 < green S E 0 := by
  have hp : 0 < E := (Nat.cast_nonneg _).trans_lt hE
  refine lt_of_lt_of_le ?_ ((green_terms hE 0).le_tsum 0 fun n _ => div_nonneg (walk_nonneg n 0) (by positivity))
  simp [walk, hp]

/-- **The push**: `E g − hop g` is 1 at the place 0 and zero elsewhere. -/
theorem green_push (hE : (S.card : ℝ) < E) (x : G) : E * green S E x - hop S (green S E) x = if x = 0 then 1 else 0 := by
  have hp : 0 < E := (Nat.cast_nonneg _).trans_lt hE
  have a : hop S (green S E) x = ∑' n : ℕ, walk S (n + 1) x / E ^ (n + 1) := by
    rw [hop]
    simp only [green]
    rw [← Summable.tsum_finsetSum fun s _ => green_terms hE (x + s)]
    exact tsum_congr fun n => by rw [walk, hop, Finset.sum_div]
  have b : E * green S E x = ∑' n : ℕ, walk S n x / E ^ n := by
    rw [green, ← tsum_mul_left]
    exact tsum_congr fun n => by rw [pow_succ]; field_simp
  have c : Summable fun n : ℕ => walk S n x / E ^ n := by
    refine ((green_terms hE x).mul_left E).congr fun n => ?_
    rw [pow_succ]; field_simp
  rw [a, b, c.tsum_eq_zero_add]
  simp [walk]

omit [AddCommGroup G] [DecidableEq G] in
/-- A double sum of positive terms can be taken in the other order. -/
theorem other_order {w : ℕ → G → ℝ} {c e : ℕ → ℝ} (w0 : ∀ n x, 0 ≤ w n x) (hw : ∀ n, HasSum (w n) (c n)) (e0 : ∀ n, 0 < e n) (hs : Summable fun n => c n / e n) :
    Summable fun x => ∑' n, w n x / e n := by
  have f0 : (0 : ℕ × G → ℝ) ≤ fun q => w q.1 q.2 / e q.1 := fun q => div_nonneg (w0 q.1 q.2) (e0 q.1).le
  have h : Summable fun q : ℕ × G => w q.1 q.2 / e q.1 := by
    refine (summable_prod_of_nonneg f0).2 ⟨fun n => (hw n).summable.div_const (e n), ?_⟩
    refine hs.congr fun n => ?_
    show c n / e n = ∑' y, w n y / e n
    rw [tsum_div_const, (hw n).tsum_eq]
  have k : Summable fun q : G × ℕ => w q.2 q.1 / e q.2 := h.prod_symm
  exact k.prod

theorem green_sum (hE : (S.card : ℝ) < E) : Summable (green S E) := by
  have hp : 0 < E := (Nat.cast_nonneg _).trans_lt hE
  exact other_order (w := walk S) (c := fun n => (S.card : ℝ) ^ n) (e := fun n => E ^ (n + 1)) walk_nonneg walk_total (fun n => pow_pos hp _) (geometric hE)

omit [AddCommGroup G] [DecidableEq G] in
theorem square_of_sum {f : G → ℝ} (h0 : ∀ x, 0 ≤ f x) (h : Summable f) : Summable fun x => f x ^ 2 := by
  refine (h.mul_left (∑' y, f y)).of_nonneg_of_le (fun x => sq_nonneg _) fun x => ?_
  rw [sq]; exact mul_le_mul_of_nonneg_right (h.le_tsum x fun y _ => h0 y) (h0 x)

theorem green_square (hE : (S.card : ℝ) < E) : Summable fun x => green S E x ^ 2 := square_of_sum (green_nonneg hE) (green_sum hE)

/-! ## Sums of products -/

omit [AddCommGroup G] [DecidableEq G] in
theorem product_sum {u v : G → ℝ} (hu : Summable fun x => u x ^ 2) (hv : Summable fun x => v x ^ 2) : Summable fun x => u x * v x := by
  refine Summable.of_norm_bounded (hu.add hv) fun x => ?_
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> nlinarith [sq_nonneg (u x + v x), sq_nonneg (u x - v x), sq_nonneg (u x), sq_nonneg (v x)]

omit [DecidableEq G] in
theorem shift_square {u : G → ℝ} (hu : Summable fun x => u x ^ 2) (s : G) : Summable fun x => u (x + s) ^ 2 :=
  shift_sum (f := fun x => u x ^ 2) hu s

omit [DecidableEq G] in
theorem hop_product {u v : G → ℝ} (hu : Summable fun x => u x ^ 2) (hv : Summable fun x => v x ^ 2) :
    HasSum (fun x => hop S u x * v x) (∑ s ∈ S, ∑' x, u (x + s) * v x) := by
  have h : HasSum (fun x => ∑ s ∈ S, u (x + s) * v x) (∑ s ∈ S, ∑' x, u (x + s) * v x) :=
    hasSum_sum fun s _ => (product_sum (shift_square hu s) hv).hasSum
  simpa only [hop, Finset.sum_mul] using h

omit [DecidableEq G] in
theorem over_neg (hS : ∀ s ∈ S, -s ∈ S) (F : G → ℝ) : ∑ s ∈ S, F (-s) = ∑ s ∈ S, F s :=
  Finset.sum_nbij' (fun s => -s) (fun s => -s) hS hS (fun _ _ => neg_neg _) (fun _ _ => neg_neg _) fun _ _ => rfl

omit [DecidableEq G] in
/-- Hopping can be read from either side. -/
theorem hop_swap (hS : ∀ s ∈ S, -s ∈ S) {u v : G → ℝ} (hu : Summable fun x => u x ^ 2) (hv : Summable fun x => v x ^ 2) :
    ∑' x, hop S u x * v x = ∑' x, hop S v x * u x := by
  rw [(hop_product hu hv).tsum_eq, (hop_product hv hu).tsum_eq, ← over_neg hS]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← shift_total (fun x => u (x + -s) * v x) s]
  exact tsum_congr fun x => by simp [mul_comm]

/-! ## What hopping can gain -/

/-- **Hardy's inequality on a crystal.** -/
theorem hardy (hS : ∀ s ∈ S, -s ∈ S) {h : G → ℝ} (h0 : ∀ x, 0 < h x) (less : ∀ x, hop S h x ≤ S.card * h x) {ε : ℝ} (here : hop S h 0 ≤ (S.card - ε) * h 0)
    {u : G → ℝ} (hu : Summable fun x => u x ^ 2) : ∑' x, hop S u x * u x ≤ S.card * ∑' x, u x ^ 2 - ε * u 0 ^ 2 := by
  have small : ∀ s ∈ S, ∀ x, h (x + s) / h x ≤ S.card := fun s hs x => by
    rw [div_le_iff₀ (h0 x)]
    exact (Finset.single_le_sum (f := fun s => h (x + s)) (fun s _ => (h0 _).le) hs).trans (less x)
  have sm : ∀ s ∈ S, Summable fun x => u x ^ 2 * (h (x + s) / h x) := fun s hs =>
    (hu.mul_right (S.card : ℝ)).of_nonneg_of_le (fun x => mul_nonneg (sq_nonneg _) (div_pos (h0 _) (h0 _)).le) fun x => mul_le_mul_of_nonneg_left (small s hs x) (sq_nonneg _)
  let F : G → ℝ := fun s => ∑' x, u x ^ 2 * (h (x + s) / h x)
  have one : ∀ s ∈ S, 2 * ∑' x, u (x + s) * u x ≤ F s + F (-s) := fun s hs => by
    have sh : Summable fun x => u (x + s) ^ 2 * (h (x + s + -s) / h (x + s)) :=
      shift_sum (f := fun x => u x ^ 2 * (h (x + -s) / h x)) (sm (-s) (hS s hs)) s
    have e : F (-s) = ∑' x, u (x + s) ^ 2 * (h (x + s + -s) / h (x + s)) := (shift_total (fun x => u x ^ 2 * (h (x + -s) / h x)) s).symm
    rw [e, ← tsum_mul_left, ← (sm s hs).tsum_add sh]
    refine ((product_sum (shift_square hu s) hu).mul_left 2).tsum_le_tsum (fun x => ?_) ((sm s hs).add sh)
    rw [add_neg_cancel_right]
    have a := h0 x
    have b := h0 (x + s)
    have k : u x ^ 2 * (h (x + s) / h x) + u (x + s) ^ 2 * (h x / h (x + s)) - 2 * (u (x + s) * u x) = (u x * h (x + s) - u (x + s) * h x) ^ 2 / (h x * h (x + s)) := by
      field_simp; ring
    have : 0 ≤ (u x * h (x + s) - u (x + s) * h x) ^ 2 / (h x * h (x + s)) := by positivity
    linarith
  have two : ∑' x, hop S u x * u x ≤ ∑ s ∈ S, F s := by
    rw [(hop_product hu hu).tsum_eq]
    have t := Finset.sum_le_sum one
    rw [← Finset.mul_sum, Finset.sum_add_distrib, over_neg hS F] at t
    linarith
  have three : HasSum (fun x => ∑ s ∈ S, u x ^ 2 * (h (x + s) / h x)) (∑ s ∈ S, F s) := hasSum_sum fun s hs => (sm s hs).hasSum
  have four : HasSum (fun x => S.card * u x ^ 2 - if x = 0 then ε * u 0 ^ 2 else 0) (S.card * ∑' x, u x ^ 2 - ε * u 0 ^ 2) :=
    (hu.hasSum.mul_left _).sub (hasSum_ite_eq (0 : G) (ε * u 0 ^ 2))
  refine two.trans (hasSum_le (fun x => ?_) three four)
  have r : ∑ s ∈ S, u x ^ 2 * (h (x + s) / h x) = u x ^ 2 * (hop S h x / h x) := by rw [← Finset.mul_sum, hop, Finset.sum_div]
  rw [r]
  split_ifs with hx
  · subst hx
    have : hop S h 0 / h 0 ≤ S.card - ε := (div_le_iff₀ (h0 0)).2 here
    nlinarith [sq_nonneg (u 0)]
  · have : hop S h x / h x ≤ S.card := (div_le_iff₀ (h0 x)).2 (less x)
    nlinarith [sq_nonneg (u x)]

omit [AddCommGroup G] [DecidableEq G] in
theorem total_pos {u : G → ℝ} (hu : Summable fun x => u x ^ 2) (h : u ≠ 0) : 0 < ∑' x, u x ^ 2 := by
  obtain ⟨x, hx⟩ := Function.ne_iff.1 h
  exact hu.tsum_pos (fun _ => sq_nonneg _) x (by have : u x ≠ 0 := hx; positivity)

theorem energy {V : ℝ} {u : G → ℝ} (hu : Summable fun x => u x ^ 2) (eq : ∀ x, hop S u x + (if x = 0 then V * u 0 else 0) = E * u x) :
    ∑' x, hop S u x * u x = E * ∑' x, u x ^ 2 - V * u 0 ^ 2 := by
  have a : HasSum (fun x => E * u x ^ 2 - if x = 0 then V * u 0 ^ 2 else 0) (E * ∑' x, u x ^ 2 - V * u 0 ^ 2) :=
    (hu.hasSum.mul_left _).sub (hasSum_ite_eq (0 : G) (V * u 0 ^ 2))
  rw [← a.tsum_eq]
  refine tsum_congr fun x => ?_
  have := eq x
  split_ifs at this ⊢ with hx
  · subst hx; linear_combination u 0 * this
  · linear_combination u x * this

/-- **A defect that is too weak holds nothing.** -/
theorem too_weak (hS : ∀ s ∈ S, -s ∈ S) {h : G → ℝ} (h0 : ∀ x, 0 < h x) (less : ∀ x, hop S h x ≤ S.card * h x) {ε : ℝ} (here : hop S h 0 ≤ (S.card - ε) * h 0)
    {V : ℝ} (hE : (S.card : ℝ) < E) (hB : Bound S V E) : ε < V := by
  obtain ⟨u, hu, hs, eq⟩ := hB
  have a := hardy hS h0 less here hs
  rw [energy hs eq] at a
  have p := mul_pos (sub_pos.2 hE) (total_pos hs hu)
  by_contra c
  nlinarith [mul_nonneg (sub_nonneg.2 (not_lt.1 c)) (sq_nonneg (u 0))]

/-- A held wave is not zero at the defect. -/
theorem seen_at_defect (hS : ∀ s ∈ S, -s ∈ S) {V : ℝ} (hE : (S.card : ℝ) < E) {u : G → ℝ} (hu : u ≠ 0) (hs : Summable fun x => u x ^ 2)
    (eq : ∀ x, hop S u x + (if x = 0 then V * u 0 else 0) = E * u x) : u 0 ≠ 0 := by
  intro z
  have a := hardy hS (h := fun _ => 1) (fun _ => one_pos) (fun x => by simp [hop]) (ε := 0) (by simp [hop]) hs
  rw [energy hs eq, z] at a
  have p := mul_pos (sub_pos.2 hE) (total_pos hs hu)
  nlinarith

/-- **The level of a held wave.** -/
theorem bound_iff (hS : ∀ s ∈ S, -s ∈ S) {V : ℝ} (hE : (S.card : ℝ) < E) : Bound S V E ↔ V * green S E 0 = 1 := by
  constructor
  · rintro ⟨u, hu, hs, eq⟩
    have hg := green_square hE
    have a : HasSum (fun x : G => if x = 0 then V * u 0 * green S E 0 else 0) (V * u 0 * green S E 0) := hasSum_ite_eq (0 : G) _
    have b : HasSum (fun x : G => if x = 0 then u 0 else 0) (u 0) := hasSum_ite_eq (0 : G) _
    have c : ∑' x, (E * (u x * green S E x) - hop S u x * green S E x) = V * u 0 * green S E 0 := by
      rw [← a.tsum_eq]
      refine tsum_congr fun x => ?_
      have := eq x
      split_ifs at this ⊢ with hx
      · subst hx; linear_combination -green S E 0 * this
      · linear_combination -green S E x * this
    have d : ∑' x, (E * (u x * green S E x) - hop S (green S E) x * u x) = u 0 := by
      refine Eq.trans (tsum_congr fun x => ?_) b.tsum_eq
      have := green_push hE x
      split_ifs at this ⊢ with hx
      · subst hx; linear_combination u 0 * this
      · linear_combination u x * this
    have m := (product_sum hs hg).mul_left E
    rw [m.tsum_sub (hop_product hs hg).summable] at c
    rw [m.tsum_sub (hop_product hg hs).summable, ← hop_swap hS hs hg, c] at d
    exact mul_left_cancel₀ (seen_at_defect hS hE hu hs eq) (by linear_combination d)
  · intro h
    refine ⟨green S E, fun z => (green_pos hE).ne' (congrFun z 0), green_square hE, fun x => ?_⟩
    have := green_push hE x
    rw [h]
    split_ifs at this ⊢ <;> linarith

/-! ## The least strength -/

/-- The sum of the walks that come back, each step divided by the number of neighbours. -/
def home (S : Finset G) : ℝ := ∑' n : ℕ, back S n / (S.card : ℝ) ^ (n + 1)

/-- **The least strength.** -/
def strength (S : Finset G) : ℝ := 1 / home S

section Least

variable (hS : ∀ s ∈ S, -s ∈ S) {h : G → ℝ} (h0 : ∀ x, 0 < h x) (less : ∀ x, hop S h x ≤ S.card * h x) {ε : ℝ} (hε : 0 < ε) (here : hop S h 0 ≤ (S.card - ε) * h 0)
include hS h0 less hε here

theorem green_bound (hE : (S.card : ℝ) < E) : green S E 0 < 1 / ε := by
  have g := green_pos hE
  have b : Bound S (1 / green S E 0) E := (bound_iff hS hE).2 (one_div_mul_cancel g.ne')
  have := too_weak hS h0 less here hE b
  rw [lt_div_iff₀ g] at this
  rw [lt_div_iff₀ hε]; linarith

theorem partial_bound (hN : 0 < S.card) (K : ℕ) : ∑ n ∈ Finset.range K, back S n / (S.card : ℝ) ^ (n + 1) ≤ 1 / ε := by
  have hN' : (0 : ℝ) < S.card := Nat.cast_pos.2 hN
  have c : Tendsto (fun E : ℝ => ∑ n ∈ Finset.range K, back S n / E ^ (n + 1)) (𝓝[>] (S.card : ℝ)) (𝓝 (∑ n ∈ Finset.range K, back S n / (S.card : ℝ) ^ (n + 1))) := by
    refine Tendsto.mono_left ?_ nhdsWithin_le_nhds
    exact tendsto_finsetSum _ fun n _ => tendsto_const_nhds.div ((continuous_pow (n + 1)).tendsto _) (by positivity)
  refine le_of_tendsto c ?_
  filter_upwards [self_mem_nhdsWithin] with E hE
  have hE' : (S.card : ℝ) < E := hE
  have hp := hN'.trans hE'
  exact ((green_terms hE' 0).sum_le_tsum _ fun n _ => div_nonneg (walk_nonneg n 0) (by positivity)).trans (green_bound hS h0 less hε here hE').le

/-- **The walks that come back have a finite sum.** -/
theorem comes_home (hN : 0 < S.card) : Summable fun n : ℕ => back S n / (S.card : ℝ) ^ (n + 1) :=
  summable_of_sum_range_le (fun n => div_nonneg (back_nonneg n) (by positivity)) (partial_bound hS h0 less hε here hN)

theorem home_le (hN : 0 < S.card) : home S ≤ 1 / ε :=
  Real.tsum_le_of_sum_range_le (fun n => div_nonneg (back_nonneg n) (by positivity)) (partial_bound hS h0 less hε here hN)

omit hS h0 less hε here in
theorem back_two (hS : ∀ s ∈ S, -s ∈ S) (hN : 0 < S.card) : 1 ≤ back S 2 := by
  obtain ⟨s, hs⟩ := Finset.card_pos.1 hN
  have a : walk S 1 (0 + s) ≤ back S 2 := Finset.single_le_sum (f := fun s => walk S 1 (0 + s)) (fun t _ => walk_nonneg 1 _) hs
  have b : walk S 0 (0 + s + -s) ≤ walk S 1 (0 + s) := Finset.single_le_sum (f := fun t => walk S 0 (0 + s + t)) (fun t _ => walk_nonneg 0 _) (hS s hs)
  have c : walk S 0 (0 + s + -s) = 1 := by simp [walk]
  linarith

theorem home_gt (hN : 0 < S.card) : 1 / (S.card : ℝ) < home S := by
  have hN' : (0 : ℝ) < S.card := Nat.cast_pos.2 hN
  have a := (comes_home hS h0 less hε here hN).sum_le_tsum (Finset.range 3) fun n _ => div_nonneg (back_nonneg n) (by positivity)
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at a
  have b0 : back S 0 = 1 := by simp [back, walk]
  have b1 : 0 ≤ back S 1 / (S.card : ℝ) ^ (1 + 1) := div_nonneg (back_nonneg 1) (by positivity)
  have b2 : 0 < back S 2 / (S.card : ℝ) ^ (2 + 1) := div_pos (one_pos.trans_le (back_two hS hN)) (by positivity)
  rw [b0, zero_add, pow_one] at a
  have : home S = ∑' n : ℕ, back S n / (S.card : ℝ) ^ (n + 1) := rfl
  linarith

theorem strength_bounds (hN : 0 < S.card) : ε ≤ strength S ∧ strength S < S.card := by
  have hN' : (0 : ℝ) < S.card := Nat.cast_pos.2 hN
  have a := home_le hS h0 less hε here hN
  have b := home_gt hS h0 less hε here hN
  have p : 0 < home S := (by positivity : 0 < 1 / (S.card : ℝ)).trans b
  rw [strength]
  constructor
  · rw [le_div_iff₀ p]; rw [le_div_iff₀ hε] at a; linarith
  · rw [div_lt_iff₀ p]; rw [div_lt_iff₀ hN'] at b; linarith

theorem green_lt_home (hN : 0 < S.card) (hE : (S.card : ℝ) < E) : green S E 0 < home S := by
  have hN' : (0 : ℝ) < S.card := Nat.cast_pos.2 hN
  refine (green_terms hE 0).tsum_lt_tsum (i := 0) (fun n => ?_) ?_ (comes_home hS h0 less hε here hN)
  · exact div_le_div_of_nonneg_left (walk_nonneg n 0) (by positivity) (pow_le_pow_left₀ hN'.le hE.le _)
  · simp only [back, walk, if_true, zero_add, pow_one]
    exact one_div_lt_one_div_of_lt hN' hE

omit hS h0 less hε here in
theorem green_falls (hN : 0 < S.card) {E F : ℝ} (hE : (S.card : ℝ) < E) (hF : E < F) : green S F 0 < green S E 0 := by
  have hp : (0 : ℝ) < E := (Nat.cast_pos.2 hN).trans hE
  refine (green_terms (hE.trans hF) 0).tsum_lt_tsum (i := 0) (fun n => ?_) ?_ (green_terms hE 0)
  · exact div_le_div_of_nonneg_left (walk_nonneg n 0) (by positivity) (pow_le_pow_left₀ hp.le hF.le _)
  · simp only [walk, if_true, zero_add, pow_one]
    exact one_div_lt_one_div_of_lt hp hF

omit hS h0 less hε here in
theorem green_far (hE : (S.card : ℝ) < E) : green S E 0 ≤ 1 / (E - S.card) := by
  have h0 : (0 : ℝ) ≤ S.card := Nat.cast_nonneg _
  have hp : 0 < E := h0.trans_lt hE
  have g := ((hasSum_geometric_of_lt_one (div_nonneg h0 hp.le) ((div_lt_one hp).2 hE)).mul_right (1 / E))
  have e : (1 - (S.card : ℝ) / E)⁻¹ * (1 / E) = 1 / (E - S.card) := by
    have : E - S.card ≠ 0 := (sub_pos.2 hE).ne'
    field_simp
  rw [e] at g
  refine hasSum_le (fun n => ?_) (green_terms hE 0).hasSum g
  rw [div_pow, div_mul_div_comm, mul_one, ← pow_succ]
  exact div_le_div_of_nonneg_right (walk_le n 0) (by positivity)

/-- **The least strength of a defect.** There is a held wave above the crystal's levels exactly when the defect is stronger than `strength S`. -/
theorem least (hN : 0 < S.card) (V : ℝ) : (∃ E, (S.card : ℝ) < E ∧ Bound S V E) ↔ strength S < V := by
  have hN' : (0 : ℝ) < S.card := Nat.cast_pos.2 hN
  have b := home_gt hS h0 less hε here hN
  have p : 0 < home S := (by positivity : 0 < 1 / (S.card : ℝ)).trans b
  constructor
  · rintro ⟨E, hE, hB⟩
    have g := green_pos hE
    have l := green_lt_home hS h0 less hε here hN hE
    have v := (bound_iff hS hE).1 hB
    have hV : 0 < V := pos_of_mul_pos_left (by rw [v]; exact one_pos) g.le
    rw [strength, div_lt_iff₀ p, ← v]
    exact mul_lt_mul_of_pos_left l hV
  · intro hV
    have v0 : 0 < V := (one_div_pos.2 p).trans hV
    have v1 : 1 / V < home S := by
      rw [strength, div_lt_iff₀ p] at hV
      rw [div_lt_iff₀ v0]; linarith
    let f : ℝ → ℝ := fun E => ∑' n : ℕ, back S n / E ^ (n + 1)
    have hc : ContinuousOn f (Icc (S.card : ℝ) (S.card + V)) := by
      refine continuousOn_tsum (u := fun n : ℕ => back S n / (S.card : ℝ) ^ (n + 1)) (fun n => ?_) (comes_home hS h0 less hε here hN) fun n E hE => ?_
      · exact continuousOn_const.div (continuousOn_pow _) fun E hE => pow_ne_zero _ (hN'.trans_le hE.1).ne'
      · have : 0 < E := hN'.trans_le hE.1
        rw [Real.norm_of_nonneg (div_nonneg (back_nonneg n) (pow_pos this _).le)]
        exact div_le_div_of_nonneg_left (walk_nonneg n 0) (by positivity) (pow_le_pow_left₀ hN'.le hE.1 _)
    have top : f (S.card + V) ≤ 1 / V := by
      have := green_far (S := S) (E := S.card + V) (by linarith)
      rwa [add_sub_cancel_left] at this
    obtain ⟨E, hE, he⟩ := intermediate_value_Icc' (by linarith : (S.card : ℝ) ≤ S.card + V) hc ⟨top, v1.le⟩
    have ne : (S.card : ℝ) ≠ E := fun k => by
      rw [← k] at he
      exact v1.ne he.symm
    have lt := lt_of_le_of_ne hE.1 ne
    refine ⟨E, lt, (bound_iff hS lt).2 ?_⟩
    have : green S E 0 = 1 / V := he
    rw [this, mul_one_div_cancel v0.ne']

/-- **A defect above the least strength holds a wave at one level only.** -/
theorem one_level (hN : 0 < S.card) {V : ℝ} (hV : strength S < V) : ∃! E, (S.card : ℝ) < E ∧ Bound S V E := by
  obtain ⟨E, hE, hB⟩ := (least hS h0 less hε here hN V).2 hV
  refine ⟨E, ⟨hE, hB⟩, fun F ⟨hF, hB'⟩ => ?_⟩
  have a := (bound_iff hS hE).1 hB
  have b := (bound_iff hS hF).1 hB'
  have v : V ≠ 0 := fun z => by rw [z, zero_mul] at a; exact zero_ne_one a
  have e : green S E 0 = green S F 0 := mul_left_cancel₀ v (a.trans b.symm)
  rcases lt_trichotomy F E with h | h | h
  · exact absurd e (green_falls hN hF h).ne
  · exact h
  · exact absurd e (green_falls hN hE h).ne'

end Least

end RH.NightSpace.DefectLevel

#print axioms RH.NightSpace.DefectLevel.green_push
#print axioms RH.NightSpace.DefectLevel.hardy
#print axioms RH.NightSpace.DefectLevel.too_weak
#print axioms RH.NightSpace.DefectLevel.bound_iff
#print axioms RH.NightSpace.DefectLevel.comes_home
#print axioms RH.NightSpace.DefectLevel.strength_bounds
#print axioms RH.NightSpace.DefectLevel.least
#print axioms RH.NightSpace.DefectLevel.one_level
