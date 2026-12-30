import Vendor.Whole.Dec29.FractalFabric.Tame

/-!
# Taking steps together: a block never makes a field dearer

Tom, 2026-12-29: "Reach π² / Try to prove the cheapest clog tends to π² as the block thickens".

A circle of `2L` places is cut into `2K` arcs of nearly one length; the cut repeats after half the circle. The links along an arc are taken together.

* `run_run`: the two ways round a rectangle differ by at most the sum of the curls of its faces.
* `cut_step`, `cut_half`: the ends of the arcs, one step on and half the circle on.
* `arc_sign`: a sign that sits at one place of the half circle sits on one arc of the coarse half circle.
* **`rect_split`**: the square of a rectangle, split between a cube and the rest: the rest with its full weight, the cube with the few faces that fit in it.
-/

set_option autoImplicit false

noncomputable section

namespace RH.ClogLimit

open Finset

/-! ## Lines and rectangles -/

section run

variable {A : Type*} [AddCommGroup A] (e : Fin 4 → A) (U : A → Fin 4 → Q)

/-- The product of `n` links in a row. -/
def run (μ : Fin 4) : ℕ → A → Q
  | 0, _ => 1
  | n + 1, x => U x μ * run μ n (x + e μ)

variable {U} (hU : ∀ x μ, ‖U x μ‖ = 1)
include hU

lemma run_unit (μ : Fin 4) (n : ℕ) (x : A) : ‖run e U μ n x‖ = 1 := by
  induction n generalizing x with
  | zero => simp [run]
  | succ n ih => rw [run, norm_mul, hU, ih, one_mul]

lemma run_link (μ ν : Fin 4) (a : ℕ) (x : A) : ‖run e U μ a x * U (x + a • e μ) ν - U x ν * run e U μ a (x + e ν)‖ ≤ ∑ i ∈ range a, ‖curl e U μ ν (x + i • e μ)‖ := by
  induction a generalizing x with
  | zero => simp [run]
  | succ a ih =>
    have h : run e U μ (a + 1) x * U (x + (a + 1) • e μ) ν - U x ν * run e U μ (a + 1) (x + e ν) =
        U x μ * (run e U μ a (x + e μ) * U (x + e μ + a • e μ) ν - U (x + e μ) ν * run e U μ a (x + e μ + e ν)) + curl e U μ ν x * run e U μ a (x + e μ + e ν) := by
      unfold curl
      rw [run, run, show x + (a + 1) • e μ = x + e μ + a • e μ by rw [succ_nsmul]; abel, show x + e ν + e μ = x + e μ + e ν by abel]
      noncomm_ring
    rw [h, sum_range_succ']
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul, hU, one_mul]
      refine (ih (x + e μ)).trans_eq (sum_congr rfl fun i _ => ?_)
      rw [succ_nsmul]; congr 2; abel
    · rw [norm_mul, run_unit e hU, mul_one, zero_smul, add_zero]

/-- **The two ways round a rectangle.** -/
theorem run_run (μ ν : Fin 4) (a b : ℕ) (x : A) : ‖run e U μ a x * run e U ν b (x + a • e μ) - run e U ν b x * run e U μ a (x + b • e ν)‖ ≤
    ∑ j ∈ range b, ∑ i ∈ range a, ‖curl e U μ ν (x + j • e ν + i • e μ)‖ := by
  induction b generalizing x with
  | zero => simp [run]
  | succ b ih =>
    have h : run e U μ a x * run e U ν (b + 1) (x + a • e μ) - run e U ν (b + 1) x * run e U μ a (x + (b + 1) • e ν) =
        U x ν * (run e U μ a (x + e ν) * run e U ν b (x + e ν + a • e μ) - run e U ν b (x + e ν) * run e U μ a (x + e ν + b • e ν)) +
          (run e U μ a x * U (x + a • e μ) ν - U x ν * run e U μ a (x + e ν)) * run e U ν b (x + e ν + a • e μ) := by
      rw [run, run, show x + (b + 1) • e ν = x + e ν + b • e ν by rw [succ_nsmul]; abel, show x + a • e μ + e ν = x + e ν + a • e μ by abel]
      noncomm_ring
    rw [h, sum_range_succ']
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul, hU, one_mul]
      refine (ih (x + e ν)).trans_eq (sum_congr rfl fun j _ => sum_congr rfl fun i _ => ?_)
      rw [succ_nsmul]; congr 2; abel
    · rw [norm_mul, run_unit e hU, mul_one]
      refine (run_link e hU μ ν a x).trans_eq (sum_congr rfl fun i _ => ?_)
      rw [zero_smul, add_zero]

end run

/-! ## The square of a sum over a rectangle -/

/-- **The square of a sum, split between a part `B` and the rest.** -/
theorem rect_split {ι : Type*} (s : Finset ι) (f : ι → ℝ) (h0 : ∀ i, 0 ≤ f i) (B : ι → Prop) [DecidablePred B] {κ N : ℝ} (hκ : 0 < κ) (hN : ((s.filter B).card : ℝ) ≤ N) :
    (∑ i ∈ s, f i) ^ 2 ≤ (1 + κ) * ((s.card : ℝ) * ∑ i ∈ s, (if B i then 0 else f i ^ 2)) + (1 + 1 / κ) * (N * ∑ i ∈ s, (if B i then f i ^ 2 else 0)) := by
  have h1 : ∑ i ∈ s, f i = ∑ i ∈ s.filter (fun i => ¬ B i), f i + ∑ i ∈ s.filter B, f i := by rw [add_comm]; exact (sum_filter_add_sum_filter_not s B f).symm
  set P := ∑ i ∈ s.filter (fun i => ¬ B i), f i with hP
  set T := ∑ i ∈ s.filter B, f i with hT
  have hP2 : P ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, (if B i then 0 else f i ^ 2) := by
    refine (sq_sum_le_card_mul_sum_sq (s := s.filter fun i => ¬ B i) (f := f)).trans ?_
    have e1 : ∑ i ∈ s.filter (fun i => ¬ B i), f i ^ 2 = ∑ i ∈ s, (if B i then 0 else f i ^ 2) := by
      rw [sum_filter]; exact sum_congr rfl fun i _ => by by_cases h : B i <;> simp [h]
    rw [e1]
    refine mul_le_mul_of_nonneg_right (by exact_mod_cast card_filter_le _ _) (sum_nonneg fun i _ => by split_ifs <;> positivity)
  have hT2 : T ^ 2 ≤ N * ∑ i ∈ s, (if B i then f i ^ 2 else 0) := by
    refine (sq_sum_le_card_mul_sum_sq (s := s.filter B) (f := f)).trans ?_
    rw [sum_filter]
    exact mul_le_mul_of_nonneg_right hN (sum_nonneg fun i _ => by split_ifs <;> positivity)
  have hy : (P + T) ^ 2 ≤ (1 + κ) * P ^ 2 + (1 + 1 / κ) * T ^ 2 := by
    have : 0 ≤ (κ * P - T) ^ 2 / κ := by positivity
    have e2 : (1 + κ) * P ^ 2 + (1 + 1 / κ) * T ^ 2 - (P + T) ^ 2 = (κ * P - T) ^ 2 / κ := by field_simp; ring
    linarith
  rw [h1]
  refine hy.trans (add_le_add ?_ ?_)
  · exact mul_le_mul_of_nonneg_left hP2 (by linarith)
  · exact mul_le_mul_of_nonneg_left hT2 (by positivity)

/-! ## Cutting a circle into arcs -/

section cut

variable (L K : ℕ)

/-- The place where an arc begins. -/
def cut (j : ℕ) : ℕ := j * L / K

/-- The number of places on an arc. -/
def len (j : ℕ) : ℕ := cut L K (j + 1) - cut L K j

/-- The arc on which a place lies. -/
def arc (n : ℕ) : ℕ := ((n + 1) * K - 1) / L

variable {L K}

lemma cut_le (j : ℕ) : cut L K j ≤ cut L K (j + 1) := Nat.div_le_div_right (Nat.mul_le_mul_right _ (Nat.le_succ j))

lemma cut_len (j : ℕ) : cut L K (j + 1) = cut L K j + len L K j := by have := cut_le (L := L) (K := K) j; unfold len; omega

lemma cut_add (hK : 0 < K) (j q : ℕ) : cut L K (j + K * q) = cut L K j + L * q := by
  unfold cut
  rw [show (j + K * q) * L = j * L + K * (L * q) by ring, Nat.add_mul_div_left _ _ hK]

lemma len_add (hK : 0 < K) (j q : ℕ) : len L K (j + K * q) = len L K j := by
  unfold len
  rw [show j + K * q + 1 = j + 1 + K * q by ring, cut_add hK, cut_add hK]; omega

lemma len_nat (hK : 0 < K) (j : ℕ) : len L K j ≤ L / K + 1 := by
  unfold len cut
  rw [show (j + 1) * L = j * L + L by ring, Nat.add_div hK]
  generalize L / K = q
  generalize j * L / K = r
  split_ifs <;> omega

lemma len_le (hK : 0 < K) (j : ℕ) : (len L K j : ℝ) ≤ L / K + 1 := by
  calc (len L K j : ℝ) ≤ ((L / K + 1 : ℕ) : ℝ) := by exact_mod_cast len_nat hK j
    _ ≤ _ := by push_cast; gcongr; exact Nat.cast_div_le

lemma arc_iff (hL : 0 < L) (hK : 0 < K) (j n : ℕ) : cut L K j ≤ n ↔ j ≤ arc L K n := by
  unfold cut arc
  rw [← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul hK, Nat.le_div_iff_mul_le hL, Nat.succ_eq_add_one]
  have : 0 < (n + 1) * K := by positivity
  omega

lemma arc_eq (hL : 0 < L) (hK : 0 < K) (j n : ℕ) : arc L K n = j ↔ cut L K j ≤ n ∧ n < cut L K (j + 1) := by
  rw [arc_iff hL hK, ← not_le, arc_iff hL hK]; omega

lemma arc_add (hL : 0 < L) (hK : 0 < K) (n q : ℕ) : arc L K (n + L * q) = arc L K n + K * q := by
  unfold arc
  have : 0 < (n + 1) * K := by positivity
  rw [show (n + L * q + 1) * K - 1 = (n + 1) * K - 1 + L * (K * q) by
    have : (n + L * q + 1) * K = (n + 1) * K + L * (K * q) := by ring
    omega, Nat.add_mul_div_left _ _ hL]

/-- A sign. -/
def sgn (p : Prop) [Decidable p] : ℝ := if p then -1 else 1

lemma sgn_sq (p : Prop) [Decidable p] : sgn p * sgn p = 1 := by unfold sgn; split_ifs <;> norm_num
lemma sgn_abs (p : Prop) [Decidable p] : |sgn p| = 1 := by unfold sgn; split_ifs <;> norm_num
lemma sgn_congr {p q : Prop} [Decidable p] [Decidable q] (h : p ↔ q) : sgn p = sgn q := by unfold sgn; simp only [h]
lemma sgn_false {p : Prop} [Decidable p] (h : ¬ p) : sgn p = 1 := if_neg h

/-- **A sign at one place of the half circle sits on one arc.** -/
theorem arc_sign (hL : 0 < L) (hK : 0 < K) [NeZero L] (w c : ZMod L) (j : ℕ) :
    ∏ i ∈ range (len L K j), sgn (c + ((cut L K j + i : ℕ) : ZMod L) = w) = sgn ((j : ZMod K) = (arc L K (w - c).val : ZMod K)) := by
  set r := (w - c).val with hr
  have hrL : r < L := ZMod.val_lt _
  have key : ∀ n : ℕ, c + ((n : ℕ) : ZMod L) = w ↔ n % L = r := fun n => by
    rw [← eq_sub_iff_add_eq', ← ZMod.natCast_zmod_val (w - c), ← hr, ZMod.natCast_eq_natCast_iff, Nat.ModEq, Nat.mod_eq_of_lt hrL]
  simp only [key]
  by_cases h : (j : ZMod K) = (arc L K r : ZMod K)
  · rw [show sgn ((j : ZMod K) = (arc L K r : ZMod K)) = -1 from if_pos h]
    have hj0 : arc L K r < K := by
      rw [← not_le, ← arc_iff hL hK]
      have : cut L K K = L := by unfold cut; exact Nat.mul_div_cancel_left _ hK
      omega
    have h1 : j % K = arc L K r := by rw [ZMod.natCast_eq_natCast_iff, Nat.ModEq, Nat.mod_eq_of_lt hj0] at h; exact h
    set q := j / K with hq
    have h2 : j = arc L K r + K * q := by rw [← h1]; exact (Nat.mod_add_div j K).symm
    have h3 : arc L K (r + L * q) = j := by rw [arc_add hL hK, h2]
    obtain ⟨h4, h5⟩ := (arc_eq hL hK _ _).1 h3
    rw [cut_len] at h5
    rw [prod_eq_single (r + L * q - cut L K j)]
    · refine if_pos ?_
      rw [show cut L K j + (r + L * q - cut L K j) = r + L * q by omega, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hrL]
    · intro i hi hne
      refine if_neg fun h6 => hne ?_
      have h7 : cut L K j + i = r + L * ((cut L K j + i) / L) := by rw [← h6]; exact (Nat.mod_add_div _ _).symm
      have h8 : arc L K (cut L K j + i) = j := (arc_eq hL hK _ _).2 ⟨by omega, by rw [cut_len]; have := mem_range.1 hi; omega⟩
      rw [h7, arc_add hL hK] at h8
      have h9 : K * ((cut L K j + i) / L) = K * q := by omega
      have := Nat.eq_of_mul_eq_mul_left hK h9
      rw [this] at h7; omega
    · intro hn; exact absurd (mem_range.2 (by omega)) hn
  · rw [sgn_false h]
    refine prod_eq_one fun i hi => sgn_false fun h6 => h ?_
    have h7 : cut L K j + i = r + L * ((cut L K j + i) / L) := by rw [← h6]; exact (Nat.mod_add_div _ _).symm
    have h8 : arc L K (cut L K j + i) = j := (arc_eq hL hK _ _).2 ⟨by omega, by rw [cut_len]; have := mem_range.1 hi; omega⟩
    rw [h7, arc_add hL hK] at h8
    rw [← h8]; push_cast; simp

end cut

end RH.ClogLimit

end

#print axioms RH.ClogLimit.run_run
#print axioms RH.ClogLimit.rect_split
#print axioms RH.ClogLimit.arc_sign
