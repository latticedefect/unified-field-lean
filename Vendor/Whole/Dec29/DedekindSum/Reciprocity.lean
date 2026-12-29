import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Rat.Floor
import Mathlib.Data.Nat.ModEq
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Dedekind sums and their reciprocity law

Tom, 2026-12-29: "Get the linking number from a cycle's matrix alone, by Dedekind's formula".

* `saw x`: the saw tooth, `x − ⌊x⌋ − ½`, and `0` at the whole numbers. **`ded h k`** `= Σ_{r < k} ((r/k)) ((h r/k))`: Dedekind's sum.
* `perm_sum`: multiplication by `h` permutes the remainders modulo `k`. `count_twice`: the points under a line, counted by columns and by rows.
* **`reciprocity`**: `s(h, k) + s(k, h) = −¼ + (h/k + k/h + 1/(hk))/12` for coprime `h` and `k`.
* `ded_period`, `ded_shift`: `s(h + k, k) = s(h, k)`, and how `s(d, c)` changes to `s(d, c + d)`. These are the two shears.
-/

set_option autoImplicit false

noncomputable section

namespace RH.DedekindSum

open Finset

/-- The saw tooth. -/
def saw (x : ℚ) : ℚ := if Int.fract x = 0 then 0 else Int.fract x - 1 / 2

/-- **Dedekind's sum** `s(h, k)`. -/
def ded (h k : ℤ) : ℚ := ∑ r ∈ range k.toNat, saw ((r : ℚ) / k) * saw ((h : ℚ) * r / k)

theorem saw_add_int (x : ℚ) (n : ℤ) : saw (x + n) = saw x := by simp [saw]

theorem ded_nat (h k : ℕ) : ded h k = ∑ r ∈ range k, saw ((r : ℚ) / k) * saw (((h * r : ℕ) : ℚ) / k) := by simp [ded]

theorem saw_div (n : ℕ) {k : ℕ} (hk : 0 < k) : saw ((n : ℚ) / k) = if n % k = 0 then 0 else ((n % k : ℕ) : ℚ) / k - 1 / 2 := by
  have k0 : (k : ℚ) ≠ 0 := by exact_mod_cast hk.ne'
  rw [saw, Int.fract_div_natCast_eq_div_natCast_mod]
  simp [k0]

theorem sum_id (k : ℕ) : ∑ r ∈ range k, (r : ℚ) = k * (k - 1) / 2 := by
  induction k with
  | zero => simp
  | succ k ih => rw [sum_range_succ, ih]; push_cast; ring
theorem sum_sq (k : ℕ) : ∑ r ∈ range k, (r : ℚ) ^ 2 = k * (k - 1) * (2 * k - 1) / 6 := by
  induction k with
  | zero => simp
  | succ k ih => rw [sum_range_succ, ih]; push_cast; ring

section
variable {h k : ℕ} (hk : 0 < k) (co : Nat.Coprime h k)
include hk co

/-- Multiplication by `h` permutes the remainders. -/
theorem perm_sum (f : ℕ → ℚ) : ∑ r ∈ range k, f (h * r % k) = ∑ r ∈ range k, f r := by
  have inj : Set.InjOn (fun r => h * r % k) (range k : Set ℕ) := fun a ha b hb e => by
    have ha' := mem_range.1 (mem_coe.1 ha)
    have hb' := mem_range.1 (mem_coe.1 hb)
    have m : a ≡ b [MOD k] := Nat.ModEq.cancel_left_of_coprime (Nat.Coprime.symm co) e
    rwa [Nat.ModEq, Nat.mod_eq_of_lt ha', Nat.mod_eq_of_lt hb'] at m
  have im : (range k).image (fun r => h * r % k) = range k := eq_of_subset_of_card_le (fun x hx => by
    obtain ⟨r, -, rfl⟩ := mem_image.1 hx
    exact mem_range.2 (Nat.mod_lt _ hk)) (by rw [card_image_of_injOn inj])
  rw [← sum_image (f := f) inj, im]

omit hk in
theorem mod_zero {r : ℕ} (hr : r < k) : h * r % k = 0 ↔ r = 0 := by
  constructor
  · intro e
    have : k ∣ r := (Nat.Coprime.symm co).dvd_of_dvd_mul_left (Nat.dvd_of_mod_eq_zero e)
    exact Nat.eq_zero_of_dvd_of_lt this hr
  · rintro rfl; simp

/-- The sum in terms of the remainders `h r mod k`. -/
theorem ded_mod : ded h k = (∑ r ∈ range k, (r : ℚ) * ((h * r % k : ℕ) : ℚ)) / k ^ 2 - (k - 1) / 4 := by
  have k0 : (k : ℚ) ≠ 0 := by exact_mod_cast hk.ne'
  have t : ∀ r ∈ range k, saw ((r : ℚ) / k) * saw (((h * r : ℕ) : ℚ) / k) = ((r : ℚ) / k - 1 / 2) * (((h * r % k : ℕ) : ℚ) / k - 1 / 2) - if r = 0 then 1 / 4 else 0 := fun r hr => by
    have hr' := mem_range.1 hr
    rw [saw_div r hk, saw_div (h * r) hk, Nat.mod_eq_of_lt hr']
    by_cases r0 : r = 0
    · subst r0; simp; norm_num
    · rw [if_neg r0, if_neg (fun e => r0 ((mod_zero co hr').1 e)), if_neg r0, sub_zero]
  have p1 : ∑ r ∈ range k, ((h * r % k : ℕ) : ℚ) = ∑ r ∈ range k, (r : ℚ) := perm_sum hk co fun n => (n : ℚ)
  have s1 := sum_id k
  have e : ∀ r : ℕ, ((r : ℚ) / k - 1 / 2) * (((h * r % k : ℕ) : ℚ) / k - 1 / 2) = (r : ℚ) * ((h * r % k : ℕ) : ℚ) / k ^ 2 - (r : ℚ) / (2 * k) - ((h * r % k : ℕ) : ℚ) / (2 * k) + 1 / 4 := fun r => by field_simp; ring
  rw [ded_nat, sum_congr rfl t, sum_sub_distrib, sum_ite_eq' (range k) 0, if_pos (mem_range.2 hk)]
  simp only [e, sum_add_distrib, sum_sub_distrib, ← sum_div]
  rw [p1, s1, sum_const, card_range, nsmul_eq_mul]
  field_simp; ring
end

/-- **The points under a line, counted by columns and by rows.** -/
theorem count_twice {h k : ℕ} (hh : 0 < h) (hk : 0 < k) (co : Nat.Coprime h k) :
    ∑ r ∈ range k, ((h * r / k : ℕ) : ℚ) * (((h * r / k : ℕ) : ℚ) + 1) / 2 = ∑ j ∈ range h, (j : ℚ) * (k - 1 - ((k * j / h : ℕ) : ℚ)) := by
  have a : ∀ r ∈ range k, ((h * r / k : ℕ) : ℚ) * (((h * r / k : ℕ) : ℚ) + 1) / 2 = ∑ j ∈ range h, if j ≤ h * r / k then (j : ℚ) else 0 := fun r hr => by
    have q : h * r / k < h := by rw [Nat.div_lt_iff_lt_mul hk]; exact Nat.mul_lt_mul_of_pos_left (mem_range.1 hr) hh
    have f : (range h).filter (fun j => j ≤ h * r / k) = range (h * r / k + 1) := by ext j; simp only [mem_filter, mem_range]; omega
    rw [← sum_filter, f, sum_id]; push_cast; ring
  have b : ∀ j ∈ range h, (∑ r ∈ range k, if j ≤ h * r / k then (j : ℚ) else 0) = (j : ℚ) * (k - 1 - ((k * j / h : ℕ) : ℚ)) := fun j hj => by
    have hj' := mem_range.1 hj
    rcases Nat.eq_zero_or_pos j with rfl | j0
    · simp
    have q : k * j / h < k := by rw [Nat.div_lt_iff_lt_mul hh]; exact Nat.mul_lt_mul_of_pos_left hj' hk
    have f : (range k).filter (fun r => j ≤ h * r / k) = Ico (k * j / h + 1) k := by
      ext r
      simp only [mem_filter, mem_range, mem_Ico, Nat.le_div_iff_mul_le hk, Nat.succ_le_iff, Nat.div_lt_iff_lt_mul hh]
      have ne : j * k ≠ h * r := fun e => by
        have : h ∣ j := co.dvd_of_dvd_mul_right (Dvd.intro r e.symm)
        exact absurd (Nat.le_of_dvd j0 this) (not_le.2 hj')
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨by rw [mul_comm k, mul_comm r]; exact lt_of_le_of_ne h2 ne, h1⟩
      · rintro ⟨h1, h2⟩; exact ⟨h2, by rw [mul_comm k, mul_comm r] at h1; exact h1.le⟩
    rw [← sum_filter, f, sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub q]; push_cast; ring
  rw [sum_congr rfl a, sum_comm, sum_congr rfl b]

/-- **Dedekind's reciprocity law.** -/
theorem reciprocity {h k : ℕ} (hh : 0 < h) (hk : 0 < k) (co : Nat.Coprime h k) : ded h k + ded k h = -(1 / 4) + ((h : ℚ) / k + (k : ℚ) / h + 1 / (h * k)) / 12 := by
  have h0 : (h : ℚ) ≠ 0 := by exact_mod_cast hh.ne'
  have k0 : (k : ℚ) ≠ 0 := by exact_mod_cast hk.ne'
  have dv : ∀ (h k r : ℕ), ((h * r % k : ℕ) : ℚ) = h * r - k * ((h * r / k : ℕ) : ℚ) := fun h k r => by
    have := Nat.div_add_mod (h * r) k
    have : (k : ℚ) * ((h * r / k : ℕ) : ℚ) + ((h * r % k : ℕ) : ℚ) = h * r := by exact_mod_cast this
    linarith
  rw [ded_mod hk co, ded_mod hh co.symm]
  set A := ∑ r ∈ range k, (r : ℚ) * ((h * r / k : ℕ) : ℚ) with hA
  set B := ∑ r ∈ range k, ((h * r / k : ℕ) : ℚ) ^ 2 with hB
  set C := ∑ r ∈ range k, ((h * r / k : ℕ) : ℚ) with hC
  set A' := ∑ j ∈ range h, (j : ℚ) * ((k * j / h : ℕ) : ℚ) with hA'
  have R1 := sum_id k
  have R2 := sum_sq k
  have H1 := sum_id h
  have H2 := sum_sq h
  have U : ∑ r ∈ range k, (r : ℚ) * ((h * r % k : ℕ) : ℚ) = h * (k * (k - 1) * (2 * k - 1) / 6) - k * A := by
    rw [← R2, hA, mul_sum, mul_sum, ← sum_sub_distrib]; exact sum_congr rfl fun r _ => by rw [dv]; ring
  have U' : ∑ j ∈ range h, (j : ℚ) * ((k * j % h : ℕ) : ℚ) = k * (h * (h - 1) * (2 * h - 1) / 6) - h * A' := by
    rw [← H2, hA', mul_sum, mul_sum, ← sum_sub_distrib]; exact sum_congr rfl fun r _ => by rw [dv]; ring
  have p1 : (h : ℚ) * (k * (k - 1) / 2) - k * C = k * (k - 1) / 2 := by
    have e : ∑ r ∈ range k, ((h * r % k : ℕ) : ℚ) = ∑ r ∈ range k, (r : ℚ) := perm_sum hk co fun n => (n : ℚ)
    have f : ∑ r ∈ range k, ((h * r % k : ℕ) : ℚ) = h * ∑ r ∈ range k, (r : ℚ) - k * C := by
      rw [hC, mul_sum, mul_sum, ← sum_sub_distrib]; exact sum_congr rfl fun r _ => dv h k r
    rw [f, R1] at e; exact e
  have p2 : (h : ℚ) ^ 2 * (k * (k - 1) * (2 * k - 1) / 6) - 2 * h * k * A + k ^ 2 * B = k * (k - 1) * (2 * k - 1) / 6 := by
    have e : ∑ r ∈ range k, ((h * r % k : ℕ) : ℚ) ^ 2 = ∑ r ∈ range k, (r : ℚ) ^ 2 := perm_sum hk co fun n => (n : ℚ) ^ 2
    have f : ∑ r ∈ range k, ((h * r % k : ℕ) : ℚ) ^ 2 = h ^ 2 * ∑ r ∈ range k, (r : ℚ) ^ 2 - 2 * h * k * A + k ^ 2 * B := by
      rw [hA, hB, mul_sum, mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]; exact sum_congr rfl fun r _ => by rw [dv]; ring
    rw [f, R2] at e; exact e
  have p3 : (B + C) / 2 = (k - 1) * (h * (h - 1) / 2) - A' := by
    have := count_twice hh hk co
    rw [← H1, hB, hC, hA', ← sum_add_distrib, sum_div, mul_sum, ← sum_sub_distrib]
    refine Eq.trans (sum_congr rfl fun r _ => by ring) (this.trans (sum_congr rfl fun r _ => by ring))
  rw [U, U']
  have c : C = (h - 1) * (k - 1) / 2 := by
    have : (k : ℚ) * (C - (h - 1) * (k - 1) / 2) = 0 := by linear_combination -p1
    linarith [(mul_eq_zero.1 this).resolve_left k0]
  have a : A = ((h ^ 2 - 1) * (k * (k - 1) * (2 * k - 1) / 6) + k ^ 2 * B) / (2 * h * k) := by rw [eq_div_iff (by positivity)]; linear_combination -p2
  have a' : A' = (k - 1) * (h * (h - 1) / 2) - (B + (h - 1) * (k - 1) / 2) / 2 := by rw [← c]; linarith
  rw [a, a']; field_simp; ring

/-! ## The two shears -/

theorem ded_period (h k : ℤ) : ded (h + k) k = ded h k := by
  by_cases hk : k = 0
  · subst hk; simp [ded]
  have k0 : (k : ℚ) ≠ 0 := by exact_mod_cast hk
  refine sum_congr rfl fun r _ => ?_
  rw [show ((h + k : ℤ) : ℚ) * r / k = (h : ℚ) * r / k + ((r : ℤ) : ℚ) by push_cast; field_simp, saw_add_int]

/-- **From `s(d, c)` to `s(d, c + d)`.** -/
theorem ded_shift {c d : ℤ} (hc : 0 < c) (hd : 0 < d) (co : IsCoprime c d) : ded d (c + d) = ded d c + (1 + (d : ℚ) / (c + d) - (d : ℚ) / c - 1 / (c * (c + d))) / 12 := by
  lift c to ℕ using hc.le
  lift d to ℕ using hd.le
  have hc' : 0 < c := by exact_mod_cast hc
  have hd' : 0 < d := by exact_mod_cast hd
  have co' : Nat.Coprime d c := (Nat.isCoprime_iff_coprime.1 co).symm
  have r1 := reciprocity hd' hc' co'
  have r2 := reciprocity hd' (show 0 < c + d by omega) (by simpa using co')
  have p := ded_period c d
  push_cast at r2
  rw [p] at r2
  have c0 : (c : ℚ) ≠ 0 := by exact_mod_cast hc'.ne'
  have d0 : (d : ℚ) ≠ 0 := by exact_mod_cast hd'.ne'
  have cd : (c : ℚ) + d ≠ 0 := by positivity
  push_cast
  have e : ded d (c + d) - ded d c = (((d : ℚ) / (c + d) + ((c : ℚ) + d) / d + 1 / (d * (c + d))) - ((d : ℚ) / c + (c : ℚ) / d + 1 / (d * c))) / 12 := by linear_combination r2 - r1
  have f : (((d : ℚ) / (c + d) + ((c : ℚ) + d) / d + 1 / (d * (c + d))) - ((d : ℚ) / c + (c : ℚ) / d + 1 / (d * c))) = 1 + (d : ℚ) / (c + d) - (d : ℚ) / c - 1 / (c * (c + d)) := by field_simp; ring
  rw [f] at e
  linarith

theorem ded_one : ded 1 1 = 0 := by simp [ded, saw]

end RH.DedekindSum
