import Vendor.Whole.Jan01.EightReflection.Mirror
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# Eight from a finite return

**In plain words.** Take `n` numbers. Change the signs of two of them, and then reflect in the average. Do this again and again. For more than four numbers it ever comes back only if there are eight. With the sign of one number changed it never comes back.

`Mirror.lean` finds eight from a lattice: the mirror of the average keeps the half-spin lattice, for `n > 4`, only at eight. Here no lattice is asked for, only that the motion ends.

* `swing S`: change the signs in `S`, then `avgMirror`. `swing_block`: on vectors with one number in `S` and one outside it is a two by two table of determinant one and trace `4k/n − 2`, `k` the size of `S`.
* **`return_divides`**: if the indicator of `S` ever comes back, `n` divides `4k`: the trace is a sum of two roots of unity, so a whole number.
* **`pair_returns_iff`**: for a pair and `n > 4`: it comes back exactly at `n = 8`, after three steps. **`one_never`**: for a single number never.

**What it teaches.** The two ways to eight are one: a whole number where there is a fraction. Finite return is what a lattice would give, and here it is enough by itself.

Lead: pull request 7 of github.com/emad-ii/physics, by mxcl. Used by name: `avgMirror`.
-/

set_option autoImplicit false

namespace RH.EightReflection

open Finset

variable {n : ℕ}

/-- Change the signs in `S`, then reflect in the average. -/
def swing (S : Finset (Fin n)) (x : Fin n → ℚ) : Fin n → ℚ := avgMirror fun i => if i ∈ S then -x i else x i

/-- One number in `S`, one outside. -/
def block (S : Finset (Fin n)) (v : ℚ × ℚ) : Fin n → ℚ := fun i => if i ∈ S then v.1 else v.2

/-- The table of the motion. -/
def table2 (c : ℚ) (v : ℚ × ℚ) : ℚ × ℚ := (c * v.1 - (1 - c) * v.2, (1 + c) * v.1 + c * v.2)

/-- Half the trace. -/
def half2 (S : Finset (Fin n)) : ℚ := 2 * S.card / n - 1

theorem swing_block (hn : 0 < n) (S : Finset (Fin n)) (v : ℚ × ℚ) : swing S (block S v) = block S (table2 (half2 S) v) := by
  have hn' : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  have s : ∑ j, (if j ∈ S then -block S v j else block S v j) = -(S.card * v.1) + (n - S.card) * v.2 := by
    have e : ∀ j, (if j ∈ S then -block S v j else block S v j) = v.2 + if j ∈ S then -v.1 - v.2 else 0 := fun j => by
      unfold block; split_ifs <;> ring
    rw [sum_congr rfl fun j _ => e j, sum_add_distrib, sum_ite_mem, univ_inter, sum_const, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul]; ring
  funext i
  simp only [swing, avgMirror]
  rw [s, Fintype.card_fin]
  unfold block table2 half2
  split_ifs <;> field_simp <;> ring

theorem swing_iter (hn : 0 < n) (S : Finset (Fin n)) (m : ℕ) (v : ℚ × ℚ) : (swing S)^[m] (block S v) = block S ((table2 (half2 S))^[m] v) := by
  induction m generalizing v with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply, swing_block hn, ih, Function.iterate_succ_apply]

/-- If the table ever brings `(1, 0)` back, its trace is a whole number. -/
theorem trace_whole {c : ℚ} (hc : 1 + c ≠ 0) {m : ℕ} (hm : 0 < m) (h : (table2 c)^[m] (1, 0) = (1, 0)) : ∃ a : ℤ, (a : ℚ) = 2 * c := by
  obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq ((c : ℂ) ^ 2 - 1) (n := 2) (by norm_num)
  let z : ℂ := c + w
  have hz : z ^ 2 - 2 * c * z + 1 = 0 := by show (c + w) ^ 2 - 2 * c * (c + w) + 1 = 0; linear_combination hw
  let L : ℚ × ℚ → ℂ := fun v => (1 + c) * v.1 + (z - c) * v.2
  have step : ∀ v, L (table2 c v) = z * L v := fun v => by
    simp only [L, table2]; push_cast; linear_combination (-(v.2 : ℂ)) * hz
  have it : ∀ k v, L ((table2 c)^[k] v) = z ^ k * L v := fun k => by
    induction k with
    | zero => intro v; simp
    | succ k ih => intro v; rw [Function.iterate_succ_apply, ih, step]; ring
  have e := it m (1, 0)
  have L0 : L (1, 0) = 1 + c := by simp [L]
  have n0 : (1 + c : ℂ) ≠ 0 := by exact_mod_cast hc
  rw [h, L0] at e
  have one : z ^ m = 1 := (mul_right_cancel₀ n0 (by rw [one_mul]; exact e)).symm
  have zn : z ≠ 0 := fun h0 => by rw [h0, zero_pow hm.ne'] at one; exact zero_ne_one one
  have i1 : IsIntegral ℤ z := IsIntegral.of_pow hm (by rw [one]; exact isIntegral_one)
  have i2 : IsIntegral ℤ z⁻¹ := IsIntegral.of_pow hm (by rw [inv_pow, one, inv_one]; exact isIntegral_one)
  have s : ((2 * c : ℚ) : ℂ) = z + z⁻¹ := by
    push_cast; field_simp; linear_combination -hz
  have i3 : IsIntegral ℤ ((2 * c : ℚ) : ℂ) := by rw [s]; exact i1.add i2
  have i4 : IsIntegral ℤ (2 * c : ℚ) := (isIntegral_algebraMap_iff (algebraMap ℚ ℂ).injective).1 i3
  obtain ⟨a, ha⟩ := IsIntegrallyClosed.isIntegral_iff.1 i4
  exact ⟨a, by simpa using ha⟩

/-- **If it ever comes back, the width divides four times the number of signs.** -/
theorem return_divides (hn : 0 < n) {S : Finset (Fin n)} (hS : S.Nonempty) (hT : Sᶜ.Nonempty) {m : ℕ} (hm : 0 < m) (h : (swing S)^[m] (block S (1, 0)) = block S (1, 0)) : n ∣ 4 * S.card := by
  have hn' : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  have hk : (0 : ℚ) < S.card := Nat.cast_pos.2 hS.card_pos
  obtain ⟨i, hi⟩ := hS
  obtain ⟨j, hj⟩ := hT
  rw [mem_compl] at hj
  rw [swing_iter hn] at h
  have h1 := congrFun h i
  have h2 := congrFun h j
  simp only [block, if_pos hi, if_neg hj] at h1 h2
  obtain ⟨a, ha⟩ := trace_whole (c := half2 S) (by unfold half2; have := div_pos (mul_pos two_pos hk) (Nat.cast_pos.2 hn : (0 : ℚ) < n); linarith) hm (Prod.ext h1 h2)
  have e : ((4 * S.card : ℕ) : ℤ) = n * (a + 2) := by
    have : ((4 * S.card : ℕ) : ℚ) = n * (a + 2) := by rw [ha]; unfold half2; push_cast; field_simp; ring
    exact_mod_cast this
  exact Int.natCast_dvd_natCast.1 ⟨a + 2, e⟩

/-- **A pair of signs comes back exactly at eight**, for more than four numbers. -/
theorem pair_returns_iff (h4 : 4 < n) {S : Finset (Fin n)} (hS : S.card = 2) : (∃ m, 0 < m ∧ (swing S)^[m] (block S (1, 0)) = block S (1, 0)) ↔ n = 8 := by
  have ne : S.Nonempty := card_pos.1 (by omega)
  have nc : Sᶜ.Nonempty := card_pos.1 (by rw [card_compl, Fintype.card_fin]; omega)
  constructor
  · rintro ⟨m, hm, h⟩
    have d := return_divides (by omega) ne nc hm h
    rw [hS] at d
    have := Nat.le_of_dvd (by norm_num) d
    interval_cases n <;> first | rfl | (exfalso; revert d; decide)
  · rintro rfl
    refine ⟨3, by norm_num, ?_⟩
    rw [swing_iter (by norm_num), show half2 S = -(1 / 2) by unfold half2; rw [hS]; norm_num]
    congr 1
    simp only [Function.iterate_succ, Function.iterate_zero, Function.comp, id, table2]
    norm_num

/-- **A single sign never comes back**, for more than four numbers. -/
theorem one_never (h4 : 4 < n) {S : Finset (Fin n)} (hS : S.card = 1) {m : ℕ} (hm : 0 < m) : (swing S)^[m] (block S (1, 0)) ≠ block S (1, 0) := fun h => by
  have d := return_divides (by omega) (card_pos.1 (by omega)) (card_pos.1 (by rw [card_compl, Fintype.card_fin]; omega)) hm h
  rw [hS] at d
  have := Nat.le_of_dvd (by norm_num) d
  omega

end RH.EightReflection
