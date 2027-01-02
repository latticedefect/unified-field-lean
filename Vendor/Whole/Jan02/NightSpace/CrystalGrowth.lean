import Definitions.Def_RH_Lattice_ThermoPacking
import Mathlib.Data.Set.Card
import Mathlib.Data.Int.Interval
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic

/-!
# The crystal grows by `10k² + 2`

**In plain words.** Put twelve balls round one ball, then a layer round those, and go on. The close packing grows in cuboctahedra: 1, 12, 42, 92, … The tree counted the first four (`RH.PlaneJoins.origin_shells`). Here the count is for every size.

* **`count`**: the cuboctahedron of size `k` has `(10k³ + 15k² + 11k + 3)/3` places. **`count_factor`**: three times it is `(2k + 1)(5k² + 5k + 3)`.
* **`shell`**: the layer number `k + 1` has `10(k + 1)² + 2` places. **`shell_never`**: no layer has 89.
* **`skew_mem`**: in the three coordinates `(a, b, c)` with `x = a + b`, `y = a + c`, `z = b + c` the parity goes away, and the cuboctahedron is the set where every sum of some of `a, b, c` is at most `k` in size.

**What it teaches.** The places of the face-centred crystal are all the whole points of a skew frame; the cuboctahedron is the ball for the steps to the twelve neighbours in that frame. The leading `10/3` is half the volume `20/3` of the solid: half of all whole points belong to the crystal.

**What it is not.** These are not balls of the ordinary distance; for those see `RH.NightSpace.CrystalBalls`. The count is classical (Mackay 1962). `inCuboct` is written here word for word as in `RH.PlaneJoins` (`Dec24/PlaneJoins/CascadeSpins.lean`), whose file reaches 18,000 others.

**Triviality check.** The sum over each line of the frame is an interval whose ends depend on signs; `line_card` is that step.
-/

set_option autoImplicit false

namespace RH.NightSpace.CrystalGrowth

open Finset Thermo47

/-- The places of the crystal in the cuboctahedron of size `n`. -/
def inCuboct (n : ℤ) (v : ℤ × ℤ × ℤ) : Prop :=
  ssum v % 2 = 0 ∧ |v.1| ≤ n ∧ |v.2.1| ≤ n ∧ |v.2.2| ≤ n ∧ |v.1| + |v.2.1| + |v.2.2| ≤ 2 * n

/-- The skew frame. -/
def skew (w : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ := (w.1 + w.2.1, w.1 + w.2.2, w.2.1 + w.2.2)

theorem skew_injective : Function.Injective skew := by
  rintro ⟨a, b, c⟩ ⟨a', b', c'⟩ h
  simp only [skew, Prod.mk.injEq] at h ⊢
  omega

/-- Every sum of some of `a, b, c` is at most `n` in size. -/
def Near (n a b c : ℤ) : Prop := (-n ≤ a + b ∧ a + b ≤ n) ∧ (-n ≤ a + c ∧ a + c ≤ n) ∧ (-n ≤ b + c ∧ b + c ≤ n) ∧ (-n ≤ a + b + c ∧ a + b + c ≤ n)

instance (n a b c : ℤ) : Decidable (Near n a b c) :=
  inferInstanceAs (Decidable ((-n ≤ a + b ∧ a + b ≤ n) ∧ (-n ≤ a + c ∧ a + c ≤ n) ∧ (-n ≤ b + c ∧ b + c ≤ n) ∧ (-n ≤ a + b + c ∧ a + b + c ≤ n)))

/-- **The cuboctahedron in the skew frame.** -/
theorem skew_mem (n : ℤ) (w : ℤ × ℤ × ℤ) :
    inCuboct n (skew w) ↔ ((-n ≤ w.1 ∧ w.1 ≤ n) ∧ (-n ≤ w.2.1 ∧ w.2.1 ≤ n) ∧ (-n ≤ w.2.2 ∧ w.2.2 ≤ n)) ∧ Near n w.1 w.2.1 w.2.2 := by
  obtain ⟨a, b, c⟩ := w
  simp only [inCuboct, skew, ssum, Near, abs_eq_max_neg]
  omega

/-- The places, as a finite set in the skew frame. -/
noncomputable def places (n : ℤ) : Finset (ℤ × ℤ × ℤ) := (Icc (-n) n ×ˢ (Icc (-n) n ×ˢ Icc (-n) n)).filter fun w => Near n w.1 w.2.1 w.2.2

theorem image_places (n : ℤ) : {v | inCuboct n v} = skew '' (places n : Set (ℤ × ℤ × ℤ)) := by
  ext v
  constructor
  · intro h
    obtain ⟨x, y, z⟩ := v
    have hv : skew ((x + y - z) / 2, (x - y + z) / 2, (-x + y + z) / 2) = (x, y, z) := by
      have := h.1
      simp only [ssum] at this
      simp only [skew, Prod.mk.injEq]
      omega
    refine ⟨_, ?_, hv⟩
    have h' : inCuboct n (skew ((x + y - z) / 2, (x - y + z) / 2, (-x + y + z) / 2)) := by rw [hv]; exact h
    have := (skew_mem n _).1 h'
    simpa [places, and_assoc] using this
  · rintro ⟨w, hw, rfl⟩
    refine (skew_mem n w).2 ?_
    simpa [places, and_assoc] using hw

theorem finite_places (n : ℤ) : {v | inCuboct n v}.Finite := by
  rw [image_places]; exact (places n).finite_toSet.image _

/-- **One line of the frame.** -/
theorem line_card {n a b : ℤ} (ha : -n ≤ a ∧ a ≤ n) (hb : -n ≤ b ∧ b ≤ n) :
    (((Icc (-n) n).filter fun c => Near n a b c).card : ℤ) = if -n ≤ a + b ∧ a + b ≤ n then 2 * n + 1 - |a| - |b| else 0 := by
  split_ifs with h
  · have e : (Icc (-n) n).filter (fun c => Near n a b c) = Icc (-n - min 0 (min a (min b (a + b)))) (n - max 0 (max a (max b (a + b)))) := by
      ext c
      rw [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Icc]
      unfold Near
      rcases le_total 0 a with h0 | h0 <;> rcases le_total 0 b with h1 | h1 <;> rcases le_total 0 (a + b) with h2 | h2 <;> omega
    rw [e, Int.card_Icc, abs_eq_max_neg, abs_eq_max_neg]
    omega
  · rw [Finset.filter_eq_empty_iff.2 fun c _ hc => h hc.1]; simp

/-- The sum of `C − |b|` over an interval round zero. -/
theorem tent (C : ℤ) (k m : ℕ) : 2 * ∑ b ∈ Icc (-(k : ℤ)) m, (C - |b|) = 2 * (k + m + 1) * C - k * (k + 1) - m * (m + 1) := by
  induction k with
  | zero =>
    induction m with
    | zero => simp
    | succ m ih =>
      have e : Icc (-((0 : ℕ) : ℤ)) ((m + 1 : ℕ) : ℤ) = insert ((m : ℤ) + 1) (Icc (-((0 : ℕ) : ℤ)) (m : ℤ)) := by
        ext x; simp only [Finset.mem_insert, Finset.mem_Icc]; push_cast; omega
      rw [e, Finset.sum_insert (by simp), mul_add, ih, abs_of_nonneg (by positivity)]
      push_cast; ring
  | succ k ih =>
    have e : Icc (-((k + 1 : ℕ) : ℤ)) (m : ℤ) = insert (-((k : ℤ) + 1)) (Icc (-(k : ℤ)) (m : ℤ)) := by
      ext x; simp only [Finset.mem_insert, Finset.mem_Icc]; push_cast; omega
    rw [e, Finset.sum_insert (by simp), mul_add, ih, abs_neg, abs_of_nonneg (by positivity)]
    push_cast; ring

/-- **One plane of the frame.** -/
theorem plane_sum (n : ℕ) {a : ℤ} (ha : -(n : ℤ) ≤ a ∧ a ≤ n) :
    2 * ∑ b ∈ Icc (-(n : ℤ)) n, (if -(n : ℤ) ≤ a + b ∧ a + b ≤ n then 2 * (n : ℤ) + 1 - |a| - |b| else 0) = 6 * (n : ℤ) ^ 2 + 6 * n + 2 - (6 * n + 3) * |a| + |a| ^ 2 := by
  rw [← Finset.sum_filter]
  rcases le_total 0 a with h | h
  · obtain ⟨j, hj⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ (n : ℤ) - a by omega)
    have e : (Icc (-(n : ℤ)) n).filter (fun b => -(n : ℤ) ≤ a + b ∧ a + b ≤ n) = Icc (-(n : ℤ)) (j : ℤ) := by
      ext b; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
    rw [e, tent, abs_of_nonneg h, ← hj]; ring
  · obtain ⟨j, hj⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ (n : ℤ) + a by omega)
    have e : (Icc (-(n : ℤ)) n).filter (fun b => -(n : ℤ) ≤ a + b ∧ a + b ≤ n) = Icc (-(j : ℤ)) (n : ℤ) := by
      ext b; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
    rw [e, tent, abs_of_nonpos h, ← hj]; ring

theorem space_sum (P Q : ℤ) (m : ℕ) : 3 * ∑ a ∈ Icc (-(m : ℤ)) m, (P - Q * |a| + |a| ^ 2) = 3 * (2 * m + 1) * P - 3 * Q * (m * (m + 1)) + m * (m + 1) * (2 * m + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have e : Icc (-((m + 1 : ℕ) : ℤ)) ((m + 1 : ℕ) : ℤ) = insert ((m : ℤ) + 1) (insert (-((m : ℤ) + 1)) (Icc (-(m : ℤ)) (m : ℤ))) := by
      ext x; simp only [Finset.mem_insert, Finset.mem_Icc]; push_cast; omega
    rw [e, Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp), abs_neg, abs_of_nonneg (by positivity)]
    push_cast
    linear_combination ih

/-- **The cuboctahedron of size `n` has `(10n³ + 15n² + 11n + 3)/3` places.** -/
theorem count (n : ℕ) : 3 * ({v | inCuboct n v}.ncard : ℤ) = 10 * (n : ℤ) ^ 3 + 15 * (n : ℤ) ^ 2 + 11 * n + 3 := by
  have h : ({v | inCuboct n v}.ncard : ℤ) = ∑ a ∈ Icc (-(n : ℤ)) n, ∑ b ∈ Icc (-(n : ℤ)) n, (if -(n : ℤ) ≤ a + b ∧ a + b ≤ n then 2 * (n : ℤ) + 1 - |a| - |b| else 0) := by
    rw [image_places, Set.ncard_image_of_injective _ skew_injective, Set.ncard_coe_finset, places, Finset.card_filter, Finset.sum_product, Nat.cast_sum]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [Finset.sum_product, Nat.cast_sum]
    refine Finset.sum_congr rfl fun b hb => ?_
    rw [← line_card (Finset.mem_Icc.1 ha) (Finset.mem_Icc.1 hb), Finset.card_filter]
  have t : 2 * ({v | inCuboct n v}.ncard : ℤ) = ∑ a ∈ Icc (-(n : ℤ)) n, (6 * (n : ℤ) ^ 2 + 6 * n + 2 - (6 * n + 3) * |a| + |a| ^ 2) := by
    rw [h, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a ha => plane_sum n (Finset.mem_Icc.1 ha)
  have s := space_sum (6 * (n : ℤ) ^ 2 + 6 * n + 2) (6 * n + 3) n
  rw [← t] at s
  linarith

/-- The same, in factors. -/
theorem count_factor (n : ℕ) : 3 * ({v | inCuboct n v}.ncard : ℤ) = (2 * n + 1) * (5 * (n : ℤ) ^ 2 + 5 * n + 3) := by
  rw [count]; ring

theorem grows {n m : ℤ} (h : n ≤ m) : {v | inCuboct n v} ⊆ {v | inCuboct m v} := by
  rintro v ⟨h0, h1, h2, h3, h4⟩
  exact ⟨h0, h1.trans h, h2.trans h, h3.trans h, h4.trans (by omega)⟩

/-- **The layer number `k + 1` has `10(k + 1)² + 2` places.** -/
theorem shell (k : ℕ) : ({v | inCuboct (k + 1 : ℕ) v} \ {v | inCuboct k v}).ncard = 10 * (k + 1) ^ 2 + 2 := by
  have h := Set.ncard_sdiff_add_ncard_of_subset (grows (n := (k : ℤ)) (m := ((k + 1 : ℕ) : ℤ)) (by push_cast; omega)) (finite_places _)
  have a := count k
  have b := count (k + 1)
  rw [← h] at b
  push_cast at b
  have c : (({v | inCuboct (k + 1 : ℕ) v} \ {v | inCuboct k v}).ncard : ℤ) = 10 * ((k : ℤ) + 1) ^ 2 + 2 := by
    push_cast
    linarith
  exact_mod_cast c

/-- The first four: 1, 13, 55, 147. -/
theorem first_four : {v | inCuboct 0 v}.ncard = 1 ∧ {v | inCuboct 1 v}.ncard = 13 ∧ {v | inCuboct 2 v}.ncard = 55 ∧ {v | inCuboct 3 v}.ncard = 147 := by
  have h0 := count 0
  have h1 := count 1
  have h2 := count 2
  have h3 := count 3
  push_cast at h0 h1 h2 h3
  refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

/-- **No layer has 89 places.** -/
theorem shell_never (k : ℕ) : ({v | inCuboct (k + 1 : ℕ) v} \ {v | inCuboct k v}).ncard ≠ 89 := by
  rw [shell]; omega

end RH.NightSpace.CrystalGrowth

#print axioms RH.NightSpace.CrystalGrowth.skew_mem
#print axioms RH.NightSpace.CrystalGrowth.line_card
#print axioms RH.NightSpace.CrystalGrowth.count
#print axioms RH.NightSpace.CrystalGrowth.count_factor
#print axioms RH.NightSpace.CrystalGrowth.shell
#print axioms RH.NightSpace.CrystalGrowth.first_four
#print axioms RH.NightSpace.CrystalGrowth.shell_never
