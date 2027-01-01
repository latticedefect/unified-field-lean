import Vendor.Whole.Jan01.EightReflection.Mirror
import Vendor.Whole.Dec31.CascadeBoxes.OnlyFourAll
import Vendor.Whole.Jan01.LeadJoins.Across

/-!
# Two ways to four: what each one uses, and the one picture that holds both

**In plain words.** One argument gives four directions because `8 = 4 · 2`: a mirror keeps a lattice only at width eight, and the eight are two signs on each direction. Another gives four because a second-order response to curvature needs five directions, and waves in empty space need four. Do they agree for a reason?

* **`mirror_leaves`**: from three directions on, with any number `m` of entries for each, the mirror of `RH.EightReflection.keeps_iff` leaves three cases: four directions with one or two entries, and **eight directions with one**. So the mirror alone does not choose four: the eight goes only if at least two entries are asked for, and then there are exactly two.
* **`gravity_cuts`**: of these, `only_four_all` keeps those with four directions. It throws out the eight. **`independent`**: neither test implies the other: at `(8, 1)` the first holds and the second fails, at `(4, 3)` the other way round. **`two_signs`**: once there are two
  entries for each direction, the two tests are the same test.

So the agreement of the two arguments is one of two counts, `8/2` and `2 + 2`. The `2` of the first is the number of entries, at least two by assumption; the `2` of the second is that a plane has two directions.

**The picture that holds both.** Take the eight to be the even sets of directions: nothing, the planes, and so on.
* **`even_card`**: `D` directions have `2^(D − 1)` of them, so **`even_eight_iff`**: eight exactly in four; **`across_plane_iff`**: what is left over from a plane is a plane exactly in four. `same_four`: on the even sets, from four directions on, the two fours are one condition (in three there are four even sets, a width the mirror also keeps).
* **`rows`**: in four the eight even sets are four rows of two, a set and what is left over: nothing and all, and the three pairs of planes across (`rows_even`, `rows_across`, `rows_planes`). The turn of directions `1, 2, 3` turns the three pairs of planes and keeps the first row, by the same `ρ4` as triality on `time, colours` (`rows_turn`, `tri_frame`).
  `lc_ne_zero_iff`: the sign `lc` of `RH.LeadJoins.across_iff` joins a plane to the plane in its own row.
* So by `split_frame` the sign of `RH.ColourTime` is the exchange of a plane with the plane across: the sum of a row is the `+` and the difference the `−`; and by `split_mirror` the mirror of the average acts on the sums alone.

**What this does not say.** In this picture the four rows are pairs of even sets, `2^(D − 2)` of them, and not the directions. The two numbers agree in four and, from three on, nowhere else (`rows_eq_directions`). That the eight of a field and its first derivatives are the even sets is not in either argument; it is a choice that makes them one.
-/

set_option autoImplicit false

noncomputable section

namespace RH.EightReflection

open Finset RH.CascadeBoxes

/-! ## 1. The two tests -/

/-- The condition of `RH.CascadeBoxes.only_four_all`: empty space can carry a wave, and every equation made of responses that never use a direction twice has one empty space among those of constant curvature. -/
def OneGravity {n : ℕ} (ε : Fin n → ℝ) : Prop :=
  Waves ε ∧ ∀ N : ℕ, 1 ≤ N → ∀ r : ∀ k, Resp n k, (∃ a b, (r 1).val (con 1) a b ≠ 0) → ∀ K : ℝ, (∀ a b, ∑ k ∈ Icc 1 N, (r k).val (con K) a b = 0) → K = 0

theorem oneGravity_iff {n : ℕ} (h3 : 3 ≤ n) {ε : Fin n → ℝ} (hε : ∀ a, ε a * ε a = 1) : OneGravity ε ↔ n = 4 := only_four_all h3 hε

/-- **What the mirror leaves**: four directions with one or two entries each, or eight with one. -/
theorem mirror_leaves {D m : ℕ} (hD : 3 ≤ D) (hm : 1 ≤ m) : Keeps (D * m) ↔ (D = 4 ∧ (m = 1 ∨ m = 2)) ∨ (D = 8 ∧ m = 1) := by
  rw [keeps_iff (Nat.mul_pos (by omega) hm)]
  constructor
  · intro h
    have l := Nat.le_of_dvd (by norm_num) h
    have hD8 : D ≤ 8 := le_trans (Nat.le_mul_of_pos_right D hm) l
    have hm2 : m ≤ 2 := by
      by_contra hc
      have : 3 * 3 ≤ D * m := Nat.mul_le_mul hD (by omega)
      omega
    interval_cases D <;> interval_cases m <;> revert h <;> decide
  · rintro (⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩) <;> decide

/-- **The two tests together**: four directions, with one or two entries each. -/
theorem gravity_cuts {D m : ℕ} (hD : 3 ≤ D) (hm : 1 ≤ m) {ε : Fin D → ℝ} (hε : ∀ a, ε a * ε a = 1) :
    (Keeps (D * m) ∧ OneGravity ε) ↔ D = 4 ∧ (m = 1 ∨ m = 2) := by
  rw [mirror_leaves hD hm, oneGravity_iff hD hε]; omega

/-- **Neither test implies the other.** -/
theorem independent : (Keeps (8 * 1) ∧ ¬ OneGravity (fun _ : Fin 8 => (1 : ℝ))) ∧ (¬ Keeps (4 * 3) ∧ OneGravity (fun _ : Fin 4 => (1 : ℝ))) := by
  refine ⟨⟨(mirror_leaves (by norm_num) le_rfl).2 (.inr ⟨rfl, rfl⟩), fun h => ?_⟩, fun h => ?_, (oneGravity_iff (by norm_num) (by simp)).2 rfl⟩
  · have := (oneGravity_iff (n := 8) (by norm_num) (by simp)).1 h
    omega
  · have := (mirror_leaves (by norm_num) (by norm_num)).1 h
    omega

/-- **With two signs for each direction the two tests are one.** -/
theorem two_signs {D : ℕ} (hD : 3 ≤ D) {ε : Fin D → ℝ} (hε : ∀ a, ε a * ε a = 1) : Keeps (D * 2) ↔ OneGravity ε := by
  rw [mirror_leaves hD (by norm_num), oneGravity_iff hD hε]; omega

/-! ## 2. The even sets of directions -/

/-- The even sets of `D` directions. -/
def evens (D : ℕ) : Finset (Finset (Fin D)) := univ.filter fun S => Even S.card

/-- There are `2^(D − 1)`. -/
theorem even_card {D : ℕ} (hD : 1 ≤ D) : (evens D).card = 2 ^ (D - 1) := by
  have : Nonempty (Fin D) := ⟨⟨0, hD⟩⟩
  have h0 : ∑ S : Finset (Fin D), (-1 : ℤ) ^ S.card = 0 := by
    have := sum_powerset_neg_one_pow_card_of_nonempty (x := (univ : Finset (Fin D))) univ_nonempty
    rwa [powerset_univ] at this
  have h1 : ∑ S : Finset (Fin D), ((1 : ℤ) + (-1) ^ S.card) = 2 ^ D := by
    rw [sum_add_distrib, h0, add_zero]; simp
  have h2 : ∑ S : Finset (Fin D), ((1 : ℤ) + (-1) ^ S.card) = 2 * (evens D).card := by
    rw [evens, card_filter, Nat.cast_sum, mul_sum]
    refine sum_congr rfl fun S _ => ?_
    by_cases h : Even S.card
    · rw [h.neg_one_pow, if_pos h]; norm_num
    · rw [(Nat.not_even_iff_odd.1 h).neg_one_pow, if_neg h]; norm_num
  have h3 : (2 : ℤ) * (evens D).card = 2 * 2 ^ (D - 1) := by
    rw [← h2, h1, ← pow_succ']; congr 1; omega
  have h4 : ((evens D).card : ℤ) = 2 ^ (D - 1) := by linarith
  exact_mod_cast h4

/-- **Eight even sets exactly in four directions.** -/
theorem even_eight_iff {D : ℕ} (hD : 1 ≤ D) : (evens D).card = 8 ↔ D = 4 := by
  rw [even_card hD, show 8 = 2 ^ 3 from rfl, Nat.pow_right_injective le_rfl |>.eq_iff]; omega

/-- **What is left over from a plane is a plane exactly in four directions.** -/
theorem across_plane_iff {D : ℕ} (hD : 2 ≤ D) : (∀ S : Finset (Fin D), S.card = 2 → Sᶜ.card = 2) ↔ D = 4 := by
  constructor
  · intro h
    have hc : ({⟨0, by omega⟩, ⟨1, by omega⟩} : Finset (Fin D)).card = 2 := card_pair (by simp)
    have := h _ hc
    rw [card_compl, hc, Fintype.card_fin] at this
    omega
  · rintro rfl S hS
    rw [card_compl, hS, Fintype.card_fin]

/-- **On the even sets the two fours are one condition**, from four directions on: the mirror of the average over the even sets keeps its lattice exactly when a plane has a plane across. -/
theorem same_four {D : ℕ} (hD : 4 ≤ D) : Keeps (evens D).card ↔ ∀ S : Finset (Fin D), S.card = 2 → Sᶜ.card = 2 := by
  rw [across_plane_iff (by omega), even_card (by omega), keeps_iff Nat.one_le_two_pow, show 8 = 2 ^ 3 from rfl, Nat.pow_dvd_pow_iff_le_right (by norm_num)]
  omega

/-- The eight even sets of four directions, in four rows of two: nothing and all, and the three pairs of planes across. -/
def rows : Fin 4 → Fin 2 → Finset (Fin 4) := ![![∅, univ], ![{0, 1}, {2, 3}], ![{0, 2}, {3, 1}], ![{0, 3}, {1, 2}]]

/-- They are all the even sets, each once. -/
theorem rows_even : univ.image (fun p : Fin 4 × Fin 2 => rows p.1 p.2) = evens 4 ∧ Function.Injective fun p : Fin 4 × Fin 2 => rows p.1 p.2 := by
  unfold evens; exact ⟨by decide, by decide⟩

/-- **The sign of a row is the way across.** -/
theorem rows_across (a : Fin 4) (s : Fin 2) : (rows a s)ᶜ = rows a (s + 1) := by revert a s; decide

theorem rows_planes (a : Fin 4) (s : Fin 2) : (rows a s).card = 2 ↔ a ≠ 0 := by revert a s; decide

/-- **The turn of three directions turns the rows as triality turns time and the colours**: both by `ρ4`. -/
theorem rows_turn (a : Fin 4) (s : Fin 2) : (rows a s).image RH.GrassmannCluster.ρ4 = rows (RH.GrassmannCluster.ρ4 a) s ∧
    RH.LisiTriality.tri (RH.ColourTime.frame s a) = RH.ColourTime.frame s (RH.GrassmannCluster.ρ4 a) :=
  ⟨by revert a s; decide, RH.ColourTime.tri_frame s a⟩

/-- **The sign `lc` of `across_iff` joins a plane to the plane left over.** -/
theorem lc_ne_zero_iff {a b : Fin 4} (hab : a ≠ b) (e f : Fin 4) : RH.LeadJoins.lc a b e f ≠ 0 ↔ e ≠ f ∧ ({e, f} : Finset (Fin 4)) = ({a, b} : Finset (Fin 4))ᶜ := by
  have k : ∀ x y : Fin 4, ((y : ℕ) - (x : ℕ) : ℝ) ≠ 0 ↔ x ≠ y := fun x y => by
    rw [sub_ne_zero, Ne, Nat.cast_inj, Fin.val_inj]; exact ne_comm
  simp only [RH.LeadJoins.lc, div_ne_zero_iff, mul_ne_zero_iff, k]
  simp only [show ((12 : ℝ) ≠ 0) = True from by simp, and_true]
  revert a b e f; decide

/-- The rows, `2^(D − 2)`, are as many as the directions only in four, from three on. -/
theorem rows_eq_directions {D : ℕ} (hD : 3 ≤ D) : 2 ^ (D - 2) = D ↔ D = 4 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hD
  rw [show d + 3 - 2 = d + 1 by omega]
  constructor
  · intro h
    by_contra hc
    rcases Nat.lt_or_ge d 1 with h0 | h0
    · obtain rfl : d = 0 := by omega
      norm_num at h
    · obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ d by omega)
      have := Nat.lt_two_pow_self (n := e)
      rw [show e + 2 + 1 = e + 3 by ring, pow_add] at h
      omega
  · intro h
    obtain rfl : d = 1 := by omega
    norm_num

end RH.EightReflection

#print axioms RH.EightReflection.mirror_leaves
#print axioms RH.EightReflection.gravity_cuts
#print axioms RH.EightReflection.independent
#print axioms RH.EightReflection.two_signs
#print axioms RH.EightReflection.even_card
#print axioms RH.EightReflection.even_eight_iff
#print axioms RH.EightReflection.across_plane_iff
#print axioms RH.EightReflection.same_four
#print axioms RH.EightReflection.rows_even
#print axioms RH.EightReflection.rows_across
#print axioms RH.EightReflection.rows_planes
#print axioms RH.EightReflection.rows_turn
#print axioms RH.EightReflection.lc_ne_zero_iff
#print axioms RH.EightReflection.rows_eq_directions
