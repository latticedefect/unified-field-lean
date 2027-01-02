import Vendor.Whole.Jan02.NightSpace.CrystalGrowth
import Vendor.Whole.Dec30.ThesisCh9.Checks

/-!
# No ball of the crystal holds 137 or 144 places

**In plain words.** Take a place of the close packing and count all places within some distance. The count goes 1, 13, 19, 43, 55, 79, 87, 135, 141, 177, and then only up. So it is never 137, and never 144. Where the derivation chain reads 137 and 144 as the count of such a ball (its §§3.1.4 and 3.2.4), the reading is corrected here.

* **`first_balls`**: the ten counts, at the squared distances 0, 2, …, 18 (the nearest neighbours are at 2). **`balls_from_shells`**: they are the sums of `RH.ThesisCh9.fcc_shells`.
* **`gaps`**: every ball, of any real radius, holds at most 135 places, or 141, or at least 177. **`never`**: so never 137, 144 or 147.
* **`inside_three`**: nearer than three steps: 141; at three steps: 36 more; 177 in all.
* **`two_is_ball`**: the cuboctahedron of size 2 is a ball, of 55 places. Size 3, with 147, is not one (`never`).

**What it teaches.** The crystal's two ways to grow, by steps and by distance, agree at 1, 13 and 55 and part at the third layer.

**What it is not.** It says nothing against the derivation of `α`, which does not use the count of a ball. Balls about a hole of the crystal are not counted here.

**Triviality check.** The counts are three finite checks on a box of 729 places; that the count grows with the radius does the rest.
-/

set_option autoImplicit false

namespace RH.NightSpace.CrystalBalls

open Finset Thermo47 RH.NightSpace.CrystalGrowth

/-- The places of the crystal whose squared distance from the origin is at most `R`. -/
def ball (R : ℝ) : Set (ℤ × ℤ × ℤ) := {v | ssum v % 2 = 0 ∧ (nrm v : ℝ) ≤ R}

/-- The box `[−4, 4]³`. -/
noncomputable def box : Finset (ℤ × ℤ × ℤ) := Icc (-4) 4 ×ˢ (Icc (-4) 4 ×ˢ Icc (-4) 4)

/-- The places within the squared distance `N`, as a list in the box. -/
noncomputable def inside (N : ℤ) : Finset (ℤ × ℤ × ℤ) := box.filter fun v => ssum v % 2 = 0 ∧ nrm v ≤ N

theorem ball_eq {R : ℝ} {N : ℤ} (h0 : ⌊R⌋ = N) (h : N ≤ 24) : ball R = (inside N : Set (ℤ × ℤ × ℤ)) := by
  ext ⟨x, y, z⟩
  have e : ((nrm (x, y, z) : ℤ) : ℝ) ≤ R ↔ nrm (x, y, z) ≤ N := by rw [← h0, Int.le_floor]
  simp only [ball, Set.mem_ofPred_eq, e, inside, box, Finset.coe_filter, Finset.mem_product, Finset.mem_Icc]
  refine ⟨fun k => ⟨?_, k⟩, fun k => k.2⟩
  have k2 : x ^ 2 + y ^ 2 + z ^ 2 ≤ 24 := k.2.trans h
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg z]

theorem ncard_ball {R : ℝ} {N : ℤ} (h0 : ⌊R⌋ = N) (h : N ≤ 24) : (ball R).ncard = (inside N).card := by
  rw [ball_eq h0 h, Set.ncard_coe_finset]

/-- **The first ten counts.** -/
theorem first_balls : (List.range 10).map (fun k : ℕ => (inside (2 * (k : ℤ))).card) = [1, 13, 19, 43, 55, 79, 87, 135, 141, 177] := by
  decide +kernel

/-- They are the sums of the tree's shells. -/
theorem balls_from_shells : (List.range 10).map (fun k : ℕ => (inside (2 * (k : ℤ))).card) =
    (List.range 10).map fun k => 1 + (((List.range 15).map fun j : ℕ => RH.ThesisCh9.fccShell (2 * ((j : ℤ) + 1))).take k).sum := by
  rw [first_balls]
  simp only [RH.ThesisCh9.fcc_shells]
  decide

theorem inside_fifteen : (inside 15).card = 135 := by decide +kernel
theorem inside_sixteen : (inside 16).card = 141 := by decide +kernel
theorem inside_seventeen : (inside 17).card = 141 := by decide +kernel
theorem inside_eighteen : (inside 18).card = 177 := by decide +kernel

theorem inside_mono {N M : ℤ} (h : N ≤ M) : (inside N).card ≤ (inside M).card :=
  Finset.card_le_card fun v hv => by
    simp only [inside, Finset.mem_filter] at hv ⊢
    exact ⟨hv.1, hv.2.1, hv.2.2.trans h⟩

/-- A ball is finite. -/
theorem ball_finite (R : ℝ) : (ball R).Finite := by
  refine Set.Finite.subset ((Icc (-(|⌊R⌋| + 1)) (|⌊R⌋| + 1) ×ˢ (Icc (-(|⌊R⌋| + 1)) (|⌊R⌋| + 1) ×ˢ Icc (-(|⌊R⌋| + 1)) (|⌊R⌋| + 1))).finite_toSet) ?_
  rintro ⟨x, y, z⟩ ⟨-, h⟩
  have k : x ^ 2 + y ^ 2 + z ^ 2 ≤ |⌊R⌋| := (Int.le_floor.2 h).trans (le_abs_self _)
  have b : ∀ w : ℤ, w ^ 2 ≤ |⌊R⌋| → -(|⌊R⌋| + 1) ≤ w ∧ w ≤ |⌊R⌋| + 1 := fun w hw => by constructor <;> nlinarith
  simp only [Finset.coe_product, Set.mem_prod, Finset.coe_Icc, Set.mem_Icc]
  exact ⟨b x (by nlinarith [sq_nonneg y, sq_nonneg z]), b y (by nlinarith [sq_nonneg x, sq_nonneg z]), b z (by nlinarith [sq_nonneg x, sq_nonneg y])⟩

/-- **Every ball about a place holds at most 135 places, or 141, or at least 177.** -/
theorem gaps (R : ℝ) : (ball R).ncard ≤ 135 ∨ (ball R).ncard = 141 ∨ 177 ≤ (ball R).ncard := by
  rcases lt_or_ge ⌊R⌋ 16 with h | h
  · left
    rw [ncard_ball rfl (by omega), ← inside_fifteen]
    exact inside_mono (by omega)
  · rcases lt_or_ge ⌊R⌋ 18 with h' | h'
    · right; left
      rw [ncard_ball rfl (by omega)]
      exact le_antisymm ((inside_mono (by omega)).trans inside_seventeen.le) (inside_sixteen.ge.trans (inside_mono h))
    · right; right
      have e : ⌊(18 : ℝ)⌋ = 18 := by norm_num
      rw [← inside_eighteen, ← ncard_ball e (by norm_num)]
      refine Set.ncard_le_ncard (fun v hv => ⟨hv.1, hv.2.trans ?_⟩) (ball_finite R)
      exact_mod_cast Int.le_floor.1 h'

/-- **No ball about a place holds 137, 144 or 147 places.** -/
theorem never (R : ℝ) : (ball R).ncard ≠ 137 ∧ (ball R).ncard ≠ 144 ∧ (ball R).ncard ≠ 147 := by
  have := gaps R
  refine ⟨?_, ?_, ?_⟩ <;> omega

/-- **Within three steps.** A step has the squared length 2, so three steps have 18: 141 places nearer, 36 there, 177 in all. -/
theorem inside_three : {v | ssum v % 2 = 0 ∧ nrm v < 18}.ncard = 141 ∧ {v | ssum v % 2 = 0 ∧ nrm v = 18}.ncard = 36 ∧ (ball 18).ncard = 177 := by
  have e : ⌊(18 : ℝ)⌋ = 18 := by norm_num
  have e' : ⌊(17 : ℝ)⌋ = 17 := by norm_num
  have h18 : (ball 18).ncard = 177 := by rw [ncard_ball e (by norm_num), inside_eighteen]
  have h17 : (ball 17).ncard = 141 := by rw [ncard_ball e' (by norm_num), inside_seventeen]
  have s : {v | ssum v % 2 = 0 ∧ nrm v < 18} = ball 17 := by
    ext v
    have : ((nrm v : ℤ) : ℝ) ≤ 17 ↔ nrm v < 18 := by
      rw [show (17 : ℝ) = ((17 : ℤ) : ℝ) by norm_num, Int.cast_le]; omega
    simp only [ball, Set.mem_ofPred_eq, this]
  have d : {v | ssum v % 2 = 0 ∧ nrm v = 18} = ball 18 \ ball 17 := by
    rw [← s]
    ext v
    have : ((nrm v : ℤ) : ℝ) ≤ 18 ↔ nrm v ≤ 18 := by
      rw [show (18 : ℝ) = ((18 : ℤ) : ℝ) by norm_num, Int.cast_le]
    simp only [ball, Set.mem_ofPred_eq, Set.mem_sdiff, this]
    omega
  refine ⟨by rw [s, h17], ?_, h18⟩
  have k := Set.ncard_sdiff_add_ncard_of_subset (show ball 17 ⊆ ball 18 from fun v hv => ⟨hv.1, hv.2.trans (by norm_num)⟩) (ball_finite 18)
  rw [d]; omega

/-- **The cuboctahedron of size 2 is the ball of 55 places.** -/
theorem two_is_ball : {v | inCuboct 2 v} = ball 8 ∧ (ball 8).ncard = 55 := by
  have h : {v | inCuboct 2 v} = ball 8 := by
    ext ⟨x, y, z⟩
    have e : ((nrm (x, y, z) : ℤ) : ℝ) ≤ 8 ↔ nrm (x, y, z) ≤ 8 := by
      rw [show (8 : ℝ) = ((8 : ℤ) : ℝ) by norm_num, Int.cast_le]
    have key : ∀ x ∈ Icc (-2 : ℤ) 2, ∀ y ∈ Icc (-2 : ℤ) 2, ∀ z ∈ Icc (-2 : ℤ) 2,
        ((x + y + z) % 2 = 0 ∧ |x| ≤ 2 ∧ |y| ≤ 2 ∧ |z| ≤ 2 ∧ |x| + |y| + |z| ≤ 2 * 2) ↔ ((x + y + z) % 2 = 0 ∧ x ^ 2 + y ^ 2 + z ^ 2 ≤ 8) := by decide +kernel
    simp only [ball, Set.mem_ofPred_eq, e]
    simp only [inCuboct, ssum, nrm]
    constructor
    · intro k
      exact (key x (Finset.mem_Icc.2 (abs_le.1 k.2.1)) y (Finset.mem_Icc.2 (abs_le.1 k.2.2.1)) z (Finset.mem_Icc.2 (abs_le.1 k.2.2.2.1))).1 k
    · intro k
      have k2 := k.2
      refine (key x (Finset.mem_Icc.2 ⟨?_, ?_⟩) y (Finset.mem_Icc.2 ⟨?_, ?_⟩) z (Finset.mem_Icc.2 ⟨?_, ?_⟩)).2 k <;> nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg z]
  exact ⟨h, by rw [← h]; exact first_four.2.2.1⟩

end RH.NightSpace.CrystalBalls

#print axioms RH.NightSpace.CrystalBalls.first_balls
#print axioms RH.NightSpace.CrystalBalls.balls_from_shells
#print axioms RH.NightSpace.CrystalBalls.gaps
#print axioms RH.NightSpace.CrystalBalls.never
#print axioms RH.NightSpace.CrystalBalls.inside_three
#print axioms RH.NightSpace.CrystalBalls.two_is_ball
