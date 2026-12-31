import Vendor.Whole.Dec30.ShannonGravity.RingNeighbours

/-!
# What holds the turns: the hand and the names of the three axes, together

Tom, 2026-12-30: "Search the tree's gravity for anything that could hold the links, and test it".

`RingNeighbours.lean`: if each spring may take any image of its neighbour, no turn lasts. Here a point carries marks, and a spring may take only the images that respect them. Two marks are in the tree's gravity.
* **The hand** of the torus: the sign `chi`, which every mirror reverses.
* **The names of the three axes** of the universe. In Bianchi IX the walls of Einstein's equations keep each axis what it is, and the other mirrors exchange the axes (`BianchiNine/Walls.lean`: `wallRefl`, `relabelGroup`).
  `names`: the relabellings whose matrix is `1` modulo `2`. `names_mir_zero`: the wall `Re z = 0`, one of Einstein's, is among them.

**The test.** A ring at the least it can cost has its points on the golden line. A mark holds the turns if no change it allows is free there.
* **`hand_fails`**: the hand alone does not. The golden line goes through the corner `i`, where the quarter turn of the torus is free; it keeps the hand and undoes all the turns.
* **`names_fail`**: the names alone do not. At the same corner the wall `Re z = 0` is free, and among the changes that keep the names is one that undoes all the turns.
* **`both_free`**: together they do. A relabelling that keeps the hand and the names, and is not `1`, leaves no shape at all where it is. **`both_move`**: on the golden line it moves every shape by at least
  `arcosh(13/5) = 1.609…`.
* **`turns_held`**: so with at least two springs to a turn the golden ring is a local minimum, at the energy `(2r log φ)²/N`, though every spring is free to take the nearest image that respects the marks.
  Without the marks there is no such minimum (`RingNeighbours.no_trap`).
* **`turns_fit`**: if the marks are to match all the way round the ring, the number of turns must be a multiple of `6`: one turn reverses the hand and moves the axes round by one. **`fit_107`**: `107` turns do not fit, the ring
  comes back with the hand reversed. The nearest that fit are `102` and `108`.

**What it teaches.** What undoes a turn sits at one corner, the square torus `i`. A free change there is a mirror, which reverses the hand, or the quarter turn, which exchanges two axes. A point of space that knows its hand and its
three axes can use neither. So the turns last if a point is more than its shape: a frame of three named axes with a hand.

**Used by name.** `cosh_keep`, `half_smul`, `half_loop_cost`, `arc`, `dist_arc` (`RingFlux`), `change_free`, `mir`, `close` (`RingAllFluxes`), `chi`, `chi_mul`, `rho` (`BilliardBound`).

**Triviality check.** `both_free` is that `Γ(2)/±1` has no elements of finite order, which is classical. `both_move` rests on `(b + c)² ≠ −bc` for whole numbers not both `0`, that is on `√5`. New is the test itself: which marks the golden line
meets a free change of, and the local minimum.

What is not here: a proof that the matrices `1` modulo `2` are the relabellings that keep the axes of Bianchi IX (it is the reading of `wallRefl` and `relabelGroup`), and that points of space do carry these marks. In Bianchi IX the axes are told apart by the frame; that this holds at each point of the ring, and is kept by the quantum theory, is an assumption, stated as the rule
`rule marks`. The ring can still lose its turns by going far from the golden line, toward a cusp: how high the barrier is, is not computed. Marks modulo `3` hold in a simulation; not proved.
-/

set_option autoImplicit false

attribute [-instance] Classical.decEq Classical.propDecidable

noncomputable section

namespace RH.RingHold

open Set Filter UpperHalfPlane RH.BilliardBound RH.GravityLaw.UnfoldedLattice RH.FluxSum
open RH.RingFlux (half top arc dist_arc cosh_unit cosh_keep exists_gl half_smul half_loop_cost flux_cost)
open RH.GravityLaw.HoleTable (gl gl_val)
open scoped Topology MatrixGroups

variable {n : ℕ}

/-! ## 1. The marks -/

/-- Whole-number matrices modulo `2`. -/
def red : GL (Fin 2) ℤ →* GL (Fin 2) (ZMod 2) := Matrix.GeneralLinearGroup.map (Int.castRingHom (ZMod 2))

/-- A matrix as a relabelling. -/
def toW : GL (Fin 2) ℤ →* W := rho.rangeRestrict

theorem toW_surj : Function.Surjective toW := rho.rangeRestrict_surjective

/-- **The relabellings that keep the names of the three axes**: those of the matrices that are `1` modulo `2`. -/
def names : Subgroup W := red.ker.map toW

instance names_normal : names.Normal := (MonoidHom.normal_ker red).map toW toW_surj

/-- **The relabellings that keep the names and the hand.** -/
def marks : Set W := {g | g ∈ names ∧ chi g = 1}

theorem one_mem_marks : (1 : W) ∈ marks := ⟨names.one_mem, chi_one⟩

/-- The wall `Re z = 0`, a wall of Einstein's equations, keeps the names. -/
theorem names_mir_zero : mir 0 ∈ names := by
  refine ⟨JZ, ?_, rfl⟩
  show red JZ = 1
  refine Units.ext ?_
  ext i j
  fin_cases i <;> fin_cases j <;> decide

/-- The matrix of a relabelling that keeps the names and the hand. -/
theorem marks_matrix {g : W} (hg : g ∈ marks) : ∃ (a b c d : ℤ) (h : a * d - b * c = 1), g = toW (gl a b c d h) ∧ Even b ∧ Even c := by
  obtain ⟨⟨A, hA, hAg⟩, hc⟩ := hg
  have h1 : rho A = g := congrArg Subtype.val hAg
  have hd : A.val.det = 1 := by
    rw [chi_eq h1] at hc
    exact_mod_cast hc
  obtain ⟨a, b, c, d, h, rfl⟩ := exists_gl hd
  have hA' : red (gl a b c d h) = 1 := hA
  have e01 : ((b : ℤ) : ZMod 2) = 0 := by
    have h2 := congrArg (fun M : GL (Fin 2) (ZMod 2) => M.val 0 1) hA'
    have l : (red (gl a b c d h)).val 0 1 = ((b : ℤ) : ZMod 2) := rfl
    have r : (1 : GL (Fin 2) (ZMod 2)).val 0 1 = 0 := rfl
    exact l.symm.trans (h2.trans r)
  have e10 : ((c : ℤ) : ZMod 2) = 0 := by
    have h2 := congrArg (fun M : GL (Fin 2) (ZMod 2) => M.val 1 0) hA'
    have l : (red (gl a b c d h)).val 1 0 = ((c : ℤ) : ZMod 2) := rfl
    have r : (1 : GL (Fin 2) (ZMod 2)).val 1 0 = 0 := rfl
    exact l.symm.trans (h2.trans r)
  exact ⟨a, b, c, d, h, hAg.symm, even_iff_two_dvd.2 ((ZMod.intCast_zmod_eq_zero_iff_dvd b 2).1 e01), even_iff_two_dvd.2 ((ZMod.intCast_zmod_eq_zero_iff_dvd c 2).1 e10)⟩

/-! ## 2. The golden line -/

theorem root_pos : 0 < √5 / 2 := by positivity

/-- **The golden line** by its length, the top at `0`. -/
def line (s : ℝ) : ℍ := arc (1 / 2) (√5 / 2) root_pos s

theorem dist_line (s t : ℝ) : dist (line s) (line t) = |s - t| := dist_arc _ _ _ s t

theorem line_re (s : ℝ) : (line s).re = 1 / 2 + √5 / 2 * (Real.sinh s / Real.cosh s) := rfl
theorem line_im (s : ℝ) : (line s).im = √5 / 2 / Real.cosh s := rfl

theorem sq5 : √(5 : ℝ) ^ 2 = 5 := Real.sq_sqrt (by norm_num)

theorem line_on (s : ℝ) : (line s).re ^ 2 + (line s).im ^ 2 = (line s).re + 1 := by
  have hc := Real.cosh_pos s
  have k := Real.cosh_sq s
  rw [line_re, line_im]
  field_simp
  linear_combination (Real.sinh s ^ 2 + 1) * sq5 - 5 * k

theorem line_zero : line 0 = top := UpperHalfPlane.ext_re_im
  (by rw [line_re, Real.sinh_zero, zero_div, mul_zero, add_zero]; rfl) (by rw [line_im, Real.cosh_zero, div_one]; rfl)

theorem sinh_log : Real.sinh (Real.log Real.goldenRatio) = 1 / 2 ∧ Real.cosh (Real.log Real.goldenRatio) = √5 / 2 := by
  have h1 := Real.inv_goldenRatio
  have h2 := Real.goldenRatio_add_goldenConj
  have h3 := Real.goldenRatio_sub_goldenConj
  constructor
  · rw [Real.sinh_eq, Real.exp_neg, Real.exp_log Real.goldenRatio_pos, h1]; linarith
  · rw [Real.cosh_eq, Real.exp_neg, Real.exp_log Real.goldenRatio_pos, h1]; linarith

/-- The corner `i` is on the golden line, half a turn below the top. -/
theorem line_corner : line (-Real.log Real.goldenRatio) = UpperHalfPlane.I := by
  obtain ⟨h1, h2⟩ := sinh_log
  have h5 : (0 : ℝ) < √5 := by positivity
  refine UpperHalfPlane.ext_re_im ?_ ?_
  · rw [line_re, Real.sinh_neg, Real.cosh_neg, h1, h2, UpperHalfPlane.I_re]; field_simp; norm_num
  · rw [line_im, Real.cosh_neg, h2, UpperHalfPlane.I_im]; field_simp

/-- **A turn moves the golden line along itself by `2 log φ`.** -/
theorem half_line (s : ℝ) : half • line s = line (s + 2 * Real.log Real.goldenRatio) := by
  obtain ⟨h1, h2⟩ := sinh_log
  have hC := Real.cosh_pos s
  have hC' := Real.cosh_pos (s + 2 * Real.log Real.goldenRatio)
  have e1 : Real.cosh (s + 2 * Real.log Real.goldenRatio) = (3 * Real.cosh s + √5 * Real.sinh s) / 2 := by
    rw [Real.cosh_add, cosh_unit, Real.sinh_two_mul, h1, h2]; ring
  have e2 : Real.sinh (s + 2 * Real.log Real.goldenRatio) = (3 * Real.sinh s + √5 * Real.cosh s) / 2 := by
    rw [Real.sinh_add, cosh_unit, Real.sinh_two_mul, h1, h2]; ring
  obtain ⟨g1, g2⟩ := half_smul (line s)
  rw [line_on] at g1 g2
  have hq : 0 < 3 * Real.cosh s + √5 * Real.sinh s := by rw [e1] at hC'; linarith
  have e3 : (line s).re + 1 = (3 * Real.cosh s + √5 * Real.sinh s) / (2 * Real.cosh s) := by rw [line_re]; field_simp; ring
  refine UpperHalfPlane.ext_re_im ?_ ?_
  · have hx : (line s).re = (3 * Real.cosh s + √5 * Real.sinh s) / (2 * Real.cosh s) - 1 := by linarith
    rw [g1, line_re (s + _), e1, e2, hx, sub_add_cancel]
    have hw := sq5
    generalize Real.cosh s = C at *
    generalize Real.sinh s = S at *
    generalize √(5 : ℝ) = w at *
    obtain ⟨q, hqd⟩ : ∃ q, q = 3 * C + w * S := ⟨_, rfl⟩
    rw [← hqd] at hq ⊢
    have k1 : 1 + (q / (2 * C) - 1) / (q / (2 * C)) = 2 - 2 * C / q := by field_simp; ring
    have k2 : 1 / 2 + w / 2 * ((3 * S + w * C) / 2 / (q / 2)) = 2 - 2 * C / q := by
      have k3 : w * (3 * S + w * C) = 3 * q - 4 * C := by rw [hqd]; linear_combination C * hw
      have k4 : w / 2 * ((3 * S + w * C) / 2 / (q / 2)) = w * (3 * S + w * C) / (2 * q) := by field_simp
      rw [k4, k3]; field_simp; ring
    rw [k1, k2]
  · rw [g2, e3, line_im, line_im, e1]
    field_simp

theorem half_pow_line (r : ℕ) (s : ℝ) : half ^ r • line s = line (s + 2 * r * Real.log Real.goldenRatio) := by
  induction r generalizing s with
  | zero => simp
  | succ r ih =>
    rw [pow_succ, mul_smul, half_line, ih]
    congr 1
    push_cast
    ring

/-! ## 3. One mark alone does not hold -/

/-- The least energy, with the first point at the corner `i`. -/
theorem corner_ring (n r : ℕ) : ∃ y : Fin (n + 1) → ℍ, y 0 = UpperHalfPlane.I ∧ couplingLink (close n (half ^ r)) y = (2 * r * Real.log Real.goldenRatio) ^ 2 / (n + 1) := by
  obtain ⟨y, h0, hy⟩ := (flux_cost (close n (half ^ r)) UpperHalfPlane.I).1
  refine ⟨y, h0, ?_⟩
  rw [hy, flux_close, ← line_corner, half_pow_line, dist_line, sq_abs]
  congr 1
  ring

/-- The quarter turn of the torus, `z ↦ −1/z`. -/
def quarter : W := mir 0 * mir 2

theorem quarter_sq : quarter * quarter = 1 := by
  have h : half * (mir 1 * half) = mir 1 := mirror_reverses
  have h1 : half = mir 1 * quarter := half_mirrors
  rw [h1, ← mul_assoc (mir 1) (mir 1), mir_sq, one_mul, mul_assoc] at h
  exact mul_eq_left.1 h

/-- It keeps the hand. -/
theorem chi_quarter : chi quarter = 1 := by rw [quarter, chi_mul, chi_mir, chi_mir]; norm_num

theorem quarter_ne : quarter ≠ 1 := fun h => by
  have h1 : half = mir 1 * quarter := half_mirrors
  rw [h, mul_one] at h1
  have h2 := RH.RingFlux.half_moves 1 top
  rw [pow_one, h1, mir_top, dist_self] at h2
  have := Real.log_pos Real.one_lt_goldenRatio
  push_cast at h2
  linarith

/-- With the quarter turn in its link any number of turns leaves some shape where it is. -/
theorem quarter_undoes (r : ℕ) : ∃ z : ℍ, (quarter * half ^ r) • z = z := by
  have hq : half * (quarter * half) = quarter := by
    have h1 : half = mir 1 * quarter := half_mirrors
    rw [h1, ← mul_assoc quarter (mir 1), ← mul_assoc]
    calc mir 1 * quarter * (quarter * mir 1) * quarter = mir 1 * (quarter * quarter) * mir 1 * quarter := by simp only [mul_assoc]
      _ = quarter := by rw [quarter_sq, mul_one, mir_sq, one_mul]
  induction r using Nat.twoStepInduction with
  | zero => exact ⟨UpperHalfPlane.I, by rw [pow_zero, mul_one]; exact mir_corner⟩
  | one =>
    refine ⟨quarter • top, ?_⟩
    have h1 : half = mir 1 * quarter := half_mirrors
    rw [pow_one, h1, ← mul_smul, mul_assoc, mul_assoc, quarter_sq, mul_one, mul_smul, mir_top]
  | more r ih _ =>
    obtain ⟨z, hz⟩ := ih
    refine ⟨half⁻¹ • z, ?_⟩
    have h2 : half⁻¹ * quarter = quarter * half := by rw [inv_mul_eq_iff_eq_mul, hq]
    have h1 : quarter * half ^ (r + 2) = half⁻¹ * (quarter * half ^ r) * half := by rw [← mul_assoc, h2, pow_succ, pow_succ', mul_assoc, mul_assoc, mul_assoc]
    rw [h1, mul_smul, smul_inv_smul, mul_smul, hz]

theorem flat_of_fixed {g : W} {z : ℍ} (hz : g • z = z) : ∃ y : Fin (n + 1) → ℍ, couplingLink (close n g) y = 0 := by
  obtain ⟨y, -, hy⟩ := (flux_cost (close n g) z).1
  rw [flux_close, hz, dist_self] at hy
  exact ⟨y, by rw [hy]; simp⟩

/-- **The hand alone does not hold the turns.** A ring with `r` turns at the least it can cost can take the quarter turn, which keeps the hand, at no cost to the springs, and what is left can go to `0`. -/
theorem hand_fails (n r : ℕ) : chi quarter = 1 ∧ quarter ≠ 1 ∧ (∃ y : Fin (n + 1) → ℍ, couplingLink (close n (half ^ r)) y = (2 * r * Real.log Real.goldenRatio) ^ 2 / (n + 1) ∧
    couplingLink (close n (quarter * half ^ r)) y = couplingLink (close n (half ^ r)) y) ∧ ∃ y : Fin (n + 1) → ℍ, couplingLink (close n (quarter * half ^ r)) y = 0 := by
  obtain ⟨y, h0, hy⟩ := corner_ring n r
  obtain ⟨z, hz⟩ := quarter_undoes r
  exact ⟨chi_quarter, quarter_ne, ⟨y, hy, change_free _ (by rw [h0]; exact mir_corner)⟩, flat_of_fixed hz⟩

/-- The corner `½ + i√3/2`, where two walls that exchange axes meet. -/
def corner3 : ℍ := ⟨⟨1 / 2, √3 / 2⟩, by show 0 < √3 / 2; positivity⟩

theorem corner3_fixed : (mir 1 * mir 2) • corner3 = corner3 := by
  have h1 : mir 1 • corner3 = corner3 := (RH.GravityLaw.WallCrossing.swaps_fix _).2.1.2 rfl
  have h2 : mir 2 • corner3 = corner3 := (RH.GravityLaw.WallCrossing.swaps_fix _).2.2.2 (by
    rw [RH.GravityLaw.HoleTable.normSq_eq]
    show (1 / 2 : ℝ) ^ 2 + (√3 / 2) ^ 2 = 1
    have h3 : √(3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    linear_combination (1 / 4) * h3)
  rw [mul_smul, h2, h1]

/-- **The names alone do not hold the turns.** At the corner `i` the wall `Re z = 0` keeps the names and is free, and some change that keeps the names leaves a ring that can go to `0`. -/
theorem names_fail (n r : ℕ) : (∃ y : Fin (n + 1) → ℍ, couplingLink (close n (half ^ r)) y = (2 * r * Real.log Real.goldenRatio) ^ 2 / (n + 1) ∧
    mir 0 ∈ names ∧ mir 0 ≠ 1 ∧ couplingLink (close n (mir 0 * half ^ r)) y = couplingLink (close n (half ^ r)) y) ∧
    ∃ s ∈ names, ∃ y : Fin (n + 1) → ℍ, couplingLink (close n (s * half ^ r)) y = 0 := by
  constructor
  · obtain ⟨y, h0, hy⟩ := corner_ring n r
    exact ⟨y, hy, names_mir_zero, mir_ne 0, change_free _ (by rw [h0]; exact (RH.GravityLaw.WallCrossing.swaps_fix _).1.2 (by simp))⟩
  · have h1 : (QuotientGroup.mk' names) (mir 1 * mir 2) = (QuotientGroup.mk' names) half := by
      rw [QuotientGroup.mk'_apply, QuotientGroup.mk'_apply, QuotientGroup.eq, half_mirrors]
      have h2 := names_normal.conj_mem _ names_mir_zero (mir 2)⁻¹
      convert h2 using 1
      group
    refine ⟨(mir 1 * mir 2) ^ r * (half ^ r)⁻¹, ?_, ?_⟩
    · rw [← QuotientGroup.eq_one_iff]
      show (QuotientGroup.mk' names) _ = 1
      rw [map_mul, map_inv, map_pow, map_pow, h1, mul_inv_cancel]
    · rw [inv_mul_cancel_right]
      refine flat_of_fixed (z := corner3) ?_
      induction r with
      | zero => simp
      | succ r ih => rw [pow_succ, mul_smul, corner3_fixed, ih]

/-! ## 4. The two marks together -/

/-- The whole numbers behind it: a matrix that is `1` modulo `2`, with determinant `1`, is `±1`, or has a trace of at least `4` in size, or is a twist with `(d − a)/2 = E`, `E² = −bc`, and `E − b − c` at least `2` in size. -/
theorem marks_cases {a b c d : ℤ} (h : a * d - b * c = 1) (hb : Even b) (hc : Even c) :
    16 ≤ (a + d) ^ 2 ∨ ((a + d) ^ 2 = 4 ∧ ∃ E : ℤ, d - a = 2 * E ∧ E * E = -(b * c) ∧ (4 ≤ (E - b - c) ^ 2 ∨ (b = 0 ∧ c = 0 ∧ a = d))) := by
  obtain ⟨b', rfl⟩ := hb
  obtain ⟨c', rfl⟩ := hc
  have ha : _root_.Odd a := by
    by_contra hn
    obtain ⟨k, rfl⟩ := Int.not_odd_iff_even.1 hn
    have : 2 * (k * d - 2 * (b' * c')) = 1 := by linear_combination h
    omega
  have hd : _root_.Odd d := by
    by_contra hn
    obtain ⟨k, rfl⟩ := Int.not_odd_iff_even.1 hn
    have : 2 * (a * k - 2 * (b' * c')) = 1 := by linear_combination h
    omega
  obtain ⟨k, rfl⟩ := ha
  obtain ⟨m, rfl⟩ := hd
  have h0 : k + m + 1 ≠ 0 := fun h0 => by
    obtain rfl : m = -k - 1 := by linarith
    have : 4 * (k * k + k + b' * c') = -2 := by linear_combination -h
    omega
  by_cases h1 : (k + m + 1) ^ 2 = 1
  · refine Or.inr ⟨by linear_combination 4 * h1, m - k, by ring, ?_, ?_⟩
    · linear_combination h1 - h
    · set E := m - k with hE
      have hEE : E * E = -((b' + b') * (c' + c')) := by rw [hE]; linear_combination h1 - h
      have hev : Even (E - (b' + b') - (c' + c')) := by
        have : Even E := by
          by_contra hn
          obtain ⟨j, hj⟩ := Int.not_even_iff_odd.1 hn
          rw [hj] at hEE
          have : 4 * (j * j + j + b' * c') = -1 := by linear_combination hEE
          omega
        obtain ⟨j, hj⟩ := this
        exact ⟨j - b' - c', by rw [hj]; ring⟩
      obtain ⟨j, hj⟩ := hev
      rcases eq_or_ne j 0 with rfl | hj0
      · right
        have e1 : E = (b' + b') + (c' + c') := by linarith
        rw [e1] at hEE
        have e2 : (2 * b' + 3 * c') ^ 2 = 5 * c' ^ 2 := by nlinarith
        have hc0 : c' = 0 := by
          by_contra hne
          have hne' : (c' : ℝ) ≠ 0 := by exact_mod_cast hne
          have hirr : Irrational √(5 : ℝ) := by exact_mod_cast Nat.Prime.irrational_sqrt (p := 5) (by norm_num)
          have e3 : (((2 * b' + 3 * c' : ℤ) : ℝ) / c') ^ 2 = 5 := by
            rw [div_pow, div_eq_iff (pow_ne_zero 2 hne')]
            exact_mod_cast e2
          refine hirr ⟨|((2 * b' + 3 * c' : ℤ) : ℚ) / c'|, ?_⟩
          push_cast
          rw [← Real.sqrt_sq_eq_abs]
          congr 1
          rw [← e3]
          push_cast
          ring
        subst hc0
        have hb0 : b' = 0 := by nlinarith
        subst hb0
        refine ⟨rfl, rfl, ?_⟩
        linarith
      · left
        rw [hj]
        have : 1 ≤ j ^ 2 := by have := sq_pos_of_ne_zero hj0; omega
        nlinarith
  · left
    have h2 : 1 ≤ (k + m + 1) ^ 2 := by have := sq_pos_of_ne_zero h0; omega
    have h3 : 4 ≤ (k + m + 1) ^ 2 := by
      rcases lt_or_gt_of_ne h0 with h4 | h4
      · have : k + m + 1 ≤ -2 := by
          by_contra h5
          exact h1 (by have : k + m + 1 = -1 := by omega
                       rw [this]; norm_num)
        nlinarith
      · have : 2 ≤ k + m + 1 := by
          by_contra h5
          exact h1 (by have : k + m + 1 = 1 := by omega
                       rw [this]; norm_num)
        nlinarith
    nlinarith

theorem one_of_trivial {a d : ℤ} (h : a * d - 0 * 0 = 1) (had : a = d) : toW (gl a 0 0 d h) = 1 := by
  subst had
  have h1 : a = 1 ∨ a = -1 := by
    have : a * a = 1 := by linarith
    exact mul_self_eq_one_iff.1 this
  refine Subtype.ext ?_
  show rho _ = 1
  rcases h1 with rfl | rfl
  · rw [← map_one rho]
    congr 1
    refine Units.ext ?_
    rw [gl_val]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  · rw [← rho_neg, ← map_one rho]
    congr 1
    refine Units.ext ?_
    rw [Units.val_neg, gl_val]
    ext i j
    fin_cases i <;> fin_cases j <;> simp

/-- **A change that keeps the hand and the names is free nowhere**: if it is not `1` it leaves no shape where it is. -/
theorem both_free {g : W} (hg : g ∈ marks) (hne : g ≠ 1) (z : ℍ) : g • z ≠ z := fun hz => by
  obtain ⟨a, b, c, d, h, rfl, hb, hc⟩ := marks_matrix hg
  have hy := z.im_pos
  have h1 := cosh_keep h z
  have h2 : rho (gl a b c d h) z = z := hz
  rw [h2, dist_self, Real.cosh_zero] at h1
  have h3 : ((c : ℝ) * (z.re ^ 2 + z.im ^ 2) + (d - a) * z.re - b) ^ 2 + (((a : ℝ) + d) ^ 2 - 4) * z.im ^ 2 = 0 := by
    have h4 : (((c : ℝ) * (z.re ^ 2 + z.im ^ 2) + (d - a) * z.re - b) ^ 2 + (((a : ℝ) + d) ^ 2 - 4) * z.im ^ 2) / (2 * z.im ^ 2) = 0 := by linarith
    rcases div_eq_zero_iff.1 h4 with h5 | h5
    · exact h5
    · exact absurd h5 (by positivity)
  rcases marks_cases h hb hc with ht | ⟨ht, E, hE, hEE, h5⟩
  · have ht' : (16 : ℝ) ≤ ((a : ℝ) + d) ^ 2 := by exact_mod_cast ht
    nlinarith [sq_nonneg ((c : ℝ) * (z.re ^ 2 + z.im ^ 2) + (d - a) * z.re - b), mul_pos hy hy]
  · have ht' : ((a : ℝ) + d) ^ 2 = 4 := by exact_mod_cast ht
    have hE' : (d : ℝ) - a = 2 * E := by exact_mod_cast hE
    have hEE' : (E : ℝ) * E = -(b * c) := by exact_mod_cast hEE
    rw [ht', sub_self, zero_mul, add_zero, hE'] at h3
    have h6 : (c : ℝ) * (z.re ^ 2 + z.im ^ 2) + 2 * E * z.re - b = 0 := pow_eq_zero_iff two_ne_zero |>.1 h3
    have h7 : ((c : ℝ) * z.re + E) ^ 2 + (c * z.im) ^ 2 = 0 := by linear_combination (c : ℝ) * h6 + hEE'
    have h8 : (c : ℝ) * z.im = 0 := by
      have := sq_nonneg ((c : ℝ) * z.re + E)
      have := sq_nonneg ((c : ℝ) * z.im)
      exact pow_eq_zero_iff two_ne_zero |>.1 (by linarith)
    have hc0 : c = 0 := by exact_mod_cast (mul_eq_zero.1 h8).resolve_right hy.ne'
    subst hc0
    have hE0 : E = 0 := by
      have : E * E = 0 := by rw [hEE]; ring
      exact mul_self_eq_zero.1 this
    subst hE0
    have hb0 : b = 0 := by
      have : (b : ℝ) = 0 := by push_cast at h6; linarith
      exact_mod_cast this
    subst hb0
    exact hne (one_of_trivial h (by linarith))

/-- **On the golden line it moves every shape by at least `arcosh(13/5)`.** -/
theorem both_move {g : W} (hg : g ∈ marks) (hne : g ≠ 1) {z : ℍ} (hz : z.re ^ 2 + z.im ^ 2 = z.re + 1) : 13 / 5 ≤ Real.cosh (dist z (g • z)) := by
  obtain ⟨a, b, c, d, h, rfl, hb, hc⟩ := marks_matrix hg
  have hy := z.im_pos
  have h1 : Real.cosh (dist z (toW (gl a b c d h) • z)) = _ := cosh_keep h z
  rw [h1, ← sub_le_iff_le_add', le_div_iff₀ (by positivity), hz]
  rcases marks_cases h hb hc with ht | ⟨ht, E, hE, hEE, h5⟩
  · have ht' : (16 : ℝ) ≤ ((a : ℝ) + d) ^ 2 := by exact_mod_cast ht
    nlinarith [sq_nonneg ((c : ℝ) * (z.re + 1) + (d - a) * z.re - b), mul_pos hy hy]
  · rcases h5 with h5 | ⟨rfl, rfl, had⟩
    · have ht' : ((a : ℝ) + d) ^ 2 = 4 := by exact_mod_cast ht
      have hE' : (d : ℝ) - a = 2 * E := by exact_mod_cast hE
      have hEE' : (E : ℝ) * E = -(b * c) := by exact_mod_cast hEE
      have h5' : (4 : ℝ) ≤ ((E : ℝ) - b - c) ^ 2 := by exact_mod_cast h5
      have hy2 : z.im ^ 2 = 1 + z.re - z.re ^ 2 := by linarith
      have key : 5 * ((c : ℝ) * (z.re + 1) + 2 * E * z.re - b) ^ 2 - 4 * z.im ^ 2 * ((E : ℝ) - b - c) ^ 2 = ((3 * c + 2 * E - 2 * b) * z.re + (c + 4 * E + b)) ^ 2 := by
        rw [hy2]
        linear_combination (20 * z.re ^ 2 - 20 * z.re - 20) * hEE'
      rw [ht', hE', sub_self, zero_mul, add_zero]
      nlinarith [sq_nonneg ((3 * (c : ℝ) + 2 * E - 2 * b) * z.re + (c + 4 * E + b)), mul_le_mul_of_nonneg_left h5' (sq_nonneg z.im)]
    · exact absurd (one_of_trivial h had) hne

/-! ## 5. The golden ring is held -/

/-- **The rule**: each spring takes the nearest of the images of its neighbour that the marks allow. -/
def rule (Γ : Set W) (ℓ : Fin (n + 1) → W) (y : Fin (n + 1) → ℍ) : ℝ := ∑ i, (⨅ s : Γ, dist (y i) ((s : W) • ℓ i • y (finRotate (n + 1) i))) ^ 2

/-- The place of the point `i` of the golden ring on the golden line. -/
def place (n r : ℕ) (i : Fin (n + 1)) : ℝ := if (i : ℕ) = 0 then 0 else i * (2 * r * Real.log Real.goldenRatio / (n + 1)) - 2 * r * Real.log Real.goldenRatio

/-- **The golden ring**: `n + 1` points at equal steps on the golden line, that close up with `r` turns. -/
def goldRing (n r : ℕ) (i : Fin (n + 1)) : ℍ := line (place n r i)

theorem close_zero (g : W) : close n g 0 = g := rfl
theorem close_ne (g : W) {i : Fin (n + 1)} (h : (i : ℕ) ≠ 0) : close n g i = 1 := by
  obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.2 (fun h0 : i = 0 => h (by rw [h0]; rfl))
  rfl

/-- Each spring of the golden ring joins two points of the golden line one step apart. -/
theorem goldRing_link (n r : ℕ) (i : Fin (n + 1)) : close n (half ^ r) i • goldRing n r (finRotate (n + 1) i) = line (place n r i + 2 * r * Real.log Real.goldenRatio / (n + 1)) := by
  have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  set D := 2 * r * Real.log Real.goldenRatio with hD
  refine Fin.lastCases ?_ (fun j => ?_) i
  · rw [finRotate_last, goldRing, show place n r 0 = 0 from if_pos rfl]
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · show half ^ r • line 0 = _
      rw [half_pow_line, show place 0 r (Fin.last 0) = 0 from if_pos rfl]
      congr 1
      rw [← hD]; simp
    · rw [close_ne _ (by rw [Fin.val_last]; omega), one_smul, place, if_neg (by rw [Fin.val_last]; omega), Fin.val_last, ← hD]
      congr 1
      field_simp
      ring
  · rw [finRotate_apply, Fin.coeSucc_eq_succ, goldRing, place, if_neg (by rw [Fin.val_succ]; omega), Fin.val_succ, ← hD]
    by_cases h0 : (j : ℕ) = 0
    · have h1 : (Fin.castSucc j : Fin (n + 1)) = 0 ∨ n = 0 := by
        rcases Nat.eq_zero_or_pos n with h | h
        · exact Or.inr h
        · exact Or.inl (Fin.ext (by rw [Fin.val_castSucc, h0]; rfl))
      have h2 : close n (half ^ r) (Fin.castSucc j) = half ^ r := by
        have : (Fin.castSucc j : Fin (n + 1)) = 0 := Fin.ext (by rw [Fin.val_castSucc, h0]; rfl)
        rw [this]; rfl
      rw [h2, half_pow_line, place, if_pos (by rw [Fin.val_castSucc, h0]), h0, ← hD]
      congr 1
      push_cast
      ring
    · rw [close_ne _ (by rwa [Fin.val_castSucc]), one_smul, place, if_neg (by rwa [Fin.val_castSucc]), Fin.val_castSucc, ← hD]
      congr 1
      push_cast
      ring

theorem goldRing_energy (n r : ℕ) : couplingLink (close n (half ^ r)) (goldRing n r) = (2 * r * Real.log Real.goldenRatio) ^ 2 / (n + 1) := by
  have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  have e : ∀ i, dist (goldRing n r i) (close n (half ^ r) i • goldRing n r (finRotate (n + 1) i)) ^ 2 = (2 * r * Real.log Real.goldenRatio / (n + 1)) ^ 2 := fun i => by
    rw [goldRing_link, goldRing, dist_line, sq_abs]; ring
  rw [couplingLink, Finset.sum_congr rfl fun i _ => e i, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  field_simp

theorem move_ge {g : W} (hg : g ∈ marks) (hne : g ≠ 1) {z : ℍ} (hz : z.re ^ 2 + z.im ^ 2 = z.re + 1) : Real.arcosh (13 / 5) ≤ dist z (g • z) := by
  by_contra hn
  have h1 := both_move hg hne hz
  have h2 : Real.cosh (dist z (g • z)) < Real.cosh (Real.arcosh (13 / 5)) := by
    rw [Real.cosh_lt_cosh, abs_of_nonneg dist_nonneg, abs_of_nonneg (Real.arcosh_nonneg (by norm_num))]
    exact not_le.1 hn
  rw [Real.cosh_arcosh (by norm_num)] at h2
  linarith

/-- Near the golden ring every spring keeps its image. -/
theorem rule_near {r : ℕ} (hn : 2 * r ≤ n + 1) : ∀ᶠ y in 𝓝 (goldRing n r), rule marks (close n (half ^ r)) y = couplingLink (close n (half ^ r)) y := by
  have hφ := Real.log_pos Real.one_lt_goldenRatio
  have hn0 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  set h := 2 * r * Real.log Real.goldenRatio / ((n : ℝ) + 1) with hh
  have h0 : 0 ≤ h := by positivity
  have h1 : 2 * h < Real.arcosh (13 / 5) := by
    have h2 : 2 * h ≤ 2 * Real.log Real.goldenRatio := by
      have : (2 * r : ℝ) ≤ n + 1 := by exact_mod_cast hn
      rw [hh]
      have h3 : 2 * r * Real.log Real.goldenRatio / ((n : ℝ) + 1) ≤ Real.log Real.goldenRatio := by
        rw [div_le_iff₀ hn0]; nlinarith
      linarith
    refine h2.trans_lt ?_
    have h4 : Real.cosh (2 * Real.log Real.goldenRatio) < Real.cosh (Real.arcosh (13 / 5)) := by rw [cosh_unit, Real.cosh_arcosh (by norm_num)]; norm_num
    rwa [Real.cosh_lt_cosh, abs_of_nonneg (by positivity), abs_of_nonneg (Real.arcosh_nonneg (by norm_num))] at h4
  have key : ∀ i, ∀ᶠ y in 𝓝 (goldRing n r), 2 * dist (y i) (close n (half ^ r) i • y (finRotate (n + 1) i)) +
      2 * dist (close n (half ^ r) i • goldRing n r (finRotate (n + 1) i)) (close n (half ^ r) i • y (finRotate (n + 1) i)) < Real.arcosh (13 / 5) := fun i => by
    have c1 : Continuous fun y : Fin (n + 1) → ℍ => close n (half ^ r) i • y (finRotate (n + 1) i) := (continuous_const_smul _).comp (continuous_apply _)
    have c2 : Continuous fun y : Fin (n + 1) → ℍ => 2 * dist (y i) (close n (half ^ r) i • y (finRotate (n + 1) i)) +
        2 * dist (close n (half ^ r) i • goldRing n r (finRotate (n + 1) i)) (close n (half ^ r) i • y (finRotate (n + 1) i)) :=
      (continuous_const.mul ((continuous_apply i).dist c1)).add (continuous_const.mul (continuous_const.dist c1))
    refine c2.continuousAt.eventually_lt continuousAt_const ?_
    simp only [dist_self, mul_zero, add_zero]
    rw [goldRing_link, goldRing, dist_line, ← hh]
    have : |place n r i - (place n r i + h)| = h := by rw [sub_add_cancel_left, abs_neg, abs_of_nonneg h0]
    rwa [this]
  filter_upwards [eventually_all.2 key] with y hy
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  set w := close n (half ^ r) i • y (finRotate (n + 1) i) with hw
  set w₀ := close n (half ^ r) i • goldRing n r (finRotate (n + 1) i) with hw₀
  have hon : w₀.re ^ 2 + w₀.im ^ 2 = w₀.re + 1 := by rw [hw₀, goldRing_link]; exact line_on _
  have : Nonempty marks := ⟨⟨1, one_mem_marks⟩⟩
  refine le_antisymm ?_ (le_ciInf fun s => ?_)
  · have h2 := ciInf_le (f := fun s : marks => dist (y i) ((s : W) • w)) ⟨0, by rintro _ ⟨s, rfl⟩; exact dist_nonneg⟩ ⟨1, one_mem_marks⟩
    simpa using h2
  · by_cases hs : (s : W) = 1
    · rw [hs, one_smul]
    · have h2 := move_ge s.2 hs hon
      have h3 := hy i
      have t1 := dist_triangle w₀ w ((s : W) • w₀)
      have t2 := dist_triangle w ((s : W) • w) ((s : W) • w₀)
      have t3 := dist_triangle w (y i) ((s : W) • w)
      rw [dist_smul, dist_comm w w₀] at t2
      rw [dist_comm w (y i)] at t3
      linarith

/-- **The hand and the names hold the turns.** With at least two springs to a turn the golden ring with `r ≥ 1` turns is a local minimum of the energy, at `(2r log φ)²/N > 0`, though each spring takes the nearest image of its neighbour
that the marks allow. -/
theorem turns_held {r : ℕ} (hr : 1 ≤ r) (hn : 2 * r ≤ n + 1) : IsLocalMin (rule marks (close n (half ^ r))) (goldRing n r) ∧
    rule marks (close n (half ^ r)) (goldRing n r) = (2 * r * Real.log Real.goldenRatio) ^ 2 / (n + 1) ∧ 0 < (2 * r * Real.log Real.goldenRatio) ^ 2 / ((n : ℝ) + 1) := by
  have h1 := rule_near (n := n) hn
  have h2 : rule marks (close n (half ^ r)) (goldRing n r) = (2 * r * Real.log Real.goldenRatio) ^ 2 / (n + 1) := by rw [h1.self_of_nhds, goldRing_energy]
  refine ⟨?_, h2, ?_⟩
  · filter_upwards [h1] with y hy
    rw [h2, hy]
    exact (half_loop_cost (ℓ := close n (half ^ r)) (flux_close _)).2 ⟨y, rfl⟩
  · have hφ := Real.log_pos Real.one_lt_goldenRatio
    have : (1 : ℝ) ≤ r := by exact_mod_cast hr
    positivity

/-! ## 6. Going all the way round -/

/-- A matrix gives a relabelling that keeps the names exactly when it is `1` modulo `2`. -/
theorem names_iff (A : GL (Fin 2) ℤ) : toW A ∈ names ↔ red A = 1 := by
  refine ⟨?_, fun h => ⟨A, h, rfl⟩⟩
  rintro ⟨B, hB, hBA⟩
  have h1 : rho B = rho A := congrArg Subtype.val hBA
  have hB' : red B = 1 := hB
  rcases rho_eq_rho h1 with rfl | rfl
  · exact hB'
  · refine Units.ext ?_
    have h2 := congrArg Units.val hB'
    ext i j
    have h3 : (red (-B)).val i j = -(red B).val i j := by
      show (((-B).val i j : ℤ) : ZMod 2) = -((B.val i j : ℤ) : ZMod 2)
      rw [Units.val_neg, Matrix.neg_apply, Int.cast_neg]
    rw [h3, ← ZMod.neg_eq_self_mod_two ((1 : GL (Fin 2) (ZMod 2)).val i j), h2]

/-- `r` turns have the sign `(−1)^r`: each turn reverses the hand. -/
theorem chi_turns (r : ℕ) : chi (half ^ r) = (-1) ^ r := by
  induction r with
  | zero => rw [pow_zero, pow_zero, chi_one]
  | succ r ih => rw [pow_succ, chi_mul, ih, RH.RingFlux.chi_half, pow_succ]

/-- **The marks fit all the way round the ring only for a number of turns that `6` divides.** One turn reverses the hand and moves the three axes round by one. -/
theorem turns_fit (r : ℕ) : half ^ r ∈ marks ↔ 6 ∣ r := by
  have h1 : half = toW (RH.GravityLaw.WallCrossing.shearZ 1 * RH.GravityLaw.WallCrossing.swapZ) := rfl
  have h3 : orderOf (red (RH.GravityLaw.WallCrossing.shearZ 1 * RH.GravityLaw.WallCrossing.swapZ)) = 3 := by
    refine orderOf_eq_prime (p := 3) ?_ ?_
    · refine Units.ext ?_
      decide
    · intro h
      have := congrArg (fun M : GL (Fin 2) (ZMod 2) => M.val 0 1) h
      exact absurd this (by decide)
  have hn : half ^ r ∈ names ↔ 3 ∣ r := by rw [h1, ← map_pow, names_iff, map_pow, ← orderOf_dvd_iff_pow_eq_one, h3]
  have he : chi (half ^ r) = 1 ↔ 2 ∣ r := by
    rw [chi_turns, ← even_iff_two_dvd]
    exact neg_one_pow_eq_one_iff_even (by norm_num)
  show half ^ r ∈ names ∧ chi (half ^ r) = 1 ↔ _
  rw [hn, he]
  omega

/-- **`107` turns do not fit**: the ring comes back with the hand reversed. -/
theorem fit_107 : half ^ 107 ∉ marks ∧ chi (half ^ 107) = -1 := by
  refine ⟨fun h => absurd ((turns_fit 107).1 h) (by norm_num), ?_⟩
  rw [chi_turns]
  exact _root_.Odd.neg_one_pow (by decide)

end RH.RingHold
