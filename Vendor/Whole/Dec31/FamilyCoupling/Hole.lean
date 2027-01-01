import Vendor.Whole.Dec31.FamilyCoupling.Phase
import Vendor.Whole.Dec25.AbcStacking.ColourHole

/-!
# The size of the hand is the spin of a hole

Tom, 2026-12-31: "search the tree for what sets the size of the hand"; "Prove it".

`Phase.lean`: the phase of a turn `μ` has the tangent `Im μ / Re μ`, its hand over its fair part, and nothing fair sets it. Here that number is a hole's.

**What the tree had**, used by name: the hole of three faces `p > q > r`, `M = √(p − r)`, `a = √(p − q)`, `D = √(q − r)` (`RH.HoleComplexTime.universe_gap`), its one time (`hole_time`, `hasTime_iff`, `shape`), its mass and spin as a sum over four crystals (`RH.ColourStack.hole_is_four_crystals`), Legendre's `j`
(`RH.CMCorners.jLegendre`). The faces are now the three levels of a turn, and this is one more use of `levels_are_stack`.

* `gaps`: the levels are `2f, −f − √3 t, −f + √3 t` for `μ = f + it`; the hole `holeM μ`, `holeA μ` has `M² = 3f + √3 t`, `a² = 3f − √3 t`. `hole_is_kerr`: for `0 < t < √3 f` it is a spinning hole below the greatest spin, and its gap `D` is the root of the smaller gap between the levels.
* **`hand_is_spin`**: `t/f = √3 (M² − a²)/(M² + a²)`. **`spin_is_hand`**: `(a/M)² = (√3 f − t)/(√3 f + t)`. So the one determines the other. **`every_hole`**: every hole `0 < a < M` is the hole of exactly one such turn.
* **`e8_hand_is_spin`**: for `E₈`'s coupling at the Higgs value `t` beside the fair part `f` the tangent of the phase is `√3 (M² − a²)/(M² + a²)`.
* **`roots_give_spin`**: with any common part `c`, the roots `c + E_j` of three masses have `(middle − least)/(greatest − least) = 1 − (a/M)²`. The common part drops out.
* **`hole_time_j`**: the time `y` of the hole has `jLegendre (shape y) · sin²(3 arg μ) = 1728`: the `j` of `phase_is_j` is the hole's.
* **`size_is_crystals`**: `9 |μ|² = c⁴ · fourSum y`, `c` the mean of `D` and `M`: the size of the turn is the sum over four close-packed crystals at the time of the hole.
* **`no_hand_extremal`**: no hand is the greatest spin, `a = M`.
* **`three_thirteenths`**: a gap ratio `3/13` is a hand of `3√3/23` of the fair part.

**What it teaches.** The fair part and the hand are the sum and the difference of `M²` and `a²`. A hole at the greatest spin has no hand here, and the slower it turns the larger the hand. So "how big is the hand" is "how far below the greatest spin is the hole".

**Triviality check.** `hand_is_spin` is two lines of algebra on the gaps of three numbers, and the map from three numbers to a hole is a definition of `DoublingHole.lean`. New is that the number left open by `Phase.lean` is this spin.

**What is not here.** A reason for a value of the spin. For e, μ, τ it is `a/M = 0.877`, the gap ratio `0.230803 ± 0.000006`; the origin document's weak angle `3/13 = 0.230769` is near it and misses it by 5.6 times the error (in numbers, not in Lean). That nature has such a hole: it is a name for three numbers. This spin is not
the spin of the nodes in `RH.TurnHand.node_rate`: there the hand is the rate of an extremal hole, and here an extremal hole has none.
-/

set_option autoImplicit false

noncomputable section

namespace RH.FamilyCoupling

open Finset Matrix Complex RH.TurnCost RH.TurnHand RH.HoleComplexTime

/-- The mass of the hole of a turn: the root of the greatest gap between its levels. -/
def holeM (μ : ℂ) : ℝ := √(restE μ 0 - restE μ 1)

/-- Its spin: the root of the gap between the greatest level and the middle one. -/
def holeA (μ : ℂ) : ℝ := √(restE μ 0 - restE μ 2)

theorem gaps (μ : ℂ) : restE μ 0 - restE μ 1 = 3 * μ.re + √3 * μ.im ∧ restE μ 0 - restE μ 2 = 3 * μ.re - √3 * μ.im ∧ restE μ 2 - restE μ 1 = 2 * √3 * μ.im := by
  rw [restE_zero, restE_one, restE_two]
  refine ⟨?_, ?_, ?_⟩ <;> ring

section
variable {μ : ℂ} (h0 : 0 < μ.im) (h1 : μ.im < √3 * μ.re)
include h0 h1

theorem re_pos : 0 < μ.re := pos_of_mul_pos_right (h0.trans h1) (by positivity)

theorem gap_pos : 0 < 3 * μ.re - √3 * μ.im := by
  have s := sq3
  have k : √3 * μ.im < √3 * (√3 * μ.re) := mul_lt_mul_of_pos_left h1 (by positivity)
  have e : √3 * (√3 * μ.re) = 3 * μ.re := by rw [← mul_assoc, s]
  linarith

theorem holeM_sq : holeM μ ^ 2 = 3 * μ.re + √3 * μ.im := by
  have f := re_pos h0 h1
  rw [holeM, (gaps μ).1, Real.sq_sqrt (by positivity)]

theorem holeA_sq : holeA μ ^ 2 = 3 * μ.re - √3 * μ.im := by
  rw [holeA, (gaps μ).2.1, Real.sq_sqrt (gap_pos h0 h1).le]

/-- **The hole of a turn is a spinning hole below the greatest spin.** -/
theorem hole_is_kerr : 0 < holeA μ ∧ holeA μ < holeM μ ∧ RH.KerrComplexTime.D (holeM μ) (holeA μ) = √(restE μ 2 - restE μ 1) := by
  obtain ⟨g1, g2, g3⟩ := gaps μ
  have t : 0 < √3 * μ.im := by positivity
  have g := gap_pos h0 h1
  exact universe_gap (p := restE μ 0) (q := restE μ 2) (r := restE μ 1) (by linarith) (by linarith)

/-- **The size of the hand is the spin of the hole.** -/
theorem hand_is_spin : μ.im / μ.re = √3 * (holeM μ ^ 2 - holeA μ ^ 2) / (holeM μ ^ 2 + holeA μ ^ 2) := by
  have f := re_pos h0 h1
  have s := sq3
  rw [holeM_sq h0 h1, holeA_sq h0 h1, show 3 * μ.re + √3 * μ.im + (3 * μ.re - √3 * μ.im) = 6 * μ.re by ring, div_eq_div_iff f.ne' (by positivity)]
  linear_combination (-2 * μ.im * μ.re) * s

/-- **And the spin from the hand.** -/
theorem spin_is_hand : (holeA μ / holeM μ) ^ 2 = (√3 * μ.re - μ.im) / (√3 * μ.re + μ.im) := by
  have f := re_pos h0 h1
  have s := sq3
  rw [div_pow, holeM_sq h0 h1, holeA_sq h0 h1, div_eq_div_iff (by positivity) (by positivity)]
  linear_combination (-2 * μ.re * μ.im) * s

/-- The three masses give the spin, whatever the common part of their roots. -/
theorem roots_give_spin (c : ℝ) : ((c + restE μ 2) - (c + restE μ 1)) / ((c + restE μ 0) - (c + restE μ 1)) = 1 - (holeA μ / holeM μ) ^ 2 := by
  have f := re_pos h0 h1
  obtain ⟨g1, g2, g3⟩ := gaps μ
  have m : 3 * μ.re + √3 * μ.im ≠ 0 := by positivity
  rw [div_pow, holeM_sq h0 h1, holeA_sq h0 h1, add_sub_add_left_eq_sub, add_sub_add_left_eq_sub, g1, g3]
  field_simp
  ring

/-- **The `j` of the phase is the hole's `j` at its time.** -/
theorem hole_time_j : ∃! y : ℝ, HasTime (holeM μ) (holeA μ) y ∧ RH.CMCorners.jLegendre (shape y) * Real.sin (3 * arg μ) ^ 2 = 1728 := by
  have f := re_pos h0 h1
  have s := sq3
  obtain ⟨a0, aM, -⟩ := hole_is_kerr h0 h1
  obtain ⟨y, hy, u⟩ := hole_time aM a0
  refine ⟨y, ⟨hy, ?_⟩, fun z hz => u z hz.1⟩
  have e := (hasTime_iff aM a0 hy.1).1 hy
  have n : 0 < ‖μ‖ := norm_pos_iff.2 fun z => h0.ne' (by rw [z]; rfl)
  have n2 : ‖μ‖ ^ 2 = μ.re ^ 2 + μ.im ^ 2 := by rw [← normSq_eq_norm_sq, normSq_apply]; ring
  have c := (cube_polar μ).2
  rw [im_cube] at c
  have c2 : (‖μ‖ ^ 2) ^ 3 * Real.sin (3 * arg μ) ^ 2 = (3 * μ.re ^ 2 * μ.im - μ.im ^ 3) ^ 2 := by rw [c]; ring
  rw [← e, spin_is_hand h0 h1]
  unfold RH.CMCorners.jLegendre
  have p : 0 < √3 * μ.re + μ.im := by positivity
  have q : 0 < √3 * μ.re - μ.im := by linarith
  set P := √3 * μ.re + μ.im with hP
  set Q := √3 * μ.re - μ.im with hQ
  have s' : √3 ^ 2 = 3 := by rw [pow_two]; exact s
  have k1 : Q ^ 2 - Q * P + P ^ 2 = 3 * ‖μ‖ ^ 2 := by rw [n2, hP, hQ]; linear_combination (μ.re ^ 2) * s'
  have k2 : P - Q = 2 * μ.im := by rw [hP, hQ]; ring
  have k3 : P * Q = 3 * μ.re ^ 2 - μ.im ^ 2 := by rw [hP, hQ]; linear_combination (μ.re ^ 2) * s'
  have l1 : (Q / P) ^ 2 - Q / P + 1 = 3 * ‖μ‖ ^ 2 / P ^ 2 := by rw [← k1]; field_simp
  have l2 : Q / P - 1 = -(2 * μ.im) / P := by rw [← k2]; field_simp; ring
  have w : (3 * μ.re ^ 2 * μ.im - μ.im ^ 3) ^ 2 = (P * Q * μ.im) ^ 2 := by rw [k3]; ring
  rw [l1, l2]
  rw [w] at c2
  have g : Real.sin (3 * arg μ) ^ 2 = (P * Q * μ.im) ^ 2 / (‖μ‖ ^ 2) ^ 3 := by rw [eq_div_iff (by positivity), ← c2]; ring
  rw [g]
  have i := h0.ne'
  field_simp
  norm_num

/-- **The size of the turn is the sum over four crystals at the hole's time.** -/
theorem size_is_crystals {y : ℝ} (hy : HasTime (holeM μ) (holeA μ) y) :
    9 * normSq μ = RH.GaussMean.mean (RH.KerrComplexTime.D (holeM μ) (holeA μ)) (holeM μ) ^ 4 * RH.ColourStack.fourSum y := by
  have s := sq3
  rw [← RH.ColourStack.hole_is_four_crystals hy, normSq_apply, show holeM μ ^ 4 = (holeM μ ^ 2) ^ 2 by ring, show holeA μ ^ 4 = (holeA μ ^ 2) ^ 2 by ring, holeM_sq h0 h1, holeA_sq h0 h1]
  linear_combination (-3 * μ.im ^ 2) * s

/-- **The gap ratio `3/13`** is a hand of `3√3/23` of the fair part. -/
theorem three_thirteenths : 1 - (holeA μ / holeM μ) ^ 2 = 3 / 13 ↔ μ.im / μ.re = 3 * √3 / 23 := by
  have f := re_pos h0 h1
  have s := sq3
  have p : 0 < √3 * μ.re + μ.im := by positivity
  rw [spin_is_hand h0 h1, one_sub_div p.ne', div_eq_div_iff p.ne' (by norm_num), div_eq_div_iff f.ne' (by norm_num)]
  constructor <;> intro h <;> linarith

end

/-- **`E₈`'s hand is the spin of a hole.** -/
theorem e8_hand_is_spin {f t : ℝ} (h0 : 0 < t) (h1 : t < √3 * f) : turn (f : ℂ) + I • vol (fun _ => (t : ℂ)) = turn ⟨f, t⟩ ∧
    Real.tan (arg ⟨f, t⟩) = √3 * (holeM ⟨f, t⟩ ^ 2 - holeA ⟨f, t⟩ ^ 2) / (holeM ⟨f, t⟩ ^ 2 + holeA ⟨f, t⟩ ^ 2) := by
  refine ⟨(phase_is_ratio f t).1, ?_⟩
  rw [(phase_is_ratio f t).2]
  exact hand_is_spin (μ := ⟨f, t⟩) h0 h1

/-- **Every spinning hole is the hole of exactly one turn.** -/
theorem every_hole {M a : ℝ} (ha : 0 < a) (hM : a < M) : ∃! μ : ℂ, (0 < μ.im ∧ μ.im < √3 * μ.re) ∧ holeM μ = M ∧ holeA μ = a := by
  have s := sq3
  have s0 : 0 < √3 := by positivity
  have M0 := ha.trans hM
  have d : 0 < M ^ 2 - a ^ 2 := by nlinarith
  have i0 : 0 < √3 * (M ^ 2 - a ^ 2) / 6 := by positivity
  have i1 : √3 * (M ^ 2 - a ^ 2) / 6 < √3 * ((M ^ 2 + a ^ 2) / 6) := by
    rw [mul_div_assoc]; exact mul_lt_mul_of_pos_left (by linarith [pow_pos ha 2]) s0
  refine ⟨⟨(M ^ 2 + a ^ 2) / 6, √3 * (M ^ 2 - a ^ 2) / 6⟩, ⟨⟨i0, i1⟩, ?_, ?_⟩, ?_⟩
  · rw [holeM, (gaps _).1]
    rw [show 3 * ((M ^ 2 + a ^ 2) / 6) + √3 * (√3 * (M ^ 2 - a ^ 2) / 6) = M ^ 2 by linear_combination ((M ^ 2 - a ^ 2) / 6) * s]
    exact Real.sqrt_sq M0.le
  · rw [holeA, (gaps _).2.1]
    rw [show 3 * ((M ^ 2 + a ^ 2) / 6) - √3 * (√3 * (M ^ 2 - a ^ 2) / 6) = a ^ 2 by linear_combination (-(M ^ 2 - a ^ 2) / 6) * s]
    exact Real.sqrt_sq ha.le
  · rintro μ ⟨⟨k0, k1⟩, e1, e2⟩
    have g1 := holeM_sq k0 k1
    have g2 := holeA_sq k0 k1
    rw [e1] at g1; rw [e2] at g2
    apply Complex.ext
    · show μ.re = (M ^ 2 + a ^ 2) / 6; linarith
    · show μ.im = √3 * (M ^ 2 - a ^ 2) / 6
      rw [g1, g2]; linear_combination (-μ.im / 3) * s

/-- **No hand is the greatest spin.** -/
theorem no_hand_extremal {μ : ℂ} (h1 : |μ.im| ≤ √3 * μ.re) : holeA μ = holeM μ ↔ μ.im = 0 := by
  have s := sq3
  obtain ⟨g1, g2, -⟩ := gaps μ
  obtain ⟨b1, b2⟩ := abs_le.1 h1
  have k1 : √3 * μ.im ≤ √3 * (√3 * μ.re) := mul_le_mul_of_nonneg_left b2 (by positivity)
  have k2 : √3 * -(√3 * μ.re) ≤ √3 * μ.im := mul_le_mul_of_nonneg_left b1 (by positivity)
  have e : √3 * (√3 * μ.re) = 3 * μ.re := by rw [← mul_assoc, s]
  rw [holeA, holeM, g1, g2, Real.sqrt_inj (by linarith) (by linarith)]
  constructor <;> intro k
  · have z : √3 * μ.im = 0 := by linarith
    exact (mul_eq_zero.1 z).resolve_left (by positivity)
  · rw [k]; ring

end RH.FamilyCoupling
