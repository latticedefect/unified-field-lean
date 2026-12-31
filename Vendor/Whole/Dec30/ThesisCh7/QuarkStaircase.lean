import Vendor.Whole.Dec30.ThesisCh7.GoldenAngles
import Vendor.Whole.Dec30.MassRule.MassRule

/-!
# The golden steps on the staircase: `4q` is the interval of the path `(1, 1, (q − 1)/2)`, and the golden wave stays inside its light cone

Tom, 2026-12-30: "where does it fit in with time and the windings, how far away from the light cone and each Miller plane", "when you think
about the penrose staircase", "prove and link in lean".

**In plain words.** On the tree's crystal (`RH.MassRule`) a path of `r` red, `g` green and `b` blue steps up has interval `4(rg + gb + br)`:
its mass squared, its distance from the light cone. One step of each colour, red then green then blue, comes back over the same place three
layers up: one turn of the staircase, at rest, interval 12. The path with one red, one green and `n` blue steps has interval `4(2n + 1)`, so
for `q = 2n + 1` it is `4q`, the number that bounds a Hecke value at `q` (Ramanujan, `a² ≤ 4q`). The golden wave's shares `a_q²/4q` of
`GoldenAngles.lean` are therefore `a_q²` over the interval of that path: how near the wave comes to the path's light cone. The path moves:
its displacement in the layer is `n − 1` and its height `n + 2`, so its velocity is `(n − 1)/(n + 2) = (q − 3)/(q + 3)` and its rapidity
`½ log(q/3)`. At `q = 3` it is the staircase turn itself, colourless and at rest; at `q = 5, 7` it carries colour and moves.

**Used by name.** `RH.MassRule.rgb`, `interval_rgb`, `height_rgb`, `plane_rgb`, `rgb_fcc`, `energy_momentum`, `rest_mass`
(`Vendor/Whole/Dec30/MassRule/MassRule.lean`); `RH.ColourStack.colour`; `RH.ThesisCh7.goldVec`, `golden_values`, `golden_shares`,
`shares_phi`, `shares_psi`, `colour` (`GoldenAngles.lean`, `QuarkDynkin.lean`).

## What is here

* `qPath n := rgb 1 1 n`. **`qPath_interval`**: `4(2n + 1)`; **`qPath_height`**: `n + 2`; **`qPath_nhex`**: the layer displacement has
  hexagonal norm `(n − 1)²`; **`qPath_energy`**: MassRule's `energy_momentum` on it, `3 · 4(2n + 1) = 4((n + 2)² − (n − 1)²)`.
* **`qPath_velocity`**: `(n − 1)/(n + 2) = (q − 3)/(q + 3)`; **`qPath_rapidity`**: `(1 + v)/(1 − v) = q/3`.
* **`turn_at_three`**: at `q = 3` the path is one turn of the staircase: at rest, colourless, interval `12 = 12 · 1²` (`rest_mass`).
  **`moving_at_five_seven`**: at `q = 5, 7` it is coloured and moves.
* **`golden_inside_cone`**: the golden wave's Hecke values at 3, 5, 7 have `a² ≤` the interval of the path, for both golden modes: the wave
  is inside the light cone, never on it (`a² < 4q`). **`golden_share_is_cone`**: the shares are `a²/interval`.
* **`golden_planes`**: the golden wave sits on the Miller planes red and blue only, with equal weight `1 + μ²` on each, and is zero on green
  and on the three classes that carry time.

**What it teaches.** The three numbers of the down-type reading are distances to light cones on the crystal: the golden wave at `q`
measured against the path whose interval is `4q`. That path is the staircase's turn tilted by the rapidity `½ log(q/3)`; at the strong
step `q = 3` it is the turn itself.

**Not here.** The reading of the shares as quark mass ratios (hypotheses H1, H2, speculative), and the up-type steps (charm and top), which
nothing here gives: the readings `m_c/m_s ≈ 12` (one turn) and `m_t/m_b ≈ 60` miss by 1.9% and 0.8% and are not stated in Lean. No link
yet to `RH.CellDefect`.

Standard axioms (`ThesisCh7/StaircaseAxioms.lean`).
-/

set_option autoImplicit false

noncomputable section

namespace RH.ThesisCh7

open RH.MassRule RH.ColourStack Thermo47 Real
open scoped goldenRatio

/-- The path with one red, one green and `n` blue steps up. -/
def qPath (n : ℤ) : Disp := rgb 1 1 n

theorem qPath_interval (n : ℤ) : interval (qPath n) = 4 * (2 * n + 1) := by
  rw [qPath, interval_rgb]; ring

theorem qPath_height (n : ℤ) : height (qPath n) = n + 2 := by
  rw [qPath, height_rgb]; ring

theorem qPath_nhex (n : ℤ) : Nhex (plane (qPath n)) = (n - 1) ^ 2 := by
  rw [qPath, plane_rgb]; unfold Nhex; ring

/-- MassRule's energy–momentum relation on the path. -/
theorem qPath_energy (n : ℤ) :
    3 * interval (qPath n) = 4 * (height (qPath n) ^ 2 - Nhex (plane (qPath n))) ∧
      3 * (4 * (2 * n + 1)) = 4 * ((n + 2) ^ 2 - (n - 1) ^ 2) := by
  refine ⟨energy_momentum (rgb_fcc 1 1 n), by ring⟩

/-- **The velocity of the path**: `(n − 1)/(n + 2) = (q − 3)/(q + 3)` with `q = 2n + 1`. -/
theorem qPath_velocity (n : ℝ) (hn : 0 < n) : (n - 1) / (n + 2) = ((2 * n + 1) - 3) / ((2 * n + 1) + 3) := by
  field_simp; ring

/-- **Its rapidity is `½ log(q/3)`**: `(1 + v)/(1 − v) = q/3`. -/
theorem qPath_rapidity (n : ℝ) (hn : 0 < n) :
    (1 + (n - 1) / (n + 2)) / (1 - (n - 1) / (n + 2)) = (2 * n + 1) / 3 := by
  have h1 : n + 2 ≠ 0 := by linarith
  have e1 : 1 + (n - 1) / (n + 2) = (2 * n + 1) / (n + 2) := by field_simp; ring
  have e2 : 1 - (n - 1) / (n + 2) = 3 / (n + 2) := by field_simp; ring
  rw [e1, e2]
  field_simp

/-- **At `q = 3` the path is one turn of the staircase**: at rest, colourless, interval `12 = 12 · 1²`. -/
theorem turn_at_three : qPath 1 = rgb 1 1 1 ∧ plane (qPath 1) = (0, 0) ∧ RH.ColourStack.colour (qPath 1) = 0 ∧ interval (qPath 1) = 12 * 1 ^ 2 := by
  refine ⟨rfl, (rest_mass 1).1, by decide, (rest_mass 1).2⟩

/-- **At `q = 5` and `q = 7` it carries colour and moves.** -/
theorem moving_at_five_seven :
    plane (qPath 2) ≠ (0, 0) ∧ RH.ColourStack.colour (qPath 2) ≠ 0 ∧ plane (qPath 3) ≠ (0, 0) ∧
      RH.ColourStack.colour (qPath 3) ≠ 0 := by
  decide

/-- **The golden wave is inside the light cone of the path at 3, 5 and 7**, for both modes, and never on it. -/
theorem golden_inside_cone :
    (φ - 1) ^ 2 < (interval (qPath 1) : ℝ) ∧ (-1 : ℝ) ^ 2 < (interval (qPath 2) : ℝ) ∧ (-2 - φ) ^ 2 < (interval (qPath 3) : ℝ) ∧
      (ψ - 1) ^ 2 < (interval (qPath 1) : ℝ) ∧ (-2 - ψ) ^ 2 < (interval (qPath 3) : ℝ) := by
  have i1 : (interval (qPath 1) : ℝ) = 12 := by rw [qPath_interval]; norm_num
  have i2 : (interval (qPath 2) : ℝ) = 20 := by rw [qPath_interval]; norm_num
  have i3 : (interval (qPath 3) : ℝ) = 28 := by rw [qPath_interval]; norm_num
  have hφ := goldenRatio_sq
  have hφ1 := one_lt_goldenRatio
  have hφ2 := goldenRatio_lt_two
  have hψ := goldenConj_sq
  have hψ1 := neg_one_lt_goldenConj
  have hψ2 := goldenConj_neg
  rw [i1, i2, i3]
  refine ⟨by nlinarith, by norm_num, by nlinarith, by nlinarith, by nlinarith⟩

/-- **The shares are the golden values over the intervals**: `a_q²/4q` with `4q` the interval of the path. -/
theorem golden_share_is_cone {μ : ℝ} (hμ : μ ^ 2 = μ + 1) :
    (μ - 1) ^ 2 / (interval (qPath 1) : ℝ) = (μ - 1) ^ 2 / 12 ∧ (-1 : ℝ) ^ 2 / (interval (qPath 2) : ℝ) = 1 / 20 ∧
      (-2 - μ) ^ 2 / (interval (qPath 3) : ℝ) = 5 * μ ^ 2 / 28 := by
  have i1 : (interval (qPath 1) : ℝ) = 12 := by rw [qPath_interval]; norm_num
  have i2 : (interval (qPath 2) : ℝ) = 20 := by rw [qPath_interval]; norm_num
  have i3 : (interval (qPath 3) : ℝ) = 28 := by rw [qPath_interval]; norm_num
  obtain ⟨-, h5, h7⟩ := golden_shares hμ
  rw [i1, i2, i3]
  refine ⟨rfl, by norm_num, ?_⟩
  rw [← h7]; norm_num

/-- **The golden wave on the Miller planes**: zero on green and on the time classes, weight `1 + μ²` on red and on blue. -/
theorem golden_planes (μ : ℝ) :
    (∀ i, (colour i = 1 ∨ colour i = 3) → goldVec μ i = 0) ∧
      colour 4 = 0 ∧ colour 7 = 0 ∧ colour 6 = 2 ∧ colour 8 = 2 ∧
      goldVec μ 4 ^ 2 + goldVec μ 7 ^ 2 = 1 + μ ^ 2 ∧ goldVec μ 6 ^ 2 + goldVec μ 8 ^ 2 = 1 + μ ^ 2 := by
  have hz : ∀ i, (colour i = 1 ∨ colour i = 3) → RH.Thesis.GoldenFive.gold1 i = 0 ∧ RH.Thesis.GoldenFive.gold2 i = 0 := by
    decide
  refine ⟨fun i hi => ?_, by decide, by decide, by decide, by decide, ?_, ?_⟩
  · obtain ⟨h1, h2⟩ := hz i hi
    simp [goldVec, h1, h2]
  · simp [goldVec, RH.Thesis.GoldenFive.gold1, RH.Thesis.GoldenFive.gold2]
  · simp [goldVec, RH.Thesis.GoldenFive.gold1, RH.Thesis.GoldenFive.gold2]

end RH.ThesisCh7
