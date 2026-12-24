import Vendor.Whole.Dec23.QueensKerr.MyersPerryErgo
import Mathlib.NumberTheory.Real.GoldenRatio

/-!
# The horizon equation as a map of the sphere, and the golden triangle of the cell

The hole with `k + 1` equal spins in `2k + 4` spacetime dimensions has its horizons at `(r² + a²)^(k+1) = μ r`. Squared, in `z = r²/a²`, this
is `horizonMap k z = μ² a²/(a²)^(2k+2)` with `horizonMap k z = (1 + z)^(2k+2)/z` (`horizonMap_horizon`), a map of the sphere of degree
`2k + 2`.

* **It branches over three values only** (`deriv_horizonMap_eq_zero_iff`, `horizonMap_values`): over `0` at `z = −1`, to order `2k + 2`;
  over `∞` at `z = ∞`, to order `2k + 1`; and over `extremalValue k = (2k+2)^(2k+2)/(2k+1)^(2k+1)` at the extremal hole
  `a²/r² = 2k + 1`, to order `2`. On `z > 0` that value is the minimum (`extremalValue_le`): below it there is no horizon.
* **The cell** (`cell_factor`, `cell_other_horizons`): the value is `6⁶/5⁵`, and the four remaining preimages are the complex horizons, the
  roots of `RH.RungHoles.cellQuartic`.
* **The triangle `(2, 2k + 1, 2k + 2)`** of the three orders has the invariant `triKappa = 4cos²x + 4cos²y − 4`. For the cell, `(2, 5, 6)`,
  it is the golden ratio, and its conjugate is `−φ⁻¹` (`cell_kappa`). A triangle group is arithmetic exactly when every other conjugate is
  negative (Takeuchi 1977, cited). For `k ≥ 3` the conjugate `x ↦ 2x` is positive (`triKappa_conj_pos`), so from dimension 8 on the cell is
  the only hole that passes (`cell_only_arithmetic`); in dimension 6 the triangle `(2, 3, 4)` is spherical (`triKappa_six`).
* **Its quaternion algebra** over `ℚ(√5)` is `(φ − 3, 3φ)`: split at one real place and not at the other (`cell_real_places`); at the prime
  `3` the golden ratio is not a square in `𝔽₉` (`golden_not_square_mod_three`), at `√5` the entry `3φ` is one
  (`golden_square_mod_sqrt_five`). So it ramifies at one real place and `3` alone. Exchanging those two places gives the algebra of the
  icosians, ramified at both real places (the exchange of Čerednik and Drinfeld at `3`, cited).
* **Klein's identity** (`klein_icosahedral`): the invariants of the icosahedral group satisfy `T² + H³ = 1728 f⁵`, with the exponents
  `2, 3, 5` of its rotations.

Proved here are the map, its branching, the invariants and the identity. The two cited theorems, that the algebra is that of the triangle
group and that the exchange leads to the icosians, are not in Lean.

On the proof path: the route from the cell of `MyersPerryErgo.lean` to the icosians of `RH.IcosianCorners`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.QueensKerr

open Real

/-! ## The map -/

/-- The horizon equation as a rational function, `(1 + z)^(2k+2)/z`. -/
def horizonMap {K : Type*} [Field K] (k : ℕ) (z : K) : K := (1 + z) ^ (2 * k + 2) / z

/-- Its value at the extremal hole, `(2k + 2)^(2k+2)/(2k + 1)^(2k+1)`. -/
def extremalValue (k : ℕ) : ℝ := (2 * k + 2) ^ (2 * k + 2) / (2 * k + 1) ^ (2 * k + 1)

/-- **The horizon is a point of the map**: at the horizon `R` the map takes the value `μ² a²/(a²)^(2k+2)`. -/
theorem horizonMap_horizon (k : ℕ) {R a : ℝ} (hR : 0 < R) (ha : 0 < a) :
    horizonMap k (R ^ 2 / a ^ 2) = mpMass k R a ^ 2 * a ^ 2 / (a ^ 2) ^ (2 * k + 2) := by
  have e : 1 + R ^ 2 / a ^ 2 = (R ^ 2 + a ^ 2) / a ^ 2 := by field_simp; ring
  have e2 : ((R ^ 2 + a ^ 2) ^ (k + 1)) ^ 2 = (R ^ 2 + a ^ 2) ^ (2 * k + 2) := by rw [← pow_mul]; congr 1; ring
  rw [horizonMap, e, mpMass, div_pow, div_pow, e2]
  field_simp

theorem hasDerivAt_horizonMap (k : ℕ) {z : ℂ} (hz : z ≠ 0) :
    HasDerivAt (horizonMap k) ((1 + z) ^ (2 * k + 1) * ((2 * k + 1) * z - 1) / z ^ 2) z := by
  have h1 : HasDerivAt (fun w : ℂ => (1 + w) ^ (2 * k + 2)) ((2 * k + 2 : ℕ) * (1 + z) ^ (2 * k + 1) * 1) z :=
    ((hasDerivAt_id z).const_add 1).pow (2 * k + 2)
  refine (h1.div (hasDerivAt_id z) hz).congr_deriv ?_
  simp only [id_eq]
  push_cast
  field_simp
  ring

/-- **The critical points** off `0`: `z = −1`, and the extremal hole `z = 1/(2k + 1)`. -/
theorem deriv_horizonMap_eq_zero_iff (k : ℕ) {z : ℂ} (hz : z ≠ 0) :
    deriv (horizonMap k) z = 0 ↔ z = -1 ∨ z = 1 / (2 * k + 1) := by
  have hk : (2 * (k : ℂ) + 1) ≠ 0 := by exact_mod_cast (by omega : 2 * k + 1 ≠ 0)
  rw [(hasDerivAt_horizonMap k hz).deriv, div_eq_zero_iff, or_iff_left (pow_ne_zero 2 hz), mul_eq_zero,
    pow_eq_zero_iff (by omega), sub_eq_zero, eq_div_iff hk]
  constructor
  · rintro (h | h)
    · left; linear_combination h
    · right; linear_combination h
  · rintro (h | h)
    · left; rw [h]; ring
    · right; linear_combination h

/-- **The critical values**: `0` at `z = −1`, and `extremalValue` at the extremal hole. -/
theorem horizonMap_values (k : ℕ) : horizonMap k (-1 : ℝ) = 0 ∧ horizonMap k (1 / (2 * k + 1) : ℝ) = extremalValue k := by
  have hk : (0 : ℝ) < 2 * k + 1 := by positivity
  constructor
  · simp [horizonMap]
  · rw [horizonMap, extremalValue, show 1 + 1 / (2 * (k : ℝ) + 1) = (2 * k + 2) / (2 * k + 1) by field_simp; ring, div_pow,
      pow_succ (2 * (k : ℝ) + 1) (2 * k + 1)]
    field_simp

/-- **The extremal hole is the bottom of the map** on `z > 0`: a hole with a horizon has at least the extremal value. -/
theorem extremalValue_le (k : ℕ) {z : ℝ} (hz : 0 < z) : extremalValue k ≤ horizonMap k z := by
  have hk : (0 : ℝ) < 2 * k + 1 := by positivity
  have hs : -2 ≤ ((2 * k + 1) * z - 1) / (2 * k + 2) := by
    rw [le_div_iff₀ (by positivity)]; nlinarith [mul_pos hk hz, (Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  have b := one_add_mul_le_pow hs (2 * k + 2)
  have e1 : 1 + ((2 * k + 2 : ℕ) : ℝ) * (((2 * k + 1) * z - 1) / (2 * k + 2)) = (2 * k + 1) * z := by push_cast; field_simp; ring
  have e2 : 1 + ((2 * k + 1) * z - 1) / (2 * k + 2) = (2 * k + 1) / (2 * k + 2) * (1 + z) := by field_simp; ring
  rw [e1, e2, mul_pow, div_pow] at b
  rw [extremalValue, horizonMap, div_le_div_iff₀ (by positivity) hz]
  have h3 : (0 : ℝ) < (2 * k + 2) ^ (2 * k + 2) := by positivity
  have b' : (2 * k + 1) * z * (2 * k + 2) ^ (2 * k + 2) ≤ (2 * k + 1) ^ (2 * k + 2) * (1 + z) ^ (2 * k + 2) := by
    have := mul_le_mul_of_nonneg_right b h3.le
    calc _ ≤ _ := this
      _ = _ := by field_simp
  rw [pow_succ (2 * (k : ℝ) + 1) (2 * k + 1)] at b'
  have h4 : (2 * k + 1) * ((2 * k + 2) ^ (2 * k + 2) * z) ≤ (2 * k + 1) * ((1 + z) ^ (2 * k + 2) * (2 * k + 1) ^ (2 * k + 1)) := by
    linarith
  exact le_of_mul_le_mul_left h4 hk

/-! ## The cell -/

/-- **The cell's extremal fibre**: the value is `6⁶/5⁵`, and `5⁵(1 + z)⁶ − 6⁶ z` is `(5z − 1)²` times a quartic. -/
theorem cell_factor (z : ℝ) : extremalValue 2 = 6 ^ 6 / 5 ^ 5 ∧
    5 ^ 5 * (1 + z) ^ 6 - 6 ^ 6 * z = (5 * z - 1) ^ 2 * (125 * z ^ 4 + 800 * z ^ 3 + 2190 * z ^ 2 + 3344 * z + 3125) := by
  constructor
  · norm_num [extremalValue]
  · ring

/-- **The quartic is the other horizons**: at `z = r²/(5r₀²)` it is `cellQuartic r₀ r · cellQuartic r₀ (−r)`, up to `5 r₀⁸`. -/
theorem cell_other_horizons {r₀ : ℝ} (h : r₀ ≠ 0) (r : ℝ) :
    RH.RungHoles.cellQuartic r₀ r * RH.RungHoles.cellQuartic r₀ (-r) =
      5 * r₀ ^ 8 * (125 * (r ^ 2 / (5 * r₀ ^ 2)) ^ 4 + 800 * (r ^ 2 / (5 * r₀ ^ 2)) ^ 3 + 2190 * (r ^ 2 / (5 * r₀ ^ 2)) ^ 2
        + 3344 * (r ^ 2 / (5 * r₀ ^ 2)) + 3125) := by
  unfold RH.RungHoles.cellQuartic
  field_simp
  ring

/-! ## The triangle of the three orders -/

/-- The invariant `4cos²x + 4cos²y − 4` of the triangle with angles `π/2`, `x`, `y`: negative for a spherical triangle, positive for a
hyperbolic one. -/
def triKappa (x y : ℝ) : ℝ := 4 * cos x ^ 2 + 4 * cos y ^ 2 - 4

/-- It is `4 cos(x + y) cos(x − y)`: its sign is the sign of the angle left over from `π/2`. -/
theorem triKappa_eq (x y : ℝ) : triKappa x y = 4 * (cos (x + y) * cos (x - y)) := by
  rw [triKappa, cos_add, cos_sub]
  linear_combination -4 * cos y ^ 2 * sin_sq_add_cos_sq x + 4 * sin x ^ 2 * sin_sq_add_cos_sq y + 4 * sin_sq_add_cos_sq x

/-- **The cell's triangle `(2, 5, 6)` has the golden ratio for its invariant**, and `−φ⁻¹` for the conjugate `√5 ↦ −√5`, which sends
`π/5` to `2π/5`. -/
theorem cell_kappa : triKappa (π / 5) (π / 6) = goldenRatio ∧ triKappa (2 * (π / 5)) (π / 6) = -goldenRatio⁻¹ := by
  have h5 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hi : goldenRatio⁻¹ = (√5 - 1) / 2 := by
    rw [Real.inv_goldenRatio, Real.goldenConj]; ring
  constructor
  · rw [triKappa, cos_pi_div_five, cos_pi_div_six, goldenRatio]
    linear_combination h5 / 4 + h3
  · rw [triKappa, cos_two_mul, cos_pi_div_five, cos_pi_div_six, hi]
    linear_combination (1 / 16 * (√5 ^ 2 + 4 * √5 + 1) - 3 / 8) * h5 + h3

/-- In dimension 6 the triangle `(2, 3, 4)` is spherical, the octahedral one. -/
theorem triKappa_six : triKappa (π / 3) (π / 4) = -1 := by
  have h2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [triKappa, cos_pi_div_three, cos_pi_div_four]
  linear_combination h2

/-- **From dimension 10 on the conjugate `π/(2k+1) ↦ 2π/(2k+1)` leaves the invariant positive.** -/
theorem triKappa_conj_pos {k : ℕ} (hk : 3 ≤ k) : 0 < triKappa (2 * (π / (2 * k + 1))) (π / (2 * k + 2)) := by
  have h3 : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have hp := pi_pos
  have h1 : π / (2 * k + 1) ≤ π / 7 := div_le_div_of_nonneg_left hp.le (by norm_num) (by linarith)
  have h2 : π / (2 * k + 2) ≤ π / 8 := div_le_div_of_nonneg_left hp.le (by norm_num) (by linarith)
  have h1' : 0 < π / (2 * k + 1) := by positivity
  have h2' : 0 < π / (2 * k + 2) := by positivity
  rw [triKappa_eq]
  have c1 : 0 < cos (2 * (π / (2 * k + 1)) + π / (2 * k + 2)) := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have c2 : 0 < cos (2 * (π / (2 * k + 1)) - π / (2 * k + 2)) := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  positivity

/-- **The cell alone passes**: among the holes in 8 and more dimensions, that conjugate of the invariant is negative exactly for `k = 2`. -/
theorem cell_only_arithmetic {k : ℕ} (hk : 2 ≤ k) : triKappa (2 * (π / (2 * k + 1))) (π / (2 * k + 2)) < 0 ↔ k = 2 := by
  constructor
  · intro h
    by_contra hne
    exact absurd h (triKappa_conj_pos (by omega)).le.not_gt
  · rintro rfl
    have h := cell_kappa.2
    have e : (2 * ((2 : ℕ) : ℝ) + 1) = 5 ∧ (2 * ((2 : ℕ) : ℝ) + 2) = 6 := by constructor <;> norm_num
    rw [e.1, e.2, h]
    exact neg_neg_of_pos (inv_pos.2 goldenRatio_pos)

/-! ## The algebra of the triangle, place by place -/

/-- **The two real places** of `(φ − 3, 3φ)`: at `φ` the second entry is positive, so the algebra is split; at the conjugate `ψ` both entries
are negative, so it is not. The entries are `b²(b² − 4)` and `b²c²κ` for `b = 2cos(π/5) = φ`, `c² = 3`, `κ = φ`, up to squares. -/
theorem cell_real_places : (goldenRatio - 3 < 0 ∧ 0 < 3 * goldenRatio) ∧ (goldenConj - 3 < 0 ∧ 3 * goldenConj < 0) ∧
    goldenRatio ^ 2 * (goldenRatio ^ 2 - 4) = goldenRatio ^ 2 * (goldenRatio - 3) := by
  have h1 := goldenRatio_lt_two
  have h2 := goldenRatio_pos
  have h3 := goldenConj_neg
  refine ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ?_⟩
  linear_combination goldenRatio ^ 2 * goldenRatio_sq

/-- **At `3`**: the golden ratio is not a square in `𝔽₉ = 𝔽₃[φ]`, `φ² = φ + 1`: no `(x + yφ)²` is `φ`. -/
theorem golden_not_square_mod_three : ∀ x y : ZMod 3, ¬(x ^ 2 + y ^ 2 = 0 ∧ 2 * x * y + y ^ 2 = 1) := by decide

/-- **At `√5`**: there `φ` is `3`, a root of `X² = X + 1`, and `3φ = 4` is a square. -/
theorem golden_square_mod_sqrt_five : (3 : ZMod 5) ^ 2 = 3 + 1 ∧ (3 * 3 : ZMod 5) = 2 ^ 2 := by decide

/-! ## Klein's identity -/

/-- **Klein's icosahedral identity** `T² + H³ = 1728 f⁵`, for the invariants of degrees `30`, `20`, `12` of the binary icosahedral group: the
rotation orders `2, 3, 5` as exponents. -/
theorem klein_icosahedral {A : Type*} [CommRing A] (x y : A) :
    (x ^ 30 + y ^ 30 + 522 * (x ^ 25 * y ^ 5 - x ^ 5 * y ^ 25) - 10005 * (x ^ 20 * y ^ 10 + x ^ 10 * y ^ 20)) ^ 2
      + (-(x ^ 20 + y ^ 20) + 228 * (x ^ 15 * y ^ 5 - x ^ 5 * y ^ 15) - 494 * (x ^ 10 * y ^ 10)) ^ 3
      = 1728 * (x * y * (x ^ 10 + 11 * (x ^ 5 * y ^ 5) - y ^ 10)) ^ 5 := by ring

end RH.QueensKerr
