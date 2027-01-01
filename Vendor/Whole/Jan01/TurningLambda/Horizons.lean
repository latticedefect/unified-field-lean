import Vendor.Whole.Jan01.TurningLambda.Hole
import Vendor.Whole.Jan01.OneConstant.UniverseHorizon

/-!
# The horizons of a turning hole in an expanding universe

**In plain words.** With `Λ > 0` and spin there can be three horizons: the inner one of the hole, its outer one, and the edge of the universe. They are the positive zeros of a function of degree four, `(r² + a²)(1 − kr²) − 2Mr`, whose fourth zero is minus the sum of the three. So three horizons
know everything: the mass, the spin and `Λ` (`three_radii`).

* **`three_horizons_iff`**: there are three exactly when the spin is below a ceiling, `12 k a² < (1 − k a²)²` with `k a² < 1`, that is `√k a < 2 − √3`, and the mass lies between two values, those at which two horizons meet.
  The ceiling on the mass alone, `27 M² H² < 1` (`RH.DeSitterHole.static_iff`), becomes a window: too little mass and there is no hole, only a bare ring; too much and the hole is as large as the universe.
* **`factor`**, `no_fourth`, `pos_between`: there are no others, and space is at rest only between the outer horizon and the edge.
* **`ads_at_most_two`**: with `Λ < 0` there are never three.
* **`sum_entropies`**: count the fourth zero too, and the four entropies add up to `2π/H²`, **whatever the mass and the spin**. **`product_entropies`**: and their product is `(2π²J/H²)²`, so it is the same whatever the mass, and knows only the angular momentum. Both hold for `Λ < 0` as well, where two of the
  zeros are complex (`sum_any`, `product_any`).
* **`empty_is_most`**: the hole's entropy and the universe's together are less than empty space's. `two_entropies_again`: without spin `sum_entropies` is twice `RH.OneConstant.two_entropies`.

**What it teaches.** In `two_entropies` (join 808) the sum of the two entropies had a gap, `π r₁r₂`, with no name. The gap is the fourth zero: half of `π(r₁ + r₂)²` after the squares are taken out. With it counted, one number, `2π/H²`, is shared out among four horizons, and mass and spin only decide how.

**Triviality check.** These are the relations between the roots and the coefficients of a quartic, put in terms of areas. The entropy here is a quarter of the area, `π(r² + a²)/(1 + ka²)`; that this is the area is in `Warmth.lean`. The fourth zero is at a negative radius; the metric goes there
(through the ring), and its area is real, but nobody outside sees it. The relations are known (Cvetič, Gibbons and Pope 2011; Visser 2013).
-/

set_option autoImplicit false

noncomputable section

namespace RH.TurningLambda

open Real

/-- A quarter of the area of a horizon at `r`. -/
def quarterArea (a k r : ℝ) : ℝ := π * (r ^ 2 + a ^ 2) / (1 + k * a ^ 2)
/-- The angular momentum. -/
def spinJ (M a k : ℝ) : ℝ := a * M / (1 + k * a ^ 2) ^ 2

variable {M a k r₁ r₂ r₃ : ℝ}

/-! ## Three horizons -/

section three
variable (h1 : 0 < r₁) (h12 : r₁ < r₂) (h23 : r₂ < r₃) (e1 : QL M a k r₁ = 0) (e2 : QL M a k r₂ = 0) (e3 : QL M a k r₃ = 0)
include h12 h23 e1 e2 e3

/-- **Three horizons know the mass, the spin and `Λ`.** -/
theorem three_radii : k * (r₁ ^ 2 + r₂ ^ 2 + r₃ ^ 2 + r₁ * r₂ + r₁ * r₃ + r₂ * r₃) = 1 - k * a ^ 2 ∧ 2 * M = k * ((r₁ + r₂) * (r₁ + r₃) * (r₂ + r₃)) ∧ a ^ 2 = k * (r₁ * r₂ * r₃ * (r₁ + r₂ + r₃)) := by
  unfold QL at e1 e2 e3
  have d12 := (sub_pos.2 h12).ne'
  have d13 := (sub_pos.2 (h12.trans h23)).ne'
  have d23 := (sub_pos.2 h23).ne'
  have f2 : -k * (r₁ ^ 2 + r₂ ^ 2) * (r₁ + r₂) + (1 - k * a ^ 2) * (r₁ + r₂) - 2 * M = 0 := by
    apply mul_left_cancel₀ d12; linear_combination e2 - e1
  have f3 : -k * (r₁ ^ 2 + r₃ ^ 2) * (r₁ + r₃) + (1 - k * a ^ 2) * (r₁ + r₃) - 2 * M = 0 := by
    apply mul_left_cancel₀ d13; linear_combination e3 - e1
  have g : k * (r₁ ^ 2 + r₂ ^ 2 + r₃ ^ 2 + r₁ * r₂ + r₁ * r₃ + r₂ * r₃) = 1 - k * a ^ 2 := by
    apply mul_left_cancel₀ d23; linear_combination f2 - f3
  have m : 2 * M = k * ((r₁ + r₂) * (r₁ + r₃) * (r₂ + r₃)) := by linear_combination -f2 - (r₁ + r₂) * g
  exact ⟨g, m, by linear_combination e1 + r₁ ^ 2 * g + r₁ * m⟩

/-- **There are no other zeros but one**, minus the sum of the three. -/
theorem factor (r : ℝ) : QL M a k r = -(k * ((r - r₁) * (r - r₂) * (r - r₃) * (r + r₁ + r₂ + r₃))) := by
  obtain ⟨g, m, s⟩ := three_radii h12 h23 e1 e2 e3
  unfold QL
  linear_combination (-r ^ 2) * g - r * m + s

include h1

theorem rate_pos (ha : a ≠ 0) : 0 < k := by
  obtain ⟨-, -, s⟩ := three_radii h12 h23 e1 e2 e3
  have h2 := h1.trans h12
  have h3 := h2.trans h23
  have p : 0 < r₁ * r₂ * r₃ * (r₁ + r₂ + r₃) := by positivity
  have : 0 < k * (r₁ * r₂ * r₃ * (r₁ + r₂ + r₃)) := by rw [← s]; positivity
  exact (pos_iff_pos_of_mul_pos this).2 p

/-- **Space can be at rest only between the hole and the edge**, and inside the inner horizon. -/
theorem pos_between (ha : a ≠ 0) {r : ℝ} (hr : 0 < r) : 0 < QL M a k r ↔ r < r₁ ∨ r₂ < r ∧ r < r₃ := by
  have hk := rate_pos h1 h12 h23 e1 e2 e3 ha
  have h2 := h1.trans h12
  have h3 := h2.trans h23
  rw [factor h12 h23 e1 e2 e3 r]
  have hs : 0 < k * (r + r₁ + r₂ + r₃) := by positivity
  rw [show -(k * ((r - r₁) * (r - r₂) * (r - r₃) * (r + r₁ + r₂ + r₃))) = k * (r + r₁ + r₂ + r₃) * ((r - r₁) * (r - r₂) * (r₃ - r)) by ring, mul_pos_iff_of_pos_left hs]
  constructor
  · intro h
    by_contra hc
    simp only [not_or, not_and, not_lt] at hc
    obtain ⟨c1, c2⟩ := hc
    rcases le_or_gt r r₂ with h' | h'
    · have : (r - r₁) * (r - r₂) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
      nlinarith
    · have h'' := c2 h'
      have : 0 ≤ (r - r₁) * (r - r₂) := mul_nonneg (by linarith) (by linarith)
      nlinarith
  · rintro (h | ⟨h, h'⟩)
    · exact mul_pos (mul_pos_of_neg_of_neg (by linarith) (by linarith)) (by linarith)
    · exact mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)

theorem no_fourth (ha : a ≠ 0) {r : ℝ} (hr : 0 < r) (h : QL M a k r = 0) : r = r₁ ∨ r = r₂ ∨ r = r₃ := by
  have hk := rate_pos h1 h12 h23 e1 e2 e3 ha
  have h2 := h1.trans h12
  have h3 := h2.trans h23
  rw [factor h12 h23 e1 e2 e3 r, neg_eq_zero, mul_eq_zero, mul_eq_zero, mul_eq_zero, mul_eq_zero] at h
  rcases h with h | ((h | h) | h) | h
  · exact absurd h hk.ne'
  · left; linarith
  · right; left; linarith
  · right; right; linarith
  · exfalso; linarith

end three

/-! ## When there are three -/

/-- The square of the radius at which the inner horizon and the outer one would meet. -/
def lowSq (a k : ℝ) : ℝ := (1 - k * a ^ 2 - √((1 - k * a ^ 2) ^ 2 - 12 * k * a ^ 2)) / (6 * k)
/-- The square of the radius at which the hole and the edge would meet. -/
def highSq (a k : ℝ) : ℝ := (1 - k * a ^ 2 + √((1 - k * a ^ 2) ^ 2 - 12 * k * a ^ 2)) / (6 * k)
/-- The mass of a hole with a horizon at `r`. -/
def massOf (a k r : ℝ) : ℝ := (r ^ 2 + a ^ 2) * (1 - k * r ^ 2) / (2 * r)

theorem QL_eq {r : ℝ} (hr : r ≠ 0) : QL M a k r = 2 * r * (massOf a k r - M) := by unfold QL massOf; field_simp

/-- The mass near a radius where it turns round. -/
theorem massOf_sub {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (crit : 3 * k * s ^ 4 - (1 - k * a ^ 2) * s ^ 2 + a ^ 2 = 0) : massOf a k r - massOf a k s = (r - s) ^ 2 * (a ^ 2 - k * s ^ 2 * r * (r + 2 * s)) / (2 * r * s ^ 2) := by
  unfold massOf
  rw [div_sub_div _ _ (by positivity) (by positivity), div_eq_div_iff (by positivity) (by positivity)]
  linear_combination (-(4 * r ^ 2 * s * (r - s))) * crit

/-- The two radii at which the mass turns round, once the spin is below the ceiling. -/
theorem critical (hk : 0 < k) (ha : 0 < a) (c1 : k * a ^ 2 < 1) (c2 : 12 * k * a ^ 2 < (1 - k * a ^ 2) ^ 2) :
    ∃ s t : ℝ, 0 < s ∧ s < t ∧ √(lowSq a k) = s ∧ √(highSq a k) = t ∧ 3 * k * (s ^ 2 + t ^ 2) = 1 - k * a ^ 2 ∧ 3 * k * (s ^ 2 * t ^ 2) = a ^ 2 := by
  have hka : 0 < k * a ^ 2 := by positivity
  have hd : 0 < (1 - k * a ^ 2) ^ 2 - 12 * k * a ^ 2 := by linarith
  have hw := Real.sq_sqrt hd.le
  have hw0 := Real.sqrt_pos.2 hd
  set w := √((1 - k * a ^ 2) ^ 2 - 12 * k * a ^ 2) with hwd
  have hlt : w < 1 - k * a ^ 2 := by nlinarith
  have l0 : 0 < lowSq a k := by unfold lowSq; rw [← hwd]; exact div_pos (by linarith) (by positivity)
  have lh : lowSq a k < highSq a k := by unfold lowSq highSq; rw [← hwd]; exact div_lt_div_of_pos_right (by linarith) (by positivity)
  refine ⟨_, _, Real.sqrt_pos.2 l0, Real.sqrt_lt_sqrt l0.le lh, rfl, rfl, ?_, ?_⟩
  · rw [Real.sq_sqrt l0.le, Real.sq_sqrt (l0.trans lh).le, lowSq, highSq, ← hwd]; field_simp; ring
  · have e : ∀ w : ℝ, 3 * k * ((1 - k * a ^ 2 - w) / (6 * k) * ((1 - k * a ^ 2 + w) / (6 * k))) = ((1 - k * a ^ 2) ^ 2 - w ^ 2) / (12 * k) := fun w => by field_simp; ring
    rw [Real.sq_sqrt l0.le, Real.sq_sqrt (l0.trans lh).le, lowSq, highSq, ← hwd, e, hw]; field_simp; ring

/-- Three horizons need the spin below the ceiling. -/
theorem spin_below (hk : 0 < k) (h1 : 0 < r₁) (h12 : r₁ < r₂) (h23 : r₂ < r₃) (e1 : QL M a k r₁ = 0) (e2 : QL M a k r₂ = 0) (e3 : QL M a k r₃ = 0) : k * a ^ 2 < 1 ∧ 12 * k * a ^ 2 < (1 - k * a ^ 2) ^ 2 := by
  obtain ⟨g, m, s⟩ := three_radii h12 h23 e1 e2 e3
  have h2 := h1.trans h12
  have h3 := h2.trans h23
  have c1 : k * a ^ 2 < 1 := by
    have : 0 < k * (r₁ ^ 2 + r₂ ^ 2 + r₃ ^ 2 + r₁ * r₂ + r₁ * r₃ + r₂ * r₃) := by positivity
    linarith
  have c2 : 12 * k * a ^ 2 < (1 - k * a ^ 2) ^ 2 := by
    rw [← g, s]
    -- with `q` the sum of the pairs: squares ≥ q, and q² ≥ 3 r₁r₂r₃(r₁ + r₂ + r₃)
    have sq1 : r₁ * r₂ + r₁ * r₃ + r₂ * r₃ < r₁ ^ 2 + r₂ ^ 2 + r₃ ^ 2 := by nlinarith [sq_pos_of_pos (sub_pos.2 h12), sq_nonneg (r₃ - r₂), sq_nonneg (r₃ - r₁)]
    have sq2 : 3 * (r₁ * r₂ * r₃ * (r₁ + r₂ + r₃)) ≤ (r₁ * r₂ + r₁ * r₃ + r₂ * r₃) ^ 2 := by nlinarith [sq_nonneg (r₁ * r₂ - r₁ * r₃), sq_nonneg (r₁ * r₂ - r₂ * r₃), sq_nonneg (r₁ * r₃ - r₂ * r₃)]
    have q0 : 0 < r₁ * r₂ + r₁ * r₃ + r₂ * r₃ := by positivity
    have sq3 : (2 * (r₁ * r₂ + r₁ * r₃ + r₂ * r₃)) ^ 2 < (r₁ ^ 2 + r₂ ^ 2 + r₃ ^ 2 + r₁ * r₂ + r₁ * r₃ + r₂ * r₃) ^ 2 := pow_lt_pow_left₀ (by linarith) (by positivity) two_ne_zero
    have : 12 * (r₁ * r₂ * r₃ * (r₁ + r₂ + r₃)) < (r₁ ^ 2 + r₂ ^ 2 + r₃ ^ 2 + r₁ * r₂ + r₁ * r₃ + r₂ * r₃) ^ 2 := by nlinarith
    have := mul_lt_mul_of_pos_left this (show 0 < k ^ 2 by positivity)
    linarith
  exact ⟨c1, c2⟩

/-- Three horizons need the mass in the window. -/
theorem mass_between (hk : 0 < k) (ha : 0 < a) (h1 : 0 < r₁) (h12 : r₁ < r₂) (h23 : r₂ < r₃) (e1 : QL M a k r₁ = 0) (e2 : QL M a k r₂ = 0) (e3 : QL M a k r₃ = 0) : massOf a k (√(lowSq a k)) < M ∧ M < massOf a k (√(highSq a k)) := by
  obtain ⟨g, m, s⟩ := three_radii h12 h23 e1 e2 e3
  have h2 := h1.trans h12
  have h3 := h2.trans h23
  obtain ⟨c1, c2⟩ := spin_below hk h1 h12 h23 e1 e2 e3
  obtain ⟨u, t, u0, ut, eu, et, v1, v2⟩ := critical hk ha c1 c2
  have t0 := u0.trans ut
  rw [eu, et]
  have cu : 3 * k * u ^ 4 - (1 - k * a ^ 2) * u ^ 2 + a ^ 2 = 0 := by rw [← v1, ← v2]; ring
  have ct : 3 * k * t ^ 4 - (1 - k * a ^ 2) * t ^ 2 + a ^ 2 = 0 := by rw [← v1, ← v2]; ring
  -- the middle horizon lies between the two critical radii
  have slope : 3 * k * ((r₂ ^ 2 - u ^ 2) * (t ^ 2 - r₂ ^ 2)) = k * r₂ * ((r₂ - r₁) * (r₃ - r₂) * (2 * r₂ + r₁ + r₃)) := by
    have e : 3 * k * ((r₂ ^ 2 - u ^ 2) * (t ^ 2 - r₂ ^ 2)) = -3 * k * r₂ ^ 4 + 3 * k * (u ^ 2 + t ^ 2) * r₂ ^ 2 - 3 * k * (u ^ 2 * t ^ 2) := by ring
    rw [e, v1, v2, ← g, s]; ring
  have sp : 0 < (r₂ ^ 2 - u ^ 2) * (t ^ 2 - r₂ ^ 2) := by
    have : 0 < k * r₂ * ((r₂ - r₁) * (r₃ - r₂) * (2 * r₂ + r₁ + r₃)) := by
      have := sub_pos.2 h12; have := sub_pos.2 h23; positivity
    rw [← slope] at this
    exact (pos_iff_pos_of_mul_pos this).1 (by positivity)
  have hu2 : u ^ 2 < t ^ 2 := pow_lt_pow_left₀ ut u0.le two_ne_zero
  have b1 : u < r₂ := by
    by_contra hc
    have : r₂ ^ 2 ≤ u ^ 2 := pow_le_pow_left₀ h2.le (not_lt.1 hc) 2
    nlinarith
  have b2 : r₂ < t := by
    by_contra hc
    have : t ^ 2 ≤ r₂ ^ 2 := pow_le_pow_left₀ t0.le (not_lt.1 hc) 2
    nlinarith
  have hM : massOf a k r₂ = M := by
    rw [QL_eq h2.ne'] at e2
    exact sub_eq_zero.1 ((mul_eq_zero.1 e2).resolve_left (by positivity))
  refine ⟨?_, ?_⟩
  · have h := massOf_sub (a := a) (k := k) h2 u0 cu
    have p : 0 < a ^ 2 - k * u ^ 2 * r₂ * (r₂ + 2 * u) := by
      rw [← v2, show 3 * k * (u ^ 2 * t ^ 2) - k * u ^ 2 * r₂ * (r₂ + 2 * u) = k * u ^ 2 * (3 * t ^ 2 - r₂ * (r₂ + 2 * u)) by ring]
      have q1 : r₂ * r₂ < t * t := mul_self_lt_mul_self h2.le b2
      have q2 : r₂ * u < t * t := mul_lt_mul'' b2 ut h2.le u0.le
      exact mul_pos (by positivity) (by linarith)
    have : 0 < massOf a k r₂ - massOf a k u := by rw [h]; have := sub_pos.2 b1; positivity
    linarith
  · have h := massOf_sub (a := a) (k := k) h2 t0 ct
    have p : a ^ 2 - k * t ^ 2 * r₂ * (r₂ + 2 * t) < 0 := by
      rw [← v2, show 3 * k * (u ^ 2 * t ^ 2) - k * t ^ 2 * r₂ * (r₂ + 2 * t) = -(k * t ^ 2 * (r₂ * (r₂ + 2 * t) - 3 * u ^ 2)) by ring]
      have q1 : u * u < r₂ * r₂ := mul_self_lt_mul_self u0.le b1
      have q2 : u * u < r₂ * t := mul_lt_mul'' b1 ut u0.le u0.le
      exact neg_neg_of_pos (mul_pos (by positivity) (by linarith))
    have : massOf a k r₂ - massOf a k t < 0 := by
      rw [h]; exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (sq_pos_of_ne_zero (sub_ne_zero.2 b2.ne)) p) (by positivity)
    linarith

/-- Below the ceiling and in the window there are three. -/
theorem three_exist (hk : 0 < k) (ha : 0 < a) (c1 : k * a ^ 2 < 1) (c2 : 12 * k * a ^ 2 < (1 - k * a ^ 2) ^ 2) (m1 : massOf a k (√(lowSq a k)) < M) (m2 : M < massOf a k (√(highSq a k))) :
    ∃ r₁ r₂ r₃, 0 < r₁ ∧ r₁ < r₂ ∧ r₂ < r₃ ∧ QL M a k r₁ = 0 ∧ QL M a k r₂ = 0 ∧ QL M a k r₃ = 0 := by
  obtain ⟨u, t, u0, ut, eu, et, v1, v2⟩ := critical hk ha c1 c2
  have t0 := u0.trans ut
  rw [eu] at m1
  rw [et] at m2
  have cont : Continuous (QL M a k) := (smooth_QL M a k (n := 0)).continuous
  have q0 : 0 < QL M a k 0 := by simp only [QL]; ring_nf; positivity
  have qu : QL M a k u < 0 := by rw [QL_eq u0.ne']; exact mul_neg_of_pos_of_neg (by positivity) (by linarith)
  have qt : 0 < QL M a k t := by rw [QL_eq t0.ne']; exact mul_pos (by positivity) (by linarith)
  have hM : 0 < M := by
    refine lt_trans ?_ m1
    have : k * u ^ 2 < 1 := by nlinarith [sq_nonneg t, mul_pos hk (pow_pos u0 2), mul_pos hk (pow_pos t0 2)]
    exact div_pos (mul_pos (by positivity) (by linarith)) (by positivity)
  obtain ⟨b, hb1, hb2⟩ : ∃ b, t < b ∧ QL M a k b < 0 := by
    refine ⟨t + 1 / k + 1, by have : 0 < 1 / k := by positivity
                              linarith, ?_⟩
    set b := t + 1 / k + 1 with hbd
    have b1 : 1 < b := by have : 0 < 1 / k := by positivity
                          linarith
    have b2 : 1 < k * b := by rw [hbd]; field_simp; nlinarith [mul_pos hk t0]
    have b3 : 1 < k * b ^ 2 := by nlinarith
    have : (b ^ 2 + a ^ 2) * (1 - k * b ^ 2) < 0 := mul_neg_of_pos_of_neg (by positivity) (by linarith)
    have : 0 < M * b := by positivity
    unfold QL; linarith
  obtain ⟨x, ⟨x1, x2⟩, ex⟩ := intermediate_value_Ioo' u0.le cont.continuousOn ⟨qu, q0⟩
  obtain ⟨y, ⟨y1, y2⟩, ey⟩ := intermediate_value_Ioo ut.le cont.continuousOn ⟨qu, qt⟩
  obtain ⟨z, ⟨z1, z2⟩, ez⟩ := intermediate_value_Ioo' hb1.le cont.continuousOn ⟨hb2, qt⟩
  exact ⟨x, y, z, x1, x2.trans y1, y2.trans z1, ex, ey, ez⟩

/-- **Three horizons: a ceiling on the spin and a window for the mass.** -/
theorem three_horizons_iff (hk : 0 < k) (ha : 0 < a) :
    (∃ r₁ r₂ r₃, 0 < r₁ ∧ r₁ < r₂ ∧ r₂ < r₃ ∧ QL M a k r₁ = 0 ∧ QL M a k r₂ = 0 ∧ QL M a k r₃ = 0) ↔
      (k * a ^ 2 < 1 ∧ 12 * k * a ^ 2 < (1 - k * a ^ 2) ^ 2) ∧ massOf a k (√(lowSq a k)) < M ∧ M < massOf a k (√(highSq a k)) :=
  ⟨fun ⟨_, _, _, h1, h12, h23, e1, e2, e3⟩ => ⟨spin_below hk h1 h12 h23 e1 e2 e3, mass_between hk ha h1 h12 h23 e1 e2 e3⟩, fun ⟨⟨c1, c2⟩, m1, m2⟩ => three_exist hk ha c1 c2 m1 m2⟩

/-- The ceiling on the spin in plain form: `H a < 2 − √3`. -/
theorem spin_ceiling {H : ℝ} (hH : 0 < H) (ha : 0 < a) : (H ^ 2 * a ^ 2 < 1 ∧ 12 * H ^ 2 * a ^ 2 < (1 - H ^ 2 * a ^ 2) ^ 2) ↔ H * a < 2 - √3 := by
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h0 := Real.sqrt_nonneg 3
  have h1 : 1 < √3 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have h2 : √3 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hx : 0 < H * a := by positivity
  rw [show H ^ 2 * a ^ 2 = (H * a) ^ 2 by ring, show 12 * H ^ 2 * a ^ 2 = 12 * (H * a) ^ 2 by ring]
  generalize H * a = x at hx
  -- (1 − x²)² − 12x² = (1 − x² − 2√3 x)(1 − x² + 2√3 x), and 1 − x² − 2√3x = (2 − √3 − x)(2 + √3 + x)
  have f : (1 - x ^ 2) ^ 2 - 12 * x ^ 2 = (2 - √3 - x) * (2 + √3 + x) * (1 - x ^ 2 + 2 * √3 * x) := by
    have : (2 - √3 - x) * (2 + √3 + x) = 1 - x ^ 2 - 2 * √3 * x := by linear_combination -h3
    rw [this]; linear_combination 4 * x ^ 2 * h3
  constructor
  · rintro ⟨c1, c2⟩
    have p : 0 < (2 - √3 - x) * (2 + √3 + x) * (1 - x ^ 2 + 2 * √3 * x) := by rw [← f]; linarith
    have p1 : 0 < 1 - x ^ 2 + 2 * √3 * x := by have : 0 ≤ 2 * √3 * x := by positivity
                                               linarith
    have p2 := (pos_iff_pos_of_mul_pos p).2 p1
    have := (pos_iff_pos_of_mul_pos p2).2 (by linarith)
    linarith
  · intro h
    have c1 : x ^ 2 < 1 := by nlinarith
    refine ⟨c1, ?_⟩
    have : 0 < (2 - √3 - x) * (2 + √3 + x) * (1 - x ^ 2 + 2 * √3 * x) := by
      refine mul_pos (mul_pos (by linarith) (by linarith)) ?_
      have : 0 ≤ 2 * √3 * x := by positivity
      linarith
    linarith

/-- **With `Λ < 0` there are never three.** -/
theorem ads_at_most_two (hk : k < 0) (ha : a ≠ 0) : ¬ ∃ r₁ r₂ r₃, 0 < r₁ ∧ r₁ < r₂ ∧ r₂ < r₃ ∧ QL M a k r₁ = 0 ∧ QL M a k r₂ = 0 ∧ QL M a k r₃ = 0 := by
  rintro ⟨r₁, r₂, r₃, h1, h12, h23, e1, e2, e3⟩
  exact absurd (rate_pos h1 h12 h23 e1 e2 e3 ha) (not_lt.2 hk.le)

/-! ## The entropies -/

/-- The relations between the four zeros and the coefficients, over the complex numbers and for either sign of `Λ`. -/
theorem four_zeros {k M a : ℂ} (hk : k ≠ 0) {z₁ z₂ z₃ z₄ : ℂ} (h : ∀ z : ℂ, (z ^ 2 + a ^ 2) * (1 - k * z ^ 2) - 2 * M * z = -(k * ((z - z₁) * (z - z₂) * (z - z₃) * (z - z₄)))) :
    z₁ + z₂ + z₃ + z₄ = 0 ∧ k * (z₁ * z₂ + z₁ * z₃ + z₁ * z₄ + z₂ * z₃ + z₂ * z₄ + z₃ * z₄) = -(1 - k * a ^ 2) := by
  have a1 := h 1
  have a2 := h (-1)
  have a3 := h 2
  have a4 := h (-2)
  have a0 := h 0
  constructor
  · apply mul_left_cancel₀ hk
    linear_combination (1 / 6) * (a1 - a2) - (1 / 12) * (a3 - a4)
  · linear_combination (1 / 2) * (a1 + a2) - a0

/-- **The four entropies add up to `2π/k`, whatever the mass and the spin**, for either sign of `Λ`. -/
theorem sum_any {k M a : ℂ} (hk : k ≠ 0) (hX : 1 + k * a ^ 2 ≠ 0) {z₁ z₂ z₃ z₄ : ℂ} (h : ∀ z : ℂ, (z ^ 2 + a ^ 2) * (1 - k * z ^ 2) - 2 * M * z = -(k * ((z - z₁) * (z - z₂) * (z - z₃) * (z - z₄)))) :
    π * (z₁ ^ 2 + a ^ 2) / (1 + k * a ^ 2) + π * (z₂ ^ 2 + a ^ 2) / (1 + k * a ^ 2) + π * (z₃ ^ 2 + a ^ 2) / (1 + k * a ^ 2) + π * (z₄ ^ 2 + a ^ 2) / (1 + k * a ^ 2) = 2 * π / k := by
  obtain ⟨s, t⟩ := four_zeros hk h
  rw [← add_div, ← add_div, ← add_div, div_eq_div_iff hX hk]
  linear_combination (π * k * (z₁ + z₂ + z₃ + z₄)) * s - 2 * π * t

/-- **Their product is `(2π²J/k)²`**: it knows the angular momentum and not the mass. -/
theorem product_any {k M a : ℂ} (hk : k ≠ 0) (hX : 1 + k * a ^ 2 ≠ 0) {z₁ z₂ z₃ z₄ : ℂ} (h : ∀ z : ℂ, (z ^ 2 + a ^ 2) * (1 - k * z ^ 2) - 2 * M * z = -(k * ((z - z₁) * (z - z₂) * (z - z₃) * (z - z₄)))) :
    (π * (z₁ ^ 2 + a ^ 2) / (1 + k * a ^ 2)) * (π * (z₂ ^ 2 + a ^ 2) / (1 + k * a ^ 2)) * (π * (z₃ ^ 2 + a ^ 2) / (1 + k * a ^ 2)) * (π * (z₄ ^ 2 + a ^ 2) / (1 + k * a ^ 2)) = (2 * π ^ 2 * (a * M / (1 + k * a ^ 2) ^ 2) / k) ^ 2 := by
  have i2 := Complex.I_sq
  have p := h (Complex.I * a)
  have m := h (-(Complex.I * a))
  have z : (Complex.I * a) ^ 2 + a ^ 2 = 0 := by linear_combination a ^ 2 * i2
  have z' : (-(Complex.I * a)) ^ 2 + a ^ 2 = 0 := by linear_combination a ^ 2 * i2
  rw [z] at p
  rw [z'] at m
  have f : ∀ w : ℂ, (Complex.I * a - w) * (-(Complex.I * a) - w) = w ^ 2 + a ^ 2 := fun w => by linear_combination (-a ^ 2) * i2
  have key : k ^ 2 * ((z₁ ^ 2 + a ^ 2) * (z₂ ^ 2 + a ^ 2) * (z₃ ^ 2 + a ^ 2) * (z₄ ^ 2 + a ^ 2)) = 4 * M ^ 2 * a ^ 2 := by
    rw [← f z₁, ← f z₂, ← f z₃, ← f z₄]
    have pm := congrArg₂ (fun x y => x * y) p m
    beta_reduce at pm
    linear_combination -pm - 4 * M ^ 2 * a ^ 2 * i2
  obtain ⟨X, eX⟩ : ∃ X, X = 1 + k * a ^ 2 := ⟨_, rfl⟩
  rw [← eX] at hX ⊢
  have e : (π * (z₁ ^ 2 + a ^ 2) / X) * (π * (z₂ ^ 2 + a ^ 2) / X) * (π * (z₃ ^ 2 + a ^ 2) / X) * (π * (z₄ ^ 2 + a ^ 2) / X) = π ^ 4 * ((z₁ ^ 2 + a ^ 2) * (z₂ ^ 2 + a ^ 2) * (z₃ ^ 2 + a ^ 2) * (z₄ ^ 2 + a ^ 2)) / X ^ 4 := by field_simp
  have e' : (2 * π ^ 2 * (a * M / X ^ 2) / k) ^ 2 = π ^ 4 * (4 * M ^ 2 * a ^ 2) / (k ^ 2 * X ^ 4) := by field_simp; ring
  rw [e, e', ← key, mul_left_comm ((π : ℂ) ^ 4) (k ^ 2), mul_div_mul_left _ _ (pow_ne_zero 2 hk)]

section three
variable (h1 : 0 < r₁) (h12 : r₁ < r₂) (h23 : r₂ < r₃) (e1 : QL M a k r₁ = 0) (e2 : QL M a k r₂ = 0) (e3 : QL M a k r₃ = 0)
include h12 h23 e1 e2 e3

/-- **One number shared among four horizons**: the inner one, the hole's, the universe's and the one at `−(r₁ + r₂ + r₃)` have together the entropy `2π/k`, whatever the mass and the spin. -/
theorem sum_entropies (hk : 0 < k) : quarterArea a k r₁ + quarterArea a k r₂ + quarterArea a k r₃ + quarterArea a k (-(r₁ + r₂ + r₃)) = 2 * π / k := by
  obtain ⟨g, -, -⟩ := three_radii h12 h23 e1 e2 e3
  have hX : 1 + k * a ^ 2 ≠ 0 := by positivity
  unfold quarterArea
  rw [← add_div, ← add_div, ← add_div, div_eq_div_iff hX hk.ne']
  linear_combination 2 * π * g

/-- **The product knows the angular momentum and not the mass.** -/
theorem product_entropies (hk : 0 < k) : quarterArea a k r₁ * quarterArea a k r₂ * quarterArea a k r₃ * quarterArea a k (-(r₁ + r₂ + r₃)) = (2 * π ^ 2 * spinJ M a k / k) ^ 2 := by
  have F := factor h12 h23 e1 e2 e3
  obtain ⟨g, m, s⟩ := three_radii h12 h23 e1 e2 e3
  have hX : 1 + k * a ^ 2 ≠ 0 := by positivity
  have key : k ^ 2 * ((r₁ ^ 2 + a ^ 2) * (r₂ ^ 2 + a ^ 2) * (r₃ ^ 2 + a ^ 2) * ((-(r₁ + r₂ + r₃)) ^ 2 + a ^ 2)) = 4 * M ^ 2 * a ^ 2 := by
    -- the product is |Q(ia)|²/k²: with e₁ = 0 it is (e₄ − e₂a² + a⁴)² + a²e₃²
    have e : (r₁ ^ 2 + a ^ 2) * (r₂ ^ 2 + a ^ 2) * (r₃ ^ 2 + a ^ 2) * ((-(r₁ + r₂ + r₃)) ^ 2 + a ^ 2) =
        (a ^ 4 + (r₁ ^ 2 + r₂ ^ 2 + r₃ ^ 2 + r₁ * r₂ + r₁ * r₃ + r₂ * r₃) * a ^ 2 - r₁ * r₂ * r₃ * (r₁ + r₂ + r₃)) ^ 2 + a ^ 2 * ((r₁ + r₂) * (r₁ + r₃) * (r₂ + r₃)) ^ 2 := by ring
    have z : k * (a ^ 4 + (r₁ ^ 2 + r₂ ^ 2 + r₃ ^ 2 + r₁ * r₂ + r₁ * r₃ + r₂ * r₃) * a ^ 2 - r₁ * r₂ * r₃ * (r₁ + r₂ + r₃)) = 0 := by linear_combination a ^ 2 * g + s
    rw [e, show ∀ x y : ℝ, k ^ 2 * (x ^ 2 + a ^ 2 * y ^ 2) = (k * x) ^ 2 + a ^ 2 * (k * y) ^ 2 from fun x y => by ring, z, ← m]; ring
  unfold quarterArea spinJ
  obtain ⟨X, eX⟩ : ∃ X, X = 1 + k * a ^ 2 := ⟨_, rfl⟩
  rw [← eX] at hX ⊢
  have k0 := hk.ne'
  have e : (π * (r₁ ^ 2 + a ^ 2) / X) * (π * (r₂ ^ 2 + a ^ 2) / X) * (π * (r₃ ^ 2 + a ^ 2) / X) * (π * ((-(r₁ + r₂ + r₃)) ^ 2 + a ^ 2) / X) = π ^ 4 * ((r₁ ^ 2 + a ^ 2) * (r₂ ^ 2 + a ^ 2) * (r₃ ^ 2 + a ^ 2) * ((-(r₁ + r₂ + r₃)) ^ 2 + a ^ 2)) / X ^ 4 := by field_simp
  have e' : (2 * π ^ 2 * (a * M / X ^ 2) / k) ^ 2 = π ^ 4 * (4 * M ^ 2 * a ^ 2) / (k ^ 2 * X ^ 4) := by field_simp; ring
  rw [e, e', ← key, mul_left_comm (π ^ 4) (k ^ 2), mul_div_mul_left _ _ (pow_ne_zero 2 k0)]

/-- **Empty space has the most**: the hole and the edge of the universe together have less than `π/k`. -/
theorem empty_is_most (h1 : 0 < r₁) (hk : 0 < k) : quarterArea a k r₂ + quarterArea a k r₃ < π / k := by
  have S := sum_entropies h12 h23 e1 e2 e3 hk
  have h2 := h1.trans h12
  have h3 := h2.trans h23
  have d : quarterArea a k r₂ + quarterArea a k r₃ < quarterArea a k r₁ + quarterArea a k (-(r₁ + r₂ + r₃)) := by
    unfold quarterArea
    rw [← add_div, ← add_div]
    refine div_lt_div_of_pos_right ?_ (by positivity)
    have : 0 < π * (2 * r₁ ^ 2 + 2 * (r₁ * r₂ + r₁ * r₃ + r₂ * r₃)) := by have := pi_pos; positivity
    nlinarith
  have : 2 * π / k = 2 * (π / k) := by ring
  linarith

end three

/-- **Without spin it is twice the relation of join 808**: for a hole at rest, `r₁ r₂` there and the fourth zero here are the same missing piece. -/
theorem two_entropies_again {H r s : ℝ} (hr : 0 < r) (hrs : r < s) (e1 : RH.DeSitterHole.F4 M H r = 0) (e2 : RH.DeSitterHole.F4 M H s = 0) (hH : 0 < H) :
    quarterArea 0 (H ^ 2) 0 + quarterArea 0 (H ^ 2) r + quarterArea 0 (H ^ 2) s + quarterArea 0 (H ^ 2) (-(0 + r + s)) = 2 * (RH.OneConstant.quarter (r, H) + RH.OneConstant.quarter (s, H) + π * (r * s)) ∧
    quarterArea 0 (H ^ 2) 0 + quarterArea 0 (H ^ 2) r + quarterArea 0 (H ^ 2) s + quarterArea 0 (H ^ 2) (-(0 + r + s)) = 2 * π / H ^ 2 := by
  have e : quarterArea 0 (H ^ 2) 0 + quarterArea 0 (H ^ 2) r + quarterArea 0 (H ^ 2) s + quarterArea 0 (H ^ 2) (-(0 + r + s)) = 2 * (RH.OneConstant.quarter (r, H) + RH.OneConstant.quarter (s, H) + π * (r * s)) := by
    simp only [quarterArea, RH.OneConstant.quarter]; ring
  exact ⟨e, by rw [e, RH.OneConstant.two_entropies hr hrs e1 e2 hH]; ring⟩

end RH.TurningLambda
