import Vendor.Whole.Dec25.PenroseFocusing.Lens
import Vendor.Whole.Dec31.ExactRipple.ExactRipple

/-!
# A row of crossed gravitational pulses focuses as light does, at the square of its shear

Tom, 2027-01-02: "can we dig into openai cosmic censorship and penrose", then "Write the join".

**What the tree had**, used by name. Two crossed pulses of gravitational waves `w` apart have the power `p² w` in both directions, as matter has (`RH.PenroseFocusing.waves_focus_as_matter`, 25 December, after Penrose 1966). Smooth ripples of a plane wave become a stream of light
(`RH.ExactRipple.ripples_become_light`, 31 December, the example of OpenAI's "Vacuum gravitational collapse III"). Nothing joined the two.

**The row.** Pulses stand at `0, w, 2w, …`. The pulse at `n w` is a lens of power `±2q` in one direction and `∓2q` in the other, the sign changing from each pulse to the next; the first is cut in half. Between pulses space is empty and flat.

* **`cell_eq_pairs`**, **`pair_rate`**: cut every pulse in half. Then one gap with a half pulse at each end is the pair of `waves_focus_as_matter`, and its power over its length is `q²`, exactly, at every spacing.
* **`row_is_cells`**: the row is the powers of that cell. `row_even`: the height after `2k` gaps is `cos(2k·arcsin(q w))`, exactly.
* **`pulses_become_light`**: as `w → 0` the metrics `pulseWave q w`, each a vacuum metric between its pulses, converge uniformly to the metric with both sides `cos(q u)`. That one is not a vacuum metric: it solves Einstein's equations with a stream of light of energy `2q²`.
  **The energy of the light is that of the shear, at each place**: twice the square of the shear of the row tends to `2q²` uniformly. For the smooth ripple this holds in the mean only.
* **`same_light`**: at `q = 1/√2` the row and the smooth ripple of `ripples_become_light` have the same limit.

**At the pulses.** `jumps_cancel`: a pulse changes the two rates of opening `A'/A`, `B'/B` by opposite amounts, so their sum, which is all of the Ricci tensor (`RH.ExactRipple.ricci_rosen`), gets nothing. Einstein's equation as an equation of distributions across a pulse is not stated.

**Triviality check.** `pair_rate` is `p² w / w`. The content is the limit for the metrics, and that it is the limit of the smooth ripple. The idea that waves focus as matter does is Penrose's, and OpenAI's paper III has it for every gas of light; this is one exact family.

**Not here.** Waves that are not plane. Collapse, a singularity, cosmic censorship.
-/

set_option autoImplicit false

noncomputable section

namespace RH.PulseRow

open Set Filter Matrix RH.GravityLaw
open RH.PenroseFocusing (flight lens power flight_ray lens_ray waves_focus_as_matter power_two_lenses)
open RH.ExactRipple (rosen ricci_rosen rosen_off stream einstein_stream ripple ripples_become_light)
open scoped Topology MatrixGroups

/-! ## 1. One gap is Penrose's pair -/

theorem lens_mul_lens (P Q : ℝ) : lens P * lens Q = lens (P + Q) := by
  apply Subtype.ext
  show (lens P).1 * (lens Q).1 = (lens (P + Q)).1
  ext i j
  fin_cases i <;> fin_cases j <;> simp [lens, Matrix.mul_apply, Fin.sum_univ_two]
  ring

/-- Two gaps of the row, from the middle of one pulse to the middle of the next of its sign. -/
def cell (q w : ℝ) : SL(2, ℝ) := lens q * flight w * lens (-(2 * q)) * flight w * lens q

/-- **The cell is two of Penrose's pairs**, each a gap with half a pulse at either end. -/
theorem cell_eq_pairs (q w : ℝ) : cell q w = (lens q * flight w * lens (-q)) * (lens (-q) * flight w * lens q) := by
  rw [cell, show -(2 * q) = -q + -q by ring, ← lens_mul_lens]
  simp only [mul_assoc]

/-- **The power of a gap over its length is the square of the half pulse**, in both directions. -/
theorem pair_rate {q w : ℝ} (hq : q ≠ 0) (hw : 0 < w) :
    power (lens (-q) * flight w * lens q) / w = q ^ 2 ∧ power (lens q * flight w * lens (-q)) / w = q ^ 2 := by
  obtain ⟨h1, h2, -⟩ := waves_focus_as_matter hq hw
  rw [h1, h2]
  constructor <;> field_simp

/-! ## 2. The row -/

/-- The power of the pulse at `n w`; the first is a half. -/
def pulse (q : ℝ) (n : ℕ) : ℝ := if n = 0 then q else (-1) ^ n * (2 * q)

/-- The ray that is level at the middle of the first pulse, just after the pulse at `n w`: its height and its slope. -/
def ray (q w : ℝ) : ℕ → Fin 2 → ℝ
  | 0 => (lens (pulse q 0)).1 *ᵥ ![1, 0]
  | n + 1 => (lens (pulse q (n + 1)) * flight w).1 *ᵥ ray q w n

theorem ray_zero (q w : ℝ) : ray q w 0 = ![1, -q] := by
  rw [ray, lens_ray]; simp [pulse]

theorem ray_succ (q w : ℝ) (n : ℕ) : ray q w (n + 1) = ![ray q w n 0 + w * ray q w n 1, ray q w n 1 - pulse q (n + 1) * (ray q w n 0 + w * ray q w n 1)] := by
  have e : ray q w n = ![ray q w n 0, ray q w n 1] := by ext i; fin_cases i <;> rfl
  rw [ray, show (lens (pulse q (n + 1)) * flight w).1 = (lens (pulse q (n + 1))).1 * (flight w).1 from rfl, ← mulVec_mulVec]
  conv_lhs => rw [e, flight_ray, lens_ray]

/-- **The row is made of Penrose's pairs**: after `2k` gaps it is the `k`-th power of the cell, and the second half of the last pulse. -/
theorem row_is_cells (q w : ℝ) (k : ℕ) : ray q w (2 * k) = (lens q * cell q w ^ k).1 *ᵥ ![1, 0] := by
  induction k with
  | zero => rw [mul_zero, pow_zero, mul_one]; simp [ray, pulse]
  | succ k ih =>
    have p1 : pulse q (2 * k + 1) = -(2 * q) := by simp [pulse, pow_succ, pow_mul]
    have p2 : pulse q (2 * k + 1 + 1) = q + q := by simp [pulse, pow_succ, pow_mul]; ring
    have e : lens q * cell q w ^ (k + 1) = (lens (q + q) * flight w) * ((lens (-(2 * q)) * flight w) * (lens q * cell q w ^ k)) := by
      rw [pow_succ', cell, ← lens_mul_lens]; simp only [mul_assoc]
    rw [show 2 * (k + 1) = 2 * k + 1 + 1 by ring, ray, ray, p1, p2, ih, e, mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc]
    rfl

/-- **After an even number of gaps the row has turned the ray by an exact angle.** `y` is the angle with `sin y = q w`. -/
theorem row_even {q w y : ℝ} (hy : Real.sin y = q * w) (h1 : 1 + q * w ≠ 0) (k : ℕ) :
    ray q w (2 * k) = ![Real.cos (2 * k * y), -(q * (Real.cos y / (1 + q * w)) * Real.sin (2 * k * y)) - q * Real.cos (2 * k * y)] := by
  induction k with
  | zero => rw [mul_zero, ray_zero]; simp
  | succ k ih =>
    have p1 : pulse q (2 * k + 1) = -(2 * q) := by simp [pulse, pow_succ, pow_mul]
    have p2 : pulse q (2 * k + 1 + 1) = 2 * q := by simp [pulse, pow_succ, pow_mul]
    have hc : Real.cos y ^ 2 = 1 - (q * w) ^ 2 := by rw [← hy, Real.cos_sq']
    have a1 : Real.cos (2 * (k + 1 : ℕ) * y) = Real.cos (2 * k * y) * (1 - 2 * (q * w) ^ 2) - Real.sin (2 * k * y) * (2 * (q * w) * Real.cos y) := by
      rw [show 2 * ((k + 1 : ℕ) : ℝ) * y = 2 * k * y + 2 * y by push_cast; ring, Real.cos_add, Real.cos_two_mul, Real.sin_two_mul, hc, hy]; ring
    have a2 : Real.sin (2 * (k + 1 : ℕ) * y) = Real.sin (2 * k * y) * (1 - 2 * (q * w) ^ 2) + Real.cos (2 * k * y) * (2 * (q * w) * Real.cos y) := by
      rw [show 2 * ((k + 1 : ℕ) : ℝ) * y = 2 * k * y + 2 * y by push_cast; ring, Real.sin_add, Real.cos_two_mul, Real.sin_two_mul, hc, hy]; ring
    rw [show 2 * (k + 1) = 2 * k + 1 + 1 by ring, ray_succ, ray_succ, p1, p2, ih, a1, a2]
    obtain ⟨r, hr⟩ : ∃ r, r = Real.cos y / (1 + q * w) := ⟨_, rfl⟩
    have e1 : r * (1 + q * w) = Real.cos y := by rw [hr]; field_simp
    have e2 : r * Real.cos y = 1 - q * w := by
      refine mul_right_cancel₀ h1 ?_
      linear_combination Real.cos y * e1 + hc
    rw [← hr]
    generalize Real.cos (2 * k * y) = C
    generalize Real.sin (2 * k * y) = S
    generalize Real.cos y = c at e1 e2
    simp only [cons_val_zero, cons_val_one]
    refine congrArg₂ (fun a b : ℝ => ![a, b]) ?_ ?_
    · linear_combination (-2 * q * w * S) * e1
    · linear_combination (2 * q * w * q * C) * e2 + (2 * q * w * q * S) * e1

/-! ## 3. The metric -/

/-- Which gap. -/
def gap (w u : ℝ) : ℕ := ⌊u / w⌋₊

/-- The height of the ray at `u`, and its slope there. -/
def height (q w u : ℝ) : ℝ := ((flight (u - gap w u * w)).1 *ᵥ ray q w (gap w u)) 0
def slope (q w u : ℝ) : ℝ := ray q w (gap w u) 1

theorem height_eq (q w u : ℝ) : height q w u = ray q w (gap w u) 0 + (u - gap w u * w) * ray q w (gap w u) 1 := by
  have e : ray q w (gap w u) = ![ray q w (gap w u) 0, ray q w (gap w u) 1] := by ext i; fin_cases i <;> rfl
  rw [height]; conv_lhs => rw [e, flight_ray]
  rfl

/-- **The row of crossed pulses**: a plane wave whose two sides are the rays of the pulses `±2q` and `∓2q`. -/
def pulseWave (q w : ℝ) : MetricField 4 := rosen (height q w) (height (-q) w)

/-- Its shear: half the difference of the two rates of opening. -/
def shear (q w u : ℝ) : ℝ := (slope q w u / height q w u - slope (-q) w u / height (-q) w u) / 2

/-- **The jumps cancel**: at a pulse the two rates of opening change by opposite amounts. -/
theorem jumps_cancel (P : ℝ) {x s x' s' : ℝ} (hx : x ≠ 0) (hx' : x' ≠ 0) :
    (((lens P).1 *ᵥ ![x, s]) 1 / ((lens P).1 *ᵥ ![x, s]) 0 - s / x) + (((lens (-P)).1 *ᵥ ![x', s']) 1 / ((lens (-P)).1 *ᵥ ![x', s']) 0 - s' / x') = 0 := by
  rw [lens_ray, lens_ray]; simp; field_simp; ring

theorem gap_le {w u : ℝ} (hw : 0 < w) (hu : 0 ≤ u) : gap w u * w ≤ u ∧ u < gap w u * w + w := by
  have h1 := Nat.floor_le (div_nonneg hu hw.le)
  have h2 := Nat.lt_floor_add_one (u / w)
  rw [le_div_iff₀ hw] at h1
  rw [div_lt_iff₀ hw] at h2
  exact ⟨h1, by rw [gap]; linarith⟩

/-- Away from the pulses the gap does not change. -/
theorem gap_const {w u : ℝ} (hw : 0 < w) (hu : 0 < u) (hn : ∀ n : ℕ, u ≠ n * w) : ∀ᶠ s in 𝓝 u, gap w s = gap w u := by
  obtain ⟨h1, h2⟩ := gap_le hw hu.le
  have h3 : gap w u * w < u := lt_of_le_of_ne h1 (hn _).symm
  filter_upwards [Ioo_mem_nhds h3 h2] with s hs
  have h0 : 0 ≤ (gap w u : ℝ) * w := by positivity
  have hs0 : 0 ≤ s := h0.trans hs.1.le
  refine (Nat.floor_eq_iff (div_nonneg hs0 hw.le)).2 ⟨?_, ?_⟩
  · rw [le_div_iff₀ hw]; exact hs.1.le
  · rw [div_lt_iff₀ hw]; linarith [hs.2]

theorem height_deriv (q : ℝ) {w u : ℝ} (hw : 0 < w) (hu : 0 < u) (hn : ∀ n : ℕ, u ≠ n * w) :
    (∀ᶠ s in 𝓝 u, HasDerivAt (height q w) (slope q w s) s) ∧ HasDerivAt (slope q w) 0 u := by
  have hg := gap_const hw hu hn
  constructor
  · filter_upwards [hg.eventually_nhds, hg] with s hs hs'
    have h1 : height q w =ᶠ[𝓝 s] fun v => ray q w (gap w u) 0 + (v - gap w u * w) * ray q w (gap w u) 1 := hs.mono fun v hv => by rw [height_eq, hv]
    refine HasDerivAt.congr_of_eventuallyEq ?_ h1
    rw [slope, hs']
    exact ((((hasDerivAt_id s).sub_const _).mul_const _).const_add _).congr_deriv (one_mul _)
  · exact (hasDerivAt_const u (slope q w u)).congr_of_eventuallyEq (hg.mono fun v hv => by rw [slope, slope, hv])

/-! ## 4. The row is near the limit -/

set_option maxHeartbeats 1000000 in
/-- **The height is near `cos(q u)` and the slope near `−q sin(q u) ∓ q cos(q u)`**, with an error `C w`. -/
theorem row_near (q : ℝ) {T : ℝ} (hT : 0 < T) : ∃ C : ℝ, 0 < C ∧ ∀ w : ℝ, 0 < w → |q| * w ≤ 1 / 2 → ∀ u ∈ Icc 0 T,
    |height q w u - Real.cos (q * u)| ≤ C * w ∧ |slope q w u - (-(q * Real.sin (q * u)) - (-1) ^ gap w u * (q * Real.cos (q * u)))| ≤ C * w := by
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = |q| := ⟨_, rfl⟩
  have hQ0 : 0 ≤ Q := hQ ▸ abs_nonneg q
  obtain ⟨D, hD⟩ : ∃ D, D = 4 * Q ^ 2 * T + 2 * Q := ⟨_, rfl⟩
  have hD0 : 0 ≤ D := by rw [hD]; positivity
  refine ⟨4 * D + 14 * Q + 12 * Q ^ 2 + 4 * Q * D + 1, by positivity, fun w hw hqw u hu => ?_⟩
  rw [← hQ] at hqw
  obtain ⟨g1, g2⟩ := gap_le hw hu.1
  -- the angle
  have hh : |q * w| = Q * w := by rw [abs_mul, abs_of_pos hw, hQ]
  have hh' : |q * w| ≤ 1 / 2 := hh ▸ hqw
  obtain ⟨y, hy⟩ : ∃ y, y = Real.arcsin (q * w) := ⟨_, rfl⟩
  have sy : Real.sin y = q * w := by rw [hy]; exact Real.sin_arcsin (by linarith [(abs_le.1 hh').1]) (by linarith [(abs_le.1 hh').2])
  have y1 : |y| ≤ 2 * (Q * w) := by
    have h := Real.mul_abs_le_abs_sin (x := y) (by rw [hy]; exact abs_le.2 ⟨Real.neg_pi_div_two_le_arcsin _, Real.arcsin_le_pi_div_two _⟩)
    rw [sy, hh, div_mul_eq_mul_div, div_le_iff₀ Real.pi_pos] at h
    nlinarith [Real.pi_le_four, mul_nonneg hQ0 hw.le]
  have y2 : |y| ≤ 1 := by linarith
  have y0 := abs_nonneg y
  have ysq : y ^ 2 ≤ 4 * (Q * w) ^ 2 := by rw [← sq_abs]; nlinarith
  have d1 : |y - q * w| ≤ 4 * (Q * w) ^ 2 := by
    have h := Real.sin_bound y2
    rw [sy] at h
    have h3 : |y ^ 3 / 6| ≤ |y| ^ 2 / 6 := by
      rw [abs_div, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 6)]
      exact div_le_div_of_nonneg_right (pow_le_pow_of_le_one y0 y2 (by norm_num)) (by norm_num)
    have h5 : |y| ^ 5 ≤ |y| ^ 2 := pow_le_pow_of_le_one y0 y2 (by norm_num)
    rw [sq_abs] at h3 h5
    have hy2 := sq_nonneg y
    rw [abs_le] at h h3 ⊢
    constructor <;> linarith [h.1, h.2, h3.1, h3.2]
  have hQw : 0 ≤ Q * w := mul_nonneg hQ0 hw.le
  have cy : |Real.cos y - 1| ≤ Q * w := by
    have := Real.one_sub_sq_div_two_le_cos (x := y)
    have := Real.cos_le_one y
    rw [abs_le]; constructor <;> nlinarith
  have pos : 1 / 2 ≤ 1 + q * w := by linarith [(abs_le.1 hh').1]
  obtain ⟨r, hr⟩ : ∃ r, r = Real.cos y / (1 + q * w) := ⟨_, rfl⟩
  have r1 : |r - 1| ≤ 4 * (Q * w) := by
    rw [hr, div_sub_one (by linarith), abs_div, abs_of_pos (by linarith : 0 < 1 + q * w), div_le_iff₀ (by linarith)]
    have : |Real.cos y - (1 + q * w)| ≤ 2 * (Q * w) := by
      have h1 := abs_le.1 cy
      have h2 := abs_le.1 hh.le
      rw [abs_le]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
    nlinarith
  -- the ray after an even number of gaps
  obtain ⟨c, hc⟩ : ∃ c, c = Real.cos (q * u) := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s, s = Real.sin (q * u) := ⟨_, rfl⟩
  have aq : ∀ x : ℝ, |q * x| = Q * |x| := fun x => by rw [abs_mul, hQ]
  have even : ∀ k : ℕ, (2 * k : ℝ) * w ≤ u → u ≤ 2 * k * w + 2 * w →
      |ray q w (2 * k) 0 - c| ≤ D * w ∧ |ray q w (2 * k) 1 - (-(q * s) - q * c)| ≤ (4 * Q ^ 2 + 2 * Q * D) * w ∧ |ray q w (2 * k) 1| ≤ 4 * Q := fun k k1 k2 => by
    have ang : |2 * k * y - q * u| ≤ D * w := by
      have e : 2 * k * y - q * u = 2 * k * (y - q * w) + q * (2 * k * w - u) := by ring
      have b1 : |2 * k * (y - q * w)| ≤ 4 * Q ^ 2 * T * w := by
        rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * k)]
        calc 2 * k * |y - q * w| ≤ 2 * k * (4 * (Q * w) ^ 2) := mul_le_mul_of_nonneg_left d1 (by positivity)
          _ = (2 * k * w) * (4 * Q ^ 2 * w) := by ring
          _ ≤ T * (4 * Q ^ 2 * w) := mul_le_mul_of_nonneg_right (k1.trans hu.2) (by positivity)
          _ = _ := by ring
      have b2 : |q * (2 * k * w - u)| ≤ 2 * Q * w := by
        rw [aq]
        have : |2 * k * w - u| ≤ 2 * w := abs_le.2 ⟨by linarith, by linarith⟩
        nlinarith
      rw [e, hD]
      exact (abs_add_le _ _).trans (by linarith)
    have hce : |Real.cos (2 * k * y) - c| ≤ D * w := hc ▸ (Real.abs_cos_sub_cos_le _ _).trans ang
    have hse : |Real.sin (2 * k * y) - s| ≤ D * w := hs ▸ (Real.abs_sin_sub_sin_le _ _).trans ang
    rw [row_even sy (by linarith) k, ← hr]
    simp only [cons_val_zero, cons_val_one]
    have cs := Real.abs_sin_le_one (2 * k * y)
    have cc := Real.abs_cos_le_one (2 * k * y)
    generalize Real.cos (2 * k * y) = C at *
    generalize Real.sin (2 * k * y) = S at *
    have t1 : |(r - 1) * S| ≤ 4 * (Q * w) := by
      rw [abs_mul]; exact (mul_le_of_le_one_right (abs_nonneg _) cs).trans r1
    have t2 : |r * S| ≤ 3 := by
      have e : r * S = (r - 1) * S + S := by ring
      rw [e]; exact (abs_add_le _ _).trans (by linarith)
    refine ⟨hce, ?_, ?_⟩
    · have e : -(q * r * S) - q * C - (-(q * s) - q * c) = -(q * ((r - 1) * S + (S - s) + (C - c))) := by ring
      rw [e, abs_neg, aq]
      have : |(r - 1) * S + (S - s) + (C - c)| ≤ 4 * (Q * w) + D * w + D * w := (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add t1 hse)) hce)
      calc _ ≤ Q * (4 * (Q * w) + D * w + D * w) := mul_le_mul_of_nonneg_left this hQ0
        _ = _ := by ring
    · have e : -(q * r * S) - q * C = -(q * (r * S + C)) := by ring
      rw [e, abs_neg, aq]
      have : |r * S + C| ≤ 4 := (abs_add_le _ _).trans (by linarith)
      nlinarith
  rw [height_eq, slope, ← hc, ← hs]
  have hw0 : 0 ≤ D * w := by positivity
  have hQ2 : 0 ≤ Q ^ 2 * w := by positivity
  have hQD : 0 ≤ Q * D * w := by positivity
  generalize gap w u = m at g1 g2 ⊢
  have t0 : |u - m * w| ≤ w := abs_le.2 ⟨by linarith, by linarith⟩
  rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
  · push_cast at g1 g2 t0 ⊢
    obtain ⟨e1, e2, e3⟩ := even k g1 (by linarith)
    have p : ((-1 : ℝ)) ^ (2 * k) = 1 := by simp [pow_mul]
    rw [p, one_mul]
    have t : |(u - 2 * k * w) * ray q w (2 * k) 1| ≤ w * (4 * Q) := by rw [abs_mul]; exact mul_le_mul t0 e3 (abs_nonneg _) hw.le
    constructor
    · rw [show ∀ a b : ℝ, a + b - c = (a - c) + b by intros; ring]
      exact (abs_add_le _ _).trans (by linarith)
    · exact e2.trans (by linarith)
  · push_cast at g1 g2 t0 ⊢
    obtain ⟨e1, e2, e3⟩ := even k (by linarith) (by linarith)
    have p : ((-1 : ℝ)) ^ (2 * k + 1) = -1 := by simp [pow_succ, pow_mul]
    have p1 : pulse q (2 * k + 1) = -(2 * q) := by simp [pulse, pow_succ, pow_mul]
    rw [p, ray_succ, p1]
    simp only [cons_val_zero, cons_val_one]
    generalize ray q w (2 * k) 0 = a at *
    generalize ray q w (2 * k) 1 = b at *
    have t : |w * b| ≤ w * (4 * Q) := by rw [abs_mul, abs_of_pos hw]; exact mul_le_mul_of_nonneg_left e3 hw.le
    have x1 : |a + w * b - c| ≤ (D + 4 * Q) * w := by
      rw [show a + w * b - c = (a - c) + w * b by ring]
      exact (abs_add_le _ _).trans (by linarith)
    have hc1 : |c| ≤ 1 := hc ▸ Real.abs_cos_le_one _
    have slo : |b - -(2 * q) * (a + w * b) - (-(q * s) - -1 * (q * c))| ≤ (4 * Q ^ 2 + 2 * Q * D) * w + 2 * Q * ((D + 4 * Q) * w) := by
      have e : b - -(2 * q) * (a + w * b) - (-(q * s) - -1 * (q * c)) = (b - (-(q * s) - q * c)) + q * (2 * (a + w * b - c)) := by ring
      rw [e]
      refine (abs_add_le _ _).trans (add_le_add e2 ?_)
      rw [aq, abs_mul, abs_two]
      exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left x1 zero_le_two) hQ0).trans_eq (by ring)
    refine ⟨?_, slo.trans (by linarith)⟩
    have e : a + w * b + (u - (2 * k + 1) * w) * (b - -(2 * q) * (a + w * b)) - c
        = (a + w * b - c) + (u - (2 * k + 1) * w) * (b - -(2 * q) * (a + w * b) - (-(q * s) - -1 * (q * c))) + (u - (2 * k + 1) * w) * (-(q * s) - -1 * (q * c)) := by ring
    rw [e]
    have hs1 : |s| ≤ 1 := hs ▸ Real.abs_sin_le_one _
    have l1 : |-(q * s) - -1 * (q * c)| ≤ 2 * Q := by
      rw [show -(q * s) - -1 * (q * c) = q * (c - s) by ring, aq]
      have : |c - s| ≤ 2 := (abs_sub _ _).trans (by linarith)
      exact (mul_le_mul_of_nonneg_left this hQ0).trans_eq (by ring)
    have l2 : |(u - (2 * k + 1) * w) * (b - -(2 * q) * (a + w * b) - (-(q * s) - -1 * (q * c)))| ≤ w * ((4 * Q ^ 2 + 2 * Q * D) * w + 2 * Q * ((D + 4 * Q) * w)) := by
      rw [abs_mul]; exact mul_le_mul t0 slo (abs_nonneg _) hw.le
    have l3 : |(u - (2 * k + 1) * w) * (-(q * s) - -1 * (q * c))| ≤ w * (2 * Q) := by
      rw [abs_mul]; exact mul_le_mul t0 l1 (abs_nonneg _) hw.le
    refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add x1 l2)) l3).trans ?_)
    have m1 : w * ((4 * Q ^ 2 + 2 * Q * D) * w + 2 * Q * ((D + 4 * Q) * w)) = (Q * w) * ((12 * Q + 4 * D) * w) := by ring
    have m2 : (Q * w) * ((12 * Q + 4 * D) * w) ≤ 1 / 2 * ((12 * Q + 4 * D) * w) := mul_le_mul_of_nonneg_right hqw (by positivity)
    rw [m1]
    linarith

/-! ## 5. The row becomes light -/

/-- The side of the limit. -/
def light (q u : ℝ) : ℝ := Real.cos (q * u)

theorem light_deriv (q u : ℝ) : HasDerivAt (light q) (-(q * Real.sin (q * u))) u ∧ HasDerivAt (fun u => -(q * Real.sin (q * u))) (-(q ^ 2 * light q u)) u := by
  have hd : HasDerivAt (fun u : ℝ => q * u) q u := ((hasDerivAt_id u).const_mul q).congr_deriv (mul_one q)
  constructor
  · exact ((Real.hasDerivAt_cos (q * u)).comp u hd).congr_deriv (by ring)
  · exact ((((Real.hasDerivAt_sin (q * u)).comp u hd).const_mul q).fun_neg).congr_deriv (by rw [light]; ring)

theorem light_pos {q T u : ℝ} (hq : |q| * T < Real.pi / 2) (hu : u ∈ Icc 0 T) : light q T ≤ light q u ∧ 0 < light q T := by
  have hT := hu.1.trans hu.2
  have e : ∀ v : ℝ, 0 ≤ v → light q v = Real.cos (|q| * v) := fun v hv => by rw [light, ← Real.cos_abs, abs_mul, abs_of_nonneg hv]
  rw [e T hT, e u hu.1]
  have h0 : 0 ≤ |q| * T := by positivity
  exact ⟨Real.cos_le_cos_of_nonneg_of_le_pi (mul_nonneg (abs_nonneg _) hu.1) (by linarith [Real.pi_pos]) (mul_le_mul_of_nonneg_left hu.2 (abs_nonneg _)),
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hq⟩⟩

theorem small (K : ℝ) {e : ℝ} (he : 0 < e) : ∀ᶠ w in 𝓝[>] (0 : ℝ), K * w < e := by
  have h : Tendsto (fun w : ℝ => K * w) (𝓝[>] 0) (𝓝 0) := ((continuous_const.mul continuous_id).tendsto' 0 0 (by simp)).mono_left nhdsWithin_le_nhds
  exact h.eventually (gt_mem_nhds he)

/-- Both sides of the row together: for small spacings they are positive and near the limit, and the shear is near `∓q`. -/
theorem both_near (q : ℝ) {T : ℝ} (hT : 0 < T) (hq : |q| * T < Real.pi / 2) : ∃ C : ℝ, 0 < C ∧ ∀ᶠ w in 𝓝[>] (0 : ℝ), ∀ u ∈ Icc 0 T,
    0 < height q w u ∧ 0 < height (-q) w u ∧ |height q w u ^ 2 - light q u ^ 2| ≤ C * w ∧ |height (-q) w u ^ 2 - light q u ^ 2| ≤ C * w ∧
    |shear q w u - -((-1) ^ gap w u * q)| ≤ C * w := by
  obtain ⟨C₁, h1, H1⟩ := row_near q hT
  obtain ⟨C₂, h2, H2⟩ := row_near (-q) hT
  obtain ⟨C, hC⟩ : ∃ C, C = C₁ + C₂ := ⟨_, rfl⟩
  have hC0 : 0 < C := by rw [hC]; positivity
  have hm := (light_pos hq (right_mem_Icc.2 hT.le)).2
  obtain ⟨m, hm'⟩ : ∃ m, m = light q T := ⟨_, rfl⟩
  rw [← hm'] at hm
  refine ⟨3 * C + 2 * (C * (1 + 2 * |q|)) / m ^ 2, by positivity, ?_⟩
  filter_upwards [self_mem_nhdsWithin, small |q| (show (0 : ℝ) < 1 / 2 by norm_num), small C one_pos, small C (half_pos hm)] with w hw0 w1 w2 w3 u hu
  have hw : 0 < w := hw0
  obtain ⟨a1, a2⟩ := H1 w hw w1.le u hu
  obtain ⟨b1, b2⟩ := H2 w hw (by rw [abs_neg]; exact w1.le) u hu
  have l1 := (light_pos hq hu).1
  rw [← hm'] at l1
  have sgn : |((-1 : ℝ)) ^ gap w u| = 1 := by rw [abs_pow, abs_neg, abs_one, one_pow]
  rw [shear]
  rw [neg_mul, Real.cos_neg] at b1
  rw [neg_mul q u, Real.cos_neg, Real.sin_neg] at b2
  have hs1 := Real.abs_sin_le_one (q * u)
  have hc1 := Real.abs_cos_le_one (q * u)
  rw [light] at l1 ⊢
  generalize ((-1 : ℝ)) ^ gap w u = ε at *
  generalize Real.sin (q * u) = s at *
  generalize Real.cos (q * u) = c at *
  generalize height q w u = x at *
  generalize height (-q) w u = x' at *
  generalize slope q w u = z at *
  generalize slope (-q) w u = z' at *
  have cw1 : C₁ * w ≤ C * w := mul_le_mul_of_nonneg_right (by linarith) hw.le
  have cw2 : C₂ * w ≤ C * w := mul_le_mul_of_nonneg_right (by linarith) hw.le
  have a1 := a1.trans cw1
  have a2 := a2.trans cw1
  have b1 := b1.trans cw2
  have b2 := b2.trans cw2
  have hCw : 0 ≤ C * w := by positivity
  have xp : ∀ {x : ℝ}, |x - c| ≤ C * w → m / 2 ≤ x := fun h => by linarith [(abs_le.1 h).1]
  have sq : ∀ {x : ℝ}, |x - c| ≤ C * w → |x ^ 2 - c ^ 2| ≤ (3 * C + 2 * (C * (1 + 2 * |q|)) / m ^ 2) * w := fun {x} h => by
    have e : x ^ 2 - c ^ 2 = (x - c) * ((x - c) + 2 * c) := by ring
    have h3 : |(x - c) + 2 * c| ≤ 3 := (abs_add_le _ _).trans (by rw [abs_mul, abs_two]; linarith)
    have h4 : 0 ≤ 2 * (C * (1 + 2 * |q|)) / m ^ 2 * w := by positivity
    rw [e, abs_mul]
    calc |x - c| * |(x - c) + 2 * c| ≤ C * w * 3 := mul_le_mul h h3 (abs_nonneg _) hCw
      _ ≤ _ := by linarith
  -- the rate of opening of one side
  have rate : ∀ {x z σ : ℝ}, |x - c| ≤ C * w → |z - σ| ≤ C * w → |σ| ≤ 2 * |q| → |z / x - σ / c| ≤ 2 * (C * (1 + 2 * |q|)) / m ^ 2 * w := fun {x z σ} hx hz hσ => by
    have x0 := xp hx
    have c0 : 0 < c := hm.trans_le l1
    have x1 : 0 < x := (half_pos hm).trans_le x0
    have e : z / x - σ / c = ((z - σ) * c - σ * (x - c)) / (x * c) := by field_simp; ring
    have n : |(z - σ) * c - σ * (x - c)| ≤ C * (1 + 2 * |q|) * w := by
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_mul]
      have k1 : |z - σ| * |c| ≤ C * w * 1 := mul_le_mul hz hc1 (abs_nonneg _) hCw
      have k2 : |σ| * |x - c| ≤ 2 * |q| * (C * w) := mul_le_mul hσ hx (abs_nonneg _) (by positivity)
      linarith
    have d : m ^ 2 / 2 ≤ x * c := by
      have := mul_le_mul x0 l1 hm.le x1.le
      linarith [this, show m / 2 * m = m ^ 2 / 2 by ring]
    rw [e, abs_div, abs_of_pos (mul_pos x1 c0)]
    refine (div_le_div₀ (by positivity) n (by positivity) d).trans_eq ?_
    field_simp
  have bd : ∀ {t : ℝ}, |t| ≤ 1 → |q * t| ≤ |q| := fun h => by rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) h
  have bε : |ε * (q * c)| ≤ |q| := by rw [abs_mul, sgn, one_mul]; exact bd hc1
  have r1 := rate a1 a2 ((abs_sub _ _).trans (by rw [abs_neg]; linarith [bd hs1]))
  have r2 := rate b1 b2 ((abs_sub _ _).trans (by
    rw [abs_neg, show -q * -s = q * s by ring, show ε * (-q * c) = -(ε * (q * c)) by ring, abs_neg]; linarith [bd hs1]))
  have c0 : c ≠ 0 := (hm.trans_le l1).ne'
  refine ⟨(half_pos hm).trans_le (xp a1), (half_pos hm).trans_le (xp b1), sq a1, sq b1, ?_⟩
  have e : (z / x - z' / x') / 2 - -(ε * q) = ((z / x - (-(q * s) - ε * (q * c)) / c) - (z' / x' - (-(-q * -s) - ε * (-q * c)) / c)) / 2 := by
    field_simp; ring
  rw [e, abs_div, abs_two]
  have h3 := (abs_sub _ _).trans (add_le_add r1 r2)
  have h4 : 0 ≤ 3 * C * w := by positivity
  rw [div_le_iff₀ two_pos]
  linarith

/-- **A row of crossed pulses becomes light.** Let `|q| T < π/2`. For every small enough spacing `w` the wave `pulseWave q w` is a vacuum metric on `0 < u < T` between its pulses. As `w → 0` every entry of it converges, uniformly on `0 ≤ u ≤ T`, to the metric with both sides `cos(q u)`.
The limit solves Einstein's equations with the stream of light `2q² du ⊗ du`; and twice the square of the shear of the row tends to `2q²`, uniformly in the place. No hypothesis. -/
theorem pulses_become_light {q T : ℝ} (hT : 0 < T) (hq : |q| * T < Real.pi / 2) :
    (∀ᶠ w in 𝓝[>] (0 : ℝ), IsVacuum (pulseWave q w) {p | p 0 ∈ Ioo 0 T ∧ ∀ n : ℕ, p 0 ≠ n * w}) ∧
    (∀ i j, TendstoUniformlyOn (fun (w : ℝ) (p : Coord 4) => pulseWave q w p i j) (fun p => rosen (light q) (light q) p i j) (𝓝[>] 0) {p | p 0 ∈ Icc 0 T}) ∧
    EinsteinEquation (rosen (light q) (light q)) 0 1 (stream (2 * q ^ 2)) {p | p 0 ∈ Ioo 0 T} ∧
    TendstoUniformlyOn (fun (w u : ℝ) => 2 * shear q w u ^ 2) (fun _ => 2 * q ^ 2) (𝓝[>] 0) (Icc 0 T) := by
  obtain ⟨C, hC, H⟩ := both_near q hT hq
  refine ⟨?_, fun i j => ?_, ?_, ?_⟩
  · filter_upwards [H, self_mem_nhdsWithin] with w h hw p hp k j
    obtain ⟨a, b, -⟩ := h (p 0) (Ioo_subset_Icc_self hp.1)
    have h1 := height_deriv q hw hp.1.1 hp.2
    have h2 := height_deriv (-q) hw hp.1.1 hp.2
    rw [pulseWave, ricci_rosen h1.1 h2.1 h1.2 h2.2 a.ne' b.ne']
    simp
  · refine Metric.tendstoUniformlyOn_iff.2 fun e he => ?_
    filter_upwards [H, small C he] with w h h1 p hp
    obtain ⟨-, -, k1, k2, -⟩ := h (p 0) hp
    rw [dist_comm, Real.dist_eq]
    by_cases c2 : i = 2 ∧ j = 2
    · obtain ⟨rfl, rfl⟩ := c2
      exact k1.trans_lt h1
    by_cases c3 : i = 3 ∧ j = 3
    · obtain ⟨rfl, rfl⟩ := c3
      exact k2.trans_lt h1
    rw [pulseWave, rosen_off (A' := light q) (B' := light q) p c2 c3, sub_self, abs_zero]; exact he
  · intro p hp k j
    have hl := light_pos hq (Ioo_subset_Icc_self hp)
    have hne : light q (p 0) ≠ 0 := (hl.2.trans_le hl.1).ne'
    refine einstein_stream hne hne (fun k j => ?_) k j
    rw [ricci_rosen (.of_forall fun s => (light_deriv q s).1) (.of_forall fun s => (light_deriv q s).1) (light_deriv q _).2 (light_deriv q _).2 hne hne]
    congr 1
    field_simp; ring
  · refine Metric.tendstoUniformlyOn_iff.2 fun e he => ?_
    filter_upwards [H, self_mem_nhdsWithin, small C one_pos, small ((4 * |q| + 2) * C) he] with w h hw0 h1 h2 u hu
    obtain ⟨-, -, -, -, k⟩ := h u hu
    have hw : 0 < w := hw0
    have sgn : (((-1 : ℝ)) ^ gap w u) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    have sgn' : |((-1 : ℝ)) ^ gap w u| = 1 := by rw [abs_pow, abs_neg, abs_one, one_pow]
    rw [dist_comm, Real.dist_eq]
    generalize shear q w u = σ at *
    generalize ((-1 : ℝ)) ^ gap w u = ε at *
    obtain ⟨η, hη⟩ : ∃ η, η = σ - -(ε * q) := ⟨_, rfl⟩
    rw [← hη] at k
    have e1 : 2 * σ ^ 2 - 2 * q ^ 2 = η * (2 * η - 4 * (ε * q)) := by
      rw [show σ = η - ε * q by rw [hη]; ring]; linear_combination 2 * q ^ 2 * sgn
    have b : |2 * η - 4 * (ε * q)| ≤ 4 * |q| + 2 := by
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_mul, abs_mul, sgn', abs_two, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      linarith
    rw [e1, abs_mul]
    have hCw : 0 ≤ C * w := by positivity
    calc |η| * |2 * η - 4 * (ε * q)| ≤ C * w * (4 * |q| + 2) := mul_le_mul k b (abs_nonneg _) hCw
      _ = (4 * |q| + 2) * C * w := by ring
      _ < e := h2

/-! ## 6. The same light as the smooth ripple -/

theorem light_eq_lim : light (1 / √2) = RH.ExactRipple.lim := by
  funext u; rw [light, RH.ExactRipple.lim]; congr 1; ring

/-- **The row of pulses and the smooth ripple become the same light.** On every stretch `0 ≤ u ≤ T`, `T < π/√2`, the vacuum ripples of `ripples_become_light` and the row with half pulses `1/√2` converge uniformly to one metric, which has in it the stream of light of energy `1`. -/
theorem same_light {T : ℝ} (hT : 0 < T) (hT' : T < Real.pi / √2) : ∃ a : ℕ → ℝ → ℝ,
    (∀ᶠ N : ℕ in atTop, IsVacuum (ripple N (a N)) {p | p 0 ∈ Ioo 0 T}) ∧
    (∀ᶠ w in 𝓝[>] (0 : ℝ), IsVacuum (pulseWave (1 / √2) w) {p | p 0 ∈ Ioo 0 T ∧ ∀ n : ℕ, p 0 ≠ n * w}) ∧
    ∃ g : MetricField 4, EinsteinEquation g 0 1 (stream 1) {p | p 0 ∈ Ioo 0 T} ∧
      (∀ i j, TendstoUniformlyOn (fun (N : ℕ) (p : Coord 4) => ripple N (a N) p i j) (fun p => g p i j) atTop {p | p 0 ∈ Icc 0 T}) ∧
      ∀ i j, TendstoUniformlyOn (fun (w : ℝ) (p : Coord 4) => pulseWave (1 / √2) w p i j) (fun p => g p i j) (𝓝[>] 0) {p | p 0 ∈ Icc 0 T} := by
  obtain ⟨a, h1, h2, h3, -⟩ := ripples_become_light hT hT'
  have h0 : 0 < √2 := by positivity
  have hq : |1 / √2| * T < Real.pi / 2 := by
    rw [abs_of_pos (by positivity)]
    have hs : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
    calc 1 / √2 * T < 1 / √2 * (Real.pi / √2) := mul_lt_mul_of_pos_left hT' (by positivity)
      _ = Real.pi / (√2 * √2) := by field_simp
      _ = _ := by rw [hs]
  obtain ⟨k1, k2, -, -⟩ := pulses_become_light hT hq
  rw [light_eq_lim] at k2
  exact ⟨a, h1, k1, _, h3, h2, k2⟩

end RH.PulseRow

#print axioms RH.PulseRow.pair_rate
#print axioms RH.PulseRow.cell_eq_pairs
#print axioms RH.PulseRow.row_is_cells
#print axioms RH.PulseRow.row_even
#print axioms RH.PulseRow.jumps_cancel
#print axioms RH.PulseRow.pulses_become_light
#print axioms RH.PulseRow.same_light
