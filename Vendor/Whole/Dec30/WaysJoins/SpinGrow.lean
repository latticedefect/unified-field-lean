import Vendor.Whole.Dec30.WaysJoins.WaveCosines
import Vendor.Whole.Dec30.OneRule.Rule

/-!
# A wave of the lattice spins in space, and grows or decays in time

Tom, 2026-12-30: "the wave is the medium and the medium is the wave", "it spints but either grows or decays".

The wave here is a change of the lengths of the lattice itself, to first order round the flat lattice, with no other field. `real_wave` has its shape for a real frequency. Here the wave numbers in space are any real numbers, not only small ones, and the frequency is any complex number.

* **`spins_and_grows`**: let a wave of empty space strain a cell. Then at every site it is `e^{−a t}` times a turn `e^{i q·x}`, with `a` real and **not 0**: it decays or it grows.
* **`grows_and_decays`**: for every such wave with the frequency `ω` there is one with `−ω`, the same turn in space and the inverse step in time: the field with time turned over (`partner`, `curv_back`, `strain_back`).
* **`boost_and_turn`**: by the one rule `x² = P x − Q` of `RH.OneRule`, with `Q = 1`: the step in time is on the side `P² > 4Q` (`RH.OneRule.boost`, one root grows as the other shrinks), the steps in space on the side `P² ≤ 4Q`.
* `cosh_real`: at real wave numbers the condition for a wave has no solution with `cosh ω` not real. `cosh_large`: `|cosh ω| ≤ 1` only for a field that is the same at every site. **`constant_free`**: and such a field strains nothing, since its strain `E` obeys `12 E = 0` (`strain_law`).
* `wave_factor`: the factor for each unit of time. One unit of time alone is not a move of the lattice of sites; two are.

**Why.** The condition is `Q(u − cosh ω · c) = 0` for the form `Q = σ₀σ₁ + σ₁σ₂ + σ₂σ₀`, with `u`, `c` real. `Q` has one positive direction and two negative, `Q(u) > 0`, and for such a `u` the inequality of Cauchy and Schwarz is turned over (`one_time`), so the discriminant is not negative.

**What it teaches.** The four directions of the lattice are alike. Time is the one whose wave number is solved for when the other three are real, and it comes out imaginary: so what turns in the three grows or decays in the fourth. Put `i t` for `t` and `e^{−a t}` becomes a turn with the real frequency `a`; in that reading none of these waves runs away. That is a reading: `t` is a whole number here, and no theorem has a real time in it.

**Triviality check.** That the wave turns in space is the hypothesis that `k` is real. What is proved is the time. That `|cosh ω| ≤ 1` leaves only a constant field is positivity; that `cosh ω` is real is the step with work in it.
**Beside it in the tree.** `RH.OneRule.turn`, `boost`; `one_time` is the inequality of `Vendor/Nov01/Hodge.lean` for one positive direction, on three numbers; `RH.HoleComplexTime.ray` (light leaves a spinning hole on `e^{(κ + iΩ)s}`).
**Not covered.** Whether there is a wave: at `k = (π/2, π/2, π/2)` there is none at any frequency (`wave_iff`; there the condition reads `12 = 0`). Sums of waves and general solutions. Waves that strain no cell: the moves of the sites are free at every frequency, and are only coordinates. Strong fields.
-/

set_option autoImplicit false

noncomputable section

namespace RH.WaysJoins

open RH.ThesisDirac RH.ThesisCh8

attribute [-instance] Classical.decEq Classical.propDecidable

/-! ## 1. Three real numbers -/

/-- The second symmetric function of three numbers has one positive direction: for a vector `u` on which it is positive the inequality of Cauchy and Schwarz is turned over. -/
theorem one_time {u0 u1 u2 : ℝ} (c0 c1 c2 : ℝ) (hu : 0 < u0 * u1 + u1 * u2 + u2 * u0) :
    4 * ((u0 * u1 + u1 * u2 + u2 * u0) * (c0 * c1 + c1 * c2 + c2 * c0)) ≤ (u0 * (c1 + c2) + u1 * (c0 + c2) + u2 * (c0 + c1)) ^ 2 := by
  have p : 0 < (u0 + u1 + u2) ^ 2 := by nlinarith [sq_nonneg u0, sq_nonneg u1, sq_nonneg u2]
  let S := u0 + u1 + u2; let T := c0 + c1 + c2
  have e : (u0 + u1 + u2) ^ 2 * ((u0 * (c1 + c2) + u1 * (c0 + c2) + u2 * (c0 + c1)) ^ 2 - 4 * ((u0 * u1 + u1 * u2 + u2 * u0) * (c0 * c1 + c1 * c2 + c2 * c0))) =
      2 * (u0 * u1 + u1 * u2 + u2 * u0) * ((S * c0 - T * u0) ^ 2 + (S * c1 - T * u1) ^ 2 + (S * c2 - T * u2) ^ 2) + (u0 * (S * c0 - T * u0) + u1 * (S * c1 - T * u1) + u2 * (S * c2 - T * u2)) ^ 2 := by
    simp only [S, T]; ring
  have q : 0 ≤ (u0 + u1 + u2) ^ 2 * ((u0 * (c1 + c2) + u1 * (c0 + c2) + u2 * (c0 + c1)) ^ 2 - 4 * ((u0 * u1 + u1 * u2 + u2 * u0) * (c0 * c1 + c1 * c2 + c2 * c0))) := by
    rw [e]; positivity
  exact sub_nonneg.1 (nonneg_of_mul_nonneg_right q p)

theorem prod_le {a b : ℝ} (ha : a ^ 2 ≤ 1) (hb : b ^ 2 ≤ 1) : a * b ≤ 1 ∧ -1 ≤ a * b := by constructor <;> nlinarith [sq_nonneg (a - b), sq_nonneg (a + b)]

/-- **No complex frequency.** At real wave numbers the condition for a wave has only real solutions `cosh ω`. -/
theorem cosh_real {X Y c0 c1 c2 : ℝ} (h0 : c0 ^ 2 ≤ 1) (h1 : c1 ^ 2 ≤ 1) (h2 : c2 ^ 2 ≤ 1)
    (h : ((2 : ℂ) - (X + Y * Complex.I) * c0 - c1 * c2) * (2 - (X + Y * Complex.I) * c1 - c0 * c2) + (2 - (X + Y * Complex.I) * c1 - c0 * c2) * (2 - (X + Y * Complex.I) * c2 - c0 * c1) + (2 - (X + Y * Complex.I) * c2 - c0 * c1) * (2 - (X + Y * Complex.I) * c0 - c1 * c2) = 0) : Y = 0 := by
  by_contra ne
  set u0 := 2 - c1 * c2 with hu0; set u1 := 2 - c0 * c2 with hu1; set u2 := 2 - c0 * c1 with hu2
  have p0 : 1 ≤ u0 := by have := (prod_le h1 h2).1; linarith
  have p1 : 1 ≤ u1 := by have := (prod_le h0 h2).1; linarith
  have p2 : 1 ≤ u2 := by have := (prod_le h0 h1).1; linarith
  have qu : 0 < u0 * u1 + u1 * u2 + u2 * u0 := by positivity
  have I2 : Complex.I ^ 2 = -1 := Complex.I_sq
  -- the real and the imaginary part
  have s : (((u0 - X * c0) * (u1 - X * c1) + (u1 - X * c1) * (u2 - X * c2) + (u2 - X * c2) * (u0 - X * c0) - Y ^ 2 * (c0 * c1 + c1 * c2 + c2 * c0) : ℝ) : ℂ) +
      ((-Y * ((u0 - X * c0) * (c1 + c2) + (u1 - X * c1) * (c0 + c2) + (u2 - X * c2) * (c0 + c1)) : ℝ) : ℂ) * Complex.I = 0 := by
    rw [← h, hu0, hu1, hu2]; push_cast
    linear_combination -(Y : ℂ) ^ 2 * (c0 * c1 + c1 * c2 + c2 * c0) * I2
  have re := congrArg Complex.re s; have im := congrArg Complex.im s
  simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.zero_re, Complex.zero_im, mul_zero, mul_one, zero_mul, sub_zero, zero_add, add_zero] at re im
  have b : (u0 - X * c0) * (c1 + c2) + (u1 - X * c1) * (c0 + c2) + (u2 - X * c2) * (c0 + c1) = 0 := by
    rcases mul_eq_zero.1 im with z | z
    · exact absurd (neg_eq_zero.1 z) ne
    · exact z
  have B : u0 * (c1 + c2) + u1 * (c0 + c2) + u2 * (c0 + c1) = 2 * X * (c0 * c1 + c1 * c2 + c2 * c0) := by linear_combination b
  have Q : u0 * u1 + u1 * u2 + u2 * u0 = (X ^ 2 + Y ^ 2) * (c0 * c1 + c1 * c2 + c2 * c0) := by linear_combination re + X * B
  have t := one_time c0 c1 c2 qu
  rw [B, Q] at t
  have z : Y ^ 2 * (c0 * c1 + c1 * c2 + c2 * c0) ^ 2 ≤ 0 := by nlinarith
  have y : 0 < Y ^ 2 := by positivity
  have c : c0 * c1 + c1 * c2 + c2 * c0 = 0 := by
    have : (c0 * c1 + c1 * c2 + c2 * c0) ^ 2 ≤ 0 := by
      by_contra g; push Not at g; nlinarith [mul_pos y g]
    exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm this (sq_nonneg _))
  rw [Q, c, mul_zero] at qu; exact lt_irrefl 0 qu

/-- Two numbers of size at most 1 with `X a = 1`. -/
theorem unit_of_mul {X a : ℝ} (hX : X ^ 2 ≤ 1) (ha : a ^ 2 ≤ 1) (h : 1 ≤ X * a) : X ^ 2 = 1 ∧ a = X := by
  have d : (X - a) ^ 2 ≤ 0 := by nlinarith
  have e : X - a = 0 := pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm d (sq_nonneg _))
  have e : a = X := by linarith
  subst e; exact ⟨by nlinarith, rfl⟩

/-- **No standing still.** If `|cosh ω| ≤ 1`, so that nothing grows or decays, the four cosines are all 1 or all −1. -/
theorem cosh_large {X c0 c1 c2 : ℝ} (h0 : c0 ^ 2 ≤ 1) (h1 : c1 ^ 2 ≤ 1) (h2 : c2 ^ 2 ≤ 1) (hX : X ^ 2 ≤ 1)
    (h : (2 - X * c0 - c1 * c2) * (2 - X * c1 - c0 * c2) + (2 - X * c1 - c0 * c2) * (2 - X * c2 - c0 * c1) + (2 - X * c2 - c0 * c1) * (2 - X * c0 - c1 * c2) = 0) :
    X ^ 2 = 1 ∧ c0 = X ∧ c1 = X ∧ c2 = X := by
  have a0 := (prod_le hX h0).1; have a1 := (prod_le hX h1).1; have a2 := (prod_le hX h2).1
  have b0 := (prod_le h1 h2).1; have b1 := (prod_le h0 h2).1; have b2 := (prod_le h0 h1).1
  have s0 : 0 ≤ 2 - X * c0 - c1 * c2 := by linarith
  have s1 : 0 ≤ 2 - X * c1 - c0 * c2 := by linarith
  have s2 : 0 ≤ 2 - X * c2 - c0 * c1 := by linarith
  have z01 := mul_nonneg s0 s1; have z12 := mul_nonneg s1 s2; have z20 := mul_nonneg s2 s0
  have e01 : (2 - X * c0 - c1 * c2) * (2 - X * c1 - c0 * c2) = 0 := by linarith
  have e12 : (2 - X * c1 - c0 * c2) * (2 - X * c2 - c0 * c1) = 0 := by linarith
  have e20 : (2 - X * c2 - c0 * c1) * (2 - X * c0 - c1 * c2) = 0 := by linarith
  -- one that vanishes gives one cosine and the product of the other two
  have one : ∀ {a b c : ℝ}, a ^ 2 ≤ 1 → b ^ 2 ≤ 1 → c ^ 2 ≤ 1 → X * a ≤ 1 → b * c ≤ 1 → 2 - X * a - b * c = 0 → X ^ 2 = 1 ∧ a = X ∧ c = b := fun ha hb hc x y z =>
    ⟨(unit_of_mul hX ha (by linarith)).1, (unit_of_mul hX ha (by linarith)).2, (unit_of_mul hb hc (by linarith)).2⟩
  rcases mul_eq_zero.1 e01 with z | z
  · obtain ⟨x, a, b⟩ := one h0 h1 h2 a0 b0 z
    rcases mul_eq_zero.1 e12 with y | y
    · obtain ⟨-, c, -⟩ := one h1 h0 h2 a1 b1 y; exact ⟨x, a, c, b.trans c⟩
    · obtain ⟨-, c, -⟩ := one h2 h0 h1 a2 b2 y; exact ⟨x, a, b.symm.trans c, c⟩
  · obtain ⟨x, a, b⟩ := one h1 h0 h2 a1 b1 z
    rcases mul_eq_zero.1 e20 with y | y
    · obtain ⟨-, c, -⟩ := one h2 h0 h1 a2 b2 y; exact ⟨x, b.symm.trans c, a, c⟩
    · obtain ⟨-, c, -⟩ := one h0 h1 h2 a0 b0 y; exact ⟨x, c, a, b.trans c⟩

/-! ## 2. The wave -/

/-- The four numbers of a wave with real wave numbers `k` in space and any complex frequency `ω`: one step of the lattice in time multiplies it by `e^{−ω}`. -/
def inStep (ω : ℂ) (k : Fin 3 → ℝ) : Fin 4 → ℂ := ![ω * Complex.I, k 0, k 1, k 2]

theorem along_inStep (ω : ℂ) (k : Fin 3 → ℝ) : along (inStep ω k) 0 = 2 - Complex.cosh ω * (Real.cos (k 0) : ℝ) - (Real.cos (k 1) : ℝ) * (Real.cos (k 2) : ℝ) ∧
    along (inStep ω k) 1 = 2 - Complex.cosh ω * (Real.cos (k 1) : ℝ) - (Real.cos (k 0) : ℝ) * (Real.cos (k 2) : ℝ) ∧ along (inStep ω k) 2 = 2 - Complex.cosh ω * (Real.cos (k 2) : ℝ) - (Real.cos (k 0) : ℝ) * (Real.cos (k 1) : ℝ) := by
  obtain ⟨a0, a1, a2⟩ := along_cos (inStep ω k)
  have h : Complex.cos (ω * Complex.I) = Complex.cosh ω := Complex.cos_mul_I _
  refine ⟨?_, ?_, ?_⟩
  · rw [a0]; simp [inStep, h]
  · rw [a1]; simp [inStep, h]
  · rw [a2]; simp [inStep, h]

theorem phase_inStep (ω : ℂ) (k : Fin 3 → ℝ) (x : V4) : phase (inStep ω k) (x + x) = Complex.exp (-ω) ^ (x 0) * Complex.exp (Complex.I * (k 0 * x 1 + k 1 * x 2 + k 2 * x 3)) := by
  rw [phase, ← Complex.exp_int_mul, ← Complex.exp_add]; congr 1
  rw [Fin.sum_univ_four]; simp only [inStep, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; push_cast
  linear_combination ω * x 0 * Complex.I_sq

theorem cos_sq_le (x : ℝ) : Real.cos x ^ 2 ≤ 1 := Real.cos_sq_le_one x

variable {ω : ℂ} {k : Fin 3 → ℝ} {ψ : V4 → V4 → ℂ}

/-- What the condition says of `cosh ω`: it is real, and at least 1 in size but for a wave that is the same at every site. -/
theorem wave_cosh (w : IsWave (inStep ω k) ψ) (v : Vacuum ψ) (s : Strained ψ) : ∃ X : ℝ, Complex.cosh ω = X ∧ (X ^ 2 ≤ 1 → X ^ 2 = 1 ∧ ∀ i, Real.cos (k i) = X) := by
  have c := cubic_is_crosses (inStep ω k)
  rw [cubic_of_wave w v s, mul_zero] at c
  obtain ⟨a0, a1, a2⟩ := along_inStep ω k
  rw [a0, a1, a2] at c
  have y : (Complex.cosh ω).im = 0 := by
    refine cosh_real (X := (Complex.cosh ω).re) (cos_sq_le (k 0)) (cos_sq_le (k 1)) (cos_sq_le (k 2)) ?_
    rw [Complex.re_add_im]; exact c.symm
  have r : Complex.cosh ω = ((Complex.cosh ω).re : ℝ) := by
    conv_lhs => rw [← Complex.re_add_im (Complex.cosh ω), y]
    simp
  refine ⟨_, r, fun h => ?_⟩
  rw [r] at c
  obtain ⟨x, b0, b1, b2⟩ := cosh_large (cos_sq_le (k 0)) (cos_sq_le (k 1)) (cos_sq_le (k 2)) h (by exact_mod_cast c.symm)
  exact ⟨x, fun i => by fin_cases i <;> assumption⟩

/-- `e^{−ω}` is a root of `x² − 2 cosh ω x + 1`. -/
theorem time_rule (ω : ℂ) : Complex.exp (-ω) ^ 2 - 2 * Complex.cosh ω * Complex.exp (-ω) + 1 = 0 := by
  have e : Complex.exp ω * Complex.exp (-ω) = 1 := by rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  rw [Complex.cosh]; linear_combination -e

/-- `e^{ik}` is a root of `x² − 2 cos k x + 1`. -/
theorem space_rule (x : ℝ) : Complex.exp (x * Complex.I) ^ 2 - 2 * (Real.cos x : ℝ) * Complex.exp (x * Complex.I) + 1 = 0 := by
  have e : Complex.exp (x * Complex.I) * Complex.exp (-x * Complex.I) = 1 := by rw [← Complex.exp_add, ← add_mul, add_neg_cancel, zero_mul, Complex.exp_zero]
  rw [Complex.ofReal_cos, Complex.cos]; linear_combination -e

/-- **What stands still is the same everywhere.** If `|cosh ω| ≤ 1`, the field is the same at every site. -/
theorem same_everywhere (w : IsWave (inStep ω k) ψ) {X : ℝ} (hX : Complex.cosh ω = X) (X2 : X ^ 2 = 1) (cs : ∀ i, Real.cos (k i) = X) {x : V4} (hx : even4 x) (y : V4) : ψ x y = ψ 0 y := by
  have X2c : (X : ℂ) ^ 2 = 1 := by exact_mod_cast X2
  have z : Complex.exp (-ω) = X := by
    have t := time_rule ω; rw [hX] at t
    have : (Complex.exp (-ω) - X) ^ 2 = 0 := by linear_combination t + X2c
    exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 this)
  have turn : ∀ i, Complex.exp (Complex.I * k i) = X := fun i => by
    have sn : Real.sin (k i) = 0 := by
      have := Real.sin_sq_add_cos_sq (k i); rw [cs i, X2] at this; exact pow_eq_zero_iff two_ne_zero |>.1 (by linarith)
    rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, cs i, sn]; simp
  have X0 : (X : ℂ) ≠ 0 := by rw [← z]; exact Complex.exp_ne_zero _
  have p : phase (inStep ω k) (x + x) = (X : ℂ) ^ (x 0 + x 1 + x 2 + x 3) := by
    rw [phase_inStep, z, show Complex.I * ((k 0 : ℂ) * x 1 + k 1 * x 2 + k 2 * x 3) = x 1 * (Complex.I * k 0) + x 2 * (Complex.I * k 1) + x 3 * (Complex.I * k 2) by ring, Complex.exp_add, Complex.exp_add,
      Complex.exp_int_mul, Complex.exp_int_mul, Complex.exp_int_mul, turn, turn, turn, zpow_add₀ X0, zpow_add₀ X0, zpow_add₀ X0]; ring
  obtain ⟨m, hm⟩ : ∃ m, x 0 + x 1 + x 2 + x 3 = 2 * m := ⟨(x 0 + x 1 + x 2 + x 3) / 2, by unfold even4 at hx; omega⟩
  have X2z : (X : ℂ) ^ (2 : ℤ) = 1 := by exact_mod_cast X2c
  rw [w x y, p, hm, zpow_mul, X2z, one_zpow, one_mul]

/-! ## 3. A field that is the same at every site strains nothing -/

theorem beside_two : ∀ c : Fin 3, ∀ w ∈ ways, (hurw.filter fun z => beside w z ∧ onSite (spine c - z)).card = 2 := by decide +kernel

theorem holes_sixteen : ∀ c : Fin 3, (hurw.filter fun z => ¬ onSite (spine c + z)).card = 16 := by decide +kernel

/-- The strain of a field that is the same at every site is the same in every cell. -/
theorem strain_constant (h : ∀ x, even4 x → ∀ y, ψ x y = ψ 0 y) {Y : V4} (hY : isHole Y) (l : Fin 3) : strainC ψ Y l = ∑ w ∈ ways, if cross w = l then 2 * ψ 0 w else 0 := by
  obtain ⟨x, hx, c, rfl⟩ := hY
  rw [strainC]; refine Finset.sum_congr rfl fun w hw => ?_
  split_ifs
  · have e : ∀ z ∈ hurw, (if beside w z ∧ onSite (x + x + spine c - z) then ψ (halved (x + x + spine c - z)) w else 0) = if beside w z ∧ onSite (spine c - z) then ψ 0 w else 0 := fun z _ => by
      rw [show x + x + spine c - z = x + x + (spine c - z) by abel]; simp only [onSite_add hx]
      split_ifs with o
      · refine h _ ?_ w
        have := (onSite_add hx (spine c - z)).2 o.2
        unfold onSite at this; simp only [even4, halved]; omega
      · rfl
    rw [Finset.sum_congr rfl e, ← Finset.sum_filter, Finset.sum_const, beside_two c w hw, nsmul_eq_mul]; norm_num
  · rfl

/-- **A field of empty space that is the same at every site strains no cell**: by `strain_law` its strain `E` obeys `12 E = 0`. -/
theorem constant_free (h : ∀ x, even4 x → ∀ y, ψ x y = ψ 0 y) (v : Vacuum ψ) : ¬ Strained ψ := by
  rintro ⟨Y, hY, a, b, ne⟩
  apply ne
  set E := (∑ w ∈ ways, if cross w = a then 2 * ψ 0 w else 0) - ∑ w ∈ ways, if cross w = b then 2 * ψ 0 w else 0 with hE
  have all : ∀ {Y}, isHole Y → strainC ψ Y a - strainC ψ Y b = E := fun hY => by rw [strain_constant h hY, strain_constant h hY]
  have hs : isHole (spine 0) := ⟨0, by simp [even4], 0, by simp⟩
  have law := strain_lawC ψ hs a b
  have cz : ∀ k, strainC (curvC ψ) (spine 0) k = 0 := fun k => by
    rw [strainC]; refine Finset.sum_eq_zero fun w hw => ?_
    split_ifs
    · exact Finset.sum_eq_zero fun z _ => by split_ifs; exacts [v _ w hw, rfl]
    · rfl
  have par := (by decide +kernel : ∀ c, ∀ z ∈ hurw, (spine c + z) 0 % 2 = (spine c + z) 1 % 2 ∧ (spine c + z) 1 % 2 = (spine c + z) 2 % 2 ∧ (spine c + z) 2 % 2 = (spine c + z) 3 % 2) 0
  have e : ∀ z ∈ hurw, strainC ψ (spine 0 + z) a - strainC ψ (spine 0 + z) b = if ¬ onSite (spine 0 + z) then E else 0 := fun z hz => by
    by_cases o : onSite (spine 0 + z)
    · rw [if_neg (not_not.2 o), strain_site ψ o, strain_site ψ o, sub_self]
    · rw [if_pos o]; obtain ⟨x, hx, hxY⟩ := hole_of (par z hz) o
      exact all ⟨x, hx, _, hxY⟩
  rw [cz, cz, sub_self, all hs, Finset.sum_congr rfl e, ← Finset.sum_filter, Finset.sum_const, holes_sixteen 0, nsmul_eq_mul] at law
  have E0 : E = 0 := by push_cast at law; linear_combination -law / 12
  exact sub_eq_zero.1 ((all hY).trans E0)

/-! ## 4. The wave spins in space, and grows or decays in time -/

/-- `cosh ω` is real, and more than 1 in size. -/
theorem wave_boost (w : IsWave (inStep ω k) ψ) (v : Vacuum ψ) (s : Strained ψ) : ∃ X : ℝ, Complex.cosh ω = X ∧ 1 < X ^ 2 := by
  obtain ⟨X, hX, small⟩ := wave_cosh w v s
  refine ⟨X, hX, ?_⟩
  by_contra h
  obtain ⟨a, b⟩ := small (not_lt.1 h)
  exact constant_free (fun x hx y => same_everywhere w hX a b hx y) v s

/-- For each unit of time the wave takes on one real factor `r`, not 0 and not of size 1. (One unit of time alone is not a move of the lattice of sites; two are, and so is one with one of space.) -/
theorem wave_factor (w : IsWave (inStep ω k) ψ) (v : Vacuum ψ) (s : Strained ψ) :
    ∃ r : ℝ, r ≠ 0 ∧ |r| ≠ 1 ∧ Complex.exp (-ω) = r ∧ ∀ x y, ψ x y = (r : ℂ) ^ (x 0) * Complex.exp (Complex.I * (k 0 * x 1 + k 1 * x 2 + k 2 * x 3)) * ψ 0 y := by
  obtain ⟨X, hX, large⟩ := wave_boost w v s
  have t := time_rule ω; rw [hX] at t
  set z := Complex.exp (-ω) with hz
  have z0 : z ≠ 0 := Complex.exp_ne_zero _
  have im : z.im = 0 := by
    by_contra ne
    have re := congrArg Complex.re t; have i := congrArg Complex.im t
    simp only [sq, Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im, Complex.zero_re, Complex.zero_im] at re i
    have h : z.im * (z.re - X) = 0 := by linear_combination i / 2
    have h : z.re = X := by have := (mul_eq_zero.1 h).resolve_left ne; linarith
    rw [h] at re
    have : 0 < z.im ^ 2 := by positivity
    nlinarith
  have zr : z = (z.re : ℝ) := by
    conv_lhs => rw [← Complex.re_add_im z, im]
    simp
  refine ⟨z.re, fun h => z0 (by rw [zr, h]; simp), fun one => ?_, zr, fun x y => by rw [w x y, phase_inStep, ← hz, ← zr]⟩
  have r2 : z.re ^ 2 = 1 := by rw [← sq_abs, one]; norm_num
  have tr : z.re ^ 2 - 2 * X * z.re + 1 = 0 := by rw [zr] at t; exact_mod_cast t
  have zX : z.re * X = 1 := by linear_combination (r2 - tr) / 2
  nlinarith [congrArg (· ^ 2) zX]

/-- **A wave of the lattice spins in space, and either grows or decays in time.** Take any wave of empty space that strains a cell, with real wave numbers in space and any complex frequency. Then there is a real number `a`, not 0, and there are real wave numbers `q`, such that at every site the wave is `e^{−a t}` times the turn `e^{i q·x}`: it decays for `a > 0` and grows for `a < 0`. (`q` is `k`, or `k` with `π` added to each, which on the sites is the same as a change of sign at each unit of time.) -/
theorem spins_and_grows (w : IsWave (inStep ω k) ψ) (v : Vacuum ψ) (s : Strained ψ) :
    ∃ (a : ℝ) (q : Fin 3 → ℝ), a ≠ 0 ∧ ∀ x, even4 x → ∀ y, ψ x y = (Real.exp (-a * x 0) : ℝ) * Complex.exp (Complex.I * (q 0 * x 1 + q 1 * x 2 + q 2 * x 3)) * ψ 0 y := by
  obtain ⟨r, r0, r1, -, f⟩ := wave_factor w v s
  have ex : ∀ n : ℤ, Real.exp (-(-Real.log |r|) * n) = |r| ^ n := fun n => by
    rw [neg_neg, ← Real.rpow_def_of_pos (abs_pos.2 r0), Real.rpow_intCast]
  have a0 : -Real.log |r| ≠ 0 := neg_ne_zero.2 (Real.log_ne_zero_of_pos_of_ne_one (abs_pos.2 r0) r1)
  rcases lt_or_gt_of_ne r0 with neg | pos
  · refine ⟨-Real.log |r|, fun i => k i + Real.pi, a0, fun x hx y => ?_⟩
    obtain ⟨m, hm⟩ : ∃ m, x 0 + x 1 + x 2 + x 3 = 2 * m := ⟨(x 0 + x 1 + x 2 + x 3) / 2, by unfold even4 at hx; omega⟩
    have pi : Complex.exp (Complex.I * Real.pi) = -1 := by rw [mul_comm]; exact Complex.exp_pi_mul_I
    have sg : Complex.exp (Complex.I * (((k 0 + Real.pi : ℝ) : ℂ) * x 1 + ((k 1 + Real.pi : ℝ) : ℂ) * x 2 + ((k 2 + Real.pi : ℝ) : ℂ) * x 3)) = (-1) ^ (x 1 + x 2 + x 3) * Complex.exp (Complex.I * (k 0 * x 1 + k 1 * x 2 + k 2 * x 3)) := by
      rw [← pi, ← Complex.exp_int_mul, ← Complex.exp_add]; congr 1; push_cast; ring
    have p : ((-1 : ℂ)) ^ (x 0) = (-1) ^ (x 1 + x 2 + x 3) := by
      rw [show x 0 = 2 * (m - (x 1 + x 2 + x 3)) + (x 1 + x 2 + x 3) by omega, zpow_add₀ (by norm_num), zpow_mul, show ((-1 : ℂ)) ^ (2 : ℤ) = 1 by norm_num, one_zpow, one_mul]
    rw [f x y, ex, sg, ← p, show (r : ℂ) = -1 * ((|r| : ℝ) : ℂ) by rw [abs_of_neg neg]; push_cast; ring, mul_zpow]; push_cast; ring
  · refine ⟨-Real.log |r|, k, a0, fun x _ y => ?_⟩
    rw [f x y, ex, abs_of_pos pos]; push_cast; rfl

/-! ## 5. The partner -/

/-- Time turned over. -/
def back (x : V4) : V4 := ![-x 0, x 1, x 2, x 3]

theorem back_add (x y : V4) : back (x + y) = back x + back y := by funext i; fin_cases i <;> simp [back]; ring
theorem back_neg (x : V4) : back (-x) = -back x := by funext i; fin_cases i <;> simp [back]
theorem back_sub (x y : V4) : back (x - y) = back x - back y := by rw [sub_eq_add_neg, back_add, back_neg, ← sub_eq_add_neg]
theorem back_back (x : V4) : back (back x) = x := by funext i; fin_cases i <;> simp [back]
theorem back_zero : back 0 = 0 := by funext i; fin_cases i <;> simp [back]
theorem back_even {x : V4} : even4 (back x) ↔ even4 x := by simp only [even4, back, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; omega
theorem back_site {Y : V4} : onSite (back Y) ↔ onSite Y := by simp only [onSite, back, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; omega

theorem back_ways : ∀ v ∈ ways, back v ∈ ways ∧ cross (back v) = cross v := by decide +kernel
theorem back_hurw : ∀ z ∈ hurw, back z ∈ hurw := by decide +kernel
theorem back_beside : ∀ w ∈ ways, ∀ z ∈ hurw, beside (back w) (back z) ↔ beside w z := by decide +kernel

/-- The sum over the ways, and over the units, with time turned over. -/
theorem sum_back {S : Finset V4} (h : ∀ v ∈ S, back v ∈ S) (f : V4 → ℂ) : ∑ v ∈ S, f (back v) = ∑ v ∈ S, f v :=
  Finset.sum_nbij' back back h h (fun _ _ => back_back _) (fun _ _ => back_back _) fun _ _ => rfl

theorem back_inj {x y : V4} : back x = back y ↔ x = y := ⟨fun h => by rw [← back_back x, h, back_back], fun h => by rw [h]⟩
theorem back_gram (v w : V4) : gram (back v) (back w) = gram v w := by simp only [gram, Fin.sum_univ_four, back, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring

theorem back_corners : ∀ p ∈ corners, (back p.1, back p.2) ∈ corners := fun p hp => by
  obtain ⟨h, d⟩ := Finset.mem_filter.1 hp
  obtain ⟨h1, h2⟩ := Finset.mem_product.1 h
  exact Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨(back_ways _ h1).1, (back_ways _ h2).1⟩, by show back p.2 - back p.1 ∈ ways; rw [← back_sub]; exact (back_ways _ d).1⟩

/-- The curvature of a field with time turned over. -/
theorem curv_back (ψ : V4 → V4 → ℂ) (x v : V4) : curvC (fun x v => ψ (back x) (back v)) x v = curvC ψ (back x) (back v) := by
  rw [curvC, curvC, ← sum_back (fun v hv => (back_ways v hv).1) fun w => (spoke (back v) w : ℂ) * ψ (back x) w]
  congr 2
  · refine Finset.sum_congr rfl fun w _ => ?_
    simp only [spoke, back_inj, back_gram]
  · refine Finset.sum_nbij' (fun p => (back p.1, back p.2)) (fun p => (back p.1, back p.2)) back_corners back_corners (fun p _ => by simp [back_back]) (fun p _ => by simp [back_back]) fun p _ => ?_
    simp only [rim, back_inj, back_gram, back_add, back_sub]

theorem halved_back {d : V4} (h : onSite d) : halved (back d) = back (halved d) := by
  obtain ⟨h0, h1, h2, h3, -⟩ := h
  funext i; fin_cases i <;> simp [halved, back]; omega

/-- The strain of a field with time turned over. -/
theorem strain_back (ψ : V4 → V4 → ℂ) (Y : V4) (l : Fin 3) : strainC (fun x v => ψ (back x) (back v)) Y l = strainC ψ (back Y) l := by
  rw [strainC, strainC, ← sum_back (fun v hv => (back_ways v hv).1) fun w => if cross w = l then ∑ z ∈ hurw, if beside w z ∧ onSite (back Y - z) then ψ (halved (back Y - z)) w else 0 else 0]
  refine Finset.sum_congr rfl fun w hw => ?_
  rw [(back_ways w hw).2]
  split_ifs
  · rw [← sum_back back_hurw fun z => if beside (back w) z ∧ onSite (back Y - z) then ψ (halved (back Y - z)) (back w) else 0]
    refine Finset.sum_congr rfl fun z hz => ?_
    simp only [back_beside w hw z hz, ← back_sub, back_site]
    split_ifs with o
    · rw [halved_back o.2]
    · rfl
  · rfl

theorem back_hole {Y : V4} (h : isHole Y) : isHole (back Y) := by
  obtain ⟨x, hx, c, rfl⟩ := h
  have n := (kind_spine hx c).2
  have p : ∀ c, spine c 0 % 2 = spine c 1 % 2 ∧ spine c 1 % 2 = spine c 2 % 2 ∧ spine c 2 % 2 = spine c 3 % 2 := by decide
  obtain ⟨p0, p1, p2⟩ := p c
  obtain ⟨y, hy, e⟩ := hole_of (Y := back (x + x + spine c)) (by simp only [back, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; omega) (fun o => n (back_site.1 o))
  exact ⟨y, hy, _, e⟩

/-- A wave with time turned over is a wave with the frequency `−ω`. -/
theorem partner (h : ∃ ψ, IsWave (inStep ω k) ψ ∧ BothWays ψ ∧ Vacuum ψ ∧ Strained ψ) : ∃ ψ, IsWave (inStep (-ω) k) ψ ∧ BothWays ψ ∧ Vacuum ψ ∧ Strained ψ := by
  obtain ⟨ψ, w, b, v, Y, hY, i, j, ne⟩ := h
  refine ⟨fun x v => ψ (back x) (back v), fun x v => ?_, fun x v hv => ?_, fun x v' hv => ?_, back Y, back_hole hY, i, j, ?_⟩
  · show ψ (back x) (back v) = _ * ψ (back 0) (back v)
    rw [w (back x) (back v), back_zero, phase_inStep, phase_inStep, neg_neg, Complex.exp_neg, inv_zpow, ← zpow_neg]
    simp only [back, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, neg_neg]
  · show ψ (back (x + v)) (back (-v)) = ψ (back x) (back v)
    rw [back_add, back_neg]; exact b _ _ (back_ways v hv).1
  · rw [curv_back]; exact v _ _ (back_ways v' hv).1
  · rw [strain_back, strain_back, back_back]; exact ne

/-- **For every wave that grows there is one that decays**, with the same turn in space and the inverse step in time, and the other way round. -/
theorem grows_and_decays : (∃ ψ, IsWave (inStep ω k) ψ ∧ BothWays ψ ∧ Vacuum ψ ∧ Strained ψ) ↔ ∃ ψ, IsWave (inStep (-ω) k) ψ ∧ BothWays ψ ∧ Vacuum ψ ∧ Strained ψ :=
  ⟨partner, fun h => by have := partner h; rwa [neg_neg] at this⟩

/-- **A boost in time and a turn in space**, by the one rule `x² = P x − Q` (`RH.OneRule`) with `Q = 1`. The step in time is always on the side `P² > 4Q`, with `P = 2 cosh ω` real, and its two roots are real, different, and have the product 1. Every step in space is on the side `P² ≤ 4Q`, with `P = 2 cos k`, and off the multiples of `π` on the side `P² < 4Q`. -/
theorem boost_and_turn (w : IsWave (inStep ω k) ψ) (v : Vacuum ψ) (s : Strained ψ) :
    (∃ P : ℝ, 4 * 1 < P ^ 2 ∧ Complex.exp (-ω) ^ 2 - P * Complex.exp (-ω) + 1 = 0 ∧ Complex.exp ω ^ 2 - P * Complex.exp ω + 1 = 0 ∧ ∃ a b : ℝ, a ≠ b ∧ a + b = P ∧ a * b = 1 ∧ a ^ 2 - P * a + 1 = 0 ∧ b ^ 2 - P * b + 1 = 0) ∧
      ∀ i, (2 * Real.cos (k i)) ^ 2 ≤ 4 * 1 ∧ (Real.sin (k i) ≠ 0 → (2 * Real.cos (k i)) ^ 2 < 4 * 1) ∧ Complex.exp (k i * Complex.I) ^ 2 - (2 * Real.cos (k i) : ℝ) * Complex.exp (k i * Complex.I) + 1 = 0 := by
  refine ⟨?_, fun i => ⟨by nlinarith [cos_sq_le (k i)], fun h => ?_, by have := space_rule (k i); push_cast at this ⊢; exact this⟩⟩
  · obtain ⟨X, hX, large⟩ := wave_boost w v s
    have P : 4 * 1 < (2 * X) ^ 2 := by nlinarith
    exact ⟨2 * X, P, by have := time_rule ω; rw [hX] at this; push_cast; exact this, by have := time_rule (-ω); rw [neg_neg, Complex.cosh_neg, hX] at this; push_cast; exact this, RH.OneRule.boost P⟩
  · have : 0 < Real.sin (k i) ^ 2 := by positivity
    nlinarith [Real.sin_sq_add_cos_sq (k i)]

end RH.WaysJoins
