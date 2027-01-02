import Vendor.Whole.Jan01.Barrier.Barrier
import Mathlib.Analysis.Complex.UpperHalfPlane.Metric

/-!
# The geometry of tunnelling: a free hop is a turn, a hop inside a wall is a walk along a straight line, and the chance to get through is `e` to the minus the distance

Tom, 2027-01-01: "I think a geometry explination of quantum tunneling would be amazing".

**In plain words.** Two neighbouring values of a wave on a line of points are two numbers, and a hop takes them to the next two. Where the particle is free this is a turn round a circle. Inside a wall it is the same formula with an imaginary angle: a step along a hyperbola. Let the same hop act on the hyperbolic plane (Escher's discs).
A free hop turns that plane about one of its points. A hop inside a wall fixes no point; it moves the plane along one straight line, by the same distance `2 log y` every time, and moves no point by less. The amplitude behind a wall of `n` points falls like `y⁻ⁿ`, so the chance falls like `e` to the minus the distance that the wall has moved the plane.

* `step_turns`: for `a = 2 cos θ`, `θ` any complex number, the hop is the turn by `θ` of the pair `(ψ(j) − cos θ ψ(j − 1), sin θ ψ(j − 1))`. **`circle_kept`**: for a real angle the pair stays on its circle. `step_boosts`, **`hyperbola_kept`**: for `a = 2 cosh θ` it is a boost, and stays on its hyperbola. **`wall_is_imaginary`**: the one is the other at the angle `iθ`.
* `hopSL a`: the hop as an element of `SL(2, ℝ)`. **`turns_iff`**: it leaves a point of the hyperbolic plane in place exactly when `|a| < 2`.
* **`wall_moves`**: for `a = y + y⁻¹`, `y > 1`, `n` hops move every point by at least `2n log y`. **`wall_line`**: and the points of one line by exactly that.
* **`tunnel_is_distance`**: behind a wall of `n` points the chance is at most `(4(y − y⁻¹)/(y − 1))² e^{−d}`, `d` the distance by which the wall has moved the points of its line.
* **`prime_distance`**, **`prime_turns`**: on the network of a prime `ℓ` the constant wave, `a = (ℓ + 1)/√ℓ`, moves the plane by `log ℓ`; every note inside Ramanujan's bound, `|λ| < 2√ℓ`, turns it about a point.

**What it teaches.** The exponent of tunnelling is a length, and the length of a prime, `log ℓ`, is of the same kind: it is what the one wave that is not free does at each hop.

**Triviality check.** A matrix of determinant one is elliptic or hyperbolic by its trace, and the translation length is `2 arcosh(a/2)`: classical. New here is only that the wall's bound (`tunnel_rate`) is read with it. Nothing is said of a wall that changes from point to point.
-/

set_option autoImplicit false

noncomputable section

namespace RH.Barrier

open UpperHalfPlane Matrix

open scoped MatrixGroups

/-! ## The circle and the hyperbola -/

/-- **A hop is a turn**, by a real or a complex angle `θ` with `a = 2 cos θ`. -/
theorem step_turns (θ x w : ℂ) : (2 * Complex.cos θ * x - w) - Complex.cos θ * x = Complex.cos θ * (x - Complex.cos θ * w) - Complex.sin θ * (Complex.sin θ * w) ∧
    Complex.sin θ * x = Complex.sin θ * (x - Complex.cos θ * w) + Complex.cos θ * (Complex.sin θ * w) :=
  ⟨by linear_combination w * Complex.sin_sq_add_cos_sq θ, by ring⟩

/-- **A free hop stays on its circle.** -/
theorem circle_kept (θ x w : ℝ) : ((2 * Real.cos θ * x - w) - Real.cos θ * x) ^ 2 + (Real.sin θ * x) ^ 2 = (x - Real.cos θ * w) ^ 2 + (Real.sin θ * w) ^ 2 := by
  linear_combination (x ^ 2 - w ^ 2) * Real.sin_sq_add_cos_sq θ

/-- **A hop inside a wall is a boost**, `a = 2 cosh θ`. -/
theorem step_boosts (θ x w : ℝ) : (2 * Real.cosh θ * x - w) - Real.cosh θ * x = Real.cosh θ * (x - Real.cosh θ * w) + Real.sinh θ * (Real.sinh θ * w) ∧
    Real.sinh θ * x = Real.sinh θ * (x - Real.cosh θ * w) + Real.cosh θ * (Real.sinh θ * w) :=
  ⟨by linear_combination w * Real.cosh_sq θ, by ring⟩

/-- **And stays on its hyperbola.** -/
theorem hyperbola_kept (θ x w : ℝ) : ((2 * Real.cosh θ * x - w) - Real.cosh θ * x) ^ 2 - (Real.sinh θ * x) ^ 2 = (x - Real.cosh θ * w) ^ 2 - (Real.sinh θ * w) ^ 2 := by
  linear_combination (x ^ 2 - w ^ 2) * Real.cosh_sq θ

/-- **Inside a wall the angle is imaginary**: `2 cos(iθ) = 2 cosh θ`, and the turn by `iθ` is the boost by `θ`. -/
theorem wall_is_imaginary (θ : ℝ) : 2 * Complex.cos (θ * Complex.I) = ((2 * Real.cosh θ : ℝ) : ℂ) ∧ Complex.sin (θ * Complex.I) = (Real.sinh θ : ℂ) * Complex.I := by
  rw [Complex.cos_mul_I, Complex.sin_mul_I]; push_cast; exact ⟨rfl, rfl⟩

/-! ## The hop on the hyperbolic plane -/

/-- The hop, as an element of `SL(2, ℝ)`. -/
def hopSL (a : ℝ) : SL(2, ℝ) := ⟨RH.OneLoop.Tm a, RH.OneLoop.tm_det a⟩

theorem hopSL_coe (a : ℝ) (z : ℍ) : ((hopSL a • z : ℍ) : ℂ) = (a * z - 1) / z := by
  rw [UpperHalfPlane.coe_specialLinearGroup_apply]
  simp [hopSL, RH.OneLoop.Tm, sub_eq_add_neg]

/-- **Free means that one point stays**: the hop leaves a point of the hyperbolic plane in place exactly when `|a| < 2`. -/
theorem turns_iff (a : ℝ) : (∃ z : ℍ, hopSL a • z = z) ↔ |a| < 2 := by
  have key : ∀ z : ℍ, hopSL a • z = z ↔ (a : ℂ) * z - 1 = z * z := fun z => by
    rw [UpperHalfPlane.ext_iff, hopSL_coe, div_eq_iff (UpperHalfPlane.ne_zero z)]
  constructor
  · rintro ⟨z, hz⟩
    have h := (key z).1 hz
    have hi := congrArg Complex.im h
    have hr := congrArg Complex.re h
    simp only [Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_im, Complex.sub_re, Complex.mul_re, Complex.one_re, UpperHalfPlane.coe_re, UpperHalfPlane.coe_im] at hi hr
    have p := z.im_pos
    have e : a = 2 * z.re := by
      have : (a - 2 * z.re) * z.im = 0 := by linarith
      have := (mul_eq_zero.1 this).resolve_right p.ne'
      linarith
    rw [e] at hr
    rw [abs_lt]
    constructor <;> nlinarith [sq_nonneg (z.re - 1), sq_nonneg (z.re + 1), mul_pos p p]
  · intro h
    have h2 : 0 < 1 - (a / 2) ^ 2 := by have := abs_lt.1 h; nlinarith
    refine ⟨⟨⟨a / 2, √(1 - (a / 2) ^ 2)⟩, Real.sqrt_pos.2 h2⟩, (key _).2 ?_⟩
    have s := Real.mul_self_sqrt h2.le
    apply Complex.ext
    · simp; nlinarith
    · simp; ring

/-- The stretch `z ↦ k² z`. -/
def stretch (k : ℝ) (hk : 0 < k) : SL(2, ℝ) := ⟨!![k, 0; 0, k⁻¹], by rw [Matrix.det_fin_two_of]; field_simp; ring⟩

theorem stretch_coe {k : ℝ} (hk : 0 < k) (z : ℍ) : ((stretch k hk • z : ℍ) : ℂ) = (k ^ 2 : ℝ) * z := by
  rw [UpperHalfPlane.coe_specialLinearGroup_apply]
  have : (k : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  simp [stretch]; field_simp

theorem stretch_re {k : ℝ} (hk : 0 < k) (z : ℍ) : (stretch k hk • z).re = k ^ 2 * z.re := by
  rw [← UpperHalfPlane.coe_re, stretch_coe, Complex.re_ofReal_mul, UpperHalfPlane.coe_re]

theorem stretch_im {k : ℝ} (hk : 0 < k) (z : ℍ) : (stretch k hk • z).im = k ^ 2 * z.im := by
  rw [← UpperHalfPlane.coe_im, stretch_coe, Complex.im_ofReal_mul, UpperHalfPlane.coe_im]

theorem stretch_logs {k : ℝ} (hk : 1 ≤ k) (z : ℍ) : dist (Real.log z.im) (Real.log (stretch k (by linarith) • z).im) = 2 * Real.log k := by
  have h0 : 0 < k := by linarith
  rw [stretch_im, Real.log_mul (by positivity) z.im_ne_zero, Real.log_pow, Real.dist_eq, show Real.log z.im - ((2 : ℕ) * Real.log k + Real.log z.im) = -(2 * Real.log k) by push_cast; ring, abs_neg,
    abs_of_nonneg (by have := Real.log_nonneg hk; positivity)]

/-- The stretch moves every point by at least `2 log k`. -/
theorem stretch_moves {k : ℝ} (hk : 1 ≤ k) (z : ℍ) : 2 * Real.log k ≤ dist z (stretch k (by linarith) • z) := by
  rw [← stretch_logs hk z]; exact UpperHalfPlane.dist_log_im_le _ _

/-- And the points above `0` by exactly that. -/
theorem stretch_line {k : ℝ} (hk : 1 ≤ k) {z : ℍ} (hz : z.re = 0) : dist z (stretch k (by linarith) • z) = 2 * Real.log k := by
  rw [← stretch_logs hk z]; exact UpperHalfPlane.dist_of_re_eq (by rw [stretch_re, hz, mul_zero])

/-- The two directions that a wall keeps: one grows by `y` at each hop, the other shrinks. -/
def frame (y : ℝ) (hy : 1 < y) : SL(2, ℝ) := ⟨!![y / √(y ^ 2 - 1), 1 / √(y ^ 2 - 1); 1 / √(y ^ 2 - 1), y / √(y ^ 2 - 1)], by
  have h : 0 < y ^ 2 - 1 := by nlinarith
  have s := Real.mul_self_sqrt h.le
  have s0 := (Real.sqrt_pos.2 h).ne'
  rw [Matrix.det_fin_two_of]; field_simp; nlinarith⟩

theorem hop_frame {y : ℝ} (hy : 1 < y) : hopSL (y + y⁻¹) * frame y hy = frame y hy * stretch y (by linarith) := by
  have h0 : y ≠ 0 := by linarith
  apply Subtype.ext
  show RH.OneLoop.Tm (y + y⁻¹) * _ = _ * _
  ext i j
  fin_cases i <;> fin_cases j <;> simp [RH.OneLoop.Tm, frame, stretch, Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp <;> ring

theorem stretch_mul {k l : ℝ} (hk : 0 < k) (hl : 0 < l) : stretch k hk * stretch l hl = stretch (k * l) (mul_pos hk hl) := by
  apply Subtype.ext
  show !![k, 0; 0, k⁻¹] * !![l, 0; 0, l⁻¹] = !![k * l, 0; 0, (k * l)⁻¹]
  rw [Matrix.mul_fin_two, mul_inv]; simp

theorem stretch_pow {y : ℝ} (hy : 0 < y) (n : ℕ) : stretch y hy ^ n = stretch (y ^ n) (pow_pos hy n) := by
  induction n with
  | zero =>
    rw [pow_zero]; apply Subtype.ext
    show (1 : Matrix (Fin 2) (Fin 2) ℝ) = !![y ^ 0, 0; 0, (y ^ 0)⁻¹]
    rw [pow_zero, inv_one, Matrix.one_fin_two]
  | succ n ih => rw [pow_succ, ih, stretch_mul]; simp only [pow_succ]

theorem hops_frame {y : ℝ} (hy : 1 < y) (n : ℕ) : hopSL (y + y⁻¹) ^ n * frame y hy = frame y hy * stretch (y ^ n) (pow_pos (one_pos.trans hy) n) := by
  rw [← stretch_pow (one_pos.trans hy)]
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, mul_assoc, hop_frame hy, ← mul_assoc, ih, mul_assoc, ← pow_succ]

/-- What `n` hops do to a point, seen in the frame of the wall. -/
theorem hops_seen {y : ℝ} (hy : 1 < y) (n : ℕ) (w : ℍ) : dist (frame y hy • w) (hopSL (y + y⁻¹) ^ n • frame y hy • w) = dist w (stretch (y ^ n) (pow_pos (one_pos.trans hy) n) • w) := by
  rw [← mul_smul, hops_frame, mul_smul, dist_smul]

/-- **Inside a wall every point is moved**, by `n` hops at least by `2n log y`. -/
theorem wall_moves {y : ℝ} (hy : 1 < y) (n : ℕ) (z : ℍ) : 2 * (n * Real.log y) ≤ dist z (hopSL (y + y⁻¹) ^ n • z) := by
  have h := hops_seen hy n ((frame y hy)⁻¹ • z)
  rw [smul_inv_smul] at h
  rw [h, ← Real.log_pow]
  exact stretch_moves (one_le_pow₀ hy.le) _

/-- **The line of a wall**: the points that it moves by exactly `2 log y` at each hop. -/
def onLine (y : ℝ) (hy : 1 < y) (z : ℍ) : Prop := ((frame y hy)⁻¹ • z).re = 0

theorem line_exists {y : ℝ} (hy : 1 < y) : ∃ z, onLine y hy z :=
  ⟨frame y hy • UpperHalfPlane.I, by rw [onLine, inv_smul_smul]; rfl⟩

theorem wall_line {y : ℝ} (hy : 1 < y) (n : ℕ) {z : ℍ} (hz : onLine y hy z) : dist z (hopSL (y + y⁻¹) ^ n • z) = 2 * (n * Real.log y) := by
  have h := hops_seen hy n ((frame y hy)⁻¹ • z)
  rw [smul_inv_smul] at h
  rw [h, ← Real.log_pow]
  exact stretch_line (one_le_pow₀ hy.le) hz

/-- **The chance to get through a wall is `e` to the minus the distance**: with the wave and the wall of `tunnel_rate`, and any point `z` of the wall's line. -/
theorem tunnel_is_distance {ψ : ℤ → ℂ} {y : ℝ} {u r t : ℂ} {n : ℕ} (hy : 1 < y) (hu : ‖u‖ = 1) (hr : ‖r‖ ≤ 1)
    (hrec : ∀ j : ℤ, 1 ≤ j → j ≤ n → ψ (j + 1) = ((y + y⁻¹ : ℝ) : ℂ) * ψ j - ψ (j - 1))
    (h0 : ψ 0 = 1 + r) (hn : ψ n = t * u ^ n) (hn1 : ψ (n + 1) = t * u ^ (n + 1))
    (hbig : 2 * ((1 + y⁻¹) * (y ^ n)⁻¹) ≤ (y - 1) * y ^ n) {z : ℍ} (hz : onLine y hy z) :
    ‖t‖ ^ 2 ≤ (4 * (y - y⁻¹) / (y - 1)) ^ 2 * Real.exp (-dist z (hopSL (y + y⁻¹) ^ n • z)) := by
  have h := tunnel_rate hy hu hr hrec h0 hn hn1 hbig
  have y0 : 0 < y := by linarith
  have e : Real.exp (-dist z (hopSL (y + y⁻¹) ^ n • z)) = ((y ^ n)⁻¹) ^ 2 := by
    rw [wall_line hy n hz, ← Real.log_pow, Real.exp_neg, two_mul, Real.exp_add, Real.exp_log (pow_pos y0 n), inv_pow, sq]
  rw [e, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) h 2

/-! ## The length of a prime -/

/-- **The one wave of a prime's network that is not free moves the plane by `log ℓ`**: no point by less, and the points of a line by exactly that. -/
theorem prime_distance {ℓ : ℝ} (hℓ : 1 < ℓ) : (∀ z : ℍ, Real.log ℓ ≤ dist z (hopSL ((ℓ + 1) / √ℓ) • z)) ∧ ∃ z : ℍ, dist z (hopSL ((ℓ + 1) / √ℓ) • z) = Real.log ℓ := by
  have p : 0 < ℓ := by linarith
  have s : 1 < √ℓ := by rw [show (1 : ℝ) = √1 by simp]; exact Real.sqrt_lt_sqrt zero_le_one hℓ
  have e : (ℓ + 1) / √ℓ = √ℓ + (√ℓ)⁻¹ := by
    have := Real.mul_self_sqrt p.le
    have n : √ℓ ≠ 0 := by linarith
    field_simp; nlinarith
  have l : 2 * ((1 : ℕ) * Real.log √ℓ) = Real.log ℓ := by rw [Real.log_sqrt p.le]; push_cast; ring
  rw [e, ← l]
  refine ⟨fun z => ?_, ?_⟩
  · have h := wall_moves s 1 z; rwa [pow_one] at h
  · obtain ⟨z, hz⟩ := line_exists s
    have h := wall_line s 1 hz; rw [pow_one] at h
    exact ⟨z, h⟩

/-- **Every note inside Ramanujan's bound turns the plane about a point.** -/
theorem prime_turns {ℓ lam : ℝ} (hℓ : 0 < ℓ) : (∃ z : ℍ, hopSL (lam / √ℓ) • z = z) ↔ |lam| < 2 * √ℓ := by
  have s := Real.sqrt_pos.2 hℓ
  rw [turns_iff, abs_div, abs_of_pos s, div_lt_iff₀ s]

end RH.Barrier

#print axioms RH.Barrier.circle_kept
#print axioms RH.Barrier.hyperbola_kept
#print axioms RH.Barrier.step_turns
#print axioms RH.Barrier.step_boosts
#print axioms RH.Barrier.wall_is_imaginary
#print axioms RH.Barrier.turns_iff
#print axioms RH.Barrier.wall_moves
#print axioms RH.Barrier.wall_line
#print axioms RH.Barrier.tunnel_is_distance
#print axioms RH.Barrier.prime_distance
#print axioms RH.Barrier.prime_turns
