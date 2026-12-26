import Vendor.Whole.Dec25.PenroseFigures.ImpossibleStaircase
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
# A moving ball still looks round, and the sky of a spinning hole turns and zooms by one complex speed

Tom, 2026-12-25: "proving penroses wacky ideas", "Push, keep chasing".

**Penrose** (*The apparent shape of a relativistically moving sphere*, 1959; J. Terrell the same year): the Lorentz contraction of a ball cannot be seen. An observer who starts to move sees the points of the
sky go to other points by a Möbius map of the sphere, and such maps take circles to circles; so the outline of a ball, a circle, stays a circle.

An event `(t, x, y, z)` is the Hermitian matrix `event t x y z`, with `det = t² − x² − y² − z²` (`event_det`); a matrix `A` of determinant one moves it to `A X Aᴴ`, and the determinant is kept
(`move_det`). A point of the sky is `w`, the direction from the pole, with the light `light w` (`null_is_light`).

* **`sky_moebius`**: moving the light at `w` gives the light at `(aw + b)/(cw + d)`, with the energy times `|cw + d|²`.
* **`ball_stays_round`**: for any `A` and any circle on the sky, about the axis `m` at the height `k`, there is a circle to which it goes. `direction_unit`: the points are on the unit sphere.
* **One complex speed.** `boost z = diag(e^{z/2}, e^{−z/2})`. **`boost_event`**: it is a boost along the axis with the rapidity `Re z` and a turn about it by `Im z`; on the sky it is `w ↦ e^z w`
  (`boost_sky`), and its trace is `2 cosh(z/2)` (`boost_trace`).
* **The hole.** `hole_sky`: with `z = (κ + iΩ)s` every star moves on the spiral of light of a spinning hole (`ray`). **`hole_sky_turn`**: after one turn the whole sky is the same sky, zoomed by `e^{2πκ/Ω}`:
  Penrose's staircase. **`hole_sky_returns`**: in complex time the sky comes back exactly after the multiples of the hole's complex period.
* **The waves.** `vacuum_sky`: the value `q + 1` of the vacuum at `q` is `√q` times the trace of the boost of rapidity `log q`. **`ramanujan_iff_sky_turns`**: `λ² ≤ 4q` exactly when `λ/√q` is the trace of a
  turn. **`rp_iff_sky_turns`**: Ramanujan–Petersson says that the waves only turn the sky and never zoom it.

**Triviality check.** `sky_moebius` and `ball_stays_round` are Penrose's theorem, known. `hole_sky` is `e^{(κ+iΩ)s} w`: that an observer held still near a horizon is boosted at the rate `κ` and turned at the
rate `Ω` is the usual reading, put in here and not derived from the metric. The last two are the band `|λ| ≤ 2√q` written once more, with `2 cos θ` as a trace; no progress on it.

What is not here: the light travel time that makes the outline what an eye or a camera sees, which is Penrose's argument in words; the poles of the maps, `cw + d = 0`; the group of Lorentz maps as `SL(2, ℂ)/±1`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.PenroseSky

open Matrix RH.HoleComplexTime RH.PenroseFigures
open scoped Real ComplexConjugate

/-! ## 1. Events and light -/

theorem det2 (X : Matrix (Fin 2) (Fin 2) ℂ) : X.det = X 0 0 * X 1 1 - X 0 1 * X 1 0 := by convert Matrix.det_fin_two X

/-- The event `(t, x, y, z)` as a Hermitian matrix. -/
def event (t x y z : ℝ) : Matrix (Fin 2) (Fin 2) ℂ := !![(t + z : ℝ), x + Complex.I * y; x - Complex.I * y, (t - z : ℝ)]

theorem event_det (t x y z : ℝ) : (event t x y z).det = ((t ^ 2 - x ^ 2 - y ^ 2 - z ^ 2 : ℝ) : ℂ) := by
  rw [det2]
  show ((t + z : ℝ) : ℂ) * ((t - z : ℝ) : ℂ) - ((x : ℂ) + Complex.I * y) * ((x : ℂ) - Complex.I * y) = _
  push_cast
  linear_combination ((y : ℂ) ^ 2) * Complex.I_sq

theorem event_herm (t x y z : ℝ) : (event t x y z)ᴴ = event t x y z := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [event, conjTranspose_apply]; ring

/-- Every Hermitian matrix is an event. -/
theorem herm_event {X : Matrix (Fin 2) (Fin 2) ℂ} (h : Xᴴ = X) : ∃ t x y z : ℝ, X = event t x y z := by
  have h00 : conj (X 0 0) = X 0 0 := congrFun (congrFun h 0) 0
  have h11 : conj (X 1 1) = X 1 1 := congrFun (congrFun h 1) 1
  have h10 : conj (X 0 1) = X 1 0 := congrFun (congrFun h 1) 0
  have r0 := Complex.conj_eq_iff_re.1 h00
  have r1 := Complex.conj_eq_iff_re.1 h11
  refine ⟨((X 0 0).re + (X 1 1).re) / 2, (X 0 1).re, (X 0 1).im, ((X 0 0).re - (X 1 1).re) / 2, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j
  · show X 0 0 = ((((X 0 0).re + (X 1 1).re) / 2 + ((X 0 0).re - (X 1 1).re) / 2 : ℝ) : ℂ)
    rw [show ((X 0 0).re + (X 1 1).re) / 2 + ((X 0 0).re - (X 1 1).re) / 2 = (X 0 0).re by ring, r0]
  · show X 0 1 = ((X 0 1).re : ℂ) + Complex.I * (X 0 1).im
    rw [mul_comm]
    exact (Complex.re_add_im _).symm
  · show X 1 0 = ((X 0 1).re : ℂ) - Complex.I * (X 0 1).im
    rw [← h10]
    apply Complex.ext <;> simp
  · show X 1 1 = ((((X 0 0).re + (X 1 1).re) / 2 - ((X 0 0).re - (X 1 1).re) / 2 : ℝ) : ℂ)
    rw [show ((X 0 0).re + (X 1 1).re) / 2 - ((X 0 0).re - (X 1 1).re) / 2 = (X 1 1).re by ring, r1]

/-- The light from the point `w` of the sky. -/
def light (w : ℂ) : Matrix (Fin 2) (Fin 2) ℂ := !![w * conj w, w; conj w, 1]

theorem light_eq (w : ℂ) : light w = event ((Complex.normSq w + 1) / 2) w.re w.im ((Complex.normSq w - 1) / 2) := by
  have h : w = (w.re : ℂ) + Complex.I * w.im := by rw [mul_comm]; exact (Complex.re_add_im w).symm
  have hc : conj w = (w.re : ℂ) - Complex.I * w.im := by apply Complex.ext <;> simp
  ext i j
  fin_cases i <;> fin_cases j
  · show w * conj w = _
    rw [Complex.mul_conj]
    show ((Complex.normSq w : ℝ) : ℂ) = (((Complex.normSq w + 1) / 2 + (Complex.normSq w - 1) / 2 : ℝ) : ℂ)
    congr 1
    ring
  · exact h
  · exact hc
  · show (1 : ℂ) = (((Complex.normSq w + 1) / 2 - (Complex.normSq w - 1) / 2 : ℝ) : ℂ)
    rw [show (Complex.normSq w + 1) / 2 - (Complex.normSq w - 1) / 2 = 1 by ring, Complex.ofReal_one]

/-- **Every light ray off the pole comes from a point of the sky.** -/
theorem null_is_light {t x y z : ℝ} (h : t ^ 2 - x ^ 2 - y ^ 2 - z ^ 2 = 0) (hz : t - z ≠ 0) :
    event t x y z = ((t - z : ℝ) : ℂ) • light ((x + Complex.I * y) / ((t - z : ℝ) : ℂ)) := by
  have hz' : ((t - z : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hz
  have hc : conj (((x : ℂ) + Complex.I * y) / ((t - z : ℝ) : ℂ)) = (x - Complex.I * y) / ((t - z : ℝ) : ℂ) := by
    rw [map_div₀, map_add, map_mul, Complex.conj_I, Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_ofReal]
    ring
  have h' : (t : ℂ) ^ 2 - x ^ 2 - y ^ 2 - z ^ 2 = 0 := by exact_mod_cast congrArg (fun r : ℝ => (r : ℂ)) h
  have e : ((t + z : ℝ) : ℂ) = ((t - z : ℝ) : ℂ) * ((x + Complex.I * y) / ((t - z : ℝ) : ℂ) * ((x - Complex.I * y) / ((t - z : ℝ) : ℂ))) := by
    field_simp
    push_cast
    linear_combination h' + (y : ℂ) ^ 2 * Complex.I_sq
  ext i j
  fin_cases i <;> fin_cases j
  · show ((t + z : ℝ) : ℂ) = ((t - z : ℝ) : ℂ) * (((x : ℂ) + Complex.I * y) / ((t - z : ℝ) : ℂ) * conj (((x : ℂ) + Complex.I * y) / ((t - z : ℝ) : ℂ)))
    rw [hc]
    exact e
  · show (x : ℂ) + Complex.I * y = ((t - z : ℝ) : ℂ) * (((x : ℂ) + Complex.I * y) / ((t - z : ℝ) : ℂ))
    field_simp
  · show (x : ℂ) - Complex.I * y = ((t - z : ℝ) : ℂ) * conj (((x : ℂ) + Complex.I * y) / ((t - z : ℝ) : ℂ))
    rw [hc]
    field_simp
  · show ((t - z : ℝ) : ℂ) = ((t - z : ℝ) : ℂ) * 1
    rw [mul_one]

/-! ## 2. The sky moves by Möbius maps -/

variable {A : Matrix (Fin 2) (Fin 2) ℂ}

/-- The Lorentz map of `A`. -/
def move (A X : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ := A * X * Aᴴ

theorem move_det (hA : A.det = 1) (X : Matrix (Fin 2) (Fin 2) ℂ) : (move A X).det = X.det := by
  rw [move, det_mul, det_mul, det_conjTranspose, hA, star_one, one_mul, mul_one]

/-- Its map of the sky. -/
def sky (A : Matrix (Fin 2) (Fin 2) ℂ) (w : ℂ) : ℂ := (A 0 0 * w + A 0 1) / (A 1 0 * w + A 1 1)

theorem scale_light (u : ℂ) {v : ℂ} (hv : v ≠ 0) :
    ((Complex.normSq v : ℝ) : ℂ) • light (u / v) = !![u * conj u, u * conj v; v * conj u, v * conj v] := by
  have hv' : conj v ≠ 0 := (map_ne_zero _).2 hv
  ext i j
  fin_cases i <;> fin_cases j
  · show ((Complex.normSq v : ℝ) : ℂ) * (u / v * conj (u / v)) = u * conj u
    rw [← Complex.mul_conj, map_div₀]
    field_simp
  · show ((Complex.normSq v : ℝ) : ℂ) * (u / v) = u * conj v
    rw [← Complex.mul_conj]
    field_simp
  · show ((Complex.normSq v : ℝ) : ℂ) * conj (u / v) = v * conj u
    rw [← Complex.mul_conj, map_div₀]
    field_simp
  · show ((Complex.normSq v : ℝ) : ℂ) * 1 = v * conj v
    rw [← Complex.mul_conj, mul_one]

theorem move_light (A : Matrix (Fin 2) (Fin 2) ℂ) (w : ℂ) : move A (light w) =
    !![(A 0 0 * w + A 0 1) * conj (A 0 0 * w + A 0 1), (A 0 0 * w + A 0 1) * conj (A 1 0 * w + A 1 1);
      (A 1 0 * w + A 1 1) * conj (A 0 0 * w + A 0 1), (A 1 0 * w + A 1 1) * conj (A 1 0 * w + A 1 1)] := by
  have e : ∀ i j, move A (light w) i j = (A i 0 * w + A i 1) * conj (A j 0 * w + A j 1) := by
    intro i j
    rw [move, Matrix.mul_apply, Fin.sum_univ_two, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two]
    show (A i 0 * (w * conj w) + A i 1 * conj w) * conj (A j 0) + (A i 0 * w + A i 1 * 1) * conj (A j 1) = _
    rw [map_add, map_mul]
    ring
  ext i j
  rw [e]
  fin_cases i <;> fin_cases j <;> rfl

/-- **The light at `w` goes to the light at `(aw + b)/(cw + d)`**, with the energy times `|cw + d|²`. -/
theorem sky_moebius (A : Matrix (Fin 2) (Fin 2) ℂ) {w : ℂ} (h : A 1 0 * w + A 1 1 ≠ 0) :
    move A (light w) = ((Complex.normSq (A 1 0 * w + A 1 1) : ℝ) : ℂ) • light (sky A w) := by
  rw [sky, scale_light _ h, move_light]

/-! ## 3. Circles go to circles -/

/-- The direction of the point `w` of the sky, on the unit sphere. -/
def direction (w : ℂ) : Fin 3 → ℝ :=
  ![2 * w.re / (Complex.normSq w + 1), 2 * w.im / (Complex.normSq w + 1), (Complex.normSq w - 1) / (Complex.normSq w + 1)]

theorem normSq_add_one_pos (w : ℂ) : 0 < Complex.normSq w + 1 := by linarith [Complex.normSq_nonneg w]

theorem direction_unit (w : ℂ) : direction w 0 ^ 2 + direction w 1 ^ 2 + direction w 2 ^ 2 = 1 := by
  have h := (normSq_add_one_pos w).ne'
  have e := Complex.normSq_apply w
  show (2 * w.re / (Complex.normSq w + 1)) ^ 2 + (2 * w.im / (Complex.normSq w + 1)) ^ 2 + ((Complex.normSq w - 1) / (Complex.normSq w + 1)) ^ 2 = 1
  field_simp
  rw [e]
  ring

/-- The circle on the sky about the axis `m` at the height `k`. -/
def OnCircle (m : Fin 3 → ℝ) (k : ℝ) (w : ℂ) : Prop := direction w 0 * m 0 + direction w 1 * m 1 + direction w 2 * m 2 = k

/-- The pairing of a Hermitian matrix with the light of a point. -/
theorem pair_light (p a b c : ℝ) (w : ℂ) : (event p a b c * light w).trace =
    (((Complex.normSq w + 1) * (p + (direction w 0 * a + direction w 1 * b + direction w 2 * c)) : ℝ) : ℂ) := by
  have h := (normSq_add_one_pos w).ne'
  have e : (Complex.normSq w + 1) * (p + (direction w 0 * a + direction w 1 * b + direction w 2 * c)) =
      (p + c) * Complex.normSq w + (p - c) + 2 * (a * w.re + b * w.im) := by
    show (Complex.normSq w + 1) * (p + (2 * w.re / (Complex.normSq w + 1) * a + 2 * w.im / (Complex.normSq w + 1) * b + (Complex.normSq w - 1) / (Complex.normSq w + 1) * c)) = _
    field_simp
    ring
  have hw : w = (w.re : ℂ) + Complex.I * w.im := by rw [mul_comm]; exact (Complex.re_add_im w).symm
  have hc : conj w = (w.re : ℂ) - Complex.I * w.im := by apply Complex.ext <;> simp
  rw [e, Matrix.trace_fin_two]
  simp only [Matrix.mul_apply, Fin.sum_univ_two]
  show ((p + c : ℝ) : ℂ) * (w * conj w) + ((a : ℂ) + Complex.I * b) * conj w + (((a : ℂ) - Complex.I * b) * w + ((p - c : ℝ) : ℂ) * 1) = _
  rw [Complex.mul_conj]
  push_cast
  linear_combination ((a : ℂ) + Complex.I * b) * hc + ((a : ℂ) - Complex.I * b) * hw + (-2 * (b : ℂ) * w.im) * Complex.I_sq

/-- **A ball in motion still looks round**: a Lorentz map takes every circle of the sky to a circle. -/
theorem ball_stays_round (hA : A.det = 1) {m : Fin 3 → ℝ} (hm : m 0 ^ 2 + m 1 ^ 2 + m 2 ^ 2 = 1) {k : ℝ} (hk : k ^ 2 < 1) :
    ∃ (m' : Fin 3 → ℝ) (k' : ℝ), m' 0 ^ 2 + m' 1 ^ 2 + m' 2 ^ 2 = 1 ∧ k' ^ 2 < 1 ∧
      ∀ w : ℂ, A 1 0 * w + A 1 1 ≠ 0 → (OnCircle m k w ↔ OnCircle m' k' (sky A w)) := by
  set B := A.adjugate with hB
  have hBA : B * A = 1 := by rw [hB, adjugate_mul, hA, one_smul]
  have hdB : B.det = 1 := by
    have := congrArg det hBA
    rwa [det_mul, hA, mul_one, det_one] at this
  set C := event (-k) (m 0) (m 1) (m 2) with hC
  have hherm : (Bᴴ * C * B)ᴴ = Bᴴ * C * B := by
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hC, event_herm, mul_assoc]
  obtain ⟨p, x, y, z, hX⟩ := herm_event hherm
  have hdet : p ^ 2 - x ^ 2 - y ^ 2 - z ^ 2 = k ^ 2 - 1 := by
    have h1 : (Bᴴ * C * B).det = C.det := by rw [det_mul, det_mul, det_conjTranspose, hdB, star_one, one_mul, mul_one]
    rw [hX, hC, event_det, event_det, Complex.ofReal_inj] at h1
    linarith
  have hr : 0 < x ^ 2 + y ^ 2 + z ^ 2 := by nlinarith [sq_nonneg p]
  set r := √(x ^ 2 + y ^ 2 + z ^ 2) with hrdef
  have hr0 : 0 < r := Real.sqrt_pos.2 hr
  have hr2 : r ^ 2 = x ^ 2 + y ^ 2 + z ^ 2 := Real.sq_sqrt hr.le
  refine ⟨![x / r, y / r, z / r], -p / r, ?_, ?_, ?_⟩
  · show (x / r) ^ 2 + (y / r) ^ 2 + (z / r) ^ 2 = 1
    field_simp
    linarith
  · rw [div_pow, div_lt_one (by positivity), hr2, neg_sq]
    linarith
  · intro w hw
    have htr : (Bᴴ * C * B * move A (light w)).trace = (C * light w).trace := by
      have e : Bᴴ * C * B * move A (light w) = Bᴴ * (C * light w * Aᴴ) := by
        rw [move]
        calc Bᴴ * C * B * (A * light w * Aᴴ) = Bᴴ * (C * ((B * A) * light w) * Aᴴ) := by simp only [mul_assoc]
          _ = _ := by rw [hBA, one_mul]
      rw [e, trace_mul_comm, mul_assoc, ← conjTranspose_mul, hBA, conjTranspose_one, mul_one]
    have hN : (Complex.normSq (A 1 0 * w + A 1 1)) ≠ 0 := by rwa [Ne, Complex.normSq_eq_zero]
    have hw1 := (normSq_add_one_pos w).ne'
    have hw2 := (normSq_add_one_pos (sky A w)).ne'
    rw [hX, sky_moebius A hw, Matrix.mul_smul, trace_smul, pair_light, hC, pair_light, smul_eq_mul, ← Complex.ofReal_mul, Complex.ofReal_inj] at htr
    have l1 : OnCircle m k w ↔ -k + (direction w 0 * m 0 + direction w 1 * m 1 + direction w 2 * m 2) = 0 := by
      unfold OnCircle
      constructor <;> intro q <;> linarith
    have l2 : OnCircle ![x / r, y / r, z / r] (-p / r) (sky A w) ↔ p + (direction (sky A w) 0 * x + direction (sky A w) 1 * y + direction (sky A w) 2 * z) = 0 := by
      unfold OnCircle
      show direction (sky A w) 0 * (x / r) + direction (sky A w) 1 * (y / r) + direction (sky A w) 2 * (z / r) = -p / r ↔ _
      rw [eq_div_iff hr0.ne']
      have : (direction (sky A w) 0 * (x / r) + direction (sky A w) 1 * (y / r) + direction (sky A w) 2 * (z / r)) * r =
          direction (sky A w) 0 * x + direction (sky A w) 1 * y + direction (sky A w) 2 * z := by field_simp
      rw [this]
      constructor <;> intro q <;> linarith
    rw [l1, l2]
    constructor
    · intro q
      rw [q, mul_zero] at htr
      exact (mul_eq_zero.1 ((mul_eq_zero.1 htr).resolve_left hN)).resolve_left hw2
    · intro q
      rw [q, mul_zero, mul_zero] at htr
      exact (mul_eq_zero.1 htr.symm).resolve_left hw1

/-! ## 4. One complex speed -/

/-- The Lorentz map of the complex rapidity `z`. -/
def boost (z : ℂ) : Matrix (Fin 2) (Fin 2) ℂ := !![Complex.exp (z / 2), 0; 0, Complex.exp (-(z / 2))]

theorem boost_det (z : ℂ) : (boost z).det = 1 := by
  rw [det2]
  show Complex.exp (z / 2) * Complex.exp (-(z / 2)) - 0 * 0 = 1
  rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_zero, sub_zero]

theorem boost_trace (z : ℂ) : (boost z).trace = 2 * Complex.cosh (z / 2) := by
  rw [Matrix.trace_fin_two, Complex.cosh]
  show Complex.exp (z / 2) + Complex.exp (-(z / 2)) = _
  ring

/-- **On the sky it is `w ↦ e^z w`.** -/
theorem boost_sky (z w : ℂ) : sky (boost z) w = Complex.exp z * w := by
  show (Complex.exp (z / 2) * w + 0) / (0 * w + Complex.exp (-(z / 2))) = _
  rw [add_zero, zero_mul, zero_add, div_eq_iff (Complex.exp_ne_zero _), mul_right_comm, ← Complex.exp_add]
  congr 2
  ring

/-- **It is a boost along the axis of rapidity `η` and a turn about it by `θ`**, for `z = η + iθ`. -/
theorem boost_event (η θ t x y s : ℝ) : move (boost (η + Complex.I * θ)) (event t x y s) =
    event (Real.cosh η * t + Real.sinh η * s) (Real.cos θ * x - Real.sin θ * y) (Real.sin θ * x + Real.cos θ * y) (Real.sinh η * t + Real.cosh η * s) := by
  have c1 : conj (Complex.exp (((η : ℂ) + Complex.I * θ) / 2)) = Complex.exp (((η : ℂ) - Complex.I * θ) / 2) := by
    rw [← Complex.exp_conj]
    congr 1
    simp only [map_div₀, map_add, map_mul, Complex.conj_I, Complex.conj_ofReal, Complex.conj_ofNat]
    ring
  have c2 : conj (Complex.exp (-(((η : ℂ) + Complex.I * θ) / 2))) = Complex.exp (-(((η : ℂ) - Complex.I * θ) / 2)) := by
    rw [← Complex.exp_conj]
    congr 1
    simp only [map_neg, map_div₀, map_add, map_mul, Complex.conj_I, Complex.conj_ofReal, Complex.conj_ofNat]
    ring
  have m1 : Complex.exp (((η : ℂ) + Complex.I * θ) / 2) * Complex.exp (((η : ℂ) - Complex.I * θ) / 2) = Complex.cosh η + Complex.sinh η := by
    rw [← Complex.exp_add, Complex.cosh_add_sinh]
    congr 1
    ring
  have m2 : Complex.exp (((η : ℂ) + Complex.I * θ) / 2) * Complex.exp (-(((η : ℂ) - Complex.I * θ) / 2)) = Complex.cos θ + Complex.sin θ * Complex.I := by
    rw [← Complex.exp_add, ← Complex.exp_mul_I]
    congr 1
    ring
  have m3 : Complex.exp (-(((η : ℂ) + Complex.I * θ) / 2)) * Complex.exp (((η : ℂ) - Complex.I * θ) / 2) = Complex.cos θ - Complex.sin θ * Complex.I := by
    have : Complex.cos θ - Complex.sin θ * Complex.I = Complex.exp (-θ * Complex.I) := by rw [Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]; ring
    rw [this, ← Complex.exp_add]
    congr 1
    ring
  have m4 : Complex.exp (-(((η : ℂ) + Complex.I * θ) / 2)) * Complex.exp (-(((η : ℂ) - Complex.I * θ) / 2)) = Complex.cosh η - Complex.sinh η := by
    rw [← Complex.exp_add, Complex.cosh_sub_sinh]
    congr 1
    ring
  ext i j
  fin_cases i <;> fin_cases j <;> simp only [move, boost, event, Matrix.mul_apply, Fin.sum_univ_two, conjTranspose_apply, Fin.zero_eta, Fin.mk_one,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val', Matrix.cons_val_fin_one, Complex.star_def, c1, c2, map_zero, mul_zero, zero_mul, add_zero, zero_add]
  · push_cast
    linear_combination ((t : ℂ) + s) * m1
  · push_cast
    linear_combination ((x : ℂ) + Complex.I * y) * m2 + Complex.sin θ * y * Complex.I_sq
  · push_cast
    linear_combination ((x : ℂ) - Complex.I * y) * m3 + Complex.sin θ * y * Complex.I_sq
  · push_cast
    linear_combination ((t : ℂ) - s) * m4

/-! ## 5. The sky of a spinning hole -/

/-- **Every star moves on the hole's spiral of light.** -/
theorem hole_sky (k Ω : ℝ) (s w : ℂ) : sky (boost ((k + Complex.I * Ω) * s)) w = ray k Ω 1 s * w := by
  rw [boost_sky, ray, Complex.ofReal_one, one_mul]

/-- **After one turn the whole sky is the same sky, zoomed**: Penrose's staircase. -/
theorem hole_sky_turn {k Ω : ℝ} (hΩ : Ω ≠ 0) (w : ℂ) : sky (boost ((k + Complex.I * Ω) * (2 * π / Ω : ℝ))) w = ((turnFactor k Ω : ℝ) : ℂ) * w := by
  have h := ray_after_turn (k := k) hΩ 1 0
  rw [zero_add] at h
  rw [hole_sky, h, ray, mul_zero, Complex.exp_zero, Complex.ofReal_one, one_mul, mul_one]

/-- **In complex time the sky comes back exactly after the multiples of the hole's complex period.** -/
theorem hole_sky_returns {k Ω : ℝ} (hk : k ≠ 0) (s : ℂ) :
    (∀ w, sky (boost ((k + Complex.I * Ω) * s)) w = w) ↔ ∃ j : ℤ, s = j * (2 * π * Complex.I / (k + Complex.I * Ω)) := by
  rw [← ray_shift_iff (w := Ω) hk one_ne_zero]
  have e : ∀ t, ray k Ω 1 (t + s) = ray k Ω 1 t * ray k Ω 1 s := fun t => by
    simp only [ray, Complex.ofReal_one, one_mul]
    rw [mul_add, Complex.exp_add]
  constructor
  · intro h t
    have h1 := h 1
    rw [hole_sky, mul_one] at h1
    rw [e, h1, mul_one]
  · intro h w
    have h0 := h 0
    have r0 : ray k Ω 1 0 = 1 := by rw [ray, mul_zero, Complex.exp_zero, Complex.ofReal_one, mul_one]
    rw [zero_add, r0] at h0
    rw [hole_sky, h0, one_mul]

/-! ## 6. The waves turn the sky -/

/-- **The vacuum zooms it**: `q + 1` is `√q` times the trace of the boost of rapidity `log q`. -/
theorem vacuum_sky {q : ℝ} (hq : 0 < q) : (((q + 1 : ℝ)) : ℂ) = ((√q : ℝ) : ℂ) * (boost (Real.log q : ℝ)).trace := by
  have h := RH.BoostRotation.vacuum_eq hq
  rw [boost_trace, h]
  have e : ((Real.log q : ℝ) : ℂ) / 2 = ((RH.BoostRotation.rapidity q : ℝ) : ℂ) := by
    unfold RH.BoostRotation.rapidity
    push_cast
    ring
  rw [e, ← Complex.ofReal_cosh]
  push_cast
  ring

/-- **Ramanujan's bound is that the sky only turns.** -/
theorem ramanujan_iff_sky_turns {q : ℝ} (hq : 0 < q) (l : ℝ) : l ^ 2 ≤ 4 * q ↔ ∃ θ : ℝ, (l : ℂ) = ((√q : ℝ) : ℂ) * (boost (Complex.I * θ)).trace := by
  have hs : 0 < √q := Real.sqrt_pos.2 hq
  have hs2 : √q ^ 2 = q := Real.sq_sqrt hq.le
  have tr : ∀ θ : ℝ, (boost (Complex.I * θ)).trace = ((2 * Real.cos (θ / 2) : ℝ) : ℂ) := fun θ => by
    have e : Complex.I * (θ : ℂ) / 2 = ((θ / 2 : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [boost_trace, e, Complex.cosh_mul_I]
    push_cast
    ring
  constructor
  · intro h
    have h1 : -1 ≤ l / (2 * √q) ∧ l / (2 * √q) ≤ 1 := by
      have hl : |l| ≤ 2 * √q := abs_le_of_sq_le_sq (by rw [mul_pow, hs2]; linarith) (by positivity)
      rw [← abs_le, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * √q)]
      exact (div_le_one (by positivity)).2 hl
    refine ⟨2 * Real.arccos (l / (2 * √q)), ?_⟩
    rw [tr, mul_div_cancel_left₀ _ (two_ne_zero' ℝ), Real.cos_arccos h1.1 h1.2, ← Complex.ofReal_mul]
    congr 1
    field_simp
  · rintro ⟨θ, h⟩
    rw [tr, ← Complex.ofReal_mul, Complex.ofReal_inj] at h
    rw [h, mul_pow, hs2, mul_pow]
    nlinarith [Real.cos_sq_le_one (θ / 2)]

/-- **Ramanujan–Petersson says that the waves of the table only turn the sky.** -/
theorem rp_iff_sky_turns : RH.GravityLaw.WaveRamanujan.RamanujanPetersson ↔
    ∀ (ψ : ℂ → ℂ) (s : ℂ) (lam : ℕ → ℂ), RH.BilliardBound.HeckeWave ψ s lam → ∀ p : ℕ, p.Prime →
      ∃ θ : ℝ, (((lam p).re : ℝ) : ℂ) = ((√(p : ℝ) : ℝ) : ℂ) * (boost (Complex.I * θ)).trace := by
  constructor
  · intro H ψ s lam h p hp
    exact (ramanujan_iff_sky_turns (by exact_mod_cast hp.pos) _).1 (H ψ s lam h p hp)
  · intro H ψ s lam h p hp
    exact (ramanujan_iff_sky_turns (by exact_mod_cast hp.pos) _).2 (H ψ s lam h p hp)

end RH.PenroseSky

#print axioms RH.PenroseSky.move_det
#print axioms RH.PenroseSky.null_is_light
#print axioms RH.PenroseSky.sky_moebius
#print axioms RH.PenroseSky.direction_unit
#print axioms RH.PenroseSky.ball_stays_round
#print axioms RH.PenroseSky.boost_event
#print axioms RH.PenroseSky.boost_sky
#print axioms RH.PenroseSky.boost_trace
#print axioms RH.PenroseSky.hole_sky
#print axioms RH.PenroseSky.hole_sky_turn
#print axioms RH.PenroseSky.hole_sky_returns
#print axioms RH.PenroseSky.vacuum_sky
#print axioms RH.PenroseSky.ramanujan_iff_sky_turns
#print axioms RH.PenroseSky.rp_iff_sky_turns
