import Vendor.Whole.Dec24.GravityLaw.Linearised.Newton
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-!
# Light is pulled twice as hard as a body at rest

**In plain words.** A weak field of gravity pulls a body at rest by the slope of the potential: Newton's law. A body that moves with the speed `s` is pulled, across its motion, `1 + s²` times as hard. At rest that is once. For light it is twice. Added up along a straight line that passes a mass `M` at the distance `b`, light turns by `4M/b`, twice what Newton's law gives for a body with the speed of light.

* **`drift`**: in the field `η − 2εU(dt² + dx² + dy² + dz²)`, the first-order symbols on the velocity `(1, v)` are `(1 + |v|²) ∂ᵢU − 2 vᵢ (v·∂U)`.
* **`moving_acceleration`**: the limit of the acceleration divided by `ε`. `newton_acceleration` is the case `v = 0`.
* **`across`**: in a direction across the motion, `−(1 + |v|²)` times the slope. **`along`**: along the motion, `−(1 − |v|²)` times the slope; for light, nothing.
* **`light_twice`**: a body at rest and light at one place, in one direction across the light: twice.
* **`turn`**: `∫ (1 + s²) ∂U / s dt` along the line, divided by `s`, is `(2M/b)(1 + 1/s²)`. **`turn_light`**: `4M/b`.

**What it teaches.** The one comes from the slope of the time part of the field, the `s²` from the slope of the space part; they are equal because one function `U` stands in all four places. So the two of light is the count of the two parts, and a slow body reads the first only.

**What it is not.** All is at first order in the field. The dot is the derivative in the curve's own parameter, not in the time of a far observer. `turn` adds the pull along the straight line, not along the bent curve; that the bent curve gives the same at first order is not proved here. The result is classical (Einstein 1915).

**Triviality check.** `drift` is a finite sum from the definition of the field; the limit is `geodesic_first_order`, used by name. The tree had the case `v = 0` only.
-/

set_option autoImplicit false

noncomputable section

namespace RH.NightSpace.LightPull

open scoped BigOperators Topology Matrix
open Filter MeasureTheory Set RH.GravityLaw RH.GravityLaw.Calculus RH.GravityLaw.Linearised

/-- The velocity `(1, v)`. -/
def going (v : Coord 3) : Coord 4 := ![1, v 0, v 1, v 2]

/-- The square of the speed. -/
def speedSq (v : Coord 3) : ℝ := ∑ i, v i ^ 2

/-- The slope of `U` in the direction `v`. -/
def slope (U : Coord 3 → ℝ) (v y : Coord 3) : ℝ := ∑ i, v i * coordPartial i U y

/-- The acceleration, divided by the strength of the field, of a body with the velocity `v`. -/
def accel (U : Coord 3 → ℝ) (v y : Coord 3) (i : Fin 3) : ℝ := -((1 + speedSq v) * coordPartial i U y - 2 * v i * slope U v y)

variable {U : Coord 3 → ℝ} {x : Coord 4}

theorem going_rest : going 0 = atRest := by
  funext i; fin_cases i <;> simp [going, atRest]

/-- **The first-order symbols on a moving body.** -/
theorem drift (hU : DifferentiableAt ℝ U (space x)) (v : Coord 3) (i : Fin 3) :
    ∑ a, ∑ b, linChristoffel (eta 4) (newtonField U) i.succ a b x * going v a * going v b = (1 + speedSq v) * coordPartial i U (space x) - 2 * v i * slope U v (space x) := by
  have h0 := coordPartial_static_zero hU
  have h1 : coordPartial 1 (static U) x = coordPartial 0 U (space x) := coordPartial_static_succ hU 0
  have h2 : coordPartial 2 (static U) x = coordPartial 1 U (space x) := coordPartial_static_succ hU 1
  have h3 : coordPartial 3 (static U) x = coordPartial 2 U (space x) := coordPartial_static_succ hU 2
  simp only [linChristoffel, eta_inv, lowered, coordPartial_newtonField, Fin.sum_univ_four, speedSq, slope, Fin.sum_univ_three]
  fin_cases i <;> simp [eta, going, h0, h1, h2, h3] <;> ring

/-- **How a moving body falls.** -/
theorem moving_acceleration (hU : ContDiffAt ℝ 2 U (space x)) {γ : ℝ → ℝ → Coord 4} {t : ℝ} {v : Coord 3}
    (hγ : ∀ᶠ ε in 𝓝[≠] (0 : ℝ), ∀ k, Covariance.geodesicResidual (newtonMetric U ε) (γ ε) t k = 0)
    (hx : Tendsto (fun ε => γ ε t) (𝓝[≠] 0) (𝓝 x))
    (hv : ∀ i, Tendsto (fun ε => deriv (fun s => γ ε s i) t) (𝓝[≠] 0) (𝓝 (going v i))) (i : Fin 3) :
    Tendsto (fun ε => deriv (fun u => deriv (fun s => γ ε s i.succ) u) t / ε) (𝓝[≠] 0) (𝓝 (accel U v (space x) i)) := by
  have := geodesic_first_order eta_det_ne (contDiffAt_newtonField hU) hγ hx hv i.succ
  rwa [drift (hU.differentiableAt (by norm_num))] at this

/-- Such families of curves exist, for every velocity. -/
theorem exists_moving (U : Coord 3 → ℝ) (x : Coord 4) (v : Coord 3) :
    ∃ γ : ℝ → ℝ → Coord 4, (∀ ε k, Covariance.geodesicResidual (newtonMetric U ε) (γ ε) 0 k = 0) ∧ (∀ ε, γ ε 0 = x) ∧ ∀ ε i, deriv (fun s => γ ε s i) 0 = going v i := by
  choose γ h1 h2 h3 using fun ε => exists_geodesic_at (newtonMetric U ε) x (going v)
  exact ⟨γ, h3, h1, h2⟩

/-- **Across the motion the pull is `1 + |v|²` times the slope.** -/
theorem across (U : Coord 3 → ℝ) (y : Coord 3) {v e : Coord 3} (h : ∑ i, e i * v i = 0) : ∑ i, e i * accel U v y i = -((1 + speedSq v) * slope U e y) := by
  simp only [accel, slope, Fin.sum_univ_three] at h ⊢
  linear_combination 2 * (v 0 * coordPartial 0 U y + v 1 * coordPartial 1 U y + v 2 * coordPartial 2 U y) * h

/-- **Along the motion it is `1 − |v|²` times the slope.** -/
theorem along (U : Coord 3 → ℝ) (v y : Coord 3) : ∑ i, v i * accel U v y i = -((1 - speedSq v) * slope U v y) := by
  simp only [accel, slope, speedSq, Fin.sum_univ_three]; ring

/-- At rest: Newton's law. -/
theorem rest_once (U : Coord 3 → ℝ) (e y : Coord 3) : ∑ i, e i * accel U 0 y i = -slope U e y := by
  rw [across U y (by simp)]; simp [speedSq]

/-- **Light is pulled twice as hard as a body at rest**, across its motion, and not at all along it. -/
theorem light_twice (U : Coord 3 → ℝ) (y : Coord 3) {v e : Coord 3} (hv : speedSq v = 1) (h : ∑ i, e i * v i = 0) :
    ∑ i, e i * accel U v y i = 2 * ∑ i, e i * accel U 0 y i ∧ ∑ i, v i * accel U v y i = 0 := by
  constructor
  · rw [across U y h, rest_once, hv]; ring
  · rw [along, hv]; ring

/-! ## The whole turn -/

variable {b : ℝ}

theorem anti (hb : 0 < b) (z : ℝ) : HasDerivAt (fun z => z / (b ^ 2 * √(b ^ 2 + z ^ 2))) (1 / √(b ^ 2 + z ^ 2) ^ 3) z := by
  have p : 0 < b ^ 2 + z ^ 2 := by positivity
  have R := Real.sqrt_pos.2 p
  have sq := Real.sq_sqrt p.le
  have d : HasDerivAt (fun z => √(b ^ 2 + z ^ 2)) (z / √(b ^ 2 + z ^ 2)) z := by
    refine (((hasDerivAt_pow 2 z).const_add (b ^ 2)).sqrt p.ne').congr_deriv ?_
    push_cast; field_simp
  refine ((hasDerivAt_id' z).fun_div (d.const_mul (b ^ 2)) (by positivity)).congr_deriv ?_
  generalize √(b ^ 2 + z ^ 2) = r at R sq ⊢
  have e : 1 * (b ^ 2 * r) - z * (b ^ 2 * (z / r)) = b ^ 2 * b ^ 2 / r := by
    field_simp; linear_combination sq
  rw [e]; field_simp

theorem far (hb : 0 < b) : Tendsto (fun z => z / (b ^ 2 * √(b ^ 2 + z ^ 2))) atTop (𝓝 (1 / b ^ 2)) := by
  have l : Tendsto (fun z : ℝ => 1 / (b ^ 2 * √((b / z) ^ 2 + 1))) atTop (𝓝 (1 / (b ^ 2 * √(0 ^ 2 + 1)))) := by
    have q : Tendsto (fun z : ℝ => b / z) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
    refine tendsto_const_nhds.div (tendsto_const_nhds.mul (((q.pow 2).add_const 1).sqrt)) ?_
    norm_num; positivity
  have e0 : 1 / (b ^ 2 * √((0 : ℝ) ^ 2 + 1)) = 1 / b ^ 2 := by norm_num
  rw [e0] at l
  refine l.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with z hz
  have e : b ^ 2 + z ^ 2 = z ^ 2 * ((b / z) ^ 2 + 1) := by field_simp
  rw [e, Real.sqrt_mul (by positivity), Real.sqrt_sq hz.le]
  have : 0 < √((b / z) ^ 2 + 1) := Real.sqrt_pos.2 (by positivity)
  field_simp

/-- The sum of the pull along a straight line. -/
theorem line_sum (hb : 0 < b) : ∫ z : ℝ, 1 / √(b ^ 2 + z ^ 2) ^ 3 = 2 / b ^ 2 := by
  have h := integral_Ioi_of_hasDerivAt_of_nonneg' (a := 0) (fun z _ => anti hb z) (fun z _ => by positivity) (far hb)
  have k := integral_comp_abs (f := fun z : ℝ => 1 / √(b ^ 2 + z ^ 2) ^ 3)
  simp only [sq_abs] at k
  rw [k, h]; simp; ring

/-- The point of the straight line that passes the mass at the distance `b`, at the height `z`. -/
def line (b z : ℝ) : Coord 3 := ![b, 0, z]

theorem line_pull (hb : 0 < b) (M z : ℝ) : coordPartial 0 (pointMass M) (line b z) = M * b * (1 / √(b ^ 2 + z ^ 2) ^ 3) := by
  have h : line b z ≠ 0 := fun h => hb.ne' (by simpa [line] using congrFun h 0)
  rw [coordPartial_pointMass h]
  simp [line, radius]; ring

/-- **The turn of a body with the speed `s`**: its pull towards the mass, added up over the time, divided by the speed. -/
def turning (M b s : ℝ) : ℝ := (∫ t : ℝ, -accel (pointMass M) ![0, 0, s] (line b (s * t)) 0) / s

/-- **The whole turn** is `(2M/b)(1 + 1/s²)`. -/
theorem turn (hb : 0 < b) (M : ℝ) {s : ℝ} (hs : 0 < s) : turning M b s = 2 * M / b * (1 + 1 / s ^ 2) := by
  have e : ∀ t : ℝ, -accel (pointMass M) ![0, 0, s] (line b (s * t)) 0 = (1 + s ^ 2) * (M * b) * (1 / √(b ^ 2 + (s * t) ^ 2) ^ 3) := fun t => by
    rw [accel, line_pull hb]; simp [speedSq, Fin.sum_univ_three]; ring
  rw [turning]
  simp only [e]
  rw [integral_const_mul, Measure.integral_comp_mul_left (fun z => 1 / √(b ^ 2 + z ^ 2) ^ 3) s, line_sum hb, abs_of_pos (inv_pos.2 hs), smul_eq_mul]
  field_simp
  ring

/-- **Light turns by `4M/b`**, twice Newton's `2M/(b s²)` at `s = 1`. -/
theorem turn_light (hb : 0 < b) (M : ℝ) : turning M b 1 = 4 * M / b := by
  rw [turn hb M one_pos]; ring

end RH.NightSpace.LightPull

#print axioms RH.NightSpace.LightPull.going_rest
#print axioms RH.NightSpace.LightPull.drift
#print axioms RH.NightSpace.LightPull.moving_acceleration
#print axioms RH.NightSpace.LightPull.exists_moving
#print axioms RH.NightSpace.LightPull.across
#print axioms RH.NightSpace.LightPull.along
#print axioms RH.NightSpace.LightPull.rest_once
#print axioms RH.NightSpace.LightPull.light_twice
#print axioms RH.NightSpace.LightPull.line_sum
#print axioms RH.NightSpace.LightPull.line_pull
#print axioms RH.NightSpace.LightPull.turn
#print axioms RH.NightSpace.LightPull.turn_light
