import Vendor.Whole.Jan01.PairWaves.BeyondNewton
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The field of moving bodies, one order beyond Newton

The solution of `NewtonNext` (`BeyondNewton.lean`) for bodies on any paths.

* `farS`, `farK`: the distance from a moving point, and one over it, as numbers of time and place. `lapl_far`: `Δ(1/r) = 0` and `Δr = 2/r`. **`lapl_dist`**: so `½∂_t²r` has `∂_t²(1/r)` for its source. `dist_tt`: what it is in the velocity and the acceleration.
* `bodyU = m/r`, `bodyV = m v/r`, `bodyR = μ/r + ½m ∂_t²r`. `outflow`: the drag's outflow makes up for the change of the potential. **`body_next`**: they solve the three equations on every path, with any number `μ` of the time.
* `next_sum`: fields add. **`bodies_vacuum`**: any number of bodies, on any smooth paths: Einstein's vacuum equations hold one order beyond Newton, everywhere away from the bodies.

**What it teaches.** At this order the vacuum does not say how the bodies move, and it leaves one number free for each, `μ`. `MovedHole.lean` and `FromEinstein.lean` have what fixes it. The acceleration comes in through `½∂_t²r` only: it is the field's delay, the same forward and backward in time.
-/

set_option autoImplicit false

noncomputable section

namespace RH.PairWaves

open Filter Topology RH.GravityLaw RH.GravityLaw.Linearised RH.GravityLaw.Calculus
open scoped ContDiff

/-! ## 1. One moving point -/

/-- From the point `z` at the same time. -/
def off (z : ℝ → Coord 3) (i : Fin 3) (p : Coord 4) : ℝ := p i.succ - z (p 0) i

/-- The square of the distance from it, the distance, and one over it. -/
def far2 (z : ℝ → Coord 3) (p : Coord 4) : ℝ := off z 0 p ^ 2 + off z 1 p ^ 2 + off z 2 p ^ 2
def farS (z : ℝ → Coord 3) (p : Coord 4) : ℝ := √(far2 z p)
def farK (z : ℝ → Coord 3) (p : Coord 4) : ℝ := (√(far2 z p))⁻¹

/-- The velocity of the point, and the part of it along the line to `p`, times the distance. -/
def velC (z : ℝ → Coord 3) (i : Fin 3) (p : Coord 4) : ℝ := deriv (fun t => z t i) (p 0)
def onto (z : ℝ → Coord 3) (p : Coord 4) : ℝ := off z 0 p * velC z 0 p + off z 1 p * velC z 1 p + off z 2 p * velC z 2 p

theorem le_inf (n : ℕ) : ((n : ℕ∞) : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.2 le_top
theorem two_inf : (2 : ℕ∞ω) ≤ ∞ := le_inf 2

section point
variable {z : ℝ → Coord 3} {p : Coord 4}

theorem comp_smooth (hz : ContDiff ℝ ∞ z) (i : Fin 3) : ContDiff ℝ ∞ fun t => z t i := (contDiff_apply ℝ ℝ i).comp hz

theorem clocked_smooth {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) : ContDiff ℝ ∞ fun q : Coord 4 => g (q 0) := hg.comp (contDiff_apply ℝ ℝ 0)

theorem clocked_d {g : ℝ → ℝ} (a : Fin 4) (q : Coord 4) : coordPartial a (fun q : Coord 4 => g (q 0)) q = if a = 0 then deriv g (q 0) else 0 := coordPartial_coord_fun g a 0 q

theorem off_smooth (hz : ContDiff ℝ ∞ z) (i : Fin 3) : ContDiff ℝ ∞ (off z i) := (contDiff_apply ℝ ℝ i.succ).sub (clocked_smooth (comp_smooth hz i))

theorem far2_smooth (hz : ContDiff ℝ ∞ z) : ContDiff ℝ ∞ (far2 z) := (((off_smooth hz 0).pow 2).add ((off_smooth hz 1).pow 2)).add ((off_smooth hz 2).pow 2)

theorem velC_smooth (hz : ContDiff ℝ ∞ z) (i : Fin 3) : ContDiff ℝ ∞ (velC z i) := clocked_smooth ((contDiff_infty_iff_deriv.1 (comp_smooth hz i)).2)

theorem far2_nonneg (p : Coord 4) : 0 ≤ far2 z p := by unfold far2; positivity

theorem farS_smooth (hz : ContDiff ℝ ∞ z) (h : far2 z p ≠ 0) : ContDiffAt ℝ ∞ (farS z) p := (far2_smooth hz).contDiffAt.sqrt h

theorem farK_smooth (hz : ContDiff ℝ ∞ z) (h : far2 z p ≠ 0) : ContDiffAt ℝ ∞ (farK z) p := (farS_smooth hz h).inv (Real.sqrt_ne_zero'.2 (lt_of_le_of_ne (far2_nonneg p) (Ne.symm h)))

theorem far_open (hz : ContDiff ℝ ∞ z) (h : far2 z p ≠ 0) : ∀ᶠ q in 𝓝 p, far2 z q ≠ 0 := (far2_smooth hz).continuous.continuousAt.eventually_ne h

theorem off_d (hz : ContDiff ℝ ∞ z) (i : Fin 3) (a : Fin 4) (q : Coord 4) : coordPartial a (off z i) q = (if a = i.succ then 1 else 0) - if a = 0 then velC z i q else 0 := by
  have h1 : DifferentiableAt ℝ (fun q : Coord 4 => q i.succ) q := by fun_prop
  have h2 : DifferentiableAt ℝ (fun q : Coord 4 => z (q 0) i) q := (clocked_smooth (comp_smooth hz i)).contDiffAt.differentiableAt (by simp)
  change coordPartial a (fun q => q i.succ - z (q 0) i) q = _
  rw [coordPartial_sub h1 h2, coordPartial_coord, clocked_d (g := fun t => z t i)]; rfl

theorem far2_d (hz : ContDiff ℝ ∞ z) (a : Fin 4) (q : Coord 4) : coordPartial a (far2 z) q = 2 * (off z 0 q * coordPartial a (off z 0) q + off z 1 q * coordPartial a (off z 1) q + off z 2 q * coordPartial a (off z 2) q) := by
  have d := fun i => (off_smooth hz i).contDiffAt (x := q) |>.differentiableAt (by simp)
  have e : far2 z = fun q => off z 0 q * off z 0 q + off z 1 q * off z 1 q + off z 2 q * off z 2 q := funext fun q => by unfold far2; ring
  rw [e, coordPartial_add (((d 0).fun_mul (d 0)).fun_add ((d 1).fun_mul (d 1))) ((d 2).fun_mul (d 2)), coordPartial_add ((d 0).fun_mul (d 0)) ((d 1).fun_mul (d 1)),
    Covariance.coordPartial_mul a (d 0) (d 0), Covariance.coordPartial_mul a (d 1) (d 1), Covariance.coordPartial_mul a (d 2) (d 2)]
  ring

/-- The changes of the distance and of one over it. -/
theorem far_d (hz : ContDiff ℝ ∞ z) (h : far2 z p ≠ 0) (a : Fin 4) : coordPartial a (farS z) p = farK z p * (coordPartial a (far2 z) p / 2) ∧ coordPartial a (farK z) p = -(farK z p ^ 3 * (coordPartial a (far2 z) p / 2)) := by
  have d := (far2_smooth hz).contDiffAt (x := p) |>.differentiableAt (by simp)
  have pos : 0 < far2 z p := lt_of_le_of_ne (far2_nonneg p) (Ne.symm h)
  have s0 := (Real.sqrt_pos.2 pos).ne'
  have s1 : HasDerivAt Real.sqrt (1 / (2 * √(far2 z p))) (far2 z p) := Real.hasDerivAt_sqrt h
  have s2 := s1.fun_inv s0
  constructor
  · have := coordPartial_comp (φ := Real.sqrt) s1.differentiableAt d a
    change coordPartial a (fun q => √(far2 z q)) p = _
    rw [this, s1.deriv, farK, smul_eq_mul]; field_simp
  · have := coordPartial_comp (φ := fun x => (√x)⁻¹) s2.differentiableAt d a
    change coordPartial a (fun q => (√(far2 z q))⁻¹) p = _
    rw [this, s2.deriv, farK, smul_eq_mul]; field_simp

theorem K_sq (h : far2 z p ≠ 0) : farK z p ^ 2 * far2 z p = 1 := by
  have pos : 0 < far2 z p := lt_of_le_of_ne (far2_nonneg p) (Ne.symm h)
  rw [farK, inv_pow, Real.sq_sqrt pos.le, inv_mul_cancel₀ h]

/-- In space they change along the line, in time by the velocity along it. -/
theorem far2_half (hz : ContDiff ℝ ∞ z) (q : Coord 4) : coordPartial 1 (far2 z) q / 2 = off z 0 q ∧ coordPartial 2 (far2 z) q / 2 = off z 1 q ∧ coordPartial 3 (far2 z) q / 2 = off z 2 q ∧ coordPartial 0 (far2 z) q / 2 = -onto z q := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [far2_d hz] <;> simp only [off_d hz] <;> simp [Fin.ext_iff, onto] <;> ring

theorem space_dd (hz : ContDiff ℝ ∞ z) (h : far2 z p ≠ 0) {a : Fin 4} {i : Fin 3} (ha : a = i.succ) (e : ∀ q, coordPartial a (far2 z) q / 2 = off z i q) :
    coordPartial a (coordPartial a (farK z)) p = 3 * farK z p ^ 5 * off z i p ^ 2 - farK z p ^ 3 ∧ coordPartial a (coordPartial a (farS z)) p = farK z p - farK z p ^ 3 * off z i p ^ 2 := by
  have K := (farK_smooth hz h).differentiableAt (by simp)
  have O := (off_smooth hz i).contDiffAt (x := p) |>.differentiableAt (by simp)
  have Oa : coordPartial a (off z i) p = 1 := by rw [off_d hz, if_pos ha, if_neg (by rw [ha]; exact Fin.succ_ne_zero i), sub_zero]
  have Ka := (far_d hz h a).2; rw [e] at Ka
  constructor
  · have ev : coordPartial a (farK z) =ᶠ[𝓝 p] fun q => -1 * (farK z q * (farK z q * farK z q) * off z i q) := by
      filter_upwards [far_open hz h] with q hq; rw [(far_d hz hq a).2, e]; ring
    rw [Covariance.coordPartial_congr a ev, coordPartial_const_mul, Covariance.coordPartial_mul a (K.fun_mul (K.fun_mul K)) O, Covariance.coordPartial_mul a K (K.fun_mul K), Covariance.coordPartial_mul a K K, Ka, Oa]; ring
  · have ev : coordPartial a (farS z) =ᶠ[𝓝 p] fun q => farK z q * off z i q := by
      filter_upwards [far_open hz h] with q hq; rw [(far_d hz hq a).1, e]
    rw [Covariance.coordPartial_congr a ev, Covariance.coordPartial_mul a K O, Ka, Oa]; ring

/-- **One over the distance has no source away from the point, and the distance has twice one over it.** -/
theorem lapl_far (hz : ContDiff ℝ ∞ z) (h : far2 z p ≠ 0) : lapl (farK z) p = 0 ∧ lapl (farS z) p = 2 * farK z p := by
  have e := fun q => far2_half hz q
  obtain ⟨a1, b1⟩ := space_dd hz h (a := 1) (i := 0) rfl fun q => (e q).1
  obtain ⟨a2, b2⟩ := space_dd hz h (a := 2) (i := 1) rfl fun q => (e q).2.1
  obtain ⟨a3, b3⟩ := space_dd hz h (a := 3) (i := 2) rfl fun q => (e q).2.2.1
  have k := K_sq h; unfold far2 at k
  constructor
  · rw [lapl, a1, a2, a3]; linear_combination (3 * farK z p ^ 3) * k
  · rw [lapl, b1, b2, b3]; linear_combination (-farK z p) * k

/-- A change in time passes through the changes in space. -/
theorem lapl_time {f : Coord 4 → ℝ} (hf : ContDiffAt ℝ 3 f p) : lapl (coordPartial 0 f) p = coordPartial 0 (lapl f) p := by
  have h2 : ∀ a, ContDiffAt ℝ 2 (coordPartial a f) p := fun a => contDiffAt_coordPartial hf (by norm_num) a
  have one : ∀ a, coordPartial a (coordPartial a (coordPartial 0 f)) p = coordPartial 0 (coordPartial a (coordPartial a f)) p := fun a => by
    have ev : coordPartial a (coordPartial 0 f) =ᶠ[𝓝 p] coordPartial 0 (coordPartial a f) := by
      filter_upwards [(hf.of_le (by norm_num : (2 : ℕ∞ω) ≤ 3)).eventually (by norm_num)] with q hq using Covariance.coordPartial_comm hq a 0
    rw [Covariance.coordPartial_congr a ev, Covariance.coordPartial_comm (h2 a) a 0]
  have d : ∀ a, DifferentiableAt ℝ (coordPartial a (coordPartial a f)) p := fun a => differentiableAt_coordPartial (h2 a) a
  change _ = coordPartial 0 (fun q => coordPartial 1 (coordPartial 1 f) q + coordPartial 2 (coordPartial 2 f) q + coordPartial 3 (coordPartial 3 f) q) p
  rw [coordPartial_add ((d 1).fun_add (d 2)) (d 3), coordPartial_add (d 1) (d 2), lapl, one, one, one]

theorem lapl_mul (c : ℝ) (f : Coord 4 → ℝ) (p : Coord 4) : lapl (fun q => c * f q) p = c * lapl f p := by simp only [lapl, dd_mul]; ring

theorem lapl_congr {f g : Coord 4 → ℝ} (h : f =ᶠ[𝓝 p] g) : lapl f p = lapl g p := by
  have s : ∀ a, coordPartial a f =ᶠ[𝓝 p] coordPartial a g := fun a => coordPartial_eventuallyEq h a
  rw [lapl, lapl, Covariance.coordPartial_congr 1 (s 1), Covariance.coordPartial_congr 2 (s 2), Covariance.coordPartial_congr 3 (s 3)]

/-- **The second change in time of the distance has the second change of one over it for its source.** -/
theorem lapl_dist (hz : ContDiff ℝ ∞ z) (h : far2 z p ≠ 0) : lapl (coordPartial 0 (coordPartial 0 (farS z))) p = 2 * coordPartial 0 (coordPartial 0 (farK z)) p := by
  have S : ∀ {q}, far2 z q ≠ 0 → ContDiffAt ℝ ∞ (farS z) q := fun hq => farS_smooth hz hq
  have S0 : ContDiffAt ℝ 3 (coordPartial 0 (farS z)) p := contDiffAt_coordPartial (S h) (le_inf 4) 0
  have e1 : lapl (coordPartial 0 (farS z)) =ᶠ[𝓝 p] fun q => 2 * coordPartial 0 (farK z) q := by
    filter_upwards [(far_open hz h).eventually_nhds] with q hq
    have hq' := hq.self_of_nhds
    have e2 : lapl (farS z) =ᶠ[𝓝 q] fun q => 2 * farK z q := by filter_upwards [hq] with y hy using (lapl_far hz hy).2
    rw [lapl_time ((S hq').of_le (le_inf 3)), Covariance.coordPartial_congr 0 e2, coordPartial_const_mul]
  rw [lapl_time S0, Covariance.coordPartial_congr 0 e1, coordPartial_const_mul]
/-- The second change in time, in the velocity and the acceleration of the point. -/
theorem dist_tt (hz : ContDiff ℝ ∞ z) (h : far2 z p ≠ 0) : coordPartial 0 (coordPartial 0 (farS z)) p = farK z p * (velC z 0 p ^ 2 + velC z 1 p ^ 2 + velC z 2 p ^ 2) - farK z p ^ 3 * onto z p ^ 2 -
    farK z p * (off z 0 p * deriv (deriv fun t => z t 0) (p 0) + off z 1 p * deriv (deriv fun t => z t 1) (p 0) + off z 2 p * deriv (deriv fun t => z t 2) (p 0)) := by
  have K := (farK_smooth hz h).differentiableAt (by simp)
  have O := fun i => (off_smooth hz i).contDiffAt (x := p) |>.differentiableAt (by simp)
  have W := fun i => (velC_smooth hz i).contDiffAt (x := p) |>.differentiableAt (by simp)
  have Od : ∀ i, coordPartial 0 (off z i) p = -velC z i p := fun i => by rw [off_d hz, if_neg (Fin.succ_ne_zero i).symm, if_pos rfl, zero_sub]
  have Wd : ∀ i, coordPartial 0 (velC z i) p = deriv (deriv fun t => z t i) (p 0) := fun i => by
    have := clocked_d (g := deriv fun t => z t i) 0 p; rw [if_pos rfl] at this; exact this
  have Kd := (far_d hz h 0).2; rw [(far2_half hz p).2.2.2] at Kd
  have ev : coordPartial 0 (farS z) =ᶠ[𝓝 p] fun q => -1 * (farK z q * onto z q) := by
    filter_upwards [far_open hz h] with q hq; rw [(far_d hz hq 0).1, (far2_half hz q).2.2.2]; ring
  have dO : DifferentiableAt ℝ (onto z) p := (((O 0).fun_mul (W 0)).fun_add ((O 1).fun_mul (W 1))).fun_add ((O 2).fun_mul (W 2))
  have Oo : coordPartial 0 (onto z) p = -(velC z 0 p ^ 2 + velC z 1 p ^ 2 + velC z 2 p ^ 2) + (off z 0 p * deriv (deriv fun t => z t 0) (p 0) + off z 1 p * deriv (deriv fun t => z t 1) (p 0) + off z 2 p * deriv (deriv fun t => z t 2) (p 0)) := by
    change coordPartial 0 (fun p => off z 0 p * velC z 0 p + off z 1 p * velC z 1 p + off z 2 p * velC z 2 p) p = _
    rw [coordPartial_add (((O 0).fun_mul (W 0)).fun_add ((O 1).fun_mul (W 1))) ((O 2).fun_mul (W 2)), coordPartial_add ((O 0).fun_mul (W 0)) ((O 1).fun_mul (W 1)),
      Covariance.coordPartial_mul 0 (O 0) (W 0), Covariance.coordPartial_mul 0 (O 1) (W 1), Covariance.coordPartial_mul 0 (O 2) (W 2)]
    simp only [Od, Wd]; ring
  rw [Covariance.coordPartial_congr 0 ev, coordPartial_const_mul, Covariance.coordPartial_mul 0 K dO, Kd, Oo]; ring
end point

/-! ## 2. One body -/

/-- The field of one body of the mass `m` on the path `z`: Newton's, its drag, and the next term of its rate, with a number `μ` of the time in it that the vacuum leaves free. -/
def bodyU (m : ℝ) (z : ℝ → Coord 3) (p : Coord 4) : ℝ := m * farK z p
def velV (z : ℝ → Coord 3) (j : Fin 4) (t : ℝ) : ℝ := ![0, deriv (fun t => z t 0) t, deriv (fun t => z t 1) t, deriv (fun t => z t 2) t] j
def bodyV (m : ℝ) (z : ℝ → Coord 3) (j : Fin 4) (p : Coord 4) : ℝ := m * (velV z j (p 0) * farK z p)
def bodyR (m : ℝ) (μ : ℝ → ℝ) (z : ℝ → Coord 3) (p : Coord 4) : ℝ := μ (p 0) * farK z p + m / 2 * coordPartial 0 (coordPartial 0 (farS z)) p

section body
variable {m : ℝ} {μ : ℝ → ℝ} {z : ℝ → Coord 3} {p : Coord 4}

theorem velV_smooth (hz : ContDiff ℝ ∞ z) (j : Fin 4) : ContDiff ℝ ∞ (velV z j) := by
  have := fun i => (contDiff_infty_iff_deriv.1 (comp_smooth hz i)).2
  fin_cases j
  · exact contDiff_const
  · exact this 0
  · exact this 1
  · exact this 2

theorem body_smooth (hz : ContDiff ℝ ∞ z) (hμ : ContDiff ℝ ∞ μ) (h : far2 z p ≠ 0) : ContDiffAt ℝ ∞ (bodyU m z) p ∧ ContDiffAt ℝ ∞ (bodyR m μ z) p ∧ ∀ j, ContDiffAt ℝ ∞ (bodyV m z j) p := by
  have K := farK_smooth hz h
  have S := farS_smooth hz h
  have S0 : ContDiffAt ℝ ∞ (coordPartial 0 (farS z)) p := contDiffAt_coordPartial S (by simp) 0
  have S00 : ContDiffAt ℝ ∞ (coordPartial 0 (coordPartial 0 (farS z))) p := contDiffAt_coordPartial S0 (by simp) 0
  exact ⟨contDiffAt_const.mul K, ((clocked_smooth hμ).contDiffAt.mul K).add (contDiffAt_const.mul S00), fun j => contDiffAt_const.mul ((clocked_smooth (velV_smooth hz j)).contDiffAt.mul K)⟩

/-- A number of the time alone stands outside a change in space. -/
theorem clocked_mul {g : ℝ → ℝ} {f : Coord 4 → ℝ} (hg : ContDiff ℝ ∞ g) {q : Coord 4} (hf : DifferentiableAt ℝ f q) {a : Fin 4} (ha : a ≠ 0) : coordPartial a (fun q => g (q 0) * f q) q = g (q 0) * coordPartial a f q := by
  rw [Covariance.coordPartial_mul a ((clocked_smooth hg).contDiffAt.differentiableAt (by simp)) hf, clocked_d, if_neg ha, zero_mul, zero_add]

theorem lapl_clocked {g : ℝ → ℝ} {f : Coord 4 → ℝ} (hg : ContDiff ℝ ∞ g) (hf : ContDiffAt ℝ 2 f p) : lapl (fun q => g (q 0) * f q) p = g (p 0) * lapl f p := by
  have one : ∀ a : Fin 4, a ≠ 0 → coordPartial a (coordPartial a fun q => g (q 0) * f q) p = g (p 0) * coordPartial a (coordPartial a f) p := fun a ha => by
    have ev : coordPartial a (fun q => g (q 0) * f q) =ᶠ[𝓝 p] fun q => g (q 0) * coordPartial a f q := by
      filter_upwards [near2 hf] with q hq using clocked_mul hg (hq.differentiableAt (by norm_num)) ha
    rw [Covariance.coordPartial_congr a ev, clocked_mul hg (differentiableAt_coordPartial hf a) ha]
  rw [lapl, lapl, one 1 (by decide), one 2 (by decide), one 3 (by decide)]; ring

theorem ne123 : (1 : Fin 4) ≠ 0 ∧ (2 : Fin 4) ≠ 0 ∧ (3 : Fin 4) ≠ 0 := by decide

/-- The drag's outflow in space makes up for the change of the potential in time. -/
theorem outflow (hz : ContDiff ℝ ∞ z) (h : far2 z p ≠ 0) : coordPartial 1 (bodyV m z 1) p + coordPartial 2 (bodyV m z 2) p + coordPartial 3 (bodyV m z 3) p = -(m * coordPartial 0 (farK z) p) := by
  have K := (farK_smooth hz h).differentiableAt (by simp)
  obtain ⟨n1, n2, n3⟩ := ne123
  have one : ∀ j a : Fin 4, a ≠ 0 → coordPartial a (bodyV m z j) p = m * (velV z j (p 0) * coordPartial a (farK z) p) := fun j a ha => by
    change coordPartial a (fun q => m * (velV z j (q 0) * farK z q)) p = _
    rw [coordPartial_const_mul, clocked_mul (velV_smooth hz j) K ha]
  have e := far2_half hz p
  rw [one 1 1 n1, one 2 2 n2, one 3 3 n3, (far_d hz h 1).2, (far_d hz h 2).2, (far_d hz h 3).2, (far_d hz h 0).2, e.1, e.2.1, e.2.2.1, e.2.2.2]
  simp only [velV, onto, velC]; simp; ring

/-- **The field of one body solves the three equations**, on every path and with every `μ`. -/
theorem body_next (hz : ContDiff ℝ ∞ z) (hμ : ContDiff ℝ ∞ μ) (h : far2 z p ≠ 0) : NewtonNext (bodyU m z) (bodyR m μ z) (bodyV m z) p := by
  have K := farK_smooth hz h
  have K2 : ContDiffAt ℝ 2 (farK z) p := K.of_le two_inf
  have V2 : ∀ j, ContDiffAt ℝ 2 (bodyV m z j) p := fun j => ((body_smooth (m := m) (μ := μ) hz hμ h).2.2 j).of_le two_inf
  have D : ∀ j a, DifferentiableAt ℝ (coordPartial a (bodyV m z j)) p := fun j a => differentiableAt_coordPartial (V2 j) a
  have ev : (fun q => coordPartial 1 (bodyV m z 1) q + coordPartial 2 (bodyV m z 2) q + coordPartial 3 (bodyV m z 3) q) =ᶠ[𝓝 p] fun q => -m * coordPartial 0 (farK z) q := by
    filter_upwards [far_open hz h] with q hq; rw [outflow hz hq]; ring
  have sum : ∀ a, coordPartial a (coordPartial 1 (bodyV m z 1)) p + coordPartial a (coordPartial 2 (bodyV m z 2)) p + coordPartial a (coordPartial 3 (bodyV m z 3)) p = -m * coordPartial a (coordPartial 0 (farK z)) p := fun a => by
    rw [← coordPartial_add (D 1 1) (D 2 2), ← coordPartial_add ((D 1 1).fun_add (D 2 2)) (D 3 3), Covariance.coordPartial_congr a ev, coordPartial_const_mul]
  have UU : ∀ a b, coordPartial a (coordPartial b (bodyU m z)) p = m * coordPartial a (coordPartial b (farK z)) p := fun a b => dd_mul m (farK z) a b p
  refine ⟨?_, fun j _ => ?_, ?_⟩
  · change lapl (fun q => m * farK z q) p = 0; rw [lapl_mul, (lapl_far hz h).1, mul_zero]
  · rw [sum, UU]; change lapl (fun q => m * (velV z j (q 0) * farK z q)) p = _
    rw [lapl_mul, lapl_clocked (velV_smooth hz j) K2, (lapl_far hz h).1]; ring
  · rw [sum, UU]
    have S := farS_smooth hz h
    have S00 : ContDiffAt ℝ 2 (coordPartial 0 (coordPartial 0 (farS z))) p := contDiffAt_coordPartial (contDiffAt_coordPartial S (by simp : (∞ : ℕ∞ω) + 1 ≤ ∞) 0) (le_inf 3) 0
    have a2 : ContDiffAt ℝ 2 (fun q => μ (q 0) * farK z q) p := ((clocked_smooth hμ).contDiffAt.of_le two_inf).mul K2
    have b2 : ContDiffAt ℝ 2 (fun q => m / 2 * coordPartial 0 (coordPartial 0 (farS z)) q) p := contDiffAt_const.mul S00
    have add : lapl (bodyR m μ z) p = lapl (fun q => μ (q 0) * farK z q) p + lapl (fun q => m / 2 * coordPartial 0 (coordPartial 0 (farS z)) q) p := by
      have one : ∀ a, coordPartial a (coordPartial a (bodyR m μ z)) p = coordPartial a (coordPartial a fun q => μ (q 0) * farK z q) p + coordPartial a (coordPartial a fun q => m / 2 * coordPartial 0 (coordPartial 0 (farS z)) q) p := fun a => by
        have ev : coordPartial a (bodyR m μ z) =ᶠ[𝓝 p] fun q => coordPartial a (fun q => μ (q 0) * farK z q) q + coordPartial a (fun q => m / 2 * coordPartial 0 (coordPartial 0 (farS z)) q) q := by
          filter_upwards [near2 a2, near2 b2] with q x y using coordPartial_add (x.differentiableAt (by norm_num)) (y.differentiableAt (by norm_num)) a
        rw [Covariance.coordPartial_congr a ev, coordPartial_add (differentiableAt_coordPartial a2 a) (differentiableAt_coordPartial b2 a)]
      rw [lapl, lapl, lapl, one, one, one]; ring
    rw [add, lapl_clocked hμ K2, lapl_mul, lapl_dist hz h, (lapl_far hz h).1]; ring
end body

/-! ## 3. Several bodies -/

section many
variable {κ : Type*} [Fintype κ] {p : Coord 4}

theorem dd_sum {f : κ → Coord 4 → ℝ} (hf : ∀ k, ContDiffAt ℝ 2 (f k) p) (x y : Fin 4) : coordPartial x (coordPartial y fun q => ∑ k, f k q) p = ∑ k, coordPartial x (coordPartial y (f k)) p := by
  have ev : (coordPartial y fun q => ∑ k, f k q) =ᶠ[𝓝 p] fun q => ∑ k, coordPartial y (f k) q := by
    filter_upwards [eventually_all.2 fun k => near2 (hf k)] with q hq using coordPartial_sum Finset.univ (fun k _ => (hq k).differentiableAt (by norm_num)) y
  rw [Covariance.coordPartial_congr x ev, coordPartial_sum Finset.univ fun k _ => differentiableAt_coordPartial (hf k) y]

/-- **The fields of several bodies add.** -/
theorem next_sum {U ψ : κ → Coord 4 → ℝ} {V : κ → Fin 4 → Coord 4 → ℝ} (hU : ∀ k, ContDiffAt ℝ 2 (U k) p) (hψ : ∀ k, ContDiffAt ℝ 2 (ψ k) p) (hV : ∀ k a, ContDiffAt ℝ 2 (V k a) p) (h : ∀ k, NewtonNext (U k) (ψ k) (V k) p) :
    NewtonNext (fun q => ∑ k, U k q) (fun q => ∑ k, ψ k q) (fun j q => ∑ k, V k j q) p := by
  have l : ∀ {f : κ → Coord 4 → ℝ}, (∀ k, ContDiffAt ℝ 2 (f k) p) → lapl (fun q => ∑ k, f k q) p = ∑ k, lapl (f k) p := fun hf => by
    simp only [lapl, dd_sum hf, Finset.sum_add_distrib]
  refine ⟨?_, fun j hj => ?_, ?_⟩
  · rw [l hU, Finset.sum_eq_zero fun k _ => (h k).pull]
  · rw [l fun k => hV k j, Finset.sum_congr rfl fun k _ => (h k).drag j hj]
    simp only [dd_sum hU, dd_sum fun k => hV k _, Finset.sum_add_distrib]
  · rw [l hψ, Finset.sum_congr rfl fun k _ => (h k).rate]
    simp only [dd_sum hU, dd_sum fun k => hV k _, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]

/-- The field of the bodies `κ`. -/
def fieldU (m : κ → ℝ) (z : κ → ℝ → Coord 3) (p : Coord 4) : ℝ := ∑ k, bodyU (m k) (z k) p
def fieldV (m : κ → ℝ) (z : κ → ℝ → Coord 3) (j : Fin 4) (p : Coord 4) : ℝ := ∑ k, bodyV (m k) (z k) j p
def fieldR (m : κ → ℝ) (μ : κ → ℝ → ℝ) (z : κ → ℝ → Coord 3) (p : Coord 4) : ℝ := ∑ k, bodyR (m k) (μ k) (z k) p

/-- **Any number of bodies on any paths have a field that solves Einstein's vacuum equations one order beyond Newton**, everywhere away from the bodies. -/
theorem bodies_vacuum (m : κ → ℝ) {μ : κ → ℝ → ℝ} {z : κ → ℝ → Coord 3} (hz : ∀ k, ContDiff ℝ ∞ (z k)) (hμ : ∀ k, ContDiff ℝ ∞ (μ k)) (h : ∀ k, far2 (z k) p ≠ 0) : VacuumNext (slowMetric (fieldU m z) (fieldR m μ z) (fieldV m z)) (spotAt p) := by
  have le := two_inf
  have b := fun k => body_smooth (m := m k) (hz k) (hμ k) (h k)
  have hU := fun k => (b k).1.of_le le
  have hψ := fun k => (b k).2.1.of_le le
  have hV := fun k j => ((b k).2.2 j).of_le le
  exact (beyond_newton (ContDiffAt.sum fun k _ => hU k) (ContDiffAt.sum fun k _ => hψ k) fun j => ContDiffAt.sum fun k _ => hV k j).2 (next_sum hU hψ hV fun k => body_next (hz k) (hμ k) (h k))
end many

end RH.PairWaves

end

#print axioms RH.PairWaves.lapl_far
#print axioms RH.PairWaves.lapl_dist
#print axioms RH.PairWaves.dist_tt
#print axioms RH.PairWaves.body_next
#print axioms RH.PairWaves.bodies_vacuum
