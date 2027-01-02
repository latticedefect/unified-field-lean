import Vendor.Whole.Jan01.PairWaves.NearEvent
import Vendor.Whole.Jan01.PairWaves.Momentum
import Vendor.Whole.Jan01.PairWaves.BodyField
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# A body with a field of its own falls freely, because Einstein's equations hold outside it

Tom, 2027-01-02: "Derive it". `FromEinstein.lean` puts in that a body moves as a light one does in the field of the others, with its own field left out. Here that is a theorem.

* `SmallBody g h z m`: a body of the mass `m` on the path `z`, in coordinates of one who falls freely where it is. `g` is the metric of all the others, `h` the field of the body to the first order in its mass. Off the path, `h` on top of `g` changes the Ricci tensor by nothing at that order; `h` is of the size of mass over distance; and up to what grows less as the body is neared, its first changes are those of `2m/r` and the drag `−4m v/r`.
* `flux`: the flow of `1/r` through a shell is `4π`. `own_mom`: so the momentum of that field is `16π m v`.
* **`body_balance`**: in a shell of the size `σ τ`, for the time `τ`, the velocity stays below a number times `(σ + τ + τ/σ) τ`.
* **`body_falls`**: so the body has no acceleration in these coordinates. First `τ → 0`, then `σ → 0`.
* **`body_geodesic`**: in all coordinates its path is a geodesic of the metric of the others.

`BodyAtRest.lean` has a `SmallBody`, so the conditions can hold. `OwnFieldLaw.lean` takes the theorem to the action of two bodies.

**What it teaches.** In Einstein's theory the law of motion is no law of its own: the field equations outside a body say how it moves, whatever it is made of, and a hole falls as a stone does. The acceleration is held by a pinch of two limits. Near the body its own field is large, but there is little room; far from it there is room, and the field of the others comes in. A shell in between sees neither.

**Put in.** The field of the body to the first order in its mass, with the metric of the others exact. That the field is at most mass over distance: so no spin and no shape, which fall off faster and are larger near the body. One mass `m` for all times near the event.
**What it is not.** The pull of a body's own field on itself at the next order in its mass: the loss to waves (`Reaction.lean`) is such a pull.
**Triviality check.** That the motion follows from the field equations is Einstein and Grommer's of 1927 and Einstein, Infeld and Hoffmann's of 1938; for a body that shrinks, with its field to the first order, it is Gralla and Wald's of 2008. The way is near to theirs. Here the time is short too and not only the shell small, so no solution of the whole past is asked for.
-/

set_option autoImplicit false

noncomputable section

namespace RH.PairWaves

open Filter Topology MeasureTheory Set RH.GravityLaw RH.GravityLaw.Calculus RH.GravityLaw.Linearised
open scoped ContDiff

/-! ## 1. A small body -/

/-- **The field of a body of the mass `m` on the path `z`**, to the first order in `m`: `2m/r` in every direction and the drag `−4m v/r`. -/
def ownField (m : ℝ) (z : ℝ → Coord 3) (a b : Fin 4) (q : Coord 4) : ℝ := partA (bodyU m z) a b q + partB (bodyV m z) a b q

/-- **A small body with a field of its own, in the coordinates of one who falls freely where it is.** `g` is the metric of all the others. `h` is the field of the body, to the first order in its mass: outside the body the vacuum equations go on to hold with it; it is at most of the size of mass over distance, and its changes of that over the distance once and twice more;
and up to what does not grow as the body is neared its first changes are those of `ownField`. Nothing is said of the body itself: it may be a hole. -/
structure SmallBody (g h : MetricField 4) (z : ℝ → Coord 3) (m : ℝ) : Prop where
  normal : NormalAt g
  path : ContDiff ℝ ∞ z
  here : z 0 = 0
  rest : ∀ i, deriv (fun t => z t i) 0 = 0
  symm : ∀ q, (h q).IsSymm
  near : ∃ C r₀ : ℝ, 0 < r₀ ∧ ∀ q : Coord 4, ‖q‖ < r₀ → far2 z q ≠ 0 → (∀ a b, ContDiffAt ℝ ∞ (fun p => h p a b) q) ∧
    (∀ k j, HasDerivAt (fun s : ℝ => ricci (fun p => g p + s • h p) k j q) 0 0) ∧
    (∀ a b, |h q a b| ≤ C * farK z q) ∧ (∀ c a b, |coordPartial c (fun p => h p a b) q| ≤ C * farK z q ^ 2) ∧ (∀ c d a b, |coordPartial c (coordPartial d fun p => h p a b) q| ≤ C * farK z q ^ 3) ∧
    ∀ c a b, |coordPartial c (fun p => h p a b - ownField m z a b p) q| ≤ C * (1 + q 0 ^ 2 * farK z q) * farK z q

/-! ## 2. Sizes -/

theorem far_radius (z : ℝ → Coord 3) (q : Coord 4) : far2 z q = dist2 (space q - z (q 0)) ∧ farK z q = (radius (space q - z (q 0)))⁻¹ := by
  have e : far2 z q = dist2 (space q - z (q 0)) := rfl
  exact ⟨e, by rw [farK, e]; rfl⟩

theorem far_ne {z : ℝ → Coord 3} {q : Coord 4} (h : space q ≠ z (q 0)) : far2 z q ≠ 0 := by
  rw [(far_radius z q).1]
  have h' := sub_ne_zero.2 h
  intro e
  have : radius (space q - z (q 0)) = 0 := by rw [← sq_eq_zero_iff, dist2_radius, e]
  have n := radius_eq_norm (space q - z (q 0))
  rw [this] at n
  exact h' (congrArg WithLp.ofLp (norm_eq_zero.1 n.symm))

/-- Far from the path in the norm of the coordinates, one over the distance is small. -/
theorem farK_le {z : ℝ → Coord 3} {q : Coord 4} {ρ : ℝ} (hρ : 0 < ρ) (h1 : ρ ≤ ‖space q‖) (h2 : ‖z (q 0)‖ ≤ 2 / 5 * ρ) : space q ≠ z (q 0) ∧ 0 < farK z q ∧ farK z q ≤ 2 / ρ := by
  have d : 3 / 5 * ρ ≤ ‖space q - z (q 0)‖ := by have := norm_sub_norm_le (space q) (z (q 0)); linarith
  have p : 0 < ‖space q - z (q 0)‖ := by linarith
  have ne : space q ≠ z (q 0) := sub_ne_zero.1 (norm_pos_iff.1 p)
  refine ⟨ne, ?_, ?_⟩
  · have := far_ne ne; rw [farK]; exact inv_pos.2 (Real.sqrt_pos.2 (lt_of_le_of_ne (far2_nonneg q) this.symm))
  · rw [(far_radius z q).2]
    refine (inv_radius_le _).trans ?_
    rw [inv_le_comm₀ p (by positivity), inv_div]; linarith

/-- A sum over places at one time is at most its size times the room. -/
theorem slice_le {f : Coord 4 → ℝ} {t c R : ℝ} (c0 : 0 ≤ c) (R0 : 0 ≤ R) (h : ∀ y, |f (ev t y)| ≤ c) (h0 : ∀ y, R < ‖y‖ → f (ev t y) = 0) : |slice f t| ≤ c * (2 * R) ^ 3 := by
  have e : slice f t = ∫ y in Metric.closedBall (0 : Coord 3) R, f (ev t y) := by
    rw [slice, setIntegral_eq_integral_of_forall_compl_eq_zero]
    intro y hy; exact h0 y (by rw [mem_closedBall_zero_iff, not_le] at hy; exact hy)
  have v : volume (Metric.closedBall (0 : Coord 3) R) = ENNReal.ofReal ((2 * R) ^ 3) := by rw [Real.volume_pi_closedBall _ R0]; simp
  rw [e]
  have := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Metric.closedBall (0 : Coord 3) R) (f := fun y => f (ev t y)) (C := c) (by rw [v]; exact ENNReal.ofReal_lt_top) fun y _ => h y
  rw [Real.norm_eq_abs, Measure.real, v, ENNReal.toReal_ofReal (by positivity)] at this
  exact this

/-! ## 3. Cutoffs -/

/-- A smooth number that is 1 within the distance 1 and 0 beyond 2. -/
def hat3 : ContDiffBump (0 : Coord 3) := ⟨1, 2, one_pos, one_lt_two⟩
def hat1 : ContDiffBump (0 : ℝ) := ⟨2, 3, two_pos, by norm_num⟩

/-- The same for the distance `ρ`, as a number of time and place. -/
def lid (ρ : ℝ) (q : Coord 4) : ℝ := hat3 (ρ⁻¹ • space q)

theorem lid_smooth (ρ : ℝ) : ContDiff ℝ ∞ (lid ρ) := hat3.contDiff.comp (by have := space.contDiff (n := ∞); fun_prop : ContDiff ℝ ∞ fun q : Coord 4 => ρ⁻¹ • space q)

theorem lid_in {ρ : ℝ} (hρ : 0 < ρ) {q : Coord 4} (h : ‖space q‖ ≤ ρ) : lid ρ q = 1 := hat3.one_of_mem_closedBall (by
  rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg hρ.le]; show _ ≤ (1 : ℝ)
  rw [inv_mul_le_iff₀ hρ]; linarith)

theorem lid_out {ρ : ℝ} (hρ : 0 < ρ) {q : Coord 4} (h : 2 * ρ ≤ ‖space q‖) : lid ρ q = 0 := hat3.zero_of_le_dist (by
  rw [dist_zero_right, norm_smul, norm_inv, Real.norm_of_nonneg hρ.le]; show (2 : ℝ) ≤ _
  rw [le_inv_mul_iff₀ hρ]; linarith)

theorem space_cont : Continuous fun q : Coord 4 => ‖space q‖ := space.continuous.norm

/-- Its slope is nought but between `ρ` and `2ρ`. -/
theorem lid_d_zero {ρ : ℝ} (hρ : 0 < ρ) {q : Coord 4} (h : ‖space q‖ < ρ ∨ 2 * ρ < ‖space q‖) (a : Fin 4) : coordPartial a (lid ρ) q = 0 := by
  rcases h with h | h
  · have e : lid ρ =ᶠ[𝓝 q] fun _ => 1 := by filter_upwards [space_cont.continuousAt.eventually (gt_mem_nhds h)] with y hy using lid_in hρ hy.le
    rw [Covariance.coordPartial_congr a e, coordPartial_const]
  · have e : lid ρ =ᶠ[𝓝 q] fun _ => 0 := by filter_upwards [space_cont.continuousAt.eventually (lt_mem_nhds h)] with y hy using lid_out hρ hy.le
    rw [Covariance.coordPartial_congr a e, coordPartial_const]

theorem space_d (ρ : ℝ) (q : Coord 4) : HasFDerivAt (fun q : Coord 4 => ρ⁻¹ • space q) (ρ⁻¹ • space) q := (space.hasFDerivAt (x := q)).const_smul ρ⁻¹

/-- And is at most a number over `ρ`. -/
theorem lid_d_le : ∃ B : ℝ, 0 ≤ B ∧ ∀ ρ : ℝ, 0 < ρ → ∀ (a : Fin 4) (q : Coord 4), |coordPartial a (lid ρ) q| ≤ B / ρ := by
  have c : Continuous (fderiv ℝ (hat3 : Coord 3 → ℝ)) := (hat3.contDiff (n := 1)).continuous_fderiv one_ne_zero
  obtain ⟨B, hB⟩ := (hat3.hasCompactSupport.fderiv (𝕜 := ℝ)).exists_bound_of_continuous c
  refine ⟨|B| * ‖space‖, by positivity, fun ρ hρ a q => ?_⟩
  have h1 : HasFDerivAt (lid ρ) ((fderiv ℝ (hat3 : Coord 3 → ℝ) (ρ⁻¹ • space q)).comp (ρ⁻¹ • space)) q := ((hat3.contDiff (n := 1)).differentiable one_ne_zero _).hasFDerivAt.comp q (space_d ρ q)
  rw [coordPartial, h1.fderiv]
  have s : ‖(Pi.single a 1 : Coord 4)‖ = 1 := by rw [Pi.norm_single]; simp
  have n1 := ContinuousLinearMap.le_opNorm ((fderiv ℝ (hat3 : Coord 3 → ℝ) (ρ⁻¹ • space q)).comp (ρ⁻¹ • space)) (Pi.single a 1)
  have n2 := ContinuousLinearMap.opNorm_comp_le (fderiv ℝ (hat3 : Coord 3 → ℝ) (ρ⁻¹ • space q)) (ρ⁻¹ • space)
  rw [s, mul_one, Real.norm_eq_abs] at n1
  rw [norm_smul, norm_inv, Real.norm_of_nonneg hρ.le] at n2
  refine (n1.trans n2).trans ?_
  refine (mul_le_mul_of_nonneg_right ((hB _).trans (le_abs_self B)) (by positivity)).trans (le_of_eq (by ring))

theorem lid_still (ρ : ℝ) (q : Coord 4) : coordPartial 0 (lid ρ) q = 0 := by
  have h1 : HasFDerivAt (lid ρ) ((fderiv ℝ (hat3 : Coord 3 → ℝ) (ρ⁻¹ • space q)).comp (ρ⁻¹ • space)) q := ((hat3.contDiff (n := 1)).differentiable one_ne_zero _).hasFDerivAt.comp q (space_d ρ q)
  have z : space (Pi.single 0 1 : Coord 4) = 0 := by funext i; rw [space_apply]; simp
  rw [coordPartial, h1.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.smul_apply, z, smul_zero, map_zero]

theorem lid_src {ρ : ℝ} (hρ : 0 < ρ) : Src (lid ρ) := ⟨lid_smooth ρ, 2 * ρ, fun q hq => by by_contra c; push Not at c; exact hq (lid_out hρ c.le)⟩

/-- The ring round the body in which its field is looked at, for a short time. -/
def annul (ρ τ : ℝ) (q : Coord 4) : ℝ := hat1 (τ⁻¹ * q 0) * (lid (3 * ρ) q * (1 - lid (9 / 20 * ρ) q))

theorem annul_smooth (ρ τ : ℝ) : ContDiff ℝ ∞ (annul ρ τ) := (hat1.contDiff.comp (by fun_prop : ContDiff ℝ ∞ fun q : Coord 4 => τ⁻¹ * q 0)).mul ((lid_smooth _).mul (contDiff_const.sub (lid_smooth _)))

theorem annul_zero {ρ τ : ℝ} (hρ : 0 < ρ) (hτ : 0 < τ) {q : Coord 4} (h : annul ρ τ q ≠ 0) : |q 0| ≤ 3 * τ ∧ 9 / 20 * ρ ≤ ‖space q‖ ∧ ‖space q‖ ≤ 6 * ρ := by
  refine ⟨?_, ?_, ?_⟩ <;> by_contra c <;> push Not at c <;> refine h ?_
  · have : hat1 (τ⁻¹ * q 0) = 0 := hat1.zero_of_le_dist (by
      rw [dist_zero_right, norm_mul, norm_inv, Real.norm_of_nonneg hτ.le, Real.norm_eq_abs]; show (3 : ℝ) ≤ _
      rw [le_inv_mul_iff₀ hτ]; linarith)
    rw [annul, this, zero_mul]
  · rw [annul, lid_in (by positivity : 0 < 9 / 20 * ρ) c.le]; simp
  · rw [annul, lid_out (by positivity : 0 < 3 * ρ) (by linarith)]; simp

theorem annul_one {ρ τ : ℝ} (hρ : 0 < ρ) (hτ : 0 < τ) {q : Coord 4} (h0 : |q 0| < 2 * τ) (h1 : 9 / 10 * ρ < ‖space q‖) (h2 : ‖space q‖ < 3 * ρ) : annul ρ τ =ᶠ[𝓝 q] fun _ => 1 := by
  have c0 : Continuous fun q : Coord 4 => |q 0| := by fun_prop
  filter_upwards [c0.continuousAt.eventually (gt_mem_nhds h0), space_cont.continuousAt.eventually (lt_mem_nhds h1), space_cont.continuousAt.eventually (gt_mem_nhds h2)] with y a b c
  have : hat1 (τ⁻¹ * y 0) = 1 := hat1.one_of_mem_closedBall (by
    rw [mem_closedBall_zero_iff, norm_mul, norm_inv, Real.norm_of_nonneg hτ.le, Real.norm_eq_abs]; show _ ≤ (2 : ℝ)
    rw [inv_mul_le_iff₀ hτ]; linarith)
  rw [annul, this, lid_in (by positivity : 0 < 3 * ρ) c.le, lid_out (by positivity : 0 < 9 / 20 * ρ) (by linarith)]; norm_num

/-- A field, looked at in the ring. -/
theorem annul_src {ρ τ : ℝ} (hρ : 0 < ρ) (hτ : 0 < τ) {f : Coord 4 → ℝ} (hf : ∀ q : Coord 4, |q 0| ≤ 3 * τ → 9 / 20 * ρ ≤ ‖space q‖ → ‖space q‖ ≤ 6 * ρ → ContDiffAt ℝ ∞ f q) : Src fun q => annul ρ τ q * f q := by
  refine ⟨contDiff_iff_contDiffAt.2 fun q => ?_, 6 * ρ, fun q hq => (annul_zero hρ hτ (left_ne_zero_of_mul hq)).2.2⟩
  by_cases h : |q 0| ≤ 3 * τ ∧ 9 / 20 * ρ ≤ ‖space q‖ ∧ ‖space q‖ ≤ 6 * ρ
  · exact (annul_smooth ρ τ).contDiffAt.mul (hf q h.1 h.2.1 h.2.2)
  · have c0 : Continuous fun q : Coord 4 => |q 0| := by fun_prop
    have cl : IsClosed {q : Coord 4 | |q 0| ≤ 3 * τ ∧ 9 / 20 * ρ ≤ ‖space q‖ ∧ ‖space q‖ ≤ 6 * ρ} :=
      (isClosed_le c0 continuous_const).inter ((isClosed_le continuous_const space_cont).inter (isClosed_le space_cont continuous_const))
    have e : (fun q => annul ρ τ q * f q) =ᶠ[𝓝 q] fun _ => 0 := by
      filter_upwards [cl.isOpen_compl.mem_nhds h] with y hy
      have : annul ρ τ y = 0 := by by_contra n; exact hy (annul_zero hρ hτ n)
      rw [this, zero_mul]
    exact contDiffAt_const.congr_of_eventuallyEq e

/-! ## 4. The momentum of `ownField` is `16π m v` -/

/-- The field of a place that is held, from its source (`ret_wave`). -/
theorem ret_box {F : Coord 4 → ℝ} (hF : Src F) (p : Coord 4) : Ret (box F) p = -(4 * Real.pi * F p) := by
  rw [← ret_wave hF p]
  have h : ∀ c, coordPartial c (coordPartial c (Ret F)) p = Ret (coordPartial c (coordPartial c F)) p := fun c => by
    rw [show coordPartial c (Ret F) = Ret (coordPartial c F) from funext fun q => ret_d hF c q, ret_d (hF.d c)]
  symm
  show ∑ c, sg c * coordPartial c (coordPartial c (Ret F)) p = Ret (fun q => ∑ c, sg c * coordPartial c (coordPartial c F) q) p
  rw [ret_sum Finset.univ sg fun c _ => (hF.d c).d c]
  exact Finset.sum_congr rfl fun c _ => by rw [h]

theorem lid_dd (ρ : ℝ) (i : Fin 3) (s t : ℝ) (y : Coord 3) : coordPartial i.succ (coordPartial i.succ (lid ρ)) (ev s y) = coordPartial i.succ (coordPartial i.succ (lid ρ)) (ev t y) := by
  have sh : ∀ (F : Coord 4 → ℝ) (v : Coord 4) (a : Fin 4) (q : Coord 4), coordPartial a (fun q => F (q + v)) q = coordPartial a F (q + v) := fun F v a q => by rw [coordPartial, coordPartial, fderiv_comp_add_right]
  have v0 : space ((s - t) • (Pi.single 0 1 : Coord 4)) = 0 := by funext i; rw [space_apply]; simp
  have e : (fun q => lid ρ (q + (s - t) • Pi.single 0 1)) = lid ρ := funext fun q => by rw [lid, map_add, v0, add_zero]; rfl
  have e1 : (fun q => coordPartial i.succ (lid ρ) (q + (s - t) • Pi.single 0 1)) = coordPartial i.succ (lid ρ) := funext fun q => by rw [← sh, e]
  have p : ev s y = ev t y + (s - t) • Pi.single 0 1 := by rw [← ev_shift]; congr 1; ring
  rw [p, ← sh, e1]

/-- **The flow of `1/r` through the lid is `4π`**, wherever the point is inside. -/
theorem flux {z : ℝ → Coord 3} (hz : ContDiff ℝ ∞ z) {ρ τ t : ℝ} (hρ : 0 < ρ) (hτ : 0 < τ) (ht : |t| < 2 * τ) (hp : ∀ s, |s| ≤ 3 * τ → ‖z s‖ ≤ 2 / 5 * ρ) (inside : ‖z t‖ ≤ 2 / 5 * ρ) :
    slice (fun q => coordPartial 1 (lid ρ) q * coordPartial 1 (fun q => annul ρ τ q * farK z q) q + coordPartial 2 (lid ρ) q * coordPartial 2 (fun q => annul ρ τ q * farK z q) q + coordPartial 3 (lid ρ) q * coordPartial 3 (fun q => annul ρ τ q * farK z q) q) t = 4 * Real.pi := by
  have K : Src fun q => annul ρ τ q * farK z q := annul_src hρ hτ fun q h0 h1 _ => farK_smooth hz (far_ne fun e => by
    have := hp (q 0) h0; rw [← e] at this; linarith)
  have L := lid_smooth ρ
  have dL : ∀ a, ContDiff ℝ ∞ (coordPartial a (lid ρ)) := fun a => (L.fderiv_right (by simp)).clm_apply contDiff_const
  have ddL : ∀ a b, ContDiff ℝ ∞ (coordPartial a (coordPartial b (lid ρ))) := fun a b => ((dL b).fderiv_right (by simp)).clm_apply contDiff_const
  have P : ∀ a, Src fun q => coordPartial a (lid ρ) q * coordPartial a (fun q => annul ρ τ q * farK z q) q := fun a => (K.d a).mul (dL a)
  have Q : ∀ a, Src fun q => coordPartial a (coordPartial a (lid ρ)) q * (annul ρ τ q * farK z q) := fun a => K.mul (ddL a a)
  have parts : ∀ i : Fin 3, slice (fun q => coordPartial i.succ (lid ρ) q * coordPartial i.succ (fun q => annul ρ τ q * farK z q) q) t = -slice (fun q => coordPartial i.succ (coordPartial i.succ (lid ρ)) q * (annul ρ τ q * farK z q)) t := fun i => slice_parts K (dL i.succ) i t
  have p1 := parts 0; have p2 := parts 1; have p3 := parts 2
  simp only [show (0 : Fin 3).succ = 1 from rfl, show (1 : Fin 3).succ = 2 from rfl, show (2 : Fin 3).succ = 3 from rfl] at p1 p2 p3
  rw [slice_add ((P 1).add (P 2)) (P 3), slice_add (P 1) (P 2), p1, p2, p3]
  have B := ret_box (lid_src hρ) (ev t (z t))
  rw [lid_in hρ (by rw [space_ev]; linarith), mul_one, ret_at] at B
  have e : (∫ y : Coord 3, (radius (z t - y))⁻¹ * box (lid ρ) (ev (t - radius (z t - y)) y)) = slice (fun q => coordPartial 1 (coordPartial 1 (lid ρ)) q * (annul ρ τ q * farK z q) + coordPartial 2 (coordPartial 2 (lid ρ)) q * (annul ρ τ q * farK z q) + coordPartial 3 (coordPartial 3 (lid ρ)) q * (annul ρ τ q * farK z q)) t := by
    refine integral_congr_ae (.of_forall fun y => ?_)
    have t00 : ∀ q, coordPartial 0 (coordPartial 0 (lid ρ)) q = 0 := fun q => by rw [show coordPartial 0 (lid ρ) = fun _ => 0 from funext (lid_still ρ)]; exact coordPartial_const _ _ _
    simp only [box_eq, Fin.sum_univ_three, t00, sub_zero, fun i => lid_dd ρ i (t - radius (z t - y)) t y]
    simp only [show (0 : Fin 3).succ = 1 from rfl, show (1 : Fin 3).succ = 2 from rfl, show (2 : Fin 3).succ = 3 from rfl]
    by_cases hy : ‖y‖ < ρ ∨ 2 * ρ < ‖y‖
    · have zz : ∀ a, coordPartial a (coordPartial a (lid ρ)) (ev t y) = 0 := fun a => by
        have hy' : ‖space (ev t y)‖ < ρ ∨ 2 * ρ < ‖space (ev t y)‖ := by rwa [space_ev]
        have e : coordPartial a (lid ρ) =ᶠ[𝓝 (ev t y)] fun _ => 0 := by
          rcases hy' with h | h
          · filter_upwards [space_cont.continuousAt.eventually (gt_mem_nhds h)] with w hw using lid_d_zero hρ (.inl hw) a
          · filter_upwards [space_cont.continuousAt.eventually (lt_mem_nhds h)] with w hw using lid_d_zero hρ (.inr hw) a
        rw [Covariance.coordPartial_congr a e, coordPartial_const]
      rw [zz 1, zz 2, zz 3]; ring
    · push Not at hy
      have w1 : annul ρ τ (ev t y) = 1 := (annul_one hρ hτ (by rw [ev_zero]; exact ht) (by rw [space_ev]; linarith [hy.1]) (by rw [space_ev]; linarith [hy.2])).self_of_nhds
      have rk : farK z (ev t y) = (radius (z t - y))⁻¹ := by
        rw [(far_radius z _).2, space_ev, ev_zero]; congr 1; unfold radius; congr 1; simp only [Pi.sub_apply]; ring
      rw [w1, rk]; ring
  rw [e, slice_add ((Q 1).add (Q 2)) (Q 3), slice_add (Q 1) (Q 2)] at B
  linarith

/-- The density of momentum of `ownField`, off the path: `4m v_i` times the slope of `1/r`. -/
theorem own_mom {m : ℝ} {z : ℝ → Coord 3} (hz : ContDiff ℝ ∞ z) {q : Coord 4} (h : far2 z q ≠ 0) {i j : Fin 4} (hi : i ≠ 0) (hj : j ≠ 0) : mom0 i j (fun x a b => coordPartial x (ownField m z a b) q) = 4 * m * velV z i (q 0) * coordPartial j (farK z) q := by
  have K := (farK_smooth hz h).differentiableAt (by simp)
  have U : ∀ x, coordPartial x (fun q => 2 * bodyU m z q) q = 2 * (m * coordPartial x (farK z) q) := fun x => by
    change coordPartial x (fun q => 2 * (m * farK z q)) q = _
    rw [coordPartial_const_mul, coordPartial_const_mul]
  have V : ∀ c x, x ≠ 0 → coordPartial x (fun q => -(4 * bodyV m z c q)) q = -(4 * (m * (velV z c (q 0) * coordPartial x (farK z) q))) := fun c x hx => by
    rw [show (fun q => -(4 * bodyV m z c q)) = fun q => -4 * (m * (velV z c (q 0) * farK z q)) from funext fun q => by rw [show bodyV m z c q = m * (velV z c (q 0) * farK z q) from rfl]; ring]
    rw [coordPartial_const_mul, coordPartial_const_mul, clocked_mul (velV_smooth hz c) K hx]; ring
  have A : ∀ a b, ownField m z a b = if a = b then (fun q => 2 * bodyU m z q) else if a = 0 then fun q => -(4 * bodyV m z b q) else if b = 0 then fun q => -(4 * bodyV m z a q) else fun _ => 0 := fun a b => by
    funext q; unfold ownField partA partB
    by_cases e : a = b
    · subst e; by_cases e0 : a = 0 <;> simp [e0]
    · by_cases e0 : a = 0
      · subst e0; simp [e, Ne.symm e]
      · by_cases e1 : b = 0 <;> simp [e, e0, e1]
  have out := outflow (m := m) hz h
  have V' : ∀ c x, x ≠ 0 → coordPartial x (bodyV m z c) q = m * (velV z c (q 0) * coordPartial x (farK z) q) := fun c x hx => by
    change coordPartial x (fun q => m * (velV z c (q 0) * farK z q)) q = _
    rw [coordPartial_const_mul, clocked_mul (velV_smooth hz c) K hx]
  rw [V' 1 1 (by decide), V' 2 2 (by decide), V' 3 3 (by decide)] at out
  have z0 : ∀ x, coordPartial x (fun _ : Coord 4 => (0 : ℝ)) q = 0 := fun x => coordPartial_const _ _ _
  fin_cases i <;> fin_cases j <;> first | exact absurd rfl hi | exact absurd rfl hj | skip
  all_goals
    simp only [mom0, barS, spur, A]
    simp [U, V, z0]
    first | linear_combination (-4) * out | ring

/-! ## 5. The balance of the momentum round a small body -/

/-- A path that starts at rest at the event stays near it. -/
theorem path_small {z : ℝ → Coord 3} (hz : ContDiff ℝ ∞ z) (h0 : z 0 = 0) (h1 : ∀ i, deriv (fun t => z t i) 0 = 0) : ∃ K δ : ℝ, 0 ≤ K ∧ 0 < δ ∧ ∀ t, |t| < δ → ‖z t‖ ≤ K * t ^ 2 := by
  have d : Differentiable ℝ z := hz.differentiable (by simp)
  have d0 : deriv z 0 = 0 := by funext i; rw [deriv_pi fun i => differentiableAt_pi.1 (d 0) i]; exact h1 i
  have c : ContDiffAt ℝ 1 (deriv z) 0 := ((contDiff_infty_iff_deriv.1 hz).2.contDiffAt).of_le (le_inf 1)
  obtain ⟨K, t, ht, hK⟩ := c.exists_lipschitzOnWith
  obtain ⟨δ, δ0, hδ⟩ := Metric.mem_nhds_iff.1 ht
  refine ⟨K, δ, K.2, δ0, fun s hs => ?_⟩
  have m := (convex_closedBall (0 : ℝ) |s|).norm_image_sub_le_of_norm_deriv_le (f := z) (C := K * |s|) (x := 0) (y := s) (fun y _ => d y) (fun y hy => by
    have hy' : |y| ≤ |s| := by simpa using hy
    have := hK.dist_le_mul y (hδ (by simpa using hy'.trans_lt hs)) 0 (mem_of_mem_nhds ht)
    rw [d0, dist_zero_right, dist_zero_right, Real.norm_eq_abs] at this
    exact this.trans (mul_le_mul_of_nonneg_left hy' K.2)) (Metric.mem_closedBall_self (abs_nonneg _)) (by simp)
  rw [h0, sub_zero, sub_zero, Real.norm_eq_abs, mul_assoc, ← sq, sq_abs] at m
  exact m

/-- The field of the body, in the ring. -/
def ringField (h : MetricField 4) (ρ τ : ℝ) : MetricField 4 := fun q => Matrix.of fun a b => annul ρ τ q * h q a b

section balance
variable {g h : MetricField 4} {z : ℝ → Coord 3} {m : ℝ}

/-- **What the momentum round a small body can do in a short time**: in a ring of the size `σ τ`, for the time `τ`. -/
theorem body_balance (b : SmallBody g h z m) : ∃ C : ℝ, 0 ≤ C ∧ ∀ σ : ℝ, 0 < σ → σ ≤ 1 → ∃ τ₀ : ℝ, 0 < τ₀ ∧ ∀ τ : ℝ, 0 < τ → τ ≤ τ₀ → ∀ i : Fin 3, 16 * Real.pi * |m * deriv (fun t => z t i) τ| ≤ C * (σ + τ + τ / σ) * τ := by
  obtain ⟨Cn, rn, Cn1, rn0, rn1, N⟩ := normal_sized b.normal
  obtain ⟨Ch, rh, rh0, M⟩ := b.near
  obtain ⟨K, δ, K0, δ0, Z⟩ := path_small b.path b.here b.rest
  obtain ⟨B, B0, hB⟩ := lid_d_le
  choose L L0 hL using fun i j => (mom0_linear i j).bound
  obtain ⟨S, hS⟩ : ∃ S, S = ∑ i, ∑ j, L i j := ⟨_, rfl⟩
  have LS : ∀ i j, L i j ≤ S := fun i j => by
    rw [hS]; exact (Finset.single_le_sum (f := fun j => L i j) (fun j _ => L0 i j) (Finset.mem_univ j)).trans (Finset.single_le_sum (f := fun i => ∑ j, L i j) (fun i _ => Finset.sum_nonneg fun j _ => L0 i j) (Finset.mem_univ i))
  have S0 : 0 ≤ S := (L0 0 0).trans (LS 0 0)
  obtain ⟨A, hA⟩ : ∃ A, A = |Ch| := ⟨_, rfl⟩
  have A0 : 0 ≤ A := by rw [hA]; exact abs_nonneg _
  obtain ⟨P, hP⟩ : ∃ P, P = 70000 * Cn ^ 5 * A := ⟨_, rfl⟩
  have P0 : 0 ≤ P := by rw [hP]; positivity
  refine ⟨48384 * (B * P) + 1536 * (B * S * A), by positivity, fun σ σ0 σ1 => ?_⟩
  obtain ⟨r, hr⟩ : ∃ r, r = min rn rh := ⟨_, rfl⟩
  have r0 : 0 < r := by rw [hr]; exact lt_min rn0 rh0
  refine ⟨min (min (δ / 4) (r / 7)) (σ / (90 * (K + 1))), by positivity, fun τ τ0 hτ i => ?_⟩
  have h1 : 4 * τ ≤ δ := by have := hτ.trans ((min_le_left _ _).trans (min_le_left _ _)); linarith
  have h2 : 7 * τ ≤ r := by have := hτ.trans ((min_le_left _ _).trans (min_le_right _ _)); linarith
  have h3 : 90 * (K + 1) * τ ≤ σ := by have := hτ.trans (min_le_right _ _); rw [le_div_iff₀ (by positivity)] at this; linarith
  have rle : r ≤ 1 := by rw [hr]; exact (min_le_left _ _).trans rn1
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = σ * τ := ⟨_, rfl⟩
  have ρ0 : 0 < ρ := by rw [hρ]; positivity
  have ρτ : ρ ≤ τ := by rw [hρ]; nlinarith
  have path : ∀ s, |s| ≤ 3 * τ → ‖z s‖ ≤ 1 / 10 * ρ := fun s hs => by
    refine (Z s (by linarith)).trans ?_
    have s2 : s ^ 2 ≤ (3 * τ) ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hs 2
    have := mul_le_mul_of_nonneg_left s2 K0
    have k : K * (3 * τ) ^ 2 ≤ (K + 1) * τ * 9 * τ := by nlinarith
    have k2 : (K + 1) * τ * 9 * τ ≤ 1 / 10 * σ * τ := by nlinarith
    rw [hρ]; linarith
  -- what is known in the ring
  have nq : ∀ q : Coord 4, |q 0| ≤ 3 * τ → ‖space q‖ ≤ 6 * ρ → ‖q‖ < r := fun q a c => by
    have : ‖q‖ ≤ 6 * τ := (pi_norm_le_iff_of_nonneg (by positivity)).2 fun k => by
      refine Fin.cases ?_ (fun j => ?_) k
      · rw [Real.norm_eq_abs]; linarith
      · have := norm_le_pi_norm (space q) j; rw [space_apply] at this; linarith
    linarith
  have off' : ∀ q : Coord 4, |q 0| ≤ 3 * τ → 9 / 20 * ρ ≤ ‖space q‖ → space q ≠ z (q 0) := fun q a c => (farK_le (by positivity) c ((path _ a).trans (by linarith))).1
  have info := fun q a c d => M q ((nq q a d).trans_le (by rw [hr]; exact min_le_right _ _)) (far_ne (off' q a c))
  have hz := b.path
  have held : Held (ringField h ρ τ) := ⟨fun a c => annul_src ρ0 τ0 fun q e f k => (info q e f k).1 a c, fun q a c => by show annul ρ τ q * h q a c = annul ρ τ q * h q c a; rw [(b.symm q).apply c a]⟩
  have rs : Src fun q => annul ρ τ q * farK z q := annul_src ρ0 τ0 fun q e f _ => farK_smooth hz (far_ne (off' q e f))
  have i0 : i.succ ≠ 0 := Fin.succ_ne_zero i
  have vi : ∀ t, velV z i.succ t = deriv (fun t => z t i) t := fun t => by fin_cases i <;> rfl
  have dF : ∀ a, ContDiff ℝ ∞ (coordPartial a (lid ρ)) := fun a => ((lid_smooth ρ).fderiv_right (by simp)).clm_apply contDiff_const
  have Bρ : 0 ≤ B / ρ := by positivity
  -- at a place of the shell
  have shell : ∀ t, |t| ≤ τ → ∀ y : Coord 3, ρ ≤ ‖y‖ → ‖y‖ ≤ 2 * ρ → annul ρ τ =ᶠ[𝓝 (ev t y)] fun _ => 1 := fun t ht y a c =>
    annul_one ρ0 τ0 (by rw [ev_zero]; linarith) (by rw [space_ev]; linarith) (by rw [space_ev]; linarith)
  have same : ∀ t, |t| ≤ τ → ∀ y : Coord 3, ρ ≤ ‖y‖ → ‖y‖ ≤ 2 * ρ → ∀ a c, (fun q => ringField h ρ τ q a c) =ᶠ[𝓝 (ev t y)] fun q => h q a c := fun t ht y e f a c => by
    filter_upwards [shell t ht y e f] with q hq; show annul ρ τ q * h q a c = _; rw [hq, one_mul]
  have Kb : ∀ t, |t| ≤ τ → ∀ y : Coord 3, ρ ≤ ‖y‖ → 0 < farK z (ev t y) ∧ farK z (ev t y) ≤ 2 / ρ := fun t ht y a =>
    (farK_le ρ0 (q := ev t y) (by rw [space_ev]; exact a) (by rw [ev_zero]; exact (path t (by linarith)).trans (by linarith))).2
  have inf' : ∀ t, |t| ≤ τ → ∀ y : Coord 3, ρ ≤ ‖y‖ → ‖y‖ ≤ 2 * ρ → _ := fun t ht y a c => info (ev t y) (by rw [ev_zero]; linarith) (by rw [space_ev]; linarith) (by rw [space_ev]; linarith)
  have out : ∀ t (y : Coord 3), ¬(ρ ≤ ‖y‖ ∧ ‖y‖ ≤ 2 * ρ) → ∀ a, coordPartial a (lid ρ) (ev t y) = 0 := fun t y n a => lid_d_zero ρ0 (by
    rw [space_ev]; by_contra c; push Not at c; exact n c) a
  -- the push
  have push : ∀ t, |t| ≤ τ → |slice (pushed (lid ρ) (ringField h ρ τ) i.succ) t| ≤ 48384 * (B * P) * (τ / σ) := fun t ht => by
    obtain ⟨Q, hQ⟩ : ∃ Q, Q = P * (32 * τ ^ 2 / ρ ^ 3 + 8 * τ / ρ ^ 2 + 2 / ρ) := ⟨_, rfl⟩
    have Q0 : 0 ≤ Q := by rw [hQ]; positivity
    have R : ∀ y : Coord 3, ρ ≤ ‖y‖ → ‖y‖ ≤ 2 * ρ → ∀ k j, |linRicci (eta 4) (ringField h ρ τ) k j (ev t y)| ≤ Q := fun y a c k j => by
      obtain ⟨s, v, z0, z1, z2, -⟩ := inf' t ht y a c
      have e : linRicci (eta 4) (ringField h ρ τ) k j (ev t y) = linRicci (eta 4) h k j (ev t y) := by
        have dd : ∀ x w a' c', coordPartial x (coordPartial w fun q => ringField h ρ τ q a' c') (ev t y) = coordPartial x (coordPartial w fun q => h q a' c') (ev t y) := fun x w a' c' =>
          Covariance.coordPartial_congr x (coordPartial_eventuallyEq (same t ht y a c a' c') w)
        simp only [linRicci, dd]
      have qn : ‖ev t y‖ ≤ 2 * τ := (pi_norm_le_iff_of_nonneg (by positivity)).2 fun k => by
        refine Fin.cases ?_ (fun j => ?_) k
        · rw [ev_zero, Real.norm_eq_abs]; linarith
        · rw [ev_succ]; exact (norm_le_pi_norm y j).trans (by linarith)
      obtain ⟨n1, n2, n3, n4, n5, n6⟩ := N (ev t y) (by have := min_le_left rn rh; rw [← hr] at this; linarith)
      obtain ⟨k0, k1⟩ := Kb t ht y a
      have up : ∀ n : ℕ, Ch * farK z (ev t y) ^ n ≤ A * (2 / ρ) ^ n := fun n => mul_le_mul (by rw [hA]; exact le_abs_self _) (pow_le_pow_left₀ k0.le k1 n) (by positivity) A0
      have sz : Sized g h (ev t y) Cn (2 * τ) (A * (2 / ρ)) (A * (2 / ρ) ^ 2) (A * (2 / ρ) ^ 3) := by
        refine ⟨Cn1, by positivity, by linarith, by positivity, by positivity, by positivity, n3, fun a c => (n4 a c).trans ?_, fun c a d => (n5 c a d).trans (mul_le_mul_of_nonneg_left qn (by linarith)), n6, fun a c => (z0 a c).trans ?_, fun c a d => (z1 c a d).trans (up 2), fun c d a e => (z2 c d a e).trans (up 3)⟩
        · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) qn 2) (by linarith)
        · simpa using up 1
      have l := lin_small sz n1 n2 (fun a c => (s a c).of_le two_top) b.symm k j (v k j)
      rw [e]; refine l.trans (le_of_eq ?_)
      rw [hQ, hP]; field_simp; ring
    have bd : ∀ y : Coord 3, |pushed (lid ρ) (ringField h ρ τ) i.succ (ev t y)| ≤ 18 * (B / ρ * Q) := fun y => by
      by_cases hy : ρ ≤ ‖y‖ ∧ ‖y‖ ≤ 2 * ρ
      · have E : ∀ j, |2 * einS (fun k j => linRicci (eta 4) (ringField h ρ τ) k j (ev t y)) i.succ j| ≤ 6 * Q := fun j => by
          have r' := fun k j => abs_le.1 (R y hy.1 hy.2 k j)
          unfold einS spur
          split_ifs <;> rw [abs_le] <;> constructor <;> linarith [(r' i.succ j).1, (r' i.succ j).2, (r' 0 0).1, (r' 0 0).2, (r' 1 1).1, (r' 1 1).2, (r' 2 2).1, (r' 2 2).2, (r' 3 3).1, (r' 3 3).2]
        have T := fun j => bmul (hB ρ ρ0 j (ev t y)) (E j)
        unfold pushed
        exact (badd (badd (T 1) (T 2)) (T 3)).trans (le_of_eq (by ring))
      · unfold pushed; rw [out t y hy, out t y hy, out t y hy]; simp; positivity
    have sl := slice_le (by positivity) (by positivity : 0 ≤ 2 * ρ) bd fun y hy => by
      have n : ¬(ρ ≤ ‖y‖ ∧ ‖y‖ ≤ 2 * ρ) := fun c => absurd hy (not_lt.2 c.2)
      unfold pushed; rw [out t y n, out t y n, out t y n]; ring
    refine sl.trans ?_
    have e1 : 18 * (B / ρ * Q) * (2 * (2 * ρ)) ^ 3 = 1152 * (B * P) * (32 * (τ / σ) + 8 * τ + 2 * ρ) := by rw [hQ, hρ]; field_simp; ring
    have e2 : τ ≤ τ / σ := by rw [le_div_iff₀ σ0]; nlinarith
    rw [e1]
    have := mul_le_mul_of_nonneg_left (by linarith : 32 * (τ / σ) + 8 * τ + 2 * ρ ≤ 42 * (τ / σ)) (by positivity : 0 ≤ 1152 * (B * P))
    linarith
  -- the momentum
  have mom : ∀ t, |t| ≤ τ → |slice (inside (lid ρ) (ringField h ρ τ) i.succ) t - 16 * Real.pi * (m * deriv (fun t => z t i) t)| ≤ 384 * (B * S * A) * (ρ + 2 * τ ^ 2) := fun t ht => by
    obtain ⟨c, hc⟩ : ∃ c, c = 4 * m * velV z i.succ t := ⟨_, rfl⟩
    have fl := flux hz ρ0 τ0 (t := t) (by linarith) (fun s hs => (path s hs).trans (by linarith)) ((path t (by linarith)).trans (by linarith))
    obtain ⟨W, hW⟩ : ∃ W : Coord 4 → ℝ, W = fun q => coordPartial 1 (lid ρ) q * coordPartial 1 (fun q => annul ρ τ q * farK z q) q + coordPartial 2 (lid ρ) q * coordPartial 2 (fun q => annul ρ τ q * farK z q) q + coordPartial 3 (lid ρ) q * coordPartial 3 (fun q => annul ρ τ q * farK z q) q := ⟨_, rfl⟩
    rw [← hW] at fl
    have Ws : Src W := by rw [hW]; exact (((rs.d 1).mul (dF 1)).add ((rs.d 2).mul (dF 2))).add ((rs.d 3).mul (dF 3))
    have Is := inside_src held (lid_smooth ρ) i.succ
    have split : slice (inside (lid ρ) (ringField h ρ τ) i.succ) t - 16 * Real.pi * (m * deriv (fun t => z t i) t) = slice (fun q => inside (lid ρ) (ringField h ρ τ) i.succ q + -c * W q) t := by
      rw [slice_add Is (Ws.smul (-c)), slice_mul, fl, hc, vi]; ring
    rw [split]
    obtain ⟨X, hX⟩ : ∃ X, X = A * (1 + τ ^ 2 * (2 / ρ)) * (2 / ρ) := ⟨_, rfl⟩
    have X0 : 0 ≤ X := by rw [hX]; positivity
    have bd : ∀ y : Coord 3, |inside (lid ρ) (ringField h ρ τ) i.succ (ev t y) + -c * W (ev t y)| ≤ 3 * (B / ρ * (S * X)) := fun y => by
      by_cases hy : ρ ≤ ‖y‖ ∧ ‖y‖ ≤ 2 * ρ
      · obtain ⟨s, -, -, -, -, z3⟩ := inf' t ht y hy.1 hy.2
        have fn := far_ne (off' (ev t y) (by rw [ev_zero]; linarith) (by rw [space_ev]; linarith [hy.1]))
        obtain ⟨k0, k1⟩ := Kb t ht y hy.1
        have jo : jetOf (ringField h ρ τ) (ev t y) = fun x a c => coordPartial x (fun q => h q a c) (ev t y) := funext fun x => funext fun a => funext fun c => Covariance.coordPartial_congr x (same t ht y hy.1 hy.2 a c)
        have od : ∀ a c, DifferentiableAt ℝ (ownField m z a c) (ev t y) := fun a c => by
          have u := (body_smooth (m := m) (μ := fun _ => 0) hz contDiff_const fn)
          have := u.1.differentiableAt (by simp); have v := fun j => (u.2.2 j).differentiableAt (by simp)
          have v1 := v a; have v2 := v c
          unfold ownField partA partB; split_ifs <;> fun_prop
        have je : (fun x a c => coordPartial x (fun q => h q a c) (ev t y) : Jet1) - (fun x a c => coordPartial x (ownField m z a c) (ev t y)) = fun x a c => coordPartial x (fun q => h q a c - ownField m z a c q) (ev t y) := by
          funext x a c'; simp only [Pi.sub_apply]; rw [coordPartial_sub ((s a c').differentiableAt (by simp)) (od a c')]
        have rb : ∀ x a c, |coordPartial x (fun q => h q a c - ownField m z a c q) (ev t y)| ≤ X := fun x a c => by
          refine (z3 x a c).trans ?_
          rw [ev_zero, hX]
          have t2 : t ^ 2 ≤ τ ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) ht 2
          have p : 1 + t ^ 2 * farK z (ev t y) ≤ 1 + τ ^ 2 * (2 / ρ) := by have := mul_le_mul t2 k1 k0.le (sq_nonneg _); linarith
          refine mul_le_mul (mul_le_mul (by rw [hA]; exact le_abs_self _) p (by positivity) A0) k1 k0.le (by positivity)
        have rw1 : ∀ j, j ≠ 0 → mom0 i.succ j (jetOf (ringField h ρ τ) (ev t y)) - c * coordPartial j (fun q => annul ρ τ q * farK z q) (ev t y) = mom0 i.succ j (fun x a c => coordPartial x (fun q => h q a c - ownField m z a c q) (ev t y)) := fun j hj => by
          have re : (fun q => annul ρ τ q * farK z q) =ᶠ[𝓝 (ev t y)] farK z := by filter_upwards [shell t ht y hy.1 hy.2] with q hq; rw [hq, one_mul]
          rw [← je, (mom0_linear i.succ j).sub, jo, own_mom hz fn i0 hj, Covariance.coordPartial_congr j re, ev_zero, hc]
        have T := fun j (hj : j ≠ 0) => bmul (hB ρ ρ0 j (ev t y)) (((hL i.succ j _ X X0 rb).trans (mul_le_mul_of_nonneg_right (LS i.succ j) X0)))
        have e : inside (lid ρ) (ringField h ρ τ) i.succ (ev t y) + -c * W (ev t y) = coordPartial 1 (lid ρ) (ev t y) * mom0 i.succ 1 (fun x a c => coordPartial x (fun q => h q a c - ownField m z a c q) (ev t y)) +
            coordPartial 2 (lid ρ) (ev t y) * mom0 i.succ 2 (fun x a c => coordPartial x (fun q => h q a c - ownField m z a c q) (ev t y)) + coordPartial 3 (lid ρ) (ev t y) * mom0 i.succ 3 (fun x a c => coordPartial x (fun q => h q a c - ownField m z a c q) (ev t y)) := by
          rw [← rw1 1 (by decide), ← rw1 2 (by decide), ← rw1 3 (by decide), hW, inside]; ring
        rw [e]
        exact (badd (badd (T 1 (by decide)) (T 2 (by decide))) (T 3 (by decide))).trans (le_of_eq (by ring))
      · have e : inside (lid ρ) (ringField h ρ τ) i.succ (ev t y) + -c * W (ev t y) = 0 := by simp only [hW, inside, out t y hy]; ring
        rw [e, abs_zero]; positivity
    have sl := slice_le (f := fun q => inside (lid ρ) (ringField h ρ τ) i.succ q + -c * W q) (by positivity) (by positivity : 0 ≤ 2 * ρ) bd fun y hy => by
      have n : ¬(ρ ≤ ‖y‖ ∧ ‖y‖ ≤ 2 * ρ) := fun c => absurd hy (not_lt.2 c.2)
      simp only [hW, inside]; rw [out t y n, out t y n, out t y n]; ring
    refine sl.trans (le_of_eq ?_)
    rw [hX]; field_simp; ring
  -- together
  have mv := norm_image_sub_le_of_norm_deriv_le_segment' (f := slice (inside (lid ρ) (ringField h ρ τ) i.succ)) (a := 0) (b := τ) (C := 48384 * (B * P) * (τ / σ))
    (fun x _ => (inside_change held (lid_smooth ρ) (lid_still ρ) i0 x).hasDerivWithinAt) (fun x hx => by rw [Real.norm_eq_abs]; exact push x (by rw [abs_of_nonneg hx.1]; exact hx.2.le)) τ (right_mem_Icc.2 τ0.le)
  rw [Real.norm_eq_abs, sub_zero] at mv
  have m1 := abs_le.1 (mom τ (by rw [abs_of_pos τ0]))
  have m0 := abs_le.1 (mom 0 (by rw [abs_zero]; exact τ0.le))
  rw [b.rest i, mul_zero, mul_zero, sub_zero] at m0
  have mv' := abs_le.1 mv
  have key : 16 * Real.pi * |m * deriv (fun t => z t i) τ| = |16 * Real.pi * (m * deriv (fun t => z t i) τ)| := by rw [abs_mul (16 * Real.pi), abs_of_pos (by positivity : 0 < 16 * Real.pi)]
  rw [key, abs_le]
  have BP : 0 ≤ B * P := by positivity
  have BS : 0 ≤ B * S * A := by positivity
  have tt : 0 ≤ τ / σ := by positivity
  have fin : 48384 * (B * P) * (τ / σ) * τ + 2 * (384 * (B * S * A) * (ρ + 2 * τ ^ 2)) ≤ (48384 * (B * P) + 1536 * (B * S * A)) * (σ + τ + τ / σ) * τ := by
    have e : (48384 * (B * P) + 1536 * (B * S * A)) * (σ + τ + τ / σ) * τ - (48384 * (B * P) * (τ / σ) * τ + 2 * (384 * (B * S * A) * (ρ + 2 * τ ^ 2))) =
        48384 * (B * P) * ((σ + τ) * τ) + B * S * A * (768 * σ * τ + 1536 * (τ / σ) * τ) := by rw [hρ]; ring
    have : 0 ≤ 48384 * (B * P) * ((σ + τ) * τ) + B * S * A * (768 * σ * τ + 1536 * (τ / σ) * τ) := by positivity
    linarith
  constructor <;> linarith [m1.1, m1.2, m0.1, m0.2, mv'.1, mv'.2]

/-- **A small body with a field of its own falls freely.** Outside it Einstein's vacuum equations hold, to the first order in its mass; then in the coordinates of one who falls freely where it is, it has no acceleration. -/
theorem body_falls (b : SmallBody g h z m) (hm : m ≠ 0) (i : Fin 3) : deriv (deriv fun t => z t i) 0 = 0 := by
  obtain ⟨C, C0, H⟩ := body_balance b
  obtain ⟨a, ha⟩ : ∃ a, a = deriv (deriv fun t => z t i) 0 := ⟨_, rfl⟩
  have sm : ContDiff ℝ ∞ (deriv fun t => z t i) := (contDiff_infty_iff_deriv.1 (comp_smooth b.path i)).2
  have d : HasDerivAt (deriv fun t => z t i) a 0 := by rw [ha]; exact (sm.differentiable (by simp) 0).hasDerivAt
  have sl : Tendsto (fun τ : ℝ => τ⁻¹ * deriv (fun t => z t i) τ) (𝓝[>] 0) (𝓝 a) := by
    have sub : Ioi (0 : ℝ) ⊆ {0}ᶜ := fun x hx => ne_of_gt hx
    have := (hasDerivAt_iff_tendsto_slope_zero.1 d).mono_left (nhdsWithin_mono _ sub)
    simpa [b.rest i] using this
  have pm : 0 < 16 * Real.pi * |m| := by positivity
  have each : ∀ σ : ℝ, 0 < σ → σ ≤ 1 → 16 * Real.pi * |m| * |a| ≤ C * σ := fun σ σ0 σ1 => by
    obtain ⟨τ₀, h0, hτ⟩ := H σ σ0 σ1
    have l1 : Tendsto (fun τ : ℝ => 16 * Real.pi * |m| * |τ⁻¹ * deriv (fun t => z t i) τ|) (𝓝[>] 0) (𝓝 (16 * Real.pi * |m| * |a|)) := sl.abs.const_mul _
    have c2 : ContinuousAt (fun τ : ℝ => C * (σ + τ + τ / σ)) 0 := by fun_prop
    have l2 : Tendsto (fun τ : ℝ => C * (σ + τ + τ / σ)) (𝓝[>] 0) (𝓝 (C * σ)) := by have := c2.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0)); simpa using this
    refine le_of_tendsto_of_tendsto l1 l2 ?_
    filter_upwards [Ioc_mem_nhdsGT h0] with τ hh
    have := hτ τ hh.1 hh.2 i
    have t0 : 0 < τ := hh.1
    have e : 16 * Real.pi * |m| * |τ⁻¹ * deriv (fun t => z t i) τ| = 16 * Real.pi * |m * deriv (fun t => z t i) τ| / τ := by rw [abs_mul, abs_mul, abs_inv, abs_of_pos t0]; field_simp
    rw [e, div_le_iff₀ t0]; exact this
  have : 16 * Real.pi * |m| * |a| ≤ 0 := by
    refine le_of_forall_pos_le_add fun e he => ?_
    obtain ⟨σ, hσ⟩ : ∃ σ, σ = min 1 (e / (C + 1)) := ⟨_, rfl⟩
    have σ0 : 0 < σ := by rw [hσ]; positivity
    have h1 := each σ σ0 (by rw [hσ]; exact min_le_left _ _)
    have h2 : σ ≤ e / (C + 1) := by rw [hσ]; exact min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h2
    nlinarith
  rw [← ha]
  have : |a| ≤ 0 := by by_contra c; push Not at c; have := mul_pos pm c; linarith
  exact abs_nonpos_iff.1 this

/-! ## 6. In all coordinates -/

/-- The path of the body in space and time. -/
def worldline (z : ℝ → Coord 3) (t : ℝ) : Coord 4 := ev t (z t)

theorem worldline_smooth (hz : ContDiff ℝ ∞ z) : ContDiff ℝ ∞ (worldline z) := (contDiff_id.smul contDiff_const).add (inc.contDiff.comp hz)

/-- **Its path is a geodesic of the metric of the others**, there and in every coordinates: `φ` is any change to the coordinates of one who falls freely at the event. -/
theorem body_geodesic {G h : MetricField 4} {φ : Coord 4 → Coord 4} {U V : Set (Coord 4)} (hφ : Covariance.IsLocalChange φ U V) (hG : Covariance.IsMetricOn G V) (h0 : (0 : Coord 4) ∈ U) (b : SmallBody (pullback φ G) h z m) (hm : m ≠ 0) :
    Covariance.geodesicResidual G (fun t => φ (worldline z t)) 0 = 0 := by
  have w0 : worldline z 0 = 0 := by rw [worldline, b.here]; simp [ev]
  have ws := worldline_smooth b.path
  rw [Covariance.geodesicResidual_pullback hφ hG (ws.contDiffAt.of_le two_top) (by rw [w0]; exact h0)]
  have r : Covariance.geodesicResidual (pullback φ G) (worldline z) 0 = 0 := by
    funext k
    have ch : ∀ k i j, christoffel (pullback φ G) k i j (worldline z 0) = 0 := fun k i j => by rw [w0, christoffel]; simp [b.normal.still]
    have acc : deriv (fun u => deriv (fun v => worldline z v k) u) 0 = 0 := by
      refine Fin.cases ?_ (fun i => ?_) k
      · have : (fun v => worldline z v 0) = fun v => v := funext fun v => ev_zero v (z v)
        rw [this]; simp
      · have : (fun v => worldline z v i.succ) = fun v => z v i := funext fun v => ev_succ v (z v) i
        rw [this]; exact body_falls b hm i
    simp only [Covariance.geodesicResidual, ch, zero_mul, Finset.sum_const_zero, add_zero, acc]; rfl
  rw [r, Matrix.mulVec_zero]
end balance

end RH.PairWaves

end

#print axioms RH.PairWaves.slice_le
#print axioms RH.PairWaves.annul_src
#print axioms RH.PairWaves.flux
#print axioms RH.PairWaves.own_mom
#print axioms RH.PairWaves.body_balance
#print axioms RH.PairWaves.body_falls
#print axioms RH.PairWaves.body_geodesic
