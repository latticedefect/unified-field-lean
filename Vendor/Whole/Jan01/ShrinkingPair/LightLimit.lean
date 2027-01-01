import Vendor.Whole.Jan01.ShrinkingPair.SixFly
import Vendor.Whole.Dec13.BoostRotation.BoostRotation

/-!
# A speed limit ends the flight: special relativity

Tom, 2027-01-01: "its can't be faster then light? I gues relativietyst or speciality realtitivyt". Right: nothing that moves slower than light, or at any bounded speed, gets to infinity in a finite time. So the flight of six bodies (`RH.ShrinkingPair.six_fly_off`) exists in Newton's mechanics and in no mechanics with a speed limit.

* **`nobody_gets_to_infinity`**: bodies whose speeds stay at most `c` do not fly off in a finite time, whatever moves them. In the time `t` each goes at most `c t` (`distance_le`), and at the end of any finite time each is somewhere (`has_limit`).
* **`speed_lt_light`**: in special relativity a body of mass `m` and momentum `p` has the velocity `p / √(m² + |p|²/c²)`, and this is below `c` for every `p`, however large. With no mass it is `c` exactly (`speed_of_light`). A body with the momentum `m sinh η` has the speed `tanh η` (`speed_of_rapidity`), which at the rapidity of a step of degree `q + 1` is `(q − 1)/(q + 1)` (`speed_at_rung`, `RH.BoostRotation`).
* **`no_force_gets_to_infinity`**: so in relativistic mechanics no force at all sends anybody to infinity in a finite time; `no_flight_below_light`: Newton's own force between any number of bodies does not.
* **`flight_iff_no_limit`**: the one family of mechanics with `v = p / √(m² + k|p|²)`, `k = 1/c²`, and Newton's force. For six or more bodies of any masses there is a flight to infinity in less than one unit of time exactly when `k = 0`, which is Newton's mechanics. However fast light is, a finite speed for it ends the flight.
* **`newton_breaks_every_limit`**: every Newtonian flight has, before its end, a body faster than any speed given (from `speeds_diverge`; for light itself it is `leaves_newton`, used in `slower_than_light`).

**What this is, and what it is not.** It is special relativity's rule for how a body moves (momentum, velocity, mass) with a given force. Here the force is still Newton's, and it acts at once at any distance, which special relativity does not allow. A theory of gravity that respects relativity is Einstein's, and nothing here is a theorem about several bodies in it.

**Triviality check.** A bounded speed times a finite time is a bounded distance: `nobody_gets_to_infinity` is that. What is not trivial is the other half of `flight_iff_no_limit`, that at `k = 0` the flight exists; that is OpenAI's theorem. Motions with a speed limit do exist, from every state without a collision (`starts_with_limit`), so the first half is not empty.
-/

set_option autoImplicit false

noncomputable section

namespace RH.ShrinkingPair.LightLimit

open Set Filter Topology MeasureTheory RH.ColeyProblems RH.SixBodies

variable {N : ℕ} {m : Fin N → ℝ}

/-! ## 1. A speed limit, with no law of motion at all -/

/-- Bodies that move for the time `T`, none of them ever faster than `c`. Nothing is said about what moves them. -/
def SlowerThan (c T : ℝ) (q : ℝ → Fin N → E3) : Prop := ∃ v : ℝ → Fin N → E3, ∀ t ∈ Ico 0 T, HasDerivWithinAt q (v t) (Ici 0) t ∧ ∀ i, ‖v t i‖ ≤ c

/-- **In the time `t` nobody goes farther than `c t`.** -/
theorem distance_le {c T : ℝ} {q : ℝ → Fin N → E3} (h : SlowerThan c T q) {t : ℝ} (ht : t ∈ Ico 0 T) (i : Fin N) : ‖q t i - q 0 i‖ ≤ c * t := by
  obtain ⟨v, hv⟩ := h
  have h1 : ∀ s ∈ Icc 0 t, HasDerivWithinAt (fun s => q s i) (v s i) (Ici 0) s := fun s hs => hasDerivWithinAt_pi.1 (hv s ⟨hs.1, hs.2.trans_lt ht.2⟩).1 i
  have h2 := norm_image_sub_le_of_norm_deriv_right_le_segment (f := fun s => q s i) (f' := fun s => v s i) (C := c) (fun s hs => (h1 s hs).continuousWithinAt.mono Icc_subset_Ici_self)
    (fun s hs => (h1 s ⟨hs.1, hs.2.le⟩).mono (Ici_subset_Ici.2 hs.1)) (fun s hs => (hv s ⟨hs.1, hs.2.trans ht.2⟩).2 i) t (right_mem_Icc.2 ht.1)
  simpa using h2

/-- The size of the whole system grows by at most `2c t`. -/
theorem diam_le {c T : ℝ} (hc : 0 ≤ c) {q : ℝ → Fin N → E3} (h : SlowerThan c T q) {t : ℝ} (ht : t ∈ Ico 0 T) : Metric.diam (range (q t)) ≤ Metric.diam (range (q 0)) + 2 * c * t := by
  have h0 : 0 ≤ 2 * c * t := by have := ht.1; positivity
  refine Metric.diam_le_of_forall_dist_le (add_nonneg Metric.diam_nonneg h0) ?_
  rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
  have h1 := distance_le h ht i
  have h2 := distance_le h ht j
  have h3 := Metric.dist_le_diam_of_mem (finite_range (q 0)).isBounded (mem_range_self i) (mem_range_self j)
  rw [← dist_eq_norm] at h1 h2
  have h4 := dist_triangle4 (q t i) (q 0 i) (q 0 j) (q t j)
  rw [dist_comm (q 0 j)] at h4
  linarith

/-- **With a speed limit nobody gets to infinity in a finite time**, whatever moves them. -/
theorem nobody_gets_to_infinity {c T : ℝ} (hT : 0 < T) {q : ℝ → Fin N → E3} (h : SlowerThan c T q) : ¬ Tendsto (fun t => Metric.diam (range (q t))) (𝓝[<] T) atTop := fun hd => by
  refine not_bounded hd (C := ‖q 0‖ + |c| * T) ?_
  filter_upwards [Ico_mem_nhdsLT hT] with t ht
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
  have h1 := distance_le h ht i
  have h2 : c * t ≤ |c| * T := (mul_le_mul_of_nonneg_right (le_abs_self c) ht.1).trans (mul_le_mul_of_nonneg_left ht.2.le (abs_nonneg c))
  have h3 := norm_le_norm_add_norm_sub' (q t i) (q 0 i)
  linarith [norm_le_pi_norm (q 0) i]

/-- **At the end of any finite time each body is somewhere.** -/
theorem has_limit {c T : ℝ} (hT : 0 < T) {q : ℝ → Fin N → E3} (h : SlowerThan c T q) : ∃ L, Tendsto q (𝓝[<] T) (𝓝 L) := by
  obtain ⟨v, hv⟩ := h
  have hlip : LipschitzOnWith (Real.toNNReal |c|) q (Ioo 0 T) :=
    (convex_Ioo 0 T).lipschitzOnWith_of_nnnorm_hasDerivWithin_le (f' := v) (fun t ht => (hv t ⟨ht.1.le, ht.2⟩).1.mono fun y hy => hy.1.le)
      fun t ht => NNReal.coe_le_coe.1 (by rw [coe_nnnorm, Real.coe_toNNReal _ (abs_nonneg c)]; exact (pi_norm_le_iff_of_nonneg (abs_nonneg c)).2 fun i => ((hv t ⟨ht.1.le, ht.2⟩).2 i).trans (le_abs_self c))
  have hcau : Cauchy (map q (𝓝[<] T)) := (cauchy_nhds.mono nhdsWithin_le_nhds).map_of_le hlip.uniformContinuousOn (le_principal_iff.2 (Ioo_mem_nhdsLT hT))
  exact CompleteSpace.complete hcau

/-! ## 2. Special relativity: velocity from momentum -/

/-- The velocity of a body of mass `m` and momentum `p`, where `k = 1/c²`. `k = 0` is Newton's `p/m` (`velocity_newton`); `k = 1` is special relativity in units with `c = 1` (`velocity_one`). -/
def velocity (k m : ℝ) (p : E3) : E3 := (√(m ^ 2 + k * ‖p‖ ^ 2))⁻¹ • p

theorem velocity_one (m : ℝ) (p : E3) : velocity 1 m p = (√(m ^ 2 + ‖p‖ ^ 2))⁻¹ • p := by rw [velocity, one_mul]

theorem velocity_newton {m : ℝ} (hm : 0 < m) (p : E3) : velocity 0 m p = m⁻¹ • p := by rw [velocity, zero_mul, add_zero, Real.sqrt_sq hm.le]

theorem norm_velocity (k m : ℝ) (p : E3) : ‖velocity k m p‖ = ‖p‖ / √(m ^ 2 + k * ‖p‖ ^ 2) := by
  rw [velocity, norm_smul, norm_inv, Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_mul_eq_div]

/-- **Every body is slower than light**, whatever its momentum. -/
theorem speed_lt_light {c m : ℝ} (hc : 0 < c) (hm : m ≠ 0) (p : E3) : ‖velocity (c ^ 2)⁻¹ m p‖ < c := by
  have hm2 : 0 < m ^ 2 := by positivity
  rw [norm_velocity, div_lt_iff₀ (Real.sqrt_pos.2 (by positivity))]
  refine lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_
  rw [mul_pow, Real.sq_sqrt (by positivity), mul_add, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
  have : 0 < c ^ 2 * m ^ 2 := by positivity
  linarith

/-- With no mass the speed is that of light. -/
theorem speed_of_light {c : ℝ} (hc : 0 < c) {p : E3} (hp : p ≠ 0) : ‖velocity (c ^ 2)⁻¹ 0 p‖ = c := by
  have hp' : 0 < ‖p‖ := norm_pos_iff.2 hp
  have e : (0 : ℝ) ^ 2 + (c ^ 2)⁻¹ * ‖p‖ ^ 2 = (‖p‖ / c) ^ 2 := by field_simp; ring
  rw [norm_velocity, e, Real.sqrt_sq (by positivity)]
  field_simp

/-- For any mass at all, zero included, the speed is at most `c = 1/√k`. -/
theorem speed_le {k : ℝ} (hk : 0 < k) (m : ℝ) (p : E3) : ‖velocity k m p‖ ≤ (√k)⁻¹ := by
  rcases eq_or_ne p 0 with rfl | hp
  · simp [velocity]
  · have hp' : 0 < ‖p‖ := norm_pos_iff.2 hp
    have hsk : 0 < √k := Real.sqrt_pos.2 hk
    rw [norm_velocity, div_le_iff₀ (Real.sqrt_pos.2 (by positivity)), inv_mul_eq_div, le_div_iff₀ hsk]
    refine Real.le_sqrt_of_sq_le ?_
    rw [mul_pow, Real.sq_sqrt hk.le]
    nlinarith [sq_nonneg m]

/-- **Momentum `m sinh η` is the speed `tanh η`.** -/
theorem speed_of_rapidity {m η : ℝ} (hm : 0 < m) {p : E3} (hp : ‖p‖ = m * Real.sinh η) : ‖velocity 1 m p‖ = Real.tanh η := by
  have e : m ^ 2 + 1 * ‖p‖ ^ 2 = (m * Real.cosh η) ^ 2 := by rw [hp]; linear_combination (-(m ^ 2)) * Real.cosh_sq η
  rw [norm_velocity, e, Real.sqrt_sq (by positivity), hp, Real.tanh_eq_sinh_div_cosh, mul_div_mul_left _ _ hm.ne']

/-- At the rapidity of a step of degree `q + 1` (`RH.BoostRotation.rapidity q = ½ log q`) the speed is `(q − 1)/(q + 1)`. -/
theorem speed_at_rung {m q : ℝ} (hm : 0 < m) (hq : 0 < q) {p : E3} (hp : ‖p‖ = m * Real.sinh (RH.BoostRotation.rapidity q)) : ‖velocity 1 m p‖ = (q - 1) / (q + 1) := by
  rw [speed_of_rapidity hm hp, RH.BoostRotation.tanh_rapidity hq]

/-! ## 3. Relativistic mechanics with any force -/

/-- A motion for the time `T`: the velocities come from the momenta, and the momenta change by the force `F`, which may depend on the time, on all the places and on all the momenta. -/
def IsMotion (k : ℝ) (m : Fin N → ℝ) (F : ℝ → (Fin N → E3) → (Fin N → E3) → Fin N → E3) (T : ℝ) (x₀ p₀ : Fin N → E3) (q p : ℝ → Fin N → E3) : Prop :=
  q 0 = x₀ ∧ p 0 = p₀ ∧ ∀ t ∈ Ico 0 T, HasDerivWithinAt q (fun i => velocity k (m i) (p t i)) (Ici 0) t ∧ HasDerivWithinAt p (F t (q t) (p t)) (Ici 0) t

theorem IsMotion.slower {k : ℝ} (hk : 0 < k) {F : ℝ → (Fin N → E3) → (Fin N → E3) → Fin N → E3} {T : ℝ} {x₀ p₀ : Fin N → E3} {q p : ℝ → Fin N → E3} (h : IsMotion k m F T x₀ p₀ q p) :
    SlowerThan (√k)⁻¹ T q := ⟨_, fun t ht => ⟨(h.2.2 t ht).1, fun i => speed_le hk (m i) (p t i)⟩⟩

/-- **In special relativity no force sends anybody to infinity in a finite time.** Any number of bodies, any masses, any force. -/
theorem no_force_gets_to_infinity {k : ℝ} (hk : 0 < k) {F : ℝ → (Fin N → E3) → (Fin N → E3) → Fin N → E3} {T : ℝ} (hT : 0 < T) {x₀ p₀ : Fin N → E3} {q p : ℝ → Fin N → E3}
    (h : IsMotion k m F T x₀ p₀ q p) : ¬ Tendsto (fun t => Metric.diam (range (q t))) (𝓝[<] T) atTop := nobody_gets_to_infinity hT (h.slower hk)

/-! ## 4. Newton's force, with and without the limit -/

/-- Newton's pull on each body: its mass times `RH.ColeyProblems.accel`. -/
def newtonForce (m : Fin N → ℝ) : ℝ → (Fin N → E3) → (Fin N → E3) → Fin N → E3 := fun _ x _ i => m i • accel m x i

/-- Newton's bodies with the speed limit `1/√k`, with no collision before `T`. -/
def IsBodies (k : ℝ) (m : Fin N → ℝ) (T : ℝ) (x₀ p₀ : Fin N → E3) (q p : ℝ → Fin N → E3) : Prop := IsMotion k m (newtonForce m) T x₀ p₀ q p ∧ ∀ t ∈ Ico 0 T, ∀ i j, i ≠ j → q t i ≠ q t j

/-- **With a speed limit, Newton's force sends nobody to infinity in a finite time.** -/
theorem no_flight_below_light {k : ℝ} (hk : 0 < k) {T : ℝ} (hT : 0 < T) {x₀ p₀ : Fin N → E3} {q p : ℝ → Fin N → E3} (h : IsBodies k m T x₀ p₀ q p) :
    ¬ Tendsto (fun t => Metric.diam (range (q t))) (𝓝[<] T) atTop := no_force_gets_to_infinity hk hT h.1

/-- At `k = 0` these are Newton's equations. -/
theorem bodies_of_solution (hm : ∀ i, 0 < m i) {T : ℝ} {x₀ v₀ : Fin N → E3} {q v : ℝ → Fin N → E3} (h : IsNBodySolution m T x₀ v₀ q v) :
    IsBodies 0 m T x₀ (fun i => m i • v₀ i) q (fun t i => m i • v t i) := by
  refine ⟨⟨h.1, by simp only [h.2.1], fun t ht => ⟨?_, ?_⟩⟩, fun t ht => (h.2.2 t ht).1⟩
  · refine (h.2.2 t ht).2.1.congr_deriv (funext fun i => ?_)
    rw [velocity_newton (hm i), smul_smul, inv_mul_cancel₀ (hm i).ne', one_smul]
  · exact hasDerivWithinAt_pi.2 fun i => (hasDerivWithinAt_pi.1 (h.2.2 t ht).2.2 i).const_smul (m i)

theorem solution_of_bodies (hm : ∀ i, 0 < m i) {T : ℝ} {x₀ p₀ : Fin N → E3} {q p : ℝ → Fin N → E3} (h : IsBodies 0 m T x₀ p₀ q p) :
    IsNBodySolution m T x₀ (fun i => (m i)⁻¹ • p₀ i) q (fun t i => (m i)⁻¹ • p t i) := by
  refine ⟨h.1.1, by simp only [h.1.2.1], fun t ht => ⟨h.2 t ht, ?_, ?_⟩⟩
  · exact (h.1.2.2 t ht).1.congr_deriv (funext fun i => velocity_newton (hm i) _)
  · refine hasDerivWithinAt_pi.2 fun i => ((hasDerivWithinAt_pi.1 (h.1.2.2 t ht).2 i).const_smul (m i)⁻¹).congr_deriv ?_
    rw [newtonForce, smul_smul, inv_mul_cancel₀ (hm i).ne', one_smul]

/-- **The flight exists exactly when there is no speed limit.** Six or more bodies of any masses, Newton's force, and the speed limit `c` with `k = 1/c²`: some start flies off to infinity in less than one unit of time if and only if `k = 0`. -/
theorem flight_iff_no_limit (hN : 6 ≤ N) (hm : ∀ i, 0 < m i) {k : ℝ} (hk : 0 ≤ k) :
    (∃ T ∈ Ioo (0 : ℝ) 1, ∃ x₀ p₀ q p, IsBodies k m T x₀ p₀ q p ∧ Tendsto (fun t => Metric.diam (range (q t))) (𝓝[<] T) atTop) ↔ k = 0 := by
  constructor
  · rintro ⟨T, hT, x₀, p₀, q, p, h, hd⟩
    by_contra hk0
    exact no_flight_below_light (lt_of_le_of_ne hk (Ne.symm hk0)) hT.1 h hd
  · rintro rfl
    obtain ⟨z, T, hT, f, hf, hd⟩ := nonempty_of_measure_ne_zero (six_fly_off (d := 3) hN (Or.inr rfl) m hm 0 1 le_rfl one_pos).ne'
    exact ⟨T, hT, _, _, _, _, bodies_of_solution hm (solution_of_motion hf), hd⟩

/-- **Every Newtonian flight breaks every speed limit before its end.** -/
theorem newton_breaks_every_limit (hm : ∀ i, 0 < m i) {T : ℝ} (hT : 0 < T) {x₀ v₀ : Fin N → E3} {q v : ℝ → Fin N → E3} (h : FliesOff m T x₀ v₀ q v) (c : ℝ) :
    ∀ᶠ t in 𝓝[<] T, ∃ i, c < ‖v t i‖ := speeds_diverge hm hT h c

/-- So a Newtonian motion in which nobody is ever faster than light is not a flight (`leaves_newton`). -/
theorem slower_than_light (hm : ∀ i, 0 < m i) {T : ℝ} (hT : 0 < T) {x₀ v₀ : Fin N → E3} {q v : ℝ → Fin N → E3} (hv : ∀ᶠ t in 𝓝[<] T, ∀ i, ‖v t i‖ ≤ 1) : ¬ FliesOff m T x₀ v₀ q v := fun h => by
  obtain ⟨t, h1, -, i, h2⟩ := (hv.and (leaves_newton hm hT h)).exists
  exact absurd (h1 i) (not_le.2 h2)

/-! ## 5. Motions with a speed limit exist -/

/-- The equations with a speed limit, on places and momenta. -/
def limitField (k : ℝ) (m : Fin N → ℝ) (z : (Fin N → E3) × (Fin N → E3)) : (Fin N → E3) × (Fin N → E3) := (fun i => velocity k (m i) (z.2 i), fun i => m i • accel m z.1 i)

theorem limitField_contDiffAt {k : ℝ} (hk : 0 ≤ k) (hm : ∀ i, 0 < m i) {z : (Fin N → E3) × (Fin N → E3)} (hz : Apart z) : ContDiffAt ℝ 1 (limitField k m) z := by
  refine ContDiffAt.prodMk (contDiffAt_pi.2 fun i => ?_) (contDiffAt_pi.2 fun i => ?_)
  · have hp : ContDiffAt ℝ 1 (fun w : (Fin N → E3) × (Fin N → E3) => w.2 i) z := (contDiff_apply ℝ E3 i).contDiffAt.comp z contDiffAt_snd
    have h0 : m i ^ 2 + k * ‖z.2 i‖ ^ 2 ≠ 0 := by have := hm i; positivity
    have hs : ContDiffAt ℝ 1 (fun w : (Fin N → E3) × (Fin N → E3) => m i ^ 2 + k * ‖w.2 i‖ ^ 2) z := contDiffAt_const.add (contDiffAt_const.mul (hp.norm_sq ℝ))
    have hr : ContDiffAt ℝ 1 (fun w : (Fin N → E3) × (Fin N → E3) => (√(m i ^ 2 + k * ‖w.2 i‖ ^ 2))⁻¹) z := (hs.sqrt h0).inv (Real.sqrt_ne_zero'.2 (by have := hm i; positivity))
    exact hr.smul hp
  · exact (contDiffAt_pi.1 (field_contDiffAt m hz).snd i).const_smul (m i)

/-- **From every state without a collision a motion with the speed limit starts**, so the theorems above are about something. -/
theorem starts_with_limit {k : ℝ} (hk : 0 ≤ k) (hm : ∀ i, 0 < m i) {x₀ p₀ : Fin N → E3} (hx : ∀ i j, i ≠ j → x₀ i ≠ x₀ j) : ∃ T > 0, ∃ q p, IsBodies k m T x₀ p₀ q p := by
  have hz : Apart (x₀, p₀) := hx
  obtain ⟨α, h0, ε, hε, h⟩ := (limitField_contDiffAt hk hm hz).exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀ 0
  have hc : ContinuousAt α 0 := (h 0 ⟨by linarith, by linarith⟩).continuousAt
  have h1 : ∀ᶠ t in 𝓝 (0 : ℝ), Apart (α t) := hc.eventually (isOpen_apart.mem_nhds (by rw [h0]; exact hz))
  obtain ⟨δ, hδ, h2⟩ := Metric.eventually_nhds_iff_ball.1 h1
  have h3 : ∀ t ∈ Ico 0 (min ε δ), t ∈ Ioo (0 - ε) (0 + ε) ∧ t ∈ Metric.ball (0 : ℝ) δ := fun t ht => by
    rw [Real.ball_eq_Ioo]
    exact ⟨⟨by linarith [ht.1], by linarith [ht.2, min_le_left ε δ]⟩, by linarith [ht.1], by linarith [ht.2, min_le_right ε δ]⟩
  exact ⟨min ε δ, lt_min hε hδ, fun t => (α t).1, fun t => (α t).2, ⟨by simp only [h0], by simp only [h0], fun t ht => ⟨(h t (h3 t ht).1).hasDerivWithinAt.fst, (h t (h3 t ht).1).hasDerivWithinAt.snd⟩⟩, fun t ht => h2 t (h3 t ht).2⟩

end RH.ShrinkingPair.LightLimit

end

#print axioms RH.ShrinkingPair.LightLimit.nobody_gets_to_infinity
#print axioms RH.ShrinkingPair.LightLimit.diam_le
#print axioms RH.ShrinkingPair.LightLimit.has_limit
#print axioms RH.ShrinkingPair.LightLimit.speed_lt_light
#print axioms RH.ShrinkingPair.LightLimit.speed_of_light
#print axioms RH.ShrinkingPair.LightLimit.speed_at_rung
#print axioms RH.ShrinkingPair.LightLimit.no_force_gets_to_infinity
#print axioms RH.ShrinkingPair.LightLimit.no_flight_below_light
#print axioms RH.ShrinkingPair.LightLimit.solution_of_bodies
#print axioms RH.ShrinkingPair.LightLimit.flight_iff_no_limit
#print axioms RH.ShrinkingPair.LightLimit.newton_breaks_every_limit
#print axioms RH.ShrinkingPair.LightLimit.slower_than_light
#print axioms RH.ShrinkingPair.LightLimit.starts_with_limit
