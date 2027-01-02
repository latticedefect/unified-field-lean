import Vendor.Whole.Dec24.GravityLaw.KerrGeodesic.Isco
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# The drift of the closest point, exactly

Tom, 2027-01-01: "Chase them", the corrections to Newton's pull that `Spiral.lean` leaves out, and "we have this". The tree has the exact motion of a body round a hole (`GravityLaw/KerrGeodesic`, `EqMotion`), and Tom's derivation chain has the drift as a number (`docs/DERIVATION_CHAIN_CLEAN.md`, Mercury). Here is the way from
the one to the other, with nothing left out.

* **`pull_exact`**: the pull along the radius is `−M/r² + L²/r³ − 3ML²/r⁴`: Newton's two terms and one that is new.
* `swing`, `turn`, `lap`: the orbit swings by `χ` while it turns by `∫ dχ/√(1 − 6μ − 2μe cos χ)`, `μ = M/p`. `arc`: the inverse distance `1 + e cos χ` at each angle. **`arc_deriv2`**: it solves the equation of the orbit. `arc_top`: it is at its top exactly after whole laps.
* **`orbit_shape`**: a body that is at its closest at one time is at every other time at the distance `p/arc`. `outer`: an orbit that turns at two distances has room between its closest point and the fall.
* **`every_orbit`**: every orbit with a closest and a farthest distance is of this shape, and is back at its closest exactly after whole laps.

**Triviality check.** The swing is Darwin's anomaly of 1959, and the integral an elliptic one. Here it is a theorem on every geodesic that turns at two distances, and the lap is exact. `Laps.lean` has its value.
-/

set_option autoImplicit false

noncomputable section

namespace RH.PairWaves.Drift

open Set Filter Topology MeasureTheory Real RH.GravityLaw RH.GravityLaw.KerrGeodesic RH.GravityLaw.Horizon

/-! ## 1. The orbit in its angle -/

section motion
variable {M : ℝ} {γ : ℝ → Coord 4} {S : Set ℝ}

/-- The speeds of a body on the equator, by its own clock. -/
theorem speeds (hM : 0 < M) (h : EqMotion M γ S) {t : ℝ} (ht : t ∈ S) :
    vel γ t 3 = angMomZ M 0 γ t / γ t 1 ^ 2 ∧ vel γ t 2 = 0 ∧ vel γ t 0 * (1 - 2 * M / γ t 1) = energy M 0 γ t := by
  have hp := h.mem_domain hM ht
  have hr := h.outside t ht
  have h0 : 0 < γ t 1 := by linarith
  have hv : vel γ t 2 = 0 := by
    have : (fun u => γ u 2) =ᶠ[𝓝 t] fun _ => π / 2 := eventually_of_mem (h.isOpen.mem_nhds ht) h.equator
    exact this.deriv_eq.trans (deriv_const t _)
  refine ⟨?_, hv, ?_⟩
  · rw [angMomZ_eq hp.1, h.equator t ht, Sig_zero, Del_zero, fW_zero, fX_zero]; simp; field_simp
  · rw [energy_eq hp.1, h.equator t ht, Sig_zero, Del_zero, fW_zero, fX_zero]; simp; field_simp

/-- **The pull on the body along the radius**, exact: Newton's, the swing of its motion across, and the part that is new. -/
theorem pull_exact (hM : 0 < M) (h : EqMotion M γ S) {t : ℝ} (ht : t ∈ S) :
    HasDerivAt (fun t => vel γ t 1) (-(M / γ t 1 ^ 2) + angMomZ M 0 γ t ^ 2 / γ t 1 ^ 3 - 3 * M * angMomZ M 0 γ t ^ 2 / γ t 1 ^ 4) t := by
  have hp := h.mem_domain hM ht
  have hr := h.outside t ht
  have h0 : 0 < γ t 1 := by linarith
  have h2 : γ t 1 - 2 * M ≠ 0 := by intro e; linarith
  have F : 1 - 2 * M / γ t 1 = (γ t 1 - 2 * M) / γ t 1 := by field_simp
  obtain ⟨v3, v2, v0⟩ := speeds hM h ht
  have E := h.energy_equation hM ht
  have mo := (isGeodesicAt_iff_momentum (regular_BL hp) (h.twice t ht)).1 (h.geod t ht) 1
  have d1 : HasDerivAt (fun u => γ u 1) (vel γ t 1) t := ((h.twice t ht).1 1).hasDerivAt
  have dF : HasDerivAt (fun u => 1 - 2 * M / γ u 1) (2 * M / γ t 1 ^ 2 * vel γ t 1) t :=
    (((d1.fun_inv h0.ne').const_mul (2 * M)).const_sub 1).congr_of_eventuallyEq (.of_forall fun u => by simp only [div_eq_mul_inv]) |>.congr_deriv (by field_simp)
  have e : (fun u => vel γ u 1) =ᶠ[𝓝 t] fun u => mom (kerrBL M 0) γ u 1 * (1 - 2 * M / γ u 1) := by
    filter_upwards [h.isOpen.mem_nhds ht] with u hu
    have hru := h.outside u hu
    have hu0 : 0 < γ u 1 := by linarith
    have hu2 : γ u 1 - 2 * M ≠ 0 := by intro e; linarith
    rw [mom, mom_BL (h.mem_domain hM hu).1, Sig_zero, Del_zero]; simp; field_simp
  refine ((mo.fun_mul dF).congr_of_eventuallyEq e).congr_deriv ?_
  have m1 : mom (kerrBL M 0) γ t 1 = vel γ t 1 * (γ t 1 / (γ t 1 - 2 * M)) := by
    rw [mom, mom_BL hp.1, Sig_zero, Del_zero]; simp; field_simp
  rw [force_zero hM hr (by rw [h.equator t ht]; simp), m1, v2, v3, h.equator t ht, F]
  rw [F] at v0
  have v0' : vel γ t 0 = energy M 0 γ t * γ t 1 / (γ t 1 - 2 * M) := by rw [← v0]; field_simp
  rw [v0']
  unfold Veff at E; rw [F] at E
  simp only [sin_pi_div_two]
  field_simp at E ⊢
  linear_combination M * E
end motion

/-! ## 2. The turn -/

/-- The square of the rate of the swing in the angle of the orbit. -/
def rate2 (μ e χ : ℝ) : ℝ := 1 - 6 * μ - 2 * μ * e * cos χ

/-- **The angle that the orbit has turned through when it has swung by `χ`.** -/
def turn (μ e χ : ℝ) : ℝ := ∫ s in (0 : ℝ)..χ, (√(rate2 μ e s))⁻¹

/-- **From one closest point to the next.** -/
def lap (μ e : ℝ) : ℝ := ∫ s in (0 : ℝ)..2 * π, (√(rate2 μ e s))⁻¹

section turn
variable {μ e : ℝ}

/-- The swing is a swing: a bound orbit outside the unstable circle. -/
structure Swings (μ e : ℝ) : Prop where
  pos : 0 < μ
  e0 : 0 ≤ e
  e1 : e < 1
  out : μ * (6 + 2 * e) < 1

theorem rate2_pos (h : Swings μ e) (χ : ℝ) : 0 < rate2 μ e χ ∧ rate2 μ e χ ≤ 1 := by
  have c1 := cos_le_one χ; have c2 := neg_one_le_cos χ
  have p : 0 ≤ μ * e := mul_nonneg h.pos.le h.e0
  have a := mul_le_mul_of_nonneg_left c1 p
  have b := mul_le_mul_of_nonneg_left c2 p
  have o := h.out; have e1 := mul_lt_mul_of_pos_left h.e1 h.pos
  have m := h.pos
  unfold rate2; constructor <;> nlinarith

theorem root_cont (h : Swings μ e) : Continuous fun s => (√(rate2 μ e s))⁻¹ := by
  refine Continuous.inv₀ (by unfold rate2; fun_prop) fun s => (Real.sqrt_pos.2 (rate2_pos h s).1).ne'

theorem one_le_root (h : Swings μ e) (s : ℝ) : 1 ≤ (√(rate2 μ e s))⁻¹ := by
  obtain ⟨a, b⟩ := rate2_pos h s
  rw [one_le_inv₀ (Real.sqrt_pos.2 a)]; exact Real.sqrt_le_one.2 b

theorem turn_deriv (h : Swings μ e) (χ : ℝ) : HasDerivAt (turn μ e) (√(rate2 μ e χ))⁻¹ χ :=
  intervalIntegral.integral_hasDerivAt_right ((root_cont h).intervalIntegrable _ _) ((root_cont h).stronglyMeasurableAtFilter _ _) (root_cont h).continuousAt

theorem turn_mono (h : Swings μ e) : StrictMono (turn μ e) := strictMono_of_deriv_pos fun χ => by
  rw [(turn_deriv h χ).deriv]; linarith [one_le_root h χ]

theorem turn_zero : turn μ e 0 = 0 := intervalIntegral.integral_same

theorem turn_grows (h : Swings μ e) : Monotone fun χ => turn μ e χ - χ :=
  monotone_of_deriv_nonneg (fun χ => ((turn_deriv h χ).fun_sub (hasDerivAt_id' χ)).differentiableAt) fun χ => by
    rw [((turn_deriv h χ).fun_sub (hasDerivAt_id' χ)).deriv]; linarith [one_le_root h χ]

theorem turn_onto (h : Swings μ e) : Function.Surjective (turn μ e) := by
  have c : Continuous (turn μ e) := continuous_iff_continuousAt.2 fun χ => (turn_deriv h χ).continuousAt
  refine c.surjective (tendsto_atTop_mono' _ ?_ tendsto_id) (tendsto_atBot_mono' _ ?_ tendsto_id)
  · filter_upwards [eventually_ge_atTop 0] with χ hχ
    have := turn_grows h hχ; simp only [turn_zero, sub_zero] at this; simp only [id]; linarith
  · filter_upwards [eventually_le_atBot 0] with χ hχ
    have := turn_grows h hχ; simp only [turn_zero, sub_zero] at this; simp only [id]; linarith

theorem rate2_period (μ e : ℝ) : Function.Periodic (fun s => (√(rate2 μ e s))⁻¹) (2 * π) := fun s => by simp only [rate2, cos_add_two_pi]

/-- **After each swing the same turn again.** -/
theorem turn_add (h : Swings μ e) (χ : ℝ) : turn μ e (χ + 2 * π) = turn μ e χ + lap μ e := by
  have i : ∀ a b, IntervalIntegrable (fun s => (√(rate2 μ e s))⁻¹) volume a b := fun a b => (root_cont h).intervalIntegrable _ _
  have p := (rate2_period μ e).intervalIntegral_add_eq χ 0
  rw [zero_add] at p
  rw [turn, turn, lap, ← p, intervalIntegral.integral_add_adjacent_intervals (i _ _) (i _ _)]

/-- The swing, from the angle. -/
def swing (h : Swings μ e) : ℝ ≃o ℝ := (StrictMono.orderIsoOfSurjective _ (turn_mono h) (turn_onto h)).symm

theorem turn_swing (h : Swings μ e) (θ : ℝ) : turn μ e (swing h θ) = θ := (StrictMono.orderIsoOfSurjective _ (turn_mono h) (turn_onto h)).apply_symm_apply θ
theorem swing_turn (h : Swings μ e) (χ : ℝ) : swing h (turn μ e χ) = χ := (StrictMono.orderIsoOfSurjective _ (turn_mono h) (turn_onto h)).symm_apply_apply χ

theorem swing_zero (h : Swings μ e) : swing h 0 = 0 := by have := swing_turn h 0; rwa [turn_zero] at this

theorem swing_deriv (h : Swings μ e) (θ : ℝ) : HasDerivAt (swing h) (√(rate2 μ e (swing h θ))) θ := by
  have r := (Real.sqrt_pos.2 (rate2_pos h (swing h θ)).1).ne'
  have := HasDerivAt.of_local_left_inverse (swing h).continuous.continuousAt (turn_deriv h (swing h θ)) (inv_ne_zero r) (.of_forall fun y => turn_swing h y)
  rwa [inv_inv] at this

theorem swing_add (h : Swings μ e) (θ : ℝ) : swing h (θ + lap μ e) = swing h θ + 2 * π := by
  rw [← swing_turn h (swing h θ + 2 * π), turn_add h, turn_swing h]
end turn

/-! ## 3. The shape of the orbit -/

section shape
variable {μ e : ℝ}

/-- The inverse distance at the angle `θ` from the closest point, for `p = 1`. -/
def arc (h : Swings μ e) (θ : ℝ) : ℝ := 1 + e * cos (swing h θ)
def arc' (h : Swings μ e) (θ : ℝ) : ℝ := -(e * sin (swing h θ) * √(rate2 μ e (swing h θ)))

theorem arc_deriv (h : Swings μ e) (θ : ℝ) : HasDerivAt (arc h) (arc' h θ) θ :=
  (((swing_deriv h θ).cos.const_mul e).const_add 1).congr_deriv (by rw [arc']; ring)

/-- **The equation of the orbit**: Newton's, with the square of the inverse distance added. -/
theorem arc_deriv2 (h : Swings μ e) (θ : ℝ) : HasDerivAt (arc' h) (-arc h θ + (1 - μ * (3 + e ^ 2)) + 3 * μ * arc h θ ^ 2) θ := by
  have r0 := (rate2_pos h (swing h θ)).1
  have s := swing_deriv h θ
  have r : HasDerivAt (fun θ => rate2 μ e (swing h θ)) (2 * μ * e * sin (swing h θ) * √(rate2 μ e (swing h θ))) θ :=
    ((s.cos.const_mul (2 * μ * e)).const_sub (1 - 6 * μ)).congr_deriv (by ring)
  refine (((s.sin.const_mul e).fun_mul (r.sqrt r0.ne')).fun_neg).congr_deriv ?_
  have q := Real.sq_sqrt r0.le
  have q0 := (Real.sqrt_pos.2 r0).ne'
  have sc := sin_sq_add_cos_sq (swing h θ)
  generalize hw : √(rate2 μ e (swing h θ)) = w at *
  rw [arc]; rw [rate2] at q
  field_simp
  linear_combination (-(e * cos (swing h θ))) * q - μ * e ^ 2 * sc

/-- It repeats after each lap, and not after a whole turn. -/
theorem arc_lap (h : Swings μ e) (θ : ℝ) : arc h (θ + lap μ e) = arc h θ := by rw [arc, arc, swing_add, cos_add_two_pi]

theorem arc_pos (h : Swings μ e) (θ : ℝ) : 0 < arc h θ := by
  have := neg_one_le_cos (swing h θ); have e0 := h.e0; have e1 := h.e1
  unfold arc; nlinarith

/-- The farthest and the closest: the inverse distance stays between `1 − e` and `1 + e`. -/
theorem arc_between (h : Swings μ e) (θ : ℝ) : 1 - e ≤ arc h θ ∧ arc h θ ≤ 1 + e := by
  have a := neg_one_le_cos (swing h θ); have b := cos_le_one (swing h θ); have e0 := h.e0
  unfold arc; constructor <;> nlinarith

theorem swing_laps (h : Swings μ e) (n : ℤ) : swing h (n * lap μ e) = n * (2 * π) := by
  have P : Function.Periodic (fun χ => turn μ e χ - lap μ e / (2 * π) * χ) (2 * π) := fun χ => by
    have := pi_pos; simp only [turn_add h]; field_simp; ring
  have q := P.int_mul n 0
  simp only [zero_add, turn_zero, mul_zero, sub_zero] at q
  have hp := pi_pos
  have : turn μ e (n * (2 * π)) = n * lap μ e := by rw [sub_eq_zero.1 q]; field_simp
  rw [← this, swing_turn]

/-- **It is at its closest exactly after whole laps.** -/
theorem arc_top (h : Swings μ e) (e0 : 0 < e) (θ : ℝ) : arc h θ = 1 + e ↔ ∃ n : ℤ, θ = n * lap μ e := by
  have k : arc h θ = 1 + e ↔ cos (swing h θ) = 1 := by
    unfold arc; constructor
    · intro q; exact mul_left_cancel₀ e0.ne' (by linarith)
    · intro q; rw [q, mul_one]
  rw [k, cos_eq_one_iff]
  constructor
  · rintro ⟨n, hn⟩; exact ⟨n, by rw [← turn_swing h θ, ← hn, ← swing_laps h n, turn_swing]⟩
  · rintro ⟨n, hn⟩; exact ⟨n, by rw [hn, swing_laps]⟩
end shape

/-! ## 4. The body's orbit is that curve -/

/-- Two numbers that feed each other linearly and are both nought at one time are nought at every time. -/
theorem stay_zero {S : Set ℝ} (hS : IsOpen S) (hc : IsPreconnected S) {a b d g : ℝ → ℝ} (ha : ContinuousOn a S) (hb : ContinuousOn b S)
    (hd : ∀ t ∈ S, HasDerivAt d (a t * g t) t) (hg : ∀ t ∈ S, HasDerivAt g (b t * d t) t) {t₀ : ℝ} (h0 : t₀ ∈ S) (d0 : d t₀ = 0) (g0 : g t₀ = 0)
    {t : ℝ} (ht : t ∈ S) : d t = 0 ∧ g t = 0 := by
  have mA : min t t₀ ∈ S := by rcases min_choice t t₀ with h | h <;> rw [h] <;> assumption
  have mB : max t t₀ ∈ S := by rcases max_choice t t₀ with h | h <;> rw [h] <;> assumption
  obtain ⟨l, u, ⟨l1, l2⟩, hl⟩ := mem_nhds_iff_exists_Ioo_subset.1 (hS.mem_nhds mA)
  obtain ⟨l', u', ⟨l1', l2'⟩, hl'⟩ := mem_nhds_iff_exists_Ioo_subset.1 (hS.mem_nhds mB)
  obtain ⟨A, A1, A2⟩ := exists_between l1
  obtain ⟨B, B1, B2⟩ := exists_between l2'
  have hA : A ∈ S := hl ⟨A1, A2.trans l2⟩
  have hB : B ∈ S := hl' ⟨l1'.trans B1, B2⟩
  have sub : Icc A B ⊆ S := hc.ordConnected.out hA hB
  obtain ⟨Ca, hCa⟩ := isCompact_Icc.exists_bound_of_continuousOn (ha.mono sub)
  obtain ⟨Cb, hCb⟩ := isCompact_Icc.exists_bound_of_continuousOn (hb.mono sub)
  have K0 : 0 ≤ max (max Ca Cb) 0 := le_max_right _ _
  have i0 : t₀ ∈ Ioo A B := ⟨A2.trans_le (min_le_right _ _), (le_max_right _ _).trans_lt B1⟩
  have it : t ∈ Icc A B := ⟨(A2.trans_le (min_le_left _ _)).le, ((le_max_left _ _).trans_lt B1).le⟩
  have key : EqOn (fun t => (d t, g t)) (fun _ => ((0 : ℝ), (0 : ℝ))) (Icc A B) := by
    refine ODE_solution_unique_of_mem_Icc (v := fun t x => (a t * x.2, b t * x.1)) (s := fun _ => univ) (K := ⟨_, K0⟩) (t₀ := t₀)
      (fun s hs => (LipschitzWith.of_dist_le_mul fun x y => ?_).lipschitzOnWith) i0
      (fun s hs => ((hd s (sub hs)).continuousAt.prodMk (hg s (sub hs)).continuousAt).continuousWithinAt)
      (fun s hs => (hd s (sub (Ioo_subset_Icc_self hs))).prodMk (hg s (sub (Ioo_subset_Icc_self hs)))) (fun _ _ => mem_univ _) continuousOn_const
      (fun s hs => (hasDerivAt_const s ((0 : ℝ), (0 : ℝ))).congr_deriv (by simp only [mul_zero]; rfl)) (fun _ _ => mem_univ _) (by simp [d0, g0])
    have hs' := Ioo_subset_Icc_self hs
    have a1 := hCa s hs'; have b1 := hCb s hs'
    rw [Real.norm_eq_abs] at a1 b1
    have x1 : |x.1 - y.1| ≤ dist x y := by rw [Prod.dist_eq, ← Real.dist_eq]; exact le_max_left _ _
    have x2 : |x.2 - y.2| ≤ dist x y := by rw [Prod.dist_eq, ← Real.dist_eq x.2]; exact le_max_right _ _
    rw [Prod.dist_eq]; refine max_le ?_ ?_
    · rw [Real.dist_eq]; simp only
      rw [← mul_sub, abs_mul]
      exact mul_le_mul (a1.trans ((le_max_left _ _).trans (le_max_left _ _))) x2 (abs_nonneg _) K0
    · rw [Real.dist_eq]; simp only
      rw [← mul_sub, abs_mul]
      exact mul_le_mul (b1.trans ((le_max_right _ _).trans (le_max_left _ _))) x1 (abs_nonneg _) K0
  have := key it
  simp only [Prod.mk.injEq] at this
  exact this

section orbit
variable {M : ℝ} {γ : ℝ → Coord 4} {S : Set ℝ}

/-- The turning momentum is the same all along. -/
theorem ang_const (hM : 0 < M) (h : EqMotion M γ S) {s t : ℝ} (hs : s ∈ S) (ht : t ∈ S) : angMomZ M 0 γ s = angMomZ M 0 γ t :=
  angMomZ_const h.isOpen h.conn (fun _ hu => h.mem_domain hM hu) h.twice h.geod hs ht

/-- The inverse distance and its rate in the angle, by the body's own clock. -/
theorem inverse_rates (hM : 0 < M) (h : EqMotion M γ S) {L : ℝ} (hL : ∀ t ∈ S, angMomZ M 0 γ t = L) (L0 : L ≠ 0) {t : ℝ} (ht : t ∈ S) :
    HasDerivAt (fun t => (γ t 1)⁻¹) (L / γ t 1 ^ 2 * (-(vel γ t 1 / L))) t ∧
      HasDerivAt (fun t => -(vel γ t 1 / L)) (L / γ t 1 ^ 2 * (-(γ t 1)⁻¹ + M / L ^ 2 + 3 * M * (γ t 1)⁻¹ ^ 2)) t := by
  have h0 : 0 < γ t 1 := by linarith [h.outside t ht]
  have d1 : HasDerivAt (fun u => γ u 1) (vel γ t 1) t := ((h.twice t ht).1 1).hasDerivAt
  have d2 := pull_exact hM h ht
  rw [hL t ht] at d2
  exact ⟨(d1.fun_inv h0.ne').congr_deriv (by field_simp), ((d2.div_const L).fun_neg).congr_deriv (by field_simp; ring)⟩

theorem radius_cont (h : EqMotion M γ S) : ContinuousOn (fun t => γ t 1) S := fun u hu => ((h.twice u hu).1 1).continuousAt.continuousWithinAt

/-- **The orbit, exactly.** A body that is at its closest at the time `t₀` is at every other time at the distance `p/(1 + e cos χ)`, with `χ` the swing that belongs to the angle it has turned through. -/
theorem orbit_shape (hM : 0 < M) (h : EqMotion M γ S) {L p e : ℝ} (hL : ∀ t ∈ S, angMomZ M 0 γ t = L) (L0 : L ≠ 0) (p0 : 0 < p) (sw : Swings (M / p) e)
    (hp : L ^ 2 * (p - M * (3 + e ^ 2)) = M * p ^ 2) {t₀ : ℝ} (h0 : t₀ ∈ S) (r0 : γ t₀ 1 = p / (1 + e)) (v0 : vel γ t₀ 1 = 0) {t : ℝ} (ht : t ∈ S) :
    γ t 1 = p / arc sw (γ t 3 - γ t₀ 3) := by
  have e1 : 0 < 1 + e := by linarith [sw.e0]
  have rc := radius_cont h
  have rn : ∀ t ∈ S, γ t 1 ≠ 0 := fun t ht => by have := h.outside t ht; intro q; linarith
  have tc : ContinuousOn (fun t => γ t 3 - γ t₀ 3) S := fun u hu => (((h.twice u hu).1 3).continuousAt.sub continuousAt_const).continuousWithinAt
  have ac : Continuous (arc sw) := continuous_iff_continuousAt.2 fun θ => (arc_deriv sw θ).continuousAt
  have fc : ContinuousOn (fun t => L / γ t 1 ^ 2) S := continuousOn_const.div (rc.pow 2) fun t ht => pow_ne_zero 2 (rn t ht)
  have ic : ContinuousOn (fun t => (γ t 1)⁻¹) S := rc.inv₀ rn
  have uc : ContinuousOn (fun t => arc sw (γ t 3 - γ t₀ 3) / p) S := (ac.comp_continuousOn tc).div_const p
  have z := stay_zero h.isOpen h.conn (a := fun t => L / γ t 1 ^ 2) (b := fun t => L / γ t 1 ^ 2 * (-1 + 3 * M * ((γ t 1)⁻¹ + arc sw (γ t 3 - γ t₀ 3) / p)))
    (d := fun t => (γ t 1)⁻¹ - arc sw (γ t 3 - γ t₀ 3) / p) (g := fun t => -(vel γ t 1 / L) - arc' sw (γ t 3 - γ t₀ 3) / p)
    fc (fc.mul (continuousOn_const.add (continuousOn_const.mul (ic.add uc)))) (fun s hs => ?_) (fun s hs => ?_) h0 ?_ ?_ ht
  · have := z.1
    rw [sub_eq_zero] at this
    rw [← inv_inv (γ t 1), this, inv_div]
  · obtain ⟨i1, -⟩ := inverse_rates hM h hL L0 hs
    have a3 : HasDerivAt (fun u => γ u 3 - γ t₀ 3) (L / γ s 1 ^ 2) s := (((h.twice s hs).1 3).hasDerivAt.sub_const _).congr_deriv (by
      rw [← hL s hs]; exact (speeds hM h hs).1)
    exact (i1.fun_sub (((arc_deriv sw _).comp s a3).div_const p)).congr_deriv (by ring)
  · obtain ⟨-, i2⟩ := inverse_rates hM h hL L0 hs
    have a3 : HasDerivAt (fun u => γ u 3 - γ t₀ 3) (L / γ s 1 ^ 2) s := (((h.twice s hs).1 3).hasDerivAt.sub_const _).congr_deriv (by
      rw [← hL s hs]; exact (speeds hM h hs).1)
    refine (i2.fun_sub (((arc_deriv2 sw _).comp s a3).div_const p)).congr_deriv ?_
    have q : M / L ^ 2 = (1 - M / p * (3 + e ^ 2)) / p := by field_simp; linear_combination -hp
    rw [q]; field_simp; ring
  · simp only [sub_self, arc, swing_zero, cos_zero, mul_one, r0]; field_simp; ring
  · simp only [sub_self, arc', swing_zero, sin_zero, v0]; simp

/-! ## 5. Every orbit between a closest and a farthest distance -/

/-- The same energy at two distances fixes the turning momentum. -/
theorem from_ends {L r₁ r₂ : ℝ} (r1 : 0 < r₁) (r12 : r₁ < r₂) (hV : Veff M L r₁ = Veff M L r₂) :
    L ^ 2 * (2 * r₁ * r₂ / (r₁ + r₂) - M * (3 + ((r₂ - r₁) / (r₁ + r₂)) ^ 2)) = M * (2 * r₁ * r₂ / (r₁ + r₂)) ^ 2 := by
  have r2 := r1.trans r12
  have n : r₂ - r₁ ≠ 0 := by intro q; linarith
  have s : r₁ + r₂ ≠ 0 := by positivity
  unfold Veff at hV
  field_simp at hV
  have k : (r₂ - r₁) * (L ^ 2 * (r₁ + r₂) * r₁ * r₂ - 2 * M * r₁ ^ 2 * r₂ ^ 2 - 2 * M * L ^ 2 * (r₁ ^ 2 + r₁ * r₂ + r₂ ^ 2)) = 0 := by linear_combination hV
  have k' := (mul_eq_zero.1 k).resolve_left n
  field_simp
  linear_combination 2 * k'

/-- Between two distances of the same energy, what is left for the motion along the radius. -/
theorem room {L r₁ r₂ r : ℝ} (r1 : 0 < r₁) (r12 : r₁ < r₂) (r0 : 0 < r) (hV : Veff M L r₁ = Veff M L r₂) :
    Veff M L r₁ - Veff M L r = L ^ 2 * (r - r₁) * (r₂ - r) * (r₁ * r₂ * r - 2 * M * (r₂ * r + r₁ * r + r₁ * r₂)) / (r₁ ^ 2 * r₂ ^ 2 * r ^ 3) := by
  have r2 := r1.trans r12
  have n : r₂ - r₁ ≠ 0 := by intro q; linarith
  have k : (r₂ - r₁) * (L ^ 2 * (r₁ + r₂) * r₁ * r₂ - 2 * M * r₁ ^ 2 * r₂ ^ 2 - 2 * M * L ^ 2 * (r₁ ^ 2 + r₁ * r₂ + r₂ ^ 2)) = 0 := by
    unfold Veff at hV; field_simp at hV; linear_combination hV
  have k' := (mul_eq_zero.1 k).resolve_left n
  unfold Veff
  field_simp
  linear_combination r ^ 2 * (r - r₁) * k'

/-- **An orbit that turns at two distances turns outside the unstable circle**: its closest distance leaves room for the fall to end. -/
theorem outer (hM : 0 < M) (h : EqMotion M γ S) {L : ℝ} (hL : ∀ t ∈ S, angMomZ M 0 γ t = L) (L0 : L ≠ 0) {t₁ t₂ : ℝ} (h1 : t₁ ∈ S) (h2 : t₂ ∈ S)
    (v1 : vel γ t₁ 1 = 0) (lt : γ t₁ 1 < γ t₂ 1) (hV : Veff M L (γ t₁ 1) = Veff M L (γ t₂ 1)) :
    2 * M * (2 * γ t₂ 1 + γ t₁ 1) < γ t₁ 1 * γ t₂ 1 := by
  have o1 := h.outside t₁ h1
  set r₁ := γ t₁ 1 with hr1
  set r₂ := γ t₂ 1 with hr2
  have r1 : 0 < r₁ := by linarith
  have r2 : 0 < r₂ := by linarith
  have L2 : 0 < L ^ 2 := by positivity
  have be : ∀ r ∈ Ioo r₁ r₂, 0 ≤ r₁ * r₂ * r - 2 * M * (r₂ * r + r₁ * r + r₁ * r₂) := by
    intro r hr
    have r0 : 0 < r := r1.trans hr.1
    obtain ⟨s, hs, hsr⟩ := h.conn.intermediate_value h1 h2 (radius_cont h) (Ioo_subset_Icc_self hr)
    have E1 := h.energy_equation hM h1
    have E2 := h.energy_equation hM hs
    have hsr' : γ s 1 = r := hsr
    rw [hL _ h1, v1, energy_const h.isOpen h.conn (fun _ hu => h.mem_domain hM hu) h.twice h.geod h1 hs, ← hr1] at E1
    rw [hL _ hs, hsr'] at E2
    have q := room r1 lt r0 hV
    have q0 : 0 ≤ Veff M L r₁ - Veff M L r := by nlinarith [sq_nonneg (vel γ s 1)]
    rw [q] at q0
    by_contra c
    push Not at c
    have a1 : 0 < r - r₁ := by linarith [hr.1]
    have a2 : 0 < r₂ - r := by linarith [hr.2]
    have : L ^ 2 * (r - r₁) * (r₂ - r) * (r₁ * r₂ * r - 2 * M * (r₂ * r + r₁ * r + r₁ * r₂)) / (r₁ ^ 2 * r₂ ^ 2 * r ^ 3) < 0 :=
      div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by positivity) c) (by positivity)
    linarith
  have le : 0 ≤ r₁ * r₂ * r₁ - 2 * M * (r₂ * r₁ + r₁ * r₁ + r₁ * r₂) := by
    have c : ContinuousWithinAt (fun r => r₁ * r₂ * r - 2 * M * (r₂ * r + r₁ * r + r₁ * r₂)) (Ioi r₁) r₁ := by fun_prop
    exact ge_of_tendsto c (eventually_of_mem (Ioo_mem_nhdsGT lt) be)
  have le' : 2 * M * (2 * r₂ + r₁) ≤ r₁ * r₂ := by
    have : 0 ≤ r₁ * (r₁ * r₂ - 2 * M * (2 * r₂ + r₁)) := by linarith
    linarith [nonneg_of_mul_nonneg_right this r1]
  refine lt_of_le_of_ne le' fun eq => ?_
  have rn : ∀ t ∈ S, γ t 1 ≠ 0 := fun t ht => by have := h.outside t ht; intro q; linarith
  have rc := radius_cont h
  have fc : ContinuousOn (fun t => L / γ t 1 ^ 2) S := continuousOn_const.div (rc.pow 2) fun t ht => pow_ne_zero 2 (rn t ht)
  have ic : ContinuousOn (fun t => (γ t 1)⁻¹) S := rc.inv₀ rn
  have n : r₂ - r₁ ≠ 0 := by intro q; linarith
  have k : (r₂ - r₁) * (L ^ 2 * (r₁ + r₂) * r₁ * r₂ - 2 * M * r₁ ^ 2 * r₂ ^ 2 - 2 * M * L ^ 2 * (r₁ ^ 2 + r₁ * r₂ + r₂ ^ 2)) = 0 := by
    unfold Veff at hV; field_simp at hV; linear_combination hV
  have k' := (mul_eq_zero.1 k).resolve_left n
  have still : M / L ^ 2 = r₁⁻¹ - 3 * M * r₁⁻¹ ^ 2 := by
    have : r₂ ^ 2 * (M * r₁ ^ 2 - L ^ 2 * (r₁ - 3 * M)) = 0 := by linear_combination (-1 / 2) * k' + (1 / 2) * L ^ 2 * (r₂ - r₁) * eq
    have := (mul_eq_zero.1 this).resolve_left (by positivity)
    field_simp; linear_combination this
  have z := (stay_zero h.isOpen h.conn (a := fun t => L / γ t 1 ^ 2) (b := fun t => L / γ t 1 ^ 2 * (-1 + 3 * M * ((γ t 1)⁻¹ + r₁⁻¹)))
    (d := fun t => (γ t 1)⁻¹ - r₁⁻¹) (g := fun t => -(vel γ t 1 / L)) fc (fc.mul (continuousOn_const.add (continuousOn_const.mul (ic.add continuousOn_const))))
    (fun s hs => (inverse_rates hM h hL L0 hs).1.sub_const _) (fun s hs => (inverse_rates hM h hL L0 hs).2.congr_deriv (by rw [still]; ring)) h1
    (by simp [hr1]) (by simp [v1]) h2).1
  have := inv_injective (sub_eq_zero.1 z)
  linarith

/-- **Every orbit between a closest and a farthest distance, exactly.** A body that turns at two different distances is, at every time, at the distance `p/(1 + e cos χ)`, and it is back at its closest exactly after whole laps. -/
theorem every_orbit (hM : 0 < M) (h : EqMotion M γ S) {t₁ t₂ : ℝ} (h1 : t₁ ∈ S) (h2 : t₂ ∈ S) (v1 : vel γ t₁ 1 = 0) (v2 : vel γ t₂ 1 = 0) (lt : γ t₁ 1 < γ t₂ 1) :
    ∃ p e, ∃ sw : Swings (M / p) e, 0 < p ∧ 0 < e ∧ γ t₁ 1 = p / (1 + e) ∧ γ t₂ 1 = p / (1 - e) ∧ angMomZ M 0 γ t₁ ^ 2 * (p - M * (3 + e ^ 2)) = M * p ^ 2 ∧
      (∀ t ∈ S, γ t 1 = p / arc sw (γ t 3 - γ t₁ 3)) ∧ ∀ t ∈ S, γ t 1 = γ t₁ 1 ↔ ∃ n : ℤ, γ t 3 - γ t₁ 3 = n * lap (M / p) e := by
  have o1 := h.outside t₁ h1
  set r₁ := γ t₁ 1 with hr1
  set r₂ := γ t₂ 1 with hr2
  have r1 : 0 < r₁ := by linarith
  have r2 : 0 < r₂ := by linarith
  have hL : ∀ t ∈ S, angMomZ M 0 γ t = angMomZ M 0 γ t₁ := fun t ht => ang_const hM h ht h1
  have hV : Veff M (angMomZ M 0 γ t₁) r₁ = Veff M (angMomZ M 0 γ t₁) r₂ := by
    have E1 := h.energy_equation hM h1
    have E2 := h.energy_equation hM h2
    rw [v1, ← hr1] at E1
    rw [v2, hL _ h2, energy_const h.isOpen h.conn (fun _ hu => h.mem_domain hM hu) h.twice h.geod h2 h1, ← hr2] at E2
    linarith
  have fe := from_ends r1 lt hV
  have L0 : angMomZ M 0 γ t₁ ≠ 0 := by
    intro q; rw [q] at fe
    have : 0 < M * (2 * r₁ * r₂ / (r₁ + r₂)) ^ 2 := by positivity
    linarith
  have ou := outer hM h hL L0 h1 h2 v1 lt hV
  have d : 0 < r₂ - r₁ := by linarith
  have p0 : 0 < 2 * r₁ * r₂ / (r₁ + r₂) := by positivity
  have e0 : 0 < (r₂ - r₁) / (r₁ + r₂) := by positivity
  have sw : Swings (M / (2 * r₁ * r₂ / (r₁ + r₂))) ((r₂ - r₁) / (r₁ + r₂)) := by
    refine ⟨by positivity, e0.le, by rw [div_lt_one (by positivity)]; linarith, ?_⟩
    have : M / (2 * r₁ * r₂ / (r₁ + r₂)) * (6 + 2 * ((r₂ - r₁) / (r₁ + r₂))) = 2 * M * (2 * r₂ + r₁) / (r₁ * r₂) := by field_simp; ring
    rw [this, div_lt_one (by positivity)]; exact ou
  have q1 : r₁ = 2 * r₁ * r₂ / (r₁ + r₂) / (1 + (r₂ - r₁) / (r₁ + r₂)) := by field_simp; ring
  have q2 : r₂ = 2 * r₁ * r₂ / (r₁ + r₂) / (1 - (r₂ - r₁) / (r₁ + r₂)) := by
    have : 1 - (r₂ - r₁) / (r₁ + r₂) = 2 * r₁ / (r₁ + r₂) := by field_simp; ring
    rw [this]; field_simp
  have shape : ∀ t ∈ S, γ t 1 = 2 * r₁ * r₂ / (r₁ + r₂) / arc sw (γ t 3 - γ t₁ 3) := fun t ht => orbit_shape hM h hL L0 p0 sw fe h1 (hr1 ▸ q1) v1 ht
  refine ⟨_, _, sw, p0, e0, q1, q2, fe, shape, fun t ht => ?_⟩
  rw [← arc_top sw e0, shape t ht]
  have a0 := arc_pos sw (γ t 3 - γ t₁ 3)
  constructor
  · intro q
    have k := q.trans q1
    rw [div_eq_div_iff a0.ne' (by positivity)] at k
    exact (mul_left_cancel₀ p0.ne' k).symm
  · intro q; rw [q]; exact q1.symm
end orbit

end RH.PairWaves.Drift

end

#print axioms RH.PairWaves.Drift.pull_exact
#print axioms RH.PairWaves.Drift.swing_add
#print axioms RH.PairWaves.Drift.arc_deriv2
#print axioms RH.PairWaves.Drift.arc_top
#print axioms RH.PairWaves.Drift.orbit_shape
#print axioms RH.PairWaves.Drift.from_ends
#print axioms RH.PairWaves.Drift.outer
#print axioms RH.PairWaves.Drift.every_orbit
