import Vendor.Whole.Jan01.PairWaves.Bodies

/-!
# The quadrupole formula for Kepler's two bodies, derived

* `bodies_moment`: with the centre of mass at rest at the origin, the second change of the second moment is that of `Σ m_a x_a x_a`; the shape of the lumps drops out.
* `pair_moves`: Kepler's circle is a motion of Newton's problem that `Bodies.lean` can use, at every time.
* **`pair_quadrupole`**: there is one constant `C` for the two masses and the shape, such that on every Kepler circle, whatever its size, what arrives far away is `2 Q_ij''` up to `C Ω`, in every direction and at every time. The wave itself has the size `4 m₀m₁/r`, and `Ω` against it is the speed `r Ω` of the bodies, up to a constant.
* **`formula_derived`**: `2 Q_ij''` is the distance times `pairWave` of `Interference.lean`, where the formula was put in.
* **`above_the_orbit`**: so the two polarisations that Einstein's equations give are `−4 m₀m₁/r · cos 2Ωt` and `−4 m₀m₁/r · sin 2Ωt`, up to `C Ω`. **`wide_pair`**: times `r`, the error goes to `0` as the orbit gets wide.

**How.** All Kepler circles of one pair are one circle, scaled (`pull_scaled`): lengths by `r`, times by `1/Ω`. So one bound for one circle does for all.

**What it is not.** The lumps are a fixed share of the separation. The speed of the bodies is assumed small by nothing but the width of the orbit; the next orders in it are not here. The energy that the wave takes is in `EnergyLoss.lean`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.PairWaves

open Filter Topology MeasureTheory Set RH.ColeyProblems RH.ShrinkingPair RH.GravityLaw RH.GravityLaw.Calculus RH.GravityLaw.Linearised
open scoped ContDiff

/-! ## 1. The second moment of the bodies -/

section moment
variable {N : ℕ} {m : Fin N → ℝ} {χ : Coord 3 → ℝ} {x : ℝ → Fin N → E3}

theorem shape_int (hχ : Shape χ) {w : Coord 3 → ℝ} (hw : Continuous w) : Integrable fun y => w y * χ y := by
  obtain ⟨a, ha⟩ := hχ.supp
  refine (hw.mul hχ.smooth.continuous).integrable_of_hasCompactSupport (HasCompactSupport.intro (isCompact_closedBall (0 : Coord 3) a) fun y hy => ?_)
  have : χ y = 0 := by by_contra h; exact hy (mem_closedBall_zero_iff.2 (ha y h))
  show w y * χ y = 0
  rw [this, mul_zero]

/-- The second moment of a lump at `c`. -/
theorem lump_moment (hχ : Shape χ) (c : Coord 3) (i j : Fin 3) : ∫ y : Coord 3, y i * y j * χ (y - c) = c i * c j + c i * (∫ y, y j * χ y) + c j * (∫ y, y i * χ y) + ∫ y, y i * y j * χ y := by
  rw [← integral_add_right_eq_self (fun y : Coord 3 => y i * y j * χ (y - c)) c]
  have e : ∀ y : Coord 3, (y + c) i * (y + c) j * χ (y + c - c) = c i * c j * χ y + c i * (y j * χ y) + c j * (y i * χ y) + y i * y j * χ y := fun y => by
    rw [add_sub_cancel_right, Pi.add_apply, Pi.add_apply]; ring
  simp only [e]
  have i0 : Integrable χ := by simpa using shape_int hχ (w := fun _ => 1) continuous_const
  have i1 : ∀ k : Fin 3, Integrable fun y : Coord 3 => y k * χ y := fun k => shape_int hχ (by fun_prop)
  have i2 : Integrable fun y : Coord 3 => y i * y j * χ y := shape_int hχ (by fun_prop)
  have a0 := i0.const_mul (c i * c j)
  have a1 := (i1 j).const_mul (c i)
  have a2 := (i1 i).const_mul (c j)
  have s1 : Integrable fun y : Coord 3 => c i * c j * χ y + c i * (y j * χ y) := a0.add a1
  have s2 : Integrable fun y : Coord 3 => c i * c j * χ y + c i * (y j * χ y) + c j * (y i * χ y) := s1.add a2
  rw [integral_add s2 i2, integral_add s1 a2, integral_add a0 a1, integral_const_mul, integral_const_mul, integral_const_mul, hχ.mass, mul_one]

/-- **The shape drops out.** With the centre of mass at rest at the origin the second moment is that of points, up to a constant. -/
theorem bodies_moment (hχ : Shape χ) (hx : Moves m x) (hB : Bounded x) (h0 : ∀ t k, ∑ a, m a * place (x t a) k = 0) (i j : Fin 3) :
    secondMoment (bodies m χ x) i j = fun t => ∑ a, m a * (place (x t a) i * place (x t a) j) + (∑ a, m a) * ∫ y, y i * y j * χ y := by
  funext t
  have cx : ∀ k : Fin 4, ContDiff ℝ ∞ fun q : Coord 4 => q k := fun k => by fun_prop
  have e : (fun q => q i.succ * q j.succ * bodies m χ x q 0 0) = fun q => ∑ a, m a * (q i.succ * q j.succ * lumpOf χ x a q) := funext fun q => by
    rw [bodies_00, Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ => by ring
  rw [secondMoment, e, slice_sum _ fun a _ => ((lump_src hχ hx hB a).mul ((cx i.succ).mul (cx j.succ))).smul (m a)]
  have each : ∀ a, slice (fun q => m a * (q i.succ * q j.succ * lumpOf χ x a q)) t = m a * (place (x t a) i * place (x t a) j) + (m a * place (x t a) i) * (∫ y, y j * χ y) + (m a * place (x t a) j) * (∫ y, y i * χ y) + m a * ∫ y, y i * y j * χ y := fun a => by
    have h := lump_moment hχ (place (x t a)) i j
    rw [slice, integral_const_mul]
    have f : ∀ y, ev t y i.succ * ev t y j.succ * lumpOf χ x a (ev t y) = y i * y j * χ (y - place (x t a)) := fun y => by
      rw [ev_succ, ev_succ, lumpOf, lump, space_ev, ev_zero]
    simp only [f]; rw [h]; ring
  simp only [each, Finset.sum_add_distrib, ← Finset.sum_mul, h0]
  ring

end moment

/-! ## 2. Kepler's circle -/

section pair
variable {m : Fin 2 → ℝ} {χ : Coord 3 → ℝ}

theorem place_smul (c : ℝ) (v : E3) : place (c • v) = c • place v := rfl

theorem place_deriv {f : ℝ → E3} {f' : E3} {t : ℝ} (h : HasDerivAt f f' t) : HasDerivAt (fun t => place (f t)) (place f') t :=
  hasDerivAt_pi.2 fun k => (EuclideanSpace.proj (𝕜 := ℝ) k : E3 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t h

theorem body_deriv (r Ω t : ℝ) (a : Fin 2) : HasDerivAt (fun t => place (body m r Ω t a)) (arm m r a • place (dir' Ω t)) t :=
  place_deriv ((hasDerivAt_dir Ω t).fun_const_smul (arm m r a))

theorem body_vel (r Ω t : ℝ) (a : Fin 2) : vel3 (body m r Ω) a t = arm m r a • place (dir' Ω t) := (body_deriv r Ω t a).deriv

theorem dir'_coord (Ω t : ℝ) : dir' Ω t 0 = -(Ω * Real.sin (Ω * t)) ∧ dir' Ω t 1 = Ω * Real.cos (Ω * t) ∧ dir' Ω t 2 = 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [dir']

/-- **Kepler's circle is a motion of Newton's problem** for all times, smooth and without a collision. -/
theorem pair_moves (hm : ∀ i, 0 < m i) {r Ω : ℝ} (hr : 0 < r) (hk : Ω ^ 2 * r ^ 3 = m 0 + m 1) : Moves m (body m r Ω) := by
  refine ⟨fun a => ?_, fun t a b hab h => hab ?_, fun t a k => ?_⟩
  · refine contDiff_pi.2 fun k => ?_
    have e : ∀ t, place (body m r Ω t a) k = arm m r a * dir Ω t k := fun t => rfl
    simp only [e]
    refine contDiff_const.mul ?_
    fin_cases k
    · have e : (fun t => dir Ω t 0) = fun t => Real.cos (Ω * t) := funext fun t => (dir_coord Ω t).1
      show ContDiff ℝ ∞ fun t => dir Ω t 0
      rw [e]; fun_prop
    · have e : (fun t => dir Ω t 1) = fun t => Real.sin (Ω * t) := funext fun t => (dir_coord Ω t).2.1
      show ContDiff ℝ ∞ fun t => dir Ω t 1
      rw [e]; fun_prop
    · have e : (fun t => dir Ω t 2) = fun _ => 0 := funext fun t => (dir_coord Ω t).2.2
      show ContDiff ℝ ∞ fun t => dir Ω t 2
      rw [e]; exact contDiff_const
  · have h4 := smul_left_injective ℝ (dir_ne Ω t) h
    have h1 := arm_sub hm r
    fin_cases a <;> fin_cases b <;> first | rfl | (exfalso; simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue] at h4; linarith)
  · have d1 : deriv (fun t => place (body m r Ω t a)) = fun t => place (arm m r a • dir' Ω t) := funext fun t => (body_deriv r Ω t a).deriv
    have d2 := (place_deriv ((hasDerivAt_dir' Ω t).fun_const_smul (arm m r a))).deriv
    have c := accel_circle hm hr Ω t a
    have e : (fun i => arm m r i • dir Ω t) = body m r Ω t := rfl
    rw [e] at c
    rw [d1, d2, c, smul_smul]
    have : arm m r a * -Ω ^ 2 = -((m 0 + m 1) / r ^ 3) * arm m r a := by rw [← hk]; field_simp
    rw [this]; rfl

theorem pair_bounded (r Ω : ℝ) : Bounded (body m r Ω) := by
  refine ⟨|arm m r 0| + |arm m r 1|, fun t a => ?_⟩
  have h : ‖place (body m r Ω t a)‖ ≤ ‖body m r Ω t a‖ := (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun k => PiLp.norm_apply_le _ k
  refine h.trans ?_
  rw [body, norm_smul, norm_dir, mul_one, Real.norm_eq_abs]
  fin_cases a
  · exact le_add_of_nonneg_right (abs_nonneg _)
  · exact le_add_of_nonneg_left (abs_nonneg _)

/-- The second change of the second moment of the two lumps is that of the two points. -/
theorem pair_moment (hm : ∀ i, 0 < m i) (hχ : Shape χ) {r Ω : ℝ} (hr : 0 < r) (hk : Ω ^ 2 * r ^ 3 = m 0 + m 1) (i j : Fin 3) (t : ℝ) :
    deriv (deriv (secondMoment (bodies m χ (body m r Ω)) i j)) t = deriv (deriv (pairMoment m r Ω i j)) t := by
  have h0 : ∀ t k, ∑ a, m a * place (body m r Ω t a) k = 0 := fun t k => by
    have h := first_cancels hm hr Ω t
    have := congrArg (fun v : E3 => v k) h
    simpa [place, Fin.sum_univ_two] using this
  have e := bodies_moment hχ (pair_moves hm hr hk) (pair_bounded r Ω) h0 i j
  have f : secondMoment (bodies m χ (body m r Ω)) i j = fun t => pairMoment m r Ω i j t + (∑ a, m a) * ∫ y, y i * y j * χ y := e
  rw [f]
  have g : ∀ c : ℝ, deriv (fun t => pairMoment m r Ω i j t + c) = deriv (pairMoment m r Ω i j) := fun c => funext fun t => deriv_add_const _
  rw [g]

/-! ## 3. All circles are one circle -/

/-- The shape, `r` times as large. -/
def scaled3 (χ : Coord 3 → ℝ) (r : ℝ) (y : Coord 3) : ℝ := (r ^ 3)⁻¹ * χ (r⁻¹ • y)

theorem scaled_shape (hχ : Shape χ) {r : ℝ} (hr : 0 < r) : Shape (scaled3 χ r) := by
  obtain ⟨a, ha⟩ := hχ.supp
  refine ⟨contDiff_const.mul (hχ.smooth.comp (by fun_prop : ContDiff ℝ ∞ fun y : Coord 3 => r⁻¹ • y)), ⟨r * a, fun y hy => ?_⟩, ?_⟩
  · have h := ha _ (right_ne_zero_of_mul hy)
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hr.le, inv_mul_le_iff₀ hr] at h; exact h
  · have h := Measure.integral_comp_smul (volume : Measure (Coord 3)) χ r⁻¹
    simp only [scaled3]
    rw [integral_const_mul, h, Module.finrank_fin_fun, hχ.mass, smul_eq_mul, mul_one, abs_of_pos (by positivity)]
    field_simp

theorem arm_scaled (m : Fin 2 → ℝ) (r : ℝ) (a : Fin 2) : arm m r a = r * arm m 1 a := by
  fin_cases a <;> simp [arm] <;> ring

theorem body_scaled {r Ω W c : ℝ} (hc : W * c = Ω) (t : ℝ) (a : Fin 2) : body m r Ω t a = r • body m 1 W (c * t) a := by
  have d : dir Ω t = dir W (c * t) := by rw [dir, dir, ← mul_assoc, hc]
  rw [body, body, d, arm_scaled, smul_smul]

theorem vel_scaled {r Ω W c : ℝ} (hc : W * c = Ω) (t : ℝ) (a : Fin 2) : vel3 (body m r Ω) a t = (r * c) • vel3 (body m 1 W) a (c * t) := by
  rw [body_vel, body_vel, arm_scaled m r]
  have d : dir' Ω t = c • dir' W (c * t) := by
    rw [dir', dir', ← mul_assoc, hc, smul_add, smul_smul, smul_smul, ← hc]; congr 2 <;> ring
  rw [d, place_smul, smul_smul, smul_smul]; congr 1; ring

theorem ev_eta (q : Coord 4) : ev (q 0) (space q) = q := by
  funext a; refine Fin.cases ?_ (fun i => ?_) a
  · exact ev_zero _ _
  · rw [ev_succ]; rfl

/-- **Scaling.** The stress of the pair on a circle `r` times as large is `r⁻⁴` times that of the small one, at the scaled event. -/
theorem pull_scaled {r Ω W c : ℝ} (hr : 0 < r) (hc : W * c = Ω) (h1 : c ^ 2 * r ^ 3 = 1) (i j : Fin 3) (q : Coord 4) :
    pull3 m (scaled3 χ r) (body m r Ω) i j q = (r ^ 4)⁻¹ * pull3 m χ (body m 1 W) i j (ev (c * q 0) (r⁻¹ • space q)) := by
  have pl : ∀ a, place (body m r Ω (q 0) a) = r • place (body m 1 W (c * q 0) a) := fun a => by rw [body_scaled hc]; rfl
  have gp : ∀ a b, gap (body m r Ω) a b (q 0) = r • gap (body m 1 W) a b (c * q 0) := fun a b => by rw [gap, gap, pl, pl, smul_sub]
  have tn : ∀ a b, tension m (body m r Ω) a b (q 0) = (r ^ 3)⁻¹ * tension m (body m 1 W) a b (c * q 0) := fun a b => by
    rw [tension, tension, body_scaled hc, body_scaled hc, ← smul_sub, norm_smul, Real.norm_of_nonneg hr.le, mul_inv, mul_pow, inv_pow r]
    split_ifs <;> ring
  have cancel : ∀ v w : Coord 3, r⁻¹ • (v - r • w) = r⁻¹ • v - w := fun v w => by rw [smul_sub, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
  have lm : ∀ a, lumpOf (scaled3 χ r) (body m r Ω) a q = (r ^ 3)⁻¹ * lumpOf χ (body m 1 W) a (ev (c * q 0) (r⁻¹ • space q)) := fun a => by
    simp only [lumpOf, lump, scaled3, space_ev, ev_zero, pl, cancel]
  have st : ∀ a b, stringOf (scaled3 χ r) (body m r Ω) a b q = (r ^ 3)⁻¹ * stringOf χ (body m 1 W) a b (ev (c * q 0) (r⁻¹ • space q)) := fun a b => by
    simp only [stringOf, string, scaled3, space_ev, ev_zero]
    rw [intervalIntegral.integral_const_mul]
    congr 1; refine intervalIntegral.integral_congr fun s _ => ?_
    simp only [pl, gp]
    rw [smul_comm s r, sub_sub, ← smul_add, cancel, sub_sub]
  have c2 : (r * c) ^ 2 * (r ^ 3)⁻¹ = (r ^ 4)⁻¹ := by
    have : c ^ 2 = (r ^ 3)⁻¹ := eq_inv_of_mul_eq_one_left h1
    rw [mul_pow, this]; field_simp
  have r4 : (r ^ 3)⁻¹ * r ^ 2 * (r ^ 3)⁻¹ = (r ^ 4)⁻¹ := by field_simp
  simp only [pull3, vel_scaled hc, gp, tn, lm, st, ev_zero, Pi.smul_apply, smul_eq_mul, mul_add, Finset.mul_sum]
  congr 1
  · exact Finset.sum_congr rfl fun a _ => by rw [← c2]; ring
  · exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by rw [← r4]; ring

/-- On the unit circle the stress repeats after one turn. -/
theorem pull_turn {W : ℝ} (hW : 0 < W) (i j : Fin 3) (t : ℝ) (y : Coord 3) : pull3 m χ (body m 1 W) i j (ev (t + 2 * Real.pi / W) y) = pull3 m χ (body m 1 W) i j (ev t y) := by
  have e : W * (t + 2 * Real.pi / W) = W * t + 2 * Real.pi := by field_simp
  have d : dir W (t + 2 * Real.pi / W) = dir W t := by rw [dir, dir, e, Real.cos_add_two_pi, Real.sin_add_two_pi]
  have d' : dir' W (t + 2 * Real.pi / W) = dir' W t := by rw [dir', dir', e, Real.cos_add_two_pi, Real.sin_add_two_pi]
  have b : body m 1 W (t + 2 * Real.pi / W) = body m 1 W t := funext fun a => by rw [body, body, d]
  simp only [pull3, lumpOf, lump, stringOf, string, gap, tension, body_vel, ev_zero, space_ev, b, d']

/-- On the unit circle the stress changes at a bounded rate, at all times. -/
theorem pull_rate (hm : ∀ i, 0 < m i) (hχ : Shape χ) {W : ℝ} (hW : 0 < W) (hk : W ^ 2 * 1 ^ 3 = m 0 + m 1) (i j : Fin 3) :
    ∃ A K : ℝ, 0 ≤ A ∧ 0 ≤ K ∧ (∀ q, pull3 m χ (body m 1 W) i j q ≠ 0 → ‖space q‖ ≤ A) ∧ ∀ q, |coordPartial 0 (pull3 m χ (body m 1 W) i j) q| ≤ K := by
  have hT := bodies_stress hχ (pair_moves hm one_pos hk) (pair_bounded 1 W)
  have hf : Src (pull3 m χ (body m 1 W) i j) := hT.src i.succ j.succ
  obtain ⟨a, ha⟩ := hf.supp
  have hd : ∀ q, coordPartial 0 (pull3 m χ (body m 1 W) i j) q ≠ 0 → ‖space q‖ ≤ a := fun q hq => fderiv_supp ha q fun h => hq (by rw [coordPartial, h]; rfl)
  have hP : 0 < 2 * Real.pi / W := by positivity
  have hK : IsCompact (Icc 0 (2 * Real.pi / W) ×ˢ Metric.closedBall (0 : Coord 3) a) := isCompact_Icc.prod (isCompact_closedBall _ _)
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn ((hf.d 0).smooth.continuous.comp ev_continuous).continuousOn
  refine ⟨max a 0, max C 0, le_max_right _ _, le_max_right _ _, fun q hq => (ha q hq).trans (le_max_left _ _), fun q => ?_⟩
  by_cases h0 : coordPartial 0 (pull3 m χ (body m 1 W) i j) q = 0
  · rw [h0, abs_zero]; exact le_max_right _ _
  have per : Function.Periodic (fun t => coordPartial 0 (pull3 m χ (body m 1 W) i j) (ev t (space q))) (2 * Real.pi / W) := fun t => by
    have h1 := (hasDerivAt_time hf (t + 2 * Real.pi / W) (space q)).comp_add_const t (2 * Real.pi / W)
    simp only [pull_turn hW] at h1
    exact h1.unique (hasDerivAt_time hf t (space q))
  obtain ⟨s, hs, e⟩ := per.exists_mem_Ico₀ hP (q 0)
  simp only [ev_eta] at e
  rw [e]
  exact (hC (s, space q) ⟨⟨hs.1, hs.2.le⟩, mem_closedBall_zero_iff.2 (hd q h0)⟩).trans (le_max_left _ _)

/-! ## 4. The formula for the pair -/

/-- The stress of the two bodies on Kepler's circle of radius `r`, each a lump `r` times as large as `χ`. -/
abbrev pairStress (m : Fin 2 → ℝ) (χ : Coord 3 → ℝ) (r Ω : ℝ) : MetricField 4 := bodies m (scaled3 χ r) (body m r Ω)

/-- It can stand on the right of Einstein's equations. -/
theorem pair_stress (hm : ∀ i, 0 < m i) (hχ : Shape χ) {r Ω : ℝ} (hr : 0 < r) (hk : Ω ^ 2 * r ^ 3 = m 0 + m 1) : Stress (pairStress m χ r Ω) :=
  bodies_stress (scaled_shape hχ hr) (pair_moves hm hr hk) (pair_bounded r Ω)

/-- **The quadrupole formula for Kepler's two bodies, from Einstein's first-order equations.** One constant `C` does for every circle of the pair: what arrives far away is `2 Q_ij''` up to `C Ω`, in every direction and at every time. -/
theorem pair_quadrupole (hm : ∀ i, 0 < m i) (hχ : Shape χ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ r Ω : ℝ, 0 < r → 0 < Ω → Ω ^ 2 * r ^ 3 = m 0 + m 1 → ∀ n, Unit3 n → ∀ (i j : Fin 3) (t : ℝ),
    |arrives (pairStress m χ r Ω) n i j t - 2 * deriv (deriv (pairMoment m r Ω i j)) t| ≤ C * Ω := by
  have hM : 0 < m 0 + m 1 := add_pos (hm 0) (hm 1)
  set W := √(m 0 + m 1) with hWd
  have hW : 0 < W := Real.sqrt_pos.2 hM
  have hW2 : W ^ 2 = m 0 + m 1 := Real.sq_sqrt hM.le
  choose A K A0 K0 hA hK using fun i j => pull_rate (χ := χ) hm hχ hW (by rw [hW2]; ring) i j
  have D0 : ∀ i j, 0 ≤ 96 * A i j ^ 4 * K i j / W := fun i j => by have := A0 i j; have := K0 i j; positivity
  refine ⟨∑ i, ∑ j, 96 * A i j ^ 4 * K i j / W, Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => D0 i j, fun r Ω hr hΩ hk n hn i j t => ?_⟩
  set c := Ω / W with hcd
  have hc : W * c = Ω := by rw [hcd]; field_simp
  have c0 : 0 < c := div_pos hΩ hW
  have h1 : c ^ 2 * r ^ 3 = 1 := by rw [hcd, div_pow, hW2, div_mul_eq_mul_div, hk, div_self hM.ne']
  have hT := pair_stress hm hχ hr hk
  have hG : Src (pull3 m χ (body m 1 W) i j) := (bodies_stress hχ (pair_moves hm one_pos (by rw [hW2]; ring)) (pair_bounded 1 W)).src i.succ j.succ
  have sc : ∀ q, pairStress m χ r Ω q i.succ j.succ = (r ^ 4)⁻¹ * pull3 m χ (body m 1 W) i j (ev (c * q 0) (r⁻¹ • space q)) := fun q => pull_scaled hr hc h1 i j q
  have size : ∀ q, pairStress m χ r Ω q i.succ j.succ ≠ 0 → ‖space q‖ ≤ r * A i j := fun q hq => by
    rw [sc] at hq
    have h := hA i j _ (right_ne_zero_of_mul hq)
    rw [space_ev, norm_smul, norm_inv, Real.norm_of_nonneg hr.le, inv_mul_le_iff₀ hr] at h; exact h
  have rate : ∀ q, |coordPartial 0 (fun q => pairStress m χ r Ω q i.succ j.succ) q| ≤ (r ^ 4)⁻¹ * (c * K i j) := fun q => by
    have g1 := hasDerivAt_time (hT.src i.succ j.succ) (q 0) (space q)
    have g2 : HasDerivAt (fun t => pairStress m χ r Ω (ev t (space q)) i.succ j.succ) ((r ^ 4)⁻¹ * (coordPartial 0 (pull3 m χ (body m 1 W) i j) (ev (c * q 0) (r⁻¹ • space q)) * c)) (q 0) := by
      have e : (fun t => pairStress m χ r Ω (ev t (space q)) i.succ j.succ) = fun t => (r ^ 4)⁻¹ * pull3 m χ (body m 1 W) i j (ev (c * t) (r⁻¹ • space q)) := funext fun t => by rw [sc, ev_zero, space_ev]
      rw [e]
      have l : HasDerivAt (fun t : ℝ => c * t) c (q 0) := by simpa using (hasDerivAt_id (q 0)).const_mul c
      exact (HasDerivAt.comp (q 0) (h₂ := fun t => pull3 m χ (body m 1 W) i j (ev t (r⁻¹ • space q))) (hasDerivAt_time hG (c * q 0) (r⁻¹ • space q)) l).const_mul _
    have g3 := g1.unique g2
    rw [ev_eta] at g3
    rw [g3, abs_mul, abs_mul, abs_of_pos (by positivity : 0 < (r ^ 4)⁻¹), abs_of_pos c0, mul_comm _ c]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hK i j _) c0.le) (by positivity)
  have q := quadrupole_formula hT hn i j (mul_nonneg hr.le (A0 i j)) size rate t
  rw [pair_moment hm (scaled_shape hχ hr) hr hk] at q
  refine q.trans ?_
  have e : 96 * (r * A i j) ^ 4 * ((r ^ 4)⁻¹ * (c * K i j)) = 96 * A i j ^ 4 * K i j / W * Ω := by rw [hcd]; field_simp
  rw [e]
  refine mul_le_mul_of_nonneg_right ?_ hΩ.le
  exact (Finset.single_le_sum (f := fun j => 96 * A i j ^ 4 * K i j / W) (fun j _ => D0 i j) (Finset.mem_univ j)).trans (Finset.single_le_sum (f := fun i => ∑ j, 96 * A i j ^ 4 * K i j / W) (fun i _ => Finset.sum_nonneg fun j _ => D0 i j) (Finset.mem_univ i))

theorem radius_ray {n : Coord 3} (hn : Unit3 n) {R : ℝ} (hR : 0 ≤ R) : radius (R • n) = R := by
  have h := radius_near hn hR 0
  rw [sub_zero, norm_zero, mul_zero] at h
  linarith [abs_nonpos_iff.1 h]

/-- **What was put in is what comes out**: `2 Q_ij''` is the distance times the wave of `Interference.lean`. -/
theorem formula_derived (hm : ∀ i, 0 < m i) (r Ω : ℝ) {n : Coord 3} (hn : Unit3 n) {R : ℝ} (hR : 0 < R) (i j : Fin 3) (t : ℝ) :
    R * pairWave m r Ω (ev (t + R) (R • n)) i.succ j.succ = 2 * deriv (deriv (pairMoment m r Ω i j)) t := by
  have rr := radius_ray hn hR.le
  have hp : space (ev (t + R) (R • n)) ≠ 0 := by
    rw [space_ev]; intro h
    rw [h] at rr; simp [radius] at rr; exact hR.ne rr
  rw [pairWave, sourceWave_space (contDiff_pairMoment hm r Ω) hp, space_ev, ev_zero, rr, add_sub_cancel_right]
  field_simp

/-- **Above the orbit**: the two polarisations that Einstein's equations give are `−4 m₀m₁/r` times the cosine and the sine of twice the orbit's angle, up to a constant times `Ω`. -/
theorem above_the_orbit (hm : ∀ i, 0 < m i) (hχ : Shape χ) : ∃ C : ℝ, ∀ r Ω : ℝ, 0 < r → 0 < Ω → Ω ^ 2 * r ^ 3 = m 0 + m 1 → ∀ n, Unit3 n → ∀ t : ℝ,
    |(arrives (pairStress m χ r Ω) n 0 0 t - arrives (pairStress m χ r Ω) n 1 1 t) / 2 - -(4 * m 0 * m 1 / r * Real.cos (2 * Ω * t))| ≤ C * Ω ∧
      |arrives (pairStress m χ r Ω) n 0 1 t - -(4 * m 0 * m 1 / r * Real.sin (2 * Ω * t))| ≤ C * Ω := by
  obtain ⟨C, -, h⟩ := pair_quadrupole hm hχ
  refine ⟨C, fun r Ω hr hΩ hk n hn t => ?_⟩
  have e : ∀ (c : ℝ) (f : ℝ → ℝ), deriv (fun t => c * f t) = fun t => c * deriv f t := fun c f => funext fun t => deriv_const_mul_field _
  have q : ∀ i j, deriv (deriv (pairMoment m r Ω i j)) t = m 0 * m 1 / (m 0 + m 1) * r ^ 2 * deriv (deriv (double Ω i j)) t := fun i j => by rw [moment_double hm, e, e]
  obtain ⟨d0, d1, d2, -, -⟩ := deriv2_double Ω t
  have z := kepler_size hm hr hk
  have h00 := abs_le.1 (h r Ω hr hΩ hk n hn 0 0 t)
  have h11 := abs_le.1 (h r Ω hr hΩ hk n hn 1 1 t)
  have h01 := h r Ω hr hΩ hk n hn 0 1 t
  have k : 4 * m 0 * m 1 / r = 4 * (m 0 * m 1 / (m 0 + m 1) * r ^ 2 * Ω ^ 2) := by rw [z]; ring
  rw [q, d0] at h00; rw [q, d1] at h11; rw [q, d2] at h01
  rw [k]
  constructor
  · rw [abs_le]; constructor <;> nlinarith [h00.1, h00.2, h11.1, h11.2]
  · convert h01 using 2; ring

/-- **As the orbit gets wide the error is nothing beside the wave**: times `r` the wave keeps its size `4 m₀m₁`, and the error goes to `0`. -/
theorem wide_pair (hm : ∀ i, 0 < m i) (hχ : Shape χ) {ε : ℝ} (hε : 0 < ε) : ∃ r₀ : ℝ, ∀ r Ω : ℝ, r₀ ≤ r → 0 < r → 0 < Ω → Ω ^ 2 * r ^ 3 = m 0 + m 1 → ∀ n, Unit3 n → ∀ (i j : Fin 3) (t : ℝ),
    |r * arrives (pairStress m χ r Ω) n i j t - r * (2 * deriv (deriv (pairMoment m r Ω i j)) t)| ≤ ε := by
  obtain ⟨C, C0, h⟩ := pair_quadrupole hm hχ
  have hM : 0 < m 0 + m 1 := add_pos (hm 0) (hm 1)
  refine ⟨C ^ 2 * (m 0 + m 1) / ε ^ 2, fun r Ω hr0 hr hΩ hk n hn i j t => ?_⟩
  rw [← mul_sub, abs_mul, abs_of_pos hr]
  refine (mul_le_mul_of_nonneg_left (h r Ω hr hΩ hk n hn i j t) hr.le).trans ?_
  refine le_of_sq_le_sq ?_ hε.le
  rw [div_le_iff₀ (by positivity)] at hr0
  have e : (r * (C * Ω)) ^ 2 * r = C ^ 2 * (m 0 + m 1) := by rw [← hk]; ring
  exact le_of_mul_le_mul_right (by rw [e]; linarith) hr

end pair

end RH.PairWaves

end

#print axioms RH.PairWaves.pair_moves
#print axioms RH.PairWaves.pair_quadrupole
#print axioms RH.PairWaves.formula_derived
#print axioms RH.PairWaves.above_the_orbit
#print axioms RH.PairWaves.wide_pair
