import Vendor.Whole.Jan01.PairWaves.Drift
import Vendor.Whole.Dec25.HoleComplexTime.GaussMean

/-!
# One lap is a whole turn over Gauss's mean

`Drift.lean` has the lap of an orbit round a hole as an integral. The tree has that integral too: it is Gauss's (`RH.GaussMean.gauss_circle`), the same that measures an aeon of Penrose's and the time of a spinning hole.

* **`lap_mean`**: from one closest point to the next the orbit turns by `2π / agm(√(1 − (6 + 2e)μ), √(1 − (6 − 2e)μ))`, `μ = M/p`. **`every_lap`**: for every orbit that turns at two distances.
* **`lap_lower`**, **`lap_upper`**: so the closest point always moves forward, by at least `6πμ` and by no more than `6πμ + 64πμ²` in a lap, `p = a(1 − e²)`. `mercury`: with the measured numbers put in, `42.98` seconds of arc in a hundred years.
* `geodesic_of`, **`exists_orbit`**: every such orbit is there, for all time.

**What it teaches.** At the innermost stable circle, `μ = 1/6` and `e = 0`, both numbers are nought and so is their mean: the lap has no end. The edge of the stable orbits (`isco`) and the drift of Mercury are one formula.
**The six.** Here it is twice three: the three inverse distances at which the orbit could turn come in evenly, `1 − 2M(u₁ + u₂ + u)`. In the derivation chain the six is `K₂`, the number of neighbours. Nothing here joins the two.
**Triviality check.** The value of the integral is classical. That every geodesic of this kind has it, with no series, is the theorem.
-/

set_option autoImplicit false

noncomputable section

namespace RH.PairWaves.Drift

open Set Filter Topology MeasureTheory Real RH.GravityLaw RH.GravityLaw.KerrGeodesic RH.GravityLaw.Horizon RH.GaussMean

/-! ## 1. Gauss's mean -/

section mean
variable {μ e : ℝ}

/-- **The lap, exactly**: a whole turn over the arithmetic–geometric mean of the two rates, the one at the closest and the one at the farthest point. -/
theorem lap_mean (h : Swings μ e) : lap μ e = 2 * π / mean (√(1 - μ * (6 + 2 * e))) (√(1 - μ * (6 - 2 * e))) := by
  have m0 := h.pos; have e0 := h.e0; have o := h.out
  have a0 : 0 < 1 - μ * (6 + 2 * e) := by linarith
  have b0 : 0 < 1 - μ * (6 - 2 * e) := by nlinarith [mul_nonneg m0.le e0]
  have g := gauss_circle (Real.sqrt_pos.2 a0) (Real.sqrt_pos.2 b0)
  rw [Real.sq_sqrt a0.le, Real.sq_sqrt b0.le] at g
  have c := intervalIntegral.integral_comp_mul_left (fun s => (√(rate2 μ e s))⁻¹) (two_ne_zero) (a := 0) (b := π)
  rw [mul_zero, smul_eq_mul] at c
  have q : (∫ x in (0 : ℝ)..π, (√(rate2 μ e (2 * x)))⁻¹) = ∫ θ in (0 : ℝ)..π, 1 / √((1 - μ * (6 + 2 * e)) * cos θ ^ 2 + (1 - μ * (6 - 2 * e)) * sin θ ^ 2) := by
    refine intervalIntegral.integral_congr fun x _ => ?_
    have : rate2 μ e (2 * x) = (1 - μ * (6 + 2 * e)) * cos x ^ 2 + (1 - μ * (6 - 2 * e)) * sin x ^ 2 := by
      rw [rate2, cos_two_mul]; linear_combination (-(1 - 6 * μ + 2 * μ * e)) * sin_sq_add_cos_sq x
    simp only [this, one_div]
  rw [lap, mul_div_assoc, ← g, ← q, c]; ring

theorem mean_le {α β : ℝ} (a : 0 < α) (b : 0 < β) : mean α β ≤ (α + β) / 2 := by
  have := NNReal.coe_le_coe.2 (NNReal.agm_le_agmSequences_snd (x := α.toNNReal) (y := β.toNNReal) 0)
  rw [NNReal.agmSequences_zero] at this
  simpa [mean, Real.coe_toNNReal _ a.le, Real.coe_toNNReal _ b.le] using this

theorem le_mean {α β : ℝ} (a : 0 < α) (b : 0 < β) : √(α * β) ≤ mean α β := by
  have := NNReal.coe_le_coe.2 (NNReal.agmSequences_fst_le_agm (x := α.toNNReal) (y := β.toNNReal) 0)
  rw [NNReal.agmSequences_zero] at this
  simpa [mean, Real.coe_sqrt, Real.coe_toNNReal _ a.le, Real.coe_toNNReal _ b.le] using this

/-- **The closest point always moves forward, by at least `6πμ` in each lap.** -/
theorem lap_lower (h : Swings μ e) : 2 * π + 6 * π * μ ≤ lap μ e := by
  have m0 := h.pos; have e0 := h.e0; have o := h.out
  have a0 : 0 < 1 - μ * (6 + 2 * e) := by linarith
  have b0 : 0 < 1 - μ * (6 - 2 * e) := by nlinarith [mul_nonneg m0.le e0]
  have a1 := Real.sqrt_pos.2 a0; have b1 := Real.sqrt_pos.2 b0
  have a2 := Real.sq_sqrt a0.le; have b2 := Real.sq_sqrt b0.le
  have mp := mean_pos a1 b1
  have ml := mean_le a1 b1
  rw [lap_mean h, le_div_iff₀ mp]
  generalize √(1 - μ * (6 + 2 * e)) = α at *
  generalize √(1 - μ * (6 - 2 * e)) = β at *
  have k : ((α + β) / 2) * (1 + 3 * μ) ≤ 1 := by
    refine (sq_le_one_iff₀ (by positivity)).1 ?_
    have s1 : ((α + β) / 2) ^ 2 ≤ 1 - 6 * μ := by nlinarith [sq_nonneg (α - β)]
    have s2 : (1 - 6 * μ) * (1 + 3 * μ) ^ 2 ≤ 1 := by nlinarith [sq_nonneg μ, mul_nonneg m0.le (sq_nonneg μ)]
    rw [mul_pow]
    exact (mul_le_mul_of_nonneg_right s1 (sq_nonneg _)).trans s2
  have k2 : mean α β * (1 + 3 * μ) ≤ 1 := (mul_le_mul_of_nonneg_right ml (by positivity)).trans k
  nlinarith [pi_pos, mul_le_mul_of_nonneg_left k2 (by positivity : 0 ≤ 2 * π)]

theorem upper_num {μ : ℝ} (m0 : 0 < μ) (m1 : 16 * μ ≤ 1) : 1 ≤ (1 - 6 * μ - 4 * μ ^ 2) * (1 + 3 * μ + 32 * μ ^ 2) ^ 2 := by
  have k : (1 - 6 * μ - 4 * μ ^ 2) * (1 + 3 * μ + 32 * μ ^ 2) ^ 2 - 1 = μ ^ 2 * (33 - 270 * μ - 420 * μ ^ 2 - 6912 * μ ^ 3 - 4096 * μ ^ 4) := by ring
  have h1 : μ ≤ 1 / 16 := by linarith
  have h2 : μ ^ 2 ≤ (1 / 16) ^ 2 := pow_le_pow_left₀ m0.le h1 2
  have h3 : μ ^ 3 ≤ (1 / 16) ^ 3 := pow_le_pow_left₀ m0.le h1 3
  have h4 : μ ^ 4 ≤ (1 / 16) ^ 4 := pow_le_pow_left₀ m0.le h1 4
  have : 0 ≤ μ ^ 2 * (33 - 270 * μ - 420 * μ ^ 2 - 6912 * μ ^ 3 - 4096 * μ ^ 4) := mul_nonneg (sq_nonneg _) (by norm_num at h2 h3 h4; linarith)
  linarith

/-- **And by no more than `6πμ + 64πμ²`**, for a body that stays outside eight times the unstable distance. -/
theorem lap_upper (h : Swings μ e) (m1 : 16 * μ ≤ 1) : lap μ e ≤ 2 * π + 6 * π * μ + 64 * π * μ ^ 2 := by
  have m0 := h.pos; have e0 := h.e0; have e1 := h.e1; have o := h.out
  have a0 : 0 < 1 - μ * (6 + 2 * e) := by linarith
  have b0 : 0 < 1 - μ * (6 - 2 * e) := by nlinarith [mul_nonneg m0.le e0]
  have a1 := Real.sqrt_pos.2 a0; have b1 := Real.sqrt_pos.2 b0
  have mp := mean_pos a1 b1
  have ml := le_mean a1 b1
  rw [lap_mean h, div_le_iff₀ mp]
  rw [← Real.sqrt_mul a0.le] at ml
  have c0 : 0 ≤ 1 - 6 * μ - 4 * μ ^ 2 := by nlinarith
  have k1 : 1 - 6 * μ - 4 * μ ^ 2 ≤ √((1 - μ * (6 + 2 * e)) * (1 - μ * (6 - 2 * e))) := by
    refine Real.le_sqrt_of_sq_le ?_
    have e2 : e ^ 2 ≤ 1 := by nlinarith
    have : (1 - μ * (6 + 2 * e)) * (1 - μ * (6 - 2 * e)) - (1 - 6 * μ - 4 * μ ^ 2) ^ 2 = 4 * μ ^ 2 * (2 - e ^ 2 - 12 * μ - 4 * μ ^ 2) := by ring
    have : 0 ≤ 4 * μ ^ 2 * (2 - e ^ 2 - 12 * μ - 4 * μ ^ 2) := mul_nonneg (by positivity) (by nlinarith)
    linarith
  have q0 : 0 < 1 + 3 * μ + 32 * μ ^ 2 := by positivity
  have k2 : 1 ≤ mean (√(1 - μ * (6 + 2 * e))) (√(1 - μ * (6 - 2 * e))) * (1 + 3 * μ + 32 * μ ^ 2) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right ((Real.sqrt_le_sqrt k1).trans ml) q0.le)
    have : 1 ≤ √((1 - 6 * μ - 4 * μ ^ 2) * (1 + 3 * μ + 32 * μ ^ 2) ^ 2) := Real.one_le_sqrt.2 (upper_num m0 m1)
    rwa [Real.sqrt_mul c0, Real.sqrt_sq q0.le] at this
  nlinarith [pi_pos, mul_le_mul_of_nonneg_left k2 (by positivity : 0 ≤ 2 * π)]

/-- **Mercury.** With the measured numbers put in (half the Sun's size `1.476625` km, the orbit's `57 909 050` km and `0.20563`, a lap in `87.9691` days), the closest point moves on by `42.98` seconds of arc
in a hundred years, to within a hundredth. -/
theorem mercury : |(lap (1.476625 / (57909050 * (1 - 0.20563 ^ 2))) 0.20563 - 2 * π) * (648000 / π) * (36525 / 87.9691) - 42.98| < 0.01 := by
  have sw : Swings (1.476625 / (57909050 * (1 - 0.20563 ^ 2))) 0.20563 := by constructor <;> norm_num
  have l := lap_lower sw
  have u := lap_upper sw (by norm_num)
  have hp := pi_pos
  generalize lap (1.476625 / (57909050 * (1 - 0.20563 ^ 2))) 0.20563 = T at *
  have e1 : (T - 2 * π) * (648000 / π) = (T - 2 * π) / π * 648000 := by ring
  have l' : 6 * (1.476625 / (57909050 * (1 - 0.20563 ^ 2))) ≤ (T - 2 * π) / π := by rw [le_div_iff₀ hp]; linarith
  have u' : (T - 2 * π) / π ≤ 6 * (1.476625 / (57909050 * (1 - 0.20563 ^ 2))) + 64 * (1.476625 / (57909050 * (1 - 0.20563 ^ 2))) ^ 2 := by rw [div_le_iff₀ hp]; linarith
  rw [e1, abs_lt]
  generalize (T - 2 * π) / π = x at *
  norm_num at l' u' ⊢
  constructor <;> linarith
end mean

/-! ## 2. Such orbits exist -/

/-- A clock that runs at a rate never below `c`, and the time read from it. -/
theorem exists_clock {k : ℝ → ℝ} (hk : Continuous k) {c : ℝ} (hc : 0 < c) (h : ∀ x, c ≤ k x) :
    ∃ X : ℝ → ℝ, X 0 = 0 ∧ Function.Surjective X ∧ ∀ s, HasDerivAt X (k (X s))⁻¹ s := by
  have d : ∀ x, HasDerivAt (fun x => ∫ u in (0 : ℝ)..x, k u) (k x) x := fun x =>
    intervalIntegral.integral_hasDerivAt_right (hk.intervalIntegrable _ _) (hk.stronglyMeasurableAtFilter _ _) hk.continuousAt
  set T := fun x => ∫ u in (0 : ℝ)..x, k u with hT
  have T0 : T 0 = 0 := intervalIntegral.integral_same
  have mono : StrictMono T := strictMono_of_deriv_pos fun x => by rw [(d x).deriv]; exact hc.trans_le (h x)
  have gr : Monotone fun x => T x - c * x := monotone_of_deriv_nonneg (fun x => ((d x).fun_sub ((hasDerivAt_id' x).const_mul c)).differentiableAt) fun x => by
    rw [((d x).fun_sub ((hasDerivAt_id' x).const_mul c)).deriv]; linarith [h x]
  have onto : Function.Surjective T := by
    have cT : Continuous T := continuous_iff_continuousAt.2 fun x => (d x).continuousAt
    refine cT.surjective (tendsto_atTop_mono' _ ?_ (tendsto_id.const_mul_atTop hc)) (tendsto_atBot_mono' _ ?_ (tendsto_id.const_mul_atBot hc))
    · filter_upwards [eventually_ge_atTop 0] with x hx
      have := gr hx; simp only [T0] at this; simp only [id]; linarith
    · filter_upwards [eventually_le_atBot 0] with x hx
      have := gr hx; simp only [T0] at this; simp only [id]; linarith
  set X := (StrictMono.orderIsoOfSurjective _ mono onto).symm with hX
  have r : ∀ s, T (X s) = s := fun s => (StrictMono.orderIsoOfSurjective _ mono onto).apply_symm_apply s
  have l : ∀ x, X (T x) = x := fun x => (StrictMono.orderIsoOfSurjective _ mono onto).symm_apply_apply x
  refine ⟨X, by have := l 0; rwa [T0] at this, X.surjective, fun s => ?_⟩
  exact HasDerivAt.of_local_left_inverse X.continuous.continuousAt (d (X s)) (hc.trans_le (h _)).ne' (.of_forall r)

/-- **A body that obeys the pull is a geodesic**: a distance with the exact pull and the exact energy, its angle and its time, make an equatorial geodesic of unit mass. -/
theorem geodesic_of {M : ℝ} (hM : 0 < M) {L E : ℝ} {ρ w T φ : ℝ → ℝ} (out : ∀ s, 2 * M < ρ s) (dρ : ∀ s, HasDerivAt ρ (w s) s)
    (dw : ∀ s, HasDerivAt w (-(M / ρ s ^ 2) + L ^ 2 / ρ s ^ 3 - 3 * M * L ^ 2 / ρ s ^ 4) s) (en : ∀ s, w s ^ 2 + Veff M L (ρ s) = E ^ 2)
    (dT : ∀ s, HasDerivAt T (E / (1 - 2 * M / ρ s)) s) (dφ : ∀ s, HasDerivAt φ (L / ρ s ^ 2) s) :
    EqMotion M (fun s => ![T s, ρ s, π / 2, φ s]) univ ∧ ∀ s, angMomZ M 0 (fun s => ![T s, ρ s, π / 2, φ s]) s = L := by
  set γ : ℝ → Coord 4 := fun s => ![T s, ρ s, π / 2, φ s] with hγ
  set u : ℝ → Coord 4 := fun s => ![E / (1 - 2 * M / ρ s), w s, 0, L / ρ s ^ 2] with hu
  have h0 : ∀ s, 0 < ρ s := fun s => by linarith [out s]
  have hg0 : ∀ s, ρ s - 2 * M ≠ 0 := fun s => by have := out s; intro h; linarith
  have hF : ∀ s, 1 - 2 * M / ρ s = (ρ s - 2 * M) / ρ s := fun s => by have := (h0 s).ne'; field_simp
  have hfne : ∀ s, 1 - 2 * M / ρ s ≠ 0 := fun s => by rw [hF]; exact div_ne_zero (hg0 s) (h0 s).ne'
  have hd : ∀ s i, HasDerivAt (fun w => γ w i) (u s i) s := by
    intro s i
    fin_cases i
    · exact dT s
    · exact dρ s
    · exact hasDerivAt_const s (π / 2)
    · exact dφ s
  have hvel : ∀ s, vel γ s = u s := fun s => funext fun i => (hd s i).deriv
  have df : ∀ s, HasDerivAt (fun s => 1 - 2 * M / ρ s) (2 * M / ρ s ^ 2 * w s) s := fun s =>
    ((((dρ s).fun_inv (h0 s).ne').const_mul (2 * M)).const_sub 1).congr_of_eventuallyEq (.of_forall fun u => by simp only [div_eq_mul_inv]) |>.congr_deriv (by have := (h0 s).ne'; field_simp)
  have hT : ∀ s, TwiceDiffAt γ s := by
    intro s
    refine ⟨fun i => (hd s i).differentiableAt, fun i => ?_⟩
    have e : (fun w => vel γ w i) = fun w => u w i := funext fun w => congrFun (hvel w) i
    rw [e]
    fin_cases i
    · exact ((hasDerivAt_const s E).div (df s) (hfne s)).differentiableAt
    · exact (dw s).differentiableAt
    · exact differentiableAt_const _
    · exact ((hasDerivAt_const s L).div ((dρ s).pow 2) (pow_ne_zero 2 (h0 s).ne')).differentiableAt
  have hs1 : ∀ s, sin (γ s 2) = 1 := fun s => by simp [hγ]
  have hdom : ∀ s, γ s ∈ kerrDomain M 0 := fun s => mem_domain_zero hM (out s) (by rw [hs1]; exact one_ne_zero)
  have hmom : ∀ s, mom (kerrBL M 0) γ s = ![-E, w s / (1 - 2 * M / ρ s), 0, L] := by
    intro s
    have h1 := (h0 s).ne'; have h2 := hg0 s
    have e1 : γ s 1 = ρ s := rfl
    rw [mom, hvel s, mom_BL (hdom s).1, hs1, e1, Sig_zero, Del_zero, fW_zero, fX_zero]
    simp only [hu, hF]
    ext i
    fin_cases i <;> simp <;> field_simp
  refine ⟨⟨isOpen_univ, isPreconnected_univ, fun s _ => hT s, fun s _ => ?_, fun s _ => rfl, fun s _ => out s, fun s _ => ?_⟩, fun s => ?_⟩
  · rw [isGeodesicAt_iff_momentum (regular_BL (hdom s)) (hT s)]
    have hme : ∀ l, (fun w => mom (kerrBL M 0) γ w l) = fun s => (![-E, w s / (1 - 2 * M / ρ s), 0, L] : Coord 4) l := fun l =>
      funext fun w => congrFun (hmom w) l
    intro l
    rw [hme l]
    fin_cases l
    · exact (hasDerivAt_const s (-E)).congr_deriv (by simp only [Fin.zero_eta]; rw [force_BL_t, mul_zero])
    · refine ((dw s).div (df s) (hfne s)).congr_deriv ?_
      simp only [Fin.mk_one]
      have e1 : γ s 1 = ρ s := rfl
      rw [force_zero hM (out s) (by rw [hs1]; exact one_ne_zero), hvel s, hs1, e1]
      simp only [hu]
      have h1 := (h0 s).ne'; have h2 := hg0 s; have h5 := en s
      unfold Veff at h5
      rw [hF] at h5 ⊢
      simp
      generalize w s = w at *
      generalize ρ s = r at *
      have h6 : E ^ 2 = w ^ 2 + (r - 2 * M) / r * (1 + L ^ 2 / r ^ 2) := by linarith
      rw [div_pow E, h6]
      have h2' : r - M * 2 ≠ 0 := by rwa [mul_comm M 2]
      field_simp
      ring
    · refine (hasDerivAt_const s (0 : ℝ)).congr_deriv ?_
      simp only [Fin.reduceFinMk]
      have e2 : γ s 2 = π / 2 := rfl
      rw [force_BL_θ (hdom s), e2, fBθ_equator]; simp
    · exact (hasDerivAt_const s L).congr_deriv (by simp only [Fin.reduceFinMk]; rw [force_BL_φ, mul_zero])
  · have e1 : γ s 1 = ρ s := rfl
    rw [massSq, quad_zero hM (out s), hvel s, hs1, e1]
    have h1 := (h0 s).ne'; have h3 := hfne s; have h5 := en s
    unfold Veff at h5
    simp only [hu]
    generalize 1 - 2 * M / ρ s = f at *
    simp
    have h6 : E ^ 2 = w s ^ 2 + f * (1 + L ^ 2 / ρ s ^ 2) := h5.symm
    field_simp
    field_simp at h6
    linear_combination h6
  · rw [angMomZ_eq_mom, hmom s]; rfl

/-- The curve's own speed along the radius, and its rate: Newton's pull, the swing across, and the new part. -/
theorem arc_pull {M p e L : ℝ} (p0 : 0 < p) (sw : Swings (M / p) e) (hp : L ^ 2 * (p - M * (3 + e ^ 2)) = M * p ^ 2) {X : ℝ → ℝ}
    (hX : ∀ s, HasDerivAt X (L * √(rate2 (M / p) e (X s)) * (1 + e * cos (X s)) ^ 2 / p ^ 2) s) (s : ℝ) :
    HasDerivAt (fun s => p / (1 + e * cos (X s))) (L * e / p * (sin (X s) * √(rate2 (M / p) e (X s)))) s ∧
      HasDerivAt (fun s => L * e / p * (sin (X s) * √(rate2 (M / p) e (X s))))
        (-(M / (p / (1 + e * cos (X s))) ^ 2) + L ^ 2 / (p / (1 + e * cos (X s))) ^ 3 - 3 * M * L ^ 2 / (p / (1 + e * cos (X s))) ^ 4) s := by
  have u0 : 0 < 1 + e * cos (X s) := by nlinarith [neg_one_le_cos (X s), sw.e0, sw.e1]
  have r0 := (rate2_pos sw (X s)).1
  have q0 := Real.sqrt_pos.2 r0
  have q := Real.sq_sqrt r0.le
  constructor
  · have d : HasDerivAt (fun s => 1 + e * cos (X s)) (e * (-sin (X s) * (L * √(rate2 (M / p) e (X s)) * (1 + e * cos (X s)) ^ 2 / p ^ 2))) s := ((hX s).cos.const_mul e).const_add 1
    refine ((d.fun_inv u0.ne').const_mul p).congr_deriv ?_ |>.congr_of_eventuallyEq (.of_forall fun u => by simp only [div_eq_mul_inv])
    field_simp
  · have r : HasDerivAt (fun s => rate2 (M / p) e (X s)) (-(2 * (M / p) * e * (-sin (X s) * (L * √(rate2 (M / p) e (X s)) * (1 + e * cos (X s)) ^ 2 / p ^ 2)))) s :=
      ((hX s).cos.const_mul (2 * (M / p) * e)).const_sub (1 - 6 * (M / p))
    refine (((hX s).sin.fun_mul (r.sqrt r0.ne')).const_mul (L * e / p)).congr_deriv ?_
    have sc := sin_sq_add_cos_sq (X s)
    generalize hw : √(rate2 (M / p) e (X s)) = w at *
    rw [rate2] at q
    generalize sin (X s) = a at *
    generalize cos (X s) = c at *
    have hq : w ^ 2 * p = p - 6 * M - 2 * M * e * c := by rw [q]; field_simp
    have hM : M * p ^ 2 = L ^ 2 * (p - M * (3 + e ^ 2)) := hp.symm
    field_simp
    linear_combination L ^ 2 * e * c * hq + L ^ 2 * M * e ^ 2 * sc + hM

/-- **Every such orbit is there**, for all time: for every closest distance outside the unstable circle and every `e < 1`, a body of unit mass that swings between `p/(1 + e)` and `p/(1 − e)` for ever. -/
theorem exists_orbit {M p e : ℝ} (hM : 0 < M) (p0 : 0 < p) (sw : Swings (M / p) e) :
    ∃ γ : ℝ → Coord 4, EqMotion M γ univ ∧ γ 0 1 = p / (1 + e) ∧ vel γ 0 1 = 0 ∧ (∃ t, γ t 1 = p / (1 - e) ∧ vel γ t 1 = 0) ∧
      ∀ t, 0 < angMomZ M 0 γ t ∧ angMomZ M 0 γ t ^ 2 * (p - M * (3 + e ^ 2)) = M * p ^ 2 := by
  have e0 := sw.e0; have e1 := sw.e1
  have o : M * (6 + 2 * e) < p := by have := sw.out; rwa [div_mul_eq_mul_div, div_lt_one p0] at this
  have e2 : e ^ 2 ≤ e := by nlinarith
  have D : 0 < p - M * (3 + e ^ 2) := by nlinarith
  set L := √(M * p ^ 2 / (p - M * (3 + e ^ 2))) with hLd
  have L0 : 0 < L := Real.sqrt_pos.2 (by positivity)
  have hp : L ^ 2 * (p - M * (3 + e ^ 2)) = M * p ^ 2 := by rw [hLd, Real.sq_sqrt (by positivity), div_mul_cancel₀ _ D.ne']
  have up : ∀ χ, 0 < 1 + e * cos χ := fun χ => by nlinarith [neg_one_le_cos χ]
  have uq : ∀ χ, 1 + e * cos χ ≤ 2 := fun χ => by nlinarith [cos_le_one χ]
  have rt := fun χ => Real.sqrt_pos.2 (rate2_pos sw χ).1
  obtain ⟨X, X0, Xs, hX⟩ := exists_clock (k := fun χ => p ^ 2 / (L * (1 + e * cos χ) ^ 2) * (√(rate2 (M / p) e χ))⁻¹) (c := p ^ 2 / (L * 4))
    ((continuous_const.div (by fun_prop) fun χ => by have := up χ; positivity).mul (root_cont sw)) (by positivity) fun χ => by
      have a : p ^ 2 / (L * 4) ≤ p ^ 2 / (L * (1 + e * cos χ) ^ 2) := by
        have := up χ
        exact div_le_div_of_nonneg_left (by positivity) (by positivity) (mul_le_mul_of_nonneg_left (by nlinarith [uq χ]) L0.le)
      have b := one_le_root sw χ
      have := up χ
      calc p ^ 2 / (L * 4) = p ^ 2 / (L * 4) * 1 := (mul_one _).symm
        _ ≤ _ := mul_le_mul a b zero_le_one (by positivity)
  have hX' : ∀ s, HasDerivAt X (L * √(rate2 (M / p) e (X s)) * (1 + e * cos (X s)) ^ 2 / p ^ 2) s := fun s => (hX s).congr_deriv (by
    have := up (X s); have := rt (X s); field_simp)
  have A := arc_pull p0 sw hp hX'
  set ρ := fun s => p / (1 + e * cos (X s)) with hρ
  set w := fun s => L * e / p * (sin (X s) * √(rate2 (M / p) e (X s))) with hw
  have out : ∀ s, 2 * M < ρ s := fun s => by
    have := up (X s)
    rw [hρ]; simp only; rw [lt_div_iff₀ this]; nlinarith [uq (X s)]
  set V := Veff M L (p / (1 + e)) with hVd
  have v0 : 0 ≤ V := by
    have h2 : 2 * M / (p / (1 + e)) ≤ 1 := by rw [div_le_one (by positivity), le_div_iff₀ (by positivity)]; nlinarith
    exact mul_nonneg (by linarith) (by positivity)
  have en : ∀ s, w s ^ 2 + Veff M L (ρ s) = √V ^ 2 := fun s => by
    have u := up (X s)
    have q := Real.sq_sqrt (rate2_pos sw (X s)).1.le
    have sc := sin_sq_add_cos_sq (X s)
    rw [Real.sq_sqrt v0, hVd, hw, hρ]; simp only
    generalize √(rate2 (M / p) e (X s)) = y at *
    rw [rate2] at q
    have hq : y ^ 2 * p = p - 6 * M - 2 * M * e * cos (X s) := by rw [q]; field_simp
    generalize sin (X s) = a at *
    generalize cos (X s) = c at *
    have n1 : (1 + e : ℝ) ≠ 0 := by positivity
    unfold Veff
    field_simp
    linear_combination (L ^ 2 * e ^ 2 * a ^ 2) * hq + L ^ 2 * e ^ 2 * (p - 6 * M - 2 * M * e * c) * sc + 2 * e * (c - 1) * hp
  have ρc : Continuous ρ := continuous_iff_continuousAt.2 fun s => (A s).1.continuousAt
  have ρ0 : ∀ s, 0 < ρ s := fun s => by linarith [out s]
  have fn : ∀ s, 1 - 2 * M / ρ s ≠ 0 := fun s => by
    have : 2 * M / ρ s < 1 := by rw [div_lt_one (ρ0 s)]; exact out s
    intro q; linarith
  have c1 : Continuous fun s => √V / (1 - 2 * M / ρ s) := continuous_const.div (continuous_const.sub (continuous_const.div ρc fun s => (ρ0 s).ne')) fn
  have c2 : Continuous fun s => L / ρ s ^ 2 := continuous_const.div (ρc.pow 2) fun s => pow_ne_zero 2 (ρ0 s).ne'
  obtain ⟨g1, g2⟩ := geodesic_of hM (T := fun s => ∫ u in (0 : ℝ)..s, √V / (1 - 2 * M / ρ u)) (φ := fun s => ∫ u in (0 : ℝ)..s, L / ρ u ^ 2) out (fun s => (A s).1)
    (fun s => (A s).2) en (fun s => intervalIntegral.integral_hasDerivAt_right (c1.intervalIntegrable _ _) (c1.stronglyMeasurableAtFilter _ _) c1.continuousAt)
    (fun s => intervalIntegral.integral_hasDerivAt_right (c2.intervalIntegrable _ _) (c2.stronglyMeasurableAtFilter _ _) c2.continuousAt)
  have vl : ∀ s, vel (fun s => ![∫ u in (0 : ℝ)..s, √V / (1 - 2 * M / ρ u), ρ s, π / 2, ∫ u in (0 : ℝ)..s, L / ρ u ^ 2]) s 1 = w s := fun s => (A s).1.deriv
  obtain ⟨t, ht⟩ := Xs π
  refine ⟨_, g1, ?_, ?_, ⟨t, ?_, ?_⟩, fun t => ⟨by rw [g2]; exact L0, by rw [g2]; exact hp⟩⟩
  · show ρ 0 = _; simp only [hρ, X0, cos_zero, mul_one]
  · rw [vl]; simp only [hw, X0, sin_zero, zero_mul, mul_zero]
  · show ρ t = _; simp only [hρ, ht, cos_pi, mul_neg, mul_one, ← sub_eq_add_neg]
  · rw [vl]; simp only [hw, ht, sin_pi, zero_mul, mul_zero]

/-! ## 3. Every orbit -/

/-- **Every orbit that turns at two distances is back at its closest exactly after whole laps**, and a lap is a whole turn over Gauss's mean of the two rates. Nothing is left out: this is the hole's own geodesic. -/
theorem every_lap {M : ℝ} {γ : ℝ → Coord 4} {S : Set ℝ} (hM : 0 < M) (h : EqMotion M γ S) {t₁ t₂ : ℝ} (h1 : t₁ ∈ S) (h2 : t₂ ∈ S) (v1 : vel γ t₁ 1 = 0) (v2 : vel γ t₂ 1 = 0) (lt : γ t₁ 1 < γ t₂ 1) :
    ∃ p e, 0 < p ∧ 0 < e ∧ e < 1 ∧ M * (6 + 2 * e) < p ∧ γ t₁ 1 = p / (1 + e) ∧ γ t₂ 1 = p / (1 - e) ∧
      ∀ t ∈ S, γ t 1 = γ t₁ 1 ↔ ∃ n : ℤ, γ t 3 - γ t₁ 3 = n * (2 * π / mean (√(1 - M / p * (6 + 2 * e))) (√(1 - M / p * (6 - 2 * e)))) := by
  obtain ⟨p, e, sw, p0, e0, r1, r2, -, -, H⟩ := every_orbit hM h h1 h2 v1 v2 lt
  refine ⟨p, e, p0, e0, sw.e1, ?_, r1, r2, fun t ht => by rw [H t ht, lap_mean sw]⟩
  have := sw.out; rwa [div_mul_eq_mul_div, div_lt_one p0] at this

end RH.PairWaves.Drift

end

#print axioms RH.PairWaves.Drift.lap_mean
#print axioms RH.PairWaves.Drift.lap_lower
#print axioms RH.PairWaves.Drift.lap_upper
#print axioms RH.PairWaves.Drift.mercury
#print axioms RH.PairWaves.Drift.exists_clock
#print axioms RH.PairWaves.Drift.geodesic_of
#print axioms RH.PairWaves.Drift.arc_pull
#print axioms RH.PairWaves.Drift.exists_orbit
#print axioms RH.PairWaves.Drift.every_lap
