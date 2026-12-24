import Vendor.Whole.Dec21.BilliardBound.WaveDoor
import Vendor.Whole.Dec21.BilliardBound.ReflectionGroup

/-!
# The strong minimum principle on the table

* `zero_near`: a nonnegative `C²` function `h` on an open set of the plane with `h_xx + h_yy ≤ 0` that vanishes at a point
  vanishes near it (Hopf's barrier `e^{−a|z − q|²} − e^{−aρ²}`).
* `isPreconnected_tile`: the open table is connected.
* `zero_on_tile`: such a function on the table that vanishes at one point of it is zero.

On the proof path: the lowest state of one point of space has no zeros, so that it is unique.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.GravityLaw.ManyPoints

open Set Filter RH.BilliardBound

open scoped Topology

/-! ## 1. One variable -/

/-- At a local minimum the second derivative is nonnegative. -/
theorem second_nonneg {f f' : ℝ → ℝ} {f'' x : ℝ} (h1 : ∀ᶠ t in 𝓝 x, HasDerivAt f (f' t) t) (h2 : HasDerivAt f' f'' x)
    (hm : IsLocalMin f x) : 0 ≤ f'' := by
  by_contra hc
  push Not at hc
  have h0 : f' x = 0 := hm.hasDerivAt_eq_zero h1.self_of_nhds
  have h3 : ∀ᶠ t in 𝓝[>] x, f' t < 0 := by
    have h4 := (hasDerivAt_iff_tendsto_slope.1 h2).eventually (gt_mem_nhds hc)
    have h5 : 𝓝[>] x ≤ 𝓝[≠] x := nhdsWithin_mono x fun t (ht : x < t) => ht.ne'
    filter_upwards [h5 h4, self_mem_nhdsWithin] with t ht htx
    have htx' : 0 < t - x := sub_pos.2 htx
    rw [slope_def_field, h0, sub_zero, div_neg_iff] at ht
    rcases ht with ht | ht
    · linarith [ht.2]
    · exact ht.1
  have h6 : ∀ᶠ t in 𝓝[>] x, HasDerivAt f (f' t) t ∧ f x ≤ f t := (h1.and hm).filter_mono nhdsWithin_le_nhds
  obtain ⟨b, hb, hb'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (h3.and h6)
  have hb0 : x < b := hb
  set c := (x + b) / 2 with hcdef
  have hc1 : x < c := by linarith
  have hc2 : c < b := by linarith
  have hcont : ContinuousOn f (Icc x c) := fun t ht => by
    rcases ht.1.eq_or_lt with e | e
    · rw [← e]; exact h1.self_of_nhds.continuousAt.continuousWithinAt
    · exact (hb' ⟨e, ht.2.trans_lt hc2⟩).2.1.continuousAt.continuousWithinAt
  obtain ⟨t, ht, e⟩ := exists_hasDerivAt_eq_slope f f' hc1 hcont fun t ht => (hb' ⟨ht.1, ht.2.trans hc2⟩).2.1
  have h7 := (hb' ⟨ht.1, ht.2.trans hc2⟩).1
  have h8 := (hb' ⟨hc1, hc2⟩).2.2
  rw [e, div_neg_iff] at h7
  rcases h7 with h7 | h7 <;> linarith [h7.1, h7.2]

/-! ## 2. In the plane -/

/-- The data of a real `C²` function near the points of a set: partial derivatives along the axes and in every direction. -/
structure Second (h hx hxx hy hyy : ℂ → ℝ) (Ω : Set ℂ) : Prop where
  dx : ∀ z ∈ Ω, HasDerivAt (fun t : ℝ => h (z + t)) (hx z) 0
  dxx : ∀ z ∈ Ω, HasDerivAt (fun t : ℝ => hx (z + t)) (hxx z) 0
  dy : ∀ z ∈ Ω, HasDerivAt (fun t : ℝ => h (z + t * Complex.I)) (hy z) 0
  dyy : ∀ z ∈ Ω, HasDerivAt (fun t : ℝ => hy (z + t * Complex.I)) (hyy z) 0
  diff : ∀ z ∈ Ω, DifferentiableAt ℝ h z

theorem shift_deriv {f f' : ℂ → ℝ} {Ω : Set ℂ} (hΩ : IsOpen Ω) {e : ℂ}
    (hd : ∀ z ∈ Ω, HasDerivAt (fun t : ℝ => f (z + t * e)) (f' z) 0) {z : ℂ} (hz : z ∈ Ω) :
    ∀ᶠ t : ℝ in 𝓝 0, HasDerivAt (fun t : ℝ => f (z + t * e)) (f' (z + t * e)) t := by
  have hc : Continuous fun t : ℝ => z + t * e := by fun_prop
  have h1 : ∀ᶠ t : ℝ in 𝓝 0, z + t * e ∈ Ω := hc.continuousAt.eventually_mem (hΩ.mem_nhds (by simpa using hz))
  filter_upwards [h1] with t ht
  have h2 := hd _ ht
  have h3 : HasDerivAt (fun s : ℝ => s - t) 1 t := (hasDerivAt_id t).sub_const t
  have h4 : HasDerivAt (fun t' : ℝ => f (z + t * e + t' * e)) (f' (z + t * e)) (t - t) := by rwa [sub_self]
  have h5 := HasDerivAt.comp (h₂ := fun t' : ℝ => f (z + t * e + t' * e)) (h := fun s : ℝ => s - t) t h4 h3
  rw [mul_one] at h5
  refine h5.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
  show f _ = f _
  congr 1
  push_cast
  ring

theorem Second.min_nonneg {h hx hxx hy hyy : ℂ → ℝ} {Ω : Set ℂ} (H : Second h hx hxx hy hyy Ω) (hΩ : IsOpen Ω) {z : ℂ}
    (hz : z ∈ Ω) (hm : IsLocalMin h z) : 0 ≤ hxx z + hyy z := by
  have h1 : IsLocalMin (fun t : ℝ => h (z + t * (1 : ℂ))) 0 := by
    have hc : ContinuousAt (fun t : ℝ => z + t * (1 : ℂ)) 0 := by fun_prop
    have : IsLocalMin h (z + ((0 : ℝ) : ℂ) * 1) := by simpa using hm
    exact hc.eventually this
  have h2 : IsLocalMin (fun t : ℝ => h (z + t * Complex.I)) 0 := by
    have hc : ContinuousAt (fun t : ℝ => z + t * Complex.I) 0 := by fun_prop
    have : IsLocalMin h (z + ((0 : ℝ) : ℂ) * Complex.I) := by simpa using hm
    exact hc.eventually this
  have a := second_nonneg (shift_deriv hΩ (e := 1) (fun z hz => by simpa using H.dx z hz) hz)
    (by simpa using H.dxx z hz) h1
  have b := second_nonneg (shift_deriv hΩ (e := Complex.I) H.dy hz) (H.dyy z hz) h2
  linarith

/-- Hopf's barrier. -/
def barrier (a ρ : ℝ) (q z : ℂ) : ℝ :=
  Real.exp (-a * ((z.re - q.re) ^ 2 + (z.im - q.im) ^ 2)) - Real.exp (-a * ρ ^ 2)

theorem barrier_second (a ρ : ℝ) (q : ℂ) : Second (barrier a ρ q)
    (fun z => -2 * a * (z.re - q.re) * Real.exp (-a * ((z.re - q.re) ^ 2 + (z.im - q.im) ^ 2)))
    (fun z => (4 * a ^ 2 * (z.re - q.re) ^ 2 - 2 * a) * Real.exp (-a * ((z.re - q.re) ^ 2 + (z.im - q.im) ^ 2)))
    (fun z => -2 * a * (z.im - q.im) * Real.exp (-a * ((z.re - q.re) ^ 2 + (z.im - q.im) ^ 2)))
    (fun z => (4 * a ^ 2 * (z.im - q.im) ^ 2 - 2 * a) * Real.exp (-a * ((z.re - q.re) ^ 2 + (z.im - q.im) ^ 2)))
    univ := by
  have key : ∀ u v : ℝ, HasDerivAt (fun t : ℝ => Real.exp (-a * ((u + t) ^ 2 + v ^ 2)))
      (-2 * a * u * Real.exp (-a * (u ^ 2 + v ^ 2))) 0 := fun u v => by
    have h1 : HasDerivAt (fun t : ℝ => -a * ((u + t) ^ 2 + v ^ 2)) (-a * (2 * u)) 0 := by
      have h2 := (((hasDerivAt_id (0 : ℝ)).const_add u).pow 2).add_const (v ^ 2) |>.const_mul (-a)
      refine h2.congr_deriv ?_
      simp
    refine h1.exp.congr_deriv ?_
    simp only [add_zero]
    ring
  have key2 : ∀ u v : ℝ, HasDerivAt (fun t : ℝ => -2 * a * (u + t) * Real.exp (-a * ((u + t) ^ 2 + v ^ 2)))
      ((4 * a ^ 2 * u ^ 2 - 2 * a) * Real.exp (-a * (u ^ 2 + v ^ 2))) 0 := fun u v => by
    have h2 := (((hasDerivAt_id (0 : ℝ)).const_add u).const_mul (-2 * a)).mul (key u v)
    refine h2.congr_deriv ?_
    simp only [id, add_zero]
    ring
  have ex : ∀ (z : ℂ) (t : ℝ), (z + t).re - q.re = z.re - q.re + t ∧ (z + t).im - q.im = z.im - q.im := fun z t => by
    simp; ring
  have ey : ∀ (z : ℂ) (t : ℝ), (z + t * Complex.I).re - q.re = z.re - q.re ∧
      (z + t * Complex.I).im - q.im = z.im - q.im + t := fun z t => by
    simp; ring
  refine ⟨fun z _ => ?_, fun z _ => ?_, fun z _ => ?_, fun z _ => ?_, fun z _ => ?_⟩
  · simp only [barrier, (ex z _).1, (ex z _).2]
    exact (key _ _).sub_const _
  · simp only [(ex z _).1, (ex z _).2]
    exact key2 _ _
  · simp only [barrier, (ey z _).1, (ey z _).2, add_comm ((z.re - q.re) ^ 2)]
    exact (key _ _).sub_const _
  · simp only [(ey z _).1, (ey z _).2, add_comm ((z.re - q.re) ^ 2)]
    exact key2 _ _
  · unfold barrier
    fun_prop

theorem normSq_eq (z q : ℂ) : (z.re - q.re) ^ 2 + (z.im - q.im) ^ 2 = dist z q ^ 2 := by
  rw [dist_eq_norm, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp; ring

/-- **A nonnegative function with nonpositive Laplacian that vanishes at a point vanishes near it.** -/
theorem zero_near {h hx hxx hy hyy : ℂ → ℝ} {Ω : Set ℂ} (H : Second h hx hxx hy hyy Ω) (hΩ : IsOpen Ω)
    (h0 : ∀ z ∈ Ω, 0 ≤ h z) (hΔ : ∀ z ∈ Ω, hxx z + hyy z ≤ 0) {p : ℂ} (hp : p ∈ Ω) (hp0 : h p = 0) :
    ∀ᶠ z in 𝓝 p, h z = 0 := by
  obtain ⟨R, hR, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hΩ.mem_nhds hp)
  have hcont : ContinuousOn h Ω := fun z hz => (H.diff z hz).continuousAt.continuousWithinAt
  filter_upwards [Metric.ball_mem_nhds p (half_pos hR)] with q hq
  by_contra hq0
  have hqR : dist q p < R / 2 := hq
  -- the nearest zero
  let S : Set ℂ := Metric.closedBall p R ∩ h ⁻¹' {0}
  have hS : IsCompact S := (isCompact_closedBall p R).of_isClosed_subset
    ((hcont.mono hball).preimage_isClosed_of_isClosed Metric.isClosed_closedBall isClosed_singleton) inter_subset_left
  have hpS : p ∈ S := ⟨Metric.mem_closedBall_self hR.le, hp0⟩
  obtain ⟨p', hp', hmin⟩ := hS.exists_isMinOn ⟨p, hpS⟩ (continuous_id.dist (continuous_const (y := q))).continuousOn
  set ρ := dist p' q with hρ
  have hρ1 : ρ ≤ dist p q := hmin hpS
  have hρR : ρ < R / 2 := hρ1.trans_lt (by rwa [dist_comm])
  have hρ0 : 0 < ρ := dist_pos.2 fun e => hq0 (by rw [← e]; exact hp'.2)
  have hin : ∀ z, dist z q ≤ ρ → z ∈ Metric.ball p R := fun z hz => by
    have := dist_triangle z q p
    show dist z p < R
    linarith
  have hinΩ : ∀ z, dist z q ≤ ρ → z ∈ Ω := fun z hz => hball (Metric.ball_subset_closedBall (hin z hz))
  have hpos : ∀ z, dist z q < ρ → 0 < h z := fun z hz => by
    refine lt_of_le_of_ne (h0 z (hinΩ z hz.le)) fun e => ?_
    have : ρ ≤ dist z q := hmin ⟨Metric.ball_subset_closedBall (hin z hz.le), e.symm⟩
    linarith
  -- the minimum on the inner circle
  obtain ⟨w, hw, hwm⟩ := (isCompact_sphere q (ρ / 2)).exists_isMinOn (NormedSpace.sphere_nonempty.2 (by positivity))
    (hcont.mono fun z hz => hinΩ z (by rw [Metric.mem_sphere.1 hz]; linarith))
  have hm : 0 < h w := hpos w (by rw [Metric.mem_sphere.1 hw]; linarith)
  set a := 8 / ρ ^ 2 with ha
  have ha0 : 0 < a := by positivity
  let φ : ℂ → ℝ := fun z => h z - h w * barrier a ρ q z
  let A : Set ℂ := {z | ρ / 2 ≤ dist z q ∧ dist z q ≤ ρ}
  have hA : IsCompact A := (isCompact_closedBall q ρ).of_isClosed_subset
    ((isClosed_le continuous_const (continuous_id.dist continuous_const)).inter
      (isClosed_le (continuous_id.dist continuous_const) continuous_const)) fun z hz => hz.2
  have hAΩ : ∀ z ∈ A, z ∈ Ω := fun z hz => hinΩ z hz.2
  have hbd := barrier_second a ρ q
  have hbc : Continuous (barrier a ρ q) := continuous_iff_continuousAt.2 fun z => (hbd.diff z trivial).continuousAt
  have hφc : ContinuousOn φ A := (hcont.mono hAΩ).sub (continuous_const.mul hbc).continuousOn
  have hbz : ∀ z, barrier a ρ q z = Real.exp (-a * dist z q ^ 2) - Real.exp (-a * ρ ^ 2) := fun z => by
    rw [barrier, normSq_eq]
  have hφ : ∀ z ∈ A, 0 ≤ φ z := by
    obtain ⟨z1, hz1, hzm⟩ := hA.exists_isMinOn ⟨w, by rw [Metric.mem_sphere.1 hw], by rw [Metric.mem_sphere.1 hw]; linarith⟩ hφc
    suffices 0 ≤ φ z1 from fun z hz => this.trans (hzm hz)
    by_contra hneg
    push Not at hneg
    have hz1Ω := hAΩ z1 hz1
    have h1 : dist z1 q ≠ ρ := fun e => by
      have : φ z1 = h z1 := by simp only [φ, hbz, e]; ring
      rw [this] at hneg
      exact absurd (h0 z1 hz1Ω) (not_le.2 hneg)
    have h2 : dist z1 q ≠ ρ / 2 := fun e => by
      have h3 : h w ≤ h z1 := hwm (Metric.mem_sphere.2 e)
      have h4 : barrier a ρ q z1 ≤ 1 := by
        rw [hbz]
        have h5 : Real.exp (-a * dist z1 q ^ 2) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg (dist z1 q)])
        linarith [Real.exp_pos (-a * ρ ^ 2)]
      have : h w * barrier a ρ q z1 ≤ h w := by nlinarith
      simp only [φ] at hneg
      linarith
    have h3 : ρ / 2 < dist z1 q := lt_of_le_of_ne hz1.1 (Ne.symm h2)
    have h4 : dist z1 q < ρ := lt_of_le_of_ne hz1.2 h1
    have hloc : IsLocalMin φ z1 := by
      have : A ∈ 𝓝 z1 := mem_of_superset (((isOpen_lt continuous_const (continuous_id.dist continuous_const)).inter
        (isOpen_lt (continuous_id.dist continuous_const) continuous_const)).mem_nhds ⟨h3, h4⟩)
          fun z hz => ⟨le_of_lt hz.1, le_of_lt hz.2⟩
      exact hzm.isLocalMin this
    have hφ2 : Second φ (fun z => hx z - h w * _) (fun z => hxx z - h w * _) (fun z => hy z - h w * _)
        (fun z => hyy z - h w * _) Ω :=
      ⟨fun z hz => (H.dx z hz).sub ((hbd.dx z trivial).const_mul _),
        fun z hz => (H.dxx z hz).sub ((hbd.dxx z trivial).const_mul _),
        fun z hz => (H.dy z hz).sub ((hbd.dy z trivial).const_mul _),
        fun z hz => (H.dyy z hz).sub ((hbd.dyy z trivial).const_mul _),
        fun z hz => (H.diff z hz).sub ((hbd.diff z trivial).const_mul _)⟩
    have h5 := hφ2.min_nonneg hΩ hz1Ω hloc
    have h6 := hΔ z1 hz1Ω
    have hE := Real.exp_pos (-a * ((z1.re - q.re) ^ 2 + (z1.im - q.im) ^ 2))
    have h7 : 0 < 4 * a ^ 2 * (z1.re - q.re) ^ 2 - 2 * a + (4 * a ^ 2 * (z1.im - q.im) ^ 2 - 2 * a) := by
      have e : 4 * a ^ 2 * (z1.re - q.re) ^ 2 - 2 * a + (4 * a ^ 2 * (z1.im - q.im) ^ 2 - 2 * a) =
          4 * a * (a * dist z1 q ^ 2 - 1) := by rw [← normSq_eq]; ring
      rw [e]
      have h8 : a * (ρ / 2) ^ 2 = 2 := by rw [ha]; field_simp; norm_num
      have h9 : (ρ / 2) ^ 2 < dist z1 q ^ 2 := pow_lt_pow_left₀ h3 (by positivity) two_ne_zero
      have h10 := mul_lt_mul_of_pos_left h9 ha0
      have : 0 < a * dist z1 q ^ 2 - 1 := by linarith
      positivity
    have h11 := mul_pos hm (mul_pos h7 hE)
    nlinarith
  -- the derivative at the nearest zero
  have hp'Ω : p' ∈ Ω := hinΩ p' le_rfl
  have hloc : IsLocalMin h p' := by
    filter_upwards [hΩ.mem_nhds hp'Ω] with z hz
    rw [show h p' = 0 from hp'.2]; exact h0 z hz
  let ℓ : ℝ → ℂ := fun t => p' + t * (q - p')
  have hℓ : HasDerivAt ℓ (q - p') 0 := by
    have := ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const (q - p')).const_add p'
    simpa [ℓ] using this
  have hℓ0 : ℓ 0 = p' := by simp [ℓ]
  have hd1 : HasDerivAt (fun t => h (ℓ t)) 0 0 := by
    have hf : fderiv ℝ h p' = 0 := hloc.fderiv_eq_zero
    have h1 : HasFDerivAt h (0 : ℂ →L[ℝ] ℝ) (ℓ 0) := by rw [hℓ0, ← hf]; exact (H.diff p' hp'Ω).hasFDerivAt
    exact (h1.comp_hasDerivAt (0 : ℝ) hℓ).congr_deriv (by simp)
  have hdist : ∀ t : ℝ, dist (ℓ t) q ^ 2 = (1 - t) ^ 2 * ρ ^ 2 := fun t => by
    have : ℓ t - q = ((1 - t : ℝ) : ℂ) * (p' - q) := by simp only [ℓ]; push_cast; ring
    rw [dist_eq_norm, this, norm_mul, Complex.norm_real, mul_pow, Real.norm_eq_abs, sq_abs, ← dist_eq_norm]
  let β : ℝ → ℝ := fun t => Real.exp (-a * ((1 - t) ^ 2 * ρ ^ 2)) - Real.exp (-a * ρ ^ 2)
  have hβ : HasDerivAt β (2 * a * ρ ^ 2 * Real.exp (-a * ρ ^ 2)) 0 := by
    have h1 : HasDerivAt (fun t : ℝ => -a * ((1 - t) ^ 2 * ρ ^ 2)) (2 * a * ρ ^ 2) 0 := by
      have h2 := ((((hasDerivAt_id (0 : ℝ)).const_sub 1).pow 2).mul_const (ρ ^ 2)).const_mul (-a)
      refine h2.congr_deriv ?_
      simp; ring
    refine (h1.exp.sub_const _).congr_deriv ?_
    simp; ring
  have hge : ∀ᶠ t in 𝓝[>] (0 : ℝ), h w * β t ≤ h (ℓ t) := by
    have : Ioo (0 : ℝ) (1 / 2) ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT (by norm_num)
    filter_upwards [this] with t ht
    have hd : dist (ℓ t) q = (1 - t) * ρ := by
      have h1 := hdist t
      rw [← mul_pow] at h1
      exact (pow_left_inj₀ dist_nonneg (mul_nonneg (by linarith [ht.2]) hρ0.le) two_ne_zero).1 h1
    have hAt : ℓ t ∈ A := by
      constructor <;> rw [hd]
      · nlinarith [ht.2]
      · nlinarith [ht.1]
    have h2 := hφ _ hAt
    simp only [φ, hbz, hdist] at h2
    simp only [β]
    linarith
  have hlim : h w * (2 * a * ρ ^ 2 * Real.exp (-a * ρ ^ 2)) ≤ 0 := by
    have hn : 𝓝[>] (0 : ℝ) ≤ 𝓝[≠] 0 := nhdsWithin_mono _ fun t (ht : (0 : ℝ) < t) => ht.ne'
    have hs1 := (hasDerivAt_iff_tendsto_slope.1 (hβ.const_mul (h w))).mono_left hn
    have hs2 := (hasDerivAt_iff_tendsto_slope.1 hd1).mono_left hn
    refine le_of_tendsto_of_tendsto hs1 hs2 ?_
    filter_upwards [hge, self_mem_nhdsWithin] with t ht ht0
    have ht0' : (0 : ℝ) < t := ht0
    have hb0 : β 0 = 0 := by simp [β]
    have hh0 : h (ℓ 0) = 0 := by rw [hℓ0]; exact hp'.2
    rw [slope_def_field, slope_def_field, hb0, hh0, mul_zero, sub_zero, sub_zero, sub_zero]
    exact div_le_div_of_nonneg_right ht ht0'.le
  have : 0 < h w * (2 * a * ρ ^ 2 * Real.exp (-a * ρ ^ 2)) := by positivity
  linarith

/-! ## 3. On the table -/

/-- The open table in the complex coordinate. -/
def tileC : Set ℂ := {z | 0 < z.re ∧ z.re < 1 / 2 ∧ 1 < Complex.normSq z ∧ 0 < z.im}

theorem isOpen_tileC : IsOpen tileC :=
  (isOpen_lt continuous_const Complex.continuous_re).inter ((isOpen_lt Complex.continuous_re continuous_const).inter
    ((isOpen_lt continuous_const Complex.continuous_normSq).inter (isOpen_lt continuous_const Complex.continuous_im)))

/-- **The open table is connected.** -/
theorem isPreconnected_tileC : IsPreconnected tileC := by
  let f : ℝ × ℝ → ℂ := fun p => p.1 + (√(1 - p.1 ^ 2) + p.2 : ℝ) * Complex.I
  have hf : Continuous f := by fun_prop
  have h1 : IsPreconnected (Ioo (0 : ℝ) (1 / 2) ×ˢ Ioi (0 : ℝ)) := (convex_Ioo _ _).isPreconnected.prod (convex_Ioi _).isPreconnected
  have e : tileC = f '' (Ioo (0 : ℝ) (1 / 2) ×ˢ Ioi (0 : ℝ)) := by
    ext z
    constructor
    · rintro ⟨a, b, c, d⟩
      refine ⟨(z.re, z.im - √(1 - z.re ^ 2)), ⟨⟨a, b⟩, ?_⟩, ?_⟩
      · rw [Complex.normSq_apply] at c
        show 0 < z.im - √(1 - z.re ^ 2)
        rw [sub_pos, Real.sqrt_lt' d]
        nlinarith
      · simp only [f, add_sub_cancel]
        exact Complex.re_add_im z
    · rintro ⟨⟨x, t⟩, ⟨⟨a, b⟩, c⟩, rfl⟩
      have c' : 0 < t := c
      simp only at a b
      have h2 : 0 < 1 - x ^ 2 := by nlinarith
      have h3 := Real.sq_sqrt h2.le
      have h4 := Real.sqrt_nonneg (1 - x ^ 2)
      refine ⟨by simpa [f] using a, by simpa [f] using b, ?_, ?_⟩
      · simp only [f]
        rw [Complex.normSq_add_mul_I]
        nlinarith
      · simp only [f]
        have : 0 < √(1 - x ^ 2) + t := by linarith
        simpa using this
  rw [e]
  exact h1.image f hf.continuousOn

/-- The partial derivatives of the real part of a `C²` function on the upper half plane. -/
theorem second_re {U : ℂ → ℂ} (h : ContDiffOn ℝ 2 U upper) : Second (fun z => (U z).re) (fun z => (px U (z.re, z.im)).re)
    (fun z => (pxx U (z.re, z.im)).re) (fun z => (py U (z.re, z.im)).re) (fun z => (pyy U (z.re, z.im)).re) upper := by
  have h1 : ContDiffOn ℝ 1 U upper := h.of_le (by norm_num)
  have re' : ∀ {f : ℝ → ℂ} {f' : ℂ} {x : ℝ}, HasDerivAt f f' x → HasDerivAt (fun t => (f (x + t)).re) f'.re 0 := by
    intro f f' x hf
    have h2 := Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hf
    have h3 : HasDerivAt (fun t : ℝ => x + t) 1 0 := (hasDerivAt_id (0 : ℝ)).const_add x
    have h4 : HasDerivAt (Complex.reCLM ∘ f) (Complex.reCLM f') (x + 0) := by rwa [add_zero]
    have h5 := h4.comp (0 : ℝ) h3
    exact (h5.congr_deriv (by simp)).congr_of_eventuallyEq (Eventually.of_forall fun t => rfl)
  have ez : ∀ z : ℂ, (z.re : ℂ) + (z.im : ℂ) * Complex.I = z := Complex.re_add_im
  refine ⟨fun z hz => ?_, fun z hz => ?_, fun z hz => ?_, fun z hz => ?_, fun z hz => ?_⟩
  · refine (re' (hasDerivAt_px h1 (y := z.im) hz z.re)).congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
    show (U _).re = (U _).re
    congr 2
    conv_lhs => rw [← ez z]
    push_cast; ring
  · refine (re' (hasDerivAt_pxx h (y := z.im) hz z.re)).congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
    simp
  · refine (re' (hasDerivAt_py h1 (y := z.im) hz z.re)).congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
    show (U _).re = (U _).re
    congr 2
    conv_lhs => rw [← ez z]
    push_cast; ring
  · refine (re' (hasDerivAt_pyy h (y := z.im) hz z.re)).congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
    simp
  · exact Complex.reCLM.differentiableAt.comp z ((h1.differentiableOn one_ne_zero).differentiableAt (isOpen_upper.mem_nhds hz))

theorem tileC_subset : tileC ⊆ upper := fun _ h => h.2.2.2

/-- **The strong minimum principle on the table**: a `C²` function that is real and nonnegative on the table, with
`−y²Δ U = λ U` there for a `λ ≥ 0`, and zero at one point of the table, is zero on the table. -/
theorem zero_on_tile {U : ℂ → ℂ} (h : ContDiffOn ℝ 2 U upper) {lam : ℝ} (hl : 0 ≤ lam)
    (hr : ∀ z ∈ tileC, 0 ≤ (U z).re ∧ (U z).im = 0)
    (hL : ∀ z ∈ tileC, RH.Paths.Scattering.hypLap U z = lam * U z) {p : ℂ} (hp : p ∈ tileC) (hp0 : U p = 0) :
    ∀ z ∈ tileC, U z = 0 := by
  have H0 := second_re h
  have H : Second (fun z => (U z).re) _ _ _ _ tileC := ⟨fun z hz => H0.dx z (tileC_subset hz),
    fun z hz => H0.dxx z (tileC_subset hz), fun z hz => H0.dy z (tileC_subset hz),
    fun z hz => H0.dyy z (tileC_subset hz), fun z hz => H0.diff z (tileC_subset hz)⟩
  have hΔ : ∀ z ∈ tileC, (pxx U (z.re, z.im)).re + (pyy U (z.re, z.im)).re ≤ 0 := fun z hz => by
    have h1 := hypLap_eq U (z.re, z.im)
    simp only [Complex.re_add_im] at h1
    rw [hL z hz] at h1
    have h2 := congrArg Complex.re h1
    have e : (-((z.im : ℂ) ^ 2) * (pxx U (z.re, z.im) + pyy U (z.re, z.im))).re =
        -(z.im ^ 2) * ((pxx U (z.re, z.im)).re + (pyy U (z.re, z.im)).re) := by
      rw [← Complex.ofReal_pow, ← Complex.ofReal_neg, Complex.re_ofReal_mul, Complex.add_re]
    rw [e, Complex.re_ofReal_mul] at h2
    have hy : 0 < z.im ^ 2 := pow_pos hz.2.2.2 2
    have h3 := mul_nonneg hl (hr z hz).1
    by_contra hc
    push Not at hc
    nlinarith [mul_pos hy hc]
  have hcont : ContinuousOn (fun z => (U z).re) tileC := fun z hz => (H.diff z hz).continuousAt.continuousWithinAt
  let A : Set ℂ := {z | z ∈ tileC ∧ (U z).re = 0}
  let B : Set ℂ := {z | z ∈ tileC ∧ (U z).re ≠ 0}
  have hA : IsOpen A := isOpen_iff_mem_nhds.2 fun z hz => by
    filter_upwards [zero_near H isOpen_tileC (fun z hz => (hr z hz).1) hΔ hz.1 hz.2, isOpen_tileC.mem_nhds hz.1]
      with w h1 h2 using ⟨h2, h1⟩
  have hB : IsOpen B := hcont.isOpen_inter_preimage isOpen_tileC isOpen_compl_singleton
  have hsub := isPreconnected_tileC.subset_left_of_subset_union hA hB
    (disjoint_left.2 fun z h1 h2 => h2.2 h1.2)
    (fun z hz => by
      by_cases e : (U z).re = 0
      · exact Or.inl ⟨hz, e⟩
      · exact Or.inr ⟨hz, e⟩) ⟨p, hp, hp, by simp only [hp0, Complex.zero_re]⟩
  exact fun z hz => Complex.ext (hsub hz).2 (hr z hz).2

end RH.GravityLaw.ManyPoints
