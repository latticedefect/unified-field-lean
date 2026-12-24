import Vendor.Whole.Dec24.GravityLaw.WaveBasis.Operator

/-!
# A family of point-pair kernels that shrinks to the identity at a rate set by the Laplacian

For `0 < t < 1`, with `h` the profile `hb`:

* `kt t`: the profile `h(u/t)/t`; `kap t`: the profile `−(4/t + u/t) h′(u/t) − h(u/t)`. Both live on `u < t/100`.
* `kapF_deriv`: `∂/∂t kap = D (kt t)`, the profile of the Laplacian of the kernel `kt t`.
* `kt_le_kap`: `0 ≤ kt ≤ kap`, because `−h′ ≥ h`.
* `mass_kap`: the mass `∫ kap(uu z w) dμ(w)` is one positive number `M0`, for all `z` and all `t`: its `t`-derivative is the
  Laplacian of a constant.
* `op_kap_deriv`: if `y²Δψ = νψ` on the half plane, then `∂/∂t (op kap ψ) = ν (op kt ψ)`.
* `op_kap_tendsto`: `op kap F z → M0 F(z)` as `t → 0` for continuous `F`.
* `eq_zero_of_Kop`: an `f` in `L²(tile)` that every operator `Kop (kap t)` kills is `0`.

On the proof path: `eq_zero_of_Kop` makes the waves span (`RH.GravityLaw.WaveBasis.exists_good`), and the rate in
`op_kap_deriv` bounds the operators below on waves of bounded energy (`RH.GravityLaw.WaveBasis.finite_good_le`).
-/

set_option autoImplicit false

namespace RH.GravityLaw.WaveBasis

open MeasureTheory Set UpperHalfPlane Topology Filter RH.BilliardBound

open scoped ENNReal ContDiff

/-! ## 1. The profiles -/

/-- `h(u/t)/t`. -/
noncomputable def ktF (t u : ℝ) : ℝ := hb (u / t) / t

/-- `−(4/t + u/t) h′(u/t) − h(u/t)`. -/
noncomputable def kapF (t u : ℝ) : ℝ := -(4 / t + u / t) * deriv hb (u / t) - hb (u / t)

theorem le_div_of {t u : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (hu : 1 / 100 ≤ u) : 1 / 100 ≤ u / t := by
  rw [le_div_iff₀ ht.1]
  nlinarith [ht.2]

/-- The profile `h(u/t)/t`. -/
noncomputable def kt (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) : Prof where
  f := ktF t
  smooth := (hb_contDiff.comp (contDiff_id.div_const t)).div_const t
  cut := ⟨((hb_contDiff.comp (contDiff_id.div_const t)).div_const t).continuous,
    fun u hu => by rw [ktF, hb_cut.2 _ (le_div_of ht hu), zero_div]⟩

theorem kapF_contDiff (t : ℝ) : ContDiff ℝ ∞ (kapF t) := by
  have h1 := hb_contDiff.comp (contDiff_id.div_const t : ContDiff ℝ ∞ fun u : ℝ => id u / t)
  have h2 := (cut_deriv hb_contDiff hb_cut).1.comp (contDiff_id.div_const t : ContDiff ℝ ∞ fun u : ℝ => id u / t)
  have h3 : ContDiff ℝ ∞ fun u : ℝ => -(4 / t + u / t) := (contDiff_const.add (contDiff_id.div_const t)).neg
  exact (h3.mul h2).sub h1

theorem kapF_zero {t u : ℝ} (ht : 0 < t) (hu : t / 100 ≤ u) : kapF t u = 0 := by
  have h : 1 / 100 ≤ u / t := by rw [le_div_iff₀ ht]; linarith
  rw [kapF, hb_cut.2 _ h, (cut_deriv hb_contDiff hb_cut).2.2 _ h]
  ring

/-- The profile `−(4/t + u/t) h′(u/t) − h(u/t)`. -/
noncomputable def kap (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) : Prof where
  f := kapF t
  smooth := kapF_contDiff t
  cut := ⟨(kapF_contDiff t).continuous, fun u hu => kapF_zero ht.1 (by linarith [ht.2])⟩

/-- The `t`-derivative of `kapF`. -/
noncomputable def kapF' (t u : ℝ) : ℝ :=
  (4 / t ^ 2 + 2 * u / t ^ 2) * deriv hb (u / t) + (4 / t + u / t) * (u / t ^ 2) * deriv (deriv hb) (u / t)

theorem kapF_deriv {t : ℝ} (ht : t ≠ 0) (u : ℝ) : HasDerivAt (fun s => kapF s u) (kapF' t u) t := by
  have hx : ∀ c : ℝ, HasDerivAt (fun s : ℝ => c / s) (-c / t ^ 2) t := fun c => by
    refine ((hasDerivAt_const t c).div (hasDerivAt_id t) ht).congr_deriv ?_
    simp
  have h1 := (BilliardBound.hb_deriv _).comp t (hx u)
  have h2 := (BilliardBound.hb_deriv2 _).comp t (hx u)
  refine ((((hx 4).add (hx u)).neg.mul h2).sub h1).congr_deriv ?_
  simp only [kapF', Function.comp_apply, Pi.add_apply, Pi.neg_apply]
  field_simp
  ring

/-- **The `t`-derivative of `kap` is the profile of the Laplacian of `kt`.** -/
theorem D_kt (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) (u : ℝ) : (D (kt t ht)).f u = kapF' t u := by
  have ht0 := ht.1.ne'
  have hx : ∀ u : ℝ, HasDerivAt (fun s : ℝ => s / t) (1 / t) u := fun u => (hasDerivAt_id u).div_const t
  have e1 : deriv (kt t ht).f = fun u => deriv hb (u / t) / t ^ 2 := funext fun u => by
    refine (((BilliardBound.hb_deriv _).comp u (hx u)).div_const t).deriv.trans ?_
    field_simp
  have e2 : deriv (fun u => deriv hb (u / t) / t ^ 2) u = deriv (deriv hb) (u / t) / t ^ 3 := by
    refine (((BilliardBound.hb_deriv2 _).comp u (hx u)).div_const (t ^ 2)).deriv.trans ?_
    field_simp
  simp only [D]
  rw [e1, e2, kapF']
  field_simp
  ring

/-- `h ≤ −h′`: on `u < 1/100`, `h(u) = e^{−1/y}` with `y = 1/100 − u` and `−h′ = h/y²`. -/
theorem hb_le_neg_deriv {u : ℝ} (hu : 0 ≤ u) : hb u ≤ -deriv hb u := by
  rcases le_or_gt (1 / 100) u with h | h
  · rw [hb_cut.2 _ h, (cut_deriv hb_contDiff hb_cut).2.2 _ h, neg_zero]
  · have hy : 0 < 1 / 100 - u := by linarith
    have e : hb =ᶠ[𝓝 u] fun s => Real.exp (-(1 / 100 - s)⁻¹) := by
      filter_upwards [gt_mem_nhds h] with s hs
      rw [hb, expNegInvGlue, if_neg (by linarith)]
    have hd : HasDerivAt (fun s : ℝ => Real.exp (-(1 / 100 - s)⁻¹))
        (Real.exp (-(1 / 100 - u)⁻¹) * -((1 / 100 - u) ^ 2)⁻¹) u := by
      have h1 := (((hasDerivAt_id u).const_sub (1 / 100)).inv hy.ne').neg.exp
      refine h1.congr_deriv ?_
      simp only [id]
      congr 1
      field_simp
    rw [e.deriv_eq, hd.deriv, e.eq_of_nhds]
    have h1 : 1 ≤ ((1 / 100 - u) ^ 2)⁻¹ := (one_le_inv₀ (by positivity)).2 (by nlinarith)
    nlinarith [Real.exp_pos (-(1 / 100 - u)⁻¹)]

theorem ktF_nonneg {t : ℝ} (ht : 0 < t) (u : ℝ) : 0 ≤ ktF t u := div_nonneg (hb_nonneg _) ht.le

/-- `kt ≤ kap`, so `kap ≥ 0`. -/
theorem kt_le_kap {t u : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (hu : 0 ≤ u) : ktF t u ≤ kapF t u := by
  have h1 := hb_le_neg_deriv (div_nonneg hu ht.1.le)
  have h2 := hb_nonneg (u / t)
  have h3 : 0 ≤ u / t := div_nonneg hu ht.1.le
  have h4 : 1 ≤ 1 / t := by rw [le_div_iff₀ ht.1]; linarith [ht.2]
  have e4 : 4 / t = 4 * (1 / t) := by ring
  rw [ktF, kapF, div_eq_mul_one_div, e4]
  nlinarith [mul_nonneg h3 (h2.trans h1), mul_le_mul_of_nonneg_left h1 (by linarith : 0 ≤ 4 * (1 / t)),
    mul_le_mul_of_nonneg_right h4 h2]

theorem kapF_nonneg {t u : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (hu : 0 ≤ u) : 0 ≤ kapF t u :=
  (ktF_nonneg ht.1 u).trans (kt_le_kap ht hu)

/-! ## 2. The `t`-derivative of the operator -/

theorem op_Phi (k : Prof) (F : ℍ → ℂ) (z : ℂ) : op (Phi k) F z = ∫ w : ℍ, F w * ((k.f (uu z w) : ℝ) : ℂ) := rfl

/-- The smoothing of `F` at `z` by the kernel `kap t`. -/
noncomputable def A (F : ℍ → ℂ) (z : ℍ) (t : ℝ) : ℂ := ∫ w : ℍ, F w * ((kapF t (uu z w) : ℝ) : ℂ)

theorem A_eq (F : ℍ → ℂ) (z : ℍ) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) : A F z t = op (Phi (kap t ht)) F z := rfl

theorem A_deriv {F : ℍ → ℂ} (hF : Continuous F) (z : ℍ) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (A F z) (op (Phi (D (kt t ht))) F z) t := by
  have hK : IsCompact (Metric.closedBall z 2) := isCompact_closedBall z 2
  have hI : IsCompact (Icc (t / 2) ((t + 1) / 2)) := isCompact_Icc
  have hsub : Icc (t / 2) ((t + 1) / 2) ⊆ Ioo (0 : ℝ) 1 := fun s hs =>
    ⟨by linarith [hs.1, ht.1], by linarith [hs.2, ht.2]⟩
  have huc : Continuous fun w : ℍ => uu z w := continuous_uu.comp (continuous_const.prodMk continuous_id)
  have hd1 := (cut_deriv hb_contDiff hb_cut)
  have hd2 := (cut_deriv hd1.1 hd1.2)
  have hc : ContinuousOn (fun p : ℝ × ℍ => F p.2 * ((kapF' p.1 (uu z p.2) : ℝ) : ℂ)) (Ioo (0 : ℝ) 1 ×ˢ univ) := by
    have hu2 : Continuous fun p : ℝ × ℍ => uu z p.2 := huc.comp continuous_snd
    have hne : ∀ p ∈ (Ioo (0 : ℝ) 1 ×ˢ univ : Set (ℝ × ℍ)), p.1 ≠ 0 := fun p hp => hp.1.1.ne'
    have hne2 : ∀ p ∈ (Ioo (0 : ℝ) 1 ×ˢ univ : Set (ℝ × ℍ)), p.1 ^ 2 ≠ 0 := fun p hp => pow_ne_zero 2 (hne p hp)
    have hq : ContinuousOn (fun p : ℝ × ℍ => uu z p.2 / p.1) (Ioo (0 : ℝ) 1 ×ˢ univ) :=
      hu2.continuousOn.div continuous_fst.continuousOn hne
    have h2 : ContinuousOn (fun p : ℝ × ℍ => p.1 ^ 2) (Ioo (0 : ℝ) 1 ×ˢ univ) := (continuous_fst.pow 2).continuousOn
    refine (hF.comp continuous_snd).continuousOn.mul (Complex.continuous_ofReal.comp_continuousOn ?_)
    unfold kapF'
    refine ContinuousOn.add (ContinuousOn.mul ((continuousOn_const.div h2 hne2).add
      ((continuousOn_const.mul hu2.continuousOn).div h2 hne2)) (hd1.2.1.comp_continuousOn hq))
      (ContinuousOn.mul (ContinuousOn.mul ((continuousOn_const.div continuous_fst.continuousOn hne).add hq)
        (hu2.continuousOn.div h2 hne2)) (hd2.2.1.comp_continuousOn hq))
  obtain ⟨M, hM⟩ := (hI.prod hK).exists_bound_of_continuousOn (hc.mono (prod_mono hsub (subset_univ _)))
  have hzero : ∀ s ∈ Icc (t / 2) ((t + 1) / 2), ∀ w : ℍ, w ∉ Metric.closedBall z 2 → kapF' s (uu z w) = 0 := by
    intro s hs w hw
    rw [← D_kt s (hsub hs)]
    exact kernel_support (D (kt s (hsub hs))).cut (by rw [dist_self]; exact one_pos) hw
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := (volume : Measure ℍ))
    (F := fun s (w : ℍ) => F w * ((kapF s (uu z w) : ℝ) : ℂ))
    (F' := fun s (w : ℍ) => F w * ((kapF' s (uu z w) : ℝ) : ℂ)) (x₀ := t)
    (s := Icc (t / 2) ((t + 1) / 2)) (bound := (Metric.closedBall z 2).indicator fun _ => M)
    (Icc_mem_nhds (by linarith [ht.1]) (by linarith [ht.2]))
    (Eventually.of_forall fun s => (hF.mul (Complex.continuous_ofReal.comp
      ((kapF_contDiff s).continuous.comp huc))).aestronglyMeasurable)
    (cut_integrable (kap t ht).cut (locInt_of_continuous hF) z)
    ?_ (ae_of_all _ fun w s hs => ?_) ?_ (ae_of_all _ fun w s hs => ?_)
  · refine h.2.congr_deriv ?_
    rw [op_Phi]
    simp only [D_kt]
  · have := (cut_integrable (D (kt t ht)).cut (locInt_of_continuous hF) z).aestronglyMeasurable
    simpa only [D_kt] using this
  · by_cases hw : w ∈ Metric.closedBall z 2
    · rw [indicator_of_mem hw]; exact hM (s, w) ⟨hs, hw⟩
    · rw [indicator_of_notMem hw, hzero s hs w hw]; simp
  · exact (integrable_indicator_iff hK.measurableSet).2 (integrableOn_const hK.measure_lt_top.ne)
  · exact ((kapF_deriv (hsub hs).1.ne' _).ofReal_comp).const_mul (F w)

theorem continuous_of_smooth {ψ : ℂ → ℂ} (h : ContDiffOn ℝ 2 ψ upper) : Continuous fun w : ℍ => ψ w := by
  rw [← continuousOn_univ]
  exact h.continuousOn.comp continuous_coe.continuousOn fun w _ => coe_mem_upper w

/-- **On an eigenfunction `y²Δψ = νψ` the family moves at the rate `ν`**: `∂/∂t (op kap ψ) = ν (op kt ψ)`. -/
theorem op_kap_deriv {ψ : ℂ → ℂ} (hψ : ContDiffOn ℝ 2 ψ upper) {ν : ℂ} (hν : ∀ z : ℍ, Lh ψ z = ν * ψ z) (z : ℍ)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (A (fun w : ℍ => ψ w) z) (ν * op (Phi (kt t ht)) (fun w : ℍ => ψ w) z) t := by
  refine (A_deriv (continuous_of_smooth hψ) z ht).congr_deriv ?_
  rw [Lh_comm _ hψ, op, op, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun w => ?_)
  simp only [hν, smul_eq_mul]
  ring

/-! ## 3. The mass -/

/-- The mass `∫ k(uu z w) dμ(w)` of a point-pair kernel at `z`. -/
noncomputable def mass (k : ℝ → ℝ) (z : ℍ) : ℝ := ∫ w : ℍ, k (uu z w)

/-- The mass is the same at every point. -/
theorem mass_const (k : ℝ → ℝ) (z v : ℍ) : mass k z = mass k v := by
  obtain ⟨g, hg, h1, h2⟩ := exists_swap z v
  rw [mass, ← integral_smul_eq_self (μ := volume) (fun w : ℍ => k (uu z w)) (g := g), mass]
  refine integral_congr_ae (ae_of_all _ fun w => ?_)
  simp only
  conv_lhs => rw [← h2]
  rw [uu_gl hg]

theorem A_one (z : ℍ) (t : ℝ) : A (fun _ => 1) z t = ((mass (kapF t) z : ℝ) : ℂ) := by
  rw [A, mass, ← integral_complex_ofReal]
  simp

theorem mass_kap_t (z : ℍ) {s t : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (ht : t ∈ Ioo (0 : ℝ) 1) :
    mass (kapF s) z = mass (kapF t) z := by
  have hL : ∀ z : ℍ, Lh (fun _ => (1 : ℂ)) z = 0 * (fun _ : ℂ => (1 : ℂ)) z := fun z => by
    simp [Lh, lapE, pxx, pyy, px, py]
  have h : ∀ r ∈ Ioo (0 : ℝ) 1, HasDerivAt (A (fun _ : ℍ => (1 : ℂ)) z) 0 r := fun r hr => by
    have := op_kap_deriv (ψ := fun _ => 1) contDiffOn_const hL z hr
    rwa [zero_mul] at this
  have e := (convex_Ioo (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le (f := A (fun _ : ℍ => (1 : ℂ)) z)
    (f' := fun _ => 0) (C := 0) (fun r hr => (h r hr).hasDerivWithinAt) (fun r _ => by simp) hs ht
  rw [zero_mul, norm_le_zero_iff, sub_eq_zero, A_one, A_one] at e
  exact_mod_cast e.symm

theorem half_mem : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by constructor <;> norm_num

/-- The common mass of the kernels `kap t`. -/
noncomputable def M0 : ℝ := mass (kapF (1 / 2)) UpperHalfPlane.I

/-- **The mass of `kap t` is `M0`, at every point and for every `t`.** -/
theorem mass_kap (z : ℍ) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) : mass (kapF t) z = M0 := by
  rw [mass_kap_t z ht half_mem, mass_const _ z UpperHalfPlane.I, M0]

theorem integrable_prof (k : Prof) (z : ℍ) : Integrable (fun w : ℍ => k.f (uu z w)) volume := by
  have := (cut_integrable k.cut (locInt_of_continuous (continuous_const (y := (1 : ℂ)))) z).re
  simpa using this

theorem M0_pos : 0 < M0 := by
  have huc : Continuous fun w : ℍ => uu (UpperHalfPlane.I : ℍ) w :=
    continuous_uu.comp (continuous_const.prodMk continuous_id)
  have hc : Continuous fun w : ℍ => kapF (1 / 2) (uu (UpperHalfPlane.I : ℍ) w) :=
    (kapF_contDiff _).continuous.comp huc
  refine hc.integral_pos_of_hasCompactSupport_nonneg_nonzero
    (HasCompactSupport.intro (isCompact_closedBall UpperHalfPlane.I 2) fun w hw => ?_)
    (fun w => kapF_nonneg half_mem (uu_nonneg _ _)) (x := UpperHalfPlane.I) ?_
  · exact kernel_support (kap (1 / 2) half_mem).cut (by rw [dist_self]; exact one_pos) hw
  · rw [uu_self]
    have h1 : 0 < ktF (1 / 2) 0 := div_pos (hb_pos (by norm_num)) (by norm_num)
    exact (h1.trans_le (kt_le_kap half_mem le_rfl)).ne'

theorem lintegral_kap (z : ℍ) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    ∫⁻ w : ℍ, ENNReal.ofReal |kapF t (uu z w)| = ENNReal.ofReal M0 := by
  have hi : Integrable (fun w : ℍ => kapF t (uu z w)) volume := integrable_prof (kap t ht) z
  rw [← mass_kap z ht, mass, ofReal_integral_eq_lintegral_ofReal hi
    (ae_of_all _ fun w => kapF_nonneg ht (uu_nonneg _ _))]
  refine lintegral_congr fun w => ?_
  rw [abs_of_nonneg (kapF_nonneg ht (uu_nonneg _ _))]

/-- The operators `Kop (kt t)` are bounded by `M0`, for all `t`. -/
theorem norm_Kop_kt (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) (f : H) : ‖Kop (kt t ht) f‖ ≤ M0 * ‖f‖ := by
  refine norm_Kop_le _ M0_pos.le (fun z => ?_) f
  rw [← lintegral_kap z ht]
  refine lintegral_mono fun w => ENNReal.ofReal_le_ofReal ?_
  show |ktF t _| ≤ _
  rw [abs_of_nonneg (ktF_nonneg ht.1 _), abs_of_nonneg (kapF_nonneg ht (uu_nonneg _ _))]
  exact kt_le_kap ht (uu_nonneg _ _)

/-! ## 4. The limit `t → 0` -/

theorem uu_lt_dist {z w : ℍ} {δ : ℝ} (hδ : 0 < δ) (h : uu z w < 2 * (Real.cosh δ - 1)) : dist z w < δ := by
  rw [uu_cosh] at h
  have h1 : Real.cosh (dist z w) < Real.cosh δ := by linarith
  rw [Real.cosh_lt_cosh, abs_of_nonneg dist_nonneg, abs_of_pos hδ] at h1
  exact h1

/-- **As `t → 0` the kernels `kap t` tend to `M0` times evaluation**, on continuous functions. -/
theorem op_kap_tendsto {F : ℍ → ℂ} (hF : Continuous F) (z : ℍ) :
    Tendsto (A F z) (𝓝[>] 0) (𝓝 (M0 * F z)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hη : 0 < ε / (2 * M0) := div_pos hε (by linarith [M0_pos])
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.1 (hF.continuousAt (x := z)) _ hη
  have hc : 0 < 2 * (Real.cosh δ - 1) := by
    have := Real.one_lt_cosh.2 hδ.ne'
    linarith
  have hev : ∀ᶠ t : ℝ in 𝓝[>] 0, t ∈ Ioo (0 : ℝ) 1 ∧ t / 100 < 2 * (Real.cosh δ - 1) := by
    have h1 : ∀ᶠ t : ℝ in 𝓝[>] 0, t ∈ Ioo (0 : ℝ) (min 1 (2 * (Real.cosh δ - 1))) :=
      Ioo_mem_nhdsGT (lt_min one_pos hc)
    filter_upwards [h1] with t ht
    have a := lt_min_iff.1 ht.2
    exact ⟨⟨ht.1, a.1⟩, by linarith [a.2, ht.1]⟩
  filter_upwards [hev] with t ht
  obtain ⟨ht, hsm⟩ := ht
  have hi : Integrable (fun w : ℍ => F w * ((kapF t (uu z w) : ℝ) : ℂ)) volume :=
    cut_integrable (kap t ht).cut (locInt_of_continuous hF) z
  have hm : Integrable (fun w : ℍ => kapF t (uu z w)) volume := integrable_prof (kap t ht) z
  have e : A F z t - M0 * F z = ∫ w : ℍ, (F w - F z) * ((kapF t (uu z w) : ℝ) : ℂ) := by
    have h2 : (M0 : ℂ) * F z = ∫ w : ℍ, F z * ((kapF t (uu z w) : ℝ) : ℂ) := by
      rw [integral_const_mul, integral_complex_ofReal, ← mass_kap z ht, mass, mul_comm]
    have hm' : Integrable (fun w : ℍ => F z * ((kapF t (uu z w) : ℝ) : ℂ)) volume := hm.ofReal.const_mul _
    rw [h2, A, ← integral_sub hi hm']
    refine integral_congr_ae (ae_of_all _ fun w => ?_)
    simp only
    ring
  rw [dist_eq_norm, e]
  calc ‖∫ w : ℍ, (F w - F z) * ((kapF t (uu z w) : ℝ) : ℂ)‖
      ≤ ∫ w : ℍ, ε / (2 * M0) * kapF t (uu z w) := by
        refine norm_integral_le_of_norm_le (hm.const_mul _) (ae_of_all _ fun w => ?_)
        have h0 := kapF_nonneg ht (uu_nonneg z w)
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg h0]
        rcases le_or_gt (t / 100) (uu z w) with h1 | h1
        · rw [kapF_zero ht.1 h1]; simp
        · refine mul_le_mul_of_nonneg_right ?_ h0
          have := hball (x := w) (by rw [dist_comm]; exact uu_lt_dist hδ (h1.trans hsm))
          rw [dist_eq_norm] at this
          exact this.le
    _ = ε / 2 := by
        rw [integral_const_mul]
        have := mass_kap z ht
        rw [mass] at this
        rw [this]
        field_simp [M0_pos.ne']
    _ < ε := by linarith

/-! ## 5. The family separates points -/

/-- If a point-pair operator kills `f`, then `psi k f` vanishes everywhere. -/
theorem psi_eq_zero_of_Kop (k : Prof) {f : H} (h0 : Kop k f = 0) (z : ℍ) : psi k f z = 0 := by
  have h1 : (fun z : ℍ => psi k f z) = fun _ => 0 := by
    refine eq_of_ae (psi_continuous k _) continuous_const ?_
    have h2 := E_Kop k f
    rw [h0] at h2
    have h3 : E (0 : H) =ᵐ[volume] fun _ => 0 := E_ae (fun g z => by rw [mul_zero]) (Lp.coeFn_zero ℂ 2 _)
    exact h2.symm.trans h3
  exact congrFun h1 z

/-- Moving the kernel from one factor to the other. -/
theorem pair_move (k : Prof) (f : H) {g : ℍ → ℂ} (hg : Continuous g) {R : ℝ}
    (hgs : ∀ w ∉ Metric.closedBall UpperHalfPlane.I R, g w = 0) :
    ∫ z : ℍ, psi k f z * g z = ∫ w : ℍ, E f w * op (Phi k) g w := by
  have hB : IsCompact (Metric.closedBall UpperHalfPlane.I R) := isCompact_closedBall _ _
  have hB' : IsCompact (Metric.closedBall UpperHalfPlane.I (R + 1)) := isCompact_closedBall _ _
  have hc : Continuous fun p : ℍ × ℍ => Phi k (p.1, p.2) * g p.1 := (continuous_Phi k).mul (hg.comp continuous_fst)
  have hEi : IntegrableOn (fun p : ℍ × ℍ => E f p.2)
      (Metric.closedBall UpperHalfPlane.I R ×ˢ Metric.closedBall UpperHalfPlane.I (R + 1))
      ((volume : Measure ℍ).prod volume) := by
    have hfin : IsFiniteMeasure ((volume : Measure ℍ).restrict (Metric.closedBall UpperHalfPlane.I R)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact hB.measure_lt_top⟩
    unfold IntegrableOn
    rw [← Measure.prod_restrict]
    exact (locInt_E f _ hB').comp_snd _
  have hi : Integrable (fun p : ℍ × ℍ => E f p.2 * (Phi k (p.1, p.2) * g p.1))
      ((volume : Measure ℍ).prod volume) := by
    refine (integrableOn_iff_integrable_of_support_subset fun p hp => ?_).1
      (hEi.mul_continuousOn hc.continuousOn (hB.prod hB'))
    by_contra hn
    refine hp ?_
    simp only
    by_cases h1 : p.1 ∈ Metric.closedBall UpperHalfPlane.I R
    · have h2 : 1 < dist p.1 p.2 := by
        by_contra hle
        push Not at hle
        refine hn ⟨h1, Metric.mem_closedBall.2 ?_⟩
        rw [Metric.mem_closedBall] at h1
        have := dist_triangle p.2 p.1 UpperHalfPlane.I
        rw [dist_comm p.2 p.1] at this
        linarith
      have : Phi k (p.1, p.2) = 0 := by simp only [Phi, k.cut.zero_of_dist h2, Complex.ofReal_zero]
      rw [this]; ring
    · rw [hgs _ h1]; ring
  calc ∫ z : ℍ, psi k f z * g z = ∫ z : ℍ, ∫ w : ℍ, E f w * (Phi k (z, w) * g z) := by
        refine integral_congr_ae (ae_of_all _ fun z => ?_)
        simp only [psi, op, smul_eq_mul]
        rw [← integral_mul_const]
        refine integral_congr_ae (ae_of_all _ fun w => ?_)
        simp only
        ring
    _ = ∫ w : ℍ, ∫ z : ℍ, E f w * (Phi k (z, w) * g z) := integral_integral_swap hi
    _ = _ := by
        refine integral_congr_ae (ae_of_all _ fun w => ?_)
        simp only [op, smul_eq_mul]
        rw [integral_const_mul]
        congr 1
        refine integral_congr_ae (ae_of_all _ fun z => ?_)
        simp only [Phi_symm k (z : ℂ) w]
        ring

/-- If every operator of the family kills `f`, then `E f` is orthogonal to every continuous function of compact support. -/
theorem integral_eq_zero_of_Kop {f : H} (h : ∀ t (ht : t ∈ Ioo (0 : ℝ) 1), Kop (kap t ht) f = 0) {g : ℍ → ℂ}
    (hg : Continuous g) {R : ℝ} (hgs : ∀ w ∉ Metric.closedBall UpperHalfPlane.I R, g w = 0) :
    ∫ w : ℍ, E f w * g w = 0 := by
  have hB' : IsCompact (Metric.closedBall UpperHalfPlane.I (R + 1)) := isCompact_closedBall _ _
  obtain ⟨C, hC⟩ : ∃ C, ∀ w, ‖g w‖ ≤ C := by
    obtain ⟨C, hC⟩ := (isCompact_closedBall UpperHalfPlane.I R).exists_bound_of_continuousOn hg.continuousOn
    refine ⟨max C 0, fun w => ?_⟩
    by_cases hw : w ∈ Metric.closedBall UpperHalfPlane.I R
    · exact (hC w hw).trans (le_max_left _ _)
    · rw [hgs w hw, norm_zero]; exact le_max_right _ _
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC UpperHalfPlane.I)
  have hbd : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ w : ℍ, ‖A g w t‖ ≤ C * M0 := by
    intro t ht w
    have hm := integrable_prof (kap t ht) w
    rw [← mass_kap w ht, mass, ← integral_const_mul]
    refine norm_integral_le_of_norm_le (hm.const_mul _) (ae_of_all _ fun v => ?_)
    have h0 := kapF_nonneg ht (uu_nonneg w v)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg h0]
    exact mul_le_mul_of_nonneg_right (hC v) h0
  have hfar : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ w ∉ Metric.closedBall UpperHalfPlane.I (R + 1), A g w t = 0 := by
    intro t ht w hw
    refine integral_eq_zero_of_ae (ae_of_all _ fun v => ?_)
    simp only [Pi.zero_apply]
    by_cases hv : v ∈ Metric.closedBall UpperHalfPlane.I R
    · have h2 : 1 < dist w v := by
        rw [Metric.mem_closedBall, not_le] at hw
        rw [Metric.mem_closedBall] at hv
        have := dist_triangle w v UpperHalfPlane.I
        linarith
      have : kapF t (uu w v) = 0 := (kap t ht).cut.zero_of_dist h2
      rw [this]; simp
    · rw [hgs v hv, zero_mul]
  have hz : ∀ t ∈ Ioo (0 : ℝ) 1, ∫ w : ℍ, E f w * A g w t = 0 := by
    intro t ht
    have h1 := pair_move (kap t ht) f hg hgs
    simp only [A_eq g _ ht]
    rw [← h1]
    simp only [psi_eq_zero_of_Kop _ (h t ht), zero_mul, integral_zero]
  have hmem : ∀ᶠ t : ℝ in 𝓝[>] 0, t ∈ Ioo (0 : ℝ) 1 := Ioo_mem_nhdsGT one_pos
  have hlim : Tendsto (fun t => ∫ w : ℍ, E f w * A g w t) (𝓝[>] 0) (𝓝 (∫ w : ℍ, E f w * (M0 * g w))) := by
    refine tendsto_integral_filter_of_dominated_convergence
      ((Metric.closedBall UpperHalfPlane.I (R + 1)).indicator fun w => ‖E f w‖ * (C * M0)) ?_ ?_ ?_ ?_
    · filter_upwards [hmem] with t ht
      have hcA : Continuous fun w : ℍ => A g w t := by
        simp only [A_eq g _ ht]
        exact continuous_of_smooth (by exact_mod_cast op_contDiffOn (locInt_of_continuous hg) 2 (good_Phi (kap t ht)))
      exact (measurable_E f).aestronglyMeasurable.mul hcA.aestronglyMeasurable
    · filter_upwards [hmem] with t ht
      refine ae_of_all _ fun w => ?_
      by_cases hw : w ∈ Metric.closedBall UpperHalfPlane.I (R + 1)
      · rw [indicator_of_mem hw, norm_mul]
        exact mul_le_mul_of_nonneg_left (hbd t ht w) (norm_nonneg _)
      · rw [indicator_of_notMem hw, hfar t ht w hw]; simp
    · exact (integrable_indicator_iff hB'.measurableSet).2 ((locInt_E f _ hB').norm.mul_const _)
    · exact ae_of_all _ fun w => (op_kap_tendsto hg w).const_mul _
  have h0 : Tendsto (fun t => ∫ w : ℍ, E f w * A g w t) (𝓝[>] 0) (𝓝 0) :=
    tendsto_const_nhds.congr' (by filter_upwards [hmem] with t ht using (hz t ht).symm)
  have h1 := tendsto_nhds_unique hlim h0
  have h2 : ∫ w : ℍ, E f w * (M0 * g w) = M0 * ∫ w : ℍ, E f w * g w := by
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun w => ?_)
    simp only
    ring
  rw [h2] at h1
  exact (mul_eq_zero.1 h1).resolve_left (by exact_mod_cast M0_pos.ne')

/-- **The family separates the points of `L²(tile)`**: an `f` that every `Kop (kap t)` kills is `0`. -/
theorem eq_zero_of_Kop {f : H} (h : ∀ t (ht : t ∈ Ioo (0 : ℝ) 1), Kop (kap t ht) f = 0) : f = 0 := by
  have hloc : LocallyIntegrable (E f) volume := fun x => by
    obtain ⟨K, hK, hx⟩ := exists_compact_mem_nhds x
    exact ⟨K, hx, locInt_E f K hK⟩
  have hK0 : ∀ K : Set ℍ, IsCompact K → ∫ w in K, E f w = 0 := by
    intro K hK
    obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall UpperHalfPlane.I
    set δ : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1) with hδ
    have hδ0 : ∀ n, 0 < δ n := fun n => by positivity
    have hδ1 : ∀ n, δ n ≤ 1 := fun n => by
      rw [hδ]; simp only
      rw [div_le_one (by positivity)]
      have : (0 : ℝ) ≤ n := n.cast_nonneg
      linarith
    have hδl : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    let G : ℕ → ℍ → ℝ := fun n w => (thickenedIndicator (hδ0 n) K w : ℝ)
    have hGc : ∀ n, Continuous (G n) := fun n => NNReal.continuous_coe.comp (thickenedIndicator (hδ0 n) K).continuous
    have hG0 : ∀ n, ∀ w ∉ Metric.closedBall UpperHalfPlane.I (R + 1), G n w = 0 := by
      intro n w hw
      have : w ∉ Metric.thickening (δ n) K := by
        intro hm
        obtain ⟨v, hv, hd⟩ := Metric.mem_thickening_iff.1 hm
        have h1 := Metric.mem_closedBall.1 (hR hv)
        have h2 := dist_triangle w v UpperHalfPlane.I
        exact hw (Metric.mem_closedBall.2 (by linarith [hδ1 n]))
      show ((thickenedIndicator (hδ0 n) K w : NNReal) : ℝ) = 0
      rw [thickenedIndicator_zero (hδ0 n) K this]; rfl
    have hzero : ∀ n, ∫ w : ℍ, E f w * ((G n w : ℝ) : ℂ) = 0 := fun n =>
      integral_eq_zero_of_Kop h (g := fun w => ((G n w : ℝ) : ℂ)) (Complex.continuous_ofReal.comp (hGc n)) (R := R + 1)
        fun w hw => by simp only [hG0 n w hw, Complex.ofReal_zero]
    have hlim : Tendsto (fun n => ∫ w : ℍ, E f w * ((G n w : ℝ) : ℂ)) atTop (𝓝 (∫ w : ℍ, K.indicator (E f) w)) := by
      refine tendsto_integral_of_dominated_convergence
        ((Metric.closedBall UpperHalfPlane.I (R + 1)).indicator fun w => ‖E f w‖) (fun n => ?_) ?_ (fun n => ?_) ?_
      · exact (measurable_E f).aestronglyMeasurable.mul
          (Complex.continuous_ofReal.comp (hGc n)).aestronglyMeasurable
      · have hB' : IsCompact (Metric.closedBall UpperHalfPlane.I (R + 1)) := isCompact_closedBall _ _
        exact (integrable_indicator_iff hB'.measurableSet).2 (locInt_E f _ hB').norm
      · refine ae_of_all _ fun w => ?_
        by_cases hw : w ∈ Metric.closedBall UpperHalfPlane.I (R + 1)
        · rw [indicator_of_mem hw, norm_mul, Complex.norm_real]
          have h1 : ‖G n w‖ ≤ 1 := by
            rw [Real.norm_of_nonneg (NNReal.coe_nonneg _)]
            exact_mod_cast thickenedIndicator_le_one (hδ0 n) K w
          calc ‖E f w‖ * ‖G n w‖ ≤ ‖E f w‖ * 1 := mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
            _ = _ := mul_one _
        · rw [indicator_of_notMem hw, hG0 n w hw]; simp
      · refine ae_of_all _ fun w => ?_
        have h1 := (tendsto_pi_nhds.1 (thickenedIndicator_tendsto_indicator_closure hδ0 hδl K)) w
        rw [hK.isClosed.closure_eq] at h1
        have h2 : Tendsto (fun n => ((G n w : ℝ) : ℂ)) atTop (𝓝 (((K.indicator (fun _ => (1 : NNReal)) w : NNReal) : ℝ) : ℂ)) :=
          (Complex.continuous_ofReal.tendsto _).comp ((NNReal.continuous_coe.tendsto _).comp h1)
        have h3 := h2.const_mul (E f w)
        by_cases hw : w ∈ K
        · simpa [hw] using h3
        · simpa [hw] using h3
    rw [← integral_indicator hK.measurableSet]
    refine tendsto_nhds_unique hlim ?_
    simp only [hzero]
    exact tendsto_const_nhds
  have hae : E f =ᵐ[volume] 0 := ae_eq_zero_of_forall_setIntegral_isCompact_eq_zero' hloc hK0
  refine Lp.ext ?_
  filter_upwards [coe_ae_E f, ae_restrict_of_ae hae, Lp.coeFn_zero ℂ 2 ((volume : Measure ℍ).restrict tile)]
    with z a b c
  rw [a, b, c]

end RH.GravityLaw.WaveBasis
