import Vendor.Whole.Dec30.WaveSystem.TrackF2.Dilation

/-!
# Wave system, layer L3, Track F2, module 4: the energy space in spectral coordinates and the free wave group

**Tree hits used by name** (found-table in module 1).
* Track E1 (`TrackE1/HalfLine.lean`): `L2p = L²((0,∞), dt)`, `norm_sq_Lp`, `resL`, `resL_ae`, `mp_neg_half` (`t ↦ −t`
  carries `(−∞,0)` onto `(0,∞)`), `irt2 = 1/√2`; `TrackE1/Range.lean`: `ae_comp_neg`; `TrackE1/Transform.lean`: `ae_ne_zero`.
  The gluing below follows the pattern of E1's `extFun`/`memLp_extFun` (two half lines glued into `ℝ`).
* Module 1: `mulL`, `coeFn_mulL`, `chr`, `chr_eq_cos_sin`, **`modL2`**, `coeFn_modL2`, `modL2_add`, `modL2_zero`,
  `continuous_modL2`.
* Mathlib: `WithLp.prod_norm_sq_eq_of_L2` (the Hilbert sum `L2p ⊕ L2p`), `parallelogram_law_with_norm`,
  `MeasurePreserving.integral_comp`, `integral_Iic_eq_integral_Iio`, `memLp_indicator_iff_restrict`.

**Here.** On the continuous part, `û = eisHalf u ∈ L²(ℝ₊)` (E1), the wave equation `u'' = −(Δ − ¼)u` is `û'' = −t² û`; with
`a = t û`, `b = v̂ = û'` the energy `‖√(Δ−¼) u‖² + ‖u'‖²` is `‖a‖² + ‖b‖²`.
* `En = L2p ⊕₂ L2p` (`WithLp 2`), the energy space in spectral coordinates.
* `gluFun a b`: `G(s) = a(s) − i b(s)` for `s > 0`, `G(s) = a(−s) + i b(−s)` for `s < 0`; **`integral_norm_sq_gluFun`**:
  `∫_ℝ |G|² = 2∫|a|² + 2∫|b|²` (`|a − ib|² + |a + ib|² = 2|a|² + 2|b|²`).
* **`gluE : En ≃ₗᵢ L²(ℝ)`**, `(a, b) ↦ G/√2`, with the explicit inverse `G ↦ ((G(t) + G(−t))/√2, i(G(t) − G(−t))/√2)`
  (`gluE_inv`).
* `waveFun τ`: **the free wave evolution** `(a, b) ↦ (cos(τt) a + sin(τt) b, −sin(τt) a + cos(τt) b)` (`waveFun_fst_ae`,
  `waveFun_snd_ae`); **`gluE_waveFun`**: `gluE ∘ waveFun τ = modL2 τ ∘ gluE` (on `s > 0`, `G₊ ↦ e^{iτs} G₊`; on `s = −t < 0`,
  `G₋ ↦ e^{−iτt} G₋ = e^{iτs} G₋`).
* **`wave τ : En ≃ₗᵢ En`**, a strongly continuous unitary group (`wave_add`, `wave_zero`, `continuous_wave`), equal to the
  formula (`wave_eq`), and **`gluE_wave`**: conjugate to the modulation group on all of `L²(ℝ)`.

**What is not here.** The Fourier transform of `G` (module 5), the automorphic data (module 6).
-/

set_option autoImplicit false

noncomputable section

namespace RH.WaveSystem.TrackF2

open MeasureTheory Set Filter Complex
open scoped Topology Real

open RH.WaveSystem.TrackB (L2R)
open RH.WaveSystem.TrackE1 (L2p irt2)

/-! ## 1. Half-line bookkeeping -/

theorem ae_pos {p : ℝ → Prop} (h : ∀ᵐ t ∂(volume : Measure ℝ).restrict (Ioi 0), p t) :
    ∀ᵐ s ∂(volume : Measure ℝ), 0 < s → p s :=
  (ae_restrict_iff' measurableSet_Ioi).1 h

theorem ae_neg {p : ℝ → Prop} (h : ∀ᵐ t ∂(volume : Measure ℝ).restrict (Ioi 0), p t) :
    ∀ᵐ s ∂(volume : Measure ℝ), s < 0 → p (-s) := by
  filter_upwards [TrackE1.ae_comp_neg (ae_pos h)] with s hs h0
  exact hs (neg_pos.2 h0)

theorem irt2_mul_irt2 : irt2 * irt2 = 1 / 2 := by
  rw [irt2, ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
  push_cast
  ring

theorem norm_irt2_sq : ‖irt2‖ ^ 2 = 1 / 2 := by
  rw [irt2, Complex.norm_real, Real.norm_of_nonneg (by positivity), inv_pow, Real.sq_sqrt (by norm_num), one_div]

/-! ## 2. Gluing two half lines -/

/-- `G(s) = a(s) − i b(s)` for `s > 0`, `G(s) = a(−s) + i b(−s)` for `s < 0`. -/
def gluFun (a b : L2p) : ℝ → ℂ :=
  (Ioi (0 : ℝ)).indicator (fun s => a s - I * b s) + (Iio (0 : ℝ)).indicator (fun s => a (-s) + I * b (-s))

theorem gluFun_pos (a b : L2p) {s : ℝ} (hs : 0 < s) : gluFun a b s = a s - I * b s := by
  simp only [gluFun, Pi.add_apply]
  rw [indicator_of_mem (show s ∈ Ioi (0 : ℝ) from hs),
    indicator_of_notMem (show s ∉ Iio (0 : ℝ) from fun h => lt_asymm hs h), add_zero]

theorem gluFun_neg (a b : L2p) {s : ℝ} (hs : s < 0) : gluFun a b s = a (-s) + I * b (-s) := by
  simp only [gluFun, Pi.add_apply]
  rw [indicator_of_notMem (show s ∉ Ioi (0 : ℝ) from fun h => lt_asymm hs h),
    indicator_of_mem (show s ∈ Iio (0 : ℝ) from hs), zero_add]

theorem memLp_gluFun (a b : L2p) : MemLp (gluFun a b) 2 volume := by
  refine MemLp.add ?_ ?_
  · exact (memLp_indicator_iff_restrict measurableSet_Ioi).2 ((Lp.memLp a).sub ((Lp.memLp b).const_mul I))
  · refine (memLp_indicator_iff_restrict measurableSet_Iio).2 ?_
    exact ((Lp.memLp a).comp_measurePreserving TrackE1.mp_neg_half).add
      (((Lp.memLp b).comp_measurePreserving TrackE1.mp_neg_half).const_mul I)

theorem par_I (x y : ℂ) : ‖x - I * y‖ ^ 2 + ‖x + I * y‖ ^ 2 = 2 * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2 := by
  have h := parallelogram_law_with_norm ℂ x (I * y)
  rw [norm_mul, Complex.norm_I, one_mul] at h
  linear_combination h

theorem integrableOn_sq (a : L2p) : IntegrableOn (fun t => ‖a t‖ ^ 2) (Ioi 0) :=
  (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable a)).1 (Lp.memLp a)

/-- **`∫_ℝ |G|² = 2∫_{t>0} |a|² + 2∫_{t>0} |b|²`.** -/
theorem integral_norm_sq_gluFun (a b : L2p) :
    ∫ s, ‖gluFun a b s‖ ^ 2 = 2 * (∫ t in Ioi 0, ‖a t‖ ^ 2) + 2 * ∫ t in Ioi 0, ‖b t‖ ^ 2 := by
  have hg : Integrable fun s => ‖gluFun a b s‖ ^ 2 :=
    (memLp_two_iff_integrable_sq_norm (memLp_gluFun a b).1).1 (memLp_gluFun a b)
  rw [← integral_add_compl measurableSet_Ioi hg, compl_Ioi, integral_Iic_eq_integral_Iio]
  have h1 : ∫ s in Ioi (0 : ℝ), ‖gluFun a b s‖ ^ 2 = ∫ s in Ioi (0 : ℝ), ‖a s - I * b s‖ ^ 2 :=
    setIntegral_congr_fun measurableSet_Ioi fun s hs => by rw [gluFun_pos a b hs]
  have h2 : ∫ s in Iio (0 : ℝ), ‖gluFun a b s‖ ^ 2 = ∫ s in Iio (0 : ℝ), ‖a (-s) + I * b (-s)‖ ^ 2 :=
    setIntegral_congr_fun measurableSet_Iio fun s hs => by rw [gluFun_neg a b hs]
  have h3 : ∫ s in Iio (0 : ℝ), ‖a (-s) + I * b (-s)‖ ^ 2 = ∫ s in Ioi (0 : ℝ), ‖a s + I * b s‖ ^ 2 :=
    TrackE1.mp_neg_half.integral_comp (Homeomorph.neg ℝ).measurableEmbedding (fun s => ‖a s + I * b s‖ ^ 2)
  have hm1 : MemLp (fun s => a s - I * b s) 2 ((volume : Measure ℝ).restrict (Ioi 0)) :=
    (Lp.memLp a).sub ((Lp.memLp b).const_mul I)
  have hm2 : MemLp (fun s => a s + I * b s) 2 ((volume : Measure ℝ).restrict (Ioi 0)) :=
    (Lp.memLp a).add ((Lp.memLp b).const_mul I)
  have i1 := (memLp_two_iff_integrable_sq_norm hm1.1).1 hm1
  have i2 := (memLp_two_iff_integrable_sq_norm hm2.1).1 hm2
  rw [h1, h2, h3, ← integral_add i1 i2, ← integral_const_mul, ← integral_const_mul,
    ← integral_add ((integrableOn_sq a).const_mul 2) ((integrableOn_sq b).const_mul 2)]
  refine integral_congr_ae (Eventually.of_forall fun s => ?_)
  exact par_I (a s) (b s)

/-! ## 3. The gluing unitary -/

/-- **The energy space in spectral coordinates**: `(a, b) = (t û, v̂) ∈ L²(ℝ₊) ⊕₂ L²(ℝ₊)`. -/
abbrev En : Type := WithLp 2 (L2p × L2p)

/-- The glued function as an element of `L²(ℝ)`, before the factor `1/√2`. -/
def glu0 (x : En) : L2R := (memLp_gluFun x.fst x.snd).toLp _

theorem glu0_ae (x : En) : (glu0 x : ℝ → ℂ) =ᵐ[volume] gluFun x.fst x.snd := (memLp_gluFun x.fst x.snd).coeFn_toLp

theorem glu0_add (x y : En) : glu0 (x + y) = glu0 x + glu0 y := by
  apply Lp.ext
  filter_upwards [glu0_ae (x + y), glu0_ae x, glu0_ae y, Lp.coeFn_add (glu0 x) (glu0 y),
    ae_pos (Lp.coeFn_add x.fst y.fst), ae_pos (Lp.coeFn_add x.snd y.snd),
    ae_neg (Lp.coeFn_add x.fst y.fst), ae_neg (Lp.coeFn_add x.snd y.snd), TrackE1.ae_ne_zero]
    with s h1 h2 h3 h4 h5 h6 h7 h8 h9
  rw [h1, h4, Pi.add_apply, h2, h3, WithLp.add_fst, WithLp.add_snd]
  rcases lt_or_gt_of_ne h9 with hs | hs
  · rw [gluFun_neg _ _ hs, gluFun_neg _ _ hs, gluFun_neg _ _ hs, h7 hs, h8 hs, Pi.add_apply, Pi.add_apply]
    ring
  · rw [gluFun_pos _ _ hs, gluFun_pos _ _ hs, gluFun_pos _ _ hs, h5 hs, h6 hs, Pi.add_apply, Pi.add_apply]
    ring

theorem glu0_smul (c : ℂ) (x : En) : glu0 (c • x) = c • glu0 x := by
  apply Lp.ext
  filter_upwards [glu0_ae (c • x), glu0_ae x, Lp.coeFn_smul c (glu0 x),
    ae_pos (Lp.coeFn_smul c x.fst), ae_pos (Lp.coeFn_smul c x.snd),
    ae_neg (Lp.coeFn_smul c x.fst), ae_neg (Lp.coeFn_smul c x.snd), TrackE1.ae_ne_zero]
    with s h1 h2 h3 h4 h5 h6 h7 h8
  rw [h1, h3, Pi.smul_apply, h2, WithLp.smul_fst, WithLp.smul_snd, smul_eq_mul]
  rcases lt_or_gt_of_ne h8 with hs | hs
  · rw [gluFun_neg _ _ hs, gluFun_neg _ _ hs, h6 hs, h7 hs, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    ring
  · rw [gluFun_pos _ _ hs, gluFun_pos _ _ hs, h4 hs, h5 hs, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    ring

theorem norm_glu (x : En) : ‖irt2 • glu0 x‖ = ‖x‖ := by
  have h : ‖irt2 • glu0 x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [norm_smul, mul_pow, norm_irt2_sq, TrackE1.norm_sq_Lp, WithLp.prod_norm_sq_eq_of_L2, TrackE1.norm_sq_Lp,
      TrackE1.norm_sq_Lp]
    have e : ∫ s, ‖(glu0 x : ℝ → ℂ) s‖ ^ 2 = ∫ s, ‖gluFun x.fst x.snd s‖ ^ 2 := by
      refine integral_congr_ae ?_
      filter_upwards [glu0_ae x] with s hs
      rw [hs]
    rw [e, integral_norm_sq_gluFun]
    ring
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h

/-- The gluing as a linear isometry. -/
def gluIso : En →ₗᵢ[ℂ] L2R where
  toFun x := irt2 • glu0 x
  map_add' x y := by rw [glu0_add, smul_add]
  map_smul' c x := by rw [glu0_smul, RingHom.id_apply, smul_comm]
  norm_map' := norm_glu

/-! ## 4. The inverse -/

/-- The reflection `G ↦ G(−·)` on `L²(ℝ)`. -/
def reflL (G : L2R) : L2R := Lp.compMeasurePreserving (fun s : ℝ => -s) (Measure.measurePreserving_neg volume) G

theorem reflL_ae (G : L2R) : (reflL G : ℝ → ℂ) =ᵐ[volume] fun s => G (-s) := Lp.coeFn_compMeasurePreserving G _

/-- `a = (G(t) + G(−t))/√2` on `t > 0`. -/
def invA (G : L2R) : L2p := irt2 • TrackE1.resL (G + reflL G)

/-- `b = i (G(t) − G(−t))/√2` on `t > 0`. -/
def invB (G : L2R) : L2p := (I * irt2) • TrackE1.resL (G - reflL G)

theorem invA_ae (G : L2R) :
    ∀ᵐ t ∂(volume : Measure ℝ).restrict (Ioi 0), invA G t = irt2 * (G t + G (-t)) := by
  filter_upwards [Lp.coeFn_smul irt2 (TrackE1.resL (G + reflL G)), TrackE1.resL_ae (G + reflL G),
    ae_restrict_of_ae (Lp.coeFn_add G (reflL G)), ae_restrict_of_ae (reflL_ae G)] with t h1 h2 h3 h4
  rw [invA, h1, Pi.smul_apply, h2, h3, Pi.add_apply, h4, smul_eq_mul]

theorem invB_ae (G : L2R) :
    ∀ᵐ t ∂(volume : Measure ℝ).restrict (Ioi 0), invB G t = I * irt2 * (G t - G (-t)) := by
  filter_upwards [Lp.coeFn_smul (I * irt2) (TrackE1.resL (G - reflL G)), TrackE1.resL_ae (G - reflL G),
    ae_restrict_of_ae (Lp.coeFn_sub G (reflL G)), ae_restrict_of_ae (reflL_ae G)] with t h1 h2 h3 h4
  rw [invB, h1, Pi.smul_apply, h2, h3, Pi.sub_apply, h4, smul_eq_mul]

/-- **The explicit inverse of the gluing.** -/
theorem gluE_inv (G : L2R) : gluIso (WithLp.toLp 2 (invA G, invB G)) = G := by
  change irt2 • glu0 (WithLp.toLp 2 (invA G, invB G)) = G
  apply Lp.ext
  filter_upwards [Lp.coeFn_smul irt2 (glu0 (WithLp.toLp 2 (invA G, invB G))),
    glu0_ae (WithLp.toLp 2 (invA G, invB G)), ae_pos (invA_ae G), ae_pos (invB_ae G), ae_neg (invA_ae G),
    ae_neg (invB_ae G), TrackE1.ae_ne_zero] with s h1 h2 h3 h4 h5 h6 h7
  rw [h1, Pi.smul_apply, h2, smul_eq_mul, WithLp.toLp_fst, WithLp.toLp_snd]
  rcases lt_or_gt_of_ne h7 with hs | hs
  · rw [gluFun_neg _ _ hs, h5 hs, h6 hs, neg_neg]
    linear_combination (G (-s) + G s - (G (-s) - G s)) * irt2_mul_irt2 + irt2 * irt2 * (G (-s) - G s) * I_sq
  · rw [gluFun_pos _ _ hs, h3 hs, h4 hs]
    linear_combination (G s + G (-s) + (G s - G (-s))) * irt2_mul_irt2 - irt2 * irt2 * (G s - G (-s)) * I_sq

/-- **The gluing unitary** `En ≃ₗᵢ L²(ℝ)`, `(a, b) ↦ G/√2`. -/
def gluE : En ≃ₗᵢ[ℂ] L2R :=
  LinearIsometryEquiv.ofSurjective gluIso fun G => ⟨WithLp.toLp 2 (invA G, invB G), gluE_inv G⟩

theorem gluE_apply (x : En) : gluE x = irt2 • glu0 x := rfl

theorem coeFn_gluE (x : En) : (gluE x : ℝ → ℂ) =ᵐ[volume] fun s => irt2 * gluFun x.fst x.snd s := by
  filter_upwards [Lp.coeFn_smul irt2 (glu0 x), glu0_ae x] with s h1 h2
  rw [gluE_apply, h1, Pi.smul_apply, h2, smul_eq_mul]

/-! ## 5. The free wave group -/

/-- `cos(τt)`. -/
def cosM (τ t : ℝ) : ℂ := (Real.cos (τ * t) : ℂ)

/-- `sin(τt)`. -/
def sinM (τ t : ℝ) : ℂ := (Real.sin (τ * t) : ℂ)

theorem measurable_cosM (τ : ℝ) : Measurable (cosM τ) := by
  unfold cosM
  fun_prop

theorem measurable_sinM (τ : ℝ) : Measurable (sinM τ) := by
  unfold sinM
  fun_prop

theorem norm_cosM_le (τ t : ℝ) : ‖cosM τ t‖ ≤ 1 := by
  rw [cosM, Complex.norm_real, Real.norm_eq_abs]
  exact Real.abs_cos_le_one _

theorem norm_sinM_le (τ t : ℝ) : ‖sinM τ t‖ ≤ 1 := by
  rw [sinM, Complex.norm_real, Real.norm_eq_abs]
  exact Real.abs_sin_le_one _

/-- Multiplication by `cos(τt)` on `L²(ℝ₊)`. -/
def mcos (τ : ℝ) : L2p →L[ℂ] L2p := mulL _ (cosM τ) (measurable_cosM τ) (norm_cosM_le τ)

/-- Multiplication by `sin(τt)` on `L²(ℝ₊)`. -/
def msin (τ : ℝ) : L2p →L[ℂ] L2p := mulL _ (sinM τ) (measurable_sinM τ) (norm_sinM_le τ)

/-- **The free wave evolution in spectral coordinates**: `(a, b) ↦ (cos(τt) a + sin(τt) b, −sin(τt) a + cos(τt) b)`. -/
def waveFun (τ : ℝ) (x : En) : En :=
  WithLp.toLp 2 (mcos τ x.fst + msin τ x.snd, -(msin τ x.fst) + mcos τ x.snd)

theorem waveFun_fst_ae (τ : ℝ) (x : En) :
    ∀ᵐ t ∂(volume : Measure ℝ).restrict (Ioi 0), (waveFun τ x).fst t = cosM τ t * x.fst t + sinM τ t * x.snd t := by
  filter_upwards [Lp.coeFn_add (mcos τ x.fst) (msin τ x.snd), coeFn_mulL (measurable_cosM τ) (norm_cosM_le τ) x.fst,
    coeFn_mulL (measurable_sinM τ) (norm_sinM_le τ) x.snd] with t h1 h2 h3
  change (mcos τ x.fst + msin τ x.snd : L2p) t = _
  rw [h1, Pi.add_apply]
  change (mulL _ (cosM τ) _ _ x.fst : L2p) t + (mulL _ (sinM τ) _ _ x.snd : L2p) t = _
  rw [h2, h3]

theorem waveFun_snd_ae (τ : ℝ) (x : En) :
    ∀ᵐ t ∂(volume : Measure ℝ).restrict (Ioi 0),
      (waveFun τ x).snd t = -(sinM τ t * x.fst t) + cosM τ t * x.snd t := by
  filter_upwards [Lp.coeFn_add (-(msin τ x.fst)) (mcos τ x.snd), Lp.coeFn_neg (msin τ x.fst),
    coeFn_mulL (measurable_sinM τ) (norm_sinM_le τ) x.fst, coeFn_mulL (measurable_cosM τ) (norm_cosM_le τ) x.snd]
    with t h1 h2 h3 h4
  change (-(msin τ x.fst) + mcos τ x.snd : L2p) t = _
  rw [h1, Pi.add_apply, h2, Pi.neg_apply]
  change -(mulL _ (sinM τ) _ _ x.fst : L2p) t + (mulL _ (cosM τ) _ _ x.snd : L2p) t = _
  rw [h3, h4]

/-- **In the glued coordinate the free wave evolution is the modulation `e^{iτs}`**: `gluE ∘ waveFun τ = modL2 τ ∘ gluE`. -/
theorem gluE_waveFun (τ : ℝ) (x : En) : gluE (waveFun τ x) = modL2 τ (gluE x) := by
  apply Lp.ext
  filter_upwards [coeFn_gluE (waveFun τ x), coeFn_modL2 τ (gluE x), coeFn_gluE x, ae_pos (waveFun_fst_ae τ x),
    ae_pos (waveFun_snd_ae τ x), ae_neg (waveFun_fst_ae τ x), ae_neg (waveFun_snd_ae τ x), TrackE1.ae_ne_zero]
    with s h1 h2 h3 h4 h5 h6 h7 h8
  rw [h1, h2, h3, chr_eq_cos_sin]
  rcases lt_or_gt_of_ne h8 with hs | hs
  · rw [gluFun_neg _ _ hs, gluFun_neg _ _ hs, h6 hs, h7 hs]
    simp only [cosM, sinM, mul_neg, Real.cos_neg, Real.sin_neg, Complex.ofReal_neg]
    linear_combination (-(irt2 * (Real.sin (τ * s) : ℂ) * x.snd (-s))) * I_sq
  · rw [gluFun_pos _ _ hs, gluFun_pos _ _ hs, h4 hs, h5 hs]
    simp only [cosM, sinM]
    linear_combination (irt2 * (Real.sin (τ * s) : ℂ) * x.snd s) * I_sq

/-- **The free wave group on the spectral energy space**: `wave τ = gluE⁻¹ ∘ modL2 τ ∘ gluE`, a unitary. -/
def wave (τ : ℝ) : En ≃ₗᵢ[ℂ] En := (gluE.trans (modL2 τ)).trans gluE.symm

theorem wave_apply (τ : ℝ) (x : En) : wave τ x = gluE.symm (modL2 τ (gluE x)) := rfl

/-- **The wave group is the free wave evolution** `(a, b) ↦ (cos(τt) a + sin(τt) b, −sin(τt) a + cos(τt) b)`. -/
theorem wave_eq (τ : ℝ) (x : En) : wave τ x = waveFun τ x := by
  rw [wave_apply, ← gluE_waveFun, LinearIsometryEquiv.symm_apply_apply]

/-- **`gluE` conjugates the wave group to the modulation group.** -/
theorem gluE_wave (τ : ℝ) (x : En) : gluE (wave τ x) = modL2 τ (gluE x) := by
  rw [wave_apply, LinearIsometryEquiv.apply_symm_apply]

theorem wave_add (τ σ : ℝ) (x : En) : wave (τ + σ) x = wave τ (wave σ x) := by
  rw [wave_apply, wave_apply, wave_apply, modL2_add, LinearIsometryEquiv.apply_symm_apply]

theorem wave_zero (x : En) : wave 0 x = x := by
  rw [wave_apply, modL2_zero, LinearIsometryEquiv.symm_apply_apply]

theorem continuous_wave (x : En) : Continuous fun τ => wave τ x :=
  gluE.symm.continuous.comp (continuous_modL2 (gluE x))

end RH.WaveSystem.TrackF2
