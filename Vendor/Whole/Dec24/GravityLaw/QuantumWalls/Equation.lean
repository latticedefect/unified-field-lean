import Vendor.Whole.Dec24.GravityLaw.QuantumWalls.CutWave
import Vendor.Whole.Dec24.GravityLaw.QuantumWalls.Limit
import Vendor.Whole.Dec24.GravityLaw.BianchiNine.HalfPlane
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-!
# The solutions solve the differential equation

`wave_equation`: for every `C²` function `v` of compact support in the half-plane, odd under the relabellings or not,
`∫ u (hypLap v + q v + v) = ∫ f v` for `u = wave q f`: the equation `(hypLap + q + 1) u = f` in the sense of distributions, on the
whole half-plane, with the real potential `q`. It holds across the walls.

* `wave_equation_odd`: for `v` odd under the relabellings, from the energy space (`wave_weak`) and the weak derivatives.
* `wave_equation`: the general case, by averaging `v` over the relabellings: `hypLap`, the potential and the measure are invariant.
* `slice_equation`: the same for the potential of the quantum constraint on the slice `s`, for `s` large.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.QuantumWalls

open MeasureTheory Set Filter UpperHalfPlane Submodule
open scoped Topology
open RH.GravityLaw.BianchiNine RH.BilliardBound
open RH.GravityLaw.ManyPoints (lap1 C2 lap1_W C2_W)
open RH.Paths.Scattering (hypLap)
open scoped ComplexConjugate ContDiff

/-- A `C²` function of compact support on the half-plane. -/
structure IsTestH (v : ℍ → ℂ) : Prop where
  smooth : C2 v
  compact : HasCompactSupport v

theorem IsTestH.cont {v : ℍ → ℂ} (hv : IsTestH v) : Continuous v := by
  have h := hv.smooth.continuousOn.comp_continuous UpperHalfPlane.continuous_coe fun z => z.im_pos
  refine h.congr fun z => ?_
  show v (ofComplex (z : ℂ)) = v z
  rw [ofComplex_apply]

/-- The function on `ℂ`, zero off the half-plane. -/
def ext0 (v : ℍ → ℂ) : ℂ → ℂ := upper.indicator fun w => v (ofComplex w)

theorem ext0_coe (v : ℍ → ℂ) (z : ℍ) : ext0 v z = v z := by
  rw [ext0, indicator_of_mem (show (z : ℂ) ∈ upper from z.im_pos), ofComplex_apply]

theorem ext0_zero {v : ℍ → ℂ} {w : ℂ} (h : w ∉ ((↑) '' tsupport v : Set ℂ)) : ext0 v w = 0 := by
  by_cases hw : w ∈ upper
  · have h1 := ext0_coe v ⟨w, hw⟩
    refine Eq.trans h1 (image_eq_zero_of_notMem_tsupport fun h2 => h ?_)
    exact mem_image_of_mem (fun z : ℍ => (z : ℂ)) h2
  · exact indicator_of_notMem hw _

theorem ext0_smooth {v : ℍ → ℂ} (hv : IsTestH v) : ContDiff ℝ 2 (ext0 v) := by
  have hK : IsCompact ((↑) '' tsupport v : Set ℂ) := hv.compact.isCompact.image UpperHalfPlane.continuous_coe
  rw [contDiff_iff_contDiffAt]
  intro w
  by_cases hw : w ∈ upper
  · refine (hv.smooth.contDiffAt (isOpen_upper.mem_nhds hw)).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_upper.mem_nhds hw] with u hu using indicator_of_mem hu _
  · refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
    have h1 : w ∉ ((↑) '' tsupport v : Set ℂ) := by
      rintro ⟨z, -, rfl⟩
      exact hw z.im_pos
    filter_upwards [hK.isClosed.isOpen_compl.mem_nhds h1] with u hu using ext0_zero hu

theorem ext0_supp {v : ℍ → ℂ} (hv : IsTestH v) : HasCompactSupport (ext0 v) ∧ tsupport (ext0 v) ⊆ upper := by
  have hK : IsCompact ((↑) '' tsupport v : Set ℂ) := hv.compact.isCompact.image UpperHalfPlane.continuous_coe
  have h1 : tsupport (ext0 v) ⊆ (↑) '' tsupport v :=
    closure_minimal (fun w hw => by_contra fun h => hw (ext0_zero h)) hK.isClosed
  refine ⟨HasCompactSupport.of_support_subset_isCompact hK (subset_closure.trans h1), h1.trans ?_⟩
  rintro _ ⟨z, -, rfl⟩
  exact z.im_pos

/-- The function and its two derivatives are test functions of class `C¹`. -/
theorem ext0_test {v : ℍ → ℂ} (hv : IsTestH v) : IsTest (ext0 v) :=
  ⟨(ext0_smooth hv).of_le (by norm_num), (ext0_supp hv).1, (ext0_supp hv).2⟩

theorem ext0_test_d {v : ℍ → ℂ} (hv : IsTestH v) (e : ℂ) : IsTest fun w => fderiv ℝ (ext0 v) w e := by
  refine ⟨((ext0_smooth hv).fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const, ?_, ?_⟩
  · exact ((ext0_supp hv).1.fderiv (𝕜 := ℝ)).comp_left (g := fun L : ℂ →L[ℝ] ℂ => L e) rfl
  · refine (closure_mono fun z hz => ?_).trans ((tsupport_fderiv_subset ℝ (f := ext0 v)).trans (ext0_supp hv).2)
    intro h0
    exact hz (show fderiv ℝ (ext0 v) z e = 0 by rw [h0]; rfl)

theorem lap1_ext0 {v : ℍ → ℂ} (hv : IsTestH v) (z : ℍ) : lap1 v z = -((z.im : ℂ) ^ 2) *
    (fderiv ℝ (fun w => fderiv ℝ (ext0 v) w 1) z 1 + fderiv ℝ (fun w => fderiv ℝ (ext0 v) w Complex.I) z Complex.I) := by
  have h1 : lap1 v z = hypLap (ext0 v) z :=
    RH.GravityLaw.ManyPoints.hypLap_congr (fun w hw => by
      show v (ofComplex w) = ext0 v w
      rw [ext0, indicator_of_mem (show w ∈ upper from hw)]) z
  have h2 := hypLap_eq (ext0 v) (z.re, z.im)
  rw [BilliardBound.coe_eq] at h2
  rw [h1, h2, RH.GravityLaw.ManyPoints.pxx_eq_second (ext0_smooth hv).contDiffOn, RH.GravityLaw.ManyPoints.pyy_eq_second (ext0_smooth hv).contDiffOn]

theorem lap1_test {v : ℍ → ℂ} (hv : IsTestH v) : Continuous (lap1 v) ∧ HasCompactSupport (lap1 v) := by
  have t1 := ext0_test_d hv 1
  have t2 := ext0_test_d hv Complex.I
  have e : lap1 v = fun z : ℍ => -((z.im : ℂ) ^ 2 * fderiv ℝ (fun w => fderiv ℝ (ext0 v) w 1) z 1 +
      (z.im : ℂ) ^ 2 * fderiv ℝ (fun w => fderiv ℝ (ext0 v) w Complex.I) z Complex.I) := funext fun z => by
    rw [lap1_ext0 hv]; ring
  rw [e]
  exact ⟨((t1.cont_d 1).add (t2.cont_d Complex.I)).neg, ((t1.supp_d 1).add (t2.supp_d Complex.I)).neg⟩

/-- The test function as a wave of finite energy. -/
def testV {v : ℍ → ℂ} (hv : IsTestH v) (m : ℍ → ℝ) (hm : Continuous m) : Q4 :=
  WithLp.toLp 2 ![(memLp_cs hv.cont hv.compact).toLp _,
    (memLp_cs (ext0_test_d hv 1).cont_im (ext0_test_d hv 1).supp_im).toLp _,
    (memLp_cs (ext0_test_d hv Complex.I).cont_im (ext0_test_d hv Complex.I).supp_im).toLp _,
    (memLp_cs (h := fun z : ℍ => ((m z : ℝ) : ℂ) * v z) ((Complex.continuous_ofReal.comp hm).mul hv.cont) hv.compact.mul_left).toLp _]

theorem integral_plane (F : ℂ → ℂ) (hF : ∀ w : ℂ, w.im ≤ 0 → F w = 0) :
    ∫ z : ℍ, (z.im : ℂ) ^ 2 * F z = ∫ p : ℝ × ℝ, F (p.1 + p.2 * Complex.I) := by
  have h := integral_halfPlane fun w => (w.im : ℂ) ^ 2 * F w
  have h0 : ∫ z : ℍ, (z.im : ℂ) ^ 2 * F z = ∫ z : ℍ, (fun w : ℂ => (w.im : ℂ) ^ 2 * F w) z := rfl
  refine h0.trans (h.trans (Eq.trans ?_ (setIntegral_eq_integral_of_forall_compl_eq_zero (s := {p : ℝ × ℝ | 0 < p.2}) fun p hp => ?_)))
  · refine setIntegral_congr_fun (measurableSet_lt measurable_const measurable_snd) fun p hp => ?_
    have hp : 0 < p.2 := hp
    have hi : ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I).im = p.2 := by simp
    simp only [hi, Complex.real_smul]
    push_cast
    have : (p.2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hp.ne'
    field_simp
  · refine hF _ ?_
    have : ¬ 0 < p.2 := hp
    simpa using this

/-- The integral of a derivative of a function of compact support is zero. -/
theorem integral_fderiv_test {F : ℂ → ℂ} (hF : IsTest F) (e : ℂ) : ∫ z : ℍ, (z.im : ℂ) ^ 2 * fderiv ℝ F z e = 0 := by
  rw [integral_plane fun w => fderiv ℝ F w e]
  · have h1 : ∫ w : ℂ, fderiv ℝ F w e = 0 := by
      have hs : HasCompactSupport fun w => fderiv ℝ F w e :=
        (hF.compact.fderiv (𝕜 := ℝ)).comp_left (g := fun L : ℂ →L[ℝ] ℂ => L e) rfl
      have hc : Continuous fun w => fderiv ℝ F w e := (hF.smooth.continuous_fderiv one_ne_zero).clm_apply continuous_const
      have h2 := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := (volume : Measure ℂ)) (f := F) (g := fun _ : ℂ => (1 : ℂ)) (v := e)
        (by simpa using hc.integrable_of_hasCompactSupport hs) (by simp)
        (by simpa using hF.smooth.continuous.integrable_of_hasCompactSupport hF.compact)
        (fun x _ => (hF.smooth.differentiable one_ne_zero).differentiableAt) (fun x _ => differentiableAt_const _)
      simpa using h2
    rw [← Complex.volume_preserving_equiv_real_prod.symm.integral_comp Complex.measurableEquivRealProd.symm.measurableEmbedding] at h1
    refine Eq.trans (integral_congr_ae (ae_of_all _ fun p => ?_)) h1
    simp only [Complex.measurableEquivRealProd_symm_apply, Complex.mk_eq_add_mul_I]
  · intro w hw
    have h1 : w ∉ tsupport F := fun h => absurd (hF.inside h) (not_lt.2 hw)
    have h2 : fderiv ℝ F w = 0 := image_eq_zero_of_notMem_tsupport fun h => h1 (tsupport_fderiv_subset ℝ h)
    rw [h2]; rfl

/-! ## 1. Smooth functions have their weak derivatives -/

theorem IsTest.mul {A B : ℂ → ℂ} (hA : IsTest A) (hB : IsTest B) : IsTest fun w => A w * B w :=
  ⟨hA.smooth.mul hB.smooth, hB.compact.mul_left, (closure_mono (show Function.support (fun w => A w * B w) ⊆ Function.support B from
    fun w hw h => hw (show A w * B w = 0 by rw [show B w = 0 from h, mul_zero]))).trans hB.inside⟩

theorem weakGrad_ext0 {v : ℍ → ℂ} (hv : IsTestH v) : WeakGrad v (fun z : ℍ => (z.im : ℂ) * fderiv ℝ (ext0 v) z 1)
    fun z : ℍ => (z.im : ℂ) * fderiv ℝ (ext0 v) z Complex.I := by
  have hE := ext0_test hv
  have key : ∀ (A : ℂ → ℂ) (_ : IsTest A) (e : ℂ), ∫ z : ℍ, (z.im : ℂ) * fderiv ℝ (ext0 v) z e * ((z.im : ℂ) * A z) =
      -∫ z : ℍ, v z * ((z.im : ℂ) ^ 2 * fderiv ℝ A z e) := fun A hA e => by
    have h1 := integral_fderiv_test (hE.mul hA) e
    have i1 : Integrable fun z : ℍ => (z.im : ℂ) * fderiv ℝ (ext0 v) z e * ((z.im : ℂ) * A z) :=
      ((continuous_im'.mul (hE.fderiv_cont e)).mul hA.cont_im).integrable_of_hasCompactSupport hA.supp_im.mul_left
    have i2 : Integrable fun z : ℍ => v z * ((z.im : ℂ) ^ 2 * fderiv ℝ A z e) :=
      (hv.cont.mul (hA.cont_d e)).integrable_of_hasCompactSupport (hA.supp_d e).mul_left
    rw [← add_eq_zero_iff_eq_neg, ← integral_add i1 i2, ← h1]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    have d1 : DifferentiableAt ℝ (ext0 v) z := (hE.smooth.differentiable one_ne_zero).differentiableAt
    have d2 : DifferentiableAt ℝ A z := (hA.smooth.differentiable one_ne_zero).differentiableAt
    simp only
    rw [fderiv_fun_mul d1 d2]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul, ext0_coe]
    ring
  exact fun A hA => ⟨key A hA 1, key A hA Complex.I⟩

theorem testV_mem {v : ℍ → ℂ} (hv : IsTestH v) (hR : RelPt v) {q : ℍ → ℝ} (hq : Continuous q) :
    testV hv (fun z => √(q z)) (Real.continuous_sqrt.comp hq) ∈ dom q := by
  have e0 : (testV hv (fun z => √(q z)) (Real.continuous_sqrt.comp hq) 0 : ℍ → ℂ) =ᵐ[volume] v :=
    (memLp_cs hv.cont hv.compact).coeFn_toLp
  refine ⟨(mem_base _).2 ⟨(weakGrad_ext0 hv).congr e0 (memLp_cs (ext0_test_d hv 1).cont_im (ext0_test_d hv 1).supp_im).coeFn_toLp
    (memLp_cs (ext0_test_d hv Complex.I).cont_im (ext0_test_d hv Complex.I).supp_im).coeFn_toLp, ?_⟩, ?_⟩
  · exact RelOdd.congr (fun g hg => ae_of_all _ fun z => hR g hg z) e0
  · show (testV hv (fun z => √(q z)) (Real.continuous_sqrt.comp hq) 3 : ℍ → ℂ) =ᵐ[volume] fun z => ((√(q z) : ℝ) : ℂ) * _
    have e3 := (memLp_cs (h := fun z : ℍ => ((√(q z) : ℝ) : ℂ) * v z) ((Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp hq)).mul hv.cont)
      hv.compact.mul_left).coeFn_toLp
    filter_upwards [e0, e3] with z a b
    rw [a]; exact b

theorem inner_cs {F : ℍ → ℂ} (hc : Continuous F) (hs : HasCompactSupport F) (u : L2) :
    inner ℂ ((memLp_cs hc hs).toLp F : L2) u = ∫ z, u z * conj (F z) := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [(memLp_cs hc hs).coeFn_toLp] with z hz
  rw [hz, RCLike.inner_apply]

/-! ## 2. The equation -/

/-- `(hypLap + q + 1) v`. -/
def Lq (q : ℍ → ℝ) (v : ℍ → ℂ) (z : ℍ) : ℂ := lap1 v z + (q z : ℂ) * v z + v z

theorem IsTestH.conj {v : ℍ → ℂ} (hv : IsTestH v) : IsTestH fun z => conj (v z) :=
  ⟨Complex.conjCLE.contDiff.comp_contDiffOn hv.smooth, hv.compact.comp_left (map_zero _)⟩

theorem ext0_conj (v : ℍ → ℂ) : ext0 (fun z => conj (v z)) = fun w => conj (ext0 v w) := funext fun w => by
  by_cases hw : w ∈ upper
  · simp only [ext0, indicator_of_mem hw]
  · simp only [ext0, indicator_of_notMem hw, map_zero]

theorem fderiv_ext0_conj {v : ℍ → ℂ} (hv : IsTestH v) (w e : ℂ) :
    fderiv ℝ (ext0 fun z => conj (v z)) w e = conj (fderiv ℝ (ext0 v) w e) := by
  rw [ext0_conj]
  have hd : HasFDerivAt (ext0 v) (fderiv ℝ (ext0 v) w) w :=
    (((ext0_smooth hv).differentiable two_ne_zero).differentiableAt).hasFDerivAt
  have h1 := (Complex.conjCLE.toContinuousLinearMap.hasFDerivAt (x := ext0 v w)).comp w hd
  exact congrArg (fun L : ℂ →L[ℝ] ℂ => L e) h1.fderiv

/-- The equation against test functions odd under the relabellings. -/
theorem wave_equation_odd {q : ℍ → ℝ} (hq : Continuous q) (hq0 : ∀ z, 0 ≤ q z) (f : L2) {v : ℍ → ℂ} (hv : IsTestH v) (hR : RelPt v) :
    ∫ z, wave q f z * Lq q v z = ∫ z, f z * v z := by
  have hc := hv.conj
  set m : ℍ → ℝ := fun z => √(q z)
  have hm : Continuous m := Real.continuous_sqrt.comp hq
  have h := wave_weak q f (testV_mem hc hR.conj hq)
  set G := waveQ q f with hG
  have hGd : G ∈ dom q := waveQ_mem q f
  have hW := ((mem_base G).1 hGd.1).1
  have e0 : ∀ u : L2, inner ℂ (testV hc m hm 0) u = ∫ z, u z * v z := fun u => by
    refine (inner_cs hc.cont hc.compact u).trans (integral_congr_ae (ae_of_all _ fun z => ?_))
    simp only [Complex.conj_conj]
  have e1 : inner ℂ (testV hc m hm 1) (G 1) = -∫ z : ℍ, G 0 z * ((z.im : ℂ) ^ 2 * fderiv ℝ (fun w => fderiv ℝ (ext0 v) w 1) z 1) := by
    rw [← (hW _ (ext0_test_d hv 1)).1]
    refine (inner_cs (ext0_test_d hc 1).cont_im (ext0_test_d hc 1).supp_im (G 1)).trans (integral_congr_ae (ae_of_all _ fun z => ?_))
    simp only [map_mul, Complex.conj_ofReal, fderiv_ext0_conj hv, Complex.conj_conj]
  have e2 : inner ℂ (testV hc m hm 2) (G 2) =
      -∫ z : ℍ, G 0 z * ((z.im : ℂ) ^ 2 * fderiv ℝ (fun w => fderiv ℝ (ext0 v) w Complex.I) z Complex.I) := by
    rw [← (hW _ (ext0_test_d hv Complex.I)).2]
    refine (inner_cs (ext0_test_d hc Complex.I).cont_im (ext0_test_d hc Complex.I).supp_im (G 2)).trans
      (integral_congr_ae (ae_of_all _ fun z => ?_))
    simp only [map_mul, Complex.conj_ofReal, fderiv_ext0_conj hv, Complex.conj_conj]
  have e3 : inner ℂ (testV hc m hm 3) (G 3) = ∫ z, G 0 z * ((q z : ℂ) * v z) := by
    refine (inner_cs (F := fun z : ℍ => ((m z : ℝ) : ℂ) * conj (v z)) ((Complex.continuous_ofReal.comp hm).mul hc.cont) hc.compact.mul_left
      (G 3)).trans (integral_congr_ae ?_)
    have h3 : (G 3 : ℍ → ℂ) =ᵐ[volume] fun z => ((√(q z) : ℝ) : ℂ) * G 0 z := hGd.2
    filter_upwards [h3] with z hz
    have hs : ((√(q z) : ℝ) : ℂ) * ((√(q z) : ℝ) : ℂ) = (q z : ℂ) := by rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hq0 z)]
    rw [hz]
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_conj, m]
    linear_combination (G 0 z * v z) * hs
  have hi : ∀ {F : ℍ → ℂ}, Continuous F → HasCompactSupport F → Integrable fun z => G 0 z * F z := fun hF hs =>
    (Lp.memLp (G 0)).integrable_mul (memLp_cs hF hs)
  have t1 := ext0_test_d hv 1
  have t2 := ext0_test_d hv Complex.I
  have j0 := hi hv.cont hv.compact
  have j1 : Integrable fun z : ℍ => -(G 0 z * ((z.im : ℂ) ^ 2 * fderiv ℝ (fun w => fderiv ℝ (ext0 v) w 1) z 1)) :=
    (hi (t1.cont_d 1) (t1.supp_d 1)).neg
  have j2 : Integrable fun z : ℍ => -(G 0 z * ((z.im : ℂ) ^ 2 * fderiv ℝ (fun w => fderiv ℝ (ext0 v) w Complex.I) z Complex.I)) :=
    (hi (t2.cont_d Complex.I) (t2.supp_d Complex.I)).neg
  have j3 : Integrable fun z : ℍ => G 0 z * ((q z : ℂ) * v z) :=
    hi (F := fun z : ℍ => (q z : ℂ) * v z) ((Complex.continuous_ofReal.comp hq).mul hv.cont) hv.compact.mul_left
  have j01 : Integrable fun z : ℍ => G 0 z * v z + -(G 0 z * ((z.im : ℂ) ^ 2 * fderiv ℝ (fun w => fderiv ℝ (ext0 v) w 1) z 1)) := j0.add j1
  have j012 : Integrable fun z : ℍ => G 0 z * v z + -(G 0 z * ((z.im : ℂ) ^ 2 * fderiv ℝ (fun w => fderiv ℝ (ext0 v) w 1) z 1)) +
      -(G 0 z * ((z.im : ℂ) ^ 2 * fderiv ℝ (fun w => fderiv ℝ (ext0 v) w Complex.I) z Complex.I)) := j01.add j2
  change inner ℂ (testV hc m hm 0) (G 0) + inner ℂ (testV hc m hm 1) (G 1) + inner ℂ (testV hc m hm 2) (G 2) + inner ℂ (testV hc m hm 3) (G 3) =
    inner ℂ (testV hc m hm 0) f at h
  rw [e0, e0, e1, e2, e3, ← integral_neg, ← integral_neg, ← integral_add j0 j1, ← integral_add j01 j2, ← integral_add j012 j3] at h
  rw [← h]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  simp only [Lq, lap1_ext0 hv]
  show G 0 z * _ = _
  ring

/-! ## 3. The relabellings -/

/-- The relabelling group, inside the reflection group. -/
def Rel : Subgroup W := relabelGroup.subgroupOf W

theorem mem_Rel (g : W) : g ∈ Rel ↔ (g : Equiv.Perm ℍ) ∈ relabelGroup := Iff.rfl

instance : Finite Rel := by
  choose σ hσ using fun g : Rel => relabel_perm ((mem_Rel g.1).1 g.2)
  refine Finite.of_injective σ fun g h e => Subtype.ext (Subtype.ext (Equiv.ext fun z => ?_))
  have h1 : betaOf 1 ((g.1 : Equiv.Perm ℍ) z) = betaOf 1 ((h.1 : Equiv.Perm ℍ) z) := funext fun i => by rw [hσ g z i, hσ h z i, e]
  have h2 := congrArg planePt h1
  rwa [planePt_betaOf one_pos, planePt_betaOf one_pos] at h2

noncomputable instance : Fintype Rel := Fintype.ofFinite _

theorem IsTestH.smul {v : ℍ → ℂ} (hv : IsTestH v) (g : W) : IsTestH fun z => v (g • z) :=
  ⟨C2_W hv.smooth g, hv.compact.comp_homeomorph (Homeomorph.smul g)⟩

theorem lap1_add {v w : ℍ → ℂ} (hv : C2 v) (hw : C2 w) (z : ℍ) : lap1 (fun z => v z + w z) z = lap1 v z + lap1 w z :=
  RH.GravityLaw.WaveBasis.hypLap_add (f := fun u => v (ofComplex u)) (g := fun u => w (ofComplex u)) hv hw z

theorem lap1_smul (a : ℂ) (v : ℍ → ℂ) (z : ℍ) : lap1 (fun z => a * v z) z = a * lap1 v z :=
  RH.GravityLaw.WaveBasis.hypLap_smul (f := fun u => v (ofComplex u)) a z

theorem sum_test {ι : Type*} (S : Finset ι) {v : ι → ℍ → ℂ} (hv : ∀ i, IsTestH (v i)) (a : ι → ℂ) (q : ℍ → ℝ) :
    IsTestH (fun z => ∑ i ∈ S, a i * v i z) ∧ ∀ z, Lq q (fun z => ∑ i ∈ S, a i * v i z) z = ∑ i ∈ S, a i * Lq q (v i) z := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    refine ⟨⟨contDiffOn_const, HasCompactSupport.zero⟩, fun z => ?_⟩
    have := lap1_smul 0 (fun _ => 0) z
    simp only [zero_mul] at this
    simp only [Lq, this]; ring
  | insert i S hi ih =>
    obtain ⟨h1, h2⟩ := ih
    simp only [Finset.sum_insert hi]
    have h3 : IsTestH fun z => a i * v i z := ⟨contDiffOn_const.mul (hv i).smooth, (hv i).compact.mul_left⟩
    refine ⟨⟨h3.smooth.add h1.smooth, h3.compact.add h1.compact⟩, fun z => ?_⟩
    rw [← h2 z]
    simp only [Lq]
    rw [lap1_add h3.smooth h1.smooth, lap1_smul]
    ring

/-- Against a function odd under the relabellings, relabelling the test function changes the sign only. -/
theorem integral_rel {u : ℍ → ℂ} (hu : RelOdd u) {g : W} (hg : (g : Equiv.Perm ℍ) ∈ relabelGroup) (F : ℍ → ℂ) :
    (chi g : ℂ) * ∫ z, u z * F (g • z) = ∫ z, u z * F z := by
  rw [← integral_smul_eq_self (μ := (volume : Measure ℍ)) (fun z => u z * F z) (g := g), ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [hu g hg] with z hz
  rw [hz]; ring

/-- **The solution solves the differential equation in the sense of distributions, on the whole half-plane.** `q` is a continuous
potential `≥ 0`, invariant under the relabellings; `f ∈ L²` is odd under them; `v` is any `C²` function of compact support. -/
theorem wave_equation {q : ℍ → ℝ} (hq : Continuous q) (hq0 : ∀ z, 0 ≤ q z)
    (hqr : ∀ g : W, (g : Equiv.Perm ℍ) ∈ relabelGroup → ∀ z, q (g • z) = q z) {f : L2} (hf : RelOdd f) {v : ℍ → ℂ} (hv : IsTestH v) :
    ∫ z, wave q f z * (lap1 v z + (q z : ℂ) * v z + v z) = ∫ z, f z * v z := by
  have hu : RelOdd (wave q f) := ((mem_base _).1 (waveQ_mem q f).1).2
  -- the odd part of the test function
  set va : ℍ → ℂ := fun z => ∑ g : Rel, (chi g.1 : ℂ) * v (g.1 • z) with hva
  obtain ⟨h1, h2⟩ := sum_test Finset.univ (fun g : Rel => hv.smul g.1) (fun g => (chi g.1 : ℂ)) q
  have hR : RelPt va := fun k hk z => by
    simp only [hva]
    rw [Finset.mul_sum]
    refine Fintype.sum_equiv (Equiv.mulRight (⟨k, hk⟩ : Rel)) _ _ fun g => ?_
    show (chi g.1 : ℂ) * v (g.1 • k • z) = (chi k : ℂ) * ((chi (g.1 * k) : ℂ) * v ((g.1 * k) • z))
    rw [mul_smul, chi_mul]
    push_cast
    linear_combination -((chi g.1 : ℂ) * v (g.1 • k • z)) * chi_sq' k
  have h3 := wave_equation_odd hq hq0 f h1 hR
  have hL : ∀ (g : Rel) z, Lq q (fun z => v (g.1 • z)) z = Lq q v (g.1 • z) := fun g z => by
    simp only [Lq]
    rw [lap1_W hv.smooth g.1 z, hqr g.1 g.2 z]
  have hLc : Continuous (Lq q v) ∧ HasCompactSupport (Lq q v) := by
    obtain ⟨a, b⟩ := lap1_test hv
    exact ⟨(a.add ((Complex.continuous_ofReal.comp hq).mul hv.cont)).add hv.cont, (b.add hv.compact.mul_left).add hv.compact⟩
  have hi : ∀ (w : L2) {F : ℍ → ℂ}, Continuous F → HasCompactSupport F → ∀ g : Rel, Integrable fun z => w z * ((chi g.1 : ℂ) * F (g.1 • z)) :=
    fun w F hF hs g => (Lp.memLp w).integrable_mul (memLp_cs (continuous_const.mul (hF.comp (continuous_const_smul g.1)))
      (hs.comp_homeomorph (Homeomorph.smul g.1)).mul_left)
  have e1 : ∫ z, wave q f z * Lq q va z = (Fintype.card Rel : ℂ) * ∫ z, wave q f z * Lq q v z := by
    simp only [hva, h2, hL, Finset.mul_sum]
    rw [integral_finsetSum _ fun g _ => hi _ hLc.1 hLc.2 g]
    rw [Finset.sum_congr rfl fun g _ => show ∫ z, wave q f z * ((chi g.1 : ℂ) * Lq q v (g.1 • z)) = ∫ z, wave q f z * Lq q v z from ?_]
    · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    · refine Eq.trans ?_ (integral_rel hu g.2 (Lq q v))
      rw [← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ fun z => by ring)
  have e2 : ∫ z, f z * va z = (Fintype.card Rel : ℂ) * ∫ z, f z * v z := by
    simp only [hva, Finset.mul_sum]
    rw [integral_finsetSum _ fun g _ => hi _ hv.cont hv.compact g]
    rw [Finset.sum_congr rfl fun g _ => show ∫ z, f z * ((chi g.1 : ℂ) * v (g.1 • z)) = ∫ z, f z * v z from ?_]
    · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    · refine Eq.trans ?_ (integral_rel hf g.2 v)
      rw [← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ fun z => by ring)
  have hc : (Fintype.card Rel : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  exact mul_left_cancel₀ hc (e1.symm.trans (h3.trans e2))

/-- The potential of a slice is invariant under the relabellings. -/
theorem qs_rel (c η s : ℝ) (g : W) (hg : (g : Equiv.Perm ℍ) ∈ relabelGroup) (z : ℍ) : qs c η s (g • z) = qs c η s z := by
  obtain ⟨σ, h⟩ := relabel_perm hg
  have h : ∀ i, betaOf 1 (g • z) i = betaOf 1 z (σ i) := fun i => h z i
  unfold qs pot
  have e : -betaOf s (g • z) = fun i => (-betaOf s z) (σ i) := funext fun i => by
    rw [Pi.neg_apply, Pi.neg_apply, betaOf_smul s (g • z) i, betaOf_smul s z (σ i), h]
  rw [e, wallPot_relabel]

/-- **The quantum equation of the slice**: for `s` large, `u_s = wave (qs c η s) f` solves `(hypLap + c s² wallPot(−β(s, ·)) + 1 + η) u_s = f` on
the whole half-plane, in the sense of distributions, with the real potential and with no condition at a wall. -/
theorem slice_equation {c η : ℝ} (hc : 0 < c) (hη : 0 < η) {f : L2} (hf : RelOdd f) : ∀ᶠ s : ℝ in atTop, ∀ v : ℍ → ℂ, IsTestH v →
    ∫ z, wave (qs c η s) f z * (lap1 v z + ((c * s ^ 2 * wallPot (-betaOf s z) + 1 + η : ℝ) : ℂ) * v z) = ∫ z, f z * v z := by
  filter_upwards [qs_nonneg hc hη] with s hs v hv
  rw [← wave_equation (continuous_qs c η s) hs (qs_rel c η s) hf hv]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  simp only [qs, pot]
  push_cast
  ring

end RH.GravityLaw.QuantumWalls
