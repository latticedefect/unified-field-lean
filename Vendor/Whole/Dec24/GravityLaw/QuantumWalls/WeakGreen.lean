import Vendor.Whole.Dec24.GravityLaw.QuantumWalls.TestFn
import Vendor.Whole.Dec24.GravityLaw.ManyPoints.Moebius

/-!
# Green's identity at a wall where the wave has no trace

* `weakGrad_indicator`: a cut function `Θ`, cut off at the walls, has the weak gradient `y ∇Θ` cut off at the walls.
* `green_lim`: for a wave `V` of `lim η`, `∫_{bigTable} (y ∇u) · (y ∇Θ) = ∫_{bigTable} u hypLap Θ`. The test fields are `ζₙ ∇Θ`
  with `ζₙ = 1` on the closed table and `0` at distance `1/n` beyond it: they cross the walls, so no trace of `u` is needed.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.QuantumWalls

open MeasureTheory Set Filter UpperHalfPlane
open scoped Topology
open RH.GravityLaw.BianchiNine RH.BilliardBound
open RH.Paths.Scattering (hypLap)
open Real (smoothTransition)
open scoped ComplexConjugate ContDiff

variable {Y : ℝ} {Θ : ℂ → ℂ}

/-! ## 1. The cut-off function in the energy space -/

theorem IsTest.zero_of_im {A : ℂ → ℂ} (hA : IsTest A) {z : ℂ} (hz : z.im ≤ 0) : A z = 0 :=
  image_eq_zero_of_notMem_tsupport fun h => absurd (hA.inside h) (not_lt.2 hz)

theorem contDiff_mul_test {A : ℂ → ℂ} (hΘ : ContDiffOn ℝ 1 Θ upper) (hA : IsTest A) : ContDiff ℝ 1 fun z => Θ z * A z := by
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hz : z ∈ upper
  · exact (hΘ.contDiffAt (isOpen_upper.mem_nhds hz)).mul hA.smooth.contDiffAt
  · have h1 : z ∉ tsupport A := fun h => hz (hA.inside h)
    refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
    filter_upwards [(isClosed_tsupport A).isOpen_compl.mem_nhds h1] with w hw
    rw [image_eq_zero_of_notMem_tsupport hw, mul_zero]

/-- An integral over the big table of `y²` times a derivative is a plane integral. -/
theorem integral_big (G : ℂ → ℂ) : ∫ z : ℍ, (z.im : ℂ) ^ 2 * bigTable.indicator (fun z : ℍ => G z) z =
    ∫ p : ℝ × ℝ, bigC.indicator G (p.1 + p.2 * Complex.I) := by
  have h := integral_halfPlane fun w => (w.im : ℂ) ^ 2 * bigC.indicator G w
  have e1 : ∫ z : ℍ, (z.im : ℂ) ^ 2 * bigTable.indicator (fun z : ℍ => G z) z =
      ∫ w : ℍ, (fun w : ℂ => (w.im : ℂ) ^ 2 * bigC.indicator G w) w := by
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    show (z.im : ℂ) ^ 2 * bigTable.indicator (fun z : ℍ => G z) z = ((z : ℂ).im : ℂ) ^ 2 * bigC.indicator G z
    by_cases hz : z ∈ bigTable
    · rw [indicator_of_mem hz, indicator_of_mem ((coe_mem_bigC z).2 hz)]; rfl
    · rw [indicator_of_notMem hz, indicator_of_notMem fun h => hz ((coe_mem_bigC z).1 h), mul_zero, mul_zero]
  refine e1.trans (h.trans (Eq.trans ?_ (setIntegral_eq_integral_of_forall_compl_eq_zero (s := {p : ℝ × ℝ | 0 < p.2}) fun p hp => ?_)))
  · refine setIntegral_congr_fun (measurableSet_lt measurable_const measurable_snd) fun p hp => ?_
    have hp : 0 < p.2 := hp
    have hi : ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I).im = p.2 := by simp
    simp only [hi, Complex.real_smul]
    push_cast
    have : (p.2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hp.ne'
    field_simp
  · refine indicator_of_notMem (fun h => hp ?_) _
    have := h.1
    simpa using this

theorem integral_mul_test (h : Cut Y Θ) {A : ℂ → ℂ} (hA : IsTest A) (v : ℂ)
    (h0 : ∫ p : ℝ × ℝ, bigC.indicator (fun z => fderiv ℝ (fun z => Θ z * A z) z v) (p.1 + p.2 * Complex.I) = 0) :
    ∫ z : ℍ, bigTable.indicator (fun z : ℍ => (z.im : ℂ) * fderiv ℝ Θ z v) z * ((z.im : ℂ) * A z) =
      -∫ z : ℍ, bigTable.indicator (fun z : ℍ => Θ z) z * ((z.im : ℂ) ^ 2 * fderiv ℝ A z v) := by
  have hm := isOpen_bigTable.measurableSet
  have i1 : Integrable (bigTable.indicator fun z : ℍ => (z.im : ℂ) * fderiv ℝ Θ z v * ((z.im : ℂ) * A z)) :=
    (((continuous_im'.mul (h.cont_d v)).mul hA.cont_im).integrable_of_hasCompactSupport hA.supp_im.mul_left).indicator hm
  have i2 : Integrable (bigTable.indicator fun z : ℍ => Θ z * ((z.im : ℂ) ^ 2 * fderiv ℝ A z v)) :=
    ((h.cont.mul (hA.cont_d v)).integrable_of_hasCompactSupport (hA.supp_d v).mul_left).indicator hm
  have e1 : ∀ (f g : ℍ → ℂ) z, bigTable.indicator f z * g z = bigTable.indicator (fun z => f z * g z) z := fun f g z => by
    by_cases hz : z ∈ bigTable
    · rw [indicator_of_mem hz, indicator_of_mem hz]
    · rw [indicator_of_notMem hz, indicator_of_notMem hz, zero_mul]
  rw [integral_congr_ae (ae_of_all _ fun z => e1 (fun z : ℍ => (z.im : ℂ) * fderiv ℝ Θ z v) (fun z : ℍ => (z.im : ℂ) * A z) z),
    integral_congr_ae (ae_of_all _ fun z => e1 (fun z : ℍ => Θ z) (fun z : ℍ => (z.im : ℂ) ^ 2 * fderiv ℝ A z v) z),
    ← add_eq_zero_iff_eq_neg, ← integral_add i1 i2, ← h0, ← integral_big]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  by_cases hz : z ∈ bigTable
  · simp only [indicator_of_mem hz]
    have d1 : DifferentiableAt ℝ Θ z := (h.smooth_one.differentiableOn one_ne_zero).differentiableAt (isOpen_upper.mem_nhds z.im_pos)
    have d2 : DifferentiableAt ℝ A z := (hA.smooth.differentiable one_ne_zero).differentiableAt
    rw [fderiv_fun_mul d1 d2]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
    ring
  · simp only [indicator_of_notMem hz]; ring

/-- **No term at a wall**, because `Θ` is zero there. -/
theorem weakGrad_indicator (h : Cut Y Θ) : WeakGrad (bigTable.indicator fun z : ℍ => Θ z)
    (bigTable.indicator fun z : ℍ => (z.im : ℂ) * fderiv ℝ Θ z 1)
    (bigTable.indicator fun z : ℍ => (z.im : ℂ) * fderiv ℝ Θ z Complex.I) := by
  intro A hA
  have hF := contDiff_mul_test h.smooth_one hA
  have hs : HasCompactSupport fun z => Θ z * A z := hA.compact.mul_left
  have hz : ∀ z : ℂ, z.im ≤ 0 → Θ z * A z = 0 := fun z hz => by rw [hA.zero_of_im hz, mul_zero]
  have hw : BigWalls fun z => Θ z * A z := fun z h1 h2 => by
    show Θ z * A z = 0
    rw [h.walls z h1 h2, zero_mul]
  exact ⟨integral_mul_test h hA 1 (integral_dx hF hs hz hw), integral_mul_test h hA Complex.I (integral_dy hF hs hz hw)⟩

/-! ## 2. The fields that cross the walls -/

theorem isTest_of {f : ℂ → ℂ} (hf : ContDiffOn ℝ 1 f upper) {K : Set ℂ} (hK : IsCompact K) (hKu : K ⊆ upper)
    (h0 : ∀ z ∈ upper, z ∉ K → f z = 0) : IsTest (upper.indicator f) := by
  have hz : ∀ z, z ∉ K → upper.indicator f z = 0 := fun z hz => by
    by_cases h : z ∈ upper
    · rw [indicator_of_mem h, h0 z h hz]
    · exact indicator_of_notMem h f
  have hs : tsupport (upper.indicator f) ⊆ K := closure_minimal (fun z h => by_contra fun h' => h (hz z h')) hK.isClosed
  refine ⟨?_, HasCompactSupport.of_support_subset_isCompact hK (subset_closure.trans hs), hs.trans hKu⟩
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases h : z ∈ upper
  · refine (hf.contDiffAt (isOpen_upper.mem_nhds h)).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_upper.mem_nhds h] with w hw using indicator_of_mem hw f
  · refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
    filter_upwards [hK.isClosed.isOpen_compl.mem_nhds fun h' => h (hKu h')] with w hw using hz w hw

/-- The exponents as functions on `ℂ`. -/
def bc : Fin 3 → ℂ → ℝ :=
  ![fun z => z.re / z.im, fun z => (1 - z.re) / z.im, fun z => (z.re ^ 2 - z.re + z.im ^ 2) / z.im]

theorem bc_coe (i : Fin 3) (z : ℍ) : bc i z = betaOf 1 z i := by
  fin_cases i
  · exact (beta_zero z).symm
  · exact (beta_one z).symm
  · exact (beta_two z).symm

theorem bc_smooth (i : Fin 3) : ContDiffOn ℝ 2 (bc i) upper := by
  have hre : ContDiffOn ℝ 2 (fun z : ℂ => z.re) upper := Complex.reCLM.contDiff.contDiffOn
  have him : ContDiffOn ℝ 2 (fun z : ℂ => z.im) upper := Complex.imCLM.contDiff.contDiffOn
  have hne : ∀ z ∈ upper, (z : ℂ).im ≠ 0 := fun z hz => ne_of_gt hz
  fin_cases i
  · exact hre.div him hne
  · exact (contDiffOn_const.sub hre).div him hne
  · exact (((hre.pow 2).sub hre).add (him.pow 2)).div him hne

/-- `1` on the closed table, `0` where some exponent is below `−1/(4Yn)`. -/
def zeta (Y : ℝ) (n : ℕ) (z : ℂ) : ℝ := ∏ i, smoothTransition (1 + 4 * Y * n * bc i z)

theorem zeta_smooth (Y : ℝ) (n : ℕ) : ContDiffOn ℝ 2 (zeta Y n) upper := by
  unfold zeta
  refine contDiffOn_prod fun i _ => ?_
  exact (Real.smoothTransition.contDiff (n := 2)).comp_contDiffOn (contDiffOn_const.add (contDiffOn_const.mul (bc_smooth i)))

theorem zeta_nonneg (Y : ℝ) (n : ℕ) (z : ℂ) : 0 ≤ zeta Y n z := Finset.prod_nonneg fun _ _ => Real.smoothTransition.nonneg _

theorem zeta_le_one (Y : ℝ) (n : ℕ) (z : ℂ) : zeta Y n z ≤ 1 :=
  Finset.prod_le_one (fun _ _ => Real.smoothTransition.nonneg _) fun _ _ => Real.smoothTransition.le_one _

theorem zeta_one (hY : 1 ≤ Y) (n : ℕ) {z : ℂ} (hz : ∀ i, 0 ≤ bc i z) : zeta Y n z = 1 :=
  Finset.prod_eq_one fun i _ => Real.smoothTransition.one_of_one_le (by
    have : 0 ≤ 4 * Y * n * bc i z := mul_nonneg (by positivity) (hz i)
    linarith)

theorem zeta_zero {n : ℕ} {z : ℂ} {i : Fin 3} (hz : 4 * Y * n * bc i z ≤ -1) : zeta Y n z = 0 :=
  Finset.prod_eq_zero (Finset.mem_univ i) (Real.smoothTransition.zero_of_nonpos (by linarith))

/-- The test field. -/
def fld (Y : ℝ) (Θ : ℂ → ℂ) (n : ℕ) (v : ℂ) (z : ℂ) : ℂ := (zeta Y n z : ℂ) * fderiv ℝ Θ z v

theorem fld_smooth (h : Cut Y Θ) (n : ℕ) (v : ℂ) : ContDiffOn ℝ 1 (fld Y Θ n v) upper :=
  (Complex.ofRealCLM.contDiff.comp_contDiffOn ((zeta_smooth Y n).of_le (by norm_num))).mul (h.smooth_d v)

theorem fld_zero (h : Cut Y Θ) {n : ℕ} (hn : 1 ≤ n) (v : ℂ) (z : ℍ) (hz : z ∉ core Y) : fld Y Θ n v z = 0 := by
  have hY : 0 < Y := by linarith [h.one_le]
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  by_cases ht : Thick Y z
  · have : ∃ i, betaOf 1 z i < -(1 / (4 * Y)) := by
      by_contra hc
      push Not at hc
      exact hz (mem_box h.one_le hc ht)
    obtain ⟨i, hi⟩ := this
    have h1 : 4 * Y * betaOf 1 z i < -1 := by
      have := mul_lt_mul_of_pos_left hi (by positivity : 0 < 4 * Y)
      have e : 4 * Y * -(1 / (4 * Y)) = -1 := by field_simp
      linarith
    rw [fld, zeta_zero (i := i) (by rw [bc_coe]; nlinarith), Complex.ofReal_zero, zero_mul]
  · rw [fld, h.fderiv_zero ht, mul_zero]

theorem fld_test (h : Cut Y Θ) {n : ℕ} (hn : 1 ≤ n) (v : ℂ) : IsTest (upper.indicator (fld Y Θ n v)) :=
  isTest_of (fld_smooth h n v) (isCompact_boxC Y) (boxC_subset h.one_le) fun z hz hzK => fld_zero h hn v ⟨z, hz⟩ hzK

theorem fld_coe (n : ℕ) (v : ℂ) (z : ℍ) : upper.indicator (fld Y Θ n v) z = fld Y Θ n v z :=
  indicator_of_mem (show (z : ℂ) ∈ upper from z.im_pos) _

/-- Inside the table the test field is `∇Θ`. -/
theorem fld_fderiv (h : Cut Y Θ) (n : ℕ) (v w : ℂ) {z : ℍ} (hz : z ∈ bigTable) :
    fderiv ℝ (upper.indicator (fld Y Θ n v)) z w = fderiv ℝ (fun z => fderiv ℝ Θ z v) z w := by
  have h1 : upper.indicator (fld Y Θ n v) =ᶠ[𝓝 (z : ℂ)] fun z => fderiv ℝ Θ z v := by
    have ho : ((↑) '' bigTable : Set ℂ) ∈ 𝓝 (z : ℂ) := (isOpenEmbedding_coe.isOpenMap _ isOpen_bigTable).mem_nhds (mem_image_of_mem _ hz)
    filter_upwards [ho] with u hu
    obtain ⟨u', hu', rfl⟩ := hu
    rw [fld_coe, fld, zeta_one h.one_le n fun i => ?_, Complex.ofReal_one, one_mul]
    rw [bc_coe]
    exact bigTable_subset hu' i
  rw [h1.fderiv_eq]

theorem hypLap_second (h : Cut Y Θ) (z : ℍ) : hypLap Θ z =
    -((z.im : ℂ) ^ 2) * (fderiv ℝ (fun w => fderiv ℝ Θ w 1) z 1 + fderiv ℝ (fun w => fderiv ℝ Θ w Complex.I) z Complex.I) := by
  have h1 := hypLap_eq Θ (z.re, z.im)
  rw [BilliardBound.coe_eq] at h1
  rw [h1, RH.GravityLaw.ManyPoints.pxx_eq_second h.smooth, RH.GravityLaw.ManyPoints.pyy_eq_second h.smooth]

/-! ## 3. Green's identity -/

theorem memLp_core {F : ℍ → ℂ} (hY : 1 ≤ Y) (hF : Continuous F) : MemLp ((core Y).indicator F) 2 (volume : Measure ℍ) := by
  obtain ⟨C, hC⟩ := (isCompact_core hY).exists_bound_of_continuousOn hF.continuousOn
  have hms : MeasurableSet (core Y) := (isCompact_core hY).measurableSet
  rw [memLp_indicator_iff_restrict hms]
  have : IsFiniteMeasure ((volume : Measure ℍ).restrict (core Y)) := ⟨by simpa using (isCompact_core hY).measure_lt_top⟩
  exact MemLp.of_bound hF.aestronglyMeasurable C ((ae_restrict_iff' hms).2 (ae_of_all _ hC))

/-- The test fields converge to `∇Θ` cut off at the walls, against any function in `L²`. -/
theorem fld_tendsto (h : Cut Y Θ) (g : L2) (v : ℂ) :
    Tendsto (fun n : ℕ => ∫ z : ℍ, g z * ((z.im : ℂ) * fld Y Θ (n + 1) v z)) atTop
      (𝓝 (∫ z in bigTable, g z * ((z.im : ℂ) * fderiv ℝ Θ z v))) := by
  have hY := h.one_le
  have hc : Continuous fun z : ℍ => (z.im : ℂ) * fderiv ℝ Θ z v := continuous_im'.mul (h.cont_d v)
  have hzc : ∀ n, Continuous fun z : ℍ => zeta Y n z := fun n =>
    (zeta_smooth Y n).continuousOn.comp_continuous UpperHalfPlane.continuous_coe fun z => z.im_pos
  rw [← setIntegral_congr_set closedBig_ae, ← integral_indicator isClosed_closedBig.measurableSet]
  refine tendsto_integral_of_dominated_convergence
    (fun z => ‖g z * (core Y).indicator (fun z : ℍ => (z.im : ℂ) * fderiv ℝ Θ z v) z‖) (fun n => ?_) ?_ (fun n => ?_) ?_
  · refine (Lp.aestronglyMeasurable g).mul (Continuous.aestronglyMeasurable ?_)
    exact continuous_im'.mul ((Complex.continuous_ofReal.comp (hzc _)).mul (h.cont_d v))
  · exact ((Lp.memLp g).integrable_mul (memLp_core hY hc)).norm
  · refine ae_of_all _ fun z => ?_
    by_cases hz : z ∈ core Y
    · rw [indicator_of_mem hz, norm_mul (g z), norm_mul (g z)]
      have h1 : ‖(z.im : ℂ) * fld Y Θ (n + 1) v z‖ ≤ ‖(z.im : ℂ) * fderiv ℝ Θ z v‖ := by
        rw [norm_mul, norm_mul]
        have h2 : ‖fld Y Θ (n + 1) v z‖ ≤ ‖fderiv ℝ Θ z v‖ := by
          rw [fld, norm_mul, Complex.norm_real, Real.norm_of_nonneg (zeta_nonneg _ _ _)]
          exact mul_le_of_le_one_left (norm_nonneg (fderiv ℝ Θ z v)) (zeta_le_one _ _ _)
        exact mul_le_mul_of_nonneg_left h2 (norm_nonneg (z.im : ℂ))
      exact mul_le_mul_of_nonneg_left h1 (norm_nonneg (g z))
    · rw [fld_zero h (Nat.le_add_left 1 n) v z hz, mul_zero, mul_zero, norm_zero]
      exact norm_nonneg _
  · refine ae_of_all _ fun z => ?_
    by_cases hz : z ∈ closedBig
    · rw [indicator_of_mem hz]
      refine tendsto_const_nhds.congr fun n => ?_
      rw [fld, zeta_one hY _ fun i => (by rw [bc_coe]; exact hz i), Complex.ofReal_one, one_mul]
    · rw [indicator_of_notMem hz]
      obtain ⟨i, hi⟩ : ∃ i, betaOf 1 z i < 0 := by
        by_contra hc'
        push Not at hc'
        exact hz hc'
      have hY0 : 0 < Y := by linarith
      have h1 : Tendsto (fun n : ℕ => 4 * Y * ((n + 1 : ℕ) : ℝ) * betaOf 1 z i) atTop atBot :=
        ((tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)).const_mul_atTop (by positivity)).atTop_mul_const_of_neg hi
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [h1.eventually (eventually_le_atBot (-1))] with n hn
      rw [fld, zeta_zero (i := i) (by rw [bc_coe]; exact hn), Complex.ofReal_zero, zero_mul, mul_zero, mul_zero]

/-- **Green's identity for a wave that is zero beyond the walls.** The normal derivative of `Θ` at the walls does not enter. -/
theorem green_lim {η : ℝ} {V : Q4} (hV : V ∈ lim η) (h : Cut Y Θ) :
    (∫ z in bigTable, V 1 z * ((z.im : ℂ) * fderiv ℝ Θ z 1)) + ∫ z in bigTable, V 2 z * ((z.im : ℂ) * fderiv ℝ Θ z Complex.I) =
      ∫ z in bigTable, V 0 z * hypLap Θ z := by
  have hW := ((mem_base V).1 hV.1.1).1
  have h0 : (V 0 : ℍ → ℂ) =ᵐ[volume] fun z => bigTable.indicator 1 z * V 0 z := hV.1.2
  refine tendsto_nhds_unique ((fld_tendsto h (V 1) 1).add (fld_tendsto h (V 2) Complex.I)) ?_
  refine tendsto_const_nhds.congr fun n => ?_
  have t1 := fld_test h (Nat.le_add_left 1 n) 1
  have t2 := fld_test h (Nat.le_add_left 1 n) Complex.I
  have e1 := (hW _ t1).1
  have e2 := (hW _ t2).2
  simp only [fld_coe] at e1 e2
  rw [e1, e2, ← neg_add]
  have j1 : Integrable fun z : ℍ => V 0 z * ((z.im : ℂ) ^ 2 * fderiv ℝ (upper.indicator (fld Y Θ (n + 1) 1)) z 1) :=
    (Lp.memLp (V 0)).integrable_mul (memLp_cs (t1.cont_d 1) (t1.supp_d 1))
  have j2 : Integrable fun z : ℍ => V 0 z * ((z.im : ℂ) ^ 2 * fderiv ℝ (upper.indicator (fld Y Θ (n + 1) Complex.I)) z Complex.I) :=
    (Lp.memLp (V 0)).integrable_mul (memLp_cs (t2.cont_d _) (t2.supp_d _))
  rw [← integral_add j1 j2, ← integral_neg, ← integral_indicator isOpen_bigTable.measurableSet]
  refine integral_congr_ae ?_
  filter_upwards [h0] with z hz
  by_cases hzb : z ∈ bigTable
  · rw [indicator_of_mem hzb, fld_fderiv h _ _ _ hzb, fld_fderiv h _ _ _ hzb, hypLap_second h]
    ring
  · rw [indicator_of_notMem hzb]
    have : V 0 z = 0 := by rw [hz, indicator_of_notMem hzb, zero_mul]
    rw [this]; ring

end RH.GravityLaw.QuantumWalls
