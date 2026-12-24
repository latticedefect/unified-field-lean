import Vendor.Whole.Dec24.GravityLaw.ManyPoints.Coupled
import Vendor.Whole.Dec24.GravityLaw.ManyPoints.Moebius

/-!
# Smooth functions with compact support inside the table

* `isCore_of_compact`: a `C²` function of `N` points with compact support inside the open table is in the core of the
  energy form.
* `ham_bump`: on such a function the Hamiltonian acts as `∑_i −y_i²Δ_i + ε ∑_i d(z_i, z_{i+1})²`, with no further
  hypothesis.
* `exists_bump`: around every configuration in the open table there is such a function, real, between `0` and `1`, equal
  to `1` at the configuration, with support in a given neighbourhood.

On the proof path: these are the test functions that decide which symmetries the coupled Hamiltonian has.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.GravityLaw.ManyPoints

open MeasureTheory Set UpperHalfPlane Filter RH.BilliardBound

open scoped Topology ENNReal ComplexConjugate Real InnerProductSpace

variable {N : ℕ}

/-- The configurations of `N` points in the open table, in complex coordinates. -/
def tc (N : ℕ) : Set (Fin N → ℂ) := {ζ | ∀ i, 0 < (ζ i).re ∧ (ζ i).re < 1 / 2 ∧ 1 < Complex.normSq (ζ i) ∧ 0 < (ζ i).im}

theorem isOpen_tc : IsOpen (tc N) := by
  have h : tc N = ⋂ i, {ζ : Fin N → ℂ | 0 < (ζ i).re ∧ (ζ i).re < 1 / 2 ∧ 1 < Complex.normSq (ζ i) ∧ 0 < (ζ i).im} := by
    ext ζ; simp [tc]
  rw [h]
  refine isOpen_iInter_of_finite fun i => ?_
  have c1 : Continuous fun ζ : Fin N → ℂ => (ζ i).re := by fun_prop
  have c2 : Continuous fun ζ : Fin N → ℂ => (ζ i).im := by fun_prop
  have c3 : Continuous fun ζ : Fin N → ℂ => Complex.normSq (ζ i) := Complex.continuous_normSq.comp (continuous_apply i)
  exact (isOpen_lt continuous_const c1).inter ((isOpen_lt c1 continuous_const).inter
    ((isOpen_lt continuous_const c3).inter (isOpen_lt continuous_const c2)))

theorem tc_subset : tc N ⊆ upN N := fun _ h i => (h i).2.2.2

theorem cz_mem_tc {z : Fin N → ℍ} : cz z ∈ tc N ↔ ∀ i, z i ∈ tile :=
  ⟨fun h i => ⟨(h i).1, (h i).2.1, (h i).2.2.1⟩, fun h i => ⟨(h i).1, (h i).2.1, (h i).2.2, (z i).im_pos⟩⟩

/-- A continuous function on configurations that vanishes off a compact set is bounded. -/
theorem bounded_of_compact {g : (Fin N → ℍ) → ℂ} (hg : Continuous g) {K : Set (Fin N → ℂ)} (hK : IsCompact K)
    (hKu : K ⊆ upN N) (h : ∀ z, cz z ∉ K → g z = 0) : ∃ C, ∀ z, ‖g z‖ ≤ C := by
  have hcont : ContinuousOn (fun (ζ : Fin N → ℂ) k => ofComplex (ζ k)) K := by
    refine continuousOn_pi.2 fun k => ?_
    have h1 : ContinuousOn (fun w : ℂ => ofComplex w) upper := fun w hw =>
      (contMDiffAt_ofComplex (n := 0) hw).continuousAt.continuousWithinAt
    exact h1.comp (continuous_apply k).continuousOn fun ζ hζ => hKu hζ k
  have hK' := hK.image_of_continuousOn hcont
  obtain ⟨C, hC⟩ := hK'.exists_bound_of_continuousOn hg.continuousOn
  refine ⟨max C 0, fun z => ?_⟩
  by_cases hz : cz z ∈ K
  · refine (hC z ⟨cz z, hz, ?_⟩).trans (le_max_left _ _)
    funext k
    exact ofComplex_apply (z k)
  · rw [h z hz, norm_zero]; exact le_max_right _ _

theorem memLp_of_compact {g : (Fin N → ℍ) → ℂ} (hg : Continuous g) {K : Set (Fin N → ℂ)} (hK : IsCompact K)
    (hKu : K ⊆ upN N) (h : ∀ z, cz z ∉ K → g z = 0) : MemLp g 2 (muN N) := by
  obtain ⟨C, hC⟩ := bounded_of_compact hg hK hKu h
  exact MemLp.of_bound hg.aestronglyMeasurable C (ae_of_all _ hC)

/-! ## 1. The second derivatives in all the variables -/

theorem fderiv_sl_at {F : (Fin N → ℂ) → ℂ} (h : ContDiffOn ℝ 1 F (upN N)) (z : Fin N → ℍ) (i : Fin N) (v : ℂ) {w : ℂ}
    (hw : w ∈ upper) : fderiv ℝ (sl F (cz z) i) w v = sl (fun ζ => fderiv ℝ F ζ (Pi.single i v)) (cz z) i w := by
  have h1 := fderiv_sl h (Function.update z i ⟨w, hw⟩) i v
  rw [sl_update, Function.update_self, cz_update] at h1
  exact h1

/-- `−y_i²Δ_i F` through the derivative of `F` in all the variables. -/
theorem lapAt_eq {F : (Fin N → ℂ) → ℂ} (h : ContDiffOn ℝ 2 F (upN N)) (i : Fin N) (z : Fin N → ℍ) :
    lapAt i F z = -(((z i).im : ℂ) ^ 2) *
      (fderiv ℝ (fun ζ => fderiv ℝ F ζ (Pi.single i 1)) (cz z) (Pi.single i 1) +
        fderiv ℝ (fun ζ => fderiv ℝ F ζ (Pi.single i Complex.I)) (cz z) (Pi.single i Complex.I)) := by
  have h1 : ContDiffOn ℝ 1 F (upN N) := h.of_le (by norm_num)
  have hs := sl_contDiffOn h (cz_mem z) i
  have hv : ∀ v : ℂ, ContDiffOn ℝ 1 (fun ζ => fderiv ℝ F ζ (Pi.single i v)) (upN N) := fun v =>
    (h.fderiv_of_isOpen isOpen_upN (m := 1) (by norm_num)).clm_apply contDiffOn_const
  have k : ∀ v : ℂ, fderiv ℝ (fun w => fderiv ℝ (sl F (cz z) i) w v) (z i) v =
      fderiv ℝ (fun ζ => fderiv ℝ F ζ (Pi.single i v)) (cz z) (Pi.single i v) := fun v => by
    rw [← fderiv_sl (hv v) z i v]
    congr 1
    refine Filter.EventuallyEq.fderiv_eq ?_
    filter_upwards [isOpen_upper.mem_nhds (show ((z i : ℍ) : ℂ) ∈ upper from (z i).im_pos)] with w hw
    exact fderiv_sl_at h1 z i v hw
  have e := hypLap_eq (sl F (cz z) i) ((z i).re, (z i).im)
  simp only [coe_xy] at e
  rw [lapAt, e, pxx_eq_second hs, pyy_eq_second hs, k, k]

theorem continuous_lapAt {F : (Fin N → ℂ) → ℂ} (h : ContDiffOn ℝ 2 F (upN N)) (i : Fin N) : Continuous (lapAt i F) := by
  rw [funext (lapAt_eq h i)]
  have k : ∀ v : ℂ, Continuous fun z : Fin N → ℍ =>
      fderiv ℝ (fun ζ => fderiv ℝ F ζ (Pi.single i v)) (cz z) (Pi.single i v) := fun v => by
    have hv : ContDiffOn ℝ 1 (fun ζ => fderiv ℝ F ζ (Pi.single i v)) (upN N) :=
      (h.fderiv_of_isOpen isOpen_upN (m := 1) (by norm_num)).clm_apply contDiffOn_const
    exact ((hv.continuousOn_fderiv_of_isOpen isOpen_upN le_rfl).comp_continuous continuous_cz cz_mem).clm_apply
      continuous_const
  exact (((Complex.continuous_ofReal.comp (continuous_im.comp (continuous_apply i))).pow 2).neg).mul ((k 1).add (k _))

/-! ## 2. Compact support -/

section compact

variable {F : (Fin N → ℂ) → ℂ}

theorem fderiv_zero_of_notMem {ζ : Fin N → ℂ} (h : ζ ∉ tsupport F) : fderiv ℝ F ζ = 0 := by
  by_contra hc
  exact h (support_fderiv_subset ℝ hc)

theorem lapAt_zero_of_notMem (hF : ContDiffOn ℝ 2 F (upN N)) (i : Fin N) {z : Fin N → ℍ} (h : cz z ∉ tsupport F) :
    lapAt i F z = 0 := by
  have k : ∀ v : ℂ, fderiv ℝ (fun ζ => fderiv ℝ F ζ (Pi.single i v)) (cz z) = 0 := fun v => by
    have : (fun ζ => fderiv ℝ F ζ (Pi.single i v)) =ᶠ[𝓝 (cz z)] fun _ => 0 := by
      filter_upwards [(isClosed_tsupport F).isOpen_compl.mem_nhds h] with ζ hζ
      rw [fderiv_zero_of_notMem hζ]; rfl
    rw [this.fderiv_eq]; simp
  rw [lapAt_eq hF, k, k]; simp

variable (hF : ContDiff ℝ 2 F) (hc : HasCompactSupport F) (hs : tsupport F ⊆ tc N)
include hF hc hs

/-- **A `C²` function with compact support inside the open table is in the core.** -/
theorem isCore_of_compact : IsCore F := by
  have h1 : ContDiffOn ℝ 1 F (upN N) := (hF.of_le (by norm_num)).contDiffOn
  have hu : tsupport F ⊆ upN N := hs.trans tc_subset
  refine ⟨hF.contDiffOn, fun i z _ => ?_, ?_, fun i => ?_, fun i => ?_, fun i => ?_⟩
  · intro x y _ _ _ _ hw
    show F _ = 0
    by_contra hne
    have h := hs (subset_tsupport F hne) i
    rw [Function.update_self] at h
    obtain ⟨a, b, c, -⟩ := h
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero, Complex.ofReal_im,
      Complex.I_im, mul_one, sub_self, add_zero] at a b
    rcases hw with hw | hw | hw
    · exact a.ne' hw
    · exact b.ne hw
    · rw [Complex.normSq_add_mul_I, hw] at c
      exact lt_irrefl _ c
  · exact memLp_of_compact (continuous_F h1) hc hu fun z hz => image_eq_zero_of_notMem_tsupport hz
  · refine memLp_of_compact (continuous_Dx h1 i) hc hu fun z hz => ?_
    rw [Dx_eq h1, fderiv_zero_of_notMem hz]; simp
  · refine memLp_of_compact (continuous_Dy h1 i) hc hu fun z hz => ?_
    rw [Dy_eq h1, fderiv_zero_of_notMem hz]; simp
  · exact memLp_of_compact (continuous_lapAt hF.contDiffOn i) hc hu fun z hz =>
      lapAt_zero_of_notMem hF.contDiffOn i hz

theorem continuous_coupling : Continuous (coupling : (Fin N → ℍ) → ℝ) :=
  continuous_finsetSum _ fun i _ => (continuous_gap i).pow 2

/-- The coupling times such a function is square-integrable. -/
theorem memLp_coupling_mul : MemLp (fun z => ((coupling z : ℝ) : ℂ) * F (cz z)) 2 (muN N) := by
  refine memLp_of_compact ((Complex.continuous_ofReal.comp (continuous_coupling hF hc hs)).mul
    (continuous_F (hF.of_le (by norm_num)).contDiffOn)) hc (hs.trans tc_subset) fun z hz => ?_
  rw [image_eq_zero_of_notMem_tsupport hz, mul_zero]

/-- **The Hamiltonian on smooth functions with compact support in the open table** is
`∑_i −y_i²Δ_i + ε ∑_i d(z_i, z_{i+1})²`. -/
theorem ham_bump {κ : Type*} (T : WaveSystem κ) {ε : ℝ} (hε : 0 ≤ ε) :
    ∃ h : cv none (⟨F, isCore_of_compact hF hc hs⟩ : Core N) ∈ (ham T N hε).domain,
      (ham T N hε ⟨_, h⟩ : (Fin N → ℍ) → ℂ) =ᵐ[muN N] fun z => ∑ i, lapAt i F z + ε * (coupling z * F (cz z)) :=
  ham_core T N hε ⟨F, isCore_of_compact hF hc hs⟩ (memLp_coupling_mul hF hc hs)

end compact

/-- **There are such functions around every configuration of the open table.** -/
theorem exists_bump {z : Fin N → ℍ} (hz : ∀ i, z i ∈ tile) {O : Set (Fin N → ℂ)} (hO : O ∈ 𝓝 (cz z)) :
    ∃ f : (Fin N → ℂ) → ℝ, tsupport f ⊆ O ∩ tc N ∧ HasCompactSupport f ∧ ContDiff ℝ 2 f ∧ (∀ ζ, f ζ ∈ Icc (0 : ℝ) 1) ∧
      f (cz z) = 1 := by
  obtain ⟨f, h1, h2, h3, h4, h5⟩ := exists_contDiff_tsupport_subset (n := 2)
    (inter_mem hO (isOpen_tc.mem_nhds (cz_mem_tc.2 hz)))
  exact ⟨f, h1, h2, h3, fun ζ => h4 ⟨ζ, rfl⟩, h5⟩

end RH.GravityLaw.ManyPoints
