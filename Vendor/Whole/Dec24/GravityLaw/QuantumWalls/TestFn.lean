import Vendor.Whole.Dec24.GravityLaw.QuantumWalls.Form
import Vendor.Whole.Dec24.GravityLaw.QuantumWalls.Slices
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Waves cut off in the cusps, as test functions

`Cut Y Θ`: `Θ` is `C²` on the half-plane, zero on the walls of the big table, and zero in the cusps, where a sum `βᵢ + βⱼ` is below
`1/Y`. On the closed big table such a function lives in one compact set (`box`, `mem_box`).

`closedBig` is the closed big table, equal to `bigTable` up to a null set (`closedBig_ae`); `memLp_indicator` puts a cut function, cut off at
the walls, in `L²`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.QuantumWalls

open MeasureTheory Set Filter Topology UpperHalfPlane
open RH.GravityLaw.BianchiNine RH.BilliardBound
open RH.Paths.Scattering (hypLap)
open scoped ComplexConjugate ContDiff

/-! ## 1. The compact part of the table -/

/-- `|x| ≤ 2Y²`, `1/(4Y) ≤ y ≤ Y`. -/
def boxC (Y : ℝ) : Set ℂ := {z | |z.re| ≤ 2 * Y ^ 2 ∧ 1 / (4 * Y) ≤ z.im ∧ z.im ≤ Y}

theorem boxC_subset {Y : ℝ} (hY : 1 ≤ Y) : boxC Y ⊆ upper := fun z hz => by
  have : 0 < 1 / (4 * Y) := by positivity
  exact this.trans_le hz.2.1

theorem isCompact_boxC (Y : ℝ) : IsCompact (boxC Y) := by
  refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
  · exact (isClosed_le (Complex.continuous_re.abs) continuous_const).inter
      ((isClosed_le continuous_const Complex.continuous_im).inter (isClosed_le Complex.continuous_im continuous_const))
  · refine (Metric.isBounded_iff_subset_closedBall 0).2 ⟨2 * Y ^ 2 + (|1 / (4 * Y)| + |Y|), fun z hz => ?_⟩
    rw [mem_closedBall_zero_iff]
    refine (Complex.norm_le_abs_re_add_abs_im z).trans (add_le_add hz.1 ?_)
    rcases abs_cases z.im with ⟨h, -⟩ | ⟨h, -⟩
    · rw [h]; exact hz.2.2.trans ((le_abs_self Y).trans (by linarith [abs_nonneg (1 / (4 * Y))]))
    · rw [h]; linarith [hz.2.1, neg_abs_le (1 / (4 * Y)), abs_nonneg Y]

/-- The identity of the hyperboloid: `β₁β₂ + β₂β₃ + β₃β₁ = 1`. -/
theorem beta_quad (z : ℍ) : betaOf 1 z 0 * betaOf 1 z 1 + betaOf 1 z 1 * betaOf 1 z 2 + betaOf 1 z 2 * betaOf 1 z 0 = 1 := by
  have hy := z.im_pos.ne'
  rw [beta_zero, beta_one, beta_two]
  field_simp
  ring

/-- All three sums of two exponents are at least `1/Y`. -/
def Thick (Y : ℝ) (z : ℍ) : Prop :=
  1 / Y ≤ betaOf 1 z 0 + betaOf 1 z 1 ∧ 1 / Y ≤ betaOf 1 z 1 + betaOf 1 z 2 ∧ 1 / Y ≤ betaOf 1 z 2 + betaOf 1 z 0

theorem bound_aux {Y a b c : ℝ} (hY : 1 ≤ Y) (hq : a * b + b * c + c * a = 1) (ha : -(1 / (4 * Y)) ≤ a) (hb : -(1 / (4 * Y)) ≤ b)
    (h1 : 1 / Y ≤ a + b) : c ≤ 2 * Y := by
  have hY0 : 0 < Y := by linarith
  set h := 1 / (4 * Y) with hh
  have h4 : 1 / Y = 4 * h := by rw [hh]; field_simp
  have hhY : h * Y = 1 / 4 := by rw [hh]; field_simp
  have hpos : 0 < h := by positivity
  have hle : h ≤ 1 / 4 := by nlinarith
  rw [h4] at h1
  -- `c (a + b) = 1 − ab`
  have e : c * (a + b) = 1 - a * b := by linarith
  by_contra hc
  push Not at hc
  have hab : 0 < a + b := by linarith
  -- `−ab ≤ h (a + b) + h²`
  have h2 : -(a * b) ≤ h * (a + b) + h ^ 2 := by nlinarith [mul_nonneg (by linarith : 0 ≤ a + h) (by linarith : 0 ≤ b + h)]
  have h3 : 2 * Y * (a + b) < c * (a + b) := mul_lt_mul_of_pos_right hc hab
  have h5 : 2 * Y * (a + b) < 1 + h * (a + b) + h ^ 2 := by linarith
  have h6 : (2 * Y - h) * (4 * h) ≤ (2 * Y - h) * (a + b) := mul_le_mul_of_nonneg_left h1 (by linarith)
  nlinarith

/-- **The thick part of the table, a little beyond the walls, is in one box.** -/
theorem mem_box {Y : ℝ} (hY : 1 ≤ Y) {z : ℍ} (hb : ∀ i, -(1 / (4 * Y)) ≤ betaOf 1 z i) (ht : Thick Y z) : (z : ℂ) ∈ boxC Y := by
  have hq := beta_quad z
  have hY0 : 0 < Y := by linarith
  have hy := z.im_pos
  obtain ⟨t1, t2, t3⟩ := ht
  have b2 := bound_aux hY (by linarith : betaOf 1 z 0 * betaOf 1 z 1 + betaOf 1 z 1 * betaOf 1 z 2 + betaOf 1 z 2 * betaOf 1 z 0 = 1)
    (hb 0) (hb 1) t1
  have b0 := bound_aux hY (by linarith : betaOf 1 z 1 * betaOf 1 z 2 + betaOf 1 z 2 * betaOf 1 z 0 + betaOf 1 z 0 * betaOf 1 z 1 = 1)
    (hb 1) (hb 2) t2
  have b1 := bound_aux hY (by linarith : betaOf 1 z 2 * betaOf 1 z 0 + betaOf 1 z 0 * betaOf 1 z 1 + betaOf 1 z 1 * betaOf 1 z 2 = 1)
    (hb 2) (hb 0) t3
  have e := pair_zero_one z
  have h1 : z.im ≤ Y := by
    rw [e, div_le_div_iff_of_pos_left one_pos hY0 hy] at t1; exact t1
  have h2 : 1 / (4 * Y) ≤ z.im := by
    have : 1 / z.im ≤ 4 * Y := by linarith
    rw [div_le_iff₀ hy] at this
    rw [div_le_iff₀ (by positivity)]; linarith
  refine ⟨?_, h2, h1⟩
  have e0 : z.re = z.im * betaOf 1 z 0 := by rw [beta_zero]; field_simp
  have h3 : |betaOf 1 z 0| ≤ 2 * Y := abs_le.2 ⟨by
    have := hb 0
    have h4 : 1 / (4 * Y) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    linarith, b0⟩
  show |z.re| ≤ _
  rw [e0, abs_mul, abs_of_pos hy]
  calc z.im * |betaOf 1 z 0| ≤ Y * (2 * Y) := mul_le_mul h1 h3 (abs_nonneg _) hY0.le
    _ = _ := by ring

theorem mem_box_of_big {Y : ℝ} (hY : 1 ≤ Y) {z : ℍ} (hz : ∀ i, 0 ≤ betaOf 1 z i) (ht : Thick Y z) : (z : ℂ) ∈ boxC Y :=
  mem_box hY (fun i => (neg_nonpos.2 (by positivity : (0 : ℝ) ≤ 1 / (4 * Y))).trans (hz i)) ht

/-! ## 2. The functions -/

/-- `C²` on the half-plane, zero on the walls of the big table and in its cusps. -/
structure Cut (Y : ℝ) (Θ : ℂ → ℂ) : Prop where
  one_le : 1 ≤ Y
  smooth : ContDiffOn ℝ 2 Θ upper
  walls : BigWalls Θ
  thin : ∀ z : ℍ, ¬ Thick Y z → Θ z = 0

variable {Y : ℝ} {Θ : ℂ → ℂ}

theorem continuous_beta (i : Fin 3) : Continuous fun z : ℍ => betaOf 1 z i := continuous_betaOf 1 i

/-- Where the thick part is left the derivatives are zero too. -/
theorem Cut.eventually_zero (h : Cut Y Θ) {z : ℍ} (hz : ¬ Thick Y z) : ∀ᶠ w in 𝓝 (z : ℂ), Θ w = 0 := by
  have ho : IsOpen {w : ℍ | ¬ Thick Y w} := by
    have hc : IsClosed {w : ℍ | Thick Y w} :=
      (isClosed_le continuous_const ((continuous_beta 0).add (continuous_beta 1))).inter
        ((isClosed_le continuous_const ((continuous_beta 1).add (continuous_beta 2))).inter
          (isClosed_le continuous_const ((continuous_beta 2).add (continuous_beta 0))))
    exact hc.isOpen_compl
  have h1 : ((↑) '' {w : ℍ | ¬ Thick Y w} : Set ℂ) ∈ 𝓝 (z : ℂ) :=
    (isOpenEmbedding_coe.isOpenMap _ ho).mem_nhds (mem_image_of_mem _ hz)
  filter_upwards [h1] with w hw
  obtain ⟨w', hw', rfl⟩ := hw
  exact h.thin w' hw'

theorem Cut.fderiv_zero (h : Cut Y Θ) {z : ℍ} (hz : ¬ Thick Y z) (v : ℂ) : fderiv ℝ Θ z v = 0 := by
  have h1 : Θ =ᶠ[𝓝 (z : ℂ)] fun _ => 0 := h.eventually_zero hz
  rw [h1.fderiv_eq]; simp

theorem Cut.smooth_one (h : Cut Y Θ) : ContDiffOn ℝ 1 Θ upper := h.smooth.of_le (by norm_num)

theorem Cut.smooth_d (h : Cut Y Θ) (v : ℂ) : ContDiffOn ℝ 1 (fun z => fderiv ℝ Θ z v) upper :=
  contDiffOn_fderiv h.smooth v

theorem Cut.cont (h : Cut Y Θ) : Continuous fun z : ℍ => Θ z :=
  h.smooth.continuousOn.comp_continuous UpperHalfPlane.continuous_coe fun z => z.im_pos

theorem Cut.cont_d (h : Cut Y Θ) (v : ℂ) : Continuous fun z : ℍ => fderiv ℝ Θ z v :=
  (h.smooth_d v).continuousOn.comp_continuous UpperHalfPlane.continuous_coe fun z => z.im_pos

/-- The closed big table. -/
def closedBig : Set ℍ := {z | ∀ i, 0 ≤ betaOf 1 z i}

theorem isClosed_closedBig : IsClosed closedBig := by
  have : closedBig = ⋂ i, {z : ℍ | 0 ≤ betaOf 1 z i} := by ext z; simp [closedBig]
  rw [this]
  exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_beta i)

theorem isOpen_bigTable : IsOpen bigTable := by
  have : bigTable = ⋂ i, {z : ℍ | 0 < betaOf 1 z i} := by ext z; simp [mem_bigTable_iff one_pos]
  rw [this]
  exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (continuous_beta i)

theorem bigTable_subset : bigTable ⊆ closedBig := by
  intro z hz i
  exact ((mem_bigTable_iff one_pos z).1 hz i).le

theorem closedBig_ae : closedBig =ᵐ[volume] bigTable := by
  refine (Filter.EventuallyLE.antisymm ?_ bigTable_subset.eventuallyLE)
  have h := fun i => measure_eq_zero_iff_ae_notMem.1 (volume_beta_zero i)
  filter_upwards [h 0, h 1, h 2] with z h0 h1 h2 hz
  refine (mem_bigTable_iff one_pos z).2 fun i => lt_of_le_of_ne (hz i) (Ne.symm ?_)
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

/-- The compact part of the closed table on which a cut function lives. -/
def core (Y : ℝ) : Set ℍ := (↑) ⁻¹' boxC Y

theorem isCompact_core (hY : 1 ≤ Y) : IsCompact (core Y) := compact_coe (isCompact_boxC Y) (boxC_subset hY)

/-- A continuous function that is zero off the thick part, cut off at the walls, is bounded with compact support. -/
theorem memLp_indicator {F : ℍ → ℂ} (hY : 1 ≤ Y) (hF : Continuous F) (h0 : ∀ z, ¬ Thick Y z → F z = 0) :
    MemLp (bigTable.indicator F) 2 (volume : Measure ℍ) := by
  have h1 : bigTable.indicator F = (bigTable ∩ core Y).indicator F := by
    funext z
    by_cases hz : z ∈ bigTable
    · by_cases hc : z ∈ core Y
      · rw [indicator_of_mem hz, indicator_of_mem (show z ∈ bigTable ∩ core Y from And.intro hz hc)]
      · rw [indicator_of_mem hz, indicator_of_notMem fun h => hc h.2]
        refine h0 z fun ht => hc ?_
        exact mem_box_of_big hY (bigTable_subset hz) ht
    · rw [indicator_of_notMem hz, indicator_of_notMem fun h => hz h.1]
  rw [h1]
  obtain ⟨C, hC⟩ := (isCompact_core hY).exists_bound_of_continuousOn hF.continuousOn
  have hms : MeasurableSet (bigTable ∩ core Y) := isOpen_bigTable.measurableSet.inter (isCompact_core hY).measurableSet
  rw [memLp_indicator_iff_restrict hms]
  have hfin : volume (bigTable ∩ core Y) < ⊤ := (measure_mono inter_subset_right).trans_lt (isCompact_core hY).measure_lt_top
  have : IsFiniteMeasure ((volume : Measure ℍ).restrict (bigTable ∩ core Y)) := ⟨by simpa using hfin⟩
  refine MemLp.of_bound hF.aestronglyMeasurable C ?_
  exact (ae_restrict_iff' hms).2 (ae_of_all _ fun z hz => hC z hz.2)

end RH.GravityLaw.QuantumWalls
