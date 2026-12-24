import Vendor.Whole.Dec24.MetricCodes.Part02
-- PORT: lines 21619 to 26292 of the source file (MetricCodes.lean); the file is split at top-level boundaries,
-- and the top-level options set before line 21619 are set again here.

noncomputable section

open Filter MeasureTheory Metric
open scoped ENNReal Pointwise

namespace SpherePacking

def UnitPacking.toGeneralPacking {n : ℕ} (P : UnitPacking n) :
    _root_.SpherePacking n where
  centers := P.centers
  separation := 2
  separation_pos := by norm_num
  centers_dist := by
    intro x y hxy
    apply P.separation x.property y.property
    exact fun h => hxy (Subtype.ext h)

theorem UnitPacking.covered_eq_toGeneralPacking_balls {n : ℕ}
    (P : UnitPacking n) :
    covered P = P.toGeneralPacking.occupiedBallRegion := by
  ext x
  simp [covered, _root_.SpherePacking.occupiedBallRegion, UnitPacking.toGeneralPacking]

theorem UnitPacking.toGeneralPacking_finiteDensity {n : ℕ}
    (P : UnitPacking n) (R : ℝ) :
    P.toGeneralPacking.densityInsideRadius R = unitFiniteDensity P R := by
  rw [_root_.SpherePacking.densityInsideRadius, unitFiniteDensity,
    ← P.covered_eq_toGeneralPacking_balls]

theorem UnitPacking.toGeneralPacking_density {n : ℕ} (P : UnitPacking n) :
    P.toGeneralPacking.upperPackingDensity = upperDensity P := by
  unfold _root_.SpherePacking.upperPackingDensity upperDensity
  congr 1
  funext R
  exact P.toGeneralPacking_finiteDensity R

def UnitPacking.ofGeneralPacking {n : ℕ} (S : _root_.SpherePacking n) :
    UnitPacking n := by
  let T : _root_.SpherePacking n :=
    S.rescaleConfiguration (c := 2 / S.separation)
      (div_pos (by norm_num : (0 : ℝ) < 2) S.separation_pos)
  refine { centers := T.centers, separation := ?_ }
  intro x hx y hy hxy
  have hxy' := T.distinct_centers_separation_bound x y hx hy hxy
  have htwo : T.separation = 2 := by
    dsimp [T, _root_.SpherePacking.rescaleConfiguration]
    exact div_mul_cancel₀ 2 S.separation_pos.ne'
  simpa [htwo] using hxy'

theorem UnitPacking.toGeneralPacking_ofGeneralPacking {n : ℕ}
    (S : _root_.SpherePacking n) :
    (UnitPacking.ofGeneralPacking S).toGeneralPacking =
      S.rescaleConfiguration (c := 2 / S.separation)
        (div_pos (by norm_num : (0 : ℝ) < 2) S.separation_pos) := by
  dsimp [UnitPacking.ofGeneralPacking, UnitPacking.toGeneralPacking,
    _root_.SpherePacking.rescaleConfiguration]
  simp only [div_mul_cancel₀ 2 S.separation_pos.ne']

theorem UnitPacking.ofGeneralPacking_upperDensity {n : ℕ}
    (S : _root_.SpherePacking n) :
    upperDensity (UnitPacking.ofGeneralPacking S) = S.upperPackingDensity := by
  rw [← UnitPacking.toGeneralPacking_density,
    UnitPacking.toGeneralPacking_ofGeneralPacking,
    _root_.SpherePacking.rescale_upper_packing_density]

theorem packingConstant_eq_SpherePackingConstant (n : ℕ) :
    packingConstant n = _root_.SpherePackingConstant n := by
  unfold packingConstant _root_.SpherePackingConstant
  apply le_antisymm
  · refine iSup_le fun P => ?_
    rw [← P.toGeneralPacking_density]
    exact le_iSup (fun S : _root_.SpherePacking n => S.upperPackingDensity)
      P.toGeneralPacking
  · refine iSup_le fun S => ?_
    rw [← UnitPacking.ofGeneralPacking_upperDensity S]
    exact le_iSup (fun P : UnitPacking n => upperDensity P)
      (UnitPacking.ofGeneralPacking S)

theorem packingConstant_le_radial_linear_program {n : ℕ} (hn : 0 < n) :
    packingConstant n ≤ ENNReal.ofReal (CohnElkies.linearProgram n) := by
  rw [packingConstant_eq_SpherePackingConstant]
  exact PackingBounds.PackingBridge.sphere_packing_le_radial_linear_program_ennreal hn

theorem packingConstant_sharp_binary_asymptotic_upper :
    ∃ e : ℕ → ℝ,
      Tendsto e atTop (nhds 0) ∧
      ∀ᶠ n : ℕ in atTop,
        packingConstant n ≤
          ENNReal.ofReal
            ((2 : ℝ) ^
              (-(CohnElkies.criticalBinaryExponent + e n) * (n : ℝ))) := by
  obtain ⟨e, he, hformula⟩ := CohnElkies.exists_manuscriptBinaryIsLittleO
  refine ⟨e, (Asymptotics.isLittleO_one_iff ℝ).mp he, ?_⟩
  filter_upwards [hformula, eventually_gt_atTop (0 : ℕ)] with n hformula' hn
  rw [← hformula']
  exact packingConstant_le_radial_linear_program hn

end SpherePacking

end

namespace MetricCodes

namespace Spherical

noncomputable section

set_option autoImplicit false

open Filter Topology
open scoped Topology

def classicalPackingObjective (s : ℝ) : ℝ :=
  (1 / 2 : ℝ) * Real.logb 2 (2 / (1 - s)) -
    MetricCodes.sphericalEntropy (MetricCodes.classicalThreshold s)

def classicalPackingExponent : EReal :=
  sSup {r : EReal | ∃ s : ℝ, 0 < s ∧ s < 1 ∧
    r = (classicalPackingObjective s : EReal)}

theorem classicalPackingObjective_lt_packingExponent
    {s : ℝ} (hs : 0 < s) (hs' : s < 1) :
    (classicalPackingObjective s : EReal) < packingExponent := by
  obtain ⟨a, b, hfeasible, himprove⟩ :=
    exists_strict_improving_spherical_feasible hs hs'
  calc
    (classicalPackingObjective s : EReal) <
        (packingObjective s a b : EReal) := by
          apply EReal.coe_lt_coe
          unfold classicalPackingObjective packingObjective
          linarith
    _ ≤ packingExponent :=
      packingObjective_le_packingExponent hs hs' hfeasible

theorem classicalPackingExponent_lt_packingExponent_of_maximizer
    {s : ℝ} (hs : 0 < s) (hs' : s < 1)
    (hmax : ∀ t : ℝ, 0 < t → t < 1 →
      classicalPackingObjective t ≤ classicalPackingObjective s) :
    classicalPackingExponent < packingExponent := by
  have heq : classicalPackingExponent =
      (classicalPackingObjective s : EReal) := by
    apply le_antisymm
    · unfold classicalPackingExponent
      apply sSup_le
      rintro r ⟨t, ht, ht', rfl⟩
      exact EReal.coe_le_coe_iff.mpr (hmax t ht ht')
    · unfold classicalPackingExponent
      exact le_sSup ⟨s, hs, hs', rfl⟩
  rw [heq]
  exact classicalPackingObjective_lt_packingExponent hs hs'

end

noncomputable section

open Filter Topology
open scoped Topology

theorem classicalThreshold_continuousAt
    {s : ℝ} (hs : -1 < s) (hs' : s < 1) :
    ContinuousAt MetricCodes.classicalThreshold s := by
  have hrad : 0 < 1 - s ^ 2 := by nlinarith
  have hroot : Real.sqrt (1 - s ^ 2) ≠ 0 :=
    (Real.sqrt_pos.mpr hrad).ne'
  unfold MetricCodes.classicalThreshold
  fun_prop (disch := aesop)

theorem classicalPackingObjective_continuousAt
    {s : ℝ} (hs : -1 < s) (hs' : s < 1) :
    ContinuousAt classicalPackingObjective s := by
  have hden : (1 : ℝ) - s ≠ 0 := by linarith
  have harg : (2 : ℝ) / (1 - s) ≠ 0 := by positivity
  have hratio : ContinuousAt (fun t : ℝ => 2 / (1 - t)) s :=
    continuousAt_const.div
      (continuousAt_const.sub continuousAt_id) hden
  have hlog : ContinuousAt
      (fun t : ℝ => Real.logb 2 (2 / (1 - t))) s := by
    fun_prop (disch := aesop)
  unfold classicalPackingObjective
  exact ((continuousAt_const.mul hlog).sub
    (sphericalEntropy_continuous.continuousAt.comp
      (classicalThreshold_continuousAt hs hs')))

@[simp] theorem classicalPackingObjective_zero :
    classicalPackingObjective 0 = (1 : ℝ) / 2 := by
  simp [classicalPackingObjective, Real.logb_self_eq_one]

def classicalEndpointUpper (s : ℝ) : ℝ :=
  Real.logb 2
    (2 * Real.sqrt (2 * (1 + s)) /
      (1 + Real.sqrt (1 - s ^ 2))) -
    ((1 - Real.sqrt (1 - s ^ 2)) /
      (1 + Real.sqrt (1 - s ^ 2))) / Real.log 2

theorem classicalEndpointUpper_continuousAt_one :
    ContinuousAt classicalEndpointUpper 1 := by
  unfold classicalEndpointUpper
  have harg :
      (2 * Real.sqrt (2 * (1 + (1 : ℝ))) /
        (1 + Real.sqrt (1 - (1 : ℝ) ^ 2))) ≠ 0 := by norm_num
  have hden : 1 + Real.sqrt (1 - (1 : ℝ) ^ 2) ≠ 0 := by norm_num
  have hu : ContinuousAt
      (fun s : ℝ => Real.sqrt (1 - s ^ 2)) 1 := by fun_prop
  have hv : ContinuousAt
      (fun s : ℝ => Real.sqrt (2 * (1 + s))) 1 := by fun_prop
  have hquot : ContinuousAt
      (fun s : ℝ => 2 * Real.sqrt (2 * (1 + s)) /
        (1 + Real.sqrt (1 - s ^ 2))) 1 :=
    (continuousAt_const.mul hv).div (continuousAt_const.add hu) hden
  have hfraction : ContinuousAt
      (fun s : ℝ => (1 - Real.sqrt (1 - s ^ 2)) /
        (1 + Real.sqrt (1 - s ^ 2))) 1 :=
    (continuousAt_const.sub hu).div (continuousAt_const.add hu) hden
  unfold Real.logb
  exact (hquot.log harg).div_const (Real.log 2) |>.sub
    (hfraction.div_const (Real.log 2))

@[simp] theorem classicalEndpointUpper_one :
    classicalEndpointUpper 1 = 2 - 1 / Real.log 2 := by
  unfold classicalEndpointUpper
  norm_num
  have hfour : Real.logb 2 (4 : ℝ) = 2 := by
    convert Real.logb_pow 2 2 2 using 1
    · norm_num
    · norm_num
  exact hfour

theorem sphericalEntropy_eq_logb_add_mul_logb
    {a : ℝ} (ha : 0 < a) :
    MetricCodes.sphericalEntropy a =
      Real.logb 2 (1 + a) + a * Real.logb 2 ((1 + a) / a) := by
  unfold MetricCodes.sphericalEntropy
  rw [Real.logb_div (by positivity) ha.ne']
  ring

theorem sphericalEntropy_lower_logb_add_fraction
    {a : ℝ} (ha : 0 < a) :
    Real.logb 2 (1 + a) +
        (a / (1 + a)) / Real.log 2 ≤ MetricCodes.sphericalEntropy a := by
  rw [sphericalEntropy_eq_logb_add_mul_logb ha]
  have hlog := Real.one_sub_inv_le_log_of_pos
    (show 0 < (1 + a) / a by positivity)
  have hlogtwo : 0 < Real.log 2 := Real.log_pos (by norm_num)
  unfold Real.logb
  have hlower :
      a / (1 + a) ≤ a * Real.log ((1 + a) / a) := by
    have haux : a * (1 - ((1 + a) / a)⁻¹) =
        a / (1 + a) := by
      field_simp
      ring
    rw [← haux]
    exact mul_le_mul_of_nonneg_left hlog ha.le
  have hfraction : a / (1 + a) / Real.log 2 ≤
      a * (Real.log ((1 + a) / a) / Real.log 2) := by
    rw [← mul_div_assoc]
    exact (div_le_div_iff_of_pos_right hlogtwo).mpr hlower
  linarith

theorem classical_geometric_logarithm_cancellation
    {s : ℝ} (hs : 0 < s) (hs' : s < 1) :
    (1 / 2 : ℝ) * Real.logb 2 (2 / (1 - s)) -
        Real.logb 2 (1 + MetricCodes.classicalThreshold s) =
      Real.logb 2
        (2 * Real.sqrt (2 * (1 + s)) /
          (1 + Real.sqrt (1 - s ^ 2))) := by
  let u : ℝ := Real.sqrt (1 - s ^ 2)
  let v : ℝ := Real.sqrt (2 * (1 + s))
  let a : ℝ := MetricCodes.classicalThreshold s
  have hrad : 0 < 1 - s ^ 2 := by nlinarith
  have hu : 0 < u := Real.sqrt_pos.mpr hrad
  have hu_sq : u ^ 2 = 1 - s ^ 2 := Real.sq_sqrt hrad.le
  have hv : 0 < v := Real.sqrt_pos.mpr (by positivity)
  have hv_sq : v ^ 2 = 2 * (1 + s) :=
    Real.sq_sqrt (by positivity)
  have ha : 0 < a := MetricCodes.classicalThreshold_pos hs hs'
  have hplus : 1 + a = (1 + u) / (2 * u) := by
    dsimp [a, u]
    unfold MetricCodes.classicalThreshold
    field_simp
    ring
  have hfactor :
      (2 : ℝ) / (1 - s) =
        (2 * v / (1 + u) * (1 + a)) ^ 2 := by
    rw [hplus]
    field_simp [hu.ne', (by linarith : 1 - s ≠ 0),
      (by positivity : 1 + u ≠ 0)]
    nlinarith [hu_sq, hv_sq]
  have hfirst : 2 * v / (1 + u) ≠ 0 := by positivity
  have hsecond : 1 + a ≠ 0 := by positivity
  change (1 / 2 : ℝ) * Real.logb 2 (2 / (1 - s)) -
    Real.logb 2 (1 + a) = Real.logb 2 (2 * v / (1 + u))
  rw [hfactor, Real.logb_pow,
    Real.logb_mul hfirst hsecond]
  ring

theorem classicalThreshold_fraction_eq
    {s : ℝ} (hs : 0 < s) (hs' : s < 1) :
    MetricCodes.classicalThreshold s / (1 + MetricCodes.classicalThreshold s) =
      (1 - Real.sqrt (1 - s ^ 2)) /
        (1 + Real.sqrt (1 - s ^ 2)) := by
  have hrad : 0 < 1 - s ^ 2 := by nlinarith
  have hroot : 0 < Real.sqrt (1 - s ^ 2) := Real.sqrt_pos.mpr hrad
  unfold MetricCodes.classicalThreshold
  field_simp [hroot.ne',
    (by positivity : 1 + Real.sqrt (1 - s ^ 2) ≠ 0)]
  apply (div_eq_iff (by nlinarith :
    Real.sqrt (1 - s ^ 2) * 2 + (1 - Real.sqrt (1 - s ^ 2)) ≠ 0)).2
  ring

theorem classicalPackingObjective_le_endpointUpper
    {s : ℝ} (hs : 0 < s) (hs' : s < 1) :
    classicalPackingObjective s ≤ classicalEndpointUpper s := by
  have ha := MetricCodes.classicalThreshold_pos hs hs'
  have hentropy := sphericalEntropy_lower_logb_add_fraction ha
  have hcancel := classical_geometric_logarithm_cancellation hs hs'
  have hfraction := classicalThreshold_fraction_eq hs hs'
  unfold classicalPackingObjective classicalEndpointUpper
  rw [← hfraction]
  linarith

theorem log_three_lt_1099_thousandths :
    Real.log 3 < (1099 : ℝ) / 1000 := by
  calc
    Real.log 3 = Real.log
        (((1 : ℝ) + 1 / 2) / (1 - 1 / 2)) := by norm_num
    _ ≤ MetricCodes.Numerics.logSeriesUpper (1 / 2) 10 :=
      MetricCodes.Numerics.log_ratio_upper (by norm_num) (by norm_num) 10
    _ < (1099 : ℝ) / 1000 := by
      norm_num [MetricCodes.Numerics.logSeriesUpper,
        MetricCodes.Numerics.logSeriesLower, Finset.sum_range_succ]

theorem log_five_gt_1609_thousandths :
    (1609 : ℝ) / 1000 < Real.log 5 := by
  calc
    (1609 : ℝ) / 1000 <
        MetricCodes.Numerics.logSeriesLower (2 / 3) 14 := by
          norm_num [MetricCodes.Numerics.logSeriesLower,
            Finset.sum_range_succ]
    _ ≤ Real.log (((1 : ℝ) + 2 / 3) / (1 - 2 / 3)) :=
      MetricCodes.Numerics.log_ratio_lower (by norm_num) (by norm_num) 14
    _ = Real.log 5 := by norm_num

theorem classicalPackingObjective_three_fifths :
    classicalPackingObjective ((3 : ℝ) / 5) =
      3 + ((1 / 2 : ℝ) * Real.log 5 -
        (9 / 4 : ℝ) * Real.log 3) / Real.log 2 := by
  have hroot :
      Real.sqrt (1 - ((3 : ℝ) / 5) ^ 2) = (4 : ℝ) / 5 := by
    apply (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).2
    norm_num
  have hdegree : MetricCodes.classicalThreshold ((3 : ℝ) / 5) =
      (1 : ℝ) / 8 := by
    unfold MetricCodes.classicalThreshold
    rw [hroot]
    norm_num
  have hthree : Real.logb 2 ((9 : ℝ) / 8) =
      2 * Real.logb 2 3 - 3 := by
    calc
      Real.logb 2 ((9 : ℝ) / 8) =
          Real.logb 2 ((3 : ℝ) ^ 2 / (2 : ℝ) ^ 3) := by norm_num
      _ = Real.logb 2 ((3 : ℝ) ^ 2) -
          Real.logb 2 ((2 : ℝ) ^ 3) := by
            rw [Real.logb_div] <;> norm_num
      _ = 2 * Real.logb 2 3 - 3 := by
            rw [Real.logb_pow, Real.logb_pow,
              Real.logb_self_eq_one (by norm_num)]
            norm_num
  have height : Real.logb 2 ((1 : ℝ) / 8) = -3 := by
    calc
      Real.logb 2 ((1 : ℝ) / 8) =
          Real.logb 2 (((2 : ℝ) ^ 3)⁻¹) := by norm_num
      _ = -Real.logb 2 ((2 : ℝ) ^ 3) := by
            rw [Real.logb_inv]
      _ = -3 := by
            rw [Real.logb_pow,
              Real.logb_self_eq_one (by norm_num)]
            norm_num
  unfold classicalPackingObjective
  rw [hdegree]
  unfold MetricCodes.sphericalEntropy
  norm_num
  rw [hthree, height]
  unfold Real.logb
  ring

theorem classicalPackingObjective_three_fifths_gt :
    (29 : ℝ) / 50 < classicalPackingObjective ((3 : ℝ) / 5) := by
  rw [classicalPackingObjective_three_fifths]
  have htwo := MetricCodes.Numerics.log_two_interval.1
  have hthree := log_three_lt_1099_thousandths
  have hfive := log_five_gt_1609_thousandths
  have hlogtwo : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hratio : (29 : ℝ) / 50 - 3 <
      ((1 / 2 : ℝ) * Real.log 5 - (9 / 4 : ℝ) * Real.log 3) /
        Real.log 2 := by
    apply (lt_div_iff₀ hlogtwo).mpr
    nlinarith [htwo, hthree, hfive]
  linarith

theorem classicalEndpointUpper_one_lt_witness :
    classicalEndpointUpper 1 <
      classicalPackingObjective ((3 : ℝ) / 5) := by
  rw [classicalEndpointUpper_one]
  have htwo := MetricCodes.Numerics.log_two_interval.2
  have hpositive : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hupper : 2 - 1 / Real.log 2 < (29 : ℝ) / 50 := by
    have hinv : (71 : ℝ) / 50 < 1 / Real.log 2 := by
      apply (lt_div_iff₀ hpositive).mpr
      nlinarith [htwo]
    linarith
  exact hupper.trans classicalPackingObjective_three_fifths_gt

theorem exists_classicalPackingObjective_interior_maximizer :
    ∃ s : ℝ, 0 < s ∧ s < 1 ∧
      ∀ t : ℝ, 0 < t → t < 1 →
        classicalPackingObjective t ≤ classicalPackingObjective s := by
  let witness : ℝ := (3 : ℝ) / 5
  have hwitness : 0 < witness ∧ witness < 1 := by
    dsimp [witness]
    constructor <;> norm_num
  have hzero : classicalPackingObjective 0 <
      classicalPackingObjective witness := by
    rw [classicalPackingObjective_zero]
    dsimp [witness]
    nlinarith [classicalPackingObjective_three_fifths_gt]
  have hnearZero :
      {t : ℝ | classicalPackingObjective t <
        classicalPackingObjective witness} ∈ 𝓝 (0 : ℝ) :=
    (classicalPackingObjective_continuousAt
      (by norm_num : (-1 : ℝ) < 0) (by norm_num)).tendsto
        (gt_mem_nhds hzero)
  obtain ⟨l₀, u₀, hinterval₀, hsubset₀⟩ :=
    mem_nhds_iff_exists_Ioo_subset.mp hnearZero
  have hupper : classicalEndpointUpper 1 <
      classicalPackingObjective witness := by
    simpa [witness] using classicalEndpointUpper_one_lt_witness
  have hnearOne :
      {t : ℝ | classicalEndpointUpper t <
        classicalPackingObjective witness} ∈ 𝓝 (1 : ℝ) :=
    classicalEndpointUpper_continuousAt_one.tendsto
      (gt_mem_nhds hupper)
  obtain ⟨l₁, u₁, hinterval₁, hsubset₁⟩ :=
    mem_nhds_iff_exists_Ioo_subset.mp hnearOne
  let lo : ℝ := min (u₀ / 2) witness
  let hi : ℝ := max ((l₁ + 1) / 2) witness
  have hlo : 0 < lo := by
    dsimp [lo]
    exact lt_min (by linarith [hinterval₀.2]) hwitness.1
  have hhi : hi < 1 := by
    dsimp [hi]
    exact max_lt (by linarith [hinterval₁.1]) hwitness.2
  have hlowitness : lo ≤ witness := min_le_right _ _
  have hhiwitness : witness ≤ hi := le_max_right _ _
  have hwitmem : witness ∈ Set.Icc lo hi :=
    ⟨hlowitness, hhiwitness⟩
  have hcontinuous : ContinuousOn classicalPackingObjective
      (Set.Icc lo hi) := by
    intro t ht
    exact (classicalPackingObjective_continuousAt
      (by linarith [ht.1, hlo]) (by linarith [ht.2, hhi])).continuousWithinAt
  obtain ⟨s, hs, hmax⟩ :=
    isCompact_Icc.exists_isMaxOn ⟨witness, hwitmem⟩ hcontinuous
  refine ⟨s, lt_of_lt_of_le hlo hs.1,
    lt_of_le_of_lt hs.2 hhi, ?_⟩
  intro t ht ht'
  by_cases hbelow : t < lo
  · have hmem : t ∈ Set.Ioo l₀ u₀ := by
      constructor
      · linarith [hinterval₀.1]
      · have hlo₀ : lo ≤ u₀ / 2 := min_le_left _ _
        linarith [hinterval₀.2]
    have hless := hsubset₀ hmem
    exact hless.le.trans (hmax hwitmem)
  · by_cases habove : hi < t
    · have hmem : t ∈ Set.Ioo l₁ u₁ := by
        constructor
        · have hhi₁ : (l₁ + 1) / 2 ≤ hi := le_max_left _ _
          linarith [hinterval₁.1]
        · linarith [hinterval₁.2]
      have hless := hsubset₁ hmem
      exact (classicalPackingObjective_le_endpointUpper ht ht').trans
        (hless.le.trans (hmax hwitmem))
    · exact hmax ⟨le_of_not_gt hbelow, le_of_not_gt habove⟩

theorem classicalPackingExponent_lt_packingExponent :
    classicalPackingExponent < packingExponent := by
  obtain ⟨s, hs, hs', hmax⟩ :=
    exists_classicalPackingObjective_interior_maximizer
  exact classicalPackingExponent_lt_packingExponent_of_maximizer
    hs hs' hmax

end

noncomputable section

open scoped BigOperators

namespace HigherHierarchy

def quadraticCoordinate (u : ℝ) : ℝ := u * (1 + u)

def spectralAtom (u : ℝ) : ℝ :=
  Real.sqrt (quadraticCoordinate u) / (1 + 2 * u)

def Interlacing {r : ℕ}
    (a : Fin (r + 1) → ℝ) (b : Fin r → ℝ) : Prop :=
  0 ≤ a (Fin.last r) ∧
    ∀ i : Fin r, a i.castSucc > b i ∧ b i > a i.succ

def lagrangeNumerator {r : ℕ}
    (a : Fin (r + 1) → ℝ) (b : Fin r → ℝ)
    (ℓ : Fin (r + 1)) : ℝ :=
  ∏ m : Fin r, (quadraticCoordinate (a ℓ) - quadraticCoordinate (b m))

def lagrangeDenominator {r : ℕ}
    (a : Fin (r + 1) → ℝ) (ℓ : Fin (r + 1)) : ℝ :=
  ∏ m : Fin r,
    (quadraticCoordinate (a ℓ) - quadraticCoordinate (a (ℓ.succAbove m)))

def lagrangeWeight {r : ℕ}
    (a : Fin (r + 1) → ℝ) (b : Fin r → ℝ)
    (ℓ : Fin (r + 1)) : ℝ :=
  lagrangeNumerator a b ℓ / lagrangeDenominator a ℓ

def Gamma {r : ℕ}
    (a : Fin (r + 1) → ℝ) (b : Fin r → ℝ) : ℝ :=
  ∑ ℓ : Fin (r + 1), lagrangeWeight a b ℓ * spectralAtom (a ℓ)

def Phi {r : ℕ}
    (a : Fin (r + 1) → ℝ) (b : Fin r → ℝ) : ℝ :=
  (∑ ℓ : Fin (r + 1), MetricCodes.sphericalEntropy (a ℓ)) -
    ∑ m : Fin r, MetricCodes.sphericalEntropy (b m)

theorem Interlacing.strictAnti_ambient {r : ℕ}
    {a : Fin (r + 1) → ℝ} {b : Fin r → ℝ}
    (h : Interlacing a b) : StrictAnti a := by
  apply Fin.strictAnti_iff_succ_lt.mpr
  intro i
  exact (h.2 i).2.trans (h.2 i).1

theorem Interlacing.ambient_nonneg {r : ℕ}
    {a : Fin (r + 1) → ℝ} {b : Fin r → ℝ}
    (h : Interlacing a b) (i : Fin (r + 1)) : 0 ≤ a i := by
  exact h.1.trans (h.strictAnti_ambient.antitone i.le_last)

theorem Interlacing.stabilizer_pos {r : ℕ}
    {a : Fin (r + 1) → ℝ} {b : Fin r → ℝ}
    (h : Interlacing a b) (i : Fin r) : 0 < b i :=
  (h.ambient_nonneg i.succ).trans_lt (h.2 i).2

theorem quadraticCoordinate_strictMonoOn :
    StrictMonoOn quadraticCoordinate (Set.Ici (0 : ℝ)) := by
  intro x hx y hy hxy
  change 0 ≤ x at hx
  change 0 ≤ y at hy
  dsimp [quadraticCoordinate]
  nlinarith [mul_pos (sub_pos.mpr hxy) (by linarith : 0 < 1 + x + y)]

theorem Interlacing.quadratic_injective {r : ℕ}
    {a : Fin (r + 1) → ℝ} {b : Fin r → ℝ}
    (h : Interlacing a b) :
    Function.Injective (fun i => quadraticCoordinate (a i)) := by
  intro i j hij
  apply h.strictAnti_ambient.injective
  exact quadraticCoordinate_strictMonoOn.injOn
    (h.ambient_nonneg i) (h.ambient_nonneg j) hij

theorem lagrangeDenominator_eq_prod_erase {r : ℕ}
    (a : Fin (r + 1) → ℝ) (ℓ : Fin (r + 1)) :
    lagrangeDenominator a ℓ =
      ∏ j ∈ Finset.univ.erase ℓ,
        (quadraticCoordinate (a ℓ) - quadraticCoordinate (a j)) := by
  unfold lagrangeDenominator
  classical
  refine Finset.prod_bij (fun j _ => ℓ.succAbove j)
    (fun j _ => ?_) (fun i _ j _ hij => ?_) (fun j hj => ?_)
    (fun _ _ => rfl)
  · simp [Fin.succAbove_ne]
  · exact Fin.succAbove_right_injective hij
  · obtain ⟨hj', _⟩ := Finset.mem_erase.mp hj
    obtain ⟨i, hi⟩ := Fin.exists_succAbove_eq hj'
    exact ⟨i, Finset.mem_univ i, hi⟩

theorem Interlacing.lagrangeDenominator_ne_zero {r : ℕ}
    {a : Fin (r + 1) → ℝ} {b : Fin r → ℝ}
    (h : Interlacing a b) (ℓ : Fin (r + 1)) :
    lagrangeDenominator a ℓ ≠ 0 := by
  unfold lagrangeDenominator
  apply Finset.prod_ne_zero_iff.mpr
  intro i _
  exact sub_ne_zero.mpr
    (fun heq => Fin.ne_succAbove ℓ i (h.quadratic_injective heq))

theorem Interlacing.lagrangeFactor_pos {r : ℕ}
    {a : Fin (r + 1) → ℝ} {b : Fin r → ℝ}
    (h : Interlacing a b) (ℓ : Fin (r + 1)) (m : Fin r) :
    0 < (quadraticCoordinate (a ℓ) - quadraticCoordinate (b m)) /
      (quadraticCoordinate (a ℓ) -
        quadraticCoordinate (a (ℓ.succAbove m))) := by
  by_cases hm : m.castSucc < ℓ
  · rw [Fin.succAbove_of_castSucc_lt ℓ m hm]
    have hmiddle : a ℓ < b m := by
      exact
        (h.strictAnti_ambient.antitone (Fin.castSucc_lt_iff_succ_le.mp hm)).trans_lt
          (h.2 m).2
    have hleft :
        quadraticCoordinate (a ℓ) < quadraticCoordinate (b m) :=
      quadraticCoordinate_strictMonoOn (h.ambient_nonneg ℓ)
        (h.stabilizer_pos m).le hmiddle
    have hright :
        quadraticCoordinate (a ℓ) <
          quadraticCoordinate (a m.castSucc) :=
      quadraticCoordinate_strictMonoOn (h.ambient_nonneg ℓ)
        (h.ambient_nonneg m.castSucc) (h.strictAnti_ambient hm)
    exact div_pos_of_neg_of_neg (sub_neg.mpr hleft) (sub_neg.mpr hright)
  · have hm' : ℓ ≤ m.castSucc := le_of_not_gt hm
    rw [Fin.succAbove_of_le_castSucc ℓ m hm']
    have hmiddle : b m < a ℓ := by
      exact (h.2 m).1.trans_le (h.strictAnti_ambient.antitone hm')
    have hleft :
        quadraticCoordinate (b m) < quadraticCoordinate (a ℓ) :=
      quadraticCoordinate_strictMonoOn (h.stabilizer_pos m).le
        (h.ambient_nonneg ℓ) hmiddle
    have hright :
        quadraticCoordinate (a m.succ) < quadraticCoordinate (a ℓ) :=
      quadraticCoordinate_strictMonoOn (h.ambient_nonneg m.succ)
        (h.ambient_nonneg ℓ)
        (h.strictAnti_ambient (Fin.le_castSucc_iff.mp hm'))
    exact div_pos (sub_pos.mpr hleft) (sub_pos.mpr hright)

theorem Interlacing.lagrangeWeight_pos {r : ℕ}
    {a : Fin (r + 1) → ℝ} {b : Fin r → ℝ}
    (h : Interlacing a b) (ℓ : Fin (r + 1)) :
    0 < lagrangeWeight a b ℓ := by
  unfold lagrangeWeight lagrangeNumerator lagrangeDenominator
  rw [← Finset.prod_div_distrib]
  exact Finset.prod_pos fun i _ => h.lagrangeFactor_pos ℓ i

theorem Interlacing.lagrangeWeight_nonneg {r : ℕ}
    {a : Fin (r + 1) → ℝ} {b : Fin r → ℝ}
    (h : Interlacing a b) (ℓ : Fin (r + 1)) :
    0 ≤ lagrangeWeight a b ℓ := (h.lagrangeWeight_pos ℓ).le

def stabilizerPolynomial {r : ℕ} (b : Fin r → ℝ) : Polynomial ℝ :=
  ∏ m : Fin r, (Polynomial.X - Polynomial.C (quadraticCoordinate (b m)))

theorem stabilizerPolynomial_monic {r : ℕ} (b : Fin r → ℝ) :
    (stabilizerPolynomial b).Monic := by
  exact Polynomial.monic_prod_X_sub_C
    (fun m : Fin r => quadraticCoordinate (b m)) Finset.univ

theorem stabilizerPolynomial_natDegree {r : ℕ} (b : Fin r → ℝ) :
    (stabilizerPolynomial b).natDegree = r := by
  simp [stabilizerPolynomial,
    Polynomial.natDegree_finsetProd_X_sub_C_eq_card]

theorem stabilizerPolynomial_eval {r : ℕ}
    (a : Fin (r + 1) → ℝ) (b : Fin r → ℝ)
    (ℓ : Fin (r + 1)) :
    (stabilizerPolynomial b).eval (quadraticCoordinate (a ℓ)) =
      lagrangeNumerator a b ℓ := by
  unfold stabilizerPolynomial lagrangeNumerator
  rw [Polynomial.eval_prod]
  simp

theorem Interlacing.sum_lagrangeWeight {r : ℕ}
    {a : Fin (r + 1) → ℝ} {b : Fin r → ℝ}
    (h : Interlacing a b) :
    (∑ ℓ : Fin (r + 1), lagrangeWeight a b ℓ) = 1 := by
  classical
  let P : Polynomial ℝ := stabilizerPolynomial b
  have hmonic : P.Monic := stabilizerPolynomial_monic b
  have hdegree : P.natDegree = r := stabilizerPolynomial_natDegree b
  have hdegree' :
      P.degree < (Finset.univ : Finset (Fin (r + 1))).card := by
    rw [Polynomial.degree_eq_natDegree hmonic.ne_zero, hdegree]
    simp only [Finset.card_univ, Fintype.card_fin, Nat.cast_add, Nat.cast_one]
    exact_mod_cast Nat.lt_succ_self r
  have hlagrange := Lagrange.coeff_eq_sum
    (s := (Finset.univ : Finset (Fin (r + 1))))
    (v := fun ℓ : Fin (r + 1) => quadraticCoordinate (a ℓ))
    (P := P) h.quadratic_injective.injOn hdegree'
  have hcoeff : P.coeff r = 1 := by
    simpa [hdegree] using hmonic.coeff_natDegree
  rw [Finset.card_univ, Fintype.card_fin, Nat.add_sub_cancel,
    hcoeff] at hlagrange
  symm
  calc
    1 = ∑ ℓ : Fin (r + 1),
        P.eval (quadraticCoordinate (a ℓ)) /
          ∏ j ∈ Finset.univ.erase ℓ,
            (quadraticCoordinate (a ℓ) - quadraticCoordinate (a j)) := by
          simpa using hlagrange
    _ = ∑ ℓ : Fin (r + 1), lagrangeWeight a b ℓ := by
          apply Finset.sum_congr rfl
          intro ℓ _
          rw [lagrangeWeight, lagrangeDenominator_eq_prod_erase,
            ← stabilizerPolynomial_eval]

theorem spectralAtom_nonneg {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ spectralAtom u := by
  unfold spectralAtom quadraticCoordinate
  positivity

def hierarchyPackingObjective {r : ℕ}
    (a : Fin (r + 1) → ℝ) (b : Fin r → ℝ) : ℝ :=
  (1 / 2 : ℝ) * Real.logb 2 (2 / (1 - 2 * Gamma a b)) - Phi a b

def hierarchyPackingExponentSet : Set EReal :=
  {z | ∃ (r : ℕ) (a : Fin (r + 1) → ℝ) (b : Fin r → ℝ),
    Interlacing a b ∧ 0 < Gamma a b ∧
      z = (hierarchyPackingObjective a b : EReal)}

def hierarchyPackingExponent : EReal := sSup hierarchyPackingExponentSet

theorem hierarchyPackingObjective_le_hierarchyPackingExponent {r : ℕ}
    {a : Fin (r + 1) → ℝ} {b : Fin r → ℝ}
    (h : Interlacing a b) (hpositive : 0 < Gamma a b) :
    (hierarchyPackingObjective a b : EReal) ≤ hierarchyPackingExponent := by
  exact le_sSup ⟨r, a, b, h, hpositive, rfl⟩

theorem hierarchyPackingExponent_le_of_forall {c : ℝ}
    (hupper : ∀ (r : ℕ) (a : Fin (r + 1) → ℝ) (b : Fin r → ℝ),
      Interlacing a b → 0 < Gamma a b → hierarchyPackingObjective a b ≤ c) :
    hierarchyPackingExponent ≤ (c : EReal) := by
  unfold hierarchyPackingExponent
  apply sSup_le
  rintro _ ⟨r, a, b, h, hpositive, rfl⟩
  exact EReal.coe_le_coe_iff.mpr (hupper r a b h hpositive)

end HigherHierarchy

end

end Spherical

end MetricCodes

set_option autoImplicit false

namespace MetricCodes

namespace Spherical

namespace HigherHierarchy

noncomputable section

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal Interval

namespace Arcsine

theorem beta_half_half_eq_pi :
    beta (1 / 2 : ℝ) (1 / 2 : ℝ) = Real.pi := by
  rw [beta, Real.Gamma_one_half_eq]
  norm_num [Real.Gamma_one]
  simpa [pow_two] using Real.sq_sqrt Real.pi_pos.le

theorem beta_one_half_eq_two :
    beta (1 : ℝ) (1 / 2 : ℝ) = 2 := by
  rw [beta, Real.Gamma_one]
  have hsum : (1 : ℝ) + 1 / 2 = 1 / 2 + 1 := by norm_num
  rw [hsum, Real.Gamma_add_one (by norm_num : (1 / 2 : ℝ) ≠ 0),
    Real.Gamma_one_half_eq]
  have hsqrt : Real.sqrt Real.pi ≠ 0 :=
    (Real.sqrt_pos.2 Real.pi_pos).ne'
  field_simp

theorem betaPDFReal_one_half_eq_mul_half_pi_sqrt (t : ℝ) :
    betaPDFReal 1 (1 / 2 : ℝ) t =
      betaPDFReal (1 / 2 : ℝ) (1 / 2 : ℝ) t *
        (Real.pi / 2 * Real.sqrt t) := by
  by_cases ht : 0 < t ∧ t < 1
  · rw [betaPDFReal, betaPDFReal, if_pos ht, if_pos ht,
      beta_half_half_eq_pi, beta_one_half_eq_two]
    have hsqrt : Real.sqrt t ≠ 0 := (Real.sqrt_pos.2 ht.1).ne'
    have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
    have hpow : t ^ ((1 / 2 : ℝ) - 1) = (Real.sqrt t)⁻¹ := by
      convert Real.rpow_neg ht.1.le (1 / 2 : ℝ) using 1 <;>
        norm_num [Real.sqrt_eq_rpow]
    rw [hpow]
    norm_num
    field_simp
  · simp [betaPDFReal, ht]

theorem betaPDF_one_half_eq_mul_half_pi_sqrt (t : ℝ) :
    betaPDF 1 (1 / 2 : ℝ) t =
      betaPDF (1 / 2 : ℝ) (1 / 2 : ℝ) t *
        ENNReal.ofReal (Real.pi / 2 * Real.sqrt t) := by
  rw [betaPDF, betaPDF, betaPDFReal_one_half_eq_mul_half_pi_sqrt,
    ENNReal.ofReal_mul' (mul_nonneg (div_nonneg Real.pi_pos.le (by norm_num))
      (Real.sqrt_nonneg t))]

theorem betaMeasure_one_half_eq_withDensity :
    betaMeasure 1 (1 / 2 : ℝ) =
      (betaMeasure (1 / 2 : ℝ) (1 / 2 : ℝ)).withDensity
        (fun t => ENNReal.ofReal (Real.pi / 2 * Real.sqrt t)) := by
  unfold betaMeasure
  have hbeta : Measurable (betaPDF (1 / 2 : ℝ) (1 / 2 : ℝ)) :=
    (measurable_betaPDFReal _ _).ennreal_ofReal
  have hweight :
      Measurable (fun t : ℝ => ENNReal.ofReal (Real.pi / 2 * Real.sqrt t)) := by
    fun_prop
  rw [← withDensity_mul volume hbeta hweight]
  congr 1
  funext t
  exact betaPDF_one_half_eq_mul_half_pi_sqrt t

theorem map_withDensity_comp {μ : Measure ℝ} {f : ℝ → ℝ}
    {w : ℝ → ℝ≥0∞} (hf : Measurable f) (hw : Measurable w) :
    (μ.withDensity (w ∘ f)).map f = (μ.map f).withDensity w := by
  ext s hs
  rw [Measure.map_apply hf hs, withDensity_apply _ (hf hs),
    withDensity_apply _ hs, ← lintegral_indicator hs,
    lintegral_map (hw.indicator hs) hf]
  rw [← lintegral_indicator (hf hs)]
  apply lintegral_congr
  intro t
  by_cases ht : f t ∈ s <;> simp [Function.comp_apply, ht]

theorem betaMap_one_half_eq_withDensity :
    (betaMeasure 1 (1 / 2 : ℝ)).map (fun t : ℝ => t / 4) =
      ((betaMeasure (1 / 2 : ℝ) (1 / 2 : ℝ)).map
        (fun t : ℝ => t / 4)).withDensity
        (fun t => ENNReal.ofReal (Real.pi * Real.sqrt t)) := by
  rw [betaMeasure_one_half_eq_withDensity]
  have hcomp :
      (fun t : ℝ => ENNReal.ofReal (Real.pi / 2 * Real.sqrt t)) =
        (fun t => ENNReal.ofReal (Real.pi * Real.sqrt t)) ∘
          (fun t : ℝ => t / 4) := by
    funext t
    congr 1
    change Real.pi / 2 * Real.sqrt t = Real.pi * Real.sqrt (t / 4)
    rw [Real.sqrt_div' t (by norm_num : (0 : ℝ) ≤ 4)]
    norm_num
    ring
  rw [hcomp]
  apply map_withDensity_comp
  · fun_prop
  · fun_prop

theorem comparisonDensity_log_intervalIntegral :
    (∫ t in (0 : ℝ)..(1 / 4 : ℝ),
      Real.log t / Real.sqrt (1 / 4 - t)) = -2 := by
  have hsubst := intervalIntegral.integral_deriv_smul_comp_of_deriv_nonpos
    (a := (0 : ℝ)) (b := (1 : ℝ))
    (f := fun u : ℝ => (1 - u ^ 2) / 4)
    (f' := fun u : ℝ => -u / 2)
    (g := fun t : ℝ => Real.log t / Real.sqrt (1 / 4 - t))
    (by fun_prop)
    (by
      intro u hu
      convert (((hasDerivAt_id u).pow 2).const_sub 1).div_const 4 using 1 <;>
        try rfl
      norm_num [id]
      ring)
    (by
      intro u hu
      norm_num at hu
      linarith [hu.1])
  norm_num at hsubst
  have hleft :
      (∫ u in (0 : ℝ)..1,
        (-u / 2) *
          (Real.log ((1 - u ^ 2) / 4) /
            Real.sqrt (1 / 4 - (1 - u ^ 2) / 4))) =
        ∫ u in (0 : ℝ)..1, -Real.log ((1 - u ^ 2) / 4) := by
    apply intervalIntegral.integral_congr_Ioo_of_le (by norm_num)
    intro u hu
    change (-u / 2) *
      (Real.log ((1 - u ^ 2) / 4) /
        Real.sqrt (1 / 4 - (1 - u ^ 2) / 4)) =
      -Real.log ((1 - u ^ 2) / 4)
    have hu0 : 0 < u := hu.1
    have hsqrt : Real.sqrt (u ^ 2 / 4) = u / 2 := by
      rw [Real.sqrt_div' (u ^ 2) (by norm_num : (0 : ℝ) ≤ 4),
        Real.sqrt_sq hu0.le]
      norm_num
    have hrad : (1 / 4 : ℝ) - (1 - u ^ 2) / 4 = u ^ 2 / 4 := by ring
    rw [hrad, hsqrt]
    field_simp
  rw [hleft] at hsubst
  have hright :
      (∫ t in (1 / 4 : ℝ)..0,
        Real.log t / Real.sqrt (1 / 4 - t)) =
        -(∫ t in (0 : ℝ)..(1 / 4 : ℝ),
          Real.log t / Real.sqrt (1 / 4 - t)) :=
    intervalIntegral.integral_symm _ _
  rw [hright] at hsubst
  have hsplit :
      (∫ u in (0 : ℝ)..1, Real.log ((1 - u ^ 2) / 4)) = -2 := by
    have hminus :
        IntervalIntegrable (fun u : ℝ => Real.log (1 - u)) volume 0 1 := by
      simpa using
        ((intervalIntegral.intervalIntegrable_log'
          (a := (0 : ℝ)) (b := 1)).comp_sub_left 1).symm
    have hplus :
        IntervalIntegrable (fun u : ℝ => Real.log (1 + u)) volume 0 1 := by
      convert
        (intervalIntegral.intervalIntegrable_log'
          (a := (1 : ℝ)) (b := 2)).comp_add_left 1
        using 1 <;> norm_num
    calc
      (∫ u in (0 : ℝ)..1, Real.log ((1 - u ^ 2) / 4)) =
          ∫ u in (0 : ℝ)..1,
            (Real.log (1 - u) + Real.log (1 + u)) - Real.log 4 := by
        apply intervalIntegral.integral_congr_Ioo_of_le (by norm_num)
        intro u hu
        change Real.log ((1 - u ^ 2) / 4) =
          Real.log (1 - u) + Real.log (1 + u) - Real.log 4
        have hleft : 0 < 1 - u := sub_pos.mpr hu.2
        have hright : 0 < 1 + u := by linarith [hu.1]
        rw [show (1 - u ^ 2) / 4 = ((1 - u) * (1 + u)) / 4 by ring,
          Real.log_div (mul_pos hleft hright).ne' (by norm_num),
          Real.log_mul hleft.ne' hright.ne']
      _ =
          ((∫ u in (0 : ℝ)..1, Real.log (1 - u)) +
            (∫ u in (0 : ℝ)..1, Real.log (1 + u))) -
              (∫ _u in (0 : ℝ)..1, Real.log 4) := by
        rw [intervalIntegral.integral_sub (hminus.add hplus)
          (intervalIntegrable_const :
            IntervalIntegrable (fun _ : ℝ => Real.log 4) volume 0 1),
          intervalIntegral.integral_add hminus hplus]
      _ = -2 := by
        rw [intervalIntegral.integral_comp_sub_left Real.log 1,
          intervalIntegral.integral_comp_add_left Real.log 1,
          integral_log, integral_log]
        norm_num
        rw [show (4 : ℝ) = 2 * 2 by norm_num,
          Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (by norm_num)]
        ring
  rw [intervalIntegral.integral_neg, hsplit] at hsubst
  linarith

theorem comparisonDensity_logAtom_intervalIntegral
    {a : ℝ} (ha : 0 ≤ a) :
    (∫ t in (0 : ℝ)..(1 / 4 : ℝ),
      Real.log ((t + a * (1 + a)) / t) /
        Real.sqrt (1 / 4 - t)) =
      2 * ((1 + a) * Real.log (1 + a) - a * Real.log a) := by
  by_cases ha0 : a = 0
  · subst a
    have hzero :
        (∫ t in (0 : ℝ)..(1 / 4 : ℝ),
          Real.log ((t + 0 * (1 + 0)) / t) /
            Real.sqrt (1 / 4 - t)) = 0 := by
      calc
        (∫ t in (0 : ℝ)..(1 / 4 : ℝ),
          Real.log ((t + 0 * (1 + 0)) / t) /
            Real.sqrt (1 / 4 - t)) =
            ∫ _t in (0 : ℝ)..(1 / 4 : ℝ), 0 := by
          apply intervalIntegral.integral_congr_Ioo_of_le (by norm_num)
          intro t ht
          change Real.log ((t + 0 * (1 + 0)) / t) /
            Real.sqrt (1 / 4 - t) = 0
          simp [ht.1.ne']
        _ = 0 := by simp
    simp at hzero ⊢
  have ha' : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
  let b : ℝ := 2 * a + 1
  have hb : 1 < b := by dsimp [b]; linarith
  have hsubst := intervalIntegral.integral_deriv_smul_comp_of_deriv_nonpos
    (a := (0 : ℝ)) (b := (1 : ℝ))
    (f := fun u : ℝ => (1 - u ^ 2) / 4)
    (f' := fun u : ℝ => -u / 2)
    (g := fun t : ℝ =>
      Real.log ((t + a * (1 + a)) / t) / Real.sqrt (1 / 4 - t))
    (by fun_prop)
    (by
      intro u hu
      convert (((hasDerivAt_id u).pow 2).const_sub 1).div_const 4 using 1 <;>
        try rfl
      norm_num [id]
      ring)
    (by
      intro u hu
      norm_num at hu
      linarith [hu.1])
  norm_num at hsubst
  have hleft :
      (∫ u in (0 : ℝ)..1,
        (-u / 2) *
          (Real.log (((1 - u ^ 2) / 4 + a * (1 + a)) /
            ((1 - u ^ 2) / 4)) /
            Real.sqrt (1 / 4 - (1 - u ^ 2) / 4))) =
        ∫ u in (0 : ℝ)..1,
          -Real.log (((1 - u ^ 2) / 4 + a * (1 + a)) /
            ((1 - u ^ 2) / 4)) := by
    apply intervalIntegral.integral_congr_Ioo_of_le (by norm_num)
    intro u hu
    change (-u / 2) *
      (Real.log (((1 - u ^ 2) / 4 + a * (1 + a)) /
        ((1 - u ^ 2) / 4)) /
        Real.sqrt (1 / 4 - (1 - u ^ 2) / 4)) =
      -Real.log (((1 - u ^ 2) / 4 + a * (1 + a)) /
        ((1 - u ^ 2) / 4))
    have hu0 : 0 < u := hu.1
    have hsqrt : Real.sqrt (u ^ 2 / 4) = u / 2 := by
      rw [Real.sqrt_div' (u ^ 2) (by norm_num : (0 : ℝ) ≤ 4),
        Real.sqrt_sq hu0.le]
      norm_num
    have hrad : (1 / 4 : ℝ) - (1 - u ^ 2) / 4 = u ^ 2 / 4 := by ring
    rw [hrad, hsqrt]
    field_simp
  rw [hleft] at hsubst
  have hright :
      (∫ t in (1 / 4 : ℝ)..0,
        Real.log ((t + a * (1 + a)) / t) /
          Real.sqrt (1 / 4 - t)) =
        -(∫ t in (0 : ℝ)..(1 / 4 : ℝ),
          Real.log ((t + a * (1 + a)) / t) /
            Real.sqrt (1 / 4 - t)) :=
    intervalIntegral.integral_symm _ _
  rw [hright] at hsubst
  have hsplit :
      (∫ u in (0 : ℝ)..1,
        Real.log (((1 - u ^ 2) / 4 + a * (1 + a)) /
          ((1 - u ^ 2) / 4))) =
        2 * ((1 + a) * Real.log (1 + a) - a * Real.log a) := by
    have hminus1 :
        IntervalIntegrable (fun u : ℝ => Real.log (1 - u)) volume 0 1 := by
      simpa using
        ((intervalIntegral.intervalIntegrable_log'
          (a := (0 : ℝ)) (b := 1)).comp_sub_left 1).symm
    have hplus1 :
        IntervalIntegrable (fun u : ℝ => Real.log (1 + u)) volume 0 1 := by
      convert
        (intervalIntegral.intervalIntegrable_log'
          (a := (1 : ℝ)) (b := 2)).comp_add_left 1
        using 1 <;> norm_num
    have hminusB :
        IntervalIntegrable (fun u : ℝ => Real.log (b - u)) volume 0 1 := by
      refine (ContinuousOn.log
        (continuous_const.sub continuous_id).continuousOn ?_).intervalIntegrable
      intro u hu
      have hu' : u ≤ 1 := by simpa using hu.2
      exact (sub_pos.mpr (lt_of_le_of_lt hu' hb)).ne'
    have hplusB :
        IntervalIntegrable (fun u : ℝ => Real.log (b + u)) volume 0 1 := by
      refine (ContinuousOn.log
        (continuous_const.add continuous_id).continuousOn ?_).intervalIntegrable
      intro u hu
      have hu' : 0 ≤ u := by simpa using hu.1
      have hb' : 0 < b := lt_trans (by norm_num) hb
      exact (add_pos_of_pos_of_nonneg hb' hu').ne'
    calc
      (∫ u in (0 : ℝ)..1,
        Real.log (((1 - u ^ 2) / 4 + a * (1 + a)) /
          ((1 - u ^ 2) / 4))) =
          ∫ u in (0 : ℝ)..1,
            (Real.log (b - u) + Real.log (b + u)) -
              (Real.log (1 - u) + Real.log (1 + u)) := by
        apply intervalIntegral.integral_congr_Ioo_of_le (by norm_num)
        intro u hu
        change Real.log (((1 - u ^ 2) / 4 + a * (1 + a)) /
          ((1 - u ^ 2) / 4)) =
          (Real.log (b - u) + Real.log (b + u)) -
            (Real.log (1 - u) + Real.log (1 + u))
        have hminus : 0 < 1 - u := sub_pos.mpr hu.2
        have hplus : 0 < 1 + u := by linarith [hu.1]
        have hbminus : 0 < b - u := by linarith [hb, hu.2]
        have hbplus : 0 < b + u := by linarith [hb, hu.1]
        have hratio :
            ((1 - u ^ 2) / 4 + a * (1 + a)) / ((1 - u ^ 2) / 4) =
              ((b - u) * (b + u)) / ((1 - u) * (1 + u)) := by
          dsimp [b]
          have hden : 1 - u ^ 2 ≠ 0 := by
            nlinarith [mul_pos hminus hplus]
          field_simp
          ring
        rw [hratio,
          Real.log_div (mul_pos hbminus hbplus).ne'
            (mul_pos hminus hplus).ne',
          Real.log_mul hbminus.ne' hbplus.ne',
          Real.log_mul hminus.ne' hplus.ne']
      _ =
          (((∫ u in (0 : ℝ)..1, Real.log (b - u)) +
            (∫ u in (0 : ℝ)..1, Real.log (b + u))) -
              ((∫ u in (0 : ℝ)..1, Real.log (1 - u)) +
                (∫ u in (0 : ℝ)..1, Real.log (1 + u)))) := by
        rw [intervalIntegral.integral_sub (hminusB.add hplusB)
          (hminus1.add hplus1),
          intervalIntegral.integral_add hminusB hplusB,
          intervalIntegral.integral_add hminus1 hplus1]
      _ = 2 * ((1 + a) * Real.log (1 + a) - a * Real.log a) := by
        rw [intervalIntegral.integral_comp_sub_left Real.log b,
          intervalIntegral.integral_comp_add_left Real.log b,
          intervalIntegral.integral_comp_sub_left Real.log 1,
          intervalIntegral.integral_comp_add_left Real.log 1,
          integral_log, integral_log, integral_log, integral_log]
        norm_num
        have hbminus : b - 1 = 2 * a := by dsimp [b]; ring
        have hbplus : b + 1 = 2 * (1 + a) := by dsimp [b]; ring
        rw [hbminus, hbplus,
          Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) ha0,
          Real.log_mul (by norm_num : (2 : ℝ) ≠ 0)
            (by linarith [ha'] : 1 + a ≠ 0)]
        ring
  rw [intervalIntegral.integral_neg, hsplit] at hsubst
  linarith

end Arcsine

end

noncomputable section

open MeasureTheory Real Set
open scoped Interval

namespace ArcsineIntegral

theorem integral_inv_add_mul_cos (a b : ℝ) (h : |b| < a) :
    (∫ θ in (0 : ℝ)..Real.pi, (a + b * Real.cos θ)⁻¹) =
      Real.pi / Real.sqrt (a ^ 2 - b ^ 2) := by
  have hab : -a < b ∧ b < a := abs_lt.mp h
  have hplus : 0 < a + b := by linarith [hab.1]
  have hminus : 0 < a - b := by linarith [hab.2]
  have hdisc : 0 < a ^ 2 - b ^ 2 := by
    nlinarith [mul_pos hplus hminus]
  let c : ℝ := Real.sqrt (a ^ 2 - b ^ 2)
  have hc : 0 < c := Real.sqrt_pos.2 hdisc
  have hden (θ : ℝ) : 0 < a + b * Real.cos θ := by
    have hbound : |b * Real.cos θ| ≤ |b| := by
      rw [abs_mul]
      simpa using mul_le_mul_of_nonneg_left (Real.abs_cos_le_one θ)
        (abs_nonneg b)
    linarith [neg_le_of_abs_le hbound]
  let q : ℝ → ℝ := fun θ =>
    (a * Real.cos θ + b) / (a + b * Real.cos θ)
  let F : ℝ → ℝ := fun θ => -Real.arcsin (q θ) / c
  have hqcont : Continuous q := by
    exact ((continuous_const.mul Real.continuous_cos).add continuous_const).div
      (continuous_const.add (continuous_const.mul Real.continuous_cos))
      (fun θ => (hden θ).ne')
  have hFcont : Continuous F :=
    (Real.continuous_arcsin.comp hqcont).neg.div_const c
  have hintegrable :
      IntervalIntegrable (fun θ : ℝ => (a + b * Real.cos θ)⁻¹)
        volume 0 Real.pi := by
    apply Continuous.intervalIntegrable
    exact (continuous_const.add
      (continuous_const.mul Real.continuous_cos)).inv₀
        (fun θ => (hden θ).ne')
  have hderiv : ∀ θ ∈ Set.Ioo (0 : ℝ) Real.pi,
      HasDerivAt F ((a + b * Real.cos θ)⁻¹) θ := by
    intro θ hθ
    have hsin : 0 < Real.sin θ :=
      Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
    have hqidentity :
        1 - (q θ) ^ 2 =
          (a ^ 2 - b ^ 2) * (Real.sin θ) ^ 2 /
            (a + b * Real.cos θ) ^ 2 := by
      have htrig : (Real.sin θ) ^ 2 = 1 - (Real.cos θ) ^ 2 := by
        linarith [Real.sin_sq_add_cos_sq θ]
      have hd2 : (a + b * Real.cos θ) ^ 2 ≠ 0 :=
        pow_ne_zero 2 (hden θ).ne'
      rw [htrig]
      dsimp [q]
      rw [div_pow]
      calc
        1 - (a * Real.cos θ + b) ^ 2 / (a + b * Real.cos θ) ^ 2 =
            ((a + b * Real.cos θ) ^ 2 -
              (a * Real.cos θ + b) ^ 2) /
              (a + b * Real.cos θ) ^ 2 := by
          rw [sub_div, div_self hd2]
        _ = (a ^ 2 - b ^ 2) * (1 - Real.cos θ ^ 2) /
              (a + b * Real.cos θ) ^ 2 := by
          congr 1
          ring
    have hqsmall : (q θ) ^ 2 < 1 := by
      have hpos : 0 <
          (a ^ 2 - b ^ 2) * (Real.sin θ) ^ 2 /
            (a + b * Real.cos θ) ^ 2 :=
        div_pos (mul_pos hdisc (sq_pos_of_pos hsin))
          (sq_pos_of_pos (hden θ))
      linarith [hqidentity]
    have hqlower : -1 < q θ := by nlinarith [sq_nonneg (q θ + 1)]
    have hqupper : q θ < 1 := by nlinarith [sq_nonneg (q θ - 1)]
    have hroot :
        Real.sqrt (1 - (q θ) ^ 2) =
          c * Real.sin θ / (a + b * Real.cos θ) := by
      rw [hqidentity, Real.sqrt_div (mul_nonneg hdisc.le (sq_nonneg _)),
        Real.sqrt_mul hdisc.le, Real.sqrt_sq hsin.le,
        Real.sqrt_sq (hden θ).le]
    have hqderiv :
        HasDerivAt q
          (-(a ^ 2 - b ^ 2) * Real.sin θ /
            (a + b * Real.cos θ) ^ 2) θ := by
      dsimp [q]
      refine ((((Real.hasDerivAt_cos θ).const_mul a).add_const b).div
        (((Real.hasDerivAt_cos θ).const_mul b).const_add a)
        (hden θ).ne').congr_deriv ?_
      ring
    have harcsin :=
      (Real.hasDerivAt_arcsin (ne_of_gt hqlower) (ne_of_lt hqupper)).comp
        θ hqderiv
    have hF :
        HasDerivAt F
          (-(1 / Real.sqrt (1 - (q θ) ^ 2) *
            (-(a ^ 2 - b ^ 2) * Real.sin θ /
              (a + b * Real.cos θ) ^ 2)) / c) θ := by
      simpa [F, Function.comp_def] using harcsin.neg.div_const c
    refine hF.congr_deriv ?_
    rw [hroot]
    have hcsq : c ^ 2 = a ^ 2 - b ^ 2 :=
      Real.sq_sqrt hdisc.le
    field_simp [hc.ne', (hden θ).ne', hsin.ne']
    nlinarith
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    Real.pi_pos.le hFcont.continuousOn hderiv hintegrable]
  dsimp [F, q]
  rw [Real.cos_pi, Real.cos_zero]
  have hqpi : (a * (-1) + b) / (a + b * (-1)) = -1 := by
    have hne : a + b * (-1) ≠ 0 := by
      simpa [sub_eq_add_neg] using hminus.ne'
    apply (div_eq_iff hne).2
    ring
  have hqzero : (a * 1 + b) / (a + b * 1) = 1 := by
    have hne : a + b * 1 ≠ 0 := by simpa using hplus.ne'
    apply (div_eq_iff hne).2
    ring
  rw [hqpi, hqzero, Real.arcsin_neg_one, Real.arcsin_one]
  dsimp [c]
  ring

end ArcsineIntegral

end

noncomputable section

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal Interval Topology

namespace ArcsineTransform

theorem betaPDFReal_half_half_eq (u : ℝ) (hu₀ : 0 < u) (hu₁ : u < 1) :
    betaPDFReal (1 / 2 : ℝ) (1 / 2 : ℝ) u =
      (1 / Real.pi) * (Real.sqrt (u * (1 - u)))⁻¹ := by
  rw [betaPDFReal, if_pos ⟨hu₀, hu₁⟩,
    MetricCodes.Spherical.HigherHierarchy.Arcsine.beta_half_half_eq_pi]
  have hu : 0 ≤ u := hu₀.le
  have hv : 0 ≤ 1 - u := by linarith
  have hpow₁ : u ^ ((1 / 2 : ℝ) - 1) = (Real.sqrt u)⁻¹ := by
    convert Real.rpow_neg hu (1 / 2 : ℝ) using 1 <;>
      norm_num [Real.sqrt_eq_rpow]
  have hpow₂ : (1 - u) ^ ((1 / 2 : ℝ) - 1) =
      (Real.sqrt (1 - u))⁻¹ := by
    convert Real.rpow_neg hv (1 / 2 : ℝ) using 1 <;>
      norm_num [Real.sqrt_eq_rpow]
  rw [hpow₁, hpow₂, Real.sqrt_mul hu, mul_inv_rev]
  ring

theorem integral_beta_half_half_eq_integral_measureT (f : ℝ → ℝ) :
    (∫ u, f u ∂betaMeasure (1 / 2 : ℝ) (1 / 2 : ℝ)) =
      (1 / Real.pi) *
        ∫ z, f ((z + 1) / 2) ∂Polynomial.Chebyshev.measureT := by
  have hmeas : Measurable (betaPDF (1 / 2 : ℝ) (1 / 2 : ℝ)) :=
    (measurable_betaPDFReal _ _).ennreal_ofReal
  have hfinite : ∀ᵐ u : ℝ ∂volume,
      betaPDF (1 / 2 : ℝ) (1 / 2 : ℝ) u < ⊤ := by
    filter_upwards [] with u
    simp [betaPDF]
  have hpdf (u : ℝ) :
      0 ≤ betaPDFReal (1 / 2 : ℝ) (1 / 2 : ℝ) u := by
    by_cases hu : 0 < u ∧ u < 1
    · exact (betaPDFReal_pos hu.1 hu.2 (by norm_num) (by norm_num)).le
    · simp [betaPDFReal, hu]
  unfold betaMeasure
  rw [integral_withDensity_eq_integral_toReal_smul hmeas hfinite]
  simp_rw [betaPDF, ENNReal.toReal_ofReal (hpdf _), smul_eq_mul]
  rw [Polynomial.Chebyshev.integral_measureT,
    ← intervalIntegral.integral_const_mul]
  have hsupport :
      (∫ u : ℝ, betaPDFReal (1 / 2 : ℝ) (1 / 2 : ℝ) u * f u) =
        ∫ u in (0 : ℝ)..1,
          betaPDFReal (1 / 2 : ℝ) (1 / 2 : ℝ) u * f u := by
    rw [intervalIntegral.integral_of_le (by norm_num),
      integral_Ioc_eq_integral_Ioo, ← integral_indicator measurableSet_Ioo]
    apply integral_congr_ae
    filter_upwards [] with u
    by_cases hu : u ∈ Set.Ioo (0 : ℝ) 1
    · simp [hu]
    · have hu' : ¬ (0 < u ∧ u < 1) := by simpa using hu
      simp [hu, betaPDFReal, hu']
  rw [hsupport]
  let g : ℝ → ℝ := fun z =>
    (1 / Real.pi) * (f ((z + 1) / 2) * (Real.sqrt (1 - z ^ 2))⁻¹)
  have hchange :
      (∫ u in (0 : ℝ)..1, g (2 * u - 1) * 2) =
        ∫ z in (-1 : ℝ)..1, g z := by
    convert intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
      (a := (0 : ℝ)) (b := 1)
      (f := fun u : ℝ => 2 * u - 1) (f' := fun _ : ℝ => 2)
      (g := g)
      (by fun_prop)
      (fun u _ => by
        simpa using
          (((hasDerivAt_const (x := u) (c := (2 : ℝ))).mul
            (hasDerivAt_id u)).sub_const 1))
      (fun _ _ => by norm_num) using 1 <;> norm_num
  dsimp [g] at hchange
  simp_rw [Real.sqrt_inv]
  rw [← hchange]
  apply intervalIntegral.integral_congr
  intro u hu
  change betaPDFReal (1 / 2 : ℝ) (1 / 2 : ℝ) u * f u =
    (1 / Real.pi) *
      (f ((2 * u - 1 + 1) / 2) *
        (Real.sqrt (1 - (2 * u - 1) ^ 2))⁻¹) * 2
  have hu₀ : 0 ≤ u := by simpa using hu.1
  have hu₁ : u ≤ 1 := by simpa using hu.2
  by_cases hzero : u = 0 ∨ u = 1
  · rcases hzero with rfl | rfl <;> norm_num [betaPDFReal]
  · have hzero₀ : u ≠ 0 := fun h => hzero (Or.inl h)
    have hzero₁ : u ≠ 1 := fun h => hzero (Or.inr h)
    have hupos : 0 < u := lt_of_le_of_ne hu₀ (Ne.symm hzero₀)
    have huone : u < 1 := lt_of_le_of_ne hu₁ hzero₁
    rw [betaPDFReal_half_half_eq u hupos huone]
    have hquad : 1 - (2 * u - 1) ^ 2 = 4 * (u * (1 - u)) := by ring
    have hsqrt :
        Real.sqrt (1 - (2 * u - 1) ^ 2) =
          2 * Real.sqrt (u * (1 - u)) := by
      rw [hquad, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]
      norm_num
    rw [hsqrt]
    have harg : (2 * u - 1 + 1) / 2 = u := by ring
    rw [harg]
    field_simp

theorem integral_betaMap_half_half_eq_integral_cos
    (f : ℝ → ℝ) (hf : Measurable f) :
    (∫ t, f t ∂(betaMeasure (1 / 2 : ℝ) (1 / 2 : ℝ)).map
      (fun t : ℝ => t / 4)) =
        (1 / Real.pi) *
          ∫ θ in (0 : ℝ)..Real.pi, f ((Real.cos θ + 1) / 8) := by
  rw [integral_map (by fun_prop) hf.aestronglyMeasurable,
    integral_beta_half_half_eq_integral_measureT,
    Polynomial.Chebyshev.integral_measureT_eq_integral_cos]
  congr 1
  apply intervalIntegral.integral_congr
  intro θ _
  ring_nf

theorem betaMap_half_half_ae_pos :
    ∀ᵐ t ∂(betaMeasure (1 / 2 : ℝ) (1 / 2 : ℝ)).map
      (fun t : ℝ => t / 4), 0 < t := by
  rw [ae_map_iff (by fun_prop) measurableSet_Ioi]
  change ∀ᵐ t ∂volume.withDensity
    (betaPDF (1 / 2 : ℝ) (1 / 2 : ℝ)), 0 < t / 4
  have hmeas : Measurable (betaPDF (1 / 2 : ℝ) (1 / 2 : ℝ)) :=
    (measurable_betaPDFReal _ _).ennreal_ofReal
  rw [ae_withDensity_iff hmeas]
  filter_upwards [] with t ht
  by_contra hnot
  have htzero : t ≤ 0 := by
    have : t / 4 ≤ 0 := le_of_not_gt hnot
    linarith
  apply ht
  simp [betaPDF, betaPDFReal, not_lt_of_ge htzero]

instance betaMap_half_half_isProbabilityMeasure :
    IsProbabilityMeasure ((betaMeasure (1 / 2 : ℝ) (1 / 2 : ℝ)).map
      (fun t : ℝ => t / 4)) := by
  letI : IsProbabilityMeasure (betaMeasure (1 / 2 : ℝ) (1 / 2 : ℝ)) :=
    isProbabilityMeasureBeta (by norm_num) (by norm_num)
  exact Measure.isProbabilityMeasure_map (by fun_prop)

theorem arcsine_stieltjes_integrable {x : ℝ} (hx : 0 ≤ x) :
    Integrable (fun t : ℝ => x / (x + t))
      ((betaMeasure (1 / 2 : ℝ) (1 / 2 : ℝ)).map
        (fun t : ℝ => t / 4)) := by
  apply (integrable_const (1 : ℝ)).mono'
    ((by fun_prop : Measurable (fun t : ℝ => x / (x + t))).aestronglyMeasurable)
  filter_upwards [betaMap_half_half_ae_pos] with t ht
  have hden : 0 < x + t := by linarith
  have hnonneg : 0 ≤ x / (x + t) := div_nonneg hx hden.le
  simpa [norm_div, Real.norm_eq_abs, abs_of_nonneg hx, abs_of_pos hden] using
    ((div_le_one hden).2 (by linarith : x ≤ x + t))

theorem arcsine_integral_x_div_add {x : ℝ} (hx : 0 < x) :
    (∫ t, x / (x + t) ∂(betaMeasure (1 / 2 : ℝ) (1 / 2 : ℝ)).map
      (fun t : ℝ => t / 4)) =
        Real.sqrt (x / (x + 1 / 4)) := by
  rw [integral_betaMap_half_half_eq_integral_cos _ (by fun_prop)]
  have hrewrite :
      (∫ θ in (0 : ℝ)..Real.pi,
        x / (x + (Real.cos θ + 1) / 8)) =
          x * ∫ θ in (0 : ℝ)..Real.pi,
            ((x + 1 / 8) + (1 / 8) * Real.cos θ)⁻¹ := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro θ _
    change x / (x + (Real.cos θ + 1) / 8) =
      x * ((x + 1 / 8) + (1 / 8) * Real.cos θ)⁻¹
    rw [div_eq_mul_inv]
    congr 1
    ring
  rw [hrewrite,
    MetricCodes.Spherical.HigherHierarchy.ArcsineIntegral.integral_inv_add_mul_cos
      (x + 1 / 8) (1 / 8) (by
      norm_num [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 8)]
      linarith)]
  have hquad : (x + 1 / 8) ^ 2 - (1 / 8 : ℝ) ^ 2 =
      x * (x + 1 / 4) := by ring
  rw [hquad, Real.sqrt_mul hx.le, Real.sqrt_div hx.le]
  have hsx : Real.sqrt x ≠ 0 := (Real.sqrt_pos.mpr hx).ne'
  have hsy : Real.sqrt (x + 1 / 4) ≠ 0 :=
    (Real.sqrt_pos.mpr (by linarith)).ne'
  field_simp [Real.pi_pos.ne', hsx, hsy]
  nlinarith [Real.sq_sqrt hx.le]

theorem arcsine_integral_self_div_add {x : ℝ} (hx : 0 ≤ x) :
    (∫ t, t / (t + x) ∂(betaMeasure (1 / 2 : ℝ) (1 / 2 : ℝ)).map
      (fun t : ℝ => t / 4)) =
        1 - Real.sqrt (x / (x + 1 / 4)) := by
  by_cases hzero : x = 0
  · subst x
    calc
      (∫ t, t / (t + 0) ∂(betaMeasure (1 / 2 : ℝ)
        (1 / 2 : ℝ)).map (fun t : ℝ => t / 4)) =
          ∫ _t : ℝ, 1 ∂(betaMeasure (1 / 2 : ℝ)
            (1 / 2 : ℝ)).map (fun t : ℝ => t / 4) := by
            apply integral_congr_ae
            filter_upwards [betaMap_half_half_ae_pos] with t ht
            simp [ht.ne']
      _ = 1 - Real.sqrt (0 / (0 + 1 / 4)) := by norm_num
  · have hxpos : 0 < x := lt_of_le_of_ne hx (Ne.symm hzero)
    calc
      (∫ t, t / (t + x) ∂(betaMeasure (1 / 2 : ℝ)
        (1 / 2 : ℝ)).map (fun t : ℝ => t / 4)) =
          ∫ t, (1 - x / (x + t)) ∂(betaMeasure (1 / 2 : ℝ)
            (1 / 2 : ℝ)).map (fun t : ℝ => t / 4) := by
            apply integral_congr_ae
            filter_upwards [betaMap_half_half_ae_pos] with t ht
            have hden : x + t ≠ 0 := ne_of_gt (by linarith)
            field_simp
            ring
      _ = 1 - (∫ t, x / (x + t) ∂(betaMeasure (1 / 2 : ℝ)
            (1 / 2 : ℝ)).map (fun t : ℝ => t / 4)) := by
            rw [integral_sub (integrable_const _)
              (arcsine_stieltjes_integrable hx)]
            rw [integral_const]
            have hprob : IsProbabilityMeasure
                ((betaMeasure (1 / 2 : ℝ) (1 / 2 : ℝ)).map
                  (fun t : ℝ => t / 4)) :=
              betaMap_half_half_isProbabilityMeasure
            letI := hprob
            simp only [smul_eq_mul, mul_one, measureReal_def]
            rw [measure_univ]
            norm_num
      _ = 1 - Real.sqrt (x / (x + 1 / 4)) := by
            rw [arcsine_integral_x_div_add hxpos]

end ArcsineTransform

end

end HigherHierarchy

noncomputable section

open scoped BigOperators

namespace HigherHierarchyChebyshev

def poleAngle (N i : ℕ) : ℝ :=
  (((2 * i + 1 : ℕ) : ℝ) * Real.pi) / (2 * (N : ℝ))

def zeroAngle (N j : ℕ) : ℝ :=
  ((j : ℝ) * Real.pi) / (N : ℝ)

def pole (R : ℝ) (N i : ℕ) : ℝ :=
  R / 2 * (1 + Real.cos (poleAngle N i))

def zero (R : ℝ) (N j : ℕ) : ℝ :=
  R / 2 * (1 + Real.cos (zeroAngle N j))

def residue (N : ℕ) : ℝ := 1 / (N : ℝ)

def polePolynomial (R : ℝ) (N : ℕ) : Polynomial ℝ :=
  ∏ i ∈ Finset.range N, (Polynomial.X - Polynomial.C (pole R N i))

def inverseQuadratic (x : ℝ) : ℝ := (Real.sqrt (1 + 4 * x) - 1) / 2

def ambient (R : ℝ) (r : ℕ) (i : Fin (r + 1)) : ℝ :=
  inverseQuadratic (pole R (r + 1) i.val)

def stabilizer (R : ℝ) (r : ℕ) (i : Fin r) : ℝ :=
  inverseQuadratic (zero R (r + 1) (i.val + 1))

def affinePolynomial (R : ℝ) : Polynomial ℝ :=
  Polynomial.C (2 / R) * Polynomial.X + Polynomial.C (-1)

def shiftedChebyshev (R : ℝ) (N : ℕ) : Polynomial ℝ :=
  (Polynomial.Chebyshev.T ℝ (N : ℤ)).comp (affinePolynomial R)

theorem poleAngle_eq_midpoint {N : ℕ} (hN : 0 < N) (i : ℕ) :
    poleAngle N i = (((i : ℝ) + 1 / 2) * Real.pi) / (N : ℝ) := by
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  unfold poleAngle
  push_cast
  field_simp

theorem zeroAngle_nonneg (N j : ℕ) : 0 ≤ zeroAngle N j := by
  unfold zeroAngle
  positivity

theorem poleAngle_pos {N : ℕ} (hN : 0 < N) (i : ℕ) :
    0 < poleAngle N i := by
  rw [poleAngle_eq_midpoint hN]
  have hN' : 0 < (N : ℝ) := by exact_mod_cast hN
  positivity

theorem zeroAngle_le_pi {N j : ℕ} (hN : 0 < N) (hj : j ≤ N) :
    zeroAngle N j ≤ Real.pi := by
  have hN' : 0 < (N : ℝ) := by exact_mod_cast hN
  have hj' : (j : ℝ) ≤ (N : ℝ) := by exact_mod_cast hj
  unfold zeroAngle
  apply (div_le_iff₀ hN').2
  nlinarith [mul_le_mul_of_nonneg_right hj' Real.pi_pos.le]

theorem zeroAngle_lt_poleAngle {N i : ℕ} (hN : 0 < N) :
    zeroAngle N i < poleAngle N i := by
  have hN' : 0 < (N : ℝ) := by exact_mod_cast hN
  rw [poleAngle_eq_midpoint hN]
  unfold zeroAngle
  apply (div_lt_div_iff_of_pos_right hN').2
  exact mul_lt_mul_of_pos_right (by linarith) Real.pi_pos

theorem poleAngle_lt_succ_zeroAngle {N i : ℕ} (hN : 0 < N) :
    poleAngle N i < zeroAngle N (i + 1) := by
  have hN' : 0 < (N : ℝ) := by exact_mod_cast hN
  rw [poleAngle_eq_midpoint hN]
  unfold zeroAngle
  push_cast
  apply (div_lt_div_iff_of_pos_right hN').2
  exact mul_lt_mul_of_pos_right (by linarith) Real.pi_pos

theorem poleAngle_lt_pi {N i : ℕ} (hN : 0 < N) (hi : i < N) :
    poleAngle N i < Real.pi :=
  (poleAngle_lt_succ_zeroAngle hN).trans_le
    (zeroAngle_le_pi hN (Nat.succ_le_of_lt hi))

theorem strict_interlacing {R : ℝ} (hR : 0 < R)
    {N i : ℕ} (hN : 0 < N) (hi : i < N) :
    zero R N (i + 1) < pole R N i ∧ pole R N i < zero R N i := by
  have hscale : 0 < R / 2 := by positivity
  constructor
  · unfold pole zero
    apply mul_lt_mul_of_pos_left _ hscale
    gcongr
    exact Real.cos_lt_cos_of_nonneg_of_le_pi
      (poleAngle_pos hN i).le
      (zeroAngle_le_pi hN (Nat.succ_le_of_lt hi))
      (poleAngle_lt_succ_zeroAngle hN)
  · unfold pole zero
    apply mul_lt_mul_of_pos_left _ hscale
    gcongr
    exact Real.cos_lt_cos_of_nonneg_of_le_pi
      (zeroAngle_nonneg N i)
      (poleAngle_lt_pi hN hi).le
      (zeroAngle_lt_poleAngle hN)

theorem pole_pos {R : ℝ} (hR : 0 < R)
    {N i : ℕ} (hN : 0 < N) (hi : i < N) :
    0 < pole R N i := by
  have hcos : -1 < Real.cos (poleAngle N i) := by
    simpa using Real.cos_lt_cos_of_nonneg_of_le_pi
      (poleAngle_pos hN i).le (le_refl Real.pi) (poleAngle_lt_pi hN hi)
  unfold pole
  exact mul_pos (by positivity) (by linarith)

theorem zero_nonneg {R : ℝ} (hR : 0 ≤ R) (N j : ℕ) :
    0 ≤ zero R N j := by
  unfold zero
  exact mul_nonneg (by positivity)
    (by linarith [Real.neg_one_le_cos (zeroAngle N j)])

theorem inverseQuadratic_nonneg {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ inverseQuadratic x := by
  have hrad : 0 ≤ 1 + 4 * x := by linarith
  have hsqrt := Real.sqrt_nonneg (1 + 4 * x)
  have hsq := Real.sq_sqrt hrad
  unfold inverseQuadratic
  nlinarith

theorem quadraticCoordinate_inverseQuadratic {x : ℝ} (hx : 0 ≤ x) :
    MetricCodes.Spherical.HigherHierarchy.quadraticCoordinate
      (inverseQuadratic x) = x := by
  have hrad : 0 ≤ 1 + 4 * x := by linarith
  have hsq := Real.sq_sqrt hrad
  unfold MetricCodes.Spherical.HigherHierarchy.quadraticCoordinate
    inverseQuadratic
  nlinarith

theorem inverseQuadratic_strictMonoOn :
    StrictMonoOn inverseQuadratic (Set.Ici (0 : ℝ)) := by
  intro x hx y hy hxy
  change 0 ≤ x at hx
  change 0 ≤ y at hy
  by_contra hnot
  have hle : inverseQuadratic y ≤ inverseQuadratic x := le_of_not_gt hnot
  have hquad :=
    MetricCodes.Spherical.HigherHierarchy.quadraticCoordinate_strictMonoOn.monotoneOn
      (inverseQuadratic_nonneg hy) (inverseQuadratic_nonneg hx) hle
  rw [quadraticCoordinate_inverseQuadratic hy,
    quadraticCoordinate_inverseQuadratic hx] at hquad
  linarith

theorem ambient_stabilizer_interlacing {R : ℝ} (hR : 0 < R) (r : ℕ) :
    MetricCodes.Spherical.HigherHierarchy.Interlacing
      (ambient R r) (stabilizer R r) := by
  have hN : 0 < r + 1 := Nat.zero_lt_succ r
  constructor
  · exact inverseQuadratic_nonneg
      (pole_pos hR hN (Fin.last r).isLt).le
  · intro i
    have hi : i.val < r + 1 := Nat.lt_trans i.isLt (Nat.lt_succ_self r)
    have hinext : i.val + 1 < r + 1 := by omega
    have hleft := (strict_interlacing hR hN hi).1
    have hright := (strict_interlacing hR hN hinext).2
    constructor
    · exact inverseQuadratic_strictMonoOn
        (zero_nonneg hR.le (r + 1) (i.val + 1))
        (pole_pos hR hN hi).le hleft
    · exact inverseQuadratic_strictMonoOn
        (pole_pos hR hN hinext).le
        (zero_nonneg hR.le (r + 1) (i.val + 1)) hright

theorem quadraticCoordinate_ambient {R : ℝ} (hR : 0 < R)
    (r : ℕ) (i : Fin (r + 1)) :
    MetricCodes.Spherical.HigherHierarchy.quadraticCoordinate
      (ambient R r i) = pole R (r + 1) i.val := by
  unfold ambient
  exact quadraticCoordinate_inverseQuadratic
    (pole_pos hR (Nat.zero_lt_succ r) i.isLt).le

theorem quadraticCoordinate_stabilizer {R : ℝ} (hR : 0 < R)
    (r : ℕ) (i : Fin r) :
    MetricCodes.Spherical.HigherHierarchy.quadraticCoordinate
      (stabilizer R r i) = zero R (r + 1) (i.val + 1) := by
  unfold stabilizer
  exact quadraticCoordinate_inverseQuadratic
    (zero_nonneg hR.le (r + 1) (i.val + 1))

theorem polePolynomial_monic (R : ℝ) (N : ℕ) :
    (polePolynomial R N).Monic := by
  unfold polePolynomial
  exact Polynomial.monic_prod_of_monic _ _
    (fun i _hi => Polynomial.monic_X_sub_C (pole R N i))

theorem polePolynomial_natDegree (R : ℝ) (N : ℕ) :
    (polePolynomial R N).natDegree = N := by
  unfold polePolynomial
  simp

theorem polePolynomial_roots (R : ℝ) (N : ℕ) :
    (polePolynomial R N).roots =
      (Finset.range N).val.map (pole R N) := by
  unfold polePolynomial
  rw [Polynomial.roots_prod]
  · simp
  · exact (Polynomial.monic_prod_X_sub_C (pole R N) (Finset.range N)).ne_zero

theorem shiftedChebyshev_roots {R : ℝ} (hR : 0 < R) (N : ℕ) :
    (shiftedChebyshev R N).roots = (polePolynomial R N).roots := by
  have hR' : R ≠ 0 := hR.ne'
  have hscale : 2 / R ≠ (0 : ℝ) := div_ne_zero (by norm_num) hR'
  rw [polePolynomial_roots]
  unfold shiftedChebyshev affinePolynomial
  rw [Polynomial.roots_comp_C_mul_X_add_C _ _ _
    (isUnit_iff_ne_zero.mpr hscale)]
  rw [Polynomial.Chebyshev.roots_T_real]
  have hinj : Set.InjOn
      (fun k : ℕ => Real.cos ((2 * (k : ℝ) + 1) * Real.pi / (2 * (N : ℝ))))
      (Finset.range N : Set ℕ) := by
    exact (Finset.range N).nodup_map_iff_injOn.mp
      (Polynomial.Chebyshev.roots_T_real_nodup N)
  rw [Finset.image_val_of_injOn hinj, Multiset.map_map]
  apply Multiset.map_congr rfl
  intro i _hi
  simp only [Function.comp_apply, Ring.inverse_eq_inv]
  change (2 / R)⁻¹ *
      (Real.cos ((2 * (i : ℝ) + 1) * Real.pi / (2 * (N : ℝ))) - -1) =
    pole R N i
  unfold pole poleAngle
  push_cast
  field_simp
  ring

theorem shiftedChebyshev_splits {R : ℝ} (hR : 0 < R) (N : ℕ) :
    (shiftedChebyshev R N).Splits := by
  apply Polynomial.splits_iff_card_roots.mpr
  rw [shiftedChebyshev_roots hR N, polePolynomial_roots]
  have hscale : 2 / R ≠ (0 : ℝ) := div_ne_zero (by norm_num) hR.ne'
  unfold shiftedChebyshev affinePolynomial
  rw [Polynomial.natDegree_comp, Polynomial.Chebyshev.natDegree_T,
    Polynomial.natDegree_linear hscale]
  simp

theorem polePolynomial_splits (R : ℝ) (N : ℕ) :
    (polePolynomial R N).Splits := by
  unfold polePolynomial
  exact Polynomial.Splits.prod
    (fun i _hi => Polynomial.Splits.X_sub_C (pole R N i))

theorem shiftedChebyshev_eq_leadingCoeff_mul_polePolynomial
    {R : ℝ} (hR : 0 < R) (N : ℕ) :
    shiftedChebyshev R N =
      Polynomial.C (shiftedChebyshev R N).leadingCoeff * polePolynomial R N := by
  calc
    shiftedChebyshev R N =
        Polynomial.C (shiftedChebyshev R N).leadingCoeff *
          ((shiftedChebyshev R N).roots.map
            (fun x => Polynomial.X - Polynomial.C x)).prod :=
      (shiftedChebyshev_splits hR N).eq_prod_roots
    _ = Polynomial.C (shiftedChebyshev R N).leadingCoeff *
          ((polePolynomial R N).roots.map
            (fun x => Polynomial.X - Polynomial.C x)).prod := by
      rw [shiftedChebyshev_roots hR N]
    _ = Polynomial.C (shiftedChebyshev R N).leadingCoeff *
          polePolynomial R N := by
      exact congrArg
        (fun P : Polynomial ℝ =>
          Polynomial.C (shiftedChebyshev R N).leadingCoeff * P)
        ((polePolynomial_splits R N).eq_prod_roots_of_monic
          (polePolynomial_monic R N)).symm

theorem zeroAngle_pos {N j : ℕ} (hN : 0 < N) (hj : 0 < j) :
    0 < zeroAngle N j := by
  unfold zeroAngle
  positivity

theorem zeroAngle_lt_pi {N j : ℕ} (hN : 0 < N) (hj : j < N) :
    zeroAngle N j < Real.pi := by
  have hN' : 0 < (N : ℝ) := by exact_mod_cast hN
  have hj' : (j : ℝ) < (N : ℝ) := by exact_mod_cast hj
  unfold zeroAngle
  apply (div_lt_iff₀ hN').2
  nlinarith [mul_lt_mul_of_pos_right hj' Real.pi_pos]

theorem affinePolynomial_eval_zero {R : ℝ} (hR : 0 < R)
    (N j : ℕ) :
    (affinePolynomial R).eval (zero R N j) =
      Real.cos (zeroAngle N j) := by
  have hR' : R ≠ 0 := hR.ne'
  simp [affinePolynomial, zero]
  field_simp
  ring

theorem shiftedChebyshev_derivative_eval_zero {R : ℝ} (hR : 0 < R)
    {N j : ℕ} (hjpos : 0 < j) (hj : j < N) :
    (shiftedChebyshev R N).derivative.eval (zero R N j) = 0 := by
  have hN : 0 < N := hjpos.trans hj
  have hsine : 0 < Real.sin (zeroAngle N j) :=
    Real.sin_pos_of_pos_of_lt_pi (zeroAngle_pos hN hjpos)
      (zeroAngle_lt_pi hN hj)
  have hmul : (N : ℝ) * zeroAngle N j = (j : ℝ) * Real.pi := by
    unfold zeroAngle
    have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
    field_simp
  have hu := Polynomial.Chebyshev.U_real_cos
    (zeroAngle N j) ((N : ℤ) - 1)
  have harg : ((((N : ℤ) - 1 : ℤ) : ℝ) + 1) * zeroAngle N j =
      (j : ℝ) * Real.pi := by
    norm_num
    exact hmul
  rw [harg, Real.sin_nat_mul_pi] at hu
  have hU :
      (Polynomial.Chebyshev.U ℝ ((N : ℤ) - 1)).eval
        (Real.cos (zeroAngle N j)) = 0 :=
    (mul_eq_zero.mp hu).resolve_right hsine.ne'
  unfold shiftedChebyshev
  rw [Polynomial.derivative_comp, Polynomial.eval_mul, Polynomial.eval_comp,
    affinePolynomial_eval_zero hR]
  rw [Polynomial.Chebyshev.T_derivative_eq_U, Polynomial.eval_mul]
  simp [hU]

theorem shiftedChebyshev_leadingCoeff_ne_zero {R : ℝ} (hR : 0 < R)
    {N : ℕ} (hN : 0 < N) :
    (shiftedChebyshev R N).leadingCoeff ≠ 0 := by
  apply Polynomial.leadingCoeff_ne_zero.mpr
  intro hzero
  have hcard := (shiftedChebyshev_splits hR N).natDegree_eq_card_roots
  rw [shiftedChebyshev_roots hR N, polePolynomial_roots] at hcard
  simp at hcard
  simp [hzero] at hcard
  omega

theorem polePolynomial_derivative_eval_zero {R : ℝ} (hR : 0 < R)
    {N j : ℕ} (hjpos : 0 < j) (hj : j < N) :
    (polePolynomial R N).derivative.eval (zero R N j) = 0 := by
  have hN : 0 < N := hjpos.trans hj
  have heq := congrArg Polynomial.derivative
    (shiftedChebyshev_eq_leadingCoeff_mul_polePolynomial hR N)
  have hev := congrArg (Polynomial.eval (zero R N j)) heq
  simp only [Polynomial.derivative_mul, Polynomial.derivative_C,
    zero_mul, Polynomial.eval_mul, Polynomial.eval_C, zero_add] at hev
  rw [shiftedChebyshev_derivative_eval_zero hR hjpos hj] at hev
  exact (mul_eq_zero.mp hev.symm).resolve_left
    (shiftedChebyshev_leadingCoeff_ne_zero hR hN)

theorem zero_strictAnti {R : ℝ} (hR : 0 < R)
    {N i j : ℕ} (hN : 0 < N) (hj : j ≤ N) (hij : i < j) :
    zero R N j < zero R N i := by
  have hN' : 0 < (N : ℝ) := by exact_mod_cast hN
  have hij' : (i : ℝ) < (j : ℝ) := by exact_mod_cast hij
  have hangles : zeroAngle N i < zeroAngle N j := by
    unfold zeroAngle
    apply (div_lt_div_iff_of_pos_right hN').2
    exact mul_lt_mul_of_pos_right hij' Real.pi_pos
  unfold zero
  apply mul_lt_mul_of_pos_left _ (by positivity : 0 < R / 2)
  gcongr
  exact Real.cos_lt_cos_of_nonneg_of_le_pi
    (zeroAngle_nonneg N i) (zeroAngle_le_pi hN hj) hangles

def normalizedDerivative (R : ℝ) (r : ℕ) : Polynomial ℝ :=
  Polynomial.C ((r + 1 : ℕ) : ℝ)⁻¹ *
    (polePolynomial R (r + 1)).derivative

theorem normalizedDerivative_monic (R : ℝ) (r : ℕ) :
    (normalizedDerivative R r).Monic := by
  unfold normalizedDerivative
  apply Polynomial.monic_C_mul_of_mul_leadingCoeff_eq_one
  rw [Polynomial.leadingCoeff_derivative, polePolynomial_natDegree,
    (polePolynomial_monic R (r + 1)).leadingCoeff]
  have hN : (r : ℝ) + 1 ≠ 0 := by positivity
  simpa using inv_mul_cancel₀ hN

theorem normalizedDerivative_natDegree (R : ℝ) (r : ℕ) :
    (normalizedDerivative R r).natDegree = r := by
  unfold normalizedDerivative
  have hN : ((r + 1 : ℕ) : ℝ)⁻¹ ≠ 0 := by positivity
  rw [Polynomial.natDegree_C_mul hN, Polynomial.natDegree_derivative,
    polePolynomial_natDegree]
  omega

theorem zero_nodes_injective {R : ℝ} (hR : 0 < R) (r : ℕ) :
    Function.Injective (fun i : Fin r => zero R (r + 1) (i.val + 1)) := by
  have hanti : StrictAnti (fun i : Fin r => zero R (r + 1) (i.val + 1)) := by
    intro i j hij
    apply zero_strictAnti hR (Nat.zero_lt_succ r)
    · omega
    · have hval := Fin.mk_lt_mk.mp hij
      omega
  exact hanti.injective

theorem normalizedDerivative_eq_stabilizerPolynomial
    {R : ℝ} (hR : 0 < R) (r : ℕ) :
    normalizedDerivative R r =
      MetricCodes.Spherical.HigherHierarchy.stabilizerPolynomial
        (stabilizer R r) := by
  let P := normalizedDerivative R r
  let Q := MetricCodes.Spherical.HigherHierarchy.stabilizerPolynomial
    (stabilizer R r)
  have hP : Polynomial.IsMonicOfDegree P r :=
    ⟨normalizedDerivative_natDegree R r,
      normalizedDerivative_monic R r⟩
  have hQ : Polynomial.IsMonicOfDegree Q r :=
    ⟨MetricCodes.Spherical.HigherHierarchy.stabilizerPolynomial_natDegree
        (stabilizer R r),
      MetricCodes.Spherical.HigherHierarchy.stabilizerPolynomial_monic
        (stabilizer R r)⟩
  by_cases hr : r = 0
  · subst r
    exact (Polynomial.isMonicOfDegree_zero_iff.mp hP).trans
      (Polynomial.isMonicOfDegree_zero_iff.mp hQ).symm
  · have hdeg : (P - Q).natDegree < r := hP.natDegree_sub_lt hr hQ
    have hzero : P - Q = 0 := by
      apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero
        (P - Q) (zero_nodes_injective hR r)
      · intro i
        rw [Polynomial.eval_sub]
        have hPi : P.eval (zero R (r + 1) (i.val + 1)) = 0 := by
          dsimp [P, normalizedDerivative]
          rw [Polynomial.eval_mul, Polynomial.eval_C]
          rw [polePolynomial_derivative_eval_zero hR (by omega)
            (by omega)]
          ring
        rw [hPi]
        have hQi : Q.eval (zero R (r + 1) (i.val + 1)) = 0 := by
          unfold Q MetricCodes.Spherical.HigherHierarchy.stabilizerPolynomial
          rw [Polynomial.eval_prod]
          apply Finset.prod_eq_zero (Finset.mem_univ i)
          simp [quadraticCoordinate_stabilizer hR r i]
        rw [hQi]
        ring
      · simpa using hdeg
    exact sub_eq_zero.mp hzero

theorem polePolynomial_eq_fin_prod (R : ℝ) (r : ℕ) :
    polePolynomial R (r + 1) =
      ∏ i : Fin (r + 1),
        (Polynomial.X - Polynomial.C (pole R (r + 1) i.val)) := by
  unfold polePolynomial
  exact (Fin.prod_univ_eq_prod_range
    (fun i => Polynomial.X - Polynomial.C (pole R (r + 1) i))
    (r + 1)).symm

theorem polePolynomial_derivative_eval_pole
    (R : ℝ) (r : ℕ) (ℓ : Fin (r + 1)) :
    (polePolynomial R (r + 1)).derivative.eval
        (pole R (r + 1) ℓ.val) =
      ∏ m : Fin r,
        (pole R (r + 1) ℓ.val -
          pole R (r + 1) (ℓ.succAbove m).val) := by
  rw [polePolynomial_eq_fin_prod,
    Fin.prod_univ_succAbove
      (fun i : Fin (r + 1) =>
        Polynomial.X - Polynomial.C (pole R (r + 1) i.val)) ℓ]
  simp [Polynomial.derivative_mul, Polynomial.eval_prod]

theorem polePolynomial_derivative_eval_pole_eq_lagrangeDenominator
    {R : ℝ} (hR : 0 < R) (r : ℕ) (ℓ : Fin (r + 1)) :
    (polePolynomial R (r + 1)).derivative.eval
        (pole R (r + 1) ℓ.val) =
      MetricCodes.Spherical.HigherHierarchy.lagrangeDenominator
        (ambient R r) ℓ := by
  rw [polePolynomial_derivative_eval_pole]
  unfold MetricCodes.Spherical.HigherHierarchy.lagrangeDenominator
  apply Finset.prod_congr rfl
  intro m _hm
  rw [quadraticCoordinate_ambient hR r ℓ,
    quadraticCoordinate_ambient hR r (ℓ.succAbove m)]

theorem lagrangeWeight_eq_residue {R : ℝ} (hR : 0 < R)
    (r : ℕ) (ℓ : Fin (r + 1)) :
    MetricCodes.Spherical.HigherHierarchy.lagrangeWeight
      (ambient R r) (stabilizer R r) ℓ = residue (r + 1) := by
  have hden := (ambient_stabilizer_interlacing hR r).lagrangeDenominator_ne_zero ℓ
  have heq := congrArg (Polynomial.eval (pole R (r + 1) ℓ.val))
    (normalizedDerivative_eq_stabilizerPolynomial hR r)
  simp only [normalizedDerivative, Polynomial.eval_mul,
    Polynomial.eval_C] at heq
  rw [polePolynomial_derivative_eval_pole_eq_lagrangeDenominator
    hR r ℓ] at heq
  have hnum :
      MetricCodes.Spherical.HigherHierarchy.lagrangeNumerator
        (ambient R r) (stabilizer R r) ℓ =
      MetricCodes.Spherical.HigherHierarchy.lagrangeDenominator
        (ambient R r) ℓ / ((r + 1 : ℕ) : ℝ) := by
    rw [← MetricCodes.Spherical.HigherHierarchy.stabilizerPolynomial_eval]
    rw [quadraticCoordinate_ambient hR r ℓ]
    rw [← heq]
    ring
  unfold MetricCodes.Spherical.HigherHierarchy.lagrangeWeight residue
  rw [hnum]
  field_simp

theorem Gamma_eq_average_spectralAtom {R : ℝ} (hR : 0 < R)
    (r : ℕ) :
    MetricCodes.Spherical.HigherHierarchy.Gamma
      (ambient R r) (stabilizer R r) =
      (∑ ℓ : Fin (r + 1),
        MetricCodes.Spherical.HigherHierarchy.spectralAtom
          (ambient R r ℓ)) / ((r + 1 : ℕ) : ℝ) := by
  unfold MetricCodes.Spherical.HigherHierarchy.Gamma
  simp_rw [lagrangeWeight_eq_residue hR r]
  unfold residue
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _hi
  ring

theorem spectralAtom_inverseQuadratic {x : ℝ} (hx : 0 ≤ x) :
    MetricCodes.Spherical.HigherHierarchy.spectralAtom
      (inverseQuadratic x) =
      Real.sqrt x / Real.sqrt (1 + 4 * x) := by
  unfold MetricCodes.Spherical.HigherHierarchy.spectralAtom
  rw [quadraticCoordinate_inverseQuadratic hx]
  unfold inverseQuadratic
  ring

theorem spectralAtom_inverseQuadratic_half {x : ℝ} (hx : 0 ≤ x) :
    MetricCodes.Spherical.HigherHierarchy.spectralAtom
      (inverseQuadratic x) =
      (1 / 2 : ℝ) * Real.sqrt (x / (x + 1 / 4)) := by
  rw [spectralAtom_inverseQuadratic hx, Real.sqrt_div hx]
  have hrad : 1 + 4 * x = 4 * (x + 1 / 4) := by ring
  rw [hrad, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]
  norm_num
  ring

end HigherHierarchyChebyshev

end

end Spherical

end MetricCodes

set_option autoImplicit false

namespace MetricCodes

namespace Spherical

noncomputable section

open MeasureTheory ProbabilityTheory Real
open scoped ENNReal

namespace HigherHierarchy.Entropy

def endpoint : ℝ := 1 / 4

def arcsineMeasure : Measure ℝ :=
  (betaMeasure (1 / 2) (1 / 2)).map (fun t : ℝ => t / 4)

def comparisonMeasure : Measure ℝ :=
  (betaMeasure 1 (1 / 2)).map (fun t : ℝ => t / 4)

def comparisonLebesgueDensity (t : ℝ) : ℝ≥0∞ :=
  if 0 < t ∧ t < (1 / 4 : ℝ) then
    ENNReal.ofReal (1 / Real.sqrt (1 / 4 - t))
  else
    0

theorem comparisonLebesgueDensity_measurable :
    Measurable comparisonLebesgueDensity := by
  unfold comparisonLebesgueDensity
  apply Measurable.ite
    ((measurableSet_lt measurable_const measurable_id).inter
      (measurableSet_lt measurable_id measurable_const))
  · fun_prop
  · fun_prop

instance arcsineMeasure_isProbabilityMeasure : IsProbabilityMeasure arcsineMeasure := by
  letI : IsProbabilityMeasure (betaMeasure (1 / 2) (1 / 2)) :=
    isProbabilityMeasureBeta (by norm_num) (by norm_num)
  unfold arcsineMeasure
  exact Measure.isProbabilityMeasure_map (by fun_prop)

instance comparisonMeasure_isProbabilityMeasure : IsProbabilityMeasure comparisonMeasure := by
  letI : IsProbabilityMeasure (betaMeasure 1 (1 / 2)) :=
    isProbabilityMeasureBeta (by norm_num) (by norm_num)
  unfold comparisonMeasure
  exact Measure.isProbabilityMeasure_map (by fun_prop)

theorem comparisonMeasure_eq_volume_withDensity :
    comparisonMeasure = volume.withDensity comparisonLebesgueDensity := by
  let w : ℝ → ℝ≥0∞ := fun t => betaPDF 1 (1 / 2 : ℝ) (4 * t)
  have hw : Measurable w := by
    exact ((measurable_betaPDFReal 1 (1 / 2)).ennreal_ofReal).comp
      (by fun_prop)
  have hscale : volume.map (fun t : ℝ => t / 4) =
      ENNReal.ofReal 4 • (volume : Measure ℝ) := by
    convert Real.map_volume_mul_right
      (show (4 : ℝ)⁻¹ ≠ 0 by norm_num) using 1
    · congr 1
    · norm_num
  have hbeta : betaPDF 1 (1 / 2 : ℝ) =
      w ∘ (fun t : ℝ => t / 4) := by
    funext t
    dsimp [w, Function.comp_apply]
    congr 1
    ring
  have hdensity : (ENNReal.ofReal 4) • w = comparisonLebesgueDensity := by
    funext t
    simp only [Pi.smul_apply, smul_eq_mul]
    by_cases ht : 0 < t ∧ t < (1 / 4 : ℝ)
    · have ht₀ : 0 < 4 * t := mul_pos (by norm_num) ht.1
      have ht₁ : 4 * t < 1 := by nlinarith [ht.2]
      unfold comparisonLebesgueDensity
      rw [if_pos ht]
      dsimp [w]
      rw [betaPDF_of_pos_lt_one ht₀ ht₁,
        MetricCodes.Spherical.HigherHierarchy.Arcsine.beta_one_half_eq_two]
      have hremaining : 0 < 1 / 4 - t := by linarith [ht.2]
      have hradical : 1 - 4 * t = 4 * (1 / 4 - t) := by ring
      have hsqrt : Real.sqrt (1 - 4 * t) =
          2 * Real.sqrt (1 / 4 - t) := by
        rw [hradical, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]
        norm_num
      have hpow : (1 - 4 * t) ^ ((1 / 2 : ℝ) - 1) =
          (Real.sqrt (1 - 4 * t))⁻¹ := by
        convert Real.rpow_neg (by linarith [ht₁] : 0 ≤ 1 - 4 * t)
          (1 / 2 : ℝ) using 1 <;> norm_num [Real.sqrt_eq_rpow]
      have hsqrt_ne : Real.sqrt (1 / 4 - t) ≠ 0 :=
        (Real.sqrt_pos.mpr hremaining).ne'
      rw [hpow, hsqrt]
      norm_num
      let v : ℝ≥0∞ := ENNReal.ofReal ((Real.sqrt (1 / 4 - t))⁻¹)
      change (4 : ℝ≥0∞) *
        (ENNReal.ofReal (1 / 2 : ℝ) *
          (v * ENNReal.ofReal (1 / 2 : ℝ))) = v
      calc
        (4 : ℝ≥0∞) *
            (ENNReal.ofReal (1 / 2 : ℝ) *
              (v * ENNReal.ofReal (1 / 2 : ℝ))) =
            (4 * ENNReal.ofReal (1 / 2 : ℝ) *
              ENNReal.ofReal (1 / 2 : ℝ)) * v := by ac_rfl
        _ = _ := by
          have hhalf : ENNReal.ofReal (1 / 2 : ℝ) = (2 : ℝ≥0∞)⁻¹ := by
            rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2)]
            norm_num
          rw [hhalf]
          have hcancel : (2 : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ = 1 :=
            ENNReal.mul_inv_cancel (by norm_num) (by norm_num)
          rw [show (4 : ℝ≥0∞) = 2 * 2 by norm_num]
          calc
            (2 * 2 : ℝ≥0∞) * 2⁻¹ * 2⁻¹ * v =
                ((2 * 2⁻¹) * (2 * 2⁻¹)) * v := by ac_rfl
            _ = v := by rw [hcancel]; simp
    · have hnot : ¬ (0 < 4 * t ∧ 4 * t < 1) := by
        intro h
        apply ht
        constructor
        · nlinarith [h.1]
        · nlinarith [h.2]
      change ENNReal.ofReal 4 * betaPDF 1 (1 / 2 : ℝ) (4 * t) =
        comparisonLebesgueDensity t
      rw [comparisonLebesgueDensity, if_neg ht, betaPDF, betaPDFReal,
        if_neg hnot]
      simp
  unfold comparisonMeasure betaMeasure
  rw [hbeta,
    MetricCodes.Spherical.HigherHierarchy.Arcsine.map_withDensity_comp
      (by fun_prop) hw,
    hscale, withDensity_smul_measure,
    ← withDensity_smul (ENNReal.ofReal 4) hw, hdensity]

theorem comparisonMeasure_integral_eq_intervalIntegral (f : ℝ → ℝ) :
    (∫ t, f t ∂comparisonMeasure) =
      ∫ t in (0 : ℝ)..(1 / 4 : ℝ),
        f t / Real.sqrt (1 / 4 - t) := by
  rw [comparisonMeasure_eq_volume_withDensity,
    integral_withDensity_eq_integral_toReal_smul
      comparisonLebesgueDensity_measurable (by
        filter_upwards [] with t
        unfold comparisonLebesgueDensity
        split_ifs <;> simp),
    intervalIntegral.integral_of_le (by norm_num),
    integral_Ioc_eq_integral_Ioo, ← integral_indicator measurableSet_Ioo]
  apply integral_congr_ae
  filter_upwards [] with t
  by_cases ht : t ∈ Set.Ioo (0 : ℝ) (1 / 4)
  · have ht' : 0 < t ∧ t < (1 / 4 : ℝ) := ht
    change (comparisonLebesgueDensity t).toReal * f t =
      (Set.Ioo (0 : ℝ) (1 / 4)).indicator
        (fun t => f t / Real.sqrt (1 / 4 - t)) t
    rw [comparisonLebesgueDensity, if_pos ht', Set.indicator_of_mem ht,
      ENNReal.toReal_ofReal (by positivity)]
    ring
  · have ht' : ¬ (0 < t ∧ t < (1 / 4 : ℝ)) := by simpa using ht
    change (comparisonLebesgueDensity t).toReal * f t =
      (Set.Ioo (0 : ℝ) (1 / 4)).indicator
        (fun t => f t / Real.sqrt (1 / 4 - t)) t
    rw [comparisonLebesgueDensity, if_neg ht',
      Set.indicator_of_notMem ht]
    simp

theorem comparison_logMoment :
    (∫ t, Real.log t ∂comparisonMeasure) = -2 := by
  rw [comparisonMeasure_integral_eq_intervalIntegral]
  exact MetricCodes.Spherical.HigherHierarchy.Arcsine.comparisonDensity_log_intervalIntegral

theorem comparison_logAtom_integral {a : ℝ} (ha : 0 ≤ a) :
    (∫ t, Real.log ((t + a * (1 + a)) / t) ∂comparisonMeasure) =
      2 * ((1 + a) * Real.log (1 + a) - a * Real.log a) := by
  rw [comparisonMeasure_integral_eq_intervalIntegral]
  exact
    MetricCodes.Spherical.HigherHierarchy.Arcsine.comparisonDensity_logAtom_intervalIntegral ha

theorem betaMeasure_ae_mem_Ioo {α β : ℝ} :
    ∀ᵐ x ∂(betaMeasure α β), x ∈ Set.Ioo (0 : ℝ) 1 := by
  change ∀ᵐ x ∂(volume.withDensity (betaPDF α β)), x ∈ Set.Ioo (0 : ℝ) 1
  have hmeas : Measurable (betaPDF α β) :=
    (measurable_betaPDFReal α β).ennreal_ofReal
  rw [ae_withDensity_iff hmeas]
  filter_upwards [] with x hx
  by_contra h
  have h' : ¬ (0 < x ∧ x < 1) := by simpa using h
  exact hx (by simp [betaPDF, betaPDFReal, h'])

theorem betaMeasure_absolutelyContinuous_betaMeasure
    {α β γ δ : ℝ} (hγ : 0 < γ) (hδ : 0 < δ) :
    betaMeasure α β ≪ betaMeasure γ δ := by
  intro s hs
  change (volume.withDensity (betaPDF γ δ)) s = 0 at hs
  change (volume.withDensity (betaPDF α β)) s = 0
  have hmeas₁ : Measurable (betaPDF α β) :=
    (measurable_betaPDFReal α β).ennreal_ofReal
  have hmeas₂ : Measurable (betaPDF γ δ) :=
    (measurable_betaPDFReal γ δ).ennreal_ofReal
  rw [withDensity_apply_eq_zero hmeas₂] at hs
  rw [withDensity_apply_eq_zero hmeas₁]
  apply measure_mono_null _ hs
  rintro x ⟨hx, hxs⟩
  refine ⟨?_, hxs⟩
  have hsupport : 0 < x ∧ x < 1 := by
    by_contra h
    exact hx (by simp [betaPDF, betaPDFReal, h])
  have hpos := betaPDFReal_pos hsupport.1 hsupport.2 hγ hδ
  intro hzero
  have hnonpos := ENNReal.ofReal_eq_zero.mp hzero
  exact (not_le_of_gt hpos) hnonpos

theorem comparisonMeasure_absolutelyContinuous_arcsineMeasure :
    comparisonMeasure ≪ arcsineMeasure := by
  have hbeta : betaMeasure 1 (1 / 2) ≪ betaMeasure (1 / 2) (1 / 2) :=
    betaMeasure_absolutelyContinuous_betaMeasure
      (by norm_num) (by norm_num)
  have hscale : MeasurableEmbedding (fun t : ℝ => t / 4) := by
    convert measurableEmbedding_mulRight₀
      (show (4 : ℝ)⁻¹ ≠ 0 by norm_num) using 1
    ext t
    simp [div_eq_mul_inv]
  exact hscale.absolutelyContinuous_map hbeta

theorem comparisonMeasure_eq_withDensity :
    comparisonMeasure = arcsineMeasure.withDensity
      (fun t => ENNReal.ofReal (Real.pi * Real.sqrt t)) := by
  simpa [comparisonMeasure, arcsineMeasure] using
    MetricCodes.Spherical.HigherHierarchy.Arcsine.betaMap_one_half_eq_withDensity

theorem comparisonMeasure_rnDeriv_arcsineMeasure :
    comparisonMeasure.rnDeriv arcsineMeasure =ᵐ[arcsineMeasure]
      fun t => ENNReal.ofReal (Real.pi * Real.sqrt t) := by
  rw [comparisonMeasure_eq_withDensity]
  exact Measure.rnDeriv_withDensity arcsineMeasure (by fun_prop)

theorem comparisonMeasure_ae_mem_Ioo :
    ∀ᵐ t ∂comparisonMeasure, t ∈ Set.Ioo (0 : ℝ) endpoint := by
  unfold comparisonMeasure endpoint
  change ∀ᵐ t ∂(betaMeasure 1 (1 / 2)).map (fun t : ℝ => t / 4),
    0 < t ∧ t < (1 / 4 : ℝ)
  rw [ae_map_iff (by fun_prop) measurableSet_Ioo]
  filter_upwards [betaMeasure_ae_mem_Ioo] with t ht
  constructor <;> nlinarith [ht.1, ht.2]

theorem arcsineMeasure_ae_mem_Ioo :
    ∀ᵐ t ∂arcsineMeasure, t ∈ Set.Ioo (0 : ℝ) endpoint := by
  unfold arcsineMeasure endpoint
  change ∀ᵐ t ∂(betaMeasure (1 / 2) (1 / 2)).map (fun t : ℝ => t / 4),
    0 < t ∧ t < (1 / 4 : ℝ)
  rw [ae_map_iff (by fun_prop) measurableSet_Ioo]
  filter_upwards [betaMeasure_ae_mem_Ioo] with t ht
  constructor <;> nlinarith [ht.1, ht.2]

theorem comparison_logLikelihood_of_density
    (hdensity : comparisonMeasure.rnDeriv arcsineMeasure =ᵐ[arcsineMeasure]
      fun t => ENNReal.ofReal (Real.pi * Real.sqrt t)) :
    llr comparisonMeasure arcsineMeasure =ᵐ[comparisonMeasure]
      fun t => Real.log Real.pi + Real.log t / 2 := by
  have hdensity' := comparisonMeasure_absolutelyContinuous_arcsineMeasure.ae_le hdensity
  filter_upwards [hdensity', comparisonMeasure_ae_mem_Ioo] with t ht htpos
  unfold llr
  rw [ht, ENNReal.toReal_ofReal (mul_nonneg Real.pi_pos.le (Real.sqrt_nonneg _)),
    Real.log_mul Real.pi_pos.ne' (Real.sqrt_pos.mpr htpos.1).ne',
    Real.log_sqrt htpos.1.le]

theorem comparison_logLikelihood_integrable_of_density
    (hdensity : comparisonMeasure.rnDeriv arcsineMeasure =ᵐ[arcsineMeasure]
      fun t => ENNReal.ofReal (Real.pi * Real.sqrt t))
    (hlog : Integrable (fun t : ℝ => Real.log t) comparisonMeasure) :
    Integrable (llr comparisonMeasure arcsineMeasure) comparisonMeasure := by
  rw [integrable_congr (comparison_logLikelihood_of_density hdensity)]
  exact (integrable_const _).add (hlog.div_const 2)

theorem comparison_logLikelihood_integrable
    (hlog : Integrable (fun t : ℝ => Real.log t) comparisonMeasure) :
    Integrable (llr comparisonMeasure arcsineMeasure) comparisonMeasure :=
  comparison_logLikelihood_integrable_of_density
    comparisonMeasure_rnDeriv_arcsineMeasure hlog

theorem comparison_relativeEntropy_eq_log_pi_sub_one_of_density
    (hdensity : comparisonMeasure.rnDeriv arcsineMeasure =ᵐ[arcsineMeasure]
      fun t => ENNReal.ofReal (Real.pi * Real.sqrt t))
    (hlog : Integrable (fun t : ℝ => Real.log t) comparisonMeasure)
    (hmoment : (∫ t, Real.log t ∂comparisonMeasure) = -2) :
    (InformationTheory.klDiv comparisonMeasure arcsineMeasure).toReal =
      Real.log Real.pi - 1 := by
  rw [InformationTheory.toReal_klDiv_of_measure_eq
    comparisonMeasure_absolutelyContinuous_arcsineMeasure (by simp)]
  rw [integral_congr_ae (comparison_logLikelihood_of_density hdensity)]
  rw [integral_add (integrable_const _) (hlog.div_const 2),
    integral_const, probReal_univ, one_smul, integral_div, hmoment]
  ring

theorem comparison_relativeEntropy_eq_log_pi_sub_one
    (hlog : Integrable (fun t : ℝ => Real.log t) comparisonMeasure)
    (hmoment : (∫ t, Real.log t ∂comparisonMeasure) = -2) :
    (InformationTheory.klDiv comparisonMeasure arcsineMeasure).toReal =
      Real.log Real.pi - 1 :=
  comparison_relativeEntropy_eq_log_pi_sub_one_of_density
    comparisonMeasure_rnDeriv_arcsineMeasure hlog hmoment

theorem comparison_log_integrable_of_logMoment
    (hmoment : (∫ t, Real.log t ∂comparisonMeasure) = -2) :
    Integrable (fun t : ℝ => Real.log t) comparisonMeasure := by
  by_contra h
  have hzero := integral_undef h
  rw [hmoment] at hzero
  norm_num at hzero

def phaseNormalizer (K : ℝ → ℝ) : ℝ :=
  ∫ t, Real.exp (-K t) ∂arcsineMeasure

def phaseTilt (K : ℝ → ℝ) : Measure ℝ :=
  arcsineMeasure.tilted (fun t => -K t)

theorem phaseNormalizer_pos {K : ℝ → ℝ}
    (hK : Integrable (fun t => Real.exp (-K t)) arcsineMeasure) :
    0 < phaseNormalizer K := by
  exact integral_exp_pos hK

theorem toReal_klDiv_tilted_eq {α : Type*} [MeasurableSpace α]
    (μ ν : Measure α) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {f : α → ℝ} (hμν : μ ≪ ν)
    (hfμ : Integrable f μ)
    (hfν : Integrable (fun x => Real.exp (f x)) ν)
    (hllr : Integrable (llr μ ν) μ) :
    (InformationTheory.klDiv μ (ν.tilted f)).toReal =
      (InformationTheory.klDiv μ ν).toReal - ∫ x, f x ∂μ +
        Real.log (∫ x, Real.exp (f x) ∂ν) := by
  letI : IsProbabilityMeasure (ν.tilted f) := isProbabilityMeasure_tilted hfν
  have hac : μ ≪ ν.tilted f :=
    hμν.trans (absolutelyContinuous_tilted hfν)
  rw [InformationTheory.toReal_klDiv_of_measure_eq hac (by simp),
    InformationTheory.toReal_klDiv_of_measure_eq hμν (by simp)]
  exact integral_llr_tilted_right hμν hfμ hfν hllr

theorem phase_relativeEntropy_eq_base_add_phase {K : ℝ → ℝ}
    (hac : comparisonMeasure ≪ arcsineMeasure)
    (hphase : Integrable K comparisonMeasure)
    (htilt : Integrable (fun t => Real.exp (-K t)) arcsineMeasure)
    (hllr : Integrable (llr comparisonMeasure arcsineMeasure) comparisonMeasure) :
    (InformationTheory.klDiv comparisonMeasure (phaseTilt K)).toReal =
      (InformationTheory.klDiv comparisonMeasure arcsineMeasure).toReal +
        (∫ t, K t ∂comparisonMeasure) + Real.log (phaseNormalizer K) := by
  have h := toReal_klDiv_tilted_eq comparisonMeasure arcsineMeasure
    hac hphase.neg htilt hllr
  change (InformationTheory.klDiv comparisonMeasure (phaseTilt K)).toReal =
    (InformationTheory.klDiv comparisonMeasure arcsineMeasure).toReal -
      (∫ x, -K x ∂comparisonMeasure) +
        Real.log (∫ x, Real.exp (-K x) ∂arcsineMeasure) at h
  rw [integral_neg] at h
  simpa [phaseNormalizer] using h

def packingObjective (Γ Φ : ℝ) : ℝ :=
  (1 / 2 : ℝ) * Real.logb 2 (2 / (1 - 2 * Γ)) - Φ

def limitingPackingExponent : ℝ := CohnElkies.criticalBinaryExponent

theorem limitingPackingExponent_sub_packingObjective_eq
    {Γ Φ Z : ℝ} (hZ : 0 < Z) (hΓ : Z = 1 - 2 * Γ) :
    limitingPackingExponent - packingObjective Γ Φ =
      (Real.log Real.pi - 1 + 2 * Real.log 2 * Φ + Real.log Z) /
        (2 * Real.log 2) := by
  have htwo : (2 : ℝ) ≠ 0 := by norm_num
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  have hlog : Real.log (2 : ℝ) ≠ 0 :=
    (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne'
  have hcritical :
      Real.log (2 * Real.pi / Real.exp 1) =
        Real.log 2 + Real.log Real.pi - 1 := by
    rw [Real.log_div (mul_ne_zero htwo hpi) (Real.exp_pos 1).ne',
      Real.log_mul htwo hpi, Real.log_exp]
  have hscale : Real.log (2 / Z) = Real.log 2 - Real.log Z := by
    rw [Real.log_div htwo hZ.ne']
  unfold limitingPackingExponent packingObjective
  rw [CohnElkies.criticalBinaryExponent_eq_log_div, ← hΓ, Real.logb, hcritical,
    hscale]
  field_simp
  ring

theorem packingExponent_deficit_eq_relativeEntropy {Γ Φ : ℝ} {K : ℝ → ℝ}
    (hac : comparisonMeasure ≪ arcsineMeasure)
    (hphase : Integrable K comparisonMeasure)
    (htilt : Integrable (fun t => Real.exp (-K t)) arcsineMeasure)
    (hllr : Integrable (llr comparisonMeasure arcsineMeasure) comparisonMeasure)
    (hbase : (InformationTheory.klDiv comparisonMeasure arcsineMeasure).toReal =
      Real.log Real.pi - 1)
    (hnormalizer : phaseNormalizer K = 1 - 2 * Γ)
    (hphaseMoment : (∫ t, K t ∂comparisonMeasure) =
      2 * Real.log 2 * Φ) :
    limitingPackingExponent - packingObjective Γ Φ =
      (InformationTheory.klDiv comparisonMeasure (phaseTilt K)).toReal /
        (2 * Real.log 2) := by
  have hpositive := phaseNormalizer_pos htilt
  rw [limitingPackingExponent_sub_packingObjective_eq hpositive hnormalizer]
  rw [phase_relativeEntropy_eq_base_add_phase hac hphase htilt hllr,
    hbase, hphaseMoment]

theorem packingExponent_deficit_eq_relativeEntropy_of_logMoment
    {Γ Φ : ℝ} {K : ℝ → ℝ}
    (hlogMoment : (∫ t, Real.log t ∂comparisonMeasure) = -2)
    (hphase : Integrable K comparisonMeasure)
    (htilt : Integrable (fun t => Real.exp (-K t)) arcsineMeasure)
    (hnormalizer : phaseNormalizer K = 1 - 2 * Γ)
    (hphaseMoment : (∫ t, K t ∂comparisonMeasure) =
      2 * Real.log 2 * Φ) :
    limitingPackingExponent - packingObjective Γ Φ =
      (InformationTheory.klDiv comparisonMeasure (phaseTilt K)).toReal /
        (2 * Real.log 2) := by
  have hlog := comparison_log_integrable_of_logMoment hlogMoment
  exact packingExponent_deficit_eq_relativeEntropy
    comparisonMeasure_absolutelyContinuous_arcsineMeasure hphase htilt
    (comparison_logLikelihood_integrable hlog)
    (comparison_relativeEntropy_eq_log_pi_sub_one hlog hlogMoment)
    hnormalizer hphaseMoment

theorem packingObjective_le_limitingPackingExponent_of_logMoment
    {Γ Φ : ℝ} {K : ℝ → ℝ}
    (hlogMoment : (∫ t, Real.log t ∂comparisonMeasure) = -2)
    (hphase : Integrable K comparisonMeasure)
    (htilt : Integrable (fun t => Real.exp (-K t)) arcsineMeasure)
    (hnormalizer : phaseNormalizer K = 1 - 2 * Γ)
    (hphaseMoment : (∫ t, K t ∂comparisonMeasure) =
      2 * Real.log 2 * Φ) :
    packingObjective Γ Φ ≤ limitingPackingExponent := by
  have hgap := packingExponent_deficit_eq_relativeEntropy_of_logMoment
    hlogMoment hphase htilt hnormalizer hphaseMoment
  have hden : 0 < 2 * Real.log (2 : ℝ) := by
    exact mul_pos (by norm_num) (Real.log_pos (by norm_num))
  have hnonneg :
      0 ≤ (InformationTheory.klDiv comparisonMeasure (phaseTilt K)).toReal /
        (2 * Real.log 2) :=
    div_nonneg ENNReal.toReal_nonneg hden.le
  linarith

end HigherHierarchy.Entropy

end

noncomputable section

open Filter
open scoped Topology BigOperators Interval

namespace HigherHierarchyChebyshev.Asymptotic

def radiusNormalizer (R : ℝ) : ℝ :=
  (2 / Real.pi) * Real.arcsin (1 / Real.sqrt (4 * R + 1))

def radiusGamma (R : ℝ) : ℝ :=
  (1 - radiusNormalizer R) / 2

def radiusEntropy (R : ℝ) : ℝ :=
  MetricCodes.sphericalEntropy (inverseQuadratic R) / 2

def radiusPackingObjective (R : ℝ) : ℝ :=
  MetricCodes.Spherical.HigherHierarchy.Entropy.packingObjective
    (radiusGamma R) (radiusEntropy R)

theorem radiusNormalizer_pos {R : ℝ} (hR : 0 ≤ R) :
    0 < radiusNormalizer R := by
  unfold radiusNormalizer
  apply mul_pos (div_pos (by norm_num) Real.pi_pos)
  exact Real.arcsin_pos.mpr
    (div_pos (by norm_num) (Real.sqrt_pos.mpr (by nlinarith)))

theorem one_sub_two_mul_radiusGamma (R : ℝ) :
    1 - 2 * radiusGamma R = radiusNormalizer R := by
  unfold radiusGamma
  ring

theorem tendsto_inverseQuadratic_atTop :
    Tendsto inverseQuadratic atTop atTop := by
  unfold inverseQuadratic
  have hlinear : Tendsto (fun R : ℝ => 1 + 4 * R) atTop atTop := by
    exact tendsto_atTop_add_const_left atTop 1
      (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 4))
  have hroot : Tendsto (fun R : ℝ => Real.sqrt (1 + 4 * R)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp hlinear
  have hsub : Tendsto (fun R : ℝ => Real.sqrt (1 + 4 * R) + (-1))
      atTop atTop := tendsto_atTop_add_const_right atTop (-1) hroot
  simpa [sub_eq_add_neg] using
    hsub.atTop_div_const (by norm_num : (0 : ℝ) < 2)

theorem tendsto_arcsin_div_self_nhdsGT_zero :
    Tendsto (fun x : ℝ => Real.arcsin x / x)
      (𝓝[>] 0) (𝓝 1) := by
  have hderiv : HasDerivAt Real.arcsin 1 0 := by
    convert Real.hasDerivAt_arcsin (by norm_num : (0 : ℝ) ≠ -1)
      (by norm_num : (0 : ℝ) ≠ 1) using 1; norm_num
  simpa [smul_eq_mul, div_eq_mul_inv, mul_comm] using
    hderiv.tendsto_slope_zero_right

theorem inverseQuadratic_quadraticCoordinate {a : ℝ} (ha : 0 ≤ a) :
    inverseQuadratic (a * (1 + a)) = a := by
  unfold inverseQuadratic
  have hsquare : 1 + 4 * (a * (1 + a)) = (1 + 2 * a) ^ 2 := by
    ring
  rw [hsquare, Real.sqrt_sq (by linarith)]
  ring

theorem radiusNormalizer_quadraticCoordinate {a : ℝ} (ha : 0 ≤ a) :
    radiusNormalizer (a * (1 + a)) =
      (2 / Real.pi) * Real.arcsin (1 / (1 + 2 * a)) := by
  unfold radiusNormalizer
  have hsquare : 4 * (a * (1 + a)) + 1 = (1 + 2 * a) ^ 2 := by
    ring
  rw [hsquare, Real.sqrt_sq (by linarith)]

theorem log_two_mul_sphericalEntropy {a : ℝ} (ha : 0 < a) :
    Real.log 2 * MetricCodes.sphericalEntropy a =
      Real.log (1 + a) + a * Real.log (1 + 1 / a) := by
  rw [MetricCodes.sphericalEntropy_eq_log_add ha]
  have hlog : Real.log (2 : ℝ) ≠ 0 :=
    (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne'
  have hratio : (1 + a) / a = 1 + 1 / a := by
    field_simp
    ring
  unfold Real.logb
  rw [hratio]
  field_simp

def degreePackingObjective (a : ℝ) : ℝ :=
  (Real.log Real.pi + Real.log ((1 + 2 * a) / (1 + a)) -
      a * Real.log (1 + 1 / a) -
      Real.log (Real.arcsin (1 / (1 + 2 * a)) /
        (1 / (1 + 2 * a)))) /
    (2 * Real.log 2)

theorem radiusPackingObjective_quadraticCoordinate {a : ℝ} (ha : 0 < a) :
    radiusPackingObjective (a * (1 + a)) = degreePackingObjective a := by
  have ha' : 0 ≤ a := ha.le
  have hden : 0 < 1 + 2 * a := by linarith
  have hx : 0 < 1 / (1 + 2 * a) := by positivity
  have harcsin : 0 < Real.arcsin (1 / (1 + 2 * a)) :=
    Real.arcsin_pos.mpr hx
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  have hxne : 1 / (1 + 2 * a) ≠ 0 := hx.ne'
  have hlogratio :
      Real.log (1 + 2 * a) - Real.log (1 + a) =
        Real.log ((1 + 2 * a) / (1 + a)) := by
    rw [Real.log_div (by linarith : 1 + 2 * a ≠ 0)
      (by linarith : 1 + a ≠ 0)]
  have harcsin_factor :
      Real.arcsin (1 / (1 + 2 * a)) =
        (1 / (1 + 2 * a)) *
          (Real.arcsin (1 / (1 + 2 * a)) / (1 / (1 + 2 * a))) := by
    field_simp
  have hratio_pos :
      0 < Real.arcsin (1 / (1 + 2 * a)) / (1 / (1 + 2 * a)) :=
    div_pos harcsin hx
  have hlogarcsin :
      Real.log (Real.arcsin (1 / (1 + 2 * a))) =
        -Real.log (1 + 2 * a) +
          Real.log (Real.arcsin (1 / (1 + 2 * a)) /
            (1 / (1 + 2 * a))) := by
    nth_rewrite 1 [harcsin_factor]
    rw [Real.log_mul hxne hratio_pos.ne']
    simp [one_div, Real.log_inv]
  unfold radiusPackingObjective
    MetricCodes.Spherical.HigherHierarchy.Entropy.packingObjective
  rw [one_sub_two_mul_radiusGamma,
    radiusNormalizer_quadraticCoordinate ha',
    radiusEntropy, inverseQuadratic_quadraticCoordinate ha']
  have hdivision :
      2 / ((2 / Real.pi) * Real.arcsin (1 / (1 + 2 * a))) =
        Real.pi / Real.arcsin (1 / (1 + 2 * a)) := by
    field_simp
  rw [hdivision, Real.logb,
    Real.log_div hpi harcsin.ne', hlogarcsin]
  unfold degreePackingObjective
  rw [← hlogratio]
  have hlog : Real.log (2 : ℝ) ≠ 0 :=
    (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne'
  have hentropy :
      MetricCodes.sphericalEntropy a =
        (Real.log (1 + a) + a * Real.log (1 + 1 / a)) / Real.log 2 := by
    apply (eq_div_iff hlog).mpr
    nlinarith [log_two_mul_sphericalEntropy ha]
  rw [hentropy]
  ring

theorem tendsto_inverse_double_degree_nhdsGT_zero :
    Tendsto (fun a : ℝ => 1 / (1 + 2 * a)) atTop (𝓝[>] 0) := by
  have hlinear : Tendsto (fun a : ℝ => 1 + 2 * a) atTop atTop :=
    tendsto_atTop_add_const_left atTop 1
      (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 2))
  have hzero : Tendsto (fun a : ℝ => 1 / (1 + 2 * a)) atTop (𝓝 0) := by
    convert tendsto_inv_atTop_zero.comp hlinear using 1
    ext a
    simp [one_div]
  rw [tendsto_nhdsWithin_iff]
  refine ⟨hzero, ?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with a ha
  change 0 < 1 / (1 + 2 * a)
  positivity

theorem tendsto_log_arcsin_correction :
    Tendsto (fun a : ℝ =>
      Real.log (Real.arcsin (1 / (1 + 2 * a)) /
        (1 / (1 + 2 * a)))) atTop (𝓝 0) := by
  have hratio := tendsto_arcsin_div_self_nhdsGT_zero.comp
    tendsto_inverse_double_degree_nhdsGT_zero
  convert (Real.continuousAt_log (by norm_num : (1 : ℝ) ≠ 0)).tendsto.comp
    hratio using 1
  · ext a
    rfl
  · norm_num

theorem tendsto_degree_ratio :
    Tendsto (fun a : ℝ => (1 + 2 * a) / (1 + a)) atTop (𝓝 2) := by
  have hinv : Tendsto (fun a : ℝ => a⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero
  have hratio :
      Tendsto (fun a : ℝ => (a⁻¹ + 2) / (a⁻¹ + 1)) atTop (𝓝 2) := by
    convert (hinv.add_const 2).div (hinv.add_const 1)
      (by norm_num : (0 : ℝ) + 1 ≠ 0) using 1
    · ext a
      rfl
    · norm_num
  apply hratio.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with a ha
  field_simp

theorem tendsto_degreePackingObjective :
    Tendsto degreePackingObjective atTop
      (𝓝 CohnElkies.criticalBinaryExponent) := by
  have hlogratio :
      Tendsto (fun a : ℝ => Real.log ((1 + 2 * a) / (1 + a)))
        atTop (𝓝 (Real.log 2)) :=
    (Real.continuousAt_log (by norm_num : (2 : ℝ) ≠ 0)).tendsto.comp
      tendsto_degree_ratio
  have hentropy :
      Tendsto (fun a : ℝ => a * Real.log (1 + 1 / a)) atTop (𝓝 1) :=
    Real.tendsto_mul_log_one_add_div_atTop 1
  have hconstant : Tendsto (fun _ : ℝ => Real.log Real.pi) atTop
      (𝓝 (Real.log Real.pi)) := tendsto_const_nhds
  have hlimit :
      Tendsto (fun a : ℝ =>
        (Real.log Real.pi + Real.log ((1 + 2 * a) / (1 + a)) -
          a * Real.log (1 + 1 / a) -
          Real.log (Real.arcsin (1 / (1 + 2 * a)) /
            (1 / (1 + 2 * a)))) / (2 * Real.log 2)) atTop
        (𝓝 ((Real.log Real.pi + Real.log 2 - 1 - 0) /
          (2 * Real.log 2))) :=
    (((hconstant.add hlogratio).sub hentropy).sub
      tendsto_log_arcsin_correction).div_const (2 * Real.log 2)
  have hcritical :
      (Real.log Real.pi + Real.log 2 - 1 - 0) /
          (2 * Real.log 2) = CohnElkies.criticalBinaryExponent := by
    rw [CohnElkies.criticalBinaryExponent_eq_log_div,
      Real.log_div (mul_ne_zero (by norm_num : (2 : ℝ) ≠ 0)
        Real.pi_pos.ne') (Real.exp_pos 1).ne',
      Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) Real.pi_pos.ne',
      Real.log_exp]
    ring
  change Tendsto (fun a : ℝ =>
    (Real.log Real.pi + Real.log ((1 + 2 * a) / (1 + a)) -
      a * Real.log (1 + 1 / a) -
      Real.log (Real.arcsin (1 / (1 + 2 * a)) /
        (1 / (1 + 2 * a)))) / (2 * Real.log 2)) atTop
      (𝓝 CohnElkies.criticalBinaryExponent)
  rw [← hcritical]
  exact hlimit

theorem tendsto_radiusPackingObjective :
    Tendsto radiusPackingObjective atTop
      (𝓝 CohnElkies.criticalBinaryExponent) := by
  have hlimit := tendsto_degreePackingObjective.comp
    tendsto_inverseQuadratic_atTop
  apply hlimit.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
  have hdegree : 0 < inverseQuadratic R := by
    have hsquare := quadraticCoordinate_inverseQuadratic hR.le
    have hnonneg := inverseQuadratic_nonneg hR.le
    by_contra hnot
    have hzero : inverseQuadratic R = 0 := le_antisymm (le_of_not_gt hnot) hnonneg
    simp [hzero, MetricCodes.Spherical.HigherHierarchy.quadraticCoordinate] at hsquare
    linarith
  have hquadratic := quadraticCoordinate_inverseQuadratic hR.le
  unfold MetricCodes.Spherical.HigherHierarchy.quadraticCoordinate at hquadratic
  change degreePackingObjective (inverseQuadratic R) = radiusPackingObjective R
  symm
  calc
    radiusPackingObjective R =
        radiusPackingObjective
          (inverseQuadratic R * (1 + inverseQuadratic R)) := by rw [hquadratic]
    _ = degreePackingObjective (inverseQuadratic R) :=
      radiusPackingObjective_quadraticCoordinate hdegree

def midpointAverage (f : ℝ → ℝ) (N : ℕ) : ℝ :=
  (∑ i ∈ Finset.range N, f (((i : ℝ) + 1 / 2) / N)) / N

theorem midpointAverage_integral_error_le
    {f : ℝ → ℝ} (hf : AntitoneOn f (Set.Icc (0 : ℝ) 1))
    {N : ℕ} (hN : 0 < N) :
    |midpointAverage f N - ∫ x in (0 : ℝ)..1, f x| ≤
      (f 0 - f 1) / N := by
  have hN' : 0 < (N : ℝ) := by exact_mod_cast hN
  have hscaled :
      AntitoneOn (fun x : ℝ => f (x / (N : ℝ)))
        (Set.Icc (0 : ℝ) (N : ℝ)) := by
    intro x hx y hy hxy
    apply hf
    · exact ⟨div_nonneg hx.1 hN'.le, (div_le_one hN').mpr hx.2⟩
    · exact ⟨div_nonneg hy.1 hN'.le, (div_le_one hN').mpr hy.2⟩
    · exact (div_le_div_iff_of_pos_right hN').mpr hxy
  have hleft_raw := AntitoneOn.integral_le_sum (a := N) (x₀ := (0 : ℝ))
    (f := fun x : ℝ => f (x / (N : ℝ))) (by simpa using hscaled)
  have hright_raw := AntitoneOn.sum_le_integral (a := N) (x₀ := (0 : ℝ))
    (f := fun x : ℝ => f (x / (N : ℝ))) (by simpa using hscaled)
  have hintegral :
      (∫ x in (0 : ℝ)..(N : ℝ), f (x / (N : ℝ))) =
        (N : ℝ) * ∫ x in (0 : ℝ)..1, f x := by
    rw [intervalIntegral.integral_comp_div f hN'.ne']
    simp [hN'.ne', smul_eq_mul]
  have hleft :
      (N : ℝ) * (∫ x in (0 : ℝ)..1, f x) ≤
        ∑ i ∈ Finset.range N, f ((i : ℝ) / N) := by
    simpa [hintegral] using hleft_raw
  have hright :
      (∑ i ∈ Finset.range N, f (((i : ℝ) + 1) / N)) ≤
        (N : ℝ) * (∫ x in (0 : ℝ)..1, f x) := by
    simpa [hintegral, Nat.cast_add, Nat.cast_one] using hright_raw
  have hmid_left :
      (∑ i ∈ Finset.range N, f (((i : ℝ) + 1 / 2) / N)) ≤
        ∑ i ∈ Finset.range N, f ((i : ℝ) / N) := by
    apply Finset.sum_le_sum
    intro i hi
    have hi' : i < N := Finset.mem_range.mp hi
    apply hf
    · constructor
      · positivity
      · apply (div_le_one hN').mpr
        exact_mod_cast (Nat.le_of_lt hi')
    · constructor
      · positivity
      · apply (div_le_one hN').mpr
        have hicast : (i : ℝ) + 1 ≤ N := by exact_mod_cast Nat.succ_le_of_lt hi'
        linarith
    · exact (div_le_div_iff_of_pos_right hN').mpr (by linarith)
  have hmid_right :
      (∑ i ∈ Finset.range N, f (((i : ℝ) + 1) / N)) ≤
        ∑ i ∈ Finset.range N, f (((i : ℝ) + 1 / 2) / N) := by
    apply Finset.sum_le_sum
    intro i hi
    have hi' : i < N := Finset.mem_range.mp hi
    apply hf
    · constructor
      · positivity
      · apply (div_le_one hN').mpr
        have hicast : (i : ℝ) + 1 ≤ N := by exact_mod_cast Nat.succ_le_of_lt hi'
        linarith
    · constructor
      · positivity
      · apply (div_le_one hN').mpr
        exact_mod_cast Nat.succ_le_of_lt hi'
    · exact (div_le_div_iff_of_pos_right hN').mpr (by linarith)
  have hgap :
      (∑ i ∈ Finset.range N, f ((i : ℝ) / N)) -
        (∑ i ∈ Finset.range N, f (((i : ℝ) + 1) / N)) = f 0 - f 1 := by
    rw [← Finset.sum_sub_distrib]
    have htel := Finset.sum_range_sub' (fun i : ℕ => f ((i : ℝ) / N)) N
    simpa [Nat.cast_add, Nat.cast_one, hN'.ne'] using htel
  unfold midpointAverage
  apply abs_le.mpr
  have hrewrite :
      (∑ i ∈ Finset.range N, f (((i : ℝ) + 1 / 2) / N)) / N -
          (∫ x in (0 : ℝ)..1, f x) =
        ((∑ i ∈ Finset.range N, f (((i : ℝ) + 1 / 2) / N)) -
          (N : ℝ) * (∫ x in (0 : ℝ)..1, f x)) / N := by
    rw [sub_div, mul_div_cancel_left₀ _ hN'.ne']
  constructor
  · rw [hrewrite, ← neg_div]
    apply (div_le_div_iff_of_pos_right hN').mpr
    nlinarith
  · rw [hrewrite]
    apply (div_le_div_iff_of_pos_right hN').mpr
    nlinarith

theorem tendsto_midpointAverage_integral
    {f : ℝ → ℝ} (hf : AntitoneOn f (Set.Icc (0 : ℝ) 1)) :
    Tendsto (midpointAverage f) atTop (𝓝 (∫ x in (0 : ℝ)..1, f x)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simp only [Real.norm_eq_abs]
  refine squeeze_zero' (g := fun N : ℕ => (f 0 - f 1) / N)
    (Eventually.of_forall fun _ => abs_nonneg _) ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
    exact midpointAverage_integral_error_le hf hN
  · exact (tendsto_const_div_atTop_nhds_zero_nat (f 0 - f 1))

end HigherHierarchyChebyshev.Asymptotic

end

noncomputable section

open Filter Set
open scoped Topology BigOperators

namespace HigherHierarchy.MidpointQuadrature

def midpointCorrection (f : ℝ → ℝ) (N : ℕ) : ℝ :=
  ∑ i ∈ Finset.range N,
    (f (((i : ℝ) + 1 / 2) / N) -
      (f ((i : ℝ) / N) + f (((i : ℝ) + 1) / N)) / 2)

def midpointEndpointDifference (f : ℝ → ℝ) (N : ℕ) : ℝ :=
  (∑ i ∈ Finset.range N, f (((i : ℝ) + 1 / 2) / N)) -
    ∑ i ∈ Finset.range (N - 1), f (((i : ℝ) + 1) / N)

theorem midpoint_error_eq_derivative_difference
    {f g : ℝ → ℝ} {x y : ℝ} (hxy : x < y)
    (hf : ContinuousOn f (Set.Icc x y))
    (hderiv : ∀ z ∈ Set.Ioo x y, HasDerivAt f (g z) z) :
    ∃ u ∈ Set.Ioo x ((x + y) / 2),
      ∃ v ∈ Set.Ioo ((x + y) / 2) y,
        f ((x + y) / 2) - (f x + f y) / 2 =
          ((y - x) / 4) * (g u - g v) := by
  let m : ℝ := (x + y) / 2
  have hxm : x < m := by dsimp [m]; linarith
  have hmy : m < y := by dsimp [m]; linarith
  obtain ⟨u, hu, hfu⟩ := exists_hasDerivAt_eq_slope f g hxm
    (hf.mono (by intro z hz; exact ⟨hz.1, hz.2.trans hmy.le⟩))
    (by
      intro z hz
      exact hderiv z ⟨hz.1, hz.2.trans hmy⟩)
  obtain ⟨v, hv, hfv⟩ := exists_hasDerivAt_eq_slope f g hmy
    (hf.mono (by intro z hz; exact ⟨hxm.le.trans hz.1, hz.2⟩))
    (by
      intro z hz
      exact hderiv z ⟨hxm.trans hz.1, hz.2⟩)
  refine ⟨u, hu, v, hv, ?_⟩
  have hleft := (eq_div_iff (sub_ne_zero.mpr hxm.ne')).mp hfu
  have hright := (eq_div_iff (sub_ne_zero.mpr hmy.ne')).mp hfv
  dsimp [m] at hleft hright ⊢
  nlinarith

theorem midpointCorrection_abs_lt_of_uniform_derivative
    {f g : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc 0 1))
    (hderiv : ∀ x ∈ Set.Ioo 0 1, HasDerivAt f (g x) x)
    {ε δ : ℝ} (hε : 0 < ε)
    (huniform : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      ∀ y ∈ Set.Icc (0 : ℝ) 1,
        dist x y < δ → dist (g x) (g y) < ε)
    {N : ℕ} (hN : 0 < N) (hmesh : 1 / (N : ℝ) < δ) :
    |midpointCorrection f N| < ε := by
  have hN' : 0 < (N : ℝ) := by exact_mod_cast hN
  have hterm : ∀ i ∈ Finset.range N,
      |f (((i : ℝ) + 1 / 2) / N) -
        (f ((i : ℝ) / N) + f (((i : ℝ) + 1) / N)) / 2| <
          ε / (4 * N) := by
    intro i hi
    have hi' : i < N := Finset.mem_range.mp hi
    have hi_cast : (i : ℝ) < N := by exact_mod_cast hi'
    let x : ℝ := (i : ℝ) / N
    let y : ℝ := ((i : ℝ) + 1) / N
    have hx0 : 0 ≤ x := by dsimp [x]; positivity
    have hy1 : y ≤ 1 := by
      dsimp [y]
      apply (div_le_one hN').mpr
      have hi_succ : i + 1 ≤ N := Nat.succ_le_of_lt hi'
      exact_mod_cast hi_succ
    have hxy : x < y := by
      dsimp [x, y]
      exact (div_lt_div_iff_of_pos_right hN').mpr (by linarith)
    have hsub : Set.Icc x y ⊆ Set.Icc (0 : ℝ) 1 := by
      intro z hz
      exact ⟨hx0.trans hz.1, hz.2.trans hy1⟩
    obtain ⟨u, hu, v, hv, heq⟩ :=
      midpoint_error_eq_derivative_difference hxy (hf.mono hsub)
        (by
          intro z hz
          exact hderiv z ⟨lt_of_le_of_lt hx0 hz.1,
            lt_of_lt_of_le hz.2 hy1⟩)
    have huI : u ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨hx0.trans hu.1.le, ((hu.2.trans hv.1).trans hv.2).le.trans hy1⟩
    have hvI : v ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨hx0.trans ((hu.1.trans hu.2).trans hv.1).le, hv.2.le.trans hy1⟩
    have huv : u < v := hu.2.trans hv.1
    have hwidth : y - x = 1 / (N : ℝ) := by
      dsimp [x, y]
      ring
    have hdist : dist u v < δ := by
      rw [Real.dist_eq, abs_of_nonpos (by linarith : u - v ≤ 0)]
      have hdiff : v - u < y - x := by linarith [hu.1, hv.2]
      rw [hwidth] at hdiff
      linarith
    have hderivdiff : |g u - g v| < ε := by
      simpa [Real.dist_eq] using huniform u huI v hvI hdist
    have hmid : (x + y) / 2 = ((i : ℝ) + 1 / 2) / N := by
      dsimp [x, y]
      ring
    rw [← hmid, heq, abs_mul, abs_of_pos (by linarith : 0 < (y - x) / 4)]
    calc
      ((y - x) / 4) * |g u - g v| < ((y - x) / 4) * ε :=
        mul_lt_mul_of_pos_left hderivdiff (by linarith)
      _ = ε / (4 * N) := by rw [hwidth]; ring
  have hsum :
      (∑ i ∈ Finset.range N,
        |f (((i : ℝ) + 1 / 2) / N) -
          (f ((i : ℝ) / N) + f (((i : ℝ) + 1) / N)) / 2|) <
        ε / 4 := by
    have hstrict := Finset.sum_lt_sum_of_nonempty
      (Finset.nonempty_range_iff.mpr hN.ne') hterm
    calc
      (∑ i ∈ Finset.range N,
        |f (((i : ℝ) + 1 / 2) / N) -
          (f ((i : ℝ) / N) + f (((i : ℝ) + 1) / N)) / 2|) <
        ∑ _i ∈ Finset.range N, ε / (4 * N) := hstrict
      _ = ε / 4 := by
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        field_simp
  calc
    |midpointCorrection f N| ≤
        ∑ i ∈ Finset.range N,
          |f (((i : ℝ) + 1 / 2) / N) -
            (f ((i : ℝ) / N) + f (((i : ℝ) + 1) / N)) / 2| := by
      exact Finset.abs_sum_le_sum_abs _ _
    _ < ε / 4 := hsum
    _ < ε := by linarith

theorem tendsto_midpointCorrection_zero
    {f g : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc 0 1))
    (hg : ContinuousOn g (Set.Icc 0 1))
    (hderiv : ∀ x ∈ Set.Ioo 0 1, HasDerivAt f (g x) x) :
    Tendsto (midpointCorrection f) atTop (𝓝 0) := by
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨δ, hδ, huniform⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hg) ε hε
  have hevent : ∀ᶠ N : ℕ in atTop, 1 / (N : ℝ) < δ :=
    (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).eventually
      (gt_mem_nhds hδ)
  obtain ⟨N₀, hN₀⟩ := hevent.exists_forall_of_atTop
  refine ⟨max N₀ 1, ?_⟩
  intro N hN
  have hpositive : 0 < N := by omega
  have hmesh : 1 / (N : ℝ) < δ := hN₀ N (by omega)
  rw [Real.dist_eq, sub_zero]
  exact midpointCorrection_abs_lt_of_uniform_derivative
    hf hderiv hε huniform hpositive hmesh

theorem midpointEndpointDifference_eq_correction_add
    (f : ℝ → ℝ) {N : ℕ} (hN : 0 < N) :
    midpointEndpointDifference f N =
      midpointCorrection f N + (f 0 + f 1) / 2 := by
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have hpred : N - 1 + 1 = N := Nat.sub_add_cancel hN
  have hshift : ∀ k : ℕ,
      (∑ i ∈ Finset.range (k + 1), f ((i : ℝ) / N)) =
        f 0 + ∑ i ∈ Finset.range k, f (((i : ℝ) + 1) / N) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]
      simp [Nat.cast_add, Nat.cast_one, add_assoc]
  have hleft :
      (∑ i ∈ Finset.range N, f ((i : ℝ) / N)) =
        f 0 + ∑ i ∈ Finset.range (N - 1), f (((i : ℝ) + 1) / N) := by
    simpa [hpred] using hshift (N - 1)
  have hright :
      (∑ i ∈ Finset.range N, f (((i : ℝ) + 1) / N)) =
        (∑ i ∈ Finset.range (N - 1), f (((i : ℝ) + 1) / N)) + f 1 := by
    have hcast : ((N - 1 : ℕ) : ℝ) + 1 = (N : ℝ) := by
      exact_mod_cast hpred
    have hsum := Finset.sum_range_succ
      (fun i : ℕ => f (((i : ℝ) + 1) / N)) (N - 1)
    simpa [hpred, Nat.cast_add, Nat.cast_one, hcast, hN'] using hsum
  unfold midpointEndpointDifference midpointCorrection
  rw [Finset.sum_sub_distrib]
  have hsplit :
      (∑ i ∈ Finset.range N,
        (f ((i : ℝ) / N) + f (((i : ℝ) + 1) / N)) / 2) =
        ((∑ i ∈ Finset.range N, f ((i : ℝ) / N)) +
          (∑ i ∈ Finset.range N, f (((i : ℝ) + 1) / N))) / 2 := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_div]
  rw [hsplit, hleft, hright]
  ring

theorem tendsto_midpointEndpointDifference
    {f g : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc 0 1))
    (hg : ContinuousOn g (Set.Icc 0 1))
    (hderiv : ∀ x ∈ Set.Ioo 0 1, HasDerivAt f (g x) x) :
    Tendsto (midpointEndpointDifference f) atTop
      (𝓝 ((f 0 + f 1) / 2)) := by
  have hsum := (tendsto_midpointCorrection_zero hf hg hderiv).add_const
    ((f 0 + f 1) / 2)
  rw [zero_add] at hsum
  refine hsum.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
  exact (midpointEndpointDifference_eq_correction_add f hN).symm

end HigherHierarchy.MidpointQuadrature

end

noncomputable section

open Filter
open MetricCodes.Spherical.HigherHierarchy.MidpointQuadrature
open scoped BigOperators Topology Interval

namespace HigherHierarchyChebyshev.Asymptotic

private def angularCos (t : ℝ) : ℝ := Real.cos (Real.pi * t / 2)

private def angularSin (t : ℝ) : ℝ := Real.sin (Real.pi * t / 2)

private def angularCoordinate (R t : ℝ) : ℝ := R * angularCos t ^ 2

private def angularDegree (R t : ℝ) : ℝ := inverseQuadratic (angularCoordinate R t)

private def angularScale (R t : ℝ) : ℝ :=
  2 * R / (Real.sqrt (1 + 4 * angularCoordinate R t) + 1)

private def angularEntropy (R t : ℝ) : ℝ :=
  MetricCodes.sphericalEntropy (angularDegree R t)

private def angularEntropyDerivative (R t : ℝ) : ℝ :=
  -(R * Real.pi * angularSin t) /
    (Real.sqrt (1 + 4 * angularCoordinate R t) * Real.log 2) *
      (angularCos t * Real.log (1 + angularDegree R t) -
        angularCos t * Real.log (angularScale R t) -
        2 * (angularCos t * Real.log (angularCos t)))

private theorem angularCoordinate_nonneg {R : ℝ} (hR : 0 ≤ R) (t : ℝ) :
    0 ≤ angularCoordinate R t := by
  unfold angularCoordinate
  positivity

private theorem angularScale_pos {R : ℝ} (hR : 0 < R) (t : ℝ) :
    0 < angularScale R t := by
  unfold angularScale
  positivity

private theorem angularDegree_nonneg {R : ℝ} (hR : 0 ≤ R) (t : ℝ) :
    0 ≤ angularDegree R t :=
  inverseQuadratic_nonneg (angularCoordinate_nonneg hR t)

private theorem angularDegree_eq_scale {R : ℝ} (hR : 0 < R) (t : ℝ) :
    angularDegree R t = angularCos t ^ 2 * angularScale R t := by
  have hsquare :
      Real.sqrt (1 + 4 * R * angularCos t ^ 2) ^ 2 =
        1 + 4 * R * angularCos t ^ 2 := by
    apply Real.sq_sqrt
    positivity
  unfold angularDegree inverseQuadratic angularScale angularCoordinate
  field_simp
  nlinarith

private theorem angularCos_pos {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    0 < angularCos t := by
  unfold angularCos
  apply Real.cos_pos_of_mem_Ioo
  constructor
  · nlinarith [Real.pi_pos, mul_pos Real.pi_pos ht.1]
  · nlinarith [Real.pi_pos, mul_lt_mul_of_pos_left ht.2 Real.pi_pos]

private theorem angularDegree_pos {R t : ℝ} (hR : 0 < R)
    (ht : t ∈ Set.Ioo (0 : ℝ) 1) : 0 < angularDegree R t := by
  rw [angularDegree_eq_scale hR t]
  exact mul_pos (sq_pos_of_pos (angularCos_pos ht)) (angularScale_pos hR t)

private theorem hasDerivAt_inverseQuadratic {x : ℝ} (hx : 0 ≤ x) :
    HasDerivAt inverseQuadratic
      (1 / Real.sqrt (1 + 4 * x)) x := by
  have hrad : 0 < 1 + 4 * x := by linarith
  have hinner : HasDerivAt (fun y : ℝ => 1 + 4 * y) 4 x := by
    convert (hasDerivAt_const x 1).add ((hasDerivAt_id x).const_mul 4)
      using 1 <;> first | rfl | ring
  have hsqrt := hinner.sqrt hrad.ne'
  have hresult := (hsqrt.sub_const 1).div_const 2
  unfold inverseQuadratic
  convert hresult using 1 <;> first | rfl | ring

private theorem hasDerivAt_angularCos (t : ℝ) :
    HasDerivAt angularCos (-angularSin t * (Real.pi / 2)) t := by
  unfold angularCos angularSin
  convert (Real.hasDerivAt_cos (Real.pi * t / 2)).comp t
    (((hasDerivAt_id t).const_mul Real.pi).div_const 2) using 1 <;>
      first | rfl | ring

private theorem hasDerivAt_angularCoordinate (R t : ℝ) :
    HasDerivAt (angularCoordinate R)
      (-(R * Real.pi * angularCos t * angularSin t)) t := by
  unfold angularCoordinate
  convert ((hasDerivAt_angularCos t).pow 2).const_mul R using 1 <;>
    first | rfl | ring

private theorem hasDerivAt_angularDegree {R : ℝ} (hR : 0 ≤ R) (t : ℝ) :
    HasDerivAt (angularDegree R)
      (-(R * Real.pi * angularCos t * angularSin t) /
        Real.sqrt (1 + 4 * angularCoordinate R t)) t := by
  unfold angularDegree
  convert (hasDerivAt_inverseQuadratic (angularCoordinate_nonneg hR t)).comp t
    (hasDerivAt_angularCoordinate R t) using 1 <;>
      first | rfl | ring

private theorem hasDerivAt_angularEntropy {R t : ℝ} (hR : 0 < R)
    (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (angularEntropy R) (angularEntropyDerivative R t) t := by
  have hdegree := angularDegree_pos hR ht
  have hscale := angularScale_pos hR t
  have hcos := angularCos_pos ht
  have hlog : Real.log (2 : ℝ) ≠ 0 :=
    (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne'
  have hderiv :=
    (MetricCodes.Spherical.hasDerivAt_sphericalEntropy hdegree).comp t
      (hasDerivAt_angularDegree hR.le t)
  have hlogdegree :
      Real.log (angularDegree R t) =
        2 * Real.log (angularCos t) + Real.log (angularScale R t) := by
    rw [angularDegree_eq_scale hR t,
      Real.log_mul (pow_ne_zero 2 hcos.ne') hscale.ne', Real.log_pow]
    norm_num
  have hscalar : angularEntropyDerivative R t =
      Real.logb 2 ((1 + angularDegree R t) / angularDegree R t) *
        (-(R * Real.pi * angularCos t * angularSin t) /
          Real.sqrt (1 + 4 * angularCoordinate R t)) := by
    unfold angularEntropyDerivative Real.logb
    rw [Real.log_div (by positivity : 1 + angularDegree R t ≠ 0) hdegree.ne',
      hlogdegree]
    ring
  unfold angularEntropy
  rw [hscalar]
  exact hderiv

private theorem angularEntropy_continuous (R : ℝ) :
    Continuous (angularEntropy R) := by
  have hdegree : Continuous (angularDegree R) := by
    unfold angularDegree inverseQuadratic angularCoordinate angularCos
    fun_prop
  exact MetricCodes.Spherical.sphericalEntropy_continuous.comp hdegree

private theorem angularEntropyDerivative_continuous {R : ℝ} (hR : 0 < R) :
    Continuous (angularEntropyDerivative R) := by
  have hcos : Continuous angularCos := by
    unfold angularCos
    fun_prop
  have hsin : Continuous angularSin := by
    unfold angularSin
    fun_prop
  have hcoord : Continuous (angularCoordinate R) := by
    unfold angularCoordinate
    fun_prop
  have hdegree : Continuous (angularDegree R) := by
    unfold angularDegree inverseQuadratic
    fun_prop
  have hscale : Continuous (angularScale R) := by
    unfold angularScale
    apply Continuous.div continuous_const
      ((Real.continuous_sqrt.comp (continuous_const.add (hcoord.const_mul 4))).add
        continuous_const)
    intro t
    have hroot := Real.sqrt_nonneg (1 + 4 * angularCoordinate R t)
    change Real.sqrt (1 + 4 * angularCoordinate R t) + 1 ≠ 0
    linarith
  have hlogdegree : Continuous (fun t => Real.log (1 + angularDegree R t)) := by
    apply Continuous.log (continuous_const.add hdegree)
    intro t
    change 1 + angularDegree R t ≠ 0
    have hnonneg := angularDegree_nonneg hR.le t
    linarith
  have hlogscale : Continuous (fun t => Real.log (angularScale R t)) := by
    apply Continuous.log hscale
    intro t
    exact (angularScale_pos hR t).ne'
  have hcoslog : Continuous (fun t => angularCos t * Real.log (angularCos t)) :=
    Real.continuous_mul_log.comp hcos
  unfold angularEntropyDerivative
  have hroot : Continuous (fun t => Real.sqrt (1 + 4 * angularCoordinate R t)) :=
    Real.continuous_sqrt.comp (continuous_const.add (hcoord.const_mul 4))
  have hfront :
      Continuous (fun t => -(R * Real.pi * angularSin t) /
        (Real.sqrt (1 + 4 * angularCoordinate R t) * Real.log 2)) := by
    apply Continuous.div
      ((continuous_const.mul hsin).neg)
      (hroot.mul continuous_const)
    intro t
    apply mul_ne_zero
    · apply (Real.sqrt_pos.mpr ?_).ne'
      nlinarith [angularCoordinate_nonneg hR.le t]
    · exact (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne'
  exact hfront.mul
    (((hcos.mul hlogdegree).sub (hcos.mul hlogscale)).sub
      (hcoslog.const_mul 2))

private theorem angularCoordinate_eq_shiftedCos (R t : ℝ) :
    angularCoordinate R t = R / 2 * (1 + Real.cos (Real.pi * t)) := by
  unfold angularCoordinate angularCos
  have hdouble := Real.cos_two_mul (Real.pi * t / 2)
  have harg : 2 * (Real.pi * t / 2) = Real.pi * t := by ring
  rw [harg] at hdouble
  rw [hdouble]
  ring

private theorem angularCoordinate_midpoint_eq_pole
    {R : ℝ} {N : ℕ} (hN : 0 < N) (i : ℕ) :
    angularCoordinate R (((i : ℝ) + 1 / 2) / N) = pole R N i := by
  rw [angularCoordinate_eq_shiftedCos]
  unfold pole
  rw [poleAngle_eq_midpoint hN]
  congr 2
  congr 1
  ring

private theorem angularCoordinate_grid_eq_zero
    {R : ℝ} {N : ℕ} (j : ℕ) :
    angularCoordinate R ((j : ℝ) / N) = zero R N j := by
  rw [angularCoordinate_eq_shiftedCos]
  unfold zero zeroAngle
  congr 2
  congr 1
  ring

private theorem Phi_chebyshev_eq_midpoint_sub_interior {R : ℝ} (r : ℕ) :
    MetricCodes.Spherical.HigherHierarchy.Phi (ambient R r) (stabilizer R r) =
      (∑ i ∈ Finset.range (r + 1),
        angularEntropy R (((i : ℝ) + 1 / 2) / (r + 1))) -
      (∑ i ∈ Finset.range r,
        angularEntropy R (((i : ℝ) + 1) / (r + 1))) := by
  classical
  unfold MetricCodes.Spherical.HigherHierarchy.Phi
  rw [← Fin.sum_univ_eq_sum_range
    (fun i : ℕ => angularEntropy R (((i : ℝ) + 1 / 2) / (r + 1))),
    ← Fin.sum_univ_eq_sum_range
    (fun i : ℕ => angularEntropy R (((i : ℝ) + 1) / (r + 1)))]
  congr 1
  · apply Finset.sum_congr rfl
    intro i hi
    unfold ambient angularEntropy angularDegree
    congr 1
    simpa [Nat.cast_add, Nat.cast_one] using
      congrArg inverseQuadratic
        (angularCoordinate_midpoint_eq_pole (R := R) (Nat.zero_lt_succ r) i).symm
  · apply Finset.sum_congr rfl
    intro i hi
    unfold stabilizer angularEntropy angularDegree
    congr 1
    have hgrid := angularCoordinate_grid_eq_zero
      (R := R) (N := r + 1) (i + 1)
    norm_num [Nat.cast_add, Nat.cast_one] at hgrid ⊢
    exact congrArg inverseQuadratic hgrid.symm

private theorem angularEntropy_zero (R : ℝ) :
    angularEntropy R 0 = MetricCodes.sphericalEntropy (inverseQuadratic R) := by
  unfold angularEntropy angularDegree angularCoordinate angularCos
  norm_num

private theorem angularEntropy_one (R : ℝ) : angularEntropy R 1 = 0 := by
  unfold angularEntropy angularDegree angularCoordinate angularCos inverseQuadratic
  rw [mul_one, Real.cos_pi_div_two]
  norm_num

theorem tendsto_Phi_chebyshev {R : ℝ} (hR : 0 < R) :
    Tendsto
      (fun r : ℕ => MetricCodes.Spherical.HigherHierarchy.Phi
        (ambient R r) (stabilizer R r)) atTop (𝓝 (radiusEntropy R)) := by
  have hmid :=
    tendsto_midpointEndpointDifference
      (angularEntropy_continuous R).continuousOn
      (angularEntropyDerivative_continuous hR).continuousOn
      (fun t ht => hasDerivAt_angularEntropy hR ht)
  have hend : (angularEntropy R 0 + angularEntropy R 1) / 2 =
      radiusEntropy R := by
    rw [angularEntropy_zero, angularEntropy_one]
    simp [radiusEntropy]
  rw [hend] at hmid
  have hlimit := hmid.comp (tendsto_add_atTop_nat 1)
  refine hlimit.congr' ?_
  filter_upwards [] with r
  change
    midpointEndpointDifference (angularEntropy R) (r + 1) =
      MetricCodes.Spherical.HigherHierarchy.Phi (ambient R r) (stabilizer R r)
  rw [Phi_chebyshev_eq_midpoint_sub_interior]
  simp [midpointEndpointDifference, Nat.cast_add, Nat.cast_one]

end HigherHierarchyChebyshev.Asymptotic

end

end Spherical

end MetricCodes

noncomputable section

open scoped Interval

namespace MetricCodes.Spherical.HigherHierarchyChebyshev

def angularAmplitude (R : ℝ) : ℝ :=
  2 * Real.sqrt R / Real.sqrt (1 + 4 * R)

def angularQuadratic (R t : ℝ) : ℝ :=
  R / 2 * (1 + Real.cos (Real.pi * t))

def angularAtom (R t : ℝ) : ℝ :=
  MetricCodes.Spherical.HigherHierarchy.spectralAtom
    (inverseQuadratic (angularQuadratic R t))

theorem angularAmplitude_pos {R : ℝ} (hR : 0 < R) :
    0 < angularAmplitude R := by
  unfold angularAmplitude
  positivity

theorem angularAmplitude_lt_one {R : ℝ} (hR : 0 < R) :
    angularAmplitude R < 1 := by
  have hden : 0 < Real.sqrt (1 + 4 * R) := by positivity
  have hroot := Real.sqrt_pos.2 hR
  have hroot_sq := Real.sq_sqrt hR.le
  have hden_sq := Real.sq_sqrt (by positivity : 0 ≤ 1 + 4 * R)
  unfold angularAmplitude
  apply (div_lt_iff₀ hden).2
  nlinarith [sq_nonneg (Real.sqrt (1 + 4 * R) - 2 * Real.sqrt R)]

theorem angularQuadratic_nonneg {R : ℝ} (hR : 0 ≤ R) (t : ℝ) :
    0 ≤ angularQuadratic R t := by
  unfold angularQuadratic
  exact mul_nonneg (by positivity)
    (by linarith [Real.neg_one_le_cos (Real.pi * t)])

theorem angularQuadratic_eq_cos_half_sq (R t : ℝ) :
    angularQuadratic R t =
      R * Real.cos (Real.pi * t / 2) ^ 2 := by
  have hcos := Real.cos_two_mul (Real.pi * t / 2)
  have harg : 2 * (Real.pi * t / 2) = Real.pi * t := by ring
  rw [harg] at hcos
  unfold angularQuadratic
  rw [hcos]
  ring

theorem angular_cos_nonneg {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ Real.cos (Real.pi * t / 2) := by
  apply Real.cos_nonneg_of_mem_Icc
  constructor
  · nlinarith [Real.pi_pos, ht.1]
  · nlinarith [Real.pi_pos, ht.2]

theorem sqrt_angularQuadratic {R : ℝ} (hR : 0 < R)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    Real.sqrt (angularQuadratic R t) =
      Real.sqrt R * Real.cos (Real.pi * t / 2) := by
  rw [angularQuadratic_eq_cos_half_sq,
    Real.sqrt_mul hR.le, Real.sqrt_sq (angular_cos_nonneg ht)]

theorem angularAtom_eq {R : ℝ} (hR : 0 < R)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    angularAtom R t =
      Real.sqrt R * Real.cos (Real.pi * t / 2) /
        Real.sqrt (1 + 4 * R * Real.cos (Real.pi * t / 2) ^ 2) := by
  unfold angularAtom
  rw [spectralAtom_inverseQuadratic
    (angularQuadratic_nonneg hR.le t)]
  rw [sqrt_angularQuadratic hR ht,
    angularQuadratic_eq_cos_half_sq]
  ring_nf

theorem angularAmplitude_sin_mem {R : ℝ} (hR : 0 < R) (t : ℝ) :
    -(1 : ℝ) < angularAmplitude R * Real.sin (Real.pi * t / 2) ∧
      angularAmplitude R * Real.sin (Real.pi * t / 2) < 1 := by
  have ha := angularAmplitude_pos hR
  have ha' := angularAmplitude_lt_one hR
  have hsin := Real.neg_one_le_sin (Real.pi * t / 2)
  have hsin' := Real.sin_le_one (Real.pi * t / 2)
  constructor <;> nlinarith [mul_le_mul_of_nonneg_left hsin ha.le,
    mul_le_mul_of_nonneg_left hsin' ha.le]

theorem angularAmplitude_sqrt_complement {R : ℝ} (hR : 0 < R)
    (t : ℝ) :
    Real.sqrt
        (1 - (angularAmplitude R * Real.sin (Real.pi * t / 2)) ^ 2) =
      Real.sqrt (1 + 4 * R * Real.cos (Real.pi * t / 2) ^ 2) /
        Real.sqrt (1 + 4 * R) := by
  have hD : 0 < 1 + 4 * R := by positivity
  have hroot : 0 < Real.sqrt (1 + 4 * R) := Real.sqrt_pos.mpr hD
  have hroot_sq := Real.sq_sqrt hD.le
  have hRroot_sq := Real.sq_sqrt hR.le
  have htrig := Real.sin_sq_add_cos_sq (Real.pi * t / 2)
  have hins :
      1 - (angularAmplitude R * Real.sin (Real.pi * t / 2)) ^ 2 =
        (1 + 4 * R * Real.cos (Real.pi * t / 2) ^ 2) /
          (1 + 4 * R) := by
    unfold angularAmplitude
    field_simp
    rw [hroot_sq, hRroot_sq]
    linear_combination -(4 * R * (1 + 4 * R)) * htrig
  rw [hins, Real.sqrt_div (by positivity :
    0 ≤ 1 + 4 * R * Real.cos (Real.pi * t / 2) ^ 2)]

def angularAntiderivative (R t : ℝ) : ℝ :=
  (1 / Real.pi) *
    Real.arcsin (angularAmplitude R * Real.sin (Real.pi * t / 2))

theorem hasDerivAt_angularAntiderivative {R : ℝ} (hR : 0 < R)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    HasDerivAt (angularAntiderivative R) (angularAtom R t) t := by
  have harg := angularAmplitude_sin_mem hR t
  have hlin : HasDerivAt (fun x : ℝ => Real.pi * x / 2)
      (Real.pi / 2) t := by
    simpa using ((hasDerivAt_id t).const_mul Real.pi).div_const 2
  have hinner :
      HasDerivAt
        (fun x : ℝ => angularAmplitude R * Real.sin (Real.pi * x / 2))
        (angularAmplitude R *
          (Real.cos (Real.pi * t / 2) * (Real.pi / 2))) t := by
    simpa [Function.comp_def] using
      (((Real.hasDerivAt_sin (Real.pi * t / 2)).comp t hlin).const_mul
        (angularAmplitude R))
  have harc := (Real.hasDerivAt_arcsin
    (ne_of_gt harg.1) (ne_of_lt harg.2)).comp t hinner
  have hderiv := harc.const_mul (1 / Real.pi)
  have hformula :
      (1 / Real.pi) *
        (1 / Real.sqrt
            (1 - (angularAmplitude R * Real.sin (Real.pi * t / 2)) ^ 2) *
          (angularAmplitude R *
            (Real.cos (Real.pi * t / 2) * (Real.pi / 2)))) =
        angularAtom R t := by
    rw [angularAtom_eq hR ht,
      angularAmplitude_sqrt_complement hR t]
    unfold angularAmplitude
    have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
    have hD : Real.sqrt (1 + 4 * R) ≠ 0 := by positivity
    have hA : Real.sqrt
        (1 + 4 * R * Real.cos (Real.pi * t / 2) ^ 2) ≠ 0 := by positivity
    field_simp
  rw [hformula] at hderiv
  change HasDerivAt
    (fun x : ℝ => (1 / Real.pi) *
      Real.arcsin (angularAmplitude R * Real.sin (Real.pi * x / 2)))
    (angularAtom R t) t
  simpa only [Function.comp_apply] using hderiv

theorem angularQuadratic_continuous (R : ℝ) :
    Continuous (angularQuadratic R) := by
  unfold angularQuadratic
  fun_prop

theorem angularAtom_continuous {R : ℝ} (hR : 0 < R) :
    Continuous (angularAtom R) := by
  have hq := angularQuadratic_continuous R
  have hnum : Continuous
      (fun t : ℝ => Real.sqrt (angularQuadratic R t)) :=
    Real.continuous_sqrt.comp hq
  have hden : Continuous
      (fun t : ℝ => Real.sqrt (1 + 4 * angularQuadratic R t)) := by
    fun_prop
  have hdiv := hnum.div hden (fun t => by
    exact (Real.sqrt_pos.mpr
      (by nlinarith [angularQuadratic_nonneg hR.le t])).ne')
  apply hdiv.congr
  intro t
  unfold angularAtom
  exact (spectralAtom_inverseQuadratic
    (angularQuadratic_nonneg hR.le t)).symm

theorem angularAtom_antitone {R : ℝ} (hR : 0 < R) :
    AntitoneOn (angularAtom R) (Set.Icc (0 : ℝ) 1) := by
  intro x hx y hy hxy
  have hangles : Real.pi * x ≤ Real.pi * y :=
    mul_le_mul_of_nonneg_left hxy Real.pi_pos.le
  have hcos : Real.cos (Real.pi * y) ≤ Real.cos (Real.pi * x) :=
    Real.cos_le_cos_of_nonneg_of_le_pi
      (mul_nonneg Real.pi_pos.le hx.1)
      (by nlinarith [Real.pi_pos, hy.2]) hangles
  have hquadratic : angularQuadratic R y ≤ angularQuadratic R x := by
    unfold angularQuadratic
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hxquad := angularQuadratic_nonneg hR.le x
  have hyquad := angularQuadratic_nonneg hR.le y
  unfold angularAtom
  rw [spectralAtom_inverseQuadratic_half hxquad,
    spectralAtom_inverseQuadratic_half hyquad]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply Real.sqrt_le_sqrt
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  nlinarith

theorem integral_angularAtom_eq_arcsin {R : ℝ} (hR : 0 < R) :
    (∫ t in (0 : ℝ)..1, angularAtom R t) =
      Real.arcsin (angularAmplitude R) / Real.pi := by
  have hint : IntervalIntegrable (angularAtom R)
      MeasureTheory.volume 0 1 :=
    (angularAtom_continuous hR).intervalIntegrable 0 1
  have hderiv :
      ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (angularAntiderivative R) (angularAtom R t) t := by
    intro t ht
    have ht' : t ∈ Set.Icc (0 : ℝ) 1 := by simpa using ht
    exact hasDerivAt_angularAntiderivative hR ht'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  unfold angularAntiderivative
  simp [Real.sin_pi_div_two]
  ring

theorem arcsin_angularAmplitude_eq {R : ℝ} (hR : 0 < R) :
    Real.arcsin (angularAmplitude R) =
      Real.pi / 2 - Real.arcsin (1 / Real.sqrt (1 + 4 * R)) := by
  have hD : 0 < 1 + 4 * R := by positivity
  have hroot := Real.sqrt_pos.mpr hD
  have hroot_sq := Real.sq_sqrt hD.le
  have hRroot_sq := Real.sq_sqrt hR.le
  have hcomplement :
      Real.sqrt (1 - (1 / Real.sqrt (1 + 4 * R)) ^ 2) =
        angularAmplitude R := by
    have hsquare :
        1 - (1 / Real.sqrt (1 + 4 * R)) ^ 2 =
          (angularAmplitude R) ^ 2 := by
      unfold angularAmplitude
      field_simp
      nlinarith
    rw [hsquare, Real.sqrt_sq (angularAmplitude_pos hR).le]
  calc
    Real.arcsin (angularAmplitude R) =
        Real.arccos (1 / Real.sqrt (1 + 4 * R)) := by
          symm
          rw [Real.arccos_eq_arcsin (by positivity), hcomplement]
    _ = Real.pi / 2 - Real.arcsin (1 / Real.sqrt (1 + 4 * R)) :=
      Real.arccos_eq_pi_div_two_sub_arcsin _

theorem integral_angularAtom_eq_formula {R : ℝ} (hR : 0 < R) :
    (∫ t in (0 : ℝ)..1, angularAtom R t) =
      (1 - (2 / Real.pi) *
        Real.arcsin (1 / Real.sqrt (4 * R + 1))) / 2 := by
  rw [integral_angularAtom_eq_arcsin hR,
    arcsin_angularAmplitude_eq hR]
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  have hrad : 1 + 4 * R = 4 * R + 1 := by ring
  rw [hrad]
  field_simp

end MetricCodes.Spherical.HigherHierarchyChebyshev

open Filter
open scoped Topology BigOperators

namespace MetricCodes.Spherical.HigherHierarchyChebyshev.Asymptotic

theorem Gamma_eq_midpointAverage {R : ℝ} (hR : 0 < R)
    (r : ℕ) :
    MetricCodes.Spherical.HigherHierarchy.Gamma
      (ambient R r) (stabilizer R r) =
      midpointAverage (angularAtom R) (r + 1) := by
  rw [Gamma_eq_average_spectralAtom hR]
  unfold midpointAverage
  apply congrArg (fun x : ℝ => x / ((r + 1 : ℕ) : ℝ))
  change
    (∑ i : Fin (r + 1),
      MetricCodes.Spherical.HigherHierarchy.spectralAtom
        (inverseQuadratic (pole R (r + 1) i.val))) = _
  rw [Fin.sum_univ_eq_sum_range
    (fun i : ℕ => MetricCodes.Spherical.HigherHierarchy.spectralAtom
      (inverseQuadratic (pole R (r + 1) i))) (r + 1)]
  apply Finset.sum_congr rfl
  intro i hi
  unfold angularAtom angularQuadratic
  congr 2
  unfold pole
  rw [poleAngle_eq_midpoint (Nat.zero_lt_succ r)]
  norm_num [Nat.cast_add, Nat.cast_one]
  left
  congr 1
  ring

theorem integral_angularAtom_eq_radiusGamma
    {R : ℝ} (hR : 0 < R) :
    (∫ t in (0 : ℝ)..1, angularAtom R t) = radiusGamma R := by
  rw [integral_angularAtom_eq_formula hR]
  rfl

theorem tendsto_Gamma_chebyshev {R : ℝ} (hR : 0 < R) :
    Tendsto
      (fun r : ℕ => MetricCodes.Spherical.HigherHierarchy.Gamma
        (ambient R r) (stabilizer R r))
      atTop (𝓝 (radiusGamma R)) := by
  have hmid := (tendsto_midpointAverage_integral
    (angularAtom_antitone hR)).comp (tendsto_add_atTop_nat 1)
  rw [integral_angularAtom_eq_radiusGamma hR] at hmid
  apply hmid.congr'
  exact Filter.Eventually.of_forall (fun r =>
    (Gamma_eq_midpointAverage hR r).symm)

end MetricCodes.Spherical.HigherHierarchyChebyshev.Asymptotic

end

namespace MetricCodes

namespace Spherical

namespace HigherHierarchyChebyshev

namespace Asymptotic

noncomputable section

open Filter
open scoped Topology

theorem tendsto_packingObjective_of_limits
    {R : ℝ} (hR : 0 ≤ R) {G P : ℕ → ℝ}
    (hG : Tendsto G atTop (𝓝 (radiusGamma R)))
    (hP : Tendsto P atTop (𝓝 (radiusEntropy R))) :
    Tendsto
      (fun n => MetricCodes.Spherical.HigherHierarchy.Entropy.packingObjective
        (G n) (P n))
      atTop (𝓝 (radiusPackingObjective R)) := by
  have hnormalizer : 0 < 1 - 2 * radiusGamma R := by
    rw [one_sub_two_mul_radiusGamma]
    exact radiusNormalizer_pos hR
  have hdenominator :
      Tendsto (fun n => 1 - 2 * G n) atTop
        (𝓝 (1 - 2 * radiusGamma R)) :=
    tendsto_const_nhds.sub (tendsto_const_nhds.mul hG)
  have hquotient :
      Tendsto (fun n => 2 / (1 - 2 * G n)) atTop
        (𝓝 (2 / (1 - 2 * radiusGamma R))) :=
    tendsto_const_nhds.div hdenominator hnormalizer.ne'
  have hquotient_ne : (2 : ℝ) / (1 - 2 * radiusGamma R) ≠ 0 :=
    div_ne_zero (by norm_num) hnormalizer.ne'
  have hlogarithm :
      Tendsto (fun n => Real.logb 2 (2 / (1 - 2 * G n))) atTop
        (𝓝 (Real.logb 2 (2 / (1 - 2 * radiusGamma R)))) :=
    (Real.continuousAt_logb hquotient_ne).tendsto.comp hquotient
  exact (tendsto_const_nhds.mul hlogarithm).sub hP

theorem tendsto_actual_chebyshevPackingObjective
    {R : ℝ} (hR : 0 ≤ R)
    (hG : Tendsto
      (fun r : ℕ => MetricCodes.Spherical.HigherHierarchy.Gamma
        (MetricCodes.Spherical.HigherHierarchyChebyshev.ambient R r)
        (MetricCodes.Spherical.HigherHierarchyChebyshev.stabilizer R r))
      atTop (𝓝 (radiusGamma R)))
    (hP : Tendsto
      (fun r : ℕ => MetricCodes.Spherical.HigherHierarchy.Phi
        (MetricCodes.Spherical.HigherHierarchyChebyshev.ambient R r)
        (MetricCodes.Spherical.HigherHierarchyChebyshev.stabilizer R r))
      atTop (𝓝 (radiusEntropy R))) :
    Tendsto
      (fun r : ℕ => MetricCodes.Spherical.HigherHierarchy.hierarchyPackingObjective
        (MetricCodes.Spherical.HigherHierarchyChebyshev.ambient R r)
        (MetricCodes.Spherical.HigherHierarchyChebyshev.stabilizer R r))
      atTop (𝓝 (radiusPackingObjective R)) :=
  tendsto_packingObjective_of_limits hR hG hP

end

noncomputable section

open Filter
open scoped BigOperators Topology

theorem chebyshevGamma_pos {R : ℝ} (hR : 0 < R) (r : ℕ) :
    0 < MetricCodes.Spherical.HigherHierarchy.Gamma
      (ambient R r) (stabilizer R r) := by
  classical
  have htuple := ambient_stabilizer_interlacing hR r
  have hpole : 0 < pole R (r + 1) 0 :=
    pole_pos hR (Nat.zero_lt_succ r) (by omega)
  have hzero : inverseQuadratic 0 = 0 := by
    norm_num [inverseQuadratic]
  have hambient : 0 < ambient R r 0 := by
    change 0 < inverseQuadratic (pole R (r + 1) 0)
    rw [← hzero]
    exact inverseQuadratic_strictMonoOn (by norm_num) hpole.le hpole
  have hatom :
      0 < MetricCodes.Spherical.HigherHierarchy.spectralAtom
        (ambient R r 0) := by
    unfold MetricCodes.Spherical.HigherHierarchy.spectralAtom
      MetricCodes.Spherical.HigherHierarchy.quadraticCoordinate
    positivity
  unfold MetricCodes.Spherical.HigherHierarchy.Gamma
  calc
    0 < MetricCodes.Spherical.HigherHierarchy.lagrangeWeight
          (ambient R r) (stabilizer R r) 0 *
        MetricCodes.Spherical.HigherHierarchy.spectralAtom
          (ambient R r 0) :=
      mul_pos (htuple.lagrangeWeight_pos 0) hatom
    _ ≤ ∑ i : Fin (r + 1),
        MetricCodes.Spherical.HigherHierarchy.lagrangeWeight
          (ambient R r) (stabilizer R r) i *
        MetricCodes.Spherical.HigherHierarchy.spectralAtom
          (ambient R r i) := by
      exact Finset.single_le_sum
        (fun i _ =>
          mul_nonneg (htuple.lagrangeWeight_nonneg i)
            (MetricCodes.Spherical.HigherHierarchy.spectralAtom_nonneg
              (htuple.ambient_nonneg i)))
        (Finset.mem_univ 0)

theorem radiusPackingObjective_le_hierarchyPackingExponent_of_convergence
    {R : ℝ} (hR : 0 < R)
    (hconvergence :
      Tendsto
        (fun r : ℕ =>
          MetricCodes.Spherical.HigherHierarchy.hierarchyPackingObjective
            (ambient R r) (stabilizer R r))
        atTop (𝓝 (radiusPackingObjective R))) :
    (radiusPackingObjective R : EReal) ≤
      MetricCodes.Spherical.HigherHierarchy.hierarchyPackingExponent := by
  have hereal :
      Tendsto
        (fun r : ℕ =>
          (MetricCodes.Spherical.HigherHierarchy.hierarchyPackingObjective
            (ambient R r) (stabilizer R r) : EReal))
        atTop (𝓝 (radiusPackingObjective R : EReal)) :=
    EReal.tendsto_coe.mpr hconvergence
  apply le_of_tendsto hereal
  exact Eventually.of_forall fun r =>
    MetricCodes.Spherical.HigherHierarchy.hierarchyPackingObjective_le_hierarchyPackingExponent
      (ambient_stabilizer_interlacing hR r) (chebyshevGamma_pos hR r)

theorem criticalExponent_le_of_chebyshev_objective_convergence
    (hconvergence :
      ∀ R : ℝ, 0 < R →
        Tendsto
          (fun r : ℕ =>
            MetricCodes.Spherical.HigherHierarchy.hierarchyPackingObjective
              (ambient R r) (stabilizer R r))
          atTop (𝓝 (radiusPackingObjective R))) :
    (CohnElkies.criticalBinaryExponent : EReal) ≤
      MetricCodes.Spherical.HigherHierarchy.hierarchyPackingExponent := by
  have hereal :
      Tendsto (fun R : ℝ => (radiusPackingObjective R : EReal))
        atTop (𝓝 (CohnElkies.criticalBinaryExponent : EReal)) :=
    EReal.tendsto_coe.mpr tendsto_radiusPackingObjective
  apply le_of_tendsto hereal
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
  exact radiusPackingObjective_le_hierarchyPackingExponent_of_convergence
    hR (hconvergence R hR)

end

noncomputable section

theorem criticalExponent_le_hierarchyPackingExponent :
    (CohnElkies.criticalBinaryExponent : EReal) ≤
      MetricCodes.Spherical.HigherHierarchy.hierarchyPackingExponent := by
  apply criticalExponent_le_of_chebyshev_objective_convergence
  intro R hR
  exact tendsto_actual_chebyshevPackingObjective hR.le
    (tendsto_Gamma_chebyshev hR) (tendsto_Phi_chebyshev hR)

end

end Asymptotic

end HigherHierarchyChebyshev

namespace HigherHierarchy

noncomputable section

open scoped BigOperators

namespace Numerics

def kissingAmbient : Fin 3 → ℝ :=
  ![(0.090531 : ℝ), 0.000565957168637484, 0.00000249433171106134]

def kissingStabilizer : Fin 2 → ℝ :=
  ![(0.00693131464159807 : ℝ), 0.0000438056170666568]

@[simp] theorem kissingAmbient_apply (i : Fin 3) :
    kissingAmbient i =
      if i.val = 0 then (0.090531 : ℝ)
      else if i.val = 1 then 0.000565957168637484
      else 0.00000249433171106134 := by
  fin_cases i <;> rfl

@[simp] theorem kissingStabilizer_apply (i : Fin 2) :
    kissingStabilizer i =
      if i.val = 0 then (0.00693131464159807 : ℝ)
      else 0.0000438056170666568 := by
  fin_cases i <;> rfl

@[simp] theorem succAbove_three_20 :
    (2 : Fin 3).succAbove (0 : Fin 2) = 0 := by decide
@[simp] theorem succAbove_three_21 :
    (2 : Fin 3).succAbove (1 : Fin 2) = 1 := by decide

theorem kissing_interlacing :
    Interlacing kissingAmbient kissingStabilizer := by
  constructor
  · change 0 ≤ (0.00000249433171106134 : ℝ)
    norm_num
  · intro i
    fin_cases i <;> constructor <;> norm_num

theorem kissing_sqrt_lower :
    (0.31420830982168 : ℝ) <
        Real.sqrt (quadraticCoordinate (kissingAmbient 0)) ∧
      (0.02379658538854 : ℝ) <
        Real.sqrt (quadraticCoordinate (kissingAmbient 1)) ∧
      (0.00157934731226 : ℝ) <
        Real.sqrt (quadraticCoordinate (kissingAmbient 2)) := by
  constructor
  · apply Real.lt_sqrt_of_sq_lt
    norm_num [quadraticCoordinate]
  constructor
  · apply Real.lt_sqrt_of_sq_lt
    norm_num [quadraticCoordinate]
  · apply Real.lt_sqrt_of_sq_lt
    norm_num [quadraticCoordinate]

theorem kissing_spectral_certificate :
    (0.00000212 : ℝ) <
      2 * Gamma kissingAmbient kissingStabilizer - (1 / 2 : ℝ) := by
  obtain ⟨h₀, h₁, h₂⟩ := kissing_sqrt_lower
  unfold Gamma
  rw [Fin.sum_univ_three]
  norm_num [spectralAtom, lagrangeWeight, lagrangeNumerator,
    lagrangeDenominator, quadraticCoordinate,
    Fin.prod_univ_two]
    at h₀ h₁ h₂ ⊢
  norm_num [Fin.ext_iff] at h₀ h₁ h₂ ⊢
  linarith

theorem rational_log_lower {r lo : ℝ} (hr : 1 ≤ r) (m : ℕ)
    (hlo : lo < MetricCodes.Numerics.logSeriesLower
      ((r - 1) / (r + 1)) m) : lo < Real.log r := by
  have hden : 0 < r + 1 := by linarith
  have hx : 0 ≤ (r - 1) / (r + 1) :=
    div_nonneg (sub_nonneg.mpr hr) hden.le
  have hx' : (r - 1) / (r + 1) < 1 :=
    (div_lt_one hden).mpr (by linarith)
  calc
    lo < MetricCodes.Numerics.logSeriesLower
      ((r - 1) / (r + 1)) m := hlo
    _ ≤ Real.log
      ((1 + (r - 1) / (r + 1)) / (1 - (r - 1) / (r + 1))) :=
        MetricCodes.Numerics.log_ratio_lower hx hx' m
    _ = Real.log r := by
      congr 1
      field_simp; ring

theorem rational_log_upper {r hi : ℝ} (hr : 1 ≤ r) (m : ℕ)
    (hhi : MetricCodes.Numerics.logSeriesUpper
      ((r - 1) / (r + 1)) m < hi) : Real.log r < hi := by
  have hden : 0 < r + 1 := by linarith
  have hx : 0 ≤ (r - 1) / (r + 1) :=
    div_nonneg (sub_nonneg.mpr hr) hden.le
  have hx' : (r - 1) / (r + 1) < 1 :=
    (div_lt_one hden).mpr (by linarith)
  calc
    Real.log r = Real.log
      ((1 + (r - 1) / (r + 1)) / (1 - (r - 1) / (r + 1))) := by
        congr 1
        field_simp; ring
    _ ≤ MetricCodes.Numerics.logSeriesUpper
      ((r - 1) / (r + 1)) m :=
        MetricCodes.Numerics.log_ratio_upper hx hx' m
    _ < hi := hhi

theorem log_scaled_pow_two {u : ℝ} (hu : u ≠ 0) (k : ℕ) :
    Real.log u = Real.log ((2 : ℝ) ^ k * u) - k * Real.log 2 := by
  have h := Real.log_mul
    (pow_ne_zero k (by norm_num : (2 : ℝ) ≠ 0)) hu
  rw [Real.log_pow] at h
  linarith

theorem kissing_entropy_certificate :
    Phi kissingAmbient kissingStabilizer < (0.396605 : ℝ) := by
  have htwo := MetricCodes.Numerics.log_two_interval.1
  have ha₀plus : Real.log (1 + kissingAmbient 0) < (0.086664734 : ℝ) := by
    apply rational_log_upper (m := 12)
    · norm_num
    · norm_num [MetricCodes.Numerics.logSeriesUpper,
        MetricCodes.Numerics.logSeriesLower, Finset.sum_range_succ]
  have ha₀scale : (0.370525776 : ℝ) < Real.log (16 * kissingAmbient 0) := by
    apply rational_log_lower (m := 12)
    · norm_num
    · norm_num [MetricCodes.Numerics.logSeriesLower, Finset.sum_range_succ]
  have ha₁plus : Real.log (1 + kissingAmbient 1) < (0.000565798 : ℝ) := by
    apply rational_log_upper (m := 12)
    · norm_num
    · norm_num [MetricCodes.Numerics.logSeriesUpper,
        MetricCodes.Numerics.logSeriesLower, Finset.sum_range_succ]
  have ha₁scale :
      (0.147626829 : ℝ) < Real.log (2048 * kissingAmbient 1) := by
    apply rational_log_lower (m := 12)
    · norm_num
    · norm_num [MetricCodes.Numerics.logSeriesLower, Finset.sum_range_succ]
  have ha₂plus : Real.log (1 + kissingAmbient 2) < (0.000002495 : ℝ) := by
    apply rational_log_upper (m := 12)
    · norm_num
    · norm_num [MetricCodes.Numerics.logSeriesUpper,
        MetricCodes.Numerics.logSeriesLower, Finset.sum_range_succ]
  have ha₂scale :
      (0.268306714 : ℝ) < Real.log (524288 * kissingAmbient 2) := by
    apply rational_log_lower (m := 12)
    · norm_num
    · norm_num [MetricCodes.Numerics.logSeriesLower, Finset.sum_range_succ]
  have hb₀plus : (0.006907403 : ℝ) < Real.log (1 + kissingStabilizer 0) := by
    apply rational_log_lower (m := 12)
    · norm_num
    · norm_num [MetricCodes.Numerics.logSeriesLower, Finset.sum_range_succ]
  have hb₀scale :
      Real.log (256 * kissingStabilizer 0) < (0.573471664 : ℝ) := by
    apply rational_log_upper (m := 12)
    · norm_num
    · norm_num [MetricCodes.Numerics.logSeriesUpper,
        MetricCodes.Numerics.logSeriesLower, Finset.sum_range_succ]
  have hb₁plus :
      (0.000043804 : ℝ) < Real.log (1 + kissingStabilizer 1) := by
    apply rational_log_lower (m := 12)
    · norm_num
    · norm_num [MetricCodes.Numerics.logSeriesLower, Finset.sum_range_succ]
  have hb₁scale :
      Real.log (32768 * kissingStabilizer 1) < (0.361459204 : ℝ) := by
    apply rational_log_upper (m := 12)
    · norm_num
    · norm_num [MetricCodes.Numerics.logSeriesUpper,
        MetricCodes.Numerics.logSeriesLower, Finset.sum_range_succ]
  have hmain :
      (1 + kissingAmbient 0) * Real.log (1 + kissingAmbient 0) -
          kissingAmbient 0 *
            (Real.log (16 * kissingAmbient 0) - 4 * Real.log 2) +
        ((1 + kissingAmbient 1) * Real.log (1 + kissingAmbient 1) -
          kissingAmbient 1 *
            (Real.log (2048 * kissingAmbient 1) - 11 * Real.log 2)) +
        ((1 + kissingAmbient 2) * Real.log (1 + kissingAmbient 2) -
          kissingAmbient 2 *
            (Real.log (524288 * kissingAmbient 2) - 19 * Real.log 2)) -
        ((1 + kissingStabilizer 0) * Real.log (1 + kissingStabilizer 0) -
          kissingStabilizer 0 *
            (Real.log (256 * kissingStabilizer 0) - 8 * Real.log 2)) -
        ((1 + kissingStabilizer 1) * Real.log (1 + kissingStabilizer 1) -
          kissingStabilizer 1 *
            (Real.log (32768 * kissingStabilizer 1) - 15 * Real.log 2)) <
          (0.396605 : ℝ) * Real.log 2 := by
    norm_num at htwo ha₀plus ha₀scale ha₁plus ha₁scale ha₂plus ha₂scale hb₀plus hb₀scale hb₁plus hb₁scale ⊢
    linarith
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  calc
    Phi kissingAmbient kissingStabilizer =
      ((1 + kissingAmbient 0) * Real.log (1 + kissingAmbient 0) -
          kissingAmbient 0 * Real.log (kissingAmbient 0) +
        ((1 + kissingAmbient 1) * Real.log (1 + kissingAmbient 1) -
          kissingAmbient 1 * Real.log (kissingAmbient 1)) +
        ((1 + kissingAmbient 2) * Real.log (1 + kissingAmbient 2) -
          kissingAmbient 2 * Real.log (kissingAmbient 2)) -
        ((1 + kissingStabilizer 0) * Real.log (1 + kissingStabilizer 0) -
          kissingStabilizer 0 * Real.log (kissingStabilizer 0)) -
        ((1 + kissingStabilizer 1) * Real.log (1 + kissingStabilizer 1) -
          kissingStabilizer 1 * Real.log (kissingStabilizer 1))) /
            Real.log 2 := by
      unfold Phi
      rw [Fin.sum_univ_three, Fin.sum_univ_two]
      unfold MetricCodes.sphericalEntropy Real.logb
      ring
    _ < (0.396605 : ℝ) := by
      apply (div_lt_iff₀ hlog).2
      rw [log_scaled_pow_two (u := kissingAmbient 0) (by norm_num) 4,
        log_scaled_pow_two (u := kissingAmbient 1) (by norm_num) 11,
        log_scaled_pow_two (u := kissingAmbient 2) (by norm_num) 19,
        log_scaled_pow_two (u := kissingStabilizer 0) (by norm_num) 8,
        log_scaled_pow_two (u := kissingStabilizer 1) (by norm_num) 15]
      norm_num at hmain ⊢
      exact hmain

end Numerics

end

noncomputable section

open Filter Topology
open scoped BigOperators Topology

theorem Interlacing.Phi_nonneg {r : ℕ}
    {a : Fin (r + 1) → ℝ} {b : Fin r → ℝ}
    (h : Interlacing a b) : 0 ≤ Phi a b := by
  have hlast :
      0 ≤ MetricCodes.sphericalEntropy (a (Fin.last r)) := by
    simpa using
      (MetricCodes.Spherical.sphericalEntropy_sub_nonneg
        (a := a (Fin.last r)) (b := 0) (by norm_num) h.1)
  have hrows :
      0 ≤ ∑ i : Fin r,
        (MetricCodes.sphericalEntropy (a i.castSucc) -
          MetricCodes.sphericalEntropy (b i)) := by
    apply Finset.sum_nonneg
    intro i _
    exact MetricCodes.Spherical.sphericalEntropy_sub_nonneg
      (h.stabilizer_pos i).le (h.2 i).1.le
  unfold Phi
  rw [Fin.sum_univ_castSucc]
  calc
    0 ≤ (∑ i : Fin r,
        (MetricCodes.sphericalEntropy (a i.castSucc) -
          MetricCodes.sphericalEntropy (b i))) +
        MetricCodes.sphericalEntropy (a (Fin.last r)) :=
      add_nonneg hrows hlast
    _ = (∑ i : Fin r,
          MetricCodes.sphericalEntropy (a i.castSucc)) +
        MetricCodes.sphericalEntropy (a (Fin.last r)) -
          ∑ i : Fin r, MetricCodes.sphericalEntropy (b i) := by
      rw [Finset.sum_sub_distrib]
      ring

def hierarchyRateSet (s : ℝ) : Set ℝ :=
  {z | ∃ (r : ℕ) (a : Fin (r + 1) → ℝ) (b : Fin r → ℝ),
    Interlacing a b ∧ s < 2 * Gamma a b ∧ z = Phi a b}

def hierarchyVariationalRate (s : ℝ) : ℝ := sInf (hierarchyRateSet s)

theorem hierarchyRateSet_bddBelow (s : ℝ) :
    BddBelow (hierarchyRateSet s) := by
  refine ⟨0, ?_⟩
  rintro z ⟨r, a, b, h, _, rfl⟩
  exact h.Phi_nonneg

theorem hierarchyVariationalRate_le_of_feasible {r : ℕ}
    {s : ℝ} {a : Fin (r + 1) → ℝ} {b : Fin r → ℝ}
    (h : Interlacing a b) (hgap : s < 2 * Gamma a b) :
    hierarchyVariationalRate s ≤ Phi a b := by
  exact csInf_le (hierarchyRateSet_bddBelow s)
    ⟨r, a, b, h, hgap, rfl⟩

def hierarchyKissingExponent : ℝ :=
  hierarchyVariationalRate ((1 : ℝ) / 2)

theorem kissing_levelTwo_feasible :
    Interlacing Numerics.kissingAmbient Numerics.kissingStabilizer ∧
      (1 / 2 : ℝ) <
        2 * Gamma Numerics.kissingAmbient Numerics.kissingStabilizer := by
  refine ⟨Numerics.kissing_interlacing, ?_⟩
  linarith [Numerics.kissing_spectral_certificate]

theorem hierarchyKissingExponent_lt_exact :
    hierarchyKissingExponent < (0.396605 : ℝ) := by
  unfold hierarchyKissingExponent
  exact lt_of_le_of_lt
    (hierarchyVariationalRate_le_of_feasible
      kissing_levelTwo_feasible.1 kissing_levelTwo_feasible.2)
    Numerics.kissing_entropy_certificate

theorem hierarchyKissingExponent_lt_published :
    hierarchyKissingExponent < (0.39661 : ℝ) :=
  hierarchyKissingExponent_lt_exact.trans (by norm_num)

end

noncomputable section

open MeasureTheory
open scoped BigOperators Interval

def stieltjesPhase {r : ℕ}
    (a : Fin (r + 1) → ℝ) (b : Fin r → ℝ) (t : ℝ) : ℝ :=
  (∫ u in (0 : ℝ)..quadraticCoordinate (a (Fin.last r)), (t + u)⁻¹) +
    ∑ i : Fin r,
      ∫ u in quadraticCoordinate (b i)..quadraticCoordinate (a i.castSucc),
        (t + u)⁻¹

def stieltjesPhaseProduct {r : ℕ}
    (a : Fin (r + 1) → ℝ) (b : Fin r → ℝ) (t : ℝ) : ℝ :=
  t * (∏ i : Fin r, (t + quadraticCoordinate (b i))) /
    (∏ i : Fin (r + 1), (t + quadraticCoordinate (a i)))

theorem Interlacing.ambient_quadratic_nonneg {r : ℕ}
    {a : Fin (r + 1) → ℝ} {b : Fin r → ℝ}
    (h : Interlacing a b) (i : Fin (r + 1)) :
    0 ≤ quadraticCoordinate (a i) := by
  unfold quadraticCoordinate
  exact mul_nonneg (h.ambient_nonneg i) (by linarith [h.ambient_nonneg i])

theorem Interlacing.stabilizer_quadratic_pos {r : ℕ}
    {a : Fin (r + 1) → ℝ} {b : Fin r → ℝ}
    (h : Interlacing a b) (i : Fin r) :
    0 < quadraticCoordinate (b i) := by
  unfold quadraticCoordinate
  exact mul_pos (h.stabilizer_pos i) (by linarith [h.stabilizer_pos i])

theorem integral_inv_add_eq_log_div
    {t p q : ℝ} (hp : 0 < t + p) (hq : 0 < t + q) :
    (∫ u in p..q, (t + u)⁻¹) = Real.log ((t + q) / (t + p)) := by
  have htranslate :=
    intervalIntegral.integral_comp_add_right (fun u : ℝ => u⁻¹) t
      (a := p) (b := q)
  have heq : (fun u : ℝ => (t + u)⁻¹) =
      (fun u : ℝ => (u + t)⁻¹) := by
    funext u
    rw [add_comm]
  rw [heq]
  rw [htranslate]
  simpa [add_comm] using
    integral_inv_of_pos hp hq

theorem stieltjesPhase_eq_log_sum {r : ℕ}
    {a : Fin (r + 1) → ℝ} {b : Fin r → ℝ}
    (h : Interlacing a b) {t : ℝ} (ht : 0 < t) :
    stieltjesPhase a b t =
      Real.log ((t + quadraticCoordinate (a (Fin.last r))) / t) +
        ∑ i : Fin r,
          Real.log ((t + quadraticCoordinate (a i.castSucc)) /
            (t + quadraticCoordinate (b i))) := by
  unfold stieltjesPhase
  rw [integral_inv_add_eq_log_div (by simpa using ht)
    (lt_of_lt_of_le ht (le_add_of_nonneg_right
      (h.ambient_quadratic_nonneg (Fin.last r))))]
  simp only [add_zero]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  exact integral_inv_add_eq_log_div
    (lt_of_lt_of_le ht (le_add_of_nonneg_right
      (h.stabilizer_quadratic_pos i).le))
    (lt_of_lt_of_le ht (le_add_of_nonneg_right
      (h.ambient_quadratic_nonneg i.castSucc)))

theorem exp_neg_stieltjesPhase_eq_product {r : ℕ}
    {a : Fin (r + 1) → ℝ} {b : Fin r → ℝ}
    (h : Interlacing a b) {t : ℝ} (ht : 0 < t) :
    Real.exp (-stieltjesPhase a b t) =
      stieltjesPhaseProduct a b t := by
  have hlast : 0 < t + quadraticCoordinate (a (Fin.last r)) := by
    linarith [h.ambient_quadratic_nonneg (Fin.last r)]
  have hambient (i : Fin (r + 1)) :
      0 < t + quadraticCoordinate (a i) := by
    linarith [h.ambient_quadratic_nonneg i]
  have hstabilizer (i : Fin r) :
      0 < t + quadraticCoordinate (b i) := by
    linarith [h.stabilizer_quadratic_pos i]
  have hexp :
      Real.exp (stieltjesPhase a b t) =
        ((t + quadraticCoordinate (a (Fin.last r))) / t) *
          ∏ i : Fin r,
            ((t + quadraticCoordinate (a i.castSucc)) /
              (t + quadraticCoordinate (b i))) := by
    rw [stieltjesPhase_eq_log_sum h ht, Real.exp_add]
    congr 1
    · exact Real.exp_log (div_pos hlast ht)
    · rw [Real.exp_sum]
      apply Finset.prod_congr rfl
      intro i _
      exact Real.exp_log
        (div_pos (hambient i.castSucc) (hstabilizer i))
  rw [Real.exp_neg, hexp]
  unfold stieltjesPhaseProduct
  rw [Finset.prod_div_distrib, Fin.prod_univ_castSucc]
  have hcast :
      0 < ∏ i : Fin r, (t + quadraticCoordinate (a i.castSucc)) :=
    Finset.prod_pos fun i _ => hambient i.castSucc
  have hstabprod :
      0 < ∏ i : Fin r, (t + quadraticCoordinate (b i)) :=
    Finset.prod_pos fun i _ => hstabilizer i
  field_simp [ht.ne', hlast.ne', hcast.ne', hstabprod.ne']

theorem polynomial_partialFraction {r : ℕ}
    {x : Fin (r + 1) → ℝ} (hx : Function.Injective x)
    (P : Polynomial ℝ)
    (hdegree : P.degree <
      (Finset.univ : Finset (Fin (r + 1))).card)
    {z : ℝ} (hz : ∀ i : Fin (r + 1), z ≠ x i) :
    P.eval z / (∏ i : Fin (r + 1), (z - x i)) =
      ∑ i : Fin (r + 1),
        (P.eval (x i) /
          (∏ j ∈ Finset.univ.erase i, (x i - x j))) /
            (z - x i) := by
  classical
  have hinterpolate :
      P = Lagrange.interpolate
        (Finset.univ : Finset (Fin (r + 1))) x
        (fun i => P.eval (x i)) :=
    Lagrange.eq_interpolate hx.injOn hdegree
  have hvalue := Lagrange.eval_interpolate_not_at_node
    (s := (Finset.univ : Finset (Fin (r + 1))))
    (v := x) (x := z)
    (fun i => P.eval (x i))
    (fun i _ => hz i)
  rw [← hinterpolate] at hvalue
  have hprod : (∏ i : Fin (r + 1), (z - x i)) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro i _
    exact sub_ne_zero.mpr (hz i)
  have hnodal :
      (Lagrange.nodal
        (Finset.univ : Finset (Fin (r + 1))) x).eval z =
          ∏ i : Fin (r + 1), (z - x i) := by
    simp [Lagrange.nodal, Polynomial.eval_prod]
  rw [hnodal] at hvalue
  rw [hvalue, mul_div_cancel_left₀ _ hprod]
  apply Finset.sum_congr rfl
  intro i _
  rw [Lagrange.nodalWeight, Finset.prod_inv_distrib]
  ring

theorem stieltjesPartialFraction {r : ℕ}
    {a : Fin (r + 1) → ℝ} {b : Fin r → ℝ}
    (h : Interlacing a b) {t : ℝ} (ht : 0 < t) :
    (∏ i : Fin r, (t + quadraticCoordinate (b i))) /
        (∏ i : Fin (r + 1), (t + quadraticCoordinate (a i))) =
      ∑ i : Fin (r + 1),
        lagrangeWeight a b i / (t + quadraticCoordinate (a i)) := by
  classical
  let P := stabilizerPolynomial b
  have hdegree :
      P.degree < (Finset.univ : Finset (Fin (r + 1))).card := by
    rw [Polynomial.degree_eq_natDegree
      (stabilizerPolynomial_monic b).ne_zero,
      stabilizerPolynomial_natDegree]
    simp only [Finset.card_univ, Fintype.card_fin, Nat.cast_add,
      Nat.cast_one]
    exact_mod_cast Nat.lt_succ_self r
  have hraw := polynomial_partialFraction h.quadratic_injective P hdegree
    (z := -t) (fun i => by
      have hnode := h.ambient_quadratic_nonneg i
      linarith)
  have hrewrite :
      (∏ i : Fin r, (-t - quadraticCoordinate (b i))) /
          (∏ i : Fin (r + 1), (-t - quadraticCoordinate (a i))) =
        ∑ i : Fin (r + 1),
          lagrangeWeight a b i / (-t - quadraticCoordinate (a i)) := by
    convert hraw using 1
    · simp [P, stabilizerPolynomial, Polynomial.eval_prod]
    · apply Finset.sum_congr rfl
      intro i _
      rw [stabilizerPolynomial_eval,
        ← lagrangeDenominator_eq_prod_erase]
      rfl
  have hneg (u : ℝ) : -t - u = -(t + u) := by ring
  simp_rw [hneg] at hrewrite
  rw [Finset.prod_neg, Finset.prod_neg] at hrewrite
  simp only [Finset.card_univ, Fintype.card_fin] at hrewrite
  have hsign : (-1 : ℝ) ^ r ≠ 0 := pow_ne_zero _ (by norm_num)
  have hden :
      (∏ i : Fin (r + 1),
        (t + quadraticCoordinate (a i))) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro i _
    have hnode := h.ambient_quadratic_nonneg i
    exact ne_of_gt (by linarith)
  have hleft :
      ((-1 : ℝ) ^ r * (∏ i : Fin r,
          (t + quadraticCoordinate (b i)))) /
        ((-1 : ℝ) ^ (r + 1) *
          (∏ i : Fin (r + 1),
            (t + quadraticCoordinate (a i)))) =
        -((∏ i : Fin r, (t + quadraticCoordinate (b i))) /
          (∏ i : Fin (r + 1), (t + quadraticCoordinate (a i)))) := by
    rw [pow_succ]
    field_simp [hsign, hden]
  rw [hleft] at hrewrite
  simpa only [div_neg, Finset.sum_neg_distrib, neg_inj] using hrewrite

theorem exp_neg_stieltjesPhase_eq_lagrange_sum {r : ℕ}
    {a : Fin (r + 1) → ℝ} {b : Fin r → ℝ}
    (h : Interlacing a b) {t : ℝ} (ht : 0 < t) :
    Real.exp (-stieltjesPhase a b t) =
      ∑ i : Fin (r + 1),
        lagrangeWeight a b i *
          (t / (t + quadraticCoordinate (a i))) := by
  rw [exp_neg_stieltjesPhase_eq_product h ht]
  unfold stieltjesPhaseProduct
  rw [show t * (∏ i : Fin r, (t + quadraticCoordinate (b i))) /
      (∏ i : Fin (r + 1), (t + quadraticCoordinate (a i))) =
        t * ((∏ i : Fin r, (t + quadraticCoordinate (b i))) /
          (∏ i : Fin (r + 1), (t + quadraticCoordinate (a i)))) by ring]
  rw [stieltjesPartialFraction h ht, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem quadratic_spectralAtom_identity {u : ℝ} (hu : 0 ≤ u) :
    Real.sqrt
      (quadraticCoordinate u / (quadraticCoordinate u + 1 / 4)) =
        2 * spectralAtom u := by
  have hA : 0 ≤ quadraticCoordinate u := by
    unfold quadraticCoordinate
    positivity
  have hlinear : 0 < 1 + 2 * u := by linarith
  have hden : 0 < quadraticCoordinate u + 1 / 4 := by linarith
  have hroot :
      Real.sqrt (quadraticCoordinate u + 1 / 4) =
        (1 + 2 * u) / 2 := by
    have hsquare := Real.sq_sqrt hden.le
    have hnonneg := Real.sqrt_nonneg
      (quadraticCoordinate u + 1 / 4)
    have htarget :
        ((1 + 2 * u) / 2) ^ 2 = quadraticCoordinate u + 1 / 4 := by
      unfold quadraticCoordinate
      ring
    nlinarith
  rw [Real.sqrt_div hA, hroot]
  unfold spectralAtom
  field_simp

theorem stieltjesKernel_integrable
    (μ : Measure ℝ) [IsFiniteMeasure μ]
    {x : ℝ} (hx : 0 ≤ x)
    (hpositive : ∀ᵐ t ∂μ, 0 < t) :
    Integrable (fun t : ℝ => t / (t + x)) μ := by
  apply (integrable_const (α := ℝ) (μ := μ) (c := (1 : ℝ))).mono'
    (measurable_id.div (measurable_id.add measurable_const)).aestronglyMeasurable
  filter_upwards [hpositive] with t ht
  have hden : 0 < t + x := by linarith
  have hnonneg : 0 ≤ t / (t + x) := div_nonneg ht.le hden.le
  simp only [Pi.div_apply, Pi.add_apply, id_eq]
  rw [Real.norm_eq_abs, abs_of_nonneg hnonneg]
  simpa using (div_le_one hden).mpr (by linarith)

theorem exp_neg_stieltjesPhase_integrable {r : ℕ}
    {a : Fin (r + 1) → ℝ} {b : Fin r → ℝ}
    (h : Interlacing a b)
    (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hpositive : ∀ᵐ t ∂μ, 0 < t) :
    Integrable (fun t : ℝ => Real.exp (-stieltjesPhase a b t)) μ := by
  have hterm (i : Fin (r + 1)) :
      Integrable (fun t : ℝ =>
        lagrangeWeight a b i *
          (t / (t + quadraticCoordinate (a i)))) μ :=
    (stieltjesKernel_integrable μ (h.ambient_quadratic_nonneg i)
      hpositive).const_mul _
  apply (integrable_finsetSum _ (fun i _ => hterm i)).congr
  filter_upwards [hpositive] with t ht
  exact (exp_neg_stieltjesPhase_eq_lagrange_sum h ht).symm

theorem integral_exp_neg_stieltjesPhase_eq_one_sub_two_Gamma
    {r : ℕ} {a : Fin (r + 1) → ℝ} {b : Fin r → ℝ}
    (h : Interlacing a b)
    (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hpositive : ∀ᵐ t ∂μ, 0 < t)
    (hstieltjes : ∀ i : Fin (r + 1),
      (∫ t : ℝ, t / (t + quadraticCoordinate (a i)) ∂μ) =
        1 - 2 * spectralAtom (a i)) :
    (∫ t : ℝ, Real.exp (-stieltjesPhase a b t) ∂μ) =
      1 - 2 * Gamma a b := by
  have hterm (i : Fin (r + 1)) :
      Integrable (fun t : ℝ =>
        lagrangeWeight a b i *
          (t / (t + quadraticCoordinate (a i)))) μ :=
    (stieltjesKernel_integrable μ (h.ambient_quadratic_nonneg i)
      hpositive).const_mul _
  calc
    (∫ t : ℝ, Real.exp (-stieltjesPhase a b t) ∂μ) =
        ∫ t : ℝ, ∑ i : Fin (r + 1),
          lagrangeWeight a b i *
            (t / (t + quadraticCoordinate (a i))) ∂μ := by
          apply integral_congr_ae
          filter_upwards [hpositive] with t ht
          exact exp_neg_stieltjesPhase_eq_lagrange_sum h ht
    _ = ∑ i : Fin (r + 1),
          lagrangeWeight a b i *
            (∫ t : ℝ, t / (t + quadraticCoordinate (a i)) ∂μ) := by
          rw [integral_finsetSum _ (fun i _ => hterm i)]
          apply Finset.sum_congr rfl
          intro i _
          rw [integral_const_mul]
    _ = ∑ i : Fin (r + 1),
          lagrangeWeight a b i *
            (1 - 2 * spectralAtom (a i)) := by
          congr 1
          funext i
          rw [hstieltjes i]
    _ = 1 - 2 * Gamma a b := by
          unfold Gamma
          simp_rw [mul_sub, mul_one]
          rw [Finset.sum_sub_distrib, h.sum_lagrangeWeight]
          congr 1
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i _
          ring

def stieltjesLogAtom (x t : ℝ) : ℝ :=
  Real.log ((t + x) / t)

theorem stieltjesPhase_eq_logAtom_sum {r : ℕ}
    {a : Fin (r + 1) → ℝ} {b : Fin r → ℝ}
    (h : Interlacing a b) {t : ℝ} (ht : 0 < t) :
    stieltjesPhase a b t =
      (∑ i : Fin (r + 1),
        stieltjesLogAtom (quadraticCoordinate (a i)) t) -
        ∑ i : Fin r,
          stieltjesLogAtom (quadraticCoordinate (b i)) t := by
  rw [stieltjesPhase_eq_log_sum h ht, Fin.sum_univ_castSucc]
  have hfactor (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
      Real.log ((t + x) / (t + y)) =
        stieltjesLogAtom x t - stieltjesLogAtom y t := by
    unfold stieltjesLogAtom
    rw [Real.log_div (by linarith) (by linarith),
      Real.log_div (by linarith) ht.ne',
      Real.log_div (by linarith) ht.ne']
    ring
  simp_rw [hfactor _ _ (h.ambient_quadratic_nonneg _)
    (h.stabilizer_quadratic_pos _).le]
  unfold stieltjesLogAtom
  rw [Finset.sum_sub_distrib]
  ring

theorem stieltjesLogAtom_integrable_of_log
    (μ : Measure ℝ) [IsFiniteMeasure μ]
    {x : ℝ} (hx : 0 ≤ x)
    (hsupport : ∀ᵐ t ∂μ, 0 < t ∧ t ≤ 1)
    (hlog : Integrable (fun t : ℝ => Real.log t) μ) :
    Integrable (stieltjesLogAtom x) μ := by
  rcases hx.eq_or_lt with rfl | hx
  · have hzero : stieltjesLogAtom 0 = (0 : ℝ → ℝ) := by
      funext t
      by_cases ht : t = 0 <;> simp [stieltjesLogAtom, ht]
    rw [hzero]
    exact integrable_zero _ _ _
  · let C : ℝ := max |Real.log x| |Real.log (1 + x)|
    have hshift : Integrable (fun t : ℝ => Real.log (t + x)) μ := by
      apply (integrable_const (α := ℝ) (μ := μ) (c := C)).mono'
        (measurable_id.add measurable_const).log.aestronglyMeasurable
      filter_upwards [hsupport] with t ht
      have htx : 0 < t + x := add_pos ht.1 hx
      have hone : 0 < 1 + x := by linarith
      have hlower : Real.log x ≤ Real.log (t + x) :=
        Real.strictMonoOn_log.monotoneOn
          (show x ∈ Set.Ioi 0 from hx)
          (show t + x ∈ Set.Ioi 0 from htx)
          (by linarith [ht.1])
      have hupper : Real.log (t + x) ≤ Real.log (1 + x) :=
        Real.strictMonoOn_log.monotoneOn
          (show t + x ∈ Set.Ioi 0 from htx)
          (show 1 + x ∈ Set.Ioi 0 from hone)
          (by linarith [ht.2])
      simp only [Pi.add_apply, id_eq]
      change |Real.log (t + x)| ≤ C
      apply (abs_le).2
      constructor
      · exact (neg_le_neg (le_max_left _ _)).trans
          ((neg_abs_le (Real.log x)).trans hlower)
      · exact hupper.trans
          ((le_abs_self _).trans (le_max_right _ _))
    apply (hshift.sub hlog).congr
    filter_upwards [hsupport] with t ht
    unfold stieltjesLogAtom
    exact (Real.log_div (by linarith) ht.1.ne').symm

theorem stieltjesPhase_integrable_of_logAtoms {r : ℕ}
    {a : Fin (r + 1) → ℝ} {b : Fin r → ℝ}
    (h : Interlacing a b)
    (μ : Measure ℝ)
    (hpositive : ∀ᵐ t ∂μ, 0 < t)
    (ha : ∀ i : Fin (r + 1),
      Integrable (stieltjesLogAtom (quadraticCoordinate (a i))) μ)
    (hb : ∀ i : Fin r,
      Integrable (stieltjesLogAtom (quadraticCoordinate (b i))) μ) :
    Integrable (stieltjesPhase a b) μ := by
  apply ((integrable_finsetSum _ (fun i _ => ha i)).sub
    (integrable_finsetSum _ (fun i _ => hb i))).congr
  filter_upwards [hpositive] with t ht
  exact (stieltjesPhase_eq_logAtom_sum h ht).symm

theorem integral_stieltjesPhase_eq_two_log_mul_Phi {r : ℕ}
    {a : Fin (r + 1) → ℝ} {b : Fin r → ℝ}
    (h : Interlacing a b)
    (μ : Measure ℝ)
    (hpositive : ∀ᵐ t ∂μ, 0 < t)
    (ha : ∀ i : Fin (r + 1),
      Integrable (stieltjesLogAtom (quadraticCoordinate (a i))) μ)
    (hb : ∀ i : Fin r,
      Integrable (stieltjesLogAtom (quadraticCoordinate (b i))) μ)
    (hma : ∀ i : Fin (r + 1),
      (∫ t : ℝ, stieltjesLogAtom (quadraticCoordinate (a i)) t ∂μ) =
        2 * Real.log 2 * MetricCodes.sphericalEntropy (a i))
    (hmb : ∀ i : Fin r,
      (∫ t : ℝ, stieltjesLogAtom (quadraticCoordinate (b i)) t ∂μ) =
        2 * Real.log 2 * MetricCodes.sphericalEntropy (b i)) :
    (∫ t : ℝ, stieltjesPhase a b t ∂μ) =
      2 * Real.log 2 * Phi a b := by
  have hasum : Integrable (fun t : ℝ =>
      ∑ i : Fin (r + 1),
        stieltjesLogAtom (quadraticCoordinate (a i)) t) μ :=
    integrable_finsetSum _ (fun i _ => ha i)
  have hbsum : Integrable (fun t : ℝ =>
      ∑ i : Fin r,
        stieltjesLogAtom (quadraticCoordinate (b i)) t) μ :=
    integrable_finsetSum _ (fun i _ => hb i)
  calc
    (∫ t : ℝ, stieltjesPhase a b t ∂μ) =
        ∫ t : ℝ,
          ((∑ i : Fin (r + 1),
            stieltjesLogAtom (quadraticCoordinate (a i)) t) -
              ∑ i : Fin r,
                stieltjesLogAtom (quadraticCoordinate (b i)) t) ∂μ := by
          apply integral_congr_ae
          filter_upwards [hpositive] with t ht
          exact stieltjesPhase_eq_logAtom_sum h ht
    _ = (∑ i : Fin (r + 1),
          ∫ t : ℝ, stieltjesLogAtom (quadraticCoordinate (a i)) t ∂μ) -
            ∑ i : Fin r,
              ∫ t : ℝ, stieltjesLogAtom (quadraticCoordinate (b i)) t ∂μ := by
          rw [integral_sub hasum hbsum,
            integral_finsetSum _ (fun i _ => ha i),
            integral_finsetSum _ (fun i _ => hb i)]
    _ = 2 * Real.log 2 * Phi a b := by
          simp_rw [hma, hmb]
          unfold Phi
          rw [← Finset.mul_sum, ← Finset.mul_sum]
          ring

end

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators

theorem sphericalEntropy_naturalLogIdentity (u : ℝ) :
    2 * ((1 + u) * Real.log (1 + u) - u * Real.log u) =
      2 * Real.log 2 * MetricCodes.sphericalEntropy u := by
  have htwo : Real.log (2 : ℝ) ≠ 0 :=
    (Real.log_pos (by norm_num)).ne'
  unfold MetricCodes.sphericalEntropy Real.logb
  field_simp

theorem comparisonLogAtom_moment {u : ℝ} (hu : 0 ≤ u) :
    (∫ t : ℝ,
      stieltjesLogAtom (quadraticCoordinate u) t
        ∂Entropy.comparisonMeasure) =
      2 * Real.log 2 * MetricCodes.sphericalEntropy u := by
  change (∫ t : ℝ,
    Real.log ((t + u * (1 + u)) / t)
      ∂Entropy.comparisonMeasure) = _
  rw [Entropy.comparison_logAtom_integral hu]
  exact sphericalEntropy_naturalLogIdentity u

theorem comparisonMeasure_ae_positive_le_one :
    ∀ᵐ t ∂Entropy.comparisonMeasure, 0 < t ∧ t ≤ 1 := by
  filter_upwards [Entropy.comparisonMeasure_ae_mem_Ioo] with t ht
  constructor
  · exact ht.1
  · have hendpoint : Entropy.endpoint = (1 / 4 : ℝ) := rfl
    rw [hendpoint] at ht
    linarith [ht.2]

theorem arcsineMeasure_ae_positive :
    ∀ᵐ t ∂Entropy.arcsineMeasure, 0 < t := by
  filter_upwards [Entropy.arcsineMeasure_ae_mem_Ioo] with t ht
  exact ht.1

theorem stieltjesPhase_comparison_integrable {r : ℕ}
    {a : Fin (r + 1) → ℝ} {b : Fin r → ℝ}
    (h : Interlacing a b)
    (hlogMoment :
      (∫ t : ℝ, Real.log t ∂Entropy.comparisonMeasure) = -2) :
    Integrable (stieltjesPhase a b) Entropy.comparisonMeasure := by
  have hlog := Entropy.comparison_log_integrable_of_logMoment hlogMoment
  apply stieltjesPhase_integrable_of_logAtoms h
    Entropy.comparisonMeasure
    (comparisonMeasure_ae_positive_le_one.mono (fun _ h => h.1))
  · intro i
    exact stieltjesLogAtom_integrable_of_log
      Entropy.comparisonMeasure (h.ambient_quadratic_nonneg i)
      comparisonMeasure_ae_positive_le_one hlog
  · intro i
    exact stieltjesLogAtom_integrable_of_log
      Entropy.comparisonMeasure (h.stabilizer_quadratic_pos i).le
      comparisonMeasure_ae_positive_le_one hlog

theorem exp_neg_stieltjesPhase_arcsine_integrable {r : ℕ}
    {a : Fin (r + 1) → ℝ} {b : Fin r → ℝ}
    (h : Interlacing a b) :
    Integrable (fun t : ℝ => Real.exp (-stieltjesPhase a b t))
      Entropy.arcsineMeasure :=
  exp_neg_stieltjesPhase_integrable h Entropy.arcsineMeasure
    arcsineMeasure_ae_positive

theorem stieltjesPhase_arcsine_normalizer {r : ℕ}
    {a : Fin (r + 1) → ℝ} {b : Fin r → ℝ}
    (h : Interlacing a b)
    (harcsine : ∀ x : ℝ, 0 ≤ x →
      (∫ t : ℝ, t / (t + x) ∂Entropy.arcsineMeasure) =
        1 - Real.sqrt (x / (x + 1 / 4))) :
    Entropy.phaseNormalizer (stieltjesPhase a b) =
      1 - 2 * Gamma a b := by
  unfold Entropy.phaseNormalizer
  apply integral_exp_neg_stieltjesPhase_eq_one_sub_two_Gamma h
    Entropy.arcsineMeasure arcsineMeasure_ae_positive
  intro i
  rw [harcsine (quadraticCoordinate (a i))
    (h.ambient_quadratic_nonneg i),
    quadratic_spectralAtom_identity (h.ambient_nonneg i)]

theorem stieltjesPhase_comparison_moment {r : ℕ}
    {a : Fin (r + 1) → ℝ} {b : Fin r → ℝ}
    (h : Interlacing a b)
    (hlogMoment :
      (∫ t : ℝ, Real.log t ∂Entropy.comparisonMeasure) = -2)
    (hcomparison : ∀ u : ℝ, 0 ≤ u →
      (∫ t : ℝ,
        stieltjesLogAtom (quadraticCoordinate u) t
          ∂Entropy.comparisonMeasure) =
        2 * Real.log 2 * MetricCodes.sphericalEntropy u) :
    (∫ t : ℝ, stieltjesPhase a b t ∂Entropy.comparisonMeasure) =
      2 * Real.log 2 * Phi a b := by
  have hlog := Entropy.comparison_log_integrable_of_logMoment hlogMoment
  apply integral_stieltjesPhase_eq_two_log_mul_Phi h
    Entropy.comparisonMeasure
    (comparisonMeasure_ae_positive_le_one.mono (fun _ h => h.1))
  · intro i
    exact stieltjesLogAtom_integrable_of_log
      Entropy.comparisonMeasure (h.ambient_quadratic_nonneg i)
      comparisonMeasure_ae_positive_le_one hlog
  · intro i
    exact stieltjesLogAtom_integrable_of_log
      Entropy.comparisonMeasure (h.stabilizer_quadratic_pos i).le
      comparisonMeasure_ae_positive_le_one hlog
  · intro i
    exact hcomparison (a i) (h.ambient_nonneg i)
  · intro i
    exact hcomparison (b i) (h.stabilizer_pos i).le

theorem hierarchyPackingObjective_le_criticalExponent_of_betaIntegrals
    {r : ℕ} {a : Fin (r + 1) → ℝ} {b : Fin r → ℝ}
    (h : Interlacing a b)
    (hlogMoment :
      (∫ t : ℝ, Real.log t ∂Entropy.comparisonMeasure) = -2)
    (harcsine : ∀ x : ℝ, 0 ≤ x →
      (∫ t : ℝ, t / (t + x) ∂Entropy.arcsineMeasure) =
        1 - Real.sqrt (x / (x + 1 / 4)))
    (hcomparison : ∀ u : ℝ, 0 ≤ u →
      (∫ t : ℝ,
        stieltjesLogAtom (quadraticCoordinate u) t
          ∂Entropy.comparisonMeasure) =
        2 * Real.log 2 * MetricCodes.sphericalEntropy u) :
    hierarchyPackingObjective a b ≤ CohnElkies.criticalBinaryExponent := by
  exact Entropy.packingObjective_le_limitingPackingExponent_of_logMoment
    hlogMoment
    (stieltjesPhase_comparison_integrable h hlogMoment)
    (exp_neg_stieltjesPhase_arcsine_integrable h)
    (stieltjesPhase_arcsine_normalizer h harcsine)
    (stieltjesPhase_comparison_moment h hlogMoment hcomparison)

theorem hierarchyPackingExponent_le_criticalExponent_of_betaIntegrals
    (hlogMoment :
      (∫ t : ℝ, Real.log t ∂Entropy.comparisonMeasure) = -2)
    (harcsine : ∀ x : ℝ, 0 ≤ x →
      (∫ t : ℝ, t / (t + x) ∂Entropy.arcsineMeasure) =
        1 - Real.sqrt (x / (x + 1 / 4)))
    (hcomparison : ∀ u : ℝ, 0 ≤ u →
      (∫ t : ℝ,
        stieltjesLogAtom (quadraticCoordinate u) t
          ∂Entropy.comparisonMeasure) =
        2 * Real.log 2 * MetricCodes.sphericalEntropy u) :
    hierarchyPackingExponent ≤
      (CohnElkies.criticalBinaryExponent : EReal) := by
  apply hierarchyPackingExponent_le_of_forall
  intro r a b h _
  exact hierarchyPackingObjective_le_criticalExponent_of_betaIntegrals
    h hlogMoment harcsine hcomparison

theorem arcsineMeasure_stieltjesKernel {x : ℝ} (hx : 0 ≤ x) :
    (∫ t : ℝ, t / (t + x) ∂Entropy.arcsineMeasure) =
      1 - Real.sqrt (x / (x + 1 / 4)) := by
  simpa [Entropy.arcsineMeasure] using
    ArcsineTransform.arcsine_integral_self_div_add hx

theorem hierarchyPackingExponent_le_criticalExponent :
    hierarchyPackingExponent ≤
      (CohnElkies.criticalBinaryExponent : EReal) :=
  hierarchyPackingExponent_le_criticalExponent_of_betaIntegrals
    Entropy.comparison_logMoment
    (fun _ hx => arcsineMeasure_stieltjesKernel hx)
    (fun _ hu => comparisonLogAtom_moment hu)

end

noncomputable section

theorem hierarchyPackingExponent_eq_criticalBinaryExponent :
    hierarchyPackingExponent = (CohnElkies.criticalBinaryExponent : EReal) :=
  le_antisymm hierarchyPackingExponent_le_criticalExponent
    MetricCodes.Spherical.HigherHierarchyChebyshev.Asymptotic.criticalExponent_le_hierarchyPackingExponent

end

end HigherHierarchy

end Spherical

end MetricCodes
