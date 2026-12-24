import Vendor.Whole.Dec24.MetricCodes.Part04
-- PORT: lines 36367 to 59113 of the source file (MetricCodes.lean); the file is split at top-level boundaries,
-- and the top-level options set before line 36367 are set again here.
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unnecessarySimpa false

namespace MetricCodes

namespace Spherical

noncomputable section

open Filter Topology

namespace MaximalCodeBounds

theorem exists_sphericalCode_card_eq_number_toNat
    {n : ℕ} {s : ℝ} (hs : s < 1) :
    ∃ C : SpherePacking.SphericalCode n s,
      C.points.card = (SpherePacking.sphericalCodeNumber n s).toNat := by
  obtain ⟨C, hC⟩ := SpherePacking.exists_maximal_sphericalCode hs
  refine ⟨C, ?_⟩
  simpa using congrArg ENat.toNat hC

theorem sphericalCodeNumber_toNat_lt_iff
    {n : ℕ} {s B : ℝ} (hs : s < 1) :
    ((SpherePacking.sphericalCodeNumber n s).toNat : ℝ) < B ↔
      ∀ C : SpherePacking.SphericalCode n s, (C.points.card : ℝ) < B := by
  constructor
  · intro h C
    have hnumber :
        ((SpherePacking.sphericalCodeNumber n s).toNat : ℕ∞) =
          SpherePacking.sphericalCodeNumber n s :=
      ENat.coe_toNat (ne_of_lt (SpherePacking.sphericalCodeNumber_lt_top hs))
    have hcard : C.points.card ≤
        (SpherePacking.sphericalCodeNumber n s).toNat := by
      exact_mod_cast hnumber.symm ▸ SpherePacking.sphericalCode_card_le_number C
    exact lt_of_le_of_lt (by exact_mod_cast hcard) h
  · intro h
    obtain ⟨C, hC⟩ := exists_sphericalCode_card_eq_number_toNat hs
    simpa only [hC] using h C

end MaximalCodeBounds

end

noncomputable section

open Filter Topology
open scoped Topology

namespace HigherHierarchy

theorem exists_oneRow_certificate_better_than_levelZero
    {s a : ℝ} (ha : 0 < a)
    (hspectral : s < 2 * spectralAtom a) :
    ∃ A b : ℝ, 0 < b ∧ b < A ∧
      s < 2 * MetricCodes.Gamma A b ∧
      MetricCodes.sphericalEntropy A - MetricCodes.sphericalEntropy b <
        MetricCodes.sphericalEntropy a := by
  have hgamma := MetricCodes.Spherical.eventually_Gamma_improvement ha
  have hentropy := MetricCodes.Spherical.eventually_sphericalEntropy_improvement ha
  have hclassical : MetricCodes.Gamma a 0 = spectralAtom a := by
    simpa [spectralAtom, quadraticCoordinate] using
      (MetricCodes.Spherical.Gamma_zero ha)
  have hslope := MetricCodes.Spherical.sphericalImprovementSlope_gt_one ha
  have hgood :
      ∀ᶠ b : ℝ in 𝓝[>] 0,
        0 < b ∧
          b < MetricCodes.Spherical.sphericalImprovementPath a b ∧
          s < 2 * MetricCodes.Gamma
            (MetricCodes.Spherical.sphericalImprovementPath a b) b ∧
          MetricCodes.sphericalEntropy
              (MetricCodes.Spherical.sphericalImprovementPath a b) -
            MetricCodes.sphericalEntropy b < MetricCodes.sphericalEntropy a := by
    filter_upwards [hgamma, hentropy, self_mem_nhdsWithin]
      with b hγ hbentropy (hb : 0 < b)
    refine ⟨hb, ?_, ?_, hbentropy⟩
    · unfold MetricCodes.Spherical.sphericalImprovementPath
      nlinarith [mul_pos (sub_pos.mpr hslope) hb]
    · rw [hclassical] at hγ
      nlinarith
  obtain ⟨b, hb, hba, hgap, hcost⟩ := hgood.exists
  exact ⟨MetricCodes.Spherical.sphericalImprovementPath a b,
    b, hb, hba, hgap, hcost⟩

theorem eventually_sphericalCode_card_lt_levelZero
    {s : ℝ} (hs : 0 < s) (hs' : s < 1)
    (a : Fin 1 → ℝ) (b : Fin 0 → ℝ)
    (hinterlacing : Interlacing a b)
    (hspectral : s < 2 * Gamma a b) :
    ∀ᶠ n : ℕ in atTop, ∀ C : SpherePacking.SphericalCode n s,
      (C.points.card : ℝ) <
        (2 : ℝ) ^ (Phi a b * (n : ℝ)) := by
  have ha_nonneg : 0 ≤ a 0 := hinterlacing.ambient_nonneg 0
  have ha : 0 < a 0 := by
    by_contra hnot
    have hazero : a 0 = 0 := le_antisymm (le_of_not_gt hnot) ha_nonneg
    rw [Gamma_zero, hazero] at hspectral
    norm_num [spectralAtom, quadraticCoordinate] at hspectral
    linarith
  rw [Gamma_zero] at hspectral
  obtain ⟨A, B, hB, hBA, hgap, hcost⟩ :=
    exists_oneRow_certificate_better_than_levelZero ha hspectral
  rw [Phi_zero]
  exact MetricCodes.Spherical.GeneralSpectral.eventually_sphericalCode_card_lt_rpow
    hs' hB hBA hgap hcost

end HigherHierarchy

end

noncomputable section

set_option autoImplicit false

open Filter Topology
open scoped Topology

theorem zero_fibre_spectral_iff_classicalThreshold_lt
    {s a : ℝ} (hs : 0 < s) (hs' : s < 1) (ha : 0 < a) :
    s < 2 * MetricCodes.Gamma a 0 ↔ MetricCodes.classicalThreshold s < a := by
  have hvariance : 0 < a * (1 + a) := by positivity
  have hroot : 0 < Real.sqrt (a * (1 + a)) :=
    Real.sqrt_pos.mpr hvariance
  have hroot_sq := Real.sq_sqrt hvariance.le
  have hradical : 0 < 1 - s ^ 2 := by nlinarith
  have hclassical : 0 < Real.sqrt (1 - s ^ 2) :=
    Real.sqrt_pos.mpr hradical
  have hclassical_sq := Real.sq_sqrt hradical.le
  have hlinear : 0 < 1 + 2 * a := by positivity
  rw [Gamma_zero ha]
  have hleft :
      s < 2 * (Real.sqrt (a * (1 + a)) / (1 + 2 * a)) ↔
        s * (1 + 2 * a) < 2 * Real.sqrt (a * (1 + a)) := by
    rw [← mul_div_assoc, lt_div_iff₀ hlinear]
  rw [hleft]
  have hsquares :
      (Real.sqrt (1 - s ^ 2) * (1 + 2 * a)) ^ 2 - 1 =
        (2 * Real.sqrt (a * (1 + a))) ^ 2 -
          (s * (1 + 2 * a)) ^ 2 := by
    rw [mul_pow, hclassical_sq, mul_pow, hroot_sq]
    ring
  have hcompare :
      s * (1 + 2 * a) < 2 * Real.sqrt (a * (1 + a)) ↔
        1 < Real.sqrt (1 - s ^ 2) * (1 + 2 * a) := by
    constructor
    · intro h
      have hsq := (sq_lt_sq₀
        (mul_nonneg hs.le hlinear.le)
        (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hroot.le)).mpr h
      apply (sq_lt_sq₀ (by norm_num : (0 : ℝ) ≤ 1)
        (mul_nonneg hclassical.le hlinear.le)).mp
      nlinarith [hsquares]
    · intro h
      have hsq := (sq_lt_sq₀ (by norm_num : (0 : ℝ) ≤ 1)
        (mul_nonneg hclassical.le hlinear.le)).mpr h
      apply (sq_lt_sq₀
        (mul_nonneg hs.le hlinear.le)
        (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hroot.le)).mp
      nlinarith [hsquares]
  rw [hcompare]
  unfold MetricCodes.classicalThreshold
  constructor
  · intro h
    have hdiv : 1 / Real.sqrt (1 - s ^ 2) < 1 + 2 * a := by
      apply (div_lt_iff₀ hclassical).mpr
      nlinarith
    linarith
  · intro h
    have hdiv : 1 / Real.sqrt (1 - s ^ 2) < 1 + 2 * a := by
      linarith
    have hmul := (div_lt_iff₀ hclassical).mp hdiv
    nlinarith

theorem boundaryQuadratic_pos_iff_classicalThreshold_lt
    {s a : ℝ} (hs : 0 < s) (hs' : s < 1) (ha : 0 < a) :
    0 < boundaryQuadratic s a ↔ MetricCodes.classicalThreshold s < a := by
  have hzero := spectral_iff_quadratic (s := s) (a := a) (b := 0) ha
  simp only [zero_mul] at hzero
  exact hzero.symm.trans
    (zero_fibre_spectral_iff_classicalThreshold_lt hs hs' ha)

theorem boundaryDegree_lt_longitudinal
    {s a : ℝ} (hs : 0 < s) (ha : 0 < a)
    (hquadratic : 0 < boundaryQuadratic s a) :
    boundaryDegree s a < a := by
  have hb := boundaryDegree_pos hquadratic
  have heq := boundaryDegree_mul_one_add hquadratic.le
  have hroot : 0 < Real.sqrt (a * (1 + a)) := by positivity
  have hstrict : boundaryQuadratic s a < a * (1 + a) := by
    unfold boundaryQuadratic
    have hterm : 0 < (s / 2) * (1 + 2 * a) *
        Real.sqrt (a * (1 + a)) := by positivity
    linarith
  nlinarith [sq_nonneg (a - boundaryDegree s a)]

theorem feasible_iff_boundary
    {s a b : ℝ} (hs : 0 < s) (hs' : s < 1) :
    Feasible s a b ↔
      MetricCodes.classicalThreshold s < a ∧
        0 < b ∧ b < boundaryDegree s a := by
  constructor
  · rintro ⟨hb, hba, hspectral⟩
    have ha : 0 < a := hb.trans hba
    have hquadratic : 0 < boundaryQuadratic s a := by
      have hstrict := (spectral_iff_quadratic ha).mp hspectral
      nlinarith [mul_pos hb (by linarith : 0 < 1 + b)]
    exact ⟨(boundaryQuadratic_pos_iff_classicalThreshold_lt
      hs hs' ha).mp hquadratic, hb,
      (quadratic_iff_boundaryDegree hb.le hquadratic).mp
        ((spectral_iff_quadratic ha).mp hspectral)⟩
  · rintro ⟨hthreshold, hb, hboundary⟩
    have hthreshold_pos := MetricCodes.classicalThreshold_pos hs hs'
    have ha : 0 < a := hthreshold_pos.trans hthreshold
    have hquadratic :=
      (boundaryQuadratic_pos_iff_classicalThreshold_lt
        hs hs' ha).mpr hthreshold
    have hba : b < a := hboundary.trans
      (boundaryDegree_lt_longitudinal hs ha hquadratic)
    refine ⟨hb, hba, (spectral_iff_quadratic ha).mpr ?_⟩
    exact (quadratic_iff_boundaryDegree hb.le hquadratic).mpr
      hboundary

def boundaryRateSet (s : ℝ) : Set ℝ :=
  {r | ∃ a : ℝ, MetricCodes.classicalThreshold s < a ∧
    r = MetricCodes.sphericalEntropy a -
      MetricCodes.sphericalEntropy (boundaryDegree s a)}

def boundaryVariationalRate (s : ℝ) : ℝ :=
  sInf (boundaryRateSet s)

theorem boundaryRateSet_bddBelow
    {s : ℝ} (hs : 0 < s) (hs' : s < 1) :
    BddBelow (boundaryRateSet s) := by
  refine ⟨0, ?_⟩
  rintro r ⟨a, hthreshold, rfl⟩
  have ha := (MetricCodes.classicalThreshold_pos hs hs').trans hthreshold
  have hquadratic :=
    (boundaryQuadratic_pos_iff_classicalThreshold_lt
      hs hs' ha).mpr hthreshold
  exact sphericalEntropy_sub_nonneg
    (boundaryDegree_pos hquadratic).le
    (boundaryDegree_lt_longitudinal hs ha hquadratic).le

theorem variationalRate_le_boundaryObjective
    {s a : ℝ} (hs : 0 < s) (hs' : s < 1)
    (hthreshold : MetricCodes.classicalThreshold s < a) :
    variationalRate s ≤
      MetricCodes.sphericalEntropy a -
        MetricCodes.sphericalEntropy (boundaryDegree s a) := by
  have ha := (MetricCodes.classicalThreshold_pos hs hs').trans hthreshold
  have hquadratic :=
    (boundaryQuadratic_pos_iff_classicalThreshold_lt
      hs hs' ha).mpr hthreshold
  have hpositive := boundaryDegree_pos hquadratic
  let endpoint : ℝ := boundaryDegree s a
  let F : Filter ℝ := 𝓝[<] endpoint
  have hlimit :
      Tendsto
        (fun b : ℝ =>
          MetricCodes.sphericalEntropy a - MetricCodes.sphericalEntropy b)
        F (𝓝 (MetricCodes.sphericalEntropy a -
          MetricCodes.sphericalEntropy endpoint)) := by
    have hcontinuous : Continuous
        (fun b : ℝ =>
          MetricCodes.sphericalEntropy a - MetricCodes.sphericalEntropy b) :=
      continuous_const.sub sphericalEntropy_continuous
    exact hcontinuous.continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds
  have hbound :
      ∀ᶠ b : ℝ in F,
        variationalRate s ≤
          MetricCodes.sphericalEntropy a - MetricCodes.sphericalEntropy b := by
    have hpos : ∀ᶠ b : ℝ in F, 0 < b :=
      nhdsWithin_le_nhds (lt_mem_nhds hpositive)
    filter_upwards [hpos, self_mem_nhdsWithin]
      with b hb (hupper : b < endpoint)
    apply variationalRate_le_of_feasible
    apply (feasible_iff_boundary hs hs').mpr
    exact ⟨hthreshold, hb, hupper⟩
  exact ge_of_tendsto hlimit hbound

theorem variationalRate_eq_boundaryVariationalRate
    {s : ℝ} (hs : 0 < s) (hs' : s < 1) :
    variationalRate s = boundaryVariationalRate s := by
  have hnonempty := rateSet_nonempty_of_interior hs hs'
  apply le_antisymm
  · unfold boundaryVariationalRate
    apply le_csInf
    · obtain ⟨r, a, b, hfeasible, hr⟩ := hnonempty
      have hdomain := (feasible_iff_boundary hs hs').mp hfeasible
      exact ⟨MetricCodes.sphericalEntropy a -
        MetricCodes.sphericalEntropy (boundaryDegree s a),
        a, hdomain.1, rfl⟩
    · rintro r ⟨a, hthreshold, rfl⟩
      exact variationalRate_le_boundaryObjective hs hs' hthreshold
  · unfold variationalRate
    apply le_csInf hnonempty
    rintro r ⟨a, b, hfeasible, rfl⟩
    have hdomain := (feasible_iff_boundary hs hs').mp hfeasible
    have ha : 0 < a := hfeasible.1.trans hfeasible.2.1
    have hquadratic :=
      (boundaryQuadratic_pos_iff_classicalThreshold_lt
        hs hs' ha).mpr hdomain.1
    calc
      boundaryVariationalRate s ≤
          MetricCodes.sphericalEntropy a -
            MetricCodes.sphericalEntropy (boundaryDegree s a) := by
        exact csInf_le (boundaryRateSet_bddBelow hs hs')
          ⟨a, hdomain.1, rfl⟩
      _ ≤ MetricCodes.sphericalEntropy a - MetricCodes.sphericalEntropy b := by
        apply sub_le_sub_left
        exact sphericalEntropy_strictMono.monotoneOn
          hdomain.2.1.le
          (boundaryDegree_pos hquadratic).le
          hdomain.2.2.le

end

noncomputable section

open Filter Topology
open scoped Topology

theorem sphericalEntropy_upper_logb_add
    {a : ℝ} (ha : 0 < a) :
    MetricCodes.sphericalEntropy a ≤
      Real.logb 2 (1 + a) + 1 / Real.log 2 := by
  rw [sphericalEntropy_eq_logb_add_mul_logb ha]
  have hlog := Real.log_le_sub_one_of_pos
    (show 0 < (1 + a) / a by positivity)
  have hlogtwo : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hone : a * (((1 + a) / a) - 1) = 1 := by
    field_simp
    ring
  have hupper : a * Real.log ((1 + a) / a) ≤ 1 := by
    calc
      a * Real.log ((1 + a) / a) ≤
          a * (((1 + a) / a) - 1) :=
        mul_le_mul_of_nonneg_left hlog ha.le
      _ = 1 := hone
  unfold Real.logb
  have hfraction :
      a * (Real.log ((1 + a) / a) / Real.log 2) ≤
        1 / Real.log 2 := by
    rw [← mul_div_assoc]
    exact (div_le_div_iff_of_pos_right hlogtwo).mpr hupper
  linarith

end

noncomputable section

open scoped InnerProductSpace Topology

namespace SidelnikovLocalization

def sliceCost (s t : ℝ) : ℝ :=
  (1 / 2 : ℝ) * Real.logb 2 ((1 - t) / (1 - s))

theorem sliceCost_nonneg {s t : ℝ}
    (hts : t ≤ s) (hs : s < 1) :
    0 ≤ sliceCost s t := by
  unfold sliceCost
  apply mul_nonneg (by norm_num)
  apply Real.logb_nonneg (by norm_num : (1 : ℝ) < 2)
  exact (le_div_iff₀ (by linarith)).2 (by linarith)

@[simp] theorem sliceCost_self {s : ℝ} (hs : s < 1) :
    sliceCost s s = 0 := by
  unfold sliceCost
  rw [div_self (by linarith : 1 - s ≠ 0)]
  simp

def localizedEnvelope (κ : ℝ → ℝ) (s : ℝ) : ℝ :=
  sInf ((fun t => κ t + sliceCost s t) '' Set.Icc 0 s)

theorem localizedEnvelope_bddBelow {κ : ℝ → ℝ} {s : ℝ}
    (hs : s < 1)
    (hκ : ∀ t ∈ Set.Icc (0 : ℝ) s, 0 ≤ κ t) :
    BddBelow ((fun t => κ t + sliceCost s t) '' Set.Icc 0 s) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨t, ht, rfl⟩
  exact add_nonneg (hκ t ht) (sliceCost_nonneg ht.2 hs)

theorem localizedEnvelope_le {κ : ℝ → ℝ} {s t : ℝ}
    (hs : s < 1) (ht : t ∈ Set.Icc (0 : ℝ) s)
    (hκ : ∀ x ∈ Set.Icc (0 : ℝ) s, 0 ≤ κ x) :
    localizedEnvelope κ s ≤ κ t + sliceCost s t := by
  exact csInf_le (localizedEnvelope_bddBelow hs hκ)
    ⟨t, ht, rfl⟩

end SidelnikovLocalization

end

namespace HigherHierarchy

noncomputable section

open Filter Topology
open scoped BigOperators Topology

def appendAmbient {r : ℕ} (a : Fin (r + 1) → ℝ) : Fin (r + 2) → ℝ :=
  Fin.snoc a 0

def appendStabilizer {r : ℕ} (b : Fin r → ℝ) (ε : ℝ) : Fin (r + 1) → ℝ :=
  Fin.snoc b ε

theorem interlacing_append {r : ℕ}
    {a : Fin (r + 1) → ℝ} {b : Fin r → ℝ}
    (h : Interlacing a b) {ε : ℝ}
    (hε : 0 < ε) (hεa : ε < a (Fin.last r)) :
    Interlacing (appendAmbient a) (appendStabilizer b ε) := by
  constructor
  · simp [appendAmbient]
  · intro i
    induction i using Fin.lastCases with
    | last =>
        simpa [appendAmbient, appendStabilizer] using ⟨hεa, hε⟩
    | cast i =>
        simpa [appendAmbient, appendStabilizer, ← Fin.castSucc_succ] using h.2 i

theorem lagrangeNumerator_append_castSucc {r : ℕ}
    (a : Fin (r + 1) → ℝ) (b : Fin r → ℝ)
    (ε : ℝ) (i : Fin (r + 1)) :
    lagrangeNumerator (appendAmbient a) (appendStabilizer b ε) i.castSucc =
      lagrangeNumerator a b i *
        (quadraticCoordinate (a i) - quadraticCoordinate ε) := by
  unfold lagrangeNumerator appendAmbient appendStabilizer
  rw [Fin.prod_univ_castSucc]
  simp

theorem lagrangeDenominator_append_castSucc {r : ℕ}
    (a : Fin (r + 1) → ℝ) (i : Fin (r + 1)) :
    lagrangeDenominator (appendAmbient a) i.castSucc =
      lagrangeDenominator a i * quadraticCoordinate (a i) := by
  unfold lagrangeDenominator appendAmbient
  rw [Fin.prod_univ_castSucc]
  simp [Fin.castSucc_succAbove_castSucc,
    Fin.succAbove_ne_last_last (Fin.castSucc_ne_last i), quadraticCoordinate]

theorem lagrangeWeight_append_castSucc {r : ℕ}
    {a : Fin (r + 1) → ℝ} {b : Fin r → ℝ}
    (h : Interlacing a b) (hlast : 0 < a (Fin.last r))
    (ε : ℝ) (i : Fin (r + 1)) :
    lagrangeWeight (appendAmbient a) (appendStabilizer b ε) i.castSucc =
      lagrangeWeight a b i *
        (1 - quadraticCoordinate ε / quadraticCoordinate (a i)) := by
  have hai : 0 < a i :=
    hlast.trans_le (h.strictAnti_ambient.antitone i.le_last)
  have hquad : quadraticCoordinate (a i) ≠ 0 := by
    unfold quadraticCoordinate
    positivity
  have hden : lagrangeDenominator a i ≠ 0 :=
    h.lagrangeDenominator_ne_zero i
  unfold lagrangeWeight
  rw [lagrangeNumerator_append_castSucc,
    lagrangeDenominator_append_castSucc]
  field_simp [hquad, hden]

def appendSpectralLoss {r : ℕ}
    (a : Fin (r + 1) → ℝ) (b : Fin r → ℝ) : ℝ :=
  ∑ i : Fin (r + 1),
    lagrangeWeight a b i * spectralAtom (a i) /
      quadraticCoordinate (a i)

theorem Gamma_append {r : ℕ}
    {a : Fin (r + 1) → ℝ} {b : Fin r → ℝ}
    (h : Interlacing a b) (hlast : 0 < a (Fin.last r))
    (ε : ℝ) :
    Gamma (appendAmbient a) (appendStabilizer b ε) =
      Gamma a b - quadraticCoordinate ε * appendSpectralLoss a b := by
  unfold Gamma
  rw [Fin.sum_univ_castSucc]
  have hzero : spectralAtom ((appendAmbient a) (Fin.last (r + 1))) = 0 := by
    simp [appendAmbient, spectralAtom, quadraticCoordinate]
  rw [hzero, mul_zero, add_zero]
  simp_rw [lagrangeWeight_append_castSucc h hlast ε]
  simp only [appendAmbient, Fin.snoc_castSucc]
  unfold appendSpectralLoss
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem Phi_append {r : ℕ}
    (a : Fin (r + 1) → ℝ) (b : Fin r → ℝ) (ε : ℝ) :
    Phi (appendAmbient a) (appendStabilizer b ε) =
      Phi a b - MetricCodes.sphericalEntropy ε := by
  unfold Phi
  calc
    (∑ i : Fin (r + 2), MetricCodes.sphericalEntropy (appendAmbient a i)) -
          ∑ i : Fin (r + 1),
            MetricCodes.sphericalEntropy (appendStabilizer b ε i) =
        ((∑ i : Fin (r + 1), MetricCodes.sphericalEntropy (a i)) +
          MetricCodes.sphericalEntropy 0) -
          ((∑ i : Fin r, MetricCodes.sphericalEntropy (b i)) +
            MetricCodes.sphericalEntropy ε) := by
              congr 1
              · rw [Fin.sum_univ_castSucc]
                simp [appendAmbient]
              · rw [Fin.sum_univ_castSucc]
                simp [appendStabilizer]
    _ = (∑ i : Fin (r + 1), MetricCodes.sphericalEntropy (a i)) -
          (∑ i : Fin r, MetricCodes.sphericalEntropy (b i)) -
            MetricCodes.sphericalEntropy ε := by
              simp [MetricCodes.sphericalEntropy]
              ring

def scaleCoordinate (c u : ℝ) : ℝ :=
  (Real.sqrt (1 + 4 * c * quadraticCoordinate u) - 1) / 2

theorem scaleCoordinate_nonneg {c u : ℝ}
    (hc : 0 ≤ c) (hu : 0 ≤ u) : 0 ≤ scaleCoordinate c u := by
  have hx : 0 ≤ quadraticCoordinate u := by
    unfold quadraticCoordinate
    positivity
  have hrad : 0 ≤ 1 + 4 * c * quadraticCoordinate u := by positivity
  have hsquare := Real.sq_sqrt hrad
  have hsqrt := Real.sqrt_nonneg (1 + 4 * c * quadraticCoordinate u)
  unfold scaleCoordinate
  nlinarith [mul_nonneg hc hx]

theorem quadraticCoordinate_scaleCoordinate {c u : ℝ}
    (hc : 0 ≤ c) (hu : 0 ≤ u) :
    quadraticCoordinate (scaleCoordinate c u) =
      c * quadraticCoordinate u := by
  have hx : 0 ≤ quadraticCoordinate u := by
    unfold quadraticCoordinate
    positivity
  have hrad : 0 ≤ 1 + 4 * c * quadraticCoordinate u := by positivity
  have hsquare := Real.sq_sqrt hrad
  unfold scaleCoordinate quadraticCoordinate at *
  nlinarith

@[simp] theorem scaleCoordinate_one {u : ℝ} (hu : 0 ≤ u) :
    scaleCoordinate 1 u = u := by
  apply quadraticCoordinate_strictMonoOn.injOn
    (scaleCoordinate_nonneg (by norm_num) hu) hu
  simpa using quadraticCoordinate_scaleCoordinate (by norm_num : (0 : ℝ) ≤ 1) hu

@[simp] theorem scaleCoordinate_zero (c : ℝ) : scaleCoordinate c 0 = 0 := by
  simp [scaleCoordinate, quadraticCoordinate]

theorem scaleCoordinate_strictMonoOn {c : ℝ} (hc : 0 < c) :
    StrictMonoOn (scaleCoordinate c) (Set.Ici (0 : ℝ)) := by
  intro u hu v hv huv
  have hquad : quadraticCoordinate u < quadraticCoordinate v :=
    quadraticCoordinate_strictMonoOn hu hv huv
  have hscaled :
      quadraticCoordinate (scaleCoordinate c u) <
        quadraticCoordinate (scaleCoordinate c v) := by
    rw [quadraticCoordinate_scaleCoordinate hc.le hu,
      quadraticCoordinate_scaleCoordinate hc.le hv]
    exact mul_lt_mul_of_pos_left hquad hc
  by_contra hnot
  have hrev : scaleCoordinate c v ≤ scaleCoordinate c u := le_of_not_gt hnot
  have hmono := quadraticCoordinate_strictMonoOn.monotoneOn
    (scaleCoordinate_nonneg hc.le hv)
    (scaleCoordinate_nonneg hc.le hu) hrev
  exact (not_le_of_gt hscaled) hmono

theorem scaleCoordinate_pos {c u : ℝ} (hc : 0 < c) (hu : 0 < u) :
    0 < scaleCoordinate c u := by
  simpa using scaleCoordinate_strictMonoOn hc
    (show (0 : ℝ) ∈ Set.Ici 0 by simp)
    (show u ∈ Set.Ici 0 from hu.le) hu

def scaleAmbient {r : ℕ} (c : ℝ) (a : Fin (r + 1) → ℝ) : Fin (r + 1) → ℝ :=
  fun i => scaleCoordinate c (a i)

def scaleStabilizer {r : ℕ} (c : ℝ) (b : Fin r → ℝ) : Fin r → ℝ :=
  fun i => scaleCoordinate c (b i)

theorem Interlacing.scale {r : ℕ}
    {a : Fin (r + 1) → ℝ} {b : Fin r → ℝ}
    (h : Interlacing a b) {c : ℝ} (hc : 0 < c) :
    Interlacing (scaleAmbient c a) (scaleStabilizer c b) := by
  constructor
  · exact scaleCoordinate_nonneg hc.le (h.ambient_nonneg _)
  · intro i
    constructor
    · exact scaleCoordinate_strictMonoOn hc
        (h.stabilizer_pos i).le
        (h.ambient_nonneg i.castSucc) (h.2 i).1
    · exact scaleCoordinate_strictMonoOn hc
        (h.ambient_nonneg i.succ)
        (h.stabilizer_pos i).le (h.2 i).2

theorem lagrangeWeight_scale {r : ℕ}
    {a : Fin (r + 1) → ℝ} {b : Fin r → ℝ}
    (h : Interlacing a b) {c : ℝ} (hc : 0 < c)
    (i : Fin (r + 1)) :
    lagrangeWeight (scaleAmbient c a) (scaleStabilizer c b) i =
      lagrangeWeight a b i := by
  unfold lagrangeWeight lagrangeNumerator lagrangeDenominator
    scaleAmbient scaleStabilizer
  rw [← Finset.prod_div_distrib, ← Finset.prod_div_distrib]
  apply Finset.prod_congr rfl
  intro j _
  rw [quadraticCoordinate_scaleCoordinate hc.le (h.ambient_nonneg i),
    quadraticCoordinate_scaleCoordinate hc.le (h.stabilizer_pos j).le,
    quadraticCoordinate_scaleCoordinate hc.le
      (h.ambient_nonneg (i.succAbove j))]
  field_simp [hc.ne']

theorem spectralAtom_sq {u : ℝ} (hu : 0 ≤ u) :
    spectralAtom u ^ 2 =
      quadraticCoordinate u / (1 + 4 * quadraticCoordinate u) := by
  have hrad : 0 ≤ quadraticCoordinate u := by
    unfold quadraticCoordinate
    positivity
  have hlin : 0 < 1 + 2 * u := by positivity
  have hsquare := Real.sq_sqrt hrad
  unfold spectralAtom
  rw [div_pow, hsquare]
  unfold quadraticCoordinate at *
  field_simp [hlin.ne']
  ring

theorem spectralAtom_strictMonoOn :
    StrictMonoOn spectralAtom (Set.Ici (0 : ℝ)) := by
  intro u hu v hv huv
  change 0 ≤ u at hu
  change 0 ≤ v at hv
  have hquad := quadraticCoordinate_strictMonoOn hu hv huv
  have hqu : 0 ≤ quadraticCoordinate u := by
    unfold quadraticCoordinate
    positivity
  have hqv : 0 ≤ quadraticCoordinate v := by
    unfold quadraticCoordinate
    positivity
  have hdenu : 0 < 1 + 4 * quadraticCoordinate u := by positivity
  have hdenv : 0 < 1 + 4 * quadraticCoordinate v := by positivity
  have hsquare : spectralAtom u ^ 2 < spectralAtom v ^ 2 := by
    rw [spectralAtom_sq hu, spectralAtom_sq hv]
    apply (div_lt_div_iff₀ hdenu hdenv).mpr
    nlinarith
  have hnonneg := spectralAtom_nonneg hu
  have hnonneg' := spectralAtom_nonneg hv
  nlinarith

theorem spectralAtom_scale_lt {c u : ℝ} (hc : 1 < c) (hu : 0 < u) :
    spectralAtom u < spectralAtom (scaleCoordinate c u) := by
  have hquad : quadraticCoordinate u <
      quadraticCoordinate (scaleCoordinate c u) := by
    rw [quadraticCoordinate_scaleCoordinate (by linarith) hu.le]
    have hx : 0 < quadraticCoordinate u := by
      unfold quadraticCoordinate
      positivity
    nlinarith
  have hcoord : u < scaleCoordinate c u := by
    by_contra hnot
    have hrev : scaleCoordinate c u ≤ u := le_of_not_gt hnot
    exact (not_le_of_gt hquad)
      (quadraticCoordinate_strictMonoOn.monotoneOn
        (scaleCoordinate_nonneg (by linarith) hu.le) hu.le hrev)
  exact spectralAtom_strictMonoOn hu.le
    (scaleCoordinate_nonneg (by linarith) hu.le) hcoord

theorem Gamma_scale_gt {r : ℕ}
    {a : Fin (r + 1) → ℝ} {b : Fin r → ℝ}
    (h : Interlacing a b) (hlast : 0 < a (Fin.last r))
    {c : ℝ} (hc : 1 < c) :
    Gamma a b < Gamma (scaleAmbient c a) (scaleStabilizer c b) := by
  unfold Gamma
  apply Finset.sum_lt_sum_of_nonempty
    (Finset.univ_nonempty : (Finset.univ : Finset (Fin (r + 1))).Nonempty)
  intro i _
  rw [lagrangeWeight_scale h (by linarith) i]
  apply mul_lt_mul_of_pos_left _ (h.lagrangeWeight_pos i)
  exact spectralAtom_scale_lt hc
    (hlast.trans_le (h.strictAnti_ambient.antitone i.le_last))

theorem spectralAtom_scale_sub_lower_bound {c u : ℝ}
    (hc : 1 ≤ c) (hc' : c ≤ 2) (hu : 0 ≤ u) :
    quadraticCoordinate u * (c - 1) /
        ((1 + 8 * quadraticCoordinate u) *
          (1 + 4 * quadraticCoordinate u)) ≤
      spectralAtom (scaleCoordinate c u) - spectralAtom u := by
  let x : ℝ := quadraticCoordinate u
  let q : ℝ := spectralAtom u
  let Q : ℝ := spectralAtom (scaleCoordinate c u)
  have hx : 0 ≤ x := by
    dsimp [x]
    unfold quadraticCoordinate
    positivity
  have hcpos : 0 < c := by linarith
  have hscale : 0 ≤ scaleCoordinate c u :=
    scaleCoordinate_nonneg hcpos.le hu
  have hsq : Q ^ 2 - q ^ 2 =
      x * (c - 1) / ((1 + 4 * c * x) * (1 + 4 * x)) := by
    dsimp [Q, q]
    rw [spectralAtom_sq hscale, spectralAtom_sq hu,
      quadraticCoordinate_scaleCoordinate hcpos.le hu]
    change c * x / (1 + 4 * (c * x)) - x / (1 + 4 * x) = _
    have hden₁ : 1 + 4 * c * x ≠ 0 := by positivity
    have hden₂ : 1 + 4 * x ≠ 0 := by positivity
    field_simp [hden₁, hden₂]
    ring
  have hqu : 0 ≤ q := spectralAtom_nonneg hu
  have hQ : 0 ≤ Q := spectralAtom_nonneg hscale
  have hqhalf : q < (1 / 2 : ℝ) := spectralAtom_lt_half hu
  have hQhalf : Q < (1 / 2 : ℝ) := spectralAtom_lt_half hscale
  have hqle : q ≤ Q := by
    have hquad : quadraticCoordinate u ≤
        quadraticCoordinate (scaleCoordinate c u) := by
      rw [quadraticCoordinate_scaleCoordinate hcpos.le hu]
      dsimp [x] at hx ⊢
      nlinarith
    by_contra hnot
    have hreverse : Q < q := lt_of_not_ge hnot
    have hreverse' : scaleCoordinate c u < u := by
      by_contra hnot'
      exact (not_le_of_gt hreverse)
        (spectralAtom_strictMonoOn.monotoneOn hu hscale
          (le_of_not_gt hnot'))
    exact (not_le_of_gt (quadraticCoordinate_strictMonoOn hscale hu hreverse'))
      hquad
  have hfactor : Q ^ 2 - q ^ 2 ≤ Q - q := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hqle)
      (show 0 ≤ 1 - (Q + q) by linarith)]
  have hden₁ : 0 < (1 + 4 * c * x) * (1 + 4 * x) := by positivity
  have hden₂ : 0 < (1 + 8 * x) * (1 + 4 * x) := by positivity
  have hnum : 0 ≤ x * (c - 1) := mul_nonneg hx (sub_nonneg.mpr hc)
  have hdenle :
      (1 + 4 * c * x) * (1 + 4 * x) ≤
        (1 + 8 * x) * (1 + 4 * x) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hc') hx]
  have hfractions :
      x * (c - 1) / ((1 + 8 * x) * (1 + 4 * x)) ≤
        x * (c - 1) / ((1 + 4 * c * x) * (1 + 4 * x)) := by
    exact (div_le_div_iff₀ hden₂ hden₁).mpr
      (mul_le_mul_of_nonneg_left hdenle hnum)
  dsimp [x, Q, q] at hfractions hfactor hsq ⊢
  linarith

def scalingGainCoefficient {r : ℕ}
    (a : Fin (r + 1) → ℝ) (b : Fin r → ℝ) : ℝ :=
  ∑ i : Fin (r + 1),
    lagrangeWeight a b i *
      (quadraticCoordinate (a i) /
        ((1 + 8 * quadraticCoordinate (a i)) *
          (1 + 4 * quadraticCoordinate (a i))))

theorem scalingGainCoefficient_pos {r : ℕ}
    {a : Fin (r + 1) → ℝ} {b : Fin r → ℝ}
    (h : Interlacing a b) (hlast : 0 < a (Fin.last r)) :
    0 < scalingGainCoefficient a b := by
  unfold scalingGainCoefficient
  apply Finset.sum_pos'
  · intro i _
    have hai : 0 < a i :=
      hlast.trans_le (h.strictAnti_ambient.antitone i.le_last)
    have hquad : 0 < quadraticCoordinate (a i) := by
      unfold quadraticCoordinate
      positivity
    exact (mul_pos (h.lagrangeWeight_pos i) (by positivity)).le
  · refine ⟨0, Finset.mem_univ _, ?_⟩
    have ha : 0 < a 0 :=
      hlast.trans_le (h.strictAnti_ambient.antitone (Fin.zero_le _))
    have hquad : 0 < quadraticCoordinate (a 0) := by
      unfold quadraticCoordinate
      positivity
    exact mul_pos (h.lagrangeWeight_pos 0) (by positivity)

theorem Gamma_scale_sub_lower_bound {r : ℕ}
    {a : Fin (r + 1) → ℝ} {b : Fin r → ℝ}
    (h : Interlacing a b) {c : ℝ}
    (hc : 1 ≤ c) (hc' : c ≤ 2) :
    (c - 1) * scalingGainCoefficient a b ≤
      Gamma (scaleAmbient c a) (scaleStabilizer c b) - Gamma a b := by
  unfold Gamma scalingGainCoefficient
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro i _
  rw [lagrangeWeight_scale h (by linarith) i]
  have hbound := spectralAtom_scale_sub_lower_bound
    hc hc' (h.ambient_nonneg i)
  have hweighted := mul_le_mul_of_nonneg_left hbound
    (h.lagrangeWeight_nonneg i)
  dsimp [scaleAmbient]
  convert hweighted using 1 <;> ring

def appendSpectralLossUpper {r : ℕ}
    (a : Fin (r + 1) → ℝ) (b : Fin r → ℝ) : ℝ :=
  ∑ i : Fin (r + 1),
    lagrangeWeight a b i / (2 * quadraticCoordinate (a i))

theorem appendSpectralLossUpper_pos {r : ℕ}
    {a : Fin (r + 1) → ℝ} {b : Fin r → ℝ}
    (h : Interlacing a b) (hlast : 0 < a (Fin.last r)) :
    0 < appendSpectralLossUpper a b := by
  unfold appendSpectralLossUpper
  apply Finset.sum_pos'
  · intro i _
    have ha : 0 < a i :=
      hlast.trans_le (h.strictAnti_ambient.antitone i.le_last)
    have hquad : 0 < quadraticCoordinate (a i) := by
      unfold quadraticCoordinate
      positivity
    exact (div_pos (h.lagrangeWeight_pos i) (by positivity)).le
  · refine ⟨0, Finset.mem_univ _, ?_⟩
    have ha : 0 < a 0 :=
      hlast.trans_le (h.strictAnti_ambient.antitone (Fin.zero_le _))
    have hquad : 0 < quadraticCoordinate (a 0) := by
      unfold quadraticCoordinate
      positivity
    exact div_pos (h.lagrangeWeight_pos 0) (by positivity)

theorem append_scaled_spectralLoss_le {r : ℕ}
    {a : Fin (r + 1) → ℝ} {b : Fin r → ℝ}
    (h : Interlacing a b) (hlast : 0 < a (Fin.last r))
    {c ε : ℝ} (hc : 0 < c) (hε : 0 ≤ ε) :
    quadraticCoordinate (scaleCoordinate c ε) *
        appendSpectralLoss (scaleAmbient c a) (scaleStabilizer c b) ≤
      quadraticCoordinate ε * appendSpectralLossUpper a b := by
  rw [quadraticCoordinate_scaleCoordinate hc.le hε]
  unfold appendSpectralLoss appendSpectralLossUpper
  rw [Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [lagrangeWeight_scale h hc i]
  dsimp [scaleAmbient]
  rw [quadraticCoordinate_scaleCoordinate hc.le (h.ambient_nonneg i)]
  change c * quadraticCoordinate ε *
      (lagrangeWeight a b i * spectralAtom (scaleCoordinate c (a i)) /
        (c * quadraticCoordinate (a i))) ≤
      quadraticCoordinate ε *
        (lagrangeWeight a b i / (2 * quadraticCoordinate (a i)))
  have hai : 0 < a i :=
    hlast.trans_le (h.strictAnti_ambient.antitone i.le_last)
  have hx : 0 < quadraticCoordinate (a i) := by
    unfold quadraticCoordinate
    positivity
  have he : 0 ≤ quadraticCoordinate ε := by
    unfold quadraticCoordinate
    positivity
  have hatom := spectralAtom_lt_half
    (scaleCoordinate_nonneg hc.le hai.le)
  have hweight := h.lagrangeWeight_pos i
  field_simp [hc.ne', hx.ne']
  nlinarith [mul_nonneg he hweight.le,
    mul_nonneg (mul_nonneg he hweight.le)
      (sub_nonneg.mpr hatom.le)]

def compensatedScalingSlope {r : ℕ}
    (a : Fin (r + 1) → ℝ) (b : Fin r → ℝ) : ℝ :=
  (appendSpectralLossUpper a b + 1) / scalingGainCoefficient a b

theorem compensatedScalingSlope_pos {r : ℕ}
    {a : Fin (r + 1) → ℝ} {b : Fin r → ℝ}
    (h : Interlacing a b) (hlast : 0 < a (Fin.last r)) :
    0 < compensatedScalingSlope a b := by
  unfold compensatedScalingSlope
  exact div_pos (by linarith [appendSpectralLossUpper_pos h hlast])
    (scalingGainCoefficient_pos h hlast)

def compensatedScalingFactor {r : ℕ}
    (a : Fin (r + 1) → ℝ) (b : Fin r → ℝ) (ε : ℝ) : ℝ :=
  1 + compensatedScalingSlope a b * quadraticCoordinate ε

theorem Gamma_compensated_append_gt {r : ℕ}
    {a : Fin (r + 1) → ℝ} {b : Fin r → ℝ}
    (h : Interlacing a b) (hlast : 0 < a (Fin.last r))
    {ε : ℝ} (hε : 0 < ε)
    (hmoderate : compensatedScalingFactor a b ε ≤ 2) :
    Gamma a b <
      Gamma
        (appendAmbient (scaleAmbient (compensatedScalingFactor a b ε) a))
        (appendStabilizer
          (scaleStabilizer (compensatedScalingFactor a b ε) b)
          (scaleCoordinate (compensatedScalingFactor a b ε) ε)) := by
  let c : ℝ := compensatedScalingFactor a b ε
  let e : ℝ := quadraticCoordinate ε
  let D : ℝ := scalingGainCoefficient a b
  let M : ℝ := appendSpectralLossUpper a b
  have he : 0 < e := by
    dsimp [e]
    unfold quadraticCoordinate
    positivity
  have hD : 0 < D := scalingGainCoefficient_pos h hlast
  have hM : 0 < M := appendSpectralLossUpper_pos h hlast
  have hslope : 0 < compensatedScalingSlope a b :=
    compensatedScalingSlope_pos h hlast
  have hc : 1 < c := by
    dsimp [c, compensatedScalingFactor]
    nlinarith
  have hscale : Interlacing (scaleAmbient c a) (scaleStabilizer c b) :=
    h.scale (by linarith)
  have hlast' : 0 < scaleAmbient c a (Fin.last r) :=
    scaleCoordinate_pos (by linarith) hlast
  have hgain := Gamma_scale_sub_lower_bound h hc.le hmoderate
  have hloss := append_scaled_spectralLoss_le h hlast
    (show 0 < c by linarith) hε.le
  have hrelation : (c - 1) * D = e * (M + 1) := by
    dsimp [c, D, M, compensatedScalingFactor, compensatedScalingSlope]
    field_simp [(scalingGainCoefficient_pos h hlast).ne']
    ring
  rw [Gamma_append hscale hlast']
  dsimp [c] at hgain hloss hrelation ⊢
  nlinarith

@[simp] theorem compensatedScalingFactor_zero {r : ℕ}
    (a : Fin (r + 1) → ℝ) (b : Fin r → ℝ) :
    compensatedScalingFactor a b 0 = 1 := by
  simp [compensatedScalingFactor, quadraticCoordinate]

@[fun_prop] theorem compensatedScalingFactor_differentiableAt_zero {r : ℕ}
    (a : Fin (r + 1) → ℝ) (b : Fin r → ℝ) :
    DifferentiableAt ℝ (compensatedScalingFactor a b) 0 := by
  unfold compensatedScalingFactor quadraticCoordinate
  fun_prop

theorem scaleCoordinate_compensated_differentiableAt_zero {r : ℕ}
    (a : Fin (r + 1) → ℝ) (b : Fin r → ℝ)
    {u : ℝ} (hu : 0 ≤ u) :
    DifferentiableAt ℝ
      (fun ε => scaleCoordinate (compensatedScalingFactor a b ε) u) 0 := by
  have hquad : 0 ≤ quadraticCoordinate u := by
    unfold quadraticCoordinate
    positivity
  have hinner : DifferentiableAt ℝ
      (fun ε => 1 + 4 * compensatedScalingFactor a b ε * quadraticCoordinate u)
      0 := by
    fun_prop
  have hrad :
      1 + 4 * compensatedScalingFactor a b 0 * quadraticCoordinate u ≠ 0 := by
    rw [compensatedScalingFactor_zero]
    positivity
  unfold scaleCoordinate
  exact ((hinner.sqrt hrad).sub_const 1).div_const 2

def compensatedPhiPath {r : ℕ}
    (a : Fin (r + 1) → ℝ) (b : Fin r → ℝ) (ε : ℝ) : ℝ :=
  Phi (scaleAmbient (compensatedScalingFactor a b ε) a)
    (scaleStabilizer (compensatedScalingFactor a b ε) b)

@[simp] theorem compensatedPhiPath_zero {r : ℕ}
    {a : Fin (r + 1) → ℝ} {b : Fin r → ℝ}
    (h : Interlacing a b) :
    compensatedPhiPath a b 0 = Phi a b := by
  unfold compensatedPhiPath Phi scaleAmbient scaleStabilizer
  simp_rw [compensatedScalingFactor_zero]
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    rw [scaleCoordinate_one (h.ambient_nonneg i)]
  · apply Finset.sum_congr rfl
    intro i _
    rw [scaleCoordinate_one (h.stabilizer_pos i).le]

theorem compensatedPhiPath_differentiableAt_zero {r : ℕ}
    {a : Fin (r + 1) → ℝ} {b : Fin r → ℝ}
    (h : Interlacing a b) (hlast : 0 < a (Fin.last r)) :
    DifferentiableAt ℝ (compensatedPhiPath a b) 0 := by
  unfold compensatedPhiPath Phi scaleAmbient scaleStabilizer
  apply DifferentiableAt.sub
  · apply DifferentiableAt.fun_sum
    intro i _
    have hai : 0 < a i :=
      hlast.trans_le (h.strictAnti_ambient.antitone i.le_last)
    have hinner := scaleCoordinate_compensated_differentiableAt_zero
      a b hai.le
    have hvalue :
        scaleCoordinate (compensatedScalingFactor a b 0) (a i) = a i := by
      rw [compensatedScalingFactor_zero, scaleCoordinate_one hai.le]
    have houter : DifferentiableAt ℝ MetricCodes.sphericalEntropy
        (scaleCoordinate (compensatedScalingFactor a b 0) (a i)) := by
      rw [hvalue]
      exact (MetricCodes.Spherical.hasDerivAt_sphericalEntropy hai).differentiableAt
    simpa [Function.comp_def] using houter.comp 0 hinner
  · apply DifferentiableAt.fun_sum
    intro i _
    have hbi := h.stabilizer_pos i
    have hinner := scaleCoordinate_compensated_differentiableAt_zero
      a b hbi.le
    have hvalue :
        scaleCoordinate (compensatedScalingFactor a b 0) (b i) = b i := by
      rw [compensatedScalingFactor_zero, scaleCoordinate_one hbi.le]
    have houter : DifferentiableAt ℝ MetricCodes.sphericalEntropy
        (scaleCoordinate (compensatedScalingFactor a b 0) (b i)) := by
      rw [hvalue]
      exact (MetricCodes.Spherical.hasDerivAt_sphericalEntropy hbi).differentiableAt
    simpa [Function.comp_def] using houter.comp 0 hinner

theorem eventually_sub_sphericalEntropy_lt_of_differentiable
    {f : ℝ → ℝ} (hf : DifferentiableAt ℝ f 0) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0,
      f ε - MetricCodes.sphericalEntropy ε < f 0 := by
  let M : ℝ := deriv f 0 + 1
  have hM : deriv f 0 < M := by
    dsimp [M]
    linarith
  have hslope := hf.hasDerivAt.tendsto_slope_zero_right
  have hupper :
      ∀ᶠ ε : ℝ in 𝓝[>] 0, ε⁻¹ * (f ε - f 0) < M := by
    have h := hslope.eventually (gt_mem_nhds hM)
    filter_upwards [h] with ε hε
    simpa [smul_eq_mul] using hε
  have hloglim : Tendsto (fun ε : ℝ => -Real.logb 2 ε)
      (𝓝[>] 0) atTop := by
    simpa [Function.comp_def] using
      tendsto_neg_atBot_atTop.comp
        (Real.tendsto_logb_nhdsGT_zero (by norm_num : (1 : ℝ) < 2))
  have hlog : ∀ᶠ ε : ℝ in 𝓝[>] 0, M < -Real.logb 2 ε :=
    hloglim.eventually (eventually_gt_atTop M)
  filter_upwards [hupper, hlog, self_mem_nhdsWithin]
    with ε hbound hlogε (hε : 0 < ε)
  have hold : f ε - f 0 < ε * M := by
    calc
      f ε - f 0 = ε * (ε⁻¹ * (f ε - f 0)) := by
        field_simp [hε.ne']
      _ < ε * M := mul_lt_mul_of_pos_left hbound hε
  have hnew : ε * M < ε * (-Real.logb 2 ε) :=
    mul_lt_mul_of_pos_left hlogε hε
  have hentropy :=
    MetricCodes.Spherical.neg_mul_logb_le_sphericalEntropy hε.le
  linarith

theorem le_scaleCoordinate_of_one_le {c u : ℝ}
    (hc : 1 ≤ c) (hu : 0 ≤ u) : u ≤ scaleCoordinate c u := by
  have hquad : quadraticCoordinate u ≤
      quadraticCoordinate (scaleCoordinate c u) := by
    rw [quadraticCoordinate_scaleCoordinate (by linarith) hu]
    have hx : 0 ≤ quadraticCoordinate u := by
      unfold quadraticCoordinate
      positivity
    nlinarith
  by_contra hnot
  have hreverse : scaleCoordinate c u < u := lt_of_not_ge hnot
  exact (not_le_of_gt
    (quadraticCoordinate_strictMonoOn
      (scaleCoordinate_nonneg (by linarith) hu) hu hreverse)) hquad

theorem eventually_Phi_compensated_append_lt {r : ℕ}
    {a : Fin (r + 1) → ℝ} {b : Fin r → ℝ}
    (h : Interlacing a b) (hlast : 0 < a (Fin.last r)) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0,
      Phi
        (appendAmbient (scaleAmbient (compensatedScalingFactor a b ε) a))
        (appendStabilizer
          (scaleStabilizer (compensatedScalingFactor a b ε) b)
          (scaleCoordinate (compensatedScalingFactor a b ε) ε)) < Phi a b := by
  have hslope := compensatedScalingSlope_pos h hlast
  have hsmall := eventually_sub_sphericalEntropy_lt_of_differentiable
    (compensatedPhiPath_differentiableAt_zero h hlast)
  filter_upwards [hsmall, self_mem_nhdsWithin]
    with ε hεbound (hε : 0 < ε)
  let c : ℝ := compensatedScalingFactor a b ε
  have hquad : 0 < quadraticCoordinate ε := by
    unfold quadraticCoordinate
    positivity
  have hc : 1 ≤ c := by
    dsimp [c, compensatedScalingFactor]
    nlinarith
  have hcoordinate : ε ≤ scaleCoordinate c ε :=
    le_scaleCoordinate_of_one_le hc hε.le
  have hentropy :
      MetricCodes.sphericalEntropy ε ≤
        MetricCodes.sphericalEntropy (scaleCoordinate c ε) :=
    MetricCodes.Spherical.sphericalEntropy_strictMono.monotoneOn
      hε.le (scaleCoordinate_nonneg (by linarith) hε.le) hcoordinate
  rw [Phi_append]
  change compensatedPhiPath a b ε -
      MetricCodes.sphericalEntropy (scaleCoordinate c ε) < Phi a b
  rw [← compensatedPhiPath_zero h]
  linarith

theorem exists_nextLevel_strict_refinement {r : ℕ}
    {a : Fin (r + 1) → ℝ} {b : Fin r → ℝ}
    (h : Interlacing a b) (hlast : 0 < a (Fin.last r)) :
    ∃ (A : Fin (r + 2) → ℝ) (B : Fin (r + 1) → ℝ),
      Interlacing A B ∧ Gamma a b < Gamma A B ∧ Phi A B < Phi a b := by
  have hfactor : Continuous (compensatedScalingFactor a b) := by
    unfold compensatedScalingFactor quadraticCoordinate
    fun_prop
  have hmoderate :
      ∀ᶠ ε : ℝ in 𝓝[>] 0, compensatedScalingFactor a b ε < 2 := by
    have hnear := hfactor.continuousAt.tendsto.eventually
      (Iio_mem_nhds
        (show compensatedScalingFactor a b 0 < 2 by simp))
    exact nhdsWithin_le_nhds hnear
  have hterminal :
      ∀ᶠ ε : ℝ in 𝓝[>] 0, ε < a (Fin.last r) :=
    nhdsWithin_le_nhds (Iio_mem_nhds hlast)
  have hentropy := eventually_Phi_compensated_append_lt h hlast
  have hall :
      ∀ᶠ ε : ℝ in 𝓝[>] 0,
        ∃ (A : Fin (r + 2) → ℝ) (B : Fin (r + 1) → ℝ),
          Interlacing A B ∧ Gamma a b < Gamma A B ∧ Phi A B < Phi a b := by
    filter_upwards [hmoderate, hterminal, hentropy, self_mem_nhdsWithin]
      with ε hεtwo hεlast hεentropy (hε : 0 < ε)
    let c : ℝ := compensatedScalingFactor a b ε
    have hc : 0 < c := by
      have hslope := compensatedScalingSlope_pos h hlast
      have hquad : 0 < quadraticCoordinate ε := by
        unfold quadraticCoordinate
        positivity
      dsimp [c, compensatedScalingFactor]
      nlinarith
    let A := appendAmbient (scaleAmbient c a)
    let B := appendStabilizer (scaleStabilizer c b) (scaleCoordinate c ε)
    refine ⟨A, B, ?_, ?_, ?_⟩
    · apply interlacing_append (h.scale hc)
      · exact scaleCoordinate_pos hc hε
      · exact scaleCoordinate_strictMonoOn hc hε.le
          (h.ambient_nonneg (Fin.last r)) hεlast
    · exact Gamma_compensated_append_gt h hlast hε hεtwo.le
    · exact hεentropy
  obtain ⟨ε, hε⟩ := hall.exists
  exact hε

theorem Phi_eq_sum_entropy_gaps {r : ℕ}
    (a : Fin (r + 1) → ℝ) (b : Fin r → ℝ) :
    Phi a b =
      (∑ i : Fin r,
        (MetricCodes.sphericalEntropy (a i.castSucc) -
          MetricCodes.sphericalEntropy (b i))) +
        MetricCodes.sphericalEntropy (a (Fin.last r)) := by
  unfold Phi
  rw [Fin.sum_univ_castSucc]
  rw [Finset.sum_sub_distrib]
  ring

theorem Interlacing.Phi_nonneg_refinement {r : ℕ}
    {a : Fin (r + 1) → ℝ} {b : Fin r → ℝ}
    (h : Interlacing a b) : 0 ≤ Phi a b := by
  rw [Phi_eq_sum_entropy_gaps]
  apply add_nonneg
  · apply Finset.sum_nonneg
    intro i _
    exact MetricCodes.Spherical.sphericalEntropy_sub_nonneg
      (h.stabilizer_pos i).le (h.2 i).1.le
  · have hmono := MetricCodes.Spherical.sphericalEntropy_strictMono.monotoneOn
      (show (0 : ℝ) ∈ Set.Ici 0 by simp)
      (show a (Fin.last r) ∈ Set.Ici 0 from h.1) h.1
    simpa [MetricCodes.sphericalEntropy] using hmono

def levelRateSet (r : ℕ) (s : ℝ) : Set ℝ :=
  {R | ∃ (a : Fin (r + 1) → ℝ) (b : Fin r → ℝ),
    Interlacing a b ∧ s < 2 * Gamma a b ∧ R = Phi a b}

def levelRate (r : ℕ) (s : ℝ) : ℝ := sInf (levelRateSet r s)

theorem levelRateSet_bddBelow (r : ℕ) (s : ℝ) :
    BddBelow (levelRateSet r s) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨a, b, h, _, rfl⟩
  exact h.Phi_nonneg_refinement

theorem levelRate_le {r : ℕ} {s : ℝ}
    {a : Fin (r + 1) → ℝ} {b : Fin r → ℝ}
    (h : Interlacing a b) (hspectral : s < 2 * Gamma a b) :
    levelRate r s ≤ Phi a b := by
  exact csInf_le (levelRateSet_bddBelow r s)
    ⟨a, b, h, hspectral, rfl⟩

theorem classical_le_levelRate_zero {s : ℝ}
    (hs : 0 < s) (hs' : s < 1) :
    MetricCodes.sphericalEntropy (MetricCodes.classicalThreshold s) ≤
      levelRate 0 s := by
  have ha₀ : 0 < MetricCodes.classicalThreshold s :=
    MetricCodes.classicalThreshold_pos hs hs'
  let a : Fin 1 → ℝ := fun _ => MetricCodes.classicalThreshold s + 1
  let b : Fin 0 → ℝ := Fin.elim0
  have ha : Interlacing a b := by
    constructor
    · dsimp [a]
      linarith
    · intro i
      exact Fin.elim0 i
  have hboundary : spectralAtom (MetricCodes.classicalThreshold s) = s / 2 := by
    have h := MetricCodes.Spherical.classicalThreshold_spectral hs hs'
    rw [MetricCodes.Spherical.Gamma_zero ha₀] at h
    change 2 * spectralAtom (MetricCodes.classicalThreshold s) = s at h
    linarith
  have hgap : s < 2 * Gamma a b := by
    rw [Gamma_zero]
    have hmono := spectralAtom_strictMonoOn ha₀.le
      (show 0 ≤ a 0 by dsimp [a]; linarith)
      (show MetricCodes.classicalThreshold s < a 0 by dsimp [a]; linarith)
    linarith
  have hnonempty : (levelRateSet 0 s).Nonempty :=
    ⟨Phi a b, a, b, ha, hgap, rfl⟩
  unfold levelRate
  apply le_csInf hnonempty
  rintro R ⟨A, B, hA, hgapA, rfl⟩
  rw [Gamma_zero] at hgapA
  rw [Phi_zero]
  have hAnonneg : 0 ≤ A 0 := hA.ambient_nonneg 0
  have hstrict : MetricCodes.classicalThreshold s < A 0 := by
    by_contra hnot
    have hle : A 0 ≤ MetricCodes.classicalThreshold s := le_of_not_gt hnot
    have hmono := spectralAtom_strictMonoOn.monotoneOn
      hAnonneg ha₀.le hle
    linarith
  exact (MetricCodes.Spherical.sphericalEntropy_strictMono
    ha₀.le hAnonneg hstrict).le

theorem localizedEnvelope_lt_of_minimizer
    {κ κ' : ℝ → ℝ} {s t : ℝ}
    (hs : s < 1) (ht : t ∈ Set.Icc (0 : ℝ) s)
    (hκ' : ∀ x ∈ Set.Icc (0 : ℝ) s, 0 ≤ κ' x)
    (hmin : MetricCodes.Spherical.SidelnikovLocalization.localizedEnvelope κ s =
      κ t + MetricCodes.Spherical.SidelnikovLocalization.sliceCost s t)
    (hstrict : κ' t < κ t) :
    MetricCodes.Spherical.SidelnikovLocalization.localizedEnvelope κ' s <
      MetricCodes.Spherical.SidelnikovLocalization.localizedEnvelope κ s := by
  calc
    MetricCodes.Spherical.SidelnikovLocalization.localizedEnvelope κ' s ≤
        κ' t + MetricCodes.Spherical.SidelnikovLocalization.sliceCost s t :=
      MetricCodes.Spherical.SidelnikovLocalization.localizedEnvelope_le hs ht hκ'
    _ < κ t + MetricCodes.Spherical.SidelnikovLocalization.sliceCost s t := by
      linarith
    _ = MetricCodes.Spherical.SidelnikovLocalization.localizedEnvelope κ s :=
      hmin.symm

def openingAmbient {r : ℕ}
    (a : Fin (r + 1) → ℝ) (x z : ℝ) : Fin (r + 1) → ℝ :=
  Function.update
    (Function.update a 0 (a 0 - x)) (Fin.last r) z

@[simp] theorem openingAmbient_zero {r : ℕ}
    {a : Fin (r + 1) → ℝ}
    (hzero : a (Fin.last r) = 0) : openingAmbient a 0 0 = a := by
  unfold openingAmbient
  simp [hzero, Function.update_eq_self]

theorem zero_ne_last_of_level_pos {r : ℕ} (hr : 0 < r) :
    (0 : Fin (r + 1)) ≠ Fin.last r := by
  intro h
  have hval := congrArg Fin.val h
  simp at hval
  omega

def ScaledOpeningDerivative (η : ℝ) (f g : ℝ → ℝ) : Prop :=
  f 0 = g 0 ∧ ∃ d : ℝ, HasDerivAt f (η * d) 0 ∧ HasDerivAt g d 0

theorem ScaledOpeningDerivative.const (η k : ℝ) :
    ScaledOpeningDerivative η (fun _ : ℝ => k) (fun _ : ℝ => k) := by
  refine ⟨rfl, 0, ?_, ?_⟩ <;> simpa using hasDerivAt_const (0 : ℝ) k

theorem ScaledOpeningDerivative.add {η : ℝ}
    {f g F G : ℝ → ℝ}
    (h : ScaledOpeningDerivative η f F)
    (h' : ScaledOpeningDerivative η g G) :
    ScaledOpeningDerivative η (fun t => f t + g t)
      (fun t => F t + G t) := by
  obtain ⟨hvalue, d, hd, hD⟩ := h
  obtain ⟨hvalue', e, he, hE⟩ := h'
  refine ⟨by simp [hvalue, hvalue'], d + e, ?_, ?_⟩
  · simpa only [mul_add] using hd.fun_add he
  · exact hD.fun_add hE

theorem ScaledOpeningDerivative.sub {η : ℝ}
    {f g F G : ℝ → ℝ}
    (h : ScaledOpeningDerivative η f F)
    (h' : ScaledOpeningDerivative η g G) :
    ScaledOpeningDerivative η (fun t => f t - g t)
      (fun t => F t - G t) := by
  obtain ⟨hvalue, d, hd, hD⟩ := h
  obtain ⟨hvalue', e, he, hE⟩ := h'
  refine ⟨by simp [hvalue, hvalue'], d - e, ?_, ?_⟩
  · simpa only [mul_sub] using hd.fun_sub he
  · exact hD.fun_sub hE

theorem ScaledOpeningDerivative.mul {η : ℝ}
    {f g F G : ℝ → ℝ}
    (h : ScaledOpeningDerivative η f F)
    (h' : ScaledOpeningDerivative η g G) :
    ScaledOpeningDerivative η (fun t => f t * g t)
      (fun t => F t * G t) := by
  obtain ⟨hvalue, d, hd, hD⟩ := h
  obtain ⟨hvalue', e, he, hE⟩ := h'
  refine ⟨by simp [hvalue, hvalue'], d * G 0 + F 0 * e, ?_, ?_⟩
  · have hmul := hd.fun_mul he
    change HasDerivAt (fun t => f t * g t)
      ((η * d) * g 0 + f 0 * (η * e)) 0 at hmul
    rw [hvalue, hvalue'] at hmul
    convert hmul using 1; first | rfl | ring
  · exact hD.fun_mul hE

theorem ScaledOpeningDerivative.inv {η : ℝ}
    {f F : ℝ → ℝ}
    (h : ScaledOpeningDerivative η f F) (hne : F 0 ≠ 0) :
    ScaledOpeningDerivative η (fun t => (f t)⁻¹)
      (fun t => (F t)⁻¹) := by
  obtain ⟨hvalue, d, hd, hD⟩ := h
  have hfne : f 0 ≠ 0 := hvalue.symm ▸ hne
  refine ⟨by change (f 0)⁻¹ = (F 0)⁻¹; rw [hvalue],
    -(d / (F 0) ^ 2), ?_, ?_⟩
  · have hinv := hd.fun_inv hfne
    change HasDerivAt (fun t => (f t)⁻¹)
      (-(η * d) / (f 0) ^ 2) 0 at hinv
    rw [hvalue] at hinv
    convert hinv using 1; first | rfl | ring
  · have hinv := hD.fun_inv hne
    change HasDerivAt (fun t => (F t)⁻¹)
      (-d / (F 0) ^ 2) 0 at hinv
    simpa [neg_div] using hinv

theorem ScaledOpeningDerivative.div {η : ℝ}
    {f g F G : ℝ → ℝ}
    (h : ScaledOpeningDerivative η f F)
    (h' : ScaledOpeningDerivative η g G) (hne : G 0 ≠ 0) :
    ScaledOpeningDerivative η (fun t => f t / g t)
      (fun t => F t / G t) := by
  simpa [div_eq_mul_inv] using h.mul (h'.inv hne)

theorem ScaledOpeningDerivative.sqrt {η : ℝ}
    {f F : ℝ → ℝ}
    (h : ScaledOpeningDerivative η f F) (hne : F 0 ≠ 0) :
    ScaledOpeningDerivative η (fun t => Real.sqrt (f t))
      (fun t => Real.sqrt (F t)) := by
  obtain ⟨hvalue, d, hd, hD⟩ := h
  have hfne : f 0 ≠ 0 := hvalue.symm ▸ hne
  refine ⟨by change Real.sqrt (f 0) = Real.sqrt (F 0); rw [hvalue],
    d / (2 * Real.sqrt (F 0)), ?_, ?_⟩
  · have hsqrt := (Real.hasDerivAt_sqrt hfne).comp 0 hd
    change HasDerivAt (fun t => Real.sqrt (f t))
      (1 / (2 * Real.sqrt (f 0)) * (η * d)) 0 at hsqrt
    rw [hvalue] at hsqrt
    convert hsqrt using 1; first | rfl | ring
  · have hsqrt := (Real.hasDerivAt_sqrt hne).comp 0 hD
    change HasDerivAt (fun t => Real.sqrt (F t))
      (1 / (2 * Real.sqrt (F 0)) * d) 0 at hsqrt
    convert hsqrt using 1; first | rfl | ring

theorem ScaledOpeningDerivative.finset_sum {ι : Type*} {η : ℝ}
    (s : Finset ι) {f F : ι → ℝ → ℝ}
    (h : ∀ i ∈ s, ScaledOpeningDerivative η (f i) (F i)) :
    ScaledOpeningDerivative η
      (fun t => ∑ i ∈ s, f i t)
      (fun t => ∑ i ∈ s, F i t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using ScaledOpeningDerivative.const η 0
  | @insert i s hi ih =>
      simpa [Finset.sum_insert hi] using
        (h i (Finset.mem_insert_self _ _)).add
          (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem ScaledOpeningDerivative.finset_prod {ι : Type*} {η : ℝ}
    (s : Finset ι) {f F : ι → ℝ → ℝ}
    (h : ∀ i ∈ s, ScaledOpeningDerivative η (f i) (F i)) :
    ScaledOpeningDerivative η
      (fun t => ∏ i ∈ s, f i t)
      (fun t => ∏ i ∈ s, F i t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using ScaledOpeningDerivative.const η 1
  | @insert i s hi ih =>
      simpa [Finset.prod_insert hi] using
        (h i (Finset.mem_insert_self _ _)).mul
          (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem openingAmbient_scaledDerivative {r : ℕ}
    (a : Fin (r + 1) → ℝ) (η : ℝ) (i : Fin (r + 1)) :
    ScaledOpeningDerivative η
      (fun t => openingAmbient a (η * t) (t ^ 2) i)
      (fun t => openingAmbient a t (t ^ 2) i) := by
  unfold openingAmbient
  simp only [Function.update_apply]
  split_ifs
  · have hsq : HasDerivAt (fun t : ℝ => t ^ 2) 0 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).fun_pow 2
    exact ⟨by simp, 0, by simpa using hsq, hsq⟩
  · refine ⟨by simp, -1, ?_, ?_⟩
    · simpa [mul_comm] using
        (hasDerivAt_const (0 : ℝ) (a 0)).fun_sub
          ((hasDerivAt_id (0 : ℝ)).const_mul η)
    · simpa using
        (hasDerivAt_const (0 : ℝ) (a 0)).fun_sub
          (hasDerivAt_id (0 : ℝ))
  · exact ScaledOpeningDerivative.const η (a i)

theorem ScaledOpeningDerivative.quadraticCoordinate {η : ℝ}
    {f F : ℝ → ℝ} (h : ScaledOpeningDerivative η f F) :
    ScaledOpeningDerivative η
      (fun t => quadraticCoordinate (f t))
      (fun t => quadraticCoordinate (F t)) := by
  unfold MetricCodes.Spherical.HigherHierarchy.quadraticCoordinate
  simpa using h.mul ((ScaledOpeningDerivative.const η 1).add h)

theorem ScaledOpeningDerivative.spectralAtom {η : ℝ}
    {f F : ℝ → ℝ} (h : ScaledOpeningDerivative η f F)
    (hpositive : 0 < F 0) :
    ScaledOpeningDerivative η
      (fun t => spectralAtom (f t))
      (fun t => spectralAtom (F t)) := by
  unfold MetricCodes.Spherical.HigherHierarchy.spectralAtom
  have hquad := h.quadraticCoordinate
  have hqpos : MetricCodes.Spherical.HigherHierarchy.quadraticCoordinate (F 0) ≠ 0 := by
    unfold MetricCodes.Spherical.HigherHierarchy.quadraticCoordinate
    positivity
  have hden := (ScaledOpeningDerivative.const η 1).add
    ((ScaledOpeningDerivative.const η 2).mul h)
  have hdenzero : 1 + 2 * F 0 ≠ 0 := by positivity
  simpa using (hquad.sqrt hqpos).div hden hdenzero

theorem lagrangeWeight_opening_scaledDerivative {r : ℕ}
    {a : Fin (r + 1) → ℝ} {b : Fin r → ℝ}
    (h : Interlacing a b) (hzero : a (Fin.last r) = 0)
    (η : ℝ) (i : Fin (r + 1)) :
    ScaledOpeningDerivative η
      (fun t => lagrangeWeight (openingAmbient a (η * t) (t ^ 2)) b i)
      (fun t => lagrangeWeight (openingAmbient a t (t ^ 2)) b i) := by
  unfold lagrangeWeight lagrangeNumerator lagrangeDenominator
  have hnum : ScaledOpeningDerivative η
      (fun t => ∏ j : Fin r,
        (quadraticCoordinate (openingAmbient a (η * t) (t ^ 2) i) -
          quadraticCoordinate (b j)))
      (fun t => ∏ j : Fin r,
        (quadraticCoordinate (openingAmbient a t (t ^ 2) i) -
          quadraticCoordinate (b j))) := by
    exact ScaledOpeningDerivative.finset_prod Finset.univ fun j _ =>
      (openingAmbient_scaledDerivative a η i).quadraticCoordinate.sub
        (ScaledOpeningDerivative.const η (quadraticCoordinate (b j)))
  have hden : ScaledOpeningDerivative η
      (fun t => ∏ j : Fin r,
        (quadraticCoordinate (openingAmbient a (η * t) (t ^ 2) i) -
          quadraticCoordinate (openingAmbient a (η * t) (t ^ 2)
            (i.succAbove j))))
      (fun t => ∏ j : Fin r,
        (quadraticCoordinate (openingAmbient a t (t ^ 2) i) -
          quadraticCoordinate (openingAmbient a t (t ^ 2)
            (i.succAbove j)))) := by
    exact ScaledOpeningDerivative.finset_prod Finset.univ fun j _ =>
      (openingAmbient_scaledDerivative a η i).quadraticCoordinate.sub
        (openingAmbient_scaledDerivative a η (i.succAbove j)).quadraticCoordinate
  have hnonzero :
      (∏ j : Fin r,
        (quadraticCoordinate (openingAmbient a 0 0 i) -
          quadraticCoordinate (openingAmbient a 0 0 (i.succAbove j)))) ≠ 0 := by
    change lagrangeDenominator (openingAmbient a 0 0) i ≠ 0
    rw [openingAmbient_zero hzero]
    exact h.lagrangeDenominator_ne_zero i
  simpa using hnum.div hden (by simpa [zero_pow (by norm_num : 2 ≠ 0)] using hnonzero)

def openingRegularGamma {r : ℕ}
    (a : Fin (r + 1) → ℝ) (b : Fin r → ℝ) (η t : ℝ) : ℝ :=
  ∑ i : Fin r,
    lagrangeWeight (openingAmbient a (η * t) (t ^ 2)) b i.castSucc *
      spectralAtom (openingAmbient a (η * t) (t ^ 2) i.castSucc)

theorem openingRegularGamma_scaledDerivative {r : ℕ}
    {a : Fin (r + 1) → ℝ} {b : Fin r → ℝ}
    (h : Interlacing a b) (hzero : a (Fin.last r) = 0)
    (η : ℝ) :
    ScaledOpeningDerivative η
      (openingRegularGamma a b η) (openingRegularGamma a b 1) := by
  unfold openingRegularGamma
  simpa only [one_mul] using
    (ScaledOpeningDerivative.finset_sum Finset.univ fun i _ =>
    (lagrangeWeight_opening_scaledDerivative h hzero η i.castSucc).mul
      ((openingAmbient_scaledDerivative a η i.castSucc).spectralAtom
        (by simpa [openingAmbient_zero hzero] using
          (h.stabilizer_pos i).trans (h.2 i).1)))

theorem tendsto_spectralAtom_sq_div :
    Tendsto (fun t : ℝ => spectralAtom (t ^ 2) / t)
      (𝓝[>] 0) (nhds 1) := by
  let q : ℝ → ℝ := fun t =>
    Real.sqrt (1 + t ^ 2) / (1 + 2 * t ^ 2)
  have hq : Continuous q := by
    dsimp [q]
    apply Continuous.div₀
    · exact Real.continuous_sqrt.comp
        (continuous_const.add (continuous_id.pow 2))
    · exact continuous_const.add
        (continuous_const.mul (continuous_id.pow 2))
    · intro t
      positivity
  have htend : Tendsto q (𝓝[>] 0) (nhds 1) := by
    convert hq.continuousAt.tendsto.mono_left nhdsWithin_le_nhds using 1;
      simp [q]
  have heq : (fun t : ℝ => spectralAtom (t ^ 2) / t) =ᶠ[𝓝[>] 0] q := by
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    unfold spectralAtom quadraticCoordinate q
    rw [Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq_eq_abs, abs_of_pos ht]
    field_simp [ht.ne']
  exact htend.congr' heq.symm

theorem tendsto_sphericalEntropy_sq_div :
    Tendsto (fun t : ℝ => MetricCodes.sphericalEntropy (t ^ 2) / t)
      (𝓝[>] 0) (nhds 0) := by
  let f : ℝ → ℝ := fun t =>
    (1 + t ^ 2) * Real.logb 2 (1 + t ^ 2)
  have hsquare : HasDerivAt (fun t : ℝ => t ^ 2) 0 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).fun_pow 2
  have hinner : HasDerivAt (fun t : ℝ => 1 + t ^ 2) 0 0 := by
    simpa using (hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_add hsquare
  have hlog : HasDerivAt (fun t : ℝ => Real.logb 2 (1 + t ^ 2)) 0 0 := by
    unfold Real.logb
    have hlogbase : HasDerivAt Real.log 1 (1 + (0 : ℝ) ^ 2) := by
      simpa using Real.hasDerivAt_log (by norm_num : (1 : ℝ) ≠ 0)
    have hnatural := hlogbase.comp 0 hinner
    simpa [Function.comp_def] using hnatural.div_const (Real.log 2)
  have hf : HasDerivAt f 0 0 := by
    dsimp [f]
    simpa using hinner.fun_mul hlog
  have hfirst : Tendsto (fun t : ℝ => f t / t)
      (𝓝[>] 0) (nhds 0) := by
    have hslope := hf.tendsto_slope_zero_right
    simpa [f, div_eq_mul_inv, mul_comm, smul_eq_mul] using hslope
  have hsecond : Tendsto (fun t : ℝ => 2 * (t * Real.logb 2 t))
      (𝓝[>] 0) (nhds 0) := by
    have hnatural := Real.continuous_mul_log.continuousAt
      (x := (0 : ℝ))
    have hbase : Tendsto (fun t : ℝ => t * Real.logb 2 t)
        (𝓝[>] 0) (nhds 0) := by
      unfold Real.logb
      have h : Tendsto (fun t : ℝ => (t * Real.log t) / Real.log 2)
          (nhds (0 : ℝ)) (nhds 0) := by
        simpa using hnatural.tendsto.div_const (Real.log 2)
      simpa [div_eq_mul_inv, mul_assoc] using
        h.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    convert hbase.const_mul 2 using 1; simp
  have heq : (fun t : ℝ => MetricCodes.sphericalEntropy (t ^ 2) / t)
      =ᶠ[𝓝[>] 0] (fun t => f t / t - 2 * (t * Real.logb 2 t)) := by
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    unfold MetricCodes.sphericalEntropy
    rw [Real.logb_pow]
    dsimp [f]
    field_simp [ht.ne']
  simpa using (hfirst.sub hsecond).congr' heq.symm

theorem tendsto_opening_entropy_slope {a η : ℝ}
    (ha : 0 < a) :
    Tendsto
      (fun t : ℝ =>
        (MetricCodes.sphericalEntropy (a - η * t) -
          MetricCodes.sphericalEntropy a +
          MetricCodes.sphericalEntropy (t ^ 2)) / t)
      (𝓝[>] 0)
      (nhds (-(η * Real.logb 2 ((1 + a) / a)))) := by
  have hlinear : HasDerivAt (fun t : ℝ => a - η * t) (-η) 0 := by
    simpa [mul_comm] using
      (hasDerivAt_const (0 : ℝ) a).fun_sub
        ((hasDerivAt_id (0 : ℝ)).const_mul η)
  have hbase : HasDerivAt MetricCodes.sphericalEntropy
      (Real.logb 2 ((1 + a) / a)) (a - η * (0 : ℝ)) := by
    simpa using MetricCodes.Spherical.hasDerivAt_sphericalEntropy ha
  have houter := hbase.comp 0 hlinear
  have hfirst : Tendsto
      (fun t : ℝ =>
        (MetricCodes.sphericalEntropy (a - η * t) -
          MetricCodes.sphericalEntropy a) / t)
      (𝓝[>] 0)
      (nhds (-(η * Real.logb 2 ((1 + a) / a)))) := by
    convert houter.tendsto_slope_zero_right using 1 <;>
      simp [div_eq_mul_inv, smul_eq_mul, mul_comm]
  have h := hfirst.add tendsto_sphericalEntropy_sq_div
  convert h using 1 <;> simp [add_div]

theorem Gamma_opening_eq_regular_add {r : ℕ}
    (a : Fin (r + 1) → ℝ) (b : Fin r → ℝ) (η t : ℝ) :
    Gamma (openingAmbient a (η * t) (t ^ 2)) b =
      openingRegularGamma a b η t +
        lagrangeWeight (openingAmbient a (η * t) (t ^ 2)) b (Fin.last r) *
          spectralAtom (t ^ 2) := by
  unfold Gamma openingRegularGamma
  rw [Fin.sum_univ_castSucc]
  simp [openingAmbient]

theorem openingRegularGamma_zero {r : ℕ}
    {a : Fin (r + 1) → ℝ} {b : Fin r → ℝ}
    (hzero : a (Fin.last r) = 0) (η : ℝ) :
    openingRegularGamma a b η 0 = Gamma a b := by
  have hsplit := Gamma_opening_eq_regular_add a b η 0
  simpa [openingAmbient_zero hzero, spectralAtom, quadraticCoordinate] using
    hsplit.symm

theorem tendsto_opening_terminalWeight {r : ℕ}
    {a : Fin (r + 1) → ℝ} {b : Fin r → ℝ}
    (h : Interlacing a b) (hzero : a (Fin.last r) = 0) (η : ℝ) :
    Tendsto
      (fun t : ℝ =>
        lagrangeWeight (openingAmbient a (η * t) (t ^ 2)) b (Fin.last r))
      (𝓝[>] 0)
      (nhds (lagrangeWeight a b (Fin.last r))) := by
  obtain ⟨_, d, hd, _⟩ :=
    lagrangeWeight_opening_scaledDerivative h hzero η (Fin.last r)
  have ht := hd.continuousAt.tendsto.mono_left
    (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  simpa [openingAmbient_zero hzero] using ht

theorem tendsto_openingRegularGamma_slope {r : ℕ}
    {a : Fin (r + 1) → ℝ} {b : Fin r → ℝ}
    (h : Interlacing a b) (hzero : a (Fin.last r) = 0) (η : ℝ) :
    Tendsto
      (fun t : ℝ =>
        (openingRegularGamma a b η t - Gamma a b) / t)
      (𝓝[>] 0)
      (nhds (η * deriv (openingRegularGamma a b 1) 0)) := by
  obtain ⟨_, d, hd, hunit⟩ :=
    openingRegularGamma_scaledDerivative h hzero η
  have hdvalue : d = deriv (openingRegularGamma a b 1) 0 :=
    hunit.deriv.symm
  have hslope := hd.tendsto_slope_zero_right
  rw [hdvalue] at hslope
  simpa [openingRegularGamma_zero hzero, div_eq_mul_inv,
    smul_eq_mul, mul_comm] using hslope

theorem tendsto_Gamma_opening_slope {r : ℕ}
    {a : Fin (r + 1) → ℝ} {b : Fin r → ℝ}
    (h : Interlacing a b) (hzero : a (Fin.last r) = 0) (η : ℝ) :
    Tendsto
      (fun t : ℝ =>
        (Gamma (openingAmbient a (η * t) (t ^ 2)) b - Gamma a b) / t)
      (𝓝[>] 0)
      (nhds (η * deriv (openingRegularGamma a b 1) 0 +
        lagrangeWeight a b (Fin.last r))) := by
  have hregular := tendsto_openingRegularGamma_slope h hzero η
  have hterminal :=
    (tendsto_opening_terminalWeight h hzero η).mul
      tendsto_spectralAtom_sq_div
  have hsum := hregular.add hterminal
  have heq :
      (fun t : ℝ =>
        (Gamma (openingAmbient a (η * t) (t ^ 2)) b - Gamma a b) / t)
        =ᶠ[𝓝[>] 0]
      (fun t =>
        (openingRegularGamma a b η t - Gamma a b) / t +
          lagrangeWeight (openingAmbient a (η * t) (t ^ 2)) b
            (Fin.last r) * (spectralAtom (t ^ 2) / t)) := by
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    rw [Gamma_opening_eq_regular_add]
    field_simp [ht.ne']
    ring
  simpa using hsum.congr' heq.symm

theorem sum_sphericalEntropy_update {n : ℕ}
    (a : Fin n → ℝ) (i : Fin n) (x : ℝ) :
    (∑ j : Fin n, MetricCodes.sphericalEntropy (Function.update a i x j)) =
      (∑ j : Fin n, MetricCodes.sphericalEntropy (a j)) -
        MetricCodes.sphericalEntropy (a i) + MetricCodes.sphericalEntropy x := by
  classical
  have hupdate :
      (fun j : Fin n => MetricCodes.sphericalEntropy (Function.update a i x j)) =
        Function.update (fun j : Fin n => MetricCodes.sphericalEntropy (a j))
          i (MetricCodes.sphericalEntropy x) := by
    funext j
    by_cases hij : j = i <;> simp [hij]
  rw [hupdate, Finset.sum_update_of_mem (Finset.mem_univ i)]
  rw [Finset.sdiff_singleton_eq_erase]
  have hsplit := Finset.add_sum_erase (Finset.univ : Finset (Fin n))
    (fun j => MetricCodes.sphericalEntropy (a j)) (Finset.mem_univ i)
  linarith

theorem Phi_opening_eq {r : ℕ}
    (hr : 0 < r)
    {a : Fin (r + 1) → ℝ} {b : Fin r → ℝ}
    (hzero : a (Fin.last r) = 0) (η t : ℝ) :
    Phi (openingAmbient a (η * t) (t ^ 2)) b - Phi a b =
      MetricCodes.sphericalEntropy (a 0 - η * t) -
        MetricCodes.sphericalEntropy (a 0) +
        MetricCodes.sphericalEntropy (t ^ 2) := by
  have hne := zero_ne_last_of_level_pos hr
  unfold Phi openingAmbient
  rw [sum_sphericalEntropy_update, sum_sphericalEntropy_update]
  have hlast :
      Function.update a 0 (a 0 - η * t) (Fin.last r) = 0 := by
    simp [Ne.symm hne, hzero]
  rw [hlast]
  simp [MetricCodes.sphericalEntropy]
  ring

theorem eventually_Phi_opening_lt {r : ℕ}
    (hr : 0 < r)
    {a : Fin (r + 1) → ℝ} {b : Fin r → ℝ}
    (h : Interlacing a b) (hzero : a (Fin.last r) = 0)
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ t : ℝ in 𝓝[>] 0,
      Phi (openingAmbient a (η * t) (t ^ 2)) b < Phi a b := by
  let i : Fin r := ⟨0, hr⟩
  have ha : 0 < a 0 := by
    have hi := (h.stabilizer_pos i).trans (h.2 i).1
    simpa [i] using hi
  have hlog : 0 < Real.logb 2 ((1 + a 0) / a 0) := by
    apply Real.logb_pos (by norm_num : (1 : ℝ) < 2)
    exact (lt_div_iff₀ ha).mpr (by linarith)
  have hnegative : -(η * Real.logb 2 ((1 + a 0) / a 0)) < 0 := by
    exact neg_neg_of_pos (mul_pos hη hlog)
  have hlimit := tendsto_opening_entropy_slope (η := η) ha
  have hevent := hlimit.eventually (gt_mem_nhds hnegative)
  filter_upwards [hevent, self_mem_nhdsWithin] with t ht (htpos : 0 < t)
  have hnegative' := (div_lt_iff₀ htpos).mp ht
  have hphi := Phi_opening_eq (b := b) hr hzero η t
  linarith

def openingContractionSpeed {r : ℕ}
    (a : Fin (r + 1) → ℝ) (b : Fin r → ℝ) : ℝ :=
  lagrangeWeight a b (Fin.last r) /
    (2 * (|deriv (openingRegularGamma a b 1) 0| + 1))

theorem openingContractionSpeed_pos {r : ℕ}
    {a : Fin (r + 1) → ℝ} {b : Fin r → ℝ}
    (h : Interlacing a b) : 0 < openingContractionSpeed a b := by
  unfold openingContractionSpeed
  exact div_pos (h.lagrangeWeight_pos (Fin.last r)) (by positivity)

theorem opening_spectralSlope_pos {r : ℕ}
    {a : Fin (r + 1) → ℝ} {b : Fin r → ℝ}
    (h : Interlacing a b) :
    0 < openingContractionSpeed a b *
        deriv (openingRegularGamma a b 1) 0 +
      lagrangeWeight a b (Fin.last r) := by
  let D : ℝ := deriv (openingRegularGamma a b 1) 0
  let w : ℝ := lagrangeWeight a b (Fin.last r)
  let η : ℝ := openingContractionSpeed a b
  have hw : 0 < w := h.lagrangeWeight_pos (Fin.last r)
  have hη : 0 < η := openingContractionSpeed_pos h
  have hidentity : 2 * η * (|D| + 1) = w := by
    dsimp [η, D, w, openingContractionSpeed]
    field_simp
  have hbound : -|D| ≤ D := neg_abs_le D
  have hηbound := mul_le_mul_of_nonneg_left hbound hη.le
  dsimp [η, D, w] at hidentity hηbound ⊢
  nlinarith [abs_nonneg (deriv (openingRegularGamma a b 1) 0)]

theorem eventually_Gamma_opening_gt {r : ℕ}
    {a : Fin (r + 1) → ℝ} {b : Fin r → ℝ}
    (h : Interlacing a b) (hzero : a (Fin.last r) = 0) :
    ∀ᶠ t : ℝ in 𝓝[>] 0,
      Gamma a b <
        Gamma
          (openingAmbient a (openingContractionSpeed a b * t) (t ^ 2)) b := by
  let η : ℝ := openingContractionSpeed a b
  have hlimit := tendsto_Gamma_opening_slope h hzero η
  have hpositive : 0 < η * deriv (openingRegularGamma a b 1) 0 +
      lagrangeWeight a b (Fin.last r) := opening_spectralSlope_pos h
  have hevent := hlimit.eventually (lt_mem_nhds hpositive)
  filter_upwards [hevent, self_mem_nhdsWithin]
    with t ht (htpos : 0 < t)
  have hdiff := (lt_div_iff₀ htpos).mp ht
  dsimp [η] at hdiff ⊢
  linarith

theorem eventually_opening_interlacing {r : ℕ}
    {a : Fin (r + 1) → ℝ} {b : Fin r → ℝ}
    (h : Interlacing a b) (hzero : a (Fin.last r) = 0)
    (η : ℝ) :
    ∀ᶠ t : ℝ in 𝓝[>] 0,
      Interlacing (openingAmbient a (η * t) (t ^ 2)) b := by
  have hcontinuous (i : Fin (r + 1)) :
      Continuous (fun t : ℝ => openingAmbient a (η * t) (t ^ 2) i) := by
    unfold openingAmbient
    simp only [Function.update_apply]
    split_ifs <;> fun_prop
  have htend (i : Fin (r + 1)) :
      Tendsto (fun t : ℝ => openingAmbient a (η * t) (t ^ 2) i)
        (nhds 0) (nhds (a i)) := by
    have hi := (hcontinuous i).continuousAt (x := (0 : ℝ))
    convert hi.tendsto using 1; simp [openingAmbient_zero hzero]
  have hpair (i : Fin r) :
      ∀ᶠ t : ℝ in nhds (0 : ℝ),
        b i < openingAmbient a (η * t) (t ^ 2) i.castSucc ∧
          openingAmbient a (η * t) (t ^ 2) i.succ < b i := by
    exact (htend i.castSucc).eventually (lt_mem_nhds (h.2 i).1) |>.and
      ((htend i.succ).eventually (gt_mem_nhds (h.2 i).2))
  have hall : ∀ᶠ t : ℝ in nhds (0 : ℝ), ∀ i : Fin r,
      b i < openingAmbient a (η * t) (t ^ 2) i.castSucc ∧
        openingAmbient a (η * t) (t ^ 2) i.succ < b i :=
    eventually_all.2 hpair
  filter_upwards [nhdsWithin_le_nhds hall] with t ht
  refine ⟨?_, ht⟩
  simp [openingAmbient, sq_nonneg]

theorem exists_sameLevel_opening_strict_refinement {r : ℕ}
    (hr : 0 < r)
    {a : Fin (r + 1) → ℝ} {b : Fin r → ℝ}
    (h : Interlacing a b) (hzero : a (Fin.last r) = 0) :
    ∃ A : Fin (r + 1) → ℝ,
      0 < A (Fin.last r) ∧ Interlacing A b ∧
        Gamma a b < Gamma A b ∧ Phi A b < Phi a b := by
  let η : ℝ := openingContractionSpeed a b
  have hη : 0 < η := openingContractionSpeed_pos h
  have hspectral := eventually_Gamma_opening_gt h hzero
  have hentropy := eventually_Phi_opening_lt hr h hzero hη
  have hinterlacing := eventually_opening_interlacing h hzero η
  have hgood : ∀ᶠ t : ℝ in 𝓝[>] 0,
      ∃ A : Fin (r + 1) → ℝ,
        0 < A (Fin.last r) ∧ Interlacing A b ∧
          Gamma a b < Gamma A b ∧ Phi A b < Phi a b := by
    filter_upwards [hspectral, hentropy, hinterlacing, self_mem_nhdsWithin]
      with t htGamma htPhi htInterlacing (ht : 0 < t)
    refine ⟨openingAmbient a (η * t) (t ^ 2), ?_,
      htInterlacing, htGamma, htPhi⟩
    simp [openingAmbient, sq_pos_of_pos ht]
  obtain ⟨t, ht⟩ := hgood.exists
  exact ht

end

noncomputable section

theorem exists_nextLevel_feasible_lt {r : ℕ} {s : ℝ}
    (hs : 0 < s)
    {a : Fin (r + 1) → ℝ} {b : Fin r → ℝ}
    (h : Interlacing a b) (hgap : s < 2 * Gamma a b) :
    ∃ (A : Fin (r + 2) → ℝ) (B : Fin (r + 1) → ℝ),
      Interlacing A B ∧ s < 2 * Gamma A B ∧ Phi A B < Phi a b := by
  by_cases hlast : 0 < a (Fin.last r)
  · obtain ⟨A, B, hAB, hGamma, hPhi⟩ :=
      exists_nextLevel_strict_refinement h hlast
    exact ⟨A, B, hAB, by linarith, hPhi⟩
  · have hzero : a (Fin.last r) = 0 :=
      le_antisymm (le_of_not_gt hlast) (h.ambient_nonneg _)
    cases r with
    | zero =>
        rw [Gamma_zero] at hgap
        have ha : a 0 = 0 := by simpa using hzero
        simp [ha, spectralAtom, quadraticCoordinate] at hgap
        linarith
    | succ r =>
        obtain ⟨A, hlastA, hA, hGammaA, hPhiA⟩ :=
          exists_sameLevel_opening_strict_refinement (Nat.zero_lt_succ r) h hzero
        obtain ⟨C, D, hCD, hGammaC, hPhiC⟩ :=
          exists_nextLevel_strict_refinement hA hlastA
        exact ⟨C, D, hCD, by linarith, lt_trans hPhiC hPhiA⟩

theorem levelRate_nonneg_of_nonempty {r : ℕ} {s : ℝ}
    (h : (levelRateSet r s).Nonempty) :
    0 ≤ levelRate r s := by
  unfold levelRate
  apply le_csInf h
  rintro _ ⟨a, b, hinterlacing, _, rfl⟩
  exact hinterlacing.Phi_nonneg_refinement

theorem levelRate_succ_le_of_feasible {r : ℕ} {s : ℝ}
    (hs : 0 < s) (h : (levelRateSet r s).Nonempty) :
    levelRate (r + 1) s ≤ levelRate r s := by
  unfold levelRate
  apply le_csInf h
  rintro _ ⟨a, b, hinterlacing, hgap, rfl⟩
  obtain ⟨A, B, hAB, hgapAB, hPhi⟩ :=
    exists_nextLevel_feasible_lt hs hinterlacing hgap
  exact (levelRate_le hAB hgapAB).trans hPhi.le

theorem levelRateSet_zero_nonempty_of_interior {s : ℝ}
    (hs : 0 < s) (hs' : s < 1) :
    (levelRateSet 0 s).Nonempty := by
  have hthreshold : 0 < MetricCodes.classicalThreshold s :=
    MetricCodes.classicalThreshold_pos hs hs'
  let a : Fin 1 → ℝ := fun _ => MetricCodes.classicalThreshold s + 1
  let b : Fin 0 → ℝ := Fin.elim0
  have ha : Interlacing a b := by
    constructor
    · dsimp [a]
      linarith
    · intro i
      exact Fin.elim0 i
  have hboundary : spectralAtom (MetricCodes.classicalThreshold s) = s / 2 := by
    have h := MetricCodes.Spherical.classicalThreshold_spectral hs hs'
    rw [MetricCodes.Spherical.Gamma_zero hthreshold] at h
    change 2 * spectralAtom (MetricCodes.classicalThreshold s) = s at h
    linarith
  refine ⟨Phi a b, a, b, ha, ?_, rfl⟩
  rw [Gamma_zero]
  have hmono := spectralAtom_strictMonoOn hthreshold.le
    (show 0 ≤ a 0 by dsimp [a]; linarith)
    (show MetricCodes.classicalThreshold s < a 0 by dsimp [a]; linarith)
  linarith

theorem levelRateSet_nonempty_of_interior (r : ℕ) {s : ℝ}
    (hs : 0 < s) (hs' : s < 1) :
    (levelRateSet r s).Nonempty := by
  induction r with
  | zero =>
      exact levelRateSet_zero_nonempty_of_interior hs hs'
  | succ r ih =>
      obtain ⟨_, a, b, h, hgap, rfl⟩ := ih
      obtain ⟨A, B, hAB, hgapAB, _⟩ :=
        exists_nextLevel_feasible_lt hs h hgap
      exact ⟨Phi A B, A, B, hAB, hgapAB, rfl⟩

theorem levelRate_succ_le {r : ℕ} {s : ℝ}
    (hs : 0 < s) (hs' : s < 1) :
    levelRate (r + 1) s ≤ levelRate r s :=
  levelRate_succ_le_of_feasible hs
    (levelRateSet_nonempty_of_interior r hs hs')

theorem levelRate_le_levelRate_zero {r : ℕ} {s : ℝ}
    (hs : 0 < s) (hs' : s < 1) :
    levelRate r s ≤ levelRate 0 s := by
  induction r with
  | zero => exact le_rfl
  | succ r ih => exact (levelRate_succ_le hs hs').trans ih

theorem levelRate_mono {r : ℕ} {s t : ℝ}
    (hst : s ≤ t) (ht : 0 < t) (ht' : t < 1) :
    levelRate r s ≤ levelRate r t := by
  unfold levelRate
  apply csInf_le_csInf (levelRateSet_bddBelow r s)
    (levelRateSet_nonempty_of_interior r ht ht')
  rintro _ ⟨a, b, h, hgap, hPhi⟩
  exact ⟨a, b, h, hst.trans_lt hgap, hPhi⟩

theorem levelRate_nonneg_all (r : ℕ) (s : ℝ) : 0 ≤ levelRate r s := by
  by_cases hnonempty : (levelRateSet r s).Nonempty
  · exact levelRate_nonneg_of_nonempty hnonempty
  · have hempty : levelRateSet r s = ∅ :=
      Set.not_nonempty_iff_eq_empty.mp hnonempty
    simp [levelRate, hempty]

theorem levelRate_nonnegOn_Icc (r : ℕ) (s : ℝ) :
    ∀ t ∈ Set.Icc (0 : ℝ) s, 0 ≤ levelRate r t := by
  intro t _
  exact levelRate_nonneg_all r t

end

noncomputable section

open Set Filter Topology

theorem exists_localized_minimizer_of_lowerSemicontinuous
    {κ : ℝ → ℝ} {s : ℝ} (hs : 0 ≤ s) (hs' : s < 1)
    (hκ : ∀ t ∈ Set.Icc (0 : ℝ) s, 0 ≤ κ t)
    (hlsc : LowerSemicontinuousOn
      (fun t => κ t +
        MetricCodes.Spherical.SidelnikovLocalization.sliceCost s t)
      (Set.Icc 0 s)) :
    ∃ t ∈ Set.Icc (0 : ℝ) s,
      MetricCodes.Spherical.SidelnikovLocalization.localizedEnvelope κ s =
        κ t + MetricCodes.Spherical.SidelnikovLocalization.sliceCost s t := by
  obtain ⟨t, ht, hmin⟩ :=
    LowerSemicontinuousOn.exists_isMinOn
      (Set.nonempty_Icc.mpr hs) isCompact_Icc hlsc
  refine ⟨t, ht, ?_⟩
  unfold MetricCodes.Spherical.SidelnikovLocalization.localizedEnvelope
  apply le_antisymm
  · exact csInf_le
      (MetricCodes.Spherical.SidelnikovLocalization.localizedEnvelope_bddBelow
        hs' hκ)
      ⟨t, ht, rfl⟩
  · apply le_csInf (Set.Nonempty.image _ (Set.nonempty_Icc.mpr hs))
    rintro _ ⟨x, hx, rfl⟩
    exact hmin hx

theorem exists_positive_localized_minimizer_of_lowerSemicontinuous
    {κ : ℝ → ℝ} {s : ℝ} (hs : 0 ≤ s) (hs' : s < 1)
    (hκ : ∀ t ∈ Set.Icc (0 : ℝ) s, 0 ≤ κ t)
    (hlsc : LowerSemicontinuousOn
      (fun t => κ t +
        MetricCodes.Spherical.SidelnikovLocalization.sliceCost s t)
      (Set.Icc 0 s))
    (hzero : ∃ u ∈ Set.Icc (0 : ℝ) s,
      κ u + MetricCodes.Spherical.SidelnikovLocalization.sliceCost s u <
        κ 0 + MetricCodes.Spherical.SidelnikovLocalization.sliceCost s 0) :
    ∃ t ∈ Set.Ioc (0 : ℝ) s,
      MetricCodes.Spherical.SidelnikovLocalization.localizedEnvelope κ s =
        κ t + MetricCodes.Spherical.SidelnikovLocalization.sliceCost s t := by
  obtain ⟨t, ht, heq⟩ :=
    exists_localized_minimizer_of_lowerSemicontinuous hs hs' hκ hlsc
  obtain ⟨u, hu, huzero⟩ := hzero
  have htu :
      κ t + MetricCodes.Spherical.SidelnikovLocalization.sliceCost s t ≤
        κ u + MetricCodes.Spherical.SidelnikovLocalization.sliceCost s u := by
    rw [← heq]
    exact MetricCodes.Spherical.SidelnikovLocalization.localizedEnvelope_le
      hs' hu hκ
  have htpos : 0 < t := by
    rcases lt_or_eq_of_le ht.1 with htpos | rfl
    · exact htpos
    · linarith
  exact ⟨t, ⟨htpos, ht.2⟩, heq⟩

theorem sliceCost_sub_zero {s t : ℝ}
    (hs : s < 1) (ht : t < 1) :
    MetricCodes.Spherical.SidelnikovLocalization.sliceCost s t -
        MetricCodes.Spherical.SidelnikovLocalization.sliceCost s 0 =
      (1 / 2 : ℝ) * Real.logb 2 (1 - t) := by
  have hs' : 1 - s ≠ 0 := by linarith
  have ht' : 1 - t ≠ 0 := by linarith
  unfold MetricCodes.Spherical.SidelnikovLocalization.sliceCost
  norm_num only [sub_zero]
  rw [Real.logb_div ht' hs',
    Real.logb_div (by norm_num : (1 : ℝ) ≠ 0) hs']
  simp
  ring

theorem sliceCost_sub_zero_le_neg_linear {s t : ℝ}
    (hs : s < 1) (ht : t < 1) :
    MetricCodes.Spherical.SidelnikovLocalization.sliceCost s t -
        MetricCodes.Spherical.SidelnikovLocalization.sliceCost s 0 ≤
      -t / (2 * Real.log 2) := by
  rw [sliceCost_sub_zero hs ht]
  have hlog : Real.log (1 - t) ≤ -t := by
    simpa using Real.log_le_sub_one_of_pos (by linarith : 0 < 1 - t)
  have hbase : 0 < Real.log 2 := Real.log_pos (by norm_num)
  unfold Real.logb
  calc
    (1 / 2 : ℝ) * (Real.log (1 - t) / Real.log 2) =
        Real.log (1 - t) / (2 * Real.log 2) := by
          field_simp
    _ ≤ -t / (2 * Real.log 2) :=
      (div_le_div_iff_of_pos_right (by positivity)).2 hlog

theorem sliceCost_continuousOn {s : ℝ} (hs : s < 1) :
    ContinuousOn
      (MetricCodes.Spherical.SidelnikovLocalization.sliceCost s)
      (Set.Icc (0 : ℝ) s) := by
  intro t ht
  have harg : (1 - t) / (1 - s) ≠ 0 := by
    exact (div_pos (by linarith [ht.2]) (by linarith)).ne'
  unfold MetricCodes.Spherical.SidelnikovLocalization.sliceCost Real.logb
  fun_prop

theorem levelRate_zero_le_squared_entropy_of_spectral {t : ℝ}
    (ht : 0 < t) (hspectral : t < 2 * spectralAtom (t ^ 2)) :
    levelRate 0 t ≤ MetricCodes.sphericalEntropy (t ^ 2) := by
  let a : Fin 1 → ℝ := fun _ => t ^ 2
  let b : Fin 0 → ℝ := Fin.elim0
  have ha : Interlacing a b := by
    constructor
    · dsimp [a]
      positivity
    · intro i
      exact Fin.elim0 i
  calc
    levelRate 0 t ≤ Phi a b :=
      levelRate_le ha (by simpa [Gamma_zero, a] using hspectral)
    _ = MetricCodes.sphericalEntropy (t ^ 2) := by
      simp [Phi_zero, a]

theorem eventually_squared_spectralCertificate :
    ∀ᶠ t : ℝ in 𝓝[>] 0, t < 2 * spectralAtom (t ^ 2) := by
  have hratio :
      ∀ᶠ t : ℝ in 𝓝[>] 0,
        (1 / 2 : ℝ) < spectralAtom (t ^ 2) / t :=
    tendsto_spectralAtom_sq_div.eventually
      (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))
  filter_upwards [hratio, self_mem_nhdsWithin] with t hratio (ht : 0 < t)
  have hmul := (lt_div_iff₀ ht).mp hratio
  linarith

theorem eventually_levelRate_zero_le_squared_entropy :
    ∀ᶠ t : ℝ in 𝓝[>] 0,
      levelRate 0 t ≤ MetricCodes.sphericalEntropy (t ^ 2) := by
  filter_upwards [eventually_squared_spectralCertificate,
    self_mem_nhdsWithin] with t hspec (ht : 0 < t)
  exact levelRate_zero_le_squared_entropy_of_spectral ht hspec

theorem exists_sliceCost_endpoint_improvement_of_smallEntropy
    {κ : ℝ → ℝ} {s : ℝ} (hs : 0 < s) (hs' : s < 1)
    (hzero : κ 0 = 0)
    (hsmall : ∀ᶠ t : ℝ in 𝓝[>] 0,
      κ t ≤ MetricCodes.sphericalEntropy (t ^ 2)) :
    ∃ u ∈ Set.Icc (0 : ℝ) s,
      κ u + MetricCodes.Spherical.SidelnikovLocalization.sliceCost s u <
        κ 0 + MetricCodes.Spherical.SidelnikovLocalization.sliceCost s 0 := by
  have hbase : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hquarter : 0 < 1 / (4 * Real.log 2) := by positivity
  have hentropy : ∀ᶠ t : ℝ in 𝓝[>] 0,
      MetricCodes.sphericalEntropy (t ^ 2) / t < 1 / (4 * Real.log 2) :=
    tendsto_sphericalEntropy_sq_div.eventually (Iio_mem_nhds hquarter)
  have hupper : ∀ᶠ t : ℝ in 𝓝[>] 0, t < s :=
    (tendsto_id.mono_left nhdsWithin_le_nhds).eventually (Iio_mem_nhds hs)
  have hpositive : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t :=
    self_mem_nhdsWithin
  obtain ⟨t, htpos, htupper, hκ, hent⟩ :=
    (hpositive.and (hupper.and (hsmall.and hentropy))).exists
  refine ⟨t, ⟨htpos.le, htupper.le⟩, ?_⟩
  have hent' : MetricCodes.sphericalEntropy (t ^ 2) <
      t / (4 * Real.log 2) := by
    calc
      MetricCodes.sphericalEntropy (t ^ 2) <
          (1 / (4 * Real.log 2)) * t := (div_lt_iff₀ htpos).mp hent
      _ = t / (4 * Real.log 2) := by ring
  have hcost := sliceCost_sub_zero_le_neg_linear hs' (lt_trans htupper hs')
  have hcost' :
      MetricCodes.Spherical.SidelnikovLocalization.sliceCost s t -
          MetricCodes.Spherical.SidelnikovLocalization.sliceCost s 0 ≤
        -(t / (2 * Real.log 2)) := by
    simpa only [neg_div] using hcost
  have hlinear : t / (4 * Real.log 2) < t / (2 * Real.log 2) := by
    exact (div_lt_div_iff_of_pos_left htpos (by positivity) (by positivity)).2
      (by nlinarith)
  rw [hzero]
  linarith

theorem exists_positive_localized_minimizer_of_lsc_and_smallEntropy
    {κ : ℝ → ℝ} {s : ℝ} (hs : 0 < s) (hs' : s < 1)
    (hκ : ∀ t ∈ Set.Icc (0 : ℝ) s, 0 ≤ κ t)
    (hzero : κ 0 = 0)
    (hsmall : ∀ᶠ t : ℝ in 𝓝[>] 0,
      κ t ≤ MetricCodes.sphericalEntropy (t ^ 2))
    (hlsc : LowerSemicontinuousOn κ (Set.Icc (0 : ℝ) s)) :
    ∃ t ∈ Set.Ioc (0 : ℝ) s,
      MetricCodes.Spherical.SidelnikovLocalization.localizedEnvelope κ s =
        κ t + MetricCodes.Spherical.SidelnikovLocalization.sliceCost s t := by
  exact exists_positive_localized_minimizer_of_lowerSemicontinuous hs.le hs' hκ
    (hlsc.add (sliceCost_continuousOn hs').lowerSemicontinuousOn)
    (exists_sliceCost_endpoint_improvement_of_smallEntropy hs hs' hzero hsmall)

theorem exists_positive_localized_levelRate_minimizer_of_lsc_and_zero
    {r : ℕ} {s : ℝ} (hs : 0 < s) (hs' : s < 1)
    (hκ : ∀ t ∈ Set.Icc (0 : ℝ) s, 0 ≤ levelRate r t)
    (hzero : levelRate r 0 = 0)
    (hupper : ∀ᶠ t : ℝ in 𝓝[>] 0,
      levelRate r t ≤ levelRate 0 t)
    (hlsc : LowerSemicontinuousOn (levelRate r) (Set.Icc (0 : ℝ) s)) :
    ∃ t ∈ Set.Ioc (0 : ℝ) s,
      MetricCodes.Spherical.SidelnikovLocalization.localizedEnvelope
          (levelRate r) s =
        levelRate r t +
          MetricCodes.Spherical.SidelnikovLocalization.sliceCost s t := by
  apply exists_positive_localized_minimizer_of_lsc_and_smallEntropy
    hs hs' hκ hzero _ hlsc
  filter_upwards [hupper, eventually_levelRate_zero_le_squared_entropy]
    with t hrt hzero
  exact hrt.trans hzero

theorem levelRate_at_zero (r : ℕ) :
    levelRate r 0 = 0 := by
  have hsquare : Tendsto (fun t : ℝ => t ^ 2) (𝓝[>] 0) (nhds 0) := by
    simpa using
      ((tendsto_id : Tendsto (fun t : ℝ => t) (nhds 0) (nhds 0)).pow 2).mono_left
        (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  have hentropy : Tendsto
      (fun t : ℝ => MetricCodes.sphericalEntropy (t ^ 2))
      (𝓝[>] 0) (nhds 0) := by
    simpa [Function.comp_def, MetricCodes.sphericalEntropy] using
      (MetricCodes.Spherical.sphericalEntropy_continuous.continuousAt
        (x := (0 : ℝ))).tendsto.comp hsquare
  have hupper : ∀ᶠ t : ℝ in 𝓝[>] 0, t < 1 :=
    (tendsto_id.mono_left nhdsWithin_le_nhds).eventually
      (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1))
  have hpositive : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t :=
    self_mem_nhdsWithin
  have hbound : ∀ᶠ t : ℝ in 𝓝[>] 0,
      levelRate r 0 ≤ MetricCodes.sphericalEntropy (t ^ 2) := by
    filter_upwards [eventually_levelRate_zero_le_squared_entropy,
      hpositive, hupper] with t hclassical ht ht'
    exact (levelRate_mono ht.le ht ht').trans
      ((levelRate_le_levelRate_zero ht ht').trans hclassical)
  exact le_antisymm (ge_of_tendsto hentropy hbound)
    (levelRate_nonneg_all r 0)

theorem exists_positive_localized_levelRate_minimizer_of_lsc
    {r : ℕ} {s : ℝ} (hs : 0 < s) (hs' : s < 1)
    (hlsc : LowerSemicontinuousOn (levelRate r) (Set.Icc (0 : ℝ) s)) :
    ∃ t ∈ Set.Ioc (0 : ℝ) s,
      MetricCodes.Spherical.SidelnikovLocalization.localizedEnvelope
          (levelRate r) s =
        levelRate r t +
          MetricCodes.Spherical.SidelnikovLocalization.sliceCost s t := by
  apply exists_positive_localized_levelRate_minimizer_of_lsc_and_zero
    hs hs' (levelRate_nonnegOn_Icc r s) (levelRate_at_zero r) _ hlsc
  have hupper : ∀ᶠ t : ℝ in 𝓝[>] 0, t < 1 :=
    (tendsto_id.mono_left nhdsWithin_le_nhds).eventually
      (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1))
  filter_upwards [self_mem_nhdsWithin, hupper] with t (ht : 0 < t) ht'
  exact levelRate_le_levelRate_zero ht ht'

end

noncomputable section

open Filter
open scoped BigOperators Topology

namespace CompactificationEntropy

theorem logb_one_add_le_sphericalEntropy {u : ℝ} (hu : 0 ≤ u) :
    Real.logb 2 (1 + u) ≤ MetricCodes.sphericalEntropy u := by
  rcases hu.eq_or_lt with rfl | hu
  · norm_num [MetricCodes.sphericalEntropy]
  · rw [MetricCodes.sphericalEntropy_eq_log_add hu]
    have hratio : 1 ≤ (1 + u) / u := by
      apply (le_div_iff₀ hu).2
      linarith
    have hlog : 0 ≤ Real.logb 2 ((1 + u) / u) :=
      Real.logb_nonneg (by norm_num : (1 : ℝ) < 2) hratio
    nlinarith [mul_nonneg hu.le hlog]

theorem entropy_gap_nonneg {r : ℕ}
    {a : Fin (r + 1) → ℝ} {b : Fin r → ℝ}
    (h : Interlacing a b) (i : Fin r) :
    0 ≤ MetricCodes.sphericalEntropy (a i.castSucc) -
      MetricCodes.sphericalEntropy (b i) :=
  MetricCodes.Spherical.sphericalEntropy_sub_nonneg
    (h.stabilizer_pos i).le (h.2 i).1.le

theorem terminal_entropy_le_Phi {r : ℕ}
    {a : Fin (r + 1) → ℝ} {b : Fin r → ℝ}
    (h : Interlacing a b) :
    MetricCodes.sphericalEntropy (a (Fin.last r)) ≤ Phi a b := by
  rw [Phi_eq_sum_entropy_gaps]
  have hsum : 0 ≤ ∑ i : Fin r,
      (MetricCodes.sphericalEntropy (a i.castSucc) -
        MetricCodes.sphericalEntropy (b i)) :=
    Finset.sum_nonneg fun i _ => entropy_gap_nonneg h i
  linarith

theorem entropy_gap_le_Phi {r : ℕ}
    {a : Fin (r + 1) → ℝ} {b : Fin r → ℝ}
    (h : Interlacing a b) (i : Fin r) :
    MetricCodes.sphericalEntropy (a i.castSucc) -
        MetricCodes.sphericalEntropy (b i) ≤ Phi a b := by
  rw [Phi_eq_sum_entropy_gaps]
  have hterminal : 0 ≤ MetricCodes.sphericalEntropy (a (Fin.last r)) := by
    have hmono := MetricCodes.Spherical.sphericalEntropy_strictMono.monotoneOn
      (show (0 : ℝ) ∈ Set.Ici 0 by simp)
      (show a (Fin.last r) ∈ Set.Ici 0 from h.1) h.1
    simpa [MetricCodes.sphericalEntropy] using hmono
  have hsum :
      MetricCodes.sphericalEntropy (a i.castSucc) -
          MetricCodes.sphericalEntropy (b i) ≤
        ∑ j : Fin r,
          (MetricCodes.sphericalEntropy (a j.castSucc) -
            MetricCodes.sphericalEntropy (b j)) := by
    exact Finset.single_le_sum
      (fun j _ => entropy_gap_nonneg h j) (Finset.mem_univ i)
  linarith

theorem degree_le_rpow_sub_one_of_sphericalEntropy_le
    {u C : ℝ} (hu : 0 ≤ u)
    (hC : MetricCodes.sphericalEntropy u ≤ C) :
    u ≤ (2 : ℝ) ^ C - 1 := by
  have hlog : Real.logb 2 (1 + u) ≤ C :=
    (logb_one_add_le_sphericalEntropy hu).trans hC
  have hpow : 1 + u ≤ (2 : ℝ) ^ C :=
    (Real.logb_le_iff_le_rpow (by norm_num : (1 : ℝ) < 2)
      (by linarith : 0 < 1 + u)).mp hlog
  linarith

theorem terminal_degree_le_rpow_sub_one_of_Phi_le {r : ℕ}
    {a : Fin (r + 1) → ℝ} {b : Fin r → ℝ}
    (h : Interlacing a b) {C : ℝ} (hC : Phi a b ≤ C) :
    a (Fin.last r) ≤ (2 : ℝ) ^ C - 1 :=
  degree_le_rpow_sub_one_of_sphericalEntropy_le h.1
    ((terminal_entropy_le_Phi h).trans hC)

theorem shifted_degree_ratio_le_rpow_of_entropy_gap_le
    {a b C : ℝ} (hb : 0 < b) (hba : b ≤ a)
    (hC : MetricCodes.sphericalEntropy a -
      MetricCodes.sphericalEntropy b ≤ C) :
    (1 + a) / (1 + b) ≤
      (2 : ℝ) ^ (C + 1 / Real.log 2) := by
  have ha : 0 < a := hb.trans_le hba
  have hlower := logb_one_add_le_sphericalEntropy ha.le
  have hupper :=
    MetricCodes.Spherical.sphericalEntropy_upper_logb_add hb
  have hlog :
      Real.logb 2 (1 + a) - Real.logb 2 (1 + b) ≤
        C + 1 / Real.log 2 := by
    linarith
  have hratio :
      Real.logb 2 ((1 + a) / (1 + b)) ≤
        C + 1 / Real.log 2 := by
    rw [Real.logb_div (by positivity) (by positivity)]
    exact hlog
  exact (Real.logb_le_iff_le_rpow
    (by norm_num : (1 : ℝ) < 2) (by positivity)).mp hratio

theorem degree_ratio_lower_bound_of_entropy_gap_le
    {a b C : ℝ} (hb : 1 ≤ b) (hba : b ≤ a)
    (hC : MetricCodes.sphericalEntropy a -
      MetricCodes.sphericalEntropy b ≤ C) :
    (2 * (2 : ℝ) ^ (C + 1 / Real.log 2))⁻¹ ≤ b / a := by
  have hb₀ : 0 < b := lt_of_lt_of_le (by norm_num) hb
  have ha : 0 < a := hb₀.trans_le hba
  let D : ℝ := (2 : ℝ) ^ (C + 1 / Real.log 2)
  have hD : 0 < D := Real.rpow_pos_of_pos (by norm_num) _
  have hratio : (1 + a) / (1 + b) ≤ D :=
    shifted_degree_ratio_le_rpow_of_entropy_gap_le hb₀ hba hC
  have hshift : 1 + a ≤ D * (1 + b) :=
    (div_le_iff₀ (by positivity : 0 < 1 + b)).mp hratio
  have hdouble : 1 + b ≤ 2 * b := by linarith
  have hbound : a ≤ (2 * D) * b := by
    have hmul := mul_le_mul_of_nonneg_left hdouble hD.le
    nlinarith
  apply (le_div_iff₀ ha).2
  calc
    (2 * D)⁻¹ * a = a / (2 * D) := by ring
    _ ≤ b := (div_le_iff₀ (by positivity : 0 < 2 * D)).mpr
      (by simpa [mul_comm, mul_left_comm, mul_assoc] using hbound)

theorem tendsto_sphericalEntropy_sub_logb_one_add :
    Tendsto (fun a : ℝ =>
      MetricCodes.sphericalEntropy a - Real.logb 2 (1 + a))
      atTop (𝓝 (1 / Real.log 2)) := by
  have hmain :=
    (Real.tendsto_mul_log_one_add_div_atTop 1).div_const (Real.log 2)
  apply hmain.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with a ha
  rw [MetricCodes.sphericalEntropy_eq_log_add ha]
  have hratio : (1 + a) / a = 1 + 1 / a := by
    field_simp
    ring
  rw [hratio]
  unfold Real.logb
  ring

theorem tendsto_sphericalEntropy_sub_of_ratio
    {f : ℝ → ℝ} {c : ℝ} (hc : 0 < c)
    (hf : Tendsto f atTop atTop)
    (hratio : Tendsto (fun a : ℝ => f a / a) atTop (𝓝 c)) :
    Tendsto (fun a : ℝ =>
      MetricCodes.sphericalEntropy a - MetricCodes.sphericalEntropy (f a))
      atTop (𝓝 (-Real.logb 2 c)) := by
  have hinv : Tendsto (fun a : ℝ => a⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero
  have hnormalized :
      Tendsto (fun a : ℝ =>
        (a⁻¹ + f a / a) / (a⁻¹ + 1)) atTop (𝓝 c) := by
    convert (hinv.add hratio).div (hinv.add_const 1)
      (by norm_num : (0 : ℝ) + 1 ≠ 0) using 1
    · ext a
      rfl
    · norm_num
  have hshifted :
      Tendsto (fun a : ℝ => (1 + f a) / (1 + a))
        atTop (𝓝 c) := by
    apply hnormalized.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with a ha
    field_simp
  have hlog : Tendsto
      (fun a : ℝ => Real.logb 2 ((1 + f a) / (1 + a)))
        atTop (𝓝 (Real.logb 2 c)) :=
    (Real.continuousAt_logb hc.ne').tendsto.comp hshifted
  have hfirst := tendsto_sphericalEntropy_sub_logb_one_add
  have hsecond := tendsto_sphericalEntropy_sub_logb_one_add.comp hf
  have hlimit := (hfirst.sub hsecond).sub hlog
  have htarget :
      (1 / Real.log 2 - 1 / Real.log 2) - Real.logb 2 c =
        -Real.logb 2 c := by ring
  rw [htarget] at hlimit
  apply hlimit.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    hf.eventually (eventually_gt_atTop (0 : ℝ))] with a ha hfa
  rw [Real.logb_div (by positivity) (by positivity)]
  simp only [Function.comp_apply]
  ring

def normalizedBoundaryQuadratic (s u : ℝ) : ℝ :=
  1 + u - (s / 2) * (u + 2) * Real.sqrt (1 + u)

def normalizedBoundaryDegree (s u : ℝ) : ℝ :=
  (Real.sqrt (u ^ 2 + 4 * normalizedBoundaryQuadratic s u) - u) / 2

theorem sqrt_degree_mul_one_add_eq
    {a : ℝ} (ha : 0 < a) :
    Real.sqrt (a * (1 + a)) = a * Real.sqrt (1 + a⁻¹) := by
  have hfactor : a * (1 + a) = a ^ 2 * (1 + a⁻¹) := by
    field_simp
    ring
  rw [hfactor, Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq ha.le]

theorem boundaryQuadratic_eq_sq_mul_normalized
    {s a : ℝ} (ha : 0 < a) :
    MetricCodes.Spherical.boundaryQuadratic s a =
      a ^ 2 * normalizedBoundaryQuadratic s a⁻¹ := by
  unfold MetricCodes.Spherical.boundaryQuadratic
    normalizedBoundaryQuadratic
  rw [sqrt_degree_mul_one_add_eq ha]
  field_simp
  ring

theorem boundaryDegree_div_eq_normalized
    {s a : ℝ} (ha : 0 < a) :
    MetricCodes.Spherical.boundaryDegree s a / a =
      normalizedBoundaryDegree s a⁻¹ := by
  have hfactor :
      1 + 4 * MetricCodes.Spherical.boundaryQuadratic s a =
        a ^ 2 *
          (a⁻¹ ^ 2 + 4 * normalizedBoundaryQuadratic s a⁻¹) := by
    rw [boundaryQuadratic_eq_sq_mul_normalized ha]
    field_simp
  unfold MetricCodes.Spherical.boundaryDegree normalizedBoundaryDegree
  rw [hfactor, Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq ha.le]
  field_simp

theorem tendsto_boundaryDegree_div
    {s : ℝ} (hs : s < 1) :
    Tendsto
      (fun a : ℝ => MetricCodes.Spherical.boundaryDegree s a / a)
      atTop (𝓝 (Real.sqrt (1 - s))) := by
  have hcontinuous : Continuous (fun u : ℝ =>
      normalizedBoundaryDegree s u) := by
    unfold normalizedBoundaryDegree normalizedBoundaryQuadratic
    fun_prop
  have hzero : normalizedBoundaryDegree s 0 =
      Real.sqrt (1 - s) := by
    unfold normalizedBoundaryDegree normalizedBoundaryQuadratic
    have hfactor : (0 : ℝ) ^ 2 +
        4 * (1 + 0 - (s / 2) * (0 + 2) * Real.sqrt (1 + 0)) =
          4 * (1 - s) := by
      norm_num
    rw [hfactor, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]
    norm_num
  have hinv : Tendsto (fun a : ℝ => a⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero
  have hlimit := hcontinuous.continuousAt.tendsto.comp hinv
  rw [hzero] at hlimit
  apply hlimit.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with a ha
  exact (boundaryDegree_div_eq_normalized ha).symm

theorem tendsto_boundaryDegree_atTop
    {s : ℝ} (hs : s < 1) :
    Tendsto (MetricCodes.Spherical.boundaryDegree s) atTop atTop := by
  have hroot : 0 < Real.sqrt (1 - s) :=
    Real.sqrt_pos.mpr (sub_pos.mpr hs)
  have hproduct := tendsto_id.atTop_mul_pos hroot
    (tendsto_boundaryDegree_div hs)
  apply hproduct.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with a ha
  field_simp
  simp [mul_comm]

theorem tendsto_entropy_sub_boundaryDegree
    {s : ℝ} (hs : 0 < s) (hs' : s < 1) :
    Tendsto (fun a : ℝ =>
      MetricCodes.sphericalEntropy a -
        MetricCodes.sphericalEntropy
          (MetricCodes.Spherical.boundaryDegree s a))
      atTop (𝓝 (-(1 / 2 : ℝ) * Real.logb 2 (1 - s))) := by
  have hroot : 0 < Real.sqrt (1 - s) :=
    Real.sqrt_pos.mpr (sub_pos.mpr hs')
  have hlimit := tendsto_sphericalEntropy_sub_of_ratio hroot
    (tendsto_boundaryDegree_atTop hs') (tendsto_boundaryDegree_div hs')
  have hconstant :
      -Real.logb 2 (Real.sqrt (1 - s)) =
        -(1 / 2 : ℝ) * Real.logb 2 (1 - s) := by
    unfold Real.logb
    rw [Real.log_sqrt (sub_pos.mpr hs').le]
    ring
  rw [hconstant] at hlimit
  exact hlimit

end CompactificationEntropy

end

noncomputable section

set_option autoImplicit false

open Filter Topology
open scoped BigOperators Topology

def compactifiedHierarchyCoordinate (u : ℝ) : ℝ := (1 + u)⁻¹

theorem compactifiedHierarchyCoordinate_mem_Ioc {u : ℝ} (hu : 0 ≤ u) :
    compactifiedHierarchyCoordinate u ∈ Set.Ioc (0 : ℝ) 1 := by
  constructor
  · exact inv_pos.mpr (by linarith)
  · exact (inv_le_one₀ (by linarith)).2 (by linarith)

theorem compactifiedHierarchyCoordinate_mem_Icc {u : ℝ} (hu : 0 ≤ u) :
    compactifiedHierarchyCoordinate u ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨(compactifiedHierarchyCoordinate_mem_Ioc hu).1.le,
    (compactifiedHierarchyCoordinate_mem_Ioc hu).2⟩

theorem compactifiedHierarchyCoordinate_inv_sub_one (u : ℝ) :
    (compactifiedHierarchyCoordinate u)⁻¹ - 1 = u := by
  simp [compactifiedHierarchyCoordinate]

theorem tendsto_of_compactifiedHierarchyCoordinate_pos
    {f : ℕ → ℝ} {x : ℝ}
    (hx : 0 < x)
    (h : Tendsto (fun k => compactifiedHierarchyCoordinate (f k))
      atTop (nhds x)) :
    Tendsto f atTop (nhds (x⁻¹ - 1)) := by
  have hi := h.inv₀ hx.ne'
  have hs :
      Tendsto
        (fun k : ℕ => (compactifiedHierarchyCoordinate (f k))⁻¹ - (1 : ℝ))
        atTop (nhds (x⁻¹ - 1)) :=
    hi.sub (tendsto_const_nhds :
      Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (nhds 1))
  simpa only [compactifiedHierarchyCoordinate_inv_sub_one] using hs

theorem tendsto_atTop_of_compactifiedHierarchyCoordinate_zero
    {f : ℕ → ℝ}
    (hf : ∀ k, 0 ≤ f k)
    (h : Tendsto (fun k => compactifiedHierarchyCoordinate (f k))
      atTop (nhds 0)) :
    Tendsto f atTop atTop := by
  refine tendsto_atTop.2 ?_
  intro M
  let T : ℝ := max M 0
  have hT : 0 < 1 + T := by
    dsimp [T]
    linarith [le_max_right M 0]
  have hevent :
      ∀ᶠ k in atTop,
        compactifiedHierarchyCoordinate (f k) < (1 + T)⁻¹ :=
    (tendsto_order.1 h).2 _ (inv_pos.mpr hT)
  filter_upwards [hevent] with k hk
  have hfk : 0 < 1 + f k := by linarith [hf k]
  have hlt : T < f k := by
    have hinv : (1 + f k)⁻¹ < (1 + T)⁻¹ := hk
    have hraw : 1 + T < 1 + f k :=
      (inv_lt_inv₀ hfk hT).mp hinv
    linarith
  exact (le_max_left M 0).trans hlt.le

theorem compactifiedHierarchyCoordinate_limit_pos_of_bddAbove
    {f : ℕ → ℝ} {x C : ℝ}
    (hf : ∀ k, 0 ≤ f k)
    (hC : ∀ k, f k ≤ C)
    (h : Tendsto (fun k => compactifiedHierarchyCoordinate (f k))
      atTop (nhds x)) :
    0 < x := by
  have hC₀ : 0 ≤ C := (hf 0).trans (hC 0)
  have hCpos : 0 < 1 + C := by linarith
  have hlower : (1 + C)⁻¹ ≤ x := by
    apply ge_of_tendsto h
    exact Filter.Eventually.of_forall fun k =>
      (inv_le_inv₀ hCpos (by linarith [hf k])).mpr (by linarith [hC k])
  exact lt_of_lt_of_le (inv_pos.mpr hCpos) hlower

theorem compactifiedHierarchyCoordinate_antitone
    {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (h : u ≤ v) :
    compactifiedHierarchyCoordinate v ≤ compactifiedHierarchyCoordinate u := by
  exact (inv_le_inv₀ (by linarith : 0 < 1 + v)
    (by linarith : 0 < 1 + u)).mpr (by linarith)

theorem compactifiedHierarchyCoordinate_recovered_nonneg
    {x : ℝ} (hx : 0 < x) (hx' : x ≤ 1) :
    0 ≤ x⁻¹ - 1 := by
  have hinv : (1 : ℝ) ≤ x⁻¹ := by
    simpa using
      (inv_le_inv₀ (by norm_num : (0 : ℝ) < 1) hx).mpr hx'
  linarith

theorem compactifiedHierarchyCoordinate_recovered_antitone
    {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (hxy : x ≤ y) :
    y⁻¹ - 1 ≤ x⁻¹ - 1 := by
  have hinv := (inv_le_inv₀ hy hx).mpr hxy
  linarith

theorem exists_levelRate_minimizing_sequence {r : ℕ} {s : ℝ}
    (hne : (levelRateSet r s).Nonempty) :
    ∃ (a : ℕ → Fin (r + 1) → ℝ) (b : ℕ → Fin r → ℝ),
      (∀ k, Interlacing (a k) (b k) ∧ s < 2 * Gamma (a k) (b k)) ∧
      Antitone (fun k => Phi (a k) (b k)) ∧
      Tendsto (fun k => Phi (a k) (b k)) atTop (nhds (levelRate r s)) := by
  obtain ⟨z, hanti, hlim, hz⟩ :=
    exists_seq_tendsto_sInf hne (levelRateSet_bddBelow r s)
  have hdata : ∀ k : ℕ,
      ∃ (a : Fin (r + 1) → ℝ) (b : Fin r → ℝ),
        Interlacing a b ∧ s < 2 * Gamma a b ∧ z k = Phi a b := hz
  choose a b hinter hgap heq using hdata
  refine ⟨a, b, fun k => ⟨hinter k, hgap k⟩, ?_, ?_⟩
  · simpa only [← heq] using hanti
  · simpa only [levelRate, ← heq] using hlim

theorem levelRate_minimizing_sequence_bddAbove {r : ℕ}
    {a : ℕ → Fin (r + 1) → ℝ} {b : ℕ → Fin r → ℝ}
    (hanti : Antitone (fun k => Phi (a k) (b k))) (k : ℕ) :
    Phi (a k) (b k) ≤ Phi (a 0) (b 0) :=
  hanti (Nat.zero_le k)

abbrev HierarchyCompactIndex (r : ℕ) := Fin (r + 1) ⊕ Fin r

def compactifiedHierarchyTuple {r : ℕ}
    (a : Fin (r + 1) → ℝ) (b : Fin r → ℝ) :
    HierarchyCompactIndex r → ℝ :=
  Sum.elim (fun i => compactifiedHierarchyCoordinate (a i))
    (fun i => compactifiedHierarchyCoordinate (b i))

def hierarchyCompactCube (r : ℕ) : Set (HierarchyCompactIndex r → ℝ) :=
  Set.univ.pi (fun _ => Set.Icc (0 : ℝ) 1)

theorem compactifiedHierarchyTuple_mem_cube {r : ℕ}
    {a : Fin (r + 1) → ℝ} {b : Fin r → ℝ}
    (h : Interlacing a b) :
    compactifiedHierarchyTuple a b ∈ hierarchyCompactCube r := by
  intro i _
  cases i with
  | inl i =>
      exact compactifiedHierarchyCoordinate_mem_Icc (h.ambient_nonneg i)
  | inr i =>
      exact compactifiedHierarchyCoordinate_mem_Icc (h.stabilizer_pos i).le

theorem isCompact_hierarchyCompactCube (r : ℕ) :
    IsCompact (hierarchyCompactCube r) :=
  isCompact_univ_pi (fun _ => isCompact_Icc)

theorem exists_compactifiedHierarchyTuple_subsequence {r : ℕ}
    (a : ℕ → Fin (r + 1) → ℝ) (b : ℕ → Fin r → ℝ)
    (h : ∀ k, Interlacing (a k) (b k)) :
    ∃ (A : Fin (r + 1) → ℝ) (B : Fin r → ℝ) (φ : ℕ → ℕ),
      StrictMono φ ∧
      (∀ i, A i ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ i, B i ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ i, Tendsto (fun k => compactifiedHierarchyCoordinate (a (φ k) i))
        atTop (nhds (A i))) ∧
      (∀ i, Tendsto (fun k => compactifiedHierarchyCoordinate (b (φ k) i))
        atTop (nhds (B i))) := by
  obtain ⟨z, hz, φ, hmono, hlim⟩ :=
    (isCompact_hierarchyCompactCube r).tendsto_subseq
      (fun k => compactifiedHierarchyTuple_mem_cube (h k))
  refine ⟨fun i => z (Sum.inl i), fun i => z (Sum.inr i), φ,
    hmono, ?_, ?_, ?_, ?_⟩
  · intro i
    exact hz (Sum.inl i) (Set.mem_univ _)
  · intro i
    exact hz (Sum.inr i) (Set.mem_univ _)
  · intro i
    have hi := (tendsto_pi_nhds.mp hlim) (Sum.inl i)
    exact hi
  · intro i
    have hi := (tendsto_pi_nhds.mp hlim) (Sum.inr i)
    exact hi

theorem compactifiedHierarchyTuple_limit_weak_interlacing {r : ℕ}
    {a : ℕ → Fin (r + 1) → ℝ} {b : ℕ → Fin r → ℝ}
    {A : Fin (r + 1) → ℝ} {B : Fin r → ℝ} {φ : ℕ → ℕ}
    (h : ∀ k, Interlacing (a k) (b k))
    (hA : ∀ i, Tendsto
      (fun k => compactifiedHierarchyCoordinate (a (φ k) i))
      atTop (nhds (A i)))
    (hB : ∀ i, Tendsto
      (fun k => compactifiedHierarchyCoordinate (b (φ k) i))
      atTop (nhds (B i))) :
    ∀ i : Fin r, A i.castSucc ≤ B i ∧ B i ≤ A i.succ := by
  intro i
  constructor
  · have hlim := (hA i.castSucc).sub (hB i)
    have hle : A i.castSucc - B i ≤ 0 := by
      apply le_of_tendsto hlim
      exact Filter.Eventually.of_forall fun k => sub_nonpos.mpr
        (compactifiedHierarchyCoordinate_antitone
          ((h (φ k)).stabilizer_pos i).le
          ((h (φ k)).ambient_nonneg i.castSucc)
          ((h (φ k)).2 i).1.le)
    linarith
  · have hlim := (hB i).sub (hA i.succ)
    have hle : B i - A i.succ ≤ 0 := by
      apply le_of_tendsto hlim
      exact Filter.Eventually.of_forall fun k => sub_nonpos.mpr
        (compactifiedHierarchyCoordinate_antitone
          ((h (φ k)).ambient_nonneg i.succ)
          ((h (φ k)).stabilizer_pos i).le
          ((h (φ k)).2 i).2.le)
    linarith

theorem compactifiedHierarchyTuple_recovered_weak_interlacing {r : ℕ}
    {A : Fin (r + 1) → ℝ} {B : Fin r → ℝ}
    (hA : ∀ i, A i ∈ Set.Ioc (0 : ℝ) 1)
    (hB : ∀ i, B i ∈ Set.Ioc (0 : ℝ) 1)
    (hinter : ∀ i : Fin r, A i.castSucc ≤ B i ∧ B i ≤ A i.succ) :
    0 ≤ (A (Fin.last r))⁻¹ - 1 ∧
      ∀ i : Fin r,
        (B i)⁻¹ - 1 ≤ (A i.castSucc)⁻¹ - 1 ∧
          (A i.succ)⁻¹ - 1 ≤ (B i)⁻¹ - 1 := by
  constructor
  · exact compactifiedHierarchyCoordinate_recovered_nonneg
      (hA (Fin.last r)).1 (hA (Fin.last r)).2
  · intro i
    exact ⟨compactifiedHierarchyCoordinate_recovered_antitone
      (hA i.castSucc).1 (hB i).1 (hinter i).1,
      compactifiedHierarchyCoordinate_recovered_antitone
        (hB i).1 (hA i.succ).1 (hinter i).2⟩

theorem compactifiedHierarchyTuple_terminal_limit_pos {r : ℕ}
    {a : ℕ → Fin (r + 1) → ℝ} {b : ℕ → Fin r → ℝ}
    {A : Fin (r + 1) → ℝ} {φ : ℕ → ℕ} {C : ℝ}
    (h : ∀ k, Interlacing (a k) (b k))
    (hbound : ∀ k, Phi (a k) (b k) ≤ C)
    (hA : Tendsto
      (fun k => compactifiedHierarchyCoordinate (a (φ k) (Fin.last r)))
      atTop (nhds (A (Fin.last r)))) :
    0 < A (Fin.last r) := by
  apply compactifiedHierarchyCoordinate_limit_pos_of_bddAbove
    (fun k => (h (φ k)).ambient_nonneg (Fin.last r))
    (C := (2 : ℝ) ^ C - 1)
  · exact fun k =>
      CompactificationEntropy.terminal_degree_le_rpow_sub_one_of_Phi_le
        (h (φ k)) (hbound (φ k))
  · exact hA

theorem exists_bounded_hierarchy_entropy_subsequence {r : ℕ}
    (a : ℕ → Fin (r + 1) → ℝ) (b : ℕ → Fin r → ℝ)
    {C : ℝ}
    (h : ∀ k, Interlacing (a k) (b k))
    (hbound : ∀ k, Phi (a k) (b k) ≤ C) :
    ∃ (L : ℝ) (φ : ℕ → ℕ),
      StrictMono φ ∧ L ∈ Set.Icc (0 : ℝ) C ∧
      Tendsto (fun k => Phi (a (φ k)) (b (φ k)))
        atTop (nhds L) := by
  obtain ⟨L, hL, φ, hφ, hlim⟩ :=
    (isCompact_Icc : IsCompact (Set.Icc (0 : ℝ) C)).tendsto_subseq
      (fun k => ⟨(h k).Phi_nonneg_refinement, hbound k⟩)
  exact ⟨L, φ, hφ, hL, hlim⟩

theorem exists_compactified_bounded_hierarchy_subsequence {r : ℕ}
    (a : ℕ → Fin (r + 1) → ℝ) (b : ℕ → Fin r → ℝ)
    {C : ℝ}
    (h : ∀ k, Interlacing (a k) (b k))
    (hbound : ∀ k, Phi (a k) (b k) ≤ C) :
    ∃ (L : ℝ) (A : Fin (r + 1) → ℝ) (B : Fin r → ℝ)
      (φ : ℕ → ℕ),
      StrictMono φ ∧ L ∈ Set.Icc (0 : ℝ) C ∧
      (∀ i, A i ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ i, B i ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ i, Tendsto (fun k => compactifiedHierarchyCoordinate (a (φ k) i))
        atTop (nhds (A i))) ∧
      (∀ i, Tendsto (fun k => compactifiedHierarchyCoordinate (b (φ k) i))
        atTop (nhds (B i))) ∧
      (∀ i : Fin r, A i.castSucc ≤ B i ∧ B i ≤ A i.succ) ∧
      0 < A (Fin.last r) ∧
      Tendsto (fun k => Phi (a (φ k)) (b (φ k)))
        atTop (nhds L) := by
  obtain ⟨L, ψ, hψ, hL, hlim⟩ :=
    exists_bounded_hierarchy_entropy_subsequence a b h hbound
  obtain ⟨A, B, χ, hχ, hA, hB, ha, hb⟩ :=
    exists_compactifiedHierarchyTuple_subsequence
      (fun k => a (ψ k)) (fun k => b (ψ k))
      (fun k => h (ψ k))
  let φ : ℕ → ℕ := ψ ∘ χ
  have hφ : StrictMono φ := hψ.comp hχ
  have ha' : ∀ i, Tendsto
      (fun k => compactifiedHierarchyCoordinate (a (φ k) i))
      atTop (nhds (A i)) := by
    intro i
    exact ha i
  have hb' : ∀ i, Tendsto
      (fun k => compactifiedHierarchyCoordinate (b (φ k) i))
      atTop (nhds (B i)) := by
    intro i
    exact hb i
  refine ⟨L, A, B, φ, hφ, hL, hA, hB, ha', hb',
    compactifiedHierarchyTuple_limit_weak_interlacing h ha' hb',
    compactifiedHierarchyTuple_terminal_limit_pos h hbound
      (ha' (Fin.last r)), ?_⟩
  exact hlim.comp hχ.tendsto_atTop

end

noncomputable section

open Set Filter Topology

def FixedLevelCompactifiedCertificateClosure (r : ℕ) : Prop :=
  ∀ {s R : ℝ}, 0 < s → s < 1 →
    ∀ (u : ℕ → ℝ)
      (a : ℕ → Fin (r + 1) → ℝ)
      (b : ℕ → Fin r → ℝ),
      Tendsto u atTop (nhds s) →
      (∀ n, Interlacing (a n) (b n)) →
      (∀ n, u n < 2 * Gamma (a n) (b n)) →
      (∀ n, Phi (a n) (b n) ≤ R + 1 / ((n : ℝ) + 1)) →
      levelRate r s ≤ R

theorem levelRate_lowerSemicontinuousOn_of_compactifiedCertificateClosure
    {r : ℕ} {s : ℝ} (_hs : 0 ≤ s) (hs' : s < 1)
    (hclosure : FixedLevelCompactifiedCertificateClosure r) :
    LowerSemicontinuousOn (levelRate r) (Set.Icc (0 : ℝ) s) := by
  rw [lowerSemicontinuousOn_iff_preimage_Iic]
  intro R
  let V : Set ℝ := Set.Icc (0 : ℝ) s ∩ (levelRate r) ⁻¹' Set.Iic R
  refine ⟨V, ?_, ?_⟩
  · apply IsSeqClosed.isClosed
    intro u x hu hux
    have hx : x ∈ Set.Icc (0 : ℝ) s :=
      isClosed_Icc.mem_of_tendsto hux
        (Filter.Eventually.of_forall fun n => (hu n).1)
    refine ⟨hx, ?_⟩
    change levelRate r x ≤ R
    by_cases hxzero : x = 0
    · rw [hxzero, levelRate_at_zero]
      exact (levelRate_nonneg_all r (u 0)).trans ((hu 0).2)
    · have hxpos : 0 < x := lt_of_le_of_ne hx.1 (Ne.symm hxzero)
      have hxone : x < 1 := hx.2.trans_lt hs'
      have hevent : ∀ᶠ n : ℕ in atTop,
          0 < u n ∧ u n < 1 :=
        (hux.eventually (Ioi_mem_nhds hxpos)).and
          (hux.eventually (Iio_mem_nhds hxone))
      obtain ⟨N, hN⟩ := (eventually_atTop.1 hevent)
      let v : ℕ → ℝ := fun n => u (n + N)
      have hvlim : Tendsto v atTop (nhds x) :=
        hux.comp (tendsto_add_atTop_nat N)
      have hvpos : ∀ n, 0 < v n :=
        fun n => (hN (n + N) (Nat.le_add_left N n)).1
      have hvone : ∀ n, v n < 1 :=
        fun n => (hN (n + N) (Nat.le_add_left N n)).2
      have hvrate : ∀ n, levelRate r (v n) ≤ R :=
        fun n => (hu (n + N)).2
      have hdata : ∀ n : ℕ,
          ∃ (a : Fin (r + 1) → ℝ) (b : Fin r → ℝ),
            Interlacing a b ∧ v n < 2 * Gamma a b ∧
              Phi a b < R + 1 / ((n : ℝ) + 1) := by
        intro n
        have hnonempty :=
          levelRateSet_nonempty_of_interior r (hvpos n) (hvone n)
        have hstrict : levelRate r (v n) < R + 1 / ((n : ℝ) + 1) :=
          lt_of_le_of_lt (hvrate n)
            (lt_add_of_pos_right _ (by positivity))
        obtain ⟨_, ⟨a, b, hinterlacing, hgap, rfl⟩, hrate⟩ :=
          exists_lt_of_csInf_lt hnonempty hstrict
        exact ⟨a, b, hinterlacing, hgap, hrate⟩
      choose a b hinter hgap hPhi using hdata
      exact hclosure hxpos hxone v a b hvlim hinter hgap
        (fun n => (hPhi n).le)
  · ext x
    simp [V]

end

noncomputable section

open Filter Topology
open scoped BigOperators Topology

def prependAmbient {r : ℕ} (u : ℝ) (a : Fin (r + 1) → ℝ) :
    Fin (r + 2) → ℝ :=
  Fin.cons u a

def prependStabilizer {r : ℕ} (v : ℝ) (b : Fin r → ℝ) :
    Fin (r + 1) → ℝ :=
  Fin.cons v b

theorem interlacing_prepend {r : ℕ}
    {a : Fin (r + 1) → ℝ} {b : Fin r → ℝ}
    (h : Interlacing a b) {u v : ℝ}
    (huv : v < u) (hva : a 0 < v) :
    Interlacing (prependAmbient u a) (prependStabilizer v b) := by
  constructor
  · simpa [prependAmbient] using h.1
  · intro i
    induction i using Fin.cases with
    | zero =>
        simpa [prependAmbient, prependStabilizer] using ⟨huv, hva⟩
    | succ i =>
        simpa [prependAmbient, prependStabilizer] using h.2 i

theorem Phi_prepend {r : ℕ}
    (a : Fin (r + 1) → ℝ) (b : Fin r → ℝ) (u v : ℝ) :
    Phi (prependAmbient u a) (prependStabilizer v b) =
      Phi a b +
        (MetricCodes.sphericalEntropy u - MetricCodes.sphericalEntropy v) := by
  simp [Phi, prependAmbient, prependStabilizer, Fin.sum_univ_succ]
  ring

theorem lagrangeNumerator_prepend_succ {r : ℕ}
    (a : Fin (r + 1) → ℝ) (b : Fin r → ℝ)
    (u v : ℝ) (i : Fin (r + 1)) :
    lagrangeNumerator (prependAmbient u a) (prependStabilizer v b) i.succ =
      (quadraticCoordinate (a i) - quadraticCoordinate v) *
        lagrangeNumerator a b i := by
  simp [lagrangeNumerator, prependAmbient, prependStabilizer,
    Fin.prod_univ_succ]

theorem lagrangeDenominator_prepend_succ {r : ℕ}
    (a : Fin (r + 1) → ℝ) (u : ℝ) (i : Fin (r + 1)) :
    lagrangeDenominator (prependAmbient u a) i.succ =
      (quadraticCoordinate (a i) - quadraticCoordinate u) *
        lagrangeDenominator a i := by
  simp [lagrangeDenominator, prependAmbient, Fin.prod_univ_succ]

theorem lagrangeWeight_prepend_succ {r : ℕ}
    {a : Fin (r + 1) → ℝ} {b : Fin r → ℝ}
    (h : Interlacing a b) (u v : ℝ) (i : Fin (r + 1))
    (hne : quadraticCoordinate (a i) - quadraticCoordinate u ≠ 0) :
    lagrangeWeight (prependAmbient u a) (prependStabilizer v b) i.succ =
      lagrangeWeight a b i *
        ((quadraticCoordinate (a i) - quadraticCoordinate v) /
          (quadraticCoordinate (a i) - quadraticCoordinate u)) := by
  unfold lagrangeWeight
  rw [lagrangeNumerator_prepend_succ, lagrangeDenominator_prepend_succ]
  field_simp [hne, h.lagrangeDenominator_ne_zero i]

theorem tendsto_scaleCoordinate_sq_div_atTop {c : ℝ} (hc : 0 < c) :
    Tendsto (fun u : ℝ => scaleCoordinate (c ^ 2) u / u)
      atTop (𝓝 c) := by
  have hinv : Tendsto (fun u : ℝ => u⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero
  have hinside :
      Tendsto
        (fun u : ℝ => u⁻¹ ^ 2 + 4 * c ^ 2 * (u⁻¹ + 1))
        atTop (𝓝 (4 * c ^ 2)) := by
    convert (hinv.pow 2).add
      ((hinv.add tendsto_const_nhds).const_mul (4 * c ^ 2)) using 1 <;>
      norm_num
  have hroot : Real.sqrt (4 * c ^ 2) = 2 * c := by
    rw [show (4 : ℝ) * c ^ 2 = (2 * c) ^ 2 by ring,
      Real.sqrt_sq (by positivity)]
  have hlimit :
      Tendsto
        (fun u : ℝ =>
          (Real.sqrt (u⁻¹ ^ 2 + 4 * c ^ 2 * (u⁻¹ + 1)) - u⁻¹) / 2)
        atTop (𝓝 c) := by
    convert (hinside.sqrt.sub hinv).div_const 2 using 1 <;>
      simp [hroot]
  apply hlimit.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
  have hquadratic : 0 ≤ quadraticCoordinate u := by
    unfold quadraticCoordinate
    positivity
  have hrad : 0 ≤ 1 + 4 * c ^ 2 * quadraticCoordinate u := by positivity
  have hsmall :
      0 ≤ u⁻¹ ^ 2 + 4 * c ^ 2 * (u⁻¹ + 1) := by positivity
  have hsqrt :
      Real.sqrt (u⁻¹ ^ 2 + 4 * c ^ 2 * (u⁻¹ + 1)) =
        Real.sqrt (1 + 4 * c ^ 2 * quadraticCoordinate u) / u := by
    apply (sq_eq_sq₀ (Real.sqrt_nonneg _)
      (div_nonneg (Real.sqrt_nonneg _) hu.le)).mp
    rw [Real.sq_sqrt hsmall, div_pow, Real.sq_sqrt hrad]
    unfold quadraticCoordinate
    field_simp [hu.ne']
  rw [hsqrt]
  unfold scaleCoordinate
  field_simp [hu.ne']

theorem tendsto_scaleCoordinate_sq_atTop {c : ℝ} (hc : 0 < c) :
    Tendsto (fun u : ℝ => scaleCoordinate (c ^ 2) u) atTop atTop := by
  have hratio := tendsto_scaleCoordinate_sq_div_atTop hc
  have hevent :
      ∀ᶠ u : ℝ in atTop, c / 2 < scaleCoordinate (c ^ 2) u / u :=
    hratio.eventually (Ioi_mem_nhds (by linarith))
  have hle :
      (fun u : ℝ => (c / 2) * u) ≤ᶠ[atTop]
        (fun u : ℝ => scaleCoordinate (c ^ 2) u) := by
    filter_upwards [hevent, eventually_gt_atTop (0 : ℝ)] with u hu hupos
    have hmul := (lt_div_iff₀ hupos).mp hu
    exact hmul.le
  exact tendsto_atTop_mono' atTop hle
    (tendsto_id.const_mul_atTop (by linarith))

theorem scaleCoordinate_sq_lt_self {c u : ℝ}
    (hc : 0 < c) (hc' : c < 1) (hu : 0 < u) :
    scaleCoordinate (c ^ 2) u < u := by
  have hscale : 0 ≤ scaleCoordinate (c ^ 2) u :=
    scaleCoordinate_nonneg (sq_nonneg c) hu.le
  have hquad : 0 < quadraticCoordinate u := by
    unfold quadraticCoordinate
    positivity
  by_contra hnot
  have hle : u ≤ scaleCoordinate (c ^ 2) u := le_of_not_gt hnot
  have hmon := quadraticCoordinate_strictMonoOn.monotoneOn hu.le hscale hle
  rw [quadraticCoordinate_scaleCoordinate (sq_nonneg c) hu.le] at hmon
  nlinarith [mul_pos (sub_pos.mpr hc') (by linarith : 0 < 1 + c)]

theorem eventually_interlacing_prepend_scale {r : ℕ}
    {a : Fin (r + 1) → ℝ} {b : Fin r → ℝ}
    (h : Interlacing a b) {c : ℝ} (hc : 0 < c) (hc' : c < 1) :
    ∀ᶠ u : ℝ in atTop,
      Interlacing (prependAmbient u a)
        (prependStabilizer (scaleCoordinate (c ^ 2) u) b) := by
  have hlarge := (tendsto_scaleCoordinate_sq_atTop hc).eventually
    (eventually_gt_atTop (a 0))
  filter_upwards [hlarge, eventually_gt_atTop (0 : ℝ)] with u hu hupos
  exact interlacing_prepend h (scaleCoordinate_sq_lt_self hc hc' hupos) hu

theorem tendsto_entropy_prepend_scale {c : ℝ} (hc : 0 < c) :
    Tendsto (fun u : ℝ =>
      MetricCodes.sphericalEntropy u -
        MetricCodes.sphericalEntropy (scaleCoordinate (c ^ 2) u))
      atTop (𝓝 (-Real.logb 2 c)) :=
  CompactificationEntropy.tendsto_sphericalEntropy_sub_of_ratio hc
    (tendsto_scaleCoordinate_sq_atTop hc)
    (tendsto_scaleCoordinate_sq_div_atTop hc)

theorem tendsto_Phi_prepend_scale {r : ℕ}
    (a : Fin (r + 1) → ℝ) (b : Fin r → ℝ)
    {c : ℝ} (hc : 0 < c) :
    Tendsto (fun u : ℝ =>
      Phi (prependAmbient u a)
        (prependStabilizer (scaleCoordinate (c ^ 2) u) b))
      atTop (𝓝 (Phi a b - Real.logb 2 c)) := by
  simpa only [Phi_prepend, sub_eq_add_neg] using
    (tendsto_const_nhds (x := Phi a b)).add
      (tendsto_entropy_prepend_scale hc)

end

noncomputable section

open Filter Topology
open scoped Topology

theorem tendsto_spectralAtom_atTop_half :
    Tendsto spectralAtom atTop (nhds ((1 : ℝ) / 2)) := by
  have hinv : Tendsto (fun u : ℝ => u⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero
  have hnormal :
      Tendsto (fun u : ℝ =>
        Real.sqrt (1 + u⁻¹) / (u⁻¹ + 2)) atTop (nhds ((1 : ℝ) / 2)) := by
    convert ((tendsto_const_nhds (x := (1 : ℝ))).add hinv).sqrt.div
      (hinv.add_const 2) (by norm_num : (0 : ℝ) + 2 ≠ 0) using 1 <;>
      norm_num <;> rfl
  apply hnormal.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
  unfold spectralAtom quadraticCoordinate
  have hfactor : u * (1 + u) = u ^ 2 * (1 + u⁻¹) := by
    field_simp [hu.ne']
    ring
  rw [hfactor, Real.sqrt_mul (sq_nonneg u), Real.sqrt_sq_eq_abs,
    abs_of_pos hu]
  field_simp [hu.ne']

theorem tendsto_retainedQuadraticResidueFactor_atTop
    (z c : ℝ) :
    Tendsto (fun u : ℝ =>
      (quadraticCoordinate z - c ^ 2 * quadraticCoordinate u) /
        (quadraticCoordinate z - quadraticCoordinate u))
      atTop (nhds (c ^ 2)) := by
  have hu : Tendsto (fun u : ℝ => u⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero
  have hq : Tendsto (fun u : ℝ => (quadraticCoordinate u)⁻¹)
      atTop (nhds 0) := by
    have hnorm : Tendsto (fun u : ℝ => u⁻¹ * (1 + u)⁻¹)
        atTop (nhds 0) := by
      have hshift : Tendsto (fun u : ℝ => (1 + u)⁻¹)
          atTop (nhds 0) := by
        exact tendsto_inv_atTop_zero.comp
          ((tendsto_const_nhds (x := (1 : ℝ))).add_atTop tendsto_id)
      simpa using hu.mul hshift
    simpa [quadraticCoordinate, mul_comm] using hnorm
  have hnormal :
      Tendsto (fun u : ℝ =>
        (quadraticCoordinate z * (quadraticCoordinate u)⁻¹ - c ^ 2) /
          (quadraticCoordinate z * (quadraticCoordinate u)⁻¹ - 1))
        atTop (nhds (c ^ 2)) := by
    convert ((hq.const_mul (quadraticCoordinate z)).sub_const (c ^ 2)).div
      ((hq.const_mul (quadraticCoordinate z)).sub_const 1)
      (by norm_num : (quadraticCoordinate z * 0 - 1 : ℝ) ≠ 0) using 1 <;>
      norm_num <;> rfl
  apply hnormal.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
  have hquad : quadraticCoordinate u ≠ 0 := by
    unfold quadraticCoordinate
    positivity
  field_simp [hquad]

end

noncomputable section

set_option autoImplicit false

open Filter Topology
open scoped BigOperators Topology

theorem Gamma_prepend_eq_spectralAtom_add_retained
    {r : ℕ} (a : Fin (r + 1) → ℝ) (b : Fin r → ℝ)
    (u v : ℝ)
    (h : Interlacing (prependAmbient u a) (prependStabilizer v b)) :
    Gamma (prependAmbient u a) (prependStabilizer v b) =
      spectralAtom u +
        ∑ i : Fin (r + 1),
          lagrangeWeight (prependAmbient u a)
              (prependStabilizer v b) i.succ *
            (spectralAtom (a i) - spectralAtom u) := by
  have hweights :
      lagrangeWeight (prependAmbient u a)
          (prependStabilizer v b) 0 +
        ∑ i : Fin (r + 1),
          lagrangeWeight (prependAmbient u a)
            (prependStabilizer v b) i.succ = 1 := by
    simpa [Fin.sum_univ_succ] using h.sum_lagrangeWeight
  unfold Gamma
  rw [Fin.sum_univ_succ]
  simp only [prependAmbient, Fin.cons_zero, Fin.cons_succ]
  simp_rw [mul_sub]
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul]
  change lagrangeWeight (Fin.cons u a) (prependStabilizer v b) 0 +
    ∑ i : Fin (r + 1), lagrangeWeight (Fin.cons u a)
      (prependStabilizer v b) i.succ = 1 at hweights
  nlinarith [congrArg (fun z : ℝ => z * spectralAtom u) hweights]

theorem tendsto_lagrangeWeight_prepend_scale_succ
    {r : ℕ}
    {a : Fin (r + 1) → ℝ} {b : Fin r → ℝ}
    (h : Interlacing a b) (c : ℝ) (i : Fin (r + 1)) :
    Tendsto
      (fun u : ℝ =>
        lagrangeWeight (prependAmbient u a)
          (prependStabilizer (scaleCoordinate (c ^ 2) u) b) i.succ)
      atTop (𝓝 (c ^ 2 * lagrangeWeight a b i)) := by
  have hfactor :=
    tendsto_retainedQuadraticResidueFactor_atTop (a i) c
  have hlimit :
      Tendsto
        (fun u : ℝ => lagrangeWeight a b i *
          ((quadraticCoordinate (a i) - c ^ 2 * quadraticCoordinate u) /
            (quadraticCoordinate (a i) - quadraticCoordinate u)))
        atTop (𝓝 (c ^ 2 * lagrangeWeight a b i)) := by
    simpa [mul_comm] using hfactor.const_mul (lagrangeWeight a b i)
  apply hlimit.congr'
  filter_upwards [eventually_gt_atTop (max 0 (a i))] with u hu
  have hu0 : 0 < u := lt_of_le_of_lt (le_max_left _ _) hu
  have hau : a i < u := lt_of_le_of_lt (le_max_right _ _) hu
  have hquad : quadraticCoordinate (a i) < quadraticCoordinate u :=
    quadraticCoordinate_strictMonoOn (h.ambient_nonneg i) hu0.le hau
  have hne : quadraticCoordinate (a i) - quadraticCoordinate u ≠ 0 := by
    linarith
  rw [lagrangeWeight_prepend_succ h u
    (scaleCoordinate (c ^ 2) u) i hne,
    quadraticCoordinate_scaleCoordinate (sq_nonneg c) hu0.le]

end

noncomputable section

open scoped BigOperators

theorem prepend_spectral_limit_algebra {r : ℕ}
    {a : Fin (r + 1) → ℝ} {b : Fin r → ℝ}
    (h : Interlacing a b) (c : ℝ) :
    (1 / 2 : ℝ) +
        ∑ i : Fin (r + 1),
          (c ^ 2 * lagrangeWeight a b i) *
            (spectralAtom (a i) - 1 / 2) =
      (1 - c ^ 2) / 2 + c ^ 2 * Gamma a b := by
  calc
    (1 / 2 : ℝ) +
        ∑ i : Fin (r + 1),
          (c ^ 2 * lagrangeWeight a b i) *
            (spectralAtom (a i) - 1 / 2) =
        1 / 2 +
          (c ^ 2 * (∑ i : Fin (r + 1),
            lagrangeWeight a b i * spectralAtom (a i)) -
            (c ^ 2 / 2) * (∑ i : Fin (r + 1), lagrangeWeight a b i)) := by
          congr 1
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl
          intro i _
          ring
    _ = (1 - c ^ 2) / 2 + c ^ 2 * Gamma a b := by
      rw [h.sum_lagrangeWeight]
      unfold Gamma
      ring

end

noncomputable section

open Filter Topology
open scoped BigOperators Topology

theorem tendsto_Gamma_prepend_scale {r : ℕ}
    {a : Fin (r + 1) → ℝ} {b : Fin r → ℝ}
    (h : Interlacing a b) {c : ℝ} (hc : 0 < c) (hc' : c < 1) :
    Tendsto
      (fun u : ℝ => Gamma (prependAmbient u a)
        (prependStabilizer (scaleCoordinate (c ^ 2) u) b))
      atTop (𝓝 (((1 - c ^ 2) / 2) + c ^ 2 * Gamma a b)) := by
  have hatom := tendsto_spectralAtom_atTop_half
  have hterm (i : Fin (r + 1)) :
      Tendsto
        (fun u : ℝ =>
          lagrangeWeight (prependAmbient u a)
              (prependStabilizer (scaleCoordinate (c ^ 2) u) b) i.succ *
            (spectralAtom (a i) - spectralAtom u))
        atTop
        (𝓝 ((c ^ 2 * lagrangeWeight a b i) *
          (spectralAtom (a i) - (1 / 2 : ℝ)))) :=
    (tendsto_lagrangeWeight_prepend_scale_succ h c i).mul
      ((tendsto_const_nhds (x := spectralAtom (a i))).sub hatom)
  have hsum := tendsto_finsetSum Finset.univ
    (fun i _ => hterm i)
  have hlimit := hatom.add hsum
  rw [prepend_spectral_limit_algebra h c] at hlimit
  apply hlimit.congr'
  filter_upwards [eventually_interlacing_prepend_scale h hc hc']
    with u hu
  exact (Gamma_prepend_eq_spectralAtom_add_retained a b u
    (scaleCoordinate (c ^ 2) u) hu).symm

theorem rateSet_subset_hierarchyRateSet (s : ℝ) :
    MetricCodes.Spherical.rateSet s ⊆ hierarchyRateSet s := by
  rintro z ⟨a, b, ⟨hb, hba, hgap⟩, rfl⟩
  have ha : 0 < a := hb.trans hba
  refine ⟨1, oneRowAmbient a, oneRowStabilizer b,
    oneRowInterlacing_iff.mpr ⟨hb, hba⟩, ?_, ?_⟩
  · simpa [Gamma_oneRow ha] using hgap
  · simp [Phi_oneRow]

theorem hierarchyRateSet_nonempty_of_interior
    {s : ℝ} (hs : 0 < s) (hs' : s < 1) :
    (hierarchyRateSet s).Nonempty :=
  (MetricCodes.Spherical.rateSet_nonempty_of_interior hs hs').mono
    (rateSet_subset_hierarchyRateSet s)

theorem hierarchyVariationalRate_nonneg
    {s : ℝ} (hs : 0 < s) (hs' : s < 1) :
    0 ≤ hierarchyVariationalRate s := by
  unfold hierarchyVariationalRate
  apply le_csInf (hierarchyRateSet_nonempty_of_interior hs hs')
  rintro z ⟨r, a, b, h, _, rfl⟩
  exact h.Phi_nonneg

end

noncomputable section

open Filter Topology
open scoped Topology

theorem exists_nextLevel_compactified_certificate_lt_of_spectral_limit
    {r : ℕ} {s c R : ℝ}
    (hc : 0 < c) (hc' : c < 1)
    (a : Fin (r + 1) → ℝ) (b : Fin r → ℝ)
    (h : Interlacing a b)
    (hscaled : s < 1 - c ^ 2 * (1 - 2 * Gamma a b))
    (hR : Phi a b - Real.logb 2 c < R)
    (hGamma : Tendsto
      (fun u : ℝ => Gamma (prependAmbient u a)
        (prependStabilizer (scaleCoordinate (c ^ 2) u) b))
      atTop (𝓝 (((1 - c ^ 2) / 2) + c ^ 2 * Gamma a b))) :
    ∃ (A : Fin (r + 2) → ℝ) (B : Fin (r + 1) → ℝ),
      Interlacing A B ∧ s < 2 * Gamma A B ∧ Phi A B < R := by
  have htarget :
      s < 2 * (((1 - c ^ 2) / 2) + c ^ 2 * Gamma a b) := by
    nlinarith
  have hspectral :
      ∀ᶠ u : ℝ in atTop,
        s < 2 * Gamma (prependAmbient u a)
          (prependStabilizer (scaleCoordinate (c ^ 2) u) b) :=
    (hGamma.const_mul 2).eventually (Ioi_mem_nhds htarget)
  have hentropy :
      ∀ᶠ u : ℝ in atTop,
        Phi (prependAmbient u a)
          (prependStabilizer (scaleCoordinate (c ^ 2) u) b) < R :=
    (tendsto_Phi_prepend_scale a b hc).eventually (Iio_mem_nhds hR)
  have hinter := eventually_interlacing_prepend_scale h hc hc'
  obtain ⟨u, hu⟩ := (hinter.and (hspectral.and hentropy)).exists
  exact ⟨prependAmbient u a,
    prependStabilizer (scaleCoordinate (c ^ 2) u) b,
    hu.1, hu.2.1, hu.2.2⟩

theorem hierarchyVariationalRate_le_compactified_certificate_of_spectral_limit
    {r : ℕ} {s c : ℝ}
    (hc : 0 < c) (hc' : c < 1)
    (a : Fin (r + 1) → ℝ) (b : Fin r → ℝ)
    (h : Interlacing a b)
    (hscaled : s < 1 - c ^ 2 * (1 - 2 * Gamma a b))
    (hGamma : Tendsto
      (fun u : ℝ => Gamma (prependAmbient u a)
        (prependStabilizer (scaleCoordinate (c ^ 2) u) b))
      atTop (𝓝 (((1 - c ^ 2) / 2) + c ^ 2 * Gamma a b))) :
    hierarchyVariationalRate s ≤ Phi a b - Real.logb 2 c := by
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨A, B, hAB, hgap, hPhi⟩ :=
    exists_nextLevel_compactified_certificate_lt_of_spectral_limit
      (R := Phi a b - Real.logb 2 c + ε)
      hc hc' a b h hscaled (by linarith) hGamma
  exact (hierarchyVariationalRate_le_of_feasible hAB hgap).trans hPhi.le

theorem exists_nextLevel_compactified_certificate_lt
    {r : ℕ} {s c R : ℝ}
    (hc : 0 < c) (hc' : c < 1)
    (a : Fin (r + 1) → ℝ) (b : Fin r → ℝ)
    (h : Interlacing a b)
    (hscaled : s < 1 - c ^ 2 * (1 - 2 * Gamma a b))
    (hR : Phi a b - Real.logb 2 c < R) :
    ∃ (A : Fin (r + 2) → ℝ) (B : Fin (r + 1) → ℝ),
      Interlacing A B ∧ s < 2 * Gamma A B ∧ Phi A B < R :=
  exists_nextLevel_compactified_certificate_lt_of_spectral_limit
    hc hc' a b h hscaled hR (tendsto_Gamma_prepend_scale h hc hc')

theorem levelRate_succ_le_compactified_certificate
    {r : ℕ} {s c : ℝ}
    (hc : 0 < c) (hc' : c < 1)
    (a : Fin (r + 1) → ℝ) (b : Fin r → ℝ)
    (h : Interlacing a b)
    (hscaled : s < 1 - c ^ 2 * (1 - 2 * Gamma a b)) :
    levelRate (r + 1) s ≤ Phi a b - Real.logb 2 c := by
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨A, B, hAB, hgap, hPhi⟩ :=
    exists_nextLevel_compactified_certificate_lt
      (R := Phi a b - Real.logb 2 c + ε)
      hc hc' a b h hscaled (by linarith)
  exact (levelRate_le hAB hgap).trans hPhi.le

theorem levelRate_antitone_level
    {s : ℝ} (hs : 0 < s) (hs' : s < 1)
    {j k : ℕ} (hjk : j ≤ k) :
    levelRate k s ≤ levelRate j s := by
  induction k, hjk using Nat.le_induction with
  | base => exact le_rfl
  | succ k hle hind =>
      exact (levelRate_succ_le hs hs').trans hind

theorem levelRate_le_compactified_datum
    {k j : ℕ} {s c : ℝ}
    (hs : 0 < s) (hs' : s < 1)
    (hc : 0 < c)
    (a : Fin (j + 1) → ℝ) (b : Fin j → ℝ)
    (h : Interlacing a b)
    (hscaled : s < 1 - c ^ 2 * (1 - 2 * Gamma a b))
    (hlevels : (c = 1 ∧ j ≤ k) ∨ (c < 1 ∧ j + 1 ≤ k)) :
    levelRate k s ≤ Phi a b - Real.logb 2 c := by
  rcases hlevels with ⟨rfl, hjk⟩ | ⟨hc', hjk⟩
  · have hgap : s < 2 * Gamma a b := by
      norm_num at hscaled ⊢
      linarith
    simpa using (levelRate_antitone_level hs hs' hjk).trans
      (levelRate_le h hgap)
  · exact (levelRate_antitone_level hs hs' hjk).trans
      (levelRate_succ_le_compactified_certificate hc hc' a b h hscaled)

end

noncomputable section

open Filter Topology
open scoped BigOperators Topology

theorem continuous_scaleCoordinate_factor (u : ℝ) :
    Continuous (fun t : ℝ => scaleCoordinate t u) := by
  unfold scaleCoordinate quadraticCoordinate
  fun_prop

theorem continuous_Phi_common_scale {j : ℕ}
    (a : Fin (j + 1) → ℝ) (b : Fin j → ℝ) :
    Continuous
      (fun t : ℝ => Phi (scaleAmbient t a) (scaleStabilizer t b)) := by
  unfold Phi scaleAmbient scaleStabilizer
  apply Continuous.sub
  · exact continuous_finsetSum _ fun i _ =>
      MetricCodes.Spherical.sphericalEntropy_continuous.comp
        (continuous_scaleCoordinate_factor (a i))
  · exact continuous_finsetSum _ fun i _ =>
      MetricCodes.Spherical.sphericalEntropy_continuous.comp
        (continuous_scaleCoordinate_factor (b i))

theorem levelRate_le_of_non_strict_spectral
    {j : ℕ} {s : ℝ} (hs : 0 < s)
    (a : Fin (j + 1) → ℝ) (b : Fin j → ℝ)
    (h : Interlacing a b) (hboundary : s ≤ 2 * Gamma a b) :
    levelRate j s ≤ Phi a b := by
  by_cases hlast : 0 < a (Fin.last j)
  · have honeA : scaleAmbient 1 a = a := by
      funext i
      exact scaleCoordinate_one (h.ambient_nonneg i)
    have honeB : scaleStabilizer 1 b = b := by
      funext i
      exact scaleCoordinate_one (h.stabilizer_pos i).le
    have hlimit :
        Tendsto
          (fun t : ℝ => Phi (scaleAmbient t a) (scaleStabilizer t b))
          (𝓝[>] (1 : ℝ)) (𝓝 (Phi a b)) := by
      have htend :=
        (continuous_Phi_common_scale a b).continuousAt (x := (1 : ℝ)) |>.tendsto
      rw [honeA, honeB] at htend
      exact htend.mono_left nhdsWithin_le_nhds
    apply le_of_forall_pos_le_add
    intro ε hε
    have hcost := hlimit.eventually
      (Iio_mem_nhds (lt_add_of_pos_right (Phi a b) hε))
    have hside : ∀ᶠ t : ℝ in 𝓝[>] (1 : ℝ), 1 < t :=
      self_mem_nhdsWithin
    letI : (𝓝[>] (1 : ℝ)).NeBot := nhdsWithin_Ioi_neBot le_rfl
    obtain ⟨t, ht, hPhi⟩ :=
      (hside.and hcost).exists
    have htpos : 0 < t := by linarith
    have hinter :
        Interlacing (scaleAmbient t a) (scaleStabilizer t b) :=
      h.scale htpos
    have hgain := Gamma_scale_gt h hlast ht
    have hgap :
        s < 2 * Gamma (scaleAmbient t a) (scaleStabilizer t b) := by
      linarith
    exact (levelRate_le hinter hgap).trans hPhi.le
  · have hzero : a (Fin.last j) = 0 :=
      le_antisymm (le_of_not_gt hlast) h.1
    cases j with
    | zero =>
        have ha0 : a 0 = 0 := by simpa using hzero
        rw [Gamma_zero, ha0] at hboundary
        norm_num [spectralAtom, quadraticCoordinate] at hboundary
        linarith
    | succ j =>
        obtain ⟨A, _, hA, hGamma, hPhi⟩ :=
          exists_sameLevel_opening_strict_refinement
            (Nat.succ_pos j) h hzero
        exact (levelRate_le hA (by linarith)).trans hPhi.le

theorem levelRate_le_compactified_boundary_datum
    {r j : ℕ} {s c : ℝ}
    (hs : 0 < s) (hs' : s < 1)
    (hc : 0 < c) (hc' : c ≤ 1)
    (a : Fin (j + 1) → ℝ) (b : Fin j → ℝ)
    (h : Interlacing a b)
    (hscaled : s ≤ 1 - c ^ 2 * (1 - 2 * Gamma a b))
    (hlevels : (c = 1 ∧ j ≤ r) ∨ (c < 1 ∧ j + 1 ≤ r)) :
    levelRate r s ≤ Phi a b - Real.logb 2 c := by
  rcases hlevels with ⟨rfl, hjr⟩ | ⟨hc_lt, hjr⟩
  · have hboundary : s ≤ 2 * Gamma a b := by
      norm_num at hscaled ⊢
      linarith
    simpa using
      (levelRate_antitone_level hs hs' hjr).trans
        (levelRate_le_of_non_strict_spectral hs a b h hboundary)
  · have hpositive : 0 < 1 - 2 * Gamma a b := by
      linarith [h.Gamma_lt_half]
    have hlog :
        Tendsto (fun d : ℝ => Phi a b - Real.logb 2 d)
          (𝓝[<] c) (𝓝 (Phi a b - Real.logb 2 c)) := by
      exact tendsto_const_nhds.sub
        ((Real.continuousAt_logb hc.ne').tendsto.mono_left
          nhdsWithin_le_nhds)
    apply le_of_forall_pos_le_add
    intro ε hε
    have hcost := hlog.eventually
      (Iio_mem_nhds
        (lt_add_of_pos_right (Phi a b - Real.logb 2 c) hε))
    have hpos : ∀ᶠ d : ℝ in 𝓝[<] c, 0 < d :=
      (tendsto_id.mono_left nhdsWithin_le_nhds).eventually
        (Ioi_mem_nhds hc)
    have hside : ∀ᶠ d : ℝ in 𝓝[<] c, d < c :=
      self_mem_nhdsWithin
    letI : (𝓝[<] c).NeBot := nhdsWithin_Iio_neBot le_rfl
    obtain ⟨d, hd_lt, hd_pos, hd_cost⟩ :=
      (hside.and (hpos.and hcost)).exists
    have hd_one : d < 1 := hd_lt.trans hc_lt
    have hsquare : d ^ 2 < c ^ 2 := by
      nlinarith [mul_pos hd_pos (sub_pos.mpr hd_lt),
        mul_pos hc (sub_pos.mpr hd_lt)]
    have hstrict : s < 1 - d ^ 2 * (1 - 2 * Gamma a b) := by
      nlinarith [mul_pos (sub_pos.mpr hsquare) hpositive]
    exact
      (levelRate_le_compactified_datum hs hs' hd_pos a b h hstrict
        (Or.inr ⟨hd_one, hjr⟩)).trans hd_cost.le

end

noncomputable section

open MeasureTheory
open scoped BigOperators Interval

theorem Interlacing.quadratic_phase_interval {r : ℕ}
    {a : Fin (r + 1) → ℝ} {b : Fin r → ℝ}
    (h : Interlacing a b) (i : Fin r) :
    quadraticCoordinate (b i) < quadraticCoordinate (a i.castSucc) :=
  quadraticCoordinate_strictMonoOn (h.stabilizer_pos i).le
    (h.ambient_nonneg i.castSucc) (h.2 i).1

theorem stieltjesPhase_nonneg {r : ℕ}
    {a : Fin (r + 1) → ℝ} {b : Fin r → ℝ}
    (h : Interlacing a b) {t : ℝ} (ht : 0 < t) :
    0 ≤ stieltjesPhase a b t := by
  rw [stieltjesPhase_eq_log_sum h ht]
  apply add_nonneg
  · apply Real.log_nonneg
    apply (le_div_iff₀ ht).2
    simpa using h.ambient_quadratic_nonneg (Fin.last r)
  · apply Finset.sum_nonneg
    intro i _
    apply Real.log_nonneg
    apply (le_div_iff₀ (by linarith [h.stabilizer_quadratic_pos i])).2
    nlinarith [h.quadratic_phase_interval i]

theorem stieltjesPhaseProduct_pos {r : ℕ}
    {a : Fin (r + 1) → ℝ} {b : Fin r → ℝ}
    (h : Interlacing a b) {t : ℝ} (ht : 0 < t) :
    0 < stieltjesPhaseProduct a b t := by
  unfold stieltjesPhaseProduct
  apply div_pos
  · apply mul_pos ht
    exact Finset.prod_pos fun i _ => by
      linarith [h.stabilizer_quadratic_pos i]
  · exact Finset.prod_pos fun i _ => by
      linarith [h.ambient_quadratic_nonneg i]

theorem stieltjesPhaseProduct_le_one {r : ℕ}
    {a : Fin (r + 1) → ℝ} {b : Fin r → ℝ}
    (h : Interlacing a b) {t : ℝ} (ht : 0 < t) :
    stieltjesPhaseProduct a b t ≤ 1 := by
  rw [← exp_neg_stieltjesPhase_eq_product h ht]
  exact (Real.exp_le_one_iff.mpr
    (neg_nonpos.mpr (stieltjesPhase_nonneg h ht)))

end

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 4000000

open scoped BigOperators

def WeakInterlacing {r : ℕ}
    (a : Fin (r + 1) → ℝ) (b : Fin r → ℝ) : Prop :=
  0 ≤ a (Fin.last r) ∧
    ∀ i : Fin r, b i ≤ a i.castSucc ∧ a i.succ ≤ b i

theorem WeakInterlacing.antitone_ambient {r : ℕ}
    {a : Fin (r + 1) → ℝ} {b : Fin r → ℝ}
    (h : WeakInterlacing a b) : Antitone a := by
  apply Fin.antitone_iff_succ_le.mpr
  intro i
  exact (h.2 i).2.trans (h.2 i).1

theorem WeakInterlacing.ambient_nonneg {r : ℕ}
    {a : Fin (r + 1) → ℝ} {b : Fin r → ℝ}
    (h : WeakInterlacing a b) (i : Fin (r + 1)) : 0 ≤ a i :=
  h.1.trans (h.antitone_ambient i.le_last)

theorem WeakInterlacing.tail {r : ℕ}
    {a : Fin (r + 2) → ℝ} {b : Fin (r + 1) → ℝ}
    (h : WeakInterlacing a b) :
    WeakInterlacing (Fin.tail a) (Fin.tail b) := by
  constructor
  · simpa [Fin.tail] using h.1
  · intro i
    simpa [Fin.tail] using h.2 i.succ

theorem WeakInterlacing.drop_second {r : ℕ}
    {a : Fin (r + 2) → ℝ} {b : Fin (r + 1) → ℝ}
    (h : WeakInterlacing a b)
    (hcollision : b 0 = a (1 : Fin (r + 2))) :
    WeakInterlacing
      (Fin.cons (a 0) (Fin.tail (Fin.tail a))) (Fin.tail b) := by
  cases r with
  | zero =>
      constructor
      · simpa using h.ambient_nonneg 0
      · intro i
        exact Fin.elim0 i
  | succ r =>
      constructor
      · simpa [Fin.tail] using h.1
      · intro i
        induction i using Fin.cases with
        | zero =>
            constructor
            · change b (1 : Fin (r + 2)) ≤ a 0
              exact ((h.2 (1 : Fin (r + 2))).1).trans
                (h.antitone_ambient (Fin.zero_le _))
            · change a (2 : Fin (r + 3)) ≤ b (1 : Fin (r + 2))
              exact (h.2 (1 : Fin (r + 2))).2
        | succ i =>
            simpa [Fin.tail] using h.2 i.succ.succ

def hierarchyStieltjesRatio {r : ℕ}
    (a : Fin (r + 1) → ℝ) (b : Fin r → ℝ) (t : ℝ) : ℝ :=
  (∏ i : Fin r, (t + quadraticCoordinate (b i))) /
    (∏ i : Fin (r + 1), (t + quadraticCoordinate (a i)))

theorem hierarchyStieltjesRatio_prepend {r : ℕ}
    (a : Fin (r + 1) → ℝ) (b : Fin r → ℝ)
    (u v t : ℝ) :
    hierarchyStieltjesRatio (prependAmbient u a)
      (prependStabilizer v b) t =
        (t + quadraticCoordinate v) / (t + quadraticCoordinate u) *
          hierarchyStieltjesRatio a b t := by
  simp [hierarchyStieltjesRatio, prependAmbient, prependStabilizer,
    Fin.prod_univ_succ, div_eq_mul_inv, mul_inv_rev]
  ring

theorem Phi_tail_of_head_collision {r : ℕ}
    (a : Fin (r + 2) → ℝ) (b : Fin (r + 1) → ℝ)
    (hcollision : a 0 = b 0) :
    Phi a b = Phi (Fin.tail a) (Fin.tail b) := by
  conv_lhs =>
    rw [← Fin.cons_self_tail a, ← Fin.cons_self_tail b]
  change Phi (prependAmbient (a 0) (Fin.tail a))
    (prependStabilizer (b 0) (Fin.tail b)) = _
  rw [Phi_prepend]
  simp [hcollision]

theorem Phi_drop_second_of_collision {r : ℕ}
    (a : Fin (r + 2) → ℝ) (b : Fin (r + 1) → ℝ)
    (hcollision : b 0 = a (1 : Fin (r + 2))) :
    Phi a b =
      Phi (Fin.cons (a 0) (Fin.tail (Fin.tail a))) (Fin.tail b) := by
  simp [Phi, Fin.sum_univ_succ, Fin.tail, hcollision]
  ring

private theorem cancel_common_quadratic_factor_metriccodes2_79e88af7
    (x A B C : ℝ) (hx : x ≠ 0) :
    (x * A) / (B * (x * C)) = A / (B * C) := by
  calc
    (x * A) / (B * (x * C)) =
        (x * x⁻¹) * (A * (C⁻¹ * B⁻¹)) := by
      simp [div_eq_mul_inv, mul_inv_rev]
      ring
    _ = A / (B * C) := by
      rw [mul_inv_cancel₀ hx]
      simp [div_eq_mul_inv, mul_inv_rev]

theorem hierarchyStieltjesRatio_tail_of_head_collision {r : ℕ}
    {a : Fin (r + 2) → ℝ} {b : Fin (r + 1) → ℝ}
    (h : WeakInterlacing a b) (hcollision : a 0 = b 0)
    {t : ℝ} (ht : 0 < t) :
    hierarchyStieltjesRatio a b t =
      hierarchyStieltjesRatio (Fin.tail a) (Fin.tail b) t := by
  conv_lhs =>
    rw [← Fin.cons_self_tail a, ← Fin.cons_self_tail b]
  change hierarchyStieltjesRatio
    (prependAmbient (a 0) (Fin.tail a))
    (prependStabilizer (b 0) (Fin.tail b)) t = _
  rw [hierarchyStieltjesRatio_prepend]
  have hfactor : t + quadraticCoordinate (a 0) ≠ 0 := by
    have ha := h.ambient_nonneg 0
    unfold quadraticCoordinate
    nlinarith [mul_nonneg ha (by linarith : 0 ≤ 1 + a 0)]
  rw [← hcollision]
  simp [hfactor]

theorem hierarchyStieltjesRatio_drop_second_of_collision {r : ℕ}
    {a : Fin (r + 2) → ℝ} {b : Fin (r + 1) → ℝ}
    (h : WeakInterlacing a b)
    (hcollision : b 0 = a (1 : Fin (r + 2)))
    {t : ℝ} (ht : 0 < t) :
    hierarchyStieltjesRatio a b t =
      hierarchyStieltjesRatio
        (Fin.cons (a 0) (Fin.tail (Fin.tail a))) (Fin.tail b) t := by
  have hfactor : t + quadraticCoordinate (a (1 : Fin (r + 2))) ≠ 0 := by
    have ha := h.ambient_nonneg (1 : Fin (r + 2))
    unfold quadraticCoordinate
    nlinarith [mul_nonneg ha
      (by linarith : 0 ≤ 1 + a (1 : Fin (r + 2)))]
  simp only [hierarchyStieltjesRatio, Fin.prod_univ_succ, Fin.cons_zero,
    Fin.cons_succ, Fin.tail]
  rw [hcollision]
  simpa [mul_assoc] using
    cancel_common_quadratic_factor_metriccodes2_79e88af7
      (t + quadraticCoordinate (a (1 : Fin (r + 2))))
      (∏ i : Fin r, (t + quadraticCoordinate (b i.succ)))
      (t + quadraticCoordinate (a 0))
      (∏ i : Fin r, (t + quadraticCoordinate (a i.succ.succ)))
      hfactor

private theorem exists_strict_residual_aux_metriccodes2_79e88af7 :
    ∀ (r : ℕ) (a : Fin (r + 1) → ℝ) (b : Fin r → ℝ),
      WeakInterlacing a b →
        ∃ (j : ℕ) (A : Fin (j + 1) → ℝ) (B : Fin j → ℝ),
          j ≤ r ∧ Interlacing A B ∧ A 0 ≤ a 0 ∧
            Phi A B = Phi a b ∧
              ∀ t : ℝ, 0 < t →
                hierarchyStieltjesRatio a b t =
                  hierarchyStieltjesRatio A B t := by
  intro r
  induction r with
  | zero =>
      intro a b h
      refine ⟨0, a, b, le_rfl, ?_, le_rfl, rfl, ?_⟩
      · exact ⟨h.1, fun i => Fin.elim0 i⟩
      · intro t _
        rfl
  | succ r ih =>
      intro a b h
      by_cases hhead : a 0 = b 0
      · obtain ⟨j, A, B, hj, hinter, htop, hphi, hratio⟩ :=
          ih (Fin.tail a) (Fin.tail b) h.tail
        refine ⟨j, A, B, hj.trans (Nat.le_succ r), hinter, ?_, ?_, ?_⟩
        · exact htop.trans (h.antitone_ambient (Fin.zero_le _))
        · calc
            Phi A B = Phi (Fin.tail a) (Fin.tail b) := hphi
            _ = Phi a b := (Phi_tail_of_head_collision a b hhead).symm
        · intro t ht
          exact (hierarchyStieltjesRatio_tail_of_head_collision
            h hhead ht).trans (hratio t ht)
      · by_cases hsecond : b 0 = a (1 : Fin (r + 2))
        · let a' : Fin (r + 1) → ℝ :=
            Fin.cons (a 0) (Fin.tail (Fin.tail a))
          let b' : Fin r → ℝ := Fin.tail b
          have hweak : WeakInterlacing a' b' :=
            h.drop_second hsecond
          obtain ⟨j, A, B, hj, hinter, htop, hphi, hratio⟩ :=
            ih a' b' hweak
          refine ⟨j, A, B, hj.trans (Nat.le_succ r), hinter, ?_, ?_, ?_⟩
          · simpa [a'] using htop
          · calc
              Phi A B = Phi a' b' := hphi
              _ = Phi a b :=
                (Phi_drop_second_of_collision a b hsecond).symm
          · intro t ht
            exact (hierarchyStieltjesRatio_drop_second_of_collision
              h hsecond ht).trans (hratio t ht)
        · obtain ⟨j, A, B, hj, hinter, htop, hphi, hratio⟩ :=
            ih (Fin.tail a) (Fin.tail b) h.tail
          have hfirst := h.2 (0 : Fin (r + 1))
          have hu : b 0 < a 0 :=
            lt_of_le_of_ne hfirst.1 (Ne.symm hhead)
          have hv : a (1 : Fin (r + 2)) < b 0 :=
            lt_of_le_of_ne hfirst.2 (Ne.symm hsecond)
          have hbelow : A 0 < b 0 :=
            htop.trans_lt hv
          refine ⟨j + 1, prependAmbient (a 0) A,
            prependStabilizer (b 0) B, Nat.succ_le_succ hj,
            interlacing_prepend hinter hu hbelow, ?_, ?_, ?_⟩
          · simp [prependAmbient]
          · rw [Phi_prepend, hphi]
            conv_rhs =>
              rw [← Fin.cons_self_tail a, ← Fin.cons_self_tail b]
            change _ = Phi
              (prependAmbient (a 0) (Fin.tail a))
              (prependStabilizer (b 0) (Fin.tail b))
            rw [Phi_prepend]
          · intro t ht
            conv_lhs =>
              rw [← Fin.cons_self_tail a, ← Fin.cons_self_tail b]
            change hierarchyStieltjesRatio
              (prependAmbient (a 0) (Fin.tail a))
              (prependStabilizer (b 0) (Fin.tail b)) t = _
            rw [hierarchyStieltjesRatio_prepend,
              hierarchyStieltjesRatio_prepend, hratio t ht]

theorem exists_strict_residual_of_weak_interlacing {r : ℕ}
    {a : Fin (r + 1) → ℝ} {b : Fin r → ℝ}
    (h : WeakInterlacing a b) :
    ∃ (j : ℕ) (A : Fin (j + 1) → ℝ) (B : Fin j → ℝ),
      j ≤ r ∧ Interlacing A B ∧ Phi A B = Phi a b ∧
        ∀ t : ℝ, 0 < t →
          (∏ i : Fin r, (t + quadraticCoordinate (b i))) /
              (∏ i : Fin (r + 1), (t + quadraticCoordinate (a i))) =
            (∏ i : Fin j, (t + quadraticCoordinate (B i))) /
              (∏ i : Fin (j + 1), (t + quadraticCoordinate (A i))) := by
  obtain ⟨j, A, B, hj, hinter, _, hphi, hratio⟩ :=
    exists_strict_residual_aux_metriccodes2_79e88af7 r a b h
  exact ⟨j, A, B, hj, hinter, hphi, fun t ht => hratio t ht⟩

end

noncomputable section

open Filter Topology
open scoped BigOperators Topology

theorem tendsto_shifted_degree_ratio_of_tendsto_ratio
    {u v : ℕ → ℝ} {d : ℝ}
    (hu : Tendsto u atTop atTop)
    (hratio : Tendsto (fun n => v n / u n) atTop (nhds d)) :
    Tendsto (fun n => (1 + v n) / (1 + u n))
      atTop (nhds d) := by
  have hinv : Tendsto (fun n => (u n)⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp hu
  have hnormalized :
      Tendsto (fun n => ((u n)⁻¹ + v n / u n) /
        ((u n)⁻¹ + 1)) atTop (nhds d) := by
    convert (hinv.add hratio).div (hinv.add_const 1)
      (by norm_num : (0 : ℝ) + 1 ≠ 0) using 1
    · ext n
      rfl
    · norm_num
  apply hnormalized.congr'
  filter_upwards [hu.eventually (eventually_gt_atTop (0 : ℝ))]
    with n hn
  field_simp

theorem tendsto_sphericalEntropy_sub_of_sequence_ratio
    {u v : ℕ → ℝ} {d : ℝ} (hd : 0 < d)
    (hu : Tendsto u atTop atTop)
    (hv : Tendsto v atTop atTop)
    (hratio : Tendsto (fun n => v n / u n) atTop (nhds d)) :
    Tendsto (fun n =>
      MetricCodes.sphericalEntropy (u n) -
        MetricCodes.sphericalEntropy (v n))
      atTop (nhds (-Real.logb 2 d)) := by
  have hshifted :=
    tendsto_shifted_degree_ratio_of_tendsto_ratio hu hratio
  have hlog : Tendsto
      (fun n => Real.logb 2 ((1 + v n) / (1 + u n)))
        atTop (nhds (Real.logb 2 d)) :=
    (Real.continuousAt_logb hd.ne').tendsto.comp hshifted
  have hfirst :=
    CompactificationEntropy.tendsto_sphericalEntropy_sub_logb_one_add.comp hu
  have hsecond :=
    CompactificationEntropy.tendsto_sphericalEntropy_sub_logb_one_add.comp hv
  have hlimit := (hfirst.sub hsecond).sub hlog
  have htarget :
      (1 / Real.log 2 - 1 / Real.log 2) - Real.logb 2 d =
        -Real.logb 2 d := by ring
  rw [htarget] at hlimit
  apply hlimit.congr'
  filter_upwards [hu.eventually (eventually_gt_atTop (0 : ℝ)),
    hv.eventually (eventually_gt_atTop (0 : ℝ))] with n hun hvn
  rw [Real.logb_div (by positivity) (by positivity)]
  simp only [Function.comp_apply]
  ring

theorem paired_stabilizer_tendsto_atTop_of_ambient
    {r : ℕ}
    {a : ℕ → Fin (r + 1) → ℝ} {b : ℕ → Fin r → ℝ}
    {φ : ℕ → ℕ} {C : ℝ}
    (h : ∀ n, Interlacing (a n) (b n))
    (hPhi : ∀ n, Phi (a n) (b n) ≤ C)
    (i : Fin r)
    (ha : Tendsto (fun n => a (φ n) i.castSucc) atTop atTop) :
    Tendsto (fun n => b (φ n) i) atTop atTop := by
  let D : ℝ := (2 : ℝ) ^ (C + 1 / Real.log 2)
  have hD : 0 < D := Real.rpow_pos_of_pos (by norm_num) _
  have hgap : ∀ n,
      MetricCodes.sphericalEntropy (a (φ n) i.castSucc) -
        MetricCodes.sphericalEntropy (b (φ n) i) ≤ C :=
    fun n =>
      (CompactificationEntropy.entropy_gap_le_Phi (h (φ n)) i).trans
        (hPhi (φ n))
  have hbound : ∀ n,
      a (φ n) i.castSucc / D - 1 ≤ b (φ n) i := by
    intro n
    have hratio :=
      CompactificationEntropy.shifted_degree_ratio_le_rpow_of_entropy_gap_le
        ((h (φ n)).stabilizer_pos i)
        ((h (φ n)).2 i).1.le (hgap n)
    change (1 + a (φ n) i.castSucc) /
      (1 + b (φ n) i) ≤ D at hratio
    have hmul : 1 + a (φ n) i.castSucc ≤
        D * (1 + b (φ n) i) :=
      (div_le_iff₀
        (by linarith [(h (φ n)).stabilizer_pos i])).mp hratio
    apply (sub_le_iff_le_add).mpr
    apply (div_le_iff₀ hD).mpr
    nlinarith
  have hleft : Tendsto
      (fun n => a (φ n) i.castSucc / D - 1) atTop atTop := by
    convert tendsto_atTop_add_const_right atTop (-1)
      (ha.atTop_div_const hD) using 1
    ext n
    ring
  exact tendsto_atTop_mono' atTop
    (Filter.Eventually.of_forall hbound) hleft

theorem paired_infinity_iff
    {r : ℕ}
    {a : ℕ → Fin (r + 1) → ℝ} {b : ℕ → Fin r → ℝ}
    {A : Fin (r + 1) → ℝ} {B : Fin r → ℝ} {φ : ℕ → ℕ} {C : ℝ}
    (h : ∀ n, Interlacing (a n) (b n))
    (hPhi : ∀ n, Phi (a n) (b n) ≤ C)
    (hA : ∀ i, Tendsto
      (fun n => compactifiedHierarchyCoordinate (a (φ n) i))
      atTop (nhds (A i)))
    (hB : ∀ i, Tendsto
      (fun n => compactifiedHierarchyCoordinate (b (φ n) i))
      atTop (nhds (B i)))
    (hAnonneg : ∀ i, 0 ≤ A i)
    (hBnonneg : ∀ i, 0 ≤ B i) :
    ∀ i : Fin r, A i.castSucc = 0 ↔ B i = 0 := by
  intro i
  constructor
  · intro hzero
    have hatop : Tendsto (fun n => a (φ n) i.castSucc) atTop atTop :=
      tendsto_atTop_of_compactifiedHierarchyCoordinate_zero
        (fun n => (h (φ n)).ambient_nonneg i.castSucc)
        (hzero ▸ hA i.castSucc)
    have hbtop := paired_stabilizer_tendsto_atTop_of_ambient
      h hPhi i hatop
    have hone : Tendsto (fun n => 1 + b (φ n) i) atTop atTop :=
      tendsto_atTop_add_const_left atTop 1 hbtop
    have hzero' : Tendsto
        (fun n => compactifiedHierarchyCoordinate (b (φ n) i))
          atTop (nhds 0) := by
      exact tendsto_inv_atTop_zero.comp hone
    exact tendsto_nhds_unique (hB i) hzero'
  · intro hzero
    have hweak := compactifiedHierarchyTuple_limit_weak_interlacing
      h hA hB i
    exact le_antisymm (hzero ▸ hweak.1) (hAnonneg i.castSucc)

end

noncomputable section

open Set Filter Topology
open scoped BigOperators Topology

def compactifiedAmbientSuffix {r k j : ℕ}
    (h : k + j = r) (A : Fin (r + 1) → ℝ) :
    Fin (j + 1) → ℝ :=
  fun i => A ⟨k + i.val, by omega⟩

def compactifiedStabilizerSuffix {r k j : ℕ}
    (h : k + j = r) (B : Fin r → ℝ) :
    Fin j → ℝ :=
  fun i => B ⟨k + i.val, by omega⟩

theorem compactifiedAmbient_monotone_of_weak_interlacing {r : ℕ}
    {A : Fin (r + 1) → ℝ} {B : Fin r → ℝ}
    (hinter : ∀ i : Fin r,
      A i.castSucc ≤ B i ∧ B i ≤ A i.succ) :
    Monotone A := by
  apply Fin.monotone_iff_le_succ.mpr
  intro i
  exact (hinter i).1.trans (hinter i).2

theorem exists_positive_compactified_suffix {r : ℕ}
    (A : Fin (r + 1) → ℝ) (B : Fin r → ℝ)
    (hA : ∀ i, A i ∈ Set.Icc (0 : ℝ) 1)
    (hB : ∀ i, B i ∈ Set.Icc (0 : ℝ) 1)
    (hinter : ∀ i : Fin r,
      A i.castSucc ≤ B i ∧ B i ≤ A i.succ)
    (hpaired : ∀ i : Fin r, A i.castSucc = 0 ↔ B i = 0)
    (hlast : 0 < A (Fin.last r)) :
    ∃ (k j : ℕ) (hkj : k + j = r),
      (∀ i : Fin r, i.val < k → A i.castSucc = 0 ∧ B i = 0) ∧
      (∀ i, compactifiedAmbientSuffix hkj A i ∈ Set.Ioc (0 : ℝ) 1) ∧
      (∀ i, compactifiedStabilizerSuffix hkj B i ∈ Set.Ioc (0 : ℝ) 1) ∧
      (∀ i : Fin j,
        compactifiedAmbientSuffix hkj A i.castSucc ≤
          compactifiedStabilizerSuffix hkj B i ∧
        compactifiedStabilizerSuffix hkj B i ≤
          compactifiedAmbientSuffix hkj A i.succ) := by
  let P : ℕ → Prop := fun n =>
    ∃ i : Fin (r + 1), i.val = n ∧ 0 < A i
  have hP : ∃ n, P n :=
    ⟨r, Fin.last r, by simp, hlast⟩
  let k := Nat.find hP
  obtain ⟨i₀, hi₀, hpos⟩ := Nat.find_spec hP
  have hkle : k ≤ r := by
    change (Nat.find hP) ≤ r
    omega
  let j := r - k
  have hkj : k + j = r := by
    dsimp [j]
    omega
  refine ⟨k, j, hkj, ?_, ?_, ?_, ?_⟩
  · intro i hik
    have hnot : ¬ 0 < A i.castSucc := by
      intro hpositive
      have hmin := Nat.find_min' hP ⟨i.castSucc, rfl, hpositive⟩
      change k ≤ i.val at hmin
      omega
    have hazero : A i.castSucc = 0 :=
      le_antisymm (le_of_not_gt hnot) (hA i.castSucc).1
    exact ⟨hazero, (hpaired i).mp hazero⟩
  · intro i
    constructor
    · have hle : i₀ ≤ (⟨k + i.val, by omega⟩ : Fin (r + 1)) := by
        apply Fin.mk_le_mk.mpr
        omega
      exact hpos.trans_le
        (compactifiedAmbient_monotone_of_weak_interlacing hinter hle)
    · exact (hA ⟨k + i.val, by omega⟩).2
  · intro i
    constructor
    · have hpositive : 0 < A (⟨k + i.val, by omega⟩ : Fin (r + 1)) := by
        have hle : i₀ ≤ (⟨k + i.val, by omega⟩ : Fin (r + 1)) := by
          apply Fin.mk_le_mk.mpr
          omega
        exact hpos.trans_le
          (compactifiedAmbient_monotone_of_weak_interlacing hinter hle)
      exact hpositive.trans_le
        (hinter (⟨k + i.val, by omega⟩ : Fin r)).1
    · exact (hB ⟨k + i.val, by omega⟩).2
  · intro i
    have h := hinter (⟨k + i.val, by omega⟩ : Fin r)
    constructor
    · simpa [compactifiedAmbientSuffix, compactifiedStabilizerSuffix]
        using h.1
    · change B (⟨k + i.val, by omega⟩ : Fin r) ≤
        A (⟨k + (i.val + 1), by omega⟩ : Fin (r + 1))
      simpa [Nat.add_assoc] using h.2

theorem compactified_finite_suffix_weak_interlacing
    {r k j : ℕ} (hkj : k + j = r)
    (A : Fin (r + 1) → ℝ) (B : Fin r → ℝ)
    (hA : ∀ i, compactifiedAmbientSuffix hkj A i ∈ Set.Ioc (0 : ℝ) 1)
    (hB : ∀ i, compactifiedStabilizerSuffix hkj B i ∈ Set.Ioc (0 : ℝ) 1)
    (hinter : ∀ i : Fin j,
      compactifiedAmbientSuffix hkj A i.castSucc ≤
        compactifiedStabilizerSuffix hkj B i ∧
      compactifiedStabilizerSuffix hkj B i ≤
        compactifiedAmbientSuffix hkj A i.succ) :
    WeakInterlacing
      (fun i => (compactifiedAmbientSuffix hkj A i)⁻¹ - 1)
      (fun i => (compactifiedStabilizerSuffix hkj B i)⁻¹ - 1) :=
  compactifiedHierarchyTuple_recovered_weak_interlacing hA hB hinter

end

noncomputable section

open Filter Topology
open scoped Topology

theorem tendsto_quadraticCoordinate_ratio_of_tendsto_degree_ratio
    {u v : ℕ → ℝ} {d : ℝ}
    (hu : Tendsto u atTop atTop)
    (hratio : Tendsto (fun n => v n / u n) atTop (nhds d)) :
    Tendsto (fun n => quadraticCoordinate (v n) /
      quadraticCoordinate (u n)) atTop (nhds (d ^ 2)) := by
  have hshift := tendsto_shifted_degree_ratio_of_tendsto_ratio hu hratio
  have hmul := hratio.mul hshift
  have hlimit : Tendsto
      (fun n => (v n / u n) * ((1 + v n) / (1 + u n)))
      atTop (nhds (d ^ 2)) := by
    simpa [pow_two] using hmul
  apply hlimit.congr'
  filter_upwards [hu.eventually (eventually_gt_atTop (0 : ℝ))]
    with n hn
  unfold quadraticCoordinate
  field_simp [hn.ne']

theorem interlacing_paired_degree_ratio_mem_Icc {r : ℕ}
    {a : Fin (r + 1) → ℝ} {b : Fin r → ℝ}
    (h : Interlacing a b) (i : Fin r) :
    b i / a i.castSucc ∈ Set.Icc (0 : ℝ) 1 := by
  have hb : 0 < b i := h.stabilizer_pos i
  have ha : 0 < a i.castSucc := hb.trans (h.2 i).1
  constructor
  · exact div_nonneg hb.le ha.le
  · exact (div_le_one ha).2 (h.2 i).1.le

theorem paired_ratio_limit_pos_of_ambient_tendsto_atTop
    {r : ℕ}
    {a : ℕ → Fin (r + 1) → ℝ} {b : ℕ → Fin r → ℝ}
    {φ : ℕ → ℕ} {C d : ℝ}
    (h : ∀ n, Interlacing (a n) (b n))
    (hPhi : ∀ n, Phi (a n) (b n) ≤ C)
    (i : Fin r)
    (ha : Tendsto (fun n => a (φ n) i.castSucc) atTop atTop)
    (hratio : Tendsto
      (fun n => b (φ n) i / a (φ n) i.castSucc)
      atTop (nhds d)) :
    0 < d := by
  have hb := paired_stabilizer_tendsto_atTop_of_ambient h hPhi i ha
  let K : ℝ := (2 * (2 : ℝ) ^ (C + 1 / Real.log 2))⁻¹
  have hK : 0 < K := by
    dsimp [K]
    positivity
  have hbound : ∀ᶠ n : ℕ in atTop,
      K ≤ b (φ n) i / a (φ n) i.castSucc := by
    filter_upwards [hb.eventually (eventually_ge_atTop (1 : ℝ))]
      with n hbn
    apply CompactificationEntropy.degree_ratio_lower_bound_of_entropy_gap_le
      hbn ((h (φ n)).2 i).1.le
    exact (CompactificationEntropy.entropy_gap_le_Phi (h (φ n)) i).trans
      (hPhi (φ n))
  exact hK.trans_le (ge_of_tendsto hratio hbound)

theorem exists_compactified_paired_ratio_subsequence
    {r : ℕ}
    (a : ℕ → Fin (r + 1) → ℝ) (b : ℕ → Fin r → ℝ)
    {C : ℝ}
    (h : ∀ n, Interlacing (a n) (b n))
    (hPhi : ∀ n, Phi (a n) (b n) ≤ C) :
    ∃ (d : Fin r → ℝ) (φ : ℕ → ℕ),
      StrictMono φ ∧
      (∀ i, d i ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ i, Tendsto
        (fun n => b (φ n) i / a (φ n) i.castSucc)
        atTop (nhds (d i))) ∧
      (∀ i, Tendsto (fun n => a (φ n) i.castSucc) atTop atTop →
        0 < d i) ∧
      (∀ i, Tendsto (fun n => a (φ n) i.castSucc) atTop atTop →
        Tendsto (fun n =>
          quadraticCoordinate (b (φ n) i) /
            quadraticCoordinate (a (φ n) i.castSucc))
          atTop (nhds (d i ^ 2))) := by
  let K : Set (Fin r → ℝ) := Set.univ.pi (fun _ => Set.Icc (0 : ℝ) 1)
  have hcompact : IsCompact K := isCompact_univ_pi (fun _ => isCompact_Icc)
  let f : ℕ → Fin r → ℝ := fun n i => b n i / a n i.castSucc
  have hmem : ∀ n, f n ∈ K := by
    intro n i _
    exact interlacing_paired_degree_ratio_mem_Icc (h n) i
  obtain ⟨d, hd, φ, hφ, hlim⟩ := hcompact.tendsto_subseq hmem
  have hratios : ∀ i : Fin r, Tendsto
      (fun n => b (φ n) i / a (φ n) i.castSucc)
      atTop (nhds (d i)) := by
    intro i
    exact (tendsto_pi_nhds.mp hlim) i
  refine ⟨d, φ, hφ, fun i => hd i (Set.mem_univ i), hratios, ?_, ?_⟩
  · intro i hai
    exact paired_ratio_limit_pos_of_ambient_tendsto_atTop
      h hPhi i hai (hratios i)
  · intro i hai
    exact tendsto_quadraticCoordinate_ratio_of_tendsto_degree_ratio
      hai (hratios i)

end

noncomputable section

open Set Filter Topology
open scoped BigOperators Topology

theorem exists_compactified_residual_of_closure_sequence
    {r : ℕ} {s R : ℝ}
    (u : ℕ → ℝ)
    (a : ℕ → Fin (r + 1) → ℝ)
    (b : ℕ → Fin r → ℝ)
    (hu : Tendsto u atTop (nhds s))
    (hinter : ∀ n, Interlacing (a n) (b n))
    (hgap : ∀ n, u n < 2 * Gamma (a n) (b n))
    (hPhi : ∀ n, Phi (a n) (b n) ≤ R + 1 / ((n : ℝ) + 1)) :
    ∃ (L : ℝ) (A : Fin (r + 1) → ℝ) (B : Fin r → ℝ)
      (d : Fin r → ℝ) (φ : ℕ → ℕ)
      (k j : ℕ) (hkj : k + j = r)
      (q : ℕ) (a₀ : Fin (q + 1) → ℝ) (b₀ : Fin q → ℝ)
      (c : ℝ),
      StrictMono φ ∧
      0 ≤ L ∧ L ≤ R ∧
      (∀ i, A i ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ i, B i ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ i, Tendsto
        (fun n => compactifiedHierarchyCoordinate (a (φ n) i))
        atTop (nhds (A i))) ∧
      (∀ i, Tendsto
        (fun n => compactifiedHierarchyCoordinate (b (φ n) i))
        atTop (nhds (B i))) ∧
      Tendsto (fun n => u (φ n)) atTop (nhds s) ∧
      (∀ n, u (φ n) < 2 * Gamma (a (φ n)) (b (φ n))) ∧
      Tendsto (fun n => Phi (a (φ n)) (b (φ n))) atTop (nhds L) ∧
      (∀ i, d i ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ i, Tendsto
        (fun n => b (φ n) i / a (φ n) i.castSucc)
        atTop (nhds (d i))) ∧
      (∀ i : Fin r, A i.castSucc = 0 ↔ B i = 0) ∧
      (∀ i : Fin r, A i.castSucc = 0 →
        0 < d i ∧
        Tendsto
          (fun n => quadraticCoordinate (b (φ n) i) /
            quadraticCoordinate (a (φ n) i.castSucc))
          atTop (nhds (d i ^ 2))) ∧
      q ≤ j ∧ Interlacing a₀ b₀ ∧
      (∀ i : Fin r, i.val < k → A i.castSucc = 0 ∧ B i = 0) ∧
      (∀ i : Fin r, A i.castSucc = 0 ↔ i.val < k) ∧
      (∀ i, compactifiedAmbientSuffix hkj A i ∈ Set.Ioc (0 : ℝ) 1) ∧
      (∀ i, compactifiedStabilizerSuffix hkj B i ∈ Set.Ioc (0 : ℝ) 1) ∧
      (∀ i : Fin j,
        compactifiedAmbientSuffix hkj A i.castSucc ≤
          compactifiedStabilizerSuffix hkj B i ∧
        compactifiedStabilizerSuffix hkj B i ≤
          compactifiedAmbientSuffix hkj A i.succ) ∧
      Phi a₀ b₀ =
        Phi (fun i => (compactifiedAmbientSuffix hkj A i)⁻¹ - 1)
          (fun i => (compactifiedStabilizerSuffix hkj B i)⁻¹ - 1) ∧
      (∀ t : ℝ, 0 < t →
        hierarchyStieltjesRatio
          (fun i => (compactifiedAmbientSuffix hkj A i)⁻¹ - 1)
          (fun i => (compactifiedStabilizerSuffix hkj B i)⁻¹ - 1) t =
            hierarchyStieltjesRatio a₀ b₀ t) ∧
      c = ∏ i ∈ Finset.univ.filter (fun i : Fin r => i.val < k), d i ∧
      0 < c ∧ c ≤ 1 ∧ (c < 1 → q < r) := by
  have hbound : ∀ n, Phi (a n) (b n) ≤ R + 1 := by
    intro n
    refine (hPhi n).trans ?_
    have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
    have hden : 0 < (n : ℝ) + 1 := by linarith
    have hfrac : 1 / ((n : ℝ) + 1) ≤ (1 : ℝ) :=
      (div_le_one hden).2 (by linarith)
    linarith
  obtain ⟨L, A, B, ψ, hψ, hL, hA, hB, hAψ, hBψ,
      hweak, hlast, hLψ⟩ :=
    exists_compactified_bounded_hierarchy_subsequence a b hinter hbound
  let aψ : ℕ → Fin (r + 1) → ℝ := fun n => a (ψ n)
  let bψ : ℕ → Fin r → ℝ := fun n => b (ψ n)
  obtain ⟨d, χ, hχ, hd, hdχ, hdpos, hdquadratic⟩ :=
    exists_compactified_paired_ratio_subsequence aψ bψ
      (fun n => hinter (ψ n)) (fun n => hbound (ψ n))
  let φ : ℕ → ℕ := ψ ∘ χ
  have hφ : StrictMono φ := hψ.comp hχ
  have hAφ : ∀ i, Tendsto
      (fun n => compactifiedHierarchyCoordinate (a (φ n) i))
      atTop (nhds (A i)) := by
    intro i
    exact (hAψ i).comp hχ.tendsto_atTop
  have hBφ : ∀ i, Tendsto
      (fun n => compactifiedHierarchyCoordinate (b (φ n) i))
      atTop (nhds (B i)) := by
    intro i
    exact (hBψ i).comp hχ.tendsto_atTop
  have hLφ : Tendsto (fun n => Phi (a (φ n)) (b (φ n)))
      atTop (nhds L) := by
    exact hLψ.comp hχ.tendsto_atTop
  have hpaired : ∀ i : Fin r, A i.castSucc = 0 ↔ B i = 0 :=
    paired_infinity_iff hinter hbound hAφ hBφ
      (fun i => (hA i).1) (fun i => (hB i).1)
  obtain ⟨k, j, hkj, hprefix, hpositiveA, hpositiveB, hweakSuffix⟩ :=
    exists_positive_compactified_suffix
      A B hA hB hweak hpaired hlast
  obtain ⟨q, a₀, b₀, hq, hresidual, hresidualPhi, hstieltjes⟩ :=
    exists_strict_residual_of_weak_interlacing
      (compactified_finite_suffix_weak_interlacing
        hkj A B hpositiveA hpositiveB hweakSuffix)
  have hzero : ∀ i : Fin r, A i.castSucc = 0 ↔ i.val < k := by
    intro i
    constructor
    · intro hi
      by_contra hnot
      have hki : k ≤ i.val := Nat.le_of_not_gt hnot
      let i₀ : Fin (r + 1) := ⟨k, by omega⟩
      have hpositive : 0 < A i₀ := by
        simpa [compactifiedAmbientSuffix, i₀] using
          (hpositiveA (0 : Fin (j + 1))).1
      have hle : i₀ ≤ i.castSucc := Fin.mk_le_mk.mpr hki
      exact (ne_of_gt
        (hpositive.trans_le
          (compactifiedAmbient_monotone_of_weak_interlacing hweak hle))) hi
    · intro hi
      exact (hprefix i hi).1
  have hratio : ∀ i, Tendsto
      (fun n => b (φ n) i / a (φ n) i.castSucc)
      atTop (nhds (d i)) := by
    intro i
    simpa [φ, aψ, bψ, Function.comp_apply] using hdχ i
  have hescape : ∀ i : Fin r, A i.castSucc = 0 →
      0 < d i ∧
        Tendsto (fun n => quadraticCoordinate (b (φ n) i) /
          quadraticCoordinate (a (φ n) i.castSucc))
          atTop (nhds (d i ^ 2)) := by
    intro i hi
    have hatop : Tendsto (fun n => a (φ n) i.castSucc)
        atTop atTop :=
      tendsto_atTop_of_compactifiedHierarchyCoordinate_zero
        (fun n => (hinter (φ n)).ambient_nonneg i.castSucc)
        (hi ▸ hAφ i.castSucc)
    have hatop' : Tendsto (fun n => aψ (χ n) i.castSucc)
        atTop atTop := by
      simpa [aψ, φ, Function.comp_apply] using hatop
    exact ⟨hdpos i hatop', by
      simpa [aψ, bψ, φ, Function.comp_apply] using
        hdquadratic i hatop'⟩
  let c : ℝ := ∏ i ∈ Finset.univ.filter
    (fun i : Fin r => i.val < k), d i
  have hcpos : 0 < c := by
    dsimp [c]
    apply Finset.prod_pos
    intro i hi
    exact (hescape i (hprefix i (Finset.mem_filter.mp hi).2).1).1
  have hcle : c ≤ 1 := by
    dsimp [c]
    apply Finset.prod_le_one
    · intro i _
      exact (hd i).1
    · intro i _
      exact (hd i).2
  have hdrop : c < 1 → q < r := by
    intro hc
    have hk : 0 < k := by
      by_contra hnot
      have hkzero : k = 0 := Nat.eq_zero_of_not_pos hnot
      have hcunit : c = 1 := by
        simp [c, hkzero]
      linarith
    omega
  have herror : Tendsto
      (fun n : ℕ => R + 1 / ((n : ℝ) + 1)) atTop (nhds R) := by
    simpa using
      (tendsto_const_nhds (x := R)).add
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have herrorsub : Tendsto
      (fun n : ℕ => R + 1 / (((φ n : ℕ) : ℝ) + 1))
      atTop (nhds R) := by
    exact herror.comp hφ.tendsto_atTop
  have hdiff : Tendsto
      (fun n : ℕ =>
        Phi (a (φ n)) (b (φ n)) -
          (R + 1 / (((φ n : ℕ) : ℝ) + 1)))
      atTop (nhds (L - R)) := hLφ.sub herrorsub
  have hLR : L ≤ R := by
    have hle : L - R ≤ 0 := le_of_tendsto hdiff
      (Filter.Eventually.of_forall fun n => sub_nonpos.mpr (hPhi (φ n)))
    linarith
  refine ⟨L, A, B, d, φ, k, j, hkj, q, a₀, b₀, c,
    hφ, hL.1, hLR, hA, hB, hAφ, hBφ, ?_, ?_, hLφ,
    hd, hratio, hpaired, hescape, hq, hresidual,
    hprefix, hzero, hpositiveA, hpositiveB, hweakSuffix,
    hresidualPhi, hstieltjes, rfl, hcpos, hcle, hdrop⟩
  · exact hu.comp hφ.tendsto_atTop
  · intro n
    exact hgap (φ n)

end

noncomputable section

open Filter Topology
open scoped BigOperators Topology

theorem tendsto_entropy_gap_of_compactified_paired_ratio
    {r : ℕ}
    {a : ℕ → Fin (r + 1) → ℝ} {b : ℕ → Fin r → ℝ}
    {A : Fin (r + 1) → ℝ} {B d : Fin r → ℝ}
    {φ : ℕ → ℕ} {C : ℝ}
    (h : ∀ n, Interlacing (a n) (b n))
    (hPhi : ∀ n, Phi (a n) (b n) ≤ C)
    (hA : ∀ i, Tendsto
      (fun n => compactifiedHierarchyCoordinate (a (φ n) i))
      atTop (nhds (A i)))
    (hB : ∀ i, Tendsto
      (fun n => compactifiedHierarchyCoordinate (b (φ n) i))
      atTop (nhds (B i)))
    (hAnonneg : ∀ i, 0 ≤ A i)
    (hBnonneg : ∀ i, 0 ≤ B i)
    (hd : ∀ i, Tendsto
      (fun n => b (φ n) i / a (φ n) i.castSucc)
      atTop (nhds (d i)))
    (i : Fin r) :
    Tendsto
      (fun n =>
        MetricCodes.sphericalEntropy (a (φ n) i.castSucc) -
          MetricCodes.sphericalEntropy (b (φ n) i))
      atTop
      (nhds
        (if A i.castSucc = 0 then -Real.logb 2 (d i)
         else MetricCodes.sphericalEntropy ((A i.castSucc)⁻¹ - 1) -
           MetricCodes.sphericalEntropy ((B i)⁻¹ - 1))) := by
  by_cases hzero : A i.castSucc = 0
  · simp only [hzero, ↓reduceIte]
    have ha : Tendsto (fun n => a (φ n) i.castSucc) atTop atTop :=
      tendsto_atTop_of_compactifiedHierarchyCoordinate_zero
        (fun n => (h (φ n)).ambient_nonneg i.castSucc)
        (hzero ▸ hA i.castSucc)
    have hb : Tendsto (fun n => b (φ n) i) atTop atTop :=
      paired_stabilizer_tendsto_atTop_of_ambient h hPhi i ha
    have hpositive : 0 < d i :=
      paired_ratio_limit_pos_of_ambient_tendsto_atTop
        h hPhi i ha (hd i)
    exact tendsto_sphericalEntropy_sub_of_sequence_ratio
      hpositive ha hb (hd i)
  · simp only [hzero, ↓reduceIte]
    have hApos : 0 < A i.castSucc :=
      lt_of_le_of_ne (hAnonneg i.castSucc) (Ne.symm hzero)
    have hBzero : B i ≠ 0 := by
      intro hz
      have hpaired := paired_infinity_iff h hPhi hA hB
        hAnonneg hBnonneg i
      exact hzero (hpaired.mpr hz)
    have hBpos : 0 < B i :=
      lt_of_le_of_ne (hBnonneg i) (Ne.symm hBzero)
    have ha : Tendsto (fun n => a (φ n) i.castSucc)
        atTop (nhds ((A i.castSucc)⁻¹ - 1)) :=
      tendsto_of_compactifiedHierarchyCoordinate_pos hApos (hA i.castSucc)
    have hb : Tendsto (fun n => b (φ n) i)
        atTop (nhds ((B i)⁻¹ - 1)) :=
      tendsto_of_compactifiedHierarchyCoordinate_pos hBpos (hB i)
    exact
      (MetricCodes.Spherical.sphericalEntropy_continuous.continuousAt.tendsto.comp ha).sub
        (MetricCodes.Spherical.sphericalEntropy_continuous.continuousAt.tendsto.comp hb)

theorem tendsto_Phi_of_compactified_paired_ratios
    {r : ℕ}
    {a : ℕ → Fin (r + 1) → ℝ} {b : ℕ → Fin r → ℝ}
    {A : Fin (r + 1) → ℝ} {B d : Fin r → ℝ}
    {φ : ℕ → ℕ} {C : ℝ}
    (h : ∀ n, Interlacing (a n) (b n))
    (hPhi : ∀ n, Phi (a n) (b n) ≤ C)
    (hA : ∀ i, Tendsto
      (fun n => compactifiedHierarchyCoordinate (a (φ n) i))
      atTop (nhds (A i)))
    (hB : ∀ i, Tendsto
      (fun n => compactifiedHierarchyCoordinate (b (φ n) i))
      atTop (nhds (B i)))
    (hAnonneg : ∀ i, 0 ≤ A i)
    (hBnonneg : ∀ i, 0 ≤ B i)
    (hlast : 0 < A (Fin.last r))
    (hd : ∀ i, Tendsto
      (fun n => b (φ n) i / a (φ n) i.castSucc)
      atTop (nhds (d i))) :
    Tendsto (fun n => Phi (a (φ n)) (b (φ n))) atTop
      (nhds
        ((∑ i : Fin r,
            if A i.castSucc = 0 then -Real.logb 2 (d i)
            else MetricCodes.sphericalEntropy ((A i.castSucc)⁻¹ - 1) -
              MetricCodes.sphericalEntropy ((B i)⁻¹ - 1)) +
          MetricCodes.sphericalEntropy ((A (Fin.last r))⁻¹ - 1))) := by
  have hgaps := tendsto_finsetSum Finset.univ fun i _ =>
    tendsto_entropy_gap_of_compactified_paired_ratio
      h hPhi hA hB hAnonneg hBnonneg hd i
  have hterminal : Tendsto (fun n => a (φ n) (Fin.last r))
      atTop (nhds ((A (Fin.last r))⁻¹ - 1)) :=
    tendsto_of_compactifiedHierarchyCoordinate_pos hlast
      (hA (Fin.last r))
  have hentropy :=
    MetricCodes.Spherical.sphericalEntropy_continuous.continuousAt.tendsto.comp
      hterminal
  have htotal := hgaps.add hentropy
  apply htotal.congr'
  exact Filter.Eventually.of_forall fun n =>
    (Phi_eq_sum_entropy_gaps (a (φ n)) (b (φ n))).symm

end

noncomputable section

open scoped BigOperators

def compactifiedEscapingRatioProduct {r k j : ℕ}
    (hkj : k + j = r) (d : Fin r → ℝ) : ℝ :=
  ∏ i : Fin k, d ⟨i.val, by omega⟩

theorem sum_neg_logb_eq_neg_logb_compactifiedEscapingRatioProduct
    {r k j : ℕ} (hkj : k + j = r) (d : Fin r → ℝ)
    (hd : ∀ i : Fin r, i.val < k → 0 < d i) :
    (∑ i : Fin k, -Real.logb 2 (d ⟨i.val, by omega⟩)) =
      -Real.logb 2 (compactifiedEscapingRatioProduct hkj d) := by
  rw [Finset.sum_neg_distrib, compactifiedEscapingRatioProduct,
    Real.logb_prod]
  intro i _
  exact (hd ⟨i.val, by omega⟩ i.isLt).ne'

theorem forward_entropy_sum_eq_Phi_suffix_sub_logb_escaping_product
    {r k j : ℕ} (hkj : k + j = r)
    (A : Fin (r + 1) → ℝ) (B d : Fin r → ℝ)
    (hzero : ∀ i : Fin r, A i.castSucc = 0 ↔ i.val < k)
    (hd : ∀ i : Fin r, i.val < k → 0 < d i) :
    (∑ i : Fin r,
      if A i.castSucc = 0 then -Real.logb 2 (d i)
      else MetricCodes.sphericalEntropy ((A i.castSucc)⁻¹ - 1) -
        MetricCodes.sphericalEntropy ((B i)⁻¹ - 1)) +
      MetricCodes.sphericalEntropy ((A (Fin.last r))⁻¹ - 1) =
        Phi (fun i => (compactifiedAmbientSuffix hkj A i)⁻¹ - 1)
          (fun i => (compactifiedStabilizerSuffix hkj B i)⁻¹ - 1) -
          Real.logb 2 (compactifiedEscapingRatioProduct hkj d) := by
  classical
  subst r
  have hkj : k + j = k + j := rfl
  rw [Fin.sum_univ_add]
  have hprefix :
      (∑ i : Fin k,
        if A (i.castAdd j).castSucc = 0
        then -Real.logb 2 (d (i.castAdd j))
        else MetricCodes.sphericalEntropy
          ((A (i.castAdd j).castSucc)⁻¹ - 1) -
          MetricCodes.sphericalEntropy ((B (i.castAdd j))⁻¹ - 1)) =
        -Real.logb 2 (compactifiedEscapingRatioProduct hkj d) := by
    rw [← sum_neg_logb_eq_neg_logb_compactifiedEscapingRatioProduct
      hkj d hd]
    apply Finset.sum_congr rfl
    intro i _
    have hi : (i.castAdd j).val < k := i.isLt
    rw [if_pos ((hzero (i.castAdd j)).mpr hi)]
    congr 2
  have hsuffix :
      (∑ i : Fin j,
        if A (i.natAdd k).castSucc = 0
        then -Real.logb 2 (d (i.natAdd k))
        else MetricCodes.sphericalEntropy
          ((A (i.natAdd k).castSucc)⁻¹ - 1) -
          MetricCodes.sphericalEntropy ((B (i.natAdd k))⁻¹ - 1)) =
        ∑ i : Fin j,
          (MetricCodes.sphericalEntropy
            ((compactifiedAmbientSuffix hkj A i.castSucc)⁻¹ - 1) -
            MetricCodes.sphericalEntropy
              ((compactifiedStabilizerSuffix hkj B i)⁻¹ - 1)) := by
    apply Finset.sum_congr rfl
    intro i _
    have hi : ¬ (i.natAdd k).val < k := by
      simp only [Fin.val_natAdd]
      omega
    rw [if_neg (mt (hzero (i.natAdd k)).mp hi)]
    congr 2
  rw [hprefix, hsuffix,
    Phi_eq_sum_entropy_gaps
      (fun i => (compactifiedAmbientSuffix hkj A i)⁻¹ - 1)
      (fun i => (compactifiedStabilizerSuffix hkj B i)⁻¹ - 1)]
  have hterminal :
      compactifiedAmbientSuffix hkj A (Fin.last j) =
        A (Fin.last (k + j)) := by
    unfold compactifiedAmbientSuffix
    congr 1
  rw [hterminal]
  ring

end

noncomputable section

open Filter Topology
open scoped BigOperators Topology

theorem compactifiedEscapingRatioProduct_eq_filtered
    {r k j : ℕ} (hkj : k + j = r) (d : Fin r → ℝ) :
    compactifiedEscapingRatioProduct hkj d =
      ∏ i ∈ Finset.univ.filter (fun i : Fin r => i.val < k), d i := by
  classical
  subst r
  unfold compactifiedEscapingRatioProduct
  apply Finset.prod_bij
    (fun i _ => (i.castAdd j : Fin (k + j)))
  · intro i _
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩
  · intro i₁ _ i₂ _ heq
    apply Fin.ext
    simpa using congrArg (fun z : Fin (k + j) => z.val) heq
  · intro i hi
    have hik : i.val < k := (Finset.mem_filter.mp hi).2
    refine ⟨⟨i.val, hik⟩, Finset.mem_univ _, ?_⟩
    exact Fin.ext rfl
  · intro i _
    rfl

theorem compactified_entropy_sum_eq_residual_sub_logb
    {r k j q : ℕ} (hkj : k + j = r)
    (A : Fin (r + 1) → ℝ) (B d : Fin r → ℝ)
    (a₀ : Fin (q + 1) → ℝ) (b₀ : Fin q → ℝ) (c : ℝ)
    (hzero : ∀ i : Fin r, A i.castSucc = 0 ↔ i.val < k)
    (hd : ∀ i : Fin r, i.val < k → 0 < d i)
    (hresidualPhi :
      Phi a₀ b₀ =
        Phi (fun i => (compactifiedAmbientSuffix hkj A i)⁻¹ - 1)
          (fun i => (compactifiedStabilizerSuffix hkj B i)⁻¹ - 1))
    (hc : c = ∏ i ∈ Finset.univ.filter
      (fun i : Fin r => i.val < k), d i) :
    (∑ i : Fin r,
      if A i.castSucc = 0 then -Real.logb 2 (d i)
      else MetricCodes.sphericalEntropy ((A i.castSucc)⁻¹ - 1) -
        MetricCodes.sphericalEntropy ((B i)⁻¹ - 1)) +
      MetricCodes.sphericalEntropy ((A (Fin.last r))⁻¹ - 1) =
        Phi a₀ b₀ - Real.logb 2 c := by
  rw [forward_entropy_sum_eq_Phi_suffix_sub_logb_escaping_product
    hkj A B d hzero hd]
  rw [← hresidualPhi, compactifiedEscapingRatioProduct_eq_filtered hkj d,
    ← hc]

theorem compactified_entropy_limit_eq_residual_sub_logb
    {r k j q : ℕ} (hkj : k + j = r)
    {a : ℕ → Fin (r + 1) → ℝ} {b : ℕ → Fin r → ℝ}
    {A : Fin (r + 1) → ℝ} {B d : Fin r → ℝ}
    {φ : ℕ → ℕ} {C L c : ℝ}
    (a₀ : Fin (q + 1) → ℝ) (b₀ : Fin q → ℝ)
    (hinter : ∀ n, Interlacing (a n) (b n))
    (hPhi : ∀ n, Phi (a n) (b n) ≤ C)
    (hA : ∀ i, Tendsto
      (fun n => compactifiedHierarchyCoordinate (a (φ n) i))
      atTop (nhds (A i)))
    (hB : ∀ i, Tendsto
      (fun n => compactifiedHierarchyCoordinate (b (φ n) i))
      atTop (nhds (B i)))
    (hAnonneg : ∀ i, 0 ≤ A i)
    (hBnonneg : ∀ i, 0 ≤ B i)
    (hlast : 0 < A (Fin.last r))
    (hratio : ∀ i, Tendsto
      (fun n => b (φ n) i / a (φ n) i.castSucc)
      atTop (nhds (d i)))
    (hzero : ∀ i : Fin r, A i.castSucc = 0 ↔ i.val < k)
    (hd : ∀ i : Fin r, i.val < k → 0 < d i)
    (hlimit : Tendsto (fun n => Phi (a (φ n)) (b (φ n)))
      atTop (nhds L))
    (hresidualPhi :
      Phi a₀ b₀ =
        Phi (fun i => (compactifiedAmbientSuffix hkj A i)⁻¹ - 1)
          (fun i => (compactifiedStabilizerSuffix hkj B i)⁻¹ - 1))
    (hc : c = ∏ i ∈ Finset.univ.filter
      (fun i : Fin r => i.val < k), d i) :
    L = Phi a₀ b₀ - Real.logb 2 c := by
  have hforward := tendsto_Phi_of_compactified_paired_ratios
    hinter hPhi hA hB hAnonneg hBnonneg hlast hratio
  have hvalue := tendsto_nhds_unique hlimit hforward
  exact hvalue.trans
    (compactified_entropy_sum_eq_residual_sub_logb hkj A B d
      a₀ b₀ c hzero hd hresidualPhi hc)

theorem exists_forward_residual_entropy_of_closure_sequence
    {r : ℕ} {s R : ℝ}
    (u : ℕ → ℝ)
    (a : ℕ → Fin (r + 1) → ℝ)
    (b : ℕ → Fin r → ℝ)
    (hu : Tendsto u atTop (nhds s))
    (hinter : ∀ n, Interlacing (a n) (b n))
    (hgap : ∀ n, u n < 2 * Gamma (a n) (b n))
    (hPhi : ∀ n, Phi (a n) (b n) ≤ R + 1 / ((n : ℝ) + 1)) :
    ∃ (L : ℝ) (A : Fin (r + 1) → ℝ) (B : Fin r → ℝ)
      (d : Fin r → ℝ) (φ : ℕ → ℕ)
      (k j : ℕ) (hkj : k + j = r)
      (q : ℕ) (a₀ : Fin (q + 1) → ℝ) (b₀ : Fin q → ℝ)
      (c : ℝ),
      StrictMono φ ∧
      0 ≤ L ∧ L ≤ R ∧
      (∀ i, A i ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ i, B i ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ i, Tendsto
        (fun n => compactifiedHierarchyCoordinate (a (φ n) i))
        atTop (nhds (A i))) ∧
      (∀ i, Tendsto
        (fun n => compactifiedHierarchyCoordinate (b (φ n) i))
        atTop (nhds (B i))) ∧
      Tendsto (fun n => u (φ n)) atTop (nhds s) ∧
      (∀ n, u (φ n) < 2 * Gamma (a (φ n)) (b (φ n))) ∧
      Tendsto (fun n => Phi (a (φ n)) (b (φ n))) atTop (nhds L) ∧
      (∀ i, d i ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ i, Tendsto
        (fun n => b (φ n) i / a (φ n) i.castSucc)
        atTop (nhds (d i))) ∧
      (∀ i : Fin r, A i.castSucc = 0 ↔ B i = 0) ∧
      (∀ i : Fin r, A i.castSucc = 0 →
        0 < d i ∧
        Tendsto
          (fun n => quadraticCoordinate (b (φ n) i) /
            quadraticCoordinate (a (φ n) i.castSucc))
          atTop (nhds (d i ^ 2))) ∧
      q ≤ j ∧ Interlacing a₀ b₀ ∧
      (∀ i : Fin r, i.val < k → A i.castSucc = 0 ∧ B i = 0) ∧
      (∀ i : Fin r, A i.castSucc = 0 ↔ i.val < k) ∧
      (∀ i, compactifiedAmbientSuffix hkj A i ∈ Set.Ioc (0 : ℝ) 1) ∧
      (∀ i, compactifiedStabilizerSuffix hkj B i ∈ Set.Ioc (0 : ℝ) 1) ∧
      (∀ i : Fin j,
        compactifiedAmbientSuffix hkj A i.castSucc ≤
          compactifiedStabilizerSuffix hkj B i ∧
        compactifiedStabilizerSuffix hkj B i ≤
          compactifiedAmbientSuffix hkj A i.succ) ∧
      Phi a₀ b₀ =
        Phi (fun i => (compactifiedAmbientSuffix hkj A i)⁻¹ - 1)
          (fun i => (compactifiedStabilizerSuffix hkj B i)⁻¹ - 1) ∧
      (∀ t : ℝ, 0 < t →
        hierarchyStieltjesRatio
          (fun i => (compactifiedAmbientSuffix hkj A i)⁻¹ - 1)
          (fun i => (compactifiedStabilizerSuffix hkj B i)⁻¹ - 1) t =
            hierarchyStieltjesRatio a₀ b₀ t) ∧
      c = ∏ i ∈ Finset.univ.filter (fun i : Fin r => i.val < k), d i ∧
      0 < c ∧ c ≤ 1 ∧ (c < 1 → q < r) ∧
      L = Phi a₀ b₀ - Real.logb 2 c := by
  obtain ⟨L, A, B, d, φ, k, j, hkj, q, a₀, b₀, c,
      hφ, hLnonneg, hLR, hA, hB, hAlim, hBlim, hulim, hgaplim,
      hLlim, hd, hratio, hpaired, hescape, hq, hresidual,
      hprefix, hzero, hpositiveA, hpositiveB, hweakSuffix,
      hresidualPhi, hstieltjes, hc, hcpos, hcle, hdrop⟩ :=
    exists_compactified_residual_of_closure_sequence
      u a b hu hinter hgap hPhi
  have hbound : ∀ n, Phi (a n) (b n) ≤ R + 1 := by
    intro n
    refine (hPhi n).trans ?_
    have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
    have hden : 0 < (n : ℝ) + 1 := by linarith
    have hfrac : 1 / ((n : ℝ) + 1) ≤ (1 : ℝ) :=
      (div_le_one hden).2 (by linarith)
    linarith
  have hlast : 0 < A (Fin.last r) := by
    have h := (hpositiveA (Fin.last j)).1
    have hindex :
        compactifiedAmbientSuffix hkj A (Fin.last j) = A (Fin.last r) := by
      unfold compactifiedAmbientSuffix
      congr 1
      apply Fin.ext
      simp only [Fin.val_last]
      exact hkj
    rw [hindex] at h
    exact h
  have hdprefix : ∀ i : Fin r, i.val < k → 0 < d i := by
    intro i hi
    exact (hescape i ((hzero i).mpr hi)).1
  have hentropy : L = Phi a₀ b₀ - Real.logb 2 c :=
    compactified_entropy_limit_eq_residual_sub_logb hkj a₀ b₀
      hinter hbound hAlim hBlim (fun i => (hA i).1)
      (fun i => (hB i).1) hlast hratio hzero hdprefix
      hLlim hresidualPhi hc
  exact ⟨L, A, B, d, φ, k, j, hkj, q, a₀, b₀, c,
    hφ, hLnonneg, hLR, hA, hB, hAlim, hBlim, hulim, hgaplim,
    hLlim, hd, hratio, hpaired, hescape, hq, hresidual,
    hprefix, hzero, hpositiveA, hpositiveB, hweakSuffix,
    hresidualPhi, hstieltjes, hc, hcpos, hcle, hdrop, hentropy⟩

end

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 3000000

open Filter Topology
open scoped BigOperators Topology

theorem quadratic_residue_ratio_eq_normalized
    (x u v : ℝ) (hu : u ≠ 0) :
    (x - quadraticCoordinate v) / (x - quadraticCoordinate u) =
      (x * (u⁻¹) ^ 2 - (v / u) ^ 2 - (v / u) * u⁻¹) /
        (x * (u⁻¹) ^ 2 - 1 - u⁻¹) := by
  unfold quadraticCoordinate
  field_simp [hu]
  ring

theorem tendsto_quadratic_residue_ratio_of_degree_ratio
    {u v : ℕ → ℝ} {d : ℝ}
    (hu : Tendsto u atTop atTop)
    (hd : Tendsto (fun k => v k / u k) atTop (𝓝 d))
    (x : ℝ) :
    Tendsto
      (fun k =>
        (x - quadraticCoordinate (v k)) /
          (x - quadraticCoordinate (u k)))
      atTop (𝓝 (d ^ 2)) := by
  have hinv : Tendsto (fun k => (u k)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hu
  have hnum : Tendsto
      (fun k => x * ((u k)⁻¹) ^ 2 - (v k / u k) ^ 2 -
        (v k / u k) * (u k)⁻¹)
      atTop (𝓝 (-d ^ 2)) := by
    convert ((tendsto_const_nhds.mul (hinv.pow 2)).sub
      (hd.pow 2)).sub (hd.mul hinv) using 1 <;> norm_num
  have hden : Tendsto
      (fun k => x * ((u k)⁻¹) ^ 2 - 1 - (u k)⁻¹)
      atTop (𝓝 (-1)) := by
    convert ((tendsto_const_nhds.mul (hinv.pow 2)).sub
      tendsto_const_nhds).sub hinv using 1 <;> norm_num
  have hlimit := hnum.div hden (by norm_num : (-1 : ℝ) ≠ 0)
  have hvalue : -d ^ 2 / (-1 : ℝ) = d ^ 2 := by ring
  rw [hvalue] at hlimit
  apply hlimit.congr'
  filter_upwards [hu.eventually (eventually_gt_atTop (0 : ℝ))]
    with k hk
  exact (quadratic_residue_ratio_eq_normalized x (u k) (v k) hk.ne').symm

end

noncomputable section

open Filter MeasureTheory ProbabilityTheory Topology
open scoped BigOperators Topology

private abbrev compactificationArcsineMeasure_metriccodes2_275785c2 : Measure ℝ :=
  (betaMeasure (1 / 2 : ℝ) (1 / 2 : ℝ)).map (fun t : ℝ => t / 4)

theorem tendsto_one_sub_two_mul_Gamma_of_stieltjesPhaseProduct
    {r j : ℕ}
    (a : ℕ → Fin (r + 1) → ℝ) (b : ℕ → Fin r → ℝ)
    (A : Fin (j + 1) → ℝ) (B : Fin j → ℝ)
    (h : ∀ n, Interlacing (a n) (b n))
    (hAB : Interlacing A B) (c : ℝ)
    (hproduct : ∀ t : ℝ, 0 < t →
      Tendsto (fun n => stieltjesPhaseProduct (a n) (b n) t)
        atTop (𝓝 (c * stieltjesPhaseProduct A B t))) :
    Tendsto (fun n => 1 - 2 * Gamma (a n) (b n))
      atTop (𝓝 (c * (1 - 2 * Gamma A B))) := by
  have hdom :
      Tendsto
        (fun n => ∫ t : ℝ,
          stieltjesPhaseProduct (a n) (b n) t ∂compactificationArcsineMeasure_metriccodes2_275785c2)
        atTop
        (𝓝 (∫ t : ℝ,
          c * stieltjesPhaseProduct A B t ∂compactificationArcsineMeasure_metriccodes2_275785c2)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ : ℝ => (1 : ℝ))
    · intro n
      apply Measurable.aestronglyMeasurable
      unfold stieltjesPhaseProduct
      fun_prop
    · exact integrable_const (1 : ℝ)
    · intro n
      filter_upwards [ArcsineTransform.betaMap_half_half_ae_pos] with t ht
      rw [Real.norm_eq_abs,
        abs_of_pos (stieltjesPhaseProduct_pos (h n) ht)]
      exact stieltjesPhaseProduct_le_one (h n) ht
    · filter_upwards [ArcsineTransform.betaMap_half_half_ae_pos] with t ht
      exact hproduct t ht
  have hnormalizer {q : ℕ}
      (x : Fin (q + 1) → ℝ) (y : Fin q → ℝ)
      (hxy : Interlacing x y) :
      (∫ t : ℝ, stieltjesPhaseProduct x y t ∂compactificationArcsineMeasure_metriccodes2_275785c2) =
        1 - 2 * Gamma x y := by
    calc
      (∫ t : ℝ,
          stieltjesPhaseProduct x y t ∂compactificationArcsineMeasure_metriccodes2_275785c2) =
        ∫ t : ℝ,
          Real.exp (-stieltjesPhase x y t) ∂compactificationArcsineMeasure_metriccodes2_275785c2 := by
            apply integral_congr_ae
            filter_upwards [ArcsineTransform.betaMap_half_half_ae_pos]
              with t ht
            exact (exp_neg_stieltjesPhase_eq_product hxy ht).symm
      _ = 1 - 2 * Gamma x y := by
        apply integral_exp_neg_stieltjesPhase_eq_one_sub_two_Gamma hxy
          compactificationArcsineMeasure_metriccodes2_275785c2
          ArcsineTransform.betaMap_half_half_ae_pos
        intro i
        rw [ArcsineTransform.arcsine_integral_self_div_add
          (hxy.ambient_quadratic_nonneg i),
          quadratic_spectralAtom_identity (hxy.ambient_nonneg i)]
  have htarget :
      (∫ t : ℝ,
        c * stieltjesPhaseProduct A B t ∂compactificationArcsineMeasure_metriccodes2_275785c2) =
        c * (1 - 2 * Gamma A B) := by
    rw [integral_const_mul, hnormalizer A B hAB]
  simpa only [hnormalizer (a _) (b _) (h _), htarget] using hdom

theorem tendsto_Gamma_of_stieltjesPhaseProduct
    {r j : ℕ}
    (a : ℕ → Fin (r + 1) → ℝ) (b : ℕ → Fin r → ℝ)
    (A : Fin (j + 1) → ℝ) (B : Fin j → ℝ)
    (h : ∀ n, Interlacing (a n) (b n))
    (hAB : Interlacing A B) (c : ℝ)
    (hproduct : ∀ t : ℝ, 0 < t →
      Tendsto (fun n => stieltjesPhaseProduct (a n) (b n) t)
        atTop (𝓝 (c * stieltjesPhaseProduct A B t))) :
    Tendsto (fun n => Gamma (a n) (b n))
      atTop (𝓝 ((1 - c) / 2 + c * Gamma A B)) := by
  have hlimit :=
    tendsto_one_sub_two_mul_Gamma_of_stieltjesPhaseProduct
      a b A B h hAB c hproduct
  have hrecover := ((tendsto_const_nhds
    (x := (1 : ℝ))).sub hlimit).div_const 2
  convert hrecover using 1
  · ext n
    ring
  · ring_nf

end

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 4000000

open Filter Topology
open scoped BigOperators Topology

theorem hierarchyStieltjesRatio_append {k r : ℕ}
    (u v : Fin k → ℝ)
    (a : Fin (r + 1) → ℝ) (b : Fin r → ℝ) (t : ℝ) :
    hierarchyStieltjesRatio
        (Fin.append (m := k) (n := r + 1) u a)
        (Fin.append (m := k) (n := r) v b) t =
      (∏ p : Fin k,
        (t + quadraticCoordinate (v p)) /
          (t + quadraticCoordinate (u p))) *
        hierarchyStieltjesRatio a b t := by
  unfold hierarchyStieltjesRatio
  change
    ((∏ p : Fin (k + r), _) /
      (∏ p : Fin (k + (r + 1)), _)) = _
  rw [Fin.prod_univ_add (a := k) (b := r),
    Fin.prod_univ_add (a := k) (b := r + 1)]
  simp only [Fin.append_left, Fin.append_right]
  rw [Finset.prod_div_distrib]
  simp [div_eq_mul_inv, mul_inv_rev]
  ring

theorem tendsto_quadraticCoordinate_of_tendsto
    {u : ℕ → ℝ} {x : ℝ}
    (hu : Tendsto u atTop (𝓝 x)) :
    Tendsto (fun n => quadraticCoordinate (u n))
      atTop (𝓝 (quadraticCoordinate x)) := by
  unfold quadraticCoordinate
  exact hu.mul ((tendsto_const_nhds (x := (1 : ℝ))).add hu)

theorem tendsto_stieltjes_pair_factor_of_degree_ratio
    {u v : ℕ → ℝ} {d : ℝ}
    (hu : Tendsto u atTop atTop)
    (hd : Tendsto (fun n => v n / u n) atTop (𝓝 d))
    (t : ℝ) :
    Tendsto
      (fun n =>
        (t + quadraticCoordinate (v n)) /
          (t + quadraticCoordinate (u n)))
      atTop (𝓝 (d ^ 2)) := by
  have hlimit :=
    tendsto_quadratic_residue_ratio_of_degree_ratio hu hd (-t)
  apply hlimit.congr'
  filter_upwards [] with n
  rw [show -t - quadraticCoordinate (v n) =
      -(t + quadraticCoordinate (v n)) by ring,
    show -t - quadraticCoordinate (u n) =
      -(t + quadraticCoordinate (u n)) by ring]
  exact neg_div_neg_eq _ _

theorem tendsto_hierarchyStieltjesRatio_of_coordinatewise
    {r : ℕ}
    {a : ℕ → Fin (r + 1) → ℝ} {b : ℕ → Fin r → ℝ}
    {A : Fin (r + 1) → ℝ} {B : Fin r → ℝ}
    (ha : ∀ i, Tendsto (fun n => a n i) atTop (𝓝 (A i)))
    (hb : ∀ i, Tendsto (fun n => b n i) atTop (𝓝 (B i)))
    (hA : ∀ i, 0 ≤ A i)
    {t : ℝ} (ht : 0 < t) :
    Tendsto (fun n => hierarchyStieltjesRatio (a n) (b n) t)
      atTop (𝓝 (hierarchyStieltjesRatio A B t)) := by
  have hnum :
      Tendsto (fun n =>
        ∏ i : Fin r, (t + quadraticCoordinate (b n i)))
        atTop (𝓝 (∏ i : Fin r, (t + quadraticCoordinate (B i)))) := by
    apply tendsto_finsetProd Finset.univ
    intro i _
    exact (tendsto_const_nhds (x := t)).add
      (tendsto_quadraticCoordinate_of_tendsto (hb i))
  have hden :
      Tendsto (fun n =>
        ∏ i : Fin (r + 1), (t + quadraticCoordinate (a n i)))
        atTop (𝓝 (∏ i : Fin (r + 1), (t + quadraticCoordinate (A i)))) := by
    apply tendsto_finsetProd Finset.univ
    intro i _
    exact (tendsto_const_nhds (x := t)).add
      (tendsto_quadraticCoordinate_of_tendsto (ha i))
  have hnonzero :
      (∏ i : Fin (r + 1), (t + quadraticCoordinate (A i))) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro i _
    have hq : 0 ≤ quadraticCoordinate (A i) := by
      unfold quadraticCoordinate
      exact mul_nonneg (hA i) (by linarith [hA i])
    linarith
  exact hnum.div hden hnonzero

theorem tendsto_hierarchyStieltjesRatio_append_of_escaping
    {k r : ℕ}
    {u v : ℕ → Fin k → ℝ}
    {a : ℕ → Fin (r + 1) → ℝ} {b : ℕ → Fin r → ℝ}
    {A : Fin (r + 1) → ℝ} {B : Fin r → ℝ}
    {d : Fin k → ℝ}
    (hu : ∀ i, Tendsto (fun n => u n i) atTop atTop)
    (hd : ∀ i, Tendsto (fun n => v n i / u n i) atTop (𝓝 (d i)))
    (ha : ∀ i, Tendsto (fun n => a n i) atTop (𝓝 (A i)))
    (hb : ∀ i, Tendsto (fun n => b n i) atTop (𝓝 (B i)))
    (hA : ∀ i, 0 ≤ A i)
    {t : ℝ} (ht : 0 < t) :
    Tendsto
      (fun n => hierarchyStieltjesRatio
        (Fin.append (m := k) (n := r + 1) (u n) (a n))
        (Fin.append (m := k) (n := r) (v n) (b n)) t)
      atTop
      (𝓝 ((∏ i : Fin k, d i ^ 2) * hierarchyStieltjesRatio A B t)) := by
  have hprefix :
      Tendsto (fun n =>
        ∏ i : Fin k,
          (t + quadraticCoordinate (v n i)) /
            (t + quadraticCoordinate (u n i)))
        atTop (𝓝 (∏ i : Fin k, d i ^ 2)) := by
    apply tendsto_finsetProd Finset.univ
    intro i _
    exact tendsto_stieltjes_pair_factor_of_degree_ratio (hu i) (hd i) t
  have htail :=
    tendsto_hierarchyStieltjesRatio_of_coordinatewise ha hb hA ht
  have hproduct := hprefix.mul htail
  apply hproduct.congr'
  filter_upwards [] with n
  exact (hierarchyStieltjesRatio_append (u n) (v n) (a n) (b n) t).symm

theorem stieltjesPhaseProduct_eq_mul_hierarchyStieltjesRatio
    {r : ℕ}
    (a : Fin (r + 1) → ℝ) (b : Fin r → ℝ) (t : ℝ) :
    stieltjesPhaseProduct a b t =
      t * hierarchyStieltjesRatio a b t := by
  unfold stieltjesPhaseProduct hierarchyStieltjesRatio
  ring

theorem tendsto_stieltjesPhaseProduct_append_of_escaping
    {k r : ℕ}
    {u v : ℕ → Fin k → ℝ}
    {a : ℕ → Fin (r + 1) → ℝ} {b : ℕ → Fin r → ℝ}
    {A : Fin (r + 1) → ℝ} {B : Fin r → ℝ}
    {d : Fin k → ℝ}
    (hu : ∀ i, Tendsto (fun n => u n i) atTop atTop)
    (hd : ∀ i, Tendsto (fun n => v n i / u n i) atTop (𝓝 (d i)))
    (ha : ∀ i, Tendsto (fun n => a n i) atTop (𝓝 (A i)))
    (hb : ∀ i, Tendsto (fun n => b n i) atTop (𝓝 (B i)))
    (hA : ∀ i, 0 ≤ A i)
    {t : ℝ} (ht : 0 < t) :
    Tendsto
      (fun n => stieltjesPhaseProduct
        (Fin.append (m := k) (n := r + 1) (u n) (a n))
        (Fin.append (m := k) (n := r) (v n) (b n)) t)
      atTop
      (𝓝 ((∏ i : Fin k, d i ^ 2) * stieltjesPhaseProduct A B t)) := by
  have hratio := tendsto_hierarchyStieltjesRatio_append_of_escaping
    hu hd ha hb hA ht
  have hlimit := (tendsto_const_nhds (x := t)).mul hratio
  convert hlimit using 1
  · ext n
    rw [stieltjesPhaseProduct_eq_mul_hierarchyStieltjesRatio]
  · rw [stieltjesPhaseProduct_eq_mul_hierarchyStieltjesRatio]
    ring_nf

theorem append_ambient_prefix_suffix {k r : ℕ}
    (a : Fin (k + r + 1) → ℝ) :
    Fin.append (m := k) (n := r + 1)
        (fun i : Fin k => a (i.castAdd (r + 1)))
        (fun i : Fin (r + 1) => a (i.natAdd k)) = a := by
  funext i
  refine Fin.addCases (m := k) (n := r + 1) ?_ ?_ i
  · intro p
    simp
  · intro p
    simp

theorem append_stabilizer_prefix_suffix {k r : ℕ}
    (b : Fin (k + r) → ℝ) :
    Fin.append (m := k) (n := r)
        (fun i : Fin k => b (i.castAdd r))
        (fun i : Fin r => b (i.natAdd k)) = b := by
  funext i
  refine Fin.addCases (m := k) (n := r) ?_ ?_ i
  · intro p
    simp
  · intro p
    simp

theorem tendsto_stieltjesPhaseProduct_of_escaping_prefix
    {k r : ℕ}
    (a : ℕ → Fin (k + r + 1) → ℝ)
    (b : ℕ → Fin (k + r) → ℝ)
    (A : Fin (r + 1) → ℝ) (B : Fin r → ℝ)
    (d : Fin k → ℝ)
    (hu : ∀ i : Fin k,
      Tendsto (fun n => a n (i.castAdd (r + 1))) atTop atTop)
    (hd : ∀ i : Fin k,
      Tendsto (fun n =>
        b n (i.castAdd r) / a n (i.castAdd (r + 1)))
        atTop (𝓝 (d i)))
    (ha : ∀ i : Fin (r + 1),
      Tendsto (fun n => a n (i.natAdd k)) atTop (𝓝 (A i)))
    (hb : ∀ i : Fin r,
      Tendsto (fun n => b n (i.natAdd k)) atTop (𝓝 (B i)))
    (hA : ∀ i, 0 ≤ A i)
    {t : ℝ} (ht : 0 < t) :
    Tendsto (fun n => stieltjesPhaseProduct (a n) (b n) t)
      atTop (𝓝 ((∏ i : Fin k, d i ^ 2) * stieltjesPhaseProduct A B t)) := by
  have hlimit := tendsto_stieltjesPhaseProduct_append_of_escaping
    (u := fun n i => a n (i.castAdd (r + 1)))
    (v := fun n i => b n (i.castAdd r))
    (a := fun n i => a n (i.natAdd k))
    (b := fun n i => b n (i.natAdd k))
    hu hd ha hb hA ht
  apply hlimit.congr'
  filter_upwards [] with n
  rw [append_ambient_prefix_suffix, append_stabilizer_prefix_suffix]

theorem tendsto_stieltjesPhaseProduct_of_escaping_prefix_strict_residual
    {k r q : ℕ}
    (a : ℕ → Fin (k + r + 1) → ℝ)
    (b : ℕ → Fin (k + r) → ℝ)
    (A : Fin (r + 1) → ℝ) (B : Fin r → ℝ)
    (A' : Fin (q + 1) → ℝ) (B' : Fin q → ℝ)
    (d : Fin k → ℝ)
    (hu : ∀ i : Fin k,
      Tendsto (fun n => a n (i.castAdd (r + 1))) atTop atTop)
    (hd : ∀ i : Fin k,
      Tendsto (fun n =>
        b n (i.castAdd r) / a n (i.castAdd (r + 1)))
        atTop (𝓝 (d i)))
    (ha : ∀ i : Fin (r + 1),
      Tendsto (fun n => a n (i.natAdd k)) atTop (𝓝 (A i)))
    (hb : ∀ i : Fin r,
      Tendsto (fun n => b n (i.natAdd k)) atTop (𝓝 (B i)))
    (hA : ∀ i, 0 ≤ A i)
    (hratio : ∀ t : ℝ, 0 < t →
      hierarchyStieltjesRatio A B t = hierarchyStieltjesRatio A' B' t)
    {t : ℝ} (ht : 0 < t) :
    Tendsto (fun n => stieltjesPhaseProduct (a n) (b n) t)
      atTop (𝓝 ((∏ i : Fin k, d i ^ 2) * stieltjesPhaseProduct A' B' t)) := by
  have hlimit := tendsto_stieltjesPhaseProduct_of_escaping_prefix
    a b A B d hu hd ha hb hA ht
  convert hlimit using 1
  rw [stieltjesPhaseProduct_eq_mul_hierarchyStieltjesRatio,
    stieltjesPhaseProduct_eq_mul_hierarchyStieltjesRatio,
    hratio t ht]

theorem tendsto_stieltjesPhaseProduct_of_compactified_prefix
    {k r q : ℕ}
    (a : ℕ → Fin (k + r + 1) → ℝ)
    (b : ℕ → Fin (k + r) → ℝ)
    (A : Fin (k + r + 1) → ℝ)
    (B d : Fin (k + r) → ℝ)
    (A' : Fin (q + 1) → ℝ) (B' : Fin q → ℝ)
    (h : ∀ n, Interlacing (a n) (b n))
    (hA : ∀ i, A i ∈ Set.Icc (0 : ℝ) 1)
    (ha : ∀ i,
      Tendsto (fun n => compactifiedHierarchyCoordinate (a n i))
        atTop (𝓝 (A i)))
    (hb : ∀ i,
      Tendsto (fun n => compactifiedHierarchyCoordinate (b n i))
        atTop (𝓝 (B i)))
    (hd : ∀ i,
      Tendsto (fun n => b n i / a n i.castSucc)
        atTop (𝓝 (d i)))
    (hzero : ∀ i : Fin k, A (i.castAdd (r + 1)) = 0)
    (hpositiveA : ∀ i : Fin (r + 1), 0 < A (i.natAdd k))
    (hpositiveB : ∀ i : Fin r, 0 < B (i.natAdd k))
    (hratio : ∀ t : ℝ, 0 < t →
      hierarchyStieltjesRatio
          (fun i : Fin (r + 1) => (A (i.natAdd k))⁻¹ - 1)
          (fun i : Fin r => (B (i.natAdd k))⁻¹ - 1) t =
        hierarchyStieltjesRatio A' B' t)
    {t : ℝ} (ht : 0 < t) :
    Tendsto (fun n => stieltjesPhaseProduct (a n) (b n) t)
      atTop
      (𝓝 ((∏ i : Fin k, d (i.castAdd r) ^ 2) *
        stieltjesPhaseProduct A' B' t)) := by
  apply tendsto_stieltjesPhaseProduct_of_escaping_prefix_strict_residual
    a b
    (fun i : Fin (r + 1) => (A (i.natAdd k))⁻¹ - 1)
    (fun i : Fin r => (B (i.natAdd k))⁻¹ - 1)
    A' B' (fun i : Fin k => d (i.castAdd r))
    (t := t)
  · intro i
    apply tendsto_atTop_of_compactifiedHierarchyCoordinate_zero
      (fun n => (h n).ambient_nonneg (i.castAdd (r + 1)))
    simpa [hzero i] using ha (i.castAdd (r + 1))
  · intro i
    have hindex : (i.castAdd r).castSucc = i.castAdd (r + 1) := by
      apply Fin.ext
      simp
    simpa [hindex] using hd (i.castAdd r)
  · intro i
    exact tendsto_of_compactifiedHierarchyCoordinate_pos
      (hpositiveA i) (ha (i.natAdd k))
  · intro i
    exact tendsto_of_compactifiedHierarchyCoordinate_pos
      (hpositiveB i) (hb (i.natAdd k))
  · intro i
    exact compactifiedHierarchyCoordinate_recovered_nonneg
      (hpositiveA i) (hA (i.natAdd k)).2
  · exact hratio
  · exact ht

theorem tendsto_stieltjesPhaseProduct_of_compactified_suffix
    {R k j q : ℕ} (hkj : k + j = R)
    (a : ℕ → Fin (R + 1) → ℝ)
    (b : ℕ → Fin R → ℝ)
    (A : Fin (R + 1) → ℝ)
    (B d : Fin R → ℝ)
    (A' : Fin (q + 1) → ℝ) (B' : Fin q → ℝ)
    (h : ∀ n, Interlacing (a n) (b n))
    (hA : ∀ i, A i ∈ Set.Icc (0 : ℝ) 1)
    (ha : ∀ i,
      Tendsto (fun n => compactifiedHierarchyCoordinate (a n i))
        atTop (𝓝 (A i)))
    (hb : ∀ i,
      Tendsto (fun n => compactifiedHierarchyCoordinate (b n i))
        atTop (𝓝 (B i)))
    (hd : ∀ i,
      Tendsto (fun n => b n i / a n i.castSucc)
        atTop (𝓝 (d i)))
    (hzero : ∀ i : Fin R, i.val < k → A i.castSucc = 0)
    (hpositiveA : ∀ i,
      0 < compactifiedAmbientSuffix hkj A i)
    (hpositiveB : ∀ i,
      0 < compactifiedStabilizerSuffix hkj B i)
    (hratio : ∀ t : ℝ, 0 < t →
      hierarchyStieltjesRatio
          (fun i => (compactifiedAmbientSuffix hkj A i)⁻¹ - 1)
          (fun i => (compactifiedStabilizerSuffix hkj B i)⁻¹ - 1) t =
        hierarchyStieltjesRatio A' B' t)
    {t : ℝ} (ht : 0 < t) :
    Tendsto (fun n => stieltjesPhaseProduct (a n) (b n) t)
      atTop
      (𝓝 ((compactifiedEscapingRatioProduct hkj d) ^ 2 *
        stieltjesPhaseProduct A' B' t)) := by
  subst R
  have hzero' : ∀ i : Fin k, A (i.castAdd (j + 1)) = 0 := by
    intro i
    have hz := hzero (i.castAdd j) i.isLt
    have hindex : (i.castAdd j).castSucc = i.castAdd (j + 1) := by
      apply Fin.ext
      simp
    simpa [hindex] using hz
  have hindexA (i : Fin (j + 1)) :
      compactifiedAmbientSuffix (rfl : k + j = k + j) A i =
        A (i.natAdd k) := by
    unfold compactifiedAmbientSuffix
    congr 1
  have hindexB (i : Fin j) :
      compactifiedStabilizerSuffix (rfl : k + j = k + j) B i =
        B (i.natAdd k) := by
    unfold compactifiedStabilizerSuffix
    congr 1
  have hpositiveA' : ∀ i : Fin (j + 1), 0 < A (i.natAdd k) := by
    intro i
    simpa only [hindexA] using hpositiveA i
  have hpositiveB' : ∀ i : Fin j, 0 < B (i.natAdd k) := by
    intro i
    simpa only [hindexB] using hpositiveB i
  have hratio' : ∀ t : ℝ, 0 < t →
      hierarchyStieltjesRatio
          (fun i : Fin (j + 1) => (A (i.natAdd k))⁻¹ - 1)
          (fun i : Fin j => (B (i.natAdd k))⁻¹ - 1) t =
        hierarchyStieltjesRatio A' B' t := by
    intro t ht
    simpa only [hindexA, hindexB] using hratio t ht
  have hlimit := tendsto_stieltjesPhaseProduct_of_compactified_prefix
    a b A B d A' B' h hA ha hb hd hzero' hpositiveA' hpositiveB'
    hratio' ht
  have hproduct :
      compactifiedEscapingRatioProduct (rfl : k + j = k + j) d =
        ∏ i : Fin k, d (i.castAdd j) := by
    unfold compactifiedEscapingRatioProduct
    apply Finset.prod_congr rfl
    intro i _
    congr 1
  rw [hproduct, ← Finset.prod_pow]
  exact hlimit

theorem compactifiedEscapingRatioProduct_eq_filtered_prefix
    {R k j : ℕ} (hkj : k + j = R) (d : Fin R → ℝ) :
    compactifiedEscapingRatioProduct hkj d =
      ∏ i ∈ Finset.univ.filter (fun i : Fin R => i.val < k), d i := by
  classical
  subst R
  unfold compactifiedEscapingRatioProduct
  apply Finset.prod_bij
    (fun i _ => (i.castAdd j : Fin (k + j)))
  · intro i _
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩
  · intro i₁ _ i₂ _ heq
    apply Fin.ext
    simpa using congrArg (fun z : Fin (k + j) => z.val) heq
  · intro i hi
    have hik : i.val < k := (Finset.mem_filter.mp hi).2
    refine ⟨⟨i.val, hik⟩, Finset.mem_univ _, ?_⟩
    exact Fin.ext rfl
  · intro i _
    rfl

theorem tendsto_Gamma_of_compactified_suffix
    {R k j q : ℕ} (hkj : k + j = R)
    (a : ℕ → Fin (R + 1) → ℝ)
    (b : ℕ → Fin R → ℝ)
    (A : Fin (R + 1) → ℝ)
    (B d : Fin R → ℝ)
    (A' : Fin (q + 1) → ℝ) (B' : Fin q → ℝ)
    (c : ℝ)
    (h : ∀ n, Interlacing (a n) (b n))
    (hAB : Interlacing A' B')
    (hA : ∀ i, A i ∈ Set.Icc (0 : ℝ) 1)
    (ha : ∀ i,
      Tendsto (fun n => compactifiedHierarchyCoordinate (a n i))
        atTop (𝓝 (A i)))
    (hb : ∀ i,
      Tendsto (fun n => compactifiedHierarchyCoordinate (b n i))
        atTop (𝓝 (B i)))
    (hd : ∀ i,
      Tendsto (fun n => b n i / a n i.castSucc)
        atTop (𝓝 (d i)))
    (hzero : ∀ i : Fin R, i.val < k → A i.castSucc = 0)
    (hpositiveA : ∀ i,
      0 < compactifiedAmbientSuffix hkj A i)
    (hpositiveB : ∀ i,
      0 < compactifiedStabilizerSuffix hkj B i)
    (hratio : ∀ t : ℝ, 0 < t →
      hierarchyStieltjesRatio
          (fun i => (compactifiedAmbientSuffix hkj A i)⁻¹ - 1)
          (fun i => (compactifiedStabilizerSuffix hkj B i)⁻¹ - 1) t =
        hierarchyStieltjesRatio A' B' t)
    (hc : c = ∏ i ∈ Finset.univ.filter
      (fun i : Fin R => i.val < k), d i) :
    Tendsto (fun n => Gamma (a n) (b n))
      atTop (𝓝 (((1 - c ^ 2) / 2) + c ^ 2 * Gamma A' B')) := by
  have hproduct : ∀ t : ℝ, 0 < t →
      Tendsto (fun n => stieltjesPhaseProduct (a n) (b n) t)
        atTop (𝓝 (c ^ 2 * stieltjesPhaseProduct A' B' t)) := by
    intro t ht
    have hlimit := tendsto_stieltjesPhaseProduct_of_compactified_suffix
      hkj a b A B d A' B' h hA ha hb hd hzero
      hpositiveA hpositiveB hratio ht
    rw [compactifiedEscapingRatioProduct_eq_filtered_prefix hkj d,
      ← hc] at hlimit
    exact hlimit
  exact tendsto_Gamma_of_stieltjesPhaseProduct
    a b A' B' h hAB (c ^ 2) hproduct

end

noncomputable section

open Filter Topology
open scoped Topology

theorem tendsto_certificate_slack_of_strictMono
    {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    Tendsto (fun n : ℕ => (1 : ℝ) / ((φ n : ℝ) + 1))
      atTop (nhds 0) := by
  exact (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
    hφ.tendsto_atTop

theorem compactified_certificate_entropy_le
    {r : ℕ} {a : ℕ → Fin (r + 1) → ℝ}
    {b : ℕ → Fin r → ℝ} {φ : ℕ → ℕ} {R L : ℝ}
    (hφ : StrictMono φ)
    (hbound : ∀ n, Phi (a n) (b n) ≤
      R + 1 / ((n : ℝ) + 1))
    (hlimit : Tendsto (fun n => Phi (a (φ n)) (b (φ n)))
      atTop (nhds L)) :
    L ≤ R := by
  have hupper : Tendsto
      (fun n : ℕ => R + 1 / ((φ n : ℝ) + 1))
      atTop (nhds R) := by
    simpa using (tendsto_const_nhds (x := R)).add
      (tendsto_certificate_slack_of_strictMono hφ)
  exact le_of_tendsto_of_tendsto hlimit hupper
    (Filter.Eventually.of_forall fun n => hbound (φ n))

theorem compactified_certificate_threshold_le
    {r : ℕ} {u : ℕ → ℝ}
    {a : ℕ → Fin (r + 1) → ℝ}
    {b : ℕ → Fin r → ℝ} {φ : ℕ → ℕ} {s Q : ℝ}
    (hφ : StrictMono φ)
    (hthreshold : Tendsto u atTop (nhds s))
    (hfeasible : ∀ n, u n < 2 * Gamma (a n) (b n))
    (hspectral : Tendsto
      (fun n => Gamma (a (φ n)) (b (φ n))) atTop (nhds Q)) :
    s ≤ 2 * Q := by
  have hu : Tendsto (fun n => u (φ n)) atTop (nhds s) :=
    hthreshold.comp hφ.tendsto_atTop
  have htwo : Tendsto
      (fun n => 2 * Gamma (a (φ n)) (b (φ n)))
      atTop (nhds (2 * Q)) :=
    hspectral.const_mul 2
  exact le_of_tendsto_of_tendsto hu htwo
    (Filter.Eventually.of_forall fun n => (hfeasible (φ n)).le)

theorem compactified_certificate_residual_threshold_le
    {r j : ℕ} {u : ℕ → ℝ}
    {a : ℕ → Fin (r + 1) → ℝ}
    {b : ℕ → Fin r → ℝ}
    {A : Fin (j + 1) → ℝ} {B : Fin j → ℝ}
    {φ : ℕ → ℕ} {s c : ℝ}
    (hφ : StrictMono φ)
    (hthreshold : Tendsto u atTop (nhds s))
    (hfeasible : ∀ n, u n < 2 * Gamma (a n) (b n))
    (hspectral : Tendsto
      (fun n => Gamma (a (φ n)) (b (φ n)))
      atTop (nhds (((1 - c ^ 2) / 2) + c ^ 2 * Gamma A B))) :
    s ≤ 1 - c ^ 2 * (1 - 2 * Gamma A B) := by
  have h := compactified_certificate_threshold_le
    hφ hthreshold hfeasible hspectral
  nlinarith

def FixedLevelForwardCompactifiedResidualLimit (r : ℕ) : Prop :=
  ∀ {C : ℝ}
    (a : ℕ → Fin (r + 1) → ℝ)
    (b : ℕ → Fin r → ℝ),
    (∀ n, Interlacing (a n) (b n)) →
    (∀ n, Phi (a n) (b n) ≤ C) →
    ∃ (j : ℕ) (c : ℝ)
      (A : Fin (j + 1) → ℝ) (B : Fin j → ℝ)
      (φ : ℕ → ℕ),
      StrictMono φ ∧ 0 < c ∧ c ≤ 1 ∧ Interlacing A B ∧
      ((c = 1 ∧ j ≤ r) ∨ (c < 1 ∧ j + 1 ≤ r)) ∧
      Tendsto (fun n => Gamma (a (φ n)) (b (φ n)))
        atTop (nhds (((1 - c ^ 2) / 2) + c ^ 2 * Gamma A B)) ∧
      Tendsto (fun n => Phi (a (φ n)) (b (φ n)))
        atTop (nhds (Phi A B - Real.logb 2 c))

theorem fixedLevelCompactifiedCertificateClosure_of_forward_residual_and_realization
    {r : ℕ}
    (hforward : FixedLevelForwardCompactifiedResidualLimit r)
    (hrealize : ∀ {j : ℕ} {s c : ℝ}
      (A : Fin (j + 1) → ℝ) (B : Fin j → ℝ),
      0 < s → s < 1 → 0 < c → c ≤ 1 →
      Interlacing A B →
      s ≤ 1 - c ^ 2 * (1 - 2 * Gamma A B) →
      ((c = 1 ∧ j ≤ r) ∨ (c < 1 ∧ j + 1 ≤ r)) →
      levelRate r s ≤ Phi A B - Real.logb 2 c) :
    FixedLevelCompactifiedCertificateClosure r := by
  intro s R hs hs' u a b hu hinter hgap hPhi
  have huniform : ∀ n, Phi (a n) (b n) ≤ R + 1 := by
    intro n
    calc
      Phi (a n) (b n) ≤ R + 1 / ((n : ℝ) + 1) := hPhi n
      _ ≤ R + 1 := by
        apply add_le_add (le_refl R)
        apply (div_le_iff₀ (by positivity)).2
        norm_num
  obtain ⟨j, c, A, B, φ, hφ, hc, hc', hAB,
    hlevels, hGamma, hentropy⟩ := hforward a b hinter huniform
  have hclosed := compactified_certificate_residual_threshold_le
    hφ hu hgap hGamma
  have hbound := compactified_certificate_entropy_le
    hφ hPhi hentropy
  exact (hrealize A B hs hs' hc hc' hAB hclosed hlevels).trans hbound

theorem fixedLevelCompactifiedCertificateClosure_of_forward_residual
    {r : ℕ}
    (hforward : FixedLevelForwardCompactifiedResidualLimit r) :
    FixedLevelCompactifiedCertificateClosure r := by
  apply fixedLevelCompactifiedCertificateClosure_of_forward_residual_and_realization
    hforward
  intro j s c A B hs hs' hc hc' hAB hclosed hlevels
  exact levelRate_le_compactified_boundary_datum
    hs hs' hc hc' A B hAB hclosed hlevels

theorem fixedLevelForwardCompactifiedResidualLimit
    (r : ℕ) : FixedLevelForwardCompactifiedResidualLimit r := by
  intro C a b hinter hbound
  have hnegative : ∀ n, (-1 : ℝ) < 2 * Gamma (a n) (b n) := by
    intro n
    linarith [(hinter n).Gamma_nonneg]
  have herror : ∀ n : ℕ,
      Phi (a n) (b n) ≤ C + 1 / ((n : ℝ) + 1) := by
    intro n
    have hpos : 0 ≤ (1 : ℝ) / ((n : ℝ) + 1) := by positivity
    linarith [hbound n]
  obtain ⟨L, X, Y, d, φ, k, j, hkj, q, A, B, c,
      hφ, hLnonneg, hLC, hX, hY, hXlim, hYlim,
      hthreshold, hnegativeφ, hPhilim, hd, hdlim,
      hpaired, hescape, hq, hAB, hprefix, hzero,
      hpositiveX, hpositiveY, hweak,
      hresidualPhi, hstieltjes, hc, hcpos, hcle, hdrop,
      hPhiidentity⟩ :=
    exists_forward_residual_entropy_of_closure_sequence
      (fun _ : ℕ => (-1 : ℝ)) a b
      (tendsto_const_nhds (x := (-1 : ℝ)))
      hinter hnegative herror
  have hGamma : Tendsto
      (fun n => Gamma (a (φ n)) (b (φ n)))
      atTop (nhds (((1 - c ^ 2) / 2) + c ^ 2 * Gamma A B)) := by
    exact tendsto_Gamma_of_compactified_suffix
      hkj (fun n => a (φ n)) (fun n => b (φ n)) X Y d A B c
      (fun n => hinter (φ n)) hAB hX hXlim hYlim hdlim
      (fun i hi => (hprefix i hi).1)
      (fun i => (hpositiveX i).1)
      (fun i => (hpositiveY i).1)
      hstieltjes hc
  have hlevels : (c = 1 ∧ q ≤ r) ∨ (c < 1 ∧ q + 1 ≤ r) := by
    rcases hcle.lt_or_eq with hc_lt | hc_one
    · exact Or.inr ⟨hc_lt, by have hqr := hdrop hc_lt; omega⟩
    · exact Or.inl ⟨hc_one, by omega⟩
  refine ⟨q, c, A, B, φ, hφ, hcpos, hcle, hAB, hlevels, hGamma, ?_⟩
  simpa only [hPhiidentity] using hPhilim

theorem fixedLevelCompactifiedCertificateClosure
    (r : ℕ) : FixedLevelCompactifiedCertificateClosure r :=
  fixedLevelCompactifiedCertificateClosure_of_forward_residual
    (fixedLevelForwardCompactifiedResidualLimit r)

end

noncomputable section

theorem levelRate_succ_lt_of_compactified_positive_minimizer
    {r j : ℕ} {s c : ℝ}
    {a : Fin (j + 1) → ℝ} {b : Fin j → ℝ}
    (hj : j ≤ r) (hc : 0 < c) (hc' : c ≤ 1)
    (hdrop : c < 1 → j < r)
    (h : Interlacing a b) (hlast : 0 < a (Fin.last j))
    (hfeasible : s ≤ 1 - c ^ 2 * (1 - 2 * Gamma a b))
    (hmin : levelRate r s = Phi a b - Real.logb 2 c)
    (htransfer : ∀ {k j' : ℕ}
      (A : Fin (j' + 1) → ℝ) (B : Fin j' → ℝ),
      Interlacing A B →
      s < 1 - c ^ 2 * (1 - 2 * Gamma A B) →
      ((c = 1 ∧ j' ≤ k) ∨ (c < 1 ∧ j' + 1 ≤ k)) →
      levelRate k s ≤ Phi A B - Real.logb 2 c) :
    levelRate (r + 1) s < levelRate r s := by
  obtain ⟨A, B, hAB, hGamma, hPhi⟩ :=
    exists_nextLevel_strict_refinement h hlast
  have hc2 : 0 < c ^ 2 := sq_pos_of_pos hc
  have hgap : s < 1 - c ^ 2 * (1 - 2 * Gamma A B) := by
    nlinarith
  have hlevels :
      (c = 1 ∧ j + 1 ≤ r + 1) ∨
        (c < 1 ∧ (j + 1) + 1 ≤ r + 1) := by
    rcases lt_or_eq_of_le hc' with hlt | rfl
    · have hjdrop := hdrop hlt
      exact Or.inr ⟨hlt, by omega⟩
    · exact Or.inl ⟨rfl, by omega⟩
  calc
    levelRate (r + 1) s ≤ Phi A B - Real.logb 2 c :=
      htransfer A B hAB hgap hlevels
    _ < Phi a b - Real.logb 2 c := by linarith
    _ = levelRate r s := hmin.symm

end

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 2000000

theorem log_inv_lt_half_inv_sub_self {t : ℝ}
    (ht : 0 < t) (ht' : t < 1) :
    Real.log (1 / t) < (1 / t - t) / 2 := by
  let x : ℝ := (1 - t) / (1 + t)
  have hx : 0 < x := by dsimp [x]; positivity
  have hx' : x < 1 := by
    dsimp [x]
    exact (div_lt_one (by linarith)).mpr (by linarith)
  have hden : 0 < 1 - x ^ 2 := by nlinarith
  have hratio : (1 + x) / (1 - x) = 1 / t := by
    dsimp [x]
    field_simp [ht.ne']
    ring
  have hseries :
      Real.log (1 / t) ≤ MetricCodes.Numerics.logSeriesUpper x 2 := by
    rw [← hratio]
    exact MetricCodes.Numerics.log_ratio_upper hx.le hx' 2
  have hstrict :
      MetricCodes.Numerics.logSeriesUpper x 2 <
        2 * x / (1 - x ^ 2) := by
    have hgap : 2 * x / (1 - x ^ 2) -
        MetricCodes.Numerics.logSeriesUpper x 2 =
          (4 / 3 : ℝ) * x ^ 3 := by
      unfold MetricCodes.Numerics.logSeriesUpper
        MetricCodes.Numerics.logSeriesLower
      norm_num [Finset.sum_range_succ]
      field_simp [hden.ne']
      ring
    exact sub_pos.mp (by rw [hgap]; positivity)
  have hvalue : 2 * x / (1 - x ^ 2) = (1 / t - t) / 2 := by
    dsimp [x]
    field_simp [ht.ne']
    rw [show (1 + t) ^ 2 - (1 - t) ^ 2 = 4 * t by ring]
    field_simp [ht.ne']
    ring
  exact hseries.trans_lt (hstrict.trans_eq hvalue)

theorem lt_log_one_add_add_half_log_one_add_sq {t : ℝ}
    (ht : 0 < t) (ht' : t < 1) :
    t < Real.log (1 + t) + (1 / 2 : ℝ) * Real.log (1 + t ^ 2) := by
  let x : ℝ := t / (2 + t)
  let y : ℝ := t ^ 2 / (2 + t ^ 2)
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have hx' : x < 1 := by
    dsimp [x]
    exact (div_lt_one (by linarith)).mpr (by linarith)
  have hy : 0 ≤ y := by dsimp [y]; positivity
  have hy' : y < 1 := by
    dsimp [y]
    exact (div_lt_one (by positivity)).mpr (by linarith)
  have hxratio : (1 + x) / (1 - x) = 1 + t := by
    dsimp [x]
    field_simp
    ring
  have hyratio : (1 + y) / (1 - y) = 1 + t ^ 2 := by
    dsimp [y]
    field_simp
    ring
  have hxlog : 2 * x ≤ Real.log (1 + t) := by
    have h := MetricCodes.Numerics.log_ratio_lower hx hx' 1
    rw [hxratio] at h
    simpa [MetricCodes.Numerics.logSeriesLower,
      Finset.sum_range_succ] using h
  have hylog : 2 * y ≤ Real.log (1 + t ^ 2) := by
    have h := MetricCodes.Numerics.log_ratio_lower hy hy' 1
    rw [hyratio] at h
    simpa [MetricCodes.Numerics.logSeriesLower,
      Finset.sum_range_succ] using h
  have hrational : t < 2 * x + y := by
    dsimp [x, y]
    have hden₁ : 0 < 2 + t := by linarith
    have hden₂ : 0 < 2 + t ^ 2 := by positivity
    apply sub_pos.mp
    have hidentity :
        2 * (t / (2 + t)) + t ^ 2 / (2 + t ^ 2) - t =
          t ^ 3 * (1 - t) / ((2 + t) * (2 + t ^ 2)) := by
      field_simp
      ring
    rw [hidentity]
    exact div_pos
      (mul_pos (pow_pos ht 3) (sub_pos.mpr ht'))
      (mul_pos hden₁ hden₂)
  nlinarith

theorem classicalThreshold_entropy_lt_half_neg_logb
    {s : ℝ} (hs : 0 < s) (hs' : s < 1) :
    MetricCodes.sphericalEntropy (MetricCodes.classicalThreshold s) <
      -(1 / 2 : ℝ) * Real.logb 2 (1 - s) := by
  let u : ℝ := Real.sqrt (1 - s ^ 2)
  let t : ℝ := s / (1 + u)
  let a : ℝ := MetricCodes.classicalThreshold s
  have hrad : 0 < 1 - s ^ 2 := by nlinarith
  have hu : 0 < u := Real.sqrt_pos.mpr hrad
  have hu_sq : u ^ 2 = 1 - s ^ 2 := Real.sq_sqrt hrad.le
  have ht : 0 < t := by dsimp [t]; positivity
  have ht' : t < 1 := by
    dsimp [t]
    apply (div_lt_one (by positivity)).mpr
    linarith
  have htden : 0 < 1 - t ^ 2 := by nlinarith
  have hsparam : s = 2 * t / (1 + t ^ 2) := by
    dsimp [t]
    field_simp
    nlinarith [hu_sq]
  have ha : 0 < a := MetricCodes.classicalThreshold_pos hs hs'
  have ht_sq : t ^ 2 = (1 - u) / (1 + u) := by
    dsimp [t]
    field_simp
    nlinarith [hu_sq]
  have haparam : a = t ^ 2 / (1 - t ^ 2) := by
    change (1 / u - 1) / 2 = t ^ 2 / (1 - t ^ 2)
    rw [ht_sq]
    field_simp [hu.ne', (by positivity : 1 + u ≠ 0)]
    ring
  have hones : 1 - s = (1 - t) ^ 2 / (1 + t ^ 2) := by
    rw [hsparam]
    field_simp
    ring
  have honea : 1 + a = 1 / (1 - t ^ 2) := by
    rw [haparam]
    field_simp [htden.ne']
    ring
  have hratio : (1 + a) / a = (1 / t) ^ 2 := by
    rw [haparam]
    field_simp [ht.ne', htden.ne']
    ring
  have hlogtwo : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hentropy :
      Real.log 2 * MetricCodes.sphericalEntropy a =
        Real.log (1 + a) + a * Real.log ((1 + a) / a) := by
    rw [MetricCodes.sphericalEntropy_eq_log_add ha]
    unfold Real.logb
    field_simp [hlogtwo.ne']
  have hlogones :
      Real.log (1 - s) =
        2 * Real.log (1 - t) - Real.log (1 + t ^ 2) := by
    rw [hones, Real.log_div (by positivity) (by positivity),
      Real.log_pow]
    norm_num
  have hlogonea :
      Real.log (1 + a) =
        -(Real.log (1 - t) + Real.log (1 + t)) := by
    rw [honea, one_div, Real.log_inv]
    have hfactor : 1 - t ^ 2 = (1 - t) * (1 + t) := by ring
    rw [hfactor, Real.log_mul (by linarith) (by linarith)]
  have hlogratio :
      Real.log ((1 + a) / a) = 2 * Real.log (1 / t) := by
    rw [hratio, Real.log_pow]
    norm_num
  have hfirst :
      t < Real.log (1 + t) +
        (1 / 2 : ℝ) * Real.log (1 + t ^ 2) :=
    lt_log_one_add_add_half_log_one_add_sq ht ht'
  have hlast :
      2 * t ^ 2 / (1 - t ^ 2) * Real.log (1 / t) < t := by
    have hcoefficient : 0 < 2 * t ^ 2 / (1 - t ^ 2) := by positivity
    calc
      2 * t ^ 2 / (1 - t ^ 2) * Real.log (1 / t) <
          2 * t ^ 2 / (1 - t ^ 2) * ((1 / t - t) / 2) :=
        mul_lt_mul_of_pos_left (log_inv_lt_half_inv_sub_self ht ht')
          hcoefficient
      _ = t := by
        field_simp [ht.ne', htden.ne']
  have hgap : 0 < Real.log (1 + t) +
      (1 / 2 : ℝ) * Real.log (1 + t ^ 2) -
        2 * t ^ 2 / (1 - t ^ 2) * Real.log (1 / t) := by
    linarith
  have hidentity :
      Real.log 2 *
          (-(1 / 2 : ℝ) * Real.logb 2 (1 - s) -
            MetricCodes.sphericalEntropy a) =
        Real.log (1 + t) +
          (1 / 2 : ℝ) * Real.log (1 + t ^ 2) -
            2 * t ^ 2 / (1 - t ^ 2) * Real.log (1 / t) := by
    calc
      _ = -(1 / 2 : ℝ) * Real.log (1 - s) -
          Real.log 2 * MetricCodes.sphericalEntropy a := by
        unfold Real.logb
        field_simp [hlogtwo.ne']
      _ = -(1 / 2 : ℝ) * Real.log (1 - s) -
          (Real.log (1 + a) + a * Real.log ((1 + a) / a)) := by
        rw [hentropy]
      _ = _ := by
        rw [hlogones, hlogonea, hlogratio, haparam]
        ring
  have hpositive :
      0 < -(1 / 2 : ℝ) * Real.logb 2 (1 - s) -
        MetricCodes.sphericalEntropy a := by
    apply (mul_pos_iff_of_pos_left hlogtwo).mp
    rw [hidentity]
    exact hgap
  exact sub_pos.mp hpositive

end

noncomputable section

theorem compactified_zero_residual_cost_le
    {s c : ℝ} (_hs : 0 < s) (_hs' : s < 1)
    (hc : 0 < c) (hfeasible : s ≤ 1 - c ^ 2) :
    -(1 / 2 : ℝ) * Real.logb 2 (1 - s) ≤ -Real.logb 2 c := by
  have hcsquare : 0 < c ^ 2 := sq_pos_of_pos hc
  have hsquare : c ^ 2 ≤ 1 - s := by linarith
  have hlog : Real.logb 2 (c ^ 2) ≤ Real.logb 2 (1 - s) :=
    Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
      hcsquare hsquare
  rw [Real.logb_pow] at hlog
  norm_num at hlog ⊢
  linarith

theorem classicalThreshold_entropy_lt_neg_logb_of_compactified_zero
    {s c : ℝ} (hs : 0 < s) (hs' : s < 1)
    (hc : 0 < c) (hfeasible : s ≤ 1 - c ^ 2) :
    MetricCodes.sphericalEntropy (MetricCodes.classicalThreshold s) <
      -Real.logb 2 c :=
  (classicalThreshold_entropy_lt_half_neg_logb hs hs').trans_le
    (compactified_zero_residual_cost_le hs hs' hc hfeasible)

end

noncomputable section

open Filter Topology
open scoped Topology

theorem levelRate_zero_le_entropy_of_classicalThreshold_lt
    {s a : ℝ} (hs : 0 < s) (hs' : s < 1)
    (ha : MetricCodes.classicalThreshold s < a) :
    levelRate 0 s ≤ MetricCodes.sphericalEntropy a := by
  have hthreshold := MetricCodes.classicalThreshold_pos hs hs'
  let A : Fin 1 → ℝ := fun _ => a
  let B : Fin 0 → ℝ := Fin.elim0
  have hA : Interlacing A B := by
    constructor
    · dsimp [A]
      linarith
    · intro i
      exact Fin.elim0 i
  have hboundary : spectralAtom (MetricCodes.classicalThreshold s) = s / 2 := by
    have h := MetricCodes.Spherical.classicalThreshold_spectral hs hs'
    rw [MetricCodes.Spherical.Gamma_zero hthreshold] at h
    change 2 * spectralAtom (MetricCodes.classicalThreshold s) = s at h
    linarith
  have hmono := spectralAtom_strictMonoOn hthreshold.le
    (show 0 ≤ a by linarith) ha
  have hgap : s < 2 * Gamma A B := by
    rw [Gamma_zero]
    change s < 2 * spectralAtom a
    linarith
  simpa [Phi_zero, A] using levelRate_le hA hgap

theorem levelRate_zero_eq_classical_of_pos
    {s : ℝ} (hs : 0 < s) (hs' : s < 1) :
    levelRate 0 s =
      MetricCodes.sphericalEntropy (MetricCodes.classicalThreshold s) := by
  apply le_antisymm
  · let a : ℕ → ℝ := fun n =>
      MetricCodes.classicalThreshold s + 1 / ((n : ℝ) + 1)
    have ha : Tendsto a atTop (nhds (MetricCodes.classicalThreshold s)) := by
      simpa [a] using
        (tendsto_const_nhds.add
          (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)))
    have hentropy : Tendsto
        (fun n => MetricCodes.sphericalEntropy (a n)) atTop
        (nhds (MetricCodes.sphericalEntropy (MetricCodes.classicalThreshold s))) :=
      MetricCodes.Spherical.sphericalEntropy_continuous.continuousAt.tendsto.comp ha
    apply ge_of_tendsto hentropy
    exact Filter.Eventually.of_forall fun n =>
      levelRate_zero_le_entropy_of_classicalThreshold_lt hs hs'
        (by
          dsimp [a]
          exact lt_add_of_pos_right _ (by positivity))
  · exact classical_le_levelRate_zero hs hs'

theorem levelRate_zero_eq_classical
    {s : ℝ} (hs : 0 ≤ s) (hs' : s < 1) :
    levelRate 0 s =
      MetricCodes.sphericalEntropy (MetricCodes.classicalThreshold s) := by
  rcases eq_or_lt_of_le hs with hzero | hpositive
  · subst s
    simp [levelRate_at_zero]
  · exact levelRate_zero_eq_classical_of_pos hpositive hs'

theorem exists_compactified_levelRate_minimizer
    {r : ℕ} {s : ℝ} (hs : 0 < s) (hs' : s < 1) :
    ∃ (j : ℕ) (c : ℝ)
      (a : Fin (j + 1) → ℝ) (b : Fin j → ℝ),
      0 < c ∧ c ≤ 1 ∧ Interlacing a b ∧
      ((c = 1 ∧ j ≤ r) ∨ (c < 1 ∧ j + 1 ≤ r)) ∧
      s ≤ 1 - c ^ 2 * (1 - 2 * Gamma a b) ∧
      levelRate r s = Phi a b - Real.logb 2 c := by
  obtain ⟨a, b, hfeasible, hanti, hlimit⟩ :=
    exists_levelRate_minimizing_sequence
      (levelRateSet_nonempty_of_interior r hs hs')
  obtain ⟨j, c, A, B, φ, hφ, hc, hc', hAB,
      hlevels, hGamma, hPhi⟩ :=
    fixedLevelForwardCompactifiedResidualLimit r a b
      (fun n => (hfeasible n).1)
      (fun n => levelRate_minimizing_sequence_bddAbove hanti n)
  have hclosed : s ≤ 1 - c ^ 2 * (1 - 2 * Gamma A B) :=
    compactified_certificate_residual_threshold_le
      hφ (tendsto_const_nhds (x := s))
      (fun n => (hfeasible n).2) hGamma
  have hmin : levelRate r s = Phi A B - Real.logb 2 c :=
    tendsto_nhds_unique (hlimit.comp hφ.tendsto_atTop) hPhi
  exact ⟨j, c, A, B, hc, hc', hAB, hlevels, hclosed, hmin⟩

theorem exists_compactified_positive_levelRate_minimizer
    {r : ℕ} {s : ℝ} (hs : 0 < s) (hs' : s < 1) :
    ∃ (j : ℕ) (c : ℝ)
      (a : Fin (j + 1) → ℝ) (b : Fin j → ℝ),
      j ≤ r ∧ 0 < c ∧ c ≤ 1 ∧ (c < 1 → j < r) ∧
      Interlacing a b ∧ 0 < a (Fin.last j) ∧
      s ≤ 1 - c ^ 2 * (1 - 2 * Gamma a b) ∧
      levelRate r s = Phi a b - Real.logb 2 c := by
  obtain ⟨j, c, a, b, hc, hc', h, hlevels, hfeasible, hmin⟩ :=
    exists_compactified_levelRate_minimizer hs hs'
  have hj : j ≤ r := by
    rcases hlevels with ⟨_, hj⟩ | ⟨_, hj⟩ <;> omega
  have hdrop : c < 1 → j < r := by
    intro hclt
    rcases hlevels with ⟨hcone, _⟩ | ⟨_, hj⟩
    · linarith
    · omega
  have hlast : 0 < a (Fin.last j) := by
    by_contra hnot
    have hzero : a (Fin.last j) = 0 :=
      le_antisymm (le_of_not_gt hnot) (h.ambient_nonneg (Fin.last j))
    cases j with
    | zero =>
        have ha : a 0 = 0 := by simpa using hzero
        have hGamma : Gamma a b = 0 := by
          simp [Gamma_zero, ha, spectralAtom, quadraticCoordinate]
        have hPhi : Phi a b = 0 := by
          simp [Phi_zero, ha]
        have hscaled : s ≤ 1 - c ^ 2 := by
          rw [hGamma] at hfeasible
          nlinarith
        have hclassical :=
          classicalThreshold_entropy_lt_neg_logb_of_compactified_zero
            hs hs' hc hscaled
        have hupper : levelRate r s ≤
            MetricCodes.sphericalEntropy (MetricCodes.classicalThreshold s) := by
          calc
            levelRate r s ≤ levelRate 0 s :=
              levelRate_le_levelRate_zero hs hs'
            _ = MetricCodes.sphericalEntropy
                  (MetricCodes.classicalThreshold s) :=
              levelRate_zero_eq_classical hs.le hs'
        rw [hPhi] at hmin
        linarith
    | succ j =>
        obtain ⟨A, _, hA, hGamma, hPhi⟩ :=
          exists_sameLevel_opening_strict_refinement
            (Nat.succ_pos j) h hzero
        have hstrict :
            s < 1 - c ^ 2 * (1 - 2 * Gamma A b) := by
          nlinarith [sq_pos_of_pos hc]
        have hupper := levelRate_le_compactified_datum
          hs hs' hc A b hA hstrict hlevels
        linarith
  exact ⟨j, c, a, b, hj, hc, hc', hdrop, h,
    hlast, hfeasible, hmin⟩

theorem levelRate_succ_lt
    {r : ℕ} {s : ℝ} (hs : 0 < s) (hs' : s < 1) :
    levelRate (r + 1) s < levelRate r s := by
  obtain ⟨j, c, a, b, hj, hc, hc', hdrop, h,
      hlast, hfeasible, hmin⟩ :=
    exists_compactified_positive_levelRate_minimizer (r := r) hs hs'
  exact levelRate_succ_lt_of_compactified_positive_minimizer
    hj hc hc' hdrop h hlast hfeasible hmin
    (fun A B hAB hstrict hlevels =>
      levelRate_le_compactified_datum hs hs' hc A B hAB hstrict hlevels)

def oneRowBoundaryObjective (s a : ℝ) : ℝ :=
  MetricCodes.sphericalEntropy a -
    MetricCodes.sphericalEntropy (MetricCodes.Spherical.boundaryDegree s a)

theorem oneRowBoundaryObjective_continuous (s : ℝ) :
    Continuous (fun a : ℝ => oneRowBoundaryObjective s a) := by
  have hquadratic :
      Continuous (fun a : ℝ =>
        MetricCodes.Spherical.boundaryQuadratic s a) := by
    unfold MetricCodes.Spherical.boundaryQuadratic
    fun_prop
  have hdegree :
      Continuous (fun a : ℝ => MetricCodes.Spherical.boundaryDegree s a) := by
    unfold MetricCodes.Spherical.boundaryDegree
    fun_prop
  exact MetricCodes.Spherical.sphericalEntropy_continuous.sub
    (MetricCodes.Spherical.sphericalEntropy_continuous.comp hdegree)

theorem boundaryQuadratic_classicalThreshold_eq_zero
    {s : ℝ} (hs : 0 < s) (hs' : s < 1) :
    MetricCodes.Spherical.boundaryQuadratic s
      (MetricCodes.classicalThreshold s) = 0 := by
  let a : ℝ := MetricCodes.classicalThreshold s
  have ha : 0 < a := MetricCodes.classicalThreshold_pos hs hs'
  have hden : 0 < 1 + 2 * a := by positivity
  have hroot_sq := Real.sq_sqrt
    (show 0 ≤ a * (1 + a) by positivity)
  have hspectral := MetricCodes.Spherical.classicalThreshold_spectral hs hs'
  change 2 * MetricCodes.Gamma a 0 = s at hspectral
  rw [MetricCodes.Spherical.Gamma_zero ha,
    ← mul_div_assoc, div_eq_iff hden.ne'] at hspectral
  have hmult := congrArg
    (fun x : ℝ => x * Real.sqrt (a * (1 + a))) hspectral
  change MetricCodes.Spherical.boundaryQuadratic s a = 0
  unfold MetricCodes.Spherical.boundaryQuadratic
  nlinarith

theorem boundaryDegree_classicalThreshold_eq_zero
    {s : ℝ} (hs : 0 < s) (hs' : s < 1) :
    MetricCodes.Spherical.boundaryDegree s
      (MetricCodes.classicalThreshold s) = 0 := by
  unfold MetricCodes.Spherical.boundaryDegree
  rw [boundaryQuadratic_classicalThreshold_eq_zero hs hs']
  norm_num

theorem oneRowBoundaryObjective_classicalThreshold
    {s : ℝ} (hs : 0 < s) (hs' : s < 1) :
    oneRowBoundaryObjective s (MetricCodes.classicalThreshold s) =
      MetricCodes.sphericalEntropy (MetricCodes.classicalThreshold s) := by
  simp [oneRowBoundaryObjective,
    boundaryDegree_classicalThreshold_eq_zero hs hs']

theorem boundaryDegree_spectral_eq
    {s a : ℝ} (ha : 0 < a)
    (hquadratic : 0 ≤ MetricCodes.Spherical.boundaryQuadratic s a) :
    2 * MetricCodes.Gamma a
      (MetricCodes.Spherical.boundaryDegree s a) = s := by
  have hden : 0 <
      (1 + 2 * a) * Real.sqrt (a * (1 + a)) := by positivity
  have hroot := MetricCodes.Spherical.boundaryDegree_mul_one_add hquadratic
  rw [MetricCodes.Gamma_eq_sub, ← mul_div_assoc,
    div_eq_iff hden.ne']
  unfold MetricCodes.Spherical.boundaryQuadratic at hroot
  nlinarith

theorem exists_variationalRate_boundary_minimizer_of_limit
    {s L : ℝ} (hs : 0 < s) (hs' : s < 1)
    (hlimit : Tendsto (fun a : ℝ => oneRowBoundaryObjective s a)
      atTop (𝓝 L))
    (hendpoint :
      MetricCodes.sphericalEntropy (MetricCodes.classicalThreshold s) < L) :
    ∃ a : ℝ, MetricCodes.classicalThreshold s < a ∧
      MetricCodes.Spherical.variationalRate s = oneRowBoundaryObjective s a ∧
      ∀ t : ℝ, MetricCodes.classicalThreshold s < t →
        oneRowBoundaryObjective s a ≤ oneRowBoundaryObjective s t := by
  obtain ⟨u, b, hfeasible, himprove⟩ :=
    MetricCodes.Spherical.exists_strict_improving_spherical_feasible hs hs'
  have hdomain :=
    (MetricCodes.Spherical.feasible_iff_boundary hs hs').mp hfeasible
  have hu : 0 < u := hfeasible.1.trans hfeasible.2.1
  have hquadratic :=
    (MetricCodes.Spherical.boundaryQuadratic_pos_iff_classicalThreshold_lt
      hs hs' hu).mpr hdomain.1
  have hboundary :
      MetricCodes.sphericalEntropy b ≤
        MetricCodes.sphericalEntropy
          (MetricCodes.Spherical.boundaryDegree s u) :=
    MetricCodes.Spherical.sphericalEntropy_strictMono.monotoneOn
      hdomain.2.1.le
      (MetricCodes.Spherical.boundaryDegree_pos hquadratic).le
      hdomain.2.2.le
  have hgood :
      oneRowBoundaryObjective s u <
        MetricCodes.sphericalEntropy (MetricCodes.classicalThreshold s) := by
    unfold oneRowBoundaryObjective
    linarith
  have hgood_limit : oneRowBoundaryObjective s u < L :=
    hgood.trans hendpoint
  obtain ⟨A, hA⟩ :=
    (eventually_atTop.1 (hlimit.eventually (lt_mem_nhds hgood_limit)))
  let T : ℝ := max A u
  have hT : MetricCodes.classicalThreshold s ≤ T :=
    hdomain.1.le.trans (le_max_right A u)
  obtain ⟨a, ha, hmin⟩ :=
    isCompact_Icc.exists_isMinOn
      (Set.nonempty_Icc.mpr hT)
      (oneRowBoundaryObjective_continuous s).continuousOn
  have hau :
      oneRowBoundaryObjective s a ≤ oneRowBoundaryObjective s u :=
    hmin ⟨hdomain.1.le, le_max_right A u⟩
  have haclassical :
      oneRowBoundaryObjective s a <
        MetricCodes.sphericalEntropy (MetricCodes.classicalThreshold s) :=
    hau.trans_lt hgood
  have hastrict : MetricCodes.classicalThreshold s < a := by
    by_contra hnot
    have heq : a = MetricCodes.classicalThreshold s :=
      le_antisymm (le_of_not_gt hnot) ha.1
    rw [heq, oneRowBoundaryObjective_classicalThreshold hs hs'] at haclassical
    exact (lt_irrefl _) haclassical
  have hglobal : ∀ t : ℝ, MetricCodes.classicalThreshold s < t →
      oneRowBoundaryObjective s a ≤ oneRowBoundaryObjective s t := by
    intro t ht
    by_cases htT : t ≤ T
    · exact hmin ⟨ht.le, htT⟩
    · have htail : oneRowBoundaryObjective s u <
          oneRowBoundaryObjective s t :=
        hA t ((le_max_left A u).trans (le_of_not_ge htT))
      exact hau.trans htail.le
  refine ⟨a, hastrict, ?_, hglobal⟩
  rw [MetricCodes.Spherical.variationalRate_eq_boundaryVariationalRate hs hs']
  unfold MetricCodes.Spherical.boundaryVariationalRate
  apply le_antisymm
  · exact csInf_le (MetricCodes.Spherical.boundaryRateSet_bddBelow hs hs')
      ⟨a, hastrict, rfl⟩
  · refine le_csInf (s := MetricCodes.Spherical.boundaryRateSet s) ?_ ?_
    · exact ⟨oneRowBoundaryObjective s a, a, hastrict, rfl⟩
    · rintro _ ⟨t, ht, rfl⟩
      exact hglobal t ht

theorem exists_variationalRate_boundary_minimizer_of_boundary_limit
    {s : ℝ} (hs : 0 < s) (hs' : s < 1)
    (hlimit : Tendsto (fun a : ℝ => oneRowBoundaryObjective s a)
      atTop (𝓝 (-(1 / 2 : ℝ) * Real.logb 2 (1 - s)))) :
    ∃ a : ℝ, MetricCodes.classicalThreshold s < a ∧
      MetricCodes.Spherical.variationalRate s = oneRowBoundaryObjective s a ∧
      ∀ t : ℝ, MetricCodes.classicalThreshold s < t →
        oneRowBoundaryObjective s a ≤ oneRowBoundaryObjective s t :=
  exists_variationalRate_boundary_minimizer_of_limit hs hs' hlimit
    (classicalThreshold_entropy_lt_half_neg_logb hs hs')

theorem levelRate_one_lt_variationalRate_of_boundary_minimizer
    {s a : ℝ} (hs : 0 < s) (hs' : s < 1)
    (hthreshold : MetricCodes.classicalThreshold s < a)
    (hmin : MetricCodes.Spherical.variationalRate s =
      oneRowBoundaryObjective s a) :
    levelRate 1 s < MetricCodes.Spherical.variationalRate s := by
  have ha : 0 < a :=
    (MetricCodes.classicalThreshold_pos hs hs').trans hthreshold
  have hquadratic :=
    (MetricCodes.Spherical.boundaryQuadratic_pos_iff_classicalThreshold_lt
      hs hs' ha).mpr hthreshold
  let b : ℝ := MetricCodes.Spherical.boundaryDegree s a
  have hb : 0 < b := MetricCodes.Spherical.boundaryDegree_pos hquadratic
  have hba : b < a :=
    MetricCodes.Spherical.boundaryDegree_lt_longitudinal hs ha hquadratic
  have hinterlacing :
      Interlacing (oneRowAmbient a) (oneRowStabilizer b) :=
    oneRowInterlacing_iff.mpr ⟨hb, hba⟩
  have hzero : oneRowAmbient a (Fin.last 1) = 0 := by
    simp [oneRowAmbient]
  obtain ⟨A, _, hA, hgamma, hphi⟩ :=
    exists_sameLevel_opening_strict_refinement
      (by norm_num : 0 < (1 : ℕ)) hinterlacing hzero
  have heq : 2 * Gamma (oneRowAmbient a) (oneRowStabilizer b) = s := by
    rw [Gamma_oneRow ha]
    exact boundaryDegree_spectral_eq ha hquadratic.le
  have hspectral : s < 2 * Gamma A (oneRowStabilizer b) := by
    linarith
  calc
    levelRate 1 s ≤ Phi A (oneRowStabilizer b) :=
      levelRate_le hA hspectral
    _ < Phi (oneRowAmbient a) (oneRowStabilizer b) := hphi
    _ = oneRowBoundaryObjective s a := by
      rw [Phi_oneRow]
      rfl
    _ = MetricCodes.Spherical.variationalRate s := hmin.symm

theorem exists_variationalRate_boundary_minimizer
    {s : ℝ} (hs : 0 < s) (hs' : s < 1) :
    ∃ a : ℝ, MetricCodes.classicalThreshold s < a ∧
      MetricCodes.Spherical.variationalRate s = oneRowBoundaryObjective s a ∧
      ∀ t : ℝ, MetricCodes.classicalThreshold s < t →
        oneRowBoundaryObjective s a ≤ oneRowBoundaryObjective s t := by
  apply exists_variationalRate_boundary_minimizer_of_boundary_limit hs hs'
  simpa [oneRowBoundaryObjective] using
    (CompactificationEntropy.tendsto_entropy_sub_boundaryDegree hs hs')

theorem levelRate_one_lt_variationalRate
    {s : ℝ} (hs : 0 < s) (hs' : s < 1) :
    levelRate 1 s < MetricCodes.Spherical.variationalRate s := by
  obtain ⟨a, ha, hmin, _⟩ :=
    exists_variationalRate_boundary_minimizer hs hs'
  exact levelRate_one_lt_variationalRate_of_boundary_minimizer
    hs hs' ha hmin

end

noncomputable section

theorem classicalHierarchyProfile_continuousOn_Icc
    {s : ℝ} (hs : s < 1) :
    ContinuousOn
      (fun t : ℝ => MetricCodes.sphericalEntropy
        (MetricCodes.classicalThreshold t))
      (Set.Icc (0 : ℝ) s) := by
  intro t ht
  exact
    (MetricCodes.Spherical.sphericalEntropy_continuous.continuousAt.comp
      (MetricCodes.Spherical.classicalThreshold_continuousAt
        (by linarith [ht.1]) (lt_of_le_of_lt ht.2 hs))).continuousWithinAt

theorem levelRate_zero_continuousOn_Icc
    {s : ℝ} (hs : s < 1) :
    ContinuousOn (levelRate 0) (Set.Icc (0 : ℝ) s) := by
  apply (classicalHierarchyProfile_continuousOn_Icc hs).congr
  intro t ht
  exact levelRate_zero_eq_classical ht.1
    (lt_of_le_of_lt ht.2 hs)

theorem levelRate_zero_lowerSemicontinuousOn_Icc
    {s : ℝ} (hs : s < 1) :
    LowerSemicontinuousOn (levelRate 0) (Set.Icc (0 : ℝ) s) :=
  (levelRate_zero_continuousOn_Icc hs).lowerSemicontinuousOn

theorem exists_positive_localized_classical_minimizer
    {s : ℝ} (hs : 0 < s) (hs' : s < 1) :
    ∃ t ∈ Set.Ioc (0 : ℝ) s,
      MetricCodes.Spherical.SidelnikovLocalization.localizedEnvelope
          (levelRate 0) s =
        levelRate 0 t +
          MetricCodes.Spherical.SidelnikovLocalization.sliceCost s t :=
  exists_positive_localized_levelRate_minimizer_of_lsc hs hs'
    (levelRate_zero_lowerSemicontinuousOn_Icc hs')

theorem localizedEnvelope_lt_of_positive_minimizer
    {κ κ' : ℝ → ℝ} {s : ℝ}
    (hs' : s < 1)
    (hκ' : ∀ t ∈ Set.Icc (0 : ℝ) s, 0 ≤ κ' t)
    (hmin : ∃ t ∈ Set.Ioc (0 : ℝ) s,
      MetricCodes.Spherical.SidelnikovLocalization.localizedEnvelope κ s =
        κ t + MetricCodes.Spherical.SidelnikovLocalization.sliceCost s t)
    (hstrict : ∀ t ∈ Set.Ioc (0 : ℝ) s, κ' t < κ t) :
    MetricCodes.Spherical.SidelnikovLocalization.localizedEnvelope κ' s <
      MetricCodes.Spherical.SidelnikovLocalization.localizedEnvelope κ s := by
  obtain ⟨t, ht, hmin⟩ := hmin
  exact localizedEnvelope_lt_of_minimizer hs'
    ⟨ht.1.le, ht.2⟩ hκ' hmin (hstrict t ht)

theorem localizedEnvelope_levelRate_succ_lt_of_lowerSemicontinuous
    {r : ℕ} {s : ℝ} (hs : 0 < s) (hs' : s < 1)
    (hlsc : LowerSemicontinuousOn (levelRate r) (Set.Icc (0 : ℝ) s))
    (hstrict : ∀ t ∈ Set.Ioc (0 : ℝ) s,
      levelRate (r + 1) t < levelRate r t) :
    MetricCodes.Spherical.SidelnikovLocalization.localizedEnvelope
        (levelRate (r + 1)) s <
      MetricCodes.Spherical.SidelnikovLocalization.localizedEnvelope
        (levelRate r) s := by
  exact localizedEnvelope_lt_of_positive_minimizer hs'
    (levelRate_nonnegOn_Icc (r + 1) s)
    (exists_positive_localized_levelRate_minimizer_of_lsc hs hs' hlsc)
    hstrict

theorem localizedEnvelope_levelRate_lt_profile_of_positive_minimizer
    {r : ℕ} {κ : ℝ → ℝ} {s : ℝ}
    (hs' : s < 1)
    (hmin : ∃ t ∈ Set.Ioc (0 : ℝ) s,
      MetricCodes.Spherical.SidelnikovLocalization.localizedEnvelope κ s =
        κ t + MetricCodes.Spherical.SidelnikovLocalization.sliceCost s t)
    (hstrict : ∀ t ∈ Set.Ioc (0 : ℝ) s, levelRate r t < κ t) :
    MetricCodes.Spherical.SidelnikovLocalization.localizedEnvelope
        (levelRate r) s <
      MetricCodes.Spherical.SidelnikovLocalization.localizedEnvelope κ s := by
  exact localizedEnvelope_lt_of_positive_minimizer hs'
    (levelRate_nonnegOn_Icc r s) hmin hstrict

end

noncomputable section

open Filter Topology
open scoped Topology

theorem rowVariationalRate_nonneg_all (s : ℝ) :
    0 ≤ MetricCodes.Spherical.variationalRate s := by
  by_cases hnonempty : (MetricCodes.Spherical.rateSet s).Nonempty
  · unfold MetricCodes.Spherical.variationalRate
    apply le_csInf hnonempty
    rintro _ ⟨a, b, hfeasible, rfl⟩
    exact MetricCodes.Spherical.sphericalEntropy_sub_nonneg
      hfeasible.1.le hfeasible.2.1.le
  · have hempty : MetricCodes.Spherical.rateSet s = ∅ :=
      Set.not_nonempty_iff_eq_empty.mp hnonempty
    simp [MetricCodes.Spherical.variationalRate, hempty]

theorem rowVariationalRate_zero :
    MetricCodes.Spherical.variationalRate 0 = 0 := by
  have hsquare : Tendsto (fun t : ℝ => t ^ 2) (𝓝[>] 0) (𝓝 0) := by
    simpa using
      ((tendsto_id : Tendsto (fun t : ℝ => t) (𝓝 0) (𝓝 0)).pow 2).mono_left
        (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  have hentropy : Tendsto
      (fun t : ℝ => MetricCodes.sphericalEntropy (t ^ 2))
      (𝓝[>] 0) (𝓝 0) := by
    simpa [Function.comp_def, MetricCodes.sphericalEntropy] using
      (MetricCodes.Spherical.sphericalEntropy_continuous.continuousAt
        (x := (0 : ℝ))).tendsto.comp hsquare
  apply le_antisymm (ge_of_tendsto hentropy ?_)
    (rowVariationalRate_nonneg_all 0)
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  let a : ℝ := t ^ 2
  let b : ℝ := a / 2
  have ha : 0 < a := by dsimp [a]; positivity
  have hb : 0 < b := by dsimp [b]; positivity
  have hba : b < a := by dsimp [b]; linarith
  have hgamma : 0 < MetricCodes.Gamma a b :=
    MetricCodes.Gamma_pos hb.le hba
  have hfeasible : MetricCodes.Spherical.Feasible 0 a b :=
    ⟨hb, hba, by linarith⟩
  have hbound := MetricCodes.Spherical.variationalRate_le_of_feasible hfeasible
  have hbentropy := MetricCodes.sphericalEntropy_pos hb
  dsimp [a] at hbound ⊢
  linarith

theorem eventually_rowVariationalRate_le_squared_entropy :
    ∀ᶠ t : ℝ in 𝓝[>] 0,
      MetricCodes.Spherical.variationalRate t ≤
        MetricCodes.sphericalEntropy (t ^ 2) := by
  have hupper : ∀ᶠ t : ℝ in 𝓝[>] 0, t < 1 :=
    (tendsto_id.mono_left nhdsWithin_le_nhds).eventually
      (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1))
  filter_upwards [self_mem_nhdsWithin, hupper,
    eventually_levelRate_zero_le_squared_entropy]
    with t (ht : 0 < t) ht' hzero
  calc
    MetricCodes.Spherical.variationalRate t ≤ levelRate 0 t := by
      rw [levelRate_zero_eq_classical ht.le ht']
      exact (MetricCodes.Spherical.variationalRate_lt_classical ht ht').le
    _ ≤ MetricCodes.sphericalEntropy (t ^ 2) := hzero

theorem exists_positive_localized_row_minimizer_of_lowerSemicontinuous
    {s : ℝ} (hs : 0 < s) (hs' : s < 1)
    (hlsc : LowerSemicontinuousOn
      MetricCodes.Spherical.variationalRate (Set.Icc (0 : ℝ) s)) :
    ∃ t ∈ Set.Ioc (0 : ℝ) s,
      MetricCodes.Spherical.SidelnikovLocalization.localizedEnvelope
          MetricCodes.Spherical.variationalRate s =
        MetricCodes.Spherical.variationalRate t +
          MetricCodes.Spherical.SidelnikovLocalization.sliceCost s t := by
  exact exists_positive_localized_minimizer_of_lsc_and_smallEntropy
    hs hs' (fun t _ => rowVariationalRate_nonneg_all t)
    rowVariationalRate_zero
    eventually_rowVariationalRate_le_squared_entropy hlsc

theorem localized_level_one_lt_row_of_lowerSemicontinuous
    {s : ℝ} (hs : 0 < s) (hs' : s < 1)
    (hlsc : LowerSemicontinuousOn
      MetricCodes.Spherical.variationalRate (Set.Icc (0 : ℝ) s)) :
    MetricCodes.Spherical.SidelnikovLocalization.localizedEnvelope
        (levelRate 1) s <
      MetricCodes.Spherical.SidelnikovLocalization.localizedEnvelope
        MetricCodes.Spherical.variationalRate s := by
  apply localizedEnvelope_levelRate_lt_profile_of_positive_minimizer hs'
    (exists_positive_localized_row_minimizer_of_lowerSemicontinuous
      hs hs' hlsc)
  intro t ht
  exact levelRate_one_lt_variationalRate
    ht.1 (lt_of_le_of_lt ht.2 hs')

theorem localized_row_lt_level_zero_of_positive_minimizer
    {s : ℝ} (hs' : s < 1)
    (hmin : ∃ t ∈ Set.Ioc (0 : ℝ) s,
      MetricCodes.Spherical.SidelnikovLocalization.localizedEnvelope
          (levelRate 0) s =
        levelRate 0 t +
          MetricCodes.Spherical.SidelnikovLocalization.sliceCost s t) :
    MetricCodes.Spherical.SidelnikovLocalization.localizedEnvelope
        MetricCodes.Spherical.variationalRate s <
      MetricCodes.Spherical.SidelnikovLocalization.localizedEnvelope
        (levelRate 0) s := by
  apply localizedEnvelope_lt_of_positive_minimizer hs'
    (fun t _ => rowVariationalRate_nonneg_all t) hmin
  intro t ht
  rw [levelRate_zero_eq_classical ht.1.le
    (lt_of_le_of_lt ht.2 hs')]
  exact MetricCodes.Spherical.variationalRate_lt_classical
    ht.1 (lt_of_le_of_lt ht.2 hs')

theorem localized_row_lt_level_zero
    {s : ℝ} (hs : 0 < s) (hs' : s < 1) :
    MetricCodes.Spherical.SidelnikovLocalization.localizedEnvelope
        MetricCodes.Spherical.variationalRate s <
      MetricCodes.Spherical.SidelnikovLocalization.localizedEnvelope
        (levelRate 0) s :=
  localized_row_lt_level_zero_of_positive_minimizer hs'
    (exists_positive_localized_classical_minimizer hs hs')

namespace CompactificationEntropy

theorem tendsto_boundaryDegree_div_of_tendsto
    {u a : ℕ → ℝ} {s : ℝ}
    (hu : Tendsto u atTop (𝓝 s))
    (ha : Tendsto a atTop atTop) :
    Tendsto
      (fun n => MetricCodes.Spherical.boundaryDegree (u n) (a n) / a n)
      atTop (𝓝 (Real.sqrt (1 - s))) := by
  have hinv : Tendsto (fun n => (a n)⁻¹) atTop (𝓝 (0 : ℝ)) :=
    tendsto_inv_atTop_zero.comp ha
  have hcontinuous : Continuous (fun p : ℝ × ℝ =>
      normalizedBoundaryDegree p.1 p.2) := by
    unfold normalizedBoundaryDegree normalizedBoundaryQuadratic
    fun_prop
  have hzero : normalizedBoundaryDegree s 0 = Real.sqrt (1 - s) := by
    unfold normalizedBoundaryDegree normalizedBoundaryQuadratic
    have hfactor : (0 : ℝ) ^ 2 +
        4 * (1 + 0 - (s / 2) * (0 + 2) * Real.sqrt (1 + 0)) =
          4 * (1 - s) := by
      norm_num
    rw [hfactor, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]
    norm_num
  have hlimit := hcontinuous.continuousAt.tendsto.comp (hu.prodMk_nhds hinv)
  change Tendsto (fun n => normalizedBoundaryDegree (u n) (a n)⁻¹)
    atTop (𝓝 (normalizedBoundaryDegree s 0)) at hlimit
  rw [hzero] at hlimit
  apply hlimit.congr'
  filter_upwards [ha.eventually (eventually_gt_atTop (0 : ℝ))]
    with n hn
  exact (boundaryDegree_div_eq_normalized hn).symm

theorem tendsto_boundaryDegree_atTop_of_tendsto
    {u a : ℕ → ℝ} {s : ℝ} (hs : s < 1)
    (hu : Tendsto u atTop (𝓝 s))
    (ha : Tendsto a atTop atTop) :
    Tendsto (fun n => MetricCodes.Spherical.boundaryDegree (u n) (a n))
      atTop atTop := by
  have hroot : 0 < Real.sqrt (1 - s) :=
    Real.sqrt_pos.mpr (sub_pos.mpr hs)
  have hratio := tendsto_boundaryDegree_div_of_tendsto hu ha
  have hproduct := ha.atTop_mul_pos hroot hratio
  apply hproduct.congr'
  filter_upwards [ha.eventually (eventually_gt_atTop (0 : ℝ))]
    with n hn
  field_simp

theorem tendsto_sphericalEntropy_sub_of_sequential_ratio
    {a b : ℕ → ℝ} {c : ℝ} (hc : 0 < c)
    (ha : Tendsto a atTop atTop)
    (hb : Tendsto b atTop atTop)
    (hratio : Tendsto (fun n => b n / a n) atTop (𝓝 c)) :
    Tendsto (fun n =>
      MetricCodes.sphericalEntropy (a n) -
        MetricCodes.sphericalEntropy (b n))
      atTop (𝓝 (-Real.logb 2 c)) := by
  have hinv : Tendsto (fun n => (a n)⁻¹) atTop (𝓝 (0 : ℝ)) :=
    tendsto_inv_atTop_zero.comp ha
  have hnormalized : Tendsto
      (fun n => ((a n)⁻¹ + b n / a n) / ((a n)⁻¹ + 1))
      atTop (𝓝 c) := by
    convert (hinv.add hratio).div (hinv.add_const 1)
      (by norm_num : (0 : ℝ) + 1 ≠ 0) using 1
    · ext n
      rfl
    · norm_num
  have hshifted : Tendsto
      (fun n => (1 + b n) / (1 + a n)) atTop (𝓝 c) := by
    apply hnormalized.congr'
    filter_upwards [ha.eventually (eventually_gt_atTop (0 : ℝ))]
      with n hn
    field_simp
  have hlog : Tendsto
      (fun n => Real.logb 2 ((1 + b n) / (1 + a n)))
      atTop (𝓝 (Real.logb 2 c)) :=
    (Real.continuousAt_logb hc.ne').tendsto.comp hshifted
  have hfirst := tendsto_sphericalEntropy_sub_logb_one_add.comp ha
  have hsecond := tendsto_sphericalEntropy_sub_logb_one_add.comp hb
  have hlimit := (hfirst.sub hsecond).sub hlog
  have htarget :
      (1 / Real.log 2 - 1 / Real.log 2) - Real.logb 2 c =
        -Real.logb 2 c := by ring
  rw [htarget] at hlimit
  apply hlimit.congr'
  filter_upwards [ha.eventually (eventually_gt_atTop (0 : ℝ)),
    hb.eventually (eventually_gt_atTop (0 : ℝ))] with n hn hbn
  rw [Real.logb_div (by positivity) (by positivity)]
  simp only [Function.comp_apply]
  ring

theorem tendsto_entropy_sub_boundaryDegree_of_tendsto
    {u a : ℕ → ℝ} {s : ℝ} (_hs : 0 < s) (hs' : s < 1)
    (hu : Tendsto u atTop (𝓝 s))
    (ha : Tendsto a atTop atTop) :
    Tendsto (fun n =>
      MetricCodes.sphericalEntropy (a n) -
        MetricCodes.sphericalEntropy
          (MetricCodes.Spherical.boundaryDegree (u n) (a n)))
      atTop (𝓝 (-(1 / 2 : ℝ) * Real.logb 2 (1 - s))) := by
  have hroot : 0 < Real.sqrt (1 - s) :=
    Real.sqrt_pos.mpr (sub_pos.mpr hs')
  have hratio := tendsto_boundaryDegree_div_of_tendsto hu ha
  have hboundary := tendsto_boundaryDegree_atTop_of_tendsto hs' hu ha
  have hlimit := tendsto_sphericalEntropy_sub_of_sequential_ratio
    hroot ha hboundary hratio
  have hconstant :
      -Real.logb 2 (Real.sqrt (1 - s)) =
        -(1 / 2 : ℝ) * Real.logb 2 (1 - s) := by
    unfold Real.logb
    rw [Real.log_sqrt (sub_pos.mpr hs').le]
    ring
  rwa [hconstant] at hlimit

end CompactificationEntropy

end

noncomputable section

open Set Filter Topology
open scoped Topology

private theorem rowProfile_nonneg_metriccodes2_a5c70490 (s : ℝ) :
    0 ≤ MetricCodes.Spherical.variationalRate s := by
  by_cases hnonempty : (MetricCodes.Spherical.rateSet s).Nonempty
  · unfold MetricCodes.Spherical.variationalRate
    apply le_csInf hnonempty
    rintro _ ⟨a, b, hfeasible, rfl⟩
    exact MetricCodes.Spherical.sphericalEntropy_sub_nonneg
      hfeasible.1.le hfeasible.2.1.le
  · have hempty : MetricCodes.Spherical.rateSet s = ∅ :=
      Set.not_nonempty_iff_eq_empty.mp hnonempty
    simp [MetricCodes.Spherical.variationalRate, hempty]

private theorem rowProfile_zero_metriccodes2_a5c70490 :
    MetricCodes.Spherical.variationalRate 0 = 0 := by
  have hsquare : Tendsto (fun t : ℝ => t ^ 2) (𝓝[>] 0) (𝓝 0) := by
    simpa using
      ((tendsto_id : Tendsto (fun t : ℝ => t) (𝓝 0) (𝓝 0)).pow 2).mono_left
        (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  have hentropy : Tendsto
      (fun t : ℝ => MetricCodes.sphericalEntropy (t ^ 2))
      (𝓝[>] 0) (𝓝 0) := by
    simpa [Function.comp_def, MetricCodes.sphericalEntropy] using
      (MetricCodes.Spherical.sphericalEntropy_continuous.continuousAt
        (x := (0 : ℝ))).tendsto.comp hsquare
  apply le_antisymm (ge_of_tendsto hentropy ?_)
    (rowProfile_nonneg_metriccodes2_a5c70490 0)
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  let a : ℝ := t ^ 2
  let b : ℝ := a / 2
  have ha : 0 < a := by dsimp [a]; positivity
  have hb : 0 < b := by dsimp [b]; positivity
  have hba : b < a := by dsimp [b]; linarith
  have hgamma : 0 < MetricCodes.Gamma a b :=
    MetricCodes.Gamma_pos hb.le hba
  have hfeasible : MetricCodes.Spherical.Feasible 0 a b :=
    ⟨hb, hba, by linarith⟩
  have hbound := MetricCodes.Spherical.variationalRate_le_of_feasible hfeasible
  have hbentropy := MetricCodes.sphericalEntropy_pos hb
  dsimp [a] at hbound ⊢
  linarith

theorem oneRowBoundaryObjective_joint_continuous :
    Continuous (fun p : ℝ × ℝ => oneRowBoundaryObjective p.1 p.2) := by
  have hdegree : Continuous
      (fun p : ℝ × ℝ => MetricCodes.Spherical.boundaryDegree p.1 p.2) := by
    unfold MetricCodes.Spherical.boundaryDegree
      MetricCodes.Spherical.boundaryQuadratic
    fun_prop
  exact (MetricCodes.Spherical.sphericalEntropy_continuous.comp
    continuous_snd).sub
      (MetricCodes.Spherical.sphericalEntropy_continuous.comp hdegree)

theorem variationalRate_lowerSemicontinuousOn_Icc_of_jointEscape
    {s : ℝ} (hs : 0 < s) (hs' : s < 1)
    (hescape : ∀ {u a : ℕ → ℝ} {t : ℝ}, 0 < t → t < 1 →
      Tendsto u atTop (nhds t) → Tendsto a atTop atTop →
      Tendsto (fun n => oneRowBoundaryObjective (u n) (a n))
        atTop (nhds (-(1 / 2 : ℝ) * Real.logb 2 (1 - t)))) :
    LowerSemicontinuousOn MetricCodes.Spherical.variationalRate
      (Set.Icc (0 : ℝ) s) := by
  rw [lowerSemicontinuousOn_iff_preimage_Iic]
  intro R
  let V : Set ℝ := Set.Icc (0 : ℝ) s ∩
    (MetricCodes.Spherical.variationalRate) ⁻¹' Set.Iic R
  refine ⟨V, ?_, ?_⟩
  · apply IsSeqClosed.isClosed
    intro u x hu hux
    have hx : x ∈ Set.Icc (0 : ℝ) s :=
      isClosed_Icc.mem_of_tendsto hux
        (Filter.Eventually.of_forall fun n => (hu n).1)
    refine ⟨hx, ?_⟩
    change MetricCodes.Spherical.variationalRate x ≤ R
    by_cases hxzero : x = 0
    · rw [hxzero, rowProfile_zero_metriccodes2_a5c70490]
      exact (rowProfile_nonneg_metriccodes2_a5c70490 (u 0)).trans ((hu 0).2)
    · have hxpos : 0 < x := lt_of_le_of_ne hx.1 (Ne.symm hxzero)
      have hxone : x < 1 := hx.2.trans_lt hs'
      have hevent : ∀ᶠ n : ℕ in atTop, 0 < u n ∧ u n < 1 :=
        (hux.eventually (Ioi_mem_nhds hxpos)).and
          (hux.eventually (Iio_mem_nhds hxone))
      obtain ⟨N, hN⟩ := eventually_atTop.1 hevent
      let v : ℕ → ℝ := fun n => u (n + N)
      have hvlim : Tendsto v atTop (nhds x) :=
        hux.comp (tendsto_add_atTop_nat N)
      have hvpos : ∀ n, 0 < v n :=
        fun n => (hN (n + N) (Nat.le_add_left N n)).1
      have hvone : ∀ n, v n < 1 :=
        fun n => (hN (n + N) (Nat.le_add_left N n)).2
      have hvrate : ∀ n, MetricCodes.Spherical.variationalRate (v n) ≤ R :=
        fun n => (hu (n + N)).2
      have hdata : ∀ n : ℕ,
          ∃ a : ℝ, MetricCodes.classicalThreshold (v n) < a ∧
            MetricCodes.Spherical.variationalRate (v n) =
              oneRowBoundaryObjective (v n) a := by
        intro n
        obtain ⟨a, ha, heq, _⟩ :=
          exists_variationalRate_boundary_minimizer (hvpos n) (hvone n)
        exact ⟨a, ha, heq⟩
      choose a hthreshold heq using hdata
      have ha : ∀ n, 0 < a n :=
        fun n => (MetricCodes.classicalThreshold_pos
          (hvpos n) (hvone n)).trans (hthreshold n)
      let z : ℕ → ℝ := fun n => compactifiedHierarchyCoordinate (a n)
      have hz : ∀ n, z n ∈ Set.Icc (0 : ℝ) 1 :=
        fun n => compactifiedHierarchyCoordinate_mem_Icc (ha n).le
      obtain ⟨q, hq, φ, hφ, hlim⟩ :=
        isCompact_Icc.tendsto_subseq hz
      have hvsub : Tendsto (fun n => v (φ n)) atTop (nhds x) :=
        hvlim.comp hφ.tendsto_atTop
      have hobjbound : ∀ n,
          oneRowBoundaryObjective (v (φ n)) (a (φ n)) ≤ R := by
        intro n
        rw [← heq (φ n)]
        exact hvrate (φ n)
      by_cases hqzero : q = 0
      · have hcompact : Tendsto
            (fun n => compactifiedHierarchyCoordinate (a (φ n)))
              atTop (nhds 0) := by
          simpa [z, Function.comp_def, hqzero] using hlim
        have hatop : Tendsto (fun n => a (φ n)) atTop atTop :=
          tendsto_atTop_of_compactifiedHierarchyCoordinate_zero
            (fun n => (ha (φ n)).le) hcompact
        have hlimit := hescape hxpos hxone hvsub hatop
        have hendpoint : -(1 / 2 : ℝ) * Real.logb 2 (1 - x) ≤ R :=
          le_of_tendsto hlimit (Filter.Eventually.of_forall hobjbound)
        have hstrict :=
          (MetricCodes.Spherical.variationalRate_lt_classical hxpos hxone).trans
            (classicalThreshold_entropy_lt_half_neg_logb hxpos hxone)
        exact hstrict.le.trans hendpoint
      · have hqpos : 0 < q := lt_of_le_of_ne hq.1 (Ne.symm hqzero)
        let A : ℝ := q⁻¹ - 1
        have halim : Tendsto (fun n => a (φ n)) atTop (nhds A) := by
          apply tendsto_of_compactifiedHierarchyCoordinate_pos hqpos
          simpa [z, Function.comp_def] using hlim
        have hthresholdlim : Tendsto
            (fun n => MetricCodes.classicalThreshold (v (φ n)))
              atTop (nhds (MetricCodes.classicalThreshold x)) :=
          (MetricCodes.Spherical.classicalThreshold_continuousAt
            (by linarith : -1 < x) hxone).tendsto.comp hvsub
        have hdiff := hthresholdlim.sub halim
        have hle : MetricCodes.classicalThreshold x ≤ A := by
          have hnonpos : MetricCodes.classicalThreshold x - A ≤ 0 :=
            le_of_tendsto hdiff (Filter.Eventually.of_forall
              (fun n => (sub_nonpos.mpr (hthreshold (φ n)).le)))
          linarith
        have hpair : Tendsto
            (fun n => (v (φ n), a (φ n))) atTop (nhds (x, A)) :=
          hvsub.prodMk_nhds halim
        have hobjective : Tendsto
            (fun n => oneRowBoundaryObjective (v (φ n)) (a (φ n)))
              atTop (nhds (oneRowBoundaryObjective x A)) := by
          simpa [Function.comp_def] using
            oneRowBoundaryObjective_joint_continuous.continuousAt.tendsto.comp hpair
        have hAR : oneRowBoundaryObjective x A ≤ R :=
          le_of_tendsto hobjective (Filter.Eventually.of_forall hobjbound)
        have hrow : MetricCodes.Spherical.variationalRate x ≤
            oneRowBoundaryObjective x A := by
          rcases hle.eq_or_lt with heqA | hltA
          · rw [← heqA, oneRowBoundaryObjective_classicalThreshold
              hxpos hxone]
            exact (MetricCodes.Spherical.variationalRate_lt_classical
              hxpos hxone).le
          · exact MetricCodes.Spherical.variationalRate_le_boundaryObjective
              hxpos hxone hltA
        exact hrow.trans hAR
  · ext x
    simp [V]

theorem variationalRate_lowerSemicontinuousOn_Icc
    {s : ℝ} (hs : 0 < s) (hs' : s < 1) :
    LowerSemicontinuousOn MetricCodes.Spherical.variationalRate
      (Set.Icc (0 : ℝ) s) := by
  apply variationalRate_lowerSemicontinuousOn_Icc_of_jointEscape hs hs'
  intro u a t ht ht' hu ha
  simpa [oneRowBoundaryObjective] using
    (CompactificationEntropy.tendsto_entropy_sub_boundaryDegree_of_tendsto
      ht ht' hu ha)

end

noncomputable section

open Filter Topology
open scoped BigOperators Topology

def closedHierarchyRateSet (s : ℝ) : Set ℝ :=
  {z | ∃ (r : ℕ) (a : Fin (r + 1) → ℝ) (b : Fin r → ℝ),
    Interlacing a b ∧ s ≤ 2 * Gamma a b ∧ z = Phi a b}

def closedHierarchyVariationalRate (s : ℝ) : ℝ :=
  sInf (closedHierarchyRateSet s)

def sphericalCodeRate (s : ℝ) : ℝ :=
  Filter.limsup
    (fun n : ℕ =>
      Real.logb 2
        ((SpherePacking.sphericalCodeNumber n s).toNat : ℝ) / (n : ℝ))
    Filter.atTop

theorem hierarchyRateSet_subset_closedHierarchyRateSet (s : ℝ) :
    hierarchyRateSet s ⊆ closedHierarchyRateSet s := by
  rintro z ⟨r, a, b, hinterlacing, hspectral, rfl⟩
  exact ⟨r, a, b, hinterlacing, hspectral.le, rfl⟩

theorem closedHierarchyRateSet_bddBelow (s : ℝ) :
    BddBelow (closedHierarchyRateSet s) := by
  refine ⟨0, ?_⟩
  rintro z ⟨r, a, b, hinterlacing, _, rfl⟩
  exact hinterlacing.Phi_nonneg

theorem closedHierarchyRateSet_nonempty_of_interior
    {s : ℝ} (hs : 0 < s) (hs' : s < 1) :
    (closedHierarchyRateSet s).Nonempty :=
  (hierarchyRateSet_nonempty_of_interior hs hs').mono
    (hierarchyRateSet_subset_closedHierarchyRateSet s)

theorem exists_strict_hierarchy_refinement_of_closed
    {r : ℕ} {s : ℝ} (hs : 0 < s)
    (a : Fin (r + 1) → ℝ) (b : Fin r → ℝ)
    (hinterlacing : Interlacing a b)
    (hspectral : s ≤ 2 * Gamma a b) :
    ∃ (r' : ℕ) (A : Fin (r' + 1) → ℝ) (B : Fin r' → ℝ),
      Interlacing A B ∧ s < 2 * Gamma A B ∧ Phi A B < Phi a b := by
  by_cases hlast : 0 < a (Fin.last r)
  · obtain ⟨A, B, hAB, hGamma, hPhi⟩ :=
      exists_nextLevel_strict_refinement hinterlacing hlast
    exact ⟨r + 1, A, B, hAB, by linarith, hPhi⟩
  · have hzero : a (Fin.last r) = 0 :=
      le_antisymm (le_of_not_gt hlast) hinterlacing.1
    cases r with
    | zero =>
        have ha0 : a 0 = 0 := by simpa using hzero
        have hgamma : Gamma a b = 0 := by
          rw [Gamma_zero, ha0]
          norm_num [spectralAtom, quadraticCoordinate]
        rw [hgamma] at hspectral
        norm_num at hspectral
        linarith
    | succ r =>
        obtain ⟨A, _, hA, hGamma, hPhi⟩ :=
          exists_sameLevel_opening_strict_refinement
            (Nat.succ_pos r) hinterlacing hzero
        exact ⟨r + 1, A, b, hA, by linarith, hPhi⟩

theorem closedHierarchyVariationalRate_eq_hierarchyVariationalRate
    {s : ℝ} (hs : 0 < s) (hs' : s < 1) :
    closedHierarchyVariationalRate s = hierarchyVariationalRate s := by
  apply le_antisymm
  · exact csInf_le_csInf (closedHierarchyRateSet_bddBelow s)
      (hierarchyRateSet_nonempty_of_interior hs hs')
      (hierarchyRateSet_subset_closedHierarchyRateSet s)
  · unfold closedHierarchyVariationalRate
    apply le_csInf (closedHierarchyRateSet_nonempty_of_interior hs hs')
    rintro z ⟨r, a, b, hinterlacing, hspectral, rfl⟩
    obtain ⟨r', A, B, hAB, hGamma, hPhi⟩ :=
      exists_strict_hierarchy_refinement_of_closed
        hs a b hinterlacing hspectral
    exact (hierarchyVariationalRate_le_of_feasible hAB hGamma).trans hPhi.le

theorem sphericalCodeLogRate_nonneg (s : ℝ) (n : ℕ) :
    0 ≤ Real.logb 2
      ((SpherePacking.sphericalCodeNumber n s).toNat : ℝ) / (n : ℝ) := by
  apply div_nonneg _ (Nat.cast_nonneg n)
  cases hcard : (SpherePacking.sphericalCodeNumber n s).toNat with
  | zero => simp
  | succ k =>
      apply Real.logb_nonneg (by norm_num)
      exact_mod_cast Nat.succ_pos k

theorem sphericalCodeRate_le_of_eventually_exponential
    {s R : ℝ} (hR : 0 ≤ R)
    (hbound : ∀ᶠ n : ℕ in atTop,
      ((SpherePacking.sphericalCodeNumber n s).toNat : ℝ) <
        (2 : ℝ) ^ (R * (n : ℝ))) :
    sphericalCodeRate s ≤ R := by
  let w : ℕ → ℝ := fun n =>
    Real.logb 2
      ((SpherePacking.sphericalCodeNumber n s).toNat : ℝ) / (n : ℝ)
  have hlower : atTop.IsBoundedUnder (· ≥ ·) w :=
    Filter.isBoundedUnder_of_eventually_ge
      (Filter.Eventually.of_forall (sphericalCodeLogRate_nonneg s))
  have hpoint : ∀ᶠ n : ℕ in atTop, w n ≤ R := by
    filter_upwards [hbound, eventually_gt_atTop (0 : ℕ)] with n hn hnpos
    by_cases hzero : (SpherePacking.sphericalCodeNumber n s).toNat = 0
    · simpa [w, hzero] using hR
    · have hcard :
          0 < ((SpherePacking.sphericalCodeNumber n s).toNat : ℝ) := by
        exact_mod_cast Nat.pos_of_ne_zero hzero
      have hlog :
          Real.logb 2
            ((SpherePacking.sphericalCodeNumber n s).toNat : ℝ) <
              R * (n : ℝ) :=
        (Real.logb_lt_iff_lt_rpow (by norm_num : (1 : ℝ) < 2) hcard).2 hn
      have hnreal : 0 < (n : ℝ) := by exact_mod_cast hnpos
      exact (div_le_iff₀ hnreal).2 hlog.le
  have hconstant : Tendsto (fun _ : ℕ => R) atTop (nhds R) :=
    tendsto_const_nhds
  have hcomparison :
      Filter.limsup w atTop ≤ Filter.limsup (fun _ : ℕ => R) atTop :=
    Filter.limsup_le_limsup hpoint hlower.isCoboundedUnder_le
      hconstant.isBoundedUnder_le
  exact hcomparison.trans_eq hconstant.limsup_eq

def FixedLevelHierarchyCodeBound : Prop :=
  ∀ {r : ℕ} {s R : ℝ},
    0 < s → s < 1 →
    ∀ (a : Fin (r + 1) → ℝ) (b : Fin r → ℝ),
      Interlacing a b → s < 2 * Gamma a b → Phi a b < R →
        ∀ᶠ n : ℕ in atTop, ∀ C : SpherePacking.SphericalCode n s,
          (C.points.card : ℝ) < (2 : ℝ) ^ (R * (n : ℝ))

theorem eventually_sphericalCodeNumber_lt_hierarchyVariationalRate_of_code_bound
    (hcode : FixedLevelHierarchyCodeBound)
    {s ε : ℝ} (hs : 0 < s) (hs' : s < 1) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      ((SpherePacking.sphericalCodeNumber n s).toNat : ℝ) <
        (2 : ℝ) ^ ((hierarchyVariationalRate s + ε) * (n : ℝ)) := by
  have hnonempty := hierarchyRateSet_nonempty_of_interior hs hs'
  have hlt :
      sInf (hierarchyRateSet s) < hierarchyVariationalRate s + ε := by
    change hierarchyVariationalRate s < hierarchyVariationalRate s + ε
    linarith
  obtain ⟨z, ⟨r, a, b, hinterlacing, hspectral, rfl⟩, hrate⟩ :=
    exists_lt_of_csInf_lt hnonempty hlt
  filter_upwards [hcode hs hs' a b hinterlacing hspectral hrate]
    with n hn
  exact
    (MetricCodes.Spherical.MaximalCodeBounds.sphericalCodeNumber_toNat_lt_iff
      hs').2 hn

theorem sphericalCodeRate_le_closedHierarchyVariationalRate_of_code_bound
    (hcode : FixedLevelHierarchyCodeBound)
    {s : ℝ} (hs : 0 < s) (hs' : s < 1) :
    sphericalCodeRate s ≤ closedHierarchyVariationalRate s := by
  rw [closedHierarchyVariationalRate_eq_hierarchyVariationalRate hs hs']
  apply le_of_forall_pos_le_add
  intro ε hε
  exact sphericalCodeRate_le_of_eventually_exponential
    (by linarith [hierarchyVariationalRate_nonneg hs hs'])
    (eventually_sphericalCodeNumber_lt_hierarchyVariationalRate_of_code_bound
      hcode hs hs' hε)

end

noncomputable section

set_option autoImplicit false

def compactificationCapFactor (s t : ℝ) : ℝ :=
  Real.sqrt ((1 - s) / (1 - t))

theorem compactificationCapFactor_pos
    {s t : ℝ} (hs : s < 1) (hts : t ≤ s) :
    0 < compactificationCapFactor s t := by
  unfold compactificationCapFactor
  apply Real.sqrt_pos.mpr
  exact div_pos (sub_pos.mpr hs)
    (sub_pos.mpr (lt_of_le_of_lt hts hs))

theorem compactificationCapFactor_sq
    {s t : ℝ} (hs : s < 1) (hts : t ≤ s) :
    compactificationCapFactor s t ^ 2 =
      (1 - s) / (1 - t) := by
  unfold compactificationCapFactor
  exact Real.sq_sqrt
    (div_nonneg (sub_nonneg.mpr hs.le)
      (sub_nonneg.mpr (le_trans hts hs.le)))

theorem compactificationCapFactor_lt_one
    {s t : ℝ} (hs : s < 1) (hts : t < s) :
    compactificationCapFactor s t < 1 := by
  have hden : 0 < 1 - t := by linarith
  have hratio : (1 - s) / (1 - t) < 1 := by
    exact (div_lt_one hden).2 (by linarith)
  have hsq := compactificationCapFactor_sq hs hts.le
  have hnonneg : 0 ≤ compactificationCapFactor s t :=
    (compactificationCapFactor_pos hs hts.le).le
  nlinarith

theorem neg_logb_compactificationCapFactor_eq_sliceCost
    {s t : ℝ} (hs : s < 1) (hts : t ≤ s) :
    -Real.logb 2 (compactificationCapFactor s t) =
      MetricCodes.Spherical.SidelnikovLocalization.sliceCost s t := by
  have ht : t < 1 := lt_of_le_of_lt hts hs
  have hratio : 0 ≤ (1 - s) / (1 - t) := by
    exact div_nonneg (sub_nonneg.mpr hs.le) (sub_nonneg.mpr ht.le)
  unfold compactificationCapFactor
    MetricCodes.Spherical.SidelnikovLocalization.sliceCost Real.logb
  rw [Real.log_sqrt hratio]
  rw [Real.log_div (by linarith : 1 - s ≠ 0)
    (by linarith : 1 - t ≠ 0),
    Real.log_div (by linarith : 1 - t ≠ 0)
      (by linarith : 1 - s ≠ 0)]
  ring

theorem compactificationCapFactor_scaled_spectral
    {r : ℕ} {s t : ℝ}
    (hs : s < 1) (hts : t ≤ s)
    {a : Fin (r + 1) → ℝ} {b : Fin r → ℝ}
    (hgap : t < 2 * Gamma a b) :
    s < 1 - compactificationCapFactor s t ^ 2 *
      (1 - 2 * Gamma a b) := by
  have hden : 0 < 1 - t := by linarith
  rw [compactificationCapFactor_sq hs hts]
  have hrewrite :
      1 - (1 - s) / (1 - t) * (1 - 2 * Gamma a b) =
        (1 - t - (1 - s) * (1 - 2 * Gamma a b)) /
          (1 - t) := by
    field_simp [hden.ne']
  rw [hrewrite]
  apply (lt_div_iff₀ hden).2
  nlinarith [mul_pos (sub_pos.mpr hs) (sub_pos.mpr hgap)]

end

noncomputable section

set_option autoImplicit false

open Set Filter Topology
open scoped BigOperators Topology

theorem levelRateSet_nonempty_of_mem_source_interval
    {r : ℕ} {s t : ℝ}
    (hs : 0 < s) (hs' : s < 1) (hts : t ≤ s) :
    (levelRateSet r t).Nonempty := by
  obtain ⟨R, a, b, h, hgap, hR⟩ :=
    levelRateSet_nonempty_of_interior r hs hs'
  exact ⟨R, a, b, h, lt_of_le_of_lt hts hgap, hR⟩

theorem hierarchyVariationalRate_le_levelRate
    {r : ℕ} {s : ℝ} (hs : 0 < s) (hs' : s < 1) :
    hierarchyVariationalRate s ≤ levelRate r s := by
  unfold levelRate
  apply le_csInf (levelRateSet_nonempty_of_interior r hs hs')
  rintro _ ⟨a, b, h, hgap, rfl⟩
  exact hierarchyVariationalRate_le_of_feasible h hgap

theorem hierarchyVariationalRate_le_levelRate_add_sliceCost_of_transfer
    {r : ℕ} {s t : ℝ}
    (hs : 0 < s) (hs' : s < 1)
    (ht : 0 ≤ t) (hts : t ≤ s)
    (htransfer : ∀ {A : Fin (r + 1) → ℝ} {B : Fin r → ℝ},
      Interlacing A B → t < 2 * Gamma A B →
        hierarchyVariationalRate s ≤
          Phi A B +
            MetricCodes.Spherical.SidelnikovLocalization.sliceCost s t) :
    hierarchyVariationalRate s ≤
      levelRate r t +
        MetricCodes.Spherical.SidelnikovLocalization.sliceCost s t := by
  have hnonempty : (levelRateSet r t).Nonempty :=
    levelRateSet_nonempty_of_mem_source_interval hs hs' hts
  have hlower :
      hierarchyVariationalRate s -
          MetricCodes.Spherical.SidelnikovLocalization.sliceCost s t ≤
        levelRate r t := by
    unfold levelRate
    apply le_csInf hnonempty
    rintro _ ⟨A, B, hAB, hgap, rfl⟩
    linarith [htransfer hAB hgap]
  linarith

theorem hierarchyVariationalRate_le_localizedEnvelope_of_transfer
    {r : ℕ} {s : ℝ}
    (hs : 0 < s) (hs' : s < 1)
    (htransfer : ∀ {t : ℝ}, 0 ≤ t → t < s →
      ∀ {A : Fin (r + 1) → ℝ} {B : Fin r → ℝ},
        Interlacing A B → t < 2 * Gamma A B →
          hierarchyVariationalRate s ≤
            Phi A B +
              MetricCodes.Spherical.SidelnikovLocalization.sliceCost s t) :
    hierarchyVariationalRate s ≤
      MetricCodes.Spherical.SidelnikovLocalization.localizedEnvelope
        (levelRate r) s := by
  unfold MetricCodes.Spherical.SidelnikovLocalization.localizedEnvelope
  apply le_csInf
    (Set.Nonempty.image _ (Set.nonempty_Icc.mpr hs.le))
  rintro _ ⟨t, ⟨ht, hts⟩, rfl⟩
  rcases lt_or_eq_of_le hts with hlt | rfl
  · exact hierarchyVariationalRate_le_levelRate_add_sliceCost_of_transfer
      hs hs' ht hts (htransfer ht hlt)
  · simpa [MetricCodes.Spherical.SidelnikovLocalization.sliceCost_self hs']
      using (hierarchyVariationalRate_le_levelRate (r := r) hs hs')

end

noncomputable section

set_option autoImplicit false

def GenuineCompactifiedHierarchyTransfer : Prop :=
  ∀ {r : ℕ} {s c : ℝ},
    0 < c → c < 1 →
    ∀ (a : Fin (r + 1) → ℝ) (b : Fin r → ℝ),
      Interlacing a b →
        s < 1 - c ^ 2 * (1 - 2 * Gamma a b) →
          hierarchyVariationalRate s ≤ Phi a b - Real.logb 2 c

theorem hierarchyVariationalRate_le_localizedEnvelope_of_compactification
    (hcompact : GenuineCompactifiedHierarchyTransfer)
    {r : ℕ} {s : ℝ} (hs : 0 < s) (hs' : s < 1) :
    hierarchyVariationalRate s ≤
      MetricCodes.Spherical.SidelnikovLocalization.localizedEnvelope
        (levelRate r) s := by
  apply hierarchyVariationalRate_le_localizedEnvelope_of_transfer hs hs'
  intro t ht hts a b hab hgap
  have hfactor :
      0 < compactificationCapFactor s t :=
    compactificationCapFactor_pos hs' hts.le
  have hfactor' :
      compactificationCapFactor s t < 1 :=
    compactificationCapFactor_lt_one hs' hts
  have hscaled :
      s < 1 - compactificationCapFactor s t ^ 2 *
        (1 - 2 * Gamma a b) :=
    compactificationCapFactor_scaled_spectral hs' hts.le hgap
  calc
    hierarchyVariationalRate s ≤
        Phi a b - Real.logb 2 (compactificationCapFactor s t) :=
      hcompact hfactor hfactor' a b hab hscaled
    _ = Phi a b +
          MetricCodes.Spherical.SidelnikovLocalization.sliceCost s t := by
      rw [← neg_logb_compactificationCapFactor_eq_sliceCost hs' hts.le]
      ring

theorem hierarchyVariationalRate_le_localizedHierarchyInf_of_compactification
    (hcompact : GenuineCompactifiedHierarchyTransfer)
    {s : ℝ} (hs : 0 < s) (hs' : s < 1) :
    hierarchyVariationalRate s ≤
      sInf (Set.range fun r : ℕ =>
        MetricCodes.Spherical.SidelnikovLocalization.localizedEnvelope
          (levelRate r) s) := by
  apply le_csInf (Set.range_nonempty _)
  rintro _ ⟨r, rfl⟩
  exact hierarchyVariationalRate_le_localizedEnvelope_of_compactification
    hcompact hs hs'

theorem sphericalCodeRate_le_localizedHierarchyInf_of_compactification
    (hcode : FixedLevelHierarchyCodeBound)
    (hcompact : GenuineCompactifiedHierarchyTransfer)
    {s : ℝ} (hs : 0 < s) (hs' : s < 1) :
    sphericalCodeRate s ≤
      sInf (Set.range fun r : ℕ =>
        MetricCodes.Spherical.SidelnikovLocalization.localizedEnvelope
          (levelRate r) s) := by
  calc
    sphericalCodeRate s ≤ closedHierarchyVariationalRate s :=
      sphericalCodeRate_le_closedHierarchyVariationalRate_of_code_bound
        hcode hs hs'
    _ = hierarchyVariationalRate s :=
      closedHierarchyVariationalRate_eq_hierarchyVariationalRate hs hs'
    _ ≤ sInf (Set.range fun r : ℕ =>
          MetricCodes.Spherical.SidelnikovLocalization.localizedEnvelope
            (levelRate r) s) :=
      hierarchyVariationalRate_le_localizedHierarchyInf_of_compactification
        hcompact hs hs'

theorem genuineCompactifiedHierarchyTransfer :
    GenuineCompactifiedHierarchyTransfer := by
  intro r s c hc hc' a b h hscaled
  exact hierarchyVariationalRate_le_compactified_certificate_of_spectral_limit
    hc hc' a b h hscaled (tendsto_Gamma_prepend_scale h hc hc')

theorem sphericalCodeRate_le_localizedHierarchyInf
    (hcode : FixedLevelHierarchyCodeBound)
    {s : ℝ} (hs : 0 < s) (hs' : s < 1) :
    sphericalCodeRate s ≤
      sInf (Set.range fun r : ℕ =>
        MetricCodes.Spherical.SidelnikovLocalization.localizedEnvelope
          (levelRate r) s) :=
  sphericalCodeRate_le_localizedHierarchyInf_of_compactification
    hcode genuineCompactifiedHierarchyTransfer hs hs'

end

noncomputable section

def localizedLevelRate (r : ℕ) (s : ℝ) : ℝ :=
  MetricCodes.Spherical.SidelnikovLocalization.localizedEnvelope
    (levelRate r) s

def localizedHierarchyRate (s : ℝ) : ℝ :=
  sInf (Set.range fun r : ℕ => localizedLevelRate r s)

def localizedRowRate (s : ℝ) : ℝ :=
  MetricCodes.Spherical.SidelnikovLocalization.localizedEnvelope
    MetricCodes.Spherical.variationalRate s

def classicalLocalizedRate (s : ℝ) : ℝ :=
  MetricCodes.Spherical.SidelnikovLocalization.localizedEnvelope
    (fun t => MetricCodes.sphericalEntropy (MetricCodes.classicalThreshold t)) s

theorem localizedLevelRate_nonneg {r : ℕ} {s : ℝ}
    (hs : 0 ≤ s) (hs' : s < 1) :
    0 ≤ localizedLevelRate r s := by
  unfold localizedLevelRate
    MetricCodes.Spherical.SidelnikovLocalization.localizedEnvelope
  apply le_csInf (Set.Nonempty.image _ (Set.nonempty_Icc.mpr hs))
  rintro _ ⟨t, ht, rfl⟩
  exact add_nonneg (levelRate_nonneg_all r t)
    (MetricCodes.Spherical.SidelnikovLocalization.sliceCost_nonneg ht.2 hs')

theorem localizedHierarchyRate_le_level {r : ℕ} {s : ℝ}
    (hs : 0 ≤ s) (hs' : s < 1) :
    localizedHierarchyRate s ≤ localizedLevelRate r s := by
  unfold localizedHierarchyRate
  apply csInf_le
  · refine ⟨0, ?_⟩
    rintro _ ⟨j, rfl⟩
    exact localizedLevelRate_nonneg hs hs'
  · exact ⟨r, rfl⟩

theorem localizedHierarchyRate_lt_level_one_of_level_two
    {s : ℝ} (hs : 0 ≤ s) (hs' : s < 1)
    (hstrict : localizedLevelRate 2 s < localizedLevelRate 1 s) :
    localizedHierarchyRate s < localizedLevelRate 1 s :=
  (localizedHierarchyRate_le_level (r := 2) hs hs').trans_lt hstrict

theorem sphericalCodeRate_le_localizedHierarchyRate_of_codeBound
    (hcode : FixedLevelHierarchyCodeBound)
    {s : ℝ} (hs : 0 < s) (hs' : s < 1) :
    sphericalCodeRate s ≤ localizedHierarchyRate s := by
  simpa [localizedHierarchyRate, localizedLevelRate] using
    (sphericalCodeRate_le_localizedHierarchyInf hcode hs hs')

theorem localizedLevelRate_zero_eq_classicalLocalizedRate
    {s : ℝ} (_hs : 0 ≤ s) (hs' : s < 1) :
    localizedLevelRate 0 s = classicalLocalizedRate s := by
  unfold localizedLevelRate classicalLocalizedRate
    MetricCodes.Spherical.SidelnikovLocalization.localizedEnvelope
  congr 1
  ext z
  constructor
  · rintro ⟨t, ht, rfl⟩
    refine ⟨t, ht, ?_⟩
    change
      MetricCodes.sphericalEntropy (MetricCodes.classicalThreshold t) +
          MetricCodes.Spherical.SidelnikovLocalization.sliceCost s t =
        levelRate 0 t +
          MetricCodes.Spherical.SidelnikovLocalization.sliceCost s t
    rw [levelRate_zero_eq_classical ht.1 (lt_of_le_of_lt ht.2 hs')]
  · rintro ⟨t, ht, rfl⟩
    refine ⟨t, ht, ?_⟩
    change
      levelRate 0 t +
          MetricCodes.Spherical.SidelnikovLocalization.sliceCost s t =
        MetricCodes.sphericalEntropy (MetricCodes.classicalThreshold t) +
          MetricCodes.Spherical.SidelnikovLocalization.sliceCost s t
    rw [levelRate_zero_eq_classical ht.1 (lt_of_le_of_lt ht.2 hs')]

theorem localizedLevelRate_one_lt_localizedRowRate
    {s : ℝ} (hs : 0 < s) (hs' : s < 1) :
    localizedLevelRate 1 s < localizedRowRate s := by
  unfold localizedLevelRate localizedRowRate
  exact localized_level_one_lt_row_of_lowerSemicontinuous hs hs'
    (variationalRate_lowerSemicontinuousOn_Icc hs hs')

theorem localizedRowRate_lt_localizedLevelRate_zero
    {s : ℝ} (hs : 0 < s) (hs' : s < 1) :
    localizedRowRate s < localizedLevelRate 0 s := by
  unfold localizedRowRate localizedLevelRate
  exact localized_row_lt_level_zero hs hs'

theorem strict_hierarchy_of_components
    {s : ℝ} (hs : 0 < s) (hs' : s < 1)
    (hlevel : ∀ r : ℕ, levelRate (r + 1) s < levelRate r s)
    (hlocalized : ∀ r : ℕ,
      localizedLevelRate (r + 1) s < localizedLevelRate r s)
    (hcode : sphericalCodeRate s ≤ localizedHierarchyRate s)
    (hrow : localizedLevelRate 1 s < localizedRowRate s)
    (hclassical : localizedRowRate s < localizedLevelRate 0 s) :
    (∀ r : ℕ,
      levelRate (r + 1) s < levelRate r s ∧
        localizedLevelRate (r + 1) s < localizedLevelRate r s) ∧
      sphericalCodeRate s ≤ localizedHierarchyRate s ∧
      localizedHierarchyRate s < localizedLevelRate 1 s ∧
      localizedLevelRate 1 s < localizedRowRate s ∧
      localizedRowRate s < localizedLevelRate 0 s ∧
      localizedLevelRate 0 s = classicalLocalizedRate s := by
  refine ⟨fun r => ⟨hlevel r, hlocalized r⟩,
    hcode, ?_, hrow, hclassical,
    localizedLevelRate_zero_eq_classicalLocalizedRate hs.le hs'⟩
  exact localizedHierarchyRate_lt_level_one_of_level_two hs.le hs'
    (hlocalized 1)

end

noncomputable section

set_option autoImplicit false

theorem localizedLevelRate_succ_lt_of_compactifiedCertificateClosure
    {r : ℕ} {s : ℝ} (hs : 0 < s) (hs' : s < 1)
    (hstrict : ∀ t ∈ Set.Ioc (0 : ℝ) s,
      levelRate (r + 1) t < levelRate r t)
    (hclosure : FixedLevelCompactifiedCertificateClosure r) :
    localizedLevelRate (r + 1) s < localizedLevelRate r s := by
  change
    MetricCodes.Spherical.SidelnikovLocalization.localizedEnvelope
        (levelRate (r + 1)) s <
      MetricCodes.Spherical.SidelnikovLocalization.localizedEnvelope
        (levelRate r) s
  exact localizedEnvelope_levelRate_succ_lt_of_lowerSemicontinuous hs hs'
    (levelRate_lowerSemicontinuousOn_of_compactifiedCertificateClosure
      hs.le hs' hclosure)
    hstrict

theorem strict_hierarchy_of_codeBound_pointwiseStrict_and_compactifiedClosure
    {s : ℝ} (hs : 0 < s) (hs' : s < 1)
    (hcode : FixedLevelHierarchyCodeBound)
    (hlevel : ∀ (r : ℕ) (t : ℝ), 0 < t → t ≤ s →
      levelRate (r + 1) t < levelRate r t)
    (hclosure : ∀ r : ℕ, FixedLevelCompactifiedCertificateClosure r) :
    (∀ r : ℕ,
      levelRate (r + 1) s < levelRate r s ∧
        localizedLevelRate (r + 1) s < localizedLevelRate r s) ∧
      sphericalCodeRate s ≤ localizedHierarchyRate s ∧
      localizedHierarchyRate s < localizedLevelRate 1 s ∧
      localizedLevelRate 1 s < localizedRowRate s ∧
      localizedRowRate s < localizedLevelRate 0 s ∧
      localizedLevelRate 0 s = classicalLocalizedRate s := by
  apply strict_hierarchy_of_components hs hs'
  · intro r
    exact hlevel r s hs le_rfl
  · intro r
    exact localizedLevelRate_succ_lt_of_compactifiedCertificateClosure
      hs hs' (fun t ht => hlevel r t ht.1 ht.2) (hclosure r)
  · exact sphericalCodeRate_le_localizedHierarchyRate_of_codeBound
      hcode hs hs'
  · exact localizedLevelRate_one_lt_localizedRowRate hs hs'
  · exact localizedRowRate_lt_localizedLevelRate_zero hs hs'

theorem strict_hierarchy_of_codeBound_strictLevelRates_and_compactifiedClosure
    (hcode : FixedLevelHierarchyCodeBound)
    (hlevel : ∀ (r : ℕ) {t : ℝ}, 0 < t → t < 1 →
      levelRate (r + 1) t < levelRate r t)
    (hclosure : ∀ r : ℕ, FixedLevelCompactifiedCertificateClosure r)
    {s : ℝ} (hs : 0 < s) (hs' : s < 1) :
    (∀ r : ℕ,
      levelRate (r + 1) s < levelRate r s ∧
        localizedLevelRate (r + 1) s < localizedLevelRate r s) ∧
      sphericalCodeRate s ≤ localizedHierarchyRate s ∧
      localizedHierarchyRate s < localizedLevelRate 1 s ∧
      localizedLevelRate 1 s < localizedRowRate s ∧
      localizedRowRate s < localizedLevelRate 0 s ∧
      localizedLevelRate 0 s = classicalLocalizedRate s := by
  apply strict_hierarchy_of_codeBound_pointwiseStrict_and_compactifiedClosure
    hs hs' hcode (hclosure := hclosure)
  intro r t ht hts
  exact hlevel r ht (lt_of_le_of_lt hts hs')

theorem strict_hierarchy_of_fixedLevelCodeBound
    (hcode : FixedLevelHierarchyCodeBound)
    {s : ℝ} (hs : 0 < s) (hs' : s < 1) :
    (∀ r : ℕ,
      levelRate (r + 1) s < levelRate r s ∧
        localizedLevelRate (r + 1) s < localizedLevelRate r s) ∧
      sphericalCodeRate s ≤ localizedHierarchyRate s ∧
      localizedHierarchyRate s < localizedLevelRate 1 s ∧
      localizedLevelRate 1 s < localizedRowRate s ∧
      localizedRowRate s < localizedLevelRate 0 s ∧
      localizedLevelRate 0 s = classicalLocalizedRate s := by
  exact strict_hierarchy_of_codeBound_strictLevelRates_and_compactifiedClosure
    hcode (fun r {t} ht ht' => levelRate_succ_lt (r := r) (s := t) ht ht')
    fixedLevelCompactifiedCertificateClosure hs hs'

end

noncomputable section

open Filter Topology
open scoped Topology

theorem main_general_of_actualCodeBound
    (hcode : FixedLevelHierarchyCodeBound)
    {s : ℝ} (hs : 0 < s) (hs' : s < 1) :
    (∀ {r : ℕ} {R : ℝ}
      (a : Fin (r + 1) → ℝ) (b : Fin r → ℝ),
      Interlacing a b → s < 2 * Gamma a b → Phi a b < R →
        ∀ᶠ n : ℕ in atTop, ∀ C : SpherePacking.SphericalCode n s,
          (C.points.card : ℝ) < (2 : ℝ) ^ (R * (n : ℝ))) ∧
      sphericalCodeRate s ≤ closedHierarchyVariationalRate s := by
  constructor
  · intro r R a b hinter hspectral hR
    exact hcode hs hs' a b hinter hspectral hR
  · exact sphericalCodeRate_le_closedHierarchyVariationalRate_of_code_bound
      hcode hs hs'

theorem strict_hierarchy_of_actualCodeBound
    (hcode : FixedLevelHierarchyCodeBound)
    {s : ℝ} (hs : 0 < s) (hs' : s < 1) :
    (∀ r : ℕ,
      levelRate (r + 1) s < levelRate r s ∧
        localizedLevelRate (r + 1) s < localizedLevelRate r s) ∧
      sphericalCodeRate s ≤ localizedHierarchyRate s ∧
      localizedHierarchyRate s < localizedLevelRate 1 s ∧
      localizedLevelRate 1 s < localizedRowRate s ∧
      localizedRowRate s < localizedLevelRate 0 s ∧
      localizedLevelRate 0 s = classicalLocalizedRate s :=
  strict_hierarchy_of_fixedLevelCodeBound hcode hs hs'

end

end HigherHierarchy

noncomputable section

open Polynomial Function Module
open scoped BigOperators Nat

namespace AssociatedGegenbauer

def normalizedSequence (n : ℕ) (hn : 2 ≤ n) : Polynomial.Sequence ℝ where
  elems' := SpherePacking.Gegenbauer.normalized n
  degree_eq' := by
    intro i
    have hne : SpherePacking.Gegenbauer.normalized n i ≠ 0 := by
      intro hzero
      have hone := SpherePacking.Gegenbauer.normalized_eval_one hn i
      simp [hzero] at hone
    rw [Polynomial.degree_eq_natDegree hne,
      SpherePacking.Gegenbauer.normalized_natDegree hn i]

theorem normalizedSequence_leadingCoeff_isUnit
    (n : ℕ) (hn : 2 ≤ n) (i : ℕ) :
    IsUnit ((normalizedSequence n hn i).leadingCoeff) := by
  apply isUnit_iff_ne_zero.mpr
  exact Polynomial.leadingCoeff_ne_zero.mpr
    (Polynomial.Sequence.ne_zero (normalizedSequence n hn) i)

def normalizedBasis (n : ℕ) (hn : 2 ≤ n) :
    Basis ℕ ℝ (Polynomial ℝ) :=
  (normalizedSequence n hn).basis
    (normalizedSequence_leadingCoeff_isUnit n hn)

def coefficient (n : ℕ) (hn : 2 ≤ n)
    (r : ℕ) (p : Polynomial ℝ) : ℝ :=
  ((normalizedBasis n hn).repr p) r

def derivativeValue (n i j : ℕ) (t : ℝ) : ℝ :=
  ((Polynomial.derivative^[j])
    (SpherePacking.Gegenbauer.normalized n i)).eval t

def generatorTerm (n i k : ℕ) (t : ℝ) (l : ℕ) : Polynomial ℝ :=
  Polynomial.C
    (((k.choose l : ℕ) : ℝ) ^ 2 *
      (l.factorial : ℝ) *
      (-(1 - t ^ 2)) ^ (k - l) *
      derivativeValue n i (2 * k - l) t) *
    (Polynomial.C t + Polynomial.X) ^ l

def generator (n i k : ℕ) (t : ℝ) : Polynomial ℝ :=
  Polynomial.C
      (((k.factorial : ℝ) * derivativeValue n i k 1)⁻¹) *
    ∑ l ∈ Finset.range (k + 1), generatorTerm n i k t l

def theta (n : ℕ) (hn : 4 ≤ n)
    (i k r : ℕ) (t : ℝ) : ℝ :=
  coefficient (n - 2) (by omega) r (generator n i k t) /
    coefficient (n - 2) (by omega) r ((1 + Polynomial.X) ^ k)

end AssociatedGegenbauer

end

noncomputable section

open scoped BigOperators InnerProductSpace

namespace FirstFibreContractions

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def residual (x v : E) : E := v - ⟪x, v⟫_ℝ • x

end FirstFibreContractions

namespace AssociatedOverlap

open SpherePacking

theorem polynomialInner_sub_right
    (n : ℕ) (p q r : MvPolynomial (Fin n) ℝ) :
    SpherePacking.Fischer.polynomialInner n p (q - r) =
      SpherePacking.Fischer.polynomialInner n p q -
        SpherePacking.Fischer.polynomialInner n p r := by
  rw [SpherePacking.Fischer.polynomialInner_comm n p (q - r),
    SpherePacking.fischer_polynomialInner_sub_left,
    SpherePacking.Fischer.polynomialInner_comm n q p,
    SpherePacking.Fischer.polynomialInner_comm n r p]

theorem eval_axisPolynomial
    {n : ℕ} (x y : SpherePacking.Euclidean n) :
    MvPolynomial.eval (fun i => x i)
        (SpherePacking.axisPolynomial n y) =
      ⟪x, y⟫_ℝ := by
  classical
  simp [SpherePacking.axisPolynomial, PiLp.inner_apply,
    mul_comm]

end AssociatedOverlap

end

noncomputable section

set_option autoImplicit false

open scoped BigOperators InnerProductSpace

namespace AssociatedAxisTransport

def commonAxisReflection {n : ℕ}
    (x y : SpherePacking.Euclidean n) :
    SpherePacking.Euclidean n ≃ₗᵢ[ℝ] SpherePacking.Euclidean n :=
  Submodule.reflection (ℝ ∙ (x - y))ᗮ

theorem commonAxisReflection_apply_left {n : ℕ}
    (x y : SpherePacking.Euclidean n)
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    commonAxisReflection x y x = y := by
  exact Submodule.reflection_sub (hx.trans hy.symm)

end AssociatedAxisTransport

end

noncomputable section

open scoped BigOperators InnerProductSpace

namespace OrthogonalPolynomialTransport

def polynomialMap {n : ℕ}
    (U : SpherePacking.Euclidean n ≃ₗᵢ[ℝ]
      SpherePacking.Euclidean n) :
    MvPolynomial (Fin n) ℝ →ₐ[ℝ] MvPolynomial (Fin n) ℝ :=
  MvPolynomial.aeval (fun i : Fin n =>
    SpherePacking.axisPolynomial n
      (U (EuclideanSpace.single i (1 : ℝ))))

@[simp] theorem polynomialMap_X {n : ℕ}
    (U : SpherePacking.Euclidean n ≃ₗᵢ[ℝ]
      SpherePacking.Euclidean n) (i : Fin n) :
    polynomialMap U (MvPolynomial.X i) =
      SpherePacking.axisPolynomial n
        (U (EuclideanSpace.single i (1 : ℝ))) := by
  exact MvPolynomial.aeval_X _ i

theorem eval_polynomialMap {n : ℕ}
    (U : SpherePacking.Euclidean n ≃ₗᵢ[ℝ]
      SpherePacking.Euclidean n)
    (p : MvPolynomial (Fin n) ℝ)
    (x : SpherePacking.Euclidean n) :
    MvPolynomial.eval (fun i : Fin n => x i) (polynomialMap U p) =
      MvPolynomial.eval (fun i : Fin n => (U.symm x) i) p := by
  classical
  induction p using MvPolynomial.induction_on with
  | C c =>
      simp
  | add p q hp hq =>
      simp only [map_add, hp, hq]
  | mul_X p i hp =>
      simp only [map_mul, polynomialMap_X, MvPolynomial.eval_X, hp]
      congr 1
      rw [MetricCodes.Spherical.AssociatedOverlap.eval_axisPolynomial]
      have hinner := U.inner_map_map (U.symm x)
        (EuclideanSpace.single i (1 : ℝ))
      simp only [U.apply_symm_apply] at hinner
      calc
        ⟪x, U (EuclideanSpace.single i (1 : ℝ))⟫_ℝ =
          ⟪U.symm x, EuclideanSpace.single i (1 : ℝ)⟫_ℝ := hinner
        _ = _ := by simp [EuclideanSpace.inner_single_right]

theorem polynomialMap_axisPolynomial {n : ℕ}
    (U : SpherePacking.Euclidean n ≃ₗᵢ[ℝ]
      SpherePacking.Euclidean n)
    (x : SpherePacking.Euclidean n) :
    polynomialMap U (SpherePacking.axisPolynomial n x) =
      SpherePacking.axisPolynomial n (U x) := by
  apply MvPolynomial.funext
  intro coordinates
  let z : SpherePacking.Euclidean n := WithLp.toLp 2 coordinates
  change MvPolynomial.eval (fun i : Fin n => z i)
      (polynomialMap U (SpherePacking.axisPolynomial n x)) =
    MvPolynomial.eval (fun i : Fin n => z i)
      (SpherePacking.axisPolynomial n (U x))
  rw [eval_polynomialMap,
    MetricCodes.Spherical.AssociatedOverlap.eval_axisPolynomial,
    MetricCodes.Spherical.AssociatedOverlap.eval_axisPolynomial]
  simpa using (U.inner_map_map (U.symm z) x).symm

theorem polynomialMap_comp {n : ℕ}
    (U V : SpherePacking.Euclidean n ≃ₗᵢ[ℝ]
      SpherePacking.Euclidean n) :
    (polynomialMap U).comp (polynomialMap V) =
      polynomialMap (V.trans U) := by
  apply MvPolynomial.algHom_ext
  intro i
  apply MvPolynomial.funext
  intro coordinates
  let x : SpherePacking.Euclidean n := WithLp.toLp 2 coordinates
  change
    MvPolynomial.eval (fun j : Fin n => x j)
      ((polynomialMap U) ((polynomialMap V) (MvPolynomial.X i))) =
      MvPolynomial.eval (fun j : Fin n => x j)
        (polynomialMap (V.trans U) (MvPolynomial.X i))
  rw [eval_polynomialMap, eval_polynomialMap, eval_polynomialMap]
  simp

theorem polynomialMap_refl (n : ℕ) :
    polynomialMap (LinearIsometryEquiv.refl ℝ
      (SpherePacking.Euclidean n)) = AlgHom.id ℝ _ := by
  apply MvPolynomial.algHom_ext
  intro i
  apply MvPolynomial.funext
  intro coordinates
  let x : SpherePacking.Euclidean n := WithLp.toLp 2 coordinates
  change
    MvPolynomial.eval (fun j : Fin n => x j)
      (polynomialMap (LinearIsometryEquiv.refl ℝ
        (SpherePacking.Euclidean n)) (MvPolynomial.X i)) =
      MvPolynomial.eval (fun j : Fin n => x j) (MvPolynomial.X i)
  rw [eval_polynomialMap]
  rfl

def polynomialEquiv {n : ℕ}
    (U : SpherePacking.Euclidean n ≃ₗᵢ[ℝ]
      SpherePacking.Euclidean n) :
    MvPolynomial (Fin n) ℝ ≃ₐ[ℝ] MvPolynomial (Fin n) ℝ where
  toFun := polynomialMap U
  invFun := polynomialMap U.symm
  left_inv p := by
    have hcomp := polynomialMap_comp U.symm U
    have htrans : U.trans U.symm =
        LinearIsometryEquiv.refl ℝ (SpherePacking.Euclidean n) := by
      ext x
      simp
    rw [htrans, polynomialMap_refl] at hcomp
    exact DFunLike.congr_fun hcomp p
  right_inv p := by
    have hcomp := polynomialMap_comp U U.symm
    have htrans : U.symm.trans U =
        LinearIsometryEquiv.refl ℝ (SpherePacking.Euclidean n) := by
      ext x
      simp
    rw [htrans, polynomialMap_refl] at hcomp
    exact DFunLike.congr_fun hcomp p
  map_mul' := map_mul (polynomialMap U)
  map_add' := map_add (polynomialMap U)
  commutes' := (polynomialMap U).commutes

theorem polynomialMap_isHomogeneous {n k : ℕ}
    (U : SpherePacking.Euclidean n ≃ₗᵢ[ℝ]
      SpherePacking.Euclidean n)
    (p : MvPolynomial (Fin n) ℝ)
    (hp : p.IsHomogeneous k) :
    (polynomialMap U p).IsHomogeneous k := by
  change (MvPolynomial.aeval
    (fun i : Fin n => SpherePacking.axisPolynomial n
      (U (EuclideanSpace.single i (1 : ℝ)))) p).IsHomogeneous k
  simpa only [one_mul] using hp.aeval _
    (fun i => SpherePacking.axisPolynomial_isHomogeneous
      (U (EuclideanSpace.single i (1 : ℝ))))

theorem directionalDerivative_X {n : ℕ}
    (x : SpherePacking.Euclidean n) (i : Fin n) :
    SpherePacking.directionalDerivative n x (MvPolynomial.X i) =
      MvPolynomial.C (x i) := by
  classical
  simp [SpherePacking.directionalDerivative_apply, Pi.single_apply,
    MvPolynomial.smul_eq_C_mul]

theorem directionalDerivative_polynomialMap {n : ℕ}
    (U : SpherePacking.Euclidean n ≃ₗᵢ[ℝ]
      SpherePacking.Euclidean n)
    (x : SpherePacking.Euclidean n)
    (p : MvPolynomial (Fin n) ℝ) :
    SpherePacking.directionalDerivative n (U x) (polynomialMap U p) =
      polynomialMap U (SpherePacking.directionalDerivative n x p) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C c =>
      simp [SpherePacking.directionalDerivative_apply]
  | add p q hp hq =>
      simp only [map_add, hp, hq]
  | mul_X p i hp =>
      rw [map_mul, polynomialMap_X,
        SpherePacking.directionalDerivative_mul, hp,
        SpherePacking.directionalDerivative_axisPolynomial,
        U.inner_map_map, EuclideanSpace.inner_single_right]
      simp only [one_mul]
      rw [SpherePacking.directionalDerivative_mul,
        directionalDerivative_X, map_add, map_mul, map_mul,
        polynomialMap_X]
      simp

theorem rotatedCoordinate_orthogonality {n : ℕ}
    (U : SpherePacking.Euclidean n ≃ₗᵢ[ℝ]
      SpherePacking.Euclidean n)
    (j k : Fin n) :
    (∑ i : Fin n,
      (U (EuclideanSpace.single i (1 : ℝ))) j *
        (U (EuclideanSpace.single i (1 : ℝ))) k) =
      if j = k then 1 else 0 := by
  classical
  let b := (EuclideanSpace.basisFun (Fin n) ℝ).map U
  have h := b.sum_inner_mul_inner
    (EuclideanSpace.single j (1 : ℝ))
    (EuclideanSpace.single k (1 : ℝ))
  simpa [b, EuclideanSpace.basisFun_apply,
    EuclideanSpace.inner_single_left,
    EuclideanSpace.inner_single_right, PiLp.single_apply, eq_comm] using h

theorem directionalDerivative_single {n : ℕ}
    (i : Fin n) (p : MvPolynomial (Fin n) ℝ) :
    SpherePacking.directionalDerivative n
      (EuclideanSpace.single i (1 : ℝ)) p =
      MvPolynomial.pderiv i p := by
  classical
  simp [SpherePacking.directionalDerivative_apply, PiLp.single_apply]

theorem coeff_zero_polynomialMap {n : ℕ}
    (U : SpherePacking.Euclidean n ≃ₗᵢ[ℝ]
      SpherePacking.Euclidean n)
    (p : MvPolynomial (Fin n) ℝ) :
    MvPolynomial.coeff 0 (polynomialMap U p) =
      MvPolynomial.coeff 0 p := by
  have h := eval_polynomialMap U p (0 : SpherePacking.Euclidean n)
  simp only [map_zero, PiLp.zero_apply] at h
  simpa only [MvPolynomial.eval_zero', MvPolynomial.constantCoeff_eq]
    using h

theorem polynomialInner_polynomialMap {n : ℕ}
    (U : SpherePacking.Euclidean n ≃ₗᵢ[ℝ]
      SpherePacking.Euclidean n)
    (p q : MvPolynomial (Fin n) ℝ) :
    SpherePacking.Fischer.polynomialInner n
        (polynomialMap U p) (polynomialMap U q) =
      SpherePacking.Fischer.polynomialInner n p q := by
  classical
  induction p using MvPolynomial.induction_on generalizing q with
  | C c =>
      simp [SpherePacking.Fischer.polynomialInner,
        coeff_zero_polynomialMap]
  | add p r hp hr =>
      rw [map_add,
        SpherePacking.Fischer.polynomialInner_add_left,
        SpherePacking.Fischer.polynomialInner_add_left, hp, hr]
  | mul_X p i hp =>
      rw [map_mul, polynomialMap_X,
        mul_comm (polynomialMap U p), mul_comm p,
        SpherePacking.Fischer.polynomialInner_axis_directional,
        directionalDerivative_polynomialMap, hp,
        directionalDerivative_single,
        SpherePacking.Fischer.polynomialInner_X_mul]

end OrthogonalPolynomialTransport

end

namespace HigherHarmonicYoung

noncomputable section

set_option autoImplicit false

open scoped BigOperators

abbrev PolynomialSpace (r n : ℕ) :=
  MvPolynomial (Fin ((r + 1) * n)) ℝ

def variableIndex {r n : ℕ} (i : Fin (r + 1)) (j : Fin n) :
    Fin ((r + 1) * n) :=
  finProdFinEquiv (i, j)

theorem variableIndex_injective {r n : ℕ} :
    Function.Injective
      (fun z : Fin (r + 1) × Fin n => variableIndex z.1 z.2) := by
  exact finProdFinEquiv.injective

def rowEuler (r n : ℕ) (i : Fin (r + 1)) :
    PolynomialSpace r n →ₗ[ℝ] PolynomialSpace r n :=
  ∑ j : Fin n,
    (LinearMap.mulLeft ℝ (MvPolynomial.X (variableIndex i j))).comp
      (MvPolynomial.pderiv (variableIndex i j)).toLinearMap

@[simp] theorem rowEuler_apply
    {r n : ℕ} (i : Fin (r + 1)) (p : PolynomialSpace r n) :
    rowEuler r n i p =
      ∑ j : Fin n,
        MvPolynomial.X (variableIndex i j) *
          MvPolynomial.pderiv (variableIndex i j) p := by
  simp [rowEuler]

def traceOperator (r n : ℕ) (i j : Fin (r + 1)) :
    PolynomialSpace r n →ₗ[ℝ] PolynomialSpace r n :=
  ∑ k : Fin n,
    (MvPolynomial.pderiv (variableIndex i k)).toLinearMap.comp
      (MvPolynomial.pderiv (variableIndex j k)).toLinearMap

@[simp] theorem traceOperator_apply
    {r n : ℕ} (i j : Fin (r + 1)) (p : PolynomialSpace r n) :
    traceOperator r n i j p =
      ∑ k : Fin n,
        MvPolynomial.pderiv (variableIndex i k)
          (MvPolynomial.pderiv (variableIndex j k) p) := by
  simp [traceOperator]

theorem traceOperator_comm
    {r n : ℕ} (i j : Fin (r + 1)) :
    traceOperator r n i j = traceOperator r n j i := by
  apply LinearMap.ext
  intro p
  simp_rw [traceOperator_apply]
  apply Finset.sum_congr rfl
  intro k _
  exact SpherePacking.mvPolynomial_pderiv_commute
    (variableIndex i k) (variableIndex j k) p

def polarization (r n : ℕ) (i j : Fin (r + 1)) :
    PolynomialSpace r n →ₗ[ℝ] PolynomialSpace r n :=
  ∑ k : Fin n,
    (LinearMap.mulLeft ℝ (MvPolynomial.X (variableIndex i k))).comp
      (MvPolynomial.pderiv (variableIndex j k)).toLinearMap

@[simp] theorem polarization_apply
    {r n : ℕ} (i j : Fin (r + 1)) (p : PolynomialSpace r n) :
    polarization r n i j p =
      ∑ k : Fin n,
        MvPolynomial.X (variableIndex i k) *
          MvPolynomial.pderiv (variableIndex j k) p := by
  simp [polarization]

@[simp] theorem polarization_self
    {r n : ℕ} (i : Fin (r + 1)) :
    polarization r n i i = rowEuler r n i := rfl

def rowWeightSubmodule {r n : ℕ} (lam : Fin (r + 1) → ℕ) :
    Submodule ℝ (PolynomialSpace r n) :=
  ⨅ i : Fin (r + 1),
    (rowEuler r n i - (lam i : ℝ) • LinearMap.id).ker

@[simp] theorem mem_rowWeightSubmodule
    {r n : ℕ} (lam : Fin (r + 1) → ℕ) (p : PolynomialSpace r n) :
    p ∈ rowWeightSubmodule lam ↔
      ∀ i : Fin (r + 1), rowEuler r n i p = (lam i : ℝ) • p := by
  simp [rowWeightSubmodule, sub_eq_zero]

def traceFreeSubmodule (r n : ℕ) :
    Submodule ℝ (PolynomialSpace r n) :=
  ⨅ i : Fin (r + 1), ⨅ j : Fin (r + 1),
    (traceOperator r n i j).ker

@[simp] theorem mem_traceFreeSubmodule
    {r n : ℕ} (p : PolynomialSpace r n) :
    p ∈ traceFreeSubmodule r n ↔
      ∀ i j : Fin (r + 1), traceOperator r n i j p = 0 := by
  simp [traceFreeSubmodule]

def highestWeightSubmodule (r n : ℕ) :
    Submodule ℝ (PolynomialSpace r n) :=
  ⨅ i : Fin (r + 1), ⨅ j : Fin (r + 1), ⨅ (_ : i < j),
    (polarization r n i j).ker

@[simp] theorem mem_highestWeightSubmodule
    {r n : ℕ} (p : PolynomialSpace r n) :
    p ∈ highestWeightSubmodule r n ↔
      ∀ i j : Fin (r + 1), i < j → polarization r n i j p = 0 := by
  simp [highestWeightSubmodule]

def harmonicYoungSubmodule {r n : ℕ} (lam : Fin (r + 1) → ℕ) :
    Submodule ℝ (PolynomialSpace r n) :=
  MvPolynomial.homogeneousSubmodule
    (Fin ((r + 1) * n)) ℝ (∑ i, lam i) ⊓
      (rowWeightSubmodule lam ⊓
        (traceFreeSubmodule r n ⊓ highestWeightSubmodule r n))

@[simp] theorem mem_harmonicYoungSubmodule
    {r n : ℕ} (lam : Fin (r + 1) → ℕ) (p : PolynomialSpace r n) :
    p ∈ harmonicYoungSubmodule lam ↔
      p.IsHomogeneous (∑ i, lam i) ∧
        (∀ i : Fin (r + 1), rowEuler r n i p = (lam i : ℝ) • p) ∧
        (∀ i j : Fin (r + 1), traceOperator r n i j p = 0) ∧
        (∀ i j : Fin (r + 1), i < j → polarization r n i j p = 0) := by
  simp [harmonicYoungSubmodule]

abbrev HarmonicYoungSpace {r n : ℕ} (lam : Fin (r + 1) → ℕ) :=
  harmonicYoungSubmodule (n := n) lam

instance harmonicYoungSpace_finiteDimensional
    {r n : ℕ} (lam : Fin (r + 1) → ℕ) :
    FiniteDimensional ℝ (HarmonicYoungSpace (n := n) lam) := by
  let f : HarmonicYoungSpace (n := n) lam →ₗ[ℝ]
      MvPolynomial.homogeneousSubmodule
        (Fin ((r + 1) * n)) ℝ (∑ i, lam i) :=
    Submodule.inclusion (fun _ hp => hp.1)
  apply FiniteDimensional.of_injective f
  intro p q hpq
  apply Subtype.ext
  exact congrArg
    (fun z : MvPolynomial.homogeneousSubmodule
      (Fin ((r + 1) * n)) ℝ (∑ i, lam i) =>
        (z : PolynomialSpace r n)) hpq

abbrev RowEuclideanSpace (r n : ℕ) :=
  PiLp 2 (fun _ : Fin (r + 1) => SpherePacking.Euclidean n)

def rowEuclideanEquiv (r n : ℕ) :
    SpherePacking.Euclidean ((r + 1) * n) ≃ₗᵢ[ℝ]
      RowEuclideanSpace r n :=
  (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ
    (finProdFinEquiv.symm.trans
      (Equiv.sigmaEquivProd (Fin (r + 1)) (Fin n)).symm)).trans
    (LinearIsometryEquiv.piLpCurry ℝ 2
      (fun _ : Fin (r + 1) => fun _ : Fin n => ℝ))

theorem rowEuclideanEquiv_apply
    {r n : ℕ} (x : SpherePacking.Euclidean ((r + 1) * n))
    (i : Fin (r + 1)) (j : Fin n) :
    rowEuclideanEquiv r n x i j = x (variableIndex i j) := by
  rfl

theorem rowEuclideanEquiv_symm_apply
    {r n : ℕ} (x : RowEuclideanSpace r n)
    (i : Fin (r + 1)) (j : Fin n) :
    (rowEuclideanEquiv r n).symm x (variableIndex i j) = x i j := by
  have h := congrArg (fun y : RowEuclideanSpace r n => y i j)
    ((rowEuclideanEquiv r n).apply_symm_apply x)
  simpa only [rowEuclideanEquiv_apply] using h

def blockIsometry {r n : ℕ}
    (U : SpherePacking.Euclidean n ≃ₗᵢ[ℝ]
      SpherePacking.Euclidean n) :
    SpherePacking.Euclidean ((r + 1) * n) ≃ₗᵢ[ℝ]
      SpherePacking.Euclidean ((r + 1) * n) :=
  (rowEuclideanEquiv r n).trans
    ((LinearIsometryEquiv.piLpCongrRight 2
      (fun _ : Fin (r + 1) => U)).trans
      (rowEuclideanEquiv r n).symm)

theorem blockIsometry_apply
    {r n : ℕ}
    (U : SpherePacking.Euclidean n ≃ₗᵢ[ℝ]
      SpherePacking.Euclidean n)
    (x : SpherePacking.Euclidean ((r + 1) * n))
    (i : Fin (r + 1)) (j : Fin n) :
    blockIsometry (r := r) U x (variableIndex i j) =
      U (WithLp.toLp 2
        (fun k : Fin n => x (variableIndex i k))) j := by
  unfold blockIsometry
  rw [LinearIsometryEquiv.trans_apply,
    LinearIsometryEquiv.trans_apply, rowEuclideanEquiv_symm_apply]
  rfl

theorem row_of_single_same
    {r n : ℕ} (i : Fin (r + 1)) (j : Fin n) :
    WithLp.toLp 2
      (fun k : Fin n =>
        (EuclideanSpace.single (variableIndex i j) (1 : ℝ) :
          SpherePacking.Euclidean ((r + 1) * n))
            (variableIndex i k)) =
      (EuclideanSpace.single j (1 : ℝ) : SpherePacking.Euclidean n) := by
  ext k
  have hindex : variableIndex i k = variableIndex i j ↔ k = j := by
    constructor
    · intro h
      have hpair : (i, k) = (i, j) :=
        variableIndex_injective (r := r) (n := n) h
      exact congrArg Prod.snd hpair
    · rintro rfl
      rfl
  simp [EuclideanSpace.single, PiLp.single_apply, hindex]

theorem row_of_single_ne
    {r n : ℕ} (i h : Fin (r + 1)) (j : Fin n) (hne : h ≠ i) :
    WithLp.toLp 2
      (fun k : Fin n =>
        (EuclideanSpace.single (variableIndex i j) (1 : ℝ) :
          SpherePacking.Euclidean ((r + 1) * n))
            (variableIndex h k)) =
      (0 : SpherePacking.Euclidean n) := by
  ext k
  have hindex : variableIndex h k ≠ variableIndex i j := by
    intro heq
    have hpair : (h, k) = (i, j) :=
      variableIndex_injective (r := r) (n := n) heq
    exact hne (congrArg Prod.fst hpair)
  simp [EuclideanSpace.single, hindex]

theorem blockIsometry_single
    {r n : ℕ}
    (U : SpherePacking.Euclidean n ≃ₗᵢ[ℝ]
      SpherePacking.Euclidean n)
    (i h : Fin (r + 1)) (j k : Fin n) :
    blockIsometry (r := r) U
        (EuclideanSpace.single (variableIndex i j) (1 : ℝ))
          (variableIndex h k) =
      if h = i then U (EuclideanSpace.single j (1 : ℝ)) k else 0 := by
  rw [blockIsometry_apply]
  split_ifs with heq
  · subst h
    rw [row_of_single_same]
  · rw [row_of_single_ne i h j heq, map_zero]
    rfl

def polynomialAction {r n : ℕ}
    (U : SpherePacking.Euclidean n ≃ₗᵢ[ℝ]
      SpherePacking.Euclidean n) :
    PolynomialSpace r n ≃ₐ[ℝ] PolynomialSpace r n :=
  MetricCodes.Spherical.OrthogonalPolynomialTransport.polynomialEquiv
    (blockIsometry (r := r) U)

def rowVector {r n : ℕ} (i : Fin (r + 1))
    (v : SpherePacking.Euclidean n) :
    SpherePacking.Euclidean ((r + 1) * n) :=
  (rowEuclideanEquiv r n).symm (PiLp.single 2 i v)

theorem rowVector_apply
    {r n : ℕ} (i h : Fin (r + 1))
    (v : SpherePacking.Euclidean n) (k : Fin n) :
    rowVector i v (variableIndex h k) =
      if h = i then v k else 0 := by
  unfold rowVector
  rw [rowEuclideanEquiv_symm_apply]
  split_ifs with h
  · subst h
    simp
  · simp [h]

theorem blockIsometry_rowVector
    {r n : ℕ}
    (U : SpherePacking.Euclidean n ≃ₗᵢ[ℝ]
      SpherePacking.Euclidean n)
    (i : Fin (r + 1)) (v : SpherePacking.Euclidean n) :
    blockIsometry (r := r) U (rowVector i v) =
      rowVector i (U v) := by
  apply (rowEuclideanEquiv r n).injective
  ext h k
  simp [blockIsometry, rowVector, PiLp.single_apply]

def rowDirectionalDerivative (r n : ℕ)
    (i : Fin (r + 1)) (v : SpherePacking.Euclidean n) :
    PolynomialSpace r n →ₗ[ℝ] PolynomialSpace r n :=
  SpherePacking.directionalDerivative ((r + 1) * n) (rowVector i v)

@[simp] theorem rowDirectionalDerivative_apply
    {r n : ℕ} (i : Fin (r + 1))
    (v : SpherePacking.Euclidean n) (p : PolynomialSpace r n) :
    rowDirectionalDerivative r n i v p =
      ∑ k : Fin n, v k •
        MvPolynomial.pderiv (variableIndex i k) p := by
  classical
  rw [rowDirectionalDerivative,
    SpherePacking.directionalDerivative_apply]
  rw [← (finProdFinEquiv (m := r + 1) (n := n)).sum_comp]
  rw [Fintype.sum_prod_type]
  change
    (∑ h : Fin (r + 1), ∑ k : Fin n,
      rowVector i v (variableIndex h k) •
        MvPolynomial.pderiv (variableIndex h k) p) = _
  simp [rowVector_apply]

theorem rowDirectionalDerivative_polynomialAction
    {r n : ℕ}
    (U : SpherePacking.Euclidean n ≃ₗᵢ[ℝ]
      SpherePacking.Euclidean n)
    (i : Fin (r + 1)) (v : SpherePacking.Euclidean n)
    (p : PolynomialSpace r n) :
    rowDirectionalDerivative r n i (U v) (polynomialAction U p) =
      polynomialAction U (rowDirectionalDerivative r n i v p) := by
  change SpherePacking.directionalDerivative ((r + 1) * n)
      (rowVector i (U v))
      (MetricCodes.Spherical.OrthogonalPolynomialTransport.polynomialMap
        (blockIsometry U) p) =
    MetricCodes.Spherical.OrthogonalPolynomialTransport.polynomialMap
      (blockIsometry U)
      (SpherePacking.directionalDerivative ((r + 1) * n) (rowVector i v) p)
  rw [← blockIsometry_rowVector U i v]
  exact
    MetricCodes.Spherical.OrthogonalPolynomialTransport.directionalDerivative_polynomialMap
      (blockIsometry U)
      (rowVector i v) p

@[simp] theorem rowDirectionalDerivative_single
    {r n : ℕ} (i : Fin (r + 1)) (k : Fin n)
    (p : PolynomialSpace r n) :
    rowDirectionalDerivative r n i
      (EuclideanSpace.single k (1 : ℝ)) p =
      MvPolynomial.pderiv (variableIndex i k) p := by
  simp [rowDirectionalDerivative_apply, EuclideanSpace.single,
    PiLp.single_apply]

set_option maxHeartbeats 800000 in

theorem rotatedRowTrace
    {r n : ℕ}
    (U : SpherePacking.Euclidean n ≃ₗᵢ[ℝ]
      SpherePacking.Euclidean n)
    (i j : Fin (r + 1)) (p : PolynomialSpace r n) :
    (∑ k : Fin n,
      rowDirectionalDerivative r n i
        (U (EuclideanSpace.single k (1 : ℝ)))
        (rowDirectionalDerivative r n j
          (U (EuclideanSpace.single k (1 : ℝ))) p)) =
      traceOperator r n i j p := by
  classical
  simp_rw [rowDirectionalDerivative_apply]
  simp_rw [map_sum]
  simp_rw [(MvPolynomial.pderiv _).map_smul,
    Finset.smul_sum, smul_smul]
  calc
    _ = ∑ u : Fin n, ∑ v : Fin n,
        (∑ k : Fin n,
          (U (EuclideanSpace.single k (1 : ℝ))) u *
            (U (EuclideanSpace.single k (1 : ℝ))) v) •
          MvPolynomial.pderiv (variableIndex i u)
            (MvPolynomial.pderiv (variableIndex j v) p) := by
      simp_rw [Finset.sum_smul]
      rw [Finset.sum_comm]
      congr 1
      funext u
      rw [Finset.sum_comm]
    _ = _ := by
      simp [MetricCodes.Spherical.OrthogonalPolynomialTransport.rotatedCoordinate_orthogonality,
        traceOperator_apply]

theorem traceOperator_polynomialAction
    {r n : ℕ}
    (U : SpherePacking.Euclidean n ≃ₗᵢ[ℝ]
      SpherePacking.Euclidean n)
    (i j : Fin (r + 1)) (p : PolynomialSpace r n) :
    traceOperator r n i j (polynomialAction U p) =
      polynomialAction U (traceOperator r n i j p) := by
  classical
  calc
    traceOperator r n i j (polynomialAction U p) =
      ∑ k : Fin n,
        rowDirectionalDerivative r n i
          (U (EuclideanSpace.single k (1 : ℝ)))
          (rowDirectionalDerivative r n j
            (U (EuclideanSpace.single k (1 : ℝ)))
              (polynomialAction U p)) :=
      (rotatedRowTrace U i j (polynomialAction U p)).symm
    _ = ∑ k : Fin n,
          polynomialAction U
            (rowDirectionalDerivative r n i
              (EuclideanSpace.single k (1 : ℝ))
              (rowDirectionalDerivative r n j
                (EuclideanSpace.single k (1 : ℝ)) p)) := by
          apply Finset.sum_congr rfl
          intro k _
          rw [rowDirectionalDerivative_polynomialAction,
            rowDirectionalDerivative_polynomialAction]
    _ = polynomialAction U
          (∑ k : Fin n,
            rowDirectionalDerivative r n i
              (EuclideanSpace.single k (1 : ℝ))
              (rowDirectionalDerivative r n j
                (EuclideanSpace.single k (1 : ℝ)) p)) := by
          rw [map_sum]
    _ = polynomialAction U (traceOperator r n i j p) := by
          simp [traceOperator_apply]

end

noncomputable section

set_option autoImplicit false

open scoped BigOperators InnerProductSpace

def youngHomogeneousEmbedding {r n : ℕ}
    (lam : Fin (r + 1) → ℕ) :
    HarmonicYoungSpace (n := n) lam →ₗ[ℝ]
      SpherePacking.Fischer.Homogeneous ((r + 1) * n) (∑ i, lam i) :=
  Submodule.inclusion (fun _ hp => hp.1)

theorem youngHomogeneousEmbedding_injective {r n : ℕ}
    (lam : Fin (r + 1) → ℕ) :
    Function.Injective (youngHomogeneousEmbedding (n := n) lam) := by
  intro p q h
  apply Subtype.ext
  exact congrArg
    (fun z : SpherePacking.Fischer.Homogeneous ((r + 1) * n) (∑ i, lam i) =>
      (z : PolynomialSpace r n)) h

def youngCoefficientEmbedding {r n : ℕ}
    (lam : Fin (r + 1) → ℕ) :
    HarmonicYoungSpace (n := n) lam →ₗ[ℝ]
      SpherePacking.Fischer.CoefficientSpace
        ((r + 1) * n) (∑ i, lam i) :=
  (SpherePacking.Fischer.coefficientEmbedding
    ((r + 1) * n) (∑ i, lam i)).comp
      (youngHomogeneousEmbedding lam)

theorem youngCoefficientEmbedding_injective {r n : ℕ}
    (lam : Fin (r + 1) → ℕ) :
    Function.Injective (youngCoefficientEmbedding (n := n) lam) :=
  (SpherePacking.Fischer.coefficientEmbedding_injective
    ((r + 1) * n) (∑ i, lam i)).comp
      (youngHomogeneousEmbedding_injective lam)

def youngFischerInner {r n : ℕ}
    (lam : Fin (r + 1) → ℕ)
    (p q : HarmonicYoungSpace (n := n) lam) : ℝ :=
  SpherePacking.Fischer.homogeneousInner
    ((r + 1) * n) (∑ i, lam i)
      (youngHomogeneousEmbedding lam p)
      (youngHomogeneousEmbedding lam q)

theorem youngFischerInner_eq_polynomialInner {r n : ℕ}
    (lam : Fin (r + 1) → ℕ)
    (p q : HarmonicYoungSpace (n := n) lam) :
    youngFischerInner lam p q =
      SpherePacking.Fischer.polynomialInner ((r + 1) * n)
        (p : PolynomialSpace r n) (q : PolynomialSpace r n) := by
  exact SpherePacking.Fischer.homogeneousInner_eq_polynomialInner
    ((r + 1) * n) (∑ i, lam i)
      (youngHomogeneousEmbedding lam p)
      (youngHomogeneousEmbedding lam q)

@[implicit_reducible] def youngFischerCore {r n : ℕ}
    (lam : Fin (r + 1) → ℕ) :
    InnerProductSpace.Core ℝ (HarmonicYoungSpace (n := n) lam) :=
  SpherePacking.Fischer.embeddingInnerCore
    (youngCoefficientEmbedding lam)
      (youngCoefficientEmbedding_injective lam)

noncomputable instance instYoungFischerInner {r n : ℕ}
    (lam : Fin (r + 1) → ℕ) :
    Inner ℝ (HarmonicYoungSpace (n := n) lam) :=
  ⟨youngFischerInner lam⟩

noncomputable instance instYoungFischerCore {r n : ℕ}
    (lam : Fin (r + 1) → ℕ) :
    InnerProductSpace.Core ℝ (HarmonicYoungSpace (n := n) lam) :=
  youngFischerCore lam

noncomputable instance instYoungFischerNormedAddCommGroup {r n : ℕ}
    (lam : Fin (r + 1) → ℕ) :
    NormedAddCommGroup (HarmonicYoungSpace (n := n) lam) :=
  @InnerProductSpace.Core.toNormedAddCommGroup ℝ
    (HarmonicYoungSpace (n := n) lam)
    _ _ _ (youngFischerCore lam)

noncomputable instance instYoungFischerInnerProductSpace {r n : ℕ}
    (lam : Fin (r + 1) → ℕ) :
    InnerProductSpace ℝ (HarmonicYoungSpace (n := n) lam) :=
  InnerProductSpace.ofCore _

theorem young_inner_eq_polynomialInner {r n : ℕ}
    (lam : Fin (r + 1) → ℕ)
    (p q : HarmonicYoungSpace (n := n) lam) :
    ⟪p, q⟫_ℝ = SpherePacking.Fischer.polynomialInner ((r + 1) * n)
      (p : PolynomialSpace r n) (q : PolynomialSpace r n) :=
  youngFischerInner_eq_polynomialInner lam p q

theorem young_polynomialAction_inner {r n : ℕ}
    (U : SpherePacking.Euclidean n ≃ₗᵢ[ℝ]
      SpherePacking.Euclidean n)
    (lam : Fin (r + 1) → ℕ)
    (p q : HarmonicYoungSpace (n := n) lam)
    (p' q' : HarmonicYoungSpace (n := n) lam)
    (hp : (p' : PolynomialSpace r n) =
      polynomialAction U (p : PolynomialSpace r n))
    (hq : (q' : PolynomialSpace r n) =
      polynomialAction U (q : PolynomialSpace r n)) :
    ⟪p', q'⟫_ℝ = ⟪p, q⟫_ℝ := by
  rw [young_inner_eq_polynomialInner, young_inner_eq_polynomialInner,
    hp, hq]
  exact MetricCodes.Spherical.OrthogonalPolynomialTransport.polynomialInner_polynomialMap
    (blockIsometry (r := r) U)
      (p : PolynomialSpace r n) (q : PolynomialSpace r n)

end

noncomputable section

set_option autoImplicit false

open scoped BigOperators InnerProductSpace

def rowAxisPolynomial {r n : ℕ} (i : Fin (r + 1))
    (v : SpherePacking.Euclidean n) : PolynomialSpace r n :=
  SpherePacking.axisPolynomial ((r + 1) * n) (rowVector i v)

theorem rowAxisPolynomial_eq_sum {r n : ℕ} (i : Fin (r + 1))
    (v : SpherePacking.Euclidean n) :
    rowAxisPolynomial i v =
      ∑ k : Fin n,
        MvPolynomial.C (v k) * MvPolynomial.X (variableIndex i k) := by
  classical
  unfold rowAxisPolynomial SpherePacking.axisPolynomial
  rw [← (finProdFinEquiv (m := r + 1) (n := n)).sum_comp,
    Fintype.sum_prod_type]
  change
    (∑ h : Fin (r + 1), ∑ k : Fin n,
      MvPolynomial.C (rowVector i v (variableIndex h k)) *
        MvPolynomial.X (variableIndex h k)) = _
  rw [Finset.sum_eq_single i]
  · simp [rowVector_apply]
  · intro h _ hne
    simp [rowVector_apply, hne]
  · simp

set_option maxHeartbeats 800000 in

theorem rotatedRowPolarization {r n : ℕ}
    (U : SpherePacking.Euclidean n ≃ₗᵢ[ℝ]
      SpherePacking.Euclidean n)
    (i j : Fin (r + 1)) (p : PolynomialSpace r n) :
    (∑ k : Fin n,
      rowAxisPolynomial i (U (EuclideanSpace.single k (1 : ℝ))) *
        rowDirectionalDerivative r n j
          (U (EuclideanSpace.single k (1 : ℝ))) p) =
      polarization r n i j p := by
  classical
  simp_rw [rowAxisPolynomial_eq_sum, rowDirectionalDerivative_apply,
    MvPolynomial.smul_eq_C_mul]
  calc
    _ = ∑ u : Fin n, ∑ v : Fin n,
      MvPolynomial.C
          (∑ k : Fin n,
            (U (EuclideanSpace.single k (1 : ℝ))) u *
              (U (EuclideanSpace.single k (1 : ℝ))) v) *
        (MvPolynomial.X (variableIndex i u) *
          MvPolynomial.pderiv (variableIndex j v) p) := by
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro u _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro v _
      rw [map_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro k _
      rw [map_mul]
      ring
    _ = _ := by
      simp [MetricCodes.Spherical.OrthogonalPolynomialTransport.rotatedCoordinate_orthogonality,
        polarization_apply]

theorem polynomialAction_variableIndex {r n : ℕ}
    (U : SpherePacking.Euclidean n ≃ₗᵢ[ℝ]
      SpherePacking.Euclidean n)
    (i : Fin (r + 1)) (k : Fin n) :
    polynomialAction U (MvPolynomial.X (variableIndex i k)) =
      rowAxisPolynomial i
        (U (EuclideanSpace.single k (1 : ℝ))) := by
  change MetricCodes.Spherical.OrthogonalPolynomialTransport.polynomialMap
      (blockIsometry (r := r) U) (MvPolynomial.X (variableIndex i k)) = _
  rw [MetricCodes.Spherical.OrthogonalPolynomialTransport.polynomialMap_X]
  unfold rowAxisPolynomial
  congr 1
  apply (rowEuclideanEquiv r n).injective
  ext h j
  simp only [rowEuclideanEquiv_apply, blockIsometry_single,
    rowVector_apply]

theorem polarization_polynomialAction {r n : ℕ}
    (U : SpherePacking.Euclidean n ≃ₗᵢ[ℝ]
      SpherePacking.Euclidean n)
    (i j : Fin (r + 1)) (p : PolynomialSpace r n) :
    polarization r n i j (polynomialAction U p) =
      polynomialAction U (polarization r n i j p) := by
  rw [← rotatedRowPolarization U i j (polynomialAction U p)]
  calc
    _ = ∑ k : Fin n,
      polynomialAction U
        (MvPolynomial.X (variableIndex i k) *
          MvPolynomial.pderiv (variableIndex j k) p) := by
      apply Finset.sum_congr rfl
      intro k _
      rw [rowDirectionalDerivative_polynomialAction,
        rowDirectionalDerivative_single,
        ← polynomialAction_variableIndex, map_mul]
    _ = polynomialAction U (polarization r n i j p) := by
      rw [polarization_apply, map_sum]

theorem rowEuler_polynomialAction {r n : ℕ}
    (U : SpherePacking.Euclidean n ≃ₗᵢ[ℝ]
      SpherePacking.Euclidean n)
    (i : Fin (r + 1)) (p : PolynomialSpace r n) :
    rowEuler r n i (polynomialAction U p) =
      polynomialAction U (rowEuler r n i p) := by
  simpa [← polarization_self] using
    polarization_polynomialAction U i i p

theorem polynomialAction_mem_harmonicYoungSubmodule {r n : ℕ}
    (U : SpherePacking.Euclidean n ≃ₗᵢ[ℝ]
      SpherePacking.Euclidean n)
    (lam : Fin (r + 1) → ℕ)
    {p : PolynomialSpace r n}
    (hp : p ∈ harmonicYoungSubmodule lam) :
    polynomialAction U p ∈ harmonicYoungSubmodule lam := by
  rw [mem_harmonicYoungSubmodule] at hp ⊢
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact
      MetricCodes.Spherical.OrthogonalPolynomialTransport.polynomialMap_isHomogeneous
        (blockIsometry (r := r) U) p hp.1
  · intro i
    rw [rowEuler_polynomialAction, hp.2.1 i, map_smul]
  · intro i j
    rw [traceOperator_polynomialAction, hp.2.2.1 i j, map_zero]
  · intro i j hij
    rw [polarization_polynomialAction, hp.2.2.2 i j hij, map_zero]

theorem blockIsometry_symm_apply_apply {r n : ℕ}
    (U : SpherePacking.Euclidean n ≃ₗᵢ[ℝ]
      SpherePacking.Euclidean n)
    (x : SpherePacking.Euclidean ((r + 1) * n)) :
    blockIsometry (r := r) U.symm (blockIsometry U x) = x := by
  apply (rowEuclideanEquiv r n).injective
  ext i j
  change
    blockIsometry U.symm (blockIsometry U x) (variableIndex i j) =
      x (variableIndex i j)
  rw [blockIsometry_apply]
  have hrow :
      WithLp.toLp 2
        (fun k : Fin n => blockIsometry U x (variableIndex i k)) =
        U (WithLp.toLp 2 (fun k : Fin n => x (variableIndex i k))) := by
    ext k
    exact blockIsometry_apply U x i k
  rw [hrow, U.symm_apply_apply]

theorem polynomialAction_symm_apply_apply {r n : ℕ}
    (U : SpherePacking.Euclidean n ≃ₗᵢ[ℝ]
      SpherePacking.Euclidean n)
    (p : PolynomialSpace r n) :
    polynomialAction U.symm (polynomialAction U p) = p := by
  have hcomp :=
    MetricCodes.Spherical.OrthogonalPolynomialTransport.polynomialMap_comp
      (blockIsometry (r := r) U.symm) (blockIsometry (r := r) U)
  have hisometry :
      (blockIsometry (r := r) U).trans (blockIsometry U.symm) =
        LinearIsometryEquiv.refl ℝ
          (SpherePacking.Euclidean ((r + 1) * n)) := by
    apply DFunLike.ext _ _
    intro x
    exact blockIsometry_symm_apply_apply U x
  rw [hisometry,
    MetricCodes.Spherical.OrthogonalPolynomialTransport.polynomialMap_refl]
    at hcomp
  exact DFunLike.congr_fun hcomp p

set_option maxHeartbeats 600000 in

def youngOrthogonalLinearEquiv {r n : ℕ}
    (U : SpherePacking.Euclidean n ≃ₗᵢ[ℝ]
      SpherePacking.Euclidean n)
    (lam : Fin (r + 1) → ℕ) :
    HarmonicYoungSpace (n := n) lam ≃ₗ[ℝ]
      HarmonicYoungSpace (n := n) lam where
  toFun p := ⟨polynomialAction U p,
    polynomialAction_mem_harmonicYoungSubmodule U lam p.property⟩
  invFun p := ⟨polynomialAction U.symm p,
    polynomialAction_mem_harmonicYoungSubmodule U.symm lam p.property⟩
  left_inv p := by
    apply Subtype.ext
    exact polynomialAction_symm_apply_apply U (p : PolynomialSpace r n)
  right_inv p := by
    apply Subtype.ext
    simpa using
      polynomialAction_symm_apply_apply U.symm (p : PolynomialSpace r n)
  map_add' p q := by
    apply Subtype.ext
    exact map_add (polynomialAction U)
      (p : PolynomialSpace r n) (q : PolynomialSpace r n)
  map_smul' c p := by
    apply Subtype.ext
    exact map_smul (polynomialAction U) c (p : PolynomialSpace r n)

def youngOrthogonalIsometry {r n : ℕ}
    (U : SpherePacking.Euclidean n ≃ₗᵢ[ℝ]
      SpherePacking.Euclidean n)
    (lam : Fin (r + 1) → ℕ) :
    HarmonicYoungSpace (n := n) lam ≃ₗᵢ[ℝ]
      HarmonicYoungSpace (n := n) lam :=
  (youngOrthogonalLinearEquiv U lam).isometryOfInner
    (fun p q => young_polynomialAction_inner U lam p q
      (youngOrthogonalLinearEquiv U lam p)
      (youngOrthogonalLinearEquiv U lam q) rfl rfl)

end

noncomputable section

set_option autoImplicit false

open scoped BigOperators InnerProductSpace

def youngCoefficientRange {r n : ℕ}
    (lam : Fin (r + 1) → ℕ) :
    Submodule ℝ
      (SpherePacking.Fischer.CoefficientSpace
        ((r + 1) * n) (∑ i, lam i)) :=
  LinearMap.range (youngCoefficientEmbedding lam)

def youngProjection {r n : ℕ}
    (lam : Fin (r + 1) → ℕ) :
    SpherePacking.Fischer.CoefficientSpace
        ((r + 1) * n) (∑ i, lam i) →ₗ[ℝ]
      HarmonicYoungSpace (n := n) lam :=
  LinearMap.linearProjOfIsCompl
    (youngCoefficientRange lam)ᗮ
    (youngCoefficientEmbedding lam)
    (youngCoefficientEmbedding_injective lam)
    (youngCoefficientRange lam).isCompl_orthogonal

@[simp] theorem youngProjection_coefficientEmbedding {r n : ℕ}
    (lam : Fin (r + 1) → ℕ)
    (p : HarmonicYoungSpace (n := n) lam) :
    youngProjection lam (youngCoefficientEmbedding lam p) = p := by
  exact LinearMap.linearProjOfIsCompl_apply_left
    (youngCoefficientRange lam)ᗮ
    (youngCoefficientEmbedding lam)
    (youngCoefficientEmbedding_injective lam)
    (youngCoefficientRange lam).isCompl_orthogonal p

def youngHomogeneousProjection {r n : ℕ}
    (lam : Fin (r + 1) → ℕ) :
    SpherePacking.Fischer.Homogeneous
        ((r + 1) * n) (∑ i, lam i) →ₗ[ℝ]
      HarmonicYoungSpace (n := n) lam :=
  (youngProjection lam).comp
    (SpherePacking.Fischer.coefficientEmbedding
      ((r + 1) * n) (∑ i, lam i))

def rowAxisHomogeneous {r n : ℕ}
    (mu lam : Fin (r + 1) → ℕ)
    (hdeg : (∑ i, mu i) = (∑ i, lam i) + 1)
    (i : Fin (r + 1)) (v : SpherePacking.Euclidean n) :
    HarmonicYoungSpace (n := n) lam →ₗ[ℝ]
      SpherePacking.Fischer.Homogeneous ((r + 1) * n) (∑ j, mu j) :=
  LinearMap.codRestrict
    (MvPolynomial.homogeneousSubmodule
      (Fin ((r + 1) * n)) ℝ (∑ j, mu j))
    ((LinearMap.mulLeft ℝ
      (SpherePacking.axisPolynomial ((r + 1) * n) (rowVector i v))).comp
        (harmonicYoungSubmodule lam).subtype)
    (fun p => by
      change
        (SpherePacking.axisPolynomial ((r + 1) * n) (rowVector i v) *
          (p : PolynomialSpace r n)).IsHomogeneous (∑ j, mu j)
      rw [hdeg]
      simpa [Nat.add_comm] using
        (SpherePacking.axisPolynomial_isHomogeneous
          (rowVector i v)).mul p.property.1)

def projectedCoordinateRaise {r n : ℕ}
    (mu lam : Fin (r + 1) → ℕ)
    (hdeg : (∑ i, mu i) = (∑ i, lam i) + 1)
    (i : Fin (r + 1)) (v : SpherePacking.Euclidean n) :
    HarmonicYoungSpace (n := n) lam →ₗ[ℝ]
      HarmonicYoungSpace (n := n) mu :=
  (youngHomogeneousProjection mu).comp
    (rowAxisHomogeneous mu lam hdeg i v)

def rowDirectionalHomogeneous {r n : ℕ}
    (mu lam : Fin (r + 1) → ℕ)
    (hdeg : (∑ i, lam i) = (∑ i, mu i) + 1)
    (i : Fin (r + 1)) (v : SpherePacking.Euclidean n) :
    HarmonicYoungSpace (n := n) lam →ₗ[ℝ]
      SpherePacking.Fischer.Homogeneous ((r + 1) * n) (∑ j, mu j) :=
  LinearMap.codRestrict
    (MvPolynomial.homogeneousSubmodule
      (Fin ((r + 1) * n)) ℝ (∑ j, mu j))
    ((rowDirectionalDerivative r n i v).comp
      (harmonicYoungSubmodule lam).subtype)
    (fun p => by
      change
        (SpherePacking.directionalDerivative ((r + 1) * n)
          (rowVector i v) (p : PolynomialSpace r n)).IsHomogeneous
            (∑ j, mu j)
      have hp := SpherePacking.directionalDerivative_isHomogeneous
        (rowVector i v) p.property.1
      rw [hdeg] at hp
      simpa using hp)

def projectedCoordinateLower {r n : ℕ}
    (mu lam : Fin (r + 1) → ℕ)
    (hdeg : (∑ i, lam i) = (∑ i, mu i) + 1)
    (i : Fin (r + 1)) (v : SpherePacking.Euclidean n) :
    HarmonicYoungSpace (n := n) lam →ₗ[ℝ]
      HarmonicYoungSpace (n := n) mu :=
  (youngHomogeneousProjection mu).comp
    (rowDirectionalHomogeneous mu lam hdeg i v)

def youngCoefficientIsometry {r n : ℕ}
    (lam : Fin (r + 1) → ℕ) :
    HarmonicYoungSpace (n := n) lam →ₗᵢ[ℝ]
      SpherePacking.Fischer.CoefficientSpace
        ((r + 1) * n) (∑ i, lam i) :=
  (youngCoefficientEmbedding lam).isometryOfInner (fun _ _ => rfl)

theorem youngProjection_residual_orthogonal {r n : ℕ}
    (lam : Fin (r + 1) → ℕ)
    (v : SpherePacking.Fischer.CoefficientSpace
      ((r + 1) * n) (∑ i, lam i)) :
    v - youngCoefficientEmbedding lam (youngProjection lam v) ∈
      (youngCoefficientRange lam)ᗮ := by
  rw [← LinearMap.ker_linearProjOfIsCompl
    (youngCoefficientRange lam)ᗮ
    (youngCoefficientEmbedding lam)
    (youngCoefficientEmbedding_injective lam)
    (youngCoefficientRange lam).isCompl_orthogonal]
  change youngProjection lam
    (v - youngCoefficientEmbedding lam (youngProjection lam v)) = 0
  rw [map_sub, youngProjection_coefficientEmbedding, sub_self]

theorem youngProjection_inner {r n : ℕ}
    (lam : Fin (r + 1) → ℕ)
    (v : SpherePacking.Fischer.CoefficientSpace
      ((r + 1) * n) (∑ i, lam i))
    (p : HarmonicYoungSpace (n := n) lam) :
    ⟪youngProjection lam v, p⟫_ℝ =
      ⟪v, youngCoefficientIsometry lam p⟫_ℝ := by
  have horth :=
    (Submodule.mem_orthogonal' (youngCoefficientRange lam) _).mp
      (youngProjection_residual_orthogonal lam v)
      (youngCoefficientEmbedding lam p)
      ⟨p, rfl⟩
  rw [inner_sub_left] at horth
  have hisometry :=
    (youngCoefficientIsometry lam).inner_map_map
      (youngProjection lam v) p
  change
    ⟪youngProjection lam v, p⟫_ℝ =
      ⟪v, youngCoefficientEmbedding lam p⟫_ℝ
  change
    ⟪youngCoefficientEmbedding lam (youngProjection lam v),
      youngCoefficientEmbedding lam p⟫_ℝ =
        ⟪youngProjection lam v, p⟫_ℝ at hisometry
  linarith

theorem youngHomogeneousProjection_inner {r n : ℕ}
    (lam : Fin (r + 1) → ℕ)
    (v : SpherePacking.Fischer.Homogeneous
      ((r + 1) * n) (∑ i, lam i))
    (p : HarmonicYoungSpace (n := n) lam) :
    ⟪youngHomogeneousProjection lam v, p⟫_ℝ =
      SpherePacking.Fischer.polynomialInner ((r + 1) * n)
        (v : PolynomialSpace r n) (p : PolynomialSpace r n) := by
  change
    ⟪youngProjection lam
        (SpherePacking.Fischer.coefficientEmbedding
          ((r + 1) * n) (∑ i, lam i) v), p⟫_ℝ = _
  rw [youngProjection_inner]
  change
    SpherePacking.Fischer.homogeneousInner
      ((r + 1) * n) (∑ i, lam i)
      v (youngHomogeneousEmbedding lam p) = _
  exact SpherePacking.Fischer.homogeneousInner_eq_polynomialInner
    ((r + 1) * n) (∑ i, lam i) v (youngHomogeneousEmbedding lam p)

def youngHomogeneousAction {r n : ℕ}
    (U : SpherePacking.Euclidean n ≃ₗᵢ[ℝ]
      SpherePacking.Euclidean n)
    (k : ℕ) :
    SpherePacking.Fischer.Homogeneous ((r + 1) * n) k →ₗ[ℝ]
      SpherePacking.Fischer.Homogeneous ((r + 1) * n) k where
  toFun p := ⟨polynomialAction U p,
    MetricCodes.Spherical.OrthogonalPolynomialTransport.polynomialMap_isHomogeneous
      (blockIsometry (r := r) U) p p.property⟩
  map_add' p q := by
    apply Subtype.ext
    exact map_add (polynomialAction U)
      (p : PolynomialSpace r n) (q : PolynomialSpace r n)
  map_smul' c p := by
    apply Subtype.ext
    exact map_smul (polynomialAction U) c (p : PolynomialSpace r n)

theorem youngHomogeneousProjection_equivariant {r n : ℕ}
    (U : SpherePacking.Euclidean n ≃ₗᵢ[ℝ]
      SpherePacking.Euclidean n)
    (lam : Fin (r + 1) → ℕ)
    (v : SpherePacking.Fischer.Homogeneous
      ((r + 1) * n) (∑ i, lam i)) :
    youngHomogeneousProjection lam
        (youngHomogeneousAction U (∑ i, lam i) v) =
      youngOrthogonalIsometry U lam (youngHomogeneousProjection lam v) := by
  apply ext_inner_right ℝ
  intro p
  let q := youngOrthogonalIsometry U.symm lam p
  have hq : youngOrthogonalIsometry U lam q = p := by
    apply Subtype.ext
    change
      polynomialAction U
        (polynomialAction U.symm (p : PolynomialSpace r n)) =
          (p : PolynomialSpace r n)
    simpa [q] using
      polynomialAction_symm_apply_apply U.symm
        (p : PolynomialSpace r n)
  calc
    ⟪youngHomogeneousProjection lam
        (youngHomogeneousAction U (∑ i, lam i) v), p⟫_ℝ =
      SpherePacking.Fischer.polynomialInner ((r + 1) * n)
        (polynomialAction U (v : PolynomialSpace r n))
        (p : PolynomialSpace r n) :=
      youngHomogeneousProjection_inner lam
        (youngHomogeneousAction U (∑ i, lam i) v) p
    _ = SpherePacking.Fischer.polynomialInner ((r + 1) * n)
        (polynomialAction U (v : PolynomialSpace r n))
        (polynomialAction U (q : PolynomialSpace r n)) := by
      have hp : (p : PolynomialSpace r n) =
          polynomialAction U (q : PolynomialSpace r n) :=
        (congrArg (fun z : HarmonicYoungSpace (n := n) lam =>
          (z : PolynomialSpace r n)) hq).symm
      rw [hp]
    _ = SpherePacking.Fischer.polynomialInner ((r + 1) * n)
        (v : PolynomialSpace r n) (q : PolynomialSpace r n) :=
      MetricCodes.Spherical.OrthogonalPolynomialTransport.polynomialInner_polynomialMap
        (blockIsometry (r := r) U)
        (v : PolynomialSpace r n) (q : PolynomialSpace r n)
    _ = ⟪youngHomogeneousProjection lam v, q⟫_ℝ :=
      (youngHomogeneousProjection_inner lam v q).symm
    _ = ⟪youngOrthogonalIsometry U lam
          (youngHomogeneousProjection lam v), p⟫_ℝ := by
      calc
        ⟪youngHomogeneousProjection lam v, q⟫_ℝ =
            ⟪youngOrthogonalIsometry U lam
                (youngHomogeneousProjection lam v),
              youngOrthogonalIsometry U lam q⟫_ℝ :=
          ((youngOrthogonalIsometry U lam).inner_map_map
            (youngHomogeneousProjection lam v) q).symm
        _ = ⟪youngOrthogonalIsometry U lam
            (youngHomogeneousProjection lam v), p⟫_ℝ := by rw [hq]

theorem projectedCoordinateRaise_inner {r n : ℕ}
    (mu lam : Fin (r + 1) → ℕ)
    (hdeg : (∑ i, mu i) = (∑ i, lam i) + 1)
    (i : Fin (r + 1)) (v : SpherePacking.Euclidean n)
    (p : HarmonicYoungSpace (n := n) lam)
    (q : HarmonicYoungSpace (n := n) mu) :
    ⟪projectedCoordinateRaise mu lam hdeg i v p, q⟫_ℝ =
      ⟪p, projectedCoordinateLower lam mu hdeg i v q⟫_ℝ := by
  unfold projectedCoordinateRaise projectedCoordinateLower
  change
    ⟪youngHomogeneousProjection mu (rowAxisHomogeneous mu lam hdeg i v p),
      q⟫_ℝ =
      ⟪p, youngHomogeneousProjection lam
        (rowDirectionalHomogeneous lam mu hdeg i v q)⟫_ℝ
  calc
    ⟪youngHomogeneousProjection mu
          (rowAxisHomogeneous mu lam hdeg i v p), q⟫_ℝ =
        SpherePacking.Fischer.polynomialInner ((r + 1) * n)
          (SpherePacking.axisPolynomial ((r + 1) * n) (rowVector i v) *
            (p : PolynomialSpace r n))
          (q : PolynomialSpace r n) :=
      youngHomogeneousProjection_inner mu
        (rowAxisHomogeneous mu lam hdeg i v p) q
    _ = SpherePacking.Fischer.polynomialInner ((r + 1) * n)
          (p : PolynomialSpace r n)
          (SpherePacking.directionalDerivative ((r + 1) * n)
            (rowVector i v) (q : PolynomialSpace r n)) :=
      SpherePacking.Fischer.polynomialInner_axis_directional
        ((r + 1) * n) (rowVector i v)
        (p : PolynomialSpace r n) (q : PolynomialSpace r n)
    _ = SpherePacking.Fischer.polynomialInner ((r + 1) * n)
          (SpherePacking.directionalDerivative ((r + 1) * n)
            (rowVector i v) (q : PolynomialSpace r n))
          (p : PolynomialSpace r n) :=
      SpherePacking.Fischer.polynomialInner_comm _ _ _
    _ = ⟪youngHomogeneousProjection lam
          (rowDirectionalHomogeneous lam mu hdeg i v q), p⟫_ℝ :=
      (youngHomogeneousProjection_inner lam
        (rowDirectionalHomogeneous lam mu hdeg i v q) p).symm
    _ = ⟪p, youngHomogeneousProjection lam
          (rowDirectionalHomogeneous lam mu hdeg i v q)⟫_ℝ :=
      real_inner_comm p _

theorem projectedCoordinateRaise_equivariant {r n : ℕ}
    (U : SpherePacking.Euclidean n ≃ₗᵢ[ℝ]
      SpherePacking.Euclidean n)
    (mu lam : Fin (r + 1) → ℕ)
    (hdeg : (∑ i, mu i) = (∑ i, lam i) + 1)
    (i : Fin (r + 1)) (v : SpherePacking.Euclidean n)
    (p : HarmonicYoungSpace (n := n) lam) :
    projectedCoordinateRaise mu lam hdeg i (U v)
        (youngOrthogonalIsometry U lam p) =
      youngOrthogonalIsometry U mu
        (projectedCoordinateRaise mu lam hdeg i v p) := by
  unfold projectedCoordinateRaise
  change
    youngHomogeneousProjection mu
      (rowAxisHomogeneous mu lam hdeg i (U v)
        (youngOrthogonalIsometry U lam p)) =
      youngOrthogonalIsometry U mu
        (youngHomogeneousProjection mu
          (rowAxisHomogeneous mu lam hdeg i v p))
  rw [← youngHomogeneousProjection_equivariant U mu]
  congr 1
  apply Subtype.ext
  change
    SpherePacking.axisPolynomial ((r + 1) * n) (rowVector i (U v)) *
        polynomialAction U (p : PolynomialSpace r n) =
      polynomialAction U
        (SpherePacking.axisPolynomial ((r + 1) * n) (rowVector i v) *
          (p : PolynomialSpace r n))
  rw [map_mul]
  congr 1
  change
    SpherePacking.axisPolynomial ((r + 1) * n) (rowVector i (U v)) =
      MetricCodes.Spherical.OrthogonalPolynomialTransport.polynomialMap
        (blockIsometry (r := r) U)
        (SpherePacking.axisPolynomial ((r + 1) * n) (rowVector i v))
  rw [MetricCodes.Spherical.OrthogonalPolynomialTransport.polynomialMap_axisPolynomial,
    blockIsometry_rowVector]

theorem projectedCoordinateLower_equivariant {r n : ℕ}
    (U : SpherePacking.Euclidean n ≃ₗᵢ[ℝ]
      SpherePacking.Euclidean n)
    (mu lam : Fin (r + 1) → ℕ)
    (hdeg : (∑ i, lam i) = (∑ i, mu i) + 1)
    (i : Fin (r + 1)) (v : SpherePacking.Euclidean n)
    (p : HarmonicYoungSpace (n := n) lam) :
    projectedCoordinateLower mu lam hdeg i (U v)
        (youngOrthogonalIsometry U lam p) =
      youngOrthogonalIsometry U mu
        (projectedCoordinateLower mu lam hdeg i v p) := by
  unfold projectedCoordinateLower
  change
    youngHomogeneousProjection mu
      (rowDirectionalHomogeneous mu lam hdeg i (U v)
        (youngOrthogonalIsometry U lam p)) =
      youngOrthogonalIsometry U mu
        (youngHomogeneousProjection mu
          (rowDirectionalHomogeneous mu lam hdeg i v p))
  rw [← youngHomogeneousProjection_equivariant U mu]
  congr 1
  apply Subtype.ext
  exact rowDirectionalDerivative_polynomialAction U i v
    (p : PolynomialSpace r n)

end

end HigherHarmonicYoung

noncomputable section

set_option autoImplicit false

open Filter Topology
open scoped BigOperators Nat Topology

namespace HigherHierarchy.Weyl

def tailLength (n r : ℕ) (i : Fin (r + 1)) : ℕ :=
  n - i.val - r - 3

def rowTail {r : ℕ} (i : Fin (r + 1)) : ℕ :=
  r - i.val

def rowFactor {r : ℕ} (n : ℕ) (lam : Fin (r + 1) → ℕ)
    (i : Fin (r + 1)) : ℝ :=
  ((2 * (lam i : ℝ) + (n : ℝ) - 2 * ((i.val + 1 : ℕ) : ℝ)) /
      ((n : ℝ) - 2 * ((i.val + 1 : ℕ) : ℝ))) *
    (((lam i + tailLength n r i).factorial : ℝ) /
      ((tailLength n r i).factorial : ℝ)) *
    (((rowTail i).factorial : ℝ) /
      ((lam i + rowTail i).factorial : ℝ))

def pairFactor {r : ℕ} (n : ℕ) (lam : Fin (r + 1) → ℕ)
    (i j : Fin (r + 1)) : ℝ :=
  (((lam i : ℝ) - (lam j : ℝ) + (j.val : ℝ) - (i.val : ℝ)) /
      ((j.val : ℝ) - (i.val : ℝ))) *
    (((lam i : ℝ) + (lam j : ℝ) + (n : ℝ) -
        (i.val : ℝ) - (j.val : ℝ) - 2) /
      ((n : ℝ) - (i.val : ℝ) - (j.val : ℝ) - 2))

def dimension {r : ℕ} (n : ℕ) (lam : Fin (r + 1) → ℕ) : ℝ :=
  (∏ i, rowFactor n lam i) *
    ∏ i, ∏ j, if i < j then pairFactor n lam i j else 1

theorem linearDenominator_pos {r n : ℕ}
    (hn : 2 * r + 4 ≤ n) (i : Fin (r + 1)) :
    0 < (n : ℝ) - 2 * ((i.val + 1 : ℕ) : ℝ) := by
  have hi : i.val ≤ r := by omega
  have hnat : 2 * (i.val + 1) < n := by omega
  apply sub_pos.mpr
  exact_mod_cast hnat

theorem rowFactor_pos {r n : ℕ}
    (hn : 2 * r + 4 ≤ n) (lam : Fin (r + 1) → ℕ)
    (i : Fin (r + 1)) : 0 < rowFactor n lam i := by
  unfold rowFactor
  apply mul_pos
  · apply mul_pos
    · apply div_pos
      · have h := linearDenominator_pos hn i
        have hlam : 0 ≤ (lam i : ℝ) := Nat.cast_nonneg _
        linarith
      · exact linearDenominator_pos hn i
    · positivity
  · positivity

theorem differenceNumerator_pos {r : ℕ}
    {lam : Fin (r + 1) → ℕ} (hlam : Antitone lam)
    {i j : Fin (r + 1)} (hij : i < j) :
    0 < (lam i : ℝ) - (lam j : ℝ) + (j.val : ℝ) - (i.val : ℝ) := by
  have hweights : (lam j : ℝ) ≤ (lam i : ℝ) := by
    exact_mod_cast hlam hij.le
  have hindices : (i.val : ℝ) < (j.val : ℝ) := by
    exact_mod_cast hij
  linarith

theorem sumDenominator_pos {r n : ℕ}
    (hn : 2 * r + 4 ≤ n) (i j : Fin (r + 1)) :
    0 < (n : ℝ) - (i.val : ℝ) - (j.val : ℝ) - 2 := by
  have hi : i.val ≤ r := by omega
  have hj : j.val ≤ r := by omega
  have hnat : i.val + j.val + 2 < n := by omega
  have hcast : (i.val : ℝ) + (j.val : ℝ) + 2 < (n : ℝ) := by
    exact_mod_cast hnat
  linarith

theorem pairFactor_pos {r n : ℕ}
    (hn : 2 * r + 4 ≤ n)
    {lam : Fin (r + 1) → ℕ} (hlam : Antitone lam)
    {i j : Fin (r + 1)} (hij : i < j) :
    0 < pairFactor n lam i j := by
  unfold pairFactor
  apply mul_pos
  · apply div_pos (differenceNumerator_pos hlam hij)
    have hindices : (i.val : ℝ) < (j.val : ℝ) := by
      exact_mod_cast hij
    linarith
  · apply div_pos
    · have hden := sumDenominator_pos hn i j
      have hi : 0 ≤ (lam i : ℝ) := Nat.cast_nonneg _
      have hj : 0 ≤ (lam j : ℝ) := Nat.cast_nonneg _
      linarith
    · exact sumDenominator_pos hn i j

theorem dimension_pos {r n : ℕ}
    (hn : 2 * r + 4 ≤ n)
    {lam : Fin (r + 1) → ℕ} (hlam : Antitone lam) :
    0 < dimension n lam := by
  unfold dimension
  apply mul_pos
  · exact Finset.prod_pos fun i _ => rowFactor_pos hn lam i
  · apply Finset.prod_pos
    intro i _
    apply Finset.prod_pos
    intro j _
    split_ifs with h
    · exact pairFactor_pos hn hlam h
    · norm_num

theorem rowFactor_eq_binomial {r : ℕ}
    (n : ℕ) (lam : Fin (r + 1) → ℕ) (i : Fin (r + 1)) :
    rowFactor n lam i =
      ((2 * (lam i : ℝ) + (n : ℝ) - 2 * ((i.val + 1 : ℕ) : ℝ)) /
          ((n : ℝ) - 2 * ((i.val + 1 : ℕ) : ℝ))) *
        (((lam i + tailLength n r i).choose (lam i) : ℝ) /
          ((lam i + rowTail i).choose (lam i) : ℝ)) := by
  unfold rowFactor
  rw [Nat.cast_add_choose ℝ, Nat.cast_add_choose ℝ]
  have hlam : ((lam i).factorial : ℝ) ≠ 0 := by positivity
  have ht : ((tailLength n r i).factorial : ℝ) ≠ 0 := by positivity
  have hr : ((rowTail i).factorial : ℝ) ≠ 0 := by positivity
  have hlt : ((lam i + tailLength n r i).factorial : ℝ) ≠ 0 := by positivity
  have hlr : ((lam i + rowTail i).factorial : ℝ) ≠ 0 := by positivity
  field_simp

theorem rowFactor_update_succ_self {r n : ℕ}
    (hn : 2 * r + 4 ≤ n)
    (lam : Fin (r + 1) → ℕ) (ell : Fin (r + 1)) :
    rowFactor n (Function.update lam ell (lam ell + 1)) ell =
      rowFactor n lam ell *
        ((2 * (lam ell : ℝ) + (n : ℝ) -
            2 * ((ell.val + 1 : ℕ) : ℝ) + 2) /
          (2 * (lam ell : ℝ) + (n : ℝ) -
            2 * ((ell.val + 1 : ℕ) : ℝ))) *
        (((lam ell : ℝ) + (tailLength n r ell : ℝ) + 1) /
          ((lam ell : ℝ) + (rowTail ell : ℝ) + 1)) := by
  have hlinear :
      (2 * (lam ell : ℝ) + (n : ℝ) -
        2 * ((ell.val + 1 : ℕ) : ℝ)) ≠ 0 := by
    have hd := linearDenominator_pos hn ell
    have hl : 0 ≤ (lam ell : ℝ) := Nat.cast_nonneg _
    linarith
  have hden := (linearDenominator_pos hn ell).ne'
  have hden' : (n : ℝ) - 2 * ((ell.val : ℝ) + 1) ≠ 0 := by
    simpa using hden
  have hlinear' :
      2 * (lam ell : ℝ) + (n : ℝ) -
        2 * ((ell.val : ℝ) + 1) ≠ 0 := by
    simpa using hlinear
  have htail : ((tailLength n r ell).factorial : ℝ) ≠ 0 := by positivity
  have hrow : ((rowTail ell).factorial : ℝ) ≠ 0 := by positivity
  have hbig : ((lam ell + tailLength n r ell).factorial : ℝ) ≠ 0 := by positivity
  have hsmall : ((lam ell + rowTail ell).factorial : ℝ) ≠ 0 := by positivity
  have hsmalllin : (lam ell : ℝ) + (rowTail ell : ℝ) + 1 ≠ 0 := by
    have hl : 0 ≤ (lam ell : ℝ) := Nat.cast_nonneg _
    have hr : 0 ≤ (rowTail ell : ℝ) := Nat.cast_nonneg _
    linarith
  have hargbig :
      lam ell + 1 + tailLength n r ell =
        (lam ell + tailLength n r ell) + 1 := by omega
  have hargsmall :
      lam ell + 1 + rowTail ell = (lam ell + rowTail ell) + 1 := by omega
  unfold rowFactor
  simp only [Function.update_self, Nat.cast_add, Nat.cast_one,
    hargbig, hargsmall, Nat.factorial_succ, Nat.cast_mul]
  field_simp [hden, hlinear, hden', hlinear', htail, hrow, hbig,
    hsmall, hsmalllin]; ring

theorem rowFactor_update_succ_ne {r : ℕ} (n : ℕ)
    (lam : Fin (r + 1) → ℕ) (ell i : Fin (r + 1))
    (h : i ≠ ell) :
    rowFactor n (Function.update lam ell (lam ell + 1)) i =
      rowFactor n lam i := by
  unfold rowFactor
  rw [Function.update_of_ne h]

theorem tendsto_log_linear_div {x : ℕ → ℝ} {c : ℝ}
    (hc : 0 < c)
    (hx : Tendsto (fun n : ℕ => x n / (n : ℝ)) atTop (𝓝 c)) :
    Tendsto (fun n : ℕ => Real.log (x n) / (n : ℝ))
      atTop (𝓝 0) := by
  have hlog :
      Tendsto (fun n : ℕ => Real.log (x n / (n : ℝ)))
        atTop (𝓝 (Real.log c)) :=
    (Real.continuousAt_log hc.ne').tendsto.comp hx
  have hratio := hlog.mul (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hsum := hratio.add SpherePacking.tendsto_log_natCast_div_natCast
  have heq :
      (fun n : ℕ =>
        Real.log (x n / (n : ℝ)) * (n : ℝ)⁻¹ +
          Real.log (n : ℝ) / (n : ℝ)) =ᶠ[atTop]
      (fun n : ℕ => Real.log (x n) / (n : ℝ)) := by
    filter_upwards [eventually_gt_atTop (0 : ℕ),
      hx.eventually (Ioi_mem_nhds hc)] with n hn hxn
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
    have hxn' : x n / (n : ℝ) ≠ 0 := hxn.ne'
    rw [← div_eq_mul_inv, ← add_div,
      ← Real.log_mul hxn' hn', div_mul_cancel₀ _ hn']
  simpa using hsum.congr' heq

theorem tendsto_log_fixedTail_choose_div
    (k : ℕ → ℕ) (c : ℕ) {a : ℝ} (ha : 0 < a)
    (hk : Tendsto (fun n : ℕ => (k n : ℝ) / (n : ℝ))
      atTop (𝓝 a)) :
    Tendsto
      (fun n : ℕ =>
        Real.log (((k n + c).choose (k n) : ℝ)) / (n : ℝ))
      atTop (𝓝 0) := by
  have hplus :
      Tendsto (fun n : ℕ => ((k n + c : ℕ) : ℝ) / (n : ℝ))
        atTop (𝓝 a) := by
    have h := hk.add (tendsto_const_div_atTop_nhds_zero_nat (c : ℝ))
    simpa [Nat.cast_add, add_div] using h
  have hlog :
      Tendsto
        (fun n : ℕ => (c : ℝ) *
          (Real.log ((k n + c : ℕ) : ℝ) / (n : ℝ)))
        atTop (𝓝 0) := by
    simpa using (tendsto_log_linear_div ha hplus).const_mul (c : ℝ)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (tendsto_const_nhds (x := (0 : ℝ))) hlog
  · apply Eventually.of_forall
    intro n
    apply div_nonneg
    · apply Real.log_nonneg
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr
        (Nat.ne_of_gt (Nat.choose_pos (by omega : k n ≤ k n + c)))
    · exact Nat.cast_nonneg n
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have hchoose :
        (k n + c).choose (k n) = (k n + c).choose c :=
      Nat.choose_symm_add
    have hbound :
        ((k n + c).choose (k n) : ℝ) ≤
          (((k n + c : ℕ) ^ c : ℕ) : ℝ) := by
      rw [hchoose]
      exact_mod_cast Nat.choose_le_pow (k n + c) c
    rw [← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg n)
    have hpos : 0 < ((k n + c).choose (k n) : ℝ) := by
      exact_mod_cast Nat.choose_pos (by omega : k n ≤ k n + c)
    calc
      Real.log (((k n + c).choose (k n) : ℝ)) ≤
          Real.log ((((k n + c : ℕ) ^ c : ℕ) : ℝ)) :=
        Real.log_le_log hpos hbound
      _ = (c : ℝ) * Real.log ((k n + c : ℕ) : ℝ) := by
        push_cast
        rw [Real.log_pow]

theorem tendsto_tailLength_ratio (r : ℕ) (i : Fin (r + 1)) :
    Tendsto (fun n : ℕ => (tailLength n r i : ℝ) / (n : ℝ))
      atTop (𝓝 1) := by
  have h := SpherePacking.tendsto_nat_sequence_sub_cast_div
    (fun n : ℕ => n) (i.val + r + 3) 1 tendsto_id
    SpherePacking.tendsto_natCast_div_self
  refine h.congr' (Eventually.of_forall fun n => ?_)
  congr 2
  unfold tailLength
  omega

theorem tendsto_log_rowBinomial_div
    {r : ℕ} (i : Fin (r + 1))
    (k : ℕ → ℕ) {a : ℝ} (ha : 0 < a)
    (hkTop : Tendsto k atTop atTop)
    (hk : Tendsto (fun n : ℕ => (k n : ℝ) / (n : ℝ))
      atTop (𝓝 a)) :
    Tendsto
      (fun n : ℕ =>
        Real.log (((k n + tailLength n r i).choose (k n) : ℝ)) /
          (n : ℝ))
      atTop
      (𝓝 ((1 + a) * Real.log (1 + a) - a * Real.log a)) := by
  have htailTop : Tendsto (fun n : ℕ => tailLength n r i) atTop atTop := by
    have h := (tendsto_sub_atTop_nat (i.val + r + 3)).comp tendsto_id
    refine h.congr' (Eventually.of_forall fun n => ?_)
    change n - (i.val + r + 3) = tailLength n r i
    unfold tailLength
    omega
  have h := SpherePacking.tendsto_log_add_choose_div
    k (fun n : ℕ => tailLength n r i) a 1 hkTop htailTop hk
    (tendsto_tailLength_ratio r i) ha (by norm_num)
  simpa [Real.log_one, add_comm] using h

theorem tendsto_linearRowFactor
    (k : ℕ → ℕ) (c : ℕ) {a : ℝ}
    (hk : Tendsto (fun n : ℕ => (k n : ℝ) / (n : ℝ))
      atTop (𝓝 a)) :
    Tendsto
      (fun n : ℕ =>
        (2 * (k n : ℝ) + (n : ℝ) - (c : ℝ)) /
          ((n : ℝ) - (c : ℝ)))
      atTop (𝓝 (2 * a + 1)) := by
  have hone := SpherePacking.tendsto_natCast_div_self
  have hconst := tendsto_const_div_atTop_nhds_zero_nat (c : ℝ)
  have hnum := ((hk.const_mul 2).add hone).sub hconst
  have hden := hone.sub hconst
  have hratio := hnum.div hden (by norm_num)
  have heq :
      (fun n : ℕ =>
        (2 * ((k n : ℝ) / (n : ℝ)) + (n : ℝ) / (n : ℝ) -
            (c : ℝ) / (n : ℝ)) /
          ((n : ℝ) / (n : ℝ) - (c : ℝ) / (n : ℝ))) =ᶠ[atTop]
      (fun n : ℕ =>
        (2 * (k n : ℝ) + (n : ℝ) - (c : ℝ)) /
          ((n : ℝ) - (c : ℝ))) := by
    filter_upwards [eventually_gt_atTop c] with n hn
    have hn' : (n : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.ne_of_gt (lt_of_le_of_lt (Nat.zero_le c) hn))
    have hnc : (n : ℝ) - (c : ℝ) ≠ 0 := by
      have h : (c : ℝ) < (n : ℝ) := by exact_mod_cast hn
      linarith
    field_simp
  simpa using hratio.congr' heq

theorem tendsto_log_rowFactor_div
    {r : ℕ} (i : Fin (r + 1))
    (lam : ℕ → Fin (r + 1) → ℕ) {a : ℝ} (ha : 0 < a)
    (hlamTop : Tendsto (fun n : ℕ => lam n i) atTop atTop)
    (hlam : Tendsto
      (fun n : ℕ => (lam n i : ℝ) / (n : ℝ)) atTop (𝓝 a)) :
    Tendsto
      (fun n : ℕ => Real.log (rowFactor n (lam n) i) / (n : ℝ))
      atTop
      (𝓝 ((1 + a) * Real.log (1 + a) - a * Real.log a)) := by
  have hlin := tendsto_linearRowFactor
    (fun n : ℕ => lam n i) (2 * (i.val + 1)) hlam
  have hlinlog :
      Tendsto
        (fun n : ℕ =>
          Real.log
            ((2 * (lam n i : ℝ) + (n : ℝ) -
                ((2 * (i.val + 1) : ℕ) : ℝ)) /
              ((n : ℝ) - ((2 * (i.val + 1) : ℕ) : ℝ))) /
            (n : ℝ))
        atTop (𝓝 0) := by
    have hlog := (Real.continuousAt_log
      (by positivity : 2 * a + 1 ≠ 0)).tendsto.comp hlin
    simpa [div_eq_mul_inv] using
      hlog.mul (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hbig := tendsto_log_rowBinomial_div i
    (fun n : ℕ => lam n i) ha hlamTop hlam
  have hsmall := tendsto_log_fixedTail_choose_div
    (fun n : ℕ => lam n i) (rowTail i) ha hlam
  have hsum := (hlinlog.add hbig).sub hsmall
  have heq :
      (fun n : ℕ =>
        (Real.log
            ((2 * (lam n i : ℝ) + (n : ℝ) -
                ((2 * (i.val + 1) : ℕ) : ℝ)) /
              ((n : ℝ) - ((2 * (i.val + 1) : ℕ) : ℝ))) /
            (n : ℝ) +
          Real.log
            (((lam n i + tailLength n r i).choose (lam n i) : ℝ)) /
              (n : ℝ)) -
          Real.log
            (((lam n i + rowTail i).choose (lam n i) : ℝ)) /
              (n : ℝ)) =ᶠ[atTop]
      (fun n : ℕ => Real.log (rowFactor n (lam n) i) / (n : ℝ)) := by
    filter_upwards [eventually_ge_atTop (2 * r + 4)] with n hn
    rw [rowFactor_eq_binomial]
    have hlinpos :
        0 <
          (2 * (lam n i : ℝ) + (n : ℝ) -
              ((2 * (i.val + 1) : ℕ) : ℝ)) /
            ((n : ℝ) - ((2 * (i.val + 1) : ℕ) : ℝ)) := by
      have hden := linearDenominator_pos hn i
      apply div_pos
      · have hlam' : 0 ≤ (lam n i : ℝ) := Nat.cast_nonneg _
        push_cast
        push_cast at hden
        linarith
      · simpa using hden
    have hbigpos :
        0 < ((lam n i + tailLength n r i).choose (lam n i) : ℝ) := by
      exact_mod_cast Nat.choose_pos (by omega : lam n i ≤ lam n i + tailLength n r i)
    have hsmallpos :
        0 < ((lam n i + rowTail i).choose (lam n i) : ℝ) := by
      exact_mod_cast Nat.choose_pos (by omega : lam n i ≤ lam n i + rowTail i)
    push_cast at hlinpos
    push_cast
    rw [Real.log_mul hlinpos.ne' (div_ne_zero hbigpos.ne' hsmallpos.ne'),
      Real.log_div hbigpos.ne' hsmallpos.ne']
    ring
  simpa using hsum.congr' heq

theorem tendsto_log_pairFactor_div
    {r : ℕ} (i j : Fin (r + 1)) (hij : i < j)
    (lam : ℕ → Fin (r + 1) → ℕ)
    {aᵢ aⱼ : ℝ} (haᵢ : 0 < aᵢ) (haⱼ : 0 < aⱼ)
    (hsep : aⱼ < aᵢ)
    (hi : Tendsto (fun n : ℕ => (lam n i : ℝ) / (n : ℝ))
      atTop (𝓝 aᵢ))
    (hj : Tendsto (fun n : ℕ => (lam n j : ℝ) / (n : ℝ))
      atTop (𝓝 aⱼ)) :
    Tendsto (fun n : ℕ => Real.log (pairFactor n (lam n) i j) / (n : ℝ))
      atTop (𝓝 0) := by
  have hd : 0 < (j.val : ℝ) - (i.val : ℝ) := by
    have h : (i.val : ℝ) < (j.val : ℝ) := by exact_mod_cast hij
    linarith
  have hconst :=
    tendsto_const_div_atTop_nhds_zero_nat ((j.val : ℝ) - (i.val : ℝ))
  have hdiffscaled := ((hi.sub hj).add hconst).div_const
    ((j.val : ℝ) - (i.val : ℝ))
  simp only [add_zero] at hdiffscaled
  have hdiff :
      Tendsto
        (fun n : ℕ =>
          (((lam n i : ℝ) - (lam n j : ℝ) +
              (j.val : ℝ) - (i.val : ℝ)) /
            ((j.val : ℝ) - (i.val : ℝ))) / (n : ℝ))
        atTop
        (𝓝 ((aᵢ - aⱼ) / ((j.val : ℝ) - (i.val : ℝ)))) := by
    refine hdiffscaled.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hn
    field_simp; ring
  have hdiffLog := tendsto_log_linear_div
    (div_pos (sub_pos.mpr hsep) hd) hdiff
  have hone := SpherePacking.tendsto_natCast_div_self
  have hshift :=
    tendsto_const_div_atTop_nhds_zero_nat
      ((i.val : ℝ) + (j.val : ℝ) + 2)
  have hsumScaled := (((hi.add hj).add hone).sub hshift).div
    (hone.sub hshift) (by norm_num)
  simp only [sub_zero, div_one] at hsumScaled
  have hsum :
      Tendsto
        (fun n : ℕ =>
          ((lam n i : ℝ) + (lam n j : ℝ) + (n : ℝ) -
              (i.val : ℝ) - (j.val : ℝ) - 2) /
            ((n : ℝ) - (i.val : ℝ) - (j.val : ℝ) - 2))
        atTop (𝓝 (aᵢ + aⱼ + 1)) := by
    refine hsumScaled.congr' ?_
    filter_upwards [eventually_gt_atTop (i.val + j.val + 2)] with n hn
    have hn' : (n : ℝ) ≠ 0 := by
      exact_mod_cast Nat.ne_of_gt (show 0 < n by omega)
    change
      (((lam n i : ℝ) / (n : ℝ) +
          (lam n j : ℝ) / (n : ℝ) + (n : ℝ) / (n : ℝ) -
          ((i.val : ℝ) + (j.val : ℝ) + 2) / (n : ℝ)) /
        ((n : ℝ) / (n : ℝ) -
          ((i.val : ℝ) + (j.val : ℝ) + 2) / (n : ℝ))) = _
    have hnum :
        (lam n i : ℝ) / (n : ℝ) +
            (lam n j : ℝ) / (n : ℝ) + (n : ℝ) / (n : ℝ) -
            ((i.val : ℝ) + (j.val : ℝ) + 2) / (n : ℝ) =
          ((lam n i : ℝ) + (lam n j : ℝ) + (n : ℝ) -
            ((i.val : ℝ) + (j.val : ℝ) + 2)) / (n : ℝ) := by
      ring
    have hden :
        (n : ℝ) / (n : ℝ) -
            ((i.val : ℝ) + (j.val : ℝ) + 2) / (n : ℝ) =
          ((n : ℝ) - ((i.val : ℝ) + (j.val : ℝ) + 2)) / (n : ℝ) := by
      ring
    rw [hnum, hden, div_div_div_cancel_right₀ hn']
    ring
  have hsumLog :
      Tendsto
        (fun n : ℕ =>
          Real.log
            (((lam n i : ℝ) + (lam n j : ℝ) + (n : ℝ) -
                (i.val : ℝ) - (j.val : ℝ) - 2) /
              ((n : ℝ) - (i.val : ℝ) - (j.val : ℝ) - 2)) /
            (n : ℝ))
        atTop (𝓝 0) := by
    have hlog := (Real.continuousAt_log
      (by positivity : aᵢ + aⱼ + 1 ≠ 0)).tendsto.comp hsum
    simpa [div_eq_mul_inv] using
      hlog.mul (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ))
  have htotal := hdiffLog.add hsumLog
  have heq :
      (fun n : ℕ =>
        Real.log
            (((lam n i : ℝ) - (lam n j : ℝ) +
                (j.val : ℝ) - (i.val : ℝ)) /
              ((j.val : ℝ) - (i.val : ℝ))) / (n : ℝ) +
          Real.log
            (((lam n i : ℝ) + (lam n j : ℝ) + (n : ℝ) -
                (i.val : ℝ) - (j.val : ℝ) - 2) /
              ((n : ℝ) - (i.val : ℝ) - (j.val : ℝ) - 2)) /
            (n : ℝ)) =ᶠ[atTop]
      (fun n : ℕ =>
        Real.log (pairFactor n (lam n) i j) / (n : ℝ)) := by
    filter_upwards [
      hdiff.eventually (Ioi_mem_nhds
        (div_pos (sub_pos.mpr hsep) hd)),
      hsum.eventually (Ioi_mem_nhds
        (by positivity : 0 < aᵢ + aⱼ + 1)),
      eventually_gt_atTop (0 : ℕ)] with n hfirst hsecond hn
    have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
    have hfirst' :
        0 <
          ((lam n i : ℝ) - (lam n j : ℝ) +
              (j.val : ℝ) - (i.val : ℝ)) /
            ((j.val : ℝ) - (i.val : ℝ)) :=
      (div_pos_iff_of_pos_right hn').mp hfirst
    unfold pairFactor
    rw [Real.log_mul hfirst'.ne' hsecond.ne']
    ring
  simpa using htotal.congr' heq

theorem tendsto_log_dimension_div
    {r : ℕ} (lam : ℕ → Fin (r + 1) → ℕ)
    (a : Fin (r + 1) → ℝ)
    (ha : ∀ i, 0 < a i)
    (hanti : StrictAnti a)
    (hdominant : ∀ n, Antitone (lam n))
    (hTop : ∀ i, Tendsto (fun n : ℕ => lam n i) atTop atTop)
    (hlim : ∀ i,
      Tendsto (fun n : ℕ => (lam n i : ℝ) / (n : ℝ))
        atTop (𝓝 (a i))) :
    Tendsto
      (fun n : ℕ => Real.log (dimension n (lam n)) / (n : ℝ))
      atTop
      (𝓝 (∑ i : Fin (r + 1),
        ((1 + a i) * Real.log (1 + a i) - a i * Real.log (a i)))) := by
  have hrows :
      Tendsto
        (fun n : ℕ =>
          ∑ i : Fin (r + 1), Real.log (rowFactor n (lam n) i) / (n : ℝ))
        atTop
        (𝓝 (∑ i : Fin (r + 1),
          ((1 + a i) * Real.log (1 + a i) - a i * Real.log (a i)))) := by
    exact tendsto_finsetSum Finset.univ fun i _ =>
      tendsto_log_rowFactor_div i lam (ha i) (hTop i) (hlim i)
  have hpair (i j : Fin (r + 1)) :
      Tendsto
        (fun n : ℕ =>
          if i < j then Real.log (pairFactor n (lam n) i j) / (n : ℝ)
            else 0)
        atTop (𝓝 0) := by
    by_cases hij : i < j
    · simp only [hij, ↓reduceIte]
      exact tendsto_log_pairFactor_div i j hij lam (ha i) (ha j)
        (hanti hij) (hlim i) (hlim j)
    · simp [hij]
  have hpairs :
      Tendsto
        (fun n : ℕ =>
          ∑ i : Fin (r + 1), ∑ j : Fin (r + 1),
            if i < j then Real.log (pairFactor n (lam n) i j) / (n : ℝ)
              else 0)
        atTop (𝓝 0) := by
    simpa using
      (tendsto_finsetSum Finset.univ fun i _ =>
        tendsto_finsetSum Finset.univ fun j _ => hpair i j)
  have hcombined := hrows.add hpairs
  have heq :
      (fun n : ℕ =>
        (∑ i : Fin (r + 1), Real.log (rowFactor n (lam n) i) / (n : ℝ)) +
          ∑ i : Fin (r + 1), ∑ j : Fin (r + 1),
            if i < j then Real.log (pairFactor n (lam n) i j) / (n : ℝ)
              else 0) =ᶠ[atTop]
      (fun n : ℕ => Real.log (dimension n (lam n)) / (n : ℝ)) := by
    filter_upwards [eventually_ge_atTop (2 * r + 4)] with n hn
    have hrow (i : Fin (r + 1)) : rowFactor n (lam n) i ≠ 0 :=
      (rowFactor_pos hn (lam n) i).ne'
    have hpair' (i j : Fin (r + 1)) :
        (if i < j then pairFactor n (lam n) i j else 1) ≠ 0 := by
      split_ifs with hij
      · exact (pairFactor_pos hn (hdominant n) hij).ne'
      · exact one_ne_zero
    have hinner (i : Fin (r + 1)) :
        (∏ j, if i < j then pairFactor n (lam n) i j else 1) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j _ => hpair' i j
    have hrowprod : (∏ i, rowFactor n (lam n) i) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ => hrow i
    have hpairprod :
        (∏ i, ∏ j, if i < j then pairFactor n (lam n) i j else 1) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ => hinner i
    have hloginner (i : Fin (r + 1)) :
        Real.log (∏ j, if i < j then pairFactor n (lam n) i j else 1) =
          ∑ j, if i < j then Real.log (pairFactor n (lam n) i j) else 0 := by
      rw [Real.log_prod fun j _ => hpair' i j]
      apply Finset.sum_congr rfl
      intro j _
      split_ifs <;> simp
    unfold dimension
    rw [Real.log_mul hrowprod hpairprod,
      Real.log_prod fun i _ => hrow i,
      Real.log_prod fun i _ => hinner i]
    simp_rw [hloginner]
    rw [add_div]
    simp_rw [Finset.sum_div]
    simp only [ite_div, zero_div]

  simpa using hcombined.congr' heq

theorem tendsto_log_dimension_div_log_two
    {r : ℕ} (lam : ℕ → Fin (r + 1) → ℕ)
    (a : Fin (r + 1) → ℝ)
    (ha : ∀ i, 0 < a i)
    (hanti : StrictAnti a)
    (hdominant : ∀ n, Antitone (lam n))
    (hTop : ∀ i, Tendsto (fun n : ℕ => lam n i) atTop atTop)
    (hlim : ∀ i,
      Tendsto (fun n : ℕ => (lam n i : ℝ) / (n : ℝ))
        atTop (𝓝 (a i))) :
    Tendsto
      (fun n : ℕ =>
        (Real.log (dimension n (lam n)) / (n : ℝ)) / Real.log 2)
      atTop (𝓝 (∑ i : Fin (r + 1), MetricCodes.sphericalEntropy (a i))) := by
  have h := (tendsto_log_dimension_div lam a ha hanti hdominant hTop hlim).div_const
    (Real.log 2)
  have hentropy :
      (∑ i : Fin (r + 1),
        ((1 + a i) * Real.log (1 + a i) - a i * Real.log (a i))) /
          Real.log 2 =
        ∑ i : Fin (r + 1), MetricCodes.sphericalEntropy (a i) := by
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    unfold MetricCodes.sphericalEntropy Real.logb
    ring
  rw [hentropy] at h
  exact h

def flooredWeight {r : ℕ} (a : Fin (r + 1) → ℝ) (n : ℕ)
    (i : Fin (r + 1)) : ℕ :=
  ⌊a i * (n : ℝ)⌋₊

theorem flooredWeight_antitone {r : ℕ}
    {a : Fin (r + 1) → ℝ} (ha : Antitone a) (n : ℕ) :
    Antitone (flooredWeight a n) := by
  intro i j hij
  unfold flooredWeight
  exact Nat.floor_mono
    (mul_le_mul_of_nonneg_right (ha hij) (Nat.cast_nonneg n))

end HigherHierarchy.Weyl

end

noncomputable section

set_option autoImplicit false

open scoped BigOperators

namespace HigherRepresentationGraph

abbrev AmbientWeight (r : ℕ) := Fin (r + 1) → ℕ

abbrev StabilizerWeight (r : ℕ) := Fin r → ℕ

def Interlaces {r : ℕ}
    (lam : AmbientWeight r) (μ : StabilizerWeight r) : Prop :=
  ∀ i : Fin r, μ i ≤ lam i.castSucc ∧ lam i.succ ≤ μ i

def StrictInterlaces {r : ℕ}
    (lam : AmbientWeight r) (μ : StabilizerWeight r) : Prop :=
  ∀ i : Fin r, μ i < lam i.castSucc ∧ lam i.succ < μ i

theorem StrictInterlaces.interlaces {r : ℕ}
    {lam : AmbientWeight r} {μ : StabilizerWeight r}
    (h : StrictInterlaces lam μ) : Interlaces lam μ := by
  intro i
  exact ⟨(h i).1.le, (h i).2.le⟩

theorem Interlaces.antitone_ambient {r : ℕ}
    {lam : AmbientWeight r} {μ : StabilizerWeight r}
    (h : Interlaces lam μ) : Antitone lam := by
  apply Fin.antitone_iff_succ_le.mpr
  intro i
  exact (h i).2.trans (h i).1

def raise {r : ℕ} (lam : AmbientWeight r)
    (i : Fin (r + 1)) : AmbientWeight r :=
  fun j => if j = i then lam j + 1 else lam j

def Adjacent {r : ℕ} (lam ν : AmbientWeight r) : Prop :=
  ∃ i : Fin (r + 1), ν = raise lam i ∨ lam = raise ν i

theorem Adjacent.symm {r : ℕ} {lam ν : AmbientWeight r}
    (h : Adjacent lam ν) : Adjacent ν lam := by
  obtain ⟨i, h | h⟩ := h
  · exact ⟨i, Or.inr h⟩
  · exact ⟨i, Or.inl h⟩

end HigherRepresentationGraph

end

noncomputable section

open scoped BigOperators InnerProductSpace TensorProduct

namespace MixedTensorRepresentations

abbrev Ambient (n : ℕ) := SpherePacking.Euclidean n

abbrev TensorSquare (n : ℕ) := Ambient n ⊗[ℝ] Ambient n

def alternatingSubmodule (n : ℕ) : Submodule ℝ (TensorSquare n) :=
  LinearMap.ker
    (LinearMap.id +
      (TensorProduct.comm ℝ (Ambient n) (Ambient n)).toLinearMap)

noncomputable instance alternatingSubmodule_innerProductSpace (n : ℕ) :
    InnerProductSpace ℝ (alternatingSubmodule n) :=
  Submodule.innerProductSpace _

open SpherePacking.HarmonicCoordinateOperators

end MixedTensorRepresentations

end

noncomputable section

set_option autoImplicit false

open scoped BigOperators

namespace TwoRowYoungBidegreeDecomposition

open MetricCodes.Spherical.HigherHarmonicYoung

theorem coeff_X_mul_pderiv {R σ : Type*} [CommSemiring R]
    (p : MvPolynomial σ R) (a : σ) (d : σ →₀ ℕ) :
    (MvPolynomial.X a * MvPolynomial.pderiv a p).coeff d =
      d a • p.coeff d := by
  classical
  induction p using MvPolynomial.induction_on' with
  | add p q hp hq =>
      simp [map_add, mul_add, hp, hq, smul_add]
  | monomial m c =>
      rw [MvPolynomial.X_mul_pderiv_monomial,
        MvPolynomial.coeff_smul, MvPolynomial.coeff_monomial]
      split_ifs with h
      · subst m
        rfl
      · simp

end TwoRowYoungBidegreeDecomposition

end

namespace HigherHarmonicYoung

noncomputable section

set_option autoImplicit false

open scoped BigOperators
open MetricCodes.Spherical.TwoRowYoungBidegreeDecomposition

def rowExponent {r n : ℕ}
    (d : Fin ((r + 1) * n) →₀ ℕ) (i : Fin (r + 1)) : Fin n →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun j => d (variableIndex i j)

@[simp] theorem rowExponent_apply {r n : ℕ}
    (d : Fin ((r + 1) * n) →₀ ℕ)
    (i : Fin (r + 1)) (j : Fin n) :
    rowExponent d i j = d (variableIndex i j) := rfl

theorem rowExponent_degree {r n : ℕ}
    (d : Fin ((r + 1) * n) →₀ ℕ) (i : Fin (r + 1)) :
    (rowExponent d i).degree =
      ∑ j : Fin n, d (variableIndex i j) := by
  rw [Finsupp.degree_eq_sum]
  rfl

theorem degree_eq_sum_rowExponent {r n : ℕ}
    (d : Fin ((r + 1) * n) →₀ ℕ) :
    d.degree = ∑ i : Fin (r + 1), (rowExponent d i).degree := by
  rw [Finsupp.degree_eq_sum]
  simp_rw [rowExponent_degree]
  have h := Equiv.sum_comp
    (finProdFinEquiv (m := r + 1) (n := n)) (fun k => d k)
  simpa [variableIndex, Fintype.sum_prod_type] using h.symm

theorem coeff_rowEuler {r n : ℕ}
    (p : PolynomialSpace r n) (i : Fin (r + 1))
    (d : Fin ((r + 1) * n) →₀ ℕ) :
    (rowEuler r n i p).coeff d =
      (rowExponent d i).degree • p.coeff d := by
  rw [rowEuler_apply, MvPolynomial.coeff_sum]
  simp_rw [coeff_X_mul_pderiv]
  rw [Finset.sum_nsmul_assoc, rowExponent_degree]

theorem harmonicYoung_rowExponent_degree {r n : ℕ}
    (lam : Fin (r + 1) → ℕ) (p : HarmonicYoungSpace (n := n) lam)
    (d : Fin ((r + 1) * n) →₀ ℕ)
    (hd : (p : PolynomialSpace r n).coeff d ≠ 0)
    (i : Fin (r + 1)) :
    (rowExponent d i).degree = lam i := by
  have hrow :=
    ((mem_harmonicYoungSubmodule lam
      (p : PolynomialSpace r n)).mp p.property).2.1 i
  have hcoeff := congrArg (MvPolynomial.coeff d) hrow
  rw [coeff_rowEuler, MvPolynomial.coeff_smul] at hcoeff
  have hmul :
      ((rowExponent d i).degree : ℝ) *
          (p : PolynomialSpace r n).coeff d =
        (lam i : ℝ) * (p : PolynomialSpace r n).coeff d := by
    simpa [nsmul_eq_mul] using hcoeff
  exact_mod_cast mul_right_cancel₀ hd hmul

def flattenRowExponents {r n : ℕ}
    (a : Fin (r + 1) → (Fin n →₀ ℕ)) :
    Fin ((r + 1) * n) →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun k =>
    a ((finProdFinEquiv (m := r + 1) (n := n)).symm k).1
      ((finProdFinEquiv (m := r + 1) (n := n)).symm k).2

@[simp] theorem flattenRowExponents_apply {r n : ℕ}
    (a : Fin (r + 1) → (Fin n →₀ ℕ))
    (i : Fin (r + 1)) (j : Fin n) :
    flattenRowExponents a (variableIndex i j) = a i j := by
  change
    a ((finProdFinEquiv (m := r + 1) (n := n)).symm
        (variableIndex i j)).1
      ((finProdFinEquiv (m := r + 1) (n := n)).symm
        (variableIndex i j)).2 = a i j
  have hpair :
      (finProdFinEquiv (m := r + 1) (n := n)).symm
          (variableIndex i j) = (i, j) :=
    (finProdFinEquiv (m := r + 1) (n := n)).symm_apply_apply (i, j)
  rw [hpair]

@[simp] theorem rowExponent_flattenRowExponents {r n : ℕ}
    (a : Fin (r + 1) → (Fin n →₀ ℕ)) (i : Fin (r + 1)) :
    rowExponent (flattenRowExponents a) i = a i := by
  apply Finsupp.ext
  intro j
  exact flattenRowExponents_apply a i j

@[simp] theorem flattenRowExponents_rowExponent {r n : ℕ}
    (d : Fin ((r + 1) * n) →₀ ℕ) :
    flattenRowExponents (fun i => rowExponent d i) = d := by
  apply Finsupp.ext
  intro k
  let i := ((finProdFinEquiv (m := r + 1) (n := n)).symm k).1
  let j := ((finProdFinEquiv (m := r + 1) (n := n)).symm k).2
  have hk : variableIndex i j = k := by
    change
      finProdFinEquiv
        (((finProdFinEquiv (m := r + 1) (n := n)).symm k).1,
          ((finProdFinEquiv (m := r + 1) (n := n)).symm k).2) = k
    exact (finProdFinEquiv (m := r + 1) (n := n)).apply_symm_apply k
  rw [← hk]
  simp

theorem flattenRowExponents_injective {r n : ℕ} :
    Function.Injective
      (flattenRowExponents (r := r) (n := n)) := by
  intro a b hab
  funext i
  have hrow := congrArg (fun d => rowExponent d i) hab
  simpa using hrow

def rowDegreeFamilies {r n : ℕ}
    (lam : Fin (r + 1) → ℕ) :
    Finset (Fin (r + 1) → (Fin n →₀ ℕ)) :=
  ((Finset.univ : Finset (Fin (r + 1))).pi
    (fun i => (Finset.univ : Finset (Fin n)).finsuppAntidiag (lam i))).image
      (fun f i => f i (Finset.mem_univ i))

theorem mem_rowDegreeFamilies {r n : ℕ}
    (lam : Fin (r + 1) → ℕ)
    (a : Fin (r + 1) → (Fin n →₀ ℕ)) :
    a ∈ rowDegreeFamilies lam ↔
      ∀ i : Fin (r + 1), (a i).degree = lam i := by
  unfold rowDegreeFamilies
  rw [Finset.mem_image]
  constructor
  · rintro ⟨f, hf, hfa⟩ i
    have hi := Finset.mem_pi.mp hf i (Finset.mem_univ i)
    have hdegree :
        (f i (Finset.mem_univ i)).degree = lam i := by
      simpa [Finset.mem_finsuppAntidiag, Finsupp.degree_eq_sum] using hi
    have hai := congrFun hfa i
    simpa [hai] using hdegree
  · intro ha
    let f : (i : Fin (r + 1)) →
        i ∈ (Finset.univ : Finset (Fin (r + 1))) → (Fin n →₀ ℕ) :=
      fun i _ => a i
    refine ⟨f, ?_, ?_⟩
    · apply Finset.mem_pi.mpr
      intro i _
      simpa [f, Finset.mem_finsuppAntidiag, Finsupp.degree_eq_sum]
        using ha i
    · rfl

theorem card_rowDegreeFamilies {r n : ℕ}
    (lam : Fin (r + 1) → ℕ) :
    (rowDegreeFamilies (n := n) lam).card =
      ∏ i : Fin (r + 1), (n + lam i - 1).choose (lam i) := by
  unfold rowDegreeFamilies
  have hinj :
      Function.Injective
        (fun f : (i : Fin (r + 1)) →
            i ∈ (Finset.univ : Finset (Fin (r + 1))) →
              (Fin n →₀ ℕ) =>
          fun i => f i (Finset.mem_univ i)) := by
    intro f g h
    funext i hi
    exact congrFun h i
  rw [Finset.card_image_of_injective _ hinj, Finset.card_pi]
  simp [Finset.card_finsuppAntidiag_nat_eq_choose]

def youngMultihomogeneousExponents {r : ℕ} (n : ℕ)
    (lam : Fin (r + 1) → ℕ) :
    Finset (Fin ((r + 1) * n) →₀ ℕ) :=
  (rowDegreeFamilies (n := n) lam).image flattenRowExponents

theorem card_youngMultihomogeneousExponents {r n : ℕ}
    (lam : Fin (r + 1) → ℕ) :
    (youngMultihomogeneousExponents n lam).card =
      ∏ i : Fin (r + 1), (n + lam i - 1).choose (lam i) := by
  unfold youngMultihomogeneousExponents
  rw [Finset.card_image_of_injective _ flattenRowExponents_injective]
  exact card_rowDegreeFamilies lam

def youngMultihomogeneousSubmodule {r : ℕ} (n : ℕ)
    (lam : Fin (r + 1) → ℕ) : Submodule ℝ (PolynomialSpace r n) :=
  MvPolynomial.restrictSupport ℝ
    (youngMultihomogeneousExponents n lam :
      Set (Fin ((r + 1) * n) →₀ ℕ))

theorem finrank_youngMultihomogeneousSubmodule {r n : ℕ}
    (lam : Fin (r + 1) → ℕ) :
    Module.finrank ℝ (youngMultihomogeneousSubmodule n lam) =
      ∏ i : Fin (r + 1), (n + lam i - 1).choose (lam i) := by
  change Module.finrank ℝ
    (MvPolynomial.restrictSupport ℝ
      (youngMultihomogeneousExponents n lam :
        Set (Fin ((r + 1) * n) →₀ ℕ))) = _
  rw [Module.finrank_eq_card_finset_basis
    (MvPolynomial.basisRestrictSupport ℝ
      (youngMultihomogeneousExponents n lam :
        Set (Fin ((r + 1) * n) →₀ ℕ)))]
  exact card_youngMultihomogeneousExponents lam

theorem harmonicYoung_mem_youngMultihomogeneousSubmodule {r n : ℕ}
    (lam : Fin (r + 1) → ℕ)
    (p : HarmonicYoungSpace (n := n) lam) :
    (p : PolynomialSpace r n) ∈
      youngMultihomogeneousSubmodule n lam := by
  change
    (p : PolynomialSpace r n).support ⊆
      youngMultihomogeneousExponents n lam
  intro d hd
  have hcoeff : (p : PolynomialSpace r n).coeff d ≠ 0 :=
    MvPolynomial.mem_support_iff.mp hd
  unfold youngMultihomogeneousExponents
  rw [Finset.mem_image]
  refine ⟨fun i => rowExponent d i, ?_,
    flattenRowExponents_rowExponent d⟩
  apply (mem_rowDegreeFamilies lam _).2
  intro i
  exact harmonicYoung_rowExponent_degree lam p d hcoeff i

end

noncomputable section

set_option autoImplicit false

open scoped BigOperators

instance youngMultihomogeneousSubmodule_finiteDimensional
    {r n : ℕ} (lam : Fin (r + 1) → ℕ) :
    FiniteDimensional ℝ (youngMultihomogeneousSubmodule n lam) := by
  change FiniteDimensional ℝ
    (MvPolynomial.restrictSupport ℝ
      (↑(youngMultihomogeneousExponents n lam) :
        Set (Fin ((r + 1) * n) →₀ ℕ)))
  exact FiniteDimensional.of_finite_basis
    (MvPolynomial.basisRestrictSupport ℝ
      (↑(youngMultihomogeneousExponents n lam) :
        Set (Fin ((r + 1) * n) →₀ ℕ)))
    (Finset.finite_toSet _)

theorem youngMultihomogeneous_rowExponent_degree
    {r n : ℕ} (lam : Fin (r + 1) → ℕ)
    {p : PolynomialSpace r n}
    (hp : p ∈ youngMultihomogeneousSubmodule n lam)
    {d : Fin ((r + 1) * n) →₀ ℕ}
    (hd : p.coeff d ≠ 0) (i : Fin (r + 1)) :
    (rowExponent d i).degree = lam i := by
  change p.support ⊆ youngMultihomogeneousExponents n lam at hp
  have hd' : d ∈ p.support := MvPolynomial.mem_support_iff.mpr hd
  have hfamily : d ∈ youngMultihomogeneousExponents n lam := hp hd'
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hfamily
  simpa using (mem_rowDegreeFamilies lam a).mp ha i

theorem youngMultihomogeneous_rowEuler
    {r n : ℕ} (lam : Fin (r + 1) → ℕ)
    (p : youngMultihomogeneousSubmodule n lam)
    (i : Fin (r + 1)) :
    rowEuler r n i (p : PolynomialSpace r n) =
      (lam i : ℝ) • (p : PolynomialSpace r n) := by
  apply MvPolynomial.ext
  intro d
  rw [coeff_rowEuler, MvPolynomial.coeff_smul]
  by_cases hd : (p : PolynomialSpace r n).coeff d = 0
  · simp [hd]
  · rw [youngMultihomogeneous_rowExponent_degree lam p.property hd i]
    simp [nsmul_eq_mul]

theorem youngMultihomogeneous_isHomogeneous
    {r n : ℕ} (lam : Fin (r + 1) → ℕ)
    (p : youngMultihomogeneousSubmodule n lam) :
    (p : PolynomialSpace r n).IsHomogeneous (∑ i, lam i) := by
  intro d hd
  have hdegree : d.degree = ∑ i : Fin (r + 1), lam i := by
    rw [degree_eq_sum_rowExponent d]
    apply Finset.sum_congr rfl
    intro i _
    exact youngMultihomogeneous_rowExponent_degree lam p.property hd i
  simpa [Finsupp.degree_eq_weight_one, Pi.one_def] using hdegree

end

end HigherHarmonicYoung

end Spherical

noncomputable section

open scoped BigOperators Matrix InnerProductSpace

namespace HigherProjectionGraph

variable {I X : Type*} [Fintype I] [DecidableEq I]

structure Data (I X : Type*) [Fintype I] [DecidableEq I]
    (D d Q : ℕ) where
  dimension : I → ℕ
  dimension_pos : ∀ i, 0 < dimension i
  block : I → Matrix (Fin D) (Fin D) ℝ
  block_symmetric : ∀ i, (block i)ᵀ = block i
  block_idempotent : ∀ i, block i * block i = block i
  block_orthogonal : ∀ i j, i ≠ j → block i * block j = 0
  block_complete : (∑ i, block i) = 1
  block_trace : ∀ i, Matrix.trace (block i) = (dimension i : ℝ)
  fibre : I → X → Matrix (Fin D) (Fin d) ℝ
  fibre_isometry : ∀ i x, (fibre i x)ᵀ * fibre i x = 1
  fibre_support : ∀ i x, block i * fibre i x = fibre i x
  correlation : X → X → ℝ
  axis : X → Matrix (Fin Q) (Fin D) ℝ
  axis_inner : ∀ x y,
    (axis x)ᵀ * axis y = correlation x y • (1 : Matrix (Fin D) (Fin D) ℝ)
  probability : I → I → ℝ
  probability_nonneg : ∀ target source, 0 ≤ probability target source
  balance : ∀ target source,
    (dimension target : ℝ) * probability target source =
      (dimension source : ℝ) * probability source target
  channel : I → I → Matrix (Fin Q) (Fin D) ℝ
  channel_isometry : ∀ target source,
    (channel target source)ᵀ * channel target source =
      if 0 < probability target source then block source else 0
  channel_orthogonal : ∀ target source target' source',
    (target, source) ≠ (target', source') →
      (channel target source)ᵀ * channel target' source' = 0
  channel_axis : ∀ target source j x,
    (channel target source)ᵀ * axis x * fibre j x =
      if target = j then
        Real.sqrt (probability target source) • fibre source x
      else 0
  eigenvalue : ℝ
  eigenvalue_pos : 0 < eigenvalue
  eigenvector : I → ℝ
  eigenvector_pos : ∀ i, 0 < eigenvector i
  eigenvector_unit : (∑ i, eigenvector i ^ 2) = 1
  eigenvector_equation : ∀ i,
    (∑ j, Real.sqrt (probability i j * probability j i) * eigenvector j) =
      eigenvalue * eigenvector i

namespace Data

variable {D d Q : ℕ} (A : Data I X D d Q)

def weight (i : I) : ℝ :=
  Real.sqrt (A.dimension i : ℝ) * A.eigenvector i

theorem weight_pos (i : I) : 0 < A.weight i := by
  exact mul_pos
    (Real.sqrt_pos.2 (by exact_mod_cast A.dimension_pos i))
    (A.eigenvector_pos i)

def normalization : ℝ := ∑ i, A.weight i

theorem normalization_pos [Nonempty I] : 0 < A.normalization := by
  unfold normalization
  exact Finset.sum_pos (fun i _ => A.weight_pos i) Finset.univ_nonempty

theorem sqrt_dimension_mul_symmetric_edge (target source : I) :
    Real.sqrt (A.dimension source : ℝ) *
        Real.sqrt
          (A.probability source target * A.probability target source) =
      A.probability target source * Real.sqrt (A.dimension target : ℝ) := by
  have hs : 0 ≤ (A.dimension source : ℝ) := Nat.cast_nonneg _
  have ht : 0 ≤ (A.dimension target : ℝ) := Nat.cast_nonneg _
  have hpst := A.probability_nonneg source target
  have hpts := A.probability_nonneg target source
  have hsquare :
      (Real.sqrt (A.dimension source : ℝ) *
        Real.sqrt
          (A.probability source target * A.probability target source)) ^ 2 =
      (A.probability target source *
        Real.sqrt (A.dimension target : ℝ)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hs,
      Real.sq_sqrt (mul_nonneg hpst hpts),
      mul_pow, Real.sq_sqrt ht]
    have hb := A.balance target source
    nlinarith
  nlinarith [Real.sqrt_nonneg (A.dimension source : ℝ),
    Real.sqrt_nonneg
      (A.probability source target * A.probability target source),
    Real.sqrt_nonneg (A.dimension target : ℝ),
    mul_nonneg hpts (Real.sqrt_nonneg (A.dimension target : ℝ)),
    mul_nonneg (Real.sqrt_nonneg (A.dimension source : ℝ))
      (Real.sqrt_nonneg
        (A.probability source target * A.probability target source))]

theorem weighted_eigenvector_equation (source : I) :
    (∑ target, A.probability target source * A.weight target) =
      A.eigenvalue * A.weight source := by
  calc
    (∑ target, A.probability target source * A.weight target) =
        ∑ target,
          Real.sqrt (A.dimension source : ℝ) *
            (Real.sqrt
              (A.probability source target *
                A.probability target source) * A.eigenvector target) := by
          apply Finset.sum_congr rfl
          intro target _
          change
            A.probability target source *
                (Real.sqrt (A.dimension target : ℝ) *
                  A.eigenvector target) = _
          calc
            A.probability target source *
                (Real.sqrt (A.dimension target : ℝ) *
                  A.eigenvector target) =
                (A.probability target source *
                  Real.sqrt (A.dimension target : ℝ)) *
                    A.eigenvector target := by ring
            _ = (Real.sqrt (A.dimension source : ℝ) *
                  Real.sqrt
                    (A.probability source target *
                      A.probability target source)) *
                    A.eigenvector target := by
                  rw [A.sqrt_dimension_mul_symmetric_edge target source]
            _ = _ := by ring
    _ = Real.sqrt (A.dimension source : ℝ) *
          (∑ target,
            Real.sqrt
              (A.probability source target *
                A.probability target source) * A.eigenvector target) := by
          rw [Finset.mul_sum]
    _ = A.eigenvalue * A.weight source := by
          rw [A.eigenvector_equation source]
          change
            Real.sqrt (A.dimension source : ℝ) *
                (A.eigenvalue * A.eigenvector source) =
              A.eigenvalue *
                (Real.sqrt (A.dimension source : ℝ) *
                  A.eigenvector source)
          ring

def amplitude (i : I) : ℝ :=
  Real.sqrt (A.weight i / A.normalization)

theorem amplitude_pos [Nonempty I] (i : I) : 0 < A.amplitude i := by
  unfold amplitude
  exact Real.sqrt_pos.2
    (div_pos (A.weight_pos i) A.normalization_pos)

theorem amplitude_sq [Nonempty I] (i : I) :
    A.amplitude i ^ 2 = A.weight i / A.normalization := by
  unfold amplitude
  exact Real.sq_sqrt
    (div_nonneg (A.weight_pos i).le A.normalization_pos.le)

theorem amplitude_sq_sum [Nonempty I] :
    (∑ i, A.amplitude i ^ 2) = 1 := by
  simp_rw [A.amplitude_sq]
  rw [← Finset.sum_div]
  exact div_self A.normalization_pos.ne'

theorem amplitude_eigenvector_equation [Nonempty I] (source : I) :
    (∑ target,
      A.probability target source * A.amplitude target ^ 2) =
      A.eigenvalue * A.amplitude source ^ 2 := by
  simp_rw [A.amplitude_sq]
  calc
    (∑ target,
      A.probability target source *
        (A.weight target / A.normalization)) =
        (∑ target, A.probability target source * A.weight target) /
          A.normalization := by
            rw [Finset.sum_div]
            apply Finset.sum_congr rfl
            intro target _
            ring
    _ = A.eigenvalue * (A.weight source / A.normalization) := by
          rw [A.weighted_eigenvector_equation source]
          ring

theorem fibre_orthogonal {i j : I} (hij : i ≠ j) (x y : X) :
    (A.fibre i x)ᵀ * A.fibre j y = 0 := by
  have hleft : (A.fibre i x)ᵀ * A.block i = (A.fibre i x)ᵀ := by
    have h := congrArg Matrix.transpose (A.fibre_support i x)
    simpa [Matrix.transpose_mul, A.block_symmetric i] using h
  calc
    (A.fibre i x)ᵀ * A.fibre j y =
        ((A.fibre i x)ᵀ * A.block i) *
          (A.block j * A.fibre j y) := by
            rw [hleft, A.fibre_support j y]
    _ = (A.fibre i x)ᵀ *
          ((A.block i * A.block j) * A.fibre j y) := by
            simp only [Matrix.mul_assoc]
    _ = 0 := by rw [A.block_orthogonal i j hij]; simp

def combinedFibre (x : X) : Matrix (Fin D) (Fin d) ℝ :=
  ∑ i, A.amplitude i • A.fibre i x

private theorem weighted_matrix_transpose_mul_metriccodes2_81758290
    {ι m n : Type*} [Fintype ι] [Fintype m]
    (c e : ι → ℝ) (U V : ι → Matrix m n ℝ) :
    (∑ i, c i • U i)ᵀ * (∑ j, e j • V j) =
      ∑ i, ∑ j, (c i * e j) • ((U i)ᵀ * V j) := by
  classical
  simp only [Matrix.transpose_sum, Matrix.transpose_smul,
    Matrix.sum_mul, Matrix.mul_sum, Matrix.smul_mul,
    Matrix.mul_smul]
  simp_rw [Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp [mul_comm]

theorem combinedFibre_isometry [Nonempty I] (x : X) :
    (A.combinedFibre x)ᵀ * A.combinedFibre x = 1 := by
  classical
  unfold combinedFibre
  rw [weighted_matrix_transpose_mul_metriccodes2_81758290]
  have hcross (i j : I) :
      (A.fibre i x)ᵀ * A.fibre j x =
        if i = j then 1 else 0 := by
    split_ifs with h
    · subst j
      exact A.fibre_isometry i x
    · exact A.fibre_orthogonal h x x
  simp_rw [hcross]
  simp only [smul_ite, smul_zero]
  have hsum := A.amplitude_sq_sum
  simpa [pow_two, ← Finset.sum_smul] using
    congrArg (fun r : ℝ => r • (1 : Matrix (Fin d) (Fin d) ℝ)) hsum

def combinedProjection (x : X) : Matrix (Fin D) (Fin D) ℝ :=
  A.combinedFibre x * (A.combinedFibre x)ᵀ

theorem combinedProjection_symmetric (x : X) :
    (A.combinedProjection x)ᵀ = A.combinedProjection x := by
  simp [combinedProjection, Matrix.transpose_mul]

theorem combinedProjection_idempotent [Nonempty I] (x : X) :
    A.combinedProjection x * A.combinedProjection x =
      A.combinedProjection x := by
  unfold combinedProjection
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc (A.combinedFibre x)ᵀ,
    A.combinedFibre_isometry x]
  simp

theorem combinedProjection_trace [Nonempty I] (x : X) :
    Matrix.trace (A.combinedProjection x) = (d : ℝ) := by
  unfold combinedProjection
  rw [Matrix.trace_mul_comm, A.combinedFibre_isometry x,
    Matrix.trace_one]
  simp

def projectionFamily [Nonempty I] : MetricCodes.ProjectionFamily X D d where
  projection := A.combinedProjection
  symmetric := A.combinedProjection_symmetric
  idempotent := A.combinedProjection_idempotent
  trace_eq := A.combinedProjection_trace

def edgeCoefficient [Nonempty I] (target source : I) : ℝ :=
  Real.sqrt (A.probability target source) * A.amplitude target /
    (Real.sqrt A.eigenvalue * A.amplitude source)

theorem edgeCoefficient_sq [Nonempty I] (target source : I) :
    A.edgeCoefficient target source ^ 2 =
      A.probability target source * A.amplitude target ^ 2 /
        (A.eigenvalue * A.amplitude source ^ 2) := by
  unfold edgeCoefficient
  rw [div_pow, mul_pow, mul_pow,
    Real.sq_sqrt (A.probability_nonneg target source),
    Real.sq_sqrt A.eigenvalue_pos.le]

theorem edgeCoefficient_sq_sum [Nonempty I] (source : I) :
    (∑ target, A.edgeCoefficient target source ^ 2) = 1 := by
  simp_rw [A.edgeCoefficient_sq]
  rw [← Finset.sum_div, A.amplitude_eigenvector_equation]
  exact div_self
    (mul_ne_zero A.eigenvalue_pos.ne'
      (pow_ne_zero _ (A.amplitude_pos source).ne'))

def assembledChannel [Nonempty I] : Matrix (Fin Q) (Fin D) ℝ :=
  ∑ e : I × I, A.edgeCoefficient e.1 e.2 • A.channel e.1 e.2

theorem edgeCoefficient_smul_channelGram [Nonempty I]
    (target source : I) :
    (A.edgeCoefficient target source ^ 2) •
      (if 0 < A.probability target source then A.block source else 0) =
        (A.edgeCoefficient target source ^ 2) • A.block source := by
  split_ifs with hp
  · rfl
  · have hzero : A.probability target source = 0 :=
      le_antisymm (le_of_not_gt hp)
        (A.probability_nonneg target source)
    simp [edgeCoefficient, hzero]

theorem assembledChannel_isometry [Nonempty I] :
    (A.assembledChannel)ᵀ * A.assembledChannel =
      (1 : Matrix (Fin D) (Fin D) ℝ) := by
  classical
  unfold assembledChannel
  rw [weighted_matrix_transpose_mul_metriccodes2_81758290]
  have hcross (e f : I × I) :
      (A.channel e.1 e.2)ᵀ * A.channel f.1 f.2 =
        if e = f then
          if 0 < A.probability e.1 e.2 then A.block e.2 else 0
        else 0 := by
    by_cases hef : e = f
    · subst f
      simp [A.channel_isometry]
    · simp [hef,
        A.channel_orthogonal e.1 e.2 f.1 f.2
          (by simpa using hef)]
  simp_rw [hcross]
  simp only [smul_ite, smul_zero]
  simp only [Fintype.sum_ite_eq]
  have hedge (target source : I) :
      (if 0 < A.probability target source then
        (A.edgeCoefficient target source ^ 2) • A.block source
      else 0) =
        (A.edgeCoefficient target source ^ 2) • A.block source := by
    simpa [smul_ite] using
      A.edgeCoefficient_smul_channelGram target source
  simp_rw [← pow_two, hedge]
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  calc
    (∑ source, ∑ target,
      A.edgeCoefficient target source ^ 2 • A.block source) =
        ∑ source,
          (∑ target, A.edgeCoefficient target source ^ 2) •
            A.block source := by
              simp_rw [Finset.sum_smul]
    _ = ∑ source, A.block source := by
          simp_rw [A.edgeCoefficient_sq_sum, one_smul]
    _ = 1 := A.block_complete

theorem edgeCoefficient_axis_scalar [Nonempty I]
    (target source : I) :
    A.edgeCoefficient target source * A.amplitude target *
        Real.sqrt (A.probability target source) =
      A.probability target source * A.amplitude target ^ 2 /
        (Real.sqrt A.eigenvalue * A.amplitude source) := by
  unfold edgeCoefficient
  have hp := A.probability_nonneg target source
  have he : Real.sqrt A.eigenvalue ≠ 0 :=
    (Real.sqrt_pos.2 A.eigenvalue_pos).ne'
  have ha : A.amplitude source ≠ 0 :=
    (A.amplitude_pos source).ne'
  field_simp
  nlinarith [Real.sq_sqrt hp]

theorem edgeCoefficient_axis_sum [Nonempty I] (source : I) :
    (∑ target,
      A.edgeCoefficient target source * A.amplitude target *
        Real.sqrt (A.probability target source)) =
      Real.sqrt A.eigenvalue * A.amplitude source := by
  simp_rw [A.edgeCoefficient_axis_scalar]
  rw [← Finset.sum_div, A.amplitude_eigenvector_equation]
  have he : Real.sqrt A.eigenvalue ≠ 0 :=
    (Real.sqrt_pos.2 A.eigenvalue_pos).ne'
  have ha : A.amplitude source ≠ 0 :=
    (A.amplitude_pos source).ne'
  field_simp
  nlinarith [Real.sq_sqrt A.eigenvalue_pos.le]

theorem assembledChannel_axis [Nonempty I] (x : X) :
    (A.assembledChannel)ᵀ * A.axis x * A.combinedFibre x =
      Real.sqrt A.eigenvalue • A.combinedFibre x := by
  classical
  unfold assembledChannel combinedFibre
  simp only [Matrix.transpose_sum, Matrix.transpose_smul,
    Matrix.sum_mul, Matrix.mul_sum, Matrix.smul_mul,
    Matrix.mul_smul]
  simp_rw [A.channel_axis]
  simp only [smul_ite, smul_zero]
  simp_rw [Fintype.sum_prod_type]
  simp only [Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp only [smul_ite, smul_zero]
  calc
    (∑ target, ∑ j, ∑ source,
        if target = j then
          A.amplitude j •
            (A.edgeCoefficient target source *
              Real.sqrt (A.probability target source)) •
                A.fibre source x
        else 0) =
        ∑ target, ∑ source,
          (A.amplitude target *
            (A.edgeCoefficient target source *
              Real.sqrt (A.probability target source))) •
                A.fibre source x := by
          apply Finset.sum_congr rfl
          intro target _
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro source _
          simp [smul_smul]
    _ = ∑ source,
          (Real.sqrt A.eigenvalue * A.amplitude source) •
            A.fibre source x := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro source _
          rw [← Finset.sum_smul]
          congr 1
          calc
            (∑ target,
              A.amplitude target *
                (A.edgeCoefficient target source *
                  Real.sqrt (A.probability target source))) =
                ∑ target,
                  A.edgeCoefficient target source * A.amplitude target *
                    Real.sqrt (A.probability target source) := by
                    apply Finset.sum_congr rfl
                    intro target _
                    ring
            _ = _ := A.edgeCoefficient_axis_sum source

theorem assembledChannel_axis_projection [Nonempty I] (x : X) :
    (A.assembledChannel)ᵀ * A.axis x * A.combinedProjection x =
      Real.sqrt A.eigenvalue • A.combinedProjection x := by
  unfold combinedProjection
  rw [← Matrix.mul_assoc,
    A.assembledChannel_axis x, Matrix.smul_mul]

theorem projection_axis_transpose_assembled [Nonempty I] (x : X) :
    A.combinedProjection x * (A.axis x)ᵀ * A.assembledChannel =
      Real.sqrt A.eigenvalue • A.combinedProjection x := by
  have h := congrArg Matrix.transpose
    (A.assembledChannel_axis_projection x)
  simpa [Matrix.transpose_mul,
    A.combinedProjection_symmetric x, Matrix.mul_assoc] using h

def lift [Nonempty I] (x : X) : Matrix (Fin Q) (Fin D) ℝ :=
  A.axis x * A.combinedProjection x

def bulk [Nonempty I] (x : X) : Matrix (Fin Q) (Fin D) ℝ :=
  A.assembledChannel * A.combinedProjection x

def remainder [Nonempty I] (x : X) : Matrix (Fin Q) (Fin D) ℝ :=
  A.lift x - Real.sqrt A.eigenvalue • A.bulk x

theorem lift_transpose_mul_lift [Nonempty I] (x y : X) :
    (A.lift x)ᵀ * A.lift y =
      A.correlation x y •
        (A.combinedProjection x * A.combinedProjection y) := by
  unfold lift
  rw [Matrix.transpose_mul, A.combinedProjection_symmetric x,
    Matrix.mul_assoc, ← Matrix.mul_assoc (A.axis x)ᵀ,
    A.axis_inner x y]
  simp

theorem bulk_transpose_mul_bulk [Nonempty I] (x y : X) :
    (A.bulk x)ᵀ * A.bulk y =
      A.combinedProjection x * A.combinedProjection y := by
  unfold bulk
  rw [Matrix.transpose_mul, A.combinedProjection_symmetric x,
    Matrix.mul_assoc,
    ← Matrix.mul_assoc (A.assembledChannel)ᵀ,
    A.assembledChannel_isometry]
  simp

theorem lift_transpose_mul_bulk [Nonempty I] (x y : X) :
    (A.lift x)ᵀ * A.bulk y =
      Real.sqrt A.eigenvalue •
        (A.combinedProjection x * A.combinedProjection y) := by
  unfold lift bulk
  calc
    (A.axis x * A.combinedProjection x)ᵀ *
        (A.assembledChannel * A.combinedProjection y) =
      (A.combinedProjection x * (A.axis x)ᵀ *
        A.assembledChannel) * A.combinedProjection y := by
          simp [Matrix.transpose_mul,
            A.combinedProjection_symmetric x, Matrix.mul_assoc]
    _ = _ := by
      rw [A.projection_axis_transpose_assembled x,
        Matrix.smul_mul]

theorem bulk_transpose_mul_lift [Nonempty I] (x y : X) :
    (A.bulk x)ᵀ * A.lift y =
      Real.sqrt A.eigenvalue •
        (A.combinedProjection x * A.combinedProjection y) := by
  unfold bulk lift
  calc
    (A.assembledChannel * A.combinedProjection x)ᵀ *
        (A.axis y * A.combinedProjection y) =
      A.combinedProjection x *
        ((A.assembledChannel)ᵀ * A.axis y *
          A.combinedProjection y) := by
          simp [Matrix.transpose_mul,
            A.combinedProjection_symmetric x, Matrix.mul_assoc]
    _ = _ := by
      rw [A.assembledChannel_axis_projection y,
        Matrix.mul_smul]

theorem remainder_transpose_mul [Nonempty I] (x y : X) :
    (A.remainder x)ᵀ * A.remainder y =
      (A.correlation x y - A.eigenvalue) •
        (A.combinedProjection x * A.combinedProjection y) := by
  unfold remainder
  simp only [Matrix.transpose_sub, Matrix.transpose_smul,
    Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul,
    Matrix.mul_smul]
  rw [A.lift_transpose_mul_lift x y,
    A.lift_transpose_mul_bulk x y,
    A.bulk_transpose_mul_lift x y,
    A.bulk_transpose_mul_bulk x y]
  have hroot := Real.sq_sqrt A.eigenvalue_pos.le
  ext i j
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  calc
    A.correlation x y *
          (A.combinedProjection x * A.combinedProjection y) i j -
        Real.sqrt A.eigenvalue *
          (Real.sqrt A.eigenvalue *
            (A.combinedProjection x * A.combinedProjection y) i j) -
        Real.sqrt A.eigenvalue *
          (Real.sqrt A.eigenvalue *
              (A.combinedProjection x * A.combinedProjection y) i j -
            Real.sqrt A.eigenvalue *
              (A.combinedProjection x * A.combinedProjection y) i j) =
        (A.correlation x y - Real.sqrt A.eigenvalue ^ 2) *
          (A.combinedProjection x * A.combinedProjection y) i j := by ring
    _ = _ := by rw [hroot]

def matrixFeature (M : Matrix (Fin Q) (Fin D) ℝ) :
    EuclideanSpace ℝ (Fin Q × Fin D) :=
  WithLp.toLp 2 (fun i : Fin Q × Fin D => M i.1 i.2)

theorem matrixFeature_inner (M N : Matrix (Fin Q) (Fin D) ℝ) :
    ⟪matrixFeature M, matrixFeature N⟫_ℝ =
      Matrix.trace (Mᵀ * N) := by
  rw [PiLp.inner_apply]
  simp only [matrixFeature, WithLp.ofLp_toLp, Real.inner_apply,
    Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Matrix.transpose_apply, Fintype.sum_prod_type]
  rw [Finset.sum_comm]

def remainderFeature [Nonempty I] (x : X) :
    EuclideanSpace ℝ (Fin Q × Fin D) :=
  matrixFeature (A.remainder x)

theorem remainderFeature_inner [Nonempty I] (x y : X) :
    ⟪A.remainderFeature x, A.remainderFeature y⟫_ℝ =
      (A.correlation x y - A.eigenvalue) *
        (A.projectionFamily).overlap x y := by
  unfold remainderFeature
  rw [matrixFeature_inner, A.remainder_transpose_mul]
  simp [MetricCodes.ProjectionFamily.overlap,
    projectionFamily, Matrix.trace_smul]

theorem ambientDimension_eq_sum :
    (D : ℝ) = ∑ i, (A.dimension i : ℝ) := by
  have h := congrArg Matrix.trace A.block_complete
  simpa [Matrix.trace_sum, A.block_trace] using h.symm

theorem code_bound [Nonempty I]
    (C : Finset X) {s : ℝ}
    (hd : 0 < d)
    (hs : s < 1)
    (hgap : s < A.eigenvalue)
    (hdiag : ∀ x ∈ C, A.correlation x x = 1)
    (hsep : ∀ x ∈ C, ∀ y ∈ C,
      x ≠ y → A.correlation x y ≤ s) :
    (C.card : ℝ) ≤
      ((1 - s) / (A.eigenvalue - s)) *
        ((∑ i, (A.dimension i : ℝ)) / (d : ℝ)) := by
  have h := MetricCodes.projection_certificate
    A.projectionFamily C A.correlation A.remainderFeature
    hd hs hgap hdiag hsep
    (fun x _ y _ => A.remainderFeature_inner x y)
  rw [A.ambientDimension_eq_sum] at h
  exact h

end Data

end HigherProjectionGraph

end

namespace Spherical

noncomputable section

open scoped BigOperators InnerProductSpace Matrix

namespace HigherProjectionInstantiation

abbrev SpherePoint (n : ℕ) :=
  {x : SpherePacking.Euclidean n // ‖x‖ = 1}

structure RealizedHilbertGraph
    (I X E V F : Type*) [Fintype I] [DecidableEq I]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] where
  dimension : I → ℕ
  dimension_pos : ∀ i, 0 < dimension i
  block : I → V →ₗ[ℝ] V
  block_adjoint : ∀ i, (block i).adjoint = block i
  block_idempotent : ∀ i, (block i).comp (block i) = block i
  block_orthogonal : ∀ i j, i ≠ j → (block i).comp (block j) = 0
  block_complete : (∑ i, block i) = LinearMap.id
  block_trace : ∀ i, LinearMap.trace ℝ V (block i) = (dimension i : ℝ)
  fibre : I → X → E →ₗᵢ[ℝ] V
  fibre_support : ∀ i x,
    (block i).comp (fibre i x).toLinearMap = (fibre i x).toLinearMap
  correlation : X → X → ℝ
  axis : X → V →ₗ[ℝ] F
  axis_inner : ∀ x y,
    (axis x).adjoint.comp (axis y) =
      correlation x y • (LinearMap.id : V →ₗ[ℝ] V)
  probability : I → I → ℝ
  probability_nonneg : ∀ target source, 0 ≤ probability target source
  balance : ∀ target source,
    (dimension target : ℝ) * probability target source =
      (dimension source : ℝ) * probability source target
  channel : I → I → V →ₗ[ℝ] F
  channel_isometry : ∀ target source,
    (channel target source).adjoint.comp (channel target source) =
      if 0 < probability target source then block source else 0
  channel_orthogonal : ∀ target source target' source',
    (target, source) ≠ (target', source') →
      (channel target source).adjoint.comp
        (channel target' source') = 0
  channel_axis : ∀ target source j x,
    (channel target source).adjoint.comp
        ((axis x).comp (fibre j x).toLinearMap) =
      if target = j then
        Real.sqrt (probability target source) • (fibre source x).toLinearMap
      else 0
  eigenvalue : ℝ
  eigenvalue_pos : 0 < eigenvalue
  eigenvector : I → ℝ
  eigenvector_pos : ∀ i, 0 < eigenvector i
  eigenvector_unit : (∑ i, eigenvector i ^ 2) = 1
  eigenvector_equation : ∀ i,
    (∑ j, Real.sqrt (probability i j * probability j i) * eigenvector j) =
      eigenvalue * eigenvector i

namespace RealizedHilbertGraph

variable {I X E V F : Type*} [Fintype I] [DecidableEq I]
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

variable [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V]

variable [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F]

private abbrev euclideanBasis_metriccodes2_851911c7 (T : Type*)
    [NormedAddCommGroup T] [InnerProductSpace ℝ T]
    [FiniteDimensional ℝ T] :
    OrthonormalBasis (Fin (Module.finrank ℝ T)) ℝ T :=
  stdOrthonormalBasis ℝ T

private def coordinateMatrix_metriccodes2_851911c7 {U T : Type*}
    [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [FiniteDimensional ℝ U]
    [NormedAddCommGroup T] [InnerProductSpace ℝ T]
    [FiniteDimensional ℝ T]
    (f : U →ₗ[ℝ] T) :
    Matrix (Fin (Module.finrank ℝ T))
      (Fin (Module.finrank ℝ U)) ℝ :=
  LinearMap.toMatrix (euclideanBasis_metriccodes2_851911c7 U).toBasis
    (euclideanBasis_metriccodes2_851911c7 T).toBasis f

private theorem coordinateMatrix_adjoint_metriccodes2_851911c7 {U T : Type*}
    [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [FiniteDimensional ℝ U]
    [NormedAddCommGroup T] [InnerProductSpace ℝ T]
    [FiniteDimensional ℝ T]
    (f : U →ₗ[ℝ] T) :
    coordinateMatrix_metriccodes2_851911c7 f.adjoint = (coordinateMatrix_metriccodes2_851911c7 f)ᵀ := by
  simpa [coordinateMatrix_metriccodes2_851911c7,
    Matrix.conjTranspose_eq_transpose_of_trivial] using
    LinearMap.toMatrix_adjoint
      (euclideanBasis_metriccodes2_851911c7 U) (euclideanBasis_metriccodes2_851911c7 T) f

private theorem coordinateMatrix_comp_metriccodes2_851911c7 {U T Z : Type*}
    [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [FiniteDimensional ℝ U]
    [NormedAddCommGroup T] [InnerProductSpace ℝ T]
    [FiniteDimensional ℝ T]
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
    [FiniteDimensional ℝ Z]
    (f : T →ₗ[ℝ] Z) (g : U →ₗ[ℝ] T) :
    coordinateMatrix_metriccodes2_851911c7 (f.comp g) =
      coordinateMatrix_metriccodes2_851911c7 f * coordinateMatrix_metriccodes2_851911c7 g := by
  exact LinearMap.toMatrix_comp
    (euclideanBasis_metriccodes2_851911c7 U).toBasis (euclideanBasis_metriccodes2_851911c7 T).toBasis
    (euclideanBasis_metriccodes2_851911c7 Z).toBasis f g

private theorem coordinateMatrix_id_metriccodes2_851911c7 {T : Type*}
    [NormedAddCommGroup T] [InnerProductSpace ℝ T]
    [FiniteDimensional ℝ T] :
    coordinateMatrix_metriccodes2_851911c7 (LinearMap.id : T →ₗ[ℝ] T) = 1 := by
  exact LinearMap.toMatrix_id (euclideanBasis_metriccodes2_851911c7 T).toBasis

def toFiniteData (G : RealizedHilbertGraph I X E V F) :
    MetricCodes.HigherProjectionGraph.Data I X
      (Module.finrank ℝ V) (Module.finrank ℝ E)
      (Module.finrank ℝ F) where
  dimension := G.dimension
  dimension_pos := G.dimension_pos
  block i := coordinateMatrix_metriccodes2_851911c7 (G.block i)
  block_symmetric i := by
    rw [← coordinateMatrix_adjoint_metriccodes2_851911c7, G.block_adjoint]
  block_idempotent i := by
    rw [← coordinateMatrix_comp_metriccodes2_851911c7, G.block_idempotent]
  block_orthogonal i j hij := by
    rw [← coordinateMatrix_comp_metriccodes2_851911c7, G.block_orthogonal i j hij]
    simp [coordinateMatrix_metriccodes2_851911c7]
  block_complete := by
    change
      (∑ i, LinearMap.toMatrix
        (euclideanBasis_metriccodes2_851911c7 V).toBasis (euclideanBasis_metriccodes2_851911c7 V).toBasis
        (G.block i)) = 1
    rw [← map_sum, G.block_complete,
      LinearMap.toMatrix_id]
  block_trace i := by
    unfold coordinateMatrix_metriccodes2_851911c7
    rw [← LinearMap.trace_eq_matrix_trace ℝ
      (euclideanBasis_metriccodes2_851911c7 V).toBasis]
    exact G.block_trace i
  fibre i x := coordinateMatrix_metriccodes2_851911c7 (G.fibre i x).toLinearMap
  fibre_isometry i x := by
    rw [← coordinateMatrix_adjoint_metriccodes2_851911c7, ← coordinateMatrix_comp_metriccodes2_851911c7,
      (G.fibre i x).adjoint_comp_self', coordinateMatrix_id_metriccodes2_851911c7]
  fibre_support i x := by
    rw [← coordinateMatrix_comp_metriccodes2_851911c7, G.fibre_support]
  correlation := G.correlation
  axis x := coordinateMatrix_metriccodes2_851911c7 (G.axis x)
  axis_inner x y := by
    rw [← coordinateMatrix_adjoint_metriccodes2_851911c7, ← coordinateMatrix_comp_metriccodes2_851911c7,
      G.axis_inner]
    change
      LinearMap.toMatrix (euclideanBasis_metriccodes2_851911c7 V).toBasis
        (euclideanBasis_metriccodes2_851911c7 V).toBasis
        (G.correlation x y • (LinearMap.id : V →ₗ[ℝ] V)) = _
    rw [map_smul, LinearMap.toMatrix_id]
  probability := G.probability
  probability_nonneg := G.probability_nonneg
  balance := G.balance
  channel target source :=
    coordinateMatrix_metriccodes2_851911c7 (G.channel target source)
  channel_isometry target source := by
    rw [← coordinateMatrix_adjoint_metriccodes2_851911c7, ← coordinateMatrix_comp_metriccodes2_851911c7,
      G.channel_isometry]
    split_ifs <;> simp [coordinateMatrix_metriccodes2_851911c7]
  channel_orthogonal target source target' source' h := by
    rw [← coordinateMatrix_adjoint_metriccodes2_851911c7, ← coordinateMatrix_comp_metriccodes2_851911c7,
      G.channel_orthogonal target source target' source' h]
    simp [coordinateMatrix_metriccodes2_851911c7]
  channel_axis target source j x := by
    rw [← coordinateMatrix_adjoint_metriccodes2_851911c7, ← coordinateMatrix_comp_metriccodes2_851911c7,
      ← coordinateMatrix_comp_metriccodes2_851911c7, LinearMap.comp_assoc,
      G.channel_axis]
    split_ifs <;> simp [coordinateMatrix_metriccodes2_851911c7]
  eigenvalue := G.eigenvalue
  eigenvalue_pos := G.eigenvalue_pos
  eigenvector := G.eigenvector
  eigenvector_pos := G.eigenvector_pos
  eigenvector_unit := G.eigenvector_unit
  eigenvector_equation := G.eigenvector_equation

end RealizedHilbertGraph

def codePoints {n : ℕ} {s : ℝ}
    (C : SpherePacking.SphericalCode n s) :
    Finset (SpherePoint n) := by
  classical
  let e : {x // x ∈ C.points} ↪ SpherePoint n :=
    { toFun := fun x => ⟨x.val, C.unit_norm x.val x.property⟩
      inj' := by
        intro x y h
        apply Subtype.ext
        exact congrArg (fun z : SpherePoint n => z.val) h }
  exact C.points.attach.map e

@[simp] theorem codePoints_card {n : ℕ} {s : ℝ}
    (C : SpherePacking.SphericalCode n s) :
    (codePoints C).card = C.points.card := by
  classical
  simp [codePoints]

theorem mem_codePoints_iff {n : ℕ} {s : ℝ}
    (C : SpherePacking.SphericalCode n s) (x : SpherePoint n) :
    x ∈ codePoints C ↔ x.val ∈ C.points := by
  classical
  constructor
  · intro hx
    change x ∈ C.points.attach.map _ at hx
    obtain ⟨y, _, hy⟩ := Finset.mem_map.mp hx
    have hval : y.val = x.val := congrArg Subtype.val hy
    exact hval ▸ y.property
  · intro hx
    change x ∈ C.points.attach.map _
    refine Finset.mem_map.mpr ⟨⟨x.val, hx⟩, ?_, ?_⟩
    · simp
    · apply Subtype.ext
      rfl

theorem sphericalCode_bound_of_realized_graph
    {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    {n D d Q : ℕ}
    (A : MetricCodes.HigherProjectionGraph.Data
      I (SpherePoint n) D d Q)
    (hinner : ∀ x y : SpherePoint n,
      A.correlation x y =
        ⟪(x.val : SpherePacking.Euclidean n), y.val⟫_ℝ)
    {s : ℝ} (hd : 0 < d) (hs : s < 1)
    (hgap : s < A.eigenvalue)
    (C : SpherePacking.SphericalCode n s) :
    (C.points.card : ℝ) ≤
      ((1 - s) / (A.eigenvalue - s)) *
        ((∑ i, (A.dimension i : ℝ)) / (d : ℝ)) := by
  have h := A.code_bound (codePoints C) hd hs hgap
    (fun x _ => by
      rw [hinner]
      simp [x.property])
    (fun x hx y hy hxy => by
      rw [hinner]
      apply C.inner_le x.val ((mem_codePoints_iff C x).mp hx)
        y.val ((mem_codePoints_iff C y).mp hy)
      intro h
      apply hxy
      exact Subtype.ext h)
  simpa only [codePoints_card] using h

end HigherProjectionInstantiation

end

noncomputable section

open scoped BigOperators InnerProductSpace

namespace HigherYoungGraphAssembly

variable {I : Type*} [Fintype I] [DecidableEq I]
variable (V : I → Type*)
  [∀ i, NormedAddCommGroup (V i)]
  [∀ i, InnerProductSpace ℝ (V i)]
  [∀ i, FiniteDimensional ℝ (V i)]

abbrev VertexAmbient := PiLp 2 V

def vertexInclusion (i : I) : V i →ₗᵢ[ℝ] VertexAmbient V := by
  let f : V i →ₗ[ℝ] VertexAmbient V :=
    { toFun := fun v => PiLp.single 2 i v
      map_add' := by
        intro u v
        exact PiLp.single_add 2 i
      map_smul' := by
        intro c v
        apply PiLp.ext
        intro j
        by_cases h : j = i
        · subst j
          simp
        · simp [Pi.single_eq_of_ne h] }
  refine f.isometryOfInner ?_
  intro u v
  rw [PiLp.inner_apply, Finset.sum_eq_single i]
  · simp [f]
  · intro j _ hj
    simp [f, Pi.single_eq_of_ne hj]
  · simp

@[simp] theorem vertexInclusion_apply_self (i : I) (v : V i) :
    vertexInclusion V i v i = v := by
  simp [vertexInclusion]

@[simp] theorem vertexInclusion_apply_ne
    {i j : I} (h : j ≠ i) (v : V i) :
    vertexInclusion V i v j = 0 := by
  simp [vertexInclusion, Pi.single_eq_of_ne h]

@[simp] theorem vertexInclusion_adjoint_apply (i : I)
    (v : VertexAmbient V) :
    (vertexInclusion V i).adjoint v = v i := by
  apply ext_inner_left ℝ
  intro u
  rw [LinearMap.adjoint_inner_right, PiLp.inner_apply,
    Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [vertexInclusion_apply_ne V hj]
  · simp

def vertexProjection (i : I) : VertexAmbient V →ₗ[ℝ] VertexAmbient V :=
  (vertexInclusion V i).toLinearMap.comp (vertexInclusion V i).adjoint

@[simp] theorem vertexProjection_apply_self (i : I)
    (v : VertexAmbient V) :
    vertexProjection V i v i = v i := by
  simp [vertexProjection]

@[simp] theorem vertexProjection_apply_ne {i j : I} (h : j ≠ i)
    (v : VertexAmbient V) :
    vertexProjection V i v j = 0 := by
  simp [vertexProjection, vertexInclusion_apply_ne V h]

theorem vertexProjection_adjoint (i : I) :
    (vertexProjection V i).adjoint = vertexProjection V i := by
  unfold vertexProjection
  rw [LinearMap.adjoint_comp, LinearMap.adjoint_adjoint]

theorem vertexProjection_idempotent (i : I) :
    (vertexProjection V i).comp (vertexProjection V i) =
      vertexProjection V i := by
  ext v j
  by_cases h : j = i
  · subst j
    simp
  · simp [vertexProjection_apply_ne V h]

theorem vertexProjection_orthogonal {i j : I} (h : i ≠ j) :
    (vertexProjection V i).comp (vertexProjection V j) = 0 := by
  ext v k
  by_cases hi : k = i
  · subst k
    simp [vertexProjection_apply_ne V h]
  · simp [vertexProjection_apply_ne V hi]

theorem sum_vertexProjection :
    (∑ i, vertexProjection V i) =
      (LinearMap.id : VertexAmbient V →ₗ[ℝ] VertexAmbient V) := by
  ext v j
  simp only [LinearMap.sum_apply, LinearMap.id_apply]
  rw [WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_eq_single j]
  · simp
  · intro i _ hi
    exact vertexProjection_apply_ne V hi.symm v
  · simp

theorem trace_vertexProjection (i : I) :
    LinearMap.trace ℝ (VertexAmbient V) (vertexProjection V i) =
      (Module.finrank ℝ (V i) : ℝ) := by
  unfold vertexProjection
  rw [LinearMap.trace_comp_comm',
    (vertexInclusion V i).adjoint_comp_self']
  simp

end HigherYoungGraphAssembly

end

noncomputable section

set_option autoImplicit false

open scoped BigOperators InnerProductSpace TensorProduct

namespace HigherYoungMovingFibres

open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherYoungGraphAssembly
open MetricCodes.Spherical.HigherProjectionInstantiation

def movingYoungFibre {r n : ℕ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (lam : Fin (r + 1) → ℕ)
    (o : SpherePoint n)
    (base : E →ₗᵢ[ℝ] HarmonicYoungSpace (n := n) lam)
    (x : SpherePoint n) :
    E →ₗᵢ[ℝ] HarmonicYoungSpace (n := n) lam :=
  (youngOrthogonalIsometry
    (AssociatedAxisTransport.commonAxisReflection o.val x.val)
    lam).toLinearIsometry.comp base

abbrev YoungVertex {I : Type*} {r n : ℕ}
    (lam : I → Fin (r + 1) → ℕ) (i : I) : Type :=
  HarmonicYoungSpace (n := n) (lam i)

def movingYoungBlockFibre {I : Type*} [Fintype I] [DecidableEq I]
    {r n : ℕ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (lam : I → Fin (r + 1) → ℕ)
    (o : SpherePoint n)
    (base : (i : I) → E →ₗᵢ[ℝ] YoungVertex (n := n) lam i)
    (i : I) (x : SpherePoint n) :
    E →ₗᵢ[ℝ] VertexAmbient (YoungVertex (n := n) lam) :=
  (vertexInclusion (YoungVertex (n := n) lam) i).comp
    (movingYoungFibre (lam i) o (base i) x)

@[simp] theorem movingYoungBlockFibre_apply_self
    {I : Type*} [Fintype I] [DecidableEq I]
    {r n : ℕ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (lam : I → Fin (r + 1) → ℕ)
    (o : SpherePoint n)
    (base : (i : I) → E →ₗᵢ[ℝ] YoungVertex (n := n) lam i)
    (i : I) (x : SpherePoint n) (v : E) :
    movingYoungBlockFibre lam o base i x v i =
      movingYoungFibre (lam i) o (base i) x v := by
  simp [movingYoungBlockFibre]

@[simp] theorem movingYoungBlockFibre_apply_ne
    {I : Type*} [Fintype I] [DecidableEq I]
    {r n : ℕ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (lam : I → Fin (r + 1) → ℕ)
    (o : SpherePoint n)
    (base : (i : I) → E →ₗᵢ[ℝ] YoungVertex (n := n) lam i)
    (i j : I) (hji : j ≠ i) (x : SpherePoint n) (v : E) :
    movingYoungBlockFibre lam o base i x v j = 0 := by
  exact vertexInclusion_apply_ne (YoungVertex (n := n) lam) hji
    (movingYoungFibre (lam i) o (base i) x v)

theorem movingYoungBlockFibre_support
    {I : Type*} [Fintype I] [DecidableEq I]
    {r n : ℕ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (lam : I → Fin (r + 1) → ℕ)
    (o : SpherePoint n)
    (base : (i : I) → E →ₗᵢ[ℝ] YoungVertex (n := n) lam i)
    (i : I) (x : SpherePoint n) :
    (vertexProjection (YoungVertex (n := n) lam) i).comp
        (movingYoungBlockFibre lam o base i x).toLinearMap =
      (movingYoungBlockFibre lam o base i x).toLinearMap := by
  apply LinearMap.ext
  intro v
  apply PiLp.ext
  intro j
  by_cases hji : j = i
  · subst j
    simp
  · simp [vertexProjection_apply_ne (YoungVertex (n := n) lam) hji,
      movingYoungBlockFibre_apply_ne lam o base i j hji]

def axisTensor {n : ℕ} {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (x : SpherePoint n) :
    V →ₗ[ℝ] (SpherePacking.Euclidean n ⊗[ℝ] V) :=
  TensorProduct.mk ℝ (SpherePacking.Euclidean n) V x.val

@[simp] theorem axisTensor_apply {n : ℕ} {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (x : SpherePoint n) (v : V) :
    axisTensor x v = x.val ⊗ₜ[ℝ] v := rfl

theorem axisTensor_adjoint_comp {n : ℕ} {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V]
    (x y : SpherePoint n) :
    (axisTensor (V := V) x).adjoint.comp (axisTensor y) =
      ⟪(x.val : SpherePacking.Euclidean n), y.val⟫_ℝ •
        (LinearMap.id : V →ₗ[ℝ] V) := by
  apply LinearMap.ext
  intro v
  apply ext_inner_right ℝ
  intro w
  change
    ⟪(axisTensor (V := V) x).adjoint (axisTensor y v), w⟫_ℝ =
      ⟪⟪x.val, y.val⟫_ℝ • v, w⟫_ℝ
  rw [LinearMap.adjoint_inner_left, axisTensor_apply, axisTensor_apply,
    TensorProduct.inner_tmul, real_inner_smul_left]
  rw [real_inner_comm x.val y.val]

end HigherYoungMovingFibres

end

noncomputable section

set_option autoImplicit false

open scoped BigOperators

namespace HigherHarmonicYoung.GelfandTsetlin

theorem rowEuler_mul {r n : ℕ} (i : Fin (r + 1))
    (p q : PolynomialSpace r n) :
    rowEuler r n i (p * q) =
      rowEuler r n i p * q + p * rowEuler r n i q := by
  simp only [rowEuler_apply, MvPolynomial.pderiv_mul]
  simp_rw [mul_add, Finset.sum_add_distrib,
    Finset.sum_mul, Finset.mul_sum]
  congr 1
  · apply Finset.sum_congr rfl
    intro j _
    ring
  · apply Finset.sum_congr rfl
    intro j _
    ring

theorem polarization_mul {r n : ℕ} (i j : Fin (r + 1))
    (p q : PolynomialSpace r n) :
    polarization r n i j (p * q) =
      polarization r n i j p * q + p * polarization r n i j q := by
  simp only [polarization_apply, MvPolynomial.pderiv_mul]
  simp_rw [mul_add, Finset.sum_add_distrib,
    Finset.sum_mul, Finset.mul_sum]
  congr 1
  · apply Finset.sum_congr rfl
    intro k _
    ring
  · apply Finset.sum_congr rfl
    intro k _
    ring

end HigherHarmonicYoung.GelfandTsetlin

end

noncomputable section

set_option autoImplicit false

open scoped BigOperators InnerProductSpace

namespace HigherYoungBranchingFibres

open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherYoungMovingFibres

theorem multiFactorial_eq_finsupp_prod {n : ℕ}
    (a : Fin n →₀ ℕ) :
    SpherePacking.Fischer.multiFactorial a =
      a.prod (fun _ k => (k.factorial : ℝ)) := by
  classical
  symm
  simpa [SpherePacking.Fischer.multiFactorial] using
    Finsupp.prod_of_support_subset a (Finset.subset_univ _)
      (fun _ k => (k.factorial : ℝ)) (by simp)

theorem multiFactorial_mapDomain {n m : ℕ}
    (f : Fin n → Fin m) (hf : Function.Injective f)
    (a : Fin n →₀ ℕ) :
    SpherePacking.Fischer.multiFactorial (a.mapDomain f) =
      SpherePacking.Fischer.multiFactorial a := by
  rw [multiFactorial_eq_finsupp_prod, multiFactorial_eq_finsupp_prod,
    Finsupp.prod_mapDomain_index_inj hf]

theorem polynomialInner_rename_injective {n m : ℕ}
    (f : Fin n → Fin m) (hf : Function.Injective f)
    (p q : MvPolynomial (Fin n) ℝ) :
    SpherePacking.Fischer.polynomialInner m
      (MvPolynomial.rename f p) (MvPolynomial.rename f q) =
        SpherePacking.Fischer.polynomialInner n p q := by
  induction p using MvPolynomial.induction_on' with
  | monomial a c =>
      rw [MvPolynomial.rename_monomial,
        SpherePacking.Fischer.polynomialInner_monomial,
        MvPolynomial.coeff_rename_mapDomain f hf,
        multiFactorial_mapDomain f hf,
        SpherePacking.Fischer.polynomialInner_monomial]
  | add p q hp hq =>
      rw [map_add, SpherePacking.Fischer.polynomialInner_add_left,
        SpherePacking.Fischer.polynomialInner_add_left, hp, hq]

variable {E V : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V]

end HigherYoungBranchingFibres

end

namespace HigherHarmonicYoung

noncomputable section

set_option autoImplicit false

open scoped BigOperators

def rowPairingPolynomial {r n : ℕ} (i j : Fin (r + 1)) :
    PolynomialSpace r n :=
  ∑ k : Fin n,
    MvPolynomial.X (variableIndex i k) *
      MvPolynomial.X (variableIndex j k)

theorem rowPairingPolynomial_isHomogeneous {r n : ℕ}
    (i j : Fin (r + 1)) :
    (rowPairingPolynomial (n := n) i j).IsHomogeneous 2 := by
  unfold rowPairingPolynomial
  apply MvPolynomial.IsHomogeneous.sum
  intro k _
  simpa using
    (MvPolynomial.isHomogeneous_X ℝ (variableIndex i k)).mul
      (MvPolynomial.isHomogeneous_X ℝ (variableIndex j k))

def homogeneousRowPairingMultiplication {r n : ℕ}
    (i j : Fin (r + 1)) (m : ℕ) :
    SpherePacking.Fischer.Homogeneous ((r + 1) * n) m →ₗ[ℝ]
      SpherePacking.Fischer.Homogeneous ((r + 1) * n) (m + 2) :=
  (LinearMap.mulLeft ℝ
    (rowPairingPolynomial (n := n) i j)).restrict
      (fun p hp => by
        simpa [Nat.add_comm] using
          (rowPairingPolynomial_isHomogeneous i j).mul hp)

@[simp] theorem homogeneousRowPairingMultiplication_apply
    {r n : ℕ} (i j : Fin (r + 1)) (m : ℕ)
    (p : SpherePacking.Fischer.Homogeneous ((r + 1) * n) m) :
    ((homogeneousRowPairingMultiplication i j m p :
      SpherePacking.Fischer.Homogeneous ((r + 1) * n) (m + 2)) :
        PolynomialSpace r n) =
      rowPairingPolynomial (n := n) i j *
        (p : PolynomialSpace r n) := rfl

theorem traceOperator_isHomogeneous {r n m : ℕ}
    (i j : Fin (r + 1)) (p : PolynomialSpace r n)
    (hp : p.IsHomogeneous m) :
    (traceOperator r n i j p).IsHomogeneous (m - 2) := by
  rw [traceOperator_apply]
  apply MvPolynomial.IsHomogeneous.sum
  intro k _
  simpa [Nat.sub_sub] using
    (hp.pderiv (i := variableIndex j k)).pderiv
      (i := variableIndex i k)

def homogeneousRowTrace {r n : ℕ}
    (i j : Fin (r + 1)) (m : ℕ) :
    SpherePacking.Fischer.Homogeneous ((r + 1) * n) (m + 2) →ₗ[ℝ]
      SpherePacking.Fischer.Homogeneous ((r + 1) * n) m :=
  LinearMap.codRestrict
    (MvPolynomial.homogeneousSubmodule
      (Fin ((r + 1) * n)) ℝ m)
    ((traceOperator r n i j).domRestrict
      (MvPolynomial.homogeneousSubmodule
        (Fin ((r + 1) * n)) ℝ (m + 2)))
    (fun p => by
      change
        (traceOperator r n i j (p : PolynomialSpace r n)).IsHomogeneous m
      simpa using traceOperator_isHomogeneous i j
        (p : PolynomialSpace r n) p.property)

@[simp] theorem homogeneousRowTrace_apply {r n : ℕ}
    (i j : Fin (r + 1)) (m : ℕ)
    (p : SpherePacking.Fischer.Homogeneous ((r + 1) * n) (m + 2)) :
    ((homogeneousRowTrace i j m p :
      SpherePacking.Fischer.Homogeneous ((r + 1) * n) m) :
        PolynomialSpace r n) =
      traceOperator r n i j (p : PolynomialSpace r n) := rfl

theorem polynomialInner_rowPairing_trace {r n : ℕ}
    (i j : Fin (r + 1)) (p q : PolynomialSpace r n) :
    SpherePacking.Fischer.polynomialInner ((r + 1) * n)
      (rowPairingPolynomial (n := n) i j * p) q =
    SpherePacking.Fischer.polynomialInner ((r + 1) * n)
      p (traceOperator r n i j q) := by
  classical
  rw [rowPairingPolynomial, Finset.sum_mul,
    SpherePacking.Fischer.polynomialInner_sum_left,
    traceOperator_apply,
    SpherePacking.Fischer.polynomialInner_sum_right]
  apply Finset.sum_congr rfl
  intro k _
  rw [mul_assoc, SpherePacking.Fischer.polynomialInner_X_mul,
    SpherePacking.Fischer.polynomialInner_X_mul]
  rw [SpherePacking.mvPolynomial_pderiv_commute]

open MetricCodes.Spherical.TwoRowYoungBidegreeDecomposition
open SpherePacking.HarmonicCoordinateOperators

end

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 800000

open scoped BigOperators InnerProductSpace
open MetricCodes.Spherical.HigherHierarchy

structure YoungPolynomialFrame {r : ℕ} (n : ℕ)
    (lam : Fin (r + 1) → ℕ) (ι : Type*) where
  polynomial : ι → PolynomialSpace r n
  homogeneous : ∀ i, (polynomial i).IsHomogeneous (∑ j, lam j)
  rowEuler : ∀ i j,
    HigherHarmonicYoung.rowEuler r n j (polynomial i) =
      (lam j : ℝ) • polynomial i
  traceFree : ∀ i j k,
    traceOperator r n j k (polynomial i) = 0
  highestWeight : ∀ i j k, j < k →
    polarization r n j k (polynomial i) = 0
  independent : LinearIndependent ℝ polynomial

namespace YoungPolynomialFrame

variable {r n : ℕ} {lam : Fin (r + 1) → ℕ} {ι : Type*}

def vector (F : YoungPolynomialFrame n lam ι) (i : ι) :
    HarmonicYoungSpace (n := n) lam :=
  ⟨F.polynomial i, (mem_harmonicYoungSubmodule lam _).2
    ⟨F.homogeneous i, F.rowEuler i, F.traceFree i,
      F.highestWeight i⟩⟩

theorem vector_linearIndependent (F : YoungPolynomialFrame n lam ι) :
    LinearIndependent ℝ F.vector := by
  apply LinearIndependent.of_comp
    (harmonicYoungSubmodule (n := n) lam).subtype
  simpa [Function.comp_def, vector] using F.independent

theorem span_vector_eq_top (F : YoungPolynomialFrame n lam ι)
    (hspan : ∀ p : PolynomialSpace r n,
      p ∈ harmonicYoungSubmodule (n := n) lam →
        p ∈ Submodule.span ℝ (Set.range F.polynomial)) :
    Submodule.span ℝ (Set.range F.vector) = ⊤ := by
  apply Submodule.eq_top_iff'.2
  intro p
  have hp := hspan (p : PolynomialSpace r n) p.property
  have hmap :
      Submodule.map (harmonicYoungSubmodule (n := n) lam).subtype
          (Submodule.span ℝ (Set.range F.vector)) =
        Submodule.span ℝ (Set.range F.polynomial) := by
    rw [Submodule.map_span]
    congr 1
    ext q
    constructor
    · rintro ⟨v, ⟨i, rfl⟩, rfl⟩
      exact ⟨i, rfl⟩
    · rintro ⟨i, rfl⟩
      exact ⟨F.vector i, ⟨i, rfl⟩, rfl⟩
  rw [← hmap] at hp
  obtain ⟨q, hq, heq⟩ := hp
  have hqp : q = p := by
    apply Subtype.ext
    exact heq
  rwa [hqp] at hq

def basis (F : YoungPolynomialFrame n lam ι)
    (hspan : ∀ p : PolynomialSpace r n,
      p ∈ harmonicYoungSubmodule (n := n) lam →
        p ∈ Submodule.span ℝ (Set.range F.polynomial)) :
    Module.Basis ι ℝ (HarmonicYoungSpace (n := n) lam) :=
  Module.Basis.mk F.vector_linearIndependent
    (F.span_vector_eq_top hspan).ge

end YoungPolynomialFrame

end

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 800000

open scoped BigOperators InnerProductSpace

theorem variableIndex_eq_iff_harmonicLift {r n : ℕ}
    (i j : Fin (r + 1)) (a b : Fin n) :
    variableIndex i a = variableIndex j b ↔ i = j ∧ a = b := by
  constructor
  · intro h
    have hpair : (i, a) = (j, b) := by
      apply variableIndex_injective (r := r) (n := n)
      exact h
    exact ⟨congrArg Prod.fst hpair, congrArg Prod.snd hpair⟩
  · rintro ⟨rfl, rfl⟩
    rfl

theorem pderiv_polarization_harmonicLift {r n : ℕ}
    (a i j : Fin (r + 1)) (k : Fin n) (p : PolynomialSpace r n) :
    MvPolynomial.pderiv (variableIndex a k) (polarization r n i j p) =
      (if a = i then MvPolynomial.pderiv (variableIndex j k) p else 0) +
        polarization r n i j
          (MvPolynomial.pderiv (variableIndex a k) p) := by
  classical
  simp only [polarization_apply, map_sum, MvPolynomial.pderiv_mul,
    Finset.sum_add_distrib]
  congr 1
  · by_cases h : a = i
    · subst a
      simp [MvPolynomial.pderiv_X, Pi.single_apply,
        variableIndex_eq_iff_harmonicLift]
    · simp [MvPolynomial.pderiv_X,
        variableIndex_eq_iff_harmonicLift, h]
  · apply Finset.sum_congr rfl
    intro l _
    rw [SpherePacking.mvPolynomial_pderiv_commute]

theorem traceOperator_polarization_harmonicLift {r n : ℕ}
    (a b i j : Fin (r + 1)) (p : PolynomialSpace r n) :
    traceOperator r n a b (polarization r n i j p) =
      polarization r n i j (traceOperator r n a b p) +
        (if a = i then traceOperator r n j b p else 0) +
        (if b = i then traceOperator r n a j p else 0) := by
  classical
  calc
    traceOperator r n a b (polarization r n i j p) =
        ∑ k : Fin n,
          ((if b = i then
              MvPolynomial.pderiv (variableIndex a k)
                (MvPolynomial.pderiv (variableIndex j k) p)
            else 0) +
            (if a = i then
              MvPolynomial.pderiv (variableIndex j k)
                (MvPolynomial.pderiv (variableIndex b k) p)
            else 0) +
            polarization r n i j
              (MvPolynomial.pderiv (variableIndex a k)
                (MvPolynomial.pderiv (variableIndex b k) p))) := by
      rw [traceOperator_apply]
      apply Finset.sum_congr rfl
      intro k _
      rw [pderiv_polarization_harmonicLift b i j k,
        map_add, pderiv_polarization_harmonicLift a i j k]
      split_ifs <;> simp <;> abel
    _ = polarization r n i j (traceOperator r n a b p) +
        (if a = i then traceOperator r n j b p else 0) +
        (if b = i then traceOperator r n a j p else 0) := by
      by_cases ha : a = i <;> by_cases hb : b = i
      all_goals
        simp only [ha, hb, ite_true, ite_false, Finset.sum_add_distrib,
          zero_add, add_zero, traceOperator_apply,
          map_sum] <;> try abel

theorem traceFree_of_firstTrace_and_highestWeight {r n : ℕ}
    (p : PolynomialSpace r n)
    (hfirst : traceOperator r n 0 0 p = 0)
    (hyoung : ∀ i j : Fin (r + 1), i < j →
      polarization r n i j p = 0) :
    ∀ a b : Fin (r + 1), traceOperator r n a b p = 0 := by
  have hfirstMixed : ∀ j : Fin (r + 1),
      traceOperator r n 0 j p = 0 := by
    intro j
    by_cases hj : j = 0
    · subst j
      exact hfirst
    · have hjpos : (0 : Fin (r + 1)) < j :=
        Fin.pos_iff_ne_zero.mpr hj
      have hcomm :=
        traceOperator_polarization_harmonicLift 0 0 0 j p
      rw [hyoung 0 j hjpos, map_zero, hfirst, map_zero] at hcomm
      have hsym : traceOperator r n j 0 p =
          traceOperator r n 0 j p := by
        rw [traceOperator_comm j 0]
      rw [hsym] at hcomm
      exact add_self_eq_zero.mp (by simpa using hcomm.symm)
  intro a b
  by_cases ha : a = 0
  · subst a
    exact hfirstMixed b
  · by_cases hb : b = 0
    · subst b
      rw [traceOperator_comm a 0]
      exact hfirstMixed a
    · have hbpos : (0 : Fin (r + 1)) < b :=
        Fin.pos_iff_ne_zero.mpr hb
      have hcomm :=
        traceOperator_polarization_harmonicLift 0 a 0 b p
      rw [hyoung 0 b hbpos, map_zero,
        hfirstMixed a, map_zero] at hcomm
      have hba : traceOperator r n b a p = 0 := by
        simpa [ha] using hcomm.symm
      rw [traceOperator_comm a b]
      exact hba

theorem mem_harmonicYoungSubmodule_iff_firstTrace_and_highestWeight
    {r n : ℕ} (lam : Fin (r + 1) → ℕ)
    (p : PolynomialSpace r n) :
    p ∈ harmonicYoungSubmodule lam ↔
      p.IsHomogeneous (∑ i, lam i) ∧
        (∀ i : Fin (r + 1), rowEuler r n i p = (lam i : ℝ) • p) ∧
        traceOperator r n 0 0 p = 0 ∧
        (∀ i j : Fin (r + 1), i < j →
          polarization r n i j p = 0) := by
  rw [mem_harmonicYoungSubmodule]
  constructor
  · rintro ⟨hhom, hweight, htrace, hhighest⟩
    exact ⟨hhom, hweight, htrace 0 0, hhighest⟩
  · rintro ⟨hhom, hweight, hfirst, hhighest⟩
    exact ⟨hhom, hweight,
      traceFree_of_firstTrace_and_highestWeight p hfirst hhighest,
      hhighest⟩

theorem mem_harmonicYoungSubmodule_iff_multihomogeneous_firstTrace_highestWeight
    {r n : ℕ} (lam : Fin (r + 1) → ℕ)
    (p : PolynomialSpace r n) :
    p ∈ harmonicYoungSubmodule lam ↔
      p ∈ youngMultihomogeneousSubmodule n lam ∧
        traceOperator r n 0 0 p = 0 ∧
        (∀ i j : Fin (r + 1), i < j →
          polarization r n i j p = 0) := by
  constructor
  · intro hp
    have hconditions :=
      (mem_harmonicYoungSubmodule_iff_firstTrace_and_highestWeight
        lam p).mp hp
    exact ⟨harmonicYoung_mem_youngMultihomogeneousSubmodule lam
      ⟨p, hp⟩, hconditions.2.2⟩
  · rintro ⟨hdegree, hfirst, hhighest⟩
    rw [mem_harmonicYoungSubmodule_iff_firstTrace_and_highestWeight]
    exact ⟨youngMultihomogeneous_isHomogeneous lam ⟨p, hdegree⟩,
      youngMultihomogeneous_rowEuler lam ⟨p, hdegree⟩,
      hfirst, hhighest⟩

theorem polarization_mem_traceFreeSubmodule {r n : ℕ}
    (i j : Fin (r + 1)) (p : PolynomialSpace r n)
    (hp : p ∈ traceFreeSubmodule r n) :
    polarization r n i j p ∈ traceFreeSubmodule r n := by
  rw [mem_traceFreeSubmodule] at hp ⊢
  intro a b
  rw [traceOperator_polarization_harmonicLift, hp a b, map_zero]
  split_ifs <;> simp [hp]

theorem polynomialInner_polarization_harmonicLift {r n : ℕ}
    (i j : Fin (r + 1)) (p q : PolynomialSpace r n) :
    SpherePacking.Fischer.polynomialInner ((r + 1) * n)
        (polarization r n i j p) q =
      SpherePacking.Fischer.polynomialInner ((r + 1) * n)
        p (polarization r n j i q) := by
  classical
  simp_rw [polarization_apply,
    SpherePacking.Fischer.polynomialInner_sum_left,
    SpherePacking.Fischer.polynomialInner_sum_right]
  apply Finset.sum_congr rfl
  intro k _
  calc
    SpherePacking.Fischer.polynomialInner ((r + 1) * n)
        (MvPolynomial.X (variableIndex i k) *
          MvPolynomial.pderiv (variableIndex j k) p) q =
      SpherePacking.Fischer.polynomialInner ((r + 1) * n)
        (MvPolynomial.pderiv (variableIndex j k) p)
        (MvPolynomial.pderiv (variableIndex i k) q) :=
      SpherePacking.Fischer.polynomialInner_X_mul _ _ _ _
    _ = SpherePacking.Fischer.polynomialInner ((r + 1) * n)
        (MvPolynomial.pderiv (variableIndex i k) q)
        (MvPolynomial.pderiv (variableIndex j k) p) :=
      SpherePacking.Fischer.polynomialInner_comm _ _ _
    _ = SpherePacking.Fischer.polynomialInner ((r + 1) * n)
        (MvPolynomial.X (variableIndex j k) *
          MvPolynomial.pderiv (variableIndex i k) q) p :=
      (SpherePacking.Fischer.polynomialInner_X_mul _ _ _ _).symm
    _ = SpherePacking.Fischer.polynomialInner ((r + 1) * n)
        p (MvPolynomial.X (variableIndex j k) *
          MvPolynomial.pderiv (variableIndex i k) q) :=
      SpherePacking.Fischer.polynomialInner_comm _ _ _

def homogeneousTraceFreeSubmodule (r n m : ℕ) :
    Submodule ℝ
      (SpherePacking.Fischer.Homogeneous ((r + 1) * n) m) :=
  (traceFreeSubmodule r n).comap
    (MvPolynomial.homogeneousSubmodule
      (Fin ((r + 1) * n)) ℝ m).subtype

@[simp] theorem mem_homogeneousTraceFreeSubmodule {r n m : ℕ}
    (p : SpherePacking.Fischer.Homogeneous ((r + 1) * n) m) :
    p ∈ homogeneousTraceFreeSubmodule r n m ↔
      ∀ i j : Fin (r + 1),
        traceOperator r n i j (p : PolynomialSpace r n) = 0 := by
  change (p : PolynomialSpace r n) ∈ traceFreeSubmodule r n ↔ _
  exact mem_traceFreeSubmodule (p : PolynomialSpace r n)

def homogeneousTraceFreeCoefficientEmbedding (r n m : ℕ) :
    homogeneousTraceFreeSubmodule r n m →ₗ[ℝ]
      SpherePacking.Fischer.CoefficientSpace ((r + 1) * n) m :=
  (SpherePacking.Fischer.coefficientEmbedding ((r + 1) * n) m).comp
    (homogeneousTraceFreeSubmodule r n m).subtype

theorem homogeneousTraceFreeCoefficientEmbedding_injective
    (r n m : ℕ) :
    Function.Injective
      (homogeneousTraceFreeCoefficientEmbedding r n m) :=
  (SpherePacking.Fischer.coefficientEmbedding_injective
    ((r + 1) * n) m).comp
      (homogeneousTraceFreeSubmodule r n m).subtype_injective

def homogeneousTraceFreeCoefficientRange (r n m : ℕ) :
    Submodule ℝ
      (SpherePacking.Fischer.CoefficientSpace ((r + 1) * n) m) :=
  LinearMap.range (homogeneousTraceFreeCoefficientEmbedding r n m)

def simultaneousHarmonicCoefficientProjection (r n m : ℕ) :
    SpherePacking.Fischer.CoefficientSpace ((r + 1) * n) m →ₗ[ℝ]
      homogeneousTraceFreeSubmodule r n m := by
  let e := homogeneousTraceFreeCoefficientEmbedding r n m
  have he : Function.Injective e :=
    homogeneousTraceFreeCoefficientEmbedding_injective r n m
  let S : Submodule ℝ
      (SpherePacking.Fischer.CoefficientSpace ((r + 1) * n) m) :=
    LinearMap.range e
  exact ((LinearEquiv.ofInjective e he).symm.toLinearMap).comp
    (S.projectionOnto Sᗮ S.isCompl_orthogonal)

def simultaneousHarmonicProjection (r n m : ℕ) :
    SpherePacking.Fischer.Homogeneous ((r + 1) * n) m →ₗ[ℝ]
      homogeneousTraceFreeSubmodule r n m :=
  (simultaneousHarmonicCoefficientProjection r n m).comp
    (SpherePacking.Fischer.coefficientEmbedding ((r + 1) * n) m)

@[simp] theorem simultaneousHarmonicProjection_traceFree
    {r n m : ℕ} (p : homogeneousTraceFreeSubmodule r n m) :
    simultaneousHarmonicProjection r n m p.val = p := by
  unfold simultaneousHarmonicProjection
    simultaneousHarmonicCoefficientProjection
  dsimp
  rw [Submodule.projectionOnto_apply_of_mem_left]
  exact (LinearEquiv.ofInjective _ _).symm_apply_apply p

theorem simultaneousHarmonicProjection_traceOperator
    {r n m : ℕ}
    (p : SpherePacking.Fischer.Homogeneous ((r + 1) * n) m)
    (i j : Fin (r + 1)) :
    traceOperator r n i j
      ((simultaneousHarmonicProjection r n m p).val :
        PolynomialSpace r n) = 0 :=
  (mem_homogeneousTraceFreeSubmodule
    (simultaneousHarmonicProjection r n m p).val).mp
      (simultaneousHarmonicProjection r n m p).property i j

theorem simultaneousHarmonicProjection_coefficient_eq_projection
    {r n m : ℕ}
    (p : SpherePacking.Fischer.Homogeneous ((r + 1) * n) m) :
    homogeneousTraceFreeCoefficientEmbedding r n m
        (simultaneousHarmonicProjection r n m p) =
      (homogeneousTraceFreeCoefficientRange r n m).projection
        (homogeneousTraceFreeCoefficientRange r n m)ᗮ
        (homogeneousTraceFreeCoefficientRange r n m).isCompl_orthogonal
        (SpherePacking.Fischer.coefficientEmbedding
          ((r + 1) * n) m p) := by
  unfold simultaneousHarmonicProjection
    simultaneousHarmonicCoefficientProjection
  dsimp
  have h := (LinearEquiv.ofInjective
    (homogeneousTraceFreeCoefficientEmbedding r n m)
    (homogeneousTraceFreeCoefficientEmbedding_injective r n m)).apply_symm_apply
      ((homogeneousTraceFreeCoefficientRange r n m).projectionOnto
        (homogeneousTraceFreeCoefficientRange r n m)ᗮ
        (homogeneousTraceFreeCoefficientRange r n m).isCompl_orthogonal
        (SpherePacking.Fischer.coefficientEmbedding ((r + 1) * n) m p))
  exact congrArg Subtype.val h

theorem simultaneousHarmonicProjection_residual_orthogonal
    {r n m : ℕ}
    (p : SpherePacking.Fischer.Homogeneous ((r + 1) * n) m) :
    SpherePacking.Fischer.coefficientEmbedding ((r + 1) * n) m p -
        homogeneousTraceFreeCoefficientEmbedding r n m
          (simultaneousHarmonicProjection r n m p) ∈
      (homogeneousTraceFreeCoefficientRange r n m)ᗮ := by
  rw [simultaneousHarmonicProjection_coefficient_eq_projection]
  exact Submodule.sub_projection_mem
    (homogeneousTraceFreeCoefficientRange r n m).isCompl_orthogonal _

theorem simultaneousHarmonicProjection_polynomialInner
    {r n m : ℕ}
    (p : SpherePacking.Fischer.Homogeneous ((r + 1) * n) m)
    (q : homogeneousTraceFreeSubmodule r n m) :
    SpherePacking.Fischer.polynomialInner ((r + 1) * n)
        ((simultaneousHarmonicProjection r n m p).val :
          PolynomialSpace r n)
        (q.val : PolynomialSpace r n) =
      SpherePacking.Fischer.polynomialInner ((r + 1) * n)
        (p : PolynomialSpace r n) (q.val : PolynomialSpace r n) := by
  have horth :=
    (Submodule.mem_orthogonal'
      (homogeneousTraceFreeCoefficientRange r n m) _).mp
      (simultaneousHarmonicProjection_residual_orthogonal p)
      (homogeneousTraceFreeCoefficientEmbedding r n m q)
      ⟨q, rfl⟩
  rw [inner_sub_left] at horth
  change
    SpherePacking.Fischer.homogeneousInner ((r + 1) * n) m p q.val -
      SpherePacking.Fischer.homogeneousInner ((r + 1) * n) m
        (simultaneousHarmonicProjection r n m p).val q.val = 0 at horth
  rw [SpherePacking.Fischer.homogeneousInner_eq_polynomialInner,
    SpherePacking.Fischer.homogeneousInner_eq_polynomialInner] at horth
  linarith

theorem polarization_isHomogeneous_harmonicLift {r n m : ℕ}
    (i j : Fin (r + 1)) (p : PolynomialSpace r n)
    (hp : p.IsHomogeneous m) :
    (polarization r n i j p).IsHomogeneous m := by
  classical
  cases m with
  | zero =>
      have hconstant :
          p = MvPolynomial.C (MvPolynomial.coeff 0 p) :=
        MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp
          ((MvPolynomial.totalDegree_zero_iff_isHomogeneous _).mpr hp)
      rw [hconstant]
      simp [polarization_apply, MvPolynomial.isHomogeneous_zero]
  | succ m =>
      rw [polarization_apply]
      apply MvPolynomial.IsHomogeneous.sum
      intro k _
      simpa [Nat.add_comm] using
        (MvPolynomial.isHomogeneous_X ℝ (variableIndex i k)).mul
          (hp.pderiv (i := variableIndex j k))

def homogeneousPolarization (r n m : ℕ)
    (i j : Fin (r + 1)) :
    SpherePacking.Fischer.Homogeneous ((r + 1) * n) m →ₗ[ℝ]
      SpherePacking.Fischer.Homogeneous ((r + 1) * n) m :=
  (polarization r n i j).restrict
    (fun p hp => polarization_isHomogeneous_harmonicLift i j p hp)

@[simp] theorem homogeneousPolarization_apply_coe {r n m : ℕ}
    (i j : Fin (r + 1))
    (p : SpherePacking.Fischer.Homogeneous ((r + 1) * n) m) :
    ((homogeneousPolarization r n m i j p :
      SpherePacking.Fischer.Homogeneous ((r + 1) * n) m) :
        PolynomialSpace r n) =
      polarization r n i j (p : PolynomialSpace r n) := rfl

theorem homogeneousPolarization_mem_traceFree {r n m : ℕ}
    (i j : Fin (r + 1))
    (p : SpherePacking.Fischer.Homogeneous ((r + 1) * n) m)
    (hp : p ∈ homogeneousTraceFreeSubmodule r n m) :
    homogeneousPolarization r n m i j p ∈
      homogeneousTraceFreeSubmodule r n m := by
  rw [mem_homogeneousTraceFreeSubmodule] at hp ⊢
  exact (mem_traceFreeSubmodule _).mp
    (polarization_mem_traceFreeSubmodule i j
      (p : PolynomialSpace r n)
      ((mem_traceFreeSubmodule _).mpr hp))

def traceFreeHomogeneousPolarization (r n m : ℕ)
    (i j : Fin (r + 1)) :
    homogeneousTraceFreeSubmodule r n m →ₗ[ℝ]
      homogeneousTraceFreeSubmodule r n m :=
  (homogeneousPolarization r n m i j).restrict
    (fun p hp => homogeneousPolarization_mem_traceFree i j p hp)

@[simp] theorem traceFreeHomogeneousPolarization_apply_coe
    {r n m : ℕ} (i j : Fin (r + 1))
    (p : homogeneousTraceFreeSubmodule r n m) :
    (((traceFreeHomogeneousPolarization r n m i j p).val :
      SpherePacking.Fischer.Homogeneous ((r + 1) * n) m) :
        PolynomialSpace r n) =
      polarization r n i j (p.val : PolynomialSpace r n) := rfl

theorem polynomialInner_sub_left_harmonicLift {N : ℕ}
    (p q s : MvPolynomial (Fin N) ℝ) :
    SpherePacking.Fischer.polynomialInner N (p - q) s =
      SpherePacking.Fischer.polynomialInner N p s -
        SpherePacking.Fischer.polynomialInner N q s := by
  rw [sub_eq_add_neg, SpherePacking.Fischer.polynomialInner_add_left]
  have hneg :
      SpherePacking.Fischer.polynomialInner N (-q) s =
        -SpherePacking.Fischer.polynomialInner N q s := by
    rw [← neg_one_smul ℝ q,
      SpherePacking.Fischer.polynomialInner_smul_left]
    ring
  rw [hneg]
  rfl

theorem simultaneousHarmonicProjection_polarization
    {r n m : ℕ} (i j : Fin (r + 1))
    (p : SpherePacking.Fischer.Homogeneous ((r + 1) * n) m) :
    simultaneousHarmonicProjection r n m
        (homogeneousPolarization r n m i j p) =
      traceFreeHomogeneousPolarization r n m i j
        (simultaneousHarmonicProjection r n m p) := by
  let A := simultaneousHarmonicProjection r n m
    (homogeneousPolarization r n m i j p)
  let B := traceFreeHomogeneousPolarization r n m i j
    (simultaneousHarmonicProjection r n m p)
  have hpair (q : homogeneousTraceFreeSubmodule r n m) :
      SpherePacking.Fischer.polynomialInner ((r + 1) * n)
          (A.val : PolynomialSpace r n) (q.val : PolynomialSpace r n) =
        SpherePacking.Fischer.polynomialInner ((r + 1) * n)
          (B.val : PolynomialSpace r n) (q.val : PolynomialSpace r n) := by
    calc
      SpherePacking.Fischer.polynomialInner ((r + 1) * n)
          (A.val : PolynomialSpace r n) (q.val : PolynomialSpace r n) =
        SpherePacking.Fischer.polynomialInner ((r + 1) * n)
          (polarization r n i j (p : PolynomialSpace r n))
          (q.val : PolynomialSpace r n) :=
        simultaneousHarmonicProjection_polynomialInner
          (homogeneousPolarization r n m i j p) q
      _ = SpherePacking.Fischer.polynomialInner ((r + 1) * n)
          (p : PolynomialSpace r n)
          (polarization r n j i (q.val : PolynomialSpace r n)) :=
        polynomialInner_polarization_harmonicLift i j _ _
      _ = SpherePacking.Fischer.polynomialInner ((r + 1) * n)
          ((simultaneousHarmonicProjection r n m p).val :
            PolynomialSpace r n)
          (polarization r n j i (q.val : PolynomialSpace r n)) :=
        (simultaneousHarmonicProjection_polynomialInner p
          (traceFreeHomogeneousPolarization r n m j i q)).symm
      _ = SpherePacking.Fischer.polynomialInner ((r + 1) * n)
          (B.val : PolynomialSpace r n)
          (q.val : PolynomialSpace r n) :=
        (polynomialInner_polarization_harmonicLift i j _ _).symm
  have hzero :
      SpherePacking.Fischer.polynomialInner ((r + 1) * n)
          (((A - B).val :
            SpherePacking.Fischer.Homogeneous ((r + 1) * n) m) :
              PolynomialSpace r n)
          (((A - B).val :
            SpherePacking.Fischer.Homogeneous ((r + 1) * n) m) :
              PolynomialSpace r n) = 0 := by
    change SpherePacking.Fischer.polynomialInner ((r + 1) * n)
      ((A.val : PolynomialSpace r n) - (B.val : PolynomialSpace r n))
      (((A - B).val :
        SpherePacking.Fischer.Homogeneous ((r + 1) * n) m) :
          PolynomialSpace r n) = 0
    rw [polynomialInner_sub_left_harmonicLift,
      hpair (A - B), sub_self]
  change A = B
  apply sub_eq_zero.mp
  apply Subtype.ext
  apply Subtype.ext
  exact (SpherePacking.Fischer.polynomialInner_self_eq_zero
    ((r + 1) * n) _).mp hzero

theorem simultaneousHarmonicProjection_polarization_coe
    {r n m : ℕ} (i j : Fin (r + 1))
    (p : SpherePacking.Fischer.Homogeneous ((r + 1) * n) m) :
    (((simultaneousHarmonicProjection r n m
      (homogeneousPolarization r n m i j p)).val :
        SpherePacking.Fischer.Homogeneous ((r + 1) * n) m) :
          PolynomialSpace r n) =
      polarization r n i j
        ((simultaneousHarmonicProjection r n m p).val :
          PolynomialSpace r n) := by
  exact congrArg
    (fun q : homogeneousTraceFreeSubmodule r n m =>
      (q.val : PolynomialSpace r n))
    (simultaneousHarmonicProjection_polarization i j p)

theorem simultaneousHarmonicProjection_rowWeight
    {r n m : ℕ} (i : Fin (r + 1)) (c : ℝ)
    (p : SpherePacking.Fischer.Homogeneous ((r + 1) * n) m)
    (hp : rowEuler r n i (p : PolynomialSpace r n) =
      c • (p : PolynomialSpace r n)) :
    rowEuler r n i
        ((simultaneousHarmonicProjection r n m p).val :
          PolynomialSpace r n) =
      c • ((simultaneousHarmonicProjection r n m p).val :
        PolynomialSpace r n) := by
  have hhom : homogeneousPolarization r n m i i p = c • p := by
    apply Subtype.ext
    simpa [polarization_self] using hp
  calc
    rowEuler r n i
        ((simultaneousHarmonicProjection r n m p).val :
          PolynomialSpace r n) =
      polarization r n i i
        ((simultaneousHarmonicProjection r n m p).val :
          PolynomialSpace r n) := by rw [polarization_self]
    _ = (((simultaneousHarmonicProjection r n m
      (homogeneousPolarization r n m i i p)).val :
        SpherePacking.Fischer.Homogeneous ((r + 1) * n) m) :
          PolynomialSpace r n) :=
      (simultaneousHarmonicProjection_polarization_coe i i p).symm
    _ = c • ((simultaneousHarmonicProjection r n m p).val :
          PolynomialSpace r n) := by
      rw [hhom, map_smul]
      rfl

theorem simultaneousHarmonicProjection_polarization_eq_zero
    {r n m : ℕ} (i j : Fin (r + 1))
    (p : SpherePacking.Fischer.Homogeneous ((r + 1) * n) m)
    (hp : polarization r n i j (p : PolynomialSpace r n) = 0) :
    polarization r n i j
      ((simultaneousHarmonicProjection r n m p).val :
        PolynomialSpace r n) = 0 := by
  have hhom : homogeneousPolarization r n m i j p = 0 := by
    apply Subtype.ext
    exact hp
  calc
    polarization r n i j
        ((simultaneousHarmonicProjection r n m p).val :
          PolynomialSpace r n) =
      (((simultaneousHarmonicProjection r n m
        (homogeneousPolarization r n m i j p)).val :
          SpherePacking.Fischer.Homogeneous ((r + 1) * n) m) :
            PolynomialSpace r n) :=
        (simultaneousHarmonicProjection_polarization_coe i j p).symm
    _ = 0 := by rw [hhom, map_zero]; rfl

def homogeneousYoungHighestWeightSubmodule {r n : ℕ}
    (lam : Fin (r + 1) → ℕ) :
    Submodule ℝ
      (SpherePacking.Fischer.Homogeneous ((r + 1) * n)
        (∑ i, lam i)) :=
  (rowWeightSubmodule (n := n) lam ⊓ highestWeightSubmodule r n).comap
    (MvPolynomial.homogeneousSubmodule
      (Fin ((r + 1) * n)) ℝ (∑ i, lam i)).subtype

@[simp] theorem mem_homogeneousYoungHighestWeightSubmodule
    {r n : ℕ} (lam : Fin (r + 1) → ℕ)
    (p : SpherePacking.Fischer.Homogeneous ((r + 1) * n)
      (∑ i, lam i)) :
    p ∈ homogeneousYoungHighestWeightSubmodule (n := n) lam ↔
      (∀ i : Fin (r + 1),
        rowEuler r n i (p : PolynomialSpace r n) =
          (lam i : ℝ) • (p : PolynomialSpace r n)) ∧
      (∀ i j : Fin (r + 1), i < j →
        polarization r n i j (p : PolynomialSpace r n) = 0) := by
  change
    (p : PolynomialSpace r n) ∈
      rowWeightSubmodule lam ⊓ highestWeightSubmodule r n ↔ _
  simp only [Submodule.mem_inf, mem_rowWeightSubmodule,
    mem_highestWeightSubmodule]

def harmonicYoungHighestWeightEmbedding {r n : ℕ}
    (lam : Fin (r + 1) → ℕ) :
    HarmonicYoungSpace (n := n) lam →ₗ[ℝ]
      homogeneousYoungHighestWeightSubmodule (n := n) lam where
  toFun p :=
    ⟨youngHomogeneousEmbedding lam p,
      (mem_homogeneousYoungHighestWeightSubmodule lam
        (youngHomogeneousEmbedding lam p)).mpr
        ⟨((mem_harmonicYoungSubmodule lam
          (p : PolynomialSpace r n)).mp p.property).2.1,
          ((mem_harmonicYoungSubmodule lam
            (p : PolynomialSpace r n)).mp p.property).2.2.2⟩⟩
  map_add' p q := by
    apply Subtype.ext
    exact map_add (youngHomogeneousEmbedding lam) p q
  map_smul' c p := by
    apply Subtype.ext
    exact map_smul (youngHomogeneousEmbedding lam) c p

def youngHarmonicLift {r n : ℕ}
    (lam : Fin (r + 1) → ℕ) :
    homogeneousYoungHighestWeightSubmodule (n := n) lam →ₗ[ℝ]
      HarmonicYoungSpace (n := n) lam where
  toFun p :=
    ⟨((simultaneousHarmonicProjection r n (∑ i, lam i)
      p.val).val : PolynomialSpace r n), by
      rw [mem_harmonicYoungSubmodule]
      have hseed :=
        (mem_homogeneousYoungHighestWeightSubmodule lam p.val).mp
          p.property
      refine ⟨(simultaneousHarmonicProjection r n
        (∑ i, lam i) p.val).val.property, ?_, ?_, ?_⟩
      · intro i
        exact simultaneousHarmonicProjection_rowWeight i (lam i)
          p.val (hseed.1 i)
      · intro i j
        exact simultaneousHarmonicProjection_traceOperator p.val i j
      · intro i j hij
        exact simultaneousHarmonicProjection_polarization_eq_zero
          i j p.val (hseed.2 i j hij)⟩
  map_add' p q := by
    apply Subtype.ext
    change
      (((simultaneousHarmonicProjection r n (∑ i, lam i)
          (p.val + q.val)).val :
            SpherePacking.Fischer.Homogeneous ((r + 1) * n)
              (∑ i, lam i)) : PolynomialSpace r n) = _
    rw [map_add]
    rfl
  map_smul' c p := by
    apply Subtype.ext
    change
      (((simultaneousHarmonicProjection r n (∑ i, lam i)
          (c • p.val)).val :
            SpherePacking.Fischer.Homogeneous ((r + 1) * n)
              (∑ i, lam i)) : PolynomialSpace r n) = _
    rw [map_smul]
    rfl

@[simp] theorem youngHarmonicLift_harmonicYoung
    {r n : ℕ} (lam : Fin (r + 1) → ℕ)
    (p : HarmonicYoungSpace (n := n) lam) :
    youngHarmonicLift lam (harmonicYoungHighestWeightEmbedding lam p) = p := by
  apply Subtype.ext
  let q : homogeneousTraceFreeSubmodule r n (∑ i, lam i) :=
    ⟨youngHomogeneousEmbedding lam p,
      (mem_homogeneousTraceFreeSubmodule
        (youngHomogeneousEmbedding lam p)).mpr
        ((mem_harmonicYoungSubmodule lam
          (p : PolynomialSpace r n)).mp p.property).2.2.1⟩
  change
    (((simultaneousHarmonicProjection r n (∑ i, lam i) q.val).val :
      SpherePacking.Fischer.Homogeneous ((r + 1) * n)
        (∑ i, lam i)) : PolynomialSpace r n) =
      (p : PolynomialSpace r n)
  rw [simultaneousHarmonicProjection_traceFree]
  rfl

end

noncomputable section

set_option autoImplicit false

open scoped BigOperators

namespace Tableaux

def BoundedTableau (μ : YoungDiagram) (n : ℕ) :=
  {T : SemistandardYoungTableau μ //
    ∀ i j : ℕ, (i, j) ∈ μ → T i j < n}

def BoundedTableau.cellEntry {μ : YoungDiagram} {n : ℕ}
    (T : BoundedTableau μ n) (c : μ.cells) : Fin n :=
  ⟨T.val c.val.1 c.val.2, T.property c.val.1 c.val.2 c.property⟩

theorem boundedTableau_cellEntry_injective (μ : YoungDiagram) (n : ℕ) :
    Function.Injective
      (fun T : BoundedTableau μ n => T.cellEntry) := by
  intro S T h
  apply Subtype.ext
  apply SemistandardYoungTableau.ext
  intro i j
  by_cases hc : (i, j) ∈ μ
  · let c : μ.cells := ⟨(i, j), hc⟩
    exact congrArg Fin.val (congrFun h c)
  · rw [S.val.zeros hc, T.val.zeros hc]

instance boundedTableau_finite (μ : YoungDiagram) (n : ℕ) :
    Finite (BoundedTableau μ n) :=
  Finite.of_injective _ (boundedTableau_cellEntry_injective μ n)

noncomputable instance boundedTableau_fintype (μ : YoungDiagram) (n : ℕ) :
    Fintype (BoundedTableau μ n) := Fintype.ofFinite _

end Tableaux

end

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 800000

open scoped BigOperators

theorem mem_youngMultihomogeneousSubmodule_iff_rowEuler
    {r n : ℕ} (lam : Fin (r + 1) → ℕ)
    (p : PolynomialSpace r n) :
    p ∈ youngMultihomogeneousSubmodule n lam ↔
      ∀ i : Fin (r + 1), rowEuler r n i p = (lam i : ℝ) • p := by
  constructor
  · intro hp i
    exact youngMultihomogeneous_rowEuler lam ⟨p, hp⟩ i
  · intro hp
    change p.support ⊆ youngMultihomogeneousExponents n lam
    intro d hd
    have hdne : p.coeff d ≠ 0 :=
      MvPolynomial.mem_support_iff.mp hd
    have hdegree : ∀ i : Fin (r + 1),
        (rowExponent d i).degree = lam i := by
      intro i
      have heuler := congrArg (MvPolynomial.coeff d) (hp i)
      rw [coeff_rowEuler, MvPolynomial.coeff_smul] at heuler
      have hmul :
          ((rowExponent d i).degree : ℝ) * p.coeff d =
            (lam i : ℝ) * p.coeff d := by
        simpa [nsmul_eq_mul] using heuler
      exact_mod_cast mul_right_cancel₀ hdne hmul
    unfold youngMultihomogeneousExponents
    rw [Finset.mem_image]
    exact ⟨fun i => rowExponent d i,
      (mem_rowDegreeFamilies lam _).mpr hdegree,
      flattenRowExponents_rowExponent d⟩

theorem polarization_mul_euler {r n : ℕ}
    (i j : Fin (r + 1)) (p q : PolynomialSpace r n) :
    polarization r n i j (p * q) =
      polarization r n i j p * q + p * polarization r n i j q := by
  classical
  simp only [polarization_apply, MvPolynomial.pderiv_mul,
    mul_add, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
  apply congrArg₂ (· + ·)
  · apply Finset.sum_congr rfl
    intro k _
    ring
  · apply Finset.sum_congr rfl
    intro k _
    ring

theorem polarization_X_euler {r n : ℕ}
    (i j a : Fin (r + 1)) (k : Fin n) :
    polarization r n i j (MvPolynomial.X (variableIndex a k)) =
      if j = a then MvPolynomial.X (variableIndex i k) else 0 := by
  classical
  by_cases h : j = a
  · subst a
    simp [polarization_apply, MvPolynomial.pderiv_X, Pi.single_apply,
      variableIndex_eq_iff_harmonicLift]
  · have h' : a ≠ j := Ne.symm h
    simp [polarization_apply, MvPolynomial.pderiv_X,
      variableIndex_eq_iff_harmonicLift, h, h']

theorem rowEuler_polarization_commutator {r n : ℕ}
    (a i j : Fin (r + 1)) (p : PolynomialSpace r n) :
    rowEuler r n a (polarization r n i j p) =
      polarization r n i j (rowEuler r n a p) +
        (if a = i then polarization r n i j p else 0) -
          (if a = j then polarization r n i j p else 0) := by
  classical
  let S : PolynomialSpace r n :=
    ∑ k : Fin n,
      MvPolynomial.X (variableIndex a k) *
        polarization r n i j
          (MvPolynomial.pderiv (variableIndex a k) p)
  have hleft :
      rowEuler r n a (polarization r n i j p) =
        (if a = i then polarization r n i j p else 0) + S := by
    rw [rowEuler_apply]
    simp_rw [pderiv_polarization_harmonicLift, mul_add,
      Finset.sum_add_distrib]
    by_cases hai : a = i
    · subst a
      simp [S, polarization_apply]
    · simp [hai, S]
  have hright :
      polarization r n i j (rowEuler r n a p) =
        (if j = a then polarization r n i j p else 0) + S := by
    rw [rowEuler_apply, map_sum]
    simp_rw [polarization_mul_euler, polarization_X_euler,
      Finset.sum_add_distrib]
    by_cases hja : j = a
    · subst a
      simp [S, polarization_apply]
    · simp [hja, S]
  rw [hleft, hright]
  by_cases hai : a = i
  · subst i
    by_cases hja : j = a
    · subst j
      simp <;> abel
    · have haj : a ≠ j := Ne.symm hja
      simp [hja, haj] <;> abel
  · by_cases hja : j = a
    · subst j
      simp [hai] <;> abel
    · have haj : a ≠ j := Ne.symm hja
      simp [hai, hja, haj] <;> abel

theorem polarization_mem_youngMultihomogeneous_transfer
    {r n : ℕ} (lam : Fin (r + 1) → ℕ)
    (i j : Fin (r + 1)) (hij : i ≠ j)
    {p : PolynomialSpace r n}
    (hp : p ∈ youngMultihomogeneousSubmodule n
      (Function.update lam j (lam j + 1))) :
    polarization r n i j p ∈ youngMultihomogeneousSubmodule n
      (Function.update lam i (lam i + 1)) := by
  have hweight :=
    (mem_youngMultihomogeneousSubmodule_iff_rowEuler
      (Function.update lam j (lam j + 1)) p).mp hp
  apply
    (mem_youngMultihomogeneousSubmodule_iff_rowEuler
      (Function.update lam i (lam i + 1)) _).mpr
  intro k
  rw [rowEuler_polarization_commutator, hweight k, map_smul]
  by_cases hki : k = i
  · subst k
    have hji : j ≠ i := Ne.symm hij
    simp [Function.update, hji, hij, Nat.cast_add, add_smul]
  · by_cases hkj : k = j
    · subst k
      have hji : j ≠ i := Ne.symm hij
      simp [Function.update, hji, hij, Nat.cast_add, add_smul]
    · have hki' : i ≠ k := Ne.symm hki
      have hkj' : j ≠ k := Ne.symm hkj
      simp [Function.update, hki, hkj, hki', hkj']

end

noncomputable section

set_option autoImplicit false

open scoped BigOperators

def twoRowJointHarmonicSubmodule (n i j : ℕ) :
    Submodule ℝ (youngMultihomogeneousSubmodule n ![i, j]) :=
  (traceFreeSubmodule 1 n).comap
    (youngMultihomogeneousSubmodule n ![i, j]).subtype

abbrev TwoRowJointHarmonicSpace (n i j : ℕ) :=
  ↥(twoRowJointHarmonicSubmodule n i j)

def twoRowJointHarmonicHomogeneousEmbedding (n i j : ℕ) :
    TwoRowJointHarmonicSpace n i j →ₗ[ℝ]
      SpherePacking.Fischer.Homogeneous (2 * n) (i + j) where
  toFun p := ⟨(p.val : PolynomialSpace 1 n), by
    simpa [Fin.sum_univ_succ] using
      (youngMultihomogeneous_isHomogeneous ![i, j] p.val)⟩
  map_add' p q := by
    apply Subtype.ext
    rfl
  map_smul' c p := by
    apply Subtype.ext
    rfl

theorem twoRowJointHarmonicHomogeneousEmbedding_injective
    (n i j : ℕ) :
    Function.Injective (twoRowJointHarmonicHomogeneousEmbedding n i j) := by
  intro p q h
  apply Subtype.ext
  apply Subtype.ext
  exact congrArg
    (fun z : SpherePacking.Fischer.Homogeneous (2 * n) (i + j) =>
      (z : PolynomialSpace 1 n)) h

instance twoRowJointHarmonicSpace_finiteDimensional
    (n i j : ℕ) :
    FiniteDimensional ℝ (TwoRowJointHarmonicSpace n i j) :=
  FiniteDimensional.of_injective
    (twoRowJointHarmonicHomogeneousEmbedding n i j)
    (twoRowJointHarmonicHomogeneousEmbedding_injective n i j)

end

noncomputable section

set_option autoImplicit false

open scoped BigOperators InnerProductSpace

section DoubleQuadraticRoots

open Polynomial Module

variable {R : Type*} [CommRing R]

def quadPoly (a : R) : R[X] := X ^ 2 + C a

abbrev QuadRoot (a : R) := AdjoinRoot (quadPoly a)

instance quadRoot_nontrivial [IsDomain R] (a : R) : Nontrivial (QuadRoot a) :=
  AdjoinRoot.nontrivial (quadPoly a) (by
    rw [quadPoly, Polynomial.degree_X_pow_add_C (by norm_num : 0 < (2 : ℕ))]
    norm_num)

variable [IsDomain R]

end DoubleQuadraticRoots

end

noncomputable section

set_option autoImplicit false

theorem youngMultihomogeneous_pderiv_eq_zero_of_rowDegree_zero
    {r n : ℕ} (lam : Fin (r + 1) → ℕ)
    (p : youngMultihomogeneousSubmodule n lam)
    (a : Fin (r + 1)) (ha : lam a = 0) (k : Fin n) :
    MvPolynomial.pderiv (variableIndex a k)
      (p : PolynomialSpace r n) = 0 := by
  classical
  apply MvPolynomial.ext
  intro d
  rw [MvPolynomial.coeff_pderiv]
  have hcoeff :
      (p : PolynomialSpace r n).coeff
          (d + Finsupp.single (variableIndex a k) 1) = 0 := by
    by_contra hnonzero
    have hdegree := youngMultihomogeneous_rowExponent_degree
      lam p.property hnonzero a
    have hrow :
        rowExponent (d + Finsupp.single (variableIndex a k) 1) a = 0 :=
      (Finsupp.degree_eq_zero_iff _).mp (hdegree.trans ha)
    have hcoordinate := congrArg (fun e : Fin n →₀ ℕ => e k) hrow
    simp [rowExponent_apply] at hcoordinate
  simp [hcoeff]

theorem youngMultihomogeneous_polarization_eq_zero_of_rowDegree_zero
    {r n : ℕ} (lam : Fin (r + 1) → ℕ)
    (p : youngMultihomogeneousSubmodule n lam)
    (a b : Fin (r + 1)) (hb : lam b = 0) :
    polarization r n a b (p : PolynomialSpace r n) = 0 := by
  rw [polarization_apply]
  apply Finset.sum_eq_zero
  intro k _
  rw [youngMultihomogeneous_pderiv_eq_zero_of_rowDegree_zero
    lam p b hb k, mul_zero]

end

noncomputable section

set_option autoImplicit false

open scoped BigOperators InnerProductSpace

namespace BranchingDimension

open MetricCodes.Spherical.HigherHierarchy
open MetricCodes.Spherical.HigherYoungGraphAssembly
open MetricCodes.Spherical.MixedTensorRepresentations

def FullBranchWeight {r : ℕ} (lam : Fin (r + 1) → ℕ) :=
  { mu : (∀ i : Fin (r + 1), Fin (lam i + 1)) //
      ∀ i : Fin r, lam i.succ ≤ (mu i.castSucc).val }

instance fullBranchWeight_fintype {r : ℕ}
    (lam : Fin (r + 1) → ℕ) : Fintype (FullBranchWeight lam) := by
  classical
  unfold FullBranchWeight
  infer_instance

noncomputable instance fullBranchWeight_decidableEq {r : ℕ}
    (lam : Fin (r + 1) → ℕ) : DecidableEq (FullBranchWeight lam) :=
  Classical.decEq _

def fullBranchSignature {r : ℕ}
    {lam : Fin (r + 1) → ℕ}
    (mu : FullBranchWeight lam) : Fin (r + 1) → ℕ :=
  fun i => (mu.val i).val

theorem fullBranchSignature_le {r : ℕ}
    {lam : Fin (r + 1) → ℕ}
    (mu : FullBranchWeight lam) (i : Fin (r + 1)) :
    fullBranchSignature mu i ≤ lam i := by
  have h := (mu.val i).isLt
  exact Nat.lt_succ_iff.mp h

theorem fullBranchSignature_succ_le {r : ℕ}
    {lam : Fin (r + 1) → ℕ}
    (mu : FullBranchWeight lam) (i : Fin r) :
    lam i.succ ≤ fullBranchSignature mu i.castSucc :=
  mu.property i

theorem fullBranchSignature_antitone {r : ℕ}
    {lam : Fin (r + 1) → ℕ}
    (mu : FullBranchWeight lam) : Antitone (fullBranchSignature mu) := by
  apply Fin.antitone_iff_succ_le.mpr
  intro i
  exact (fullBranchSignature_le mu i.succ).trans
    (fullBranchSignature_succ_le mu i)

def fullBranchOfInterlaces {r : ℕ}
    {lam : Fin (r + 1) → ℕ}
    (mu : Fin r → ℕ)
    (h : MetricCodes.Spherical.HigherRepresentationGraph.Interlaces
      lam mu) : FullBranchWeight lam := by
  let signature : Fin (r + 1) → ℕ := Fin.snoc mu 0
  let weight : ∀ i : Fin (r + 1), Fin (lam i + 1) :=
    fun i => ⟨signature i, by
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp [signature]
      · simp [signature]
        exact (h j).1⟩
  refine ⟨weight, ?_⟩
  intro i
  change lam i.succ ≤ signature i.castSucc
  simpa [signature] using (h i).2

@[simp] theorem fullBranchOfInterlaces_castSucc {r : ℕ}
    {lam : Fin (r + 1) → ℕ}
    (mu : Fin r → ℕ)
    (h : MetricCodes.Spherical.HigherRepresentationGraph.Interlaces
      lam mu) (i : Fin r) :
    fullBranchSignature (fullBranchOfInterlaces mu h) i.castSucc =
      mu i := by
  simp [fullBranchOfInterlaces, fullBranchSignature]

@[simp] theorem fullBranchOfInterlaces_last {r : ℕ}
    {lam : Fin (r + 1) → ℕ}
    (mu : Fin r → ℕ)
    (h : MetricCodes.Spherical.HigherRepresentationGraph.Interlaces
      lam mu) :
    fullBranchSignature (fullBranchOfInterlaces mu h) (Fin.last r) =
      0 := by
  simp [fullBranchOfInterlaces, fullBranchSignature]

theorem fullBranchOfInterlaces_signature {r : ℕ}
    {lam : Fin (r + 1) → ℕ}
    (mu : Fin r → ℕ)
    (h : MetricCodes.Spherical.HigherRepresentationGraph.Interlaces
      lam mu) :
    fullBranchSignature (fullBranchOfInterlaces mu h) = Fin.snoc mu 0 := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp
  · simp

def WeylBranchingRecurrence {r : ℕ} (n : ℕ)
    (lam : Fin (r + 1) → ℕ) : Prop :=
  Weyl.dimension n lam =
    ∑ mu : FullBranchWeight lam,
      Weyl.dimension (n - 1) (fullBranchSignature mu)

end BranchingDimension

end

noncomputable section

set_option autoImplicit false

open scoped BigOperators

def polynomialRealPart {σ : Type*} :
    MvPolynomial σ ℂ →ₗ[ℝ] MvPolynomial σ ℝ :=
  (AddMonoidAlgebra.coeffLinearEquiv ℝ).symm.toLinearMap.comp
    ((Finsupp.mapRange.linearMap Complex.reLm).comp
      (AddMonoidAlgebra.coeffLinearEquiv ℝ).toLinearMap)

def polynomialImaginaryPart {σ : Type*} :
    MvPolynomial σ ℂ →ₗ[ℝ] MvPolynomial σ ℝ :=
  (AddMonoidAlgebra.coeffLinearEquiv ℝ).symm.toLinearMap.comp
    ((Finsupp.mapRange.linearMap Complex.imLm).comp
      (AddMonoidAlgebra.coeffLinearEquiv ℝ).toLinearMap)

@[simp] theorem coeff_polynomialRealPart {σ : Type*}
    (p : MvPolynomial σ ℂ) (d : σ →₀ ℕ) :
    (polynomialRealPart p).coeff d = (p.coeff d).re := rfl

@[simp] theorem coeff_polynomialImaginaryPart {σ : Type*}
    (p : MvPolynomial σ ℂ) (d : σ →₀ ℕ) :
    (polynomialImaginaryPart p).coeff d = (p.coeff d).im := rfl

theorem polynomialRealPart_ne_zero_or_polynomialImaginaryPart_ne_zero
    {σ : Type*} {p : MvPolynomial σ ℂ} (hp : p ≠ 0) :
    polynomialRealPart p ≠ 0 ∨ polynomialImaginaryPart p ≠ 0 := by
  obtain ⟨d, hd⟩ := MvPolynomial.ne_zero_iff.mp hp
  by_cases hre : (p.coeff d).re = 0
  · right
    intro him
    have hi : (p.coeff d).im = 0 := by
      simpa using congrArg (fun q : MvPolynomial σ ℝ => q.coeff d) him
    apply hd
    apply Complex.ext <;> simp [hre, hi]
  · left
    intro hreal
    exact hre (by
      simpa using congrArg (fun q : MvPolynomial σ ℝ => q.coeff d) hreal)

theorem polynomialRealPart_pderiv {σ : Type*} (i : σ)
    (p : MvPolynomial σ ℂ) :
    polynomialRealPart (MvPolynomial.pderiv i p) =
      MvPolynomial.pderiv i (polynomialRealPart p) := by
  apply MvPolynomial.ext
  intro d
  simp [MvPolynomial.coeff_pderiv, Complex.mul_re]

theorem polynomialImaginaryPart_pderiv {σ : Type*} (i : σ)
    (p : MvPolynomial σ ℂ) :
    polynomialImaginaryPart (MvPolynomial.pderiv i p) =
      MvPolynomial.pderiv i (polynomialImaginaryPart p) := by
  apply MvPolynomial.ext
  intro d
  simp [MvPolynomial.coeff_pderiv, Complex.mul_im]

theorem polynomialRealPart_X_mul {σ : Type*} (i : σ)
    (p : MvPolynomial σ ℂ) :
    polynomialRealPart (MvPolynomial.X i * p) =
      MvPolynomial.X i * polynomialRealPart p := by
  classical
  apply MvPolynomial.ext
  intro d
  by_cases h : d i = 0 <;> simp [MvPolynomial.coeff_X_mul', h]

theorem polynomialImaginaryPart_X_mul {σ : Type*} (i : σ)
    (p : MvPolynomial σ ℂ) :
    polynomialImaginaryPart (MvPolynomial.X i * p) =
      MvPolynomial.X i * polynomialImaginaryPart p := by
  classical
  apply MvPolynomial.ext
  intro d
  by_cases h : d i = 0 <;> simp [MvPolynomial.coeff_X_mul', h]

theorem polynomialRealPart_isHomogeneous {σ : Type*}
    {p : MvPolynomial σ ℂ} {k : ℕ}
    (hp : p.IsHomogeneous k) :
    (polynomialRealPart p).IsHomogeneous k := by
  intro d hd
  apply hp
  intro hzero
  exact hd (by simp [hzero])

theorem polynomialImaginaryPart_isHomogeneous {σ : Type*}
    {p : MvPolynomial σ ℂ} {k : ℕ}
    (hp : p.IsHomogeneous k) :
    (polynomialImaginaryPart p).IsHomogeneous k := by
  intro d hd
  apply hp
  intro hzero
  exact hd (by simp [hzero])

def complexRowEuler {r n : ℕ} (i : Fin (r + 1))
    (p : MvPolynomial (Fin ((r + 1) * n)) ℂ) :
    MvPolynomial (Fin ((r + 1) * n)) ℂ :=
  ∑ j : Fin n,
    MvPolynomial.X (variableIndex i j) *
      MvPolynomial.pderiv (variableIndex i j) p

def complexTraceOperator {r n : ℕ} (i j : Fin (r + 1))
    (p : MvPolynomial (Fin ((r + 1) * n)) ℂ) :
    MvPolynomial (Fin ((r + 1) * n)) ℂ :=
  ∑ k : Fin n,
    MvPolynomial.pderiv (variableIndex i k)
      (MvPolynomial.pderiv (variableIndex j k) p)

def complexPolarization {r n : ℕ} (i j : Fin (r + 1))
    (p : MvPolynomial (Fin ((r + 1) * n)) ℂ) :
    MvPolynomial (Fin ((r + 1) * n)) ℂ :=
  ∑ k : Fin n,
    MvPolynomial.X (variableIndex i k) *
      MvPolynomial.pderiv (variableIndex j k) p

theorem polynomialRealPart_complexRowEuler {r n : ℕ}
    (i : Fin (r + 1)) (p : MvPolynomial (Fin ((r + 1) * n)) ℂ) :
    polynomialRealPart (complexRowEuler i p) =
      rowEuler r n i (polynomialRealPart p) := by
  simp only [complexRowEuler, map_sum, polynomialRealPart_X_mul,
    polynomialRealPart_pderiv, rowEuler_apply]

theorem polynomialImaginaryPart_complexRowEuler {r n : ℕ}
    (i : Fin (r + 1)) (p : MvPolynomial (Fin ((r + 1) * n)) ℂ) :
    polynomialImaginaryPart (complexRowEuler i p) =
      rowEuler r n i (polynomialImaginaryPart p) := by
  simp only [complexRowEuler, map_sum, polynomialImaginaryPart_X_mul,
    polynomialImaginaryPart_pderiv, rowEuler_apply]

theorem polynomialRealPart_complexTraceOperator {r n : ℕ}
    (i j : Fin (r + 1)) (p : MvPolynomial (Fin ((r + 1) * n)) ℂ) :
    polynomialRealPart (complexTraceOperator i j p) =
      traceOperator r n i j (polynomialRealPart p) := by
  simp only [complexTraceOperator, map_sum, polynomialRealPart_pderiv,
    traceOperator_apply]

theorem polynomialImaginaryPart_complexTraceOperator {r n : ℕ}
    (i j : Fin (r + 1)) (p : MvPolynomial (Fin ((r + 1) * n)) ℂ) :
    polynomialImaginaryPart (complexTraceOperator i j p) =
      traceOperator r n i j (polynomialImaginaryPart p) := by
  simp only [complexTraceOperator, map_sum,
    polynomialImaginaryPart_pderiv, traceOperator_apply]

theorem polynomialRealPart_complexPolarization {r n : ℕ}
    (i j : Fin (r + 1)) (p : MvPolynomial (Fin ((r + 1) * n)) ℂ) :
    polynomialRealPart (complexPolarization i j p) =
      polarization r n i j (polynomialRealPart p) := by
  simp only [complexPolarization, map_sum, polynomialRealPart_X_mul,
    polynomialRealPart_pderiv, polarization_apply]

theorem polynomialImaginaryPart_complexPolarization {r n : ℕ}
    (i j : Fin (r + 1)) (p : MvPolynomial (Fin ((r + 1) * n)) ℂ) :
    polynomialImaginaryPart (complexPolarization i j p) =
      polarization r n i j (polynomialImaginaryPart p) := by
  simp only [complexPolarization, map_sum,
    polynomialImaginaryPart_X_mul, polynomialImaginaryPart_pderiv,
    polarization_apply]

structure ComplexHighestWeightWitness {r n : ℕ}
    (lam : Fin (r + 1) → ℕ) where
  polynomial : MvPolynomial (Fin ((r + 1) * n)) ℂ
  nonzero : polynomial ≠ 0
  homogeneous : polynomial.IsHomogeneous (∑ i, lam i)
  rowEuler : ∀ i : Fin (r + 1),
    complexRowEuler i polynomial = (lam i : ℝ) • polynomial
  traceFree : ∀ i j : Fin (r + 1),
    complexTraceOperator i j polynomial = 0
  highestWeight : ∀ i j : Fin (r + 1), i < j →
    complexPolarization i j polynomial = 0

theorem ComplexHighestWeightWitness.realPart_mem {r n : ℕ}
    {lam : Fin (r + 1) → ℕ}
    (w : ComplexHighestWeightWitness (n := n) lam) :
    polynomialRealPart w.polynomial ∈
      harmonicYoungSubmodule (n := n) lam := by
  rw [mem_harmonicYoungSubmodule]
  refine ⟨polynomialRealPart_isHomogeneous w.homogeneous, ?_, ?_, ?_⟩
  · intro i
    rw [← polynomialRealPart_complexRowEuler, w.rowEuler, map_smul]
  · intro i j
    rw [← polynomialRealPart_complexTraceOperator, w.traceFree, map_zero]
  · intro i j hij
    rw [← polynomialRealPart_complexPolarization,
      w.highestWeight i j hij, map_zero]

theorem ComplexHighestWeightWitness.imaginaryPart_mem {r n : ℕ}
    {lam : Fin (r + 1) → ℕ}
    (w : ComplexHighestWeightWitness (n := n) lam) :
    polynomialImaginaryPart w.polynomial ∈
      harmonicYoungSubmodule (n := n) lam := by
  rw [mem_harmonicYoungSubmodule]
  refine ⟨polynomialImaginaryPart_isHomogeneous w.homogeneous,
    ?_, ?_, ?_⟩
  · intro i
    rw [← polynomialImaginaryPart_complexRowEuler, w.rowEuler, map_smul]
  · intro i j
    rw [← polynomialImaginaryPart_complexTraceOperator,
      w.traceFree, map_zero]
  · intro i j hij
    rw [← polynomialImaginaryPart_complexPolarization,
      w.highestWeight i j hij, map_zero]

theorem exists_nonzero_harmonicYoung_of_complexWitness {r n : ℕ}
    {lam : Fin (r + 1) → ℕ}
    (w : ComplexHighestWeightWitness (n := n) lam) :
    ∃ p : HarmonicYoungSpace (n := n) lam, p ≠ 0 := by
  rcases polynomialRealPart_ne_zero_or_polynomialImaginaryPart_ne_zero
    w.nonzero with hreal | himaginary
  · refine ⟨⟨polynomialRealPart w.polynomial, w.realPart_mem⟩, ?_⟩
    intro hzero
    exact hreal (congrArg Subtype.val hzero)
  · refine ⟨⟨polynomialImaginaryPart w.polynomial, w.imaginaryPart_mem⟩,
      ?_⟩
    intro hzero
    exact himaginary (congrArg Subtype.val hzero)

theorem finrank_harmonicYoung_pos_of_complexWitness {r n : ℕ}
    {lam : Fin (r + 1) → ℕ}
    (w : ComplexHighestWeightWitness (n := n) lam) :
    0 < Module.finrank ℝ (HarmonicYoungSpace (n := n) lam) := by
  exact Module.finrank_pos_iff_exists_ne_zero.mpr
    (exists_nonzero_harmonicYoung_of_complexWitness w)

def nullEvenCoordinate {m n : ℕ} (hn : 2 * m ≤ n)
    (i : Fin m) : Fin n :=
  ⟨2 * i.val, by have hi := i.isLt; omega⟩

def nullOddCoordinate {m n : ℕ} (hn : 2 * m ≤ n)
    (i : Fin m) : Fin n :=
  ⟨2 * i.val + 1, by have hi := i.isLt; omega⟩

@[simp] theorem nullEvenCoordinate_inj {m n : ℕ} (hn : 2 * m ≤ n)
    {i j : Fin m} : nullEvenCoordinate hn i = nullEvenCoordinate hn j ↔
      i = j := by
  constructor
  · intro h
    apply Fin.ext
    have hval := congrArg Fin.val h
    dsimp [nullEvenCoordinate] at hval
    omega
  · intro h
    exact congrArg (nullEvenCoordinate hn) h

@[simp] theorem nullOddCoordinate_inj {m n : ℕ} (hn : 2 * m ≤ n)
    {i j : Fin m} : nullOddCoordinate hn i = nullOddCoordinate hn j ↔
      i = j := by
  constructor
  · intro h
    apply Fin.ext
    have hval := congrArg Fin.val h
    dsimp [nullOddCoordinate] at hval
    omega
  · intro h
    exact congrArg (nullOddCoordinate hn) h

theorem nullEvenCoordinate_ne_nullOddCoordinate {m n : ℕ}
    (hn : 2 * m ≤ n) (i j : Fin m) :
    nullEvenCoordinate hn i ≠ nullOddCoordinate hn j := by
  intro h
  have hval := congrArg Fin.val h
  dsimp [nullEvenCoordinate, nullOddCoordinate] at hval
  omega

def nullCoordinateCoefficient {m n : ℕ} (hn : 2 * m ≤ n)
    (i : Fin m) (k : Fin n) : ℂ :=
  if k = nullEvenCoordinate hn i then 1
  else if k = nullOddCoordinate hn i then Complex.I
  else 0

theorem sum_nullCoordinateCoefficient_mul {m n : ℕ}
    (hn : 2 * m ≤ n) (i j : Fin m) :
    (∑ k : Fin n,
      nullCoordinateCoefficient hn i k *
        nullCoordinateCoefficient hn j k) = 0 := by
  classical
  have hsplit (k : Fin n) :
      nullCoordinateCoefficient hn i k *
          nullCoordinateCoefficient hn j k =
        (if k = nullEvenCoordinate hn i then
          nullCoordinateCoefficient hn j k else 0) +
        (if k = nullOddCoordinate hn i then
          Complex.I * nullCoordinateCoefficient hn j k else 0) := by
    by_cases he : k = nullEvenCoordinate hn i
    · subst k
      have hne := nullEvenCoordinate_ne_nullOddCoordinate hn i i
      simp [nullCoordinateCoefficient, hne]
    · by_cases ho : k = nullOddCoordinate hn i
      · subst k
        have hne := nullEvenCoordinate_ne_nullOddCoordinate hn i i
        simp [nullCoordinateCoefficient, Ne.symm hne]
      · simp [nullCoordinateCoefficient, he, ho]
  simp_rw [hsplit, Finset.sum_add_distrib, Fintype.sum_ite_eq']
  by_cases hij : i = j
  · subst j
    have hne := nullEvenCoordinate_ne_nullOddCoordinate hn i i
    simp [nullCoordinateCoefficient, Ne.symm hne,
      Complex.I_mul_I]
  · have heven :
        nullEvenCoordinate hn i ≠ nullEvenCoordinate hn j :=
      fun h => hij ((nullEvenCoordinate_inj hn).mp h)
    have hodd :
        nullOddCoordinate hn i ≠ nullOddCoordinate hn j :=
      fun h => hij ((nullOddCoordinate_inj hn).mp h)
    have heo := nullEvenCoordinate_ne_nullOddCoordinate hn i j
    have hoe : nullOddCoordinate hn i ≠ nullEvenCoordinate hn j :=
      Ne.symm (nullEvenCoordinate_ne_nullOddCoordinate hn j i)
    simp [nullCoordinateCoefficient, heven, hodd, heo, hoe]

theorem variableIndex_eq_iff {r n : ℕ}
    (i j : Fin (r + 1)) (k l : Fin n) :
    variableIndex i k = variableIndex j l ↔ i = j ∧ k = l := by
  constructor
  · intro h
    have hp : (i, k) = (j, l) :=
      variableIndex_injective (r := r) (n := n) h
    exact ⟨congrArg Prod.fst hp, congrArg Prod.snd hp⟩
  · rintro ⟨rfl, rfl⟩
    rfl

def nullRowLinearForm {r m n : ℕ} (hn : 2 * m ≤ n)
    (i : Fin (r + 1)) (j : Fin m) :
    MvPolynomial (Fin ((r + 1) * n)) ℂ :=
  ∑ k : Fin n,
    MvPolynomial.C (nullCoordinateCoefficient hn j k) *
      MvPolynomial.X (variableIndex i k)

theorem pderiv_nullRowLinearForm {r m n : ℕ}
    (hn : 2 * m ≤ n) (h i : Fin (r + 1))
    (j : Fin m) (k : Fin n) :
    MvPolynomial.pderiv (variableIndex h k)
        (nullRowLinearForm hn i j) =
      if h = i then MvPolynomial.C (nullCoordinateCoefficient hn j k)
      else 0 := by
  classical
  unfold nullRowLinearForm
  simp only [map_sum, MvPolynomial.pderiv_mul,
    MvPolynomial.pderiv_C, zero_mul, zero_add,
    MvPolynomial.pderiv_X, Pi.single_apply,
    variableIndex_eq_iff]
  by_cases hi : h = i
  · subst i
    simp
  · simp [hi, Ne.symm hi]

def nullSubstitution {r m n : ℕ} (hn : 2 * m ≤ n) :
    MvPolynomial (Fin (r + 1) × Fin m) ℂ →ₐ[ℂ]
      MvPolynomial (Fin ((r + 1) * n)) ℂ :=
  MvPolynomial.aeval fun z => nullRowLinearForm hn z.1 z.2

@[simp] theorem nullSubstitution_X {r m n : ℕ}
    (hn : 2 * m ≤ n) (i : Fin (r + 1)) (j : Fin m) :
    nullSubstitution (r := r) hn (MvPolynomial.X (i, j)) =
      nullRowLinearForm hn i j := by
  simp [nullSubstitution]

theorem pderiv_nullSubstitution {r m n : ℕ}
    (hn : 2 * m ≤ n) (i : Fin (r + 1)) (k : Fin n)
    (q : MvPolynomial (Fin (r + 1) × Fin m) ℂ) :
    MvPolynomial.pderiv (variableIndex i k)
        (nullSubstitution (r := r) hn q) =
      ∑ j : Fin m,
        MvPolynomial.C (nullCoordinateCoefficient hn j k) *
          nullSubstitution hn
            (MvPolynomial.pderiv (i, j) q) := by
  classical
  induction q using MvPolynomial.induction_on with
  | C c =>
      simp [nullSubstitution]
  | add p q hp hq =>
      simp [hp, hq, Finset.sum_add_distrib, mul_add]
  | mul_X q z hq =>
      rcases z with ⟨h, j⟩
      simp only [map_mul, nullSubstitution_X,
        MvPolynomial.pderiv_mul, hq,
        pderiv_nullRowLinearForm,
        MvPolynomial.pderiv_X, Pi.single_apply,
        Prod.mk.injEq, map_add, map_mul,
        nullSubstitution_X]
      by_cases hrow : i = h
      · subst h
        simp_rw [mul_add]
        rw [Finset.sum_add_distrib]
        congr 1
        · rw [Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro x _
          ring
        · simp [mul_ite, mul_comm]
      · have hrow' : h ≠ i := Ne.symm hrow
        simp only [hrow, hrow', false_and, ↓reduceIte,
          map_zero, mul_zero, add_zero]
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro x _
        ring

theorem complexTraceOperator_nullSubstitution {r m n : ℕ}
    (hn : 2 * m ≤ n) (i j : Fin (r + 1))
    (q : MvPolynomial (Fin (r + 1) × Fin m) ℂ) :
    complexTraceOperator i j (nullSubstitution hn q) = 0 := by
  classical
  unfold complexTraceOperator
  simp_rw [pderiv_nullSubstitution hn j,
    map_sum, MvPolynomial.pderiv_mul,
    MvPolynomial.pderiv_C, zero_mul, zero_add,
    pderiv_nullSubstitution hn i,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro b _
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro a _
  simp_rw [← mul_assoc]
  rw [← Finset.sum_mul]
  have hnull :
      (∑ k : Fin n,
        (MvPolynomial.C (nullCoordinateCoefficient hn b k) :
          MvPolynomial (Fin ((r + 1) * n)) ℂ) *
            MvPolynomial.C (nullCoordinateCoefficient hn a k)) = 0 := by
    simp_rw [← map_mul]
    rw [← map_sum, sum_nullCoordinateCoefficient_mul hn b a, map_zero]
  rw [hnull, zero_mul]

def sourcePolarization {r m : ℕ} (i j : Fin (r + 1))
    (q : MvPolynomial (Fin (r + 1) × Fin m) ℂ) :
    MvPolynomial (Fin (r + 1) × Fin m) ℂ :=
  ∑ a : Fin m, MvPolynomial.X (i, a) * MvPolynomial.pderiv (j, a) q

theorem complexPolarization_nullSubstitution {r m n : ℕ}
    (hn : 2 * m ≤ n) (i j : Fin (r + 1))
    (q : MvPolynomial (Fin (r + 1) × Fin m) ℂ) :
    complexPolarization i j (nullSubstitution hn q) =
      nullSubstitution hn (sourcePolarization i j q) := by
  classical
  unfold complexPolarization sourcePolarization
  simp_rw [pderiv_nullSubstitution hn j, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [map_sum, map_mul, nullSubstitution_X]
  apply Finset.sum_congr rfl
  intro a _
  rw [nullRowLinearForm, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k _
  ring

theorem nullRowLinearForm_eq_even_add_I_odd {r m n : ℕ}
    (hn : 2 * m ≤ n) (i : Fin (r + 1)) (j : Fin m) :
    nullRowLinearForm hn i j =
      MvPolynomial.X (variableIndex i (nullEvenCoordinate hn j)) +
        MvPolynomial.C Complex.I *
          MvPolynomial.X (variableIndex i (nullOddCoordinate hn j)) := by
  classical
  unfold nullRowLinearForm
  have hsplit (k : Fin n) :
      MvPolynomial.C (nullCoordinateCoefficient hn j k) *
          MvPolynomial.X (variableIndex i k) =
        (if k = nullEvenCoordinate hn j then
          MvPolynomial.X (variableIndex i k) else 0) +
        (if k = nullOddCoordinate hn j then
          MvPolynomial.C Complex.I *
            MvPolynomial.X (variableIndex i k) else 0) := by
    by_cases he : k = nullEvenCoordinate hn j
    · subst k
      have hne := nullEvenCoordinate_ne_nullOddCoordinate hn j j
      simp [nullCoordinateCoefficient, hne]
    · by_cases ho : k = nullOddCoordinate hn j
      · subst k
        have hne := nullEvenCoordinate_ne_nullOddCoordinate hn j j
        simp [nullCoordinateCoefficient, Ne.symm hne]
      · simp [nullCoordinateCoefficient, he, ho]
  simp_rw [hsplit, Finset.sum_add_distrib, Fintype.sum_ite_eq']

def nullRetraction {r m n : ℕ} (hn : 2 * m ≤ n) :
    MvPolynomial (Fin ((r + 1) * n)) ℂ →ₐ[ℂ]
      MvPolynomial (Fin (r + 1) × Fin m) ℂ :=
  MvPolynomial.aeval fun z =>
    let ik := (finProdFinEquiv (m := r + 1) (n := n)).symm z
    ∑ a : Fin m,
      if ik.2 = nullEvenCoordinate hn a then
        MvPolynomial.X (ik.1, a) else 0

@[simp] theorem nullRetraction_X_variableIndex {r m n : ℕ}
    (hn : 2 * m ≤ n) (i : Fin (r + 1)) (k : Fin n) :
    nullRetraction hn (MvPolynomial.X (variableIndex i k)) =
      ∑ a : Fin m,
        if k = nullEvenCoordinate hn a then
          MvPolynomial.X (i, a) else 0 := by
  simp only [nullRetraction, MvPolynomial.aeval_X]
  change
    (∑ a : Fin m,
      if ((finProdFinEquiv (m := r + 1) (n := n)).symm
          ((finProdFinEquiv (m := r + 1) (n := n)) (i, k))).2 =
          nullEvenCoordinate hn a then
        MvPolynomial.X (R := ℂ)
          (((finProdFinEquiv (m := r + 1) (n := n)).symm
            ((finProdFinEquiv (m := r + 1) (n := n)) (i, k))).1, a)
      else 0) = _
  simp only [Equiv.symm_apply_apply]

@[simp] theorem nullRetraction_X_even {r m n : ℕ}
    (hn : 2 * m ≤ n) (i : Fin (r + 1)) (a : Fin m) :
    nullRetraction hn
        (MvPolynomial.X (variableIndex i (nullEvenCoordinate hn a))) =
      MvPolynomial.X (i, a) := by
  rw [nullRetraction_X_variableIndex]
  simp [nullEvenCoordinate_inj]

@[simp] theorem nullRetraction_X_odd {r m n : ℕ}
    (hn : 2 * m ≤ n) (i : Fin (r + 1)) (a : Fin m) :
    nullRetraction hn
        (MvPolynomial.X (variableIndex i (nullOddCoordinate hn a))) = 0 := by
  rw [nullRetraction_X_variableIndex]
  apply Finset.sum_eq_zero
  intro b _
  simp [Ne.symm (nullEvenCoordinate_ne_nullOddCoordinate hn b a)]

theorem nullRetraction_nullSubstitution {r m n : ℕ}
    (hn : 2 * m ≤ n)
    (q : MvPolynomial (Fin (r + 1) × Fin m) ℂ) :
    nullRetraction hn (nullSubstitution hn q) = q := by
  have hcomp :
      (nullRetraction hn).comp (nullSubstitution (r := r) hn) =
        AlgHom.id ℂ (MvPolynomial (Fin (r + 1) × Fin m) ℂ) := by
    apply MvPolynomial.algHom_ext
    intro z
    rcases z with ⟨i, a⟩
    change nullRetraction hn
      (nullSubstitution hn (MvPolynomial.X (i, a))) =
        MvPolynomial.X (i, a)
    rw [nullSubstitution_X, nullRowLinearForm_eq_even_add_I_odd,
      map_add, map_mul, nullRetraction_X_even, nullRetraction_X_odd]
    simp
  exact DFunLike.congr_fun hcomp q

theorem nullSubstitution_injective {r m n : ℕ}
    (hn : 2 * m ≤ n) :
    Function.Injective (nullSubstitution (r := r) hn) :=
  Function.LeftInverse.injective (nullRetraction_nullSubstitution hn)

namespace DeterminantVectors

def evenCoordinate {r n : ℕ} (h : 2 * (r + 1) ≤ n)
    (j : Fin (r + 1)) : Fin n :=
  ⟨2 * j.val, by have := j.isLt; omega⟩

def oddCoordinate {r n : ℕ} (h : 2 * (r + 1) ≤ n)
    (j : Fin (r + 1)) : Fin n :=
  ⟨2 * j.val + 1, by have := j.isLt; omega⟩

@[simp] theorem evenCoordinate_val {r n : ℕ}
    (h : 2 * (r + 1) ≤ n) (j : Fin (r + 1)) :
    (evenCoordinate h j).val = 2 * j.val := rfl

@[simp] theorem oddCoordinate_val {r n : ℕ}
    (h : 2 * (r + 1) ≤ n) (j : Fin (r + 1)) :
    (oddCoordinate h j).val = 2 * j.val + 1 := rfl

@[simp] theorem evenCoordinate_inj {r n : ℕ}
    (h : 2 * (r + 1) ≤ n) (i j : Fin (r + 1)) :
    evenCoordinate h i = evenCoordinate h j ↔ i = j := by
  constructor
  · intro heq
    apply Fin.ext
    have hv := congrArg Fin.val heq
    simp only [evenCoordinate_val] at hv
    omega
  · rintro rfl
    rfl

@[simp] theorem oddCoordinate_inj {r n : ℕ}
    (h : 2 * (r + 1) ≤ n) (i j : Fin (r + 1)) :
    oddCoordinate h i = oddCoordinate h j ↔ i = j := by
  constructor
  · intro heq
    apply Fin.ext
    have hv := congrArg Fin.val heq
    simp only [oddCoordinate_val] at hv
    omega
  · rintro rfl
    rfl

theorem evenCoordinate_ne_oddCoordinate {r n : ℕ}
    (h : 2 * (r + 1) ≤ n) (i j : Fin (r + 1)) :
    evenCoordinate h i ≠ oddCoordinate h j := by
  intro heq
  have hv := congrArg Fin.val heq
  simp only [evenCoordinate_val, oddCoordinate_val] at hv
  omega

@[simp] theorem variableIndex_eq_iff {r n : ℕ}
    (i j : Fin (r + 1)) (a b : Fin n) :
    variableIndex i a = variableIndex j b ↔ i = j ∧ a = b := by
  constructor
  · intro heq
    have hpair : (i, a) = (j, b) := variableIndex_injective heq
    exact ⟨congrArg Prod.fst hpair, congrArg Prod.snd hpair⟩
  · rintro ⟨rfl, rfl⟩
    rfl

def isotropicVariable {r n : ℕ} (h : 2 * (r + 1) ≤ n)
    (i j : Fin (r + 1)) : MvPolynomial (Fin ((r + 1) * n)) ℂ :=
  MvPolynomial.X (variableIndex i (evenCoordinate h j)) +
    MvPolynomial.C Complex.I *
      MvPolynomial.X (variableIndex i (oddCoordinate h j))

theorem isotropicVariable_isHomogeneous {r n : ℕ}
    (h : 2 * (r + 1) ≤ n) (i j : Fin (r + 1)) :
    (isotropicVariable h i j).IsHomogeneous 1 := by
  exact (MvPolynomial.isHomogeneous_X _ _).add
    ((MvPolynomial.isHomogeneous_X _ _).C_mul _)

def rowDerivation {r n : ℕ} (i j : Fin (r + 1)) :
    Derivation ℂ (MvPolynomial (Fin ((r + 1) * n)) ℂ)
      (MvPolynomial (Fin ((r + 1) * n)) ℂ) :=
  ∑ a : Fin n,
    (MvPolynomial.X (variableIndex i a) :
      MvPolynomial (Fin ((r + 1) * n)) ℂ) •
      (MvPolynomial.pderiv (variableIndex j a) :
        Derivation ℂ (MvPolynomial (Fin ((r + 1) * n)) ℂ)
          (MvPolynomial (Fin ((r + 1) * n)) ℂ))

@[simp] theorem rowDerivation_apply {r n : ℕ}
    (i j : Fin (r + 1))
    (p : MvPolynomial (Fin ((r + 1) * n)) ℂ) :
    rowDerivation i j p =
      ∑ a : Fin n, MvPolynomial.X (variableIndex i a) *
        MvPolynomial.pderiv (variableIndex j a) p := by
  change
    (Derivation.coeFnAddMonoidHom
      (∑ a : Fin n,
        (MvPolynomial.X (variableIndex i a) :
          MvPolynomial (Fin ((r + 1) * n)) ℂ) •
          (MvPolynomial.pderiv (variableIndex j a) :
            Derivation ℂ (MvPolynomial (Fin ((r + 1) * n)) ℂ)
              (MvPolynomial (Fin ((r + 1) * n)) ℂ)))) p = _
  rw [map_sum, Finset.sum_apply]
  rfl

theorem rowDerivation_isotropicVariable {r n : ℕ}
    (h : 2 * (r + 1) ≤ n)
    (i j a b : Fin (r + 1)) :
    rowDerivation i j (isotropicVariable h a b) =
      if j = a then isotropicVariable h i b else 0 := by
  classical
  rw [rowDerivation_apply]
  simp only [isotropicVariable, map_add, MvPolynomial.pderiv_C_mul,
    MvPolynomial.pderiv_X]
  by_cases hja : j = a
  · subst a
    simp only [Pi.single_apply, variableIndex_eq_iff, true_and,
      mul_add, Finset.sum_add_distrib]
    simp [mul_comm]
  · have hne (c : Fin n) (d : Fin n) :
        variableIndex a d ≠ variableIndex j c := by
      intro heq
      exact hja ((variableIndex_eq_iff a j d c).mp heq).1.symm
    simp [hja, hne]

theorem derivation_prod_eq_zero {σ α : Type*}
    (D : Derivation ℂ (MvPolynomial σ ℂ) (MvPolynomial σ ℂ))
    (s : Finset α) (f : α → MvPolynomial σ ℂ)
    (h : ∀ a ∈ s, D (f a) = 0) :
    D (∏ a ∈ s, f a) = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.prod_insert ha, D.leibniz,
        h a (Finset.mem_insert_self a s),
        ih (fun b hb => h b (Finset.mem_insert_of_mem hb))]
      simp

theorem derivation_prod_update {σ α : Type*} [DecidableEq α]
    (D : Derivation ℂ (MvPolynomial σ ℂ) (MvPolynomial σ ℂ))
    (s : Finset α) (f : α → MvPolynomial σ ℂ)
    (a : α) (ha : a ∈ s)
    (h : ∀ b ∈ s, b ≠ a → D (f b) = 0) :
    D (∏ b ∈ s, f b) =
      ∏ b ∈ s, if b = a then D (f a) else f b := by
  classical
  have herase :
      D (∏ b ∈ s.erase a, f b) = 0 := by
    apply derivation_prod_eq_zero
    intro b hb
    exact h b (Finset.mem_of_mem_erase hb)
      (Finset.ne_of_mem_erase hb)
  rw [← Finset.mul_prod_erase s f ha, D.leibniz, herase]
  simp only [smul_eq_mul, mul_zero, zero_mul, add_zero, zero_add]
  rw [← Finset.mul_prod_erase s
    (fun b => if b = a then D (f a) else f b) ha]
  simp only [if_true]
  rw [mul_comm]
  congr 1
  apply Finset.prod_congr rfl
  intro b hb
  simp [Finset.ne_of_mem_erase hb]

theorem derivation_det_singleRow {σ ι : Type*}
    [Fintype ι] [DecidableEq ι]
    (D : Derivation ℂ (MvPolynomial σ ℂ) (MvPolynomial σ ℂ))
    (A : Matrix ι ι (MvPolynomial σ ℂ)) (a : ι)
    (h : ∀ b c, b ≠ a → D (A b c) = 0) :
    D A.det = (A.updateRow a (fun c => D (A a c))).det := by
  classical
  rw [Matrix.det_apply', Matrix.det_apply', map_sum]
  apply Finset.sum_congr rfl
  intro π _
  rw [D.leibniz, D.map_intCast]
  simp only [smul_eq_mul, mul_zero, add_zero]
  congr 1
  rw [derivation_prod_update D Finset.univ
    (fun c => A (π c) c) (π.symm a) (Finset.mem_univ _)]
  · apply Finset.prod_congr rfl
    intro c _
    by_cases hc : π c = a
    · have hc' : c = π.symm a := by
        simpa using congrArg π.symm hc
      simp [Matrix.updateRow_apply, hc, hc']
    · have hc' : c ≠ π.symm a := by
        intro hc'
        apply hc
        simp [hc']
      simp [Matrix.updateRow_apply, hc, hc']
  · intro b _ hb
    apply h
    intro heq
    apply hb
    simpa using congrArg π.symm heq

theorem derivation_det_eq_zero {σ ι : Type*}
    [Fintype ι] [DecidableEq ι]
    (D : Derivation ℂ (MvPolynomial σ ℂ) (MvPolynomial σ ℂ))
    (A : Matrix ι ι (MvPolynomial σ ℂ))
    (h : ∀ a b, D (A a b) = 0) : D A.det = 0 := by
  classical
  rw [Matrix.det_apply', map_sum]
  apply Finset.sum_eq_zero
  intro π _
  rw [D.leibniz, D.map_intCast,
    derivation_prod_eq_zero D Finset.univ
      (fun c => A (π c) c) (fun c _ => h (π c) c)]
  simp

def minorIndex {r : ℕ} (k : Fin (r + 1))
    (i : Fin (k.val + 1)) : Fin (r + 1) :=
  ⟨i.val, by have := i.isLt; have := k.isLt; omega⟩

def leadingMinor {r n : ℕ} (h : 2 * (r + 1) ≤ n)
    (k : Fin (r + 1)) : MvPolynomial (Fin ((r + 1) * n)) ℂ :=
  Matrix.det (fun i j : Fin (k.val + 1) =>
    isotropicVariable h (minorIndex k i) (minorIndex k j))

theorem leadingMinor_isHomogeneous {r n : ℕ}
    (h : 2 * (r + 1) ≤ n) (k : Fin (r + 1)) :
    (leadingMinor h k).IsHomogeneous (k.val + 1) := by
  classical
  unfold leadingMinor
  -- PORT: at this pin the matrix written as a function matches the lemma only up to `Matrix`: `erw`
  erw [Matrix.det_apply']
  apply MvPolynomial.IsHomogeneous.sum
  intro π _
  have hprod :
      (∏ i : Fin (k.val + 1),
        isotropicVariable h (minorIndex k (π i)) (minorIndex k i))
          |>.IsHomogeneous (k.val + 1) := by
    convert MvPolynomial.IsHomogeneous.prod Finset.univ
      (fun i : Fin (k.val + 1) =>
        isotropicVariable h (minorIndex k (π i)) (minorIndex k i))
      (fun _ => 1)
      (fun i _ => isotropicVariable_isHomogeneous h
        (minorIndex k (π i)) (minorIndex k i)) using 1 <;> simp
  simpa using
    hprod.C_mul (((Equiv.Perm.sign π : ℤ) : ℂ))

theorem rowDerivation_leadingMinor_upper {r n : ℕ}
    (h : 2 * (r + 1) ≤ n)
    (i j : Fin (r + 1)) (hij : i < j) (k : Fin (r + 1)) :
    rowDerivation i j (leadingMinor h k) = 0 := by
  classical
  unfold leadingMinor
  by_cases hj : j.val ≤ k.val
  · let jj : Fin (k.val + 1) := ⟨j.val, by omega⟩
    let ii : Fin (k.val + 1) := ⟨i.val, by
      have hijv : i.val < j.val := hij
      omega⟩
    have hjj : minorIndex k jj = j := Fin.ext rfl
    have hii : minorIndex k ii = i := Fin.ext rfl
    rw [derivation_det_singleRow
      (rowDerivation (n := n) i j)
      (fun a b : Fin (k.val + 1) =>
        isotropicVariable h (minorIndex k a) (minorIndex k b)) jj]
    · have hrow :
          (fun b : Fin (k.val + 1) =>
            rowDerivation i j
              (isotropicVariable h (minorIndex k jj) (minorIndex k b))) =
          (fun b : Fin (k.val + 1) =>
            isotropicVariable h (minorIndex k ii) (minorIndex k b)) := by
        funext b
        rw [rowDerivation_isotropicVariable, hjj, hii, if_pos rfl]
      rw [hrow]
      apply Matrix.det_updateRow_eq_zero
      intro hbad
      have hvals := congrArg Fin.val hbad
      have hijv : i.val < j.val := hij
      change i.val = j.val at hvals
      omega
    · intro a b hab
      rw [rowDerivation_isotropicVariable]
      have hne : j ≠ minorIndex k a := by
        intro heq
        apply hab
        apply Fin.ext
        have hv := congrArg Fin.val heq
        change j.val = a.val at hv
        exact hv.symm
      simp [hne]
  · apply derivation_det_eq_zero
    intro a b
    rw [rowDerivation_isotropicVariable]
    have hne : j ≠ minorIndex k a := by
      intro heq
      have hv := congrArg Fin.val heq
      change j.val = a.val at hv
      have ha := a.isLt
      omega
    simp [hne]

theorem rowDerivation_leadingMinor_self {r n : ℕ}
    (h : 2 * (r + 1) ≤ n)
    (i : Fin (r + 1)) (k : Fin (r + 1)) :
    rowDerivation i i (leadingMinor h k) =
      if i ≤ k then leadingMinor h k else 0 := by
  classical
  unfold leadingMinor
  by_cases hi : i.val ≤ k.val
  · let ii : Fin (k.val + 1) := ⟨i.val, by omega⟩
    have hii : minorIndex k ii = i := Fin.ext rfl
    rw [if_pos (show i ≤ k from hi), derivation_det_singleRow
      (rowDerivation (n := n) i i)
      (fun a b : Fin (k.val + 1) =>
        isotropicVariable h (minorIndex k a) (minorIndex k b)) ii]
    · have hrow :
          (fun b : Fin (k.val + 1) =>
            rowDerivation i i
              (isotropicVariable h (minorIndex k ii) (minorIndex k b))) =
          (fun b : Fin (k.val + 1) =>
            isotropicVariable h (minorIndex k ii) (minorIndex k b)) := by
        funext b
        rw [rowDerivation_isotropicVariable, hii, if_pos rfl]
      -- PORT: at this pin the matrix written as a function matches the lemma only up to `Matrix`: `erw`
      erw [hrow, Matrix.updateRow_eq_self]
    · intro a b hab
      rw [rowDerivation_isotropicVariable]
      have hne : i ≠ minorIndex k a := by
        intro heq
        apply hab
        apply Fin.ext
        have hv := congrArg Fin.val heq
        change i.val = a.val at hv
        exact hv.symm
      simp [hne]
  · rw [if_neg (show ¬ i ≤ k from hi)]
    apply derivation_det_eq_zero
    intro a b
    rw [rowDerivation_isotropicVariable]
    have hne : i ≠ minorIndex k a := by
      intro heq
      have hv := congrArg Fin.val heq
      change i.val = a.val at hv
      have ha := a.isLt
      omega
    simp [hne]

theorem isotropicVariable_eq_nullRowLinearForm {r n : ℕ}
    (h : 2 * (r + 1) ≤ n) (i j : Fin (r + 1)) :
    isotropicVariable h i j = nullRowLinearForm h i j := by
  classical
  unfold nullRowLinearForm
  have heq : evenCoordinate h j = nullEvenCoordinate h j := rfl
  have hoq : oddCoordinate h j = nullOddCoordinate h j := rfl
  have hsplit (a : Fin n) :
      MvPolynomial.C (nullCoordinateCoefficient h j a) *
          MvPolynomial.X (variableIndex i a) =
        (if a = evenCoordinate h j then
          MvPolynomial.X (variableIndex i a) else 0) +
        (if a = oddCoordinate h j then
          MvPolynomial.C Complex.I *
            MvPolynomial.X (variableIndex i a) else 0) := by
    by_cases he : a = evenCoordinate h j
    · subst a
      have hne := evenCoordinate_ne_oddCoordinate h j j
      simp [nullCoordinateCoefficient, ← heq, ← hoq, hne]
    · by_cases ho : a = oddCoordinate h j
      · subst a
        have hne := evenCoordinate_ne_oddCoordinate h j j
        simp [nullCoordinateCoefficient, ← heq, ← hoq, Ne.symm hne]
      · simp [nullCoordinateCoefficient, ← heq, ← hoq, he, ho]
  simp_rw [hsplit, Finset.sum_add_distrib, Fintype.sum_ite_eq']
  rfl

def sourceLeadingMinor {r : ℕ} (k : Fin (r + 1)) :
    MvPolynomial (Fin (r + 1) × Fin (r + 1)) ℂ :=
  Matrix.det (fun i j : Fin (k.val + 1) =>
    MvPolynomial.X (minorIndex k i, minorIndex k j))

theorem nullSubstitution_sourceLeadingMinor {r n : ℕ}
    (h : 2 * (r + 1) ≤ n) (k : Fin (r + 1)) :
    nullSubstitution h (sourceLeadingMinor k) = leadingMinor h k := by
  unfold sourceLeadingMinor leadingMinor
  -- PORT: at this pin the matrix written as a function matches the lemma only up to `Matrix`: `erw`
  erw [(nullSubstitution h).map_det]
  congr 1
  funext i j
  change nullSubstitution h
    (MvPolynomial.X (minorIndex k i, minorIndex k j)) = _
  rw [nullSubstitution_X, ← isotropicVariable_eq_nullRowLinearForm]

def diagonalEvaluation {r n : ℕ} : Fin ((r + 1) * n) → ℂ :=
  fun a =>
    let z := (finProdFinEquiv (m := r + 1) (n := n)).symm a
    if z.2.val = 2 * z.1.val then 1 else 0

@[simp] theorem diagonalEvaluation_variableIndex {r n : ℕ}
    (i : Fin (r + 1)) (j : Fin n) :
    diagonalEvaluation (variableIndex i j) =
      if j.val = 2 * i.val then 1 else 0 := by
  simp [diagonalEvaluation, variableIndex]

theorem eval_isotropicVariable {r n : ℕ}
    (h : 2 * (r + 1) ≤ n) (i j : Fin (r + 1)) :
    MvPolynomial.eval diagonalEvaluation (isotropicVariable h i j) =
      if i = j then 1 else 0 := by
  simp only [isotropicVariable, map_add, map_mul, MvPolynomial.eval_X,
    MvPolynomial.eval_C, diagonalEvaluation_variableIndex,
    evenCoordinate_val, oddCoordinate_val]
  by_cases hij : i = j
  · subst j
    simp
  · have hv : i.val ≠ j.val := fun heq => hij (Fin.ext heq)
    have heven : 2 * j.val ≠ 2 * i.val := by omega
    have hodd : 2 * j.val + 1 ≠ 2 * i.val := by omega
    simp [hij, heven, hodd]

theorem eval_leadingMinor {r n : ℕ}
    (h : 2 * (r + 1) ≤ n) (k : Fin (r + 1)) :
    MvPolynomial.eval diagonalEvaluation (leadingMinor h k) = 1 := by
  unfold leadingMinor
  -- PORT: at this pin the matrix written as a function matches the lemma only up to `Matrix`: `erw`
  erw [(MvPolynomial.eval diagonalEvaluation).map_det]
  have hmatrix :
      (fun i j : Fin (k.val + 1) =>
        MvPolynomial.eval diagonalEvaluation
          (isotropicVariable h (minorIndex k i) (minorIndex k j))) =
        (1 : Matrix (Fin (k.val + 1)) (Fin (k.val + 1)) ℂ) := by
    ext i j
    rw [eval_isotropicVariable]
    simp [minorIndex, Fin.ext_iff, Matrix.one_apply]
  change
    Matrix.det (fun i j : Fin (k.val + 1) =>
      MvPolynomial.eval diagonalEvaluation
        (isotropicVariable h (minorIndex k i) (minorIndex k j))) = 1
  rw [hmatrix, Matrix.det_one]

def highestWeightPolynomial {r n : ℕ} (h : 2 * (r + 1) ≤ n)
    (e : Fin (r + 1) → ℕ) : MvPolynomial (Fin ((r + 1) * n)) ℂ :=
  ∏ k : Fin (r + 1), leadingMinor h k ^ e k

def sourceHighestWeightPolynomial {r : ℕ}
    (e : Fin (r + 1) → ℕ) :
    MvPolynomial (Fin (r + 1) × Fin (r + 1)) ℂ :=
  ∏ k : Fin (r + 1), sourceLeadingMinor k ^ e k

theorem nullSubstitution_sourceHighestWeightPolynomial {r n : ℕ}
    (h : 2 * (r + 1) ≤ n) (e : Fin (r + 1) → ℕ) :
    nullSubstitution h (sourceHighestWeightPolynomial e) =
      highestWeightPolynomial h e := by
  simp [sourceHighestWeightPolynomial, highestWeightPolynomial,
    nullSubstitution_sourceLeadingMinor]

theorem complexTraceOperator_highestWeightPolynomial {r n : ℕ}
    (h : 2 * (r + 1) ≤ n) (e : Fin (r + 1) → ℕ)
    (i j : Fin (r + 1)) :
    complexTraceOperator i j (highestWeightPolynomial h e) = 0 := by
  rw [← nullSubstitution_sourceHighestWeightPolynomial]
  exact complexTraceOperator_nullSubstitution h i j
    (sourceHighestWeightPolynomial e)

theorem rowDerivation_highestWeightPolynomial_upper {r n : ℕ}
    (h : 2 * (r + 1) ≤ n) (e : Fin (r + 1) → ℕ)
    (i j : Fin (r + 1)) (hij : i < j) :
    rowDerivation i j (highestWeightPolynomial h e) = 0 := by
  classical
  unfold highestWeightPolynomial
  apply derivation_prod_eq_zero
  intro k _
  rw [(rowDerivation i j).leibniz_pow,
    rowDerivation_leadingMinor_upper h i j hij k]
  simp

theorem highestWeightPolynomial_isHomogeneous_minorDegrees {r n : ℕ}
    (h : 2 * (r + 1) ≤ n) (e : Fin (r + 1) → ℕ) :
    (highestWeightPolynomial h e).IsHomogeneous
      (∑ k : Fin (r + 1), (k.val + 1) * e k) := by
  unfold highestWeightPolynomial
  apply MvPolynomial.IsHomogeneous.prod
  intro k _
  exact (leadingMinor_isHomogeneous h k).pow (e k)

theorem derivation_prod_eigen {σ α : Type*}
    (D : Derivation ℂ (MvPolynomial σ ℂ) (MvPolynomial σ ℂ))
    (s : Finset α) (f : α → MvPolynomial σ ℂ) (c : α → ℕ)
    (h : ∀ a ∈ s, D (f a) = (c a : ℂ) • f a) :
    D (∏ a ∈ s, f a) = (∑ a ∈ s, c a : ℂ) • ∏ a ∈ s, f a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha,
        D.leibniz, h a (Finset.mem_insert_self a s),
        ih (fun b hb => h b (Finset.mem_insert_of_mem hb))]
      simp only [Algebra.smul_def, map_add,
        Algebra.algebraMap_self_apply]
      ring

theorem eval_highestWeightPolynomial {r n : ℕ}
    (h : 2 * (r + 1) ≤ n) (e : Fin (r + 1) → ℕ) :
    MvPolynomial.eval diagonalEvaluation
      (highestWeightPolynomial h e) = 1 := by
  simp [highestWeightPolynomial, eval_leadingMinor]

theorem highestWeightPolynomial_ne_zero {r n : ℕ}
    (h : 2 * (r + 1) ≤ n) (e : Fin (r + 1) → ℕ) :
    highestWeightPolynomial h e ≠ 0 := by
  intro hz
  have := eval_highestWeightPolynomial h e
  simp [hz] at this

def determinantWeight {r : ℕ} (e : Fin (r + 1) → ℕ)
    (i : Fin (r + 1)) : ℕ :=
  ∑ k : Fin (r + 1), if i ≤ k then e k else 0

theorem sum_determinantWeight {r : ℕ}
    (e : Fin (r + 1) → ℕ) :
    (∑ i : Fin (r + 1), determinantWeight e i) =
      ∑ k : Fin (r + 1), (k.val + 1) * e k := by
  classical
  unfold determinantWeight
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  rw [← Finset.sum_filter]
  have hfilter :
      (Finset.univ.filter (fun i : Fin (r + 1) => i ≤ k)) =
        Finset.Iic k := by
    ext i
    simp
  rw [hfilter, Finset.sum_const, Fin.card_Iic]
  simp [nsmul_eq_mul]

theorem highestWeightPolynomial_isHomogeneous {r n : ℕ}
    (h : 2 * (r + 1) ≤ n) (e : Fin (r + 1) → ℕ) :
    (highestWeightPolynomial h e).IsHomogeneous
      (∑ i : Fin (r + 1), determinantWeight e i) := by
  rw [sum_determinantWeight]
  exact highestWeightPolynomial_isHomogeneous_minorDegrees h e

theorem rowDerivation_highestWeightPolynomial_self {r n : ℕ}
    (h : 2 * (r + 1) ≤ n) (e : Fin (r + 1) → ℕ)
    (i : Fin (r + 1)) :
    rowDerivation i i (highestWeightPolynomial h e) =
      (determinantWeight e i : ℂ) • highestWeightPolynomial h e := by
  classical
  unfold highestWeightPolynomial determinantWeight
  rw [Nat.cast_sum]
  apply derivation_prod_eigen (rowDerivation i i) Finset.univ
    (fun k : Fin (r + 1) => leadingMinor h k ^ e k)
    (fun k => if i ≤ k then e k else 0)
  intro k _
  rw [(rowDerivation i i).leibniz_pow,
    rowDerivation_leadingMinor_self]
  by_cases hik : i ≤ k
  · simp only [hik, if_true]
    cases he : e k with
    | zero => simp [he]
    | succ m =>
        simp [he, Algebra.smul_def, pow_succ, smul_eq_mul]
  · simp [hik]

theorem complexPolarization_eq_rowDerivation {r n : ℕ}
    (i j : Fin (r + 1))
    (p : MvPolynomial (Fin ((r + 1) * n)) ℂ) :
    complexPolarization i j p = rowDerivation i j p := by
  rw [rowDerivation_apply]
  rfl

theorem complexRowEuler_eq_rowDerivation {r n : ℕ}
    (i : Fin (r + 1))
    (p : MvPolynomial (Fin ((r + 1) * n)) ℂ) :
    complexRowEuler i p = rowDerivation i i p := by
  rw [rowDerivation_apply]
  rfl

def signatureExponent {r : ℕ}
    (lam : Fin (r + 1) → ℕ) : Fin (r + 1) → ℕ :=
  Fin.lastCases (lam (Fin.last r))
    (fun i : Fin r => lam i.castSucc - lam i.succ)

@[simp] theorem signatureExponent_last {r : ℕ}
    (lam : Fin (r + 1) → ℕ) :
    signatureExponent lam (Fin.last r) = lam (Fin.last r) := by
  simp [signatureExponent]

@[simp] theorem signatureExponent_castSucc {r : ℕ}
    (lam : Fin (r + 1) → ℕ) (i : Fin r) :
    signatureExponent lam i.castSucc =
      lam i.castSucc - lam i.succ := by
  simp [signatureExponent]

@[simp] theorem determinantWeight_last {r : ℕ}
    (e : Fin (r + 1) → ℕ) :
    determinantWeight e (Fin.last r) = e (Fin.last r) := by
  classical
  simp [determinantWeight, Fin.last_le_iff]

theorem determinantWeight_castSucc {r : ℕ}
    (e : Fin (r + 1) → ℕ) (i : Fin r) :
    determinantWeight e i.castSucc =
      e i.castSucc + determinantWeight e i.succ := by
  classical
  unfold determinantWeight
  have hsplit (k : Fin (r + 1)) :
      (if i.castSucc ≤ k then e k else 0) =
        (if k = i.castSucc then e k else 0) +
          (if i.succ ≤ k then e k else 0) := by
    by_cases hk : k = i.castSucc
    · subst k
      have hnot : ¬ i.succ ≤ i.castSucc :=
        not_le_of_gt Fin.castSucc_lt_succ
      simp [hnot]
    · have hvals : k.val ≠ i.val := by
        intro heq
        apply hk
        apply Fin.ext
        exact heq
      have hiff : i.castSucc ≤ k ↔ i.succ ≤ k := by
        change i.val ≤ k.val ↔ i.val + 1 ≤ k.val
        omega
      by_cases hs : i.succ ≤ k
      · have hc : i.castSucc ≤ k := hiff.mpr hs
        simp [hk, hs, hc]
      · have hc : ¬ i.castSucc ≤ k := fun hc => hs (hiff.mp hc)
        simp [hk, hs, hc]
  simp_rw [hsplit, Finset.sum_add_distrib, Fintype.sum_ite_eq']

theorem determinantWeight_signatureExponent {r : ℕ}
    (lam : Fin (r + 1) → ℕ) (hdom : Antitone lam) :
    determinantWeight (signatureExponent lam) = lam := by
  funext i
  induction i using Fin.reverseInduction with
  | last => simp
  | cast i ih =>
      rw [determinantWeight_castSucc,
        signatureExponent_castSucc, ih]
      apply Nat.sub_add_cancel
      exact hdom (Fin.castSucc_lt_succ.le)

def dominantHighestWeightWitness {r n : ℕ}
    (h : 2 * (r + 1) ≤ n)
    (lam : Fin (r + 1) → ℕ) (hdom : Antitone lam) :
    ComplexHighestWeightWitness (n := n) lam where
  polynomial := highestWeightPolynomial h (signatureExponent lam)
  nonzero := highestWeightPolynomial_ne_zero h (signatureExponent lam)
  homogeneous := by
    simpa only [determinantWeight_signatureExponent lam hdom] using
      highestWeightPolynomial_isHomogeneous h (signatureExponent lam)
  rowEuler i := by
    rw [complexRowEuler_eq_rowDerivation,
      rowDerivation_highestWeightPolynomial_self]
    have heq := congrFun
      (determinantWeight_signatureExponent lam hdom) i
    rw [heq]
    simp [Algebra.smul_def]
  traceFree i j :=
    complexTraceOperator_highestWeightPolynomial h (signatureExponent lam) i j
  highestWeight i j hij := by
    rw [complexPolarization_eq_rowDerivation]
    exact rowDerivation_highestWeightPolynomial_upper h
      (signatureExponent lam) i j hij

theorem exists_nonzero_harmonicYoung_of_antitone {r n : ℕ}
    (h : 2 * (r + 1) ≤ n)
    (lam : Fin (r + 1) → ℕ) (hdom : Antitone lam) :
    ∃ p : HarmonicYoungSpace (n := n) lam, p ≠ 0 :=
  exists_nonzero_harmonicYoung_of_complexWitness
    (dominantHighestWeightWitness h lam hdom)

theorem finrank_harmonicYoung_pos_of_antitone {r n : ℕ}
    (h : 2 * (r + 1) ≤ n)
    (lam : Fin (r + 1) → ℕ) (hdom : Antitone lam) :
    0 < Module.finrank ℝ (HarmonicYoungSpace (n := n) lam) :=
  finrank_harmonicYoung_pos_of_complexWitness
    (dominantHighestWeightWitness h lam hdom)

def conjugateIsotropicVariable {r n : ℕ}
    (h : 2 * (r + 1) ≤ n) (i j : Fin (r + 1)) :
    MvPolynomial (Fin ((r + 1) * n)) ℂ :=
  MvPolynomial.X (variableIndex i (evenCoordinate h j)) -
    MvPolynomial.C Complex.I *
      MvPolynomial.X (variableIndex i (oddCoordinate h j))

theorem pderiv_even_isotropicVariable {r n : ℕ}
    (h : 2 * (r + 1) ≤ n)
    (a p i j : Fin (r + 1)) :
    MvPolynomial.pderiv (variableIndex a (evenCoordinate h p))
        (isotropicVariable h i j) =
      if a = i ∧ p = j then 1 else 0 := by
  classical
  simp [isotropicVariable, MvPolynomial.pderiv_C_mul,
    Pi.single_apply, variableIndex_eq_iff, evenCoordinate_inj,
    evenCoordinate_ne_oddCoordinate, Ne.symm
      (evenCoordinate_ne_oddCoordinate h p j), eq_comm]

theorem pderiv_odd_isotropicVariable {r n : ℕ}
    (h : 2 * (r + 1) ≤ n)
    (a p i j : Fin (r + 1)) :
    MvPolynomial.pderiv (variableIndex a (oddCoordinate h p))
        (isotropicVariable h i j) =
      if a = i ∧ p = j then MvPolynomial.C Complex.I else 0 := by
  classical
  simp [isotropicVariable, MvPolynomial.pderiv_C_mul,
    Pi.single_apply, variableIndex_eq_iff, oddCoordinate_inj,
    evenCoordinate_ne_oddCoordinate,
    Ne.symm (evenCoordinate_ne_oddCoordinate h j p), eq_comm]

def ambientPositiveRoot {r n : ℕ}
    (h : 2 * (r + 1) ≤ n) (p q : Fin (r + 1)) :
    Derivation ℂ (MvPolynomial (Fin ((r + 1) * n)) ℂ)
      (MvPolynomial (Fin ((r + 1) * n)) ℂ) :=
  ∑ a : Fin (r + 1), (
    isotropicVariable h a p •
      ((MvPolynomial.pderiv (variableIndex a (evenCoordinate h q)) :
        Derivation ℂ (MvPolynomial (Fin ((r + 1) * n)) ℂ)
          (MvPolynomial (Fin ((r + 1) * n)) ℂ)) -
        (MvPolynomial.C Complex.I :
          MvPolynomial (Fin ((r + 1) * n)) ℂ) •
          MvPolynomial.pderiv (variableIndex a (oddCoordinate h q))) -
    conjugateIsotropicVariable h a q •
      ((MvPolynomial.pderiv (variableIndex a (evenCoordinate h p)) :
        Derivation ℂ (MvPolynomial (Fin ((r + 1) * n)) ℂ)
          (MvPolynomial (Fin ((r + 1) * n)) ℂ)) +
        (MvPolynomial.C Complex.I :
          MvPolynomial (Fin ((r + 1) * n)) ℂ) •
          MvPolynomial.pderiv (variableIndex a (oddCoordinate h p))))

theorem ambientPositiveRoot_apply {r n : ℕ}
    (h : 2 * (r + 1) ≤ n) (p q : Fin (r + 1))
    (f : MvPolynomial (Fin ((r + 1) * n)) ℂ) :
    ambientPositiveRoot h p q f =
      ∑ a : Fin (r + 1),
        (isotropicVariable h a p *
          (MvPolynomial.pderiv (variableIndex a (evenCoordinate h q)) f -
            MvPolynomial.C Complex.I *
              MvPolynomial.pderiv (variableIndex a (oddCoordinate h q)) f) -
          conjugateIsotropicVariable h a q *
          (MvPolynomial.pderiv (variableIndex a (evenCoordinate h p)) f +
            MvPolynomial.C Complex.I *
              MvPolynomial.pderiv (variableIndex a (oddCoordinate h p)) f)) := by
  classical
  change
    (Derivation.coeFnAddMonoidHom
      (∑ a : Fin (r + 1), (
        isotropicVariable h a p •
          ((MvPolynomial.pderiv (variableIndex a (evenCoordinate h q)) :
            Derivation ℂ (MvPolynomial (Fin ((r + 1) * n)) ℂ)
              (MvPolynomial (Fin ((r + 1) * n)) ℂ)) -
            (MvPolynomial.C Complex.I :
              MvPolynomial (Fin ((r + 1) * n)) ℂ) •
              MvPolynomial.pderiv (variableIndex a (oddCoordinate h q))) -
        conjugateIsotropicVariable h a q •
          ((MvPolynomial.pderiv (variableIndex a (evenCoordinate h p)) :
            Derivation ℂ (MvPolynomial (Fin ((r + 1) * n)) ℂ)
              (MvPolynomial (Fin ((r + 1) * n)) ℂ)) +
            (MvPolynomial.C Complex.I :
              MvPolynomial (Fin ((r + 1) * n)) ℂ) •
              MvPolynomial.pderiv (variableIndex a (oddCoordinate h p))))))
        f = _
  rw [map_sum, Finset.sum_apply]
  rfl

theorem ambientPositiveRoot_isotropicVariable {r n : ℕ}
    (h : 2 * (r + 1) ≤ n) (p q i j : Fin (r + 1)) :
    ambientPositiveRoot h p q (isotropicVariable h i j) =
      if q = j then (2 : ℂ) • isotropicVariable h i p else 0 := by
  classical
  rw [ambientPositiveRoot_apply]
  have hterm (a : Fin (r + 1)) :
      (isotropicVariable h a p *
          (MvPolynomial.pderiv (variableIndex a (evenCoordinate h q))
              (isotropicVariable h i j) -
            MvPolynomial.C Complex.I *
              MvPolynomial.pderiv (variableIndex a (oddCoordinate h q))
                (isotropicVariable h i j)) -
        conjugateIsotropicVariable h a q *
          (MvPolynomial.pderiv (variableIndex a (evenCoordinate h p))
              (isotropicVariable h i j) +
            MvPolynomial.C Complex.I *
              MvPolynomial.pderiv (variableIndex a (oddCoordinate h p))
                (isotropicVariable h i j))) =
        if a = i ∧ q = j then
          (2 : ℂ) • isotropicVariable h i p else 0 := by
    simp_rw [pderiv_even_isotropicVariable,
      pderiv_odd_isotropicVariable]
    by_cases ha : a = i
    · subst a
      by_cases hq : q = j
      · subst q
        by_cases hp : p = j
        · subst p
          simp [Algebra.smul_def, ← map_mul,
            Complex.I_mul_I]
          rw [map_ofNat (MvPolynomial.C :
            ℂ →+* MvPolynomial (Fin ((r + 1) * n)) ℂ) 2]
          ring
        · simp [hp, Algebra.smul_def, ← map_mul,
            Complex.I_mul_I]
          rw [map_ofNat (MvPolynomial.C :
            ℂ →+* MvPolynomial (Fin ((r + 1) * n)) ℂ) 2]
          ring
      · by_cases hp : p = j
        · subst p
          simp [hq, ← map_mul, Complex.I_mul_I]
        · simp [hq, hp]
    · simp [ha]
  simp_rw [hterm]
  by_cases hq : q = j <;> simp [hq]

theorem derivation_det_singleColumn {σ ι : Type*}
    [Fintype ι] [DecidableEq ι]
    (D : Derivation ℂ (MvPolynomial σ ℂ) (MvPolynomial σ ℂ))
    (A : Matrix ι ι (MvPolynomial σ ℂ)) (a : ι)
    (h : ∀ b c, c ≠ a → D (A b c) = 0) :
    D A.det = (A.updateCol a (fun b => D (A b a))).det := by
  rw [← Matrix.det_transpose A]
  rw [derivation_det_singleRow D A.transpose a]
  · rw [Matrix.updateRow_transpose, Matrix.det_transpose]
    congr 1
  · intro b c hb
    exact h c b hb

theorem ambientPositiveRoot_leadingMinor {r n : ℕ}
    (h : 2 * (r + 1) ≤ n)
    (p q : Fin (r + 1)) (hpq : p < q) (k : Fin (r + 1)) :
    ambientPositiveRoot h p q (leadingMinor h k) = 0 := by
  classical
  unfold leadingMinor
  by_cases hq : q.val ≤ k.val
  · let qq : Fin (k.val + 1) := ⟨q.val, by omega⟩
    let pp : Fin (k.val + 1) := ⟨p.val, by
      have hpqv : p.val < q.val := hpq
      omega⟩
    have hqq : minorIndex k qq = q := Fin.ext rfl
    have hpp : minorIndex k pp = p := Fin.ext rfl
    rw [derivation_det_singleColumn
      (ambientPositiveRoot h p q)
      (fun a b : Fin (k.val + 1) =>
        isotropicVariable h (minorIndex k a) (minorIndex k b)) qq]
    · have hcol :
          (fun a : Fin (k.val + 1) =>
            ambientPositiveRoot h p q
              (isotropicVariable h (minorIndex k a) (minorIndex k qq))) =
          (MvPolynomial.C (2 : ℂ) :
            MvPolynomial (Fin ((r + 1) * n)) ℂ) •
              (fun a : Fin (k.val + 1) =>
                isotropicVariable h (minorIndex k a) (minorIndex k pp)) := by
        funext a
        rw [ambientPositiveRoot_isotropicVariable, hqq,
          if_pos rfl, hpp]
        simp [Pi.smul_apply, Algebra.smul_def, smul_eq_mul]
      -- PORT: at this pin the matrix written as a function matches the lemma only up to `Matrix`: `erw`
      erw [hcol, Matrix.det_updateCol_smul,
        Matrix.det_updateCol_eq_zero]
      · simp
      · intro hbad
        have hvals := congrArg Fin.val hbad
        have hpqv : p.val < q.val := hpq
        change p.val = q.val at hvals
        omega
    · intro a b hb
      rw [ambientPositiveRoot_isotropicVariable]
      have hne : q ≠ minorIndex k b := by
        intro heq
        apply hb
        apply Fin.ext
        have hv := congrArg Fin.val heq
        change q.val = b.val at hv
        exact hv.symm
      simp [hne]
  · apply derivation_det_eq_zero
    intro a b
    rw [ambientPositiveRoot_isotropicVariable]
    have hne : q ≠ minorIndex k b := by
      intro heq
      have hv := congrArg Fin.val heq
      change q.val = b.val at hv
      have hb := b.isLt
      omega
    simp [hne]

theorem ambientPositiveRoot_highestWeightPolynomial {r n : ℕ}
    (h : 2 * (r + 1) ≤ n) (e : Fin (r + 1) → ℕ)
    (p q : Fin (r + 1)) (hpq : p < q) :
    ambientPositiveRoot h p q (highestWeightPolynomial h e) = 0 := by
  classical
  unfold highestWeightPolynomial
  apply derivation_prod_eq_zero
  intro k _
  rw [(ambientPositiveRoot h p q).leibniz_pow,
    ambientPositiveRoot_leadingMinor h p q hpq k]
  simp

theorem ambientPositiveRoot_dominantHighestWeightWitness {r n : ℕ}
    (h : 2 * (r + 1) ≤ n)
    (lam : Fin (r + 1) → ℕ) (hdom : Antitone lam)
    (p q : Fin (r + 1)) (hpq : p < q) :
    ambientPositiveRoot h p q
        (dominantHighestWeightWitness h lam hdom).polynomial = 0 := by
  exact ambientPositiveRoot_highestWeightPolynomial h
    (signatureExponent lam) p q hpq

def antiholomorphicDerivative {r n : ℕ}
    (h : 2 * (r + 1) ≤ n) (a p : Fin (r + 1)) :
    Derivation ℂ (MvPolynomial (Fin ((r + 1) * n)) ℂ)
      (MvPolynomial (Fin ((r + 1) * n)) ℂ) :=
  (MvPolynomial.pderiv (variableIndex a (evenCoordinate h p)) :
    Derivation ℂ (MvPolynomial (Fin ((r + 1) * n)) ℂ)
      (MvPolynomial (Fin ((r + 1) * n)) ℂ)) +
    (MvPolynomial.C Complex.I :
      MvPolynomial (Fin ((r + 1) * n)) ℂ) •
      MvPolynomial.pderiv (variableIndex a (oddCoordinate h p))

@[simp] theorem antiholomorphicDerivative_isotropicVariable {r n : ℕ}
    (h : 2 * (r + 1) ≤ n) (a p i j : Fin (r + 1)) :
    antiholomorphicDerivative h a p (isotropicVariable h i j) = 0 := by
  change
    MvPolynomial.pderiv (variableIndex a (evenCoordinate h p))
        (isotropicVariable h i j) +
      MvPolynomial.C Complex.I *
        MvPolynomial.pderiv (variableIndex a (oddCoordinate h p))
          (isotropicVariable h i j) = 0
  rw [pderiv_even_isotropicVariable,
    pderiv_odd_isotropicVariable]
  by_cases hij : a = i ∧ p = j
  · simp [hij, ← map_mul, Complex.I_mul_I]
  · simp [hij]

def ambientSumPositiveRoot {r n : ℕ}
    (h : 2 * (r + 1) ≤ n) (p q : Fin (r + 1)) :
    Derivation ℂ (MvPolynomial (Fin ((r + 1) * n)) ℂ)
      (MvPolynomial (Fin ((r + 1) * n)) ℂ) :=
  ∑ a : Fin (r + 1),
    (isotropicVariable h a p • antiholomorphicDerivative h a q -
      isotropicVariable h a q • antiholomorphicDerivative h a p)

theorem ambientSumPositiveRoot_isotropicVariable {r n : ℕ}
    (h : 2 * (r + 1) ≤ n) (p q i j : Fin (r + 1)) :
    ambientSumPositiveRoot h p q (isotropicVariable h i j) = 0 := by
  classical
  change
    (Derivation.coeFnAddMonoidHom
      (∑ a : Fin (r + 1),
        (isotropicVariable h a p • antiholomorphicDerivative h a q -
          isotropicVariable h a q • antiholomorphicDerivative h a p)))
        (isotropicVariable h i j) = 0
  rw [map_sum, Finset.sum_apply]
  apply Finset.sum_eq_zero
  intro a _
  change
    isotropicVariable h a p *
        antiholomorphicDerivative h a q (isotropicVariable h i j) -
      isotropicVariable h a q *
        antiholomorphicDerivative h a p (isotropicVariable h i j) = 0
  simp

theorem ambientSumPositiveRoot_leadingMinor {r n : ℕ}
    (h : 2 * (r + 1) ≤ n) (p q k : Fin (r + 1)) :
    ambientSumPositiveRoot h p q (leadingMinor h k) = 0 := by
  unfold leadingMinor
  apply derivation_det_eq_zero
  intro a b
  exact ambientSumPositiveRoot_isotropicVariable h p q
    (minorIndex k a) (minorIndex k b)

theorem ambientSumPositiveRoot_highestWeightPolynomial {r n : ℕ}
    (h : 2 * (r + 1) ≤ n) (e : Fin (r + 1) → ℕ)
    (p q : Fin (r + 1)) :
    ambientSumPositiveRoot h p q (highestWeightPolynomial h e) = 0 := by
  classical
  unfold highestWeightPolynomial
  apply derivation_prod_eq_zero
  intro k _
  rw [(ambientSumPositiveRoot h p q).leibniz_pow,
    ambientSumPositiveRoot_leadingMinor h p q k]
  simp

theorem ambientSumPositiveRoot_dominantHighestWeightWitness {r n : ℕ}
    (h : 2 * (r + 1) ≤ n)
    (lam : Fin (r + 1) → ℕ) (hdom : Antitone lam)
    (p q : Fin (r + 1)) :
    ambientSumPositiveRoot h p q
        (dominantHighestWeightWitness h lam hdom).polynomial = 0 :=
  ambientSumPositiveRoot_highestWeightPolynomial h
    (signatureExponent lam) p q

theorem pderiv_outside_isotropicVariable {r n : ℕ}
    (h : 2 * (r + 1) ≤ n)
    (a i j : Fin (r + 1)) (t : Fin n)
    (ht : 2 * (r + 1) ≤ t.val) :
    MvPolynomial.pderiv (variableIndex a t)
        (isotropicVariable h i j) = 0 := by
  classical
  have he : evenCoordinate h j ≠ t := by
    intro he
    have hv := congrArg Fin.val he
    have hj := j.isLt
    simp only [evenCoordinate_val] at hv
    omega
  have ho : oddCoordinate h j ≠ t := by
    intro ho
    have hv := congrArg Fin.val ho
    have hj := j.isLt
    simp only [oddCoordinate_val] at hv
    omega
  simp [isotropicVariable, variableIndex_eq_iff, he, ho]

def ambientShortPositiveRoot {r n : ℕ}
    (h : 2 * (r + 1) ≤ n)
    (p : Fin (r + 1)) (t : Fin n) :
    Derivation ℂ (MvPolynomial (Fin ((r + 1) * n)) ℂ)
      (MvPolynomial (Fin ((r + 1) * n)) ℂ) :=
  ∑ a : Fin (r + 1),
    (isotropicVariable h a p •
      (MvPolynomial.pderiv (variableIndex a t) :
        Derivation ℂ (MvPolynomial (Fin ((r + 1) * n)) ℂ)
          (MvPolynomial (Fin ((r + 1) * n)) ℂ)) -
      (MvPolynomial.X (variableIndex a t) :
        MvPolynomial (Fin ((r + 1) * n)) ℂ) •
        antiholomorphicDerivative h a p)

theorem ambientShortPositiveRoot_isotropicVariable {r n : ℕ}
    (h : 2 * (r + 1) ≤ n)
    (p i j : Fin (r + 1)) (t : Fin n)
    (ht : 2 * (r + 1) ≤ t.val) :
    ambientShortPositiveRoot h p t (isotropicVariable h i j) = 0 := by
  classical
  change
    (Derivation.coeFnAddMonoidHom
      (∑ a : Fin (r + 1),
        (isotropicVariable h a p •
          (MvPolynomial.pderiv (variableIndex a t) :
            Derivation ℂ (MvPolynomial (Fin ((r + 1) * n)) ℂ)
              (MvPolynomial (Fin ((r + 1) * n)) ℂ)) -
          (MvPolynomial.X (variableIndex a t) :
            MvPolynomial (Fin ((r + 1) * n)) ℂ) •
            antiholomorphicDerivative h a p)))
        (isotropicVariable h i j) = 0
  rw [map_sum, Finset.sum_apply]
  apply Finset.sum_eq_zero
  intro a _
  change
    isotropicVariable h a p *
      MvPolynomial.pderiv (variableIndex a t)
        (isotropicVariable h i j) -
      MvPolynomial.X (variableIndex a t) *
        antiholomorphicDerivative h a p
          (isotropicVariable h i j) = 0
  rw [pderiv_outside_isotropicVariable h a i j t ht,
    antiholomorphicDerivative_isotropicVariable]
  simp

theorem ambientShortPositiveRoot_leadingMinor {r n : ℕ}
    (h : 2 * (r + 1) ≤ n)
    (p k : Fin (r + 1)) (t : Fin n)
    (ht : 2 * (r + 1) ≤ t.val) :
    ambientShortPositiveRoot h p t (leadingMinor h k) = 0 := by
  unfold leadingMinor
  apply derivation_det_eq_zero
  intro a b
  exact ambientShortPositiveRoot_isotropicVariable h p
    (minorIndex k a) (minorIndex k b) t ht

theorem ambientShortPositiveRoot_highestWeightPolynomial {r n : ℕ}
    (h : 2 * (r + 1) ≤ n) (e : Fin (r + 1) → ℕ)
    (p : Fin (r + 1)) (t : Fin n)
    (ht : 2 * (r + 1) ≤ t.val) :
    ambientShortPositiveRoot h p t (highestWeightPolynomial h e) = 0 := by
  classical
  unfold highestWeightPolynomial
  apply derivation_prod_eq_zero
  intro k _
  rw [(ambientShortPositiveRoot h p t).leibniz_pow,
    ambientShortPositiveRoot_leadingMinor h p k t ht]
  simp

theorem ambientShortPositiveRoot_dominantHighestWeightWitness {r n : ℕ}
    (h : 2 * (r + 1) ≤ n)
    (lam : Fin (r + 1) → ℕ) (hdom : Antitone lam)
    (p : Fin (r + 1)) (t : Fin n)
    (ht : 2 * (r + 1) ≤ t.val) :
    ambientShortPositiveRoot h p t
        (dominantHighestWeightWitness h lam hdom).polynomial = 0 :=
  ambientShortPositiveRoot_highestWeightPolynomial h
    (signatureExponent lam) p t ht

def ambientCartan {r n : ℕ}
    (h : 2 * (r + 1) ≤ n) (p : Fin (r + 1)) :
    Derivation ℂ (MvPolynomial (Fin ((r + 1) * n)) ℂ)
      (MvPolynomial (Fin ((r + 1) * n)) ℂ) :=
  ambientPositiveRoot h p p

theorem ambientCartan_isotropicVariable {r n : ℕ}
    (h : 2 * (r + 1) ≤ n) (p i j : Fin (r + 1)) :
    ambientCartan h p (isotropicVariable h i j) =
      if p = j then (2 : ℂ) • isotropicVariable h i p else 0 :=
  ambientPositiveRoot_isotropicVariable h p p i j

theorem ambientCartan_leadingMinor {r n : ℕ}
    (h : 2 * (r + 1) ≤ n)
    (p k : Fin (r + 1)) :
    ambientCartan h p (leadingMinor h k) =
      if p ≤ k then (2 : ℂ) • leadingMinor h k else 0 := by
  classical
  unfold leadingMinor
  by_cases hp : p.val ≤ k.val
  · let pp : Fin (k.val + 1) := ⟨p.val, by omega⟩
    have hpp : minorIndex k pp = p := Fin.ext rfl
    rw [if_pos (show p ≤ k from hp), derivation_det_singleColumn
      (ambientCartan h p)
      (fun a b : Fin (k.val + 1) =>
        isotropicVariable h (minorIndex k a) (minorIndex k b)) pp]
    · have hcol :
          (fun a : Fin (k.val + 1) =>
            ambientCartan h p
              (isotropicVariable h (minorIndex k a) (minorIndex k pp))) =
          (MvPolynomial.C (2 : ℂ) :
            MvPolynomial (Fin ((r + 1) * n)) ℂ) •
              (fun a : Fin (k.val + 1) =>
                isotropicVariable h (minorIndex k a) (minorIndex k pp)) := by
        funext a
        rw [ambientCartan_isotropicVariable, hpp, if_pos rfl]
        simp [Pi.smul_apply, Algebra.smul_def, smul_eq_mul]
      -- PORT: at this pin the matrix written as a function matches the lemma only up to `Matrix`: `erw`
      erw [hcol, Matrix.det_updateCol_smul, Matrix.updateCol_eq_self]
      simp only [Algebra.smul_def, MvPolynomial.algebraMap_eq]
    · intro a b hb
      rw [ambientCartan_isotropicVariable]
      have hne : p ≠ minorIndex k b := by
        intro heq
        apply hb
        apply Fin.ext
        have hv := congrArg Fin.val heq
        change p.val = b.val at hv
        exact hv.symm
      simp [hne]
  · rw [if_neg (show ¬ p ≤ k from hp)]
    apply derivation_det_eq_zero
    intro a b
    rw [ambientCartan_isotropicVariable]
    have hne : p ≠ minorIndex k b := by
      intro heq
      have hv := congrArg Fin.val heq
      change p.val = b.val at hv
      have hb := b.isLt
      omega
    simp [hne]

theorem ambientCartan_highestWeightPolynomial {r n : ℕ}
    (h : 2 * (r + 1) ≤ n) (e : Fin (r + 1) → ℕ)
    (p : Fin (r + 1)) :
    ambientCartan h p (highestWeightPolynomial h e) =
      ((2 * determinantWeight e p : ℕ) : ℂ) •
        highestWeightPolynomial h e := by
  classical
  have hsum :
      (∑ k : Fin (r + 1), if p ≤ k then 2 * e k else 0) =
        2 * determinantWeight e p := by
    unfold determinantWeight
    calc
      (∑ k : Fin (r + 1), if p ≤ k then 2 * e k else 0) =
          ∑ k : Fin (r + 1), 2 * (if p ≤ k then e k else 0) := by
            apply Finset.sum_congr rfl
            intro k _
            split_ifs <;> simp
      _ = 2 * ∑ k : Fin (r + 1), if p ≤ k then e k else 0 := by
        rw [Finset.mul_sum]
  unfold highestWeightPolynomial
  rw [← hsum, Nat.cast_sum]
  apply derivation_prod_eigen (ambientCartan h p)
    Finset.univ
    (fun k : Fin (r + 1) => leadingMinor h k ^ e k)
    (fun k => if p ≤ k then 2 * e k else 0)
  intro k _
  rw [(ambientCartan h p).leibniz_pow,
    ambientCartan_leadingMinor]
  by_cases hpk : p ≤ k
  · simp only [hpk, if_true]
    cases he : e k with
    | zero => simp
    | succ m =>
        simp [Algebra.smul_def, pow_succ, smul_eq_mul]
        ring
  · simp [hpk]

theorem ambientCartan_dominantHighestWeightWitness {r n : ℕ}
    (h : 2 * (r + 1) ≤ n)
    (lam : Fin (r + 1) → ℕ) (hdom : Antitone lam)
    (p : Fin (r + 1)) :
    ambientCartan h p (dominantHighestWeightWitness h lam hdom).polynomial =
      ((2 * lam p : ℕ) : ℂ) •
        (dominantHighestWeightWitness h lam hdom).polynomial := by
  change
    ambientCartan h p (highestWeightPolynomial h (signatureExponent lam)) =
      ((2 * lam p : ℕ) : ℂ) •
        highestWeightPolynomial h (signatureExponent lam)
  rw [ambientCartan_highestWeightPolynomial,
    congrFun (determinantWeight_signatureExponent lam hdom) p]

end DeterminantVectors

end

end HigherHarmonicYoung

noncomputable section

open scoped BigOperators

namespace HigherChannel

def FiniteInterlacing {r : ℕ} (n : ℕ)
    (lam : Fin (r + 1) → ℕ) (mu : Fin r → ℕ) : Prop :=
  2 * r + 4 ≤ n ∧
    ∀ m : Fin r, mu m ≤ lam m.castSucc ∧ lam m.succ ≤ mu m

def ambientShift {r : ℕ} (n : ℕ) (lam : Fin (r + 1) → ℕ)
    (ℓ : Fin (r + 1)) : ℝ :=
  (lam ℓ : ℝ) + (n : ℝ) / 2 - ((ℓ.val : ℝ) + 1)

def stabilizerShift {r : ℕ} (n : ℕ) (mu : Fin r → ℕ)
    (m : Fin r) : ℝ :=
  (mu m : ℝ) + ((n : ℝ) - 1) / 2 - ((m.val : ℝ) + 1)

def wallShift (n r : ℕ) : ℝ :=
  (n : ℝ) / 2 - (r : ℝ) - 1

theorem FiniteInterlacing.wallShift_pos {r n : ℕ}
    {lam : Fin (r + 1) → ℕ} {mu : Fin r → ℕ}
    (h : FiniteInterlacing n lam mu) : 0 < wallShift n r := by
  have hn : (2 * r + 4 : ℝ) ≤ n := by exact_mod_cast h.1
  unfold wallShift
  linarith

theorem FiniteInterlacing.one_le_wallShift {r n : ℕ}
    {lam : Fin (r + 1) → ℕ} {mu : Fin r → ℕ}
    (h : FiniteInterlacing n lam mu) : 1 ≤ wallShift n r := by
  have hn : (2 * r + 4 : ℝ) ≤ n := by exact_mod_cast h.1
  unfold wallShift
  linarith

theorem FiniteInterlacing.ambientShift_succ_add_one_le {r n : ℕ}
    {lam : Fin (r + 1) → ℕ} {mu : Fin r → ℕ}
    (h : FiniteInterlacing n lam mu) (m : Fin r) :
    ambientShift n lam m.succ + 1 ≤ ambientShift n lam m.castSucc := by
  have hweight : lam m.succ ≤ lam m.castSucc := (h.2 m).2.trans (h.2 m).1
  have hweight' : (lam m.succ : ℝ) ≤ lam m.castSucc := by exact_mod_cast hweight
  unfold ambientShift
  simp only [Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]
  linarith

theorem FiniteInterlacing.ambientShift_strictAnti {r n : ℕ}
    {lam : Fin (r + 1) → ℕ} {mu : Fin r → ℕ}
    (h : FiniteInterlacing n lam mu) :
    StrictAnti (ambientShift n lam) := by
  apply Fin.strictAnti_iff_succ_lt.mpr
  intro m
  linarith [h.ambientShift_succ_add_one_le m]

theorem ambientShift_last {r n : ℕ} (lam : Fin (r + 1) → ℕ) :
    ambientShift n lam (Fin.last r) =
      (lam (Fin.last r) : ℝ) + wallShift n r := by
  simp [ambientShift, wallShift]
  ring

theorem FiniteInterlacing.ambientShift_pos {r n : ℕ}
    {lam : Fin (r + 1) → ℕ} {mu : Fin r → ℕ}
    (h : FiniteInterlacing n lam mu) (ℓ : Fin (r + 1)) :
    0 < ambientShift n lam ℓ := by
  have hlast : 0 < ambientShift n lam (Fin.last r) := by
    rw [ambientShift_last]
    exact add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) h.wallShift_pos
  exact hlast.trans_le
    (h.ambientShift_strictAnti.antitone ℓ.le_last)

theorem FiniteInterlacing.wallShift_le_ambientShift {r n : ℕ}
    {lam : Fin (r + 1) → ℕ} {mu : Fin r → ℕ}
    (h : FiniteInterlacing n lam mu) (ℓ : Fin (r + 1)) :
    wallShift n r ≤ ambientShift n lam ℓ := by
  have hlast : wallShift n r ≤ ambientShift n lam (Fin.last r) := by
    rw [ambientShift_last]
    exact le_add_of_nonneg_left (Nat.cast_nonneg _)
  exact hlast.trans (h.ambientShift_strictAnti.antitone ℓ.le_last)

theorem FiniteInterlacing.ambientShift_castSucc_ge {r n : ℕ}
    {lam : Fin (r + 1) → ℕ} {mu : Fin r → ℕ}
    (h : FiniteInterlacing n lam mu) (m : Fin r) :
    stabilizerShift n mu m + 1 / 2 ≤
      ambientShift n lam m.castSucc := by
  have hweight : (mu m : ℝ) ≤ lam m.castSucc := by exact_mod_cast (h.2 m).1
  unfold ambientShift stabilizerShift
  simp only [Fin.val_castSucc]
  linarith

theorem FiniteInterlacing.stabilizerShift_ge_succ {r n : ℕ}
    {lam : Fin (r + 1) → ℕ} {mu : Fin r → ℕ}
    (h : FiniteInterlacing n lam mu) (m : Fin r) :
    ambientShift n lam m.succ + 1 / 2 ≤ stabilizerShift n mu m := by
  have hweight : (lam m.succ : ℝ) ≤ mu m := by exact_mod_cast (h.2 m).2
  unfold ambientShift stabilizerShift
  simp only [Fin.val_succ, Nat.cast_add, Nat.cast_one]
  linarith

theorem FiniteInterlacing.stabilizerShift_pos {r n : ℕ}
    {lam : Fin (r + 1) → ℕ} {mu : Fin r → ℕ}
    (h : FiniteInterlacing n lam mu) (m : Fin r) :
    0 < stabilizerShift n mu m := by
  have ha := h.ambientShift_pos m.succ
  linarith [h.stabilizerShift_ge_succ m]

def activeDenominator {r : ℕ}
    (L : Fin (r + 1) → ℝ) (ℓ : Fin (r + 1)) : ℝ :=
  2 * L ℓ * ∏ q : Fin r,
    (L ℓ ^ 2 - L (ℓ.succAbove q) ^ 2)

def plusProbability {r : ℕ} (n : ℕ)
    (lam : Fin (r + 1) → ℕ) (mu : Fin r → ℕ)
    (ℓ : Fin (r + 1)) : ℝ :=
  ((ambientShift n lam ℓ + wallShift n r) *
    ∏ m : Fin r,
      ((ambientShift n lam ℓ + 1 / 2) ^ 2 -
        stabilizerShift n mu m ^ 2)) /
      activeDenominator (ambientShift n lam) ℓ

def minusProbability {r : ℕ} (n : ℕ)
    (lam : Fin (r + 1) → ℕ) (mu : Fin r → ℕ)
    (ℓ : Fin (r + 1)) : ℝ :=
  ((ambientShift n lam ℓ - wallShift n r) *
    ∏ m : Fin r,
      ((ambientShift n lam ℓ - 1 / 2) ^ 2 -
        stabilizerShift n mu m ^ 2)) /
      activeDenominator (ambientShift n lam) ℓ

theorem FiniteInterlacing.activeDenominator_ne_zero {r n : ℕ}
    {lam : Fin (r + 1) → ℕ} {mu : Fin r → ℕ}
    (h : FiniteInterlacing n lam mu) (ℓ : Fin (r + 1)) :
    activeDenominator (ambientShift n lam) ℓ ≠ 0 := by
  unfold activeDenominator
  apply mul_ne_zero
  · exact mul_ne_zero (by norm_num) (h.ambientShift_pos ℓ).ne'
  · apply Finset.prod_ne_zero_iff.mpr
    intro q _
    apply sub_ne_zero.mpr
    intro heq
    have hpos := h.ambientShift_pos ℓ
    have hpos' := h.ambientShift_pos (ℓ.succAbove q)
    have hsame : ambientShift n lam ℓ =
        ambientShift n lam (ℓ.succAbove q) := by nlinarith
    exact (Fin.ne_succAbove ℓ q)
      (h.ambientShift_strictAnti.injective hsame)

theorem FiniteInterlacing.plusFactor_nonneg {r n : ℕ}
    {lam : Fin (r + 1) → ℕ} {mu : Fin r → ℕ}
    (h : FiniteInterlacing n lam mu)
    (ℓ : Fin (r + 1)) (m : Fin r) :
    0 ≤ ((ambientShift n lam ℓ + 1 / 2) ^ 2 -
        stabilizerShift n mu m ^ 2) /
      (ambientShift n lam ℓ ^ 2 -
        ambientShift n lam (ℓ.succAbove m) ^ 2) := by
  by_cases hm : m.castSucc < ℓ
  · rw [Fin.succAbove_of_castSucc_lt ℓ m hm]
    have hindex : m.succ ≤ ℓ := Fin.castSucc_lt_iff_succ_le.mp hm
    have hL : ambientShift n lam ℓ ≤ ambientShift n lam m.succ :=
      h.ambientShift_strictAnti.antitone hindex
    have hupper : ambientShift n lam ℓ + 1 / 2 ≤ stabilizerShift n mu m := by
      linarith [h.stabilizerShift_ge_succ m]
    have hnonneg : 0 ≤ ambientShift n lam ℓ + 1 / 2 := by
      linarith [h.ambientShift_pos ℓ]
    have hnum :
        (ambientShift n lam ℓ + 1 / 2) ^ 2 -
          stabilizerShift n mu m ^ 2 ≤ 0 := by
      linarith [(sq_le_sq₀ hnonneg (h.stabilizerShift_pos m).le).2 hupper]
    have hlt : ambientShift n lam ℓ < ambientShift n lam m.castSucc :=
      h.ambientShift_strictAnti hm
    have hden : ambientShift n lam ℓ ^ 2 -
        ambientShift n lam m.castSucc ^ 2 < 0 := by
      nlinarith [h.ambientShift_pos ℓ, h.ambientShift_pos m.castSucc]
    exact div_nonneg_of_nonpos hnum hden.le
  · have hm' : ℓ ≤ m.castSucc := le_of_not_gt hm
    rw [Fin.succAbove_of_le_castSucc ℓ m hm']
    have hL : ambientShift n lam m.castSucc ≤ ambientShift n lam ℓ :=
      h.ambientShift_strictAnti.antitone hm'
    have hlower : stabilizerShift n mu m ≤ ambientShift n lam ℓ + 1 / 2 := by
      linarith [h.ambientShift_castSucc_ge m]
    have hnum : 0 ≤
        (ambientShift n lam ℓ + 1 / 2) ^ 2 -
          stabilizerShift n mu m ^ 2 := by
      have hnonneg : 0 ≤ ambientShift n lam ℓ + 1 / 2 := by
        linarith [h.ambientShift_pos ℓ]
      linarith [(sq_le_sq₀ (h.stabilizerShift_pos m).le hnonneg).2 hlower]
    have hlt : ambientShift n lam m.succ < ambientShift n lam ℓ :=
      h.ambientShift_strictAnti (Fin.le_castSucc_iff.mp hm')
    have hden : 0 ≤ ambientShift n lam ℓ ^ 2 -
        ambientShift n lam m.succ ^ 2 := by
      nlinarith [h.ambientShift_pos ℓ, h.ambientShift_pos m.succ]
    exact div_nonneg hnum hden

theorem FiniteInterlacing.minusFactor_nonneg {r n : ℕ}
    {lam : Fin (r + 1) → ℕ} {mu : Fin r → ℕ}
    (h : FiniteInterlacing n lam mu)
    (ℓ : Fin (r + 1)) (m : Fin r) :
    0 ≤ ((ambientShift n lam ℓ - 1 / 2) ^ 2 -
        stabilizerShift n mu m ^ 2) /
      (ambientShift n lam ℓ ^ 2 -
        ambientShift n lam (ℓ.succAbove m) ^ 2) := by
  have hhalf : 0 ≤ ambientShift n lam ℓ - 1 / 2 := by
    linarith [h.one_le_wallShift, h.wallShift_le_ambientShift ℓ]
  by_cases hm : m.castSucc < ℓ
  · rw [Fin.succAbove_of_castSucc_lt ℓ m hm]
    have hindex : m.succ ≤ ℓ := Fin.castSucc_lt_iff_succ_le.mp hm
    have hL : ambientShift n lam ℓ ≤ ambientShift n lam m.succ :=
      h.ambientShift_strictAnti.antitone hindex
    have hupper : ambientShift n lam ℓ - 1 / 2 ≤ stabilizerShift n mu m := by
      linarith [h.stabilizerShift_ge_succ m]
    have hnum :
        (ambientShift n lam ℓ - 1 / 2) ^ 2 -
          stabilizerShift n mu m ^ 2 ≤ 0 := by
      linarith [(sq_le_sq₀ hhalf (h.stabilizerShift_pos m).le).2 hupper]
    have hlt : ambientShift n lam ℓ < ambientShift n lam m.castSucc :=
      h.ambientShift_strictAnti hm
    have hden : ambientShift n lam ℓ ^ 2 -
        ambientShift n lam m.castSucc ^ 2 < 0 := by
      nlinarith [h.ambientShift_pos ℓ, h.ambientShift_pos m.castSucc]
    exact div_nonneg_of_nonpos hnum hden.le
  · have hm' : ℓ ≤ m.castSucc := le_of_not_gt hm
    rw [Fin.succAbove_of_le_castSucc ℓ m hm']
    have hL : ambientShift n lam m.castSucc ≤ ambientShift n lam ℓ :=
      h.ambientShift_strictAnti.antitone hm'
    have hlower : stabilizerShift n mu m ≤ ambientShift n lam ℓ - 1 / 2 := by
      linarith [h.ambientShift_castSucc_ge m]
    have hnum : 0 ≤
        (ambientShift n lam ℓ - 1 / 2) ^ 2 -
          stabilizerShift n mu m ^ 2 := by
      linarith [(sq_le_sq₀ (h.stabilizerShift_pos m).le hhalf).2 hlower]
    have hlt : ambientShift n lam m.succ < ambientShift n lam ℓ :=
      h.ambientShift_strictAnti (Fin.le_castSucc_iff.mp hm')
    have hden : 0 ≤ ambientShift n lam ℓ ^ 2 -
        ambientShift n lam m.succ ^ 2 := by
      nlinarith [h.ambientShift_pos ℓ, h.ambientShift_pos m.succ]
    exact div_nonneg hnum hden

theorem FiniteInterlacing.plusProbability_nonneg {r n : ℕ}
    {lam : Fin (r + 1) → ℕ} {mu : Fin r → ℕ}
    (h : FiniteInterlacing n lam mu) (ℓ : Fin (r + 1)) :
    0 ≤ plusProbability n lam mu ℓ := by
  unfold plusProbability activeDenominator
  rw [mul_div_mul_comm, ← Finset.prod_div_distrib]
  exact mul_nonneg
    (div_nonneg (by linarith [h.ambientShift_pos ℓ, h.wallShift_pos])
      (mul_pos (by norm_num) (h.ambientShift_pos ℓ)).le)
    (Finset.prod_nonneg fun m _ => h.plusFactor_nonneg ℓ m)

theorem FiniteInterlacing.minusProbability_nonneg {r n : ℕ}
    {lam : Fin (r + 1) → ℕ} {mu : Fin r → ℕ}
    (h : FiniteInterlacing n lam mu) (ℓ : Fin (r + 1)) :
    0 ≤ minusProbability n lam mu ℓ := by
  unfold minusProbability activeDenominator
  rw [mul_div_mul_comm, ← Finset.prod_div_distrib]
  exact mul_nonneg
    (div_nonneg (by linarith [h.wallShift_le_ambientShift ℓ])
      (mul_pos (by norm_num) (h.ambientShift_pos ℓ)).le)
    (Finset.prod_nonneg fun m _ => h.minusFactor_nonneg ℓ m)

def signedNode {r : ℕ} (L : Fin (r + 1) → ℝ)
    (z : Fin (r + 1) × Bool) : ℝ :=
  if z.2 then L z.1 else -L z.1

theorem signedNode_injective {r : ℕ}
    {L : Fin (r + 1) → ℝ}
    (hpos : ∀ ℓ, 0 < L ℓ) (hinj : Function.Injective L) :
    Function.Injective (signedNode L) := by
  rintro ⟨i, a⟩ ⟨j, b⟩ heq
  cases a <;> cases b <;>
    simp only [signedNode, Bool.false_eq_true, if_false, if_true] at heq
  · exact Prod.ext (hinj (neg_injective heq)) rfl
  · exfalso
    linarith [hpos i, hpos j]
  · exfalso
    linarith [hpos i, hpos j]
  · exact Prod.ext (hinj heq) rfl

def channelNumeratorPolynomial {r : ℕ}
    (rho : ℝ) (M : Fin r → ℝ) : Polynomial ℝ :=
  (Polynomial.X + Polynomial.C rho) *
    ∏ m : Fin r,
      ((Polynomial.X + Polynomial.C (1 / 2 - M m)) *
        (Polynomial.X + Polynomial.C (1 / 2 + M m)))

theorem channelNumeratorPolynomial_eval_pos {r : ℕ}
    (rho : ℝ) (M : Fin r → ℝ) (t : ℝ) :
    (channelNumeratorPolynomial rho M).eval t =
      (t + rho) * ∏ m : Fin r, ((t + 1 / 2) ^ 2 - M m ^ 2) := by
  unfold channelNumeratorPolynomial
  simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X,
    Polynomial.eval_C, Polynomial.eval_prod]
  congr 1
  apply Finset.prod_congr rfl
  intro m _
  ring

private theorem signed_erase_pos_metriccodes2_e052d2d1 {r : ℕ} (ℓ : Fin (r + 1)) :
    (Finset.univ : Finset (Fin (r + 1) × Bool)).erase (ℓ, true) =
      ((Finset.univ.erase ℓ).product (Finset.univ : Finset Bool)) ∪
        {(ℓ, false)} := by
  ext ⟨q, b⟩
  cases b <;> by_cases hq : q = ℓ <;> simp [hq]

private theorem signed_erase_neg_metriccodes2_e052d2d1 {r : ℕ} (ℓ : Fin (r + 1)) :
    (Finset.univ : Finset (Fin (r + 1) × Bool)).erase (ℓ, false) =
      ((Finset.univ.erase ℓ).product (Finset.univ : Finset Bool)) ∪
        {(ℓ, true)} := by
  ext ⟨q, b⟩
  cases b <;> by_cases hq : q = ℓ <;> simp [hq]

theorem signedNode_denominator_pos {r : ℕ}
    (L : Fin (r + 1) → ℝ) (ℓ : Fin (r + 1)) :
    (∏ z ∈ (Finset.univ : Finset (Fin (r + 1) × Bool)).erase (ℓ, true),
      (L ℓ - signedNode L z)) =
        2 * L ℓ * ∏ j ∈ Finset.univ.erase ℓ,
          (L ℓ ^ 2 - L j ^ 2) := by
  rw [signed_erase_pos_metriccodes2_e052d2d1]
  have hdisjoint :
      Disjoint (((Finset.univ.erase ℓ).product (Finset.univ : Finset Bool)))
        {(ℓ, false)} := by
    simp [Finset.disjoint_singleton_right]
  rw [Finset.prod_union hdisjoint, Finset.prod_singleton]
  have hproduct :
      (∏ z ∈ ((Finset.univ.erase ℓ).product (Finset.univ : Finset Bool)),
        (L ℓ - signedNode L z)) =
      ∏ j ∈ Finset.univ.erase ℓ,
        ∏ b : Bool, (L ℓ - signedNode L (j, b)) := by
    exact Finset.prod_product (Finset.univ.erase ℓ)
      (Finset.univ : Finset Bool) (fun z => L ℓ - signedNode L z)
  rw [hproduct]
  simp only [signedNode, Bool.false_eq_true, if_false, if_true,
    Fintype.prod_bool]
  have hfactor : ∀ j : Fin (r + 1),
      (L ℓ - L j) * (L ℓ - -L j) = L ℓ ^ 2 - L j ^ 2 := by
    intro j
    ring
  simp_rw [hfactor]
  ring

theorem signedNode_denominator_neg {r : ℕ}
    (L : Fin (r + 1) → ℝ) (ℓ : Fin (r + 1)) :
    (∏ z ∈ (Finset.univ : Finset (Fin (r + 1) × Bool)).erase (ℓ, false),
      (-L ℓ - signedNode L z)) =
        -(2 * L ℓ * ∏ j ∈ Finset.univ.erase ℓ,
          (L ℓ ^ 2 - L j ^ 2)) := by
  rw [signed_erase_neg_metriccodes2_e052d2d1]
  have hdisjoint :
      Disjoint (((Finset.univ.erase ℓ).product (Finset.univ : Finset Bool)))
        {(ℓ, true)} := by
    simp [Finset.disjoint_singleton_right]
  rw [Finset.prod_union hdisjoint, Finset.prod_singleton]
  have hproduct :
      (∏ z ∈ ((Finset.univ.erase ℓ).product (Finset.univ : Finset Bool)),
        (-L ℓ - signedNode L z)) =
      ∏ j ∈ Finset.univ.erase ℓ,
        ∏ b : Bool, (-L ℓ - signedNode L (j, b)) := by
    exact Finset.prod_product (Finset.univ.erase ℓ)
      (Finset.univ : Finset Bool) (fun z => -L ℓ - signedNode L z)
  rw [hproduct]
  simp only [signedNode, Bool.false_eq_true, if_false, if_true,
    Fintype.prod_bool]
  have hfactor : ∀ j : Fin (r + 1),
      (-L ℓ - L j) * (-L ℓ - -L j) = L ℓ ^ 2 - L j ^ 2 := by
    intro j
    ring
  simp_rw [hfactor]
  ring

theorem activeQuadraticDenominator_eq_prod_erase {r : ℕ}
    (L : Fin (r + 1) → ℝ) (ℓ : Fin (r + 1)) :
    (∏ m : Fin r, (L ℓ ^ 2 - L (ℓ.succAbove m) ^ 2)) =
      ∏ j ∈ Finset.univ.erase ℓ, (L ℓ ^ 2 - L j ^ 2) := by
  classical
  refine Finset.prod_bij (fun j _ => ℓ.succAbove j)
    (fun j _ => ?_) (fun i _ j _ hij => ?_) (fun j hj => ?_)
    (fun _ _ => rfl)
  · simp [Fin.succAbove_ne]
  · exact Fin.succAbove_right_injective hij
  · obtain ⟨hj', _⟩ := Finset.mem_erase.mp hj
    obtain ⟨i, hi⟩ := Fin.exists_succAbove_eq hj'
    exact ⟨i, Finset.mem_univ i, hi⟩

theorem signedNode_denominator_pos_eq_active {r : ℕ}
    (L : Fin (r + 1) → ℝ) (ℓ : Fin (r + 1)) :
    (∏ z ∈ (Finset.univ : Finset (Fin (r + 1) × Bool)).erase (ℓ, true),
      (L ℓ - signedNode L z)) = activeDenominator L ℓ := by
  rw [signedNode_denominator_pos, activeDenominator,
    activeQuadraticDenominator_eq_prod_erase]

theorem signedNode_denominator_neg_eq_active {r : ℕ}
    (L : Fin (r + 1) → ℝ) (ℓ : Fin (r + 1)) :
    (∏ z ∈ (Finset.univ : Finset (Fin (r + 1) × Bool)).erase (ℓ, false),
      (-L ℓ - signedNode L z)) = -activeDenominator L ℓ := by
  rw [signedNode_denominator_neg, activeDenominator,
    activeQuadraticDenominator_eq_prod_erase]

end HigherChannel

end

noncomputable section

set_option autoImplicit false

open scoped BigOperators InnerProductSpace

namespace ThreeRowYoungBranching

open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherHarmonicYoung.GelfandTsetlin

def transverseVariableIndex {r n : ℕ}
    (a : Fin ((r + 1) * n)) : Fin ((r + 2) * (n + 1)) :=
  let z := finProdFinEquiv.symm a
  variableIndex (r := r + 1) z.1.castSucc z.2.castSucc

@[simp] theorem transverseVariableIndex_variableIndex {r n : ℕ}
    (i : Fin (r + 1)) (j : Fin n) :
    transverseVariableIndex (variableIndex i j) =
      variableIndex (r := r + 1) i.castSucc j.castSucc := by
  simp [transverseVariableIndex, variableIndex]

theorem transverseVariableIndex_injective {r n : ℕ} :
    Function.Injective (transverseVariableIndex (r := r) (n := n)) := by
  intro a b hab
  have hpair :
      ((finProdFinEquiv.symm a).1.castSucc,
        (finProdFinEquiv.symm a).2.castSucc) =
      ((finProdFinEquiv.symm b).1.castSucc,
        (finProdFinEquiv.symm b).2.castSucc) :=
    variableIndex_injective (r := r + 1) (n := n + 1) hab
  apply finProdFinEquiv.symm.injective
  apply Prod.ext
  · exact Fin.castSucc_injective _ (congrArg Prod.fst hpair)
  · exact Fin.castSucc_injective _ (congrArg Prod.snd hpair)

def transversePolynomial {r : ℕ} (n : ℕ) :
    PolynomialSpace r n →ₐ[ℝ] PolynomialSpace (r + 1) (n + 1) :=
  MvPolynomial.rename (transverseVariableIndex (r := r) (n := n))

@[simp] theorem transversePolynomial_X {r n : ℕ}
    (i : Fin (r + 1)) (j : Fin n) :
    transversePolynomial (r := r) n (MvPolynomial.X (variableIndex i j)) =
      MvPolynomial.X (variableIndex (r := r + 1) i.castSucc j.castSucc) := by
  simp [transversePolynomial]

@[simp] theorem pderiv_transversePolynomial_castSucc {r n : ℕ}
    (i : Fin (r + 1)) (j : Fin n) (p : PolynomialSpace r n) :
    MvPolynomial.pderiv
        (variableIndex (r := r + 1) i.castSucc j.castSucc)
        (transversePolynomial n p) =
      transversePolynomial n (MvPolynomial.pderiv (variableIndex i j) p) := by
  simpa [transversePolynomial] using
    MvPolynomial.pderiv_rename
      (transverseVariableIndex_injective (r := r) (n := n))
      (variableIndex i j) p

@[simp] theorem pderiv_transversePolynomial_lastCoordinate {r n : ℕ}
    (i : Fin (r + 2)) (p : PolynomialSpace r n) :
    MvPolynomial.pderiv
        (variableIndex (r := r + 1) i (Fin.last n))
        (transversePolynomial n p) = 0 := by
  apply MvPolynomial.pderiv_eq_zero_of_notMem_vars
  intro hmem
  obtain ⟨a, _, ha⟩ :=
    MvPolynomial.mem_vars_rename
      (transverseVariableIndex (r := r) (n := n)) p hmem
  have hpair :
      ((finProdFinEquiv.symm a).1.castSucc,
        (finProdFinEquiv.symm a).2.castSucc) = (i, Fin.last n) :=
    variableIndex_injective (r := r + 1) (n := n + 1) ha
  exact Fin.castSucc_ne_last _ (congrArg Prod.snd hpair)

@[simp] theorem pderiv_transversePolynomial_lastRow {r n : ℕ}
    (j : Fin (n + 1)) (p : PolynomialSpace r n) :
    MvPolynomial.pderiv
        (variableIndex (r := r + 1) (Fin.last (r + 1)) j)
        (transversePolynomial n p) = 0 := by
  apply MvPolynomial.pderiv_eq_zero_of_notMem_vars
  intro hmem
  obtain ⟨a, _, ha⟩ :=
    MvPolynomial.mem_vars_rename
      (transverseVariableIndex (r := r) (n := n)) p hmem
  have hpair :
      ((finProdFinEquiv.symm a).1.castSucc,
        (finProdFinEquiv.symm a).2.castSucc) =
        (Fin.last (r + 1), j) :=
    variableIndex_injective (r := r + 1) (n := n + 1) ha
  exact Fin.castSucc_ne_last _ (congrArg Prod.fst hpair)

def appendZeroWeight {r : ℕ} (mu : Fin (r + 1) → ℕ) :
    Fin (r + 2) → ℕ :=
  Fin.lastCases 0 mu

@[simp] theorem appendZeroWeight_castSucc {r : ℕ}
    (mu : Fin (r + 1) → ℕ) (i : Fin (r + 1)) :
    appendZeroWeight mu i.castSucc = mu i := by
  simp [appendZeroWeight]

@[simp] theorem appendZeroWeight_last {r : ℕ}
    (mu : Fin (r + 1) → ℕ) :
    appendZeroWeight mu (Fin.last (r + 1)) = 0 := by
  simp [appendZeroWeight]

@[simp] theorem sum_appendZeroWeight {r : ℕ}
    (mu : Fin (r + 1) → ℕ) :
    (∑ i, appendZeroWeight mu i) = ∑ i, mu i := by
  rw [Fin.sum_univ_castSucc]
  simp

theorem rowEuler_transversePolynomial_castSucc {r n : ℕ}
    (i : Fin (r + 1)) (p : PolynomialSpace r n) :
    rowEuler (r + 1) (n + 1) i.castSucc
        (transversePolynomial n p) =
      transversePolynomial n (rowEuler r n i p) := by
  rw [rowEuler_apply, Fin.sum_univ_castSucc]
  simp only [pderiv_transversePolynomial_castSucc,
    pderiv_transversePolynomial_lastCoordinate, mul_zero, add_zero]
  rw [rowEuler_apply, map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_mul, transversePolynomial_X]

theorem traceOperator_transversePolynomial_castSucc {r n : ℕ}
    (i j : Fin (r + 1)) (p : PolynomialSpace r n) :
    traceOperator (r + 1) (n + 1) i.castSucc j.castSucc
        (transversePolynomial n p) =
      transversePolynomial n (traceOperator r n i j p) := by
  rw [traceOperator_apply, Fin.sum_univ_castSucc]
  simp only [pderiv_transversePolynomial_lastCoordinate, map_zero,
    pderiv_transversePolynomial_castSucc, add_zero]
  simp [traceOperator_apply, map_sum]

@[simp] theorem traceOperator_transversePolynomial_last_right {r n : ℕ}
    (i : Fin (r + 2)) (p : PolynomialSpace r n) :
    traceOperator (r + 1) (n + 1) i (Fin.last (r + 1))
      (transversePolynomial n p) = 0 := by
  simp [traceOperator_apply]

@[simp] theorem traceOperator_transversePolynomial_last_left {r n : ℕ}
    (i : Fin (r + 2)) (p : PolynomialSpace r n) :
    traceOperator (r + 1) (n + 1) (Fin.last (r + 1)) i
      (transversePolynomial n p) = 0 := by
  rw [traceOperator_comm]
  exact traceOperator_transversePolynomial_last_right i p

theorem polarization_transversePolynomial_castSucc {r n : ℕ}
    (i j : Fin (r + 1)) (p : PolynomialSpace r n) :
    polarization (r + 1) (n + 1) i.castSucc j.castSucc
        (transversePolynomial n p) =
      transversePolynomial n (polarization r n i j p) := by
  rw [polarization_apply, Fin.sum_univ_castSucc]
  simp only [pderiv_transversePolynomial_lastCoordinate, mul_zero,
    pderiv_transversePolynomial_castSucc, add_zero]
  rw [polarization_apply, map_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [map_mul, transversePolynomial_X]

theorem transversePolynomial_mem_harmonicYoung {r n : ℕ}
    (mu : Fin (r + 1) → ℕ) (p : PolynomialSpace r n)
    (hp : p ∈ harmonicYoungSubmodule (n := n) mu) :
    transversePolynomial n p ∈
      harmonicYoungSubmodule (n := n + 1) (appendZeroWeight mu) := by
  rw [mem_harmonicYoungSubmodule] at hp ⊢
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [sum_appendZeroWeight]
    exact hp.1.rename_isHomogeneous
  · intro i
    induction i using Fin.lastCases with
    | last => simp
    | cast i =>
        rw [rowEuler_transversePolynomial_castSucc, hp.2.1 i]
        simp
  · intro i j
    induction i using Fin.lastCases with
    | last => exact traceOperator_transversePolynomial_last_left j p
    | cast i =>
        induction j using Fin.lastCases with
        | last => exact traceOperator_transversePolynomial_last_right i.castSucc p
        | cast j =>
            rw [traceOperator_transversePolynomial_castSucc,
              hp.2.2.1 i j, map_zero]
  · intro i j hij
    induction i using Fin.lastCases with
    | last =>
        exact (not_lt_of_ge (Fin.le_last j) hij).elim
    | cast i =>
        induction j using Fin.lastCases with
        | last => simp
        | cast j =>
            have hij' : i < j := by simpa using hij
            rw [polarization_transversePolynomial_castSucc,
              hp.2.2.2 i j hij', map_zero]

def appendZeroYoungEmbedding {r n : ℕ}
    (mu : Fin (r + 1) → ℕ) :
    HarmonicYoungSpace (n := n) mu →ₗ[ℝ]
      HarmonicYoungSpace (n := n + 1) (appendZeroWeight mu) where
  toFun (p : HarmonicYoungSpace (n := n) mu) :=
    ⟨transversePolynomial (r := r) n (p : PolynomialSpace r n),
      transversePolynomial_mem_harmonicYoung (r := r) (n := n) mu
        (p : PolynomialSpace r n) p.property⟩
  map_add' p q := by
    apply Subtype.ext
    exact map_add (transversePolynomial n)
      (p : PolynomialSpace r n) (q : PolynomialSpace r n)
  map_smul' c p := by
    apply Subtype.ext
    exact map_smul (transversePolynomial n) c
      (p : PolynomialSpace r n)

def appendZeroYoungIsometry {r n : ℕ}
    (mu : Fin (r + 1) → ℕ) :
    HarmonicYoungSpace (n := n) mu →ₗᵢ[ℝ]
      HarmonicYoungSpace (n := n + 1) (appendZeroWeight mu) :=
  (appendZeroYoungEmbedding mu).isometryOfInner (by
    intro p q
    calc
      ⟪appendZeroYoungEmbedding mu p,
        appendZeroYoungEmbedding mu q⟫_ℝ =
          SpherePacking.Fischer.polynomialInner ((r + 2) * (n + 1))
            (transversePolynomial n (p : PolynomialSpace r n))
            (transversePolynomial n (q : PolynomialSpace r n)) :=
        young_inner_eq_polynomialInner (appendZeroWeight mu)
          (appendZeroYoungEmbedding mu p) (appendZeroYoungEmbedding mu q)
      _ = SpherePacking.Fischer.polynomialInner ((r + 1) * n)
            (p : PolynomialSpace r n) (q : PolynomialSpace r n) :=
        MetricCodes.Spherical.HigherYoungBranchingFibres.polynomialInner_rename_injective
          (transverseVariableIndex (r := r) (n := n))
          transverseVariableIndex_injective
          (p : PolynomialSpace r n) (q : PolynomialSpace r n)
      _ = ⟪p, q⟫_ℝ := (young_inner_eq_polynomialInner mu p q).symm)

def zeroRowVariableIndex {r n : ℕ}
    (a : Fin ((r + 1) * n)) : Fin ((r + 2) * n) :=
  let z := finProdFinEquiv.symm a
  variableIndex (r := r + 1) z.1.castSucc z.2

@[simp] theorem zeroRowVariableIndex_variableIndex {r n : ℕ}
    (i : Fin (r + 1)) (j : Fin n) :
    zeroRowVariableIndex (variableIndex i j) =
      variableIndex (r := r + 1) i.castSucc j := by
  simp [zeroRowVariableIndex, variableIndex]

theorem zeroRowVariableIndex_injective {r n : ℕ} :
    Function.Injective (zeroRowVariableIndex (r := r) (n := n)) := by
  intro a b hab
  have hpair :
      ((finProdFinEquiv.symm a).1.castSucc,
        (finProdFinEquiv.symm a).2) =
      ((finProdFinEquiv.symm b).1.castSucc,
        (finProdFinEquiv.symm b).2) :=
    variableIndex_injective (r := r + 1) (n := n) hab
  apply finProdFinEquiv.symm.injective
  apply Prod.ext
  · exact Fin.castSucc_injective _ (congrArg Prod.fst hpair)
  · exact congrArg (fun z : Fin (r + 2) × Fin n => z.2) hpair

def zeroRowPolynomial {r : ℕ} (n : ℕ) :
    PolynomialSpace r n →ₐ[ℝ] PolynomialSpace (r + 1) n :=
  MvPolynomial.rename (zeroRowVariableIndex (r := r) (n := n))

@[simp] theorem zeroRowPolynomial_X {r n : ℕ}
    (i : Fin (r + 1)) (j : Fin n) :
    zeroRowPolynomial (r := r) n (MvPolynomial.X (variableIndex i j)) =
      MvPolynomial.X (variableIndex (r := r + 1) i.castSucc j) := by
  simp [zeroRowPolynomial]

@[simp] theorem pderiv_zeroRowPolynomial_castSucc {r n : ℕ}
    (i : Fin (r + 1)) (j : Fin n) (p : PolynomialSpace r n) :
    MvPolynomial.pderiv (variableIndex (r := r + 1) i.castSucc j)
        (zeroRowPolynomial n p) =
      zeroRowPolynomial n (MvPolynomial.pderiv (variableIndex i j) p) := by
  simpa [zeroRowPolynomial] using
    MvPolynomial.pderiv_rename
      (zeroRowVariableIndex_injective (r := r) (n := n))
      (variableIndex i j) p

@[simp] theorem pderiv_zeroRowPolynomial_lastRow {r n : ℕ}
    (j : Fin n) (p : PolynomialSpace r n) :
    MvPolynomial.pderiv
        (variableIndex (r := r + 1) (Fin.last (r + 1)) j)
        (zeroRowPolynomial n p) = 0 := by
  apply MvPolynomial.pderiv_eq_zero_of_notMem_vars
  intro hmem
  obtain ⟨a, _, ha⟩ :=
    MvPolynomial.mem_vars_rename
      (zeroRowVariableIndex (r := r) (n := n)) p hmem
  have hpair :
      ((finProdFinEquiv.symm a).1.castSucc,
        (finProdFinEquiv.symm a).2) =
        (Fin.last (r + 1), j) :=
    variableIndex_injective (r := r + 1) (n := n) ha
  exact Fin.castSucc_ne_last _ (congrArg Prod.fst hpair)

theorem rowEuler_zeroRowPolynomial_castSucc {r n : ℕ}
    (i : Fin (r + 1)) (p : PolynomialSpace r n) :
    rowEuler (r + 1) n i.castSucc (zeroRowPolynomial n p) =
      zeroRowPolynomial n (rowEuler r n i p) := by
  rw [rowEuler_apply, rowEuler_apply, map_sum]
  simp_rw [pderiv_zeroRowPolynomial_castSucc]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_mul, zeroRowPolynomial_X]

theorem traceOperator_zeroRowPolynomial_castSucc {r n : ℕ}
    (i j : Fin (r + 1)) (p : PolynomialSpace r n) :
    traceOperator (r + 1) n i.castSucc j.castSucc
        (zeroRowPolynomial n p) =
      zeroRowPolynomial n (traceOperator r n i j p) := by
  simp [traceOperator_apply, map_sum]

@[simp] theorem traceOperator_zeroRowPolynomial_last_right {r n : ℕ}
    (i : Fin (r + 2)) (p : PolynomialSpace r n) :
    traceOperator (r + 1) n i (Fin.last (r + 1))
      (zeroRowPolynomial n p) = 0 := by
  simp [traceOperator_apply]

@[simp] theorem traceOperator_zeroRowPolynomial_last_left {r n : ℕ}
    (i : Fin (r + 2)) (p : PolynomialSpace r n) :
    traceOperator (r + 1) n (Fin.last (r + 1)) i
      (zeroRowPolynomial n p) = 0 := by
  rw [traceOperator_comm]
  exact traceOperator_zeroRowPolynomial_last_right i p

theorem polarization_zeroRowPolynomial_castSucc {r n : ℕ}
    (i j : Fin (r + 1)) (p : PolynomialSpace r n) :
    polarization (r + 1) n i.castSucc j.castSucc
        (zeroRowPolynomial n p) =
      zeroRowPolynomial n (polarization r n i j p) := by
  rw [polarization_apply, polarization_apply, map_sum]
  simp_rw [pderiv_zeroRowPolynomial_castSucc]
  apply Finset.sum_congr rfl
  intro k _
  rw [map_mul, zeroRowPolynomial_X]

theorem zeroRowPolynomial_mem_harmonicYoung {r n : ℕ}
    (mu : Fin (r + 1) → ℕ) (p : PolynomialSpace r n)
    (hp : p ∈ harmonicYoungSubmodule (n := n) mu) :
    zeroRowPolynomial n p ∈
      harmonicYoungSubmodule (n := n) (appendZeroWeight mu) := by
  rw [mem_harmonicYoungSubmodule] at hp ⊢
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [sum_appendZeroWeight]
    exact hp.1.rename_isHomogeneous
  · intro i
    induction i using Fin.lastCases with
    | last => simp
    | cast i =>
        rw [rowEuler_zeroRowPolynomial_castSucc, hp.2.1 i]
        simp
  · intro i j
    induction i using Fin.lastCases with
    | last => exact traceOperator_zeroRowPolynomial_last_left j p
    | cast i =>
        induction j using Fin.lastCases with
        | last => exact traceOperator_zeroRowPolynomial_last_right i.castSucc p
        | cast j =>
            rw [traceOperator_zeroRowPolynomial_castSucc,
              hp.2.2.1 i j, map_zero]
  · intro i j hij
    induction i using Fin.lastCases with
    | last =>
        exact (not_lt_of_ge (Fin.le_last j) hij).elim
    | cast i =>
        induction j using Fin.lastCases with
        | last => simp
        | cast j =>
            have hij' : i < j := by simpa using hij
            rw [polarization_zeroRowPolynomial_castSucc,
              hp.2.2.2 i j hij', map_zero]

theorem zeroRowPolynomial_mem_harmonicYoung_iff {r n : ℕ}
    (mu : Fin (r + 1) → ℕ) (p : PolynomialSpace r n) :
    zeroRowPolynomial n p ∈
        harmonicYoungSubmodule (n := n) (appendZeroWeight mu) ↔
      p ∈ harmonicYoungSubmodule (n := n) mu := by
  constructor
  · intro hp
    rw [mem_harmonicYoungSubmodule] at hp ⊢
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [sum_appendZeroWeight] at hp
      exact
        (MvPolynomial.IsHomogeneous.rename_isHomogeneous_iff
          (zeroRowVariableIndex_injective (r := r) (n := n))).mp hp.1
    · intro i
      apply MvPolynomial.rename_injective
        (zeroRowVariableIndex (r := r) (n := n))
        zeroRowVariableIndex_injective
      change zeroRowPolynomial n (rowEuler r n i p) =
        zeroRowPolynomial n ((mu i : ℝ) • p)
      rw [← rowEuler_zeroRowPolynomial_castSucc,
        hp.2.1 i.castSucc, appendZeroWeight_castSucc, map_smul]
    · intro i j
      apply MvPolynomial.rename_injective
        (zeroRowVariableIndex (r := r) (n := n))
        zeroRowVariableIndex_injective
      change zeroRowPolynomial n (traceOperator r n i j p) =
        zeroRowPolynomial n 0
      rw [← traceOperator_zeroRowPolynomial_castSucc,
        hp.2.2.1 i.castSucc j.castSucc, map_zero]
    · intro i j hij
      apply MvPolynomial.rename_injective
        (zeroRowVariableIndex (r := r) (n := n))
        zeroRowVariableIndex_injective
      change zeroRowPolynomial n (polarization r n i j p) =
        zeroRowPolynomial n 0
      rw [← polarization_zeroRowPolynomial_castSucc,
        hp.2.2.2 i.castSucc j.castSucc (by simpa using hij), map_zero]
  · exact zeroRowPolynomial_mem_harmonicYoung mu p

def appendZeroRowEmbedding {r n : ℕ}
    (mu : Fin (r + 1) → ℕ) :
    HarmonicYoungSpace (n := n) mu →ₗ[ℝ]
      HarmonicYoungSpace (n := n) (appendZeroWeight mu) where
  toFun (p : HarmonicYoungSpace (n := n) mu) :=
    ⟨zeroRowPolynomial (r := r) n (p : PolynomialSpace r n),
      zeroRowPolynomial_mem_harmonicYoung (r := r) (n := n) mu
        (p : PolynomialSpace r n) p.property⟩
  map_add' p q := by
    apply Subtype.ext
    exact map_add (zeroRowPolynomial n)
      (p : PolynomialSpace r n) (q : PolynomialSpace r n)
  map_smul' c p := by
    apply Subtype.ext
    exact map_smul (zeroRowPolynomial n) c
      (p : PolynomialSpace r n)

theorem vars_appendZeroYoung_subset_range {r n : ℕ}
    (mu : Fin (r + 1) → ℕ)
    (p : HarmonicYoungSpace (n := n) (appendZeroWeight mu)) :
    (↑(p : PolynomialSpace (r + 1) n).vars :
      Set (Fin ((r + 2) * n))) ⊆
        Set.range (zeroRowVariableIndex (r := r) (n := n)) := by
  intro a ha
  let z := (finProdFinEquiv (m := r + 2) (n := n)).symm a
  have hindex : variableIndex z.1 z.2 = a := by
    exact (finProdFinEquiv (m := r + 2) (n := n)).apply_symm_apply a
  have hrow : z.1 ≠ Fin.last (r + 1) := by
    intro hlast
    obtain ⟨d, hd, hda⟩ :=
      (MvPolynomial.mem_vars_iff_mem_support a).mp ha
    have hcoeff : (p : PolynomialSpace (r + 1) n).coeff d ≠ 0 :=
      MvPolynomial.mem_support_iff.mp hd
    have hdegree :=
      harmonicYoung_rowExponent_degree (appendZeroWeight mu) p d hcoeff
        (Fin.last (r + 1))
    have hzero : rowExponent d (Fin.last (r + 1)) = 0 :=
      (Finsupp.degree_eq_zero_iff _).mp (by simpa using hdegree)
    have hatcoord :=
      congrArg (fun e : Fin n →₀ ℕ => e z.2) hzero
    apply (Finsupp.mem_support_iff.mp hda)
    calc
      d a = d (variableIndex z.1 z.2) := congrArg d hindex.symm
      _ = d (variableIndex (Fin.last (r + 1)) z.2) := by rw [hlast]
      _ = 0 := by simpa [rowExponent_apply] using hatcoord
  obtain ⟨i, hi⟩ := Fin.exists_castSucc_eq.mpr hrow
  refine ⟨variableIndex i z.2, ?_⟩
  rw [zeroRowVariableIndex_variableIndex, hi, hindex]

theorem appendZeroRowEmbedding_surjective {r n : ℕ}
    (mu : Fin (r + 1) → ℕ) :
    Function.Surjective (appendZeroRowEmbedding (n := n) mu) := by
  intro p
  obtain ⟨q, hq⟩ :=
    MvPolynomial.exists_rename_eq_of_vars_subset_range
      (p : PolynomialSpace (r + 1) n)
      (zeroRowVariableIndex (r := r) (n := n))
      zeroRowVariableIndex_injective
      (vars_appendZeroYoung_subset_range mu p)
  have hq' : zeroRowPolynomial n q =
      (p : PolynomialSpace (r + 1) n) := hq
  have hyoung : q ∈ harmonicYoungSubmodule (n := n) mu :=
    (zeroRowPolynomial_mem_harmonicYoung_iff mu q).mp
      (by rw [hq']; exact p.property)
  refine ⟨⟨q, hyoung⟩, ?_⟩
  apply Subtype.ext
  exact hq'

def appendZeroRowIsometry {r n : ℕ}
    (mu : Fin (r + 1) → ℕ) :
    HarmonicYoungSpace (n := n) mu →ₗᵢ[ℝ]
      HarmonicYoungSpace (n := n) (appendZeroWeight mu) :=
  (appendZeroRowEmbedding mu).isometryOfInner (by
    intro p q
    calc
      ⟪appendZeroRowEmbedding mu p,
        appendZeroRowEmbedding mu q⟫_ℝ =
          SpherePacking.Fischer.polynomialInner ((r + 2) * n)
            (zeroRowPolynomial n (p : PolynomialSpace r n))
            (zeroRowPolynomial n (q : PolynomialSpace r n)) :=
        young_inner_eq_polynomialInner (appendZeroWeight mu)
          (appendZeroRowEmbedding mu p) (appendZeroRowEmbedding mu q)
      _ = SpherePacking.Fischer.polynomialInner ((r + 1) * n)
            (p : PolynomialSpace r n) (q : PolynomialSpace r n) :=
        MetricCodes.Spherical.HigherYoungBranchingFibres.polynomialInner_rename_injective
          (zeroRowVariableIndex (r := r) (n := n))
          zeroRowVariableIndex_injective
          (p : PolynomialSpace r n) (q : PolynomialSpace r n)
      _ = ⟪p, q⟫_ℝ := (young_inner_eq_polynomialInner mu p q).symm)

def appendZeroRowIsometryEquiv {r n : ℕ}
    (mu : Fin (r + 1) → ℕ) :
    HarmonicYoungSpace (n := n) mu ≃ₗᵢ[ℝ]
      HarmonicYoungSpace (n := n) (appendZeroWeight mu) :=
  LinearIsometryEquiv.ofSurjective (appendZeroRowIsometry mu)
    (appendZeroRowEmbedding_surjective mu)

theorem finrank_harmonicYoung_appendZero_eq {r n : ℕ}
    (mu : Fin (r + 1) → ℕ) :
    Module.finrank ℝ
        (HarmonicYoungSpace (n := n) (appendZeroWeight mu)) =
      Module.finrank ℝ (HarmonicYoungSpace (n := n) mu) :=
  (appendZeroRowIsometryEquiv (n := n) mu).toLinearEquiv.finrank_eq.symm

end ThreeRowYoungBranching

end

namespace HigherHarmonicYoung

noncomputable section

set_option autoImplicit false

open scoped BigOperators InnerProductSpace

namespace ArbitraryRankBranching

open MetricCodes.Spherical.HigherRepresentationGraph
open MetricCodes.Spherical.HigherHarmonicYoung.BranchingDimension
open MetricCodes.Spherical.HigherHarmonicYoung.DeterminantVectors
open MetricCodes.Spherical.ThreeRowYoungBranching

theorem appendZeroWeight_eq_snoc {r : ℕ}
    (mu : Fin (r + 1) → ℕ) :
    appendZeroWeight mu = Fin.snoc mu 0 := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i <;>
    simp [appendZeroWeight]

theorem fullBranchOfInterlaces_signature_eq_appendZeroWeight
    {r : ℕ} {lam : Fin (r + 2) → ℕ}
    (mu : Fin (r + 1) → ℕ) (h : Interlaces lam mu) :
    fullBranchSignature (fullBranchOfInterlaces mu h) =
      appendZeroWeight mu := by
  rw [fullBranchOfInterlaces_signature, appendZeroWeight_eq_snoc]

def terminalZeroSelectedBranchIsometry {r n : ℕ}
    (mu : Fin (r + 1) → ℕ) :
    HarmonicYoungSpace (n := n) mu →ₗᵢ[ℝ]
      HarmonicYoungSpace (n := n + 1) (appendZeroWeight mu) :=
  appendZeroYoungIsometry mu

theorem interlaces_antitone_stabilizer {r : ℕ}
    {lam : Fin (r + 2) → ℕ} {mu : Fin (r + 1) → ℕ}
    (h : Interlaces lam mu) : Antitone mu := by
  apply Fin.antitone_iff_succ_le.mpr
  intro i
  exact (h i.succ).1.trans (h i.castSucc).2

theorem finrank_selectedStabilizer_pos {r n : ℕ}
    {lam : Fin (r + 2) → ℕ} (mu : Fin (r + 1) → ℕ)
    (h : Interlaces lam mu) (hn : 2 * (r + 1) ≤ n - 1) :
    0 < Module.finrank ℝ
      (HarmonicYoungSpace (n := n - 1) mu) :=
  finrank_harmonicYoung_pos_of_antitone hn mu
    (interlaces_antitone_stabilizer h)

end ArbitraryRankBranching

end

noncomputable section

set_option autoImplicit false

open scoped BigOperators InnerProductSpace TensorProduct

theorem projectedCoordinateLower_axis_add {r n : ℕ}
    (mu lam : Fin (r + 1) → ℕ)
    (hdeg : (∑ i, lam i) = (∑ i, mu i) + 1)
    (row : Fin (r + 1)) (v w : SpherePacking.Euclidean n)
    (p : HarmonicYoungSpace (n := n) lam) :
    projectedCoordinateLower mu lam hdeg row (v + w) p =
      projectedCoordinateLower mu lam hdeg row v p +
        projectedCoordinateLower mu lam hdeg row w p := by
  unfold projectedCoordinateLower
  change
    youngHomogeneousProjection mu
      (rowDirectionalHomogeneous mu lam hdeg row (v + w) p) =
        youngHomogeneousProjection mu
          (rowDirectionalHomogeneous mu lam hdeg row v p) +
        youngHomogeneousProjection mu
          (rowDirectionalHomogeneous mu lam hdeg row w p)
  rw [← map_add]
  congr 1
  apply Subtype.ext
  change
    rowDirectionalDerivative r n row (v + w)
        (p : PolynomialSpace r n) =
      rowDirectionalDerivative r n row v
        (p : PolynomialSpace r n) +
        rowDirectionalDerivative r n row w
          (p : PolynomialSpace r n)
  simp [rowDirectionalDerivative_apply, add_smul,
    Finset.sum_add_distrib]

theorem projectedCoordinateLower_axis_smul {r n : ℕ}
    (mu lam : Fin (r + 1) → ℕ)
    (hdeg : (∑ i, lam i) = (∑ i, mu i) + 1)
    (row : Fin (r + 1)) (c : ℝ) (v : SpherePacking.Euclidean n)
    (p : HarmonicYoungSpace (n := n) lam) :
    projectedCoordinateLower mu lam hdeg row (c • v) p =
      c • projectedCoordinateLower mu lam hdeg row v p := by
  unfold projectedCoordinateLower
  change
    youngHomogeneousProjection mu
      (rowDirectionalHomogeneous mu lam hdeg row (c • v) p) =
        c • youngHomogeneousProjection mu
          (rowDirectionalHomogeneous mu lam hdeg row v p)
  rw [← map_smul]
  congr 1
  apply Subtype.ext
  change
    rowDirectionalDerivative r n row (c • v)
        (p : PolynomialSpace r n) =
      c • rowDirectionalDerivative r n row v
        (p : PolynomialSpace r n)
  simp [rowDirectionalDerivative_apply, Finset.smul_sum, smul_smul]

def projectedCoordinateLowerAxis {r n : ℕ}
    (mu lam : Fin (r + 1) → ℕ)
    (hdeg : (∑ i, lam i) = (∑ i, mu i) + 1)
    (row : Fin (r + 1))
    (p : HarmonicYoungSpace (n := n) lam) :
    SpherePacking.Euclidean n →ₗ[ℝ]
      HarmonicYoungSpace (n := n) mu where
  toFun v := projectedCoordinateLower mu lam hdeg row v p
  map_add' v w := projectedCoordinateLower_axis_add mu lam hdeg row v w p
  map_smul' c v := projectedCoordinateLower_axis_smul mu lam hdeg row c v p

theorem projectedCoordinateRaise_axis_add {r n : ℕ}
    (mu lam : Fin (r + 1) → ℕ)
    (hdeg : (∑ i, mu i) = (∑ i, lam i) + 1)
    (row : Fin (r + 1)) (v w : SpherePacking.Euclidean n)
    (p : HarmonicYoungSpace (n := n) lam) :
    projectedCoordinateRaise mu lam hdeg row (v + w) p =
      projectedCoordinateRaise mu lam hdeg row v p +
        projectedCoordinateRaise mu lam hdeg row w p := by
  apply ext_inner_right ℝ
  intro q
  calc
    ⟪projectedCoordinateRaise mu lam hdeg row (v + w) p, q⟫_ℝ =
        ⟪p, projectedCoordinateLower lam mu hdeg row (v + w) q⟫_ℝ :=
      projectedCoordinateRaise_inner mu lam hdeg row (v + w) p q
    _ = ⟪p, projectedCoordinateLower lam mu hdeg row v q +
          projectedCoordinateLower lam mu hdeg row w q⟫_ℝ := by
      rw [projectedCoordinateLower_axis_add]
    _ = ⟪p, projectedCoordinateLower lam mu hdeg row v q⟫_ℝ +
          ⟪p, projectedCoordinateLower lam mu hdeg row w q⟫_ℝ :=
      inner_add_right _ _ _
    _ = ⟪projectedCoordinateRaise mu lam hdeg row v p, q⟫_ℝ +
          ⟪projectedCoordinateRaise mu lam hdeg row w p, q⟫_ℝ := by
      rw [projectedCoordinateRaise_inner mu lam hdeg row v p q,
        projectedCoordinateRaise_inner mu lam hdeg row w p q]
    _ = ⟪projectedCoordinateRaise mu lam hdeg row v p +
          projectedCoordinateRaise mu lam hdeg row w p, q⟫_ℝ :=
      (inner_add_left _ _ _).symm

theorem projectedCoordinateRaise_axis_smul {r n : ℕ}
    (mu lam : Fin (r + 1) → ℕ)
    (hdeg : (∑ i, mu i) = (∑ i, lam i) + 1)
    (row : Fin (r + 1)) (c : ℝ) (v : SpherePacking.Euclidean n)
    (p : HarmonicYoungSpace (n := n) lam) :
    projectedCoordinateRaise mu lam hdeg row (c • v) p =
      c • projectedCoordinateRaise mu lam hdeg row v p := by
  apply ext_inner_right ℝ
  intro q
  calc
    ⟪projectedCoordinateRaise mu lam hdeg row (c • v) p, q⟫_ℝ =
        ⟪p, projectedCoordinateLower lam mu hdeg row (c • v) q⟫_ℝ :=
      projectedCoordinateRaise_inner mu lam hdeg row (c • v) p q
    _ = ⟪p, c • projectedCoordinateLower lam mu hdeg row v q⟫_ℝ := by
      rw [projectedCoordinateLower_axis_smul]
    _ = c * ⟪p, projectedCoordinateLower lam mu hdeg row v q⟫_ℝ :=
      real_inner_smul_right _ _ _
    _ = c * ⟪projectedCoordinateRaise mu lam hdeg row v p, q⟫_ℝ := by
      rw [projectedCoordinateRaise_inner mu lam hdeg row v p q]
    _ = ⟪c • projectedCoordinateRaise mu lam hdeg row v p, q⟫_ℝ :=
      (real_inner_smul_left _ _ _).symm

def projectedCoordinateRaiseAxis {r n : ℕ}
    (mu lam : Fin (r + 1) → ℕ)
    (hdeg : (∑ i, mu i) = (∑ i, lam i) + 1)
    (row : Fin (r + 1))
    (p : HarmonicYoungSpace (n := n) lam) :
    SpherePacking.Euclidean n →ₗ[ℝ]
      HarmonicYoungSpace (n := n) mu where
  toFun v := projectedCoordinateRaise mu lam hdeg row v p
  map_add' v w := projectedCoordinateRaise_axis_add mu lam hdeg row v w p
  map_smul' c v := projectedCoordinateRaise_axis_smul mu lam hdeg row c v p

def youngClebschRaise {r n : ℕ}
    (mu lam : Fin (r + 1) → ℕ)
    (hdeg : (∑ i, mu i) = (∑ i, lam i) + 1)
    (row : Fin (r + 1)) :
    HarmonicYoungSpace (n := n) lam →ₗ[ℝ]
      (SpherePacking.Euclidean n ⊗[ℝ]
        HarmonicYoungSpace (n := n) mu) where
  toFun p := ∑ j : Fin n,
    (EuclideanSpace.basisFun (Fin n) ℝ j) ⊗ₜ[ℝ]
      projectedCoordinateRaise mu lam hdeg row
        (EuclideanSpace.basisFun (Fin n) ℝ j) p
  map_add' p q := by
    simp [map_add, TensorProduct.tmul_add, Finset.sum_add_distrib]
  map_smul' c p := by
    simp [map_smul, TensorProduct.tmul_smul, Finset.smul_sum]

@[simp] theorem youngClebschRaise_apply {r n : ℕ}
    (mu lam : Fin (r + 1) → ℕ)
    (hdeg : (∑ i, mu i) = (∑ i, lam i) + 1)
    (row : Fin (r + 1))
    (p : HarmonicYoungSpace (n := n) lam) :
    youngClebschRaise mu lam hdeg row p =
      ∑ j : Fin n,
        (EuclideanSpace.basisFun (Fin n) ℝ j) ⊗ₜ[ℝ]
          projectedCoordinateRaise mu lam hdeg row
            (EuclideanSpace.basisFun (Fin n) ℝ j) p := rfl

def youngClebschLower {r n : ℕ}
    (mu lam : Fin (r + 1) → ℕ)
    (hdeg : (∑ i, lam i) = (∑ i, mu i) + 1)
    (row : Fin (r + 1)) :
    HarmonicYoungSpace (n := n) lam →ₗ[ℝ]
      (SpherePacking.Euclidean n ⊗[ℝ]
        HarmonicYoungSpace (n := n) mu) where
  toFun p := ∑ j : Fin n,
    (EuclideanSpace.basisFun (Fin n) ℝ j) ⊗ₜ[ℝ]
      projectedCoordinateLower mu lam hdeg row
        (EuclideanSpace.basisFun (Fin n) ℝ j) p
  map_add' p q := by
    simp [map_add, TensorProduct.tmul_add, Finset.sum_add_distrib]
  map_smul' c p := by
    simp [map_smul, TensorProduct.tmul_smul, Finset.smul_sum]

@[simp] theorem youngClebschLower_apply {r n : ℕ}
    (mu lam : Fin (r + 1) → ℕ)
    (hdeg : (∑ i, lam i) = (∑ i, mu i) + 1)
    (row : Fin (r + 1))
    (p : HarmonicYoungSpace (n := n) lam) :
    youngClebschLower mu lam hdeg row p =
      ∑ j : Fin n,
        (EuclideanSpace.basisFun (Fin n) ℝ j) ⊗ₜ[ℝ]
          projectedCoordinateLower mu lam hdeg row
            (EuclideanSpace.basisFun (Fin n) ℝ j) p := rfl

theorem youngClebschLower_inner {r n : ℕ}
    (mu lam : Fin (r + 1) → ℕ)
    (hdeg : (∑ i, lam i) = (∑ i, mu i) + 1)
    (row : Fin (r + 1))
    (p q : HarmonicYoungSpace (n := n) lam) :
    ⟪youngClebschLower mu lam hdeg row p,
      youngClebschLower mu lam hdeg row q⟫_ℝ =
      ∑ j : Fin n,
        ⟪projectedCoordinateLower mu lam hdeg row
            (EuclideanSpace.basisFun (Fin n) ℝ j) p,
          projectedCoordinateLower mu lam hdeg row
            (EuclideanSpace.basisFun (Fin n) ℝ j) q⟫_ℝ := by
  simp only [youngClebschLower_apply, sum_inner, inner_sum,
    TensorProduct.inner_tmul,
    (EuclideanSpace.basisFun (Fin n) ℝ).inner_eq_ite,
    ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]
  rfl

theorem youngClebschRaise_inner_basis_tmul {r n : ℕ}
    (mu lam : Fin (r + 1) → ℕ)
    (hdeg : (∑ i, mu i) = (∑ i, lam i) + 1)
    (row : Fin (r + 1)) (j : Fin n)
    (p : HarmonicYoungSpace (n := n) lam)
    (q : HarmonicYoungSpace (n := n) mu) :
    ⟪youngClebschRaise mu lam hdeg row p,
      (EuclideanSpace.basisFun (Fin n) ℝ j) ⊗ₜ[ℝ] q⟫_ℝ =
      ⟪p, projectedCoordinateLower lam mu hdeg row
        (EuclideanSpace.basisFun (Fin n) ℝ j) q⟫_ℝ := by
  simp only [youngClebschRaise_apply, sum_inner,
    TensorProduct.inner_tmul,
    (EuclideanSpace.basisFun (Fin n) ℝ).inner_eq_ite,
    ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]
  exact projectedCoordinateRaise_inner mu lam hdeg row
    (EuclideanSpace.basisFun (Fin n) ℝ j) p q

theorem youngClebschRaise_adjoint_basis_tmul {r n : ℕ}
    (mu lam : Fin (r + 1) → ℕ)
    (hdeg : (∑ i, mu i) = (∑ i, lam i) + 1)
    (row : Fin (r + 1)) (j : Fin n)
    (q : HarmonicYoungSpace (n := n) mu) :
    (youngClebschRaise mu lam hdeg row).adjoint
        ((EuclideanSpace.basisFun (Fin n) ℝ j) ⊗ₜ[ℝ] q) =
      projectedCoordinateLower lam mu hdeg row
        (EuclideanSpace.basisFun (Fin n) ℝ j) q := by
  apply ext_inner_left ℝ
  intro p
  rw [LinearMap.adjoint_inner_right]
  exact youngClebschRaise_inner_basis_tmul mu lam hdeg row j p q

theorem youngClebschRaise_adjoint_tmul {r n : ℕ}
    (mu lam : Fin (r + 1) → ℕ)
    (hdeg : (∑ i, mu i) = (∑ i, lam i) + 1)
    (row : Fin (r + 1))
    (v : SpherePacking.Euclidean n)
    (q : HarmonicYoungSpace (n := n) mu) :
    (youngClebschRaise mu lam hdeg row).adjoint
        (v ⊗ₜ[ℝ] q) =
      projectedCoordinateLower lam mu hdeg row v q := by
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  have hv : (∑ j : Fin n, v j • b j) = v := by
    simpa [b] using b.sum_repr v
  calc
    (youngClebschRaise mu lam hdeg row).adjoint (v ⊗ₜ[ℝ] q) =
        (youngClebschRaise mu lam hdeg row).adjoint
          ((∑ j : Fin n, v j • b j) ⊗ₜ[ℝ] q) := by rw [hv]
    _ = ∑ j : Fin n,
        v j • (youngClebschRaise mu lam hdeg row).adjoint
          (b j ⊗ₜ[ℝ] q) := by
      rw [TensorProduct.sum_tmul, map_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [← TensorProduct.smul_tmul', map_smul]
    _ = ∑ j : Fin n,
        v j • projectedCoordinateLower lam mu hdeg row (b j) q := by
      apply Finset.sum_congr rfl
      intro j _
      rw [youngClebschRaise_adjoint_basis_tmul]
    _ = projectedCoordinateLowerAxis lam mu hdeg row q
          (∑ j : Fin n, v j • b j) := by
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [map_smul]
      rfl
    _ = projectedCoordinateLower lam mu hdeg row v q := by rw [hv]; rfl

theorem youngClebschLower_adjoint_basis_tmul {r n : ℕ}
    (mu lam : Fin (r + 1) → ℕ)
    (hdeg : (∑ i, lam i) = (∑ i, mu i) + 1)
    (row : Fin (r + 1)) (j : Fin n)
    (q : HarmonicYoungSpace (n := n) mu) :
    (youngClebschLower mu lam hdeg row).adjoint
        ((EuclideanSpace.basisFun (Fin n) ℝ j) ⊗ₜ[ℝ] q) =
      projectedCoordinateRaise lam mu hdeg row
        (EuclideanSpace.basisFun (Fin n) ℝ j) q := by
  apply ext_inner_left ℝ
  intro p
  rw [LinearMap.adjoint_inner_right]
  simp only [youngClebschLower_apply, sum_inner,
    TensorProduct.inner_tmul,
    (EuclideanSpace.basisFun (Fin n) ℝ).inner_eq_ite,
    ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]
  calc
    ⟪projectedCoordinateLower mu lam hdeg row
        (EuclideanSpace.basisFun (Fin n) ℝ j) p, q⟫_ℝ =
        ⟪q, projectedCoordinateLower mu lam hdeg row
          (EuclideanSpace.basisFun (Fin n) ℝ j) p⟫_ℝ :=
      real_inner_comm _ _
    _ = ⟪projectedCoordinateRaise lam mu hdeg row
          (EuclideanSpace.basisFun (Fin n) ℝ j) q, p⟫_ℝ :=
      (projectedCoordinateRaise_inner lam mu hdeg row
        (EuclideanSpace.basisFun (Fin n) ℝ j) q p).symm
    _ = ⟪p, projectedCoordinateRaise lam mu hdeg row
          (EuclideanSpace.basisFun (Fin n) ℝ j) q⟫_ℝ :=
      real_inner_comm _ _

theorem youngClebschRaise_adjoint_comp_self {r n : ℕ}
    (mu lam : Fin (r + 1) → ℕ)
    (hdeg : (∑ i, mu i) = (∑ i, lam i) + 1)
    (row : Fin (r + 1)) :
    (youngClebschRaise mu lam hdeg row).adjoint.comp
        (youngClebschRaise mu lam hdeg row) =
      ∑ j : Fin n,
        (projectedCoordinateLower lam mu hdeg row
          (EuclideanSpace.basisFun (Fin n) ℝ j)).comp
            (projectedCoordinateRaise mu lam hdeg row
              (EuclideanSpace.basisFun (Fin n) ℝ j)) := by
  apply LinearMap.ext
  intro p
  simp only [LinearMap.comp_apply, youngClebschRaise_apply,
    map_sum, LinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro j _
  exact youngClebschRaise_adjoint_basis_tmul mu lam hdeg row j
    (projectedCoordinateRaise mu lam hdeg row
      (EuclideanSpace.basisFun (Fin n) ℝ j) p)

theorem youngClebschLower_adjoint_comp_self {r n : ℕ}
    (mu lam : Fin (r + 1) → ℕ)
    (hdeg : (∑ i, lam i) = (∑ i, mu i) + 1)
    (row : Fin (r + 1)) :
    (youngClebschLower mu lam hdeg row).adjoint.comp
        (youngClebschLower mu lam hdeg row) =
      ∑ j : Fin n,
        (projectedCoordinateRaise lam mu hdeg row
          (EuclideanSpace.basisFun (Fin n) ℝ j)).comp
            (projectedCoordinateLower mu lam hdeg row
              (EuclideanSpace.basisFun (Fin n) ℝ j)) := by
  apply LinearMap.ext
  intro p
  simp only [LinearMap.comp_apply, youngClebschLower_apply,
    map_sum, LinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro j _
  exact youngClebschLower_adjoint_basis_tmul mu lam hdeg row j
    (projectedCoordinateLower mu lam hdeg row
      (EuclideanSpace.basisFun (Fin n) ℝ j) p)

namespace FullRankClebsch

theorem oppositePolarization_commutator {r n : ℕ}
    (i j : Fin (r + 1)) (p : PolynomialSpace r n) :
    polarization r n i j (polarization r n j i p) +
        rowEuler r n j p =
      polarization r n j i (polarization r n i j p) +
        rowEuler r n i p := by
  classical
  have hcross :
      (∑ k : Fin n,
        MvPolynomial.X (variableIndex i k) *
          polarization r n j i
            (MvPolynomial.pderiv (variableIndex j k) p)) =
        ∑ k : Fin n,
          MvPolynomial.X (variableIndex j k) *
            polarization r n i j
              (MvPolynomial.pderiv (variableIndex i k) p) := by
    simp_rw [polarization_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro l _
    rw [SpherePacking.mvPolynomial_pderiv_commute
      (variableIndex i k) (variableIndex j l) p]
    ring
  have hraise :
      polarization r n i j (polarization r n j i p) =
        rowEuler r n i p +
          ∑ k : Fin n,
            MvPolynomial.X (variableIndex i k) *
              polarization r n j i
                (MvPolynomial.pderiv (variableIndex j k) p) := by
    rw [polarization_apply, rowEuler_apply]
    simp_rw [pderiv_polarization_harmonicLift]
    simp [mul_add, Finset.sum_add_distrib]
  have hlower :
      polarization r n j i (polarization r n i j p) =
        rowEuler r n j p +
          ∑ k : Fin n,
            MvPolynomial.X (variableIndex j k) *
              polarization r n i j
                (MvPolynomial.pderiv (variableIndex i k) p) := by
    rw [polarization_apply, rowEuler_apply]
    simp_rw [pderiv_polarization_harmonicLift]
    simp [mul_add, Finset.sum_add_distrib]
  rw [hraise, hlower, hcross]
  abel

end FullRankClebsch

end

noncomputable section

set_option autoImplicit false

open scoped BigOperators

def jointHarmonicWeightSubmodule {r : ℕ}
    (n : ℕ) (lam : Fin (r + 1) → ℕ) :
    Submodule ℝ (youngMultihomogeneousSubmodule n lam) :=
  (traceFreeSubmodule r n).comap
    (youngMultihomogeneousSubmodule n lam).subtype

abbrev JointHarmonicWeightSpace {r : ℕ}
    (n : ℕ) (lam : Fin (r + 1) → ℕ) :=
  ↥(jointHarmonicWeightSubmodule n lam)

@[simp] theorem mem_jointHarmonicWeightSubmodule
    {r n : ℕ} (lam : Fin (r + 1) → ℕ)
    (p : youngMultihomogeneousSubmodule n lam) :
    p ∈ jointHarmonicWeightSubmodule n lam ↔
      (p : PolynomialSpace r n) ∈ traceFreeSubmodule r n := Iff.rfl

instance jointHarmonicWeightSpace_finiteDimensional
    {r : ℕ} (n : ℕ) (lam : Fin (r + 1) → ℕ) :
    FiniteDimensional ℝ (JointHarmonicWeightSpace n lam) := by
  exact FiniteDimensional.of_injective
    (jointHarmonicWeightSubmodule n lam).subtype
    (jointHarmonicWeightSubmodule n lam).subtype_injective

def jointHarmonicWeightHomogeneousEmbedding {r : ℕ}
    (n : ℕ) (lam : Fin (r + 1) → ℕ) :
    JointHarmonicWeightSpace n lam →ₗ[ℝ]
      SpherePacking.Fischer.Homogeneous ((r + 1) * n) (∑ i, lam i) where
  toFun p := ⟨(p.val : PolynomialSpace r n),
    youngMultihomogeneous_isHomogeneous lam p.val⟩
  map_add' p q := by
    apply Subtype.ext
    rfl
  map_smul' c p := by
    apply Subtype.ext
    rfl

theorem jointHarmonicWeightHomogeneousEmbedding_injective
    {r : ℕ} (n : ℕ) (lam : Fin (r + 1) → ℕ) :
    Function.Injective (jointHarmonicWeightHomogeneousEmbedding n lam) := by
  intro p q h
  apply Subtype.ext
  apply Subtype.ext
  exact congrArg
    (fun z : SpherePacking.Fischer.Homogeneous
      ((r + 1) * n) (∑ i, lam i) =>
        (z : PolynomialSpace r n)) h

def jointHarmonicWeightCoefficientEmbedding {r : ℕ}
    (n : ℕ) (lam : Fin (r + 1) → ℕ) :
    JointHarmonicWeightSpace n lam →ₗ[ℝ]
      SpherePacking.Fischer.CoefficientSpace
        ((r + 1) * n) (∑ i, lam i) :=
  (SpherePacking.Fischer.coefficientEmbedding
    ((r + 1) * n) (∑ i, lam i)).comp
      (jointHarmonicWeightHomogeneousEmbedding n lam)

theorem jointHarmonicWeightCoefficientEmbedding_injective
    {r : ℕ} (n : ℕ) (lam : Fin (r + 1) → ℕ) :
    Function.Injective
      (jointHarmonicWeightCoefficientEmbedding n lam) :=
  (SpherePacking.Fischer.coefficientEmbedding_injective
    ((r + 1) * n) (∑ i, lam i)).comp
      (jointHarmonicWeightHomogeneousEmbedding_injective n lam)

@[implicit_reducible] def jointHarmonicWeightFischerCore
    {r : ℕ} (n : ℕ) (lam : Fin (r + 1) → ℕ) :
    InnerProductSpace.Core ℝ (JointHarmonicWeightSpace n lam) :=
  SpherePacking.Fischer.embeddingInnerCore
    (jointHarmonicWeightCoefficientEmbedding n lam)
    (jointHarmonicWeightCoefficientEmbedding_injective n lam)

theorem jointHarmonicWeightFischerCore_inner
    {r n : ℕ} (lam : Fin (r + 1) → ℕ)
    (p q : JointHarmonicWeightSpace n lam) :
    (jointHarmonicWeightFischerCore n lam).inner p q =
      SpherePacking.Fischer.polynomialInner ((r + 1) * n)
        (p.val : PolynomialSpace r n)
        (q.val : PolynomialSpace r n) := by
  change
    SpherePacking.Fischer.homogeneousInner
      ((r + 1) * n) (∑ i, lam i)
        (jointHarmonicWeightHomogeneousEmbedding n lam p)
        (jointHarmonicWeightHomogeneousEmbedding n lam q) = _
  exact SpherePacking.Fischer.homogeneousInner_eq_polynomialInner
    ((r + 1) * n) (∑ i, lam i)
    (jointHarmonicWeightHomogeneousEmbedding n lam p)
    (jointHarmonicWeightHomogeneousEmbedding n lam q)

end

noncomputable section

set_option autoImplicit false

open scoped BigOperators InnerProductSpace TensorProduct

theorem traceOperator_pderiv_comm {r n : ℕ}
    (a b row : Fin (r + 1)) (j : Fin n)
    (p : PolynomialSpace r n) :
    traceOperator r n a b
        (MvPolynomial.pderiv (variableIndex row j) p) =
      MvPolynomial.pderiv (variableIndex row j)
        (traceOperator r n a b p) := by
  rw [traceOperator_apply, traceOperator_apply, map_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [SpherePacking.mvPolynomial_pderiv_commute
    (variableIndex b k) (variableIndex row j),
    SpherePacking.mvPolynomial_pderiv_commute
      (variableIndex a k) (variableIndex row j)]

theorem polarization_pderiv_of_ne {r n : ℕ}
    (a b row : Fin (r + 1)) (j : Fin n)
    (hne : a ≠ row) (p : PolynomialSpace r n) :
    polarization r n a b
        (MvPolynomial.pderiv (variableIndex row j) p) =
      MvPolynomial.pderiv (variableIndex row j)
        (polarization r n a b p) := by
  rw [polarization_apply, polarization_apply, map_sum]
  apply Finset.sum_congr rfl
  intro k _
  have hindex : variableIndex a k ≠ variableIndex row j := by
    intro h
    have hpair : (a, k) = (row, j) := variableIndex_injective h
    exact hne (congrArg Prod.fst hpair)
  rw [MvPolynomial.pderiv_mul,
    MvPolynomial.pderiv_X_of_ne hindex]
  simp only [zero_mul, zero_add]
  rw [SpherePacking.mvPolynomial_pderiv_commute
    (variableIndex b k) (variableIndex row j)]

theorem rowEuler_pderiv_of_ne {r n : ℕ}
    (a row : Fin (r + 1)) (j : Fin n)
    (hne : a ≠ row) (p : PolynomialSpace r n) :
    rowEuler r n a (MvPolynomial.pderiv (variableIndex row j) p) =
      MvPolynomial.pderiv (variableIndex row j)
        (rowEuler r n a p) := by
  simpa only [polarization_self] using
    polarization_pderiv_of_ne a a row j hne p

theorem rowEuler_pderiv_self {r n : ℕ}
    (row : Fin (r + 1)) (j : Fin n)
    (p : PolynomialSpace r n) :
    rowEuler r n row
        (MvPolynomial.pderiv (variableIndex row j) p) =
      MvPolynomial.pderiv (variableIndex row j)
          (rowEuler r n row p) -
        MvPolynomial.pderiv (variableIndex row j) p := by
  rw [rowEuler_apply, rowEuler_apply, map_sum]
  have hsplit :
      (∑ k : Fin n,
        MvPolynomial.pderiv (variableIndex row j)
          (MvPolynomial.X (variableIndex row k) *
            MvPolynomial.pderiv (variableIndex row k) p)) =
        (∑ k : Fin n,
          MvPolynomial.X (variableIndex row k) *
            MvPolynomial.pderiv (variableIndex row k)
              (MvPolynomial.pderiv (variableIndex row j) p)) +
          MvPolynomial.pderiv (variableIndex row j) p := by
    simp_rw [MvPolynomial.pderiv_mul]
    simp_rw [SpherePacking.mvPolynomial_pderiv_commute
      (variableIndex row j) (variableIndex row _)]
    rw [Finset.sum_add_distrib]
    have hdelta :
        (∑ k : Fin n,
          MvPolynomial.pderiv (variableIndex row j)
              (MvPolynomial.X (variableIndex row k)) *
            MvPolynomial.pderiv (variableIndex row k) p) =
          MvPolynomial.pderiv (variableIndex row j) p := by
      rw [Finset.sum_eq_single j]
      · simp
      · intro k _ hkj
        have hindex : variableIndex row k ≠ variableIndex row j := by
          intro h
          have hpair : (row, k) = (row, j) := variableIndex_injective h
          exact hkj (congrArg Prod.snd hpair)
        rw [MvPolynomial.pderiv_X_of_ne hindex, zero_mul]
      · simp
    rw [hdelta]
    abel
  rw [hsplit]
  abel

theorem rowDerivative_fischer_inner_sum {r n : ℕ}
    (lam : Fin (r + 1) → ℕ) (row : Fin (r + 1))
    (p q : HarmonicYoungSpace (n := n) lam) :
    (∑ j : Fin n,
      SpherePacking.Fischer.polynomialInner ((r + 1) * n)
        (MvPolynomial.pderiv (variableIndex row j)
          (p : PolynomialSpace r n))
        (MvPolynomial.pderiv (variableIndex row j)
          (q : PolynomialSpace r n))) =
      (lam row : ℝ) * ⟪p, q⟫_ℝ := by
  have hp :=
    ((mem_harmonicYoungSubmodule lam
      (p : PolynomialSpace r n)).mp p.property).2.1 row
  calc
    _ = ∑ j : Fin n,
        SpherePacking.Fischer.polynomialInner ((r + 1) * n)
          (MvPolynomial.X (variableIndex row j) *
            MvPolynomial.pderiv (variableIndex row j)
              (p : PolynomialSpace r n))
          (q : PolynomialSpace r n) := by
      apply Finset.sum_congr rfl
      intro j _
      exact
        (SpherePacking.Fischer.polynomialInner_X_mul
          ((r + 1) * n) (variableIndex row j)
          (MvPolynomial.pderiv (variableIndex row j)
            (p : PolynomialSpace r n))
          (q : PolynomialSpace r n)).symm
    _ = SpherePacking.Fischer.polynomialInner ((r + 1) * n)
        (rowEuler r n row (p : PolynomialSpace r n))
        (q : PolynomialSpace r n) := by
      rw [rowEuler_apply]
      simpa using
        (SpherePacking.Fischer.polynomialInner_sum_left
          ((r + 1) * n) Finset.univ
          (fun j : Fin n =>
            MvPolynomial.X (variableIndex row j) *
              MvPolynomial.pderiv (variableIndex row j)
                (p : PolynomialSpace r n))
          (q : PolynomialSpace r n)).symm
    _ = SpherePacking.Fischer.polynomialInner ((r + 1) * n)
        ((lam row : ℝ) • (p : PolynomialSpace r n))
        (q : PolynomialSpace r n) := by rw [hp]
    _ = (lam row : ℝ) * ⟪p, q⟫_ℝ := by
      rw [SpherePacking.Fischer.polynomialInner_smul_left,
        young_inner_eq_polynomialInner]

theorem youngClebschRaiseLower_trace {r n : ℕ}
    (mu lam : Fin (r + 1) → ℕ)
    (hdeg : (∑ i, mu i) = (∑ i, lam i) + 1)
    (row : Fin (r + 1)) :
    LinearMap.trace ℝ (HarmonicYoungSpace (n := n) lam)
      ((youngClebschRaise (n := n) mu lam hdeg row).adjoint.comp
        (youngClebschRaise (n := n) mu lam hdeg row)) =
      LinearMap.trace ℝ (HarmonicYoungSpace (n := n) mu)
        ((youngClebschLower (n := n) lam mu hdeg row).adjoint.comp
          (youngClebschLower (n := n) lam mu hdeg row)) := by
  rw [youngClebschRaise_adjoint_comp_self,
    youngClebschLower_adjoint_comp_self, map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro j _
  exact (LinearMap.trace_comp_comm'
    (projectedCoordinateLower lam mu hdeg row
      (EuclideanSpace.basisFun (Fin n) ℝ j))
    (projectedCoordinateRaise mu lam hdeg row
      (EuclideanSpace.basisFun (Fin n) ℝ j))).symm

def normalizedYoungClebschRaise {r n : ℕ}
    (mu lam : Fin (r + 1) → ℕ)
    (hdeg : (∑ i, mu i) = (∑ i, lam i) + 1)
    (row : Fin (r + 1)) (c : ℝ) (hc : 0 < c)
    (hgram : ∀ p q : HarmonicYoungSpace (n := n) lam,
      ⟪youngClebschRaise mu lam hdeg row p,
        youngClebschRaise mu lam hdeg row q⟫_ℝ =
          c * ⟪p, q⟫_ℝ) :
    HarmonicYoungSpace (n := n) lam →ₗᵢ[ℝ]
      (SpherePacking.Euclidean n ⊗[ℝ]
        HarmonicYoungSpace (n := n) mu) :=
  SpherePacking.HarmonicCoordinateOperators.normalizedChannelIsometry
    (youngClebschRaise mu lam hdeg row) c hc hgram

def normalizedYoungClebschLower {r n : ℕ}
    (mu lam : Fin (r + 1) → ℕ)
    (hdeg : (∑ i, lam i) = (∑ i, mu i) + 1)
    (row : Fin (r + 1)) (c : ℝ) (hc : 0 < c)
    (hgram : ∀ p q : HarmonicYoungSpace (n := n) lam,
      ⟪youngClebschLower mu lam hdeg row p,
        youngClebschLower mu lam hdeg row q⟫_ℝ =
          c * ⟪p, q⟫_ℝ) :
    HarmonicYoungSpace (n := n) lam →ₗᵢ[ℝ]
      (SpherePacking.Euclidean n ⊗[ℝ]
        HarmonicYoungSpace (n := n) mu) :=
  SpherePacking.HarmonicCoordinateOperators.normalizedChannelIsometry
    (youngClebschLower mu lam hdeg row) c hc hgram

@[simp] theorem normalizedYoungClebschRaise_toLinearMap {r n : ℕ}
    (mu lam : Fin (r + 1) → ℕ)
    (hdeg : (∑ i, mu i) = (∑ i, lam i) + 1)
    (row : Fin (r + 1)) (c : ℝ) (hc : 0 < c)
    (hgram : ∀ p q : HarmonicYoungSpace (n := n) lam,
      ⟪youngClebschRaise mu lam hdeg row p,
        youngClebschRaise mu lam hdeg row q⟫_ℝ =
          c * ⟪p, q⟫_ℝ) :
    (normalizedYoungClebschRaise mu lam hdeg row c hc hgram).toLinearMap =
      (Real.sqrt c)⁻¹ • youngClebschRaise mu lam hdeg row := rfl

@[simp] theorem normalizedYoungClebschLower_toLinearMap {r n : ℕ}
    (mu lam : Fin (r + 1) → ℕ)
    (hdeg : (∑ i, lam i) = (∑ i, mu i) + 1)
    (row : Fin (r + 1)) (c : ℝ) (hc : 0 < c)
    (hgram : ∀ p q : HarmonicYoungSpace (n := n) lam,
      ⟪youngClebschLower mu lam hdeg row p,
        youngClebschLower mu lam hdeg row q⟫_ℝ =
          c * ⟪p, q⟫_ℝ) :
    (normalizedYoungClebschLower mu lam hdeg row c hc hgram).toLinearMap =
      (Real.sqrt c)⁻¹ • youngClebschLower mu lam hdeg row := rfl

end

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 800000

open scoped BigOperators

def youngGramRadialIdeal (r n : ℕ) : Ideal (PolynomialSpace r n) :=
  Ideal.span (Set.range fun ij : Fin (r + 1) × Fin (r + 1) =>
    rowPairingPolynomial (n := n) ij.1 ij.2)

theorem rowPairingPolynomial_mem_youngGramRadialIdeal {r n : ℕ}
    (i j : Fin (r + 1)) :
    rowPairingPolynomial (n := n) i j ∈ youngGramRadialIdeal r n :=
  Ideal.subset_span ⟨(i, j), rfl⟩

theorem polynomialInner_youngGramRadialIdeal_eq_zero_of_traceFree
    {r n : ℕ} (p q : PolynomialSpace r n)
    (hp : ∀ i j : Fin (r + 1), traceOperator r n i j p = 0)
    (hq : q ∈ youngGramRadialIdeal r n) :
    SpherePacking.Fischer.polynomialInner ((r + 1) * n) q p = 0 := by
  classical
  change q ∈ Submodule.span (PolynomialSpace r n)
    (Set.range fun ij : Fin (r + 1) × Fin (r + 1) =>
      rowPairingPolynomial (n := n) ij.1 ij.2) at hq
  have hstrong : ∀ a : PolynomialSpace r n,
      SpherePacking.Fischer.polynomialInner ((r + 1) * n) (a * q) p = 0 := by
    induction hq using Submodule.span_induction with
    | mem g hg =>
        obtain ⟨⟨i, j⟩, rfl⟩ := hg
        intro a
        rw [mul_comm a, polynomialInner_rowPairing_trace i j a p, hp i j]
        simp [SpherePacking.Fischer.polynomialInner]
    | zero =>
        intro a
        simp [SpherePacking.Fischer.polynomialInner]
    | add x y hx hy ihx ihy =>
        intro a
        rw [mul_add, SpherePacking.Fischer.polynomialInner_add_left,
          ihx a, ihy a, add_zero]
    | smul a x hx ih =>
        intro b
        change SpherePacking.Fischer.polynomialInner ((r + 1) * n)
          (b * (a * x)) p = 0
        simpa [mul_assoc] using ih (b * a)
  simpa using hstrong 1

def youngGramRadialWeightSubmodule {r : ℕ}
    (n : ℕ) (lam : Fin (r + 1) → ℕ) :
    Submodule ℝ (youngMultihomogeneousSubmodule n lam) :=
  ((youngGramRadialIdeal r n).restrictScalars ℝ).comap
    (youngMultihomogeneousSubmodule n lam).subtype

abbrev YoungGramRadialWeightQuotient {r : ℕ}
    (n : ℕ) (lam : Fin (r + 1) → ℕ) :=
  (youngMultihomogeneousSubmodule n lam) ⧸
    youngGramRadialWeightSubmodule n lam

def youngMultihomogeneousHomogeneousEmbedding {r : ℕ}
    (n : ℕ) (lam : Fin (r + 1) → ℕ) :
    youngMultihomogeneousSubmodule n lam →ₗ[ℝ]
      SpherePacking.Fischer.Homogeneous
        ((r + 1) * n) (∑ i, lam i) where
  toFun p := ⟨(p : PolynomialSpace r n),
    youngMultihomogeneous_isHomogeneous lam p⟩
  map_add' p q := by
    apply Subtype.ext
    rfl
  map_smul' c p := by
    apply Subtype.ext
    rfl

theorem youngMultihomogeneousHomogeneousEmbedding_injective
    {r : ℕ} (n : ℕ) (lam : Fin (r + 1) → ℕ) :
    Function.Injective (youngMultihomogeneousHomogeneousEmbedding n lam) := by
  intro p q hpq
  apply Subtype.ext
  exact congrArg
    (fun z : SpherePacking.Fischer.Homogeneous
      ((r + 1) * n) (∑ i, lam i) =>
        (z : PolynomialSpace r n)) hpq

def youngMultihomogeneousCoefficientEmbedding {r : ℕ}
    (n : ℕ) (lam : Fin (r + 1) → ℕ) :
    youngMultihomogeneousSubmodule n lam →ₗ[ℝ]
      SpherePacking.Fischer.CoefficientSpace
        ((r + 1) * n) (∑ i, lam i) :=
  (SpherePacking.Fischer.coefficientEmbedding
    ((r + 1) * n) (∑ i, lam i)).comp
      (youngMultihomogeneousHomogeneousEmbedding n lam)

theorem youngMultihomogeneousCoefficientEmbedding_injective
    {r : ℕ} (n : ℕ) (lam : Fin (r + 1) → ℕ) :
    Function.Injective
      (youngMultihomogeneousCoefficientEmbedding n lam) :=
  (SpherePacking.Fischer.coefficientEmbedding_injective
    ((r + 1) * n) (∑ i, lam i)).comp
      (youngMultihomogeneousHomogeneousEmbedding_injective n lam)

@[implicit_reducible] def youngMultihomogeneousFischerCore
    {r : ℕ} (n : ℕ) (lam : Fin (r + 1) → ℕ) :
    InnerProductSpace.Core ℝ (youngMultihomogeneousSubmodule n lam) :=
  SpherePacking.Fischer.embeddingInnerCore
    (youngMultihomogeneousCoefficientEmbedding n lam)
    (youngMultihomogeneousCoefficientEmbedding_injective n lam)

theorem youngMultihomogeneousFischerCore_inner
    {r n : ℕ} (lam : Fin (r + 1) → ℕ)
    (p q : youngMultihomogeneousSubmodule n lam) :
    (youngMultihomogeneousFischerCore n lam).inner p q =
      SpherePacking.Fischer.polynomialInner ((r + 1) * n)
        (p : PolynomialSpace r n) (q : PolynomialSpace r n) := by
  change
    SpherePacking.Fischer.homogeneousInner
      ((r + 1) * n) (∑ i, lam i)
        (youngMultihomogeneousHomogeneousEmbedding n lam p)
        (youngMultihomogeneousHomogeneousEmbedding n lam q) = _
  exact SpherePacking.Fischer.homogeneousInner_eq_polynomialInner
    ((r + 1) * n) (∑ i, lam i)
    (youngMultihomogeneousHomogeneousEmbedding n lam p)
    (youngMultihomogeneousHomogeneousEmbedding n lam q)

theorem rowEuler_variableIndex_X {r n : ℕ}
    (a i : Fin (r + 1)) (k : Fin n) :
    rowEuler r n a (MvPolynomial.X (variableIndex i k)) =
      if a = i then MvPolynomial.X (variableIndex i k) else 0 := by
  by_cases hai : a = i
  · subst i
    simpa only [polarization_self, ↓reduceIte] using
      polarization_X_euler a a a k
  · simpa only [polarization_self, hai, ↓reduceIte] using
      polarization_X_euler a a i k

theorem rowEuler_rowPairingPolynomial {r n : ℕ}
    (a i j : Fin (r + 1)) :
    rowEuler r n a (rowPairingPolynomial (n := n) i j) =
      (if a = i then rowPairingPolynomial (n := n) i j else 0) +
        (if a = j then rowPairingPolynomial (n := n) i j else 0) := by
  classical
  rw [rowPairingPolynomial, map_sum]
  simp_rw [GelfandTsetlin.rowEuler_mul, rowEuler_variableIndex_X]
  by_cases hai : a = i <;> by_cases haj : a = j <;>
    simp [hai, haj, Finset.sum_add_distrib]

theorem rowEuler_pderiv_variableIndex {r n : ℕ}
    (a i : Fin (r + 1)) (k : Fin n) (p : PolynomialSpace r n) :
    rowEuler r n a (MvPolynomial.pderiv (variableIndex i k) p) =
      MvPolynomial.pderiv (variableIndex i k) (rowEuler r n a p) -
        if a = i then MvPolynomial.pderiv (variableIndex i k) p else 0 := by
  classical
  by_cases hai : a = i
  · subst i
    simpa using rowEuler_pderiv_self a k p
  · simp [hai, rowEuler_pderiv_of_ne a i k hai p]

theorem rowEuler_traceOperator_commutator {r n : ℕ}
    (a i j : Fin (r + 1)) (p : PolynomialSpace r n) :
    rowEuler r n a (traceOperator r n i j p) =
      traceOperator r n i j (rowEuler r n a p) -
        (if a = i then traceOperator r n i j p else 0) -
        (if a = j then traceOperator r n i j p else 0) := by
  classical
  rw [traceOperator_apply, map_sum, traceOperator_apply]
  simp_rw [rowEuler_pderiv_variableIndex]
  by_cases hai : a = i
  · subst i
    by_cases haj : a = j
    · subst j
      simp [map_sub, Finset.sum_sub_distrib]
    · simp [haj, Finset.sum_sub_distrib]
  · by_cases haj : a = j
    · subst j
      simp [hai, map_sub, Finset.sum_sub_distrib]
    · simp [hai, haj]

theorem rowEuler_rowPairing_mul_trace {r n : ℕ}
    (a i j : Fin (r + 1)) (p : PolynomialSpace r n) :
    rowEuler r n a
        (rowPairingPolynomial (n := n) i j * traceOperator r n i j p) =
      rowPairingPolynomial (n := n) i j *
        traceOperator r n i j (rowEuler r n a p) := by
  classical
  rw [GelfandTsetlin.rowEuler_mul, rowEuler_rowPairingPolynomial,
    rowEuler_traceOperator_commutator]
  split_ifs <;> ring

theorem rowPairing_mul_trace_mem_youngMultihomogeneousSubmodule
    {r n : ℕ} (lam : Fin (r + 1) → ℕ)
    (p : youngMultihomogeneousSubmodule n lam)
    (i j : Fin (r + 1)) :
    rowPairingPolynomial (n := n) i j *
        traceOperator r n i j (p : PolynomialSpace r n) ∈
      youngMultihomogeneousSubmodule n lam := by
  rw [mem_youngMultihomogeneousSubmodule_iff_rowEuler]
  intro a
  rw [rowEuler_rowPairing_mul_trace,
    youngMultihomogeneous_rowEuler lam p a, map_smul]
  simp

theorem mem_jointHarmonicWeight_iff_gramOrthogonal
    {r n : ℕ} (lam : Fin (r + 1) → ℕ)
    (p : youngMultihomogeneousSubmodule n lam) :
    p ∈ jointHarmonicWeightSubmodule n lam ↔
      ∀ q : youngMultihomogeneousSubmodule n lam,
        q ∈ youngGramRadialWeightSubmodule n lam →
          (youngMultihomogeneousFischerCore n lam).inner q p = 0 := by
  constructor
  · intro hp q hq
    rw [youngMultihomogeneousFischerCore_inner]
    apply polynomialInner_youngGramRadialIdeal_eq_zero_of_traceFree
    · exact (mem_traceFreeSubmodule _).mp hp
    · exact hq
  · intro hp
    rw [mem_jointHarmonicWeightSubmodule, mem_traceFreeSubmodule]
    intro i j
    apply (SpherePacking.Fischer.polynomialInner_self_eq_zero
      ((r + 1) * n) (traceOperator r n i j (p : PolynomialSpace r n))).mp
    rw [← polynomialInner_rowPairing_trace i j]
    let q : youngMultihomogeneousSubmodule n lam :=
      ⟨rowPairingPolynomial (n := n) i j *
          traceOperator r n i j (p : PolynomialSpace r n),
        rowPairing_mul_trace_mem_youngMultihomogeneousSubmodule
          lam p i j⟩
    have hq : q ∈ youngGramRadialWeightSubmodule n lam :=
      (youngGramRadialIdeal r n).mul_mem_right
        (traceOperator r n i j (p : PolynomialSpace r n))
        (rowPairingPolynomial_mem_youngGramRadialIdeal i j)
    simpa [youngMultihomogeneousFischerCore_inner, q] using hp q hq

theorem finrank_jointHarmonicWeight_add_finrank_youngGramRadialWeight
    {r n : ℕ} (lam : Fin (r + 1) → ℕ) :
    Module.finrank ℝ (JointHarmonicWeightSpace n lam) +
        Module.finrank ℝ (youngGramRadialWeightSubmodule n lam) =
      ∏ i : Fin (r + 1), (n + lam i - 1).choose (lam i) := by
  letI : InnerProductSpace.Core ℝ
      (youngMultihomogeneousSubmodule n lam) :=
    youngMultihomogeneousFischerCore n lam
  letI : NormedAddCommGroup (youngMultihomogeneousSubmodule n lam) :=
    InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℝ)
  letI : InnerProductSpace ℝ (youngMultihomogeneousSubmodule n lam) :=
    InnerProductSpace.ofCore
      (inferInstance : PreInnerProductSpace.Core ℝ
        (youngMultihomogeneousSubmodule n lam))
  have horth :
      (youngGramRadialWeightSubmodule n lam)ᗮ =
        jointHarmonicWeightSubmodule n lam := by
    ext p
    rw [Submodule.mem_orthogonal,
      mem_jointHarmonicWeight_iff_gramOrthogonal]
  have h :=
    (youngGramRadialWeightSubmodule n lam).finrank_add_finrank_orthogonal
  rw [horth, finrank_youngMultihomogeneousSubmodule] at h
  change Module.finrank ℝ (youngGramRadialWeightSubmodule n lam) +
      Module.finrank ℝ (JointHarmonicWeightSpace n lam) =
        ∏ i : Fin (r + 1), (n + lam i - 1).choose (lam i) at h
  simpa [Nat.add_comm] using h

theorem finrank_jointHarmonicWeight_eq_finrank_youngGramRadialWeightQuotient
    {r n : ℕ} (lam : Fin (r + 1) → ℕ) :
    Module.finrank ℝ (JointHarmonicWeightSpace n lam) =
      Module.finrank ℝ (YoungGramRadialWeightQuotient n lam) := by
  have horth :=
    finrank_jointHarmonicWeight_add_finrank_youngGramRadialWeight
      (n := n) lam
  have hquot :=
    (youngGramRadialWeightSubmodule n lam).finrank_quotient_add_finrank
  rw [finrank_youngMultihomogeneousSubmodule] at hquot
  change Module.finrank ℝ (YoungGramRadialWeightQuotient n lam) +
      Module.finrank ℝ (youngGramRadialWeightSubmodule n lam) =
        ∏ i : Fin (r + 1), (n + lam i - 1).choose (lam i) at hquot
  omega

end

end HigherHarmonicYoung

noncomputable section

set_option autoImplicit false

open scoped BigOperators InnerProductSpace

namespace HigherYoungSameAxisTraceIdeal

open MetricCodes.Spherical.HigherHarmonicYoung

theorem homogeneousTraceFree_eq_iInf_ker {r n m : ℕ} :
    homogeneousTraceFreeSubmodule r n (m + 2) =
      ⨅ ij : Fin (r + 1) × Fin (r + 1),
        LinearMap.ker (homogeneousRowTrace (n := n) ij.1 ij.2 m) := by
  ext p
  simp only [mem_homogeneousTraceFreeSubmodule, Submodule.mem_iInf,
    LinearMap.mem_ker]
  constructor
  · intro h ij
    apply Subtype.ext
    exact h ij.1 ij.2
  · intro h i j
    exact congrArg (fun q : SpherePacking.Fischer.Homogeneous
      ((r + 1) * n) m => (q : PolynomialSpace r n)) (h (i, j))

theorem simultaneousHarmonicProjection_residual_mem_youngGramRadialIdeal
    {r n m : ℕ}
    (p : SpherePacking.Fischer.Homogeneous ((r + 1) * n) (m + 2)) :
    ((p : PolynomialSpace r n) -
      ((simultaneousHarmonicProjection r n (m + 2) p).val :
        PolynomialSpace r n)) ∈ youngGramRadialIdeal r n := by
  let E := SpherePacking.Fischer.Homogeneous ((r + 1) * n) m
  let F := SpherePacking.Fischer.Homogeneous ((r + 1) * n) (m + 2)
  letI : InnerProductSpace.Core ℝ E :=
    SpherePacking.Fischer.homogeneousInnerCore ((r + 1) * n) m
  letI : NormedAddCommGroup E :=
    InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℝ)
  letI : InnerProductSpace ℝ E :=
    InnerProductSpace.ofCore
      (inferInstance : PreInnerProductSpace.Core ℝ E)
  letI : InnerProductSpace.Core ℝ F :=
    SpherePacking.Fischer.homogeneousInnerCore ((r + 1) * n) (m + 2)
  letI : NormedAddCommGroup F :=
    InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℝ)
  letI : InnerProductSpace ℝ F :=
    InnerProductSpace.ofCore
      (inferInstance : PreInnerProductSpace.Core ℝ F)
  have hadjoint (i j : Fin (r + 1)) :
      (homogeneousRowTrace (n := n) i j m).adjoint =
        homogeneousRowPairingMultiplication (n := n) i j m := by
    symm
    apply (LinearMap.eq_adjoint_iff _ _).mpr
    intro a b
    change
      SpherePacking.Fischer.homogeneousInner ((r + 1) * n) (m + 2)
          (homogeneousRowPairingMultiplication i j m a) b =
        SpherePacking.Fischer.homogeneousInner ((r + 1) * n) m a
          (homogeneousRowTrace i j m b)
    rw [SpherePacking.Fischer.homogeneousInner_eq_polynomialInner,
      SpherePacking.Fischer.homogeneousInner_eq_polynomialInner,
      homogeneousRowPairingMultiplication_apply,
      homogeneousRowTrace_apply]
    exact polynomialInner_rowPairing_trace i j
      (a : PolynomialSpace r n) (b : PolynomialSpace r n)
  let residual : F :=
    p - (simultaneousHarmonicProjection r n (m + 2) p).val
  have horth : residual ∈ (homogeneousTraceFreeSubmodule r n (m + 2))ᗮ := by
    apply (Submodule.mem_orthogonal' _ _).mpr
    intro q hq
    change
      @inner ℝ F _
        (p - (simultaneousHarmonicProjection r n (m + 2) p).val) q = 0
    rw [inner_sub_left]
    change
      SpherePacking.Fischer.homogeneousInner ((r + 1) * n) (m + 2) p q -
        SpherePacking.Fischer.homogeneousInner ((r + 1) * n) (m + 2)
          (simultaneousHarmonicProjection r n (m + 2) p).val q = 0
    rw [SpherePacking.Fischer.homogeneousInner_eq_polynomialInner,
      SpherePacking.Fischer.homogeneousInner_eq_polynomialInner,
      simultaneousHarmonicProjection_polynomialInner p ⟨q, hq⟩]
    exact sub_self _
  rw [homogeneousTraceFree_eq_iInf_ker] at horth
  have hinf := Submodule.iInf_orthogonal
    (fun ij : Fin (r + 1) × Fin (r + 1) =>
      (LinearMap.ker (homogeneousRowTrace (n := n) ij.1 ij.2 m))ᗮ)
  simp_rw [Submodule.orthogonal_orthogonal] at hinf
  rw [hinf, Submodule.orthogonal_orthogonal] at horth
  simp_rw [LinearMap.orthogonal_ker, hadjoint] at horth
  have hle :
      (⨆ ij : Fin (r + 1) × Fin (r + 1),
        LinearMap.range
          (homogeneousRowPairingMultiplication (n := n) ij.1 ij.2 m)) ≤
      ((youngGramRadialIdeal r n).restrictScalars ℝ).comap
        (MvPolynomial.homogeneousSubmodule
          (Fin ((r + 1) * n)) ℝ (m + 2)).subtype := by
    apply iSup_le
    intro ij
    rintro _ ⟨q, rfl⟩
    exact (youngGramRadialIdeal r n).mul_mem_right
      (q : PolynomialSpace r n)
      (rowPairingPolynomial_mem_youngGramRadialIdeal ij.1 ij.2)
  exact hle horth

theorem simultaneousHarmonicProjection_eq_zero_iff_mem_youngGramRadialIdeal
    {r n m : ℕ}
    (p : SpherePacking.Fischer.Homogeneous ((r + 1) * n) (m + 2)) :
    simultaneousHarmonicProjection r n (m + 2) p = 0 ↔
      (p : PolynomialSpace r n) ∈ youngGramRadialIdeal r n := by
  constructor
  · intro hp
    have hresidual :=
      simultaneousHarmonicProjection_residual_mem_youngGramRadialIdeal p
    have hzero :
        (((simultaneousHarmonicProjection r n (m + 2) p).val :
          PolynomialSpace r n)) = 0 :=
      congrArg (fun q : homogeneousTraceFreeSubmodule r n (m + 2) =>
        (q.val : PolynomialSpace r n)) hp
    simpa [hzero] using hresidual
  · intro hp
    apply Subtype.ext
    apply Subtype.ext
    apply (SpherePacking.Fischer.polynomialInner_self_eq_zero
      ((r + 1) * n)
      (((simultaneousHarmonicProjection r n (m + 2) p).val :
        PolynomialSpace r n))).mp
    calc
      SpherePacking.Fischer.polynomialInner ((r + 1) * n)
          (((simultaneousHarmonicProjection r n (m + 2) p).val :
            PolynomialSpace r n))
          (((simultaneousHarmonicProjection r n (m + 2) p).val :
            PolynomialSpace r n)) =
        SpherePacking.Fischer.polynomialInner ((r + 1) * n)
          (p : PolynomialSpace r n)
          (((simultaneousHarmonicProjection r n (m + 2) p).val :
            PolynomialSpace r n)) :=
        simultaneousHarmonicProjection_polynomialInner p
          (simultaneousHarmonicProjection r n (m + 2) p)
      _ = 0 :=
        polynomialInner_youngGramRadialIdeal_eq_zero_of_traceFree
          (((simultaneousHarmonicProjection r n (m + 2) p).val :
            PolynomialSpace r n)) (p : PolynomialSpace r n)
          (simultaneousHarmonicProjection_traceOperator p) hp

end HigherYoungSameAxisTraceIdeal

namespace HigherHarmonicYoung.ArbitraryRankHarmonicBranch

open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherHarmonicYoung.GelfandTsetlin
open MetricCodes.Spherical.HigherYoungBranchingFibres
open MetricCodes.Spherical.HigherYoungSameAxisTraceIdeal
open MetricCodes.Spherical.ThreeRowYoungBranching

theorem simultaneousHarmonicProjection_eq_zero_iff_gramIdeal
    {r n d : ℕ} (hd : 2 ≤ d)
    (p : SpherePacking.Fischer.Homogeneous ((r + 1) * n) d) :
    simultaneousHarmonicProjection r n d p = 0 ↔
      (p : PolynomialSpace r n) ∈ youngGramRadialIdeal r n := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hd
  have hdm : d = m + 2 := by omega
  clear hm
  subst d
  exact simultaneousHarmonicProjection_eq_zero_iff_mem_youngGramRadialIdeal
    (r := r) (n := n) (m := m) p

def harmonicBranchOfHighestWeightSeed
    {E : Type*} [AddCommGroup E] [Module ℝ E]
    {r n : ℕ} (lam : Fin (r + 1) → ℕ)
    (seed : E →ₗ[ℝ]
      homogeneousYoungHighestWeightSubmodule (n := n) lam) :
    E →ₗ[ℝ] HarmonicYoungSpace (n := n) lam :=
  (youngHarmonicLift lam).comp seed

end HigherHarmonicYoung.ArbitraryRankHarmonicBranch

end

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 800000

open scoped BigOperators InnerProductSpace

namespace HigherYoungProjectedRaiseInjectivity

open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherHarmonicYoung.GelfandTsetlin

theorem traceOperator_X_mul_coordinate {r n : ℕ}
    (a b row : Fin (r + 1)) (k : Fin n)
    (p : PolynomialSpace r n) :
    traceOperator r n a b
        (MvPolynomial.X (variableIndex row k) * p) =
      MvPolynomial.X (variableIndex row k) * traceOperator r n a b p +
        (if a = row then MvPolynomial.pderiv (variableIndex b k) p else 0) +
        (if b = row then MvPolynomial.pderiv (variableIndex a k) p else 0) := by
  classical
  simp only [traceOperator_apply, MvPolynomial.pderiv_mul,
    MvPolynomial.pderiv_X, Pi.single_apply,
    variableIndex_eq_iff_harmonicLift,
    map_add, Finset.sum_add_distrib]
  have hconstant (j : Fin n) :
      MvPolynomial.pderiv (variableIndex a j)
        (if row = b ∧ k = j then 1 else 0 : PolynomialSpace r n) = 0 := by
    split_ifs <;> simp
  simp only [hconstant, zero_mul, Finset.sum_const_zero, zero_add]
  have hbdelta :
      (∑ j : Fin n,
        (if row = b ∧ k = j then 1 else 0 : PolynomialSpace r n) *
          MvPolynomial.pderiv (variableIndex a j) p) =
        if b = row then MvPolynomial.pderiv (variableIndex a k) p else 0 := by
    by_cases hb : b = row
    · subst b
      simp
    · have hbr : row ≠ b := Ne.symm hb
      simp [hb, hbr]
  have hadelta :
      (∑ j : Fin n,
        (if row = a ∧ k = j then 1 else 0 : PolynomialSpace r n) *
          MvPolynomial.pderiv (variableIndex b j) p) =
        if a = row then MvPolynomial.pderiv (variableIndex b k) p else 0 := by
    by_cases ha : a = row
    · subst a
      simp
    · have har : row ≠ a := Ne.symm ha
      simp [ha, har]
  rw [hbdelta, hadelta, ← Finset.mul_sum]
  abel

end HigherYoungProjectedRaiseInjectivity

end

namespace HigherHarmonicYoung

noncomputable section

set_option autoImplicit false

open scoped BigOperators

theorem polarization_chain_commutator
    {r n : ℕ} (i j k : Fin (r + 1)) (hik : i ≠ k)
    (p : PolynomialSpace r n) :
    polarization r n i j (polarization r n j k p) =
      polarization r n i k p +
        polarization r n j k (polarization r n i j p) := by
  classical
  have hcross :
      (∑ a : Fin n,
        MvPolynomial.X (variableIndex i a) *
          polarization r n j k
            (MvPolynomial.pderiv (variableIndex j a) p)) =
        ∑ b : Fin n,
          MvPolynomial.X (variableIndex j b) *
            polarization r n i j
              (MvPolynomial.pderiv (variableIndex k b) p) := by
    simp_rw [polarization_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro b _
    apply Finset.sum_congr rfl
    intro a _
    rw [SpherePacking.mvPolynomial_pderiv_commute
      (variableIndex j a) (variableIndex k b) p]
    ring
  have hleft :
      polarization r n i j (polarization r n j k p) =
        polarization r n i k p +
          ∑ a : Fin n,
            MvPolynomial.X (variableIndex i a) *
              polarization r n j k
                (MvPolynomial.pderiv (variableIndex j a) p) := by
    rw [polarization_apply]
    simp_rw [pderiv_polarization_harmonicLift]
    simp [mul_add, Finset.sum_add_distrib, polarization_apply]
  have hright :
      polarization r n j k (polarization r n i j p) =
        ∑ b : Fin n,
          MvPolynomial.X (variableIndex j b) *
            polarization r n i j
              (MvPolynomial.pderiv (variableIndex k b) p) := by
    rw [polarization_apply]
    simp_rw [pderiv_polarization_harmonicLift]
    have hki : k ≠ i := Ne.symm hik
    simp [hki]
  rw [hleft, hright, hcross]

theorem polarization_eq_zero_of_simpleRoots
    {r n : ℕ} (p : PolynomialSpace r n)
    (hsimple : ∀ a : Fin r,
      polarization r n a.castSucc a.succ p = 0)
    (i j : Fin (r + 1)) (hij : i < j) :
    polarization r n i j p = 0 := by
  induction hd : j.val - i.val using Nat.strong_induction_on
      generalizing i j with
  | h d ih =>
    by_cases hstep : j.val = i.val + 1
    · let a : Fin r := ⟨i.val, by omega⟩
      have hfirst : a.castSucc = i := Fin.ext rfl
      have hsecond : a.succ = j := by
        apply Fin.ext
        simpa [a] using hstep.symm
      simpa [hfirst, hsecond] using hsimple a
    · let k : Fin (r + 1) := ⟨i.val + 1, by omega⟩
      have hik : i < k := by
        change i.val < k.val
        dsimp [k]
        omega
      have hkj : k < j := by
        change k.val < j.val
        dsimp [k]
        omega
      have hshort : j.val - k.val < d := by
        dsimp [k]
        omega
      have htail : polarization r n k j p = 0 :=
        ih (j.val - k.val) hshort k j hkj rfl
      let a : Fin r := ⟨i.val, by omega⟩
      have hfirst : a.castSucc = i := Fin.ext rfl
      have hsecond : a.succ = k := Fin.ext rfl
      have hhead : polarization r n i k p = 0 := by
        simpa [hfirst, hsecond] using hsimple a
      have hbracket := polarization_chain_commutator
        i k j (Fin.ne_of_lt hij) p
      rw [htail, map_zero, hhead, map_zero, add_zero] at hbracket
      exact hbracket.symm

end

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1200000

open scoped BigOperators InnerProductSpace

namespace ArbitraryRankLowerRowBranching

open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRankHarmonicBranch
open MetricCodes.Spherical.HigherHarmonicYoung.GelfandTsetlin
open MetricCodes.Spherical.HigherYoungProjectedRaiseInjectivity

theorem polarization_polarization_commutator {r n : ℕ}
    (a b c d : Fin (r + 1)) (p : PolynomialSpace r n) :
    polarization r n a b (polarization r n c d p) =
      polarization r n c d (polarization r n a b p) +
        (if b = c then polarization r n a d p else 0) -
          (if d = a then polarization r n c b p else 0) := by
  classical
  have hcross :
      (∑ k : Fin n,
        MvPolynomial.X (variableIndex a k) *
          polarization r n c d
            (MvPolynomial.pderiv (variableIndex b k) p)) =
        ∑ l : Fin n,
          MvPolynomial.X (variableIndex c l) *
            polarization r n a b
              (MvPolynomial.pderiv (variableIndex d l) p) := by
    simp_rw [polarization_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro l _
    apply Finset.sum_congr rfl
    intro k _
    rw [SpherePacking.mvPolynomial_pderiv_commute
      (variableIndex b k) (variableIndex d l) p]
    ring
  have hleft :
      polarization r n a b (polarization r n c d p) =
        (if b = c then polarization r n a d p else 0) +
          ∑ k : Fin n,
            MvPolynomial.X (variableIndex a k) *
              polarization r n c d
                (MvPolynomial.pderiv (variableIndex b k) p) := by
    rw [polarization_apply]
    simp_rw [pderiv_polarization_harmonicLift, mul_add]
    rw [Finset.sum_add_distrib]
    by_cases hbc : b = c
    · simp [hbc, polarization_apply]
    · simp [hbc]
  have hright :
      polarization r n c d (polarization r n a b p) =
        (if d = a then polarization r n c b p else 0) +
          ∑ l : Fin n,
            MvPolynomial.X (variableIndex c l) *
              polarization r n a b
                (MvPolynomial.pderiv (variableIndex d l) p) := by
    rw [polarization_apply]
    simp_rw [pderiv_polarization_harmonicLift, mul_add]
    rw [Finset.sum_add_distrib]
    by_cases hda : d = a
    · simp [hda, polarization_apply]
    · simp [hda]
  rw [hleft, hright, hcross]
  abel

end ArbitraryRankLowerRowBranching

end

noncomputable section

set_option autoImplicit false

open scoped BigOperators InnerProductSpace

theorem rowAxisPolynomial_smul {r n : ℕ}
    (i : Fin (r + 1)) (c : ℝ)
    (v : SpherePacking.Euclidean n) :
    rowAxisPolynomial i (c • v) = c • rowAxisPolynomial i v := by
  rw [rowAxisPolynomial_eq_sum, rowAxisPolynomial_eq_sum,
    Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro k _
  change
    MvPolynomial.C (c * v k) * MvPolynomial.X (variableIndex i k) =
      c • (MvPolynomial.C (v k) * MvPolynomial.X (variableIndex i k))
  rw [map_mul, MvPolynomial.C_mul']
  exact smul_mul_assoc c _ _

end

noncomputable section

set_option autoImplicit false

open scoped BigOperators InnerProductSpace TensorProduct

namespace MultiplicityFreeClebsch

theorem youngClebschLower_adjoint_tmul {r n : ℕ}
    (mu lam : Fin (r + 1) → ℕ)
    (hdeg : (∑ i, lam i) = (∑ i, mu i) + 1)
    (row : Fin (r + 1))
    (v : SpherePacking.Euclidean n)
    (q : HarmonicYoungSpace (n := n) mu) :
    (youngClebschLower mu lam hdeg row).adjoint
        (v ⊗ₜ[ℝ] q) =
      projectedCoordinateRaise lam mu hdeg row v q := by
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  have hv : (∑ j : Fin n, v j • b j) = v := by
    simpa [b] using b.sum_repr v
  calc
    (youngClebschLower mu lam hdeg row).adjoint (v ⊗ₜ[ℝ] q) =
        (youngClebschLower mu lam hdeg row).adjoint
          ((∑ j : Fin n, v j • b j) ⊗ₜ[ℝ] q) := by rw [hv]
    _ = ∑ j : Fin n,
        v j • (youngClebschLower mu lam hdeg row).adjoint
          (b j ⊗ₜ[ℝ] q) := by
      rw [TensorProduct.sum_tmul, map_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [← TensorProduct.smul_tmul', map_smul]
    _ = ∑ j : Fin n,
        v j • projectedCoordinateRaise lam mu hdeg row (b j) q := by
      apply Finset.sum_congr rfl
      intro j _
      rw [youngClebschLower_adjoint_basis_tmul]
    _ = projectedCoordinateRaiseAxis lam mu hdeg row q
          (∑ j : Fin n, v j • b j) := by
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [map_smul]
      rfl
    _ = projectedCoordinateRaise lam mu hdeg row v q := by rw [hv]; rfl

end MultiplicityFreeClebsch

end

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 800000

open scoped BigOperators InnerProductSpace TensorProduct

namespace FullRankClebschProbabilities

open MetricCodes.Spherical.HigherChannel
open MetricCodes.Spherical.HigherYoungProjectedRaiseInjectivity
open MetricCodes.Spherical.HigherHarmonicYoung.GelfandTsetlin
open MetricCodes.Spherical.HigherHarmonicYoung.MultiplicityFreeClebsch

theorem normalizedYoungClebschLower_adjoint_tmul
    {r n : ℕ}
    (mu lam : Fin (r + 1) → ℕ)
    (hdeg : (∑ i, lam i) = (∑ i, mu i) + 1)
    (row : Fin (r + 1)) (c : ℝ) (hc : 0 < c)
    (hgram : ∀ p q : HarmonicYoungSpace (n := n) lam,
      ⟪youngClebschLower mu lam hdeg row p,
        youngClebschLower mu lam hdeg row q⟫_ℝ =
          c * ⟪p, q⟫_ℝ)
    (v : SpherePacking.Euclidean n)
    (q : HarmonicYoungSpace (n := n) mu) :
    (normalizedYoungClebschLower mu lam hdeg row c hc hgram).adjoint
        (v ⊗ₜ[ℝ] q) =
      (Real.sqrt c)⁻¹ •
        projectedCoordinateRaise lam mu hdeg row v q := by
  apply ext_inner_left ℝ
  intro w
  calc
    ⟪w, (normalizedYoungClebschLower mu lam hdeg row c hc hgram).adjoint
        (v ⊗ₜ[ℝ] q)⟫_ℝ =
      ⟪normalizedYoungClebschLower mu lam hdeg row c hc hgram w,
        v ⊗ₜ[ℝ] q⟫_ℝ :=
      LinearMap.adjoint_inner_right
        (normalizedYoungClebschLower mu lam hdeg row c hc hgram).toLinearMap
        w (v ⊗ₜ[ℝ] q)
    _ = (Real.sqrt c)⁻¹ *
      ⟪youngClebschLower mu lam hdeg row w, v ⊗ₜ[ℝ] q⟫_ℝ := by
      change
        ⟪((normalizedYoungClebschLower mu lam hdeg row c hc hgram).toLinearMap)
          w, v ⊗ₜ[ℝ] q⟫_ℝ = _
      rw [normalizedYoungClebschLower_toLinearMap,
        LinearMap.smul_apply, real_inner_smul_left]
    _ = (Real.sqrt c)⁻¹ *
      ⟪w, (youngClebschLower mu lam hdeg row).adjoint
        (v ⊗ₜ[ℝ] q)⟫_ℝ := by
      rw [← LinearMap.adjoint_inner_right]
      rfl
    _ = (Real.sqrt c)⁻¹ *
      ⟪w, projectedCoordinateRaise lam mu hdeg row v q⟫_ℝ := by
      rw [youngClebschLower_adjoint_tmul]
    _ = ⟪w, (Real.sqrt c)⁻¹ •
        projectedCoordinateRaise lam mu hdeg row v q⟫_ℝ :=
      (real_inner_smul_right _ _ _).symm

theorem normalizedYoungClebschRaise_adjoint_tmul
    {r n : ℕ}
    (mu lam : Fin (r + 1) → ℕ)
    (hdeg : (∑ i, mu i) = (∑ i, lam i) + 1)
    (row : Fin (r + 1)) (c : ℝ) (hc : 0 < c)
    (hgram : ∀ p q : HarmonicYoungSpace (n := n) lam,
      ⟪youngClebschRaise mu lam hdeg row p,
        youngClebschRaise mu lam hdeg row q⟫_ℝ =
          c * ⟪p, q⟫_ℝ)
    (v : SpherePacking.Euclidean n)
    (q : HarmonicYoungSpace (n := n) mu) :
    (normalizedYoungClebschRaise mu lam hdeg row c hc hgram).adjoint
        (v ⊗ₜ[ℝ] q) =
      (Real.sqrt c)⁻¹ •
        projectedCoordinateLower lam mu hdeg row v q := by
  apply ext_inner_left ℝ
  intro w
  calc
    ⟪w, (normalizedYoungClebschRaise mu lam hdeg row c hc hgram).adjoint
        (v ⊗ₜ[ℝ] q)⟫_ℝ =
      ⟪normalizedYoungClebschRaise mu lam hdeg row c hc hgram w,
        v ⊗ₜ[ℝ] q⟫_ℝ :=
      LinearMap.adjoint_inner_right
        (normalizedYoungClebschRaise mu lam hdeg row c hc hgram).toLinearMap
        w (v ⊗ₜ[ℝ] q)
    _ = (Real.sqrt c)⁻¹ *
      ⟪youngClebschRaise mu lam hdeg row w, v ⊗ₜ[ℝ] q⟫_ℝ := by
      change
        ⟪((normalizedYoungClebschRaise mu lam hdeg row c hc hgram).toLinearMap)
          w, v ⊗ₜ[ℝ] q⟫_ℝ = _
      rw [normalizedYoungClebschRaise_toLinearMap,
        LinearMap.smul_apply, real_inner_smul_left]
    _ = (Real.sqrt c)⁻¹ *
      ⟪w, (youngClebschRaise mu lam hdeg row).adjoint
        (v ⊗ₜ[ℝ] q)⟫_ℝ := by
      rw [← LinearMap.adjoint_inner_right]
      rfl
    _ = (Real.sqrt c)⁻¹ *
      ⟪w, projectedCoordinateLower lam mu hdeg row v q⟫_ℝ := by
      rw [youngClebschRaise_adjoint_tmul]
    _ = ⟪w, (Real.sqrt c)⁻¹ •
        projectedCoordinateLower lam mu hdeg row v q⟫_ℝ :=
      (real_inner_smul_right _ _ _).symm

end FullRankClebschProbabilities

end

end HigherHarmonicYoung

namespace HigherChannel

noncomputable section

open scoped BigOperators

def raiseWeight {r : ℕ} (lam : Fin (r + 1) → ℕ)
    (ℓ : Fin (r + 1)) : Fin (r + 1) → ℕ :=
  Function.update lam ℓ (lam ℓ + 1)

@[simp] theorem ambientShift_raiseWeight_self {r n : ℕ}
    (lam : Fin (r + 1) → ℕ) (ℓ : Fin (r + 1)) :
    ambientShift n (raiseWeight lam ℓ) ℓ = ambientShift n lam ℓ + 1 := by
  simp [ambientShift, raiseWeight]
  ring

@[simp] theorem ambientShift_raiseWeight_other {r n : ℕ}
    (lam : Fin (r + 1) → ℕ) (ℓ j : Fin (r + 1)) (hj : j ≠ ℓ) :
    ambientShift n (raiseWeight lam ℓ) j = ambientShift n lam j := by
  simp [ambientShift, raiseWeight, hj]

def weylEdgeRatio {r : ℕ} (n : ℕ)
    (lam : Fin (r + 1) → ℕ) (ℓ : Fin (r + 1)) : ℝ :=
  let L := ambientShift n lam ℓ
  let rho := wallShift n r
  ((L + 1) * (L + rho) / (L * (L + 1 - rho))) *
    ∏ q : Fin r,
      (((L + 1) ^ 2 - ambientShift n lam (ℓ.succAbove q) ^ 2) /
        (L ^ 2 - ambientShift n lam (ℓ.succAbove q) ^ 2))

theorem plusProbability_eq_weylEdgeRatio_mul_minus {r n : ℕ}
    {lam : Fin (r + 1) → ℕ} {mu : Fin r → ℕ}
    (ℓ : Fin (r + 1))
    (h : FiniteInterlacing n lam mu)
    (hraise : FiniteInterlacing n (raiseWeight lam ℓ) mu) :
    plusProbability n lam mu ℓ =
      weylEdgeRatio n lam ℓ *
        minusProbability n (raiseWeight lam ℓ) mu ℓ := by
  have hL : ambientShift n lam ℓ ≠ 0 := (h.ambientShift_pos ℓ).ne'
  have hLp : ambientShift n lam ℓ + 1 ≠ 0 := by
    linarith [h.ambientShift_pos ℓ]
  have hwall : ambientShift n lam ℓ + 1 - wallShift n r ≠ 0 := by
    have hle := h.wallShift_le_ambientShift ℓ
    linarith
  have hbase :
      (∏ q : Fin r,
        (ambientShift n lam ℓ ^ 2 -
          ambientShift n lam (ℓ.succAbove q) ^ 2)) ≠ 0 := by
    intro hz
    apply h.activeDenominator_ne_zero ℓ
    simp [activeDenominator, hz]
  have htarget :
      (∏ q : Fin r,
        ((ambientShift n lam ℓ + 1) ^ 2 -
          ambientShift n lam (ℓ.succAbove q) ^ 2)) ≠ 0 := by
    intro hz
    apply hraise.activeDenominator_ne_zero ℓ
    unfold activeDenominator
    simp_rw [ambientShift_raiseWeight_self,
      ambientShift_raiseWeight_other lam ℓ _ (Fin.succAbove_ne ℓ _)]
    rw [hz]
    ring
  unfold plusProbability minusProbability weylEdgeRatio activeDenominator
  simp_rw [ambientShift_raiseWeight_self,
    ambientShift_raiseWeight_other lam ℓ _ (Fin.succAbove_ne ℓ _)]
  have hstabilizer :
      (∏ m : Fin r,
        ((ambientShift n lam ℓ + 1 - 1 / 2) ^ 2 -
          stabilizerShift n mu m ^ 2)) =
      ∏ m : Fin r,
        ((ambientShift n lam ℓ + 1 / 2) ^ 2 -
          stabilizerShift n mu m ^ 2) := by
    apply Finset.prod_congr rfl
    intro m _
    ring
  rw [hstabilizer, Finset.prod_div_distrib]
  field_simp [hL, hLp, hwall, hbase, htarget]

theorem FiniteInterlacing.antitone_ambient {r n : ℕ}
    {lam : Fin (r + 1) → ℕ} {mu : Fin r → ℕ}
    (h : FiniteInterlacing n lam mu) : Antitone lam := by
  apply Fin.antitone_iff_succ_le.mpr
  intro i
  exact (h.2 i).2.trans (h.2 i).1

def pairEdgeRatio {r : ℕ}
    (L : Fin (r + 1) → ℝ) (ℓ j : Fin (r + 1)) : ℝ :=
  ((L ℓ + 1) ^ 2 - L j ^ 2) / (L ℓ ^ 2 - L j ^ 2)

theorem pairFactor_eq_shifted {r n : ℕ}
    (lam : Fin (r + 1) → ℕ) (i j : Fin (r + 1)) :
    HigherHierarchy.Weyl.pairFactor n lam i j =
      ((ambientShift n lam i - ambientShift n lam j) /
        ((j.val : ℝ) - (i.val : ℝ))) *
      ((ambientShift n lam i + ambientShift n lam j) /
        ((n : ℝ) - (i.val : ℝ) - (j.val : ℝ) - 2)) := by
  unfold HigherHierarchy.Weyl.pairFactor ambientShift
  congr 1 <;> congr 1 <;> ring

theorem pairFactor_raiseWeight {r n : ℕ}
    {lam : Fin (r + 1) → ℕ} {mu : Fin r → ℕ}
    (ℓ i j : Fin (r + 1)) (hij : i < j)
    (h : FiniteInterlacing n lam mu) :
    HigherHierarchy.Weyl.pairFactor n (raiseWeight lam ℓ) i j =
      HigherHierarchy.Weyl.pairFactor n lam i j *
        (if i = ℓ then pairEdgeRatio (ambientShift n lam) ℓ j
          else if j = ℓ then pairEdgeRatio (ambientShift n lam) ℓ i
          else 1) := by
  have hidx : (j.val : ℝ) - (i.val : ℝ) ≠ 0 := by
    have hij' : (i.val : ℝ) < j.val := by exact_mod_cast hij
    linarith
  have hsum :=
    (HigherHierarchy.Weyl.sumDenominator_pos h.1 i j).ne'
  by_cases hi : i = ℓ
  · subst i
    have hj : j ≠ ℓ := ne_of_gt hij
    have hcoord :
        ambientShift n lam ℓ ^ 2 - ambientShift n lam j ^ 2 ≠ 0 := by
      have hlt := h.ambientShift_strictAnti hij
      nlinarith [h.ambientShift_pos ℓ, h.ambientShift_pos j]
    rw [pairFactor_eq_shifted, pairFactor_eq_shifted]
    simp [pairEdgeRatio, ambientShift_raiseWeight_self,
      ambientShift_raiseWeight_other lam ℓ j hj]
    field_simp [hidx, hsum, hcoord]
    ring
  · by_cases hj : j = ℓ
    · subst j
      have hcoord :
          ambientShift n lam ℓ ^ 2 - ambientShift n lam i ^ 2 ≠ 0 := by
        have hlt := h.ambientShift_strictAnti hij
        nlinarith [h.ambientShift_pos i, h.ambientShift_pos ℓ]
      rw [pairFactor_eq_shifted, pairFactor_eq_shifted]
      simp [pairEdgeRatio, ambientShift_raiseWeight_self,
        ambientShift_raiseWeight_other lam ℓ i hi, hi]
      field_simp [hidx, hsum, hcoord]
      ring
    · rw [pairFactor_eq_shifted, pairFactor_eq_shifted]
      simp [ambientShift_raiseWeight_other lam ℓ i hi,
        ambientShift_raiseWeight_other lam ℓ j hj, hi, hj]

theorem incidentPairProduct {r : ℕ}
    (ℓ : Fin (r + 1)) (w : Fin (r + 1) → ℝ) :
    (∏ i : Fin (r + 1), ∏ j : Fin (r + 1),
      if i < j then
        (if i = ℓ then w j else if j = ℓ then w i else 1)
      else 1) =
        ∏ j ∈ Finset.univ.erase ℓ, w j := by
  classical
  let p : (Fin (r + 1) × Fin (r + 1)) → Prop :=
    fun z => z.1 < z.2 ∧ (z.1 = ℓ ∨ z.2 = ℓ)
  let other : (Fin (r + 1) × Fin (r + 1)) → Fin (r + 1) :=
    fun z => if z.1 = ℓ then z.2 else z.1
  have hrewrite :
      (∏ i : Fin (r + 1), ∏ j : Fin (r + 1),
        if i < j then
          (if i = ℓ then w j else if j = ℓ then w i else 1)
        else 1) =
      ∏ z ∈ (Finset.univ : Finset (Fin (r + 1) × Fin (r + 1))).filter p,
        w (other z) := by
    rw [Finset.prod_filter]
    rw [Fintype.prod_prod_type]
    apply Finset.prod_congr rfl
    intro i _
    apply Finset.prod_congr rfl
    intro j _
    dsimp [p, other]
    by_cases hij : i < j <;> by_cases hi : i = ℓ <;>
      by_cases hj : j = ℓ <;> simp [hij, hi, hj]
  rw [hrewrite]
  symm
  refine Finset.prod_bij
    (fun j _ => if j < ℓ then (j, ℓ) else (ℓ, j))
    (fun j hj => ?_) (fun i hi j hj hij => ?_)
    (fun z hz => ?_) (fun j hj => ?_)
  · have hne : j ≠ ℓ := (Finset.mem_erase.mp hj).1
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    dsimp [p]
    split_ifs with hlt
    · exact ⟨hlt, Or.inr rfl⟩
    · exact ⟨lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm hne), Or.inl rfl⟩
  · have hi' : i ≠ ℓ := (Finset.mem_erase.mp hi).1
    have hj' : j ≠ ℓ := (Finset.mem_erase.mp hj).1
    split_ifs at hij with hil hjl
    · exact congrArg Prod.fst hij
    · exact False.elim (hi' (congrArg Prod.fst hij))
    · exact False.elim (hj' (congrArg Prod.fst hij).symm)
    · exact congrArg Prod.snd hij
  · rcases z with ⟨a, b⟩
    obtain ⟨hab, hside⟩ := (Finset.mem_filter.mp hz).2
    rcases hside with ha | hb
    · change a = ℓ at ha
      change a < b at hab
      subst a
      refine ⟨b, ?_, ?_⟩
      · simp [ne_of_gt hab]
      · have hnot : ¬b < ℓ := not_lt_of_ge hab.le
        simp [hnot]
    · change b = ℓ at hb
      change a < b at hab
      subst b
      refine ⟨a, ?_, ?_⟩
      · simp [ne_of_lt hab]
      · simp [hab]
  · dsimp [other]
    by_cases hlt : j < ℓ
    · simp [hlt, ne_of_lt hlt]
    · simp [hlt]

def rowEdgeRatio {r : ℕ} (n : ℕ)
    (lam : Fin (r + 1) → ℕ) (ℓ : Fin (r + 1)) : ℝ :=
  let L := ambientShift n lam ℓ
  let rho := wallShift n r
  ((L + 1) * (L + rho)) / (L * (L + 1 - rho))

theorem tailLength_cast_eq_shifted {r n : ℕ}
    (hn : 2 * r + 4 ≤ n)
    (lam : Fin (r + 1) → ℕ) (ℓ : Fin (r + 1)) :
    (lam ℓ : ℝ) +
        (HigherHierarchy.Weyl.tailLength n r ℓ : ℝ) + 1 =
      ambientShift n lam ℓ + wallShift n r := by
  have hℓ : ℓ.val ≤ r := by omega
  have h₁ : ℓ.val ≤ n := by omega
  have h₂ : r ≤ n - ℓ.val := by omega
  have h₃ : 3 ≤ n - ℓ.val - r := by omega
  unfold HigherHierarchy.Weyl.tailLength ambientShift wallShift
  rw [Nat.cast_sub h₃, Nat.cast_sub h₂, Nat.cast_sub h₁]
  push_cast
  ring

theorem rowTail_cast_eq_shifted {r n : ℕ}
    (lam : Fin (r + 1) → ℕ) (ℓ : Fin (r + 1)) :
    (lam ℓ : ℝ) + (HigherHierarchy.Weyl.rowTail ℓ : ℝ) + 1 =
      ambientShift n lam ℓ + 1 - wallShift n r := by
  have hℓ : ℓ.val ≤ r := by omega
  unfold HigherHierarchy.Weyl.rowTail ambientShift wallShift
  rw [Nat.cast_sub hℓ]
  ring

theorem rowFactor_raiseWeight_self {r n : ℕ}
    {lam : Fin (r + 1) → ℕ} {mu : Fin r → ℕ}
    (h : FiniteInterlacing n lam mu) (ℓ : Fin (r + 1)) :
    HigherHierarchy.Weyl.rowFactor n (raiseWeight lam ℓ) ℓ =
      HigherHierarchy.Weyl.rowFactor n lam ℓ * rowEdgeRatio n lam ℓ := by
  have hrow :=
    HigherHierarchy.Weyl.rowFactor_update_succ_self h.1 lam ℓ
  change HigherHierarchy.Weyl.rowFactor n
    (Function.update lam ℓ (lam ℓ + 1)) ℓ = _
  rw [hrow]
  rw [tailLength_cast_eq_shifted h.1 lam ℓ,
    rowTail_cast_eq_shifted (n := n) lam ℓ]
  have hL : ambientShift n lam ℓ ≠ 0 :=
    (h.ambientShift_pos ℓ).ne'
  have hlin :
      2 * (lam ℓ : ℝ) + (n : ℝ) -
        2 * ((ℓ.val + 1 : ℕ) : ℝ) ≠ 0 := by
    push_cast
    intro hz
    apply hL
    unfold ambientShift
    linarith
  have hlinearRatio :
      (2 * (lam ℓ : ℝ) + (n : ℝ) -
        2 * ((ℓ.val + 1 : ℕ) : ℝ) + 2) /
        (2 * (lam ℓ : ℝ) + (n : ℝ) -
          2 * ((ℓ.val + 1 : ℕ) : ℝ)) =
        (ambientShift n lam ℓ + 1) / ambientShift n lam ℓ := by
    apply (div_eq_div_iff hlin hL).2
    unfold ambientShift
    push_cast
    ring
  rw [hlinearRatio]
  unfold rowEdgeRatio
  rw [mul_assoc, ← mul_div_mul_comm]

theorem rowFactor_raiseWeight_other {r n : ℕ}
    (lam : Fin (r + 1) → ℕ) (ℓ i : Fin (r + 1)) (hi : i ≠ ℓ) :
    HigherHierarchy.Weyl.rowFactor n (raiseWeight lam ℓ) i =
      HigherHierarchy.Weyl.rowFactor n lam i := by
  exact HigherHierarchy.Weyl.rowFactor_update_succ_ne n lam ℓ i hi

theorem rowFactorProduct_raiseWeight {r n : ℕ}
    {lam : Fin (r + 1) → ℕ} {mu : Fin r → ℕ}
    (h : FiniteInterlacing n lam mu) (ℓ : Fin (r + 1)) :
    (∏ i : Fin (r + 1),
      HigherHierarchy.Weyl.rowFactor n (raiseWeight lam ℓ) i) =
      (∏ i : Fin (r + 1), HigherHierarchy.Weyl.rowFactor n lam i) *
        rowEdgeRatio n lam ℓ := by
  classical
  calc
    (∏ i : Fin (r + 1),
      HigherHierarchy.Weyl.rowFactor n (raiseWeight lam ℓ) i) =
      ∏ i : Fin (r + 1),
        (HigherHierarchy.Weyl.rowFactor n lam i *
          if i = ℓ then rowEdgeRatio n lam ℓ else 1) := by
        apply Finset.prod_congr rfl
        intro i _
        by_cases hi : i = ℓ
        · subst i
          simp [rowFactor_raiseWeight_self h ℓ]
        · simp [rowFactor_raiseWeight_other lam ℓ i hi, hi]
    _ = (∏ i : Fin (r + 1), HigherHierarchy.Weyl.rowFactor n lam i) *
          ∏ i : Fin (r + 1), if i = ℓ then rowEdgeRatio n lam ℓ else 1 := by
        rw [Finset.prod_mul_distrib]
    _ = (∏ i : Fin (r + 1), HigherHierarchy.Weyl.rowFactor n lam i) *
          rowEdgeRatio n lam ℓ := by simp

theorem pairEdgeRatio_prod_erase_eq {r : ℕ}
    (L : Fin (r + 1) → ℝ) (ℓ : Fin (r + 1)) :
    (∏ j ∈ Finset.univ.erase ℓ, pairEdgeRatio L ℓ j) =
      ∏ q : Fin r, pairEdgeRatio L ℓ (ℓ.succAbove q) := by
  classical
  symm
  refine Finset.prod_bij (fun j _ => ℓ.succAbove j)
    (fun j _ => ?_) (fun i _ j _ hij => ?_) (fun j hj => ?_)
    (fun _ _ => rfl)
  · simp [Fin.succAbove_ne]
  · exact Fin.succAbove_right_injective hij
  · obtain ⟨hj', _⟩ := Finset.mem_erase.mp hj
    obtain ⟨i, hi⟩ := Fin.exists_succAbove_eq hj'
    exact ⟨i, Finset.mem_univ i, hi⟩

theorem pairFactorProduct_raiseWeight {r n : ℕ}
    {lam : Fin (r + 1) → ℕ} {mu : Fin r → ℕ}
    (ℓ : Fin (r + 1))
    (h : FiniteInterlacing n lam mu) :
    (∏ i : Fin (r + 1), ∏ j : Fin (r + 1),
      if i < j then
        HigherHierarchy.Weyl.pairFactor n (raiseWeight lam ℓ) i j
      else 1) =
      (∏ i : Fin (r + 1), ∏ j : Fin (r + 1),
        if i < j then HigherHierarchy.Weyl.pairFactor n lam i j else 1) *
      ∏ q : Fin r,
        pairEdgeRatio (ambientShift n lam) ℓ (ℓ.succAbove q) := by
  classical
  calc
    (∏ i : Fin (r + 1), ∏ j : Fin (r + 1),
      if i < j then
        HigherHierarchy.Weyl.pairFactor n (raiseWeight lam ℓ) i j
      else 1) =
      ∏ i : Fin (r + 1), ∏ j : Fin (r + 1),
        ((if i < j then HigherHierarchy.Weyl.pairFactor n lam i j else 1) *
          (if i < j then
            (if i = ℓ then pairEdgeRatio (ambientShift n lam) ℓ j
              else if j = ℓ then pairEdgeRatio (ambientShift n lam) ℓ i
              else 1)
          else 1)) := by
        apply Finset.prod_congr rfl
        intro i _
        apply Finset.prod_congr rfl
        intro j _
        by_cases hij : i < j
        · simp only [if_pos hij]
          exact pairFactor_raiseWeight ℓ i j hij h
        · simp [hij]
    _ = (∏ i : Fin (r + 1), ∏ j : Fin (r + 1),
          if i < j then HigherHierarchy.Weyl.pairFactor n lam i j else 1) *
        (∏ i : Fin (r + 1), ∏ j : Fin (r + 1),
          if i < j then
            (if i = ℓ then pairEdgeRatio (ambientShift n lam) ℓ j
              else if j = ℓ then pairEdgeRatio (ambientShift n lam) ℓ i
              else 1)
          else 1) := by
        simp_rw [Finset.prod_mul_distrib]
    _ = (∏ i : Fin (r + 1), ∏ j : Fin (r + 1),
          if i < j then HigherHierarchy.Weyl.pairFactor n lam i j else 1) *
        ∏ j ∈ Finset.univ.erase ℓ,
          pairEdgeRatio (ambientShift n lam) ℓ j := by
        rw [incidentPairProduct]
    _ = _ := by rw [pairEdgeRatio_prod_erase_eq]

theorem weylDimension_raiseWeight {r n : ℕ}
    {lam : Fin (r + 1) → ℕ} {mu : Fin r → ℕ}
    (ℓ : Fin (r + 1))
    (h : FiniteInterlacing n lam mu) :
    HigherHierarchy.Weyl.dimension n (raiseWeight lam ℓ) =
      HigherHierarchy.Weyl.dimension n lam * weylEdgeRatio n lam ℓ := by
  unfold HigherHierarchy.Weyl.dimension
  rw [rowFactorProduct_raiseWeight h ℓ,
    pairFactorProduct_raiseWeight ℓ h]
  unfold weylEdgeRatio rowEdgeRatio pairEdgeRatio
  ring

theorem actual_weyl_detailed_balance {r n : ℕ}
    {lam : Fin (r + 1) → ℕ} {mu : Fin r → ℕ}
    (ℓ : Fin (r + 1))
    (h : FiniteInterlacing n lam mu)
    (hraise : FiniteInterlacing n (raiseWeight lam ℓ) mu) :
    HigherHierarchy.Weyl.dimension n lam * plusProbability n lam mu ℓ =
      HigherHierarchy.Weyl.dimension n (raiseWeight lam ℓ) *
        minusProbability n (raiseWeight lam ℓ) mu ℓ := by
  rw [plusProbability_eq_weylEdgeRatio_mul_minus ℓ h hraise,
    weylDimension_raiseWeight ℓ h]
  ring

end

noncomputable section

set_option autoImplicit false

open Filter Topology
open scoped BigOperators Topology
open MetricCodes.Spherical.HigherHierarchy

def flooredCoordinates {I : Type*} (a : I → ℝ) (n : ℕ) : I → ℕ :=
  fun i => ⌊a i * (n : ℝ)⌋₊

theorem tendsto_flooredCoordinates_ratio {I : Type*}
    (a : I → ℝ) (i : I) (ha : 0 ≤ a i) :
    Tendsto
      (fun n : ℕ => (flooredCoordinates a n i : ℝ) / (n : ℝ))
      atTop (𝓝 (a i)) := by
  simpa [flooredCoordinates, Function.comp_def] using
    (tendsto_nat_floor_mul_div_atTop ha).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))

theorem tendsto_wallShift_div (r : ℕ) :
    Tendsto (fun n : ℕ => wallShift n r / (n : ℝ))
      atTop (𝓝 (1 / 2 : ℝ)) := by
  have hdimension := SpherePacking.tendsto_natCast_div_self
  have hrow := tendsto_const_div_atTop_nhds_zero_nat ((r : ℝ) + 1)
  convert (hdimension.div_const (2 : ℝ)).sub hrow using 1
  · ext n
    simp only [wallShift, div_eq_mul_inv]
    ring
  · ring_nf

end

end HigherChannel

noncomputable section

set_option autoImplicit false

open Filter Topology
open scoped BigOperators Matrix Topology

namespace HigherHierarchyBoxSpectral

open MetricCodes.Spherical.HigherHierarchy
open MetricCodes.Spherical.HigherChannel

abbrev BoxVertex (r m : ℕ) := Fin (r + 1) → Fin (m + 1)

def nextVertex {r m : ℕ} (v : BoxVertex r m)
    (i : Fin (r + 1)) (h : (v i).val < m) : BoxVertex r m :=
  Function.update v i ⟨(v i).val + 1, by omega⟩

def forwardMatrix {r m : ℕ}
    (edge : BoxVertex r m → Fin (r + 1) → ℝ) :
    Matrix (BoxVertex r m) (BoxVertex r m) ℝ :=
  fun v w =>
    ∑ i : Fin (r + 1),
      if h : (v i).val < m then
        if w = nextVertex v i h then edge v i else 0
      else 0

def adjacencyMatrix {r m : ℕ}
    (edge : BoxVertex r m → Fin (r + 1) → ℝ) :
    Matrix (BoxVertex r m) (BoxVertex r m) ℝ :=
  forwardMatrix edge + (forwardMatrix edge)ᵀ

theorem adjacencyMatrix_transpose {r m : ℕ}
    (edge : BoxVertex r m → Fin (r + 1) → ℝ) :
    (adjacencyMatrix edge)ᵀ = adjacencyMatrix edge := by
  simp [adjacencyMatrix, add_comm]

theorem boxVertex_card (r m : ℕ) :
    Fintype.card (BoxVertex r m) = (m + 1) ^ (r + 1) := by
  simp

theorem upperFace_card {r m : ℕ} (i : Fin (r + 1)) :
    ((Finset.univ : Finset (BoxVertex r m)).filter
      (fun v => v i = Fin.last m)).card = (m + 1) ^ r := by
  classical
  simpa using
    (Fintype.card_filter_piFinset_const_eq_of_mem
      (Finset.univ : Finset (Fin (m + 1))) i
        (Finset.mem_univ (Fin.last m)))

theorem forwardFace_card {r m : ℕ} (i : Fin (r + 1)) :
    ((Finset.univ : Finset (BoxVertex r m)).filter
      (fun v => (v i).val < m)).card = m * (m + 1) ^ r := by
  classical
  have hcomplement :
      ((Finset.univ : Finset (BoxVertex r m)).filter
        (fun v => v i = Fin.last m)).card +
        ((Finset.univ : Finset (BoxVertex r m)).filter
          (fun v => ¬ v i = Fin.last m)).card =
          (Finset.univ : Finset (BoxVertex r m)).card :=
    Finset.card_filter_add_card_filter_not _
  have hfilter :
      (Finset.univ : Finset (BoxVertex r m)).filter
          (fun v => ¬ v i = Fin.last m) =
        (Finset.univ : Finset (BoxVertex r m)).filter
          (fun v => (v i).val < m) := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hne
      have hle := (v i).isLt
      have hval : (v i).val ≠ m := by
        intro heq
        exact hne (Fin.ext heq)
      omega
    · intro hlt heq
      have hval := congrArg Fin.val heq
      simp at hval
      omega
  rw [upperFace_card, hfilter] at hcomplement
  have hfull :
      (Finset.univ : Finset (BoxVertex r m)).card =
        (m + 1) ^ (r + 1) := boxVertex_card r m
  rw [hfull] at hcomplement
  have hfactor :
      (m + 1) ^ (r + 1) =
        (m + 1) ^ r + m * (m + 1) ^ r := by
    rw [pow_succ]
    ring
  omega

theorem forwardMatrix_sum {r m : ℕ}
    (edge : BoxVertex r m → Fin (r + 1) → ℝ) :
    (∑ v : BoxVertex r m, ∑ w : BoxVertex r m,
      forwardMatrix edge v w) =
      ∑ v : BoxVertex r m, ∑ i : Fin (r + 1),
        if (v i).val < m then edge v i else 0 := by
  classical
  unfold forwardMatrix
  apply Finset.sum_congr rfl
  intro v _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : (v i).val < m
  · simp [h]
  · simp [h]

theorem adjacencyMatrix_sum {r m : ℕ}
    (edge : BoxVertex r m → Fin (r + 1) → ℝ) :
    (∑ v : BoxVertex r m, ∑ w : BoxVertex r m,
      adjacencyMatrix edge v w) =
      2 * ∑ v : BoxVertex r m, ∑ i : Fin (r + 1),
        if (v i).val < m then edge v i else 0 := by
  classical
  have htranspose :
      (∑ v : BoxVertex r m, ∑ w : BoxVertex r m,
        (forwardMatrix edge)ᵀ v w) =
        ∑ v : BoxVertex r m, ∑ w : BoxVertex r m,
          forwardMatrix edge v w := by
    simp only [Matrix.transpose_apply]
    exact Finset.sum_comm
  simp_rw [adjacencyMatrix, Matrix.add_apply]
  simp_rw [Finset.sum_add_distrib]
  rw [htranspose, forwardMatrix_sum]
  ring

def constantRayleigh {r m : ℕ}
    (edge : BoxVertex r m → Fin (r + 1) → ℝ) : ℝ :=
  (∑ v : BoxVertex r m, ∑ w : BoxVertex r m,
    adjacencyMatrix edge v w) /
      (Fintype.card (BoxVertex r m) : ℝ)

theorem constantRayleigh_eq {r m : ℕ}
    (edge : BoxVertex r m → Fin (r + 1) → ℝ) :
    constantRayleigh edge =
      (2 * ∑ v : BoxVertex r m, ∑ i : Fin (r + 1),
        if (v i).val < m then edge v i else 0) /
          (Fintype.card (BoxVertex r m) : ℝ) := by
  rw [constantRayleigh, adjacencyMatrix_sum]

theorem forwardFace_sum {r m : ℕ}
    (i : Fin (r + 1)) (c : ℝ) :
    (∑ v : BoxVertex r m,
      if (v i).val < m then c else 0) =
        (m : ℝ) * ((m + 1 : ℕ) : ℝ) ^ r * c := by
  classical
  have hterm (v : BoxVertex r m) :
      (if (v i).val < m then c else 0) =
        (if (v i).val < m then (1 : ℝ) else 0) * c := by
    split_ifs <;> simp
  simp_rw [hterm, ← Finset.sum_mul]
  rw [Finset.sum_boole]
  rw [forwardFace_card]
  norm_cast

theorem constantRayleigh_const {r m : ℕ}
    (weight : Fin (r + 1) → ℝ) :
    constantRayleigh (fun _ : BoxVertex r m => weight) =
      (2 * (m : ℝ) / (m + 1 : ℝ)) *
        ∑ i : Fin (r + 1), weight i := by
  rw [constantRayleigh_eq, boxVertex_card]
  rw [Finset.sum_comm]
  simp_rw [forwardFace_sum]
  rw [← Finset.mul_sum]
  push_cast
  have hbase : (m : ℝ) + 1 ≠ 0 := by positivity
  have hpower : ((m : ℝ) + 1) ^ r ≠ 0 :=
    pow_ne_zero _ hbase
  rw [pow_succ]
  field_simp

theorem constantRayleigh_tendsto {r m : ℕ}
    (edge : ℕ → BoxVertex r m → Fin (r + 1) → ℝ)
    (weight : Fin (r + 1) → ℝ)
    (hlimit : ∀ (v : BoxVertex r m) (i : Fin (r + 1)),
      Tendsto (fun n : ℕ => edge n v i) atTop (𝓝 (weight i))) :
    Tendsto (fun n : ℕ => constantRayleigh (edge n))
      atTop
      (𝓝 ((2 * (m : ℝ) / (m + 1 : ℝ)) *
        ∑ i : Fin (r + 1), weight i)) := by
  classical
  have hsum :
      Tendsto
        (fun n : ℕ =>
          ∑ v : BoxVertex r m, ∑ i : Fin (r + 1),
            if (v i).val < m then edge n v i else 0)
        atTop
        (𝓝 (∑ v : BoxVertex r m, ∑ i : Fin (r + 1),
          if (v i).val < m then weight i else 0)) := by
    apply tendsto_finsetSum
    intro v _
    apply tendsto_finsetSum
    intro i _
    by_cases h : (v i).val < m
    · simpa [h] using hlimit v i
    · simp [h]
  have htwo : Tendsto (fun _ : ℕ => (2 : ℝ)) atTop (𝓝 2) :=
    tendsto_const_nhds
  have hquotient :
      Tendsto
        (fun n : ℕ =>
          (2 * (∑ v : BoxVertex r m, ∑ i : Fin (r + 1),
            if (v i).val < m then edge n v i else 0)) /
              (Fintype.card (BoxVertex r m) : ℝ))
        atTop
        (𝓝 ((2 * (∑ v : BoxVertex r m, ∑ i : Fin (r + 1),
          if (v i).val < m then weight i else 0)) /
            (Fintype.card (BoxVertex r m) : ℝ))) :=
    (htwo.mul hsum).div_const
      (Fintype.card (BoxVertex r m) : ℝ)
  have hresult :
      Tendsto (fun n : ℕ => constantRayleigh (edge n)) atTop
        (𝓝 (constantRayleigh (fun _ : BoxVertex r m => weight))) := by
    simpa only [constantRayleigh_eq] using hquotient
  rw [constantRayleigh_const] at hresult
  exact hresult

end HigherHierarchyBoxSpectral

end

noncomputable section

set_option autoImplicit false

open Filter Topology
open scoped BigOperators Topology

namespace HigherHierarchy.RectangularVertices

open MetricCodes.Spherical.HigherChannel

abbrev Vertex (r m : ℕ) := Fin (r + 1) → Fin (m + 1)

def signature {r : ℕ} (a : Fin (r + 1) → ℝ)
    (n : ℕ) {m : ℕ} (v : Vertex r m) : Fin (r + 1) → ℕ :=
  fun i => flooredCoordinates a n i + (v i).val

theorem tendsto_offset_div {r m : ℕ}
    (v : ℕ → Vertex r m) (i : Fin (r + 1)) :
    Tendsto (fun n : ℕ => ((v n i).val : ℝ) / (n : ℝ))
      atTop (𝓝 0) := by
  apply squeeze_zero (fun n => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    (fun n => ?_) (tendsto_const_div_atTop_nhds_zero_nat (m : ℝ))
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg n)
  exact_mod_cast (show (v n i).val ≤ m by omega)

theorem tendsto_signature_ratio {r m : ℕ}
    (a : Fin (r + 1) → ℝ) (v : ℕ → Vertex r m)
    (i : Fin (r + 1)) (ha : 0 ≤ a i) :
    Tendsto (fun n : ℕ => (signature a n (v n) i : ℝ) / (n : ℝ))
      atTop (𝓝 (a i)) := by
  have hfloor := tendsto_flooredCoordinates_ratio a i ha
  have hoffset := tendsto_offset_div v i
  convert hfloor.add hoffset using 1
  · ext n
    simp [signature, Nat.cast_add, add_div]
  · simp

theorem eventually_signature_lt_of_lt {r m : ℕ}
    (a : Fin (r + 1) → ℝ) (v : ℕ → Vertex r m)
    (i j : Fin (r + 1)) (hi : 0 ≤ a i) (hj : 0 ≤ a j)
    (hij : a i < a j) :
    ∀ᶠ n : ℕ in atTop, signature a n (v n) i < signature a n (v n) j := by
  have hratio :=
    ((tendsto_signature_ratio a v j hj).sub
      (tendsto_signature_ratio a v i hi)).eventually
        (Ioi_mem_nhds (sub_pos.mpr hij))
  filter_upwards [hratio, eventually_gt_atTop (0 : ℕ)] with n hn hnpos
  have hnreal : 0 < (n : ℝ) := by exact_mod_cast hnpos
  have hcast :
      (signature a n (v n) i : ℝ) < signature a n (v n) j := by
    apply (div_lt_div_iff_of_pos_right hnreal).mp
    linarith
  exact_mod_cast hcast

theorem eventually_signature_strictAnti {r m : ℕ}
    (a : Fin (r + 1) → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hanti : StrictAnti a)
    (v : ℕ → Vertex r m) :
    ∀ᶠ n : ℕ in atTop, StrictAnti (signature a n (v n)) := by
  have hall :
      ∀ᶠ n : ℕ in atTop, ∀ i : Fin r,
        signature a n (v n) i.succ <
          signature a n (v n) i.castSucc := by
    apply eventually_all.2
    intro i
    exact eventually_signature_lt_of_lt a v i.succ i.castSucc
      (ha i.succ) (ha i.castSucc)
      (hanti (show i.castSucc < i.succ from Fin.castSucc_lt_succ))
  filter_upwards [hall] with n hn
  exact Fin.strictAnti_iff_succ_lt.mpr hn

theorem eventually_strictInterlaces_all {r m : ℕ}
    (a : Fin (r + 1) → ℝ) (b : Fin r → ℝ)
    (h : Interlacing a b) :
    ∀ᶠ n : ℕ in atTop, ∀ v : Vertex r m,
      HigherRepresentationGraph.StrictInterlaces
        (signature a n v) (flooredCoordinates b n) := by
  apply eventually_all.2
  intro v
  apply eventually_all.2
  intro i
  let V : ℕ → Vertex r m := fun _ => v
  have hab :=
    ((tendsto_signature_ratio a V i.castSucc
      (h.ambient_nonneg i.castSucc)).sub
      (tendsto_flooredCoordinates_ratio b i
        (h.stabilizer_pos i).le)).eventually
          (Ioi_mem_nhds (sub_pos.mpr (h.2 i).1))
  have hba :=
    ((tendsto_flooredCoordinates_ratio b i
      (h.stabilizer_pos i).le).sub
      (tendsto_signature_ratio a V i.succ
        (h.ambient_nonneg i.succ))).eventually
          (Ioi_mem_nhds (sub_pos.mpr (h.2 i).2))
  filter_upwards [hab, hba, eventually_gt_atTop (0 : ℕ)] with n hn hn' hnpos
  have hnreal : 0 < (n : ℝ) := by exact_mod_cast hnpos
  constructor
  · exact_mod_cast
      ((div_lt_div_iff_of_pos_right hnreal).mp
        (show (flooredCoordinates b n i : ℝ) / n <
          (signature a n v i.castSucc : ℝ) / n by
            change 0 < _ at hn
            dsimp [V] at hn
            linarith))
  · exact_mod_cast
      ((div_lt_div_iff_of_pos_right hnreal).mp
        (show (signature a n v i.succ : ℝ) / n <
          (flooredCoordinates b n i : ℝ) / n by
            change 0 < _ at hn'
            dsimp [V] at hn'
            linarith))

theorem eventually_finiteInterlacing_all {r m : ℕ}
    (a : Fin (r + 1) → ℝ) (b : Fin r → ℝ)
    (h : Interlacing a b) :
    ∀ᶠ n : ℕ in atTop, ∀ v : Vertex r m,
      FiniteInterlacing n (signature a n v) (flooredCoordinates b n) := by
  filter_upwards [eventually_strictInterlaces_all (m := m) a b h,
    eventually_ge_atTop (2 * r + 4)] with n hn hstable
  intro v
  exact ⟨hstable, (hn v).interlaces⟩

def correctedSignature {r m : ℕ}
    (a : Fin (r + 1) → ℝ) (v : ℕ → Vertex r m)
    (n : ℕ) : Fin (r + 1) → ℕ :=
  if Antitone (signature a n (v n)) then
    signature a n (v n)
  else
    Weyl.flooredWeight a n

theorem correctedSignature_antitone {r m : ℕ}
    (a : Fin (r + 1) → ℝ) (hanti : Antitone a)
    (v : ℕ → Vertex r m) (n : ℕ) :
    Antitone (correctedSignature a v n) := by
  classical
  unfold correctedSignature
  split_ifs with h
  · exact h
  · exact Weyl.flooredWeight_antitone hanti n

theorem eventually_correctedSignature_eq {r m : ℕ}
    (a : Fin (r + 1) → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hanti : StrictAnti a)
    (v : ℕ → Vertex r m) :
    ∀ᶠ n : ℕ in atTop,
      correctedSignature a v n = signature a n (v n) := by
  filter_upwards [eventually_signature_strictAnti a ha hanti v]
    with n hn
  simp [correctedSignature, hn.antitone]

theorem tendsto_correctedSignature_ratio {r m : ℕ}
    (a : Fin (r + 1) → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hanti : StrictAnti a)
    (v : ℕ → Vertex r m) (i : Fin (r + 1)) :
    Tendsto
      (fun n : ℕ => (correctedSignature a v n i : ℝ) / (n : ℝ))
      atTop (𝓝 (a i)) := by
  apply (tendsto_signature_ratio a v i (ha i)).congr'
  filter_upwards [eventually_correctedSignature_eq a ha hanti v]
    with n hn
  rw [hn]

theorem tendsto_correctedSignature_atTop {r m : ℕ}
    (a : Fin (r + 1) → ℝ)
    (ha : ∀ i, 0 < a i) (hanti : StrictAnti a)
    (v : ℕ → Vertex r m) (i : Fin (r + 1)) :
    Tendsto (fun n : ℕ => correctedSignature a v n i) atTop atTop := by
  have hfloor :
      Tendsto (fun n : ℕ => flooredCoordinates a n i) atTop atTop := by
    exact tendsto_nat_floor_mul_atTop (a i) (ha i)
  apply tendsto_atTop_mono' atTop _ hfloor
  filter_upwards [eventually_correctedSignature_eq a
    (fun j => (ha j).le) hanti v] with n hn
  rw [hn]
  exact Nat.le_add_right _ _

theorem tendsto_log_vertexDimension_div_log_two {r m : ℕ}
    (a : Fin (r + 1) → ℝ)
    (ha : ∀ i, 0 < a i) (hanti : StrictAnti a)
    (v : ℕ → Vertex r m) :
    Tendsto
      (fun n : ℕ =>
        (Real.log (Weyl.dimension n (signature a n (v n))) /
          (n : ℝ)) / Real.log 2)
      atTop
      (𝓝 (∑ i : Fin (r + 1), MetricCodes.sphericalEntropy (a i))) := by
  have hcorrected := Weyl.tendsto_log_dimension_div_log_two
    (correctedSignature a v) a ha hanti
    (correctedSignature_antitone a hanti.antitone v)
    (tendsto_correctedSignature_atTop a ha hanti v)
    (tendsto_correctedSignature_ratio a (fun i => (ha i).le) hanti v)
  apply hcorrected.congr'
  filter_upwards [eventually_correctedSignature_eq a
    (fun i => (ha i).le) hanti v] with n hn
  rw [hn]

def vertexDimension {r m : ℕ}
    (a : Fin (r + 1) → ℝ) (n : ℕ) (v : Vertex r m) : ℝ :=
  Weyl.dimension n (signature a n v)

def dimensionSum {r m : ℕ}
    (a : Fin (r + 1) → ℝ) (n : ℕ) : ℝ :=
  ∑ v : Vertex r m, vertexDimension a n v

theorem eventually_vertexDimension_pos_all {r m : ℕ}
    (a : Fin (r + 1) → ℝ)
    (ha : ∀ i, 0 < a i) (hanti : StrictAnti a) :
    ∀ᶠ n : ℕ in atTop, ∀ v : Vertex r m,
      0 < vertexDimension a n v := by
  have hdominant :
      ∀ᶠ n : ℕ in atTop, ∀ v : Vertex r m,
        StrictAnti (signature a n v) := by
    apply eventually_all.2
    intro v
    exact eventually_signature_strictAnti a
      (fun i => (ha i).le) hanti (fun _ => v)
  filter_upwards [hdominant, eventually_ge_atTop (2 * r + 4)]
    with n hn hstable v
  exact Weyl.dimension_pos hstable (hn v).antitone

theorem tendsto_log_finset_sum
    {ι : Type*} [Fintype ι] [Nonempty ι]
    (f : ι → ℕ → ℝ) (H : ℝ)
    (hf : ∀ i n, 0 < f i n)
    (hlim : ∀ i, Tendsto (fun n : ℕ => Real.log (f i n) / (n : ℝ))
      atTop (𝓝 H)) :
    Tendsto (fun n : ℕ => Real.log (∑ i, f i n) / (n : ℝ))
      atTop (𝓝 H) := by
  classical
  let s : Finset ι := Finset.univ
  have hs : s.Nonempty := Finset.univ_nonempty
  let M : ℕ → ℝ := fun n =>
    s.sup' hs (fun i => Real.log (f i n) / (n : ℝ))
  have hM : Tendsto M atTop (𝓝 H) := by
    simpa [M, Finset.sup'_const] using
      (Filter.Tendsto.finset_sup'_nhds_apply
        hs (fun i (_ : i ∈ s) => hlim i))
  have hcard : 0 < (s.card : ℝ) := by
    exact_mod_cast hs.card_pos
  have herr : Tendsto
      (fun n : ℕ => Real.log (s.card : ℝ) / (n : ℝ))
      atTop (𝓝 0) := tendsto_const_div_atTop_nhds_zero_nat _
  have hupper : Tendsto
      (fun n : ℕ => M n + Real.log (s.card : ℝ) / (n : ℝ))
      atTop (𝓝 H) := by
    simpa using hM.add herr
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    hM hupper
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have hnreal : 0 < (n : ℝ) := by exact_mod_cast hn
    apply Finset.sup'_le hs _
    intro i hi
    apply div_le_div_of_nonneg_right _ hnreal.le
    apply Real.log_le_log (hf i n)
    exact Finset.single_le_sum (fun j _ => (hf j n).le) hi
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have hnreal : 0 < (n : ℝ) := by exact_mod_cast hn
    have hbound : ∀ i ∈ s, f i n ≤ Real.exp ((n : ℝ) * M n) := by
      intro i hi
      apply Real.le_exp_of_log_le
      have hsup : Real.log (f i n) / (n : ℝ) ≤ M n := by
        exact Finset.le_sup' (fun i => Real.log (f i n) / (n : ℝ)) hi
      simpa [mul_comm] using (div_le_iff₀ hnreal).mp hsup
    have hsum :
        (∑ i ∈ s, f i n) ≤
          (s.card : ℝ) * Real.exp ((n : ℝ) * M n) := by
      simpa [nsmul_eq_mul] using
        (s.sum_le_card_nsmul (fun i => f i n)
          (Real.exp ((n : ℝ) * M n)) hbound)
    have hsumpos : 0 < ∑ i ∈ s, f i n := by
      exact Finset.sum_pos (fun i _ => hf i n) hs
    have hlog := Real.log_le_log hsumpos hsum
    rw [Real.log_mul hcard.ne' (Real.exp_ne_zero _), Real.log_exp] at hlog
    change Real.log (∑ i ∈ s, f i n) / (n : ℝ) ≤ _
    apply (div_le_iff₀ hnreal).2
    calc
      Real.log (∑ i ∈ s, f i n) ≤
          Real.log (s.card : ℝ) + (n : ℝ) * M n := hlog
      _ = (M n + Real.log (s.card : ℝ) / (n : ℝ)) * (n : ℝ) := by
        field_simp
        ring

theorem tendsto_log_finset_sum_of_eventually_pos
    {ι : Type*} [Fintype ι] [Nonempty ι]
    (f : ι → ℕ → ℝ) (H : ℝ)
    (hf : ∀ᶠ n : ℕ in atTop, ∀ i, 0 < f i n)
    (hlim : ∀ i, Tendsto (fun n : ℕ => Real.log (f i n) / (n : ℝ))
      atTop (𝓝 H)) :
    Tendsto (fun n : ℕ => Real.log (∑ i, f i n) / (n : ℝ))
      atTop (𝓝 H) := by
  obtain ⟨N, hN⟩ := (eventually_atTop.1 hf)
  let g : ι → ℕ → ℝ := fun i n => if N ≤ n then f i n else 1
  have hg : ∀ i n, 0 < g i n := by
    intro i n
    dsimp [g]
    split_ifs with hn
    · exact hN n hn i
    · norm_num
  have hgeq : ∀ i, (fun n => g i n) =ᶠ[atTop] (fun n => f i n) := by
    intro i
    filter_upwards [eventually_ge_atTop N] with n hn
    simp [g, hn]
  have hglim : ∀ i, Tendsto
      (fun n : ℕ => Real.log (g i n) / (n : ℝ)) atTop (𝓝 H) := by
    intro i
    apply (hlim i).congr'
    filter_upwards [hgeq i] with n hn
    rw [hn]
  have hsum := tendsto_log_finset_sum g H hg hglim
  apply hsum.congr'
  filter_upwards [eventually_ge_atTop N] with n hn
  simp [g, hn]

theorem tendsto_log_finset_sum_div_log_two_of_eventually_pos
    {ι : Type*} [Fintype ι] [Nonempty ι]
    (f : ι → ℕ → ℝ) (H : ℝ)
    (hf : ∀ᶠ n : ℕ in atTop, ∀ i, 0 < f i n)
    (hlim : ∀ i, Tendsto
      (fun n : ℕ => (Real.log (f i n) / (n : ℝ)) / Real.log 2)
      atTop (𝓝 H)) :
    Tendsto
      (fun n : ℕ => (Real.log (∑ i, f i n) / (n : ℝ)) / Real.log 2)
      atTop (𝓝 H) := by
  have hlog : Real.log (2 : ℝ) ≠ 0 :=
    (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne'
  have hlim' : ∀ i, Tendsto
      (fun n : ℕ => Real.log (f i n) / (n : ℝ))
      atTop (𝓝 (H * Real.log 2)) := by
    intro i
    have h := (hlim i).mul_const (Real.log 2)
    simpa [hlog] using h
  have hsum := tendsto_log_finset_sum_of_eventually_pos
    f (H * Real.log 2) hf hlim'
  have h := hsum.div_const (Real.log 2)
  simpa [hlog] using h

theorem tendsto_log_dimensionSum_div_log_two {r m : ℕ}
    (a : Fin (r + 1) → ℝ)
    (ha : ∀ i, 0 < a i) (hanti : StrictAnti a) :
    Tendsto
      (fun n : ℕ =>
        (Real.log (dimensionSum (m := m) a n) / (n : ℝ)) / Real.log 2)
      atTop
      (𝓝 (∑ i : Fin (r + 1), MetricCodes.sphericalEntropy (a i))) := by
  apply tendsto_log_finset_sum_div_log_two_of_eventually_pos
    (fun v n => vertexDimension a n v)
    (∑ i : Fin (r + 1), MetricCodes.sphericalEntropy (a i))
    (eventually_vertexDimension_pos_all a ha hanti)
  intro v
  exact tendsto_log_vertexDimension_div_log_two a ha hanti (fun _ => v)

def nextVertex {r m : ℕ} (v : Vertex r m)
    (i : Fin (r + 1)) (h : (v i).val < m) : Vertex r m :=
  Function.update v i ⟨(v i).val + 1, by omega⟩

theorem signature_nextVertex {r m : ℕ}
    (a : Fin (r + 1) → ℝ) (n : ℕ) (v : Vertex r m)
    (i : Fin (r + 1)) (h : (v i).val < m) :
    signature a n (nextVertex v i h) =
      raiseWeight (signature a n v) i := by
  funext j
  by_cases hj : j = i
  · subst j
    simp [signature, nextVertex, raiseWeight]
    omega
  · simp [signature, nextVertex, raiseWeight, hj]

theorem tendsto_ambientShift_of_ratio {r : ℕ}
    (lam : ℕ → Fin (r + 1) → ℕ)
    (a : Fin (r + 1) → ℝ) (i : Fin (r + 1))
    (hlim : Tendsto (fun n : ℕ => (lam n i : ℝ) / (n : ℝ))
      atTop (𝓝 (a i))) :
    Tendsto (fun n : ℕ => ambientShift n (lam n) i / (n : ℝ))
      atTop (𝓝 (a i + (1 / 2 : ℝ))) := by
  have hdimension := SpherePacking.tendsto_natCast_div_self
  have hrow :=
    tendsto_const_div_atTop_nhds_zero_nat ((i.val : ℝ) + 1)
  convert (hlim.add (hdimension.div_const (2 : ℝ))).sub hrow using 1
  · ext n
    simp only [ambientShift, div_eq_mul_inv]
    ring
  · ring_nf

theorem tendsto_stabilizerShift_of_ratio {r : ℕ}
    (mu : ℕ → Fin r → ℕ)
    (b : Fin r → ℝ) (i : Fin r)
    (hlim : Tendsto (fun n : ℕ => (mu n i : ℝ) / (n : ℝ))
      atTop (𝓝 (b i))) :
    Tendsto (fun n : ℕ => stabilizerShift n (mu n) i / (n : ℝ))
      atTop (𝓝 (b i + (1 / 2 : ℝ))) := by
  have hdimension := SpherePacking.tendsto_natCast_div_self
  have hone := tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)
  have hrow :=
    tendsto_const_div_atTop_nhds_zero_nat ((i.val : ℝ) + 1)
  convert
    (hlim.add ((hdimension.sub hone).div_const (2 : ℝ))).sub hrow
      using 1
  · ext n
    simp only [stabilizerShift, div_eq_mul_inv]
    ring
  · ring_nf

theorem tendsto_channelFactor_of_ratios {r : ℕ}
    (a : Fin (r + 1) → ℝ) (b : Fin r → ℝ)
    (h : Interlacing a b)
    (lam : ℕ → Fin (r + 1) → ℕ) (mu : ℕ → Fin r → ℕ)
    (hlam : ∀ i, Tendsto (fun n : ℕ => (lam n i : ℝ) / (n : ℝ))
      atTop (𝓝 (a i)))
    (hmu : ∀ i, Tendsto (fun n : ℕ => (mu n i : ℝ) / (n : ℝ))
      atTop (𝓝 (b i)))
    (i : Fin (r + 1)) (j : Fin r) (c d : ℝ) :
    Tendsto
      (fun n : ℕ =>
        (((ambientShift n (lam n) i + c) ^ 2 -
          stabilizerShift n (mu n) j ^ 2) /
          ((ambientShift n (lam n) i + d) ^ 2 -
            ambientShift n (lam n) (i.succAbove j) ^ 2)))
      atTop
      (𝓝 ((quadraticCoordinate (a i) - quadraticCoordinate (b j)) /
        (quadraticCoordinate (a i) -
          quadraticCoordinate (a (i.succAbove j))))) := by
  have hai := tendsto_ambientShift_of_ratio lam a i (hlam i)
  have haj := tendsto_ambientShift_of_ratio lam a
    (i.succAbove j) (hlam (i.succAbove j))
  have hbj := tendsto_stabilizerShift_of_ratio mu b j (hmu j)
  have hc := tendsto_const_div_atTop_nhds_zero_nat c
  have hd := tendsto_const_div_atTop_nhds_zero_nat d
  have hnum := (hai.add hc).pow 2 |>.sub (hbj.pow 2)
  have hden := (hai.add hd).pow 2 |>.sub (haj.pow 2)
  have hne :
      quadraticCoordinate (a i) -
        quadraticCoordinate (a (i.succAbove j)) ≠ 0 := by
    apply sub_ne_zero.mpr
    intro heq
    exact Fin.ne_succAbove i j (h.quadratic_injective heq)
  have hnum' : Tendsto
      (fun n : ℕ =>
        (ambientShift n (lam n) i / (n : ℝ) + c / (n : ℝ)) ^ 2 -
          (stabilizerShift n (mu n) j / (n : ℝ)) ^ 2)
      atTop
      (𝓝 (quadraticCoordinate (a i) - quadraticCoordinate (b j))) := by
    convert hnum using 1
    unfold quadraticCoordinate
    ring_nf
  have hden' : Tendsto
      (fun n : ℕ =>
        (ambientShift n (lam n) i / (n : ℝ) + d / (n : ℝ)) ^ 2 -
          (ambientShift n (lam n) (i.succAbove j) / (n : ℝ)) ^ 2)
      atTop
      (𝓝 (quadraticCoordinate (a i) -
        quadraticCoordinate (a (i.succAbove j)))) := by
    convert hden using 1
    unfold quadraticCoordinate
    ring_nf
  have hlimit : Tendsto
      (fun n : ℕ =>
        (((ambientShift n (lam n) i / (n : ℝ) + c / (n : ℝ)) ^ 2 -
          (stabilizerShift n (mu n) j / (n : ℝ)) ^ 2) /
          ((ambientShift n (lam n) i / (n : ℝ) + d / (n : ℝ)) ^ 2 -
            (ambientShift n (lam n) (i.succAbove j) / (n : ℝ)) ^ 2)))
      atTop
      (𝓝 ((quadraticCoordinate (a i) - quadraticCoordinate (b j)) /
        (quadraticCoordinate (a i) -
          quadraticCoordinate (a (i.succAbove j))))) := by
    exact hnum'.div hden' hne
  apply hlimit.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
  field_simp [hn']
  <;> ring

theorem tendsto_plusLeadingFactor_of_ratio {r : ℕ}
    (lam : ℕ → Fin (r + 1) → ℕ)
    (a : Fin (r + 1) → ℝ) (i : Fin (r + 1)) (ha : 0 ≤ a i)
    (hlim : Tendsto (fun n : ℕ => (lam n i : ℝ) / (n : ℝ))
      atTop (𝓝 (a i))) :
    Tendsto
      (fun n : ℕ =>
        (ambientShift n (lam n) i + wallShift n r) /
          (2 * ambientShift n (lam n) i))
      atTop (𝓝 ((a i + 1) / (2 * a i + 1))) := by
  have hambient := tendsto_ambientShift_of_ratio lam a i hlim
  have hwall := tendsto_wallShift_div r
  have hden : 2 * (a i + (1 / 2 : ℝ)) ≠ 0 := by positivity
  have hlimit :=
    (hambient.add hwall).div (hambient.const_mul (2 : ℝ)) hden
  have hconverted :
      Tendsto
        (fun n : ℕ =>
          (ambientShift n (lam n) i / (n : ℝ) +
            wallShift n r / (n : ℝ)) /
            (2 * (ambientShift n (lam n) i / (n : ℝ))))
        atTop (𝓝 ((a i + 1) / (2 * a i + 1))) := by
    convert hlimit using 1
    · funext n
      rfl
    · congr 1
      ring
  apply hconverted.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
  field_simp [hn']
  <;> ring

theorem tendsto_raisedMinusLeadingFactor_of_ratio {r : ℕ}
    (lam : ℕ → Fin (r + 1) → ℕ)
    (a : Fin (r + 1) → ℝ) (i : Fin (r + 1)) (ha : 0 ≤ a i)
    (hlim : Tendsto (fun n : ℕ => (lam n i : ℝ) / (n : ℝ))
      atTop (𝓝 (a i))) :
    Tendsto
      (fun n : ℕ =>
        (ambientShift n (lam n) i + 1 - wallShift n r) /
          (2 * (ambientShift n (lam n) i + 1)))
      atTop (𝓝 (a i / (2 * a i + 1))) := by
  have hambient := tendsto_ambientShift_of_ratio lam a i hlim
  have hone := tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)
  have hshift := hambient.add hone
  have hwall := tendsto_wallShift_div r
  have hden : 2 * (a i + (1 / 2 : ℝ) + 0) ≠ 0 := by positivity
  have hlimit :=
    (hshift.sub hwall).div (hshift.const_mul (2 : ℝ)) hden
  have hconverted :
      Tendsto
        (fun n : ℕ =>
          (ambientShift n (lam n) i / (n : ℝ) +
              (1 : ℝ) / (n : ℝ) - wallShift n r / (n : ℝ)) /
            (2 * (ambientShift n (lam n) i / (n : ℝ) +
              (1 : ℝ) / (n : ℝ))))
        atTop (𝓝 (a i / (2 * a i + 1))) := by
    convert hlimit using 1
    · funext n
      rfl
    · congr 1
      ring
  apply hconverted.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
  field_simp [hn']
  <;> ring

theorem tendsto_plusProbability_of_ratios {r : ℕ}
    (a : Fin (r + 1) → ℝ) (b : Fin r → ℝ)
    (h : Interlacing a b)
    (lam : ℕ → Fin (r + 1) → ℕ) (mu : ℕ → Fin r → ℕ)
    (hlam : ∀ i, Tendsto (fun n : ℕ => (lam n i : ℝ) / (n : ℝ))
      atTop (𝓝 (a i)))
    (hmu : ∀ i, Tendsto (fun n : ℕ => (mu n i : ℝ) / (n : ℝ))
      atTop (𝓝 (b i)))
    (i : Fin (r + 1)) :
    Tendsto
      (fun n : ℕ => plusProbability n (lam n) (mu n) i)
      atTop
      (𝓝 (((a i + 1) / (2 * a i + 1)) * lagrangeWeight a b i)) := by
  have hlead := tendsto_plusLeadingFactor_of_ratio
    lam a i (h.ambient_nonneg i) (hlam i)
  have hproduct := tendsto_finsetProd Finset.univ
    (fun j _ => tendsto_channelFactor_of_ratios
      a b h lam mu hlam hmu i j (1 / 2 : ℝ) 0)
  have hlimit := hlead.mul hproduct
  convert hlimit using 1
  · ext n
    unfold plusProbability activeDenominator
    rw [mul_div_mul_comm, ← Finset.prod_div_distrib]
    congr 2
    funext j
    ring
  · unfold lagrangeWeight lagrangeNumerator lagrangeDenominator
    rw [Finset.prod_div_distrib]

theorem tendsto_minusProbability_raiseWeight_of_ratios {r : ℕ}
    (a : Fin (r + 1) → ℝ) (b : Fin r → ℝ)
    (h : Interlacing a b)
    (lam : ℕ → Fin (r + 1) → ℕ) (mu : ℕ → Fin r → ℕ)
    (hlam : ∀ i, Tendsto (fun n : ℕ => (lam n i : ℝ) / (n : ℝ))
      atTop (𝓝 (a i)))
    (hmu : ∀ i, Tendsto (fun n : ℕ => (mu n i : ℝ) / (n : ℝ))
      atTop (𝓝 (b i)))
    (i : Fin (r + 1)) :
    Tendsto
      (fun n : ℕ => minusProbability n
        (raiseWeight (lam n) i) (mu n) i)
      atTop
      (𝓝 ((a i / (2 * a i + 1)) * lagrangeWeight a b i)) := by
  have hlead := tendsto_raisedMinusLeadingFactor_of_ratio
    lam a i (h.ambient_nonneg i) (hlam i)
  have hproduct := tendsto_finsetProd Finset.univ
    (fun j _ => tendsto_channelFactor_of_ratios
      a b h lam mu hlam hmu i j (1 / 2 : ℝ) 1)
  have hlimit := hlead.mul hproduct
  convert hlimit using 1
  · ext n
    unfold minusProbability activeDenominator
    simp_rw [ambientShift_raiseWeight_self,
      ambientShift_raiseWeight_other _ i _ (Fin.succAbove_ne i _)]
    rw [mul_div_mul_comm, ← Finset.prod_div_distrib]
    congr 2
    funext j
    congr 2
    ring
  · unfold lagrangeWeight lagrangeNumerator lagrangeDenominator
    rw [Finset.prod_div_distrib]

theorem tendsto_actualEdgeWeight_of_ratios {r : ℕ}
    (a : Fin (r + 1) → ℝ) (b : Fin r → ℝ)
    (h : Interlacing a b)
    (lam : ℕ → Fin (r + 1) → ℕ) (mu : ℕ → Fin r → ℕ)
    (hlam : ∀ i, Tendsto (fun n : ℕ => (lam n i : ℝ) / (n : ℝ))
      atTop (𝓝 (a i)))
    (hmu : ∀ i, Tendsto (fun n : ℕ => (mu n i : ℝ) / (n : ℝ))
      atTop (𝓝 (b i)))
    (i : Fin (r + 1)) :
    Tendsto
      (fun n : ℕ =>
        Real.sqrt
          (plusProbability n (lam n) (mu n) i *
            minusProbability n (raiseWeight (lam n) i) (mu n) i))
      atTop (𝓝 (lagrangeWeight a b i * spectralAtom (a i))) := by
  have hplus := tendsto_plusProbability_of_ratios a b h
    lam mu hlam hmu i
  have hminus := tendsto_minusProbability_raiseWeight_of_ratios
    a b h lam mu hlam hmu i
  have hlimit := (hplus.mul hminus).sqrt
  have ha := h.ambient_nonneg i
  have hw := h.lagrangeWeight_pos i
  have hden : 0 < 2 * a i + 1 := by linarith
  convert hlimit using 1
  have hrad :
      (((a i + 1) / (2 * a i + 1)) * lagrangeWeight a b i) *
          ((a i / (2 * a i + 1)) * lagrangeWeight a b i) =
        (a i * (1 + a i)) *
          (lagrangeWeight a b i / (2 * a i + 1)) ^ 2 := by
    field_simp [hden.ne']
    ring
  rw [hrad, Real.sqrt_mul (mul_nonneg ha (by positivity)),
    Real.sqrt_sq (div_nonneg hw.le hden.le)]
  unfold spectralAtom quadraticCoordinate
  ring_nf

def edgeWeight {r m : ℕ}
    (a : Fin (r + 1) → ℝ) (b : Fin r → ℝ)
    (n : ℕ) (v : Vertex r m) (i : Fin (r + 1)) : ℝ :=
  Real.sqrt
    (plusProbability n (signature a n v) (flooredCoordinates b n) i *
      minusProbability n (raiseWeight (signature a n v) i)
        (flooredCoordinates b n) i)

theorem tendsto_edgeWeight {r m : ℕ}
    (a : Fin (r + 1) → ℝ) (b : Fin r → ℝ)
    (h : Interlacing a b) (v : Vertex r m) (i : Fin (r + 1)) :
    Tendsto (fun n : ℕ => edgeWeight a b n v i)
      atTop (𝓝 (lagrangeWeight a b i * spectralAtom (a i))) := by
  apply tendsto_actualEdgeWeight_of_ratios a b h
    (fun n => signature a n v) (flooredCoordinates b)
  · intro j
    exact tendsto_signature_ratio a (fun _ => v) j
      (h.ambient_nonneg j)
  · intro j
    exact tendsto_flooredCoordinates_ratio b j
      (h.stabilizer_pos j).le

theorem eventually_edgeWeight_pos_all {r m : ℕ}
    (a : Fin (r + 1) → ℝ) (b : Fin r → ℝ)
    (h : Interlacing a b) (ha : ∀ i, 0 < a i) :
    ∀ᶠ n : ℕ in atTop, ∀ (v : Vertex r m) (i : Fin (r + 1)),
      0 < edgeWeight a b n v i := by
  apply eventually_all.2
  intro v
  apply eventually_all.2
  intro i
  have hai : 0 < a i := ha i
  have hquad : 0 < quadraticCoordinate (a i) := by
    unfold quadraticCoordinate
    exact mul_pos hai (by linarith)
  have hatom : 0 < spectralAtom (a i) := by
    unfold spectralAtom
    exact div_pos (Real.sqrt_pos.mpr hquad) (by linarith)
  exact (tendsto_edgeWeight a b h v i).eventually
    (Ioi_mem_nhds (mul_pos (h.lagrangeWeight_pos i) hatom))

end HigherHierarchy.RectangularVertices

end

noncomputable section

set_option autoImplicit false

open Metric
open scoped BigOperators InnerProductSpace Matrix

namespace HigherHierarchyFinitePerron

variable {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]

abbrev Space (I : Type*) [Fintype I] := EuclideanSpace ℝ I

def operator (A : Matrix I I ℝ) : Space I →ₗ[ℝ] Space I :=
  Matrix.toEuclideanLin A

def continuousOperator (A : Matrix I I ℝ) : Space I →L[ℝ] Space I :=
  LinearMap.toContinuousLinearMap (operator A)

def rayleigh (A : Matrix I I ℝ) (x : Space I) : ℝ :=
  (continuousOperator A).rayleighQuotient x

theorem rayleigh_bddAbove (A : Matrix I I ℝ) :
    BddAbove
      (Set.range (fun x : {x : Space I // x ≠ 0} => rayleigh A x)) := by
  refine ⟨‖continuousOperator A‖, ?_⟩
  rintro _ ⟨x, rfl⟩
  exact (le_abs_self _).trans
    ((continuousOperator A).rayleighQuotient_le_norm x)

def topEigenvalue (A : Matrix I I ℝ) : ℝ :=
  ⨆ x : {x : Space I // x ≠ 0}, rayleigh A x

theorem rayleigh_le_top (A : Matrix I I ℝ)
    (x : Space I) (hx : x ≠ 0) :
    rayleigh A x ≤ topEigenvalue A := by
  exact le_ciSup (rayleigh_bddAbove A) ⟨x, hx⟩

theorem operator_isSymmetric (A : Matrix I I ℝ)
    (hA : Aᵀ = A) : (operator A).IsSymmetric := by
  apply Matrix.isSymmetric_toEuclideanLin_iff.mpr
  apply Matrix.IsHermitian.ext
  intro i j
  have h := congrArg (fun B : Matrix I I ℝ => B i j) hA
  simpa using h

theorem exists_topEigenvector (A : Matrix I I ℝ)
    (hA : Aᵀ = A) :
    ∃ x : Space I, x ≠ 0 ∧
      operator A x = topEigenvalue A • x := by
  have h := (operator_isSymmetric A hA).hasEigenvalue_iSup_of_finiteDimensional
  have hvalue :
      Module.End.HasEigenvalue (operator A) (topEigenvalue A) := by
    simpa [topEigenvalue, rayleigh, continuousOperator,
      ContinuousLinearMap.rayleighQuotient,
      ContinuousLinearMap.reApplyInnerSelf_apply] using h
  obtain ⟨x, hx⟩ := hvalue.exists_hasEigenvector
  exact ⟨x, hx.2, hx.apply_eq_smul⟩

def coordinateAbs (x : Space I) : Space I :=
  WithLp.toLp 2 fun i : I => |x i|

theorem coordinateAbs_norm (x : Space I) :
    ‖coordinateAbs x‖ = ‖x‖ := by
  have hsquare : ‖coordinateAbs x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
    apply Finset.sum_congr rfl
    intro i _
    simp [coordinateAbs]
  nlinarith [norm_nonneg (coordinateAbs x), norm_nonneg x]

theorem coordinateAbs_ne_zero {x : Space I} (hx : x ≠ 0) :
    coordinateAbs x ≠ 0 := by
  intro habs
  have hnorm := coordinateAbs_norm x
  rw [habs, norm_zero] at hnorm
  exact hx (norm_eq_zero.mp hnorm.symm)

theorem inner_le_inner_coordinateAbs (A : Matrix I I ℝ)
    (hA : ∀ i j : I, 0 ≤ A i j) (x : Space I) :
    @inner ℝ (Space I) _ (operator A x) x ≤
      @inner ℝ (Space I) _ (operator A (coordinateAbs x))
        (coordinateAbs x) := by
  rw [PiLp.inner_apply, PiLp.inner_apply]
  simp only [Real.inner_apply]
  change
    (∑ i : I, (∑ j : I, A i j * x j) * x i) ≤
      ∑ i : I, (∑ j : I, A i j * |x j|) * |x i|
  simp_rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro j _
  have hproduct : x j * x i ≤ |x j| * |x i| := by
    calc
      x j * x i ≤ |x j * x i| := le_abs_self _
      _ = |x j| * |x i| := abs_mul _ _
  calc
    A i j * x j * x i = A i j * (x j * x i) := by ring
    _ ≤ A i j * (|x j| * |x i|) :=
      mul_le_mul_of_nonneg_left hproduct (hA i j)
    _ = A i j * |x j| * |x i| := by ring

theorem rayleigh_eq_of_eigenvector (A : Matrix I I ℝ)
    (x : Space I) (hx : x ≠ 0) (eigenvalue : ℝ)
    (heig : operator A x = eigenvalue • x) :
    rayleigh A x = eigenvalue := by
  change @inner ℝ (Space I) _ (operator A x) x / ‖x‖ ^ 2 = eigenvalue
  rw [heig, real_inner_smul_left, real_inner_self_eq_norm_sq]
  have hnorm : ‖x‖ ^ 2 ≠ 0 :=
    pow_ne_zero _ (norm_ne_zero_iff.mpr hx)
  field_simp [hnorm]

theorem rayleigh_le_coordinateAbs (A : Matrix I I ℝ)
    (hA : ∀ i j : I, 0 ≤ A i j) (x : Space I) :
    rayleigh A x ≤ rayleigh A (coordinateAbs x) := by
  change
    @inner ℝ (Space I) _ (operator A x) x / ‖x‖ ^ 2 ≤
      @inner ℝ (Space I) _ (operator A (coordinateAbs x))
        (coordinateAbs x) / ‖coordinateAbs x‖ ^ 2
  rw [coordinateAbs_norm]
  gcongr
  exact inner_le_inner_coordinateAbs A hA x

theorem exists_nonnegative_topEigenvector (A : Matrix I I ℝ)
    (hsymm : Aᵀ = A) (hnonneg : ∀ i j : I, 0 ≤ A i j) :
    ∃ x : Space I, x ≠ 0 ∧
      operator A x = topEigenvalue A • x ∧ ∀ i : I, 0 ≤ x i := by
  obtain ⟨x, hx, heig⟩ := exists_topEigenvector A hsymm
  let y : Space I := coordinateAbs x
  have hy : y ≠ 0 := coordinateAbs_ne_zero hx
  have hbelow := rayleigh_le_coordinateAbs A hnonneg x
  have habove := rayleigh_le_top A y hy
  have hxray := rayleigh_eq_of_eigenvector A x hx (topEigenvalue A) heig
  rw [hxray] at hbelow
  have hyray : rayleigh A y = topEigenvalue A :=
    le_antisymm habove hbelow
  have hself : IsSelfAdjoint (continuousOperator A) :=
    (operator_isSymmetric A hsymm).isSelfAdjoint
  have hmax :
      IsMaxOn (continuousOperator A).reApplyInnerSelf
        (sphere (0 : Space I) ‖y‖) y := by
    intro z hz
    have hnorm : ‖z‖ = ‖y‖ := by simpa using hz
    have hznonzero : z ≠ 0 := by
      intro hzzero
      rw [hzzero, norm_zero] at hnorm
      exact hy (norm_eq_zero.mp hnorm.symm)
    have hray := rayleigh_le_top A z hznonzero
    rw [← hyray] at hray
    change
      (continuousOperator A).reApplyInnerSelf z / ‖z‖ ^ 2 ≤
        (continuousOperator A).reApplyInnerSelf y / ‖y‖ ^ 2 at hray
    rw [hnorm] at hray
    exact (div_le_div_iff_of_pos_right
      (sq_pos_of_pos (norm_pos_iff.mpr hy))).mp hray
  have heigy := hself.hasEigenvector_of_isMaxOn hy hmax
  refine ⟨y, hy, ?_, fun i => abs_nonneg (x i)⟩
  have happly := heigy.apply_eq_smul
  simpa [topEigenvalue, rayleigh, continuousOperator] using happly

theorem eigenvector_zero_of_positive_edge (A : Matrix I I ℝ)
    (hnonneg : ∀ i j : I, 0 ≤ A i j)
    (x : Space I) (hx : ∀ i : I, 0 ≤ x i)
    (eigenvalue : ℝ)
    (heig : operator A x = eigenvalue • x)
    {i j : I} (hzero : x i = 0) (hedge : 0 < A i j) :
    x j = 0 := by
  have hrow := congrArg (fun z : Space I => z i) heig
  change (∑ k : I, A i k * x k) = eigenvalue * x i at hrow
  rw [hzero, mul_zero] at hrow
  have hsingle : A i j * x j ≤ ∑ k : I, A i k * x k := by
    exact Finset.single_le_sum
      (fun k _ => mul_nonneg (hnonneg i k) (hx k))
      (Finset.mem_univ j)
  rw [hrow] at hsingle
  have hterm : A i j * x j = 0 :=
    le_antisymm hsingle (mul_nonneg (hnonneg i j) (hx j))
  exact (mul_eq_zero.mp hterm).resolve_left hedge.ne'

theorem eigenvector_zero_of_positive_path (A : Matrix I I ℝ)
    (hnonneg : ∀ i j : I, 0 ≤ A i j)
    (x : Space I) (hx : ∀ i : I, 0 ≤ x i)
    (eigenvalue : ℝ)
    (heig : operator A x = eigenvalue • x)
    {i j : I} (p : @Quiver.Path I (Matrix.toQuiver A) i j)
    (hzero : x i = 0) : x j = 0 := by
  induction p with
  | nil => exact hzero
  | @cons j k p e ih =>
      exact eigenvector_zero_of_positive_edge A hnonneg x hx
        eigenvalue heig ih e.down

theorem eigenvector_pos_of_irreducible (A : Matrix I I ℝ)
    (hirreducible : A.IsIrreducible)
    (x : Space I) (hxzero : x ≠ 0) (hx : ∀ i : I, 0 ≤ x i)
    (eigenvalue : ℝ)
    (heig : operator A x = eigenvalue • x) :
    ∀ i : I, 0 < x i := by
  intro i
  by_contra hnot
  have hzero : x i = 0 :=
    le_antisymm (le_of_not_gt hnot) (hx i)
  apply hxzero
  apply PiLp.ext
  intro j
  obtain ⟨p, _⟩ := hirreducible.connected i j
  simpa using eigenvector_zero_of_positive_path A hirreducible.nonneg
    x hx eigenvalue heig p hzero

theorem exists_positive_topEigenvector (A : Matrix I I ℝ)
    (hsymm : Aᵀ = A) (hirreducible : A.IsIrreducible) :
    ∃ x : Space I, x ≠ 0 ∧
      operator A x = topEigenvalue A • x ∧ ∀ i : I, 0 < x i := by
  obtain ⟨x, hx, heig, hnonneg⟩ :=
    exists_nonnegative_topEigenvector A hsymm hirreducible.nonneg
  exact ⟨x, hx, heig,
    eigenvector_pos_of_irreducible A hirreducible x hx hnonneg
      (topEigenvalue A) heig⟩

theorem exists_positive_unit_topEigenvector (A : Matrix I I ℝ)
    (hsymm : Aᵀ = A) (hirreducible : A.IsIrreducible) :
    ∃ x : Space I,
      ‖x‖ = 1 ∧
      operator A x = topEigenvalue A • x ∧ ∀ i : I, 0 < x i := by
  obtain ⟨x, hx, heig, hpos⟩ :=
    exists_positive_topEigenvector A hsymm hirreducible
  have hnorm : 0 < ‖x‖ := norm_pos_iff.mpr hx
  refine ⟨‖x‖⁻¹ • x, ?_, ?_, ?_⟩
  · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hnorm)]
    exact inv_mul_cancel₀ hnorm.ne'
  · rw [map_smul, heig]
    exact smul_comm _ _ _
  · intro i
    change 0 < ‖x‖⁻¹ * x i
    exact mul_pos (inv_pos.mpr hnorm) (hpos i)

theorem unit_coordinate_sq_sum {x : Space I} (hx : ‖x‖ = 1) :
    (∑ i : I, x i ^ 2) = 1 := by
  rw [← EuclideanSpace.real_norm_sq_eq, hx]
  norm_num

theorem exists_positive_unit_topEigenpair (A : Matrix I I ℝ)
    (hsymm : Aᵀ = A) (hirreducible : A.IsIrreducible) :
    ∃ x : I → ℝ,
      (∀ i : I, 0 < x i) ∧
      (∑ i : I, x i ^ 2) = 1 ∧
      (∀ i : I, ∑ j : I, A i j * x j = topEigenvalue A * x i) := by
  obtain ⟨x, hunit, heig, hpos⟩ :=
    exists_positive_unit_topEigenvector A hsymm hirreducible
  refine ⟨fun i => x i, hpos, unit_coordinate_sq_sum hunit, ?_⟩
  intro i
  have h := congrArg (fun z : Space I => z i) heig
  exact h

end HigherHierarchyFinitePerron

end

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 800000

open Filter Topology
open scoped BigOperators InnerProductSpace Matrix Topology

namespace HigherHierarchyTrueGridAdjacency

open MetricCodes.Spherical.HigherChannel
open MetricCodes.Spherical.HigherHierarchy
open MetricCodes.Spherical.HigherHierarchyBoxSpectral

abbrev Vertex (r m : ℕ) := BoxVertex r m

def signature {r m : ℕ}
    (a : Fin (r + 1) → ℝ) (n : ℕ) (v : Vertex r m) :
    Fin (r + 1) → ℕ :=
  fun i => flooredCoordinates a n i + (v i).val

theorem signature_nextVertex {r m : ℕ}
    (a : Fin (r + 1) → ℝ) (n : ℕ) (v : Vertex r m)
    (i : Fin (r + 1)) (h : (v i).val < m) :
    signature a n (nextVertex v i h) = raiseWeight (signature a n v) i := by
  funext j
  by_cases hji : j = i
  · subst j
    simp [signature, nextVertex, raiseWeight]
    omega
  · simp [signature, nextVertex, raiseWeight, hji]

def edgeWeight {r m : ℕ}
    (a : Fin (r + 1) → ℝ) (b : Fin r → ℝ)
    (n : ℕ) (v : Vertex r m) (i : Fin (r + 1)) : ℝ :=
  Real.sqrt
    (plusProbability n (signature a n v) (flooredCoordinates b n) i *
      minusProbability n (raiseWeight (signature a n v) i)
        (flooredCoordinates b n) i)

theorem edgeWeight_nonneg {r m : ℕ}
    (a : Fin (r + 1) → ℝ) (b : Fin r → ℝ)
    (n : ℕ) (v : Vertex r m) (i : Fin (r + 1)) :
    0 ≤ edgeWeight a b n v i := Real.sqrt_nonneg _

def matrix {r m : ℕ}
    (a : Fin (r + 1) → ℝ) (b : Fin r → ℝ) (n : ℕ) :
    Matrix (Vertex r m) (Vertex r m) ℝ :=
  adjacencyMatrix (edgeWeight (m := m) a b n)

theorem matrix_symmetric {r m : ℕ}
    (a : Fin (r + 1) → ℝ) (b : Fin r → ℝ) (n : ℕ) :
    (matrix (m := m) a b n)ᵀ = matrix a b n :=
  adjacencyMatrix_transpose _

theorem matrix_nonneg {r m : ℕ}
    (a : Fin (r + 1) → ℝ) (b : Fin r → ℝ) (n : ℕ)
    (v w : Vertex r m) : 0 ≤ matrix a b n v w := by
  change
    0 ≤ forwardMatrix (edgeWeight (m := m) a b n) v w +
      forwardMatrix (edgeWeight (m := m) a b n) w v
  apply add_nonneg
  · unfold forwardMatrix
    exact Finset.sum_nonneg fun i _ => by
      split_ifs <;> first | exact edgeWeight_nonneg a b n v i | exact le_rfl
  · unfold forwardMatrix
    exact Finset.sum_nonneg fun i _ => by
      split_ifs <;> first | exact edgeWeight_nonneg a b n w i | exact le_rfl

def grid (r m : ℕ) : SimpleGraph (Vertex r m) where
  Adj v w :=
    ∃ i : Fin (r + 1),
      (∃ h : (v i).val < m, w = nextVertex v i h) ∨
      (∃ h : (w i).val < m, v = nextVertex w i h)
  symm := ⟨by
    intro v w ⟨i, h⟩
    exact ⟨i, h.symm⟩⟩
  loopless := ⟨by
    intro v hv
    obtain ⟨i, h | h⟩ := hv
    · obtain ⟨_, hv⟩ := h
      have hval := congrArg (fun z : Vertex r m => (z i).val) hv
      simp [nextVertex] at hval
    · obtain ⟨_, hv⟩ := h
      have hval := congrArg (fun z : Vertex r m => (z i).val) hv
      simp [nextVertex] at hval⟩

theorem grid_adj_nextVertex {r m : ℕ}
    (v : Vertex r m) (i : Fin (r + 1)) (h : (v i).val < m) :
    (grid r m).Adj v (nextVertex v i h) :=
  ⟨i, Or.inl ⟨h, rfl⟩⟩

def height {r m : ℕ} (v : Vertex r m) : ℕ :=
  ∑ i : Fin (r + 1), (v i).val

theorem reachable_zero {r m : ℕ} (v : Vertex r m) :
    (grid r m).Reachable (fun _ => 0) v := by
  classical
  induction hN : height v using Nat.strong_induction_on generalizing v with
  | h N ih =>
      by_cases hz : v = (fun _ => 0)
      · subst v
        exact SimpleGraph.Reachable.rfl
      · have hpositive : ∃ i : Fin (r + 1), 0 < (v i).val := by
          by_contra hnot
          apply hz
          funext i
          apply Fin.ext
          apply Nat.eq_zero_of_not_pos
          intro hi
          exact hnot ⟨i, hi⟩
        obtain ⟨i, hi⟩ := hpositive
        let u : Vertex r m :=
          Function.update v i ⟨(v i).val - 1, by omega⟩
        have hu : height u < height v := by
          unfold height
          change
            (∑ j : Fin (r + 1),
              (Function.update v i
                (⟨(v i).val - 1, by omega⟩ : Fin (m + 1)) j).val) <
              ∑ j : Fin (r + 1), (v j).val
          have hpoint (j : Fin (r + 1)) :
              (Function.update v i
                (⟨(v i).val - 1, by omega⟩ : Fin (m + 1)) j).val =
                Function.update (fun k : Fin (r + 1) => (v k).val)
                  i ((v i).val - 1) j := by
            by_cases hji : j = i
            · subst j
              simp
            · simp [Function.update_of_ne hji]
          simp_rw [hpoint]
          rw [Finset.sum_update_of_mem (Finset.mem_univ i)]
          have hold :=
            Finset.sum_erase_add (Finset.univ : Finset (Fin (r + 1)))
              (fun j => (v j).val) (Finset.mem_univ i)
          rw [Finset.sdiff_singleton_eq_erase]
          omega
        have hless : height u < N := hN ▸ hu
        have hreach := ih (height u) hless u rfl
        have hstep : (u i).val < m := by
          dsimp [u]
          simp
          omega
        have heq : nextVertex u i hstep = v := by
          funext j
          by_cases hji : j = i
          · subst j
            apply Fin.ext
            simp [nextVertex, u]
            omega
          · simp [nextVertex, u, hji]
        have hedge : (grid r m).Reachable u v := by
          rw [← heq]
          exact (grid_adj_nextVertex u i hstep).reachable
        exact hreach.trans hedge

theorem grid_connected (r m : ℕ) : (grid r m).Connected := by
  apply (grid r m).connected_iff_exists_forall_reachable.mpr
  exact ⟨(fun _ => 0), reachable_zero⟩

private theorem forwardMatrix_nextVertex_pos_metriccodes2_dbb1ceac {r m : ℕ}
    (edge : Vertex r m → Fin (r + 1) → ℝ)
    (hpositive : ∀ v i, (v i).val < m → 0 < edge v i)
    (v : Vertex r m) (i : Fin (r + 1)) (h : (v i).val < m) :
    0 < forwardMatrix edge v (nextVertex v i h) := by
  unfold forwardMatrix
  apply (Finset.sum_pos_iff_of_nonneg ?_).2
  · refine ⟨i, Finset.mem_univ i, ?_⟩
    simp [h, hpositive v i h]
  · intro j _
    split_ifs with hj heq
    · exact (hpositive v j hj).le
    · exact le_rfl
    · exact le_rfl

private theorem adjacencyMatrix_nextVertex_pos_metriccodes2_dbb1ceac {r m : ℕ}
    (edge : Vertex r m → Fin (r + 1) → ℝ)
    (hpositive : ∀ v i, (v i).val < m → 0 < edge v i)
    (v : Vertex r m) (i : Fin (r + 1)) (h : (v i).val < m) :
    0 < adjacencyMatrix edge v (nextVertex v i h) := by
  have hf := forwardMatrix_nextVertex_pos_metriccodes2_dbb1ceac edge hpositive v i h
  have hr : 0 ≤ forwardMatrix edge (nextVertex v i h) v := by
    unfold forwardMatrix
    exact Finset.sum_nonneg fun j _ => by
      split_ifs with hj heq
      · exact (hpositive (nextVertex v i h) j hj).le
      · exact le_rfl
      · exact le_rfl
  exact lt_of_lt_of_le hf (le_add_of_nonneg_right hr)

theorem matrix_pos_of_grid_adj {r m : ℕ}
    (a : Fin (r + 1) → ℝ) (b : Fin r → ℝ) (n : ℕ)
    (hpositive : ∀ (v : Vertex r m) (i : Fin (r + 1)),
      (v i).val < m → 0 < edgeWeight a b n v i)
    {v w : Vertex r m} (hadj : (grid r m).Adj v w) :
    0 < matrix a b n v w := by
  obtain ⟨i, h | h⟩ := hadj
  · obtain ⟨hi, rfl⟩ := h
    exact adjacencyMatrix_nextVertex_pos_metriccodes2_dbb1ceac _ hpositive v i hi
  · obtain ⟨hi, rfl⟩ := h
    have hsym := congrArg
      (fun A : Matrix (Vertex r m) (Vertex r m) ℝ =>
        A w (nextVertex w i hi))
      (matrix_symmetric (m := m) a b n)
    change matrix a b n (nextVertex w i hi) w =
      matrix a b n w (nextVertex w i hi) at hsym
    rw [hsym]
    exact adjacencyMatrix_nextVertex_pos_metriccodes2_dbb1ceac _ hpositive w i hi

private theorem matrix_irreducible_of_connected_metriccodes2_dbb1ceac
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hconnected : G.Connected)
    (A : Matrix V V ℝ)
    (hnonneg : ∀ v w, 0 ≤ A v w)
    (hedge : ∀ {v w}, G.Adj v w → 0 < A v w)
    (hexists : ∃ v w, G.Adj v w) : Matrix.IsIrreducible A := by
  refine ⟨hnonneg, ?_⟩
  letI : Quiver V := Matrix.toQuiver A
  have hstrong : Quiver.IsStronglyConnected V := by
    intro v w
    obtain ⟨p⟩ := hconnected.preconnected v w
    induction p with
    | nil => exact ⟨Quiver.Path.nil⟩
    | @cons u v w huv p ih =>
        exact ⟨(Quiver.Hom.toPath (PLift.up (hedge huv))).comp ih.some⟩
  obtain ⟨v, w, hvw⟩ := hexists
  exact hstrong.isSStronglyConnected_of_hom (PLift.up (hedge hvw))

theorem matrix_irreducible {r m : ℕ}
    (a : Fin (r + 1) → ℝ) (b : Fin r → ℝ) (n : ℕ)
    (hm : 0 < m)
    (hpositive : ∀ (v : Vertex r m) (i : Fin (r + 1)),
      (v i).val < m → 0 < edgeWeight a b n v i) :
    (matrix (m := m) a b n).IsIrreducible := by
  apply matrix_irreducible_of_connected_metriccodes2_dbb1ceac (grid r m)
    (grid_connected r m) (matrix a b n) (matrix_nonneg a b n)
    (matrix_pos_of_grid_adj a b n hpositive)
  let v : Vertex r m := fun _ => 0
  have hv : (v (0 : Fin (r + 1))).val < m := by
    simpa [v] using hm
  exact ⟨v, nextVertex v 0 hv, grid_adj_nextVertex v 0 hv⟩

theorem eventually_matrix_irreducible {r m : ℕ}
    (a : Fin (r + 1) → ℝ) (b : Fin r → ℝ)
    (h : Interlacing a b) (ha : ∀ i, 0 < a i)
    (hm : 0 < m) :
    ∀ᶠ n : ℕ in atTop, (matrix (m := m) a b n).IsIrreducible := by
  filter_upwards
    [MetricCodes.Spherical.HigherHierarchy.RectangularVertices.eventually_edgeWeight_pos_all
      (m := m) a b h ha] with n hn
  apply matrix_irreducible a b n hm
  intro v i _
  exact hn v i

end HigherHierarchyTrueGridAdjacency

end

noncomputable section

set_option autoImplicit false

open scoped BigOperators Matrix

namespace HigherHierarchyBoxChannels

open MetricCodes.Spherical.HigherChannel
open MetricCodes.Spherical.HigherHierarchy
open MetricCodes.Spherical.HigherHierarchyBoxSpectral
open MetricCodes.Spherical.HigherHierarchyTrueGridAdjacency

def plusEdge {r m : ℕ}
    (a : Fin (r + 1) → ℝ) (b : Fin r → ℝ) (n : ℕ)
    (v : Vertex r m) (i : Fin (r + 1)) : ℝ :=
  plusProbability n (signature a n v) (flooredCoordinates b n) i

def minusEdge {r m : ℕ}
    (a : Fin (r + 1) → ℝ) (b : Fin r → ℝ) (n : ℕ)
    (v : Vertex r m) (i : Fin (r + 1)) : ℝ :=
  minusProbability n (raiseWeight (signature a n v) i)
    (flooredCoordinates b n) i

def probability {r m : ℕ}
    (a : Fin (r + 1) → ℝ) (b : Fin r → ℝ) (n : ℕ)
    (v w : Vertex r m) : ℝ :=
  forwardMatrix (plusEdge (m := m) a b n) v w +
    forwardMatrix (minusEdge (m := m) a b n) w v

def vertexWeylDimension {r m : ℕ}
    (a : Fin (r + 1) → ℝ) (n : ℕ) (v : Vertex r m) : ℝ :=
  Weyl.dimension n (signature a n v)

theorem nextVertex_direction_injective {r m : ℕ}
    (v : Vertex r m) (i j : Fin (r + 1))
    (hi : (v i).val < m) (hj : (v j).val < m)
    (heq : nextVertex v i hi = nextVertex v j hj) : i = j := by
  by_contra hne
  have hcoord := congrArg (fun z : Vertex r m => (z i).val) heq
  simp [nextVertex, Function.update_of_ne hne] at hcoord

theorem nextVertex_not_forward_back {r m : ℕ}
    (v : Vertex r m) (i j : Fin (r + 1))
    (hi : (v i).val < m)
    (hj : (nextVertex v i hi j).val < m) :
    v ≠ nextVertex (nextVertex v i hi) j hj := by
  intro heq
  have hcoord := congrArg (fun z : Vertex r m => (z j).val) heq
  by_cases hji : j = i
  · subst j
    simp [nextVertex] at hcoord
    omega
  · simp [nextVertex, Function.update_of_ne hji] at hcoord

theorem forwardMatrix_nextVertex {r m : ℕ}
    (edge : Vertex r m → Fin (r + 1) → ℝ)
    (v : Vertex r m) (i : Fin (r + 1))
    (hi : (v i).val < m) :
    forwardMatrix edge v (nextVertex v i hi) = edge v i := by
  classical
  unfold forwardMatrix
  rw [Finset.sum_eq_single i]
  · simp [hi]
  · intro j _ hji
    by_cases hj : (v j).val < m
    · simp only [dif_pos hj]
      split_ifs with heq
      · exact (hji (nextVertex_direction_injective v j i hj hi
          heq.symm)).elim
      · rfl
    · simp [hj]
  · simp

theorem forwardMatrix_nextVertex_reverse {r m : ℕ}
    (edge : Vertex r m → Fin (r + 1) → ℝ)
    (v : Vertex r m) (i : Fin (r + 1))
    (hi : (v i).val < m) :
    forwardMatrix edge (nextVertex v i hi) v = 0 := by
  classical
  unfold forwardMatrix
  apply Finset.sum_eq_zero
  intro j _
  split_ifs with hj heq
  · exact (nextVertex_not_forward_back v i j hi hj heq).elim
  · rfl
  · rfl

theorem probability_nextVertex {r m : ℕ}
    (a : Fin (r + 1) → ℝ) (b : Fin r → ℝ) (n : ℕ)
    (v : Vertex r m) (i : Fin (r + 1))
    (hi : (v i).val < m) :
    probability a b n v (nextVertex v i hi) = plusEdge a b n v i := by
  unfold probability
  rw [forwardMatrix_nextVertex, forwardMatrix_nextVertex_reverse]
  simp

theorem probability_nextVertex_reverse {r m : ℕ}
    (a : Fin (r + 1) → ℝ) (b : Fin r → ℝ) (n : ℕ)
    (v : Vertex r m) (i : Fin (r + 1))
    (hi : (v i).val < m) :
    probability a b n (nextVertex v i hi) v = minusEdge a b n v i := by
  unfold probability
  rw [forwardMatrix_nextVertex_reverse, forwardMatrix_nextVertex]
  simp

theorem probability_eq_zero_of_not_adjacent {r m : ℕ}
    (a : Fin (r + 1) → ℝ) (b : Fin r → ℝ) (n : ℕ)
    (v w : Vertex r m)
    (h : ¬ (grid r m).Adj v w) : probability a b n v w = 0 := by
  classical
  unfold probability forwardMatrix
  have hforward :
      (∑ i : Fin (r + 1),
        if hi : (v i).val < m then
          if w = nextVertex v i hi then plusEdge a b n v i else 0
        else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    split_ifs with hi heq
    · exact (h ⟨i, Or.inl ⟨hi, heq⟩⟩).elim
    · rfl
    · rfl
  have hreverse :
      (∑ i : Fin (r + 1),
        if hi : (w i).val < m then
          if v = nextVertex w i hi then minusEdge a b n w i else 0
        else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    split_ifs with hi heq
    · exact (h ⟨i, Or.inr ⟨hi, heq⟩⟩).elim
    · rfl
    · rfl
  rw [hforward, hreverse]
  norm_num

theorem probability_nonneg {r m : ℕ}
    (a : Fin (r + 1) → ℝ) (b : Fin r → ℝ) (n : ℕ)
    (hinterlacing : ∀ v : Vertex r m,
      FiniteInterlacing n (signature a n v) (flooredCoordinates b n))
    (v w : Vertex r m) : 0 ≤ probability a b n v w := by
  classical
  by_cases hadj : (grid r m).Adj v w
  · obtain ⟨i, h | h⟩ := hadj
    · obtain ⟨hi, rfl⟩ := h
      rw [probability_nextVertex]
      exact (hinterlacing v).plusProbability_nonneg i
    · obtain ⟨hi, rfl⟩ := h
      rw [probability_nextVertex_reverse]
      unfold minusEdge
      rw [← signature_nextVertex a n w i hi]
      exact (hinterlacing (nextVertex w i hi)).minusProbability_nonneg i
  · rw [probability_eq_zero_of_not_adjacent a b n v w hadj]

theorem weyl_detailed_balance {r m : ℕ}
    (a : Fin (r + 1) → ℝ) (b : Fin r → ℝ) (n : ℕ)
    (hinterlacing : ∀ v : Vertex r m,
      FiniteInterlacing n (signature a n v) (flooredCoordinates b n))
    (v w : Vertex r m) :
    vertexWeylDimension a n v * probability a b n v w =
      vertexWeylDimension a n w * probability a b n w v := by
  classical
  by_cases hadj : (grid r m).Adj v w
  · obtain ⟨i, h | h⟩ := hadj
    · obtain ⟨hi, rfl⟩ := h
      rw [probability_nextVertex, probability_nextVertex_reverse]
      unfold vertexWeylDimension plusEdge minusEdge
      rw [signature_nextVertex]
      exact actual_weyl_detailed_balance i (hinterlacing v)
        (by simpa [signature_nextVertex] using
          hinterlacing (nextVertex v i hi))
    · obtain ⟨hi, rfl⟩ := h
      rw [probability_nextVertex_reverse, probability_nextVertex]
      unfold vertexWeylDimension plusEdge minusEdge
      rw [signature_nextVertex]
      exact (actual_weyl_detailed_balance i (hinterlacing w)
        (by simpa [signature_nextVertex] using
          hinterlacing (nextVertex w i hi))).symm
  · have hreverse : ¬ (grid r m).Adj w v := by
      intro h'
      exact hadj h'.symm
    rw [probability_eq_zero_of_not_adjacent a b n v w hadj,
      probability_eq_zero_of_not_adjacent a b n w v hreverse]
    simp

theorem symmetric_probability_eq_trueGrid {r m : ℕ}
    (a : Fin (r + 1) → ℝ) (b : Fin r → ℝ) (n : ℕ)
    (v w : Vertex r m) :
    Real.sqrt (probability a b n v w * probability a b n w v) =
      HigherHierarchyTrueGridAdjacency.matrix (m := m) a b n v w := by
  classical
  by_cases hadj : (grid r m).Adj v w
  · obtain ⟨i, h | h⟩ := hadj
    · obtain ⟨hi, rfl⟩ := h
      rw [probability_nextVertex, probability_nextVertex_reverse]
      unfold HigherHierarchyTrueGridAdjacency.matrix adjacencyMatrix
      simp only [Matrix.add_apply, Matrix.transpose_apply]
      rw [forwardMatrix_nextVertex, forwardMatrix_nextVertex_reverse]
      simp [HigherHierarchyTrueGridAdjacency.edgeWeight,
        plusEdge, minusEdge]
    · obtain ⟨hi, rfl⟩ := h
      rw [probability_nextVertex_reverse, probability_nextVertex]
      unfold HigherHierarchyTrueGridAdjacency.matrix adjacencyMatrix
      simp only [Matrix.add_apply, Matrix.transpose_apply]
      rw [forwardMatrix_nextVertex_reverse, forwardMatrix_nextVertex]
      simp [HigherHierarchyTrueGridAdjacency.edgeWeight,
        plusEdge, minusEdge, mul_comm]
  · have hreverse : ¬ (grid r m).Adj w v := by
      intro h'
      exact hadj h'.symm
    rw [probability_eq_zero_of_not_adjacent a b n v w hadj,
      probability_eq_zero_of_not_adjacent a b n w v hreverse]
    simp only [zero_mul, Real.sqrt_zero]
    -- PORT: at this pin unfolding `forwardMatrix` first leaves a function where a matrix is expected; it is
    -- unfolded after the entries are taken
    unfold HigherHierarchyTrueGridAdjacency.matrix adjacencyMatrix
    simp only [Matrix.add_apply, Matrix.transpose_apply]
    simp only [forwardMatrix]
    have hforward :
        (∑ i : Fin (r + 1),
          if hi : (v i).val < m then
            if w = nextVertex v i hi then
              HigherHierarchyTrueGridAdjacency.edgeWeight a b n v i
            else 0
          else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      split_ifs with hi heq
      · exact (hadj ⟨i, Or.inl ⟨hi, heq⟩⟩).elim
      · rfl
      · rfl
    have hback :
        (∑ i : Fin (r + 1),
          if hi : (w i).val < m then
            if v = nextVertex w i hi then
              HigherHierarchyTrueGridAdjacency.edgeWeight a b n w i
            else 0
          else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      split_ifs with hi heq
      · exact (hadj ⟨i, Or.inr ⟨hi, heq⟩⟩).elim
      · rfl
      · rfl
    rw [hforward, hback]
    norm_num

end HigherHierarchyBoxChannels

end

noncomputable section

set_option autoImplicit false

open Filter Topology
open scoped BigOperators InnerProductSpace Matrix Topology

namespace HigherHierarchyBoxPerron

open MetricCodes.Spherical.HigherHierarchy
open MetricCodes.Spherical.HigherHierarchyBoxSpectral

def constantVector (r m : ℕ) :
    HigherHierarchyFinitePerron.Space (BoxVertex r m) :=
  WithLp.toLp 2 fun _ : BoxVertex r m => (1 : ℝ)

theorem constantVector_ne_zero (r m : ℕ) :
    constantVector r m ≠ 0 := by
  intro hzero
  have h := congrArg
    (fun x : HigherHierarchyFinitePerron.Space (BoxVertex r m) =>
    x (fun _ => 0)) hzero
  simpa [constantVector] using h

theorem constantVector_norm_sq (r m : ℕ) :
    ‖constantVector r m‖ ^ 2 =
      (Fintype.card (BoxVertex r m) : ℝ) := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp [constantVector]

theorem constantVector_rayleigh {r m : ℕ}
    (edge : BoxVertex r m → Fin (r + 1) → ℝ) :
    HigherHierarchyFinitePerron.rayleigh
      (adjacencyMatrix edge) (constantVector r m) =
      constantRayleigh edge := by
  change
    @inner ℝ (HigherHierarchyFinitePerron.Space (BoxVertex r m)) _
      (HigherHierarchyFinitePerron.operator
        (adjacencyMatrix edge) (constantVector r m))
      (constantVector r m) /
        ‖constantVector r m‖ ^ 2 = constantRayleigh edge
  rw [PiLp.inner_apply]
  simp only [Real.inner_apply]
  change
    (∑ v : BoxVertex r m,
      (∑ w : BoxVertex r m,
        adjacencyMatrix edge v w * (1 : ℝ)) * (1 : ℝ)) /
          ‖constantVector r m‖ ^ 2 = constantRayleigh edge
  simp only [mul_one]
  rw [constantVector_norm_sq]
  rfl

theorem constantRayleigh_le_top {r m : ℕ}
    (edge : BoxVertex r m → Fin (r + 1) → ℝ) :
    constantRayleigh edge ≤
      HigherHierarchyFinitePerron.topEigenvalue (adjacencyMatrix edge) := by
  rw [← constantVector_rayleigh]
  exact HigherHierarchyFinitePerron.rayleigh_le_top (adjacencyMatrix edge)
    (constantVector r m) (constantVector_ne_zero r m)

theorem boxWidth_ratio_tendsto :
    Tendsto (fun m : ℕ => (m : ℝ) / ((m : ℝ) + 1))
      atTop (nhds 1) := by
  have hden : Tendsto (fun m : ℕ => (m : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right atTop 1
      (tendsto_natCast_atTop_atTop (R := ℝ))
  have hinv := tendsto_inv_atTop_zero.comp hden
  have hone : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (nhds 1) :=
    tendsto_const_nhds
  have hlimit := hone.sub hinv
  convert hlimit using 1
  · ext m
    dsimp [Function.comp_def]
    have hden' : (m : ℝ) + 1 ≠ 0 := by positivity
    field_simp
    ring
  · norm_num

theorem exists_boxWidth_spectral_gap
    {s gamma : ℝ} (hspectral : s < 2 * gamma) :
    ∃ m : ℕ, 0 < m ∧
      s < (2 * (m : ℝ) / (m + 1 : ℝ)) * gamma := by
  have htwo : Tendsto (fun _ : ℕ => (2 : ℝ)) atTop (nhds 2) :=
    tendsto_const_nhds
  have hfactor := (htwo.mul boxWidth_ratio_tendsto).mul_const gamma
  have hlimit :
      Tendsto (fun m : ℕ =>
        (2 * (m : ℝ) / (m + 1 : ℝ)) * gamma)
        atTop (nhds (2 * gamma)) := by
    convert hfactor using 1
    · ext m
      ring
    · ring_nf
  obtain ⟨m, hm, hpos⟩ :=
    ((hlimit.eventually (Ioi_mem_nhds hspectral)).and
      (eventually_gt_atTop (0 : ℕ))).exists
  exact ⟨m, hpos, hm⟩

theorem eventually_topEigenvalue_gt_of_edge_limits {r m : ℕ}
    (edge : ℕ → BoxVertex r m → Fin (r + 1) → ℝ)
    (weight : Fin (r + 1) → ℝ)
    (hlimit : ∀ (v : BoxVertex r m) (i : Fin (r + 1)),
      Tendsto (fun n : ℕ => edge n v i) atTop (nhds (weight i)))
    {s : ℝ}
    (hspectral :
      s < (2 * (m : ℝ) / (m + 1 : ℝ)) *
        ∑ i : Fin (r + 1), weight i) :
    ∀ᶠ n : ℕ in atTop,
      s < HigherHierarchyFinitePerron.topEigenvalue
        (adjacencyMatrix (edge n)) := by
  have h := (constantRayleigh_tendsto edge weight hlimit).eventually
    (Ioi_mem_nhds hspectral)
  filter_upwards [h] with n hn
  exact hn.trans_le (constantRayleigh_le_top (edge n))

theorem exists_boxWidth_eventually_actual_topEigenvalue_gt {r : ℕ}
    {a : Fin (r + 1) → ℝ} {b : Fin r → ℝ}
    (h : Interlacing a b) {s : ℝ}
    (hspectral : s < 2 * HigherHierarchy.Gamma a b) :
    ∃ m : ℕ, 0 < m ∧
      ∀ᶠ n : ℕ in atTop,
        s < HigherHierarchyFinitePerron.topEigenvalue
          (adjacencyMatrix
            (HigherHierarchy.RectangularVertices.edgeWeight
              (m := m) a b n)) := by
  obtain ⟨m, hm, hmargin⟩ :=
    exists_boxWidth_spectral_gap hspectral
  refine ⟨m, hm, ?_⟩
  apply eventually_topEigenvalue_gt_of_edge_limits
    (HigherHierarchy.RectangularVertices.edgeWeight (m := m) a b)
    (fun i => lagrangeWeight a b i * spectralAtom (a i))
    (fun v i =>
      HigherHierarchy.RectangularVertices.tendsto_edgeWeight a b h v i)
  simpa [HigherHierarchy.Gamma] using hmargin

theorem trueGrid_matrix_eq_rectangular {r m : ℕ}
    (a : Fin (r + 1) → ℝ) (b : Fin r → ℝ) (n : ℕ) :
    HigherHierarchyTrueGridAdjacency.matrix (m := m) a b n =
      adjacencyMatrix
        (HigherHierarchy.RectangularVertices.edgeWeight
          (m := m) a b n) := by
  rfl

theorem exists_boxWidth_eventually_positive_eigenpair_gt {r : ℕ}
    {a : Fin (r + 1) → ℝ} {b : Fin r → ℝ}
    (h : Interlacing a b) (ha : ∀ i, 0 < a i)
    {s : ℝ} (hspectral : s < 2 * HigherHierarchy.Gamma a b) :
    ∃ m : ℕ, 0 < m ∧
      ∀ᶠ n : ℕ in atTop,
        ∃ (eigenvalue : ℝ) (x : BoxVertex r m → ℝ),
          s < eigenvalue ∧
          (∀ v : BoxVertex r m, 0 < x v) ∧
          (∑ v : BoxVertex r m, x v ^ 2) = 1 ∧
          (∀ v : BoxVertex r m,
            ∑ w : BoxVertex r m,
                HigherHierarchyTrueGridAdjacency.matrix
                  (m := m) a b n v w * x w =
              eigenvalue * x v) := by
  obtain ⟨m, hm, hspectral'⟩ :=
    exists_boxWidth_eventually_actual_topEigenvalue_gt h hspectral
  refine ⟨m, hm, ?_⟩
  have hirreducible :=
    HigherHierarchyTrueGridAdjacency.eventually_matrix_irreducible
      (m := m) a b h ha hm
  filter_upwards [hspectral', hirreducible] with n hgap hconnected
  let A : Matrix (BoxVertex r m) (BoxVertex r m) ℝ :=
    HigherHierarchyTrueGridAdjacency.matrix (m := m) a b n
  obtain ⟨x, hpositive, hunit, heigen⟩ :=
    HigherHierarchyFinitePerron.exists_positive_unit_topEigenpair
      A (HigherHierarchyTrueGridAdjacency.matrix_symmetric a b n)
      hconnected
  refine ⟨HigherHierarchyFinitePerron.topEigenvalue A,
    x, ?_, hpositive, hunit, heigen⟩
  change
    s < HigherHierarchyFinitePerron.topEigenvalue
      (HigherHierarchyTrueGridAdjacency.matrix (m := m) a b n)
  rw [trueGrid_matrix_eq_rectangular]
  exact hgap

theorem exists_boxWidth_positive_gap_eventually_positive_eigenpair {r : ℕ}
    {a : Fin (r + 1) → ℝ} {b : Fin r → ℝ}
    (h : Interlacing a b) (ha : ∀ i, 0 < a i)
    {s : ℝ} (hspectral : s < 2 * HigherHierarchy.Gamma a b) :
    ∃ (m : ℕ) (gap : ℝ), 0 < m ∧ 0 < gap ∧
      ∀ᶠ n : ℕ in atTop,
        ∃ (eigenvalue : ℝ) (x : BoxVertex r m → ℝ),
          s + gap < eigenvalue ∧
          (∀ v : BoxVertex r m, 0 < x v) ∧
          (∑ v : BoxVertex r m, x v ^ 2) = 1 ∧
          (∀ v : BoxVertex r m,
            ∑ w : BoxVertex r m,
                HigherHierarchyTrueGridAdjacency.matrix
                  (m := m) a b n v w * x w =
              eigenvalue * x v) := by
  let gap : ℝ := (2 * HigherHierarchy.Gamma a b - s) / 2
  have hgap : 0 < gap := by
    dsimp [gap]
    linarith
  have hthreshold : s + gap < 2 * HigherHierarchy.Gamma a b := by
    dsimp [gap]
    linarith
  obtain ⟨m, hm, heigen⟩ :=
    exists_boxWidth_eventually_positive_eigenpair_gt h ha hthreshold
  exact ⟨m, gap, hm, hgap, heigen⟩

end HigherHierarchyBoxPerron

end

namespace HigherHierarchy

noncomputable section

set_option autoImplicit false

open Filter Topology
open scoped BigOperators Topology
open MetricCodes.Spherical.HigherChannel

theorem interlacing_strictAnti_stabilizer {r : ℕ}
    {a : Fin (r + 1) → ℝ} {b : Fin r → ℝ}
    (h : Interlacing a b) : StrictAnti b := by
  cases r with
  | zero => exact fun i => Fin.elim0 i
  | succ r =>
      apply Fin.strictAnti_iff_succ_lt.mpr
      intro i
      have hlow := (h.2 i.succ).1
      have hhigh := (h.2 i.castSucc).2
      have hindex : i.succ.castSucc = i.castSucc.succ := by
        apply Fin.ext
        simp
      rw [hindex] at hlow
      exact hlow.trans hhigh

theorem tendsto_flooredCoordinates_succ_ratio {I : Type*}
    (a : I → ℝ) (i : I) (ha : 0 ≤ a i) :
    Tendsto
      (fun n : ℕ =>
        (flooredCoordinates a (n + 1) i : ℝ) / (n : ℝ))
      atTop (nhds (a i)) := by
  have hweight := (tendsto_flooredCoordinates_ratio a i ha).comp
    (tendsto_add_atTop_nat 1)
  have hratio :
      Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ) / (n : ℝ))
        atTop (nhds (1 : ℝ)) := by
    have h := SpherePacking.tendsto_natCast_div_self.add
      (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ))
    convert h using 1
    · ext n
      push_cast
      ring
    · norm_num
  have hproduct := hweight.mul hratio
  have heq :
      (fun n : ℕ =>
        ((flooredCoordinates a (n + 1) i : ℝ) /
          ((n + 1 : ℕ) : ℝ)) *
            (((n + 1 : ℕ) : ℝ) / (n : ℝ))) =ᶠ[atTop]
      (fun n : ℕ =>
        (flooredCoordinates a (n + 1) i : ℝ) / (n : ℝ)) := by
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hn
    have hsucc : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp
  simpa [Function.comp_def] using hproduct.congr' heq

theorem tendsto_log_stabilizerDimension_floor_current_div_log_two
    {r : ℕ} (b : Fin (r + 1) → ℝ)
    (hb : ∀ i, 0 < b i) (hanti : StrictAnti b) :
    Tendsto
      (fun n : ℕ =>
        (Real.log (Weyl.dimension (n - 1) (Weyl.flooredWeight b n)) /
          (n : ℝ)) / Real.log 2)
      atTop (nhds (∑ i : Fin (r + 1), MetricCodes.sphericalEntropy (b i))) := by
  let lam : ℕ → Fin (r + 1) → ℕ :=
    fun n => Weyl.flooredWeight b (n + 1)
  have hbase := Weyl.tendsto_log_dimension_div_log_two lam b hb hanti
    (fun n => Weyl.flooredWeight_antitone hanti.antitone (n + 1))
    (fun i => by
      simpa [lam, Weyl.flooredWeight, Function.comp_def,
        Nat.cast_add, Nat.cast_one] using
        (tendsto_nat_floor_mul_atTop (b i) (hb i)).comp
          (tendsto_add_atTop_nat 1))
    (fun i => by
      simpa [lam, Weyl.flooredWeight, flooredCoordinates] using
        tendsto_flooredCoordinates_succ_ratio b i (hb i).le)
  have hshift := hbase.comp (tendsto_sub_atTop_nat 1)
  have hratio := SpherePacking.tendsto_nat_sequence_sub_cast_div
    (fun n : ℕ => n) 1 1 tendsto_id
      SpherePacking.tendsto_natCast_div_self
  have hproduct := hshift.mul hratio
  have heq :
      (fun n : ℕ =>
        ((Real.log (Weyl.dimension (n - 1) (lam (n - 1))) /
            ((n - 1 : ℕ) : ℝ)) / Real.log 2) *
          (((n - 1 : ℕ) : ℝ) / (n : ℝ))) =ᶠ[atTop]
      (fun n : ℕ =>
        (Real.log (Weyl.dimension (n - 1) (Weyl.flooredWeight b n)) /
          (n : ℝ)) / Real.log 2) := by
    filter_upwards [eventually_gt_atTop (1 : ℕ)] with n hn
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    have hpred : ((n - 1 : ℕ) : ℝ) ≠ 0 := by
      exact_mod_cast (show n - 1 ≠ 0 by omega)
    have hlog : Real.log 2 ≠ 0 :=
      (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne'
    have hindex : n - 1 + 1 = n := by omega
    simp only [lam, hindex]
    field_simp
  simpa using hproduct.congr' heq

end

noncomputable section

set_option autoImplicit false

open Filter Topology
open scoped BigOperators InnerProductSpace Matrix Topology
open MetricCodes.Spherical.HigherProjectionInstantiation

structure IndexedHierarchyGraph (n : ℕ) where
  vertexCount : ℕ
  ambientDimension : ℕ
  fibreDimension : ℕ
  channelDimension : ℕ
  graph : MetricCodes.HigherProjectionGraph.Data
    (Fin vertexCount) (SpherePoint n)
    ambientDimension fibreDimension channelDimension

theorem eventually_sphericalCode_card_lt_of_eventualGraphCertificates
    {s R gap : ℝ} (hs' : s < 1) (hgap : 0 < gap)
    (stable : ℕ → Prop) [DecidablePred stable]
    (hstable : ∀ᶠ n : ℕ in atTop, stable n)
    (G : (n : ℕ) → stable n → IndexedHierarchyGraph n)
    (hvertex : ∀ (n : ℕ) (h : stable n), 0 < (G n h).vertexCount)
    (hfibre : ∀ (n : ℕ) (h : stable n), 0 < (G n h).fibreDimension)
    (hcorrelation : ∀ (n : ℕ) (h : stable n) (x y : SpherePoint n),
      (G n h).graph.correlation x y =
        ⟪(x.val : SpherePacking.Euclidean n), y.val⟫_ℝ)
    (heigenvalue : ∀ᶠ n : ℕ in atTop,
      ∀ h : stable n, s + gap < (G n h).graph.eigenvalue)
    (hdimension : ∀ᶠ n : ℕ in atTop,
      ∀ h : stable n,
        ((1 - s) / gap) *
            ((∑ k : Fin (G n h).vertexCount,
                ((G n h).graph.dimension k : ℝ)) /
              ((G n h).fibreDimension : ℝ)) <
          (2 : ℝ) ^ (R * (n : ℝ))) :
    ∀ᶠ n : ℕ in atTop, ∀ C : SpherePacking.SphericalCode n s,
      (C.points.card : ℝ) < (2 : ℝ) ^ (R * (n : ℝ)) := by
  filter_upwards [hstable, heigenvalue, hdimension]
    with n hn heigen hrank
  intro C
  let H : IndexedHierarchyGraph n := G n hn
  have hHvertex : 0 < H.vertexCount := hvertex n hn
  have hHfibre : 0 < H.fibreDimension := hfibre n hn
  letI : Nonempty (Fin H.vertexCount) :=
    Fin.pos_iff_nonempty.mp hHvertex
  have hfinite := sphericalCode_bound_of_realized_graph
    H.graph (hcorrelation n hn) hHfibre hs'
      (show s < H.graph.eigenvalue by
        change s < (G n hn).graph.eigenvalue
        linarith [heigen hn]) C
  have hfactor :
      (1 - s) / (H.graph.eigenvalue - s) ≤ (1 - s) / gap := by
    apply (div_le_div_iff₀ (by
      change 0 < (G n hn).graph.eigenvalue - s
      linarith [heigen hn]) hgap).mpr
    nlinarith [sub_pos.mpr hs', heigen hn]
  have hratio :
      0 ≤
        (∑ k : Fin H.vertexCount, (H.graph.dimension k : ℝ)) /
          (H.fibreDimension : ℝ) := by
    exact div_nonneg
      (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _)
      (Nat.cast_nonneg _)
  refine lt_of_le_of_lt ?_ (hrank hn)
  exact hfinite.trans (mul_le_mul_of_nonneg_right hfactor hratio)

theorem eventually_const_mul_lt_rpow_of_logRate
    {q : ℕ → ℝ} {L R K : ℝ}
    (hq : ∀ᶠ n : ℕ in atTop, 0 < q n)
    (hlim : Tendsto
      (fun n : ℕ => (Real.log (q n) / (n : ℝ)) / Real.log 2)
      atTop (nhds L))
    (hR : L < R) (hK : 0 < K) :
    ∀ᶠ n : ℕ in atTop, K * q n < (2 : ℝ) ^ (R * (n : ℝ)) := by
  have hconstant :=
    (tendsto_const_div_atTop_nhds_zero_nat (Real.log K)).div_const
      (Real.log 2)
  have hsum :
      Tendsto
        (fun n : ℕ =>
          (Real.log K / (n : ℝ)) / Real.log 2 +
            (Real.log (q n) / (n : ℝ)) / Real.log 2)
        atTop (nhds L) := by
    simpa using hconstant.add hlim
  have heq :
      (fun n : ℕ =>
        (Real.log K / (n : ℝ)) / Real.log 2 +
          (Real.log (q n) / (n : ℝ)) / Real.log 2) =ᶠ[atTop]
        (fun n : ℕ =>
          (Real.log (K * q n) / (n : ℝ)) / Real.log 2) := by
    filter_upwards [hq] with n hn
    rw [Real.log_mul hK.ne' hn.ne']
    ring
  have hrate := (hsum.congr' heq).eventually (Iio_mem_nhds hR)
  filter_upwards [hrate, hq, eventually_gt_atTop (0 : ℕ)]
    with n hn hqn hnpos
  have hnreal : 0 < (n : ℝ) := by exact_mod_cast hnpos
  have hlogtwo : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hpositive : 0 < K * q n := mul_pos hK hqn
  have hlog : Real.log (K * q n) < (R * Real.log 2) * (n : ℝ) :=
    (div_lt_iff₀ hnreal).mp ((div_lt_iff₀ hlogtwo).mp hn)
  calc
    K * q n = Real.exp (Real.log (K * q n)) :=
      (Real.exp_log hpositive).symm
    _ < Real.exp (Real.log 2 * (R * (n : ℝ))) := by
      apply Real.exp_lt_exp.mpr
      nlinarith
    _ = (2 : ℝ) ^ (R * (n : ℝ)) :=
      (Real.rpow_def_of_pos (by norm_num) _).symm

theorem eventually_const_mul_rectangularWeylQuotient_lt
    {r m : ℕ} {R K : ℝ}
    (a : Fin (r + 2) → ℝ) (b : Fin (r + 1) → ℝ)
    (h : Interlacing a b) (hlast : 0 < a (Fin.last (r + 1)))
    (hR : Phi a b < R) (hK : 0 < K) :
    ∀ᶠ n : ℕ in atTop,
      K *
          (RectangularVertices.dimensionSum (m := m) a n /
            Weyl.dimension (n - 1)
              (Weyl.flooredWeight b n)) <
        (2 : ℝ) ^ (R * (n : ℝ)) := by
  have ha : ∀ i, 0 < a i := fun i =>
    hlast.trans_le (h.strictAnti_ambient.antitone i.le_last)
  have hb : ∀ i, 0 < b i := h.stabilizer_pos
  have hanti : StrictAnti a := h.strictAnti_ambient
  have hbanti : StrictAnti b := interlacing_strictAnti_stabilizer h
  have hpositive :
      ∀ᶠ n : ℕ in atTop,
        0 <
          RectangularVertices.dimensionSum (m := m) a n /
            Weyl.dimension (n - 1)
              (Weyl.flooredWeight b n) := by
    filter_upwards [RectangularVertices.eventually_vertexDimension_pos_all
      (m := m) a ha hanti, eventually_ge_atTop (2 * r + 5)]
      with n hn hstable
    apply div_pos
    · unfold RectangularVertices.dimensionSum
      apply Finset.sum_pos
      · intro i _
        exact hn i
      · exact Finset.univ_nonempty
    · apply Weyl.dimension_pos (by omega)
      exact Weyl.flooredWeight_antitone hbanti.antitone n
  have hlimit :
      Tendsto
        (fun n : ℕ =>
          (Real.log
            (RectangularVertices.dimensionSum (m := m) a n /
              Weyl.dimension (n - 1)
                (Weyl.flooredWeight b n)) /
            (n : ℝ)) / Real.log 2)
        atTop (nhds (Phi a b)) := by
    have hambient := RectangularVertices.tendsto_log_dimensionSum_div_log_two
      (m := m) a ha hanti
    have hstabilizer :=
      tendsto_log_stabilizerDimension_floor_current_div_log_two b hb hbanti
    have hdifference := hambient.sub hstabilizer
    apply hdifference.congr'
    filter_upwards [RectangularVertices.eventually_vertexDimension_pos_all
      (m := m) a ha hanti, eventually_ge_atTop (2 * r + 5)]
      with n hn hstable
    have hambientpos : 0 < RectangularVertices.dimensionSum (m := m) a n := by
      unfold RectangularVertices.dimensionSum
      exact Finset.sum_pos (fun i _ => hn i) Finset.univ_nonempty
    have hstabilizerpos :
        0 < Weyl.dimension (n - 1) (Weyl.flooredWeight b n) :=
      Weyl.dimension_pos (by omega)
        (Weyl.flooredWeight_antitone hbanti.antitone n)
    rw [Real.log_div hambientpos.ne' hstabilizerpos.ne']
    ring
  exact eventually_const_mul_lt_rpow_of_logRate hpositive hlimit hR hK

theorem fixedLevelHierarchyCodeBound_levelZero
    {s R : ℝ} (hs : 0 < s) (hs' : s < 1)
    (a : Fin 1 → ℝ) (b : Fin 0 → ℝ)
    (hinterlacing : Interlacing a b)
    (hspectral : s < 2 * Gamma a b)
    (hR : Phi a b < R) :
    ∀ᶠ n : ℕ in atTop, ∀ C : SpherePacking.SphericalCode n s,
      (C.points.card : ℝ) < (2 : ℝ) ^ (R * (n : ℝ)) := by
  filter_upwards [eventually_sphericalCode_card_lt_levelZero
    hs hs' a b hinterlacing hspectral, eventually_gt_atTop (0 : ℕ)]
    with n hn hnpos
  intro C
  refine (hn C).trans ?_
  apply Real.strictMono_rpow_of_base_gt_one (by norm_num : (1 : ℝ) < 2)
  have hnreal : 0 < (n : ℝ) := by exact_mod_cast hnpos
  nlinarith [mul_pos (sub_pos.mpr hR) hnreal]

theorem fixedLevelHierarchyCodeBound_of_positiveTerminal
    (hpositive : ∀ {r : ℕ} {s R : ℝ}, 0 < s → s < 1 →
      ∀ (a : Fin (r + 1) → ℝ) (b : Fin r → ℝ),
        Interlacing a b → 0 < a (Fin.last r) →
          s < 2 * Gamma a b → Phi a b < R →
            ∀ᶠ n : ℕ in atTop,
              ∀ C : SpherePacking.SphericalCode n s,
                (C.points.card : ℝ) < (2 : ℝ) ^ (R * (n : ℝ))) :
    FixedLevelHierarchyCodeBound := by
  intro r s R hs hs' a b hinterlacing hspectral hR
  by_cases hlast : 0 < a (Fin.last r)
  · exact hpositive hs hs' a b hinterlacing hlast hspectral hR
  · have hzero : a (Fin.last r) = 0 :=
      le_antisymm (le_of_not_gt hlast)
        (hinterlacing.ambient_nonneg (Fin.last r))
    cases r with
    | zero =>
        exact fixedLevelHierarchyCodeBound_levelZero
          hs hs' a b hinterlacing hspectral hR
    | succ r =>
        obtain ⟨A, hApos, hA, hGamma, hPhi⟩ :=
          exists_sameLevel_opening_strict_refinement
            (Nat.succ_pos r) hinterlacing hzero
        exact hpositive hs hs' A b hA hApos
          (by nlinarith) (by linarith)

theorem fixedLevelHierarchyCodeBound_of_actualRectangularGraphs
    (hboxes : ∀ {r : ℕ} {s R : ℝ}, 0 < s → s < 1 →
      ∀ (a : Fin (r + 2) → ℝ) (b : Fin (r + 1) → ℝ),
        Interlacing a b → 0 < a (Fin.last (r + 1)) →
          s < 2 * Gamma a b → Phi a b < R →
            ∃ (m : ℕ) (gap : ℝ) (_ : 0 < gap)
              (stable : ℕ → Prop) (_ : DecidablePred stable)
              (_ : ∀ᶠ n : ℕ in atTop, stable n)
              (G : (n : ℕ) → stable n → IndexedHierarchyGraph n),
                (∀ (n : ℕ) (h : stable n), 0 < (G n h).vertexCount) ∧
                (∀ (n : ℕ) (h : stable n), 0 < (G n h).fibreDimension) ∧
                (∀ (n : ℕ) (h : stable n) (x y : SpherePoint n),
                  (G n h).graph.correlation x y =
                    ⟪(x.val : SpherePacking.Euclidean n), y.val⟫_ℝ) ∧
                (∀ᶠ n : ℕ in atTop,
                  ∀ h : stable n,
                    s + gap < (G n h).graph.eigenvalue) ∧
                (∀ᶠ n : ℕ in atTop,
                  ∀ h : stable n,
                    (∑ i : Fin (G n h).vertexCount,
                        ((G n h).graph.dimension i : ℝ)) /
                      ((G n h).fibreDimension : ℝ) =
                      RectangularVertices.dimensionSum (m := m) a n /
                        Weyl.dimension (n - 1)
                          (Weyl.flooredWeight b n))) :
    FixedLevelHierarchyCodeBound := by
  apply fixedLevelHierarchyCodeBound_of_positiveTerminal
  intro r s R hs hs' a b hinterlacing hlast hspectral hR
  cases r with
  | zero =>
      exact fixedLevelHierarchyCodeBound_levelZero
        hs hs' a b hinterlacing hspectral hR
  | succ r =>
      obtain ⟨m, gap, hgap, stable, hdec, hstable, G,
          hvertex, hfibre, hcorrelation, heigenvalue, hrank⟩ :=
        hboxes hs hs' a b hinterlacing hlast hspectral hR
      letI : DecidablePred stable := hdec
      have hK : 0 < (1 - s) / gap :=
        div_pos (sub_pos.mpr hs') hgap
      have hweyl := eventually_const_mul_rectangularWeylQuotient_lt
        (m := m) a b hinterlacing hlast hR hK
      have hdimension :
          ∀ᶠ n : ℕ in atTop,
            ∀ h : stable n,
              ((1 - s) / gap) *
                ((∑ i : Fin (G n h).vertexCount,
                    ((G n h).graph.dimension i : ℝ)) /
                  ((G n h).fibreDimension : ℝ)) <
                (2 : ℝ) ^ (R * (n : ℝ)) := by
        filter_upwards [hweyl, hrank] with n hn hnr h
        rw [hnr h]
        exact hn
      exact eventually_sphericalCode_card_lt_of_eventualGraphCertificates
        hs' hgap stable hstable G hvertex hfibre hcorrelation
        heigenvalue hdimension

end

end HigherHierarchy

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 800000

open scoped BigOperators InnerProductSpace TensorProduct

namespace HigherYoungActualGraphAssembly

open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherYoungGraphAssembly
open MetricCodes.Spherical.HigherYoungMovingFibres
open MetricCodes.Spherical.HigherProjectionInstantiation

abbrev YoungAmbient {I : Type*} [Fintype I] [DecidableEq I]
    {r : ℕ} (n : ℕ) (lam : I → Fin (r + 1) → ℕ) :=
  VertexAmbient (YoungVertex (n := n) lam)

abbrev YoungCoordinateAmbient {I : Type*} [Fintype I] [DecidableEq I]
    {r : ℕ} (n : ℕ) (lam : I → Fin (r + 1) → ℕ) :=
  SpherePacking.Euclidean n ⊗[ℝ] YoungAmbient n lam

def coordinateInclusion {I : Type*} [Fintype I] [DecidableEq I]
    {r n : ℕ} (lam : I → Fin (r + 1) → ℕ) (i : I) :
    (SpherePacking.Euclidean n ⊗[ℝ] YoungVertex (n := n) lam i) →ₗᵢ[ℝ]
      YoungCoordinateAmbient n lam :=
  TensorProduct.mapIsometry
    (LinearIsometryEquiv.refl ℝ
      (SpherePacking.Euclidean n)).toLinearIsometry
    (vertexInclusion (YoungVertex (n := n) lam) i)

@[simp] theorem coordinateInclusion_tmul
    {I : Type*} [Fintype I] [DecidableEq I]
    {r n : ℕ} (lam : I → Fin (r + 1) → ℕ) (i : I)
    (x : SpherePacking.Euclidean n) (v : YoungVertex (n := n) lam i) :
    coordinateInclusion (n := n) lam i (x ⊗ₜ[ℝ] v) =
      x ⊗ₜ[ℝ] vertexInclusion (YoungVertex (n := n) lam) i v := rfl

theorem coordinateInclusion_orthogonal
    {I : Type*} [Fintype I] [DecidableEq I]
    {r n : ℕ} (lam : I → Fin (r + 1) → ℕ)
    {i j : I} (hij : i ≠ j) :
    (coordinateInclusion (n := n) lam i).adjoint.comp
      (coordinateInclusion (n := n) lam j).toLinearMap = 0 := by
  apply LinearMap.ext
  intro t
  apply TensorProduct.ext_iff_inner_right.mpr
  intro x v
  rw [LinearMap.zero_apply, inner_zero_left]
  simp only [LinearMap.comp_apply]
  rw [LinearMap.adjoint_inner_left]
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul y w =>
      change
        ⟪coordinateInclusion (n := n) lam j (y ⊗ₜ[ℝ] w),
          coordinateInclusion (n := n) lam i (x ⊗ₜ[ℝ] v)⟫_ℝ = 0
      rw [coordinateInclusion_tmul, coordinateInclusion_tmul,
        TensorProduct.inner_tmul]
      have hblock :
          ⟪vertexInclusion (YoungVertex (n := n) lam) i v,
            vertexInclusion (YoungVertex (n := n) lam) j w⟫_ℝ = 0 := by
        rw [PiLp.inner_apply]
        apply Finset.sum_eq_zero
        intro k _
        by_cases hki : k = i
        · subst k
          rw [vertexInclusion_apply_self,
            vertexInclusion_apply_ne (YoungVertex (n := n) lam) hij]
          exact inner_zero_right _
        · rw [vertexInclusion_apply_ne (YoungVertex (n := n) lam) hki]
          exact inner_zero_left _
      have hblock' :
          ⟪vertexInclusion (YoungVertex (n := n) lam) j w,
            vertexInclusion (YoungVertex (n := n) lam) i v⟫_ℝ = 0 := by
        rw [real_inner_comm]
        exact hblock
      rw [hblock', mul_zero]
  | add t s ht hs =>
      rw [map_add, inner_add_left, ht, hs, add_zero]

@[simp] theorem coordinateInclusion_adjoint_axis_self
    {I : Type*} [Fintype I] [DecidableEq I]
    {r n : ℕ} (lam : I → Fin (r + 1) → ℕ) (i : I)
    (x : SpherePacking.Euclidean n) (v : YoungVertex (n := n) lam i) :
    (coordinateInclusion (n := n) lam i).adjoint
      (x ⊗ₜ[ℝ] vertexInclusion (YoungVertex (n := n) lam) i v) =
        x ⊗ₜ[ℝ] v := by
  rw [← coordinateInclusion_tmul]
  change
    ((coordinateInclusion (n := n) lam i).adjoint.comp
      (coordinateInclusion (n := n) lam i).toLinearMap) (x ⊗ₜ[ℝ] v) = _
  rw [(coordinateInclusion (n := n) lam i).adjoint_comp_self']
  rfl

@[simp] theorem coordinateInclusion_adjoint_axis_ne
    {I : Type*} [Fintype I] [DecidableEq I]
    {r n : ℕ} (lam : I → Fin (r + 1) → ℕ)
    (i j : I) (hij : i ≠ j)
    (x : SpherePacking.Euclidean n) (v : YoungVertex (n := n) lam j) :
    (coordinateInclusion (n := n) lam i).adjoint
      (x ⊗ₜ[ℝ] vertexInclusion (YoungVertex (n := n) lam) j v) = 0 := by
  rw [← coordinateInclusion_tmul]
  change
    ((coordinateInclusion (n := n) lam i).adjoint.comp
      (coordinateInclusion (n := n) lam j).toLinearMap) (x ⊗ₜ[ℝ] v) = 0
  rw [coordinateInclusion_orthogonal lam hij]
  rfl

def liftChannel {I : Type*} [Fintype I] [DecidableEq I]
    {r n : ℕ} (lam : I → Fin (r + 1) → ℕ) (target source : I)
    (T : YoungVertex (n := n) lam source →ₗᵢ[ℝ]
      (SpherePacking.Euclidean n ⊗[ℝ] YoungVertex (n := n) lam target)) :
    YoungAmbient n lam →ₗ[ℝ] YoungCoordinateAmbient n lam :=
  ((coordinateInclusion (n := n) lam target).toLinearMap.comp T.toLinearMap).comp
    (vertexInclusion (YoungVertex (n := n) lam) source).adjoint

theorem liftChannel_adjoint_comp_self
    {I : Type*} [Fintype I] [DecidableEq I]
    {r n : ℕ} (lam : I → Fin (r + 1) → ℕ) (target source : I)
    (T : YoungVertex (n := n) lam source →ₗᵢ[ℝ]
      (SpherePacking.Euclidean n ⊗[ℝ] YoungVertex (n := n) lam target)) :
    (liftChannel lam target source T).adjoint.comp
      (liftChannel lam target source T) =
        vertexProjection (YoungVertex (n := n) lam) source := by
  apply LinearMap.ext
  intro v
  apply ext_inner_right ℝ
  intro w
  change
    ⟪(liftChannel lam target source T).adjoint
        (liftChannel lam target source T v), w⟫_ℝ =
      ⟪vertexInclusion (YoungVertex (n := n) lam) source
        ((vertexInclusion (YoungVertex (n := n) lam) source).adjoint v),
          w⟫_ℝ
  rw [LinearMap.adjoint_inner_left]
  calc
    ⟪liftChannel lam target source T v,
      liftChannel lam target source T w⟫_ℝ =
        ⟪(vertexInclusion (YoungVertex (n := n) lam) source).adjoint v,
          (vertexInclusion (YoungVertex (n := n) lam) source).adjoint w⟫_ℝ := by
            change
              ⟪coordinateInclusion (n := n) lam target
                  (T ((vertexInclusion (YoungVertex (n := n) lam) source).adjoint v)),
                coordinateInclusion (n := n) lam target
                  (T ((vertexInclusion (YoungVertex (n := n) lam) source).adjoint w))⟫_ℝ = _
            rw [(coordinateInclusion (n := n) lam target).inner_map_map,
              T.inner_map_map]
            rfl
    _ = ⟪vertexInclusion (YoungVertex (n := n) lam) source
          ((vertexInclusion (YoungVertex (n := n) lam) source).adjoint v),
            w⟫_ℝ :=
            LinearMap.adjoint_inner_right
              (vertexInclusion (YoungVertex (n := n) lam) source).toLinearMap
                ((vertexInclusion (YoungVertex (n := n) lam) source).adjoint v) w

theorem liftChannel_orthogonal_of_target_ne
    {I : Type*} [Fintype I] [DecidableEq I]
    {r n : ℕ} (lam : I → Fin (r + 1) → ℕ)
    (target source target' source' : I)
    (T : YoungVertex (n := n) lam source →ₗᵢ[ℝ]
      (SpherePacking.Euclidean n ⊗[ℝ] YoungVertex (n := n) lam target))
    (T' : YoungVertex (n := n) lam source' →ₗᵢ[ℝ]
      (SpherePacking.Euclidean n ⊗[ℝ] YoungVertex (n := n) lam target'))
    (hne : target ≠ target') :
    (liftChannel lam target source T).adjoint.comp
      (liftChannel lam target' source' T') = 0 := by
  apply LinearMap.ext
  intro v
  apply ext_inner_right ℝ
  intro w
  rw [LinearMap.zero_apply, inner_zero_left]
  change
    ⟪(liftChannel lam target source T).adjoint
      (liftChannel lam target' source' T' v), w⟫_ℝ = 0
  rw [LinearMap.adjoint_inner_left]
  change
    ⟪coordinateInclusion (n := n) lam target'
        (T' ((vertexInclusion (YoungVertex (n := n) lam) source').adjoint v)),
      coordinateInclusion (n := n) lam target
        (T ((vertexInclusion (YoungVertex (n := n) lam) source).adjoint w))⟫_ℝ = 0
  let z := T' ((vertexInclusion (YoungVertex (n := n) lam) source').adjoint v)
  let q := T ((vertexInclusion (YoungVertex (n := n) lam) source).adjoint w)
  have hzero := congrArg
    (fun A : (SpherePacking.Euclidean n ⊗[ℝ]
      YoungVertex (n := n) lam target') →ₗ[ℝ]
        (SpherePacking.Euclidean n ⊗[ℝ]
          YoungVertex (n := n) lam target) => A z)
    (coordinateInclusion_orthogonal lam hne)
  change
    (coordinateInclusion (n := n) lam target).adjoint
      (coordinateInclusion (n := n) lam target' z) = 0 at hzero
  calc
    ⟪coordinateInclusion (n := n) lam target' z,
      coordinateInclusion (n := n) lam target q⟫_ℝ =
        ⟪(coordinateInclusion (n := n) lam target).adjoint
          (coordinateInclusion (n := n) lam target' z), q⟫_ℝ :=
            (LinearMap.adjoint_inner_left
              (coordinateInclusion (n := n) lam target).toLinearMap q
                (coordinateInclusion (n := n) lam target' z)).symm
    _ = 0 := by simp [hzero]

theorem liftChannel_orthogonal_of_clebsch
    {I : Type*} [Fintype I] [DecidableEq I]
    {r n : ℕ} (lam : I → Fin (r + 1) → ℕ)
    (target source source' : I)
    (T : YoungVertex (n := n) lam source →ₗᵢ[ℝ]
      (SpherePacking.Euclidean n ⊗[ℝ] YoungVertex (n := n) lam target))
    (T' : YoungVertex (n := n) lam source' →ₗᵢ[ℝ]
      (SpherePacking.Euclidean n ⊗[ℝ] YoungVertex (n := n) lam target))
    (horthogonal : T.adjoint.comp T'.toLinearMap = 0) :
    (liftChannel lam target source T).adjoint.comp
      (liftChannel lam target source' T') = 0 := by
  apply LinearMap.ext
  intro v
  apply ext_inner_right ℝ
  intro w
  rw [LinearMap.zero_apply, inner_zero_left]
  change
    ⟪(liftChannel lam target source T).adjoint
      (liftChannel lam target source' T' v), w⟫_ℝ = 0
  rw [LinearMap.adjoint_inner_left]
  change
    ⟪coordinateInclusion (n := n) lam target
        (T' ((vertexInclusion (YoungVertex (n := n) lam) source').adjoint v)),
      coordinateInclusion (n := n) lam target
        (T ((vertexInclusion (YoungVertex (n := n) lam) source).adjoint w))⟫_ℝ = 0
  rw [(coordinateInclusion (n := n) lam target).inner_map_map]
  let z := (vertexInclusion (YoungVertex (n := n) lam) source').adjoint v
  let q := (vertexInclusion (YoungVertex (n := n) lam) source).adjoint w
  have hzero := congrArg
    (fun A : YoungVertex (n := n) lam source' →ₗ[ℝ]
      YoungVertex (n := n) lam source => A z)
    horthogonal
  change T.adjoint (T' z) = 0 at hzero
  calc
    ⟪T' z, T q⟫_ℝ = ⟪T.adjoint (T' z), q⟫_ℝ :=
      (LinearMap.adjoint_inner_left T.toLinearMap q (T' z)).symm
    _ = 0 := by
      rw [hzero]
      exact inner_zero_left q

theorem liftChannel_adjoint_axis_self
    {I : Type*} [Fintype I] [DecidableEq I]
    {r n : ℕ} (lam : I → Fin (r + 1) → ℕ)
    (target source : I)
    (T : YoungVertex (n := n) lam source →ₗᵢ[ℝ]
      (SpherePacking.Euclidean n ⊗[ℝ] YoungVertex (n := n) lam target))
    (x : SpherePoint n) (v : YoungVertex (n := n) lam target) :
    (liftChannel lam target source T).adjoint
      (axisTensor x
        (vertexInclusion (YoungVertex (n := n) lam) target v)) =
      vertexInclusion (YoungVertex (n := n) lam) source
        (T.adjoint (x.val ⊗ₜ[ℝ] v)) := by
  unfold liftChannel
  rw [LinearMap.adjoint_comp, LinearMap.adjoint_comp,
    LinearMap.adjoint_adjoint]
  change
    vertexInclusion (YoungVertex (n := n) lam) source
      (T.adjoint
        ((coordinateInclusion (n := n) lam target).adjoint
          (x.val ⊗ₜ[ℝ]
            vertexInclusion (YoungVertex (n := n) lam) target v))) = _
  rw [coordinateInclusion_adjoint_axis_self]

theorem liftChannel_adjoint_axis_ne
    {I : Type*} [Fintype I] [DecidableEq I]
    {r n : ℕ} (lam : I → Fin (r + 1) → ℕ)
    (target source j : I)
    (T : YoungVertex (n := n) lam source →ₗᵢ[ℝ]
      (SpherePacking.Euclidean n ⊗[ℝ] YoungVertex (n := n) lam target))
    (h : target ≠ j)
    (x : SpherePoint n) (v : YoungVertex (n := n) lam j) :
    (liftChannel lam target source T).adjoint
      (axisTensor x
        (vertexInclusion (YoungVertex (n := n) lam) j v)) = 0 := by
  unfold liftChannel
  rw [LinearMap.adjoint_comp, LinearMap.adjoint_comp,
    LinearMap.adjoint_adjoint]
  change
    vertexInclusion (YoungVertex (n := n) lam) source
      (T.adjoint
        ((coordinateInclusion (n := n) lam target).adjoint
          (x.val ⊗ₜ[ℝ]
            vertexInclusion (YoungVertex (n := n) lam) j v))) = 0
  rw [coordinateInclusion_adjoint_axis_ne lam target j h,
    map_zero, map_zero]

def actualYoungChannel
    {I : Type*} [Fintype I] [DecidableEq I]
    {r n : ℕ} (lam : I → Fin (r + 1) → ℕ)
    (probability : I → I → ℝ)
    (edge : (target source : I) → 0 < probability target source →
      YoungVertex (n := n) lam source →ₗᵢ[ℝ]
        (SpherePacking.Euclidean n ⊗[ℝ]
          YoungVertex (n := n) lam target))
    (target source : I) :
    YoungAmbient n lam →ₗ[ℝ] YoungCoordinateAmbient n lam :=
  if h : 0 < probability target source then
    liftChannel lam target source (edge target source h)
  else 0

def actualYoungHilbertGraph
    {I : Type*} [Fintype I] [DecidableEq I]
    {r n : ℕ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]
    (lam : I → Fin (r + 1) → ℕ)
    (o : SpherePoint n)
    (base : (i : I) → E →ₗᵢ[ℝ] YoungVertex (n := n) lam i)
    (hfibre : 0 < Module.finrank ℝ E)
    (probability : I → I → ℝ)
    (hprobability : ∀ target source, 0 ≤ probability target source)
    (hbalance : ∀ target source,
      (Module.finrank ℝ (YoungVertex (n := n) lam target) : ℝ) *
          probability target source =
        (Module.finrank ℝ (YoungVertex (n := n) lam source) : ℝ) *
          probability source target)
    (edge : (target source : I) → 0 < probability target source →
      YoungVertex (n := n) lam source →ₗᵢ[ℝ]
        (SpherePacking.Euclidean n ⊗[ℝ]
          YoungVertex (n := n) lam target))
    (horthogonal : ∀ target source source'
      (h : 0 < probability target source)
      (h' : 0 < probability target source'),
        source ≠ source' →
          (edge target source h).adjoint.comp
            (edge target source' h').toLinearMap = 0)
    (hclebsch : ∀ target source
      (h : 0 < probability target source)
      (x : SpherePoint n) (v : E),
        (edge target source h).adjoint
          (x.val ⊗ₜ[ℝ]
            movingYoungFibre (lam target) o (base target) x v) =
          Real.sqrt (probability target source) •
            movingYoungFibre (lam source) o (base source) x v)
    (eigenvalue : ℝ) (heigenvalue : 0 < eigenvalue)
    (eigenvector : I → ℝ)
    (heigenvector : ∀ i, 0 < eigenvector i)
    (heigenvector_unit : (∑ i, eigenvector i ^ 2) = 1)
    (heigenvector_equation : ∀ i,
      (∑ j, Real.sqrt
        (probability i j * probability j i) * eigenvector j) =
          eigenvalue * eigenvector i) :
    RealizedHilbertGraph I (SpherePoint n) E
      (YoungAmbient n lam) (YoungCoordinateAmbient n lam) where
  dimension i := Module.finrank ℝ (YoungVertex (n := n) lam i)
  dimension_pos i := by
    have hle := LinearMap.finrank_le_finrank_of_injective
      (base i).injective
    omega
  block i := vertexProjection (YoungVertex (n := n) lam) i
  block_adjoint i := vertexProjection_adjoint _ i
  block_idempotent i := vertexProjection_idempotent _ i
  block_orthogonal i j h := vertexProjection_orthogonal _ h
  block_complete := sum_vertexProjection _
  block_trace i := trace_vertexProjection _ i
  fibre i x := movingYoungBlockFibre lam o base i x
  fibre_support i x := movingYoungBlockFibre_support lam o base i x
  correlation x y := ⟪(x.val : SpherePacking.Euclidean n), y.val⟫_ℝ
  axis x := axisTensor x
  axis_inner x y := axisTensor_adjoint_comp x y
  probability := probability
  probability_nonneg := hprobability
  balance := hbalance
  channel := actualYoungChannel lam probability edge
  channel_isometry target source := by
    by_cases h : 0 < probability target source
    · simp only [actualYoungChannel, dif_pos h, if_pos h]
      exact liftChannel_adjoint_comp_self lam target source
        (edge target source h)
    · simp [actualYoungChannel, h]
  channel_orthogonal target source target' source' hpair := by
    by_cases h : 0 < probability target source
    · by_cases h' : 0 < probability target' source'
      · simp only [actualYoungChannel, dif_pos h, dif_pos h']
        by_cases htarget : target = target'
        · subst target'
          have hsource : source ≠ source' := by
            intro heq
            apply hpair
            simp [heq]
          exact liftChannel_orthogonal_of_clebsch lam target source source'
            (edge target source h) (edge target source' h')
            (horthogonal target source source' h h' hsource)
        · exact liftChannel_orthogonal_of_target_ne lam
            target source target' source'
            (edge target source h) (edge target' source' h') htarget
      · simp [actualYoungChannel, h']
    · simp [actualYoungChannel, h]
  channel_axis target source j x := by
    by_cases hp : 0 < probability target source
    · simp only [actualYoungChannel, dif_pos hp]
      by_cases hj : target = j
      · subst j
        simp only [if_pos rfl]
        apply LinearMap.ext
        intro v
        change
          (liftChannel lam target source
            (edge target source hp)).adjoint
              (axisTensor x
                (vertexInclusion (YoungVertex (n := n) lam) target
                  (movingYoungFibre (lam target) o (base target) x v))) =
            Real.sqrt (probability target source) •
              vertexInclusion (YoungVertex (n := n) lam) source
                (movingYoungFibre (lam source) o (base source) x v)
        rw [liftChannel_adjoint_axis_self,
          hclebsch target source hp x v, map_smul]
      · simp only [if_neg hj]
        apply LinearMap.ext
        intro v
        change
          (liftChannel lam target source
            (edge target source hp)).adjoint
              (axisTensor x
                (vertexInclusion (YoungVertex (n := n) lam) j
                  (movingYoungFibre (lam j) o (base j) x v))) = 0
        exact liftChannel_adjoint_axis_ne lam target source j
          (edge target source hp) hj x _
    · have hzero : probability target source = 0 :=
        le_antisymm (le_of_not_gt hp)
          (hprobability target source)
      simp [actualYoungChannel, hp, hzero]
  eigenvalue := eigenvalue
  eigenvalue_pos := heigenvalue
  eigenvector := eigenvector
  eigenvector_pos := heigenvector
  eigenvector_unit := heigenvector_unit
  eigenvector_equation := heigenvector_equation

def actualYoungIndexedHierarchyGraph
    {k r n : ℕ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]
    (lam : Fin k → Fin (r + 1) → ℕ)
    (G : RealizedHilbertGraph (Fin k) (SpherePoint n) E
      (YoungAmbient n lam) (YoungCoordinateAmbient n lam)) :
    MetricCodes.Spherical.HigherHierarchy.IndexedHierarchyGraph n where
  vertexCount := k
  ambientDimension := Module.finrank ℝ (YoungAmbient n lam)
  fibreDimension := Module.finrank ℝ E
  channelDimension := Module.finrank ℝ (YoungCoordinateAmbient n lam)
  graph := G.toFiniteData

abbrev BoxIndex (r m : ℕ) :=
  Fin (Fintype.card
    (MetricCodes.Spherical.HigherHierarchy.RectangularVertices.Vertex r m))

def boxSignature {r m : ℕ} (a : Fin (r + 1) → ℝ) (n : ℕ)
    (i : BoxIndex r m) : Fin (r + 1) → ℕ :=
  MetricCodes.Spherical.HigherHierarchy.RectangularVertices.signature a n
    ((Fintype.equivFin
      (MetricCodes.Spherical.HigherHierarchy.RectangularVertices.Vertex
        r m)).symm i)

theorem sum_boxSignature_weyl
    {r m : ℕ} (a : Fin (r + 1) → ℝ) (n : ℕ) :
    (∑ i : BoxIndex r m,
      MetricCodes.Spherical.HigherHierarchy.Weyl.dimension n
        (boxSignature (m := m) a n i)) =
      MetricCodes.Spherical.HigherHierarchy.RectangularVertices.dimensionSum
        (m := m) a n := by
  classical
  unfold boxSignature
  unfold MetricCodes.Spherical.HigherHierarchy.RectangularVertices.dimensionSum
    MetricCodes.Spherical.HigherHierarchy.RectangularVertices.vertexDimension
  exact (Fintype.equivFin
    (MetricCodes.Spherical.HigherHierarchy.RectangularVertices.Vertex
      r m)).symm.sum_comp
        (fun v : MetricCodes.Spherical.HigherHierarchy.RectangularVertices.Vertex
          r m =>
            MetricCodes.Spherical.HigherHierarchy.Weyl.dimension n
              (MetricCodes.Spherical.HigherHierarchy.RectangularVertices.signature
                a n v))

theorem actualYoungBox_rankQuotient_eq_weyl
    {r m n : ℕ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]
    (a : Fin (r + 2) → ℝ) (b : Fin (r + 1) → ℝ)
    (G : RealizedHilbertGraph (BoxIndex (r + 1) m) (SpherePoint n) E
      (YoungAmbient n (boxSignature (m := m) a n))
      (YoungCoordinateAmbient n (boxSignature (m := m) a n)))
    (hdimension : ∀ i : BoxIndex (r + 1) m,
      G.dimension i = Module.finrank ℝ
        (YoungVertex (n := n) (boxSignature (m := m) a n) i))
    (hweyl : ∀ i : BoxIndex (r + 1) m,
      MetricCodes.Spherical.HigherHierarchy.Weyl.dimension n
        (boxSignature (m := m) a n i) =
        (Module.finrank ℝ
          (YoungVertex (n := n) (boxSignature (m := m) a n) i) : ℝ))
    (hfibre :
      MetricCodes.Spherical.HigherHierarchy.Weyl.dimension (n - 1)
        (MetricCodes.Spherical.HigherHierarchy.Weyl.flooredWeight b
          n) = (Module.finrank ℝ E : ℝ)) :
    ((∑ i : Fin
        (actualYoungIndexedHierarchyGraph
          (boxSignature (m := m) a n) G).vertexCount,
      ((actualYoungIndexedHierarchyGraph
        (boxSignature (m := m) a n) G).graph.dimension i : ℝ)) /
      ((actualYoungIndexedHierarchyGraph
        (boxSignature (m := m) a n) G).fibreDimension : ℝ)) =
      MetricCodes.Spherical.HigherHierarchy.RectangularVertices.dimensionSum
        (m := m) a n /
        MetricCodes.Spherical.HigherHierarchy.Weyl.dimension (n - 1)
          (MetricCodes.Spherical.HigherHierarchy.Weyl.flooredWeight b
            n) := by
  change
    (∑ i : BoxIndex (r + 1) m, (G.dimension i : ℝ)) /
        (Module.finrank ℝ E : ℝ) = _
  rw [← hfibre]
  congr 1
  calc
    (∑ i : BoxIndex (r + 1) m, (G.dimension i : ℝ)) =
        ∑ i : BoxIndex (r + 1) m,
          MetricCodes.Spherical.HigherHierarchy.Weyl.dimension n
            (boxSignature (m := m) a n i) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [hdimension i, ← hweyl i]
    _ = _ := sum_boxSignature_weyl a n

end HigherYoungActualGraphAssembly

end

noncomputable section

set_option autoImplicit false

open Filter Topology
open scoped BigOperators InnerProductSpace Matrix TensorProduct Topology

namespace HigherHierarchyActualBoxSufficiency

open MetricCodes.Spherical.HigherChannel
open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherHierarchy
open MetricCodes.Spherical.HigherHierarchyBoxSpectral
open MetricCodes.Spherical.HigherProjectionInstantiation
open MetricCodes.Spherical.HigherYoungActualGraphAssembly
open MetricCodes.Spherical.HigherYoungMovingFibres

abbrev BoxStabilizer {r : ℕ} (n : ℕ) (b : Fin (r + 1) → ℝ) :=
  HarmonicYoungSpace (n := n - 1) (Weyl.flooredWeight b n)

def boxProbability {r m : ℕ}
    (a : Fin (r + 1) → ℝ) (b : Fin r → ℝ) (n : ℕ)
    (target source : BoxIndex r m) : ℝ :=
  HigherHierarchyBoxChannels.probability a b n
    ((Fintype.equivFin (RectangularVertices.Vertex r m)).symm target)
    ((Fintype.equivFin (RectangularVertices.Vertex r m)).symm source)

structure BoxRepresentationData {r m n : ℕ}
    (a : Fin (r + 2) → ℝ) (b : Fin (r + 1) → ℝ) where
  axis : SpherePoint n
  stabilizer_pos : 0 < Module.finrank ℝ (BoxStabilizer n b)
  stabilizer_weyl :
    Weyl.dimension (n - 1) (Weyl.flooredWeight b n) =
      (Module.finrank ℝ (BoxStabilizer n b) : ℝ)
  vertex_weyl : ∀ i : BoxIndex (r + 1) m,
    Weyl.dimension n (boxSignature (m := m) a n i) =
      (Module.finrank ℝ
        (YoungVertex (n := n) (boxSignature (m := m) a n) i) : ℝ)
  fibre : (i : BoxIndex (r + 1) m) →
    BoxStabilizer n b →ₗᵢ[ℝ]
      YoungVertex (n := n) (boxSignature (m := m) a n) i
  edge : (target source : BoxIndex (r + 1) m) →
    0 < boxProbability a b n target source →
      YoungVertex (n := n) (boxSignature (m := m) a n) source →ₗᵢ[ℝ]
        (SpherePacking.Euclidean n ⊗[ℝ]
          YoungVertex (n := n) (boxSignature (m := m) a n) target)
  edge_orthogonal : ∀ target source source'
    (h : 0 < boxProbability a b n target source)
    (h' : 0 < boxProbability a b n target source'),
      source ≠ source' →
        (edge target source h).adjoint.comp
          (edge target source' h').toLinearMap = 0
  edge_axis : ∀ target source
    (h : 0 < boxProbability a b n target source)
    (x : SpherePoint n) (v : BoxStabilizer n b),
      (edge target source h).adjoint
          (x.val ⊗ₜ[ℝ]
            movingYoungFibre
              (boxSignature (m := m) a n target)
              axis (fibre target) x v) =
        Real.sqrt (boxProbability a b n target source) •
          movingYoungFibre
            (boxSignature (m := m) a n source)
            axis (fibre source) x v

theorem boxProbability_nonneg {r m n : ℕ}
    (a : Fin (r + 1) → ℝ) (b : Fin r → ℝ)
    (hstable : ∀ v : RectangularVertices.Vertex r m,
      FiniteInterlacing n (RectangularVertices.signature a n v)
        (flooredCoordinates b n))
    (target source : BoxIndex r m) :
    0 ≤ boxProbability (m := m) a b n target source := by
  exact HigherHierarchyBoxChannels.probability_nonneg a b n hstable
    ((Fintype.equivFin (RectangularVertices.Vertex r m)).symm target)
    ((Fintype.equivFin (RectangularVertices.Vertex r m)).symm source)

theorem BoxRepresentationData.detailed_balance {r m n : ℕ}
    {a : Fin (r + 2) → ℝ} {b : Fin (r + 1) → ℝ}
    (A : BoxRepresentationData (m := m) (n := n) a b)
    (hstable : ∀ v : RectangularVertices.Vertex (r + 1) m,
      FiniteInterlacing n (RectangularVertices.signature a n v)
        (flooredCoordinates b n))
    (target source : BoxIndex (r + 1) m) :
    (Module.finrank ℝ
      (YoungVertex (n := n) (boxSignature (m := m) a n) target) : ℝ) *
        boxProbability a b n target source =
      (Module.finrank ℝ
        (YoungVertex (n := n) (boxSignature (m := m) a n) source) : ℝ) *
          boxProbability a b n source target := by
  rw [← A.vertex_weyl target, ← A.vertex_weyl source]
  exact HigherHierarchyBoxChannels.weyl_detailed_balance a b n hstable
    ((Fintype.equivFin
      (RectangularVertices.Vertex (r + 1) m)).symm target)
    ((Fintype.equivFin
      (RectangularVertices.Vertex (r + 1) m)).symm source)

def indexedEigenvector {r m : ℕ}
    (x : RectangularVertices.Vertex r m → ℝ)
    (i : BoxIndex r m) : ℝ :=
  x ((Fintype.equivFin (RectangularVertices.Vertex r m)).symm i)

theorem indexedEigenvector_unit {r m : ℕ}
    (x : RectangularVertices.Vertex r m → ℝ)
    (hx : (∑ v, x v ^ 2) = 1) :
    (∑ i : BoxIndex r m, indexedEigenvector x i ^ 2) = 1 := by
  rw [← hx]
  exact (Fintype.equivFin (RectangularVertices.Vertex r m)).symm.sum_comp
    (fun v : RectangularVertices.Vertex r m => x v ^ 2)

theorem indexedEigenvector_equation {r m n : ℕ}
    (a : Fin (r + 1) → ℝ) (b : Fin r → ℝ)
    (eigenvalue : ℝ)
    (x : RectangularVertices.Vertex r m → ℝ)
    (hx : ∀ v : RectangularVertices.Vertex r m,
      (∑ w : RectangularVertices.Vertex r m,
        HigherHierarchyTrueGridAdjacency.matrix (m := m) a b n v w * x w) =
          eigenvalue * x v)
    (i : BoxIndex r m) :
    (∑ j : BoxIndex r m,
      Real.sqrt
        (boxProbability a b n i j * boxProbability a b n j i) *
          indexedEigenvector x j) =
      eigenvalue * indexedEigenvector x i := by
  let v : RectangularVertices.Vertex r m :=
    (Fintype.equivFin (RectangularVertices.Vertex r m)).symm i
  calc
    (∑ j : BoxIndex r m,
      Real.sqrt
        (boxProbability a b n i j * boxProbability a b n j i) *
          indexedEigenvector x j) =
        ∑ w : RectangularVertices.Vertex r m,
          Real.sqrt
            (HigherHierarchyBoxChannels.probability a b n v w *
              HigherHierarchyBoxChannels.probability a b n w v) * x w := by
      exact (Fintype.equivFin
        (RectangularVertices.Vertex r m)).symm.sum_comp
          (fun w : RectangularVertices.Vertex r m =>
            Real.sqrt
              (HigherHierarchyBoxChannels.probability a b n v w *
                HigherHierarchyBoxChannels.probability a b n w v) * x w)
    _ = ∑ w : RectangularVertices.Vertex r m,
        HigherHierarchyTrueGridAdjacency.matrix (m := m) a b n v w *
          x w := by
      apply Finset.sum_congr rfl
      intro w _
      rw [HigherHierarchyBoxChannels.symmetric_probability_eq_trueGrid]
    _ = eigenvalue * indexedEigenvector x i := hx v

structure BoxPerronData {r m n : ℕ}
    (a : Fin (r + 1) → ℝ) (b : Fin r → ℝ)
    (s gap : ℝ) where
  eigenvalue : ℝ
  eigenvector : RectangularVertices.Vertex r m → ℝ
  spectral_gap : s + gap < eigenvalue
  positive : ∀ v : RectangularVertices.Vertex r m, 0 < eigenvector v
  unit : (∑ v : RectangularVertices.Vertex r m, eigenvector v ^ 2) = 1
  equation : ∀ v : RectangularVertices.Vertex r m,
    (∑ w : RectangularVertices.Vertex r m,
      HigherHierarchyTrueGridAdjacency.matrix (m := m) a b n v w *
        eigenvector w) = eigenvalue * eigenvector v

def BoxRepresentationData.toHilbertGraph {r m n : ℕ}
    {a : Fin (r + 2) → ℝ} {b : Fin (r + 1) → ℝ}
    (A : BoxRepresentationData (m := m) (n := n) a b)
    (hstable : ∀ v : RectangularVertices.Vertex (r + 1) m,
      FiniteInterlacing n (RectangularVertices.signature a n v)
        (flooredCoordinates b n))
    (eigenvalue : ℝ) (heigenvalue : 0 < eigenvalue)
    (x : RectangularVertices.Vertex (r + 1) m → ℝ)
    (hx : ∀ v, 0 < x v)
    (hunit : (∑ v, x v ^ 2) = 1)
    (hequation : ∀ v : RectangularVertices.Vertex (r + 1) m,
      (∑ w : RectangularVertices.Vertex (r + 1) m,
        HigherHierarchyTrueGridAdjacency.matrix (m := m) a b n v w * x w) =
          eigenvalue * x v) :
    RealizedHilbertGraph
      (BoxIndex (r + 1) m) (SpherePoint n) (BoxStabilizer n b)
      (YoungAmbient n (boxSignature (m := m) a n))
      (YoungCoordinateAmbient n (boxSignature (m := m) a n)) :=
  actualYoungHilbertGraph (boxSignature (m := m) a n)
    A.axis A.fibre A.stabilizer_pos (boxProbability a b n)
    (boxProbability_nonneg a b hstable)
    (A.detailed_balance hstable)
    A.edge A.edge_orthogonal A.edge_axis
    eigenvalue heigenvalue (indexedEigenvector x)
    (fun i => hx
      ((Fintype.equivFin
        (RectangularVertices.Vertex (r + 1) m)).symm i))
    (indexedEigenvector_unit x hunit)
    (indexedEigenvector_equation a b eigenvalue x hequation)

end HigherHierarchyActualBoxSufficiency

end

namespace HigherHarmonicYoung

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 800000

open scoped BigOperators InnerProductSpace TensorProduct

namespace AllRankClebschBranchCoherence

open MetricCodes.Spherical.HigherHarmonicYoung.FullRankClebschProbabilities
open MetricCodes.Spherical.HigherProjectionInstantiation
open MetricCodes.Spherical.HigherYoungMovingFibres

variable {E : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem commonAxisReflection_base_to_moving_metriccodes2_17b3e1d2
    {n : ℕ} (o x : SpherePoint n) :
    AssociatedAxisTransport.commonAxisReflection o.val x.val o.val =
      x.val :=
  AssociatedAxisTransport.commonAxisReflection_apply_left
    o.val x.val o.property x.property

theorem projectedCoordinateRaise_movingFibre
    {r n : ℕ}
    (mu lam : Fin (r + 1) → ℕ)
    (hdeg : (∑ i, mu i) = (∑ i, lam i) + 1)
    (row : Fin (r + 1))
    (o x : SpherePoint n)
    (base : E →ₗᵢ[ℝ] HarmonicYoungSpace (n := n) lam)
    (v : E) :
    projectedCoordinateRaise mu lam hdeg row x.val
        (movingYoungFibre lam o base x v) =
      youngOrthogonalIsometry
        (AssociatedAxisTransport.commonAxisReflection o.val x.val) mu
        (projectedCoordinateRaise mu lam hdeg row o.val (base v)) := by
  change
    projectedCoordinateRaise mu lam hdeg row x.val
        (youngOrthogonalIsometry
          (AssociatedAxisTransport.commonAxisReflection o.val x.val)
          lam (base v)) = _
  simpa only [commonAxisReflection_base_to_moving_metriccodes2_17b3e1d2 o x] using
    (projectedCoordinateRaise_equivariant
      (AssociatedAxisTransport.commonAxisReflection o.val x.val)
      mu lam hdeg row o.val (base v))

theorem projectedCoordinateLower_movingFibre
    {r n : ℕ}
    (mu lam : Fin (r + 1) → ℕ)
    (hdeg : (∑ i, lam i) = (∑ i, mu i) + 1)
    (row : Fin (r + 1))
    (o x : SpherePoint n)
    (base : E →ₗᵢ[ℝ] HarmonicYoungSpace (n := n) lam)
    (v : E) :
    projectedCoordinateLower mu lam hdeg row x.val
        (movingYoungFibre lam o base x v) =
      youngOrthogonalIsometry
        (AssociatedAxisTransport.commonAxisReflection o.val x.val) mu
        (projectedCoordinateLower mu lam hdeg row o.val (base v)) := by
  change
    projectedCoordinateLower mu lam hdeg row x.val
        (youngOrthogonalIsometry
          (AssociatedAxisTransport.commonAxisReflection o.val x.val)
          lam (base v)) = _
  simpa only [commonAxisReflection_base_to_moving_metriccodes2_17b3e1d2 o x] using
    (projectedCoordinateLower_equivariant
      (AssociatedAxisTransport.commonAxisReflection o.val x.val)
      mu lam hdeg row o.val (base v))

theorem projectedCoordinateRaise_movingFibre_eq_smul
    {r n : ℕ}
    (mu lam : Fin (r + 1) → ℕ)
    (hdeg : (∑ i, mu i) = (∑ i, lam i) + 1)
    (row : Fin (r + 1))
    (o : SpherePoint n)
    (source : E →ₗᵢ[ℝ] HarmonicYoungSpace (n := n) lam)
    (target : E →ₗᵢ[ℝ] HarmonicYoungSpace (n := n) mu)
    (c : ℝ)
    (hbase : ∀ v : E,
      projectedCoordinateRaise mu lam hdeg row o.val (source v) =
        c • target v)
    (x : SpherePoint n) (v : E) :
    projectedCoordinateRaise mu lam hdeg row x.val
        (movingYoungFibre lam o source x v) =
      c • movingYoungFibre mu o target x v := by
  rw [projectedCoordinateRaise_movingFibre, hbase]
  exact (youngOrthogonalIsometry
    (AssociatedAxisTransport.commonAxisReflection o.val x.val) mu).map_smul
      c (target v)

theorem projectedCoordinateLower_movingFibre_eq_smul
    {r n : ℕ}
    (mu lam : Fin (r + 1) → ℕ)
    (hdeg : (∑ i, lam i) = (∑ i, mu i) + 1)
    (row : Fin (r + 1))
    (o : SpherePoint n)
    (source : E →ₗᵢ[ℝ] HarmonicYoungSpace (n := n) lam)
    (target : E →ₗᵢ[ℝ] HarmonicYoungSpace (n := n) mu)
    (c : ℝ)
    (hbase : ∀ v : E,
      projectedCoordinateLower mu lam hdeg row o.val (source v) =
        c • target v)
    (x : SpherePoint n) (v : E) :
    projectedCoordinateLower mu lam hdeg row x.val
        (movingYoungFibre lam o source x v) =
      c • movingYoungFibre mu o target x v := by
  rw [projectedCoordinateLower_movingFibre, hbase]
  exact (youngOrthogonalIsometry
    (AssociatedAxisTransport.commonAxisReflection o.val x.val) mu).map_smul
      c (target v)

end AllRankClebschBranchCoherence

end

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1400000

open scoped BigOperators InnerProductSpace

namespace AllRankArbitraryRowBranchingOperator

open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRankLowerRowBranching
open MetricCodes.Spherical.HigherHarmonicYoung.GelfandTsetlin
open MetricCodes.Spherical.HigherYoungProjectedRaiseInjectivity

def precedingRows {r : ℕ} (row : Fin (r + 1)) : Finset (Fin (r + 1)) :=
  Finset.univ.filter (fun i => i < row)

@[simp] theorem mem_precedingRows {r : ℕ}
    (i row : Fin (r + 1)) : i ∈ precedingRows row ↔ i < row := by
  simp [precedingRows]

def shiftedRowGap {r : ℕ}
    (lam : Fin (r + 1) → ℕ) (row i : Fin (r + 1)) : ℝ :=
  ((lam i - lam row : ℕ) : ℝ) +
    ((row.val - i.val - 1 : ℕ) : ℝ)

def arbitraryRowLeadingScalar {r : ℕ}
    (lam : Fin (r + 1) → ℕ) (row : Fin (r + 1)) : ℝ :=
  ∏ i ∈ precedingRows row, shiftedRowGap lam row i

def lowerPolarizationPath {r n : ℕ} :
    List (Fin (r + 1)) →
      (PolynomialSpace r n →ₗ[ℝ] PolynomialSpace r n)
  | [] => LinearMap.id
  | [_] => LinearMap.id
  | i :: j :: rest =>
      (polarization r n j i).comp
        (lowerPolarizationPath (j :: rest))

def polarizationPathStart {r : ℕ}
    (row : Fin (r + 1)) (S : Finset (Fin (r + 1))) : Fin (r + 1) :=
  if h : S.Nonempty then S.min' h else row

def polarizationPathCoefficient {r : ℕ}
    (lam : Fin (r + 1) → ℕ) (row : Fin (r + 1))
    (S : Finset (Fin (r + 1))) : ℝ :=
  (-1 : ℝ) ^ S.card *
    ∏ i ∈ precedingRows row \ S, shiftedRowGap lam row i

def arbitraryRowAxialRaise {r n : ℕ}
    (lam : Fin (r + 1) → ℕ) (row : Fin (r + 1)) (k : Fin n) :
    PolynomialSpace r n →ₗ[ℝ] PolynomialSpace r n :=
  ∑ S ∈ (precedingRows row).powerset,
    polarizationPathCoefficient lam row S •
      ((LinearMap.mulLeft ℝ
        (MvPolynomial.X
          (variableIndex (polarizationPathStart row S) k))).comp
        (lowerPolarizationPath
          ((S.sort (· ≤ ·)) ++ [row])))

@[simp] theorem arbitraryRowAxialRaise_apply {r n : ℕ}
    (lam : Fin (r + 1) → ℕ) (row : Fin (r + 1)) (k : Fin n)
    (p : PolynomialSpace r n) :
    arbitraryRowAxialRaise lam row k p =
      ∑ S ∈ (precedingRows row).powerset,
        polarizationPathCoefficient lam row S •
          (MvPolynomial.X
            (variableIndex (polarizationPathStart row S) k) *
            lowerPolarizationPath
              ((S.sort (· ≤ ·)) ++ [row]) p) := by
  simp [arbitraryRowAxialRaise]

@[simp] theorem polarizationPathStart_empty {r : ℕ}
    (row : Fin (r + 1)) :
    polarizationPathStart row ∅ = row := by
  simp [polarizationPathStart]

theorem polarizationPathStart_lt_of_nonempty {r : ℕ}
    (row : Fin (r + 1)) (S : Finset (Fin (r + 1)))
    (hS : S.Nonempty) (hsub : S ⊆ precedingRows row) :
    polarizationPathStart row S < row := by
  rw [polarizationPathStart, dif_pos hS]
  exact (mem_precedingRows _ _).mp
    (hsub (Finset.min'_mem S hS))

theorem shiftedRowGap_pos
    {r : ℕ} (lam : Fin (r + 1) → ℕ)
    (row i : Fin (r + 1)) (hi : i < row)
    (hstrict : ∀ j : Fin (r + 1),
      j.val + 1 = row.val → lam row < lam j) :
    0 < shiftedRowGap lam row i := by
  by_cases hadj : i.val + 1 = row.val
  · have hgap : 0 < lam i - lam row :=
      Nat.sub_pos_of_lt (hstrict i hadj)
    unfold shiftedRowGap
    exact add_pos_of_pos_of_nonneg (by exact_mod_cast hgap)
      (by positivity)
  · have hshift : 0 < row.val - i.val - 1 := by
      have hil : i.val < row.val := hi
      omega
    unfold shiftedRowGap
    exact add_pos_of_nonneg_of_pos (by positivity)
      (by exact_mod_cast hshift)

theorem arbitraryRowLeadingScalar_pos
    {r : ℕ} (lam : Fin (r + 1) → ℕ)
    (row : Fin (r + 1))
    (hstrict : ∀ j : Fin (r + 1),
      j.val + 1 = row.val → lam row < lam j) :
    0 < arbitraryRowLeadingScalar lam row := by
  unfold arbitraryRowLeadingScalar
  apply Finset.prod_pos
  intro i hi
  exact shiftedRowGap_pos lam row i
    ((mem_precedingRows i row).mp hi) hstrict

end AllRankArbitraryRowBranchingOperator

end

end HigherHarmonicYoung

noncomputable section

set_option autoImplicit false

open scoped BigOperators

namespace HigherYoungArbitraryRankInterlacingGapSchedule

open MetricCodes.Spherical.HigherRepresentationGraph
open MetricCodes.Spherical.HigherChannel
open MetricCodes.Spherical.ThreeRowYoungBranching
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankArbitraryRowBranchingOperator

def interlacingGap {r : ℕ}
    (lam : Fin (r + 2) → ℕ) (mu : Fin (r + 1) → ℕ)
    (row : Fin (r + 2)) : ℕ :=
  lam row - appendZeroWeight mu row

theorem appendZeroWeight_le_of_interlaces {r : ℕ}
    {lam : Fin (r + 2) → ℕ} {mu : Fin (r + 1) → ℕ}
    (h : Interlaces lam mu) (row : Fin (r + 2)) :
    appendZeroWeight mu row ≤ lam row := by
  induction row using Fin.lastCases with
  | last => simp
  | cast i => simpa using (h i).1

theorem appendZeroWeight_add_interlacingGap {r : ℕ}
    {lam : Fin (r + 2) → ℕ} {mu : Fin (r + 1) → ℕ}
    (h : Interlaces lam mu) (row : Fin (r + 2)) :
    appendZeroWeight mu row + interlacingGap lam mu row = lam row := by
  unfold interlacingGap
  exact Nat.add_sub_of_le (appendZeroWeight_le_of_interlaces h row)

theorem interlaces_of_between_appendZero_and_target {r : ℕ}
    {lam : Fin (r + 2) → ℕ} {mu : Fin (r + 1) → ℕ}
    (h : Interlaces lam mu) (theta : Fin (r + 2) → ℕ)
    (hlower : ∀ row, appendZeroWeight mu row ≤ theta row)
    (hupper : ∀ row, theta row ≤ lam row) :
    Interlaces theta mu := by
  intro i
  constructor
  · simpa using hlower i.castSucc
  · exact (hupper i.succ).trans (h i).2

def interlacingRowSchedule {r : ℕ}
    (lam : Fin (r + 2) → ℕ) (mu : Fin (r + 1) → ℕ) :
    List (Fin (r + 2)) :=
  (List.finRange (r + 2)).flatMap fun row =>
    List.replicate (interlacingGap lam mu row) row

theorem foldl_raiseWeight_apply {r : ℕ}
    (rows : List (Fin (r + 2))) (weight : Fin (r + 2) → ℕ)
    (row : Fin (r + 2)) :
    (rows.foldl (fun w i => raiseWeight w i) weight) row =
      weight row + rows.count row := by
  classical
  induction rows generalizing weight with
  | nil => simp
  | cons i rows ih =>
      rw [List.foldl_cons, ih]
      by_cases hi : i = row
      · subst i
        simp [raiseWeight]
        omega
      · have hri : row ≠ i := Ne.symm hi
        simp [raiseWeight, hi, hri]

theorem interlacingRowSchedule_count {r : ℕ}
    (lam : Fin (r + 2) → ℕ) (mu : Fin (r + 1) → ℕ)
    (row : Fin (r + 2)) :
    (interlacingRowSchedule lam mu).count row =
      interlacingGap lam mu row := by
  classical
  have hgeneral (l : List (Fin (r + 2))) (hl : l.Nodup)
      (f : Fin (r + 2) → ℕ) (i : Fin (r + 2)) :
      (l.flatMap fun j => List.replicate (f j) j).count i =
        if i ∈ l then f i else 0 := by
    induction l with
    | nil => simp
    | cons j tail ih =>
        have hnodup := (List.nodup_cons.mp hl)
        rw [List.flatMap_cons, List.count_append, ih hnodup.2]
        by_cases hji : j = i
        · subst j
          simp [hnodup.1]
        · have hij : i ≠ j := Ne.symm hji
          simp [List.count_replicate, hji, hij]
  simpa [interlacingRowSchedule] using
    hgeneral (List.finRange (r + 2))
      (List.nodup_finRange (r + 2)) (interlacingGap lam mu) row

end HigherYoungArbitraryRankInterlacingGapSchedule

namespace HigherYoungArbitraryRankInterlacingLegalSchedule

open MetricCodes.Spherical.HigherChannel
open MetricCodes.Spherical.HigherRepresentationGraph
open MetricCodes.Spherical.HigherYoungArbitraryRankInterlacingGapSchedule
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankArbitraryRowBranchingOperator
open MetricCodes.Spherical.ThreeRowYoungBranching

theorem foldl_interlaces_of_count_le_gap {r : ℕ}
    {lam : Fin (r + 2) → ℕ} {mu : Fin (r + 1) → ℕ}
    (h : Interlaces lam mu) (rows : List (Fin (r + 2)))
    (hrows : ∀ row, rows.count row ≤ interlacingGap lam mu row) :
    Interlaces
      (rows.foldl (fun weight row => raiseWeight weight row)
        (appendZeroWeight mu)) mu := by
  apply interlaces_of_between_appendZero_and_target h
    (rows.foldl (fun weight row => raiseWeight weight row)
      (appendZeroWeight mu))
  · intro row
    rw [foldl_raiseWeight_apply]
    omega
  · intro row
    rw [foldl_raiseWeight_apply]
    have hgap := appendZeroWeight_add_interlacingGap h row
    have hcount := hrows row
    omega

theorem foldl_strict_predecessor_of_count_lt_gap {r : ℕ}
    {lam : Fin (r + 2) → ℕ} {mu : Fin (r + 1) → ℕ}
    (h : Interlaces lam mu) (rows : List (Fin (r + 2)))
    (hrows : ∀ row, rows.count row ≤ interlacingGap lam mu row)
    (row j : Fin (r + 2))
    (hrow : rows.count row < interlacingGap lam mu row)
    (hj : j.val + 1 = row.val) :
    (rows.foldl (fun weight i => raiseWeight weight i)
        (appendZeroWeight mu)) row <
      (rows.foldl (fun weight i => raiseWeight weight i)
        (appendZeroWeight mu)) j := by
  let theta : Fin (r + 2) → ℕ :=
    rows.foldl (fun weight i => raiseWeight weight i)
      (appendZeroWeight mu)
  have htheta := foldl_interlaces_of_count_le_gap h rows hrows
  have hval : row.val ≠ 0 := by omega
  let i : Fin (r + 1) :=
    ⟨j.val, by have hjlt := j.isLt; omega⟩
  have hjcast : i.castSucc = j := Fin.ext rfl
  have hisucc : i.succ = row := Fin.ext hj
  have hgap := appendZeroWeight_add_interlacingGap h row
  have hcount := foldl_raiseWeight_apply rows (appendZeroWeight mu) row
  have htheta_lt : theta row < lam row := by
    change (rows.foldl (fun weight i => raiseWeight weight i)
      (appendZeroWeight mu)) row < lam row
    omega
  have htarget : lam row ≤ mu i := by
    simpa [hisucc] using (h i).2
  have hpreceding : mu i ≤ theta j := by
    simpa [hjcast] using (htheta i).1
  exact htheta_lt.trans_le (htarget.trans hpreceding)

theorem foldl_arbitraryRowLeadingScalar_pos_of_count_lt_gap {r : ℕ}
    {lam : Fin (r + 2) → ℕ} {mu : Fin (r + 1) → ℕ}
    (h : Interlaces lam mu) (rows : List (Fin (r + 2)))
    (hrows : ∀ row, rows.count row ≤ interlacingGap lam mu row)
    (row : Fin (r + 2))
    (hrow : rows.count row < interlacingGap lam mu row) :
    0 < arbitraryRowLeadingScalar
      (rows.foldl (fun weight i => raiseWeight weight i)
        (appendZeroWeight mu)) row := by
  apply arbitraryRowLeadingScalar_pos
  intro j hj
  exact foldl_strict_predecessor_of_count_lt_gap h rows hrows
    row j hrow hj

def reverseInterlacingRowSchedule {r : ℕ}
    (lam : Fin (r + 2) → ℕ) (mu : Fin (r + 1) → ℕ) :
    List (Fin (r + 2)) :=
  (interlacingRowSchedule lam mu).reverse

theorem reverseInterlacingRowSchedule_count {r : ℕ}
    (lam : Fin (r + 2) → ℕ) (mu : Fin (r + 1) → ℕ)
    (row : Fin (r + 2)) :
    (reverseInterlacingRowSchedule lam mu).count row =
      interlacingGap lam mu row := by
  rw [reverseInterlacingRowSchedule, List.count_reverse]
  exact interlacingRowSchedule_count lam mu row

theorem foldl_reverseInterlacingRowSchedule_eq_target {r : ℕ}
    {lam : Fin (r + 2) → ℕ} {mu : Fin (r + 1) → ℕ}
    (h : Interlaces lam mu) :
    (reverseInterlacingRowSchedule lam mu).foldl
      (fun weight row => raiseWeight weight row)
      (appendZeroWeight mu) = lam := by
  funext row
  rw [foldl_raiseWeight_apply,
    reverseInterlacingRowSchedule_count,
    appendZeroWeight_add_interlacingGap h row]

end HigherYoungArbitraryRankInterlacingLegalSchedule

namespace HigherYoungSameAxisCoefficient

open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherHarmonicYoung.GelfandTsetlin

def transverseGramIdeal (n : ℕ) : Ideal (PolynomialSpace 1 n) :=
  Ideal.span ({rowPairingPolynomial (r := 1) (n := n) 0 0,
    rowPairingPolynomial (r := 1) (n := n) 0 1} :
      Set (PolynomialSpace 1 n))

theorem transverseGramIdeal_ne_top (n : ℕ) :
    transverseGramIdeal n ≠ ⊤ := by
  let e : PolynomialSpace 1 n →+* ℝ :=
    MvPolynomial.eval (fun _ => 0)
  have hle : transverseGramIdeal n ≤ RingHom.ker e := by
    apply Ideal.span_le.mpr
    rintro p (rfl | rfl)
    · simp [e, rowPairingPolynomial]
    · simp [e, rowPairingPolynomial]
  intro htop
  have hone : (1 : PolynomialSpace 1 n) ∈ transverseGramIdeal n := by
    rw [htop]
    trivial
  have he := hle hone
  change e 1 = 0 at he
  norm_num at he

noncomputable instance transverseGramQuotient_nontrivial (n : ℕ) :
    Nontrivial ((PolynomialSpace 1 n) ⧸ transverseGramIdeal n) :=
  Ideal.Quotient.nontrivial_iff.mpr (transverseGramIdeal_ne_top n)

end HigherYoungSameAxisCoefficient

end

namespace HigherHarmonicYoung

noncomputable section

set_option autoImplicit false

open scoped BigOperators

theorem polarization_rowPairingPolynomial {r n : ℕ}
    (i j a b : Fin (r + 1)) :
    polarization r n i j
        (rowPairingPolynomial (r := r) (n := n) a b) =
      (if j = a then rowPairingPolynomial (r := r) (n := n) i b else 0) +
        (if j = b then rowPairingPolynomial (r := r) (n := n) a i else 0) := by
  classical
  unfold rowPairingPolynomial
  rw [map_sum]
  simp_rw [polarization_mul_euler, polarization_X_euler]
  by_cases hja : j = a
  · subst a
    by_cases hjb : j = b
    · subst b
      simp [Finset.sum_add_distrib]
    · simp [hjb]
  · by_cases hjb : j = b
    · subst b
      simp [hja]
    · simp [hja, hjb]

namespace ArbitraryRankMixedTraceRegularity

open MetricCodes.Spherical.HigherHarmonicYoung

abbrev UpperGramPair (r : ℕ) :=
  {z : Fin (r + 1) × Fin (r + 1) // z.1 ≤ z.2}

def gramPairPolynomial {r : ℕ} (n : ℕ)
    (z : UpperGramPair r) : PolynomialSpace r n :=
  rowPairingPolynomial (n := n) z.val.1 z.val.2

def gramQuadraticList (r n : ℕ) : List (PolynomialSpace r n) :=
  (Finset.univ : Finset (UpperGramPair r)).toList.map
    (gramPairPolynomial n)

def gramPriorIdeal (r n k : ℕ) : Ideal (PolynomialSpace r n) :=
  Ideal.ofList ((gramQuadraticList r n).take k)

theorem mem_ideal_smul_top_iff {R : Type*} [CommRing R]
    (I : Ideal R) (p : R) :
    p ∈ (I • (⊤ : Submodule R R) : Submodule R R) ↔ p ∈ I := by
  rw [Ideal.smul_top_eq_map]
  simpa using
    (show p ∈ Submodule.restrictScalars R
      (Ideal.map (algebraMap R R) I) ↔ p ∈ I by simp)

theorem gramQuadraticList_weaklyRegular_iff_saturation
    (r n : ℕ) :
    RingTheory.Sequence.IsWeaklyRegular (PolynomialSpace r n)
        (gramQuadraticList r n) ↔
      ∀ k : Fin (gramQuadraticList r n).length,
        ∀ p : PolynomialSpace r n,
          (gramQuadraticList r n)[k] * p ∈
              gramPriorIdeal r n k.val →
            p ∈ gramPriorIdeal r n k.val := by
  rw [RingTheory.Sequence.isWeaklyRegular_iff_Fin]
  apply forall_congr'
  intro k
  rw [isSMulRegular_quotient_iff_mem_of_smul_mem]
  constructor
  · intro h p hp
    apply (mem_ideal_smul_top_iff _ p).mp
    apply h p
    apply (mem_ideal_smul_top_iff _ _).mpr
    simpa [gramPriorIdeal, smul_eq_mul] using hp
  · intro h p hp
    apply (mem_ideal_smul_top_iff _ p).mpr
    apply h p
    apply (mem_ideal_smul_top_iff _ _).mp
    simpa [gramPriorIdeal, smul_eq_mul] using hp

def gramPivot {r n : ℕ} (hn : 2 * r < n)
    (z : UpperGramPair r) : Fin n :=
  ⟨z.val.1.val + z.val.2.val, by
    have hi := z.val.1.isLt
    have hj := z.val.2.isLt
    omega⟩

@[simp] theorem gramPivot_val {r n : ℕ} (hn : 2 * r < n)
    (z : UpperGramPair r) :
    (gramPivot hn z).val = z.val.1.val + z.val.2.val := rfl

def gramPivotVariables {r n : ℕ} (hn : 2 * r < n)
    (z : UpperGramPair r) : Finset (Fin ((r + 1) * n)) :=
  {variableIndex z.val.1 (gramPivot hn z),
    variableIndex z.val.2 (gramPivot hn z)}

theorem gramPivot_pair_eq_of_variable_eq {r n : ℕ}
    (hn : 2 * r < n) (z w : UpperGramPair r)
    (a b : Fin (r + 1))
    (ha : a = z.val.1 ∨ a = z.val.2)
    (hb : b = w.val.1 ∨ b = w.val.2)
    (h : variableIndex a (gramPivot hn z) =
      variableIndex b (gramPivot hn w)) :
    z = w := by
  have hindex := (variableIndex_eq_iff_harmonicLift
    a b (gramPivot hn z) (gramPivot hn w)).mp h
  have hrow := congrArg Fin.val hindex.1
  have hcolumn := congrArg Fin.val hindex.2
  have hz := z.property
  have hw := w.property
  apply Subtype.ext
  apply Prod.ext
  · apply Fin.ext
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
      simp only [gramPivot_val] at hcolumn <;> omega
  · apply Fin.ext
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
      simp only [gramPivot_val] at hcolumn <;> omega

theorem gramPivotVariables_disjoint {r n : ℕ}
    (hn : 2 * r < n) (z w : UpperGramPair r) (hzw : z ≠ w) :
    Disjoint (gramPivotVariables hn z) (gramPivotVariables hn w) := by
  apply Finset.disjoint_left.mpr
  intro a haz haw
  simp only [gramPivotVariables, Finset.mem_insert,
    Finset.mem_singleton] at haz haw
  rcases haz with hza | hza <;> rcases haw with hwa | hwa
  · exact hzw (gramPivot_pair_eq_of_variable_eq hn z w
      z.val.1 w.val.1 (Or.inl rfl) (Or.inl rfl)
      (hza.symm.trans hwa))
  · exact hzw (gramPivot_pair_eq_of_variable_eq hn z w
      z.val.1 w.val.2 (Or.inl rfl) (Or.inr rfl)
      (hza.symm.trans hwa))
  · exact hzw (gramPivot_pair_eq_of_variable_eq hn z w
      z.val.2 w.val.1 (Or.inr rfl) (Or.inl rfl)
      (hza.symm.trans hwa))
  · exact hzw (gramPivot_pair_eq_of_variable_eq hn z w
      z.val.2 w.val.2 (Or.inr rfl) (Or.inr rfl)
      (hza.symm.trans hwa))

def gramPivotExponent {r n : ℕ} (hn : 2 * r < n)
    (z : UpperGramPair r) : Fin ((r + 1) * n) →₀ ℕ :=
  Finsupp.single (variableIndex z.val.1 (gramPivot hn z)) 1 +
    Finsupp.single (variableIndex z.val.2 (gramPivot hn z)) 1

def gramSummandExponent {r n : ℕ}
    (z : UpperGramPair r) (k : Fin n) :
    Fin ((r + 1) * n) →₀ ℕ :=
  Finsupp.single (variableIndex z.val.1 k) 1 +
    Finsupp.single (variableIndex z.val.2 k) 1

theorem gramSummandExponent_support {r n : ℕ}
    (z : UpperGramPair r) (k : Fin n) :
    (gramSummandExponent z k).support =
      {variableIndex z.val.1 k, variableIndex z.val.2 k} := by
  classical
  ext a
  by_cases h₁ : a = variableIndex z.val.1 k <;>
    by_cases h₂ : a = variableIndex z.val.2 k <;>
      simp [gramSummandExponent, Finsupp.mem_support_iff, h₁, h₂]

theorem gramPivotExponent_support {r n : ℕ}
    (hn : 2 * r < n) (z : UpperGramPair r) :
    (gramPivotExponent hn z).support = gramPivotVariables hn z := by
  classical
  simpa [gramPivotExponent, gramPivotVariables,
    gramSummandExponent] using
    gramSummandExponent_support z (gramPivot hn z)

theorem gramPivotExponent_support_disjoint {r n : ℕ}
    (hn : 2 * r < n) (z w : UpperGramPair r) (hzw : z ≠ w) :
    Disjoint (gramPivotExponent hn z).support
      (gramPivotExponent hn w).support := by
  simpa [gramPivotExponent_support] using
    gramPivotVariables_disjoint hn z w hzw

theorem gramSummandExponent_eq_pivot_iff {r n : ℕ}
    (hn : 2 * r < n) (z : UpperGramPair r) (k : Fin n) :
    gramSummandExponent z k = gramPivotExponent hn z ↔
      k = gramPivot hn z := by
  constructor
  · intro h
    by_contra hk
    have hcoeff := congrArg
      (fun d : Fin ((r + 1) * n) →₀ ℕ =>
        d (variableIndex z.val.1 (gramPivot hn z))) h
    by_cases hz : z.val.2 = z.val.1
    · simp [gramSummandExponent, gramPivotExponent,
        variableIndex_eq_iff_harmonicLift,
        hk, Ne.symm hk, hz] at hcoeff
    · simp [gramSummandExponent, gramPivotExponent,
        variableIndex_eq_iff_harmonicLift,
        hk, Ne.symm hk, hz] at hcoeff
  · rintro rfl
    rfl

theorem coeff_gramPairPolynomial_pivot {r n : ℕ}
    (hn : 2 * r < n) (z : UpperGramPair r) :
    MvPolynomial.coeff (gramPivotExponent hn z)
      (gramPairPolynomial n z) = 1 := by
  classical
  unfold gramPairPolynomial rowPairingPolynomial
  simp only [MvPolynomial.coeff_sum]
  rw [Finset.sum_eq_single (gramPivot hn z)]
  · simp [MvPolynomial.X, MvPolynomial.monomial_mul,
      MvPolynomial.coeff_monomial,
      gramPivotExponent, gramSummandExponent]
  · intro k _ hk
    simp only [MvPolynomial.X, MvPolynomial.monomial_mul,
      MvPolynomial.coeff_monomial, ite_eq_right_iff, one_ne_zero,
      imp_false]
    simpa [gramSummandExponent, gramPivotExponent] using
      (show gramSummandExponent z k ≠ gramPivotExponent hn z from
        fun h => hk ((gramSummandExponent_eq_pivot_iff hn z k).mp h))
  · simp

def gramVariableWeight (r n : ℕ)
    (i : Fin (r + 1)) (k : Fin n) : ℤ :=
  ((n + 2 * r : ℕ) : ℤ) ^ 2 -
    ((k.val : ℤ) - 2 * (i.val : ℤ)) ^ 2

def gramSummandWeight {r n : ℕ}
    (z : UpperGramPair r) (k : Fin n) : ℤ :=
  gramVariableWeight r n z.val.1 k +
    gramVariableWeight r n z.val.2 k

theorem gramPivot_weight_sub {r n : ℕ}
    (hn : 2 * r < n) (z : UpperGramPair r) (k : Fin n) :
    gramSummandWeight z (gramPivot hn z) - gramSummandWeight z k =
      2 * ((k.val : ℤ) -
        ((z.val.1.val : ℤ) + (z.val.2.val : ℤ))) ^ 2 := by
  unfold gramSummandWeight gramVariableWeight
  simp only [gramPivot_val, Nat.cast_add]
  ring

theorem gramPivot_unique_max_weight {r n : ℕ}
    (hn : 2 * r < n) (z : UpperGramPair r)
    (k : Fin n) (hk : k ≠ gramPivot hn z) :
    gramSummandWeight z k < gramSummandWeight z (gramPivot hn z) := by
  have hne : (k.val : ℤ) ≠
      ((z.val.1.val : ℤ) + (z.val.2.val : ℤ)) := by
    intro h
    apply hk
    apply Fin.ext
    exact_mod_cast h
  have hpositive :
      0 < 2 * ((k.val : ℤ) -
        ((z.val.1.val : ℤ) + (z.val.2.val : ℤ))) ^ 2 := by
    positivity
  linarith [gramPivot_weight_sub hn z k]

end ArbitraryRankMixedTraceRegularity

end

noncomputable section

set_option autoImplicit false

open Finsupp
open scoped MonomialOrder

def YoungWeightedLex {σ : Type*} (_w : σ → ℕ) := σ →₀ ℕ

def toYoungWeightedLex {σ : Type*} (w : σ → ℕ) :
    (σ →₀ ℕ) ≃ YoungWeightedLex w := Equiv.refl _

def ofYoungWeightedLex {σ : Type*} (w : σ → ℕ) :
    YoungWeightedLex w ≃ (σ →₀ ℕ) := Equiv.refl _

namespace YoungWeightedLex

variable {σ : Type*} (w : σ → ℕ)

noncomputable instance : AddCommMonoid (YoungWeightedLex w) :=
  (ofYoungWeightedLex w).addCommMonoid

@[simp] theorem toYoungWeightedLex_add (a b : σ →₀ ℕ) :
    toYoungWeightedLex w (a + b) =
      toYoungWeightedLex w a + toYoungWeightedLex w b := rfl

@[simp] theorem ofYoungWeightedLex_add (a b : YoungWeightedLex w) :
    ofYoungWeightedLex w (a + b) =
      ofYoungWeightedLex w a + ofYoungWeightedLex w b := rfl

section LinearOrder

variable [LinearOrder σ]

private def key_metriccodes2_a7f44027 (a : YoungWeightedLex w) : Lex (ℕ × Lex (σ →₀ ℕ)) :=
  toLex ((Finsupp.weight w) (ofYoungWeightedLex w a),
    toLex (ofYoungWeightedLex w a))

private theorem key_injective_metriccodes2_a7f44027 : Function.Injective (key_metriccodes2_a7f44027 w) := by
  intro a b hab
  have h := congrArg (fun z : Lex (ℕ × Lex (σ →₀ ℕ)) =>
    (ofLex z).2) hab
  exact (ofYoungWeightedLex w).injective
    ((toLex (α := σ →₀ ℕ)).injective h)

noncomputable instance : LinearOrder (YoungWeightedLex w) :=
  LinearOrder.lift' (key_metriccodes2_a7f44027 w) (key_injective_metriccodes2_a7f44027 w)

theorem lt_iff {a b : YoungWeightedLex w} :
    a < b ↔
      (Finsupp.weight w) (ofYoungWeightedLex w a) <
          (Finsupp.weight w) (ofYoungWeightedLex w b) ∨
        (Finsupp.weight w) (ofYoungWeightedLex w a) =
            (Finsupp.weight w) (ofYoungWeightedLex w b) ∧
          toLex (ofYoungWeightedLex w a) <
            toLex (ofYoungWeightedLex w b) := by
  change key_metriccodes2_a7f44027 w a < key_metriccodes2_a7f44027 w b ↔ _
  exact Prod.Lex.toLex_lt_toLex

theorem le_iff {a b : YoungWeightedLex w} :
    a ≤ b ↔
      (Finsupp.weight w) (ofYoungWeightedLex w a) <
          (Finsupp.weight w) (ofYoungWeightedLex w b) ∨
        (Finsupp.weight w) (ofYoungWeightedLex w a) =
            (Finsupp.weight w) (ofYoungWeightedLex w b) ∧
          toLex (ofYoungWeightedLex w a) ≤
            toLex (ofYoungWeightedLex w b) := by
  change key_metriccodes2_a7f44027 w a ≤ key_metriccodes2_a7f44027 w b ↔ _
  exact Prod.Lex.toLex_le_toLex

instance : IsOrderedCancelAddMonoid (YoungWeightedLex w) where
  le_of_add_le_add_left a b c h := by
    rw [le_iff] at h ⊢
    simpa only [ofYoungWeightedLex_add, map_add, add_lt_add_iff_left,
      add_right_inj, toLex_add, add_le_add_iff_left] using h
  add_le_add_left a b h c := by
    rw [le_iff] at h ⊢
    simpa [ofYoungWeightedLex_add, map_add] using h

variable [WellFoundedGT σ]

instance : WellFoundedLT (YoungWeightedLex w) where
  wf := by
    have hlex : WellFounded (Finsupp.Lex (α := σ) (· < ·) (· < ·)) :=
      Finsupp.Lex.wellFounded' (fun _ => Nat.not_lt_zero _)
        (inferInstance : WellFoundedLT ℕ).wf wellFounded_gt
    have hprod := WellFounded.prod_lex
      (inferInstance : WellFoundedLT ℕ).wf hlex
    exact hprod.onFun

end LinearOrder

end YoungWeightedLex

def weightedMonomialOrder {σ : Type*} [LinearOrder σ] [WellFoundedGT σ]
    (w : σ → ℕ) : MonomialOrder σ where
  syn := YoungWeightedLex w
  toSyn :=
    { toEquiv := toYoungWeightedLex w
      map_add' := YoungWeightedLex.toYoungWeightedLex_add w }
  toSyn_monotone := by
    intro a b hab
    rw [YoungWeightedLex.le_iff]
    by_cases hweight : (Finsupp.weight w) a < (Finsupp.weight w) b
    · exact Or.inl hweight
    · right
      constructor
      · apply le_antisymm _ (Nat.le_of_not_gt hweight)
        rw [← add_tsub_cancel_of_le hab, map_add]
        exact Nat.le_add_right _ _
      · exact Finsupp.toLex_monotone hab

theorem weightedMonomialOrder_lt_iff
    {σ : Type*} [LinearOrder σ] [WellFoundedGT σ]
    (w : σ → ℕ) (a b : σ →₀ ℕ) :
    a ≺[weightedMonomialOrder w] b ↔
      (Finsupp.weight w) a < (Finsupp.weight w) b ∨
        (Finsupp.weight w) a = (Finsupp.weight w) b ∧ toLex a < toLex b :=
  YoungWeightedLex.lt_iff w

theorem weightedMonomialOrder_lt_of_weight_lt
    {σ : Type*} [LinearOrder σ] [WellFoundedGT σ]
    {w : σ → ℕ} {a b : σ →₀ ℕ}
    (h : (Finsupp.weight w) a < (Finsupp.weight w) b) :
    a ≺[weightedMonomialOrder w] b :=
  (weightedMonomialOrder_lt_iff w a b).2 (Or.inl h)

namespace ArbitraryRankMixedTraceRegularity

theorem gramVariableWeight_nonneg {r n : ℕ}
    (i : Fin (r + 1)) (k : Fin n) :
    0 ≤ gramVariableWeight r n i k := by
  have hi : i.val ≤ r := by omega
  have hk : k.val < n := k.isLt
  have hlow : -((n + 2 * r : ℕ) : ℤ) ≤
      (k.val : ℤ) - 2 * (i.val : ℤ) := by
    push_cast
    omega
  have hupp : (k.val : ℤ) - 2 * (i.val : ℤ) ≤
      ((n + 2 * r : ℕ) : ℤ) := by
    push_cast
    omega
  unfold gramVariableWeight
  nlinarith [mul_nonneg (sub_nonneg.mpr hupp)
    (show 0 ≤ ((n + 2 * r : ℕ) : ℤ) +
      ((k.val : ℤ) - 2 * (i.val : ℤ)) by linarith)]

def gramVariableNatWeight (r n : ℕ)
    (a : Fin ((r + 1) * n)) : ℕ :=
  let z := (finProdFinEquiv (m := r + 1) (n := n)).symm a
  (gramVariableWeight r n z.1 z.2).toNat

@[simp] theorem gramVariableNatWeight_variableIndex {r n : ℕ}
    (i : Fin (r + 1)) (k : Fin n) :
    gramVariableNatWeight r n (variableIndex i k) =
      (gramVariableWeight r n i k).toNat := by
  simp [gramVariableNatWeight, variableIndex]

theorem gramSummandExponent_natWeight {r n : ℕ}
    (z : UpperGramPair r) (k : Fin n) :
    (Finsupp.weight (gramVariableNatWeight r n))
        (gramSummandExponent z k) =
      (gramSummandWeight z k).toNat := by
  rw [gramSummandExponent, map_add, Finsupp.weight_single,
    Finsupp.weight_single]
  simp only [one_smul, gramVariableNatWeight_variableIndex]
  exact (Int.toNat_add (gramVariableWeight_nonneg z.val.1 k)
    (gramVariableWeight_nonneg z.val.2 k)).symm

theorem gramPivot_unique_max_natWeight {r n : ℕ}
    (hn : 2 * r < n) (z : UpperGramPair r)
    (k : Fin n) (hk : k ≠ gramPivot hn z) :
    (Finsupp.weight (gramVariableNatWeight r n))
        (gramSummandExponent z k) <
      (Finsupp.weight (gramVariableNatWeight r n))
        (gramPivotExponent hn z) := by
  change (Finsupp.weight (gramVariableNatWeight r n))
      (gramSummandExponent z k) <
    (Finsupp.weight (gramVariableNatWeight r n))
      (gramSummandExponent z (gramPivot hn z))
  rw [gramSummandExponent_natWeight, gramSummandExponent_natWeight]
  have h := gramPivot_unique_max_weight hn z k hk
  have hk_nonneg : 0 ≤ gramSummandWeight z k :=
    add_nonneg (gramVariableWeight_nonneg z.val.1 k)
      (gramVariableWeight_nonneg z.val.2 k)
  have hp_nonneg : 0 ≤ gramSummandWeight z (gramPivot hn z) :=
    add_nonneg (gramVariableWeight_nonneg z.val.1 (gramPivot hn z))
      (gramVariableWeight_nonneg z.val.2 (gramPivot hn z))
  exact_mod_cast (show
    ((gramSummandWeight z k).toNat : ℤ) <
      ((gramSummandWeight z (gramPivot hn z)).toNat : ℤ) by
        simpa [Int.toNat_of_nonneg hk_nonneg,
          Int.toNat_of_nonneg hp_nonneg] using h)

theorem gramPairPolynomial_support_exponent {r n : ℕ}
    (z : UpperGramPair r)
    {d : Fin ((r + 1) * n) →₀ ℕ}
    (hd : d ∈ (gramPairPolynomial n z).support) :
    ∃ k : Fin n, d = gramSummandExponent z k := by
  classical
  unfold gramPairPolynomial rowPairingPolynomial at hd
  have hsum := MvPolynomial.support_sum hd
  obtain ⟨k, _, hk⟩ := Finset.mem_biUnion.mp hsum
  refine ⟨k, ?_⟩
  symm
  simpa [MvPolynomial.X, MvPolynomial.monomial_mul,
    gramSummandExponent] using hk

theorem gramPairPolynomial_weighted_degree {r n : ℕ}
    (hn : 2 * r < n) (z : UpperGramPair r) :
    (weightedMonomialOrder (gramVariableNatWeight r n)).degree
      (gramPairPolynomial n z) = gramPivotExponent hn z := by
  let m := weightedMonomialOrder (gramVariableNatWeight r n)
  apply m.toSyn.injective
  apply le_antisymm
  · apply MonomialOrder.degree_le_iff.mpr
    intro d hd
    obtain ⟨k, rfl⟩ := gramPairPolynomial_support_exponent z hd
    by_cases hk : k = gramPivot hn z
    · subst k
      exact le_rfl
    · exact le_of_lt (weightedMonomialOrder_lt_of_weight_lt
        (gramPivot_unique_max_natWeight hn z k hk))
  · apply MonomialOrder.le_degree
    rw [MvPolynomial.mem_support_iff,
      coeff_gramPairPolynomial_pivot hn z]
    exact one_ne_zero

theorem gramPairPolynomial_weighted_leadingCoeff {r n : ℕ}
    (hn : 2 * r < n) (z : UpperGramPair r) :
    (weightedMonomialOrder (gramVariableNatWeight r n)).leadingCoeff
      (gramPairPolynomial n z) = 1 := by
  rw [MonomialOrder.leadingCoeff,
    gramPairPolynomial_weighted_degree hn z]
  exact coeff_gramPairPolynomial_pivot hn z

theorem gramPairPolynomial_weighted_monic {r n : ℕ}
    (hn : 2 * r < n) (z : UpperGramPair r) :
    (weightedMonomialOrder (gramVariableNatWeight r n)).Monic
      (gramPairPolynomial n z) :=
  gramPairPolynomial_weighted_leadingCoeff hn z

theorem gramPairPolynomial_weighted_degree_support_disjoint
    {r n : ℕ} (hn : 2 * r < n)
    (z w : UpperGramPair r) (hzw : z ≠ w) :
    Disjoint
      ((weightedMonomialOrder (gramVariableNatWeight r n)).degree
        (gramPairPolynomial n z)).support
      ((weightedMonomialOrder (gramVariableNatWeight r n)).degree
        (gramPairPolynomial n w)).support := by
  rw [gramPairPolynomial_weighted_degree hn z,
    gramPairPolynomial_weighted_degree hn w]
  exact gramPivotExponent_support_disjoint hn z w hzw

end ArbitraryRankMixedTraceRegularity

end

noncomputable section

set_option autoImplicit false

open scoped BigOperators MonomialOrder

theorem finsupp_sup_eq_add_of_disjoint_support
    {σ : Type*} (a b : σ →₀ ℕ)
    (h : Disjoint a.support b.support) :
    a ⊔ b = a + b := by
  ext i
  by_cases ha : a i = 0
  · simp [ha]
  · have hb : b i = 0 := by
      by_contra hb
      exact (Finset.disjoint_left.mp h)
        (Finsupp.mem_support_iff.mpr ha)
        (Finsupp.mem_support_iff.mpr hb)
    simp [hb]

theorem coprime_sPolynomial_eq
    {σ K : Type*} [Field K]
    (m : MonomialOrder σ)
    (f g : MvPolynomial σ K)
    (hf : m.Monic f) (hg : m.Monic g)
    (h : Disjoint (m.degree f).support (m.degree g).support) :
    m.sPolynomial f g =
      (m.leadingTerm g - g) * f +
        (f - m.leadingTerm f) * g := by
  rw [m.sPolynomial_def,
    finsupp_sup_eq_add_of_disjoint_support _ _ h,
    hf.leadingCoeff_eq_one, hg.leadingCoeff_eq_one]
  have hsub₁ : m.degree f + m.degree g - m.degree f = m.degree g := by
    ext i
    simp
  have hsub₂ : m.degree f + m.degree g - m.degree g = m.degree f := by
    ext i
    simp
  rw [hsub₁, hsub₂]
  simp only [MonomialOrder.leadingTerm,
    hf.leadingCoeff_eq_one, hg.leadingCoeff_eq_one]
  ring

theorem coprime_sPolynomial_left_product_lt
    {σ K : Type*} [Field K]
    (m : MonomialOrder σ)
    (f g : MvPolynomial σ K)
    (hf : m.Monic f)
    (hterm : (m.leadingTerm g - g) * f ≠ 0) :
    m.degree ((m.leadingTerm g - g) * f) ≺[m]
      m.degree f + m.degree g := by
  have htail : g - m.leadingTerm g ≠ 0 := by
    intro hzero
    apply hterm
    rw [← neg_sub, hzero, neg_zero, zero_mul]
  have htail' : m.leadingTerm g - g ≠ 0 := by
    intro hzero
    apply htail
    rw [← neg_sub, hzero, neg_zero]
  have hdegree : m.degree g ≠ 0 :=
    m.degree_ne_zero_of_sub_leadingTerm_ne_zero htail
  have hlt := m.degree_sub_leadingTerm_lt_degree hdegree
  rw [m.degree_mul htail' hf.ne_zero,
    show m.leadingTerm g - g = -(g - m.leadingTerm g) by ring,
    m.degree_neg, map_add, map_add]
  simpa [add_comm] using add_lt_add_right hlt (m.toSyn (m.degree f))

theorem coprime_sPolynomial_right_product_lt
    {σ K : Type*} [Field K]
    (m : MonomialOrder σ)
    (f g : MvPolynomial σ K)
    (hg : m.Monic g)
    (hterm : (f - m.leadingTerm f) * g ≠ 0) :
    m.degree ((f - m.leadingTerm f) * g) ≺[m]
      m.degree f + m.degree g := by
  have htail : f - m.leadingTerm f ≠ 0 := by
    intro hzero
    exact hterm (by rw [hzero, zero_mul])
  have hdegree : m.degree f ≠ 0 :=
    m.degree_ne_zero_of_sub_leadingTerm_ne_zero htail
  have hlt := m.degree_sub_leadingTerm_lt_degree hdegree
  rw [m.degree_mul htail hg.ne_zero, map_add, map_add]
  simpa [add_comm] using
    add_lt_add_right hlt (m.toSyn (m.degree g))

theorem coprime_sPolynomial_monomial_left_product_lt
    {σ K : Type*} [Field K]
    (m : MonomialOrder σ)
    (f g : MvPolynomial σ K)
    (hf : m.Monic f)
    (c : σ →₀ ℕ) (a : K)
    (hterm :
      MvPolynomial.monomial c a *
        ((m.leadingTerm g - g) * f) ≠ 0) :
    m.degree
        (MvPolynomial.monomial c a *
          ((m.leadingTerm g - g) * f)) ≺[m]
      c + m.degree f + m.degree g := by
  classical
  have hmono : MvPolynomial.monomial c a ≠ 0 := by
    intro hz
    exact hterm (by rw [hz, zero_mul])
  have hproduct : (m.leadingTerm g - g) * f ≠ 0 := by
    intro hz
    exact hterm (by rw [hz, mul_zero])
  have ha : a ≠ 0 := by
    intro hz
    exact hmono (by simp [hz])
  have hlt := coprime_sPolynomial_left_product_lt m f g hf hproduct
  rw [m.degree_mul hmono hproduct, m.degree_monomial, if_neg ha,
    map_add, map_add, map_add]
  simpa [map_add, add_comm, add_left_comm, add_assoc] using
    add_lt_add_left hlt (m.toSyn c)

theorem coprime_sPolynomial_monomial_right_product_lt
    {σ K : Type*} [Field K]
    (m : MonomialOrder σ)
    (f g : MvPolynomial σ K)
    (hg : m.Monic g)
    (c : σ →₀ ℕ) (a : K)
    (hterm :
      MvPolynomial.monomial c a *
        ((f - m.leadingTerm f) * g) ≠ 0) :
    m.degree
        (MvPolynomial.monomial c a *
          ((f - m.leadingTerm f) * g)) ≺[m]
      c + m.degree f + m.degree g := by
  classical
  have hmono : MvPolynomial.monomial c a ≠ 0 := by
    intro hz
    exact hterm (by rw [hz, zero_mul])
  have hproduct : (f - m.leadingTerm f) * g ≠ 0 := by
    intro hz
    exact hterm (by rw [hz, mul_zero])
  have ha : a ≠ 0 := by
    intro hz
    exact hmono (by simp [hz])
  have hlt := coprime_sPolynomial_right_product_lt m f g hg hproduct
  rw [m.degree_mul hmono hproduct, m.degree_monomial, if_neg ha,
    map_add, map_add, map_add]
  simpa [map_add, add_comm, add_left_comm, add_assoc] using
    add_lt_add_left hlt (m.toSyn c)

end

end HigherHarmonicYoung

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1600000

open scoped BigOperators MonomialOrder

namespace HigherYoungCoprimeLeadingBuchberger

open MvPolynomial
open MetricCodes.Spherical.HigherHarmonicYoung

theorem mem_ofList_iff_exists_linearCombination
    {σ K : Type*} [Field K]
    (fs : List (MvPolynomial σ K)) (p : MvPolynomial σ K) :
    p ∈ Ideal.ofList fs ↔
      ∃ g : {f : MvPolynomial σ K // f ∈ fs} →₀ MvPolynomial σ K,
        Finsupp.linearCombination (MvPolynomial σ K)
          (fun f : {f : MvPolynomial σ K // f ∈ fs} =>
            (f : MvPolynomial σ K)) g = p := by
  change p ∈ Ideal.span {f : MvPolynomial σ K | f ∈ fs} ↔ _
  have hrange :
      Set.range
          (fun f : {f : MvPolynomial σ K // f ∈ fs} =>
            (f : MvPolynomial σ K)) =
        {f : MvPolynomial σ K | f ∈ fs} := by
    ext f
    constructor
    · rintro ⟨g, rfl⟩
      exact g.property
    · intro hf
      exact ⟨⟨f, hf⟩, rfl⟩
  rw [← hrange, Finsupp.mem_ideal_span_range_iff_exists_finsupp]
  constructor
  · rintro ⟨g, hg⟩
    refine ⟨g, ?_⟩
    simpa [Finsupp.linearCombination_apply, Finsupp.sum, smul_eq_mul] using hg
  · rintro ⟨g, hg⟩
    refine ⟨g, ?_⟩
    simpa [Finsupp.linearCombination_apply, Finsupp.sum, smul_eq_mul] using hg

def representationDegree {σ K ι : Type*} [Field K]
    (m : MonomialOrder σ)
    (b : ι → MvPolynomial σ K)
    (g : ι →₀ MvPolynomial σ K) : m.syn :=
  g.support.sup fun i => m.toSyn (m.degree (b i * g i))

theorem degree_mul_le_representationDegree
    {σ K ι : Type*} [Field K]
    (m : MonomialOrder σ)
    (b : ι → MvPolynomial σ K)
    (g : ι →₀ MvPolynomial σ K)
    (i : ι) (hi : g i ≠ 0) :
    m.toSyn (m.degree (b i * g i)) ≤ representationDegree m b g := by
  exact Finset.le_sup (f := fun j => m.toSyn (m.degree (b j * g j)))
    (Finsupp.mem_support_iff.mpr hi)

theorem degree_mul_le_representationDegree_all
    {σ K ι : Type*} [Field K]
    (m : MonomialOrder σ)
    (b : ι → MvPolynomial σ K)
    (g : ι →₀ MvPolynomial σ K)
    (i : ι) :
    m.toSyn (m.degree (b i * g i)) ≤ representationDegree m b g := by
  classical
  by_cases hi : g i = 0
  · simp [hi]
  · exact degree_mul_le_representationDegree m b g i hi

theorem exists_minimalRepresentation
    {σ K ι : Type*} [Field K]
    (m : MonomialOrder σ)
    (b : ι → MvPolynomial σ K)
    (p : MvPolynomial σ K)
    (hrep : ∃ g : ι →₀ MvPolynomial σ K,
      Finsupp.linearCombination (MvPolynomial σ K) b g = p) :
    ∃ g : ι →₀ MvPolynomial σ K,
      Finsupp.linearCombination (MvPolynomial σ K) b g = p ∧
      ∀ h : ι →₀ MvPolynomial σ K,
        Finsupp.linearCombination (MvPolynomial σ K) b h = p →
          representationDegree m b g ≤ representationDegree m b h := by
  obtain ⟨g, hg⟩ := exists_minimalFor_of_wellFoundedLT
    (fun g : ι →₀ MvPolynomial σ K =>
      Finsupp.linearCombination (MvPolynomial σ K) b g = p)
    (representationDegree m b) hrep
  exact ⟨g, hg.prop, fun h hh => hg.le hh⟩

theorem degree_linearCombination_le_representationDegree
    {σ K ι : Type*} [Field K]
    (m : MonomialOrder σ)
    (b : ι → MvPolynomial σ K)
    (g : ι →₀ MvPolynomial σ K) :
    m.toSyn
      (m.degree (Finsupp.linearCombination (MvPolynomial σ K) b g)) ≤
        representationDegree m b g := by
  classical
  simpa [representationDegree, Finsupp.linearCombination_apply, Finsupp.sum,
    smul_eq_mul, mul_comm] using
      (m.degree_sum_le (s := g.support) (f := fun i => b i * g i))

theorem representationDegree_add_le
    {σ K ι : Type*} [Field K]
    (m : MonomialOrder σ)
    (b : ι → MvPolynomial σ K)
    (g h : ι →₀ MvPolynomial σ K) :
    representationDegree m b (g + h) ≤
      representationDegree m b g ⊔ representationDegree m b h := by
  classical
  unfold representationDegree
  apply Finset.sup_le
  intro i _
  rw [Finsupp.add_apply, mul_add]
  exact le_trans m.degree_add_le
    (sup_le_sup (degree_mul_le_representationDegree_all m b g i)
      (degree_mul_le_representationDegree_all m b h i))

theorem representationDegree_lt_of_forall
    {σ K ι : Type*} [Field K]
    (m : MonomialOrder σ)
    (b : ι → MvPolynomial σ K)
    (g : ι →₀ MvPolynomial σ K)
    (d : m.syn) (hd : (⊥ : m.syn) < d)
    (hterm : ∀ i : ι, g i ≠ 0 →
      m.toSyn (m.degree (b i * g i)) < d) :
    representationDegree m b g < d := by
  classical
  apply (Finset.sup_lt_iff hd).mpr
  intro i hi
  exact hterm i (Finsupp.mem_support_iff.mp hi)

theorem representationDegree_sum_lt
    {σ K ι α : Type*} [Field K]
    (m : MonomialOrder σ)
    (b : ι → MvPolynomial σ K)
    (s : Finset α)
    (g : α → ι →₀ MvPolynomial σ K)
    (d : m.syn) (hd : (⊥ : m.syn) < d)
    (hterm : ∀ a ∈ s, representationDegree m b (g a) < d) :
    representationDegree m b (∑ a ∈ s, g a) < d := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa [representationDegree] using hd
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact lt_of_le_of_lt
        (representationDegree_add_le m b (g a) (∑ j ∈ s, g j))
        ((max_lt_iff).mpr
          ⟨hterm a (Finset.mem_insert_self _ _),
            ih (fun j hj => hterm j (Finset.mem_insert_of_mem hj))⟩)

theorem representationDegree_sum_sum_lt
    {σ K ι α β : Type*} [Field K]
    (m : MonomialOrder σ)
    (b : ι → MvPolynomial σ K)
    (s : Finset α) (t : Finset β)
    (g : α → β → ι →₀ MvPolynomial σ K)
    (d : m.syn) (hd : (⊥ : m.syn) < d)
    (hterm : ∀ a ∈ s, ∀ a' ∈ t,
      representationDegree m b (g a a') < d) :
    representationDegree m b (∑ a ∈ s, ∑ a' ∈ t, g a a') < d := by
  apply representationDegree_sum_lt m b s _ d hd
  intro a ha
  exact representationDegree_sum_lt m b t _ d hd (hterm a ha)

theorem representationDegree_add_sum_sum_lt
    {σ K ι α β : Type*} [Field K]
    (m : MonomialOrder σ)
    (b : ι → MvPolynomial σ K)
    (r : ι →₀ MvPolynomial σ K)
    (s : Finset α) (t : Finset β)
    (g : α → β → ι →₀ MvPolynomial σ K)
    (d : m.syn) (hd : (⊥ : m.syn) < d)
    (hr : representationDegree m b r < d)
    (hterm : ∀ a ∈ s, ∀ a' ∈ t,
      representationDegree m b (g a a') < d) :
    representationDegree m b
      (r + ∑ a ∈ s, ∑ a' ∈ t, g a a') < d := by
  apply lt_of_le_of_lt
    (representationDegree_add_le m b r (∑ a ∈ s, ∑ a' ∈ t, g a a'))
  exact (max_lt_iff).mpr
    ⟨hr, representationDegree_sum_sum_lt m b s t g d hd hterm⟩

theorem representationDegree_single_lt
    {σ K ι : Type*} [Field K]
    (m : MonomialOrder σ)
    (b : ι → MvPolynomial σ K)
    (i : ι) (x : MvPolynomial σ K)
    (d : m.syn) (hd : (⊥ : m.syn) < d)
    (hx : b i * x = 0 ∨ m.toSyn (m.degree (b i * x)) < d) :
    representationDegree m b (Finsupp.single i x) < d := by
  classical
  apply representationDegree_lt_of_forall m b _ d hd
  intro j hj
  have hji : j = i := by
    by_contra hne
    exact hj (Finsupp.single_eq_of_ne hne)
  subst j
  rcases hx with hzero | hlt
  · simpa [hzero] using hd
  · simpa using hlt

theorem representationDegree_pair_lt
    {σ K ι : Type*} [Field K]
    (m : MonomialOrder σ)
    (b : ι → MvPolynomial σ K)
    (i j : ι) (x y : MvPolynomial σ K)
    (d : m.syn) (hd : (⊥ : m.syn) < d)
    (hx : b i * x = 0 ∨ m.toSyn (m.degree (b i * x)) < d)
    (hy : b j * y = 0 ∨ m.toSyn (m.degree (b j * y)) < d) :
    representationDegree m b
      (Finsupp.single i x + Finsupp.single j y) < d := by
  exact lt_of_le_of_lt (representationDegree_add_le m b _ _)
    ((max_lt_iff).mpr
      ⟨representationDegree_single_lt m b i x d hd hx,
       representationDegree_single_lt m b j y d hd hy⟩)

theorem exists_topRepresentationIndex
    {σ K ι : Type*} [Field K]
    (m : MonomialOrder σ)
    (b : ι → MvPolynomial σ K)
    (g : ι →₀ MvPolynomial σ K)
    (hg : g ≠ 0) :
    ∃ i : ι, g i ≠ 0 ∧
      m.toSyn (m.degree (b i * g i)) = representationDegree m b g := by
  classical
  have hsupport : g.support.Nonempty := Finsupp.support_nonempty_iff.mpr hg
  obtain ⟨i, hi, hmax⟩ :=
    Finset.sup_mem_of_nonempty
      (f := fun j => m.toSyn (m.degree (b j * g j))) hsupport
  exact ⟨i, Finsupp.mem_support_iff.mp hi, hmax⟩

theorem exists_topRepresentationIndex_of_ne_zero
    {σ K ι : Type*} [Field K]
    (m : MonomialOrder σ)
    (b : ι → MvPolynomial σ K)
    (p : MvPolynomial σ K)
    (g : ι →₀ MvPolynomial σ K)
    (hrep : Finsupp.linearCombination (MvPolynomial σ K) b g = p)
    (hp : p ≠ 0) :
    ∃ i : ι, g i ≠ 0 ∧
      m.toSyn (m.degree (b i * g i)) = representationDegree m b g := by
  apply exists_topRepresentationIndex m b g
  intro hg
  subst g
  exact hp (by simpa using hrep.symm)

theorem exists_degree_le_of_representationImprovement
    {σ K ι : Type*} [Field K]
    (m : MonomialOrder σ)
    (b : ι → MvPolynomial σ K)
    (hb : ∀ i : ι, b i ≠ 0)
    (p : MvPolynomial σ K)
    (hp : p ≠ 0)
    (hrep : ∃ g : ι →₀ MvPolynomial σ K,
      Finsupp.linearCombination (MvPolynomial σ K) b g = p)
    (himprove : ∀ g : ι →₀ MvPolynomial σ K,
      Finsupp.linearCombination (MvPolynomial σ K) b g = p →
      m.toSyn (m.degree p) < representationDegree m b g →
        ∃ h : ι →₀ MvPolynomial σ K,
          Finsupp.linearCombination (MvPolynomial σ K) b h = p ∧
          representationDegree m b h < representationDegree m b g) :
    ∃ i : ι, m.degree (b i) ≤ m.degree p := by
  obtain ⟨g, hg, hminimal⟩ := exists_minimalRepresentation m b p hrep
  have hbound : m.toSyn (m.degree p) ≤ representationDegree m b g := by
    simpa [hg] using degree_linearCombination_le_representationDegree m b g
  have hnot : ¬ m.toSyn (m.degree p) < representationDegree m b g := by
    intro hlt
    obtain ⟨h, hh, hstrict⟩ := himprove g hg hlt
    exact (not_lt_of_ge (hminimal h hh)) hstrict
  have hdegree : m.toSyn (m.degree p) = representationDegree m b g :=
    le_antisymm hbound (le_of_not_gt hnot)
  obtain ⟨i, hi, htop⟩ :=
    exists_topRepresentationIndex_of_ne_zero m b p g hg hp
  refine ⟨i, ?_⟩
  have heq : m.degree (b i * g i) = m.degree p :=
    m.toSyn.injective (htop.trans hdegree.symm)
  rw [m.degree_mul (hb i) hi] at heq
  rw [← heq]
  exact self_le_add_right _ _

theorem top_leading_multiple_sPolynomial_decomposition
    {σ K ι : Type*} [Field K]
    (m : MonomialOrder σ)
    (B : Finset ι)
    (b q : ι → MvPolynomial σ K)
    (d : m.syn)
    (hd : ∀ i ∈ B,
      m.toSyn (m.degree (m.leadingTerm (q i) * b i)) = d ∨
        m.leadingTerm (q i) * b i = 0)
    (hsum : m.toSyn
      (m.degree (∑ i ∈ B, m.leadingTerm (q i) * b i)) < d) :
    ∃ c : ι → ι → K,
      (∑ i ∈ B, m.leadingTerm (q i) * b i) =
        ∑ i ∈ B, ∑ j ∈ B, c i j •
          (MvPolynomial.monomial
            (m.degree (q i * b i) ⊔ m.degree (q j * b j) -
              m.degree (b i) ⊔ m.degree (b j))
            (m.leadingCoeff (q i) * m.leadingCoeff (q j)) *
            m.sPolynomial (b i) (b j)) := by
  obtain ⟨c, hc⟩ := m.sPolynomial_decomposition'
    (fun i => m.leadingTerm (q i) * b i) hd hsum
  refine ⟨c, ?_⟩
  simpa only [m.sPolynomial_leadingTerm_mul'] using hc

theorem top_leadingTerm_sum_degree_lt
    {σ K ι : Type*} [Field K] [DecidableEq σ]
    (m : MonomialOrder σ)
    (b g : ι → MvPolynomial σ K)
    (s : Finset ι) (D : σ →₀ ℕ)
    (hbound : ∀ i ∈ s,
      m.toSyn (m.degree (b i * g i)) ≤ m.toSyn D)
    (htotal : m.toSyn
      (m.degree (∑ i ∈ s, b i * g i)) < m.toSyn D) :
    m.toSyn (m.degree
      (∑ i ∈ s.filter
        (fun i => m.degree (b i * g i) = D),
        m.leadingTerm (g i) * b i)) < m.toSyn D := by
  classical
  let T : Finset ι := s.filter
    (fun i => m.degree (b i * g i) = D)
  let q : MvPolynomial σ K :=
    ∑ i ∈ T, m.leadingTerm (g i) * b i
  have hdegree : m.toSyn (m.degree q) ≤ m.toSyn D := by
    calc
      m.toSyn (m.degree q) ≤
          T.sup (fun i =>
            m.toSyn (m.degree (m.leadingTerm (g i) * b i))) :=
        m.degree_sum_le
      _ ≤ m.toSyn D := by
        apply Finset.sup_le
        intro i hi
        have hitop := (Finset.mem_filter.mp hi).2
        rw [m.degree_leadingTerm_mul, mul_comm, hitop]
  have hcoeff : q.coeff D =
      (∑ i ∈ s, b i * g i).coeff D := by
    rw [MvPolynomial.coeff_sum, MvPolynomial.coeff_sum]
    dsimp [q, T]
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i hi
    by_cases hitop : m.degree (b i * g i) = D
    · simp only [hitop, ↓reduceIte]
      have hlead :
          m.degree (m.leadingTerm (g i) * b i) = D := by
        rw [m.degree_leadingTerm_mul, mul_comm, hitop]
      calc
        (m.leadingTerm (g i) * b i).coeff D =
            m.leadingCoeff (m.leadingTerm (g i) * b i) := by
              rw [MonomialOrder.leadingCoeff, hlead]
        _ = m.leadingCoeff (b i * g i) := by
              simp [m.leadingCoeff_mul, mul_comm]
        _ = (b i * g i).coeff D := by
              rw [MonomialOrder.leadingCoeff, hitop]
    · simp only [hitop, ↓reduceIte]
      have hlt : m.toSyn (m.degree (b i * g i)) < m.toSyn D :=
        lt_of_le_of_ne (hbound i hi) (by
          intro h
          exact hitop (m.toSyn.injective h))
      exact (m.coeff_eq_zero_of_lt hlt).symm
  have hcoeffzero : q.coeff D = 0 := by
    rw [hcoeff]
    exact m.coeff_eq_zero_of_lt htotal
  have hD : D ≠ 0 := by
    intro hzero
    rw [hzero, map_zero] at htotal
    exact (not_lt_bot htotal)
  apply lt_of_le_of_ne hdegree
  intro heq
  have hdeg : m.degree q = D := m.toSyn.injective heq
  have hq : q ≠ 0 := by
    intro hzero
    apply hD
    simpa [hzero] using hdeg.symm
  exact (m.coeff_degree_ne_zero_iff.mpr hq)
    (by simpa [hdeg] using hcoeffzero)

theorem linearCombination_top_reassembly
    {R ι : Type*} [CommRing R]
    (b : ι → R) (g : ι →₀ R) (B : Finset ι)
    (u : ι → R) (v w : ι → ι → R)
    (hreplace :
      (∑ i ∈ B, u i * b i) =
        ∑ i ∈ B, ∑ j ∈ B, (v i j * b i + w i j * b j)) :
    Finsupp.linearCombination R b
        (g - ∑ i ∈ B, Finsupp.single i (u i) +
          ∑ i ∈ B, ∑ j ∈ B,
            (Finsupp.single i (v i j) + Finsupp.single j (w i j))) =
      Finsupp.linearCombination R b g := by
  classical
  have hremove :
      Finsupp.linearCombination R b
          (∑ i ∈ B, Finsupp.single i (u i)) =
        ∑ i ∈ B, u i * b i := by
    simp [Finsupp.linearCombination_single, smul_eq_mul]
  have hrestore :
      Finsupp.linearCombination R b
          (∑ i ∈ B, ∑ j ∈ B,
            (Finsupp.single i (v i j) + Finsupp.single j (w i j))) =
        ∑ i ∈ B, ∑ j ∈ B, (v i j * b i + w i j * b j) := by
    simp [Finsupp.linearCombination_single, smul_eq_mul]
  rw [map_add, map_sub, hremove, hrestore, hreplace]
  ring

theorem linearCombination_buchberger_reassembly
    {σ K ι : Type*} [Field K]
    (m : MonomialOrder σ)
    (b : ι → MvPolynomial σ K)
    (g : ι →₀ MvPolynomial σ K)
    (B : Finset ι)
    (c : ι → ι → K)
    (P : ι → ι → MvPolynomial σ K)
    (hreplace :
      (∑ i ∈ B, m.leadingTerm (g i) * b i) =
        ∑ i ∈ B, ∑ j ∈ B, c i j •
          (P i j * ((m.leadingTerm (b j) - b j) * b i +
            (b i - m.leadingTerm (b i)) * b j))) :
    Finsupp.linearCombination (MvPolynomial σ K) b
        (g - ∑ i ∈ B, Finsupp.single i (m.leadingTerm (g i)) +
          ∑ i ∈ B, ∑ j ∈ B,
            (Finsupp.single i
              (c i j • (P i j * (m.leadingTerm (b j) - b j))) +
             Finsupp.single j
              (c i j • (P i j * (b i - m.leadingTerm (b i)))))) =
      Finsupp.linearCombination (MvPolynomial σ K) b g := by
  apply linearCombination_top_reassembly b g B
    (fun i => m.leadingTerm (g i))
    (fun i j => c i j • (P i j * (m.leadingTerm (b j) - b j)))
    (fun i j => c i j • (P i j * (b i - m.leadingTerm (b i))))
  calc
    (∑ i ∈ B, m.leadingTerm (g i) * b i) =
        ∑ i ∈ B, ∑ j ∈ B, c i j •
          (P i j * ((m.leadingTerm (b j) - b j) * b i +
            (b i - m.leadingTerm (b i)) * b j)) := hreplace
    _ = ∑ i ∈ B, ∑ j ∈ B,
          ((c i j • (P i j * (m.leadingTerm (b j) - b j))) * b i +
            (c i j • (P i j * (b i - m.leadingTerm (b i)))) * b j) := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      simp [Algebra.smul_def]
      ring

theorem representationDegree_strip_top_leading_terms_lt
    {σ K ι : Type*} [Field K]
    (m : MonomialOrder σ)
    (b : ι → MvPolynomial σ K)
    (g : ι →₀ MvPolynomial σ K)
    (B : Finset ι)
    (d : m.syn)
    (hd : (⊥ : m.syn) < d)
    (hb : ∀ i : ι, b i ≠ 0)
    (hbound : ∀ i : ι,
      m.toSyn (m.degree (b i * g i)) ≤ d)
    (hB : ∀ i : ι,
      i ∈ B ↔ g i ≠ 0 ∧ m.toSyn (m.degree (b i * g i)) = d) :
    representationDegree m b
      (g - ∑ i ∈ B, Finsupp.single i (m.leadingTerm (g i))) < d := by
  classical
  apply (Finset.sup_lt_iff hd).mpr
  intro i hi
  have hcoefficient :
      (g - ∑ j ∈ B, Finsupp.single j (m.leadingTerm (g j))) i ≠ 0 :=
    Finsupp.mem_support_iff.mp hi
  have hslice :
      (∑ j ∈ B, Finsupp.single j (m.leadingTerm (g j))) i =
        if i ∈ B then m.leadingTerm (g i) else 0 := by
    simp [Finsupp.single_apply]
  rw [Finsupp.sub_apply, hslice] at hcoefficient ⊢
  by_cases hiB : i ∈ B
  · simp only [if_pos hiB] at hcoefficient ⊢
    obtain ⟨hgi, htop⟩ := (hB i).mp hiB
    have hdegree := m.degree_ne_zero_of_sub_leadingTerm_ne_zero hcoefficient
    have hsmall := m.degree_sub_leadingTerm_lt_degree hdegree
    rw [m.degree_mul (hb i) hcoefficient, map_add]
    calc
      m.toSyn (m.degree (b i)) +
          m.toSyn (m.degree (g i - m.leadingTerm (g i))) <
        m.toSyn (m.degree (b i)) + m.toSyn (m.degree (g i)) :=
          by simpa [add_comm] using
            add_lt_add_right hsmall (m.toSyn (m.degree (b i)))
      _ = d := by
        rw [← map_add, ← m.degree_mul (hb i) hgi]
        exact htop
  · simp only [if_neg hiB, sub_zero] at hcoefficient ⊢
    exact lt_of_le_of_ne (hbound i)
      (fun heq => hiB ((hB i).mpr ⟨hcoefficient, heq⟩))

theorem buchberger_representation_improvement
    {σ K ι : Type*} [Field K]
    (m : MonomialOrder σ)
    (b : ι → MvPolynomial σ K)
    (hmonic : ∀ i : ι, m.Monic (b i))
    (hdisjoint : ∀ i j : ι, i ≠ j →
      Disjoint (m.degree (b i)).support (m.degree (b j)).support)
    (g : ι →₀ MvPolynomial σ K)
    (p : MvPolynomial σ K)
    (hrep : Finsupp.linearCombination (MvPolynomial σ K) b g = p)
    (hbad : m.toSyn (m.degree p) < representationDegree m b g)
    (hresidual :
      representationDegree m b
        (g - ∑ i ∈ g.support.filter
            (fun i => m.toSyn (m.degree (b i * g i)) =
              representationDegree m b g),
          Finsupp.single i (m.leadingTerm (g i))) <
        representationDegree m b g) :
    ∃ g' : ι →₀ MvPolynomial σ K,
      Finsupp.linearCombination (MvPolynomial σ K) b g' = p ∧
        representationDegree m b g' < representationDegree m b g := by
  classical
  let d : m.syn := representationDegree m b g
  let D : σ →₀ ℕ := m.toSyn.symm d
  let B : Finset ι := g.support.filter
    (fun i => m.toSyn (m.degree (b i * g i)) = d)
  have hd : (⊥ : m.syn) < d :=
    lt_of_le_of_lt bot_le hbad
  have hsum : (∑ i ∈ g.support, b i * g i) = p := by
    simpa [Finsupp.linearCombination_apply, Finsupp.sum,
      smul_eq_mul, mul_comm] using hrep
  have htotal :
      m.toSyn (m.degree (∑ i ∈ g.support, b i * g i)) <
        m.toSyn D := by
    rw [hsum]
    simpa [D] using hbad
  have hbound : ∀ i ∈ g.support,
      m.toSyn (m.degree (b i * g i)) ≤ m.toSyn D := by
    intro i hi
    simpa [D, d] using
      degree_mul_le_representationDegree m b g i
        (Finsupp.mem_support_iff.mp hi)
  have htopcancel :
      m.toSyn (m.degree
        (∑ i ∈ B, m.leadingTerm (g i) * b i)) < d := by
    have hfilter :
        g.support.filter (fun i => m.degree (b i * g i) = D) = B := by
      ext i
      simp only [B, Finset.mem_filter]
      change
        (i ∈ g.support ∧ m.degree (b i * g i) = D) ↔
          (i ∈ g.support ∧ m.toSyn (m.degree (b i * g i)) = d)
      constructor
      · rintro ⟨hi, hdegree⟩
        refine ⟨hi, ?_⟩
        rw [hdegree]
        simp [D]
      · rintro ⟨hi, hdegree⟩
        refine ⟨hi, ?_⟩
        apply m.toSyn.injective
        simpa [D] using hdegree
    simpa [hfilter, D] using
      top_leadingTerm_sum_degree_lt m b (fun i => g i)
        g.support D hbound htotal
  have htop : ∀ i ∈ B,
      m.toSyn (m.degree (m.leadingTerm (g i) * b i)) = d ∨
        m.leadingTerm (g i) * b i = 0 := by
    intro i hi
    left
    have hi' := (Finset.mem_filter.mp hi).2
    simpa [m.degree_leadingTerm_mul, mul_comm] using hi'
  obtain ⟨c, hc⟩ := top_leading_multiple_sPolynomial_decomposition
    m B b (fun i => g i) d htop htopcancel
  let P : ι → ι → MvPolynomial σ K := fun i j =>
    if i = j then 0 else
      MvPolynomial.monomial
        (m.degree (g i * b i) ⊔ m.degree (g j * b j) -
          m.degree (b i) ⊔ m.degree (b j))
        (m.leadingCoeff (g i) * m.leadingCoeff (g j))
  have hreplace :
      (∑ i ∈ B, m.leadingTerm (g i) * b i) =
        ∑ i ∈ B, ∑ j ∈ B, c i j •
          (P i j * ((m.leadingTerm (b j) - b j) * b i +
            (b i - m.leadingTerm (b i)) * b j)) := by
    rw [hc]
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    by_cases hij : i = j
    · subst j
      simp [P]
    · rw [coprime_sPolynomial_eq m (b i) (b j)
        (hmonic i) (hmonic j) (hdisjoint i j hij)]
      simp [P, hij]
  let residual : ι →₀ MvPolynomial σ K :=
    g - ∑ i ∈ B, Finsupp.single i (m.leadingTerm (g i))
  let correction : ι → ι → ι →₀ MvPolynomial σ K := fun i j =>
    Finsupp.single i
      (c i j • (P i j * (m.leadingTerm (b j) - b j))) +
    Finsupp.single j
      (c i j • (P i j * (b i - m.leadingTerm (b i))))
  let g' : ι →₀ MvPolynomial σ K :=
    residual + ∑ i ∈ B, ∑ j ∈ B, correction i j
  refine ⟨g', ?_, ?_⟩
  · dsimp [g', residual, correction]
    rw [linearCombination_buchberger_reassembly m b g B c P hreplace,
      hrep]
  · apply representationDegree_add_sum_sum_lt
      m b residual B B correction d hd
    · simpa [residual, B, d] using hresidual
    · intro i hi j hj
      dsimp [correction]
      apply representationDegree_pair_lt m b i j
        (c i j • (P i j * (m.leadingTerm (b j) - b j)))
        (c i j • (P i j * (b i - m.leadingTerm (b i)))) d hd
      · by_cases hzero :
          b i * (c i j • (P i j *
            (m.leadingTerm (b j) - b j))) = 0
        · exact Or.inl hzero
        · right
          by_cases hij : i = j
          · subst j
            simp [P] at hzero
          · have hpi := (Finset.mem_filter.mp hi).2
            have hpj := (Finset.mem_filter.mp hj).2
            have hterm :
                P i j * ((m.leadingTerm (b j) - b j) * b i) ≠ 0 := by
              intro hz
              apply hzero
              rw [Algebra.smul_def]
              calc
                b i * (MvPolynomial.C (c i j) *
                  (P i j * (m.leadingTerm (b j) - b j))) =
                  MvPolynomial.C (c i j) *
                    (P i j * ((m.leadingTerm (b j) - b j) * b i)) := by ring
                _ = 0 := by rw [hz, mul_zero]
            have hlt := coprime_sPolynomial_monomial_left_product_lt
              m (b i) (b j) (hmonic i)
              (m.degree (g i * b i) ⊔ m.degree (g j * b j) -
                m.degree (b i) ⊔ m.degree (b j))
              (m.leadingCoeff (g i) * m.leadingCoeff (g j))
              (by simpa [P, hij] using hterm)
            have hsuple :
                m.degree (b i) ⊔ m.degree (b j) ≤
                  m.degree (g i * b i) ⊔ m.degree (g j * b j) := by
              apply sup_le_sup
              · rw [m.degree_mul (by
                  exact (Finsupp.mem_support_iff.mp
                    (Finset.mem_filter.mp hi).1))
                    (hmonic i).ne_zero]
                exact self_le_add_left _ _
              · rw [m.degree_mul (by
                  exact (Finsupp.mem_support_iff.mp
                    (Finset.mem_filter.mp hj).1))
                    (hmonic j).ne_zero]
                exact self_le_add_left _ _
            have hsimpl :
                (m.degree (g i * b i) ⊔ m.degree (g j * b j) -
                  m.degree (b i) ⊔ m.degree (b j)) +
                    m.degree (b i) + m.degree (b j) =
                  m.degree (g i * b i) ⊔ m.degree (g j * b j) := by
              have hbase := finsupp_sup_eq_add_of_disjoint_support
                (m.degree (b i)) (m.degree (b j))
                (hdisjoint i j hij)
              rw [hbase] at hsuple ⊢
              simpa [add_assoc] using tsub_add_cancel_of_le hsuple
            have htopij :
                m.toSyn
                  (m.degree (g i * b i) ⊔ m.degree (g j * b j)) = d := by
              have hi' : m.degree (g i * b i) = D := by
                apply m.toSyn.injective
                simpa [D, mul_comm] using hpi
              have hj' : m.degree (g j * b j) = D := by
                apply m.toSyn.injective
                simpa [D, mul_comm] using hpj
              simp [hi', hj', D]
            rw [hsimpl] at hlt
            have hscaled :
                m.toSyn
                  (m.degree
                    (P i j *
                      ((m.leadingTerm (b j) - b j) * b i))) < d := by
              simpa [P, hij, htopij] using hlt
            have hc0 : c i j ≠ 0 := by
              intro hz
              simp [hz] at hzero
            have hrewrite :
                b i * (c i j •
                  (P i j * (m.leadingTerm (b j) - b j))) =
                    MvPolynomial.C (c i j) *
                      (P i j * ((m.leadingTerm (b j) - b j) * b i)) := by
              simp [Algebra.smul_def]
              ring
            rw [hrewrite, m.degree_mul
              (MvPolynomial.C_ne_zero.mpr hc0) hterm,
              m.degree_C, zero_add]
            exact hscaled
      · by_cases hzero :
          b j * (c i j • (P i j *
            (b i - m.leadingTerm (b i)))) = 0
        · exact Or.inl hzero
        · right
          by_cases hij : i = j
          · subst j
            simp [P] at hzero
          · have hpi := (Finset.mem_filter.mp hi).2
            have hpj := (Finset.mem_filter.mp hj).2
            have hterm :
                P i j * ((b i - m.leadingTerm (b i)) * b j) ≠ 0 := by
              intro hz
              apply hzero
              rw [Algebra.smul_def]
              calc
                b j * (MvPolynomial.C (c i j) *
                  (P i j * (b i - m.leadingTerm (b i)))) =
                  MvPolynomial.C (c i j) *
                    (P i j * ((b i - m.leadingTerm (b i)) * b j)) := by ring
                _ = 0 := by rw [hz, mul_zero]
            have hlt := coprime_sPolynomial_monomial_right_product_lt
              m (b i) (b j) (hmonic j)
              (m.degree (g i * b i) ⊔ m.degree (g j * b j) -
                m.degree (b i) ⊔ m.degree (b j))
              (m.leadingCoeff (g i) * m.leadingCoeff (g j))
              (by simpa [P, hij] using hterm)
            have hsuple :
                m.degree (b i) ⊔ m.degree (b j) ≤
                  m.degree (g i * b i) ⊔ m.degree (g j * b j) := by
              apply sup_le_sup
              · rw [m.degree_mul (by
                  exact (Finsupp.mem_support_iff.mp
                    (Finset.mem_filter.mp hi).1))
                    (hmonic i).ne_zero]
                exact self_le_add_left _ _
              · rw [m.degree_mul (by
                  exact (Finsupp.mem_support_iff.mp
                    (Finset.mem_filter.mp hj).1))
                    (hmonic j).ne_zero]
                exact self_le_add_left _ _
            have hsimpl :
                (m.degree (g i * b i) ⊔ m.degree (g j * b j) -
                  m.degree (b i) ⊔ m.degree (b j)) +
                    m.degree (b i) + m.degree (b j) =
                  m.degree (g i * b i) ⊔ m.degree (g j * b j) := by
              have hbase := finsupp_sup_eq_add_of_disjoint_support
                (m.degree (b i)) (m.degree (b j))
                (hdisjoint i j hij)
              rw [hbase] at hsuple ⊢
              simpa [add_assoc] using tsub_add_cancel_of_le hsuple
            have htopij :
                m.toSyn
                  (m.degree (g i * b i) ⊔ m.degree (g j * b j)) = d := by
              have hi' : m.degree (g i * b i) = D := by
                apply m.toSyn.injective
                simpa [D, mul_comm] using hpi
              have hj' : m.degree (g j * b j) = D := by
                apply m.toSyn.injective
                simpa [D, mul_comm] using hpj
              simp [hi', hj', D]
            rw [hsimpl] at hlt
            have hscaled :
                m.toSyn
                  (m.degree
                    (P i j *
                      ((b i - m.leadingTerm (b i)) * b j))) < d := by
              simpa [P, hij, htopij] using hlt
            have hc0 : c i j ≠ 0 := by
              intro hz
              simp [hz] at hzero
            have hrewrite :
                b j * (c i j •
                  (P i j * (b i - m.leadingTerm (b i)))) =
                    MvPolynomial.C (c i j) *
                      (P i j * ((b i - m.leadingTerm (b i)) * b j)) := by
              simp [Algebra.smul_def]
              ring
            rw [hrewrite, m.degree_mul
              (MvPolynomial.C_ne_zero.mpr hc0) hterm,
              m.degree_C, zero_add]
            exact hscaled

theorem buchberger_representation_improvement_of_monic
    {σ K ι : Type*} [Field K]
    (m : MonomialOrder σ)
    (b : ι → MvPolynomial σ K)
    (hmonic : ∀ i : ι, m.Monic (b i))
    (hdisjoint : ∀ i j : ι, i ≠ j →
      Disjoint (m.degree (b i)).support (m.degree (b j)).support)
    (g : ι →₀ MvPolynomial σ K)
    (p : MvPolynomial σ K)
    (hrep : Finsupp.linearCombination (MvPolynomial σ K) b g = p)
    (hbad : m.toSyn (m.degree p) < representationDegree m b g) :
    ∃ g' : ι →₀ MvPolynomial σ K,
      Finsupp.linearCombination (MvPolynomial σ K) b g' = p ∧
        representationDegree m b g' < representationDegree m b g := by
  classical
  let d : m.syn := representationDegree m b g
  let B : Finset ι := g.support.filter
    (fun i => m.toSyn (m.degree (b i * g i)) = d)
  have hd : (⊥ : m.syn) < d := lt_of_le_of_lt bot_le hbad
  have hb : ∀ i : ι, b i ≠ 0 := fun i => (hmonic i).ne_zero
  have hbound : ∀ i : ι,
      m.toSyn (m.degree (b i * g i)) ≤ d := by
    intro i
    exact degree_mul_le_representationDegree_all m b g i
  have hB : ∀ i : ι,
      i ∈ B ↔ g i ≠ 0 ∧ m.toSyn (m.degree (b i * g i)) = d := by
    intro i
    rw [Finset.mem_filter, Finsupp.mem_support_iff]
  have hresidual :
      representationDegree m b
        (g - ∑ i ∈ B, Finsupp.single i (m.leadingTerm (g i))) < d :=
    representationDegree_strip_top_leading_terms_lt m b g B d hd hb hbound hB
  exact buchberger_representation_improvement m b hmonic hdisjoint g p hrep hbad
    (by simpa [B, d] using hresidual)

theorem pairwise_coprime_monic_leadingDivisibility
    {σ K : Type*} [Field K]
    (m : MonomialOrder σ)
    (fs : List (MvPolynomial σ K))
    (hmonic : ∀ f ∈ fs, m.Monic f)
    (hdisjoint : fs.Pairwise
      (fun f g => Disjoint (m.degree f).support (m.degree g).support)) :
    ∀ p : MvPolynomial σ K, p ∈ Ideal.ofList fs → p ≠ 0 →
      ∃ f ∈ fs, m.degree f ≤ m.degree p := by
  classical
  intro p hp hpzero
  let ι := {f : MvPolynomial σ K // f ∈ fs}
  let b : ι → MvPolynomial σ K := fun i => i.val
  have hbmonic : ∀ i : ι, m.Monic (b i) :=
    fun i => hmonic i.val i.property
  have hbzero : ∀ i : ι, b i ≠ 0 := fun i => (hbmonic i).ne_zero
  have hpair : ∀ i j : ι, i ≠ j →
      Disjoint (m.degree (b i)).support (m.degree (b j)).support := by
    intro i j hij
    apply hdisjoint.forall i.property j.property
    intro heq
    exact hij (Subtype.ext heq)
  have hrep : ∃ g : ι →₀ MvPolynomial σ K,
      Finsupp.linearCombination (MvPolynomial σ K) b g = p :=
    (mem_ofList_iff_exists_linearCombination fs p).mp hp
  obtain ⟨i, hi⟩ := exists_degree_le_of_representationImprovement
    m b hbzero p hpzero hrep
      (fun g hg hbad =>
        buchberger_representation_improvement_of_monic
          m b hbmonic hpair g p hg hbad)
  exact ⟨i.val, i.property, hi⟩

end HigherYoungCoprimeLeadingBuchberger

end

noncomputable section

set_option autoImplicit false

open scoped BigOperators MonomialOrder

namespace HigherYoungCoprimeLeadingRegularSequence

open MvPolynomial

theorem finsupp_le_add_of_disjoint_support
    {σ : Type*} {a b c : σ →₀ ℕ}
    (hdisjoint : Disjoint a.support b.support)
    (hle : a ≤ b + c) : a ≤ c := by
  intro k
  by_cases ha : a k = 0
  · simp [ha]
  · have hb : b k = 0 := by
      by_contra hb
      exact (Finset.disjoint_left.mp hdisjoint)
        (Finsupp.mem_support_iff.mpr ha)
        (Finsupp.mem_support_iff.mpr hb)
    simpa [hb] using hle k

def IsLeadingGroebnerFamily
    {σ K : Type*} [Field K]
    (m : MonomialOrder σ) (fs : List (MvPolynomial σ K)) : Prop :=
  ∀ p : MvPolynomial σ K, p ∈ Ideal.ofList fs → p ≠ 0 →
    ∃ f ∈ fs, m.degree f ≤ m.degree p

theorem linearCombination_mem_ofList
    {σ K ι : Type*} [Field K]
    (fs : List (MvPolynomial σ K))
    (b : ι → MvPolynomial σ K)
    (hb : ∀ i : ι, b i ∈ fs)
    (g : ι →₀ MvPolynomial σ K) :
    Finsupp.linearCombination (MvPolynomial σ K) b g ∈
      Ideal.ofList fs := by
  rw [Finsupp.linearCombination_apply, Finsupp.sum]
  apply (Ideal.ofList fs).sum_mem
  intro i _
  exact (Ideal.ofList fs).mul_mem_left (g i)
    (Ideal.subset_span (hb i))

theorem mem_of_mul_mem_of_disjoint_leading
    {σ K : Type*} [Field K]
    (m : MonomialOrder σ)
    (fs : List (MvPolynomial σ K))
    (hmonic : ∀ g ∈ fs, m.Monic g)
    (hgroebner : IsLeadingGroebnerFamily m fs)
    (f : MvPolynomial σ K) (hf : m.Monic f)
    (hdisjoint : ∀ g ∈ fs,
      Disjoint (m.degree g).support (m.degree f).support)
    (p : MvPolynomial σ K)
    (hp : f * p ∈ Ideal.ofList fs) :
    p ∈ Ideal.ofList fs := by
  classical
  let B := {g : MvPolynomial σ K // g ∈ fs}
  have hunit : ∀ g : B, IsUnit (m.leadingCoeff g.val) := by
    intro g
    rw [(hmonic g.val g.property).leadingCoeff_eq_one]
    exact isUnit_one
  obtain ⟨a, r, hdecomposition, _, hremainder⟩ :=
    m.div (b := fun g : B => g.val) hunit p
  have hcombination :
      Finsupp.linearCombination (MvPolynomial σ K)
        (fun g : B => g.val) a ∈ Ideal.ofList fs :=
    linearCombination_mem_ofList fs (fun g : B => g.val)
      (fun g => g.property) a
  have hproduct : f * r ∈ Ideal.ofList fs := by
    have hsub := (Ideal.ofList fs).sub_mem hp
      ((Ideal.ofList fs).mul_mem_left f hcombination)
    simpa [hdecomposition, mul_add] using hsub
  by_cases hr : r = 0
  · simpa [hdecomposition, hr] using hcombination
  · have hfzero : f ≠ 0 := hf.ne_zero
    have hfrzero : f * r ≠ 0 := mul_ne_zero hfzero hr
    obtain ⟨g, hg, hdegree⟩ := hgroebner (f * r) hproduct hfrzero
    have hdividesRemainder : m.degree g ≤ m.degree r := by
      apply finsupp_le_add_of_disjoint_support (hdisjoint g hg)
      rwa [m.degree_mul hfzero hr] at hdegree
    exact (hremainder (m.degree r) (m.degree_mem_support hr)
      ⟨g, hg⟩ hdividesRemainder).elim

theorem mem_ideal_smul_top_iff {R : Type*} [CommRing R]
    (I : Ideal R) (p : R) :
    p ∈ (I • (⊤ : Submodule R R) : Submodule R R) ↔ p ∈ I := by
  rw [Ideal.smul_top_eq_map]
  simpa using
    (show p ∈ Submodule.restrictScalars R
      (Ideal.map (algebraMap R R) I) ↔ p ∈ I by simp)

theorem mem_of_X_mul_mem_of_avoids_leading_support
    {σ K : Type*} [Field K]
    (m : MonomialOrder σ)
    (fs : List (MvPolynomial σ K))
    (hmonic : ∀ g ∈ fs, m.Monic g)
    (hgroebner : IsLeadingGroebnerFamily m fs)
    (i : σ)
    (havoid : ∀ g ∈ fs, i ∉ (m.degree g).support)
    (p : MvPolynomial σ K)
    (hp : MvPolynomial.X i * p ∈ Ideal.ofList fs) :
    p ∈ Ideal.ofList fs := by
  apply mem_of_mul_mem_of_disjoint_leading m fs hmonic hgroebner
    (MvPolynomial.X i) m.monic_X
  · intro g hg
    rw [m.degree_X]
    simpa using havoid g hg
  · exact hp

theorem isWeaklyRegular_of_leadingGroebner_prefix
    {σ K : Type*} [Field K]
    (m : MonomialOrder σ)
    (fs : List (MvPolynomial σ K))
    (hmonic : ∀ f ∈ fs, m.Monic f)
    (hpairwise : fs.Pairwise (fun f g =>
      Disjoint (m.degree f).support (m.degree g).support))
    (hgroebner : ∀ k : Fin fs.length,
      IsLeadingGroebnerFamily m (fs.take k.val)) :
    RingTheory.Sequence.IsWeaklyRegular (MvPolynomial σ K) fs := by
  apply (RingTheory.Sequence.isWeaklyRegular_iff_Fin _ _).mpr
  intro k
  rw [isSMulRegular_quotient_iff_mem_of_smul_mem]
  intro p hp
  apply (mem_ideal_smul_top_iff _ p).mpr
  apply mem_of_mul_mem_of_disjoint_leading m (fs.take k.val)
    (fun g hg => hmonic g (List.take_subset k.val fs hg))
    (hgroebner k) fs[k] (hmonic fs[k] (List.getElem_mem k.isLt))
  · intro g hg
    obtain ⟨j, hj, hjg⟩ := List.mem_take_iff_getElem.mp hg
    have hjk : j < k.val := lt_of_lt_of_le hj (min_le_left _ _)
    have hjlen : j < fs.length := lt_of_lt_of_le hj (min_le_right _ _)
    have h := (List.pairwise_iff_getElem.mp hpairwise)
      j k.val hjlen k.isLt hjk
    simpa [hjg] using h
  · exact (mem_ideal_smul_top_iff _ _).mp hp

theorem isWeaklyRegular_of_pairwise_disjoint_monic_leading
    {σ K : Type*} [Field K]
    (m : MonomialOrder σ)
    (fs : List (MvPolynomial σ K))
    (hmonic : ∀ f ∈ fs, m.Monic f)
    (hpairwise : fs.Pairwise (fun f g =>
      Disjoint (m.degree f).support (m.degree g).support)) :
    RingTheory.Sequence.IsWeaklyRegular (MvPolynomial σ K) fs := by
  apply isWeaklyRegular_of_leadingGroebner_prefix
    m fs hmonic hpairwise
  intro k
  exact MetricCodes.Spherical.HigherYoungCoprimeLeadingBuchberger.pairwise_coprime_monic_leadingDivisibility
      m (fs.take k.val)
      (fun f hf => hmonic f (List.take_subset k.val fs hf))
      (List.Pairwise.sublist (List.take_sublist k.val fs) hpairwise)

end HigherYoungCoprimeLeadingRegularSequence

end

noncomputable section

set_option autoImplicit false

open scoped BigOperators

namespace HigherHarmonicYoung

open ArbitraryRankMixedTraceRegularity
open MetricCodes.Spherical.HigherYoungCoprimeLeadingRegularSequence

theorem rowPairingPolynomial_swap {r n : ℕ}
    (i j : Fin (r + 1)) :
    rowPairingPolynomial (n := n) i j =
      rowPairingPolynomial (n := n) j i := by
  unfold rowPairingPolynomial
  apply Finset.sum_congr rfl
  intro k _
  exact mul_comm _ _

theorem gramQuadraticList_ideal_eq_youngGramRadialIdeal
    (r n : ℕ) :
    Ideal.ofList (gramQuadraticList r n) =
      youngGramRadialIdeal r n := by
  classical
  apply le_antisymm
  · rw [Ideal.span_le]
    intro p hp
    change p ∈ gramQuadraticList r n at hp
    obtain ⟨z, _, rfl⟩ := List.mem_map.mp hp
    exact rowPairingPolynomial_mem_youngGramRadialIdeal z.val.1 z.val.2
  · rw [youngGramRadialIdeal, Ideal.span_le]
    intro p hp
    obtain ⟨⟨i, j⟩, rfl⟩ := hp
    apply Ideal.subset_span
    by_cases hij : i ≤ j
    · let z : UpperGramPair r := ⟨(i, j), hij⟩
      change rowPairingPolynomial (n := n) i j ∈ gramQuadraticList r n
      apply List.mem_map.mpr
      refine ⟨z, ?_, rfl⟩
      simp
    · have hji : j ≤ i := le_of_not_ge hij
      let z : UpperGramPair r := ⟨(j, i), hji⟩
      change rowPairingPolynomial (n := n) i j ∈ gramQuadraticList r n
      rw [rowPairingPolynomial_swap]
      apply List.mem_map.mpr
      refine ⟨z, ?_, rfl⟩
      simp

theorem gramQuadraticList_weighted_monic
    {r n : ℕ} (hn : 2 * r < n)
    (p : PolynomialSpace r n)
    (hp : p ∈ gramQuadraticList r n) :
    (weightedMonomialOrder (gramVariableNatWeight r n)).Monic p := by
  unfold gramQuadraticList at hp
  obtain ⟨z, _, rfl⟩ := List.mem_map.mp hp
  exact gramPairPolynomial_weighted_monic hn z

theorem gramQuadraticList_weighted_degree_pairwise_disjoint
    {r n : ℕ} (hn : 2 * r < n) :
    (gramQuadraticList r n).Pairwise
      (fun p q => Disjoint
        ((weightedMonomialOrder (gramVariableNatWeight r n)).degree p).support
        ((weightedMonomialOrder (gramVariableNatWeight r n)).degree q).support) := by
  unfold gramQuadraticList
  rw [List.pairwise_map]
  apply (Finset.nodup_toList
    (Finset.univ : Finset (UpperGramPair r))).imp
  intro z w hzw
  exact gramPairPolynomial_weighted_degree_support_disjoint hn z w hzw

theorem gramQuadraticList_isWeaklyRegular
    {r n : ℕ} (hn : 2 * r < n) :
    RingTheory.Sequence.IsWeaklyRegular (PolynomialSpace r n)
      (gramQuadraticList r n) := by
  apply isWeaklyRegular_of_pairwise_disjoint_monic_leading
    (weightedMonomialOrder (gramVariableNatWeight r n))
    (gramQuadraticList r n)
  · exact gramQuadraticList_weighted_monic hn
  · exact gramQuadraticList_weighted_degree_pairwise_disjoint hn

end HigherHarmonicYoung

end

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 800000

open scoped BigOperators InnerProductSpace

namespace HigherYoungMixedGapBranching

open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherHarmonicYoung.GelfandTsetlin

theorem polarization_mem_youngGramRadialIdeal {r N : ℕ}
    (a b : Fin (r + 1)) {p : PolynomialSpace r N}
    (hp : p ∈ youngGramRadialIdeal r N) :
    polarization r N a b p ∈ youngGramRadialIdeal r N := by
  classical
  change p ∈ Submodule.span (PolynomialSpace r N)
    (Set.range fun ij : Fin (r + 1) × Fin (r + 1) =>
      rowPairingPolynomial (n := N) ij.1 ij.2) at hp
  induction hp using Submodule.span_induction with
  | mem g hg =>
      obtain ⟨⟨i, j⟩, rfl⟩ := hg
      rw [polarization_rowPairingPolynomial]
      split_ifs with hi hj
      · exact (youngGramRadialIdeal r N).add_mem
          (rowPairingPolynomial_mem_youngGramRadialIdeal a j)
          (rowPairingPolynomial_mem_youngGramRadialIdeal i a)
      · simpa using
          rowPairingPolynomial_mem_youngGramRadialIdeal a j
      · simpa using
          rowPairingPolynomial_mem_youngGramRadialIdeal i a
      · simp
  | zero => simp
  | add p q hp hq ihp ihq =>
      rw [map_add]
      exact (youngGramRadialIdeal r N).add_mem ihp ihq
  | smul c p hp ih =>
      change polarization r N a b (c * p) ∈ youngGramRadialIdeal r N
      rw [MetricCodes.Spherical.HigherHarmonicYoung.GelfandTsetlin.polarization_mul]
      apply (youngGramRadialIdeal r N).add_mem
      · exact (youngGramRadialIdeal r N).mul_mem_left
          (polarization r N a b c) (by
            change p ∈ youngGramRadialIdeal r N
            exact hp)
      · exact (youngGramRadialIdeal r N).mul_mem_left c ih

end HigherYoungMixedGapBranching

end

namespace HigherHarmonicYoung

noncomputable section

set_option autoImplicit false

open scoped BigOperators InnerProductSpace

namespace ArbitraryRowMickelssonGramIdeal

open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankArbitraryRowBranchingOperator
open MetricCodes.Spherical.HigherYoungMixedGapBranching
open MetricCodes.Spherical.HigherChannel

theorem lowerPolarizationPath_mem_youngGramRadialIdeal
    {r n : ℕ} (path : List (Fin (r + 1)))
    {p : PolynomialSpace r n}
    (hp : p ∈ youngGramRadialIdeal r n) :
    lowerPolarizationPath path p ∈ youngGramRadialIdeal r n := by
  induction path with
  | nil => exact hp
  | cons i rest ih =>
      cases rest with
      | nil => exact hp
      | cons j tail =>
          exact polarization_mem_youngGramRadialIdeal j i ih

theorem arbitraryRowAxialRaise_mem_youngGramRadialIdeal
    {r n : ℕ} (lam : Fin (r + 1) → ℕ)
    (row : Fin (r + 1)) (k : Fin n)
    {p : PolynomialSpace r n}
    (hp : p ∈ youngGramRadialIdeal r n) :
    arbitraryRowAxialRaise lam row k p ∈ youngGramRadialIdeal r n := by
  classical
  rw [arbitraryRowAxialRaise_apply]
  apply Submodule.sum_mem
  intro S _
  rw [MvPolynomial.smul_eq_C_mul]
  exact (youngGramRadialIdeal r n).mul_mem_left _
    ((youngGramRadialIdeal r n).mul_mem_left _
      (lowerPolarizationPath_mem_youngGramRadialIdeal
        ((S.sort (· ≤ ·)) ++ [row]) hp))

theorem arbitraryRowAxialRaise_sub_mem_youngGramRadialIdeal
    {r n : ℕ} (lam : Fin (r + 1) → ℕ)
    (row : Fin (r + 1)) (k : Fin n)
    (p q : PolynomialSpace r n)
    (h : p - q ∈ youngGramRadialIdeal r n) :
    arbitraryRowAxialRaise lam row k p -
        arbitraryRowAxialRaise lam row k q ∈
      youngGramRadialIdeal r n := by
  rw [← map_sub]
  exact arbitraryRowAxialRaise_mem_youngGramRadialIdeal lam row k h

def arbitraryRowPathWeight {r : ℕ}
    (lam : Fin (r + 1) → ℕ) :
    List (Fin (r + 1)) → (Fin (r + 1) → ℕ)
  | [] => lam
  | row :: rows => arbitraryRowPathWeight (raiseWeight lam row) rows

def iteratedArbitraryRowAxialRaise {r n : ℕ}
    (lam : Fin (r + 1) → ℕ) (k : Fin n) :
    List (Fin (r + 1)) →
      (PolynomialSpace r n →ₗ[ℝ] PolynomialSpace r n)
  | [] => LinearMap.id
  | row :: rows =>
      (iteratedArbitraryRowAxialRaise (raiseWeight lam row) k rows).comp
        (arbitraryRowAxialRaise lam row k)

theorem iteratedArbitraryRowAxialRaise_append
    {r n : ℕ} (lam : Fin (r + 1) → ℕ) (k : Fin n)
    (rows rows' : List (Fin (r + 1))) :
    iteratedArbitraryRowAxialRaise lam k (rows ++ rows') =
      (iteratedArbitraryRowAxialRaise
        (arbitraryRowPathWeight lam rows) k rows').comp
        (iteratedArbitraryRowAxialRaise lam k rows) := by
  induction rows generalizing lam with
  | nil => simp [iteratedArbitraryRowAxialRaise, arbitraryRowPathWeight]
  | cons row rows ih =>
      simp only [List.cons_append, iteratedArbitraryRowAxialRaise,
        arbitraryRowPathWeight]
      rw [ih (raiseWeight lam row)]
      exact LinearMap.comp_assoc _ _ _

end ArbitraryRowMickelssonGramIdeal

end

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

open scoped BigOperators InnerProductSpace

namespace ArbitraryRowMickelssonWeightHomogeneity

open MetricCodes.Spherical.HigherChannel
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankArbitraryRowBranchingOperator
open MetricCodes.Spherical.HigherHarmonicYoung.GelfandTsetlin

theorem lowerPolarizationPath_isHomogeneous
    {r n m : ℕ} (path : List (Fin (r + 1)))
    (p : PolynomialSpace r n) (hp : p.IsHomogeneous m) :
    (lowerPolarizationPath path p).IsHomogeneous m := by
  induction path with
  | nil => exact hp
  | cons i rest ih =>
      cases rest with
      | nil => exact hp
      | cons j tail =>
          exact polarization_isHomogeneous_harmonicLift
            j i (lowerPolarizationPath (j :: tail) p) ih

theorem arbitraryRowAxialRaise_isHomogeneous
    {r n m : ℕ} (lam : Fin (r + 1) → ℕ)
    (row : Fin (r + 1)) (k : Fin n)
    (p : PolynomialSpace r n) (hp : p.IsHomogeneous m) :
    (arbitraryRowAxialRaise lam row k p).IsHomogeneous (m + 1) := by
  classical
  rw [arbitraryRowAxialRaise_apply]
  apply MvPolynomial.IsHomogeneous.sum
  intro S _
  rw [MvPolynomial.smul_eq_C_mul]
  simpa using
    (MvPolynomial.isHomogeneous_C (Fin ((r + 1) * n))
      (polarizationPathCoefficient lam row S)).mul
      (by
        simpa [Nat.add_comm] using
          (MvPolynomial.isHomogeneous_X ℝ
            (variableIndex (polarizationPathStart row S) k)).mul
            (lowerPolarizationPath_isHomogeneous
              ((S.sort (· ≤ ·)) ++ [row]) p hp))

theorem rowEuler_lowerPolarizationPath_append_singleton
    {r n : ℕ} (a target : Fin (r + 1))
    (rows : List (Fin (r + 1)))
    (p : PolynomialSpace r n) (c : ℝ)
    (hp : rowEuler r n a p = c • p) :
    rowEuler r n a
        (lowerPolarizationPath (rows ++ [target]) p) =
      c • lowerPolarizationPath (rows ++ [target]) p +
        (if a = target then
          lowerPolarizationPath (rows ++ [target]) p else 0) -
        (if a = rows.headD target then
          lowerPolarizationPath (rows ++ [target]) p else 0) := by
  induction rows with
  | nil =>
      simpa [lowerPolarizationPath] using hp
  | cons i tail ih =>
      cases tail with
      | nil =>
          change
            rowEuler r n a (polarization r n target i p) =
              c • polarization r n target i p +
                (if a = target then polarization r n target i p else 0) -
                (if a = i then polarization r n target i p else 0)
          rw [rowEuler_polarization_commutator, hp, map_smul]
      | cons j tail =>
          have ih' :
              rowEuler r n a
                (lowerPolarizationPath ((j :: tail) ++ [target]) p) =
                c • lowerPolarizationPath ((j :: tail) ++ [target]) p +
                  (if a = target then
                    lowerPolarizationPath ((j :: tail) ++ [target]) p
                    else 0) -
                  (if a = j then
                    lowerPolarizationPath ((j :: tail) ++ [target]) p
                    else 0) := by
            simpa using ih
          change
            rowEuler r n a
              (polarization r n j i
                (lowerPolarizationPath ((j :: tail) ++ [target]) p)) =
              c • polarization r n j i
                (lowerPolarizationPath ((j :: tail) ++ [target]) p) +
              (if a = target then
                polarization r n j i
                  (lowerPolarizationPath ((j :: tail) ++ [target]) p)
                else 0) -
              (if a = i then
                polarization r n j i
                  (lowerPolarizationPath ((j :: tail) ++ [target]) p)
                else 0)
          rw [rowEuler_polarization_commutator, ih',
            map_sub, map_add, map_smul]
          split_ifs <;>
            (try simp only [map_zero, zero_add, add_zero,
              sub_zero, sub_self]) <;> try abel

theorem sort_headD_eq_polarizationPathStart
    {r : ℕ} (row : Fin (r + 1))
    (S : Finset (Fin (r + 1))) :
    (S.sort (· ≤ ·)).headD row = polarizationPathStart row S := by
  classical
  by_cases hS : S.Nonempty
  · rw [polarizationPathStart, dif_pos hS]
    have hlength : 0 < (S.sort (· ≤ ·)).length := by
      rw [Finset.length_sort]
      exact Finset.card_pos.mpr hS
    have hfirst := Finset.sorted_zero_eq_min'_aux S hlength hS
    cases hlist : S.sort (· ≤ ·) with
    | nil => simp [hlist] at hlength
    | cons i tail =>
        change i = S.min' hS
        simpa [hlist] using hfirst
  · have hempty : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hS
    simp [hempty, polarizationPathStart]

theorem rowEuler_axialCoordinate_lowerPolarizationPath
    {r n : ℕ} (lam : Fin (r + 1) → ℕ)
    (row a : Fin (r + 1)) (k : Fin n)
    (S : Finset (Fin (r + 1)))
    (p : PolynomialSpace r n)
    (hp : rowEuler r n a p = (lam a : ℝ) • p) :
    rowEuler r n a
        (MvPolynomial.X
          (variableIndex (polarizationPathStart row S) k) *
          lowerPolarizationPath ((S.sort (· ≤ ·)) ++ [row]) p) =
      (raiseWeight lam row a : ℝ) •
        (MvPolynomial.X
          (variableIndex (polarizationPathStart row S) k) *
          lowerPolarizationPath ((S.sort (· ≤ ·)) ++ [row]) p) := by
  have haxis :
      rowEuler r n a
        (MvPolynomial.X
          (variableIndex (polarizationPathStart row S) k)) =
        if a = polarizationPathStart row S then
          MvPolynomial.X (variableIndex a k) else 0 := by
    simpa only [polarization_self] using
      polarization_X_euler a a (polarizationPathStart row S) k
  rw [rowEuler_mul, haxis,
    rowEuler_lowerPolarizationPath_append_singleton
      a row (S.sort (· ≤ ·)) p (lam a) hp,
    sort_headD_eq_polarizationPathStart]
  by_cases harow : a = row
  · subst a
    by_cases hstart : row = polarizationPathStart row S
    · rw [← hstart]
      simp only [ite_true, raiseWeight, Function.update_self,
        Nat.cast_add, Nat.cast_one, MvPolynomial.smul_eq_C_mul,
        map_add, map_one]
      ring
    · simp [hstart, raiseWeight, Nat.cast_add,
        MvPolynomial.smul_eq_C_mul]
      ring
  · by_cases hastart : a = polarizationPathStart row S
    · subst a
      have hstartrow : polarizationPathStart row S ≠ row := harow
      simp [hstartrow, Ne.symm hstartrow, raiseWeight,
        Nat.cast_add, MvPolynomial.smul_eq_C_mul]
      ring
    · simp [harow, hastart, raiseWeight, Nat.cast_add,
        MvPolynomial.smul_eq_C_mul]
      ring

theorem arbitraryRowAxialRaise_rowEuler
    {r n : ℕ} (lam : Fin (r + 1) → ℕ)
    (row : Fin (r + 1)) (k : Fin n)
    (p : PolynomialSpace r n)
    (hp : ∀ a : Fin (r + 1),
      rowEuler r n a p = (lam a : ℝ) • p)
    (a : Fin (r + 1)) :
    rowEuler r n a (arbitraryRowAxialRaise lam row k p) =
      (raiseWeight lam row a : ℝ) •
        arbitraryRowAxialRaise lam row k p := by
  classical
  rw [arbitraryRowAxialRaise_apply, map_sum,
    Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro S _
  rw [map_smul,
    rowEuler_axialCoordinate_lowerPolarizationPath
      lam row a k S p (hp a), smul_comm]

theorem sum_raiseWeight
    {r : ℕ} (lam : Fin (r + 1) → ℕ)
    (row : Fin (r + 1)) :
    (∑ a : Fin (r + 1), raiseWeight lam row a) =
      (∑ a : Fin (r + 1), lam a) + 1 := by
  classical
  unfold raiseWeight
  rw [Finset.sum_update_of_mem (Finset.mem_univ row)]
  rw [Finset.sdiff_singleton_eq_erase]
  have hsum := Finset.add_sum_erase
    (Finset.univ : Finset (Fin (r + 1))) lam
    (Finset.mem_univ row)
  omega

end ArbitraryRowMickelssonWeightHomogeneity

end

noncomputable section

set_option autoImplicit false

open scoped BigOperators InnerProductSpace

namespace ArbitraryRowSameAxisSchedule

open MetricCodes.Spherical.HigherChannel
open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankArbitraryRowBranchingOperator
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRankHarmonicBranch
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRowMickelssonGramIdeal
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRowMickelssonWeightHomogeneity
open MetricCodes.Spherical.ThreeRowYoungBranching

theorem sum_arbitraryRowPathWeight {r : ℕ}
    (lam : Fin (r + 1) → ℕ) (rows : List (Fin (r + 1))) :
    (∑ i, arbitraryRowPathWeight lam rows i) =
      (∑ i, lam i) + rows.length := by
  induction rows generalizing lam with
  | nil => simp [arbitraryRowPathWeight]
  | cons row rows ih =>
      simp only [arbitraryRowPathWeight, List.length_cons]
      rw [ih (raiseWeight lam row), sum_raiseWeight]
      omega

theorem iteratedArbitraryRowAxialRaise_rowEuler
    {r n : ℕ} (lam : Fin (r + 1) → ℕ) (k : Fin n)
    (rows : List (Fin (r + 1)))
    (p : PolynomialSpace r n)
    (hp : ∀ i : Fin (r + 1),
      rowEuler r n i p = (lam i : ℝ) • p)
    (i : Fin (r + 1)) :
    rowEuler r n i (iteratedArbitraryRowAxialRaise lam k rows p) =
      (arbitraryRowPathWeight lam rows i : ℝ) •
        iteratedArbitraryRowAxialRaise lam k rows p := by
  induction rows generalizing lam p with
  | nil => simpa [iteratedArbitraryRowAxialRaise,
        arbitraryRowPathWeight] using hp i
  | cons row rows ih =>
      change
        rowEuler r n i
          (iteratedArbitraryRowAxialRaise (raiseWeight lam row) k rows
            (arbitraryRowAxialRaise lam row k p)) =
          (arbitraryRowPathWeight (raiseWeight lam row) rows i : ℝ) •
            iteratedArbitraryRowAxialRaise (raiseWeight lam row) k rows
              (arbitraryRowAxialRaise lam row k p)
      exact ih (raiseWeight lam row)
        (arbitraryRowAxialRaise lam row k p)
        (arbitraryRowAxialRaise_rowEuler lam row k p hp)

theorem iteratedArbitraryRowAxialRaise_isHomogeneous
    {r n d : ℕ} (lam : Fin (r + 1) → ℕ) (k : Fin n)
    (rows : List (Fin (r + 1)))
    (p : PolynomialSpace r n) (hp : p.IsHomogeneous d) :
    (iteratedArbitraryRowAxialRaise lam k rows p).IsHomogeneous
      (d + rows.length) := by
  induction rows generalizing lam p d with
  | nil => simpa [iteratedArbitraryRowAxialRaise] using hp
  | cons row rows ih =>
      change
        (iteratedArbitraryRowAxialRaise (raiseWeight lam row) k rows
          (arbitraryRowAxialRaise lam row k p)).IsHomogeneous
            (d + (rows.length + 1))
      have h := ih (raiseWeight lam row)
        (arbitraryRowAxialRaise lam row k p)
        (arbitraryRowAxialRaise_isHomogeneous lam row k p hp)
      convert h using 1 <;> omega

end ArbitraryRowSameAxisSchedule

namespace ArbitraryRankInterlacingPolynomialSeed

open MetricCodes.Spherical.HigherChannel
open MetricCodes.Spherical.HigherRepresentationGraph
open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRankBranching
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRowMickelssonGramIdeal
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRowSameAxisSchedule
open MetricCodes.Spherical.HigherYoungArbitraryRankInterlacingGapSchedule
open MetricCodes.Spherical.ThreeRowYoungBranching

theorem arbitraryRowPathWeight_eq_foldl {r : ℕ}
    (weight : Fin (r + 1) → ℕ)
    (rows : List (Fin (r + 1))) :
    arbitraryRowPathWeight weight rows =
      rows.foldl (fun lam row => raiseWeight lam row) weight := by
  induction rows generalizing weight with
  | nil => rfl
  | cons row rows ih =>
      exact ih (raiseWeight weight row)

end ArbitraryRankInterlacingPolynomialSeed

namespace ArbitraryRankReverseInterlacingPolynomialSeed

open MetricCodes.Spherical.HigherChannel
open MetricCodes.Spherical.HigherRepresentationGraph
open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRankBranching
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRankInterlacingPolynomialSeed
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRowMickelssonGramIdeal
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRowSameAxisSchedule
open MetricCodes.Spherical.HigherYoungArbitraryRankInterlacingGapSchedule
open MetricCodes.Spherical.HigherYoungArbitraryRankInterlacingLegalSchedule
open MetricCodes.Spherical.ThreeRowYoungBranching

theorem arbitraryRowPathWeight_reverseInterlacingRowSchedule {r : ℕ}
    {lam : Fin (r + 2) → ℕ} {mu : Fin (r + 1) → ℕ}
    (h : Interlaces lam mu) :
    arbitraryRowPathWeight (appendZeroWeight mu)
      (reverseInterlacingRowSchedule lam mu) = lam := by
  rw [arbitraryRowPathWeight_eq_foldl]
  exact foldl_reverseInterlacingRowSchedule_eq_target h

def reverseInterlacingPolynomialSeed
    {r n : ℕ} (lam : Fin (r + 2) → ℕ)
    (mu : Fin (r + 1) → ℕ) :
    HarmonicYoungSpace (n := n) mu →ₗ[ℝ]
      PolynomialSpace (r + 1) (n + 1) :=
  (iteratedArbitraryRowAxialRaise
    (appendZeroWeight mu) (Fin.last n)
    (reverseInterlacingRowSchedule lam mu)).comp
      ((harmonicYoungSubmodule (n := n + 1)
        (appendZeroWeight mu)).subtype.comp
          (terminalZeroSelectedBranchIsometry mu).toLinearMap)

theorem reverseInterlacingPolynomialSeed_rowEuler
    {r n : ℕ} (lam : Fin (r + 2) → ℕ)
    (mu : Fin (r + 1) → ℕ) (h : Interlaces lam mu)
    (p : HarmonicYoungSpace (n := n) mu)
    (i : Fin (r + 2)) :
    rowEuler (r + 1) (n + 1) i
      (reverseInterlacingPolynomialSeed lam mu p) =
      (lam i : ℝ) • reverseInterlacingPolynomialSeed lam mu p := by
  let q : HarmonicYoungSpace (n := n + 1)
      (appendZeroWeight mu) :=
    terminalZeroSelectedBranchIsometry mu p
  have heuler :=
    iteratedArbitraryRowAxialRaise_rowEuler
      (appendZeroWeight mu) (Fin.last n)
      (reverseInterlacingRowSchedule lam mu)
      (q : PolynomialSpace (r + 1) (n + 1))
      ((mem_harmonicYoungSubmodule (appendZeroWeight mu)
        (q : PolynomialSpace (r + 1) (n + 1))).mp q.property).2.1 i
  rw [arbitraryRowPathWeight_reverseInterlacingRowSchedule h] at heuler
  exact heuler

theorem reverseInterlacingPolynomialSeed_isHomogeneous
    {r n : ℕ} (lam : Fin (r + 2) → ℕ)
    (mu : Fin (r + 1) → ℕ) (h : Interlaces lam mu)
    (p : HarmonicYoungSpace (n := n) mu) :
    (reverseInterlacingPolynomialSeed lam mu p).IsHomogeneous
      (∑ i, lam i) := by
  let q : HarmonicYoungSpace (n := n + 1)
      (appendZeroWeight mu) :=
    terminalZeroSelectedBranchIsometry mu p
  have hdegree :=
    iteratedArbitraryRowAxialRaise_isHomogeneous
      (appendZeroWeight mu) (Fin.last n)
      (reverseInterlacingRowSchedule lam mu)
      (q : PolynomialSpace (r + 1) (n + 1))
      ((mem_harmonicYoungSubmodule (appendZeroWeight mu)
        (q : PolynomialSpace (r + 1) (n + 1))).mp q.property).1
  have hsum := sum_arbitraryRowPathWeight (appendZeroWeight mu)
    (reverseInterlacingRowSchedule lam mu)
  rw [arbitraryRowPathWeight_reverseInterlacingRowSchedule h] at hsum
  rw [hsum]
  exact hdegree

end ArbitraryRankReverseInterlacingPolynomialSeed

end

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 2400000

open scoped BigOperators InnerProductSpace

namespace ArbitraryRowMickelssonHighest

open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankArbitraryRowBranchingOperator
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRankLowerRowBranching

theorem polarization_lowerPolarizationPath_commute_tail
    {r n : ℕ} (row a b : Fin (r + 1))
    (hrow : row ≤ a) (hab : a < b)
    (path : List (Fin (r + 1)))
    (hpath : ∀ i ∈ path, i ≤ row)
    (hordered : path.Pairwise (· < ·))
    (p : PolynomialSpace r n) :
    polarization r n a b (lowerPolarizationPath path p) =
      lowerPolarizationPath path (polarization r n a b p) := by
  induction path generalizing p with
  | nil => rfl
  | cons i rest ih =>
      cases rest with
      | nil => rfl
      | cons j tail =>
          have hpair := (List.pairwise_cons.mp hordered)
          have hij : i < j := hpair.1 j (by simp)
          have hjrow : j ≤ row := hpath j (by simp)
          have hbj : b ≠ j := by
            intro h
            have hja : j ≤ a := hjrow.trans hrow
            subst b
            exact (not_lt_of_ge hja) hab
          have hia : i ≠ a := by
            intro h
            have hile : i < a := hij.trans_le (hjrow.trans hrow)
            exact (ne_of_lt hile) h
          change
            polarization r n a b
                (polarization r n j i
                  (lowerPolarizationPath (j :: tail) p)) =
              polarization r n j i
                (lowerPolarizationPath (j :: tail)
                  (polarization r n a b p))
          rw [polarization_polarization_commutator]
          simp only [if_neg hbj, if_neg hia, add_zero, sub_zero]
          congr 1
          apply ih
          · intro z hz
            exact hpath z (by simp [hz])
          · exact hpair.2

theorem sortedPolarizationPath_pairwise
    {r : ℕ} (row : Fin (r + 1))
    (S : Finset (Fin (r + 1)))
    (hsub : S ⊆ precedingRows row) :
    ((S.sort (· ≤ ·)) ++ [row]).Pairwise (· < ·) := by
  have hle := Finset.pairwise_sort S (· ≤ ·)
  have hne := List.nodup_iff_pairwise_ne.mp
    (Finset.sort_nodup S (· ≤ ·))
  have hstrict : (S.sort (· ≤ ·)).Pairwise (· < ·) :=
    (hle.and hne).imp fun h => lt_of_le_of_ne h.1 h.2
  apply List.pairwise_append.mpr
  refine ⟨hstrict, by simp, ?_⟩
  intro i hi j hj
  have hj' : j = row := by simpa using hj
  subst j
  exact (mem_precedingRows i row).mp
    (hsub ((Finset.mem_sort (· ≤ ·)).mp hi))

theorem sortedPolarizationPath_le_row
    {r : ℕ} (row : Fin (r + 1))
    (S : Finset (Fin (r + 1)))
    (hsub : S ⊆ precedingRows row)
    (i : Fin (r + 1))
    (hi : i ∈ (S.sort (· ≤ ·)) ++ [row]) :
    i ≤ row := by
  rcases (List.mem_append.mp hi) with hi | hi
  · exact le_of_lt ((mem_precedingRows i row).mp
      (hsub ((Finset.mem_sort (· ≤ ·)).mp hi)))
  · have : i = row := by simpa using hi
    simpa [this]

theorem polarizationPathStart_le_row
    {r : ℕ} (row : Fin (r + 1))
    (S : Finset (Fin (r + 1)))
    (hsub : S ⊆ precedingRows row) :
    polarizationPathStart row S ≤ row := by
  by_cases hS : S.Nonempty
  · exact le_of_lt
      (polarizationPathStart_lt_of_nonempty row S hS hsub)
  · have hzero : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hS
    simp [hzero]

theorem arbitraryRowAxialRaise_polarization_tail
    {r n : ℕ} (lam : Fin (r + 1) → ℕ)
    (row a b : Fin (r + 1)) (k : Fin n)
    (hrow : row ≤ a) (hab : a < b)
    (p : PolynomialSpace r n)
    (hhighest : ∀ i j : Fin (r + 1), i < j →
      polarization r n i j p = 0) :
    polarization r n a b (arbitraryRowAxialRaise lam row k p) = 0 := by
  classical
  rw [arbitraryRowAxialRaise_apply, map_sum]
  apply Finset.sum_eq_zero
  intro S hS
  have hsub : S ⊆ precedingRows row := Finset.mem_powerset.mp hS
  have hstart : polarizationPathStart row S ≤ row :=
    polarizationPathStart_le_row row S hsub
  have hne : b ≠ polarizationPathStart row S := by
    intro heq
    have hba : b ≤ a := by
      rw [heq]
      exact hstart.trans hrow
    exact (not_lt_of_ge hba) hab
  rw [map_smul]
  change
    polarizationPathCoefficient lam row S •
      polarization r n a b
        (MvPolynomial.X (variableIndex (polarizationPathStart row S) k) *
          lowerPolarizationPath ((S.sort (· ≤ ·)) ++ [row]) p) = 0
  rw [polarization_mul_euler, polarization_X_euler, if_neg hne,
    zero_mul, zero_add,
    polarization_lowerPolarizationPath_commute_tail row a b hrow hab
      ((S.sort (· ≤ ·)) ++ [row])
      (sortedPolarizationPath_le_row row S hsub)
      (sortedPolarizationPath_pairwise row S hsub),
    hhighest a b hab, map_zero, mul_zero, smul_zero]

theorem arbitraryRowAxialRaise_polarization_of_initial_simpleRoots
    {r n : ℕ} (lam : Fin (r + 1) → ℕ)
    (row : Fin (r + 1)) (k : Fin n)
    (p : PolynomialSpace r n)
    (hhighest : ∀ i j : Fin (r + 1), i < j →
      polarization r n i j p = 0)
    (hsimple : ∀ a : Fin r, a.castSucc < row →
      polarization r n a.castSucc a.succ
        (arbitraryRowAxialRaise lam row k p) = 0)
    (a b : Fin (r + 1)) (hab : a < b) :
    polarization r n a b (arbitraryRowAxialRaise lam row k p) = 0 := by
  apply polarization_eq_zero_of_simpleRoots
    (arbitraryRowAxialRaise lam row k p) (i := a) (j := b) _ hab
  intro c
  by_cases hc : c.castSucc < row
  · exact hsimple c hc
  · apply arbitraryRowAxialRaise_polarization_tail lam row
      c.castSucc c.succ k (le_of_not_gt hc)
    · change c.val < c.val + 1
      omega
    · exact hhighest

end ArbitraryRowMickelssonHighest

end

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1400000

open scoped BigOperators InnerProductSpace

namespace ArbitraryRowMickelssonSimpleRoot

open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRankLowerRowBranching
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankArbitraryRowBranchingOperator

theorem simpleRoot_laterLower_of_highest
    {r n : ℕ} (a b j : Fin (r + 1))
    (hab : a < b) (hbj : b < j)
    (q : PolynomialSpace r n)
    (hq : polarization r n a b q = 0) :
    polarization r n a b (polarization r n j b q) = 0 := by
  rw [polarization_polarization_commutator, hq, map_zero]
  have hbj' : b ≠ j := ne_of_lt hbj
  have hba : b ≠ a := (ne_of_lt hab).symm
  simp [hbj', hba]

theorem simpleRoot_incomingLower_of_highest
    {r n : ℕ} (i a b : Fin (r + 1))
    (hia : i < a) (hab : a < b)
    (q : PolynomialSpace r n)
    (hq : polarization r n a b q = 0) :
    polarization r n a b (polarization r n b i q) =
      polarization r n a i q := by
  rw [polarization_polarization_commutator, hq, map_zero]
  have hia' : i ≠ a := ne_of_lt hia
  simp [hia']

theorem simpleRoot_outgoingLower_of_highest
    {r n : ℕ} (a b j : Fin (r + 1))
    (hab : a < b) (hbj : b < j)
    (q : PolynomialSpace r n)
    (hq : polarization r n a b q = 0) :
    polarization r n a b (polarization r n j a q) =
      -polarization r n j b q := by
  rw [polarization_polarization_commutator, hq, map_zero]
  have hbj' : b ≠ j := ne_of_lt hbj
  simp [hbj']

theorem simpleRoot_path_neither
    {r n : ℕ} (i a b j : Fin (r + 1))
    (hia : i < a) (hab : a < b) (hbj : b < j)
    (q : PolynomialSpace r n)
    (hq : polarization r n a b q = 0) :
    polarization r n a b (polarization r n j i q) = 0 := by
  rw [polarization_polarization_commutator, hq, map_zero]
  have hbj' : b ≠ j := ne_of_lt hbj
  have hia' : i ≠ a := ne_of_lt hia
  simp [hbj', hia']

theorem simpleRoot_oppositeLaterLower_of_highest
    {r n : ℕ} (a b j : Fin (r + 1))
    (hab : a < b) (hbj : b < j)
    (q : PolynomialSpace r n) (A B : ℝ)
    (hq : polarization r n a b q = 0)
    (hqa : rowEuler r n a q = A • q)
    (hqb : rowEuler r n b q = B • q) :
    polarization r n a b
        (polarization r n b a (polarization r n j b q)) =
      (A - B + 1) • polarization r n j b q := by
  have htail : polarization r n a b (polarization r n j b q) = 0 :=
    simpleRoot_laterLower_of_highest a b j hab hbj q hq
  have hja : a ≠ j := ne_of_lt (hab.trans hbj)
  have hba : a ≠ b := ne_of_lt hab
  have hbj' : b ≠ j := ne_of_lt hbj
  have ha :
      rowEuler r n a (polarization r n j b q) =
        A • polarization r n j b q := by
    rw [rowEuler_polarization_commutator, hqa, map_smul]
    simp [hja, hba]
  have hb :
      rowEuler r n b (polarization r n j b q) =
        B • polarization r n j b q - polarization r n j b q := by
    rw [rowEuler_polarization_commutator, hqb, map_smul]
    simp [hbj']
  rw [polarization_polarization_commutator, htail, map_zero]
  simp only [ite_true, zero_add, polarization_self]
  rw [ha, hb]
  simp [MvPolynomial.smul_eq_C_mul]
  ring

theorem simpleRoot_path_first_only
    {r n : ℕ} (i a b j : Fin (r + 1))
    (hia : i < a) (hab : a < b) (hbj : b < j)
    (q : PolynomialSpace r n)
    (hq : polarization r n a b q = 0) :
    polarization r n a b
        (polarization r n a i (polarization r n j a q)) =
      -polarization r n a i (polarization r n j b q) := by
  rw [polarization_polarization_commutator]
  have hba : b ≠ a := (ne_of_lt hab).symm
  have hia' : i ≠ a := ne_of_lt hia
  simp only [if_neg hba, if_neg hia', add_zero, sub_zero]
  rw [simpleRoot_outgoingLower_of_highest a b j hab hbj q hq,
    map_neg]

theorem simpleRoot_path_second_only
    {r n : ℕ} (i a b j : Fin (r + 1))
    (hia : i < a) (hab : a < b) (hbj : b < j)
    (q : PolynomialSpace r n)
    (hq : polarization r n a b q = 0) :
    polarization r n a b
        (polarization r n b i (polarization r n j b q)) =
      polarization r n a i (polarization r n j b q) := by
  exact simpleRoot_incomingLower_of_highest i a b hia hab
    (polarization r n j b q)
    (simpleRoot_laterLower_of_highest a b j hab hbj q hq)

theorem simpleRoot_path_both
    {r n : ℕ} (i a b j : Fin (r + 1))
    (hia : i < a) (hab : a < b) (hbj : b < j)
    (q : PolynomialSpace r n) (A B : ℝ)
    (hq : polarization r n a b q = 0)
    (hqa : rowEuler r n a q = A • q)
    (hqb : rowEuler r n b q = B • q) :
    polarization r n a b
        (polarization r n a i
          (polarization r n b a (polarization r n j b q))) =
      (A - B + 1) •
        polarization r n a i (polarization r n j b q) := by
  rw [polarization_polarization_commutator]
  have hba : b ≠ a := (ne_of_lt hab).symm
  have hia' : i ≠ a := ne_of_lt hia
  simp only [if_neg hba, if_neg hia', add_zero, sub_zero]
  rw [simpleRoot_oppositeLaterLower_of_highest
    a b j hab hbj q A B hq hqa hqb, map_smul]

theorem simpleRoot_coordinate_first_only
    {r n : ℕ} (a b j : Fin (r + 1)) (k : Fin n)
    (hab : a < b) (hbj : b < j)
    (q : PolynomialSpace r n)
    (hq : polarization r n a b q = 0) :
    polarization r n a b
        (MvPolynomial.X (variableIndex a k) *
          polarization r n j a q) =
      -(MvPolynomial.X (variableIndex a k) *
        polarization r n j b q) := by
  rw [polarization_mul_euler, polarization_X_euler]
  have hba : b ≠ a := (ne_of_lt hab).symm
  simp only [if_neg hba, zero_mul, zero_add]
  rw [simpleRoot_outgoingLower_of_highest a b j hab hbj q hq,
    mul_neg]

theorem simpleRoot_coordinate_second_only
    {r n : ℕ} (a b j : Fin (r + 1)) (k : Fin n)
    (hab : a < b) (hbj : b < j)
    (q : PolynomialSpace r n)
    (hq : polarization r n a b q = 0) :
    polarization r n a b
        (MvPolynomial.X (variableIndex b k) *
          polarization r n j b q) =
      MvPolynomial.X (variableIndex a k) *
        polarization r n j b q := by
  rw [polarization_mul_euler, polarization_X_euler]
  simp only [ite_true]
  rw [simpleRoot_laterLower_of_highest a b j hab hbj q hq]
  simp

theorem simpleRoot_coordinate_both
    {r n : ℕ} (a b j : Fin (r + 1)) (k : Fin n)
    (hab : a < b) (hbj : b < j)
    (q : PolynomialSpace r n) (A B : ℝ)
    (hq : polarization r n a b q = 0)
    (hqa : rowEuler r n a q = A • q)
    (hqb : rowEuler r n b q = B • q) :
    polarization r n a b
        (MvPolynomial.X (variableIndex a k) *
          polarization r n b a (polarization r n j b q)) =
      (A - B + 1) •
        (MvPolynomial.X (variableIndex a k) *
          polarization r n j b q) := by
  rw [polarization_mul_euler, polarization_X_euler]
  have hba : b ≠ a := (ne_of_lt hab).symm
  simp only [if_neg hba, zero_mul, zero_add]
  rw [simpleRoot_oppositeLaterLower_of_highest
    a b j hab hbj q A B hq hqa hqb]
  simp [MvPolynomial.smul_eq_C_mul]
  ring

end ArbitraryRowMickelssonSimpleRoot

end

end HigherHarmonicYoung

end Spherical

end MetricCodes
