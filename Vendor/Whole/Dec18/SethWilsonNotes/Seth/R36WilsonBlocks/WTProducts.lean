import Vendor.Whole.Dec18.SethWilsonNotes.Seth.YMCentre.Reflection.Positivity
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R36WilsonBlocks.WTWilson
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R36WilsonBlocks.WTScale

-- PORT: the next two options are the build options of the source project (its lakefile).
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped RealInnerProductSpace
noncomputable section
namespace R35.Block

open StatementsV3 R35.Spokes R35.Cut R35.Cross YMIRBasin.ConcreteLink

section
variable {L : ℕ} [NeZero L]
local notation "Ω" => LatticeConfig 2 L

def fluct (β : ℝ) (F : C(Ω, ℝ)) : C(Ω, ℝ) :=
  F - wilsonExpectation 2 L β F • (1 : C(Ω, ℝ))

private theorem fluct_physical (d : Fin 4) (β : ℝ) (F : C(Ω, ℝ)) :
    physical d β (fluct β F) =
      physical d β F - wilsonExpectation 2 L β F • physical d β (1 : C(Ω, ℝ)) := by
  have hs (a : ℝ) (G : C(Ω, ℝ)) : physical d β (a • G) = a • physical d β G := by
    unfold physical state
    rw [← map_smul]
    apply congrArg (embed (latticeHaar 2 L))
    ext U
    simp [amplitude, orient, mul_left_comm]
  rw [fluct, physical_sub, hs]

private theorem fluct_pair_one (d : Fin 4) (β : ℝ) (F : C(Ω, ℝ)) :
    ⟪physical d β F, physical d β (1 : C(Ω, ℝ))⟫ = wilsonExpectation 2 L β F := by
  rw [physical_entry]
  simp only [ContinuousMap.one_apply, mul_one]

theorem fluct_zero (β : ℝ) (F : C(Ω, ℝ)) : wilsonExpectation 2 L β (fluct β F) = 0 := by
  have h1 : wilsonExpectation 2 L β (1 : C(Ω, ℝ)) = 1 := wilsonExpectation_const 2 L β 1
  rw [← fluct_pair_one 0 β (fluct β F), fluct_physical, inner_sub_left,
    real_inner_smul_left, fluct_pair_one, fluct_pair_one, h1, mul_one, sub_self]

theorem fluct_cov (d : Fin 4) (β : ℝ) (F G : C(Ω, ℝ)) :
    ⟪physical d β (fluct β F), physical d β (fluct β G)⟫ =
      wilsonExpectation 2 L β (fun U => F U * G U) -
        wilsonExpectation 2 L β F * wilsonExpectation 2 L β G := by
  rw [fluct_physical d β G, inner_sub_right, real_inner_smul_right,
    fluct_pair_one, fluct_zero, mul_zero, sub_zero, fluct_physical d β F,
    inner_sub_left, real_inner_smul_left, real_inner_comm (physical d β G)
      (physical d β (1 : C(Ω, ℝ))), fluct_pair_one, physical_entry]


/-- A window is specified by natural number lifts of times on the circle. -/
def InTimes (d : Fin 4) (P : ℕ → Prop) (F : C(Ω, ℝ)) : Prop :=
  ∀ X Y : Ω, (∀ z : LatticeSite L, ∀ p : ℕ, P p → z d = (p : ZMod L) → X z = Y z) →
    F X = F Y

omit [NeZero L] in
theorem inTimes_prod {ι : Type*} [Fintype ι] (d : Fin 4) (P : ℕ → Prop)
    (F : ι → C(Ω, ℝ)) (hf : ∀ i, InTimes d P (F i)) : InTimes d P (∏ i, F i) := by
  intro X Y he
  simp only [ContinuousMap.prod_apply]
  exact Finset.prod_congr rfl fun i _ => hf i X Y he

theorem inTimes_fluct {d : Fin 4} {P : ℕ → Prop} {F : C(Ω, ℝ)}
    (β : ℝ) (hf : InTimes d P F) : InTimes d P (fluct β F) := by
  intro X Y he
  exact congrArg (fun a : ℝ => a - wilsonExpectation 2 L β F * 1) (hf X Y he)

/-- The normalized distribution on both sides is the original Wilson law. -/
def sigmaW (β : ℝ) (F : C(Ω, ℝ)) :=
  Real.sqrt (wilsonExpectation 2 L β (fun U => (fluct β F U)^2))

end

variable {n h : ℕ} [NeZero (n*h)] (d : Fin 4) (β : ℝ)
local notation "Ξ" => LatticeConfig 2 (n*h)
local notation "K" => (exterior (n := n) (h := h) d β)

theorem select_depth {P : ℕ → Prop} {F : C(Ξ, ℝ)} (hf : InTimes d P F)
    (s m j : ℕ) (hp : ∀ p, P p → ∀ i : Fin n, Hits h i (p : ZMod (n*h)) → depth s m i = j)
    (i : Fin n) : depth s m i = j ∨ physical d β F ∈ K i := by
  by_cases he : depth s m i = j
  · exact Or.inl he
  right
  apply exterior_generator
  intro X Y hXY
  apply hf
  intro z p hP hz
  apply hXY z
  rw [hz]
  exact fun hh => he (hp p hP i hh)

/-- Arbitrary real continuous probes in separated time windows. There
is no factor for the number of operators or the transverse volume. -/
theorem window_cov (hn : 8 ≤ n) (hh : 2 ≤ h) {a : ℝ} (ha : 0 < a)
    (r s m : ℕ) (htest : PinnedTest d β n h (stepC (a^2/4^r)))
    (F G : C(Ξ, ℝ))
    (hF : InTimes d (fun p => p < (s+1)*h) F)
    (hG : InTimes d (fun p => (s+2^r*m+1)*h ≤ p ∧ p < (n-(s+2^r*m))*h) G) :
    |wilsonExpectation 2 (n*h) β (fun U => F U * G U) -
      wilsonExpectation 2 (n*h) β F * wilsonExpectation 2 (n*h) β G| ≤
      Real.sqrt 2 * Real.exp (-(Real.log (1+a) * m)) * sigmaW β F * sigmaW β G := by
  have hu := select_depth d β (inTimes_fluct β hF) s (2^r*m) 0
    (fun p hp i hi => Nat.sub_eq_zero_of_le (ramp_source hn hh s (2^r*m) p hp i hi))
  have hv := select_depth d β (inTimes_fluct β hG) s (2^r*m) (2^r*m)
    (fun p hp i hi => by
      unfold depth
      rw [ramp_target hn hh (s+2^r*m) p hp.1 hp.2 i hi, Nat.add_sub_cancel_left])
  rw [← micro_sq] at htest
  have he := tilt_wilson d β hn hh (micro_pos ha r) htest s (2^r*m) _ _
    (continuous_vacuum d β hn hh _ (fluct_zero β F)) hu hv
  have hb := (mul_le_mul_of_nonneg_right (micro_gain ha r m)
    (abs_nonneg _)).trans he
  rw [fluct_cov, physical_norm, physical_norm] at hb
  rw [← exp_rate ha, div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ (by positivity),
    mul_comm _ ((1+a)^m)]
  exact hb

theorem product_cov {ι κ : Type*} [Fintype ι] [Fintype κ]
    (hn : 8 ≤ n) (hh : 2 ≤ h) {a : ℝ} (ha : 0 < a)
    (r s m : ℕ) (htest : PinnedTest d β n h (stepC (a^2/4^r)))
    (F : ι → C(Ξ, ℝ)) (G : κ → C(Ξ, ℝ))
    (hF : ∀ i, InTimes d (fun p => p < (s+1)*h) (F i))
    (hG : ∀ j, InTimes d (fun p => (s+2^r*m+1)*h ≤ p ∧ p < (n-(s+2^r*m))*h) (G j)) :
    |wilsonExpectation 2 (n*h) β (fun U => (∏ i, F i U) * (∏ j, G j U)) -
      wilsonExpectation 2 (n*h) β ((∏ i, F i) : C(Ξ, ℝ)) *
        wilsonExpectation 2 (n*h) β ((∏ j, G j) : C(Ξ, ℝ))| ≤
      Real.sqrt 2 * Real.exp (-(Real.log (1+a) * m)) *
        sigmaW β (∏ i, F i) * sigmaW β (∏ j, G j) := by
  simpa only [ContinuousMap.prod_apply] using
    window_cov d β hn hh ha r s m htest _ _ (inTimes_prod d _ F hF) (inTimes_prod d _ G hG)

end R35.Block

/- Finite reflection lemmas rechecked locally against the narrow import set.
   Adapted from the project's Reflection files ShiftedLogConvex (13–68),
   ContinuumDischarge (24–59), ConnectedSliceRP (continuous_configShift)
   and MultiPointConnectedRP (19–120). No continuum hypothesis is imported.
   The new SU(2) centering proof below uses fluct_cov. -/
namespace R35.Block.Reflected
open StatementsV3 MeasureTheory Filter YMCentre.Reflection
theorem configShift_zero {N L : ℕ} (U : LatticeConfig N L) : configShift 0 U = U := by funext x μ; simp only [configShift, add_zero]
theorem configShift_configShift {N L : ℕ} (z w : LatticeSite L) (U : LatticeConfig N L) :
    configShift z (configShift w U) = configShift (z + w) U := by funext x μ; simp only [configShift, add_assoc]
theorem configShift_neg_left {N L : ℕ} (z : LatticeSite L) (U : LatticeConfig N L) :
    configShift (-z) (configShift z U) = U := by rw [configShift_configShift, neg_add_cancel, configShift_zero]
theorem configShift_neg_right {N L : ℕ} (z : LatticeSite L) (U : LatticeConfig N L) :
    configShift z (configShift (-z) U) = U := by rw [configShift_configShift, add_neg_cancel, configShift_zero]
theorem latticeShift_add {L : ℕ} (x z : LatticeSite L) (μ : Fin 4) :
    latticeShift (x + z) μ = latticeShift x μ + z := add_right_comm x z (Pi.single μ 1)
theorem measurePreserving_configShift (N L : ℕ) [NeZero L] (z : LatticeSite L) :
    MeasurePreserving (configShift z) (latticeHaar N L) (latticeHaar N L) := by
  have hm : Measurable (configShift z : LatticeConfig N L → LatticeConfig N L) :=
    measurable_pi_iff.mpr fun x => measurable_pi_iff.mpr fun μ => by
      have h1 : Measurable (fun U : LatticeConfig N L => U (x + z)) := measurable_pi_apply (x + z)
      have h2 : Measurable (fun v : Fin 4 → SUN N => v μ) := measurable_pi_apply μ
      exact h2.comp h1
  have hpre : ∀ s : LatticeSite L → Set (Fin 4 → SUN N),
      (configShift z : LatticeConfig N L → LatticeConfig N L) ⁻¹' Set.univ.pi s =
        Set.univ.pi (fun y => s (y - z)) := fun s => by
    ext U; simp only [Set.mem_preimage, Set.mem_univ_pi]; refine ⟨fun h y => ?_, fun h x => ?_⟩
    · have hy : U (y - z + z) ∈ s (y - z) := h (y - z); rwa [sub_add_cancel] at hy
    · have hx := h (x + z); rw [add_sub_cancel_right] at hx; exact hx
  refine ⟨hm, ?_⟩; conv_rhs => unfold latticeHaar
  refine (Measure.pi_eq fun s hs => ?_).symm
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs), hpre s, latticeHaar, Measure.pi_pi]
  refine (Fintype.prod_bijective (Equiv.addRight z) (Equiv.addRight z).bijective _ _ fun x => ?_).symm
  have hxz : Equiv.addRight z x - z = x := add_sub_cancel_right x z; rw [hxz]
theorem wilsonAction_configShift (N L : ℕ) [NeZero L] (β : ℝ) (z : LatticeSite L)
    (U : LatticeConfig N L) : wilsonAction N L β (configShift z U) = wilsonAction N L β U := by
  unfold wilsonAction; refine congrArg (β * ·)
    (Fintype.sum_bijective (Equiv.addRight z) (Equiv.addRight z).bijective _ _ fun x => ?_)
  exact (localWilsonDensity_configShift N L U x z).symm
def configShiftEquiv (N L : ℕ) [NeZero L] (z : LatticeSite L) : LatticeConfig N L ≃ᵐ LatticeConfig N L :=
  { toFun := configShift z, invFun := configShift (-z), left_inv := configShift_neg_left z,
    right_inv := configShift_neg_right z, measurable_toFun := (measurePreserving_configShift N L z).measurable,
    measurable_invFun := (measurePreserving_configShift N L (-z)).measurable }
theorem configShiftEquiv_apply (N L : ℕ) [NeZero L] (z : LatticeSite L) (U : LatticeConfig N L) :
    configShiftEquiv N L z U = configShift z U := rfl
theorem wilsonExpectation_configShift (N L : ℕ) [NeZero L] (β : ℝ) (z : LatticeSite L)
    (F : LatticeConfig N L → ℝ) :
    wilsonExpectation N L β (fun U => F (configShift z U)) = wilsonExpectation N L β F := by
  unfold wilsonExpectation; congr 1
  have key := (measurePreserving_configShift N L z).integral_comp' (f := configShiftEquiv N L z)
    (fun V => F V * Real.exp (-wilsonAction N L β V))
  simp only [configShiftEquiv_apply, wilsonAction_configShift] at key; exact key
/-! ## 2. Shifted Time-Reflection Across Hyperplane `x_0 = τ` -/
def timeShiftSite {L : ℕ} (τ : ZMod L) : LatticeSite L := Pi.single 0 τ
theorem timeShiftSite_zero {L : ℕ} : timeShiftSite (0 : ZMod L) = 0 := by
  funext μ; unfold timeShiftSite
  by_cases hμ : μ = 0 <;> [(subst hμ; simp only [Pi.single_eq_same, Pi.zero_apply]);
    simp only [Pi.single_eq_of_ne hμ, Pi.zero_apply]]
theorem timeShiftSite_add {L : ℕ} (τ σ : ZMod L) :
    timeShiftSite (τ + σ) = timeShiftSite τ + timeShiftSite σ := by
  funext μ; unfold timeShiftSite
  by_cases hμ : μ = 0 <;> [(subst hμ; simp only [Pi.add_apply, Pi.single_eq_same]);
    simp only [Pi.add_apply, Pi.single_eq_of_ne hμ, add_zero]]
/-- Finite-lattice reflection-positivity Cauchy–Schwarz inequality on `(ℤ / 2Mℤ)^4`. -/
theorem wilsonExpectation_rp_cauchy_schwarz (N M : ℕ) [NeZero M] (β : ℝ)
    (F G : LatticeConfig N (2 * M) → ℝ) (hF : Continuous F) (hG : Continuous G)
    (hf : SupportedOnPosHalf F) (hg : SupportedOnPosHalf G) :
    wilsonExpectation N (2 * M) β (fun U => F (siteReflectConfig U) * G U) ^ 2 ≤
      wilsonExpectation N (2 * M) β (fun U => F (siteReflectConfig U) * F U) *
        wilsonExpectation N (2 * M) β (fun U => G (siteReflectConfig U) * G U) := by
  let A := wilsonExpectation N (2 * M) β (fun U => F (siteReflectConfig U) * F U)
  let B := wilsonExpectation N (2 * M) β (fun U => F (siteReflectConfig U) * G U)
  let C := wilsonExpectation N (2 * M) β (fun U => G (siteReflectConfig U) * G U)
  have hSymm : wilsonExpectation N (2 * M) β (fun U => G (siteReflectConfig U) * F U) = B := by
    dsimp only [B]; unfold wilsonExpectation
    rw [wilsonIntegral_siteReflect_mul_eq N M β G F hG hF hg hf,
      wilsonIntegral_siteReflect_mul_eq N M β F G hF hG hf hg]
    congr 1; exact integral_congr_ae (Eventually.of_forall fun _ => by ring)
  have hQuad : ∀ t : ℝ, 0 ≤ A + 2 * B * t + C * t ^ 2 := fun t => by
    have h0 := wilsonExpectation_siteReflection_gram_nonneg N M β 2
      (fun a => if a = 0 then 1 else t) (fun a => if a = 0 then F else G)
      (fun a => by by_cases h : a = 0 <;> simp [h, hF, hG])
      (fun a => by by_cases h : a = 0 <;> simp [h, hf, hg])
    simp only [Fin.sum_univ_two] at h0; dsimp at h0; rw [hSymm] at h0
    exact h0.trans_eq (by dsimp only [A, B, C]; ring)
  have hC_nn : 0 ≤ C := wilsonExpectation_siteReflection_nonneg N M β G hG hg
  change B ^ 2 ≤ A * C
  by_cases hC : C = 0
  · by_cases hB : B = 0
    · rw [hB, hC]; norm_num
    · exfalso; have ht := hQuad (-(A + 1) / (2 * B))
      have hCancel : 2 * B * (-(A + 1) / (2 * B)) = -(A + 1) := mul_div_cancel₀ (-(A + 1)) (mul_ne_zero two_ne_zero hB)
      simp only [hC, hCancel, zero_mul, add_zero] at ht; linarith
  · have ht := mul_nonneg (lt_of_le_of_ne hC_nn (Ne.symm hC)).le (hQuad (-B / C))
    have hId : C * (A + 2 * B * (-B / C) + C * (-B / C) ^ 2) = A * C - B ^ 2 := by
      calc C * (A + 2 * B * (-B / C) + C * (-B / C) ^ 2)
          = A * C + 2 * B * (C * (-B / C)) + (C * (-B / C)) ^ 2 := by ring
        _ = A * C - B ^ 2 := by rw [mul_div_cancel₀ (-B) hC]; ring
    rw [hId] at ht; exact sub_nonneg.mp ht
theorem continuous_configShift {N L : ℕ} (z : LatticeSite L) :
    Continuous (configShift z : LatticeConfig N L → LatticeConfig N L) := by
  refine continuous_pi fun x => continuous_pi fun μ => ?_
  unfold configShift; exact (continuous_apply μ).comp (continuous_apply (x + z))
def timeShiftObs {N L : ℕ} (d : ZMod L) (F : LatticeConfig N L → ℝ) : LatticeConfig N L → ℝ := fun U => F (configShift (timeShiftSite d) U)
def subMeanObs {N L : ℕ} [NeZero L] (β : ℝ) (F : LatticeConfig N L → ℝ) : LatticeConfig N L → ℝ := fun U => F U - wilsonExpectation N L β F
def multiPointConnGram {N M : ℕ} [NeZero M] (β : ℝ) (F : LatticeConfig N (2 * M) → ℝ) (a b : ZMod (2 * M)) : ℝ :=
  wilsonExpectation N (2 * M) β (fun U => timeShiftObs a F (siteReflectConfig U) * timeShiftObs b F U) - wilsonExpectation N (2 * M) β F ^ 2
theorem timeShiftObs_zero {N L : ℕ} (F : LatticeConfig N L → ℝ) : timeShiftObs 0 F = F := by funext U; unfold timeShiftObs; rw [timeShiftSite_zero, configShift_zero]
theorem timeShiftObs_configShift_timeShift {N L : ℕ} (d c : ZMod L) (F : LatticeConfig N L → ℝ) (U : LatticeConfig N L) :
    timeShiftObs d F (configShift (timeShiftSite c) U) = timeShiftObs (d + c) F U := by unfold timeShiftObs; rw [configShift_configShift, ← timeShiftSite_add]
theorem continuous_timeShiftObs {N L : ℕ} (d : ZMod L) {F : LatticeConfig N L → ℝ} (hF : Continuous F) : Continuous (timeShiftObs d F) := hF.comp (continuous_configShift (timeShiftSite d))
theorem continuous_subMeanObs {N L : ℕ} [NeZero L] (β : ℝ) {F : LatticeConfig N L → ℝ} (hF : Continuous F) : Continuous (subMeanObs β F) := hF.sub continuous_const
private lemma continuous_siteReflectConfig_aux (N L : ℕ) : Continuous (siteReflectConfig (N := N) (L := L)) := by
  refine continuous_pi fun x => continuous_pi fun μ => ?_; unfold siteReflectConfig
  by_cases h : μ = 0 <;> [(simp only [if_pos h]; exact continuous_inv.comp ((continuous_apply 0).comp (continuous_apply _)));
    (simp only [if_neg h]; exact (continuous_apply μ).comp (continuous_apply _))]
/-! ## 2. Expectation Invariance, Exact Vacuum-Subtracted Factorization & Renormalization -/
theorem wilsonExpectation_timeShiftObs {N L : ℕ} [NeZero L] (β : ℝ) (F : LatticeConfig N L → ℝ) (b : ZMod L) :
    wilsonExpectation N L β (timeShiftObs b F) = wilsonExpectation N L β F := wilsonExpectation_configShift N L β (timeShiftSite b) F
theorem wilsonExpectation_timeShiftObs_siteReflect {N L : ℕ} [NeZero L] (β : ℝ) (F : LatticeConfig N L → ℝ) (a : ZMod L) :
    wilsonExpectation N L β (fun U => timeShiftObs a F (siteReflectConfig U)) = wilsonExpectation N L β F :=
  (wilsonExpectation_siteReflect N L β (timeShiftObs a F)).trans (wilsonExpectation_timeShiftObs β F a)
theorem multiPointConnGram_eq_subMean {M : ℕ} [NeZero M] (β : ℝ) {F : LatticeConfig 2 (2 * M) → ℝ} (hF : Continuous F) (a b : ZMod (2 * M)) :
    multiPointConnGram β F a b = wilsonExpectation 2 (2 * M) β
      (fun U => timeShiftObs a (subMeanObs β F) (siteReflectConfig U) * timeShiftObs b (subMeanObs β F) U) := by
  let J : C(LatticeConfig 2 (2*M), ℝ) := ⟨fun U => timeShiftObs a F (siteReflectConfig U),
    (continuous_timeShiftObs a hF).comp (continuous_siteReflectConfig_aux 2 (2*M))⟩
  let K : C(LatticeConfig 2 (2*M), ℝ) := ⟨timeShiftObs b F, continuous_timeShiftObs b hF⟩
  have ha : wilsonExpectation 2 (2*M) β J = wilsonExpectation 2 (2*M) β F :=
    wilsonExpectation_timeShiftObs_siteReflect β F a
  have hb : wilsonExpectation 2 (2*M) β K = wilsonExpectation 2 (2*M) β F :=
    wilsonExpectation_timeShiftObs β F b
  have he := fluct_cov 0 β J K
  rw [R35.Spokes.physical_entry, ha, hb, ← sq] at he
  unfold fluct at he
  simp only [ContinuousMap.sub_apply, ContinuousMap.smul_apply, ContinuousMap.one_apply,
    smul_eq_mul, mul_one, ha, hb] at he
  exact he.symm
theorem supportedOnPosHalf_subMeanObs {N M : ℕ} {G : LatticeConfig N (2 * M) → ℝ} (hG : SupportedOnPosHalf G) (μ : ℝ) :
    SupportedOnPosHalf (fun U => G U - μ) := fun U U' hEq => by dsimp only; rw [hG U U' hEq]
theorem supportedOnPosHalf_timeShift_subMeanObs {N M : ℕ} [NeZero M] (β : ℝ) {F : LatticeConfig N (2 * M) → ℝ} {a : ZMod (2 * M)}
    (ha : SupportedOnPosHalf (timeShiftObs a F)) : SupportedOnPosHalf (timeShiftObs a (subMeanObs β F)) := supportedOnPosHalf_subMeanObs ha (wilsonExpectation N (2 * M) β F)
theorem multiPointConnGram_diag_nonneg {M : ℕ} [NeZero M] (β : ℝ) {F : LatticeConfig 2 (2 * M) → ℝ} (hF : Continuous F) (a : ZMod (2 * M))
    (ha : SupportedOnPosHalf (timeShiftObs a F)) : 0 ≤ multiPointConnGram β F a a := by
  rw [multiPointConnGram_eq_subMean β hF a a]; exact wilsonExpectation_siteReflection_nonneg 2 M β (timeShiftObs a (subMeanObs β F))
    (continuous_timeShiftObs a (continuous_subMeanObs β hF)) (supportedOnPosHalf_timeShift_subMeanObs β ha)
theorem multiPointConnGram_cauchy_schwarz {M : ℕ} [NeZero M] (β : ℝ) {F : LatticeConfig 2 (2 * M) → ℝ} (hF : Continuous F) (a b : ZMod (2 * M))
    (ha : SupportedOnPosHalf (timeShiftObs a F)) (hb : SupportedOnPosHalf (timeShiftObs b F)) :
    multiPointConnGram β F a b ^ 2 ≤ multiPointConnGram β F a a * multiPointConnGram β F b b := by
  rw [multiPointConnGram_eq_subMean β hF a b, multiPointConnGram_eq_subMean β hF a a, multiPointConnGram_eq_subMean β hF b b]
  exact wilsonExpectation_rp_cauchy_schwarz 2 M β (timeShiftObs a (subMeanObs β F)) (timeShiftObs b (subMeanObs β F))
    (continuous_timeShiftObs a (continuous_subMeanObs β hF)) (continuous_timeShiftObs b (continuous_subMeanObs β hF))
    (supportedOnPosHalf_timeShift_subMeanObs β ha) (supportedOnPosHalf_timeShift_subMeanObs β hb)
theorem siteReflectSite_add_timeShiftSite {L : ℕ} (x : LatticeSite L) (c : ZMod L) :
    siteReflectSite (x + timeShiftSite c) = siteReflectSite x + timeShiftSite (-c) := by
  funext μ; unfold siteReflectSite timeShiftSite; by_cases hμ : μ = 0 <;>
    [(subst hμ; simp only [Function.update_self, Pi.add_apply, Pi.single_eq_same]; ring); simp only [Pi.add_apply, Function.update_of_ne hμ, Pi.single_eq_of_ne hμ, add_zero]]
theorem siteReflectConfig_configShift_timeShift {N L : ℕ} (c : ZMod L) (U : LatticeConfig N L) :
    siteReflectConfig (configShift (timeShiftSite (-c)) U) = configShift (timeShiftSite c) (siteReflectConfig U) := by
  funext x μ; dsimp only [siteReflectConfig, configShift]; by_cases hμ : μ = 0 <;>
    [simp only [if_pos hμ, latticeShift_add, siteReflectSite_add_timeShiftSite]; simp only [if_neg hμ, siteReflectSite_add_timeShiftSite]]
theorem multiPointConnGram_shift {N M : ℕ} [NeZero M] (β : ℝ) (F : LatticeConfig N (2 * M) → ℝ) (a b c : ZMod (2 * M)) :
    multiPointConnGram β F a b = multiPointConnGram β F (a + c) (b - c) := by
  unfold multiPointConnGram; refine congrArg (· - wilsonExpectation N (2 * M) β F ^ 2) ?_
  rw [← wilsonExpectation_configShift N (2 * M) β (timeShiftSite (-c)) (fun U => timeShiftObs a F (siteReflectConfig U) * timeShiftObs b F U)]
  refine congrArg (wilsonExpectation N (2 * M) β) (funext fun U => ?_)
  rw [siteReflectConfig_configShift_timeShift c U, timeShiftObs_configShift_timeShift a c F (siteReflectConfig U),
    timeShiftObs_configShift_timeShift b (-c) F U, ← sub_eq_add_neg]
theorem multiPointConnGram_eq_zero_add {N M : ℕ} [NeZero M] (β : ℝ) (F : LatticeConfig N (2 * M) → ℝ) (a b : ZMod (2 * M)) :
    multiPointConnGram β F a b = multiPointConnGram β F 0 (a + b) := by
  rw [multiPointConnGram_shift β F a b (-a), add_neg_cancel, show b - -a = a + b by ring]
private lemma cast_two_mul_zmod {L : ℕ} (a : ℕ) : ((2 * a : ℕ) : ZMod L) = (a : ZMod L) + (a : ZMod L) := by rw [two_mul, Nat.cast_add]
theorem multiPointConnGram_even_nonneg {M : ℕ} [NeZero M] (β : ℝ)
    {F : LatticeConfig 2 (2 * M) → ℝ} (hF : Continuous F) (a : ℕ) (ha : SupportedOnPosHalf (timeShiftObs (a : ZMod (2 * M)) F)) :
    0 ≤ multiPointConnGram β F 0 ((2 * a : ℕ) : ZMod (2 * M)) := by
  rw [cast_two_mul_zmod a, ← multiPointConnGram_eq_zero_add β F (a : ZMod (2 * M)) (a : ZMod (2 * M))]
  exact multiPointConnGram_diag_nonneg β hF (a : ZMod (2 * M)) ha
theorem multiPointConnGram_logConvex {M : ℕ} [NeZero M] (β : ℝ) {F : LatticeConfig 2 (2 * M) → ℝ} (hF : Continuous F) (a b : ℕ)
    (ha : SupportedOnPosHalf (timeShiftObs (a : ZMod (2 * M)) F)) (hb : SupportedOnPosHalf (timeShiftObs (b : ZMod (2 * M)) F)) :
    multiPointConnGram β F 0 ((a + b : ℕ) : ZMod (2 * M)) ^ 2 ≤
      multiPointConnGram β F 0 ((2 * a : ℕ) : ZMod (2 * M)) * multiPointConnGram β F 0 ((2 * b : ℕ) : ZMod (2 * M)) := by
  rw [Nat.cast_add a b, cast_two_mul_zmod a, cast_two_mul_zmod b, ← multiPointConnGram_eq_zero_add β F (a : ZMod (2 * M)) (b : ZMod (2 * M)),
    ← multiPointConnGram_eq_zero_add β F (a : ZMod (2 * M)) (a : ZMod (2 * M)), ← multiPointConnGram_eq_zero_add β F (b : ZMod (2 * M)) (b : ZMod (2 * M))]
  exact multiPointConnGram_cauchy_schwarz β hF (a : ZMod (2 * M)) (b : ZMod (2 * M)) ha hb
theorem multiPointConnGram_threePoint_logConvex {M : ℕ} [NeZero M] (β : ℝ) {F : LatticeConfig 2 (2 * M) → ℝ} (hF : Continuous F) (k s : ℕ)
    (hk0 : SupportedOnPosHalf (timeShiftObs ((k * s : ℕ) : ZMod (2 * M)) F))
    (hk2 : SupportedOnPosHalf (timeShiftObs (((k + 2) * s : ℕ) : ZMod (2 * M)) F)) :
    multiPointConnGram β F 0 ((2 * (k + 1) * s : ℕ) : ZMod (2 * M)) ^ 2 ≤
      multiPointConnGram β F 0 ((2 * k * s : ℕ) : ZMod (2 * M)) * multiPointConnGram β F 0 ((2 * (k + 2) * s : ℕ) : ZMod (2 * M)) := by
  have h := multiPointConnGram_logConvex β hF (k * s) ((k + 2) * s) hk0 hk2
  rwa [show k * s + (k + 2) * s = 2 * (k + 1) * s by ring,
    show 2 * (k * s) = 2 * k * s by ring, show 2 * ((k + 2) * s) = 2 * (k + 2) * s by ring] at h


section
variable {L : ℕ} [NeZero L]
local notation "Ω" => LatticeConfig 2 L

def move (b : ℕ) (F : C(Ω, ℝ)) : C(Ω, ℝ) :=
  ⟨timeShiftObs (b : ZMod L) F, continuous_timeShiftObs _ F.continuous⟩

def mirror (b : ℕ) (F : C(Ω, ℝ)) : C(Ω, ℝ) :=
  ⟨fun U => F (siteReflectConfig (configShift (timeShiftSite (b : ZMod L)) U)),
    F.continuous.comp ((continuous_siteReflectConfig_aux 2 L).comp
      (continuous_configShift (timeShiftSite (b : ZMod L))))⟩

omit [NeZero L] in
/-- Reflection shifts the temporal link base one layer earlier than
the spatial links at the same site. -/
theorem mirror_times {b : ℕ} {F : C(Ω, ℝ)} (hf : InTimes 0 (fun p => p < b) F) :
    InTimes 0 (fun p => p ≤ b) (mirror b F) := by
  intro X Y he
  let t := timeShiftSite (b : ZMod L)
  change F (siteReflectConfig (configShift t X)) = F (siteReflectConfig (configShift t Y))
  apply hf
  intro z p hp hz
  have hback (u : LatticeSite L) (q : ℕ) (hq : q ≤ b) (hu : u 0 = (q : ZMod L)) :
      configShift t X (siteReflectSite u) = configShift t Y (siteReflectSite u) := by
    refine he (siteReflectSite u + t) (b-q) (Nat.sub_le _ _) ?_
    simp only [Pi.add_apply, siteReflectSite_zero, t, timeShiftSite, Pi.single_eq_same,
      hu, Nat.cast_sub hq]
    ring
  funext μ
  by_cases hμ : μ = 0
  · subst μ
    have hnext : latticeShift z 0 0 = ((p+1 : ℕ) : ZMod L) := by
      simp only [latticeShift, Pi.add_apply, Pi.single_eq_same, hz, Nat.cast_add, Nat.cast_one]
    rw [siteReflectConfig_zero, siteReflectConfig_zero, hback (latticeShift z 0) (p+1) hp hnext]
  · rw [siteReflectConfig_of_ne _ _ hμ, siteReflectConfig_of_ne _ _ hμ, hback z p hp.le hz]

omit [NeZero L] in
theorem move_times (a : ℕ) {b : ℕ} {F : C(Ω, ℝ)} (hf : InTimes 0 (fun p => p < b) F) :
    InTimes 0 (fun p => a ≤ p ∧ p < a+b) (move a F) := by
  intro X Y he
  let t := timeShiftSite (a : ZMod L)
  change F (configShift t X) = F (configShift t Y)
  apply hf
  intro z p hp hz
  refine he (z+t) (a+p) ⟨by omega, by omega⟩ ?_
  simp only [Pi.add_apply, t, timeShiftSite, Pi.single_eq_same, hz, Nat.cast_add]
  exact add_comm _ _

theorem move_positive {M b : ℕ} [NeZero M] {F : C(LatticeConfig 2 (2*M), ℝ)}
    (hf : InTimes 0 (fun p => p < b) F) (a : ℕ) (ha : a+b ≤ M) :
    SupportedOnPosHalf (timeShiftObs (a : ZMod (2*M)) F) := by
  intro X Y he
  change move a F X = move a F Y
  apply move_times a hf
  intro z p hp hz
  have ht : p < M := hp.2.trans_le ha
  have hv : (z 0).val = p := by
    rw [hz, ZMod.val_natCast_of_lt (by omega : p < 2*M)]
  funext μ
  apply he
  rw [isNegLink]
  dsimp only
  rw [hv]
  by_cases hμ : μ = 0
  · rw [if_pos hμ, decide_eq_false_iff_not]
    omega
  · rw [if_neg hμ, decide_eq_false_iff_not]
    omega

end


variable {L : ℕ} [NeZero L]
local notation "Ω" => LatticeConfig 2 L

private theorem mirror_expect (β : ℝ) (b : ℕ) (G : Ω → ℝ) :
    wilsonExpectation 2 L β
      (fun U => G (siteReflectConfig (configShift (timeShiftSite (b : ZMod L)) U))) =
      wilsonExpectation 2 L β G :=
  (wilsonExpectation_configShift 2 L β (timeShiftSite (b : ZMod L))
    (fun V => G (siteReflectConfig V))).trans (wilsonExpectation_siteReflect 2 L β G)

theorem move_sigma (β : ℝ) (a : ℕ) (F : C(Ω, ℝ)) :
    sigmaW β (move a F) = sigmaW β F := by
  have he : wilsonExpectation 2 L β (move a F) = wilsonExpectation 2 L β F :=
    wilsonExpectation_timeShiftObs β F (a : ZMod L)
  unfold sigmaW fluct
  rw [he]
  exact congrArg Real.sqrt (wilsonExpectation_timeShiftObs β
    (fun U => (fluct β F U)^2) (a : ZMod L))

theorem mirror_sigma (β : ℝ) (b : ℕ) (F : C(Ω, ℝ)) :
    sigmaW β (mirror b F) = sigmaW β F := by
  have he : wilsonExpectation 2 L β (mirror b F) = wilsonExpectation 2 L β F :=
    mirror_expect β b F
  unfold sigmaW fluct
  rw [he]
  exact congrArg Real.sqrt (mirror_expect β b (fun U => (fluct β F U)^2))

theorem translated_cov {M : ℕ} [NeZero M] (β : ℝ) (b p : ℕ)
    (F : C(LatticeConfig 2 (2*M), ℝ)) :
    wilsonExpectation 2 (2*M) β (fun U => mirror b F U * move (p+b) F U) -
      wilsonExpectation 2 (2*M) β (mirror b F) * wilsonExpectation 2 (2*M) β (move (p+b) F) =
      multiPointConnGram β F 0 (p : ZMod (2*M)) := by
  have hm : wilsonExpectation 2 (2*M) β (mirror b F) = wilsonExpectation 2 (2*M) β F :=
    mirror_expect β b F
  have ht : wilsonExpectation 2 (2*M) β (move (p+b) F) = wilsonExpectation 2 (2*M) β F :=
    wilsonExpectation_timeShiftObs β F ((p+b : ℕ) : ZMod (2*M))
  rw [hm, ht, multiPointConnGram, timeShiftObs_zero, sq]
  have hs := wilsonExpectation_configShift 2 (2*M) β (timeShiftSite (b : ZMod (2*M)))
    (fun U => F (siteReflectConfig U) * timeShiftObs (p : ZMod (2*M)) F U)
  simp only [timeShiftObs_configShift_timeShift, ← Nat.cast_add] at hs
  exact congrArg (fun x : ℝ => x - wilsonExpectation 2 (2*M) β F *
    wilsonExpectation 2 (2*M) β F) hs


end R35.Block.Reflected
