import Vendor.Whole.Dec18.SethWilsonNotes.Seth.YMCentre.Reflection.ContinuumDischarge
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.YMCentre.LogConvexGap
/-! # Shifted Time-Slice Reflection Positivity & Log-Convexity (`YMCentre/Reflection/ShiftedLogConvex.lean`)
**Status:** `[UNREFEREED — solo-driver mode]` (`clay_complete = false`, `0` Clay seams `PROVED`).
Connects `YMCentre.Reflection` on `StatementsV3` to torus translation invariance, shifted hyperplane
reflection across `x_0 = τ`, 3-point time-slice log-convexity, `LogConvexGap.seq_ratio_le`, and `spatialWilsonDensity`. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
namespace YMCentre.Reflection
open StatementsV3 MeasureTheory Filter
/-! ## 1. Torus Translation Invariance of `StatementsV3.wilsonExpectation` -/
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
theorem siteReflectSite_timeShiftSite {L : ℕ} (τ : ZMod L) :
    siteReflectSite (timeShiftSite τ) = timeShiftSite (-τ) := by
  funext μ; unfold siteReflectSite timeShiftSite; by_cases hμ : μ = 0 <;>
    [(subst hμ; rw [Function.update_self, Pi.single_eq_same, Pi.single_eq_same]);
     rw [Function.update_of_ne hμ, Pi.single_eq_of_ne hμ, Pi.single_eq_of_ne hμ]]
def shiftedReflectConfig {N M : ℕ} (τ : ZMod (2 * M)) (U : LatticeConfig N (2 * M)) :
    LatticeConfig N (2 * M) :=
  configShift (timeShiftSite (-τ)) (siteReflectConfig (configShift (timeShiftSite τ) U))
theorem shiftedReflectConfig_configShift_neg {N M : ℕ} (τ : ZMod (2 * M))
    (U : LatticeConfig N (2 * M)) : shiftedReflectConfig τ (configShift (timeShiftSite (-τ)) U) =
      configShift (timeShiftSite (-τ)) (siteReflectConfig U) := by
  unfold shiftedReflectConfig; rw [configShift_configShift, ← timeShiftSite_add, add_neg_cancel, timeShiftSite_zero, configShift_zero]
theorem shiftedReflectConfig_involutive {N M : ℕ} (τ : ZMod (2 * M)) :
    Function.Involutive (@shiftedReflectConfig N M τ) := by
  intro U; unfold shiftedReflectConfig; rw [configShift_configShift, ← timeShiftSite_add, add_neg_cancel,
    timeShiftSite_zero, configShift_zero, siteReflectConfig_involutive, configShift_configShift,
    ← timeShiftSite_add, neg_add_cancel, timeShiftSite_zero, configShift_zero]
theorem wilsonExpectation_shiftedReflect_mul_eq (N M : ℕ) [NeZero M] (β : ℝ)
    (τ : ZMod (2 * M)) (F G : LatticeConfig N (2 * M) → ℝ) :
    wilsonExpectation N (2 * M) β (fun U => F (shiftedReflectConfig τ U) * G U) =
      wilsonExpectation N (2 * M) β (fun U => (F ∘ configShift (timeShiftSite (-τ))) (siteReflectConfig U) *
        (G ∘ configShift (timeShiftSite (-τ))) U) := by
  rw [← wilsonExpectation_configShift N (2 * M) β (timeShiftSite (-τ))
    (fun U => F (shiftedReflectConfig τ U) * G U)]
  congr 1; funext U; dsimp only [Function.comp_apply]; rw [shiftedReflectConfig_configShift_neg]
theorem wilsonExpectation_shiftedReflection_nonneg (N M : ℕ) [NeZero M] (β : ℝ) (τ : ZMod (2 * M))
    (F : LatticeConfig N (2 * M) → ℝ) (hCont : Continuous (F ∘ configShift (timeShiftSite (-τ))))
    (hPos : SupportedOnPosHalf (F ∘ configShift (timeShiftSite (-τ)))) :
    0 ≤ wilsonExpectation N (2 * M) β (fun U => F (shiftedReflectConfig τ U) * F U) := by
  rw [wilsonExpectation_shiftedReflect_mul_eq]
  exact wilsonExpectation_siteReflection_nonneg N M β (F ∘ configShift (timeShiftSite (-τ))) hCont hPos
theorem wilsonExpectation_shifted_rp_cauchy_schwarz (N M : ℕ) [NeZero M] (β : ℝ) (τ : ZMod (2 * M))
    (F G : LatticeConfig N (2 * M) → ℝ) (hF : Continuous (F ∘ configShift (timeShiftSite (-τ))))
    (hG : Continuous (G ∘ configShift (timeShiftSite (-τ))))
    (hf : SupportedOnPosHalf (F ∘ configShift (timeShiftSite (-τ))))
    (hg : SupportedOnPosHalf (G ∘ configShift (timeShiftSite (-τ)))) :
    wilsonExpectation N (2 * M) β (fun U => F (shiftedReflectConfig τ U) * G U) ^ 2 ≤
      wilsonExpectation N (2 * M) β (fun U => F (shiftedReflectConfig τ U) * F U) *
        wilsonExpectation N (2 * M) β (fun U => G (shiftedReflectConfig τ U) * G U) := by
  rw [wilsonExpectation_shiftedReflect_mul_eq, wilsonExpectation_shiftedReflect_mul_eq,
    wilsonExpectation_shiftedReflect_mul_eq]
  exact wilsonExpectation_rp_cauchy_schwarz N M β
    (F ∘ configShift (timeShiftSite (-τ))) (G ∘ configShift (timeShiftSite (-τ))) hF hG hf hg
/-! ## 3. Concrete Finite-Lattice Time-Slice Log-Convexity -/
structure IsTimeSliceObservable {N M : ℕ}
    (O : LatticeSite (2 * M) → LatticeConfig N (2 * M) → ℝ) : Prop where
  trans_covariant : ∀ y z U, O (y + z) U = O y (configShift z U)
  pos_continuous : ∀ t : ℕ, 1 ≤ t → t < M → Continuous (O (timeShiftSite (t : ZMod (2 * M))))
  pos_supported : ∀ t : ℕ, 1 ≤ t → t < M → SupportedOnPosHalf (O (timeShiftSite (t : ZMod (2 * M))))
  reflect_symm : ∀ t : ℕ, 1 ≤ t → t < M → ∀ U,
    O (timeShiftSite (-(t : ZMod (2 * M)))) (siteReflectConfig U) = O (timeShiftSite (t : ZMod (2 * M))) U
def sliceCorr {N M : ℕ} [NeZero M] (β : ℝ)
    (O : LatticeSite (2 * M) → LatticeConfig N (2 * M) → ℝ) (d : ZMod (2 * M)) : ℝ :=
  wilsonExpectation N (2 * M) β (fun U => O 0 U * O (timeShiftSite d) U)
private lemma cast_two_mul {L : ℕ} (a : ℕ) : ((2 * a : ℕ) : ZMod L) = (a : ZMod L) + (a : ZMod L) := by rw [two_mul, Nat.cast_add]
theorem sliceCorr_nat_add_eq_reflect {N M : ℕ} [NeZero M] (β : ℝ)
    {O : LatticeSite (2 * M) → LatticeConfig N (2 * M) → ℝ} (hO : IsTimeSliceObservable O)
    (a : ℕ) (ha1 : 1 ≤ a) (haM : a < M) (d : ZMod (2 * M)) :
    sliceCorr β O ((a : ZMod (2 * M)) + d) = wilsonExpectation N (2 * M) β
      (fun U => O (timeShiftSite (a : ZMod (2 * M))) (siteReflectConfig U) * O (timeShiftSite d) U) := by
  unfold sliceCorr; rw [← wilsonExpectation_configShift N (2 * M) β (timeShiftSite (-(a : ZMod (2 * M))))
    (fun U => O 0 U * O (timeShiftSite ((a : ZMod (2 * M)) + d)) U)]
  congr 1; funext U
  have h1 : O 0 (configShift (timeShiftSite (-(a : ZMod (2 * M)))) U) =
      O (timeShiftSite (a : ZMod (2 * M))) (siteReflectConfig U) := by
    have hr := hO.reflect_symm a ha1 haM (siteReflectConfig U)
    rw [← hO.trans_covariant 0 (timeShiftSite (-(a : ZMod (2 * M)))) U, zero_add]
    rwa [siteReflectConfig_involutive U] at hr
  have h2 : O (timeShiftSite ((a : ZMod (2 * M)) + d))
      (configShift (timeShiftSite (-(a : ZMod (2 * M)))) U) = O (timeShiftSite d) U := by
    rw [← hO.trans_covariant (timeShiftSite ((a : ZMod (2 * M)) + d)) (timeShiftSite (-(a : ZMod (2 * M)))) U,
      ← timeShiftSite_add, show (a : ZMod (2 * M)) + d + -(a : ZMod (2 * M)) = d by ring]
  rw [h1, h2]
theorem sliceCorr_even_nonneg {N M : ℕ} [NeZero M] (β : ℝ)
    {O : LatticeSite (2 * M) → LatticeConfig N (2 * M) → ℝ} (hO : IsTimeSliceObservable O)
    (a : ℕ) (ha1 : 1 ≤ a) (haM : a < M) : 0 ≤ sliceCorr β O ((2 * a : ℕ) : ZMod (2 * M)) := by
  rw [cast_two_mul, sliceCorr_nat_add_eq_reflect β hO a ha1 haM (a : ZMod (2 * M))]
  exact wilsonExpectation_siteReflection_nonneg N M β (O (timeShiftSite (a : ZMod (2 * M))))
    (hO.pos_continuous a ha1 haM) (hO.pos_supported a ha1 haM)
theorem sliceCorr_logConvex {N M : ℕ} [NeZero M] (β : ℝ)
    {O : LatticeSite (2 * M) → LatticeConfig N (2 * M) → ℝ} (hO : IsTimeSliceObservable O)
    (a b : ℕ) (ha1 : 1 ≤ a) (haM : a < M) (hb1 : 1 ≤ b) (hbM : b < M) :
    sliceCorr β O ((a + b : ℕ) : ZMod (2 * M)) ^ 2 ≤
      sliceCorr β O ((2 * a : ℕ) : ZMod (2 * M)) * sliceCorr β O ((2 * b : ℕ) : ZMod (2 * M)) := by
  rw [Nat.cast_add, cast_two_mul a, cast_two_mul b,
    sliceCorr_nat_add_eq_reflect β hO a ha1 haM (b : ZMod (2 * M)),
    sliceCorr_nat_add_eq_reflect β hO a ha1 haM (a : ZMod (2 * M)),
    sliceCorr_nat_add_eq_reflect β hO b hb1 hbM (b : ZMod (2 * M))]
  exact wilsonExpectation_rp_cauchy_schwarz N M β
    (O (timeShiftSite (a : ZMod (2 * M)))) (O (timeShiftSite (b : ZMod (2 * M))))
    (hO.pos_continuous a ha1 haM) (hO.pos_continuous b hb1 hbM)
    (hO.pos_supported a ha1 haM) (hO.pos_supported b hb1 hbM)
theorem wilson_slice_threePoint_logConvex {N M : ℕ} [NeZero M] (β : ℝ)
    {O : LatticeSite (2 * M) → LatticeConfig N (2 * M) → ℝ} (hO : IsTimeSliceObservable O)
    (k s : ℕ) (hs : 1 ≤ s) (hk1 : 1 ≤ k) (hkM : (k + 2) * s < M) :
    sliceCorr β O ((2 * (k + 1) * s : ℕ) : ZMod (2 * M)) ^ 2 ≤
      sliceCorr β O ((2 * k * s : ℕ) : ZMod (2 * M)) *
        sliceCorr β O ((2 * (k + 2) * s : ℕ) : ZMod (2 * M)) := by
  have ha1 : 1 ≤ k * s := le_trans (by omega : 1 ≤ 1 * 1) (Nat.mul_le_mul hk1 hs)
  have haM : k * s < M := lt_of_le_of_lt (Nat.mul_le_mul (by omega) le_rfl) hkM
  have hb1 : 1 ≤ (k + 2) * s := le_trans (by omega : 1 ≤ 1 * 1) (Nat.mul_le_mul (by omega) hs)
  have h := sliceCorr_logConvex β hO (k * s) ((k + 2) * s) ha1 haM hb1 hkM
  rwa [show k * s + (k + 2) * s = 2 * (k + 1) * s by ring, show 2 * (k * s) = 2 * k * s by ring,
    show 2 * ((k + 2) * s) = 2 * (k + 2) * s by ring] at h
theorem sliceCorr_ratio_le_of_tendsto {N : ℕ} (M_j s_j : ℕ → ℕ) [∀ j, NeZero (M_j j)] (β_j z_j : ℕ → ℝ)
    (O_j : (j : ℕ) → LatticeSite (2 * M_j j) → LatticeConfig N (2 * M_j j) → ℝ)
    (hO : ∀ j, IsTimeSliceObservable (O_j j)) (hz : ∀ j, 0 ≤ z_j j) (hs : ∀ j, 1 ≤ s_j j)
    (hFit : ∀ k : ℕ, ∀ᶠ j in atTop, (k + 3) * s_j j < M_j j) {C : ℕ → ℝ}
    (hLim : ∀ k : ℕ, Tendsto (fun j => z_j j * sliceCorr (β_j j) (O_j j) ((2 * (k + 1) * s_j j : ℕ) : ZMod (2 * M_j j))) atTop (nhds (C k)))
    {c K : ℝ} (hc : 0 < c) (hwin : ∀ s₀ : ℕ, ∃ s ≥ s₀, C s ^ 2 ≤ K * (c ^ 2) ^ s) : C 1 ≤ c * C 0 := by
  refine YMCentre.LogConvexGap.seq_ratio_le (fun k => ?_) (fun k => ?_) hc hwin
  · refine sub_nonpos.mp (le_of_tendsto ((tendsto_const_nhds (x := (0 : ℝ))).sub (hLim k))
      ((hFit k).mono fun j hj => sub_nonpos.mpr ?_))
    have h1 : 1 ≤ (k + 1) * s_j j := le_trans (by omega : 1 ≤ 1 * 1) (Nat.mul_le_mul (by omega) (hs j))
    have hM : (k + 1) * s_j j < M_j j := lt_of_le_of_lt (Nat.mul_le_mul (by omega) le_rfl) hj
    rw [← show 2 * ((k + 1) * s_j j) = 2 * (k + 1) * s_j j by ring]
    exact mul_nonneg (hz j) (sliceCorr_even_nonneg (β_j j) (hO j) ((k + 1) * s_j j) h1 hM)
  · refine sub_nonpos.mp (le_of_tendsto (((hLim (k + 1)).pow 2).sub ((hLim k).mul (hLim (k + 2))))
      ((hFit k).mono fun j hj => sub_nonpos.mpr ?_))
    have hLC := wilson_slice_threePoint_logConvex (β_j j) (hO j) (k + 1) (s_j j) (hs j) (by omega) hj
    have hk21 : k + 2 + 1 = k + 1 + 2 := rfl; rw [hk21]
    let A := sliceCorr (β_j j) (O_j j) ((2 * (k + 1) * s_j j : ℕ) : ZMod (2 * M_j j))
    let B := sliceCorr (β_j j) (O_j j) ((2 * (k + 1 + 1) * s_j j : ℕ) : ZMod (2 * M_j j))
    let D := sliceCorr (β_j j) (O_j j) ((2 * (k + 1 + 2) * s_j j : ℕ) : ZMod (2 * M_j j))
    calc (z_j j * B) ^ 2 = z_j j ^ 2 * B ^ 2 := by ring
      _ ≤ z_j j ^ 2 * (A * D) := mul_le_mul_of_nonneg_left hLC (sq_nonneg (z_j j))
      _ = (z_j j * A) * (z_j j * D) := by ring
/-! ## 4. Concrete Witness: Spatial Wilson Plaquette Density -/
def spatialWilsonDensity (N L : ℕ) (y : LatticeSite L) (U : LatticeConfig N L) : ℝ :=
  ∑ μ ∈ Finset.univ.filter (fun μ : Fin 4 => μ ≠ 0), ∑ ν ∈ Finset.univ.filter (fun ν : Fin 4 => μ < ν),
    (1 - (Matrix.trace (plaquetteHolonomy U y μ ν : Matrix (Fin N) (Fin N) ℂ)).re / (N : ℝ))
theorem isTimeSliceObservable_spatialWilsonDensity (N M : ℕ) [NeZero M] :
    IsTimeSliceObservable (spatialWilsonDensity N (2 * M)) where
  trans_covariant y z U := by
    unfold spatialWilsonDensity; refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => ?_
    rw [show plaquetteHolonomy U (y + z) μ ν = plaquetteHolonomy (configShift z U) y μ ν by
      simp only [plaquetteHolonomy, configShift, latticeShift, add_right_comm y _ z]]
  pos_continuous t _ _ := by
    unfold spatialWilsonDensity; refine continuous_finsetSum _ fun μ _ => continuous_finsetSum _ fun ν _ => ?_
    have hPlaq : Continuous (fun U : LatticeConfig N (2 * M) =>
        (plaquetteHolonomy U (timeShiftSite (t : ZMod (2 * M))) μ ν : Matrix (Fin N) (Fin N) ℂ)) :=
      continuous_subtype_val.comp (plaquetteHolonomy_continuous _ μ ν)
    exact continuous_const.sub ((Complex.continuous_re.comp hPlaq.matrix_trace).div_const (N : ℝ))
  pos_supported t _ htM U U' hEq := by
    set y : LatticeSite (2 * M) := timeShiftSite (t : ZMod (2 * M))
    have hy0 : (y 0).val = t := by
      dsimp only [y, timeShiftSite]; rw [Pi.single_eq_same]
      exact ZMod.val_natCast_of_lt (by omega : t < 2 * M)
    have hNonNeg : ∀ z : LatticeSite (2 * M), z 0 = y 0 → ∀ {ρ : Fin 4}, ρ ≠ 0 →
        isNegLink M (z, ρ) = false := fun z hz {ρ} hρ => by
      rw [isNegLink, if_neg hρ, decide_eq_false_iff_not]; dsimp only; rw [hz, hy0]; omega
    have hShift0 : ∀ {ρ : Fin 4}, ρ ≠ 0 → latticeShift y ρ 0 = y 0 := fun {ρ} hρ => by
      simp only [latticeShift, Pi.add_apply, Pi.single_eq_of_ne hρ.symm, add_zero]
    unfold spatialWilsonDensity; refine Finset.sum_congr rfl fun μ hμ => Finset.sum_congr rfl fun ν hν => ?_
    have hμ0 : μ ≠ 0 := (Finset.mem_filter.mp hμ).2
    have hν0 : ν ≠ 0 := fun h0 => by subst h0; exact Nat.not_lt_zero μ.val (Finset.mem_filter.mp hν).2
    have hPlaq : plaquetteHolonomy U y μ ν = plaquetteHolonomy U' y μ ν := by
      unfold plaquetteHolonomy
      rw [hEq y μ (hNonNeg y rfl hμ0), hEq (latticeShift y μ) ν (hNonNeg _ (hShift0 hμ0) hν0),
        hEq (latticeShift y ν) μ (hNonNeg _ (hShift0 hν0) hμ0), hEq y ν (hNonNeg y rfl hν0)]
    rw [hPlaq]
  reflect_symm t _ _ U := by
    unfold spatialWilsonDensity; refine Finset.sum_congr rfl fun μ hμ => Finset.sum_congr rfl fun ν hν => ?_
    have hμ0 : μ ≠ 0 := (Finset.mem_filter.mp hμ).2
    have hν0 : ν ≠ 0 := fun h0 => by subst h0; exact Nat.not_lt_zero μ.val (Finset.mem_filter.mp hν).2
    rw [plaquetteHolonomy_siteReflect_spatial U (timeShiftSite (-(t : ZMod (2 * M)))) hμ0 hν0,
      siteReflectSite_timeShiftSite, neg_neg]
end YMCentre.Reflection
end
