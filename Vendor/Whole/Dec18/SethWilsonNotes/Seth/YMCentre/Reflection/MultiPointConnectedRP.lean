import Vendor.Whole.Dec18.SethWilsonNotes.Seth.YMCentre.Reflection.ConnectedSliceRP
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.YMCentre.Reflection.EvenSchedulePackage
/-! # Multi-Point Vacuum-Subtracted Site-Reflection Gram & Log-Convexity (`MultiPointConnectedRP.lean`)
**Status:** `[AUTHOR: Antigravity — pending Claude 3-Lens review]` (`clay_complete = false`, `0` Clay seams `PROVED`).
Generalizes `ConnectedSliceRP.lean` from `t = 0` time-slice observables (`r = 1`, `reflect_symm`) to **arbitrary multi-point
positive-half state functionals** `F : LatticeConfig N (2 * M) → ℝ` (including `r`-point `latObs`/`actionObs` products with
temporal plaquettes at distinct positive times, matching `OSGapSchedule.ScheduleOneSidedRPDecay`): `multiPointConnGram_eq_subMean`
(`wE_lin4`), `multiPointConnGram_step_depend_on_sum` (sum-only `a + b` dependence), `multiPointConnGram_logConvex`,
`multiPointConnGram_ratio_le_of_tendsto` (`LogConvexGap.seq_ratio_le`, inspired by Alpöge's one-sided paradigm
`[SOURCE-READING ONLY — NOT KERNEL-VERIFIED]`), and `EvenContinuumSchwingerData` / `OSGapSchedule` bridges.
**Gate K1 / `C-8` scope note:** `StatementsV3` targets `N ≥ 2` (`SUN 1 = SU(1)` is subsingleton per `C-8`). Group-generic (the OS
argument applies to any compact group, `U(1)` included; not formalized for `U(1)`); `c < 1` window decay remains open (`O-GAP`). -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
namespace YMCentre.Reflection
open StatementsV3 MeasureTheory Filter
/-! ## 1. Shifted & Vacuum-Subtracted Multi-Point Functionals and Connected RP Gram -/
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
theorem multiPointConnGram_eq_subMean {N M : ℕ} [NeZero M] (β : ℝ) {F : LatticeConfig N (2 * M) → ℝ} (hF : Continuous F) (a b : ZMod (2 * M)) :
    multiPointConnGram β F a b = wilsonExpectation N (2 * M) β
      (fun U => timeShiftObs a (subMeanObs β F) (siteReflectConfig U) * timeShiftObs b (subMeanObs β F) U) := by
  let μ : ℝ := wilsonExpectation N (2 * M) β F; let A : LatticeConfig N (2 * M) → ℝ := fun U => timeShiftObs a F (siteReflectConfig U); let B := timeShiftObs b F
  have hA : Continuous A := (continuous_timeShiftObs a hF).comp (continuous_siteReflectConfig_aux N (2 * M)); have hB : Continuous B := continuous_timeShiftObs b hF
  have hLin := YMSpec.V3Content.wE_lin4 (N := N) (L := 2 * M) β 1 (-μ) (-μ) (μ ^ 2) (fun U => A U * B U) A B (hA.mul hB) hA hB
  have hExpand : (fun U : LatticeConfig N (2 * M) => timeShiftObs a (subMeanObs β F) (siteReflectConfig U) * timeShiftObs b (subMeanObs β F) U) =
      fun U => 1 * (A U * B U) + (-μ) * A U + (-μ) * B U + μ ^ 2 := by funext U; dsimp only [timeShiftObs, subMeanObs, A, B, μ]; ring
  rw [hExpand, hLin]; dsimp only [A, B]
  rw [wilsonExpectation_timeShiftObs_siteReflect β F a, wilsonExpectation_timeShiftObs β F b]; unfold multiPointConnGram; dsimp only [μ]; ring
theorem multiPointConnGram_renorm {N M : ℕ} [NeZero M] (β z c : ℝ) {F : LatticeConfig N (2 * M) → ℝ} (hF : Continuous F) (a b : ZMod (2 * M)) :
    multiPointConnGram β (fun U => z * (F U - c)) a b = z ^ 2 * multiPointConnGram β F a b := by
  let F' : LatticeConfig N (2 * M) → ℝ := fun U => z * (F U - c); let A : LatticeConfig N (2 * M) → ℝ := fun U => timeShiftObs a F (siteReflectConfig U); let B := timeShiftObs b F
  have hA : Continuous A := (continuous_timeShiftObs a hF).comp (continuous_siteReflectConfig_aux N (2 * M))
  have hR := YMSpec.V3Content.renorm_connected (N := N) (L := 2 * M) β z c A B hA (continuous_timeShiftObs b hF)
  have hA' : wilsonExpectation N (2 * M) β (fun U => z * (A U - c)) = wilsonExpectation N (2 * M) β F' := wilsonExpectation_timeShiftObs_siteReflect β F' a
  have hB' : wilsonExpectation N (2 * M) β (fun U => z * (B U - c)) = wilsonExpectation N (2 * M) β F' := wilsonExpectation_timeShiftObs β F' b
  rw [hA', hB'] at hR; dsimp only [A, B] at hR
  rw [wilsonExpectation_timeShiftObs_siteReflect β F a, wilsonExpectation_timeShiftObs β F b, ← sq, ← sq] at hR; exact hR
/-! ## 3. Nonnegativity, Symmetry, Cauchy–Schwarz, Sum-Dependence & Log-Convexity -/
theorem supportedOnPosHalf_subMeanObs {N M : ℕ} {G : LatticeConfig N (2 * M) → ℝ} (hG : SupportedOnPosHalf G) (μ : ℝ) :
    SupportedOnPosHalf (fun U => G U - μ) := fun U U' hEq => by dsimp only; rw [hG U U' hEq]
theorem supportedOnPosHalf_timeShift_subMeanObs {N M : ℕ} [NeZero M] (β : ℝ) {F : LatticeConfig N (2 * M) → ℝ} {a : ZMod (2 * M)}
    (ha : SupportedOnPosHalf (timeShiftObs a F)) : SupportedOnPosHalf (timeShiftObs a (subMeanObs β F)) := supportedOnPosHalf_subMeanObs ha (wilsonExpectation N (2 * M) β F)
theorem multiPointConnGram_diag_nonneg {N M : ℕ} [NeZero M] (β : ℝ) {F : LatticeConfig N (2 * M) → ℝ} (hF : Continuous F) (a : ZMod (2 * M))
    (ha : SupportedOnPosHalf (timeShiftObs a F)) : 0 ≤ multiPointConnGram β F a a := by
  rw [multiPointConnGram_eq_subMean β hF a a]; exact wilsonExpectation_siteReflection_nonneg N M β (timeShiftObs a (subMeanObs β F))
    (continuous_timeShiftObs a (continuous_subMeanObs β hF)) (supportedOnPosHalf_timeShift_subMeanObs β ha)
theorem multiPointConnGram_symm {N M : ℕ} [NeZero M] (β : ℝ) (F : LatticeConfig N (2 * M) → ℝ) (a b : ZMod (2 * M)) :
    multiPointConnGram β F a b = multiPointConnGram β F b a := by
  unfold multiPointConnGram; refine congrArg (· - wilsonExpectation N (2 * M) β F ^ 2) ?_
  rw [← wilsonExpectation_siteReflect N (2 * M) β (fun U => timeShiftObs b F (siteReflectConfig U) * timeShiftObs a F U)]
  exact congrArg (wilsonExpectation N (2 * M) β) (funext fun U => by rw [siteReflectConfig_involutive U, mul_comm])
theorem multiPointConnGram_cauchy_schwarz {N M : ℕ} [NeZero M] (β : ℝ) {F : LatticeConfig N (2 * M) → ℝ} (hF : Continuous F) (a b : ZMod (2 * M))
    (ha : SupportedOnPosHalf (timeShiftObs a F)) (hb : SupportedOnPosHalf (timeShiftObs b F)) :
    multiPointConnGram β F a b ^ 2 ≤ multiPointConnGram β F a a * multiPointConnGram β F b b := by
  rw [multiPointConnGram_eq_subMean β hF a b, multiPointConnGram_eq_subMean β hF a a, multiPointConnGram_eq_subMean β hF b b]
  exact wilsonExpectation_rp_cauchy_schwarz N M β (timeShiftObs a (subMeanObs β F)) (timeShiftObs b (subMeanObs β F))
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
theorem multiPointConnGram_step_depend_on_sum {N M : ℕ} [NeZero M] (β : ℝ)
    (F : LatticeConfig N (2 * M) → ℝ) {a₁ b₁ a₂ b₂ : ZMod (2 * M)} (hSum : a₁ + b₁ = a₂ + b₂) :
    multiPointConnGram β F a₁ b₁ = multiPointConnGram β F a₂ b₂ := by
  rw [multiPointConnGram_eq_zero_add β F a₁ b₁, multiPointConnGram_eq_zero_add β F a₂ b₂, hSum]
private lemma cast_two_mul_zmod {L : ℕ} (a : ℕ) : ((2 * a : ℕ) : ZMod L) = (a : ZMod L) + (a : ZMod L) := by rw [two_mul, Nat.cast_add]
theorem multiPointConnGram_even_nonneg {N M : ℕ} [NeZero M] (β : ℝ)
    {F : LatticeConfig N (2 * M) → ℝ} (hF : Continuous F) (a : ℕ) (ha : SupportedOnPosHalf (timeShiftObs (a : ZMod (2 * M)) F)) :
    0 ≤ multiPointConnGram β F 0 ((2 * a : ℕ) : ZMod (2 * M)) := by
  rw [cast_two_mul_zmod a, ← multiPointConnGram_eq_zero_add β F (a : ZMod (2 * M)) (a : ZMod (2 * M))]
  exact multiPointConnGram_diag_nonneg β hF (a : ZMod (2 * M)) ha
theorem multiPointConnGram_logConvex {N M : ℕ} [NeZero M] (β : ℝ) {F : LatticeConfig N (2 * M) → ℝ} (hF : Continuous F) (a b : ℕ)
    (ha : SupportedOnPosHalf (timeShiftObs (a : ZMod (2 * M)) F)) (hb : SupportedOnPosHalf (timeShiftObs (b : ZMod (2 * M)) F)) :
    multiPointConnGram β F 0 ((a + b : ℕ) : ZMod (2 * M)) ^ 2 ≤
      multiPointConnGram β F 0 ((2 * a : ℕ) : ZMod (2 * M)) * multiPointConnGram β F 0 ((2 * b : ℕ) : ZMod (2 * M)) := by
  rw [Nat.cast_add a b, cast_two_mul_zmod a, cast_two_mul_zmod b, ← multiPointConnGram_eq_zero_add β F (a : ZMod (2 * M)) (b : ZMod (2 * M)),
    ← multiPointConnGram_eq_zero_add β F (a : ZMod (2 * M)) (a : ZMod (2 * M)), ← multiPointConnGram_eq_zero_add β F (b : ZMod (2 * M)) (b : ZMod (2 * M))]
  exact multiPointConnGram_cauchy_schwarz β hF (a : ZMod (2 * M)) (b : ZMod (2 * M)) ha hb
theorem multiPointConnGram_threePoint_logConvex {N M : ℕ} [NeZero M] (β : ℝ) {F : LatticeConfig N (2 * M) → ℝ} (hF : Continuous F) (k s : ℕ)
    (hk0 : SupportedOnPosHalf (timeShiftObs ((k * s : ℕ) : ZMod (2 * M)) F))
    (hk2 : SupportedOnPosHalf (timeShiftObs (((k + 2) * s : ℕ) : ZMod (2 * M)) F)) :
    multiPointConnGram β F 0 ((2 * (k + 1) * s : ℕ) : ZMod (2 * M)) ^ 2 ≤
      multiPointConnGram β F 0 ((2 * k * s : ℕ) : ZMod (2 * M)) * multiPointConnGram β F 0 ((2 * (k + 2) * s : ℕ) : ZMod (2 * M)) := by
  have h := multiPointConnGram_logConvex β hF (k * s) ((k + 2) * s) hk0 hk2
  rwa [show k * s + (k + 2) * s = 2 * (k + 1) * s by ring,
    show 2 * (k * s) = 2 * k * s by ring, show 2 * ((k + 2) * s) = 2 * (k + 2) * s by ring] at h
theorem multiPointConnGram_ratio_le_of_tendsto {N : ℕ} (M_j s_j : ℕ → ℕ) [∀ j, NeZero (M_j j)] (β_j z_j : ℕ → ℝ)
    (F_j : (j : ℕ) → LatticeConfig N (2 * M_j j) → ℝ) (hF : ∀ j, Continuous (F_j j)) (hz : ∀ j, 0 ≤ z_j j)
    (hPos : ∀ m : ℕ, ∀ᶠ j in atTop, SupportedOnPosHalf (timeShiftObs ((m * s_j j : ℕ) : ZMod (2 * M_j j)) (F_j j))) {C : ℕ → ℝ}
    (hLim : ∀ k : ℕ, Tendsto (fun j => z_j j * multiPointConnGram (β_j j) (F_j j) 0 ((2 * k * s_j j : ℕ) : ZMod (2 * M_j j))) atTop (nhds (C k)))
    {c K : ℝ} (hc : 0 < c) (hwin : ∀ s₀ : ℕ, ∃ s ≥ s₀, C s ^ 2 ≤ K * (c ^ 2) ^ s) : C 1 ≤ c * C 0 := by
  refine YMCentre.LogConvexGap.seq_ratio_le (fun k => ?_) (fun k => ?_) hc hwin
  · refine sub_nonpos.mp (le_of_tendsto ((tendsto_const_nhds (x := (0 : ℝ))).sub (hLim k)) ((hPos k).mono fun j hj => sub_nonpos.mpr ?_))
    rw [← show 2 * (k * s_j j) = 2 * k * s_j j by ring]; exact mul_nonneg (hz j) (multiPointConnGram_even_nonneg (β_j j) (hF j) (k * s_j j) hj)
  · refine sub_nonpos.mp (le_of_tendsto (((hLim (k + 1)).pow 2).sub ((hLim k).mul (hLim (k + 2))))
      (((hPos k).and (hPos (k + 2))).mono fun j ⟨hjk0, hjk2⟩ => sub_nonpos.mpr ?_))
    have hLC := multiPointConnGram_threePoint_logConvex (β_j j) (hF j) k (s_j j) hjk0 hjk2
    let A := multiPointConnGram (β_j j) (F_j j) 0 ((2 * k * s_j j : ℕ) : ZMod (2 * M_j j)); let B := multiPointConnGram (β_j j) (F_j j) 0 ((2 * (k + 1) * s_j j : ℕ) : ZMod (2 * M_j j))
    let D := multiPointConnGram (β_j j) (F_j j) 0 ((2 * (k + 2) * s_j j : ℕ) : ZMod (2 * M_j j))
    calc (z_j j * B) ^ 2 = z_j j ^ 2 * B ^ 2 := by ring
      _ ≤ z_j j ^ 2 * (A * D) := mul_le_mul_of_nonneg_left hLC (sq_nonneg (z_j j))
      _ = (z_j j * A) * (z_j j * D) := by ring
/-! ## 4. Time-Slice Specialization & Multi-Point `OSGapSchedule` Bridge -/
theorem multiPointConnGram_timeSlice_eq_connSliceCorr {N M : ℕ} [NeZero M] (β : ℝ)
    {O : LatticeSite (2 * M) → LatticeConfig N (2 * M) → ℝ} (hO : IsTimeSliceObservable O)
    (a : ℕ) (ha1 : 1 ≤ a) (haM : a < M) (b : ZMod (2 * M)) :
    multiPointConnGram β (O 0) 0 ((a : ZMod (2 * M)) + b) = connSliceCorr β O ((a : ZMod (2 * M)) + b) := by
  rw [← multiPointConnGram_eq_zero_add β (O 0) (a : ZMod (2 * M)) b, connSliceCorr_eq_sliceCorr_sub_sq,
    sliceCorr_nat_add_eq_reflect β hO a ha1 haM b]; unfold multiPointConnGram
  refine congrArg (· - wilsonExpectation N (2 * M) β (O 0) ^ 2) (congrArg (wilsonExpectation N (2 * M) β) (funext fun U => ?_))
  unfold timeShiftObs; rw [← hO.trans_covariant 0 (timeShiftSite (a : ZMod (2 * M))) (siteReflectConfig U),
    ← hO.trans_covariant 0 (timeShiftSite b) U, zero_add, zero_add]
def multiPointLatObs {N L : ℕ} {Obs : Type} (latObsSite : Obs → LatticeSite L → LatticeConfig N L → ℝ)
    {r : ℕ} (ops : Fin r → Obs) (ys : Fin r → LatticeSite L) : LatticeConfig N L → ℝ := fun U => ∏ i : Fin r, latObsSite (ops i) (ys i) U
theorem continuous_multiPointLatObs {N L : ℕ} {Obs : Type} {latObsSite : Obs → LatticeSite L → LatticeConfig N L → ℝ}
    {r : ℕ} {ops : Fin r → Obs} {ys : Fin r → LatticeSite L} (hCont : ∀ i, Continuous (latObsSite (ops i) (ys i))) :
    Continuous (multiPointLatObs latObsSite ops ys) := continuous_finsetProd Finset.univ fun i _ => hCont i
theorem multiPointLatObs_timeShift_supportedOnPosHalf {N M : ℕ} {Obs : Type}
    (latObsSite : Obs → LatticeSite (2 * M) → LatticeConfig N (2 * M) → ℝ) (R_op : Obs → ℕ)
    {r : ℕ} (ops : Fin r → Obs) (ys : Fin r → LatticeSite (2 * M)) (a : ℕ)
    (hCov : ∀ i y z U, latObsSite (ops i) (y + z) U = latObsSite (ops i) y (configShift z U))
    (hLocal : ∀ i y U U', (∀ z μ, WithinLatticeStencil (R_op (ops i)) y z → U z μ = U' z μ) → latObsSite (ops i) y U = latObsSite (ops i) y U')
    (hWin : ∀ i : Fin r, R_op (ops i) + 1 ≤ (ys i 0).val + a ∧ (ys i 0).val + a + R_op (ops i) < M) :
    SupportedOnPosHalf (timeShiftObs (a : ZMod (2 * M)) (multiPointLatObs latObsSite ops ys)) := by
  intro U U' hEq; unfold timeShiftObs multiPointLatObs; refine Finset.prod_congr rfl fun i _ => ?_
  rw [← hCov i (ys i) (timeShiftSite (a : ZMod (2 * M))) U, ← hCov i (ys i) (timeShiftSite (a : ZMod (2 * M))) U']
  refine hLocal i _ U U' fun z μ ⟨δ, hδ, hz⟩ => hEq z μ ?_; subst hz
  have ⟨hLo, hHi⟩ := hWin i; have : NeZero (2 * M) := ⟨by omega⟩; have hδ0 := abs_le.mp (hδ 0)
  let q : ℕ := (((ys i 0).val : ℤ) + (a : ℤ) + δ 0).toNat; have : 0 < q ∧ q < M := by omega
  have hq_cast : (q : ℤ) = ((ys i 0).val : ℤ) + (a : ℤ) + δ 0 := Int.toNat_of_nonneg (by omega)
  have hy_cast : ((ys i 0).val : ZMod (2 * M)) = ys i 0 := ZMod.val_injective (2 * M) (ZMod.val_natCast_of_lt (ZMod.val_lt (ys i 0)))
  have hz0 : (ys i + timeShiftSite (a : ZMod (2 * M)) + fun ν => (δ ν : ZMod (2 * M))) 0 = (q : ZMod (2 * M)) := by
    simp only [Pi.add_apply, timeShiftSite, Pi.single_eq_same]
    rw [← hy_cast, ← Int.cast_natCast (ys i 0).val, ← Int.cast_natCast a, ← Int.cast_add, ← Int.cast_add, ← hq_cast, Int.cast_natCast]
  have hval : ((ys i + timeShiftSite (a : ZMod (2 * M)) + fun ν => (δ ν : ZMod (2 * M))) 0).val = q := by rw [hz0, ZMod.val_natCast_of_lt (by omega : q < 2 * M)]
  rw [isNegLink]; dsimp only; rw [hval]
  by_cases hμ : μ = 0 <;> [rw [if_pos hμ, decide_eq_false_iff_not]; rw [if_neg hμ, decide_eq_false_iff_not]] <;> omega
private lemma int_floor_add_nat (u : ℝ) (m : ℕ) : Int.floor (u + (m : ℝ)) = Int.floor u + (m : ℤ) := by
  set n : ℤ := Int.floor u; have hn_le : (n : ℝ) ≤ u := Int.le_floor.mp (le_rfl : n ≤ Int.floor u)
  have hn_lt : u < ((n + 1 : ℤ) : ℝ) := Int.floor_lt.mp (by omega : Int.floor u < n + 1)
  have h1 := Int.le_floor.mpr (by push_cast; linarith : ((n + (m : ℤ) : ℤ) : ℝ) ≤ u + (m : ℝ))
  have h2 := Int.floor_lt.mpr (by push_cast at hn_lt ⊢; linarith : u + (m : ℝ) < ((n + (m : ℤ) + 1 : ℤ) : ℝ)); omega
theorem continuumToLattice_add_timePoint_natMul (L : ℕ) {a : ℝ} (ha : 0 < a) (x : Spacetime4D) (m : ℕ) :
    continuumToLattice L a (x + euclideanTimePoint ((m : ℝ) * a)) = continuumToLattice L a x + timeShiftSite (m : ZMod L) := by
  funext μ; unfold continuumToLattice euclideanTimePoint timeShiftSite; by_cases hμ : μ = 0 <;>
    [(subst hμ; simp only [Pi.add_apply, Pi.single_eq_same]; rw [show (x 0 + (m : ℝ) * a) / a = x 0 / a + (m : ℝ) by
      rw [add_div, mul_div_assoc, div_self ha.ne', mul_one], int_floor_add_nat, Int.cast_add, Int.cast_natCast]);
     simp only [Pi.add_apply, Pi.single_eq_of_ne hμ, add_zero]]
abbrev EvenContinuumSchwingerData.stageStateObs {N : ℕ} (E : EvenContinuumSchwingerData N) (k : ℕ)
    {r : ℕ} (ops : Fin r → E.Obs) (xs : Fin r → Spacetime4D) : LatticeConfig N (2 * E.M_k k) → ℝ :=
  multiPointLatObs (E.latObs k) ops (fun i => continuumToLattice (2 * E.M_k k) (E.a_k k) (xs i))
theorem EvenContinuumSchwingerData.latGram_sub_latOne_sq_eq {N : ℕ}
    (E : EvenContinuumSchwingerData N) (hN : IsNonAbelianSUN N) (k : ℕ) {r : ℕ} (ops : Fin r → E.Obs) (xs : Fin r → Spacetime4D) (m : ℕ) :
    let os := E.toContinuumSchwingerData.toEuclideanOSPackage hN; let L := 2 * E.M_k k; let t := (m : ℝ) * E.a_k k
    let W := @wilsonExpectation N L ⟨(even_pos (E.M_pos k)).ne'⟩ (E.β_k k)
    (YMCentre.OSGapSchedule.latGram os k ops xs t - YMCentre.OSGapSchedule.latOne os k ops xs ^ 2) -
      @multiPointConnGram N (E.M_k k) ⟨(E.M_pos k).ne'⟩ (E.β_k k) (E.stageStateObs k ops xs) 0 (m : ZMod L) =
    W (fun U => (∏ i : Fin r, E.latObs k (E.obsReflect (ops i)) (continuumToLattice L (E.a_k k) (timeReflect (xs i))) U) *
      (∏ j : Fin r, E.latObs k (ops j) (continuumToLattice L (E.a_k k) (xs j + euclideanTimePoint t)) U)) -
    W (fun U => (∏ i : Fin r, E.latObs k (ops i) (continuumToLattice L (E.a_k k) (xs i)) (siteReflectConfig U)) *
      (∏ j : Fin r, E.latObs k (ops j) (continuumToLattice L (E.a_k k) (xs j + euclideanTimePoint t)) U)) := by
  dsimp only; have : NeZero (E.M_k k) := ⟨(E.M_pos k).ne'⟩; let L := 2 * E.M_k k; let t := (m : ℝ) * E.a_k k
  let os := E.toContinuumSchwingerData.toEuclideanOSPackage hN; let F := E.stageStateObs k ops xs
  have hGram : YMCentre.OSGapSchedule.latGram os k ops xs t = wilsonExpectation N L (E.β_k k) (fun U =>
      (∏ i : Fin r, E.latObs k (E.obsReflect (ops i)) (continuumToLattice L (E.a_k k) (timeReflect (xs i))) U) *
      (∏ j : Fin r, E.latObs k (ops j) (continuumToLattice L (E.a_k k) (xs j + euclideanTimePoint t)) U)) :=
    congrArg (wilsonExpectation N L (E.β_k k)) (funext fun U => by
      change (∏ i : Fin (r + r), E.latObs k (Fin.append (E.obsReflect ∘ ops) ops i)
        (continuumToLattice L (E.a_k k) (Fin.append (timeReflect ∘ xs) (fun j => xs j + euclideanTimePoint t) i)) U) = _
      simp only [Fin.prod_univ_add, Fin.append_left, Fin.append_right, Function.comp_apply])
  have hShift : ∀ U : LatticeConfig N L, timeShiftObs (m : ZMod L) F U =
      ∏ j : Fin r, E.latObs k (ops j) (continuumToLattice L (E.a_k k) (xs j + euclideanTimePoint t)) U :=
    fun U => by
      dsimp only [timeShiftObs, F, EvenContinuumSchwingerData.stageStateObs, multiPointLatObs, t]
      exact Finset.prod_congr rfl fun j _ => by rw [continuumToLattice_add_timePoint_natMul L (E.a_pos k) (xs j) m, E.latObs_trans_covariant]
  have hSite : wilsonExpectation N L (E.β_k k) (fun U => timeShiftObs 0 F (siteReflectConfig U) * timeShiftObs (m : ZMod L) F U) =
      wilsonExpectation N L (E.β_k k) (fun U => (∏ i : Fin r, E.latObs k (ops i) (continuumToLattice L (E.a_k k) (xs i)) (siteReflectConfig U)) *
        (∏ j : Fin r, E.latObs k (ops j) (continuumToLattice L (E.a_k k) (xs j + euclideanTimePoint t)) U)) :=
    congrArg (wilsonExpectation N L (E.β_k k)) (funext fun U => by rw [timeShiftObs_zero F, hShift U]; rfl)
  have hOne : YMCentre.OSGapSchedule.latOne os k ops xs = wilsonExpectation N L (E.β_k k) F := rfl
  change (YMCentre.OSGapSchedule.latGram os k ops xs t - YMCentre.OSGapSchedule.latOne os k ops xs ^ 2) - multiPointConnGram (E.β_k k) F 0 (m : ZMod L) = _
  unfold multiPointConnGram; rw [hGram, hOne, hSite]; ring
theorem EvenContinuumSchwingerData.eventually_timeShift_multiPoint_supportedOnPosHalf {N : ℕ}
    (E : EvenContinuumSchwingerData N) {r : ℕ} (ops : Fin r → E.Obs) (xs : Fin r → Spacetime4D)
    (hPos : ∀ i : Fin r, 0 < xs i 0) (m_k : ℕ → ℕ) {T : ℝ} (hT : ∀ᶠ k in atTop, (m_k k : ℝ) * E.a_k k ≤ T) :
    ∀ᶠ k in atTop, SupportedOnPosHalf (timeShiftObs ((m_k k : ℕ) : ZMod (2 * E.M_k k)) (E.stageStateObs k ops xs)) := by
  have hFactor : ∀ i : Fin r, ∀ᶠ k in atTop, SupportedOnPosHalf (E.latObs k (ops i)
      (continuumToLattice (2 * E.M_k k) (E.a_k k) (xs i + euclideanTimePoint ((m_k k : ℝ) * E.a_k k)))) := fun i => by
    have hLo := ((E.stencil_phys_zero (ops i)).add E.a_tendsto_zero).eventually (gt_mem_nhds (by linarith [hPos i] : (0 : ℝ) + 0 < xs i 0))
    have hR := (E.stencil_phys_zero (ops i)).eventually (gt_mem_nhds zero_lt_one)
    have hV := E.phys_vol_tendsto_top.eventually (eventually_gt_atTop (2 * (xs i 0 + max T 0 + 1)))
    refine (hT.and (hLo.and (hR.and hV))).mono fun k ⟨hkT, hkLo, hkR, hkV⟩ => ?_; have : NeZero (E.M_k k) := ⟨(E.M_pos k).ne'⟩
    have hm_nn : 0 ≤ (m_k k : ℝ) * E.a_k k := mul_nonneg (Nat.cast_nonneg _) (E.a_pos k).le
    have hx0 : (xs i + euclideanTimePoint ((m_k k : ℝ) * E.a_k k)) 0 = xs i 0 + (m_k k : ℝ) * E.a_k k := by simp only [Pi.add_apply, euclideanTimePoint, Pi.single_eq_same]
    have hLM : ((2 * E.M_k k : ℕ) : ℝ) * E.a_k k = 2 * ((E.M_k k : ℝ) * E.a_k k) := by push_cast; ring
    exact latObs_supportedOnPosHalf_of_bounds (ops i) (E.stencilRadius k (ops i)) (E.a_k k) (E.a_pos k)
      (xs i + euclideanTimePoint ((m_k k : ℝ) * E.a_k k)) (E.latObs k) (E.latObs_local k (ops i))
      (by rw [hx0, add_one_mul]; linarith [hkLo, hm_nn]) (by rw [hx0]; linarith [hkR, hkV, hLM, hkT, le_max_left T 0])
  refine (eventually_all.mpr hFactor).mono fun k hk U U' hEq => ?_
  dsimp only [timeShiftObs, EvenContinuumSchwingerData.stageStateObs, multiPointLatObs]; refine Finset.prod_congr rfl fun i _ => ?_
  have hShift : E.latObs k (ops i) (continuumToLattice (2 * E.M_k k) (E.a_k k) (xs i + euclideanTimePoint ((m_k k : ℝ) * E.a_k k))) =
      fun V => E.latObs k (ops i) (continuumToLattice (2 * E.M_k k) (E.a_k k) (xs i)) (configShift (timeShiftSite ((m_k k : ℕ) : ZMod (2 * E.M_k k))) V) := by
    funext V; rw [continuumToLattice_add_timePoint_natMul (2 * E.M_k k) (E.a_pos k) (xs i) (m_k k), E.latObs_trans_covariant]
  have hi := hk i; rw [hShift] at hi; exact hi U U' hEq
end YMCentre.Reflection
end
