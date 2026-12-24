import Vendor.Whole.Dec18.SethWilsonNotes.Seth.YMCentre.Reflection.ShiftedLogConvex
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.YMSpec.V3Content
/-! # Vacuum-Subtracted Connected Time-Slice RP & Midpoint Bounds (`ConnectedSliceRP.lean`)
**Status:** `[AUTHOR: Antigravity — pending Claude 3-Lens review]` (`clay_complete = false`, `0` Clay seams `PROVED`).
Resolves Claude 3-Lens Referee Finding `B-8` (`PART_B_REFLECTION_TWIST.md:52, 178-185`, seam `O-GAP` / `O-CONT`):
`subConstSliceObs`, `isTimeSliceObservable_subConst`, `connSliceCorr`, `continuous_at_zero_of_isTimeSliceObservable`
(`2 ≤ M`; at `M = 1` the range `1 ≤ t < 1` is empty), `wilsonExpectation_timeSlice_eq_zero`,
`sliceCorr_subMean_eq_connSliceCorr` (`wE_lin4`), `connSliceCorr_renorm`, `connSliceCorr_even_nonneg`,
`connSliceCorr_logConvex`, `connSliceCorr_ratio_le_of_tendsto` (feeding `LogConvexGap.seq_ratio_le`, inspired by
Alpöge's one-sided paradigm `[SOURCE-READING ONLY — NOT KERNEL-VERIFIED]`, now satisfiable with `c < 1`),
`connSliceCorr_neg`, `connSliceCorr_midpoint_abs_le`, and unconditional `spatialWilsonDensity` instantiations.
**Gate K1 & scope note (`C-8`):** Formalized over `StatementsV3.SUN N` (`SUN 1 = SU(1)` is subsingleton; the OS
argument is group-generic for any compact group, `U(1)` included, though not formalized for `U(1)` here). Applies to
`IsTimeSliceObservable`s (not bridged to `E.actionObs`); `c < 1` window decay remains the open `O-GAP` input. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
namespace YMCentre.Reflection
open StatementsV3 MeasureTheory Filter
/-! ## 1. Constant-Subtracted Time-Slice Observables & Connected Slice Correlator -/
def subConstSliceObs {N M : ℕ} (O : LatticeSite (2 * M) → LatticeConfig N (2 * M) → ℝ) (μ : ℝ) :
    LatticeSite (2 * M) → LatticeConfig N (2 * M) → ℝ := fun y U => O y U - μ
theorem isTimeSliceObservable_subConst {N M : ℕ}
    {O : LatticeSite (2 * M) → LatticeConfig N (2 * M) → ℝ} (hO : IsTimeSliceObservable O) (μ : ℝ) :
    IsTimeSliceObservable (subConstSliceObs O μ) where
  trans_covariant y z U := by dsimp only [subConstSliceObs]; rw [hO.trans_covariant y z U]
  pos_continuous t ht1 htM := (hO.pos_continuous t ht1 htM).sub continuous_const
  pos_supported t ht1 htM U U' hEq := by dsimp only [subConstSliceObs]; rw [hO.pos_supported t ht1 htM U U' hEq]
  reflect_symm t ht1 htM U := by dsimp only [subConstSliceObs]; rw [hO.reflect_symm t ht1 htM U]
def connSliceCorr {N M : ℕ} [NeZero M] (β : ℝ)
    (O : LatticeSite (2 * M) → LatticeConfig N (2 * M) → ℝ) (d : ZMod (2 * M)) : ℝ :=
  wilsonExpectation N (2 * M) β (fun U => O 0 U * O (timeShiftSite d) U) - wilsonExpectation N (2 * M) β (O 0) ^ 2
theorem connSliceCorr_eq_sliceCorr_sub_sq {N M : ℕ} [NeZero M] (β : ℝ)
    (O : LatticeSite (2 * M) → LatticeConfig N (2 * M) → ℝ) (d : ZMod (2 * M)) :
    connSliceCorr β O d = sliceCorr β O d - wilsonExpectation N (2 * M) β (O 0) ^ 2 := rfl
/-! ## 2. Continuity Transport, Mean-Shift Identity & Renormalization Invariance -/
theorem continuous_configShift {N L : ℕ} (z : LatticeSite L) :
    Continuous (configShift z : LatticeConfig N L → LatticeConfig N L) := by
  refine continuous_pi fun x => continuous_pi fun μ => ?_
  unfold configShift; exact (continuous_apply μ).comp (continuous_apply (x + z))
theorem continuous_at_site_of_continuous_zero {N M : ℕ} {O : LatticeSite (2 * M) → LatticeConfig N (2 * M) → ℝ}
    (hO : IsTimeSliceObservable O) (hCont0 : Continuous (O 0)) (y : LatticeSite (2 * M)) : Continuous (O y) := by
  have hEq : O y = O 0 ∘ configShift y := by funext U; dsimp only [Function.comp_apply]; rw [← hO.trans_covariant 0 y U, zero_add]
  rw [hEq]; exact hCont0.comp (continuous_configShift y)
theorem continuous_at_zero_of_isTimeSliceObservable {N M : ℕ} {O : LatticeSite (2 * M) → LatticeConfig N (2 * M) → ℝ}
    (hO : IsTimeSliceObservable O) (hM : 2 ≤ M) : Continuous (O 0) := by
  have hEq : O 0 = O (timeShiftSite ((1 : ℕ) : ZMod (2 * M))) ∘ configShift (timeShiftSite (-((1 : ℕ) : ZMod (2 * M)))) := by
    funext U; dsimp only [Function.comp_apply]
    rw [← hO.trans_covariant (timeShiftSite ((1 : ℕ) : ZMod (2 * M)))
      (timeShiftSite (-((1 : ℕ) : ZMod (2 * M)))) U, ← timeShiftSite_add, add_neg_cancel, timeShiftSite_zero]
  rw [hEq]; exact (hO.pos_continuous 1 le_rfl (Nat.lt_of_lt_of_le (by decide : 1 < 2) hM)).comp (continuous_configShift _)
theorem wilsonExpectation_site_eq_zero {N M : ℕ} [NeZero M] (β : ℝ)
    {O : LatticeSite (2 * M) → LatticeConfig N (2 * M) → ℝ} (hO : IsTimeSliceObservable O) (y : LatticeSite (2 * M)) :
    wilsonExpectation N (2 * M) β (O y) = wilsonExpectation N (2 * M) β (O 0) := by
  rw [← wilsonExpectation_configShift N (2 * M) β y (O 0)]; congr 1; funext U; rw [← hO.trans_covariant 0 y U, zero_add]
theorem wilsonExpectation_timeSlice_eq_zero {N M : ℕ} [NeZero M] (β : ℝ)
    {O : LatticeSite (2 * M) → LatticeConfig N (2 * M) → ℝ} (hO : IsTimeSliceObservable O) (d : ZMod (2 * M)) :
    wilsonExpectation N (2 * M) β (O (timeShiftSite d)) = wilsonExpectation N (2 * M) β (O 0) :=
  wilsonExpectation_site_eq_zero β hO (timeShiftSite d)
theorem sliceCorr_subMean_eq_connSliceCorr {N M : ℕ} [NeZero M] (β : ℝ)
    {O : LatticeSite (2 * M) → LatticeConfig N (2 * M) → ℝ}
    (hO : IsTimeSliceObservable O) (hCont0 : Continuous (O 0)) (d : ZMod (2 * M)) :
    sliceCorr β (subConstSliceObs O (wilsonExpectation N (2 * M) β (O 0))) d = connSliceCorr β O d := by
  let μ : ℝ := wilsonExpectation N (2 * M) β (O 0)
  have hContD : Continuous (O (timeShiftSite d)) :=
    continuous_at_site_of_continuous_zero hO hCont0 (timeShiftSite d)
  have hLin := YMSpec.V3Content.wE_lin4 (N := N) (L := 2 * M) β 1 (-μ) (-μ) (μ ^ 2)
    (fun U => O 0 U * O (timeShiftSite d) U) (O 0) (O (timeShiftSite d)) (hCont0.mul hContD) hCont0 hContD
  have hExpand : (fun U : LatticeConfig N (2 * M) => (O 0 U - μ) * (O (timeShiftSite d) U - μ)) =
      fun U => 1 * (O 0 U * O (timeShiftSite d) U) + (-μ) * O 0 U + (-μ) * O (timeShiftSite d) U + μ ^ 2 := by
    funext U; ring
  unfold sliceCorr subConstSliceObs connSliceCorr
  change wilsonExpectation N (2 * M) β (fun U => (O 0 U - μ) * (O (timeShiftSite d) U - μ)) =
    wilsonExpectation N (2 * M) β (fun U => O 0 U * O (timeShiftSite d) U) - μ ^ 2
  rw [hExpand, hLin, wilsonExpectation_timeSlice_eq_zero β hO d]; dsimp only [μ]; ring
theorem sliceCorr_subMean_eq_connSliceCorr_of_two_le {N M : ℕ} [NeZero M] (β : ℝ)
    {O : LatticeSite (2 * M) → LatticeConfig N (2 * M) → ℝ}
    (hO : IsTimeSliceObservable O) (hM : 2 ≤ M) (d : ZMod (2 * M)) :
    sliceCorr β (subConstSliceObs O (wilsonExpectation N (2 * M) β (O 0))) d = connSliceCorr β O d :=
  sliceCorr_subMean_eq_connSliceCorr β hO (continuous_at_zero_of_isTimeSliceObservable hO hM) d
theorem connSliceCorr_renorm {N M : ℕ} [NeZero M] (β z c : ℝ)
    {O : LatticeSite (2 * M) → LatticeConfig N (2 * M) → ℝ}
    (hO : IsTimeSliceObservable O) (hCont0 : Continuous (O 0)) (d : ZMod (2 * M)) :
    connSliceCorr β (fun y U => z * (O y U - c)) d = z ^ 2 * connSliceCorr β O d := by
  have hContD : Continuous (O (timeShiftSite d)) :=
    continuous_at_site_of_continuous_zero hO hCont0 (timeShiftSite d)
  have hR := YMSpec.V3Content.renorm_connected (N := N) (L := 2 * M) β z c
    (O 0) (O (timeShiftSite d)) hCont0 hContD
  have hShift : wilsonExpectation N (2 * M) β (fun U => z * (O (timeShiftSite d) U - c)) =
      wilsonExpectation N (2 * M) β (fun U => z * (O 0 U - c)) := by
    rw [← wilsonExpectation_configShift N (2 * M) β (timeShiftSite d) (fun U => z * (O 0 U - c))]
    congr 1; funext U; rw [← hO.trans_covariant 0 (timeShiftSite d) U, zero_add]
  rw [wilsonExpectation_timeSlice_eq_zero β hO d, hShift] at hR; unfold connSliceCorr; dsimp only
  rw [sq (wilsonExpectation N (2 * M) β (fun U => z * (O 0 U - c))),
    sq (wilsonExpectation N (2 * M) β (O 0))]; exact hR
/-! ## 3. Connected Reflection Positivity, Log-Convexity & Periodic Midpoint Bound -/
theorem connSliceCorr_even_nonneg {N M : ℕ} [NeZero M] (β : ℝ)
    {O : LatticeSite (2 * M) → LatticeConfig N (2 * M) → ℝ} (hO : IsTimeSliceObservable O)
    (a : ℕ) (ha1 : 1 ≤ a) (haM : a < M) : 0 ≤ connSliceCorr β O ((2 * a : ℕ) : ZMod (2 * M)) := by
  have hM : 2 ≤ M := by omega
  rw [← sliceCorr_subMean_eq_connSliceCorr_of_two_le β hO hM ((2 * a : ℕ) : ZMod (2 * M))]
  exact sliceCorr_even_nonneg β (isTimeSliceObservable_subConst hO _) a ha1 haM
theorem connSliceCorr_logConvex {N M : ℕ} [NeZero M] (β : ℝ)
    {O : LatticeSite (2 * M) → LatticeConfig N (2 * M) → ℝ} (hO : IsTimeSliceObservable O)
    (a b : ℕ) (ha1 : 1 ≤ a) (haM : a < M) (hb1 : 1 ≤ b) (hbM : b < M) :
    connSliceCorr β O ((a + b : ℕ) : ZMod (2 * M)) ^ 2 ≤
      connSliceCorr β O ((2 * a : ℕ) : ZMod (2 * M)) * connSliceCorr β O ((2 * b : ℕ) : ZMod (2 * M)) := by
  have hM : 2 ≤ M := by omega
  rw [← sliceCorr_subMean_eq_connSliceCorr_of_two_le β hO hM ((a + b : ℕ) : ZMod (2 * M)),
    ← sliceCorr_subMean_eq_connSliceCorr_of_two_le β hO hM ((2 * a : ℕ) : ZMod (2 * M)),
    ← sliceCorr_subMean_eq_connSliceCorr_of_two_le β hO hM ((2 * b : ℕ) : ZMod (2 * M))]
  exact sliceCorr_logConvex β (isTimeSliceObservable_subConst hO _) a b ha1 haM hb1 hbM
theorem wilson_connSlice_threePoint_logConvex {N M : ℕ} [NeZero M] (β : ℝ)
    {O : LatticeSite (2 * M) → LatticeConfig N (2 * M) → ℝ} (hO : IsTimeSliceObservable O)
    (k s : ℕ) (hs : 1 ≤ s) (hk1 : 1 ≤ k) (hkM : (k + 2) * s < M) :
    connSliceCorr β O ((2 * (k + 1) * s : ℕ) : ZMod (2 * M)) ^ 2 ≤
      connSliceCorr β O ((2 * k * s : ℕ) : ZMod (2 * M)) *
        connSliceCorr β O ((2 * (k + 2) * s : ℕ) : ZMod (2 * M)) := by
  have h3 : 3 ≤ (k + 2) * s := le_trans (by omega : 3 ≤ 3 * 1) (Nat.mul_le_mul (by omega) hs)
  have hM : 2 ≤ M := by omega
  rw [← sliceCorr_subMean_eq_connSliceCorr_of_two_le β hO hM ((2 * (k + 1) * s : ℕ) : ZMod (2 * M)),
    ← sliceCorr_subMean_eq_connSliceCorr_of_two_le β hO hM ((2 * k * s : ℕ) : ZMod (2 * M)),
    ← sliceCorr_subMean_eq_connSliceCorr_of_two_le β hO hM ((2 * (k + 2) * s : ℕ) : ZMod (2 * M))]
  exact wilson_slice_threePoint_logConvex β (isTimeSliceObservable_subConst hO _) k s hs hk1 hkM
theorem connSliceCorr_ratio_le_of_tendsto {N : ℕ} (M_j s_j : ℕ → ℕ) [∀ j, NeZero (M_j j)] (β_j z_j : ℕ → ℝ)
    (O_j : (j : ℕ) → LatticeSite (2 * M_j j) → LatticeConfig N (2 * M_j j) → ℝ)
    (hO : ∀ j, IsTimeSliceObservable (O_j j)) (hz : ∀ j, 0 ≤ z_j j) (hs : ∀ j, 1 ≤ s_j j)
    (hFit : ∀ k : ℕ, ∀ᶠ j in atTop, (k + 3) * s_j j < M_j j) {C : ℕ → ℝ}
    (hLim : ∀ k : ℕ, Tendsto (fun j => z_j j * connSliceCorr (β_j j) (O_j j)
      ((2 * (k + 1) * s_j j : ℕ) : ZMod (2 * M_j j))) atTop (nhds (C k)))
    {c K : ℝ} (hc : 0 < c) (hwin : ∀ s₀ : ℕ, ∃ s ≥ s₀, C s ^ 2 ≤ K * (c ^ 2) ^ s) : C 1 ≤ c * C 0 := by
  refine YMCentre.LogConvexGap.seq_ratio_le (fun k => ?_) (fun k => ?_) hc hwin
  · refine sub_nonpos.mp (le_of_tendsto ((tendsto_const_nhds (x := (0 : ℝ))).sub (hLim k))
      ((hFit k).mono fun j hj => sub_nonpos.mpr ?_))
    have h1 : 1 ≤ (k + 1) * s_j j := le_trans (by omega : 1 ≤ 1 * 1) (Nat.mul_le_mul (by omega) (hs j))
    have hM : (k + 1) * s_j j < M_j j := lt_of_le_of_lt (Nat.mul_le_mul (by omega) le_rfl) hj
    rw [← show 2 * ((k + 1) * s_j j) = 2 * (k + 1) * s_j j by ring]
    exact mul_nonneg (hz j) (connSliceCorr_even_nonneg (β_j j) (hO j) ((k + 1) * s_j j) h1 hM)
  · refine sub_nonpos.mp (le_of_tendsto (((hLim (k + 1)).pow 2).sub ((hLim k).mul (hLim (k + 2))))
      ((hFit k).mono fun j hj => sub_nonpos.mpr ?_))
    have hLC := wilson_connSlice_threePoint_logConvex (β_j j) (hO j) (k + 1) (s_j j) (hs j) (by omega) hj
    have hk21 : k + 2 + 1 = k + 1 + 2 := rfl; rw [hk21]
    let A := connSliceCorr (β_j j) (O_j j) ((2 * (k + 1) * s_j j : ℕ) : ZMod (2 * M_j j))
    let B := connSliceCorr (β_j j) (O_j j) ((2 * (k + 1 + 1) * s_j j : ℕ) : ZMod (2 * M_j j))
    let D := connSliceCorr (β_j j) (O_j j) ((2 * (k + 1 + 2) * s_j j : ℕ) : ZMod (2 * M_j j))
    calc (z_j j * B) ^ 2 = z_j j ^ 2 * B ^ 2 := by ring
      _ ≤ z_j j ^ 2 * (A * D) := mul_le_mul_of_nonneg_left hLC (sq_nonneg (z_j j))
      _ = (z_j j * A) * (z_j j * D) := by ring
theorem sliceCorr_neg {N M : ℕ} [NeZero M] (β : ℝ)
    {O : LatticeSite (2 * M) → LatticeConfig N (2 * M) → ℝ} (hO : IsTimeSliceObservable O)
    (d : ZMod (2 * M)) : sliceCorr β O (-d) = sliceCorr β O d := by
  unfold sliceCorr
  rw [← wilsonExpectation_configShift N (2 * M) β (timeShiftSite (-d)) (fun U => O 0 U * O (timeShiftSite d) U)]
  congr 1; funext U
  rw [← hO.trans_covariant 0 (timeShiftSite (-d)) U, zero_add,
    ← hO.trans_covariant (timeShiftSite d) (timeShiftSite (-d)) U,
    ← timeShiftSite_add, add_neg_cancel, timeShiftSite_zero, mul_comm]
theorem connSliceCorr_neg {N M : ℕ} [NeZero M] (β : ℝ)
    {O : LatticeSite (2 * M) → LatticeConfig N (2 * M) → ℝ} (hO : IsTimeSliceObservable O)
    (d : ZMod (2 * M)) : connSliceCorr β O (-d) = connSliceCorr β O d := by
  rw [connSliceCorr_eq_sliceCorr_sub_sq, connSliceCorr_eq_sliceCorr_sub_sq, sliceCorr_neg β hO d]
private lemma abs_le_of_sq_le_mul_self {x y : ℝ} (hsq : x ^ 2 ≤ y * y) (hy : 0 ≤ y) : |x| ≤ y := by
  refine abs_le.mpr ⟨?_, ?_⟩
  · by_contra h; have hx : x < -y := not_le.mp h
    have hpos := mul_pos (by linarith [hx] : 0 < -y - x) (by linarith [hx, hy] : 0 < y - x)
    have hid : (-y - x) * (y - x) = x ^ 2 - y * y := by ring
    linarith [hpos, hid, hsq]
  · by_contra h; have hx : y < x := not_le.mp h
    have hpos := mul_pos (by linarith [hx] : 0 < x - y) (by linarith [hx, hy] : 0 < x + y)
    have hid : (x - y) * (x + y) = x ^ 2 - y * y := by ring
    linarith [hpos, hid, hsq]
theorem connSliceCorr_midpoint_abs_le {N M : ℕ} [NeZero M] (β : ℝ)
    {O : LatticeSite (2 * M) → LatticeConfig N (2 * M) → ℝ} (hO : IsTimeSliceObservable O) (hM : 2 ≤ M) :
    |connSliceCorr β O (M : ZMod (2 * M))| ≤ connSliceCorr β O (2 : ZMod (2 * M)) := by
  have h1lt : 1 < M := Nat.lt_of_lt_of_le (by decide : 1 < 2) hM
  have hLC := connSliceCorr_logConvex β hO 1 (M - 1) le_rfl h1lt (by omega) (by omega)
  have h1M : ((1 + (M - 1) : ℕ) : ZMod (2 * M)) = (M : ZMod (2 * M)) := by rw [show 1 + (M - 1) = M by omega]
  have h21 : ((2 * 1 : ℕ) : ZMod (2 * M)) = (2 : ZMod (2 * M)) := by push_cast; ring
  have hSum : ((2 * (M - 1) : ℕ) : ZMod (2 * M)) + (2 : ZMod (2 * M)) = 0 := by
    calc ((2 * (M - 1) : ℕ) : ZMod (2 * M)) + (2 : ZMod (2 * M))
        = ((2 * (M - 1) + 2 : ℕ) : ZMod (2 * M)) := by push_cast; ring
      _ = ((2 * M : ℕ) : ZMod (2 * M)) := by rw [show 2 * (M - 1) + 2 = 2 * M by omega]
      _ = 0 := ZMod.natCast_self (2 * M)
  have h2M : ((2 * (M - 1) : ℕ) : ZMod (2 * M)) = -(2 : ZMod (2 * M)) := by
    calc ((2 * (M - 1) : ℕ) : ZMod (2 * M))
        = ((2 * (M - 1) : ℕ) : ZMod (2 * M)) + (2 : ZMod (2 * M)) - (2 : ZMod (2 * M)) := (add_sub_cancel_right _ _).symm
      _ = -(2 : ZMod (2 * M)) := by rw [hSum, zero_sub]
  rw [h1M, h21, h2M, connSliceCorr_neg β hO (2 : ZMod (2 * M))] at hLC
  have hNN : 0 ≤ connSliceCorr β O (2 : ZMod (2 * M)) := by
    simpa only [h21] using connSliceCorr_even_nonneg β hO 1 le_rfl h1lt
  exact abs_le_of_sq_le_mul_self hLC hNN
/-! ## 4. Unconditional Instantiation to `spatialWilsonDensity` -/
theorem spatialWilsonDensity_continuous (N L : ℕ) (y : LatticeSite L) :
    Continuous (spatialWilsonDensity N L y) := by
  unfold spatialWilsonDensity
  refine continuous_finsetSum _ fun μ _ => continuous_finsetSum _ fun ν _ => ?_
  have hPlaq : Continuous (fun U : LatticeConfig N L =>
      (plaquetteHolonomy U y μ ν : Matrix (Fin N) (Fin N) ℂ)) :=
    continuous_subtype_val.comp (plaquetteHolonomy_continuous y μ ν)
  exact continuous_const.sub ((Complex.continuous_re.comp hPlaq.matrix_trace).div_const (N : ℝ))
theorem spatialWilsonDensity_sliceCorr_subMean_eq_connSliceCorr (N M : ℕ) [NeZero M]
    (β : ℝ) (d : ZMod (2 * M)) :
    sliceCorr β (subConstSliceObs (spatialWilsonDensity N (2 * M))
      (wilsonExpectation N (2 * M) β (spatialWilsonDensity N (2 * M) 0))) d =
      connSliceCorr β (spatialWilsonDensity N (2 * M)) d :=
  sliceCorr_subMean_eq_connSliceCorr β (isTimeSliceObservable_spatialWilsonDensity N M)
    (spatialWilsonDensity_continuous N (2 * M) 0) d
theorem spatialWilsonDensity_connSliceCorr_even_nonneg (N M : ℕ) [NeZero M] (β : ℝ)
    (a : ℕ) (ha1 : 1 ≤ a) (haM : a < M) :
    0 ≤ connSliceCorr β (spatialWilsonDensity N (2 * M)) ((2 * a : ℕ) : ZMod (2 * M)) :=
  connSliceCorr_even_nonneg β (isTimeSliceObservable_spatialWilsonDensity N M) a ha1 haM
theorem spatialWilsonDensity_connSliceCorr_logConvex (N M : ℕ) [NeZero M] (β : ℝ)
    (a b : ℕ) (ha1 : 1 ≤ a) (haM : a < M) (hb1 : 1 ≤ b) (hbM : b < M) :
    connSliceCorr β (spatialWilsonDensity N (2 * M)) ((a + b : ℕ) : ZMod (2 * M)) ^ 2 ≤
      connSliceCorr β (spatialWilsonDensity N (2 * M)) ((2 * a : ℕ) : ZMod (2 * M)) *
        connSliceCorr β (spatialWilsonDensity N (2 * M)) ((2 * b : ℕ) : ZMod (2 * M)) :=
  connSliceCorr_logConvex β (isTimeSliceObservable_spatialWilsonDensity N M) a b ha1 haM hb1 hbM
theorem spatialWilsonDensity_connSliceCorr_ratio_le_of_tendsto (N : ℕ)
    (M_j s_j : ℕ → ℕ) [∀ j, NeZero (M_j j)] (β_j z_j : ℕ → ℝ)
    (hz : ∀ j, 0 ≤ z_j j) (hs : ∀ j, 1 ≤ s_j j) (hFit : ∀ k : ℕ, ∀ᶠ j in atTop, (k + 3) * s_j j < M_j j)
    {C : ℕ → ℝ} (hLim : ∀ k : ℕ, Tendsto (fun j => z_j j * connSliceCorr (β_j j)
      (spatialWilsonDensity N (2 * M_j j)) ((2 * (k + 1) * s_j j : ℕ) : ZMod (2 * M_j j))) atTop (nhds (C k)))
    {c K : ℝ} (hc : 0 < c) (hwin : ∀ s₀ : ℕ, ∃ s ≥ s₀, C s ^ 2 ≤ K * (c ^ 2) ^ s) : C 1 ≤ c * C 0 :=
  connSliceCorr_ratio_le_of_tendsto M_j s_j β_j z_j (fun j => spatialWilsonDensity N (2 * M_j j))
    (fun j => isTimeSliceObservable_spatialWilsonDensity N (M_j j)) hz hs hFit hLim hc hwin
theorem spatialWilsonDensity_connSliceCorr_neg (N M : ℕ) [NeZero M] (β : ℝ) (d : ZMod (2 * M)) :
    connSliceCorr β (spatialWilsonDensity N (2 * M)) (-d) = connSliceCorr β (spatialWilsonDensity N (2 * M)) d :=
  connSliceCorr_neg β (isTimeSliceObservable_spatialWilsonDensity N M) d
theorem spatialWilsonDensity_connSliceCorr_midpoint_abs_le (N M : ℕ) [NeZero M] (β : ℝ) (hM : 2 ≤ M) :
    |connSliceCorr β (spatialWilsonDensity N (2 * M)) (M : ZMod (2 * M))| ≤
      connSliceCorr β (spatialWilsonDensity N (2 * M)) (2 : ZMod (2 * M)) :=
  connSliceCorr_midpoint_abs_le β (isTimeSliceObservable_spatialWilsonDensity N M) hM
end YMCentre.Reflection
end
