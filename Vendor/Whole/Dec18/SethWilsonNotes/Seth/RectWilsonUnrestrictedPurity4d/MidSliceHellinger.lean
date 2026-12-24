import Vendor.Whole.Dec18.SethWilsonNotes.Seth.RectWilsonUnrestrictedPurity4d.FeatureKernelOp
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.RectWilsonSpectralPurity4d.PeriodicArcsCore
set_option autoImplicit false
set_option relaxedAutoImplicit false
/-! # General Thermal-Sum & Mid-Slice Hellinger / Both-Arcs Partition-Ratio Identities
Pure-Mathlib identities for any positive spectrum (`thermalSum_bounds_one_sub_purity`) and any
strictly positive symmetric continuous compact kernel (`kernel_midSlice_hellinger_identity`,
`midSliceHellingerSq_bounds`), incorporating both periodic arcs `0 → m` and `m → 2m`. -/
noncomputable section
open MeasureTheory
open YMCentre.IR.CoupledPurityDoubling4D (PosSpectrum)
namespace YMCentre.Unrestricted

/-! ### 1. Exact Thermal-Sum Equivalence for Any `PosSpectrum` -/
/-- Excited-state thermal weight ratio `S₁(L) = ∑' i, (lam (i + 1) / lam 0) ^ L`. -/
def thermalSum (s : PosSpectrum) (L : ℕ) : ℝ := ∑' i, (s.lam (i + 1) / s.lam 0) ^ L

theorem thermalSum_bounds_one_sub_purity (s : PosSpectrum) {L : ℕ} (hL : 1 ≤ L) :
    let S₁ := thermalSum s L
    0 ≤ S₁ ∧ S₁ / (1 + S₁) ≤ 1 - s.purity L ∧ 1 - s.purity L ≤ 1 - 1 / (1 + S₁) ^ 2 ∧ 1 - s.purity L ≤ 2 * S₁ := by
  intro S₁
  have h0 : 0 < s.lam 0 := s.lam0_pos
  have h0L : 0 < s.lam 0 ^ L := pow_pos h0 L
  have h02L : 0 < s.lam 0 ^ (2 * L) := pow_pos h0 (2 * L)
  have hr_nonneg : ∀ i, 0 ≤ s.lam (i + 1) / s.lam 0 := fun i => div_nonneg (s.lam_nonneg _) h0.le
  have hr_le_one : ∀ i, s.lam (i + 1) / s.lam 0 ≤ 1 := fun i => (div_le_one h0).2 (s.lam_antitone (Nat.zero_le _))
  have hs1 : Summable fun i => (s.lam (i + 1) / s.lam 0) ^ L := by
    have h := ((summable_nat_add_iff 1).2 (s.summable_pow hL)).div_const (s.lam 0 ^ L)
    exact h.congr fun i => (div_pow _ _ _).symm
  have hs2 : Summable fun i => (s.lam (i + 1) / s.lam 0) ^ (2 * L) := by
    have h := ((summable_nat_add_iff 1).2 (s.summable_pow (by omega : 1 ≤ 2 * L))).div_const (s.lam 0 ^ (2 * L))
    exact h.congr fun i => (div_pow _ _ _).symm
  set S₂ := ∑' i, (s.lam (i + 1) / s.lam 0) ^ (2 * L)
  have hS1_nn : 0 ≤ S₁ := tsum_nonneg fun i => pow_nonneg (hr_nonneg i) L
  have hS2_nn : 0 ≤ S₂ := tsum_nonneg fun i => pow_nonneg (hr_nonneg i) (2 * L)
  have hS2_le_S1 : S₂ ≤ S₁ := hs2.tsum_le_tsum (fun i => by
    rw [two_mul, pow_add]; exact mul_le_of_le_one_right (pow_nonneg (hr_nonneg i) L) (pow_le_one₀ (hr_nonneg i) (hr_le_one i))) hs1
  have hZ1 : s.Z L = s.lam 0 ^ L * (1 + S₁) := by
    unfold PosSpectrum.Z; rw [(s.summable_pow hL).tsum_eq_zero_add]
    have htail : ∑' i, s.lam (i + 1) ^ L = s.lam 0 ^ L * S₁ := by
      rw [show S₁ = ∑' i, s.lam (i + 1) ^ L / s.lam 0 ^ L from tsum_congr fun i => div_pow _ _ _, tsum_div_const, mul_div_cancel₀ _ h0L.ne']
    rw [htail]; ring
  have hZ2 : s.Z (2 * L) = s.lam 0 ^ (2 * L) * (1 + S₂) := by
    unfold PosSpectrum.Z; rw [(s.summable_pow (by omega : 1 ≤ 2 * L)).tsum_eq_zero_add]
    have htail : ∑' i, s.lam (i + 1) ^ (2 * L) = s.lam 0 ^ (2 * L) * S₂ := by
      rw [show S₂ = ∑' i, s.lam (i + 1) ^ (2 * L) / s.lam 0 ^ (2 * L) from tsum_congr fun i => div_pow _ _ _, tsum_div_const, mul_div_cancel₀ _ h02L.ne']
    rw [htail]; ring
  have hpur : s.purity L = (1 + S₂) / (1 + S₁) ^ 2 := by
    unfold PosSpectrum.purity; rw [hZ1, hZ2, mul_pow, ← pow_mul, mul_comm L 2]; field_simp [h02L.ne', (show 0 < 1 + S₁ by linarith).ne']
  have h1S : 0 < 1 + S₁ := by linarith
  have hdef : 1 - s.purity L = (2 * S₁ + S₁ ^ 2 - S₂) / (1 + S₁) ^ 2 := by rw [hpur]; field_simp [h1S.ne']; ring
  refine ⟨hS1_nn, ?_, ?_, ?_⟩
  · rw [hdef, div_le_div_iff₀ h1S (sq_pos_of_pos h1S)]; nlinarith
  · rw [hpur]; have hle : 1 / (1 + S₁) ^ 2 ≤ (1 + S₂) / (1 + S₁) ^ 2 := div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)
    linarith
  · rw [hdef, div_le_iff₀ (sq_pos_of_pos h1S)]; nlinarith

/-! ### 2. Exact Mid-Slice Conditional Law, Hellinger Distance, and Both-Arcs Partition Ratio -/
section MidSliceDefs
variable {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

/-- Time-`0` slice marginal density `ρ_{2m}(x) = K^{(2m)}(x, x) / Z(2m)` on the periodic box of length `2m`. -/
def sliceMarginalDensity (K : C(Ω × Ω, ℝ)) (m : ℕ) (x : Ω) : ℝ :=
  fKernelPow μ K (2 * m - 1) (x, x) / fIteratedTrace μ K (2 * m)

/-- Exact antipodal mid-slice conditional density `p_x(z) = K^{(m)}(x, z)² / K^{(2m)}(x, x)` (both arcs `0 → m`, `m → 2m`). -/
def midSliceDensity (K : C(Ω × Ω, ℝ)) (m : ℕ) (x z : Ω) : ℝ :=
  fKernelPow μ K (m - 1) (x, z) ^ 2 / fKernelPow μ K (2 * m - 1) (x, x)

/-- Exact squared Hellinger distance `H²(p_x, p_y) = 1 - ∫ √(p_x(z) p_y(z)) ∂μ`. -/
def midSliceHellingerSq (K : C(Ω × Ω, ℝ)) (m : ℕ) (x y : Ω) : ℝ :=
  1 - ∫ z, Real.sqrt (midSliceDensity μ K m x z * midSliceDensity μ K m y z) ∂μ

/-- Exact total-variation distance `d_TV(p_x, p_y) = (1/2) ∫ |p_x(z) - p_y(z)| ∂μ`. -/
def midSliceTV (K : C(Ω × Ω, ℝ)) (m : ℕ) (x y : Ω) : ℝ :=
  (1 / 2) * ∫ z, |midSliceDensity μ K m x z - midSliceDensity μ K m y z| ∂μ
end MidSliceDefs

section MidSlice
variable {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω] [SecondCountableTopology Ω] [MeasurableSpace Ω] [BorelSpace Ω]
variable (μ : Measure Ω) [IsProbabilityMeasure μ] [Measure.IsOpenPosMeasure μ]

omit [SecondCountableTopology Ω] in
lemma fKernelPow_pos {K : C(Ω × Ω, ℝ)} (hKpos : ∀ x y, 0 < K (x, y)) :
    ∀ (m : ℕ) (x y : Ω), 0 < fKernelPow μ K m (x, y) := by
  intro m; induction m with
  | zero => exact hKpos
  | succ m ih =>
    intro x y; rw [fKernelPow_succ, fKernelComp_apply]
    have hc : Continuous fun z => fKernelPow μ K m (x, z) * K (z, y) :=
      ((fKernelPow μ K m).continuous.comp (continuous_const.prodMk continuous_id)).mul (K.continuous.comp (continuous_id.prodMk continuous_const))
    exact integral_pos_of_integrable_nonneg_nonzero hc (cont_int μ hc) (fun z => (mul_pos (ih x z) (hKpos z y)).le) (mul_pos (ih x x) (hKpos x y)).ne'

omit [Measure.IsOpenPosMeasure μ] in
lemma fKernelPow_symm {K : C(Ω × Ω, ℝ)} (hKsym : ∀ x y, K (x, y) = K (y, x)) :
    ∀ (m : ℕ) (x y : Ω), fKernelPow μ K m (x, y) = fKernelPow μ K m (y, x) := by
  intro m; induction m with
  | zero => exact hKsym
  | succ m ih =>
    intro x y
    have heq : fKernelPow μ K (m + 1) = fKernelComp μ K (fKernelPow μ K m) := by
      rw [show m + 1 = 0 + m + 1 by omega, ← fKernelPow_add μ K 0 m, fKernelPow_zero]
    calc fKernelPow μ K (m + 1) (x, y) = fKernelComp μ K (fKernelPow μ K m) (x, y) := by rw [heq]
      _ = ∫ z, K (x, z) * fKernelPow μ K m (z, y) ∂μ := rfl
      _ = ∫ z, fKernelPow μ K m (y, z) * K (z, x) ∂μ := by congr 1; ext z; rw [hKsym x z, ih z y, mul_comm]
      _ = fKernelPow μ K (m + 1) (y, x) := rfl

lemma midSlice_bc_eq {K : C(Ω × Ω, ℝ)} (hKpos : ∀ x y, 0 < K (x, y)) (hKsym : ∀ x y, K (x, y) = K (y, x))
    {m : ℕ} (hm : 1 ≤ m) (x y : Ω) :
    1 - midSliceHellingerSq μ K m x y =
      fKernelPow μ K (2 * m - 1) (x, y) / Real.sqrt (fKernelPow μ K (2 * m - 1) (x, x) * fKernelPow μ K (2 * m - 1) (y, y)) := by
  unfold midSliceHellingerSq; rw [sub_sub_cancel]
  have hKm_pos := fKernelPow_pos μ hKpos (m - 1); have hK2_pos := fKernelPow_pos μ hKpos (2 * m - 1)
  have hpt : ∀ z, Real.sqrt (midSliceDensity μ K m x z * midSliceDensity μ K m y z) =
      (fKernelPow μ K (m - 1) (x, z) * fKernelPow μ K (m - 1) (z, y)) /
        Real.sqrt (fKernelPow μ K (2 * m - 1) (x, x) * fKernelPow μ K (2 * m - 1) (y, y)) := fun z => by
    unfold midSliceDensity; rw [div_mul_div_comm, ← mul_pow, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (mul_pos (hKm_pos x z) (hKm_pos y z)).le, fKernelPow_symm μ hKsym (m - 1) y z]
  simp_rw [hpt]; rw [integral_div]; congr 1
  have hadd : fKernelComp μ (fKernelPow μ K (m - 1)) (fKernelPow μ K (m - 1)) = fKernelPow μ K (2 * m - 1) := by
    rw [fKernelPow_add, show m - 1 + (m - 1) + 1 = 2 * m - 1 by omega]
  rw [← hadd, fKernelComp_apply]

lemma midSliceHellingerSq_bounds {K : C(Ω × Ω, ℝ)} (hKpos : ∀ x y, 0 < K (x, y)) (hKsym : ∀ x y, K (x, y) = K (y, x))
    {m : ℕ} (hm : 1 ≤ m) (x y : Ω) :
    0 ≤ midSliceHellingerSq μ K m x y ∧ midSliceHellingerSq μ K m x y ≤ 1 ∧ midSliceHellingerSq μ K m x y ≤ midSliceTV μ K m x y := by
  have hK2_pos := fKernelPow_pos μ hKpos (2 * m - 1)
  have hp_nn : ∀ u z, 0 ≤ midSliceDensity μ K m u z := fun u z => div_nonneg (sq_nonneg _) (hK2_pos u u).le
  have hp_int1 : ∀ u, ∫ z, midSliceDensity μ K m u z ∂μ = 1 := fun u => by
    unfold midSliceDensity; rw [integral_div]
    have hadd : fKernelComp μ (fKernelPow μ K (m - 1)) (fKernelPow μ K (m - 1)) = fKernelPow μ K (2 * m - 1) := by
      rw [fKernelPow_add, show m - 1 + (m - 1) + 1 = 2 * m - 1 by omega]
    have hsq : ∫ z, fKernelPow μ K (m - 1) (u, z) ^ 2 ∂μ = fKernelPow μ K (2 * m - 1) (u, u) := by
      rw [← hadd, fKernelComp_apply]; congr 1; ext z; rw [sq, fKernelPow_symm μ hKsym (m - 1) u z]
    rw [hsq, div_self (hK2_pos u u).ne']
  have hp_cont : ∀ u, Continuous (midSliceDensity μ K m u) := fun u =>
    (((fKernelPow μ K (m - 1)).continuous.comp (continuous_const.prodMk continuous_id)).pow 2).div_const _
  have hbc_nn : 0 ≤ ∫ z, Real.sqrt (midSliceDensity μ K m x z * midSliceDensity μ K m y z) ∂μ :=
    integral_nonneg fun z => Real.sqrt_nonneg _
  have hle_amgm : ∀ z, Real.sqrt (midSliceDensity μ K m x z * midSliceDensity μ K m y z) ≤ (midSliceDensity μ K m x z + midSliceDensity μ K m y z) / 2 := fun z => by
    have ha := hp_nn x z; have hb := hp_nn y z; rw [Real.sqrt_mul ha]
    nlinarith [sq_nonneg (Real.sqrt (midSliceDensity μ K m x z) - Real.sqrt (midSliceDensity μ K m y z)), Real.sq_sqrt ha, Real.sq_sqrt hb]
  have hbc_le1 : ∫ z, Real.sqrt (midSliceDensity μ K m x z * midSliceDensity μ K m y z) ∂μ ≤ 1 := by
    refine (integral_mono (cont_int μ (((hp_cont x).mul (hp_cont y)).sqrt)) (((cont_int μ (hp_cont x)).add (cont_int μ (hp_cont y))).div_const 2) hle_amgm).trans ?_
    rw [integral_div]; simp only [Pi.add_apply]; rw [integral_add (cont_int μ (hp_cont x)) (cont_int μ (hp_cont y)), hp_int1 x, hp_int1 y]; norm_num
  have htv_pt : ∀ z, (midSliceDensity μ K m x z + midSliceDensity μ K m y z) / 2 - Real.sqrt (midSliceDensity μ K m x z * midSliceDensity μ K m y z) ≤
      (1 / 2) * |midSliceDensity μ K m x z - midSliceDensity μ K m y z| := fun z => by
    have ha := hp_nn x z; have hb := hp_nn y z; rw [Real.sqrt_mul ha]
    set s := Real.sqrt (midSliceDensity μ K m x z); set t := Real.sqrt (midSliceDensity μ K m y z)
    have hs : s ^ 2 = midSliceDensity μ K m x z := Real.sq_sqrt ha; have ht : t ^ 2 = midSliceDensity μ K m y z := Real.sq_sqrt hb
    rw [← hs, ← ht, show s ^ 2 - t ^ 2 = (s - t) * (s + t) by ring, abs_mul, abs_of_nonneg (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
    have hst : |s - t| ≤ s + t := by rcases le_total s t with h | h <;> [rw [abs_of_nonpos (sub_nonpos.2 h)]; rw [abs_of_nonneg (sub_nonneg.2 h)]] <;> linarith [Real.sqrt_nonneg (midSliceDensity μ K m x z), Real.sqrt_nonneg (midSliceDensity μ K m y z)]
    have hsq : (s - t) ^ 2 = |s - t| * |s - t| := by rw [← sq, sq_abs]
    nlinarith [mul_le_mul_of_nonneg_left hst (abs_nonneg (s - t))]
  have havg_int : Integrable (fun z => (midSliceDensity μ K m x z + midSliceDensity μ K m y z) / 2) μ :=
    cont_int μ (((hp_cont x).add (hp_cont y)).div_const 2)
  have h1 : (1 : ℝ) = ∫ z, (midSliceDensity μ K m x z + midSliceDensity μ K m y z) / 2 ∂μ := by
    rw [integral_div, integral_add (cont_int μ (hp_cont x)) (cont_int μ (hp_cont y)), hp_int1 x, hp_int1 y]; norm_num
  have hle_tv : midSliceHellingerSq μ K m x y ≤ midSliceTV μ K m x y := by
    calc midSliceHellingerSq μ K m x y
        = ∫ z, (midSliceDensity μ K m x z + midSliceDensity μ K m y z) / 2 ∂μ -
            ∫ z, Real.sqrt (midSliceDensity μ K m x z * midSliceDensity μ K m y z) ∂μ := by unfold midSliceHellingerSq; rw [← h1]
      _ = ∫ z, ((midSliceDensity μ K m x z + midSliceDensity μ K m y z) / 2 -
            Real.sqrt (midSliceDensity μ K m x z * midSliceDensity μ K m y z)) ∂μ := (integral_sub havg_int (cont_int μ (((hp_cont x).mul (hp_cont y)).sqrt))).symm
      _ ≤ ∫ z, (1 / 2) * |midSliceDensity μ K m x z - midSliceDensity μ K m y z| ∂μ :=
          integral_mono (havg_int.sub (cont_int μ (((hp_cont x).mul (hp_cont y)).sqrt))) ((cont_int μ ((hp_cont x).sub (hp_cont y)).abs).const_mul _) htv_pt
      _ = midSliceTV μ K m x y := by unfold midSliceTV; rw [integral_const_mul]
  exact ⟨by unfold midSliceHellingerSq; linarith, by unfold midSliceHellingerSq; linarith, hle_tv⟩

/-- Exact mid-slice Hellinger identity on any strictly positive symmetric compact kernel:
`1 - Z(4m) / Z(2m)² = E_{ρ_{2m}⊗ρ_{2m}}[2 H²(p_X, p_Y) - H⁴(p_X, p_Y)]`. -/
theorem kernel_midSlice_hellinger_identity [Nonempty Ω] {K : C(Ω × Ω, ℝ)} (hKpos : ∀ x y, 0 < K (x, y))
    (hKsym : ∀ x y, K (x, y) = K (y, x)) {m : ℕ} (hm : 1 ≤ m) :
    1 - fIteratedTrace μ K (2 * (2 * m)) / fIteratedTrace μ K (2 * m) ^ 2 =
      ∫ x, ∫ y, sliceMarginalDensity μ K m x * sliceMarginalDensity μ K m y *
        (2 * midSliceHellingerSq μ K m x y - midSliceHellingerSq μ K m x y ^ 2) ∂μ ∂μ := by
  have hK2_pos := fKernelPow_pos μ hKpos (2 * m - 1); have hZ_pos : 0 < fIteratedTrace μ K (2 * m) := by
    unfold fIteratedTrace; have hc : Continuous fun x => fKernelPow μ K (2 * m - 1) (x, x) := (fKernelPow μ K (2 * m - 1)).continuous.comp (continuous_id.prodMk continuous_id)
    exact integral_pos_of_integrable_nonneg_nonzero hc (cont_int μ hc) (fun x => (hK2_pos x x).le) (hK2_pos (Classical.arbitrary Ω) (Classical.arbitrary Ω)).ne'
  have hρ_int : ∫ x, sliceMarginalDensity μ K m x ∂μ = 1 := by
    unfold sliceMarginalDensity; rw [integral_div]; exact div_self hZ_pos.ne'
  have hρ_cont : Continuous (sliceMarginalDensity μ K m) := ((fKernelPow μ K (2 * m - 1)).continuous.comp (continuous_id.prodMk continuous_id)).div_const _
  have h1 : (1 : ℝ) = ∫ x, ∫ y, sliceMarginalDensity μ K m x * sliceMarginalDensity μ K m y ∂μ ∂μ := by
    simp_rw [integral_const_mul, hρ_int, mul_one]; exact hρ_int.symm
  have hR_eq : ∀ x y, sliceMarginalDensity μ K m x * sliceMarginalDensity μ K m y * (1 - midSliceHellingerSq μ K m x y) ^ 2 =
      fKernelPow μ K (2 * m - 1) (x, y) ^ 2 / fIteratedTrace μ K (2 * m) ^ 2 := fun x y => by
    rw [midSlice_bc_eq μ hKpos hKsym hm x y, div_pow, Real.sq_sqrt (mul_pos (hK2_pos x x) (hK2_pos y y)).le]
    unfold sliceMarginalDensity; field_simp [(hK2_pos x x).ne', (hK2_pos y y).ne', hZ_pos.ne']
  have hZ4 : fIteratedTrace μ K (2 * (2 * m)) / fIteratedTrace μ K (2 * m) ^ 2 =
      ∫ x, ∫ y, sliceMarginalDensity μ K m x * sliceMarginalDensity μ K m y * (1 - midSliceHellingerSq μ K m x y) ^ 2 ∂μ ∂μ := by
    simp_rw [hR_eq, integral_div]; congr 1
    have hadd : fKernelComp μ (fKernelPow μ K (2 * m - 1)) (fKernelPow μ K (2 * m - 1)) = fKernelPow μ K (2 * (2 * m) - 1) := by
      rw [fKernelPow_add, show 2 * m - 1 + (2 * m - 1) + 1 = 2 * (2 * m) - 1 by omega]
    unfold fIteratedTrace; rw [← hadd]; simp_rw [fKernelComp_apply]; congr 1; ext x; congr 1; ext y; rw [sq, fKernelPow_symm μ hKsym (2 * m - 1) y x]
  have hK2_c := (fKernelPow μ K (2 * m - 1)).continuous
  have hInt1 : Integrable (fun p : Ω × Ω => sliceMarginalDensity μ K m p.1 * sliceMarginalDensity μ K m p.2) (μ.prod μ) :=
    (cont_int μ hρ_cont).mul_prod (cont_int μ hρ_cont)
  have hInt2 : Integrable (fun p : Ω × Ω => sliceMarginalDensity μ K m p.1 * sliceMarginalDensity μ K m p.2 * (1 - midSliceHellingerSq μ K m p.1 p.2) ^ 2) (μ.prod μ) := by
    have hrew : (fun p : Ω × Ω => sliceMarginalDensity μ K m p.1 * sliceMarginalDensity μ K m p.2 * (1 - midSliceHellingerSq μ K m p.1 p.2) ^ 2) =
        fun p => fKernelPow μ K (2 * m - 1) (p.1, p.2) ^ 2 / fIteratedTrace μ K (2 * m) ^ 2 := funext fun p => hR_eq p.1 p.2
    rw [hrew]; exact cont_int (μ.prod μ) ((hK2_c.pow 2).div_const _)
  have hIntSub : Integrable (fun p : Ω × Ω => sliceMarginalDensity μ K m p.1 * sliceMarginalDensity μ K m p.2 - sliceMarginalDensity μ K m p.1 * sliceMarginalDensity μ K m p.2 * (1 - midSliceHellingerSq μ K m p.1 p.2) ^ 2) (μ.prod μ) := hInt1.sub hInt2
  rw [h1, hZ4, ← integral_prod _ hInt1, ← integral_prod _ hInt2, ← integral_sub hInt1 hInt2, integral_prod _ hIntSub]
  congr 1; ext x; congr 1; ext y; ring
end MidSlice
end YMCentre.Unrestricted
