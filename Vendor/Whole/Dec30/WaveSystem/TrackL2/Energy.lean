import Vendor.Whole.Dec30.WaveSystem.TrackL2.PsiGreen
import Vendor.Whole.Dec30.WaveSystem.TrackL2.LapDense
import Vendor.Whole.Dec30.WaveSystem.ContinuousSpectrum
import Vendor.Whole.Dec30.WaveSystem.TrackF1.MulOp

/-!
# Track L2 (L6b), module 8: the energy of a test function bounds `∫ (¼ + t²) |F|²`

The found table for Track L2 is in `TrackL2/Packet.lean`. Used here by name: module 6's **`green_test_GP`**,
**`dirPsi_eq`**, `dirPsi`, `GP`, `contDiffOn_GP`, `pseisS_eq_zero_high`, `px_GP_high`, `py_GP_high`; module 7's
**`dense_lap`**; module 4's `eisTransform_tvec`, `cTwoPi`, `norm_cTwoPi_sq`, `testF`; `WaveSystem.eisTransform_lap`,
**`cconst_lap`** (`ContinuousSpectrum.lean`); Track E2's `inner_one_lap`; Track E1's `eisTransform`, `QcL`, `coe_QcL`,
`Qv`, `Sym`, `mem_Sym`, **`range_eisTransform`**, `range_le_Sym`, `ae_comp_neg`, `norm_sq_Lp`; Track F1's **`mulL`**,
`mulL_ae` (`TrackF1/MulOp.lean`); Track L1's `tenergy`, `tvec`, `modeSet`, `stronglyMeasurable_cut`; WeylLaw's `cut_memLp`,
`continuous_mx`, `continuous_my`; `RH.BilliardBound.trunc_subset_box`; Mathlib `setLIntegral_iUnion_of_directed`,
`ofReal_integral_eq_lintegral_ofReal`, `integral_eq_lintegral_of_nonneg_ae`.

## The argument

Write `u = 𝓔 f` (the Eisenstein transform of the test vector, `f ∈ Hc`), `ω(t) = ¼ + t²`, and for a profile `P`
`a_P = 𝓔(ΔΨ_P) = ω · 𝓔(Ψ_P − c_P)`, `b_P = 𝓔(Ψ_P − c_P) = ω^{−1} a_P`. Green against the test function (module 6) gives
`⟪a_P, u⟫ = ∫_table (f_x conj ∂ₓΨ_P + f_y conj ∂ᵧΨ_P)`, and Green on the whole table gives `⟪b_P, a_P⟫ = ∫_table |∇Ψ_P|²`;
`Re(f_x conj g_x) ≤ (|f_x|² + |g_x|²)/2` then gives `Re ⟪a_P, u⟫ ≤ E/2 + Re ⟪ω^{−1} a_P, a_P⟫/2`, `E` the energy of `f`.
Take `a_P → w = ω 1_{[−R,R]} u` (possible since `Δ` of the pseudo-Eisenstein series is dense in `Hc`, module 7, and `w` obeys
the functional equation, so lies in the range of `𝓔`): `S_R ≤ E/2 + S_R/2` with `S_R = ∫_{−R}^{R} ω |u|²`, so `S_R ≤ E`.
Monotone convergence gives `∫ ω |u|² ≤ E`, and `u = (2π)^{−½} F`.

## Here

* `re_green_le`: `Re ∫_table (f_x conj ∂ₓΨ_P + f_y conj ∂ᵧΨ_P) ≤ E/2 + ∫_table |∇Ψ_P|²/2`.
* **`key_ineq`**: `Re ⟪𝓔(ΔΨ_P), u⟫ ≤ E/2 + Re ⟪𝓔(Ψ_P − c_P), 𝓔(ΔΨ_P)⟫/2`.
* **`setIntegral_omega_le`**: `∫_{−R}^{R} (¼ + t²) |u|² ≤ E` for every `R`.
* **`energy_eisTransform`**: `(¼ + t²)|u|²` is integrable and `∫ (¼ + t²) |u|² ≤ E`.
* **`energy_tvec`** (2): `(1/2π) ∫ (¼ + t²) |F(t)|² dt ≤ tenergy` (with integrability);
  **`tail_tvec`** (the weak form): `(1/2π) ∫_{|t| > R} |F|² ≤ tenergy/(¼ + R²)`.

**What it teaches.** The Dirichlet energy of a function supported in the table is at least its spectral energy on the
continuous spectrum: frequency `t` costs `¼ + t²`, and nothing is lost at the walls (mirror walls, no flux) or at the cusp (the
test function never reaches it). So a function of energy `≤ T²` has at most `T²/(¼ + R²)` of its mass at spectral parameter
`|t| > R`: low energy means low frequency, also on the continuous spectrum.
-/

set_option autoImplicit false

noncomputable section

namespace RH.WaveSystem.TrackL2

open Complex MeasureTheory Set Filter
open UpperHalfPlane hiding I
open scoped ComplexConjugate Real Topology ENNReal
open RH.BilliardBound (px py table trunc tile H)
open RH.WaveSystem (Profile)
open RH.WaveSystem.TrackD1 (pseisH oneH)
open RH.WaveSystem.TrackE1 (Hc L2)
open RH.GravityLaw.WeylLaw (Ix cut md mx my)

/-! ## 1. Square integrability on the table -/

theorem integrableOn_norm_sq_cut (M : ℕ) {r : Ix → ℝ × ℝ → ℝ} (hr : ∀ α, Continuous (r α)) (A : Finset Ix)
    (v : Ix → ℂ) : IntegrableOn (fun p => ‖cut M r A v p‖ ^ 2) table :=
  ((memLp_two_iff_integrable_sq_norm (RH.GravityLaw.WeylLaw.cut_memLp (M := M) hr A v).1).1
    (RH.GravityLaw.WeylLaw.cut_memLp hr A v)).integrableOn

theorem integrableOn_table_of_high {f : ℝ × ℝ → ℝ} (hf : ContinuousOn f {p | 0 < p.2}) {Y : ℝ}
    (hY : ∀ p : ℝ × ℝ, Y < p.2 → f p = 0) : IntegrableOn f table := by
  have hK : IsCompact (Icc (0 : ℝ) (1 / 2) ×ˢ Icc (1 / 2 : ℝ) (Y + 1)) := isCompact_Icc.prod isCompact_Icc
  have h1 : IntegrableOn f (trunc (Y + 1)) := by
    refine ((hf.mono ?_).integrableOn_compact hK).mono_set (RH.BilliardBound.trunc_subset_box (Y + 1))
    rintro ⟨x, y⟩ ⟨-, hy⟩
    show 0 < y
    have := hy.1
    linarith
  refine h1.of_forall_sdiff_eq_zero RH.BilliardBound.measurableSet_table fun p hp => hY p ?_
  obtain ⟨hpt, hnot⟩ := hp
  have : ¬ p.2 < Y + 1 := fun h => hnot ⟨hpt, h⟩
  linarith

theorem integrableOn_norm_sq_px_GP (P : Profile) : IntegrableOn (fun p => ‖px (GP P) p‖ ^ 2) table := by
  obtain ⟨Y, hY1, hY⟩ := pseisS_eq_zero_high P
  have hC1 : ContDiffOn ℝ 1 (GP P) RH.BilliardBound.upper := (contDiffOn_GP P).of_le (by norm_num)
  refine integrableOn_table_of_high ((RH.BilliardBound.continuousOn_px hC1).norm.pow 2) (Y := Y) fun p hp => ?_
  rw [show p = (p.1, p.2) from rfl, px_GP_high P (by linarith) hY hp, norm_zero]
  norm_num

theorem integrableOn_norm_sq_py_GP (P : Profile) : IntegrableOn (fun p => ‖py (GP P) p‖ ^ 2) table := by
  obtain ⟨Y, hY1, hY⟩ := pseisS_eq_zero_high P
  have hC1 : ContDiffOn ℝ 1 (GP P) RH.BilliardBound.upper := (contDiffOn_GP P).of_le (by norm_num)
  refine integrableOn_table_of_high ((RH.BilliardBound.continuousOn_py hC1).norm.pow 2) (Y := Y) fun p hp => ?_
  rw [show p = (p.1, p.2) from rfl, py_GP_high P (by linarith) hY hp, norm_zero]
  norm_num

/-! ## 2. The per-profile inequality -/

theorem re_mul_conj_le (a b : ℂ) : (a * conj b).re ≤ (‖a‖ ^ 2 + ‖b‖ ^ 2) / 2 := by
  have h1 : (a * conj b).re ≤ ‖a * conj b‖ := Complex.re_le_norm _
  rw [norm_mul, Complex.norm_conj] at h1
  nlinarith [sq_nonneg (‖a‖ - ‖b‖)]

theorem norm_mul_conj_le (a b : ℂ) : ‖a * conj b‖ ≤ (‖a‖ ^ 2 + ‖b‖ ^ 2) / 2 := by
  rw [norm_mul, Complex.norm_conj]
  nlinarith [sq_nonneg (‖a‖ - ‖b‖)]

/-- **`Re ∫_table (f_x conj ∂ₓΨ_P + f_y conj ∂ᵧΨ_P) ≤ E/2 + ∫_table |∇Ψ_P|²/2`.** -/
theorem re_green_le {M : ℕ} (J : ℕ) (Λ : ℝ) (v : Ix → ℂ) (P : Profile) :
    (∫ p in table, (cut M (mx M) (RH.WaveSystem.TrackL1.modeSet M J Λ) v p * conj (px (GP P) p) +
      cut M (my M) (RH.WaveSystem.TrackL1.modeSet M J Λ) v p * conj (py (GP P) p))).re ≤
      RH.WaveSystem.TrackL1.tenergy M (RH.WaveSystem.TrackL1.modeSet M J Λ) v / 2 + dirPsi P / 2 := by
  set A := RH.WaveSystem.TrackL1.modeSet M J Λ
  have ifx := integrableOn_norm_sq_cut M (RH.GravityLaw.WeylLaw.continuous_mx M) A v
  have ify := integrableOn_norm_sq_cut M (RH.GravityLaw.WeylLaw.continuous_my M) A v
  have igx := integrableOn_norm_sq_px_GP P
  have igy := integrableOn_norm_sq_py_GP P
  have hC1 : ContDiffOn ℝ 1 (GP P) RH.BilliardBound.upper := (contDiffOn_GP P).of_le (by norm_num)
  have hbound : IntegrableOn (fun p => (‖cut M (mx M) A v p‖ ^ 2 + ‖px (GP P) p‖ ^ 2) / 2 +
      (‖cut M (my M) A v p‖ ^ 2 + ‖py (GP P) p‖ ^ 2) / 2) table :=
    ((ifx.add igx).div_const 2).add ((ify.add igy).div_const 2)
  have hm : AEStronglyMeasurable (fun p => cut M (mx M) A v p * conj (px (GP P) p) +
      cut M (my M) A v p * conj (py (GP P) p)) (volume.restrict table) := by
    have h1 := (RH.WaveSystem.TrackL1.stronglyMeasurable_cut M (RH.GravityLaw.WeylLaw.continuous_mx M) A v).aestronglyMeasurable
      (μ := volume.restrict table)
    have h2 := (RH.WaveSystem.TrackL1.stronglyMeasurable_cut M (RH.GravityLaw.WeylLaw.continuous_my M) A v).aestronglyMeasurable
      (μ := volume.restrict table)
    have h3 : AEStronglyMeasurable (fun p => conj (px (GP P) p)) (volume.restrict table) :=
      (Complex.continuous_conj.comp_continuousOn ((RH.BilliardBound.continuousOn_px hC1).mono
        RH.BilliardBound.table_subset_upper)).aestronglyMeasurable RH.BilliardBound.measurableSet_table
    have h4 : AEStronglyMeasurable (fun p => conj (py (GP P) p)) (volume.restrict table) :=
      (Complex.continuous_conj.comp_continuousOn ((RH.BilliardBound.continuousOn_py hC1).mono
        RH.BilliardBound.table_subset_upper)).aestronglyMeasurable RH.BilliardBound.measurableSet_table
    exact (h1.mul h3).add (h2.mul h4)
  have hF : IntegrableOn (fun p => cut M (mx M) A v p * conj (px (GP P) p) +
      cut M (my M) A v p * conj (py (GP P) p)) table := by
    refine hbound.mono' hm (ae_of_all _ fun p => ?_)
    exact (norm_add_le _ _).trans (add_le_add (norm_mul_conj_le _ _) (norm_mul_conj_le _ _))
  have hre := Complex.reCLM.integral_comp_comm hF
  simp only [Complex.reCLM_apply] at hre
  rw [← hre]
  calc ∫ p in table, (cut M (mx M) A v p * conj (px (GP P) p) + cut M (my M) A v p * conj (py (GP P) p)).re
      ≤ ∫ p in table, ((‖cut M (mx M) A v p‖ ^ 2 + ‖px (GP P) p‖ ^ 2) / 2 +
          (‖cut M (my M) A v p‖ ^ 2 + ‖py (GP P) p‖ ^ 2) / 2) := by
        refine integral_mono hF.re hbound fun p => ?_
        simp only [Complex.add_re]
        exact add_le_add (re_mul_conj_le _ _) (re_mul_conj_le _ _)
    _ = RH.WaveSystem.TrackL1.tenergy M A v / 2 + dirPsi P / 2 := by
        have j1 : IntegrableOn (fun p => (‖cut M (mx M) A v p‖ ^ 2 + ‖px (GP P) p‖ ^ 2) / 2) table :=
          (ifx.add igx).div_const 2
        have j2 : IntegrableOn (fun p => (‖cut M (my M) A v p‖ ^ 2 + ‖py (GP P) p‖ ^ 2) / 2) table :=
          (ify.add igy).div_const 2
        rw [integral_add j1 j2, integral_div, integral_div, integral_add ifx igx, integral_add ify igy,
          RH.WaveSystem.TrackL1.tenergy, dirPsi, integral_add igx igy]
        ring

theorem Qv_lap_eq (P : Profile) : TrackE1.Qv P.lap = pseisH P.lap := by
  rw [TrackE1.Qv, RH.WaveSystem.cconst_lap, zero_smul, sub_zero]

/-- **`Re ⟪𝓔(ΔΨ_P), 𝓔 f⟫ ≤ E/2 + Re ⟪𝓔(Ψ_P − c_P), 𝓔(ΔΨ_P)⟫/2`.** -/
theorem key_ineq {M : ℕ} (hM : 0 < M) (J : ℕ) (Λ : ℝ) (v : Ix → ℂ)
    (hx : RH.WaveSystem.TrackL1.tvec M (RH.WaveSystem.TrackL1.modeSet M J Λ) v ∈ Hc) (P : Profile) :
    (inner ℂ (TrackE1.eisTransform (TrackE1.QcL P.lap)) (TrackE1.eisTransform ⟨_, hx⟩)).re ≤
      RH.WaveSystem.TrackL1.tenergy M (RH.WaveSystem.TrackL1.modeSet M J Λ) v / 2 +
        (inner ℂ (TrackE1.eisTransform (TrackE1.QcL P)) (TrackE1.eisTransform (TrackE1.QcL P.lap))).re / 2 := by
  have h1 : inner ℂ (TrackE1.eisTransform (TrackE1.QcL P.lap)) (TrackE1.eisTransform ⟨_, hx⟩) =
      ∫ p in table, (cut M (mx M) (RH.WaveSystem.TrackL1.modeSet M J Λ) v p * conj (px (GP P) p) +
        cut M (my M) (RH.WaveSystem.TrackL1.modeSet M J Λ) v p * conj (py (GP P) p)) := by
    rw [LinearIsometry.inner_map_map, Submodule.coe_inner, TrackE1.coe_QcL, Qv_lap_eq]
    exact (green_test_GP hM J Λ v P).symm
  have h2 : inner ℂ (TrackE1.eisTransform (TrackE1.QcL P)) (TrackE1.eisTransform (TrackE1.QcL P.lap)) =
      (dirPsi P : ℂ) := by
    rw [LinearIsometry.inner_map_map, Submodule.coe_inner, TrackE1.coe_QcL, TrackE1.coe_QcL, Qv_lap_eq, dirPsi_eq,
      TrackE1.Qv, inner_sub_left, inner_smul_left, RH.WaveSystem.TrackE2.inner_one_lap, mul_zero, sub_zero]
  rw [h1, h2, Complex.ofReal_re]
  exact re_green_le J Λ v P

/-! ## 3. The bounded symbols -/

/-- `ω(t) = ¼ + t²`. -/
def omega (t : ℝ) : ℝ := 1 / 4 + t ^ 2

theorem omega_pos (t : ℝ) : 0 < omega t := by unfold omega; positivity

theorem omega_neg (t : ℝ) : omega (-t) = omega t := by unfold omega; ring

/-- `ω 1_{[−R, R]}`. -/
def symR (R t : ℝ) : ℂ := (((Icc (-R) R).indicator omega t : ℝ) : ℂ)

/-- `ω^{−1}`. -/
def symInv (t : ℝ) : ℂ := (((omega t)⁻¹ : ℝ) : ℂ)

theorem measurable_omega : Measurable omega := by unfold omega; fun_prop

theorem aesm_symR (R : ℝ) : AEStronglyMeasurable (symR R) (volume : Measure ℝ) :=
  (Complex.measurable_ofReal.comp (measurable_omega.indicator measurableSet_Icc)).aestronglyMeasurable

theorem bdd_symR (R : ℝ) : ∃ C, ∀ t, ‖symR R t‖ ≤ C := by
  refine ⟨1 / 4 + R ^ 2, fun t => ?_⟩
  rw [symR, Complex.norm_real, Real.norm_eq_abs]
  by_cases ht : t ∈ Icc (-R) R
  · rw [indicator_of_mem ht, abs_of_pos (omega_pos t), omega]
    have : t ^ 2 ≤ R ^ 2 := sq_le_sq' ht.1 ht.2
    linarith
  · rw [indicator_of_notMem ht, abs_zero]
    positivity

theorem symR_neg (R t : ℝ) : symR R (-t) = symR R t := by
  have hm : -t ∈ Icc (-R) R ↔ t ∈ Icc (-R) R := by
    simp only [mem_Icc]
    constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
  by_cases ht : t ∈ Icc (-R) R
  · rw [symR, symR, indicator_of_mem ht, indicator_of_mem (hm.2 ht), omega_neg]
  · rw [symR, symR, indicator_of_notMem ht, indicator_of_notMem (fun h => ht (hm.1 h))]

theorem aesm_symInv : AEStronglyMeasurable symInv (volume : Measure ℝ) :=
  (Complex.measurable_ofReal.comp (measurable_omega.inv)).aestronglyMeasurable

theorem bdd_symInv : ∃ C, ∀ t, ‖symInv t‖ ≤ C := by
  refine ⟨4, fun t => ?_⟩
  rw [symInv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.2 (omega_pos t))]
  have h : 1 / 4 ≤ omega t := by unfold omega; nlinarith [sq_nonneg t]
  calc (omega t)⁻¹ ≤ (1 / 4)⁻¹ := inv_anti₀ (by norm_num) h
    _ = 4 := by norm_num

/-- **A bounded even symbol keeps the symmetric subspace.** -/
theorem mulL_mem_Sym {m : ℝ → ℂ} (hm : AEStronglyMeasurable m volume) (hb : ∃ C, ∀ t, ‖m t‖ ≤ C)
    (heven : ∀ t, m (-t) = m t) {F : L2} (hF : F ∈ TrackE1.Sym) :
    RH.WaveSystem.TrackF1.mulL m hm hb F ∈ TrackE1.Sym := by
  rw [TrackE1.mem_Sym] at hF ⊢
  have h1 := RH.WaveSystem.TrackF1.mulL_ae hm hb F
  filter_upwards [hF, h1, TrackE1.ae_comp_neg h1] with t ht h2 h3
  rw [h3, h2, heven, ht]
  ring

/-! ## 4. `∫_{−R}^{R} (¼ + t²) |𝓔 f|² ≤ E` -/

theorem inner_mulL_eq (m : ℝ → ℝ) (hm : AEStronglyMeasurable (fun t => ((m t : ℝ) : ℂ)) volume)
    (hb : ∃ C, ∀ t, ‖((m t : ℝ) : ℂ)‖ ≤ C) (F : L2) :
    inner ℂ (RH.WaveSystem.TrackF1.mulL (fun t => ((m t : ℝ) : ℂ)) hm hb F) F =
      ((∫ t, m t * ‖F t‖ ^ 2 : ℝ) : ℂ) := by
  rw [L2.inner_def, ← integral_complex_ofReal]
  refine integral_congr_ae ?_
  filter_upwards [RH.WaveSystem.TrackF1.mulL_ae hm hb F] with t ht
  rw [ht, RCLike.inner_apply, map_mul, Complex.conj_ofReal]
  push_cast
  linear_combination (↑(m t) : ℂ) * Complex.mul_conj' ((F : ℝ → ℂ) t)

/-- **The truncated spectral energy is at most the Dirichlet energy**: `∫_{−R}^{R} (¼ + t²) |𝓔 f(t)|² dt ≤ E`. -/
theorem setIntegral_omega_le {M : ℕ} (hM : 0 < M) (J : ℕ) (Λ : ℝ) (v : Ix → ℂ)
    (hx : RH.WaveSystem.TrackL1.tvec M (RH.WaveSystem.TrackL1.modeSet M J Λ) v ∈ Hc) (R : ℝ) :
    ∫ t in Icc (-R) R, omega t * ‖TrackE1.eisTransform ⟨_, hx⟩ t‖ ^ 2 ≤
      RH.WaveSystem.TrackL1.tenergy M (RH.WaveSystem.TrackL1.modeSet M J Λ) v := by
  set E := RH.WaveSystem.TrackL1.tenergy M (RH.WaveSystem.TrackL1.modeSet M J Λ) v
  set u : L2 := TrackE1.eisTransform ⟨_, hx⟩ with hu
  set mR := RH.WaveSystem.TrackF1.mulL (symR R) (aesm_symR R) (bdd_symR R)
  set mI := RH.WaveSystem.TrackF1.mulL symInv aesm_symInv bdd_symInv
  set w : L2 := mR u
  have huS : u ∈ TrackE1.Sym := TrackE1.range_le_Sym ⟨_, rfl⟩
  have hwS : w ∈ TrackE1.Sym := mulL_mem_Sym (aesm_symR R) (bdd_symR R) (symR_neg R) huS
  rw [← TrackE1.range_eisTransform] at hwS
  obtain ⟨y, hy⟩ := LinearMap.mem_range.1 hwS
  choose Q hQ using fun n : ℕ => dense_lap y (ε := 1 / ((n : ℝ) + 1)) (by positivity)
  set a : ℕ → L2 := fun n => TrackE1.eisTransform (TrackE1.QcL (Q n).lap)
  have ha : Tendsto a atTop (𝓝 w) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) tendsto_one_div_add_atTop_nhds_zero_nat
    have e : a n - w = TrackE1.eisTransform (TrackE1.QcL (Q n).lap - y) := by
      rw [map_sub, ← hy]
      rfl
    rw [e, LinearIsometry.norm_map]
    exact (hQ n).le
  have hb : ∀ n, TrackE1.eisTransform (TrackE1.QcL (Q n)) = mI (a n) := by
    intro n
    refine Lp.ext ?_
    filter_upwards [RH.WaveSystem.TrackF1.mulL_ae aesm_symInv bdd_symInv (a n), RH.WaveSystem.eisTransform_lap (Q n)]
      with t h1 h2
    rw [h1, h2, symInv, ← mul_assoc, ← Complex.ofReal_mul, show omega t = 1 / 4 + t ^ 2 from rfl,
      inv_mul_cancel₀ (by positivity : (1 / 4 + t ^ 2 : ℝ) ≠ 0), Complex.ofReal_one, one_mul]
  have hineq : ∀ n, (inner ℂ (a n) u).re ≤ E / 2 + (inner ℂ (mI (a n)) (a n)).re / 2 := by
    intro n
    have h := key_ineq hM J Λ v hx (Q n)
    rw [hb n] at h
    exact h
  have hlim1 : Tendsto (fun n => (inner ℂ (a n) u).re) atTop (𝓝 (inner ℂ w u).re) :=
    (Complex.continuous_re.tendsto _).comp (ha.inner tendsto_const_nhds)
  have hlim2 : Tendsto (fun n => E / 2 + (inner ℂ (mI (a n)) (a n)).re / 2) atTop
      (𝓝 (E / 2 + (inner ℂ (mI w) w).re / 2)) :=
    tendsto_const_nhds.add (((Complex.continuous_re.tendsto _).comp
      (((mI.continuous.tendsto w).comp ha).inner ha)).div_const 2)
  have hle := le_of_tendsto_of_tendsto' hlim1 hlim2 hineq
  -- the two limits are the same number `S_R`
  have hS : ∀ t, (Icc (-R) R).indicator omega t * ‖u t‖ ^ 2 = (Icc (-R) R).indicator (fun t => omega t * ‖u t‖ ^ 2) t := by
    intro t
    by_cases ht : t ∈ Icc (-R) R
    · rw [indicator_of_mem ht, indicator_of_mem ht]
    · rw [indicator_of_notMem ht, indicator_of_notMem ht, zero_mul]
  have hwu : (inner ℂ w u).re = ∫ t in Icc (-R) R, omega t * ‖u t‖ ^ 2 := by
    rw [← inner_conj_symm, Complex.conj_re]
    have h : inner ℂ (mR u) u = ((∫ t, (Icc (-R) R).indicator omega t * ‖u t‖ ^ 2 : ℝ) : ℂ) :=
      inner_mulL_eq ((Icc (-R) R).indicator omega) (aesm_symR R) (bdd_symR R) u
    have h' : inner ℂ u (mR u) = conj (inner ℂ (mR u) u) := (inner_conj_symm _ _).symm
    rw [h', h, Complex.conj_ofReal, Complex.ofReal_re]
    simp_rw [hS]
    rw [integral_indicator measurableSet_Icc]
  have hww : (inner ℂ (mI w) w).re = ∫ t in Icc (-R) R, omega t * ‖u t‖ ^ 2 := by
    have h : inner ℂ (mI w) w = ((∫ t, (omega t)⁻¹ * ‖w t‖ ^ 2 : ℝ) : ℂ) :=
      inner_mulL_eq (fun t => (omega t)⁻¹) aesm_symInv bdd_symInv w
    rw [h, Complex.ofReal_re, ← integral_indicator measurableSet_Icc]
    refine integral_congr_ae ?_
    filter_upwards [RH.WaveSystem.TrackF1.mulL_ae (aesm_symR R) (bdd_symR R) u] with t ht
    show (omega t)⁻¹ * ‖(mR u : ℝ → ℂ) t‖ ^ 2 = _
    rw [ht, norm_mul, symR, Complex.norm_real, Real.norm_eq_abs]
    by_cases hm : t ∈ Icc (-R) R
    · rw [indicator_of_mem hm, indicator_of_mem hm, abs_of_pos (omega_pos t)]
      have := (omega_pos t).ne'
      field_simp
    · rw [indicator_of_notMem hm, indicator_of_notMem hm]
      simp
  rw [hwu, hww] at hle
  linarith

/-! ## 5. Monotone convergence -/

theorem iUnion_Icc_nat : ⋃ n : ℕ, Icc (-(n : ℝ)) n = univ := by
  ext t
  simp only [mem_iUnion, mem_Icc, mem_univ, iff_true]
  obtain ⟨n, hn⟩ := exists_nat_ge |t|
  exact ⟨n, by linarith [neg_abs_le t], le_trans (le_abs_self t) hn⟩

/-- **The spectral energy of a test function in `Hc` is at most its Dirichlet energy**:
`(¼ + t²)|𝓔 f|²` is integrable and `∫ (¼ + t²) |𝓔 f(t)|² dt ≤ E`. -/
theorem energy_eisTransform {M : ℕ} (hM : 0 < M) (J : ℕ) (Λ : ℝ) (v : Ix → ℂ)
    (hx : RH.WaveSystem.TrackL1.tvec M (RH.WaveSystem.TrackL1.modeSet M J Λ) v ∈ Hc) :
    Integrable (fun t => omega t * ‖TrackE1.eisTransform ⟨_, hx⟩ t‖ ^ 2) ∧
      ∫ t, omega t * ‖TrackE1.eisTransform ⟨_, hx⟩ t‖ ^ 2 ≤
        RH.WaveSystem.TrackL1.tenergy M (RH.WaveSystem.TrackL1.modeSet M J Λ) v := by
  set E := RH.WaveSystem.TrackL1.tenergy M (RH.WaveSystem.TrackL1.modeSet M J Λ) v
  set u : L2 := TrackE1.eisTransform ⟨_, hx⟩
  set g : ℝ → ℝ := fun t => omega t * ‖u t‖ ^ 2 with hg
  have hg0 : ∀ t, 0 ≤ g t := fun t => mul_nonneg (omega_pos t).le (sq_nonneg _)
  have hu2 : Integrable fun t => ‖u t‖ ^ 2 := (memLp_two_iff_integrable_sq_norm (Lp.memLp u).1).1 (Lp.memLp u)
  have hgm : AEStronglyMeasurable g volume :=
    measurable_omega.aestronglyMeasurable.mul ((Lp.memLp u).1.norm.pow 2)
  have hIcc : ∀ n : ℕ, IntegrableOn g (Icc (-(n : ℝ)) n) := by
    intro n
    refine (hu2.integrableOn.const_mul (1 / 4 + (n : ℝ) ^ 2)).mono' hgm.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    rw [Real.norm_of_nonneg (hg0 t)]
    have : t ^ 2 ≤ (n : ℝ) ^ 2 := sq_le_sq' ht.1 ht.2
    exact mul_le_mul_of_nonneg_right (by unfold omega; linarith) (sq_nonneg _)
  have hE0 : 0 ≤ E := le_trans (setIntegral_nonneg measurableSet_Icc fun t _ => hg0 t)
    (setIntegral_omega_le hM J Λ v hx 0)
  have hlin : ∫⁻ t, ENNReal.ofReal (g t) ≤ ENNReal.ofReal E := by
    rw [← setLIntegral_univ, ← iUnion_Icc_nat,
      setLIntegral_iUnion_of_directed _ (Monotone.directed_le fun m n hmn => Icc_subset_Icc
        (by exact_mod_cast neg_le_neg (Nat.cast_le.2 hmn)) (Nat.cast_le.2 hmn))]
    refine iSup_le fun n => ?_
    rw [← ofReal_integral_eq_lintegral_ofReal (hIcc n) (ae_of_all _ fun t => hg0 t)]
    exact ENNReal.ofReal_le_ofReal (setIntegral_omega_le hM J Λ v hx n)
  have hfin : HasFiniteIntegral g volume := by
    rw [hasFiniteIntegral_iff_enorm]
    calc ∫⁻ t, ‖g t‖ₑ = ∫⁻ t, ENNReal.ofReal (g t) := lintegral_congr fun t => Real.enorm_eq_ofReal (hg0 t)
      _ ≤ ENNReal.ofReal E := hlin
      _ < ⊤ := ENNReal.ofReal_lt_top
  have hint : Integrable g := ⟨hgm, hfin⟩
  refine ⟨hint, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hg0) hgm]
  calc (∫⁻ t, ENNReal.ofReal (g t)).toReal ≤ (ENNReal.ofReal E).toReal :=
        ENNReal.toReal_mono ENNReal.ofReal_ne_top hlin
    _ = E := ENNReal.toReal_ofReal hE0

/-! ## 6. In terms of `F(t) = ⟪E(·, ½ + it), f⟫` -/

/-- **(2) The energy bound for the test functions**: for `f = tvec M (modeSet M J Λ) v ∈ Hc`, `(¼ + t²)|F(t)|²` is
integrable and `(1/2π) ∫ (¼ + t²) |F(t)|² dt ≤ tenergy`. -/
theorem energy_tvec {M : ℕ} (hM : 0 < M) (J : ℕ) (Λ : ℝ) (v : Ix → ℂ)
    (hx : RH.WaveSystem.TrackL1.tvec M (RH.WaveSystem.TrackL1.modeSet M J Λ) v ∈ Hc) :
    Integrable (fun t => (1 / 4 + t ^ 2) * ‖testF M (RH.WaveSystem.TrackL1.modeSet M J Λ) v t‖ ^ 2) ∧
      1 / (2 * π) * ∫ t, (1 / 4 + t ^ 2) * ‖testF M (RH.WaveSystem.TrackL1.modeSet M J Λ) v t‖ ^ 2 ≤
        RH.WaveSystem.TrackL1.tenergy M (RH.WaveSystem.TrackL1.modeSet M J Λ) v := by
  obtain ⟨h1, h2⟩ := energy_eisTransform hM J Λ v hx
  have hae := eisTransform_tvec (fun _ hα => RH.WaveSystem.TrackL1.modeSet_lo hα) v hx
  have hpt : (fun t => omega t * ‖TrackE1.eisTransform ⟨_, hx⟩ t‖ ^ 2) =ᵐ[volume]
      fun t => 1 / (2 * π) * ((1 / 4 + t ^ 2) * ‖testF M (RH.WaveSystem.TrackL1.modeSet M J Λ) v t‖ ^ 2) := by
    filter_upwards [hae] with t ht
    rw [ht, norm_mul, mul_pow, norm_cTwoPi_sq, omega]
    ring
  have hπ : 0 < 2 * π := by positivity
  refine ⟨?_, ?_⟩
  · have h3 := (h1.congr hpt).const_mul (2 * π)
    refine h3.congr (ae_of_all _ fun t => ?_)
    field_simp
  · rw [← integral_const_mul, ← integral_congr_ae hpt]
    exact h2

/-- **(2), the weak form used downstream**: `(1/2π) ∫_{|t| > R} |F(t)|² dt ≤ tenergy/(¼ + R²)`. -/
theorem tail_tvec {M : ℕ} (hM : 0 < M) (J : ℕ) (Λ : ℝ) (v : Ix → ℂ)
    (hx : RH.WaveSystem.TrackL1.tvec M (RH.WaveSystem.TrackL1.modeSet M J Λ) v ∈ Hc) {R : ℝ} (hR : 0 ≤ R) :
    1 / (2 * π) * ∫ t in {t : ℝ | R < |t|}, ‖testF M (RH.WaveSystem.TrackL1.modeSet M J Λ) v t‖ ^ 2 ≤
      RH.WaveSystem.TrackL1.tenergy M (RH.WaveSystem.TrackL1.modeSet M J Λ) v / (1 / 4 + R ^ 2) := by
  set F := testF M (RH.WaveSystem.TrackL1.modeSet M J Λ) v
  obtain ⟨h1, h2⟩ := energy_tvec hM J Λ v hx
  have hF2 := integrable_norm_sq_testF (fun _ hα => RH.WaveSystem.TrackL1.modeSet_lo hα) v hx
  have hω : 0 < 1 / 4 + R ^ 2 := by positivity
  have hmeas : MeasurableSet {t : ℝ | R < |t|} := measurableSet_lt measurable_const measurable_abs
  have hle : (1 / 4 + R ^ 2) * ∫ t in {t : ℝ | R < |t|}, ‖F t‖ ^ 2 ≤ ∫ t, (1 / 4 + t ^ 2) * ‖F t‖ ^ 2 := by
    rw [← integral_const_mul]
    calc ∫ t in {t : ℝ | R < |t|}, (1 / 4 + R ^ 2) * ‖F t‖ ^ 2
        ≤ ∫ t in {t : ℝ | R < |t|}, (1 / 4 + t ^ 2) * ‖F t‖ ^ 2 := by
          refine setIntegral_mono_on (hF2.integrableOn.const_mul _) h1.integrableOn hmeas fun t ht => ?_
          have h3 : R ^ 2 ≤ t ^ 2 := by
            have ht' : R < |t| := ht
            have := pow_le_pow_left₀ hR ht'.le 2
            rwa [sq_abs] at this
          exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
      _ ≤ ∫ t, (1 / 4 + t ^ 2) * ‖F t‖ ^ 2 :=
          setIntegral_le_integral h1 (ae_of_all _ fun t => mul_nonneg (by positivity) (sq_nonneg _))
  rw [le_div_iff₀ hω]
  have hπ : 0 < 1 / (2 * π) := by positivity
  calc (1 / (2 * π) * ∫ t in {t : ℝ | R < |t|}, ‖F t‖ ^ 2) * (1 / 4 + R ^ 2)
      = 1 / (2 * π) * ((1 / 4 + R ^ 2) * ∫ t in {t : ℝ | R < |t|}, ‖F t‖ ^ 2) := by ring
    _ ≤ 1 / (2 * π) * ∫ t, (1 / 4 + t ^ 2) * ‖F t‖ ^ 2 := mul_le_mul_of_nonneg_left hle hπ.le
    _ ≤ _ := h2

end RH.WaveSystem.TrackL2
