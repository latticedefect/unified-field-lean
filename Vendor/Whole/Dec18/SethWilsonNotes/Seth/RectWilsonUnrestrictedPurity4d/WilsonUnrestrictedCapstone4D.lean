import Vendor.Whole.Dec18.SethWilsonNotes.Seth.RectWilsonUnrestrictedPurity4d.SU2HadamardFeatures
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.RectWilsonUnrestrictedPurity4d.FeatureSliceCov
set_option autoImplicit false
set_option relaxedAutoImplicit false
/-! # Unrestricted 4D Rectangular `SU(2)` Wilson Spectral Realization & Periodic Covariance Capstone
ZERO character expansion (`SU2ConvSqrt` / `Toy2D` absent), ZERO strong-coupling witness.
Provides:
- `wilsonCoupledBox4D_unrestricted`: exact `CoupledBoxData 3` for all `β ≥ 0` (exact `StatementsV3`
  diagonal, `1` at `β = 0`, exact multiplicities, zero spectral gap presupposed);
- `wilson_conditional_physical_rate_unrestricted`: conditional physical-rate transfer (`clay_complete = false`;
  Regime II one-box purity `80 u₀ ≤ θ < 1` with `a L₀ ≤ C_phys` open);
- `wilson_periodic_twoSlice_cov_le_unrestricted`: exact both-arcs + thermal-error periodic two-slice
  covariance bound on the actual 4D rectangular `SU(2)` Wilson Gibbs measure. -/
noncomputable section
open MeasureTheory StatementsV3
open scoped Classical
open YMCentre.IR.CoupledPurityDoubling4D (CoupledBoxData)
open YMCentre.Spectral (PosSpectrum)
namespace YMCentre.Unrestricted

/-- Unrestricted 4D rectangular `SU(2)` Wilson `CoupledBoxData 3` for all `β ≥ 0`. -/
def wilsonCoupledBox4D_unrestricted (β : ℝ) (hβ : 0 ≤ β) : CoupledBoxData 3 where
  Z L := if h : ∀ μ, NeZero (L μ) then @uRectWilsonZ β L h else 1
  symm σ L hL := by
    have h1 : ∀ μ, NeZero (L μ) := fun μ => ⟨by have := hL μ; omega⟩
    have h2 : ∀ μ, NeZero ((L ∘ σ) μ) := fun μ => ⟨by change L (σ μ) ≠ 0; have := hL (σ μ); omega⟩
    rw [dif_pos h2, dif_pos h1]
    have hEq : @uRectWilsonZ β (L ∘ σ) h2 = @uRectWilsonZ β (L ∘ σ) (@instUNeZeroComp L h1 σ) := by congr 1
    rw [hEq]; exact @uRectWilsonZ_perm β σ L h1
  spec Lsp hLsp := by
    let : ∀ i, NeZero (Lsp i) := fun i => ⟨by have := hLsp i; omega⟩
    refine ⟨specOfFeature (uSliceHaar Lsp) (wilsonFeatureData β hβ Lsp) (integral_uWilsonTransferKernel_pos β Lsp), fun n hn => ?_⟩
    let : NeZero n := ⟨by omega⟩
    have hsn : ∀ μ, NeZero ((Fin.snoc Lsp n : Fin 4 → ℕ) μ) := instUNeZeroSnoc Lsp n
    rw [dif_pos hsn]
    rw [uRectWilsonZ_eq_cyclic_trace β Lsp n,
      uCyclic_trace_eq_fIteratedTrace (uSliceHaar Lsp) (uWilsonTransferKernel β Lsp) n hn,
      fIteratedTrace_eq_Z (uSliceHaar Lsp) (wilsonFeatureData β hβ Lsp) (integral_uWilsonTransferKernel_pos β Lsp) hn]

lemma wilsonCoupledBox4D_unrestricted_Z (β : ℝ) (hβ : 0 ≤ β) (L : Fin 4 → ℕ) [hL : ∀ μ, NeZero (L μ)] :
    (wilsonCoupledBox4D_unrestricted β hβ).Z L = uRectWilsonZ β L := by
  change (if h : ∀ μ, NeZero (L μ) then @uRectWilsonZ β L h else 1) = _; rw [dif_pos hL]

theorem wilsonCoupledBox4D_unrestricted_diag (β : ℝ) (hβ : 0 ≤ β) (M : ℕ) (hM : 2 ≤ M) :
    (wilsonCoupledBox4D_unrestricted β hβ).Z (fun _ => M) = @StatementsV3.wilsonPartitionFunction 2 M ⟨by omega⟩ β := by
  let : NeZero M := ⟨by omega⟩; let : ∀ _ : Fin 4, NeZero M := fun _ => inferInstance
  rw [wilsonCoupledBox4D_unrestricted_Z β hβ (fun _ => M), uRectWilsonZ_diag β M]

theorem wilsonCoupledBox4D_unrestricted_zero (L : Fin 4 → ℕ) (hL : ∀ i, 2 ≤ L i) :
    (wilsonCoupledBox4D_unrestricted 0 le_rfl).Z L = 1 := by
  let : ∀ μ, NeZero (L μ) := fun μ => ⟨by have := hL μ; omega⟩
  rw [wilsonCoupledBox4D_unrestricted_Z 0 le_rfl L, uRectWilsonZ_zero L]

/-- Unrestricted conditional physical-rate transfer (`clay_complete = false`; Regime II open). -/
theorem wilson_conditional_physical_rate_unrestricted {β a : ℝ} (hβ : 0 ≤ β) (ha : 0 < a) {L₀ : ℕ} (hL₀ : 2 ≤ L₀)
    {u₀ θ C_phys : ℝ} (hu₀ : 0 < u₀) (hθ : 80 * u₀ ≤ θ) (hθ1 : θ < 1) (hC : 0 < C_phys) (haL : a * (L₀ : ℝ) ≤ C_phys)
    (hpurity : 1 - u₀ ≤ (wilsonCoupledBox4D_unrestricted β hβ).purityLast (fun _ => 2 * L₀) L₀)
    (L : Fin 3 → ℕ) (hL : ∀ i, 2 * L₀ ≤ L i) (s : PosSpectrum)
    (hs : ∀ n, 2 ≤ n → (wilsonCoupledBox4D_unrestricted β hβ).Z (Fin.snoc L n) = s.Z n) :
    0 < -Real.log θ / C_phys ∧ s.lam 1 < s.lam 0 ∧ (0 < s.lam 1 → -Real.log θ / C_phys ≤ (-Real.log (s.lam 1 / s.lam 0)) / a) := by
  have hu_lt : u₀ < 1 / 80 := by linarith
  have h80u : 0 < 80 * u₀ := by linarith
  have hθ0 : 0 < θ := by linarith
  have hnum : 0 < -Real.log θ := neg_pos.mpr (Real.log_neg hθ0 hθ1)
  have hL0R : (0 : ℝ) < (L₀ : ℝ) := Nat.cast_pos.mpr (by omega)
  obtain ⟨_, hlt, _, hgap⟩ := (wilsonCoupledBox4D_unrestricted β hβ).uniform_gap_4D hL₀ hu₀ hu_lt hpurity L hL s hs
  refine ⟨div_pos hnum hC, hlt, fun h1 => ?_⟩
  have hlog : -Real.log θ ≤ -Real.log (80 * u₀) := neg_le_neg (Real.log_le_log h80u hθ)
  calc -Real.log θ / C_phys ≤ -Real.log θ / (a * (L₀ : ℝ)) := div_le_div_of_nonneg_left hnum.le (mul_pos ha hL0R) haL
    _ = (-Real.log θ / (L₀ : ℝ)) / a := by rw [div_div, mul_comm (L₀ : ℝ) a]
    _ ≤ (-Real.log (80 * u₀) / (L₀ : ℝ)) / a := div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hlog hL0R.le) ha.le
    _ ≤ (-Real.log (s.lam 1 / s.lam 0)) / a := div_le_div_of_nonneg_right (hgap h1) ha.le

private lemma cont_int_uRect {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] {f : URectConfig L → ℝ} (hf : Continuous f) :
    Integrable f (uRectHaar L) :=
  (integrable_const ‖(⟨f, hf⟩ : C(URectConfig L, ℝ))‖).mono' hf.aestronglyMeasurable
    (Filter.Eventually.of_forall fun z => ContinuousMap.norm_coe_le_norm ⟨f, hf⟩ z)

def uWilsonSliceExp (β : ℝ) (Lsp : Fin 3 → ℕ) [∀ i, NeZero (Lsp i)] (N : ℕ) [NeZero N] (f : C(USliceConfig Lsp, ℝ)) : ℝ :=
  (∫ U, f (uRectSliceAt U 0) * Real.exp (-uRectWilsonAction β (Fin.snoc Lsp N) U) ∂(uRectHaar (Fin.snoc Lsp N))) / uRectWilsonZ β (Fin.snoc Lsp N)

def uWilsonSliceVar (β : ℝ) (Lsp : Fin 3 → ℕ) [∀ i, NeZero (Lsp i)] (N : ℕ) [NeZero N] (f : C(USliceConfig Lsp, ℝ)) : ℝ :=
  uWilsonSliceExp β Lsp N ((f - ContinuousMap.const (USliceConfig Lsp) (uWilsonSliceExp β Lsp N f)) ^ 2)

def uWilsonTwoSliceCov (β : ℝ) (Lsp : Fin 3 → ℕ) [∀ i, NeZero (Lsp i)] (N t : ℕ) [NeZero N] (f g : C(USliceConfig Lsp, ℝ)) : ℝ :=
  let fc := f - ContinuousMap.const (USliceConfig Lsp) (uWilsonSliceExp β Lsp N f)
  let gc := g - ContinuousMap.const (USliceConfig Lsp) (uWilsonSliceExp β Lsp N g)
  (∫ U, fc (uRectSliceAt U 0) * gc (uRectSliceAt U (t : ZMod N)) * Real.exp (-uRectWilsonAction β (Fin.snoc Lsp N) U) ∂(uRectHaar (Fin.snoc Lsp N))) / uRectWilsonZ β (Fin.snoc Lsp N)

/-- Unrestricted both-arcs + thermal-error periodic two-slice covariance bound on 4D rectangular `SU(2)` Wilson. -/
theorem wilson_periodic_twoSlice_cov_le_unrestricted (β : ℝ) (hβ : 0 ≤ β) (Lsp : Fin 3 → ℕ) [∀ i, NeZero (Lsp i)]
    {N t : ℕ} [NeZero N] (hN : 2 ≤ N) (ht1 : 1 ≤ t) (htN : t < N) (f g : C(USliceConfig Lsp, ℝ)) :
    let s := specOfFeature (uSliceHaar Lsp) (wilsonFeatureData β hβ Lsp) (integral_uWilsonTransferKernel_pos β Lsp)
    |uWilsonTwoSliceCov β Lsp N t f g| ≤
      ((s.lam 1 / s.lam 0) ^ t + (s.lam 1 / s.lam 0) ^ (N - t) + (1 - s.purity N) / s.purity N) *
        (Real.sqrt (uWilsonSliceVar β Lsp N f) * Real.sqrt (uWilsonSliceVar β Lsp N g)) +
      (1 - s.purity N) * (‖f - ContinuousMap.const (USliceConfig Lsp) (uWilsonSliceExp β Lsp N f)‖ *
        ‖g - ContinuousMap.const (USliceConfig Lsp) (uWilsonSliceExp β Lsp N g)‖) := by
  intro s
  set fd := wilsonFeatureData β hβ Lsp; set hpos := integral_uWilsonTransferKernel_pos β Lsp
  set fc : C(USliceConfig Lsp, ℝ) := f - ContinuousMap.const (USliceConfig Lsp) (uWilsonSliceExp β Lsp N f)
  set gc : C(USliceConfig Lsp, ℝ) := g - ContinuousMap.const (USliceConfig Lsp) (uWilsonSliceExp β Lsp N g)
  have hZeq : uRectWilsonZ β (Fin.snoc Lsp N) = s.Z N := by
    rw [uRectWilsonZ_eq_cyclic_trace β Lsp N, uCyclic_trace_eq_fIteratedTrace (uSliceHaar Lsp) (uWilsonTransferKernel β Lsp) N hN, fIteratedTrace_eq_Z (uSliceHaar Lsp) fd hpos hN]
  have hZpos : 0 < uRectWilsonZ β (Fin.snoc Lsp N) := by rw [hZeq]; exact s.Z_pos (by omega)
  have h1 : ∀ h : C(USliceConfig Lsp, ℝ),
      ∫ U, h (uRectSliceAt U 0) * Real.exp (-uRectWilsonAction β (Fin.snoc Lsp N) U) ∂(uRectHaar (Fin.snoc Lsp N)) =
        ∫ s' : ZMod N → USliceConfig Lsp, h (s' 0) * ∏ τ : ZMod N, uWilsonTransferKernel β Lsp (s' τ, s' (τ + 1)) ∂(Measure.pi fun _ => uSliceHaar Lsp) := fun h =>
    uRectWilson_slice_integral β Lsp N (fun s' => h (s' 0)) (h.continuous.comp (continuous_apply 0))
  have hcentered : ∀ h : C(USliceConfig Lsp, ℝ),
      ∫ s' : ZMod N → USliceConfig Lsp, (h - ContinuousMap.const (USliceConfig Lsp) (uWilsonSliceExp β Lsp N h)) (s' 0) *
        ∏ τ : ZMod N, uWilsonTransferKernel β Lsp (s' τ, s' (τ + 1)) ∂(Measure.pi fun _ => uSliceHaar Lsp) = 0 := fun h => by
    rw [← h1]
    have hsub : ∀ U : URectConfig (Fin.snoc Lsp N), (h - ContinuousMap.const (USliceConfig Lsp) (uWilsonSliceExp β Lsp N h)) (uRectSliceAt U 0) * Real.exp (-uRectWilsonAction β (Fin.snoc Lsp N) U) =
        h (uRectSliceAt U 0) * Real.exp (-uRectWilsonAction β (Fin.snoc Lsp N) U) - uWilsonSliceExp β Lsp N h * Real.exp (-uRectWilsonAction β (Fin.snoc Lsp N) U) := fun U => by simp only [ContinuousMap.sub_apply, ContinuousMap.const_apply]; ring
    have hB := continuous_uRectBoltz β (Fin.snoc Lsp N); have hS : Continuous fun U : URectConfig (Fin.snoc Lsp N) => uRectSliceAt U 0 := continuous_uRectSliceAt 0
    have hi1 : Integrable (fun U : URectConfig (Fin.snoc Lsp N) => h (uRectSliceAt U 0) * Real.exp (-uRectWilsonAction β (Fin.snoc Lsp N) U)) (uRectHaar (Fin.snoc Lsp N)) := cont_int_uRect ((h.continuous.comp hS).mul hB)
    have hi2 : Integrable (fun U : URectConfig (Fin.snoc Lsp N) => uWilsonSliceExp β Lsp N h * Real.exp (-uRectWilsonAction β (Fin.snoc Lsp N) U)) (uRectHaar (Fin.snoc Lsp N)) := (cont_int_uRect hB).const_mul _
    simp_rw [hsub]; rw [integral_sub hi1 hi2, integral_const_mul]
    change ∫ U, h (uRectSliceAt U 0) * Real.exp (-uRectWilsonAction β (Fin.snoc Lsp N) U) ∂(uRectHaar (Fin.snoc Lsp N)) - uWilsonSliceExp β Lsp N h * uRectWilsonZ β (Fin.snoc Lsp N) = 0
    unfold uWilsonSliceExp; rw [div_mul_cancel₀ _ hZpos.ne', sub_self]
  have hcov : uWilsonTwoSliceCov β Lsp N t f g =
      (∫ s' : ZMod N → USliceConfig Lsp, fc (s' 0) * gc (s' (t : ZMod N)) * ∏ τ : ZMod N, uWilsonTransferKernel β Lsp (s' τ, s' (τ + 1)) ∂(Measure.pi fun _ => uSliceHaar Lsp)) / s.Z N := by
    unfold uWilsonTwoSliceCov; dsimp only; rw [← hZeq]; congr 1
    exact uRectWilson_slice_integral β Lsp N (fun s' => fc (s' 0) * gc (s' (t : ZMod N))) ((fc.continuous.comp (continuous_apply 0)).mul (gc.continuous.comp (continuous_apply (t : ZMod N))))
  have hvarF : uWilsonSliceVar β Lsp N f = (∫ s' : ZMod N → USliceConfig Lsp, fc (s' 0) ^ 2 * ∏ τ : ZMod N, uWilsonTransferKernel β Lsp (s' τ, s' (τ + 1)) ∂(Measure.pi fun _ => uSliceHaar Lsp)) / s.Z N := by
    change (∫ U, (fc ^ 2) (uRectSliceAt U 0) * Real.exp (-uRectWilsonAction β (Fin.snoc Lsp N) U) ∂(uRectHaar (Fin.snoc Lsp N))) / uRectWilsonZ β (Fin.snoc Lsp N) = _
    rw [← hZeq, h1 (fc ^ 2)]; simp_rw [ContinuousMap.pow_apply]
  have hvarG : uWilsonSliceVar β Lsp N g = (∫ s' : ZMod N → USliceConfig Lsp, gc (s' 0) ^ 2 * ∏ τ : ZMod N, uWilsonTransferKernel β Lsp (s' τ, s' (τ + 1)) ∂(Measure.pi fun _ => uSliceHaar Lsp)) / s.Z N := by
    change (∫ U, (gc ^ 2) (uRectSliceAt U 0) * Real.exp (-uRectWilsonAction β (Fin.snoc Lsp N) U) ∂(uRectHaar (Fin.snoc Lsp N))) / uRectWilsonZ β (Fin.snoc Lsp N) = _
    rw [← hZeq, h1 (gc ^ 2)]; simp_rw [ContinuousMap.pow_apply]
  rw [hcov, hvarF, hvarG]
  exact periodic_feature_cov_le (uSliceHaar Lsp) fd hpos fc gc hN ht1 htN (hcentered f) (hcentered g)
end YMCentre.Unrestricted
