import Vendor.Whole.Dec18.SethWilsonNotes.Seth.RectWilsonUnrestrictedPurity4d.WilsonUnrestrictedCapstone4D
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.RectWilsonUnrestrictedPurity4d.MidSliceHellinger
set_option autoImplicit false
set_option relaxedAutoImplicit false
/-! # Track C: 4D Rectangular `SU(2)` Wilson Mid-Slice Hellinger Equivalence & Refinement Capstone
Isolates the first missing weak-coupling normalized partition-ratio estimate `(H-MID)` on the
unrestricted 4D rectangular `SU(2)` Wilson lattice (`β ≥ 0`, `L₀ = 2m ≥ 2`), keeping both periodic
arcs (`0 → m`, `m → 2m`) and the exact finite-`N` thermal remainder:
- `wilson_midSlice_hellinger_identity`: exact `1 - P_β(Lsp; 2m) = E_{ρ_{2m}^⊗2}[2 H² - H⁴]`.
- `wilson_purity_deficit_equiv_hellinger`: bi-Lipschitz `E[H²] ≤ 1 - P_β ≤ 2 E[H²] ≤ 2 E[d_TV]`.
- `wilson_physical_rate_and_cov_of_midSlice_hellinger`: conditional bridge from `(H-MID)` with
  `a * (2m) ≤ C_phys` to uniform physical-scale mass gap + both-arcs/thermal-error covariance.
Scope: `clay_complete = false`; `(H-MID)` in Regime II remains OPEN. -/
noncomputable section
open MeasureTheory
open YMCentre.IR.CoupledPurityDoubling4D (CoupledBoxData)
open YMCentre.Spectral (PosSpectrum)
namespace YMCentre.Unrestricted

/-- Exact mid-slice Hellinger identity on the unrestricted 4D rectangular `SU(2)` Wilson box `Lsp × (2m)` (`β ≥ 0`). -/
theorem wilson_midSlice_hellinger_identity (β : ℝ) (hβ : 0 ≤ β) (Lsp : Fin 3 → ℕ) [∀ i, NeZero (Lsp i)]
    {m : ℕ} (hm : 1 ≤ m) :
    let K := uWilsonTransferKernel β Lsp; let μ := uSliceHaar Lsp
    1 - (wilsonCoupledBox4D_unrestricted β hβ).purityLast Lsp (2 * m) =
      ∫ x, ∫ y, sliceMarginalDensity μ K m x * sliceMarginalDensity μ K m y *
        (2 * midSliceHellingerSq μ K m x y - midSliceHellingerSq μ K m x y ^ 2) ∂μ ∂μ := by
  intro K μ
  let : NeZero (2 * m) := ⟨by omega⟩; let : NeZero (2 * (2 * m)) := ⟨by omega⟩
  have h1 : (wilsonCoupledBox4D_unrestricted β hβ).Z (Fin.snoc Lsp (2 * m)) = fIteratedTrace μ K (2 * m) := by
    rw [wilsonCoupledBox4D_unrestricted_Z, uRectWilsonZ_eq_cyclic_trace, uCyclic_trace_eq_fIteratedTrace μ K (2 * m) (by omega)]
  have h2 : (wilsonCoupledBox4D_unrestricted β hβ).Z (Fin.snoc Lsp (2 * (2 * m))) = fIteratedTrace μ K (2 * (2 * m)) := by
    rw [wilsonCoupledBox4D_unrestricted_Z, uRectWilsonZ_eq_cyclic_trace, uCyclic_trace_eq_fIteratedTrace μ K (2 * (2 * m)) (by omega)]
  unfold CoupledBoxData.purityLast; rw [h1, h2]
  exact kernel_midSlice_hellinger_identity μ (uWilsonTransferKernel_pos β Lsp) (wilsonFeatureData β hβ Lsp).symm hm

/-- Exact two-sided bi-Lipschitz equivalence between the 4D Wilson one-box purity deficit `u₀ = 1 - P_β(Lsp; 2m)`
and the antipodal mid-slice Hellinger expectation (plus upper bound by `2 * E[d_TV]`). -/
theorem wilson_purity_deficit_equiv_hellinger (β : ℝ) (hβ : 0 ≤ β) (Lsp : Fin 3 → ℕ) [∀ i, NeZero (Lsp i)]
    {m : ℕ} (hm : 1 ≤ m) :
    let K := uWilsonTransferKernel β Lsp; let μ := uSliceHaar Lsp
    let u₀ := 1 - (wilsonCoupledBox4D_unrestricted β hβ).purityLast Lsp (2 * m)
    let EH2 := ∫ x, ∫ y, sliceMarginalDensity μ K m x * sliceMarginalDensity μ K m y * midSliceHellingerSq μ K m x y ∂μ ∂μ
    let ETV := ∫ x, ∫ y, sliceMarginalDensity μ K m x * sliceMarginalDensity μ K m y * midSliceTV μ K m x y ∂μ ∂μ
    EH2 ≤ u₀ ∧ u₀ ≤ 2 * EH2 ∧ u₀ ≤ 2 * ETV := by
  intro K μ u₀ EH2 ETV
  have hKpos := uWilsonTransferKernel_pos β Lsp; have hKsym := (wilsonFeatureData β hβ Lsp).symm
  have hK2_pos := fKernelPow_pos μ hKpos (2 * m - 1)
  have hZ_pos : 0 < fIteratedTrace μ K (2 * m) := by
    unfold fIteratedTrace; have hc : Continuous fun x => fKernelPow μ K (2 * m - 1) (x, x) := (fKernelPow μ K (2 * m - 1)).continuous.comp (continuous_id.prodMk continuous_id)
    exact integral_pos_of_integrable_nonneg_nonzero hc (cont_int μ hc) (fun x => (hK2_pos x x).le) (hK2_pos (fun _ _ => 1) (fun _ _ => 1)).ne'
  have hρ_nn : ∀ x, 0 ≤ sliceMarginalDensity μ K m x := fun x => div_nonneg (hK2_pos x x).le hZ_pos.le
  have hH_cont : Continuous fun p : USliceConfig Lsp × USliceConfig Lsp => midSliceHellingerSq μ K m p.1 p.2 := by
    have heq : (fun p : USliceConfig Lsp × USliceConfig Lsp => midSliceHellingerSq μ K m p.1 p.2) =
        fun p => 1 - fKernelPow μ K (2 * m - 1) (p.1, p.2) / Real.sqrt (fKernelPow μ K (2 * m - 1) (p.1, p.1) * fKernelPow μ K (2 * m - 1) (p.2, p.2)) :=
      funext fun p => by linarith [midSlice_bc_eq μ hKpos hKsym hm p.1 p.2]
    rw [heq]; refine continuous_const.sub ((fKernelPow μ K (2 * m - 1)).continuous.div ?_ fun p => (Real.sqrt_pos.2 (mul_pos (hK2_pos p.1 p.1) (hK2_pos p.2 p.2))).ne')
    exact (((fKernelPow μ K (2 * m - 1)).continuous.comp (continuous_fst.prodMk continuous_fst)).mul ((fKernelPow μ K (2 * m - 1)).continuous.comp (continuous_snd.prodMk continuous_snd))).sqrt
  have hTV_cont : Continuous fun p : USliceConfig Lsp × USliceConfig Lsp => midSliceTV μ K m p.1 p.2 := by
    refine continuous_const.mul ?_
    let f : (USliceConfig Lsp × USliceConfig Lsp) → USliceConfig Lsp → ℝ := fun p z => |midSliceDensity μ K m p.1 z - midSliceDensity μ K m p.2 z|
    have hf : Continuous (Function.uncurry f) := by
      have hc1 : Continuous fun q : (USliceConfig Lsp × USliceConfig Lsp) × USliceConfig Lsp => midSliceDensity μ K m q.1.1 q.2 :=
        (((fKernelPow μ K (m - 1)).continuous.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)).pow 2).div
          ((fKernelPow μ K (2 * m - 1)).continuous.comp ((continuous_fst.comp continuous_fst).prodMk (continuous_fst.comp continuous_fst))) fun q => (hK2_pos q.1.1 q.1.1).ne'
      have hc2 : Continuous fun q : (USliceConfig Lsp × USliceConfig Lsp) × USliceConfig Lsp => midSliceDensity μ K m q.1.2 q.2 :=
        (((fKernelPow μ K (m - 1)).continuous.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd)).pow 2).div
          ((fKernelPow μ K (2 * m - 1)).continuous.comp ((continuous_snd.comp continuous_fst).prodMk (continuous_snd.comp continuous_fst))) fun q => (hK2_pos q.1.2 q.1.2).ne'
      exact (hc1.sub hc2).abs
    let g : C((USliceConfig Lsp × USliceConfig Lsp) × USliceConfig Lsp, ℝ) := ⟨Function.uncurry f, hf⟩
    exact continuous_of_dominated (bound := fun _ => ‖g‖) (fun p => (hf.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
      (fun p => Filter.Eventually.of_forall fun z => ContinuousMap.norm_coe_le_norm g (p, z)) (integrable_const _) (Filter.Eventually.of_forall fun z => hf.comp (continuous_id.prodMk continuous_const))
  have hρ_cont : Continuous (sliceMarginalDensity μ K m) := ((fKernelPow μ K (2 * m - 1)).continuous.comp (continuous_id.prodMk continuous_id)).div_const _
  have hρ2 : Continuous fun p : USliceConfig Lsp × USliceConfig Lsp => sliceMarginalDensity μ K m p.1 * sliceMarginalDensity μ K m p.2 :=
    (hρ_cont.comp continuous_fst).mul (hρ_cont.comp continuous_snd)
  have : SecondCountableTopology (USliceConfig Lsp) := inferInstance; have : BorelSpace (USliceConfig Lsp) := inferInstance
  have hid := wilson_midSlice_hellinger_identity β hβ Lsp hm
  have hu0_prod : u₀ = ∫ p : USliceConfig Lsp × USliceConfig Lsp, sliceMarginalDensity μ K m p.1 * sliceMarginalDensity μ K m p.2 *
      (2 * midSliceHellingerSq μ K m p.1 p.2 - midSliceHellingerSq μ K m p.1 p.2 ^ 2) ∂(μ.prod μ) :=
    hid.trans (integral_prod _ (cont_int (μ.prod μ) (hρ2.mul ((continuous_const.mul hH_cont).sub (hH_cont.pow 2))))).symm
  have hEH2_prod : EH2 = ∫ p : USliceConfig Lsp × USliceConfig Lsp, sliceMarginalDensity μ K m p.1 * sliceMarginalDensity μ K m p.2 * midSliceHellingerSq μ K m p.1 p.2 ∂(μ.prod μ) :=
    (integral_prod _ (cont_int (μ.prod μ) (hρ2.mul hH_cont))).symm
  have hETV_prod : ETV = ∫ p : USliceConfig Lsp × USliceConfig Lsp, sliceMarginalDensity μ K m p.1 * sliceMarginalDensity μ K m p.2 * midSliceTV μ K m p.1 p.2 ∂(μ.prod μ) :=
    (integral_prod _ (cont_int (μ.prod μ) (hρ2.mul hTV_cont))).symm
  rw [hu0_prod, hEH2_prod, hETV_prod, ← integral_const_mul, ← integral_const_mul]
  refine ⟨integral_mono (cont_int (μ.prod μ) (hρ2.mul hH_cont)) (cont_int (μ.prod μ) (hρ2.mul ((continuous_const.mul hH_cont).sub (hH_cont.pow 2)))) fun p => ?_,
    integral_mono (cont_int (μ.prod μ) (hρ2.mul ((continuous_const.mul hH_cont).sub (hH_cont.pow 2)))) ((cont_int (μ.prod μ) (hρ2.mul hH_cont)).const_mul 2) fun p => ?_,
    integral_mono (cont_int (μ.prod μ) (hρ2.mul ((continuous_const.mul hH_cont).sub (hH_cont.pow 2)))) ((cont_int (μ.prod μ) (hρ2.mul hTV_cont)).const_mul 2) fun p => ?_⟩
  · obtain ⟨h0, h1, _⟩ := midSliceHellingerSq_bounds μ hKpos hKsym hm p.1 p.2
    exact mul_le_mul_of_nonneg_left (by nlinarith) (mul_nonneg (hρ_nn p.1) (hρ_nn p.2))
  · obtain ⟨h0, _, _⟩ := midSliceHellingerSq_bounds μ hKpos hKsym hm p.1 p.2
    calc _ ≤ sliceMarginalDensity μ K m p.1 * sliceMarginalDensity μ K m p.2 * (2 * midSliceHellingerSq μ K m p.1 p.2) :=
          mul_le_mul_of_nonneg_left (by nlinarith) (mul_nonneg (hρ_nn p.1) (hρ_nn p.2))
      _ = 2 * (sliceMarginalDensity μ K m p.1 * sliceMarginalDensity μ K m p.2 * midSliceHellingerSq μ K m p.1 p.2) := by ring
  · obtain ⟨h0, _, htv⟩ := midSliceHellingerSq_bounds μ hKpos hKsym hm p.1 p.2
    calc _ ≤ sliceMarginalDensity μ K m p.1 * sliceMarginalDensity μ K m p.2 * (2 * midSliceTV μ K m p.1 p.2) :=
          mul_le_mul_of_nonneg_left (by nlinarith) (mul_nonneg (hρ_nn p.1) (hρ_nn p.2))
      _ = 2 * (sliceMarginalDensity μ K m p.1 * sliceMarginalDensity μ K m p.2 * midSliceTV μ K m p.1 p.2) := by ring

/-- Conditional weak-coupling refinement bridge from the first missing normalized partition-ratio estimate `(H-MID)`:
bounding `E_{ρ_{2m}^⊗2}[H²(p_X, p_Y)] ≤ θ / 160` on `(4m)³ × (2m)` with `a * (2m) ≤ C_phys` implies `80 u₀ ≤ θ < 1`,
uniform physical-scale spectral gap on all larger boxes `L i ≥ 4m`, and explicit both-arcs + thermal-error covariance. -/
theorem wilson_physical_rate_and_cov_of_midSlice_hellinger {β a θ C_phys : ℝ} (hβ : 0 ≤ β) (ha : 0 < a)
    {m : ℕ} [NeZero (4 * m)] (hm : 1 ≤ m) (hθ0 : 0 < θ) (hθ1 : θ < 1) (hC : 0 < C_phys) (haL : a * ((2 * m : ℕ) : ℝ) ≤ C_phys)
    (hHmid : ∫ x, ∫ y, sliceMarginalDensity (uSliceHaar (fun _ => 4 * m)) (uWilsonTransferKernel β (fun _ => 4 * m)) m x *
        sliceMarginalDensity (uSliceHaar (fun _ => 4 * m)) (uWilsonTransferKernel β (fun _ => 4 * m)) m y *
        midSliceHellingerSq (uSliceHaar (fun _ => 4 * m)) (uWilsonTransferKernel β (fun _ => 4 * m)) m x y
        ∂(uSliceHaar (fun _ => 4 * m)) ∂(uSliceHaar (fun _ => 4 * m)) ≤ θ / 160)
    (L : Fin 3 → ℕ) [∀ i, NeZero (L i)] (hL : ∀ i, 4 * m ≤ L i) :
    let s := specOfFeature (uSliceHaar L) (wilsonFeatureData β hβ L) (integral_uWilsonTransferKernel_pos β L)
    80 * (1 - (wilsonCoupledBox4D_unrestricted β hβ).purityLast (fun _ => 4 * m) (2 * m)) ≤ θ ∧
      (0 < -Real.log θ / C_phys ∧ s.lam 1 < s.lam 0 ∧ (0 < s.lam 1 → -Real.log θ / C_phys ≤ (-Real.log (s.lam 1 / s.lam 0)) / a)) ∧
      ∀ {N t : ℕ} [NeZero N], 2 ≤ N → 1 ≤ t → t < N → ∀ f g : C(USliceConfig L, ℝ),
        |uWilsonTwoSliceCov β L N t f g| ≤
          ((s.lam 1 / s.lam 0) ^ t + (s.lam 1 / s.lam 0) ^ (N - t) + (1 - s.purity N) / s.purity N) *
            (Real.sqrt (uWilsonSliceVar β L N f) * Real.sqrt (uWilsonSliceVar β L N g)) +
          (1 - s.purity N) * (‖f - ContinuousMap.const (USliceConfig L) (uWilsonSliceExp β L N f)‖ *
            ‖g - ContinuousMap.const (USliceConfig L) (uWilsonSliceExp β L N g)‖) := by
  intro s
  have h4m : (fun _ : Fin 3 => 2 * (2 * m)) = fun _ : Fin 3 => 4 * m := funext fun _ => by omega
  have heq := (wilson_purity_deficit_equiv_hellinger β hβ (fun _ => 4 * m) hm).2.1
  have h80 : 80 * (1 - (wilsonCoupledBox4D_unrestricted β hβ).purityLast (fun _ => 4 * m) (2 * m)) ≤ θ := by linarith
  have hs_Z : ∀ n, 2 ≤ n → (wilsonCoupledBox4D_unrestricted β hβ).Z (Fin.snoc L n) = s.Z n := fun n hn => by
    let : NeZero n := ⟨by omega⟩
    rw [wilsonCoupledBox4D_unrestricted_Z, uRectWilsonZ_eq_cyclic_trace, uCyclic_trace_eq_fIteratedTrace (uSliceHaar L) (uWilsonTransferKernel β L) n hn,
      fIteratedTrace_eq_Z (uSliceHaar L) (wilsonFeatureData β hβ L) (integral_uWilsonTransferKernel_pos β L) hn]
  have hpurity : 1 - (θ / 80) ≤ (wilsonCoupledBox4D_unrestricted β hβ).purityLast (fun _ => 2 * (2 * m)) (2 * m) := by rw [h4m]; linarith
  refine ⟨h80, wilson_conditional_physical_rate_unrestricted hβ ha (L₀ := 2 * m) (by omega) (by positivity) (by linarith) hθ1 hC haL hpurity L (fun i => by have := hL i; omega) s hs_Z,
    fun {N t} _ hN ht1 htN f g => wilson_periodic_twoSlice_cov_le_unrestricted β hβ L hN ht1 htN f g⟩
end YMCentre.Unrestricted
