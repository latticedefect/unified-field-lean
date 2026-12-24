import Vendor.Whole.Dec18.SethWilsonNotes.Seth.Statements
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.RectWilsonSpectralPurity4d.CompactIntegralKernel
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.RectWilsonSpectralPurity4d.SU2ConvSqrt
import Mathlib.MeasureTheory.Integral.Pi
/-! # Rectangular 4D `SU(2)` Wilson Torus & Transfer Kernel (`YMCentre/Spectral/RectangularWilsonBase.lean`)
Module D1 of the 4D rectangular Wilson spectral realization packet. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
namespace YMCentre.Spectral
open StatementsV3 MeasureTheory YMCentre.Toy2D
open YMCentre.Compactified (halfReTr)

private lemma cont_integrable {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] {f : X → ℝ} (hf : Continuous f) : Integrable f μ :=
  (integrable_const ‖(⟨f, hf⟩ : C(X, ℝ))‖).mono' hf.aestronglyMeasurable (Filter.Eventually.of_forall fun z => ContinuousMap.norm_coe_le_norm ⟨f, hf⟩ z)
private lemma continuous_integral_snd {X Y : Type*} [TopologicalSpace X] [FirstCountableTopology X] [CompactSpace X]
    [TopologicalSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y] (ν : Measure Y) [IsFiniteMeasure ν]
    {f : X → Y → ℝ} (hf : Continuous (Function.uncurry f)) : Continuous fun x => ∫ y, f x y ∂ν := by
  let g : C(X × Y, ℝ) := ⟨Function.uncurry f, hf⟩
  exact continuous_of_dominated (bound := fun _ => ‖g‖) (fun x => (hf.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    (fun x => Filter.Eventually.of_forall fun y => ContinuousMap.norm_coe_le_norm g (x, y)) (integrable_const _) (Filter.Eventually.of_forall fun y => hf.comp (continuous_id.prodMk continuous_const))
private lemma sum_lt_perm (σ : Equiv.Perm (Fin 4)) (G : Fin 4 → Fin 4 → ℝ) (hG : ∀ a b, G a b = G b a) :
    ∑ μ : Fin 4, ∑ ν ∈ Finset.univ.filter (fun ν : Fin 4 => μ < ν), G (σ μ) (σ ν) = ∑ μ : Fin 4, ∑ ν ∈ Finset.univ.filter (fun ν : Fin 4 => μ < ν), G μ ν := by
  have h2m : ∀ H : Fin 4 → Fin 4 → ℝ, (∀ a b, H a b = H b a) →
      2 * ∑ μ : Fin 4, ∑ ν ∈ Finset.univ.filter (fun ν : Fin 4 => μ < ν), H μ ν = ∑ μ : Fin 4, ∑ ν : Fin 4, H μ ν - ∑ μ : Fin 4, H μ μ := fun H hH => by
    simp only [Fin.sum_univ_four]
    rw [show Finset.univ.filter (fun ν : Fin 4 => (0 : Fin 4) < ν) = {1, 2, 3} by decide, show Finset.univ.filter (fun ν : Fin 4 => (1 : Fin 4) < ν) = {2, 3} by decide,
      show Finset.univ.filter (fun ν : Fin 4 => (2 : Fin 4) < ν) = {3} by decide, show Finset.univ.filter (fun ν : Fin 4 => (3 : Fin 4) < ν) = ∅ by decide]
    simp only [Finset.sum_insert (show (1 : Fin 4) ∉ ({2, 3} : Finset (Fin 4)) by decide), Finset.sum_insert (show (2 : Fin 4) ∉ ({3} : Finset (Fin 4)) by decide), Finset.sum_singleton, Finset.sum_empty]
    rw [hH 1 0, hH 2 0, hH 3 0, hH 2 1, hH 3 1, hH 3 2]; ring
  have h1 := h2m (fun a b => G (σ a) (σ b)) fun a b => hG _ _; have h2 := h2m G hG
  have h3 : ∑ μ : Fin 4, ∑ ν : Fin 4, G (σ μ) (σ ν) = ∑ μ : Fin 4, ∑ ν : Fin 4, G μ ν :=
    (Finset.sum_congr rfl fun μ _ => Equiv.sum_comp σ (G (σ μ))).trans (Equiv.sum_comp σ fun a => ∑ ν : Fin 4, G a ν)
  have h4 : ∑ μ : Fin 4, G (σ μ) (σ μ) = ∑ μ : Fin 4, G μ μ := Equiv.sum_comp σ fun a => G a a; linarith

/-! ### 1. Rectangular 4D `SU(2)` Periodic Wilson Torus -/
abbrev RectSite (L : Fin 4 → ℕ) : Type := ∀ μ : Fin 4, ZMod (L μ)
abbrev RectConfig (L : Fin 4 → ℕ) : Type := RectSite L → Fin 4 → SUN 2
instance instNeZeroComp (L : Fin 4 → ℕ) [hL : ∀ μ, NeZero (L μ)] (σ : Equiv.Perm (Fin 4)) (μ : Fin 4) : NeZero ((L ∘ σ) μ) := hL (σ μ)
def rectShift {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] (x : RectSite L) (μ : Fin 4) : RectSite L := fun ρ => if h : ρ = μ then h ▸ (x μ + 1) else x ρ
def rectPlaq {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] (U : RectConfig L) (x : RectSite L) (μ ν : Fin 4) : SUN 2 := U x μ * U (rectShift x μ) ν * (U (rectShift x ν) μ)⁻¹ * (U x ν)⁻¹
def rectLocalDensity {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] (U : RectConfig L) (y : RectSite L) : ℝ := ∑ μ : Fin 4, ∑ ν ∈ Finset.univ.filter (fun ν : Fin 4 => μ < ν), (1 - halfReTr (rectPlaq U y μ ν))
def rectWilsonAction (β : ℝ) (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] (U : RectConfig L) : ℝ := β * ∑ x : RectSite L, rectLocalDensity U x
def rectHaar (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] : Measure (RectConfig L) := Measure.pi (fun _ : RectSite L => Measure.pi (fun _ : Fin 4 => sunHaar 2))
instance instIsProbabilityMeasureRectHaar (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] : IsProbabilityMeasure (rectHaar L) := by unfold rectHaar; infer_instance
def rectWilsonZ (β : ℝ) (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] : ℝ := ∫ U, Real.exp (-rectWilsonAction β L U) ∂(rectHaar L)
theorem rectWilsonZ_diag (β : ℝ) (M : ℕ) [NeZero M] : rectWilsonZ β (fun _ => M) = StatementsV3.wilsonPartitionFunction 2 M β := by
  have hshift : ∀ (x : LatticeSite M) (μ : Fin 4), rectShift (L := fun _ => M) x μ = latticeShift x μ := fun x μ => funext fun ρ => by
    by_cases h : ρ = μ
    · subst h; simp [rectShift, latticeShift]
    · simp [rectShift, latticeShift, h]
  simp only [rectWilsonZ, wilsonPartitionFunction, rectWilsonAction, wilsonAction, rectLocalDensity, localWilsonDensity, halfReTr, rectPlaq, plaquetteHolonomy, hshift, Nat.cast_ofNat, rectHaar, latticeHaar]
theorem rectWilsonZ_zero (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] : rectWilsonZ 0 L = 1 := by simp [rectWilsonZ, rectWilsonAction]
private def axisRectSite {L : Fin 4 → ℕ} (σ : Equiv.Perm (Fin 4)) : RectSite (L ∘ σ) ≃ RectSite L := Equiv.piCongrLeft (fun μ => ZMod (L μ)) σ
private lemma axisRectSite_shift {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] (σ : Equiv.Perm (Fin 4)) (x : RectSite (L ∘ σ)) (μ : Fin 4) :
    axisRectSite σ (rectShift x μ) = rectShift (axisRectSite σ x) (σ μ) := by
  apply (axisRectSite σ).symm.injective; rw [Equiv.symm_apply_apply]; funext ν
  change rectShift x μ ν = (Equiv.piCongrLeft (fun ρ => ZMod (L ρ)) σ).symm (rectShift (axisRectSite σ x) (σ μ)) ν; rw [Equiv.piCongrLeft_symm_apply]
  by_cases h : ν = μ
  · subst h; simp [rectShift, axisRectSite, Equiv.piCongrLeft_apply_apply]
  · simp [rectShift, h, σ.injective.ne h, axisRectSite, Equiv.piCongrLeft_apply_apply]
theorem rectWilsonZ_perm (β : ℝ) (σ : Equiv.Perm (Fin 4)) (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] : rectWilsonZ β (L ∘ σ) = rectWilsonZ β L := by
  let eDir := (MeasurableEquiv.piCongrLeft (fun _ : Fin 4 => SUN 2) σ).symm
  let eσ : RectConfig L ≃ᵐ RectConfig (L ∘ σ) := MeasurableEquiv.arrowCongr' (axisRectSite σ).symm eDir
  have hΦ : MeasurePreserving eσ (rectHaar L) (rectHaar (L ∘ σ)) :=
    measurePreserving_arrowCongr' _ _ (axisRectSite σ).symm eDir (fun _ => (measurePreserving_piCongrLeft (fun _ : Fin 4 => sunHaar 2) σ).symm)
  have heσ : ∀ U x μ, eσ U x μ = U (axisRectSite σ x) (σ μ) := fun U x μ => by
    change (Equiv.piCongrLeft (fun _ : Fin 4 => SUN 2) σ).symm (U (axisRectSite σ x)) μ = _; rw [Equiv.piCongrLeft_symm_apply]
  have hplaq : ∀ U x μ ν, rectPlaq (eσ U) x μ ν = rectPlaq U (axisRectSite σ x) (σ μ) (σ ν) := fun U x μ ν => by simp only [rectPlaq, heσ, axisRectSite_shift]
  have hswap : ∀ (U : RectConfig L) y a b, 1 - halfReTr (rectPlaq U y a b) = 1 - halfReTr (rectPlaq U y b a) := fun U y a b => by
    rw [show rectPlaq U y b a = (rectPlaq U y a b)⁻¹ by simp only [rectPlaq, mul_inv_rev, inv_inv, mul_assoc], halfReTr_inv]
  have hact : ∀ U : RectConfig L, rectWilsonAction β (L ∘ σ) (eσ U) = rectWilsonAction β L U := fun U => by
    unfold rectWilsonAction rectLocalDensity; congr 1
    exact (Finset.sum_congr rfl fun x _ => by simp_rw [hplaq]; exact sum_lt_perm σ (fun a b => 1 - halfReTr (rectPlaq U (axisRectSite σ x) a b)) (hswap U _)).trans (Equiv.sum_comp (axisRectSite σ) _)
  rw [rectWilsonZ, ← hΦ.integral_comp']; simp_rw [hact]; rfl

/-! ### 2. 3D Spatial Slice, Square-Root Kernel & Exact Transfer Kernel -/
abbrev SpatialSite (Lsp : Fin 3 → ℕ) : Type := ∀ i : Fin 3, ZMod (Lsp i)
abbrev SliceConfig (Lsp : Fin 3 → ℕ) : Type := SpatialSite Lsp → Fin 3 → SUN 2
abbrev GaugeSlice (Lsp : Fin 3 → ℕ) : Type := SpatialSite Lsp → SUN 2
def sliceHaar (Lsp : Fin 3 → ℕ) [∀ i, NeZero (Lsp i)] : Measure (SliceConfig Lsp) := Measure.pi (fun _ : SpatialSite Lsp => Measure.pi (fun _ : Fin 3 => sunHaar 2))
def gaugeHaar (Lsp : Fin 3 → ℕ) [∀ i, NeZero (Lsp i)] : Measure (GaugeSlice Lsp) := Measure.pi (fun _ : SpatialSite Lsp => sunHaar 2)
instance instIsProbabilityMeasureSliceHaar (Lsp : Fin 3 → ℕ) [∀ i, NeZero (Lsp i)] : IsProbabilityMeasure (sliceHaar Lsp) := by unfold sliceHaar; infer_instance
instance instIsOpenPosMeasureSliceHaar (Lsp : Fin 3 → ℕ) [∀ i, NeZero (Lsp i)] : Measure.IsOpenPosMeasure (sliceHaar Lsp) := by unfold sliceHaar; infer_instance
instance instIsProbabilityMeasureGaugeHaar (Lsp : Fin 3 → ℕ) [∀ i, NeZero (Lsp i)] : IsProbabilityMeasure (gaugeHaar Lsp) := by unfold gaugeHaar; infer_instance
instance instIsOpenPosMeasureGaugeHaar (Lsp : Fin 3 → ℕ) [∀ i, NeZero (Lsp i)] : Measure.IsOpenPosMeasure (gaugeHaar Lsp) := by unfold gaugeHaar; infer_instance
instance instIsMulRightInvariantGaugeHaar (Lsp : Fin 3 → ℕ) [∀ i, NeZero (Lsp i)] : Measure.IsMulRightInvariant (gaugeHaar Lsp) := by unfold gaugeHaar; infer_instance
instance instNeZeroSnoc (Lsp : Fin 3 → ℕ) [hL : ∀ i, NeZero (Lsp i)] (n : ℕ) [hn : NeZero n] (μ : Fin 4) : NeZero ((Fin.snoc Lsp n : Fin 4 → ℕ) μ) :=
  Fin.lastCases (by rw [Fin.snoc_last]; exact hn) (fun i => by rw [Fin.snoc_castSucc]; exact hL i) μ
def spatialShift {Lsp : Fin 3 → ℕ} [∀ i, NeZero (Lsp i)] (x : SpatialSite Lsp) (j : Fin 3) : SpatialSite Lsp := fun i => if h : i = j then h ▸ (x j + 1) else x i
def spatialPlaq {Lsp : Fin 3 → ℕ} [∀ i, NeZero (Lsp i)] (U : SliceConfig Lsp) (x : SpatialSite Lsp) (i j : Fin 3) : SUN 2 := U x i * U (spatialShift x i) j * (U (spatialShift x j) i)⁻¹ * (U x j)⁻¹
def spatialHalfWeight (β : ℝ) (Lsp : Fin 3 → ℕ) [∀ i, NeZero (Lsp i)] (U : SliceConfig Lsp) : ℝ :=
  Real.exp (-(β / 2) * ∑ x : SpatialSite Lsp, ∑ i : Fin 3, ∑ j ∈ Finset.univ.filter (fun j : Fin 3 => i < j), (1 - halfReTr (spatialPlaq U x i j)))
private def tempPlaq {Lsp : Fin 3 → ℕ} [∀ i, NeZero (Lsp i)] (U V : SliceConfig Lsp) (W : GaugeSlice Lsp) (x : SpatialSite Lsp) (j : Fin 3) : SUN 2 := U x j * W (spatialShift x j) * (V x j)⁻¹ * (W x)⁻¹
private lemma cont_link {A : Type*} [TopologicalSpace A] {Lsp : Fin 3 → ℕ} {g : A → SliceConfig Lsp} (hg : Continuous g) (x : SpatialSite Lsp) (j : Fin 3) : Continuous fun a => g a x j := (continuous_apply j).comp ((continuous_apply x).comp hg)
private lemma cont_gauge {A : Type*} [TopologicalSpace A] {Lsp : Fin 3 → ℕ} {g : A → GaugeSlice Lsp} (hg : Continuous g) (x : SpatialSite Lsp) : Continuous fun a => g a x := (continuous_apply x).comp hg
private lemma cont_tempPlaq_of {A : Type*} [TopologicalSpace A] {Lsp : Fin 3 → ℕ} [∀ i, NeZero (Lsp i)] {u v : A → SliceConfig Lsp} {w : A → GaugeSlice Lsp} (hu : Continuous u) (hv : Continuous v) (hw : Continuous w) (x : SpatialSite Lsp) (j : Fin 3) : Continuous fun a => tempPlaq (u a) (v a) (w a) x j :=
  (((cont_link hu x j).mul (cont_gauge hw (spatialShift x j))).mul (cont_link hv x j).inv).mul (cont_gauge hw x).inv
private lemma continuous_spatialHalfWeight (β : ℝ) (Lsp : Fin 3 → ℕ) [∀ i, NeZero (Lsp i)] : Continuous (spatialHalfWeight β Lsp) :=
  Real.continuous_exp.comp (continuous_const.mul (continuous_finsetSum _ fun x _ => continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    continuous_const.sub (continuous_halfReTr.comp ((((cont_link continuous_id x i).mul (cont_link continuous_id (spatialShift x i) j)).mul
      (cont_link continuous_id (spatialShift x j) i).inv).mul (cont_link continuous_id x j).inv))))
def wilsonSqrtKernel (β : ℝ) (hβ : 0 ≤ β) (Lsp : Fin 3 → ℕ) [∀ i, NeZero (Lsp i)] : C(SliceConfig Lsp × SliceConfig Lsp, ℝ) :=
  ⟨fun p => spatialHalfWeight β Lsp p.1 * ∫ W : GaugeSlice Lsp, ∏ x : SpatialSite Lsp, ∏ j : Fin 3, convSqrt β (p.1 x j * W (spatialShift x j) * (p.2 x j)⁻¹ * (W x)⁻¹) ∂(gaugeHaar Lsp),
    ((continuous_spatialHalfWeight β Lsp).comp continuous_fst).mul (continuous_integral_snd (gaugeHaar Lsp)
      (continuous_finsetProd _ fun x _ => continuous_finsetProd _ fun j _ => (continuous_convSqrt β hβ).comp
        (cont_tempPlaq_of (continuous_fst.comp continuous_fst) (continuous_snd.comp continuous_fst) continuous_snd x j)))⟩
@[simp] theorem wilsonSqrtKernel_apply (β : ℝ) (hβ : 0 ≤ β) (Lsp : Fin 3 → ℕ) [∀ i, NeZero (Lsp i)] (U Z : SliceConfig Lsp) :
    wilsonSqrtKernel β hβ Lsp (U, Z) = spatialHalfWeight β Lsp U * ∫ W : GaugeSlice Lsp, ∏ x : SpatialSite Lsp, ∏ j : Fin 3, convSqrt β (U x j * W (spatialShift x j) * (Z x j)⁻¹ * (W x)⁻¹) ∂(gaugeHaar Lsp) := rfl
def wilsonTransferKernel (β : ℝ) (Lsp : Fin 3 → ℕ) [∀ i, NeZero (Lsp i)] (U V : SliceConfig Lsp) : ℝ :=
  spatialHalfWeight β Lsp U * spatialHalfWeight β Lsp V * ∫ W : GaugeSlice Lsp, ∏ x : SpatialSite Lsp, ∏ j : Fin 3, normPlaqWeight β (U x j * W (spatialShift x j) * (V x j)⁻¹ * (W x)⁻¹) ∂(gaugeHaar Lsp)
theorem kernelGram_wilsonSqrtKernel (β : ℝ) (hβ : 0 ≤ β) (Lsp : Fin 3 → ℕ) [∀ i, NeZero (Lsp i)] (U V : SliceConfig Lsp) :
    kernelGram (sliceHaar Lsp) (wilsonSqrtKernel β hβ Lsp) (U, V) = wilsonTransferKernel β Lsp U V := by
  let A : SliceConfig Lsp → GaugeSlice Lsp → ℝ := fun Z W => ∏ x, ∏ j, convSqrt β (tempPlaq U Z W x j)
  let B : SliceConfig Lsp → GaugeSlice Lsp → ℝ := fun Z W => ∏ x, ∏ j, convSqrt β (tempPlaq V Z W x j)
  have hA_cont : Continuous fun q : SliceConfig Lsp × (GaugeSlice Lsp × GaugeSlice Lsp) => A q.1 q.2.1 :=
    continuous_finsetProd _ fun x _ => continuous_finsetProd _ fun j _ => (continuous_convSqrt β hβ).comp
      (cont_tempPlaq_of continuous_const continuous_fst (continuous_fst.comp continuous_snd) x j)
  have hB_cont : Continuous fun q : SliceConfig Lsp × (GaugeSlice Lsp × GaugeSlice Lsp) => B q.1 q.2.2 :=
    continuous_finsetProd _ fun x _ => continuous_finsetProd _ fun j _ => (continuous_convSqrt β hβ).comp
      (cont_tempPlaq_of continuous_const continuous_fst (continuous_snd.comp continuous_snd) x j)
  have hAB_int : Integrable (Function.uncurry fun Z (p : GaugeSlice Lsp × GaugeSlice Lsp) => A Z p.1 * B Z p.2) ((sliceHaar Lsp).prod ((gaugeHaar Lsp).prod (gaugeHaar Lsp))) :=
    cont_integrable (hA_cont.mul hB_cont)
  let F : GaugeSlice Lsp → ℝ := fun W => ∏ x, ∏ j, normPlaqWeight β (tempPlaq U V W x j)
  have hZ : ∀ W₁ W₂ : GaugeSlice Lsp, ∫ Z, A Z W₁ * B Z W₂ ∂(sliceHaar Lsp) = F (W₁ * W₂⁻¹) := fun W₁ W₂ => by
    have hmul : ∀ Z : SliceConfig Lsp, A Z W₁ * B Z W₂ = ∏ x, ∏ j, (convSqrt β (U x j * W₁ (spatialShift x j) * (Z x j)⁻¹ * (W₁ x)⁻¹) *
        convSqrt β (V x j * W₂ (spatialShift x j) * (Z x j)⁻¹ * (W₂ x)⁻¹)) := fun Z => by simp only [A, B, tempPlaq, ← Finset.prod_mul_distrib]
    simp_rw [hmul, sliceHaar]
    rw [integral_fintype_prod_eq_prod (E := fun _ : SpatialSite Lsp => Fin 3 → SUN 2) (f := fun x z => ∏ j, convSqrt β (U x j * W₁ (spatialShift x j) * (z j)⁻¹ * (W₁ x)⁻¹) * convSqrt β (V x j * W₂ (spatialShift x j) * (z j)⁻¹ * (W₂ x)⁻¹))]
    refine Finset.prod_congr rfl fun x _ => ?_
    rw [integral_fintype_prod_eq_prod (E := fun _ : Fin 3 => SUN 2) (f := fun j g => convSqrt β (U x j * W₁ (spatialShift x j) * g⁻¹ * (W₁ x)⁻¹) * convSqrt β (V x j * W₂ (spatialShift x j) * g⁻¹ * (W₂ x)⁻¹))]
    refine Finset.prod_congr rfl fun j _ => ?_
    set a : SUN 2 := (W₁ x)⁻¹ * U x j * W₁ (spatialShift x j); set b : SUN 2 := (W₂ x)⁻¹ * V x j * W₂ (spatialShift x j)
    have h1 : ∀ g : SUN 2, convSqrt β (U x j * W₁ (spatialShift x j) * g⁻¹ * (W₁ x)⁻¹) = convSqrt β (a * g⁻¹) := fun g => by rw [← convSqrt_conj β (W₁ x) (a * g⁻¹)]; congr 1; simp only [a, mul_assoc, mul_inv_cancel_left]
    have h2 : ∀ g : SUN 2, convSqrt β (V x j * W₂ (spatialShift x j) * g⁻¹ * (W₂ x)⁻¹) = convSqrt β (b * g⁻¹) := fun g => by rw [← convSqrt_conj β (W₂ x) (b * g⁻¹)]; congr 1; simp only [b, mul_assoc, mul_inv_cancel_left]
    simp_rw [h1, h2]; rw [convSqrt_conv β hβ a b, ← normPlaqWeight_conj β (W₁ x) (a * b⁻¹)]; congr 1; simp only [tempPlaq, Pi.mul_apply, Pi.inv_apply, a, b, mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left]
  have hF_int : Integrable (fun p : GaugeSlice Lsp × GaugeSlice Lsp => F (p.1 * p.2⁻¹)) ((gaugeHaar Lsp).prod (gaugeHaar Lsp)) :=
    cont_integrable (continuous_finsetProd _ fun x _ => continuous_finsetProd _ fun j _ => (continuous_normPlaqWeight β).comp
      (cont_tempPlaq_of continuous_const continuous_const (continuous_fst.mul continuous_snd.inv) x j))
  calc kernelGram (sliceHaar Lsp) (wilsonSqrtKernel β hβ Lsp) (U, V)
      = ∫ Z, (spatialHalfWeight β Lsp U * spatialHalfWeight β Lsp V) * ((∫ W₁, A Z W₁ ∂(gaugeHaar Lsp)) * (∫ W₂, B Z W₂ ∂(gaugeHaar Lsp))) ∂(sliceHaar Lsp) := by
        rw [kernelGram_apply]; refine integral_congr_ae (Filter.Eventually.of_forall fun Z => ?_); simp only [wilsonSqrtKernel_apply, A, B, tempPlaq]; ring
    _ = spatialHalfWeight β Lsp U * spatialHalfWeight β Lsp V * ∫ Z, ∫ p : GaugeSlice Lsp × GaugeSlice Lsp, A Z p.1 * B Z p.2 ∂((gaugeHaar Lsp).prod (gaugeHaar Lsp)) ∂(sliceHaar Lsp) := by
        rw [integral_const_mul]; congr 1; exact integral_congr_ae (Filter.Eventually.of_forall fun Z => (integral_prod_mul (A Z) (B Z)).symm)
    _ = spatialHalfWeight β Lsp U * spatialHalfWeight β Lsp V * ∫ p : GaugeSlice Lsp × GaugeSlice Lsp, F (p.1 * p.2⁻¹) ∂((gaugeHaar Lsp).prod (gaugeHaar Lsp)) := by
        rw [integral_integral_swap hAB_int]; congr 1; exact integral_congr_ae (Filter.Eventually.of_forall fun p => hZ p.1 p.2)
    _ = wilsonTransferKernel β Lsp U V := by rw [integral_prod_symm _ hF_int]; simp_rw [integral_mul_right_eq_self F]; rw [integral_const, probReal_univ, one_smul]; rfl
theorem wilsonTransferKernel_pos (β : ℝ) (Lsp : Fin 3 → ℕ) [∀ i, NeZero (Lsp i)] (U V : SliceConfig Lsp) : 0 < wilsonTransferKernel β Lsp U V := by
  have hF : Continuous fun W : GaugeSlice Lsp => ∏ x, ∏ j, normPlaqWeight β (tempPlaq U V W x j) :=
    continuous_finsetProd _ fun x _ => continuous_finsetProd _ fun j _ => (continuous_normPlaqWeight β).comp (cont_tempPlaq_of continuous_const continuous_const continuous_id x j)
  have hpos : ∀ W : GaugeSlice Lsp, 0 < ∏ x, ∏ j, normPlaqWeight β (tempPlaq U V W x j) := fun _ => Finset.prod_pos fun _ _ => Finset.prod_pos fun _ _ => Real.exp_pos _
  exact mul_pos (mul_pos (Real.exp_pos _) (Real.exp_pos _)) (integral_pos_of_integrable_nonneg_nonzero hF (cont_integrable hF) (fun W => (hpos W).le) (hpos 1).ne')
theorem integral_kernelGram_wilsonSqrtKernel_pos (β : ℝ) (hβ : 0 ≤ β) (Lsp : Fin 3 → ℕ) [∀ i, NeZero (Lsp i)] :
    0 < ∫ U, ∫ V, kernelGram (sliceHaar Lsp) (wilsonSqrtKernel β hβ Lsp) (U, V) ∂(sliceHaar Lsp) ∂(sliceHaar Lsp) := by
  let K := kernelGram (sliceHaar Lsp) (wilsonSqrtKernel β hβ Lsp)
  have hKpos : ∀ U V, 0 < K (U, V) := fun U V => by rw [show K (U, V) = wilsonTransferKernel β Lsp U V from kernelGram_wilsonSqrtKernel β hβ Lsp U V]; exact wilsonTransferKernel_pos β Lsp U V
  have hinner : ∀ U, 0 < ∫ V, K (U, V) ∂(sliceHaar Lsp) := fun U =>
    have hc : Continuous fun V => K (U, V) := K.continuous.comp ((continuous_const (y := U)).prodMk continuous_id)
    integral_pos_of_integrable_nonneg_nonzero hc (cont_integrable hc) (fun V => (hKpos U V).le) (hKpos U U).ne'
  have houter : Continuous fun U => ∫ V, K (U, V) ∂(sliceHaar Lsp) := continuous_integral_snd (sliceHaar Lsp) (f := fun U V => K (U, V)) K.continuous
  exact integral_pos_of_integrable_nonneg_nonzero houter (cont_integrable houter) (fun U => (hinner U).le) (hinner (fun _ _ => 1)).ne'

/-! ### 3. Exact Cyclic Slice-Product Representation of `rectWilsonZ` & Slice Observables -/
private def zmodRingEquiv {a b : ℕ} (h : a = b) : ZMod a ≃+* ZMod b := by subst h; exact RingEquiv.refl (ZMod a)
private def siteEquiv (Lsp : Fin 3 → ℕ) (n : ℕ) : ZMod n × SpatialSite Lsp ≃ RectSite (Fin.snoc Lsp n) :=
  ((zmodRingEquiv (by rw [Fin.snoc_last] : n = (Fin.snoc Lsp n : Fin 4 → ℕ) (Fin.last 3))).toEquiv.prodCongr (Equiv.piCongrRight fun i => (zmodRingEquiv (by rw [Fin.snoc_castSucc] : Lsp i = (Fin.snoc Lsp n : Fin 4 → ℕ) i.castSucc)).toEquiv)).trans (Fin.snocEquiv fun μ : Fin 4 => ZMod ((Fin.snoc Lsp n : Fin 4 → ℕ) μ))
def rectSliceAt {Lsp : Fin 3 → ℕ} {n : ℕ} (U : RectConfig (Fin.snoc Lsp n)) (t : ZMod n) : SliceConfig Lsp := fun x j => U (siteEquiv Lsp n (t, x)) j.castSucc
theorem continuous_rectSliceAt {Lsp : Fin 3 → ℕ} {n : ℕ} (t : ZMod n) : Continuous fun U : RectConfig (Fin.snoc Lsp n) => rectSliceAt U t :=
  continuous_pi fun x => continuous_pi fun j => (continuous_apply j.castSucc).comp (continuous_apply (siteEquiv Lsp n (t, x)))
private lemma siteEquiv_last {Lsp : Fin 3 → ℕ} {n : ℕ} (t : ZMod n) (x : SpatialSite Lsp) : siteEquiv Lsp n (t, x) (Fin.last 3) = zmodRingEquiv (by rw [Fin.snoc_last] : n = (Fin.snoc Lsp n : Fin 4 → ℕ) (Fin.last 3)) t := by
  simp only [siteEquiv, Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map_apply, Fin.snocEquiv, Equiv.coe_fn_mk]; exact Fin.snoc_last _ _
private lemma siteEquiv_castSucc {Lsp : Fin 3 → ℕ} {n : ℕ} (t : ZMod n) (x : SpatialSite Lsp) (i : Fin 3) : siteEquiv Lsp n (t, x) i.castSucc = zmodRingEquiv (by rw [Fin.snoc_castSucc] : Lsp i = (Fin.snoc Lsp n : Fin 4 → ℕ) i.castSucc) (x i) := by
  simp only [siteEquiv, Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map_apply, Fin.snocEquiv, Equiv.coe_fn_mk]; exact (Fin.snoc_castSucc _ _ i).trans (by rfl)
private lemma siteEquiv_shift_castSucc {Lsp : Fin 3 → ℕ} [∀ i, NeZero (Lsp i)] {n : ℕ} [NeZero n] (t : ZMod n) (x : SpatialSite Lsp) (j : Fin 3) : rectShift (siteEquiv Lsp n (t, x)) j.castSucc = siteEquiv Lsp n (t, spatialShift x j) := by
  funext ρ; refine Fin.lastCases ?_ (fun i => ?_) ρ
  · rw [rectShift, dif_neg (Fin.castSucc_ne_last j).symm, siteEquiv_last, siteEquiv_last]
  · by_cases h : i = j
    · subst h; rw [rectShift, dif_pos rfl, siteEquiv_castSucc, siteEquiv_castSucc, spatialShift, dif_pos rfl, map_add, map_one]
    · rw [rectShift, dif_neg ((Fin.castSucc_injective 3).ne h), siteEquiv_castSucc, siteEquiv_castSucc, spatialShift, dif_neg h]
private lemma siteEquiv_shift_last {Lsp : Fin 3 → ℕ} [∀ i, NeZero (Lsp i)] {n : ℕ} [NeZero n] (t : ZMod n) (x : SpatialSite Lsp) : rectShift (siteEquiv Lsp n (t, x)) (Fin.last 3) = siteEquiv Lsp n (t + 1, x) := by
  funext ρ; refine Fin.lastCases ?_ (fun i => ?_) ρ
  · rw [rectShift, dif_pos rfl, siteEquiv_last, siteEquiv_last, map_add, map_one]
  · rw [rectShift, dif_neg (Fin.castSucc_ne_last i), siteEquiv_castSucc, siteEquiv_castSucc]
private def curryMeasEquiv (A B X : Type*) [MeasurableSpace X] : (A × B → X) ≃ᵐ (A → B → X) where
  toEquiv := Equiv.curry A B X; measurable_toFun := measurable_pi_iff.2 fun a => measurable_pi_iff.2 fun b => measurable_pi_apply (a, b); measurable_invFun := measurable_pi_iff.2 fun p => (measurable_pi_apply p.2).comp (measurable_pi_apply p.1)
private lemma measurePreserving_curry (A B X : Type*) [Fintype A] [Fintype B] [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ] : MeasurePreserving (curryMeasEquiv A B X).symm (Measure.pi fun _ : A => Measure.pi fun _ : B => μ) (Measure.pi fun _ : A × B => μ) := by
  refine ⟨(curryMeasEquiv A B X).symm.measurable, (Measure.pi_eq fun s _ => ?_).symm⟩
  rw [(curryMeasEquiv A B X).symm.map_apply, show (curryMeasEquiv A B X).symm ⁻¹' Set.univ.pi s = Set.univ.pi fun a => Set.univ.pi fun b => s (a, b) by ext f; simp only [Set.mem_preimage, Set.mem_univ_pi]; exact ⟨fun h a b => h (a, b), fun h ⟨a, b⟩ => h a b⟩, Measure.pi_pi]
  simp_rw [Measure.pi_pi]; exact (Fintype.prod_prod_type fun p : A × B => μ (s p)).symm
private def rectSplitEquiv (Lsp : Fin 3 → ℕ) (n : ℕ) : ((ZMod n → GaugeSlice Lsp) × (ZMod n → SliceConfig Lsp)) ≃ᵐ RectConfig (Fin.snoc Lsp n) :=
  (((curryMeasEquiv (ZMod n) (SpatialSite Lsp) (SUN 2)).symm.prodCongr (curryMeasEquiv (ZMod n) (SpatialSite Lsp) (Fin 3 → SUN 2)).symm).trans (MeasurableEquiv.arrowProdEquivProdArrow (SUN 2) (Fin 3 → SUN 2) (ZMod n × SpatialSite Lsp)).symm).trans (MeasurableEquiv.arrowCongr' (siteEquiv Lsp n) (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 4 => SUN 2) (Fin.last 3)).symm)
private lemma rectSplitEquiv_apply {Lsp : Fin 3 → ℕ} {n : ℕ} (W : ZMod n → GaugeSlice Lsp) (s : ZMod n → SliceConfig Lsp) (t : ZMod n) (x : SpatialSite Lsp) : rectSplitEquiv Lsp n (W, s) (siteEquiv Lsp n (t, x)) = Fin.snoc (s t x) (W t x) := by
  change Fin.insertNth (α := fun _ : Fin 4 => SUN 2) (Fin.last 3) (W ((siteEquiv Lsp n).symm (siteEquiv Lsp n (t, x))).1 ((siteEquiv Lsp n).symm (siteEquiv Lsp n (t, x))).2) (s ((siteEquiv Lsp n).symm (siteEquiv Lsp n (t, x))).1 ((siteEquiv Lsp n).symm (siteEquiv Lsp n (t, x))).2) = _; rw [Equiv.symm_apply_apply, Fin.insertNth_last']
private lemma measurePreserving_rectSplit (Lsp : Fin 3 → ℕ) [∀ i, NeZero (Lsp i)] (n : ℕ) [NeZero n] : MeasurePreserving (rectSplitEquiv Lsp n) ((Measure.pi fun _ : ZMod n => gaugeHaar Lsp).prod (Measure.pi fun _ : ZMod n => sliceHaar Lsp)) (rectHaar (Fin.snoc Lsp n)) :=
  (measurePreserving_arrowCongr' (fun _ : ZMod n × SpatialSite Lsp => (sunHaar 2).prod (Measure.pi fun _ : Fin 3 => sunHaar 2)) (fun _ : RectSite (Fin.snoc Lsp n) => Measure.pi fun _ : Fin 4 => sunHaar 2) (siteEquiv Lsp n) (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 4 => SUN 2) (Fin.last 3)).symm (fun _ => (measurePreserving_piFinSuccAbove (fun _ : Fin 4 => sunHaar 2) (Fin.last 3)).symm)).comp
    ((measurePreserving_arrowProdEquivProdArrow (SUN 2) (Fin 3 → SUN 2) (ZMod n × SpatialSite Lsp) (fun _ => sunHaar 2) (fun _ => Measure.pi fun _ : Fin 3 => sunHaar 2)).symm.comp ((measurePreserving_curry (ZMod n) (SpatialSite Lsp) (SUN 2) (sunHaar 2)).prod (measurePreserving_curry (ZMod n) (SpatialSite Lsp) (Fin 3 → SUN 2) (Measure.pi fun _ : Fin 3 => sunHaar 2))))
private lemma sum_lt_fin4_split (f : Fin 4 → Fin 4 → ℝ) : ∑ μ : Fin 4, ∑ ν ∈ Finset.univ.filter (fun ν : Fin 4 => μ < ν), f μ ν = (∑ i : Fin 3, ∑ j ∈ Finset.univ.filter (fun j : Fin 3 => i < j), f i.castSucc j.castSucc) + ∑ j : Fin 3, f j.castSucc (Fin.last 3) := by
  simp only [Fin.sum_univ_four, Fin.sum_univ_three]
  rw [show Finset.univ.filter (fun ν : Fin 4 => (0 : Fin 4) < ν) = {1, 2, 3} by decide, show Finset.univ.filter (fun ν : Fin 4 => (1 : Fin 4) < ν) = {2, 3} by decide, show Finset.univ.filter (fun ν : Fin 4 => (2 : Fin 4) < ν) = {3} by decide, show Finset.univ.filter (fun ν : Fin 4 => (3 : Fin 4) < ν) = ∅ by decide, show Finset.univ.filter (fun j : Fin 3 => (0 : Fin 3) < j) = {1, 2} by decide, show Finset.univ.filter (fun j : Fin 3 => (1 : Fin 3) < j) = {2} by decide, show Finset.univ.filter (fun j : Fin 3 => (2 : Fin 3) < j) = ∅ by decide]
  simp only [Finset.sum_insert (show (1 : Fin 4) ∉ ({2, 3} : Finset (Fin 4)) by decide), Finset.sum_insert (show (2 : Fin 4) ∉ ({3} : Finset (Fin 4)) by decide), Finset.sum_insert (show (1 : Fin 3) ∉ ({2} : Finset (Fin 3)) by decide), Finset.sum_singleton, Finset.sum_empty]
  rw [show (0 : Fin 3).castSucc = (0 : Fin 4) by decide, show (1 : Fin 3).castSucc = (1 : Fin 4) by decide, show (2 : Fin 3).castSucc = (2 : Fin 4) by decide, show Fin.last 3 = (3 : Fin 4) by decide]; ring
theorem rectWilson_slice_integral (β : ℝ) (Lsp : Fin 3 → ℕ) [∀ i, NeZero (Lsp i)] (n : ℕ) [NeZero n] (F : (ZMod n → SliceConfig Lsp) → ℝ) (hF : Continuous F) :
    ∫ U, F (rectSliceAt U) * Real.exp (-rectWilsonAction β (Fin.snoc Lsp n) U) ∂(rectHaar (Fin.snoc Lsp n)) = ∫ s : ZMod n → SliceConfig Lsp, F s * ∏ t : ZMod n, wilsonTransferKernel β Lsp (s t) (s (t + 1)) ∂(Measure.pi fun _ : ZMod n => sliceHaar Lsp) := by
  let G : (ZMod n → GaugeSlice Lsp) × (ZMod n → SliceConfig Lsp) → ℝ := fun p => (F p.2 * ∏ t : ZMod n, spatialHalfWeight β Lsp (p.2 t) * spatialHalfWeight β Lsp (p.2 (t + 1))) * ∏ t : ZMod n, ∏ x : SpatialSite Lsp, ∏ j : Fin 3, normPlaqWeight β (tempPlaq (p.2 t) (p.2 (t + 1)) (p.1 t) x j)
  have hG_cont : Continuous G := ((hF.comp continuous_snd).mul (continuous_finsetProd _ fun t _ => ((continuous_spatialHalfWeight β Lsp).comp ((continuous_apply t).comp continuous_snd)).mul ((continuous_spatialHalfWeight β Lsp).comp ((continuous_apply (t + 1)).comp continuous_snd)))).mul (continuous_finsetProd _ fun t _ => continuous_finsetProd _ fun x _ => continuous_finsetProd _ fun j _ => (continuous_normPlaqWeight β).comp (cont_tempPlaq_of ((continuous_apply t).comp continuous_snd) ((continuous_apply (t + 1)).comp continuous_snd) ((continuous_apply t).comp continuous_fst) x j))
  have hexp : ∀ p, F (rectSliceAt (rectSplitEquiv Lsp n p)) * Real.exp (-rectWilsonAction β (Fin.snoc Lsp n) (rectSplitEquiv Lsp n p)) = G p := fun ⟨W, s⟩ => by
    set U := rectSplitEquiv Lsp n (W, s)
    have hslice : rectSliceAt U = s := funext fun t => funext fun x => funext fun j => by simp only [rectSliceAt, U, rectSplitEquiv_apply, Fin.snoc_castSucc]
    have hsp : ∀ t x i j, rectPlaq U (siteEquiv Lsp n (t, x)) i.castSucc j.castSucc = spatialPlaq (s t) x i j := fun t x i j => by simp only [rectPlaq, spatialPlaq, U, siteEquiv_shift_castSucc, rectSplitEquiv_apply, Fin.snoc_castSucc]
    have htp : ∀ t x j, rectPlaq U (siteEquiv Lsp n (t, x)) j.castSucc (Fin.last 3) = tempPlaq (s t) (s (t + 1)) (W t) x j := fun t x j => by simp only [rectPlaq, tempPlaq, U, siteEquiv_shift_castSucc, siteEquiv_shift_last, rectSplitEquiv_apply, Fin.snoc_castSucc, Fin.snoc_last]
    have hact : -rectWilsonAction β (Fin.snoc Lsp n) U = (∑ t : ZMod n, -β * ∑ x : SpatialSite Lsp, ∑ i : Fin 3, ∑ j ∈ Finset.univ.filter (fun j : Fin 3 => i < j), (1 - halfReTr (spatialPlaq (s t) x i j))) + ∑ t : ZMod n, ∑ x : SpatialSite Lsp, ∑ j : Fin 3, (-β * (1 - halfReTr (tempPlaq (s t) (s (t + 1)) (W t) x j))) := by
      rw [rectWilsonAction, ← Equiv.sum_comp (siteEquiv Lsp n), Fintype.sum_prod_type]; simp_rw [rectLocalDensity, sum_lt_fin4_split, hsp, htp, Finset.sum_add_distrib]
      rw [← neg_mul, mul_add, Finset.mul_sum, Finset.mul_sum]; congr 1; refine Finset.sum_congr rfl fun t _ => ?_; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ => by rw [Finset.mul_sum]
    rw [hslice, hact, Real.exp_add, Real.exp_sum, Real.exp_sum]; dsimp only [G]; rw [← mul_assoc (F s)]
    refine congrArg₂ (· * ·) (congrArg (F s * ·) ?_) ?_
    · have hsq : ∀ u : SliceConfig Lsp, Real.exp (-β * ∑ x : SpatialSite Lsp, ∑ i : Fin 3, ∑ j ∈ Finset.univ.filter (fun j : Fin 3 => i < j), (1 - halfReTr (spatialPlaq u x i j))) = spatialHalfWeight β Lsp u * spatialHalfWeight β Lsp u := fun u => by rw [spatialHalfWeight, ← Real.exp_add]; congr 1; ring
      simp_rw [hsq, Finset.prod_mul_distrib]
      exact congrArg ((∏ t : ZMod n, spatialHalfWeight β Lsp (s t)) * ·) (Equiv.prod_comp (Equiv.addRight (1 : ZMod n)) fun t => spatialHalfWeight β Lsp (s t)).symm
    · refine Finset.prod_congr rfl fun t _ => ?_; rw [Real.exp_sum]; refine Finset.prod_congr rfl fun x _ => ?_; rw [Real.exp_sum]; rfl
  have : SecondCountableTopology (SliceConfig Lsp) := inferInstance; have : SecondCountableTopology (GaugeSlice Lsp) := inferInstance
  have : SecondCountableTopology (ZMod n → SliceConfig Lsp) := inferInstance; have : SecondCountableTopology (ZMod n → GaugeSlice Lsp) := inferInstance
  have : BorelSpace (SliceConfig Lsp) := inferInstance; have : BorelSpace (GaugeSlice Lsp) := inferInstance
  have : BorelSpace (ZMod n → SliceConfig Lsp) := inferInstance; have : BorelSpace (ZMod n → GaugeSlice Lsp) := inferInstance
  rw [← (measurePreserving_rectSplit Lsp n).integral_comp', show (fun p => F (rectSliceAt (rectSplitEquiv Lsp n p)) * Real.exp (-rectWilsonAction β (Fin.snoc Lsp n) (rectSplitEquiv Lsp n p))) = G from funext hexp, integral_prod_symm G (cont_integrable hG_cont)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun s => ?_); dsimp only [G]
  rw [integral_const_mul, integral_fintype_prod_eq_prod (E := fun _ : ZMod n => GaugeSlice Lsp) (f := fun t W => ∏ x, ∏ j, normPlaqWeight β (tempPlaq (s t) (s (t + 1)) W x j)), mul_assoc, ← Finset.prod_mul_distrib]; rfl
theorem rectWilsonZ_eq_cyclic_trace (β : ℝ) (Lsp : Fin 3 → ℕ) [∀ i, NeZero (Lsp i)] (n : ℕ) [NeZero n] :
    rectWilsonZ β (Fin.snoc Lsp n) = ∫ s : ZMod n → SliceConfig Lsp, ∏ t : ZMod n, wilsonTransferKernel β Lsp (s t) (s (t + 1)) ∂(Measure.pi fun _ : ZMod n => sliceHaar Lsp) := by
  simpa [rectWilsonZ] using rectWilson_slice_integral β Lsp n (fun _ => 1) continuous_const
end YMCentre.Spectral
