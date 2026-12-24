import Vendor.Whole.Dec18.SethWilsonNotes.Seth.Statements
import Mathlib.MeasureTheory.Integral.Pi
set_option autoImplicit false
set_option relaxedAutoImplicit false
/-! # Unrestricted Rectangular 4D `SU(2)` Wilson Torus & Transfer Kernel Base
Pure `Statements` + Mathlib formulation (ZERO `YMCentre.Toy2D`, ZERO character expansion,
ZERO small-`β` bounds). Matches `StatementsV3.wilsonPartitionFunction 2 M β` identically on the
cubic diagonal (`M ≥ 2`), `1` at `β = 0`, proves exact `S₄` permutation symmetry, and defines the
continuous strictly positive transfer kernel `uWilsonTransferKernel`. -/
noncomputable section
namespace YMCentre.Unrestricted
open StatementsV3 MeasureTheory

/-- Normalized real trace `(1/2) Re Tr U` directly on `SUN 2` (matching `StatementsV3.localWilsonDensity`). -/
def uHalfReTr (U : SUN 2) : ℝ := (Matrix.trace (U : Matrix (Fin 2) (Fin 2) ℂ)).re / 2

lemma sun2_coe_inv (U : SUN 2) : ((U⁻¹ : SUN 2) : Matrix (Fin 2) (Fin 2) ℂ) = star (U : Matrix (Fin 2) (Fin 2) ℂ) := by
  calc ((U⁻¹ : SUN 2) : Matrix (Fin 2) (Fin 2) ℂ)
      = ((U⁻¹ : SUN 2) : Matrix (Fin 2) (Fin 2) ℂ) * ((U : Matrix (Fin 2) (Fin 2) ℂ) * star (U : Matrix (Fin 2) (Fin 2) ℂ)) := by
          rw [Matrix.mem_unitaryGroup_iff.mp U.2.1, Matrix.mul_one]
    _ = ((U⁻¹ * U : SUN 2) : Matrix (Fin 2) (Fin 2) ℂ) * star (U : Matrix (Fin 2) (Fin 2) ℂ) := by
          rw [← Matrix.mul_assoc, Submonoid.coe_mul]
    _ = star (U : Matrix (Fin 2) (Fin 2) ℂ) := by rw [inv_mul_cancel, Submonoid.coe_one, Matrix.one_mul]

theorem continuous_uHalfReTr : Continuous uHalfReTr := by
  have hval : Continuous fun U : SUN 2 => (U : Matrix (Fin 2) (Fin 2) ℂ) := continuous_subtype_val
  exact (Complex.continuous_re.comp (continuous_finsetSum _ fun i _ =>
    (continuous_apply i).comp ((continuous_apply i).comp hval))).div_const 2

theorem uHalfReTr_conj (g U : SUN 2) : uHalfReTr (g * U * g⁻¹) = uHalfReTr U := by
  unfold uHalfReTr; congr 2
  rw [Submonoid.coe_mul, Submonoid.coe_mul, Matrix.trace_mul_cycle, ← Submonoid.coe_mul, inv_mul_cancel, Submonoid.coe_one, Matrix.one_mul]

theorem uHalfReTr_inv (U : SUN 2) : uHalfReTr U⁻¹ = uHalfReTr U := by
  unfold uHalfReTr; rw [sun2_coe_inv, Matrix.star_eq_conjTranspose, Matrix.trace_conjTranspose, Complex.star_def, Complex.conj_re]

/-- Normalized Wilson plaquette Boltzmann weight `exp(-β (1 - uHalfReTr U))`. -/
def uNormPlaqWeight (β : ℝ) (U : SUN 2) : ℝ := Real.exp (-β * (1 - uHalfReTr U))

theorem continuous_uNormPlaqWeight (β : ℝ) : Continuous (uNormPlaqWeight β) :=
  Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_uHalfReTr))

lemma uCont_integrable {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] {f : X → ℝ} (hf : Continuous f) : Integrable f μ :=
  (integrable_const ‖(⟨f, hf⟩ : C(X, ℝ))‖).mono' hf.aestronglyMeasurable
    (Filter.Eventually.of_forall fun z => ContinuousMap.norm_coe_le_norm ⟨f, hf⟩ z)

private lemma continuous_integral_snd {X Y : Type*} [TopologicalSpace X] [FirstCountableTopology X] [CompactSpace X]
    [TopologicalSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y] (ν : Measure Y) [IsFiniteMeasure ν]
    {f : X → Y → ℝ} (hf : Continuous (Function.uncurry f)) : Continuous fun x => ∫ y, f x y ∂ν := by
  let g : C(X × Y, ℝ) := ⟨Function.uncurry f, hf⟩
  exact continuous_of_dominated (bound := fun _ => ‖g‖)
    (fun x => (hf.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    (fun x => Filter.Eventually.of_forall fun y => ContinuousMap.norm_coe_le_norm g (x, y))
    (integrable_const _) (Filter.Eventually.of_forall fun y => hf.comp (continuous_id.prodMk continuous_const))

private lemma sum_lt_perm (σ : Equiv.Perm (Fin 4)) (G : Fin 4 → Fin 4 → ℝ) (hG : ∀ a b, G a b = G b a) :
    ∑ μ : Fin 4, ∑ ν ∈ Finset.univ.filter (fun ν : Fin 4 => μ < ν), G (σ μ) (σ ν) =
      ∑ μ : Fin 4, ∑ ν ∈ Finset.univ.filter (fun ν : Fin 4 => μ < ν), G μ ν := by
  have h2m : ∀ H : Fin 4 → Fin 4 → ℝ, (∀ a b, H a b = H b a) →
      2 * ∑ μ : Fin 4, ∑ ν ∈ Finset.univ.filter (fun ν : Fin 4 => μ < ν), H μ ν =
        ∑ μ : Fin 4, ∑ ν : Fin 4, H μ ν - ∑ μ : Fin 4, H μ μ := fun H hH => by
    simp only [Fin.sum_univ_four]
    rw [show Finset.univ.filter (fun ν : Fin 4 => (0 : Fin 4) < ν) = {1, 2, 3} by decide,
      show Finset.univ.filter (fun ν : Fin 4 => (1 : Fin 4) < ν) = {2, 3} by decide,
      show Finset.univ.filter (fun ν : Fin 4 => (2 : Fin 4) < ν) = {3} by decide,
      show Finset.univ.filter (fun ν : Fin 4 => (3 : Fin 4) < ν) = ∅ by decide]
    simp only [Finset.sum_insert (show (1 : Fin 4) ∉ ({2, 3} : Finset (Fin 4)) by decide),
      Finset.sum_insert (show (2 : Fin 4) ∉ ({3} : Finset (Fin 4)) by decide), Finset.sum_singleton, Finset.sum_empty]
    rw [hH 1 0, hH 2 0, hH 3 0, hH 2 1, hH 3 1, hH 3 2]; ring
  have h1 := h2m (fun a b => G (σ a) (σ b)) fun a b => hG _ _; have h2 := h2m G hG
  have h3 : ∑ μ : Fin 4, ∑ ν : Fin 4, G (σ μ) (σ ν) = ∑ μ : Fin 4, ∑ ν : Fin 4, G μ ν :=
    (Finset.sum_congr rfl fun μ _ => Equiv.sum_comp σ (G (σ μ))).trans (Equiv.sum_comp σ fun a => ∑ ν : Fin 4, G a ν)
  have h4 : ∑ μ : Fin 4, G (σ μ) (σ μ) = ∑ μ : Fin 4, G μ μ := Equiv.sum_comp σ fun a => G a a; linarith

/-! ### 1. Rectangular 4D `SU(2)` Periodic Wilson Torus -/
abbrev URectSite (L : Fin 4 → ℕ) : Type := ∀ μ : Fin 4, ZMod (L μ)
abbrev URectConfig (L : Fin 4 → ℕ) : Type := URectSite L → Fin 4 → SUN 2
instance instUNeZeroComp (L : Fin 4 → ℕ) [hL : ∀ μ, NeZero (L μ)] (σ : Equiv.Perm (Fin 4)) (μ : Fin 4) : NeZero ((L ∘ σ) μ) := hL (σ μ)
def uRectShift {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] (x : URectSite L) (μ : Fin 4) : URectSite L := fun ρ => if h : ρ = μ then h ▸ (x μ + 1) else x ρ
def uRectPlaq {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] (U : URectConfig L) (x : URectSite L) (μ ν : Fin 4) : SUN 2 :=
  U x μ * U (uRectShift x μ) ν * (U (uRectShift x ν) μ)⁻¹ * (U x ν)⁻¹
def uRectLocalDensity {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] (U : URectConfig L) (y : URectSite L) : ℝ :=
  ∑ μ : Fin 4, ∑ ν ∈ Finset.univ.filter (fun ν : Fin 4 => μ < ν), (1 - uHalfReTr (uRectPlaq U y μ ν))
def uRectWilsonAction (β : ℝ) (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] (U : URectConfig L) : ℝ := β * ∑ x : URectSite L, uRectLocalDensity U x
def uRectHaar (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] : Measure (URectConfig L) := Measure.pi (fun _ : URectSite L => Measure.pi (fun _ : Fin 4 => sunHaar 2))
instance instIsProbURectHaar (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] : IsProbabilityMeasure (uRectHaar L) := by unfold uRectHaar; infer_instance
def uRectWilsonZ (β : ℝ) (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] : ℝ := ∫ U, Real.exp (-uRectWilsonAction β L U) ∂(uRectHaar L)

theorem uRectWilsonZ_diag (β : ℝ) (M : ℕ) [NeZero M] :
    uRectWilsonZ β (fun _ => M) = StatementsV3.wilsonPartitionFunction 2 M β := by
  have hshift : ∀ (x : LatticeSite M) (μ : Fin 4), uRectShift (L := fun _ => M) x μ = latticeShift x μ := fun x μ => funext fun ρ => by
    by_cases h : ρ = μ
    · subst h; simp [uRectShift, latticeShift]
    · simp [uRectShift, latticeShift, h]
  simp only [uRectWilsonZ, wilsonPartitionFunction, uRectWilsonAction, wilsonAction, uRectLocalDensity, localWilsonDensity,
    uHalfReTr, uRectPlaq, plaquetteHolonomy, hshift, Nat.cast_ofNat, uRectHaar, latticeHaar]

theorem uRectWilsonZ_zero (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] : uRectWilsonZ 0 L = 1 := by simp [uRectWilsonZ, uRectWilsonAction]

private def uAxisRectSite {L : Fin 4 → ℕ} (σ : Equiv.Perm (Fin 4)) : URectSite (L ∘ σ) ≃ URectSite L := Equiv.piCongrLeft (fun μ => ZMod (L μ)) σ
private lemma uAxisRectSite_shift {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] (σ : Equiv.Perm (Fin 4)) (x : URectSite (L ∘ σ)) (μ : Fin 4) :
    uAxisRectSite σ (uRectShift x μ) = uRectShift (uAxisRectSite σ x) (σ μ) := by
  apply (uAxisRectSite σ).symm.injective; rw [Equiv.symm_apply_apply]; funext ν
  change uRectShift x μ ν = (Equiv.piCongrLeft (fun ρ => ZMod (L ρ)) σ).symm (uRectShift (uAxisRectSite σ x) (σ μ)) ν; rw [Equiv.piCongrLeft_symm_apply]
  by_cases h : ν = μ
  · subst h; simp [uRectShift, uAxisRectSite, Equiv.piCongrLeft_apply_apply]
  · simp [uRectShift, h, σ.injective.ne h, uAxisRectSite, Equiv.piCongrLeft_apply_apply]

theorem uRectWilsonZ_perm (β : ℝ) (σ : Equiv.Perm (Fin 4)) (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] :
    uRectWilsonZ β (L ∘ σ) = uRectWilsonZ β L := by
  let eDir := (MeasurableEquiv.piCongrLeft (fun _ : Fin 4 => SUN 2) σ).symm
  let eσ : URectConfig L ≃ᵐ URectConfig (L ∘ σ) := MeasurableEquiv.arrowCongr' (uAxisRectSite σ).symm eDir
  have hΦ : MeasurePreserving eσ (uRectHaar L) (uRectHaar (L ∘ σ)) :=
    measurePreserving_arrowCongr' _ _ (uAxisRectSite σ).symm eDir (fun _ => (measurePreserving_piCongrLeft (fun _ : Fin 4 => sunHaar 2) σ).symm)
  have heσ : ∀ U x μ, eσ U x μ = U (uAxisRectSite σ x) (σ μ) := fun U x μ => by
    change (Equiv.piCongrLeft (fun _ : Fin 4 => SUN 2) σ).symm (U (uAxisRectSite σ x)) μ = _; rw [Equiv.piCongrLeft_symm_apply]
  have hplaq : ∀ U x μ ν, uRectPlaq (eσ U) x μ ν = uRectPlaq U (uAxisRectSite σ x) (σ μ) (σ ν) := fun U x μ ν => by
    simp only [uRectPlaq, heσ, uAxisRectSite_shift]
  have hswap : ∀ (U : URectConfig L) y a b, 1 - uHalfReTr (uRectPlaq U y a b) = 1 - uHalfReTr (uRectPlaq U y b a) := fun U y a b => by
    rw [show uRectPlaq U y b a = (uRectPlaq U y a b)⁻¹ by simp only [uRectPlaq, mul_inv_rev, inv_inv, mul_assoc], uHalfReTr_inv]
  have hact : ∀ U : URectConfig L, uRectWilsonAction β (L ∘ σ) (eσ U) = uRectWilsonAction β L U := fun U => by
    unfold uRectWilsonAction uRectLocalDensity; congr 1
    exact (Finset.sum_congr rfl fun x _ => by simp_rw [hplaq]; exact sum_lt_perm σ (fun a b => 1 - uHalfReTr (uRectPlaq U (uAxisRectSite σ x) a b)) (hswap U _)).trans (Equiv.sum_comp (uAxisRectSite σ) _)
  rw [uRectWilsonZ, ← hΦ.integral_comp']; simp_rw [hact]; rfl

/-! ### 2. 3D Spatial Slice & Continuous Transfer Kernel -/
abbrev USpatialSite (Lsp : Fin 3 → ℕ) : Type := ∀ i : Fin 3, ZMod (Lsp i)
abbrev USliceConfig (Lsp : Fin 3 → ℕ) : Type := USpatialSite Lsp → Fin 3 → SUN 2
abbrev UGaugeSlice (Lsp : Fin 3 → ℕ) : Type := USpatialSite Lsp → SUN 2
def uSliceHaar (Lsp : Fin 3 → ℕ) [∀ i, NeZero (Lsp i)] : Measure (USliceConfig Lsp) := Measure.pi (fun _ : USpatialSite Lsp => Measure.pi (fun _ : Fin 3 => sunHaar 2))
def uGaugeHaar (Lsp : Fin 3 → ℕ) [∀ i, NeZero (Lsp i)] : Measure (UGaugeSlice Lsp) := Measure.pi (fun _ : USpatialSite Lsp => sunHaar 2)
instance instIsProbUSliceHaar (Lsp : Fin 3 → ℕ) [∀ i, NeZero (Lsp i)] : IsProbabilityMeasure (uSliceHaar Lsp) := by unfold uSliceHaar; infer_instance
instance instIsOpenPosUSliceHaar (Lsp : Fin 3 → ℕ) [∀ i, NeZero (Lsp i)] : Measure.IsOpenPosMeasure (uSliceHaar Lsp) := by unfold uSliceHaar; infer_instance
instance instIsProbUGaugeHaar (Lsp : Fin 3 → ℕ) [∀ i, NeZero (Lsp i)] : IsProbabilityMeasure (uGaugeHaar Lsp) := by unfold uGaugeHaar; infer_instance
instance instIsOpenPosUGaugeHaar (Lsp : Fin 3 → ℕ) [∀ i, NeZero (Lsp i)] : Measure.IsOpenPosMeasure (uGaugeHaar Lsp) := by unfold uGaugeHaar; infer_instance
instance instIsMulRightInvUGaugeHaar (Lsp : Fin 3 → ℕ) [∀ i, NeZero (Lsp i)] : Measure.IsMulRightInvariant (uGaugeHaar Lsp) := by unfold uGaugeHaar; infer_instance
instance instIsMulLeftInvUGaugeHaar (Lsp : Fin 3 → ℕ) [∀ i, NeZero (Lsp i)] : Measure.IsMulLeftInvariant (uGaugeHaar Lsp) := by unfold uGaugeHaar; infer_instance
instance instUNeZeroSnoc (Lsp : Fin 3 → ℕ) [hL : ∀ i, NeZero (Lsp i)] (n : ℕ) [hn : NeZero n] (μ : Fin 4) : NeZero ((Fin.snoc Lsp n : Fin 4 → ℕ) μ) :=
  Fin.lastCases (by rw [Fin.snoc_last]; exact hn) (fun i => by rw [Fin.snoc_castSucc]; exact hL i) μ
def uSpatialShift {Lsp : Fin 3 → ℕ} [∀ i, NeZero (Lsp i)] (x : USpatialSite Lsp) (j : Fin 3) : USpatialSite Lsp := fun i => if h : i = j then h ▸ (x j + 1) else x i
def uSpatialPlaq {Lsp : Fin 3 → ℕ} [∀ i, NeZero (Lsp i)] (U : USliceConfig Lsp) (x : USpatialSite Lsp) (i j : Fin 3) : SUN 2 :=
  U x i * U (uSpatialShift x i) j * (U (uSpatialShift x j) i)⁻¹ * (U x j)⁻¹
def uSpatialHalfWeight (β : ℝ) (Lsp : Fin 3 → ℕ) [∀ i, NeZero (Lsp i)] (U : USliceConfig Lsp) : ℝ :=
  Real.exp (-(β / 2) * ∑ x : USpatialSite Lsp, ∑ i : Fin 3, ∑ j ∈ Finset.univ.filter (fun j : Fin 3 => i < j), (1 - uHalfReTr (uSpatialPlaq U x i j)))
def uTempPlaq {Lsp : Fin 3 → ℕ} [∀ i, NeZero (Lsp i)] (U V : USliceConfig Lsp) (W : UGaugeSlice Lsp) (x : USpatialSite Lsp) (j : Fin 3) : SUN 2 :=
  U x j * W (uSpatialShift x j) * (V x j)⁻¹ * (W x)⁻¹
lemma cont_uLink {A : Type*} [TopologicalSpace A] {Lsp : Fin 3 → ℕ} {g : A → USliceConfig Lsp} (hg : Continuous g) (x : USpatialSite Lsp) (j : Fin 3) :
    Continuous fun a => g a x j := (continuous_apply j).comp ((continuous_apply x).comp hg)
lemma cont_uGauge {A : Type*} [TopologicalSpace A] {Lsp : Fin 3 → ℕ} {g : A → UGaugeSlice Lsp} (hg : Continuous g) (x : USpatialSite Lsp) :
    Continuous fun a => g a x := (continuous_apply x).comp hg
lemma cont_uTempPlaq_of {A : Type*} [TopologicalSpace A] {Lsp : Fin 3 → ℕ} [∀ i, NeZero (Lsp i)] {u v : A → USliceConfig Lsp} {w : A → UGaugeSlice Lsp}
    (hu : Continuous u) (hv : Continuous v) (hw : Continuous w) (x : USpatialSite Lsp) (j : Fin 3) :
    Continuous fun a => uTempPlaq (u a) (v a) (w a) x j :=
  (((cont_uLink hu x j).mul (cont_uGauge hw (uSpatialShift x j))).mul (cont_uLink hv x j).inv).mul (cont_uGauge hw x).inv
theorem continuous_uSpatialHalfWeight (β : ℝ) (Lsp : Fin 3 → ℕ) [∀ i, NeZero (Lsp i)] : Continuous (uSpatialHalfWeight β Lsp) :=
  Real.continuous_exp.comp (continuous_const.mul (continuous_finsetSum _ fun x _ => continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    continuous_const.sub (continuous_uHalfReTr.comp ((((cont_uLink continuous_id x i).mul (cont_uLink continuous_id (uSpatialShift x i) j)).mul
      (cont_uLink continuous_id (uSpatialShift x j) i).inv).mul (cont_uLink continuous_id x j).inv))))
theorem continuous_uRectBoltz (β : ℝ) (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] :
    Continuous fun U : URectConfig L => Real.exp (-uRectWilsonAction β L U) := by
  have hlink : ∀ (x : URectSite L) (μ : Fin 4), Continuous fun U : URectConfig L => U x μ :=
    fun x μ => (continuous_apply μ).comp (continuous_apply x)
  exact Real.continuous_exp.comp (Continuous.neg (continuous_const.mul (continuous_finsetSum _ fun x _ =>
    continuous_finsetSum _ fun μ _ => continuous_finsetSum _ fun ν _ => continuous_const.sub
      (continuous_uHalfReTr.comp ((((hlink x μ).mul (hlink (uRectShift x μ) ν)).mul (hlink (uRectShift x ν) μ).inv).mul (hlink x ν).inv)))))

/-- Continuous 4D `SU(2)` Wilson transfer kernel `K_β(U, V)` without character expansion. -/
def uWilsonTransferKernel (β : ℝ) (Lsp : Fin 3 → ℕ) [∀ i, NeZero (Lsp i)] : C(USliceConfig Lsp × USliceConfig Lsp, ℝ) :=
  ⟨fun p => uSpatialHalfWeight β Lsp p.1 * uSpatialHalfWeight β Lsp p.2 *
      ∫ W : UGaugeSlice Lsp, ∏ x : USpatialSite Lsp, ∏ j : Fin 3, uNormPlaqWeight β (uTempPlaq p.1 p.2 W x j) ∂(uGaugeHaar Lsp),
    (((continuous_uSpatialHalfWeight β Lsp).comp continuous_fst).mul ((continuous_uSpatialHalfWeight β Lsp).comp continuous_snd)).mul
      (continuous_integral_snd (uGaugeHaar Lsp) (continuous_finsetProd _ fun x _ => continuous_finsetProd _ fun j _ =>
        (continuous_uNormPlaqWeight β).comp (cont_uTempPlaq_of (continuous_fst.comp continuous_fst) (continuous_snd.comp continuous_fst) continuous_snd x j)))⟩

theorem uWilsonTransferKernel_pos (β : ℝ) (Lsp : Fin 3 → ℕ) [∀ i, NeZero (Lsp i)] (U V : USliceConfig Lsp) :
    0 < uWilsonTransferKernel β Lsp (U, V) := by
  refine mul_pos (mul_pos (Real.exp_pos _) (Real.exp_pos _)) ?_
  have hc : Continuous fun W : UGaugeSlice Lsp => ∏ x, ∏ j, uNormPlaqWeight β (uTempPlaq U V W x j) :=
    continuous_finsetProd _ fun x _ => continuous_finsetProd _ fun j _ => (continuous_uNormPlaqWeight β).comp (cont_uTempPlaq_of continuous_const continuous_const continuous_id x j)
  have hp : ∀ W, 0 < ∏ x, ∏ j, uNormPlaqWeight β (uTempPlaq U V W x j) := fun W => Finset.prod_pos fun _ _ => Finset.prod_pos fun _ _ => Real.exp_pos _
  exact integral_pos_of_integrable_nonneg_nonzero hc (uCont_integrable hc) (fun W => (hp W).le) (hp 1).ne'

theorem integral_uWilsonTransferKernel_pos (β : ℝ) (Lsp : Fin 3 → ℕ) [∀ i, NeZero (Lsp i)] :
    0 < ∫ U, ∫ V, uWilsonTransferKernel β Lsp (U, V) ∂(uSliceHaar Lsp) ∂(uSliceHaar Lsp) := by
  set K := uWilsonTransferKernel β Lsp
  have hinner : ∀ U, 0 < ∫ V, K (U, V) ∂(uSliceHaar Lsp) := fun U => by
    have hc : Continuous fun V => K (U, V) := K.continuous.comp (continuous_const.prodMk continuous_id)
    exact integral_pos_of_integrable_nonneg_nonzero hc (uCont_integrable hc) (fun V => (uWilsonTransferKernel_pos β Lsp U V).le) (uWilsonTransferKernel_pos β Lsp U U).ne'
  have houter : Continuous fun U => ∫ V, K (U, V) ∂(uSliceHaar Lsp) := continuous_integral_snd (uSliceHaar Lsp) (f := fun U V => K (U, V)) K.continuous
  exact integral_pos_of_integrable_nonneg_nonzero houter (uCont_integrable houter) (fun U => (hinner U).le) (hinner (fun _ _ => 1)).ne'
end YMCentre.Unrestricted
