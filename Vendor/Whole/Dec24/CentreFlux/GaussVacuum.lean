import Vendor.Whole.Dec23.OneBox.BoxFlux
import Vendor.Whole.Dec23.TransferOperator.KernelChain

/-!
# Gauss's law for the transfer operator and the centre-even vacuum

* `compOp κ hκ`: `f ↦ f ∘ κ` on `L²` for a measure-preserving equivalence `κ`; it preserves the inner product and the
  integral (`inner_compOp`, `integral_compOp`) and commutes with the operator of a kernel invariant under `κ`
  (`compOp_kerOp`).
* `integral_top_ne_zero`: for a kernel `K > 0` whose operator is bounded by `λ`, a unit eigenvector of `λ` has nonzero
  integral. `eq_smul_top`: with a ratio `r < 1`, every eigenvector of `λ` is a multiple of the top one.
  `compOp_top`: so a symmetry of the kernel fixes the top eigenvector.
* **`transfer_gauge`**: an eigenvector of the transfer operator with a nonzero eigenvalue is the class of a continuous
  function that is invariant under every gauge transformation of the slice.
* `cubeFlip z`: `z` on the links in slice direction `0` that start on the plane `x 0 = 0`.
  **`vacuum_centre_even`**: the top eigenfunction of the transfer operator is unchanged by this flip.

Why it is here: it states for the operator what the kernel lemmas give: `transferKernel_gauge_left` makes the states
that survive a step gauge invariant, and the simplicity of the top eigenvalue (`RH.TransferOperator.exists_hasRatio`)
with the centre twist `RH.OneBox.kernelTwist` makes the top state even under the flip, the vacuum with no electric flux
through the plane.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RH.CentreFlux

open MeasureTheory Filter Topology StatementsV3 RH.TransferOperator RH.OneBox

section abstract

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [SecondCountableTopology X] [MeasurableSpace X]
  [BorelSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

/-- `f ↦ f ∘ κ` on `L²`. -/
noncomputable def compOp (κ : X ≃ᵐ X) (hκ : MeasurePreserving κ μ μ) : L2 μ →L[ℝ] L2 μ :=
  (Lp.compMeasurePreservingₗᵢ ℝ κ hκ).toContinuousLinearMap

theorem compOp_ae (κ : X ≃ᵐ X) (hκ : MeasurePreserving κ μ μ) (f : L2 μ) :
    (compOp κ hκ f : X → ℝ) =ᵐ[μ] fun x => f (κ x) :=
  Lp.coeFn_compMeasurePreserving f hκ

theorem comp_ae (κ : X ≃ᵐ X) (hκ : MeasurePreserving κ μ μ) {g g' : X → ℝ} (h : g =ᵐ[μ] g') :
    (fun x => g (κ x)) =ᵐ[μ] fun x => g' (κ x) :=
  hκ.quasiMeasurePreserving.ae_eq_comp h

theorem inner_compOp (κ : X ≃ᵐ X) (hκ : MeasurePreserving κ μ μ) (f g : L2 μ) :
    inner ℝ (compOp κ hκ f) (compOp κ hκ g) = inner ℝ f g :=
  LinearIsometry.inner_map_map (Lp.compMeasurePreservingₗᵢ ℝ κ hκ) f g

theorem integral_compOp (κ : X ≃ᵐ X) (hκ : MeasurePreserving κ μ μ) (f : L2 μ) :
    ∫ x, compOp κ hκ f x ∂μ = ∫ x, f x ∂μ := by
  rw [integral_congr_ae (compOp_ae κ hκ f)]
  exact hκ.integral_comp' (f := κ) fun x => f x

/-- **A symmetry of the kernel commutes with its operator.** -/
theorem compOp_kerOp {K : C(X × X, ℝ)} (κ : X ≃ᵐ X) (hκ : MeasurePreserving κ μ μ)
    (hinv : ∀ x y, K (κ x, κ y) = K (x, y)) (f : L2 μ) :
    compOp κ hκ (kerOp μ K f) = kerOp μ K (compOp κ hκ f) := by
  apply Lp.ext
  filter_upwards [compOp_ae κ hκ (kerOp μ K f), comp_ae κ hκ (kerOp_ae μ K f), kerOp_ae μ K (compOp κ hκ f)]
    with x h1 h2 h3
  rw [h1, h2, h3]
  rw [← hκ.integral_comp' (f := κ) fun y => K (κ x, y) * f y]
  refine integral_congr_ae ?_
  filter_upwards [compOp_ae κ hκ f] with y hy
  rw [hy, hinv]

theorem integral_smul_L2 (a : ℝ) (f : L2 μ) : ∫ x, (a • f : L2 μ) x ∂μ = a * ∫ x, f x ∂μ := by
  rw [← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_smul a f] with x hx
  rw [hx]
  rfl

/-- **The top eigenvector of a positive kernel has nonzero integral.** -/
theorem integral_top_ne_zero {K : C(X × X, ℝ)} (hKpos : ∀ p, 0 < K p) {lam : ℝ} {Ω : L2 μ}
    (hle : ∀ g : L2 μ, ‖kerOp μ K g‖ ≤ lam * ‖g‖) (hΩ : ‖Ω‖ = 1) (hT : kerOp μ K Ω = lam • Ω) :
    ∫ x, Ω x ∂μ ≠ 0 := by
  have : Nonempty X := nonempty_of_isProbabilityMeasure μ
  obtain ⟨p, -, hp⟩ := isCompact_univ.exists_isMinOn (Set.univ_nonempty (α := X × X)) K.continuous.continuousOn
  have hΛ : ∀ g : L2 μ, inner ℝ g (kerOp μ K g) ≤ lam * ‖g‖ ^ 2 := fun g => by
    have h1 := real_inner_le_norm g (kerOp μ K g)
    have h2 := mul_le_mul_of_nonneg_left (hle g) (norm_nonneg g)
    nlinarith
  have hu : inner ℝ Ω (kerOp μ K Ω) = lam * ‖Ω‖ ^ 2 := by
    rw [hT, inner_smul_right, real_inner_self_eq_norm_sq]
  have h1 := int_abs_sq_le μ (hKpos p) (fun q => hp (Set.mem_univ q)) hΛ hu
  intro hz
  rw [hz] at h1
  have h2 : ∫ x, |Ω x| ∂μ = 0 := by nlinarith [sq_nonneg (∫ x, |Ω x| ∂μ)]
  have h3 := (integral_eq_zero_iff_of_nonneg (fun x => abs_nonneg (Ω x)) (integrable_L2 μ Ω).abs).1 h2
  have h4 : Ω = 0 := by
    apply Lp.ext
    filter_upwards [h3, Lp.coeFn_zero ℝ 2 μ] with x hx hx0
    rw [hx0]
    simpa using hx
  rw [h4, norm_zero] at hΩ
  exact zero_ne_one hΩ

end abstract

section hilbert

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- **With a ratio below one, every eigenvector of the top eigenvalue is a multiple of the top one.** -/
theorem eq_smul_top {T : H →L[ℝ] H} {lam r : ℝ} {Ω : H} (hl : 0 < lam) (hr : r < 1) (hT : T Ω = lam • Ω)
    (hΩ : ‖Ω‖ = 1) (hf : ∀ f, inner ℝ Ω f = 0 → ‖T f‖ ≤ r * lam * ‖f‖) {v : H} (hv : T v = lam • v) :
    v = inner ℝ Ω v • Ω := by
  set a := inner ℝ Ω v with ha
  set g := v - a • Ω with hg
  have hgo : inner ℝ Ω g = 0 := by
    rw [hg, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hΩ, ← ha]; ring
  have hTg : T g = lam • g := by rw [hg, map_sub, map_smul, hv, hT]; module
  have h1 := hf g hgo
  rw [hTg, norm_smul, Real.norm_eq_abs, abs_of_pos hl] at h1
  have h2 : ‖g‖ = 0 := by
    by_contra hne
    have h3 : 0 < lam * ‖g‖ := mul_pos hl (lt_of_le_of_ne (norm_nonneg g) (Ne.symm hne))
    nlinarith
  have h4 := norm_eq_zero.1 h2
  rw [hg] at h4
  exact sub_eq_zero.1 h4

end hilbert

section abstract2

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [SecondCountableTopology X] [MeasurableSpace X]
  [BorelSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

/-- **A symmetry of a positive kernel fixes its top eigenvector.** -/
theorem compOp_top {K : C(X × X, ℝ)} (hKpos : ∀ p, 0 < K p) (κ : X ≃ᵐ X) (hκ : MeasurePreserving κ μ μ)
    (hinv : ∀ x y, K (κ x, κ y) = K (x, y)) {lam r : ℝ} {Ω : L2 μ} (hl : 0 < lam) (hr : r < 1)
    (hΩ : ‖Ω‖ = 1) (hT : kerOp μ K Ω = lam • Ω) (hf : ∀ f, inner ℝ Ω f = 0 → ‖kerOp μ K f‖ ≤ r * lam * ‖f‖)
    (hsymm : ((kerOp μ K : L2 μ →L[ℝ] L2 μ) : L2 μ →ₗ[ℝ] L2 μ).IsSymmetric) :
    compOp κ hκ Ω = Ω := by
  have : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by norm_num⟩
  have hle := norm_le_of_ratio hsymm hl hr.le hΩ hT hf
  have hv : kerOp μ K (compOp κ hκ Ω) = lam • compOp κ hκ Ω := by
    rw [← compOp_kerOp κ hκ hinv, hT, map_smul]
  have h1 := eq_smul_top hl hr hT hΩ hf hv
  set a := inner ℝ Ω (compOp κ hκ Ω)
  have h2 : ∫ x, compOp κ hκ Ω x ∂μ = a * ∫ x, Ω x ∂μ := by
    conv_lhs => rw [h1]
    exact integral_smul_L2 a Ω
  rw [integral_compOp] at h2
  have h0 := integral_top_ne_zero hKpos hle hΩ hT
  have ha : a = 1 := by
    have : (a - 1) * ∫ x, Ω x ∂μ = 0 := by linarith
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right h0)
  rw [h1, ha, one_smul]

end abstract2

/-! ## The transfer operator of the cubic slice -/

variable {N L : ℕ} [NeZero L]

/-- **Gauss's law for the transfer operator**: an eigenvector with a nonzero eigenvalue is the class of a continuous
function that every gauge transformation of the slice leaves unchanged. -/
theorem transfer_gauge (N L : ℕ) [NeZero L] (β : ℝ) {e : L2 (sliceHaar N L)} {κ : ℝ} (hκ : κ ≠ 0)
    (he : transfer N L β e = κ • e) :
    ∃ f : C(SliceConfig N L, ℝ), cls (sliceHaar N L) f = e ∧
      ∀ (g : SliceGauge N L) (U : SliceConfig N L), f (sliceRotate g U) = f U := by
  obtain ⟨f, hf, hfe⟩ := exists_continuous_eigen (sliceHaar N L) (transferKernel N L β) hκ he
  refine ⟨f, hf, fun g U => ?_⟩
  have h1 : ∀ V, f V = κ⁻¹ * act (sliceHaar N L) (transferKernel N L β) f V := fun V => by
    rw [hfe, ContinuousMap.smul_apply, smul_eq_mul, inv_mul_cancel_left₀ hκ]
  rw [h1, h1 U, act_apply, act_apply]
  simp only [transferKernel_gauge_left]

/-- `z` on the links in slice direction `0` that start on the plane `x 0 = 0`. -/
def cubeFlip {N L : ℕ} (z : SUN N) : SliceSite L → Fin 3 → SUN N :=
  fun x k => if k = 0 ∧ x 0 = 0 then z else 1

theorem sliceShift_zero {L : ℕ} (x : SliceSite L) {j : Fin 3} (hj : j ≠ 0) : (sliceShift x j) 0 = x 0 := by
  show x 0 + (Pi.single j 1 : SliceSite L) 0 = x 0
  rw [Pi.single_eq_of_ne (Ne.symm hj), add_zero]

theorem centreTwist_cubeFlip {N L : ℕ} {z : SUN N} (hz : ∀ g, z * g = g * z) (hz2 : z * z = 1) :
    CentreTwist (fun i (x : SliceSite L) => sliceShift x i) (cubeFlip z) where
  central q k g := by unfold cubeFlip; split_ifs <;> simp [hz]
  sq q k := by unfold cubeFlip; split_ifs <;> simp [hz2]
  shift p i j hji := by
    unfold cubeFlip
    by_cases hi : i = 0
    · subst hi
      rw [sliceShift_zero p hji]
    · simp [hi]

/-- The flip as a twist of the transfer kernel. -/
noncomputable def cubeTwist (N L : ℕ) [NeZero L] {z : SUN N} (hz : ∀ g, z * g = g * z) (hz2 : z * z = 1) (β : ℝ) :
    Twist (sliceHaar N L) (transferKernel N L β) :=
  kernelTwist (centreTwist_cubeFlip (L := L) hz hz2) β

/-- **The vacuum carries no electric flux**: the top eigenfunction `ω` of the transfer operator, with eigenvalue `λ`
bounding the operator, is unchanged by the centre flip through the plane `x 0 = 0`. -/
theorem vacuum_centre_even (N L : ℕ) [NeZero L] {β : ℝ} (hβ : 0 ≤ β) {z : SUN N}
    (hz : ∀ g, z * g = g * z) (hz2 : z * z = 1) :
    ∃ (lam : ℝ) (ω : C(SliceConfig N L, ℝ)), 0 < lam ∧
      (∀ f : L2 (sliceHaar N L), ‖transfer N L β f‖ ≤ lam * ‖f‖) ∧
      act (sliceHaar N L) (transferKernel N L β) ω = lam • ω ∧
      ∫ U, ω U * ω U ∂sliceHaar N L = 1 ∧ ∀ U, ω (RH.OneBox.twistLinks (cubeFlip z) U) = ω U := by
  have : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by norm_num⟩
  obtain ⟨r, -, hr1, lam, Ω, hl, hΩ1, hΩ, hf⟩ := transfer_hasRatio N L hβ
  have hle := norm_le_of_ratio (transfer_symm N L β) hl hr1.le hΩ1 hΩ hf
  set τ := cubeTwist N L hz hz2 β
  have hfix : compOp τ.κ τ.mp Ω = Ω :=
    compOp_top (fun p => transferKernel_pos β p.1 p.2) τ.κ τ.mp τ.inv hl hr1 hΩ1 hΩ hf (transfer_symm N L β)
  obtain ⟨ω, hω, hωe⟩ := exists_continuous_eigen (sliceHaar N L) (transferKernel N L β) hl.ne' hΩ
  refine ⟨lam, ω, hl, hle, hωe, ?_, fun U => ?_⟩
  · rw [← inner_cls, hω, real_inner_self_eq_norm_sq, hΩ1]; norm_num
  · -- `ω ∘ κ = ω` almost everywhere
    have hae : (fun V => ω (τ.κ V)) =ᵐ[sliceHaar N L] fun V => ω V := by
      have h1 := compOp_ae τ.κ τ.mp Ω
      rw [hfix] at h1
      have h2 : (Ω : SliceConfig N L → ℝ) =ᵐ[sliceHaar N L] fun V => ω V := by rw [← hω]; exact cls_ae _ ω
      have h3 := comp_ae τ.κ τ.mp h2
      filter_upwards [h1, h2, h3] with V e1 e2 e3
      rw [← e3, ← e1, e2]
    have h1 : ∀ V, ω V = lam⁻¹ * act (sliceHaar N L) (transferKernel N L β) ω V := fun V => by
      rw [hωe, ContinuousMap.smul_apply, smul_eq_mul, inv_mul_cancel_left₀ hl.ne']
    show ω (τ.κ U) = ω U
    rw [h1, h1 U, act_apply, act_apply]
    refine congrArg (fun t => lam⁻¹ * t) ?_
    rw [← τ.mp.integral_comp' (f := τ.κ) fun V => transferKernel N L β (τ.κ U, V) * ω V]
    refine integral_congr_ae ?_
    filter_upwards [hae] with V hV
    rw [τ.inv, hV]

end RH.CentreFlux
