import Vendor.Whole.Dec23.TransferOperator.LatticeTrace
import Vendor.Whole.Dec23.TransferOperator.KernelGap

/-!
# The gap of the transfer operator of the 4D Wilson lattice

For `SU(N)` on `(ℤ/L)⁴` and `β ≥ 0`:

* `transfer_nonneg`: `0 ≤ ⟪f, transfer f⟫`. The kernel is the average over the gauge transformations of the two slices of
  `exp(β/N ∑ Re tr(V U⁻¹))`, the exponential of a Gram kernel.
* `transfer_spectrum_nonneg`: for `L ≥ 2` the partition function is `∑ λ_i ^ L` over eigenvalues `λ_i ≥ 0`.
* `transfer_hasRatio`: at every side `L` the transfer operator has a ratio `r < 1` between the top of its spectrum and the
  rest, the top eigenvalue being simple.
* `UniformGap N β`: one ratio `e^{-δ}`, `δ > 0`, for every side from some `L₀` on. This is the lattice mass gap at the
  coupling `β`.
* `uniformGap_zero`: `UniformGap N 0`.

Why it is here: `transfer_hasRatio` gives a gap at each volume, so what `UniformGap` asks beyond it is that the gap does
not close as the volume grows. At a weak coupling that is the input the 4D mass gap needs.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RH.TransferOperator

open MeasureTheory StatementsV3 Filter

variable {N L : ℕ} [NeZero L]

/-! ## Positivity -/

/-- The real and imaginary parts of the link matrices of a rotated slice, scaled by `√(β/N)`. -/
noncomputable def gramVec (β : ℝ) (j : SliceSite L × Fin 3 × Fin N × Fin N × Bool) (y : SliceGauge N L × SliceConfig N L) :
    ℝ :=
  Real.sqrt (β / N) * (if j.2.2.2.2 then ((sliceRotate y.1 y.2 j.1 j.2.1 : Matrix (Fin N) (Fin N) ℂ) j.2.2.1 j.2.2.2.1).re
    else ((sliceRotate y.1 y.2 j.1 j.2.1 : Matrix (Fin N) (Fin N) ℂ) j.2.2.1 j.2.2.2.1).im)

theorem continuous_gramVec (β : ℝ) (j : SliceSite L × Fin 3 × Fin N × Fin N × Bool) :
    Continuous (gramVec (N := N) (L := L) β j) := by
  have h : Continuous fun y : SliceGauge N L × SliceConfig N L =>
      (sliceRotate y.1 y.2 j.1 j.2.1 : Matrix (Fin N) (Fin N) ℂ) j.2.2.1 j.2.2.2.1 := by
    have h1 : Continuous fun y : SliceGauge N L × SliceConfig N L => sliceRotate y.1 y.2 j.1 j.2.1 := by
      unfold sliceRotate; fun_prop
    exact (continuous_subtype_val.comp h1).matrix_elem _ _
  unfold gramVec
  refine continuous_const.mul ?_
  split_ifs
  · exact Complex.continuous_re.comp h
  · exact Complex.continuous_im.comp h

theorem abs_gramVec_le (β : ℝ) (j : SliceSite L × Fin 3 × Fin N × Fin N × Bool) (y : SliceGauge N L × SliceConfig N L) :
    |gramVec β j y| ≤ Real.sqrt (β / N) := by
  have hn := entry_norm_bound_of_unitary (sliceRotate y.1 y.2 j.1 j.2.1).2.1 j.2.2.1 j.2.2.2.1
  unfold gramVec
  rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  refine mul_le_of_le_one_right (Real.sqrt_nonneg _) ?_
  split_ifs
  · exact (Complex.abs_re_le_norm _).trans hn
  · exact (Complex.abs_im_le_norm _).trans hn

theorem re_trace_mul_inv (g h : SUN N) :
    (Matrix.trace ((h * g⁻¹ : SUN N) : Matrix (Fin N) (Fin N) ℂ)).re =
      ∑ a, ∑ b, (((g : Matrix (Fin N) (Fin N) ℂ) a b).re * ((h : Matrix (Fin N) (Fin N) ℂ) a b).re +
        ((g : Matrix (Fin N) (Fin N) ℂ) a b).im * ((h : Matrix (Fin N) (Fin N) ℂ) a b).im) := by
  have hg : ((g⁻¹ : SUN N) : Matrix (Fin N) (Fin N) ℂ) = star (g : Matrix (Fin N) (Fin N) ℂ) := rfl
  rw [coe_mul_SUN, hg, Matrix.star_eq_conjTranspose, Matrix.trace, Complex.re_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Matrix.conjTranspose_apply]
  simp
  ring

/-- The time links between two slices can be rotated away: only `A⁻¹ B` is left. -/
theorem timeAction_rotate (A B : SliceGauge N L) (U V : SliceConfig N L) :
    timeAction (sliceRotate A U) (fun _ => 1) (sliceRotate B V) = timeAction U (fun x => (A x)⁻¹ * B x) V := by
  rw [timeAction_rotate_right, ← timeAction_symm, timeAction_rotate_right, ← timeAction_symm]
  congr 1
  funext x
  simp

theorem exp_timeAction_eq {β : ℝ} (hβ : 0 ≤ β) (A B : SliceGauge N L) (U V : SliceConfig N L) :
    Real.exp (-(β * timeAction U (fun x => (A x)⁻¹ * B x) V)) =
      Real.exp (-(β * (Fintype.card (SliceSite L) * 3))) *
        Real.exp (∑ j, gramVec (N := N) (L := L) β j (A, U) * gramVec β j (B, V)) := by
  rw [← timeAction_rotate, ← Real.exp_add]
  refine congrArg Real.exp ?_
  have hsq : Real.sqrt (β / N) * Real.sqrt (β / N) = β / N := Real.mul_self_sqrt (div_nonneg hβ (Nat.cast_nonneg N))
  have hJ : ∑ j, gramVec (N := N) (L := L) β j (A, U) * gramVec β j (B, V) =
      ∑ x : SliceSite L, ∑ i : Fin 3, β / N *
        (Matrix.trace ((sliceRotate B V x i * (sliceRotate A U x i)⁻¹ : SUN N) : Matrix (Fin N) (Fin N) ℂ)).re := by
    simp only [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun i _ => ?_
    rw [re_trace_mul_inv, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Fintype.sum_bool]
    simp only [gramVec, if_true, Bool.false_eq_true, if_false]
    linear_combination (((sliceRotate A U x i : Matrix (Fin N) (Fin N) ℂ) a b).re *
      ((sliceRotate B V x i : Matrix (Fin N) (Fin N) ℂ) a b).re +
      ((sliceRotate A U x i : Matrix (Fin N) (Fin N) ℂ) a b).im *
      ((sliceRotate B V x i : Matrix (Fin N) (Fin N) ℂ) a b).im) * hsq
  have hT : β * timeAction (sliceRotate A U) (fun _ => 1) (sliceRotate B V) =
      ∑ x : SliceSite L, ∑ i : Fin 3, (β - β / N *
        (Matrix.trace ((sliceRotate B V x i * (sliceRotate A U x i)⁻¹ : SUN N) : Matrix (Fin N) (Fin N) ℂ)).re) := by
    unfold timeAction
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have : timePlaquette (sliceRotate A U) (fun _ => 1) (sliceRotate B V) x i =
        sliceRotate B V x i * (sliceRotate A U x i)⁻¹ := by
      unfold timePlaquette; group
    rw [this]
    unfold plaq
    ring
  rw [hT, hJ]
  simp only [Finset.sum_sub_distrib]
  simp
  ring

/-- Product Haar measure on the time links and a slice. -/
noncomputable def pairHaar (N L : ℕ) [NeZero L] : Measure (SliceGauge N L × SliceConfig N L) :=
  (gaugeHaar N L).prod (sliceHaar N L)

instance : IsProbabilityMeasure (pairHaar N L) := by unfold pairHaar; infer_instance

/-- The kernel of one time step between two rotated slices. -/
noncomputable def rotKernel (β : ℝ) (y z : SliceGauge N L × SliceConfig N L) : ℝ :=
  Real.exp (-(β * timeAction y.2 (fun x => (y.1 x)⁻¹ * z.1 x) z.2))

theorem continuous_rotKernel (β : ℝ) :
    Continuous fun p : (SliceGauge N L × SliceConfig N L) × (SliceGauge N L × SliceConfig N L) => rotKernel β p.1 p.2 :=
  (continuous_linkIntegrand β).comp
    (f := fun p : (SliceGauge N L × SliceConfig N L) × (SliceGauge N L × SliceConfig N L) =>
      ((p.1.2, p.2.2), fun x => (p.1.1 x)⁻¹ * p.2.1 x)) (by fun_prop)

theorem norm_rotKernel_le {β : ℝ} (hβ : 0 ≤ β) (y z : SliceGauge N L × SliceConfig N L) : ‖rotKernel β y z‖ ≤ 1 := by
  unfold rotKernel
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hβ (timeAction_nonneg _ _ _)))

/-- The form of the rotated kernel is positive. -/
theorem rotForm_nonneg {β : ℝ} (hβ : 0 ≤ β) {G : SliceGauge N L × SliceConfig N L → ℝ} (hG : Integrable G (pairHaar N L)) :
    0 ≤ ∫ p, rotKernel β p.1 p.2 * (G p.1 * G p.2) ∂((pairHaar N L).prod (pairHaar N L)) := by
  have h := exp_form_nonneg (pairHaar N L) (gramVec (N := N) (L := L) β)
    (fun j => (continuous_gramVec β j).measurable) (abs_gramVec_le β) hG
  have he : ∀ p : (SliceGauge N L × SliceConfig N L) × (SliceGauge N L × SliceConfig N L),
      rotKernel β p.1 p.2 * (G p.1 * G p.2) = Real.exp (-(β * (Fintype.card (SliceSite L) * 3))) *
        (Real.exp (∑ j, gramVec (N := N) (L := L) β j p.1 * gramVec β j p.2) * (G p.1 * G p.2)) := fun p => by
    have h1 : rotKernel β p.1 p.2 = _ := exp_timeAction_eq hβ p.1.1 p.2.1 p.1.2 p.2.2
    rw [h1, mul_assoc]
  simp only [he]
  rw [integral_const_mul]
  exact mul_nonneg (Real.exp_pos _).le h

/-- Integrating the time links: the rotation of the first slice drops out. -/
theorem integral_rotKernel_links (β : ℝ) (A : SliceGauge N L) (U V : SliceConfig N L) :
    ∫ W, rotKernel β (A, U) (W, V) ∂gaugeHaar N L = linkKernel β U V := by
  have h := (gaugeHaar_mul_left fun x => (A x)⁻¹).integral_comp' (f := leftEquiv fun x => (A x)⁻¹)
    fun W => Real.exp (-(β * timeAction U W V))
  exact h

theorem integrable_rotKernel {β : ℝ} (hβ : 0 ≤ β) {g : SliceConfig N L → ℝ} (hg : Integrable g (sliceHaar N L))
    (y : SliceGauge N L × SliceConfig N L) (c : ℝ) :
    Integrable (fun z : SliceGauge N L × SliceConfig N L => rotKernel β y z * (c * g z.2)) (pairHaar N L) := by
  have hc : Continuous fun z => rotKernel β y z :=
    (continuous_rotKernel β).comp (f := fun z : SliceGauge N L × SliceConfig N L => (y, z)) (by fun_prop)
  have hs : Integrable (fun z : SliceGauge N L × SliceConfig N L => c * g z.2) (pairHaar N L) :=
    (hg.comp_snd (gaugeHaar N L)).const_mul c
  exact hs.bdd_mul (c := 1) hc.aestronglyMeasurable (Eventually.of_forall fun z => norm_rotKernel_le hβ y z)

/-- Integrating the second pair. -/
theorem integral_rotKernel {β : ℝ} (hβ : 0 ≤ β) {g : SliceConfig N L → ℝ} (hg : Integrable g (sliceHaar N L))
    (y : SliceGauge N L × SliceConfig N L) :
    ∫ z, rotKernel β y z * (g y.2 * g z.2) ∂pairHaar N L = ∫ V, linkKernel β y.2 V * (g y.2 * g V) ∂sliceHaar N L := by
  have h := integral_prod_symm (μ := gaugeHaar N L) (ν := sliceHaar N L)
    (fun z : SliceGauge N L × SliceConfig N L => rotKernel β y z * (g y.2 * g z.2)) (integrable_rotKernel hβ hg y (g y.2))
  refine h.trans (integral_congr_ae (Eventually.of_forall fun V => ?_))
  have h1 : ∫ W, rotKernel β y (W, V) * (g y.2 * g V) ∂gaugeHaar N L =
      (∫ W, rotKernel β y (W, V) ∂gaugeHaar N L) * (g y.2 * g V) := integral_mul_const _ _
  have h2 : ∫ W, rotKernel β y (W, V) ∂gaugeHaar N L = linkKernel β y.2 V := integral_rotKernel_links β y.1 y.2 V
  rw [h2] at h1
  exact h1

/-- The form of the link kernel is positive. -/
theorem linkForm_nonneg {β : ℝ} (hβ : 0 ≤ β) {g : SliceConfig N L → ℝ} (hg : Integrable g (sliceHaar N L)) :
    0 ≤ ∫ U, ∫ V, linkKernel β U V * (g U * g V) ∂sliceHaar N L ∂sliceHaar N L := by
  have hG : Integrable (fun y : SliceGauge N L × SliceConfig N L => g y.2) (pairHaar N L) := hg.comp_snd (gaugeHaar N L)
  have h := rotForm_nonneg hβ hG
  rw [integral_prod _ ((hG.mul_prod hG).bdd_mul (c := 1) (continuous_rotKernel β).aestronglyMeasurable
    (Eventually.of_forall fun p => norm_rotKernel_le hβ p.1 p.2))] at h
  simp only [integral_rotKernel hβ hg] at h
  have h2 : ∫ y, (∫ V, linkKernel β y.2 V * (g y.2 * g V) ∂sliceHaar N L) ∂pairHaar N L =
      ∫ U, ∫ V, linkKernel β U V * (g U * g V) ∂sliceHaar N L ∂sliceHaar N L := by
    unfold pairHaar
    rw [integral_fun_snd (μ := gaugeHaar N L) (ν := sliceHaar N L)
      fun U => ∫ V, linkKernel β U V * (g U * g V) ∂sliceHaar N L, probReal_univ, one_smul]
  rwa [h2] at h

/-- **The transfer operator is positive**: `0 ≤ ⟪f, transfer f⟫`. -/
theorem transfer_nonneg (N L : ℕ) [NeZero L] {β : ℝ} (hβ : 0 ≤ β) (f : L2 (sliceHaar N L)) :
    0 ≤ inner ℝ f (transfer N L β f) := by
  have hg : Integrable (fun U => Real.exp (-(β / 2 * sliceAction U)) * f U) (sliceHaar N L) := by
    refine (integrable_L2 _ f).bdd_mul (c := 1)
      (Real.continuous_exp.comp (continuous_const.mul continuous_sliceAction).neg).aestronglyMeasurable
      (Eventually.of_forall fun U => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg (by linarith) (sliceAction_nonneg U)))
  have h : inner ℝ f (transfer N L β f) = ∫ U, ∫ V, linkKernel β U V *
      ((Real.exp (-(β / 2 * sliceAction U)) * f U) * (Real.exp (-(β / 2 * sliceAction V)) * f V))
        ∂sliceHaar N L ∂sliceHaar N L := by
    unfold transfer
    rw [inner_kerOp, integral_prod _ (integrable_form _ _ f f)]
    refine integral_congr_ae (Eventually.of_forall fun U => integral_congr_ae (Eventually.of_forall fun V => ?_))
    show transferKernel N L β (U, V) * (f U * f V) = _
    rw [transferKernel_apply]
    ring
  rw [h]
  exact linkForm_nonneg hβ hg

/-- **The partition function over a nonnegative spectrum.** For `L ≥ 2` and `β ≥ 0` there is a countable Hilbert basis of
eigenvectors of the transfer operator, with eigenvalues `λ_i ≥ 0` and `∑ λ_i ^ L = wilsonPartitionFunction N L β`. -/
theorem transfer_spectrum_nonneg (N L : ℕ) [NeZero L] (hL : 2 ≤ L) {β : ℝ} (hβ : 0 ≤ β) :
    ∃ (ι : Type) (_ : Countable ι) (e : HilbertBasis ι ℝ (L2 (sliceHaar N L))) (lam : ι → ℝ),
      (∀ i, 0 ≤ lam i) ∧ (∀ i, transfer N L β (e i) = lam i • e i) ∧
        HasSum (fun i => lam i ^ L) (wilsonPartitionFunction N L β) := by
  obtain ⟨ι, hι, e, lam, he, hs⟩ := transfer_spectrum N L hL β
  refine ⟨ι, hι, e, lam, fun i => ?_, he, hs⟩
  have h := transfer_nonneg N L hβ (e i)
  rw [he, inner_smul_right, real_inner_self_eq_norm_sq, e.orthonormal.1 i] at h
  simpa using h

/-! ## The gap -/

/-- **A gap at every volume.** For `β ≥ 0` and every side `L`, the transfer operator has a ratio `r < 1`. -/
theorem transfer_hasRatio (N L : ℕ) [NeZero L] {β : ℝ} (hβ : 0 ≤ β) :
    ∃ r, 0 ≤ r ∧ r < 1 ∧ HasRatio (transfer N L β) r := by
  obtain ⟨p, -, hp⟩ := isCompact_univ.exists_isMinOn (Set.univ_nonempty (α := SliceConfig N L × SliceConfig N L))
    (transferKernel N L β).continuous.continuousOn
  exact exists_hasRatio (sliceHaar N L) (transferKernel_symm β) (transferKernel_pos β p.1 p.2)
    (fun q => hp (Set.mem_univ q)) (transfer_nonneg N L hβ)

/-- **The lattice mass gap at the coupling `β`**: one ratio `e^{-δ}`, `δ > 0`, between the top of the spectrum of the
transfer operator and the rest, for every side `L` from some `L₀` on. -/
def UniformGap (N : ℕ) (β : ℝ) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∃ L₀ : ℕ, ∀ (L : ℕ) [NeZero L], L₀ ≤ L → HasRatio (transfer N L β) (Real.exp (-δ))

/-- At zero coupling the transfer operator is the projection onto the constants, so the gap is uniform. -/
theorem uniformGap_zero (N : ℕ) : UniformGap N 0 := by
  refine ⟨1, one_pos, 0, fun L _ _ => ?_⟩
  have hK : ∀ p, transferKernel N L 0 p = 1 := fun p => by
    show Real.exp (-(0 / 2 * sliceAction p.1)) * linkKernel 0 p.1 p.2 * Real.exp (-(0 / 2 * sliceAction p.2)) = 1
    simp [linkKernel]
  have hT : ∀ f : L2 (sliceHaar N L), (transfer N L 0 f : SliceConfig N L → ℝ) =ᵐ[sliceHaar N L]
      fun _ => ∫ V, f V ∂sliceHaar N L := fun f => by
    filter_upwards [kerOp_ae (sliceHaar N L) (transferKernel N L 0) f] with U hU
    show (kerOp (sliceHaar N L) (transferKernel N L 0) f) U = _
    rw [hU]
    simp only [hK, one_mul]
  let Ω : L2 (sliceHaar N L) := ContinuousMap.toLp 2 (sliceHaar N L) ℝ 1
  have hΩ : (Ω : SliceConfig N L → ℝ) =ᵐ[sliceHaar N L] fun _ => 1 :=
    ContinuousMap.coeFn_toLp (sliceHaar N L) (1 : C(SliceConfig N L, ℝ))
  have hin : ∀ f : L2 (sliceHaar N L), inner ℝ Ω f = ∫ V, f V ∂sliceHaar N L := fun f => by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hΩ] with U hU
    rw [hU]; simp
  have hΩ1 : ∫ V, Ω V ∂sliceHaar N L = 1 := by
    rw [integral_congr_ae hΩ]; simp
  refine ⟨1, Ω, one_pos, ?_, ?_, fun f hf => ?_⟩
  · have h := hin Ω
    rw [real_inner_self_eq_norm_sq, hΩ1] at h
    nlinarith [norm_nonneg Ω]
  · rw [one_smul]
    apply Lp.ext
    filter_upwards [hT Ω, hΩ] with U h1 h2
    rw [h1, h2, hΩ1]
  · have h0 : transfer N L 0 f = 0 := by
      apply Lp.ext
      filter_upwards [hT f, Lp.coeFn_zero ℝ 2 (sliceHaar N L)] with U h1 h2
      rw [h1, h2, ← hin f, hf]
      rfl
    rw [h0, norm_zero]
    positivity

end RH.TransferOperator
