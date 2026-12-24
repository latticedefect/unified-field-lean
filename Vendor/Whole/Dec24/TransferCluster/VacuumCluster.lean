import Vendor.Whole.Dec23.TransferOperator.KernelChain
import Vendor.Whole.Dec23.TransferOperator.LatticeGap

/-!
# Clustering in the vacuum from the spectral ratio

For a symmetric operator `T` with a unit eigenvector `Ω`, `T Ω = λ Ω`, and `‖T f‖ ≤ r λ ‖f‖` on `Ω^⊥` (the data of
`RH.TransferOperator.HasRatio`):

* `inner_pow_perp`, `norm_pow_perp_le`: `T^n` keeps `Ω^⊥` and is at most `(r λ)^n` there.
* `inner_pow_sub_le`: `|⟪φ, T^n ψ⟫ - λ^n ⟪φ, Ω⟫ ⟪Ω, ψ⟫| ≤ (r λ)^n ‖φ‖ ‖ψ‖`; `hasRatio_cluster`: the same divided by `λ^n`.
* `uniformGap_cluster`: under `RH.TransferOperator.UniformGap N β`, the slab integrals `chainZ` of slice observables
  dressed by the continuous top eigenfunction `ω` cluster at `e^{-δ t}`, with one `δ` for every side `L ≥ L₀`.
* `gram_eq_chainZ`: the Gram value `⟪f, (λ⁻¹ T)^[t] f⟫` of a continuous slice function is `chainZ t f f / λ^t`.

Why it is here: `UniformGap` is the lattice mass gap, and these are the consumers that turn it into decay of correlations
in Euclidean time of the 4D Wilson lattice, uniformly in the volume.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RH.TransferCluster

open MeasureTheory Filter Topology StatementsV3 RH.TransferOperator

section ratio

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- A power of a symmetric operator with the eigenvector `Ω` keeps `Ω^⊥`. -/
theorem inner_pow_perp {T : H →L[ℝ] H} (hs : (T : H →ₗ[ℝ] H).IsSymmetric) {lam : ℝ} {Ω : H} (hT : T Ω = lam • Ω)
    {f : H} (hf : inner ℝ Ω f = 0) (n : ℕ) : inner ℝ Ω ((T ^ n) f) = 0 := by
  induction n with
  | zero => simpa using hf
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp]
    have h1 : inner ℝ (T Ω) ((T ^ n) f) = inner ℝ Ω (T ((T ^ n) f)) := hs Ω _
    rw [← h1, hT, real_inner_smul_left, ih, mul_zero]

/-- On `Ω^⊥` the power `T^n` is at most `(r λ)^n`. -/
theorem norm_pow_perp_le {T : H →L[ℝ] H} (hs : (T : H →ₗ[ℝ] H).IsSymmetric) {lam r : ℝ} {Ω : H} (hl : 0 ≤ lam)
    (hr : 0 ≤ r) (hT : T Ω = lam • Ω) (hf : ∀ f, inner ℝ Ω f = 0 → ‖T f‖ ≤ r * lam * ‖f‖) {g : H}
    (hg : inner ℝ Ω g = 0) (n : ℕ) : ‖(T ^ n) g‖ ≤ (r * lam) ^ n * ‖g‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp]
    calc ‖T ((T ^ n) g)‖ ≤ r * lam * ‖(T ^ n) g‖ := hf _ (inner_pow_perp hs hT hg n)
      _ ≤ r * lam * ((r * lam) ^ n * ‖g‖) := mul_le_mul_of_nonneg_left ih (mul_nonneg hr hl)
      _ = (r * lam) ^ (n + 1) * ‖g‖ := by ring

theorem pow_apply_eigen {T : H →L[ℝ] H} {lam : ℝ} {Ω : H} (hT : T Ω = lam • Ω) (n : ℕ) : (T ^ n) Ω = lam ^ n • Ω := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', mul_apply_eq_comp, ih, map_smul, hT, smul_smul, pow_succ, mul_comm]

/-- **Clustering from the spectral ratio**: `|⟪φ, T^n ψ⟫ - λ^n ⟪φ, Ω⟫ ⟪Ω, ψ⟫| ≤ (r λ)^n ‖φ‖ ‖ψ‖`. -/
theorem inner_pow_sub_le {T : H →L[ℝ] H} (hs : (T : H →ₗ[ℝ] H).IsSymmetric) {lam r : ℝ} {Ω : H} (hl : 0 ≤ lam)
    (hr : 0 ≤ r) (hΩ : ‖Ω‖ = 1) (hT : T Ω = lam • Ω) (hf : ∀ f, inner ℝ Ω f = 0 → ‖T f‖ ≤ r * lam * ‖f‖)
    (φ ψ : H) (n : ℕ) :
    |inner ℝ φ ((T ^ n) ψ) - lam ^ n * (inner ℝ φ Ω * inner ℝ Ω ψ)| ≤ (r * lam) ^ n * ‖φ‖ * ‖ψ‖ := by
  set a := inner ℝ Ω ψ with ha
  set g := ψ - a • Ω with hgdef
  have hg : inner ℝ Ω g = 0 := by
    rw [hgdef, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hΩ, ← ha]; ring
  have hψ : ψ = a • Ω + g := by rw [hgdef]; abel
  have key : inner ℝ φ ((T ^ n) ψ) - lam ^ n * (inner ℝ φ Ω * a) = inner ℝ φ ((T ^ n) g) := by
    conv_lhs => rw [hψ, map_add, map_smul, pow_apply_eigen hT, inner_add_right, inner_smul_right, inner_smul_right]
    ring
  have hgn : ‖g‖ ≤ ‖ψ‖ := by
    have h1 : ‖ψ‖ ^ 2 = a ^ 2 + ‖g‖ ^ 2 := by
      rw [hψ, @norm_add_sq_real, real_inner_smul_left, hg, norm_smul, hΩ, Real.norm_eq_abs, mul_one, sq_abs]; ring
    nlinarith [sq_nonneg a, norm_nonneg g, norm_nonneg ψ]
  rw [key]
  calc |inner ℝ φ ((T ^ n) g)| ≤ ‖φ‖ * ‖(T ^ n) g‖ := abs_real_inner_le_norm _ _
    _ ≤ ‖φ‖ * ((r * lam) ^ n * ‖g‖) := mul_le_mul_of_nonneg_left (norm_pow_perp_le hs hl hr hT hf hg n) (norm_nonneg φ)
    _ ≤ ‖φ‖ * ((r * lam) ^ n * ‖ψ‖) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hgn (pow_nonneg (mul_nonneg hr hl) n)) (norm_nonneg φ)
    _ = (r * lam) ^ n * ‖φ‖ * ‖ψ‖ := by ring

/-- **Clustering from the spectral ratio**, normalised: `|⟪φ, T^t ψ⟫ / λ^t - ⟪φ, Ω⟫ ⟪Ω, ψ⟫| ≤ r^t ‖φ‖ ‖ψ‖`. -/
theorem hasRatio_cluster {T : H →L[ℝ] H} (hs : (T : H →ₗ[ℝ] H).IsSymmetric) {lam r : ℝ} {Ω : H} (hl : 0 < lam)
    (hr : 0 ≤ r) (hΩ : ‖Ω‖ = 1) (hT : T Ω = lam • Ω) (hf : ∀ f, inner ℝ Ω f = 0 → ‖T f‖ ≤ r * lam * ‖f‖)
    (φ ψ : H) (t : ℕ) :
    |inner ℝ φ ((T ^ t) ψ) / lam ^ t - inner ℝ φ Ω * inner ℝ Ω ψ| ≤ r ^ t * ‖φ‖ * ‖ψ‖ := by
  have hlt : 0 < lam ^ t := pow_pos hl t
  have h := inner_pow_sub_le hs hl.le hr hΩ hT hf φ ψ t
  have e : inner ℝ φ ((T ^ t) ψ) / lam ^ t - inner ℝ φ Ω * inner ℝ Ω ψ =
      (inner ℝ φ ((T ^ t) ψ) - lam ^ t * (inner ℝ φ Ω * inner ℝ Ω ψ)) / lam ^ t := by
    field_simp
  rw [e, abs_div, abs_of_pos hlt, div_le_iff₀ hlt]
  calc _ ≤ (r * lam) ^ t * ‖φ‖ * ‖ψ‖ := h
    _ = r ^ t * ‖φ‖ * ‖ψ‖ * lam ^ t := by ring

end ratio

/-! ## The lattice -/

section lattice

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [SecondCountableTopology X] [MeasurableSpace X]
  [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ]

/-- A continuous function times a unit function in `L²` has norm at most its sup norm. -/
theorem norm_cls_mul_le (a ω : C(X, ℝ)) (hω : ∫ x, ω x * ω x ∂μ = 1) : ‖cls μ (a * ω)‖ ≤ ‖a‖ := by
  have h1 : ‖cls μ (a * ω)‖ ^ 2 = ∫ x, (a * ω) x * (a * ω) x ∂μ := by
    rw [← real_inner_self_eq_norm_sq, inner_cls]
  have hc : ∀ f : C(X, ℝ), Integrable (fun x => f x) μ := fun f =>
    f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h2 : ∫ x, (a * ω) x * (a * ω) x ∂μ ≤ ∫ x, ‖a‖ ^ 2 * (ω x * ω x) ∂μ := by
    refine integral_mono (hc ((a * ω) * (a * ω))) ((hc (ω * ω)).const_mul _) fun x => ?_
    have hx : |a x| ≤ ‖a‖ := by rw [← Real.norm_eq_abs]; exact a.norm_coe_le_norm x
    have hx2 : a x ^ 2 ≤ ‖a‖ ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hx 2
    simp only [ContinuousMap.mul_apply]
    nlinarith [mul_self_nonneg (ω x)]
  rw [integral_const_mul, hω, mul_one] at h2
  nlinarith [norm_nonneg (cls μ (a * ω)), norm_nonneg a]

end lattice

/-- **The vacuum two-point functions of slice observables cluster, uniformly in the volume.** Under `UniformGap N β`
there are `δ > 0` and `L₀` such that at every side `L ≥ L₀` the transfer operator has a continuous top eigenfunction
`ω` of norm one, and for all continuous `a`, `b` on a slice and every time `t`,
`|chainZ t (a ω) (b ω) / λ^t - (∫ a ω²)(∫ b ω²)| ≤ e^{-δ t} ‖a‖ ‖b‖`. -/
theorem uniformGap_cluster {N : ℕ} {β : ℝ} (h : UniformGap N β) :
    ∃ δ > 0, ∃ L₀ : ℕ, ∀ (L : ℕ) [NeZero L], L₀ ≤ L →
      ∃ (lam : ℝ) (ω : C(SliceConfig N L, ℝ)), 0 < lam ∧ act (sliceHaar N L) (transferKernel N L β) ω = lam • ω ∧
        ∫ U, ω U * ω U ∂sliceHaar N L = 1 ∧ ∀ (a b : C(SliceConfig N L, ℝ)) (t : ℕ),
          |chainZ (sliceHaar N L) (transferKernel N L β) t (a * ω) (b * ω) / lam ^ t -
              (∫ U, a U * ω U ^ 2 ∂sliceHaar N L) * (∫ U, b U * ω U ^ 2 ∂sliceHaar N L)|
            ≤ Real.exp (-δ * t) * ‖a‖ * ‖b‖ := by
  obtain ⟨δ, hδ, L₀, hL⟩ := h
  refine ⟨δ, hδ, L₀, fun L _ hL₀ => ?_⟩
  obtain ⟨lam, Ω, hl, hΩ, hT, hf⟩ := hL L hL₀
  obtain ⟨ω, hω, hact⟩ := exists_continuous_eigen (sliceHaar N L) (transferKernel N L β) hl.ne' (e := Ω) hT
  have hω1 : ∫ U, ω U * ω U ∂sliceHaar N L = 1 := by
    rw [← inner_cls, hω, real_inner_self_eq_norm_sq, hΩ, one_pow]
  refine ⟨lam, ω, hl, hact, hω1, fun a b t => ?_⟩
  have hc := hasRatio_cluster (transfer_symm N L β) hl (Real.exp_pos (-δ)).le hΩ hT hf
    (cls (sliceHaar N L) (a * ω)) (cls (sliceHaar N L) (b * ω)) t
  have e1 : inner ℝ (cls (sliceHaar N L) (a * ω)) Ω = ∫ U, a U * ω U ^ 2 ∂sliceHaar N L := by
    rw [← hω, inner_cls]
    refine integral_congr_ae (Eventually.of_forall fun U => ?_)
    simp only [ContinuousMap.mul_apply]; ring
  have e2 : inner ℝ Ω (cls (sliceHaar N L) (b * ω)) = ∫ U, b U * ω U ^ 2 ∂sliceHaar N L := by
    rw [← hω, inner_cls]
    refine integral_congr_ae (Eventually.of_forall fun U => ?_)
    simp only [ContinuousMap.mul_apply]; ring
  rw [e1, e2] at hc
  rw [chainZ_eq_inner]
  have hexp : Real.exp (-δ) ^ t = Real.exp (-δ * t) := by rw [← Real.exp_nat_mul]; ring_nf
  refine hc.trans ?_
  rw [hexp, mul_assoc, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  exact mul_le_mul (norm_cls_mul_le _ a ω hω1) (norm_cls_mul_le _ b ω hω1) (norm_nonneg _) (norm_nonneg a)

/-- `(c T)^[n] x = c^n (T^n) x`. -/
theorem iterate_smul_apply {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] (c : ℝ) (T : H →L[ℝ] H) (n : ℕ)
    (x : H) : (c • T)^[n] x = c ^ n • (T ^ n) x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, smul_apply, map_smul, smul_smul, pow_succ' T n, mul_apply_eq_comp,
      pow_succ c n, mul_comm (c ^ n) c]

/-- **The Gram value in slab integrals**: `⟪f, (λ⁻¹ T)^[t] f⟫ = chainZ t f f / λ^t` for a continuous slice function `f`. -/
theorem gram_eq_chainZ (N L : ℕ) [NeZero L] (β lam : ℝ) (f : C(SliceConfig N L, ℝ)) (t : ℕ) :
    inner ℝ (cls (sliceHaar N L) f) ((lam⁻¹ • transfer N L β)^[t] (cls (sliceHaar N L) f)) =
      chainZ (sliceHaar N L) (transferKernel N L β) t f f / lam ^ t := by
  rw [iterate_smul_apply, inner_smul_right, chainZ_eq_inner, inv_pow, div_eq_mul_inv, mul_comm]
  rfl

end RH.TransferCluster
