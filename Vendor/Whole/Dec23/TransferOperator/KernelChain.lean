import Vendor.Whole.Dec23.TransferOperator.KernelGap

/-!
# Steps of a kernel operator as an integral over chains

For a continuous kernel `K` on a compact space with a finite measure:

* `act μ K b`: the continuous function `x ↦ ∫ K(x, y) b(y) dμ(y)`; its class in `L²` is `kerOp μ K` of the class of `b`.
* `exists_continuous_eigen`: an `L²` eigenvector of nonzero eigenvalue is the class of a continuous function that is an
  eigenfunction at every point.
* `chainZ μ K n a b = ∫ a(u_0) b(u_n) ∏_{t < n} K(u_t, u_{t+1}) dμ(u)`; `chainZ_eigen`: it is `κ^n ∫ a f` at a continuous
  eigenfunction `f`; `chainZ_one_le`: it is at most `λ^n` at `a = b = 1` when `‖T g‖ ≤ λ ‖g‖` and `μ` is a probability.
* `hasRatio_of_eigen`: a compact symmetric positive operator with a ratio below `1` has the ratio `r` as soon as every
  eigenvalue with an eigenvector orthogonal to the top one is at most `r λ`.

Why it is here: the integral over chains is an integral over the links of a time slab of the 4D lattice, where the second
eigenvalue can be bounded by counting plaquettes.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RH.TransferOperator

open MeasureTheory Filter Topology

section chain

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [SecondCountableTopology X] [MeasurableSpace X]
  [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ]

/-- The class in `L²` of a continuous function. -/
noncomputable def cls (b : C(X, ℝ)) : L2 μ := ContinuousMap.toLp 2 μ ℝ b

theorem cls_ae (b : C(X, ℝ)) : (cls μ b : X → ℝ) =ᵐ[μ] fun x => b x := ContinuousMap.coeFn_toLp μ b

theorem inner_cls (a b : C(X, ℝ)) : inner ℝ (cls μ a) (cls μ b) = ∫ x, a x * b x ∂μ := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [cls_ae μ a, cls_ae μ b] with x h1 h2
  rw [h1, h2]
  simp [mul_comm]

/-- `x ↦ ∫ K(x, y) b(y) dμ(y)`, as a continuous function. -/
noncomputable def act (K : C(X × X, ℝ)) (b : C(X, ℝ)) : C(X, ℝ) :=
  ⟨fun x => smooth μ K (cls μ b) x, (smooth μ K (cls μ b)).continuous⟩

theorem act_apply (K : C(X × X, ℝ)) (b : C(X, ℝ)) (x : X) : act μ K b x = ∫ y, K (x, y) * b y ∂μ := by
  show smooth μ K (cls μ b) x = _
  rw [smooth_apply, inner_rowVec]
  refine integral_congr_ae ?_
  filter_upwards [cls_ae μ b] with y hy
  rw [hy]

theorem cls_act (K : C(X × X, ℝ)) (b : C(X, ℝ)) : cls μ (act μ K b) = kerOp μ K (cls μ b) := by
  apply Lp.ext
  filter_upwards [cls_ae μ (act μ K b), kerOp_ae_smooth μ K (cls μ b)] with x h1 h2
  rw [h1, h2]
  rfl

/-- **Eigenvectors are continuous**: an eigenvector of a nonzero eigenvalue is the class of a continuous eigenfunction. -/
theorem exists_continuous_eigen (K : C(X × X, ℝ)) {e : L2 μ} {κ : ℝ} (hκ : κ ≠ 0) (he : kerOp μ K e = κ • e) :
    ∃ f : C(X, ℝ), cls μ f = e ∧ act μ K f = κ • f := by
  let f : C(X, ℝ) := ⟨fun x => κ⁻¹ * smooth μ K e x, continuous_const.mul (smooth μ K e).continuous⟩
  have hf : cls μ f = e := by
    apply Lp.ext
    filter_upwards [cls_ae μ f, kerOp_ae_smooth μ K e, Lp.coeFn_smul κ e] with x h1 h2 h3
    rw [h1]
    show κ⁻¹ * smooth μ K e x = e x
    rw [← h2, he, h3]
    simp [hκ]
  refine ⟨f, hf, ?_⟩
  ext x
  show smooth μ K (cls μ f) x = κ * (κ⁻¹ * smooth μ K e x)
  rw [hf, mul_inv_cancel_left₀ hκ]

/-- The integral over the chains of `n` steps between the functions `a` and `b`. -/
noncomputable def chainZ (K : C(X × X, ℝ)) (n : ℕ) (a b : C(X, ℝ)) : ℝ :=
  ∫ u, a (u 0) * b (u (Fin.last n)) * ∏ t : Fin n, K (u t.castSucc, u t.succ) ∂(Measure.pi fun _ : Fin (n + 1) => μ)

theorem chainZ_zero (K : C(X × X, ℝ)) (a b : C(X, ℝ)) : chainZ μ K 0 a b = ∫ x, a x * b x ∂μ := by
  have hmp := measurePreserving_piUnique (fun _ : Fin 1 => μ)
  have h := hmp.integral_comp' (f := MeasurableEquiv.piUnique fun _ : Fin 1 => X) fun x => a x * b x
  rw [← h]
  unfold chainZ
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one]
  rfl

theorem chainZ_succ (K : C(X × X, ℝ)) (n : ℕ) (a b : C(X, ℝ)) : chainZ μ K (n + 1) a b = chainZ μ K n a (act μ K b) := by
  have hmp := (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 2) => μ) (Fin.last (n + 1))).symm
  unfold chainZ
  rw [← hmp.integral_comp' (f := (MeasurableEquiv.piFinSuccAbove (fun _ => X) (Fin.last (n + 1))).symm)]
  have hv : ∀ p : X × (Fin (n + 1) → X),
      ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 2) => X) (Fin.last (n + 1))).symm p : Fin (n + 2) → X) =
        Fin.snoc p.2 p.1 := fun p => Fin.insertNth_last' p.1 p.2
  simp only [hv]
  have hw : ∀ p : X × (Fin (n + 1) → X),
      a ((Fin.snoc p.2 p.1 : Fin (n + 2) → X) 0) * b ((Fin.snoc p.2 p.1 : Fin (n + 2) → X) (Fin.last (n + 1))) *
        ∏ t : Fin (n + 1), K ((Fin.snoc p.2 p.1 : Fin (n + 2) → X) t.castSucc, (Fin.snoc p.2 p.1 : Fin (n + 2) → X) t.succ) =
      (a (p.2 0) * ∏ t : Fin n, K (p.2 t.castSucc, p.2 t.succ)) * (K (p.2 (Fin.last n), p.1) * b p.1) := fun p => by
    rw [Fin.prod_univ_castSucc]
    simp only [Fin.snoc_last, Fin.snoc_castSucc, Fin.succ_last, Fin.succ_castSucc]
    have h0 : (Fin.snoc p.2 p.1 : Fin (n + 2) → X) 0 = p.2 0 := Fin.snoc_castSucc (α := fun _ => X) p.1 p.2 0
    rw [h0]
    ring
  simp only [hw]
  have hc : Continuous fun p : X × (Fin (n + 1) → X) =>
      (a (p.2 0) * ∏ t : Fin n, K (p.2 t.castSucc, p.2 t.succ)) * (K (p.2 (Fin.last n), p.1) * b p.1) := by
    refine Continuous.mul (Continuous.mul (a.continuous.comp (by fun_prop)) (continuous_finsetProd _ fun t _ => ?_)) ?_
    · exact K.continuous.comp (by fun_prop)
    · exact (K.continuous.comp (by fun_prop)).mul (b.continuous.comp continuous_fst)
  rw [integral_prod_symm _ (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  simp only
  rw [integral_const_mul, act_apply]
  ring

theorem chainZ_smul (K : C(X × X, ℝ)) (n : ℕ) (a b : C(X, ℝ)) (κ : ℝ) :
    chainZ μ K n a (κ • b) = κ * chainZ μ K n a b := by
  unfold chainZ
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  simp only [ContinuousMap.smul_apply, smul_eq_mul]
  ring

/-- **At an eigenfunction the integral over chains is a power of the eigenvalue.** -/
theorem chainZ_eigen (K : C(X × X, ℝ)) (n : ℕ) (a : C(X, ℝ)) {f : C(X, ℝ)} {κ : ℝ} (hf : act μ K f = κ • f) :
    chainZ μ K n a f = κ ^ n * ∫ x, a x * f x ∂μ := by
  induction n with
  | zero => rw [chainZ_zero, pow_zero, one_mul]
  | succ n ih => rw [chainZ_succ, hf, chainZ_smul, ih, pow_succ]; ring

theorem chainZ_eq_inner (K : C(X × X, ℝ)) (n : ℕ) (a b : C(X, ℝ)) :
    chainZ μ K n a b = inner ℝ (cls μ a) ((kerOp μ K ^ n) (cls μ b)) := by
  induction n generalizing b with
  | zero => rw [chainZ_zero, pow_zero, ← inner_cls]; rfl
  | succ n ih => rw [chainZ_succ, ih, cls_act, pow_succ]; rfl

theorem chainZ_one_le [IsProbabilityMeasure μ] (K : C(X × X, ℝ)) {lam : ℝ} (h0 : 0 ≤ lam)
    (h : ∀ g : L2 μ, ‖kerOp μ K g‖ ≤ lam * ‖g‖) (n : ℕ) : chainZ μ K n 1 1 ≤ lam ^ n := by
  have h1 : ‖cls μ (1 : C(X, ℝ))‖ = 1 := by
    have := inner_cls μ (1 : C(X, ℝ)) 1
    rw [real_inner_self_eq_norm_sq] at this
    simp only [ContinuousMap.one_apply, mul_one, integral_const, probReal_univ, smul_eq_mul] at this
    nlinarith [norm_nonneg (cls μ (1 : C(X, ℝ)))]
  have h2 : ∀ g : L2 μ, ‖(kerOp μ K ^ n) g‖ ≤ lam ^ n * ‖g‖ := fun g => by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', mul_apply_eq_comp]
      calc ‖kerOp μ K ((kerOp μ K ^ n) g)‖ ≤ lam * ‖(kerOp μ K ^ n) g‖ := h _
        _ ≤ lam * (lam ^ n * ‖g‖) := mul_le_mul_of_nonneg_left ih h0
        _ = lam ^ (n + 1) * ‖g‖ := by ring
  rw [chainZ_eq_inner]
  calc inner ℝ (cls μ 1) ((kerOp μ K ^ n) (cls μ 1)) ≤ ‖cls μ (1 : C(X, ℝ))‖ * ‖(kerOp μ K ^ n) (cls μ 1)‖ :=
        real_inner_le_norm _ _
    _ ≤ 1 * (lam ^ n * 1) := by rw [h1]; have := h2 (cls μ 1); rw [h1] at this; linarith
    _ = lam ^ n := by ring

end chain

/-! ## The ratio from the eigenvalues -/

section ratio

universe u

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [TopologicalSpace.SeparableSpace H]

/-- The top eigenvalue bounds the operator. -/
theorem norm_le_of_ratio {T : H →L[ℝ] H} (hs : (T : H →ₗ[ℝ] H).IsSymmetric) {lam r : ℝ} {Ω : H} (hl : 0 < lam)
    (hr : r ≤ 1) (hΩ : ‖Ω‖ = 1) (hT : T Ω = lam • Ω) (hf : ∀ f, inner ℝ Ω f = 0 → ‖T f‖ ≤ r * lam * ‖f‖) (g : H) :
    ‖T g‖ ≤ lam * ‖g‖ := by
  set a := inner ℝ Ω g with ha
  set f := g - a • Ω with hfdef
  have hfo : inner ℝ Ω f = 0 := by
    rw [hfdef, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hΩ, ← ha]; ring
  have hg : g = a • Ω + f := by rw [hfdef]; abel
  have hTf : inner ℝ Ω (T f) = 0 := by
    have h1 : inner ℝ (T Ω) f = inner ℝ Ω (T f) := hs Ω f
    rw [← h1, hT, real_inner_smul_left, hfo, mul_zero]
  have h1 : ‖g‖ ^ 2 = a ^ 2 + ‖f‖ ^ 2 := by
    rw [hg, @norm_add_sq_real, real_inner_smul_left, hfo, norm_smul, hΩ, Real.norm_eq_abs, mul_one, sq_abs]; ring
  have h2 : ‖T g‖ ^ 2 = (a * lam) ^ 2 + ‖T f‖ ^ 2 := by
    rw [hg, map_add, map_smul, hT, smul_smul, @norm_add_sq_real, real_inner_smul_left, hTf, norm_smul, hΩ,
      Real.norm_eq_abs, mul_one, sq_abs]; ring
  have h3 : ‖T f‖ ≤ lam * ‖f‖ := (hf f hfo).trans (by nlinarith [mul_nonneg hl.le (norm_nonneg f)])
  refine le_of_sq_le_sq ?_ (mul_nonneg hl.le (norm_nonneg g))
  rw [h2, mul_pow, mul_pow, h1]
  nlinarith [pow_le_pow_left₀ (norm_nonneg (T f)) h3 2]

/-- **The ratio from the eigenvalues off the top one.** -/
theorem hasRatio_of_eigen {T : H →L[ℝ] H} (hc : IsCompactOperator T) (hs : (T : H →ₗ[ℝ] H).IsSymmetric)
    (hpos : ∀ f, 0 ≤ inner ℝ f (T f)) {lam r₀ r : ℝ} {Ω : H} (hl : 0 < lam) (hr₀ : r₀ < 1) (hr : 0 ≤ r) (hΩ : ‖Ω‖ = 1)
    (hT : T Ω = lam • Ω) (hf : ∀ f, inner ℝ Ω f = 0 → ‖T f‖ ≤ r₀ * lam * ‖f‖)
    (h : ∀ (κ : ℝ) (η : H), 0 < κ → ‖η‖ = 1 → T η = κ • η → inner ℝ Ω η = 0 → κ ≤ r * lam) : HasRatio T r := by
  obtain ⟨ι, hι, e, ev, he⟩ := exists_eigenbasis hc hs
  refine ⟨lam, Ω, hl, hΩ, hT, fun f hfo => ?_⟩
  have hei : ∀ i (g : H), inner ℝ (e i) (T g) = ev i * inner ℝ (e i) g := fun i g => by
    have h1 : inner ℝ (T (e i)) g = inner ℝ (e i) (T g) := hs (e i) g
    rw [← h1, he, real_inner_smul_left]
  have hnorm : ∀ g : H, HasSum (fun i => inner ℝ (e i) g ^ 2) (‖g‖ ^ 2) := fun g => by
    have h := e.hasSum_inner_mul_inner g g
    rw [real_inner_self_eq_norm_sq] at h
    refine h.congr_fun fun i => ?_
    rw [real_inner_comm (e i) g]; ring
  have hTn : HasSum (fun i => ev i ^ 2 * inner ℝ (e i) f ^ 2) (‖T f‖ ^ 2) := by
    refine (hnorm (T f)).congr_fun fun i => ?_
    rw [hei]; ring
  refine le_of_sq_le_sq ?_ (mul_nonneg (mul_nonneg hr hl.le) (norm_nonneg f))
  rw [mul_pow]
  refine hasSum_le (fun i => ?_) hTn ((hnorm f).mul_left _)
  have hev : 0 ≤ ev i := by
    have h1 := hpos (e i)
    rw [hei, real_inner_self_eq_norm_sq, e.orthonormal.1 i] at h1
    simpa using h1
  by_cases hi : ev i = lam
  · -- an eigenvector of the top eigenvalue is a multiple of `Ω`
    set a := inner ℝ Ω (e i) with ha
    set g := e i - a • Ω with hg
    have hgo : inner ℝ Ω g = 0 := by
      rw [hg, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hΩ, ← ha]; ring
    have hTg : T g = lam • g := by rw [hg, map_sub, map_smul, he, hT, hi]; module
    have h1 := hf g hgo
    rw [hTg, norm_smul, Real.norm_eq_abs, abs_of_pos hl] at h1
    have h2 : ‖g‖ = 0 := by
      by_contra hne
      have h3 : 0 < lam * ‖g‖ := mul_pos hl (lt_of_le_of_ne (norm_nonneg g) (Ne.symm hne))
      nlinarith
    have h4 : e i = a • Ω := by
      have := norm_eq_zero.1 h2
      rw [hg] at this
      exact sub_eq_zero.1 this
    rw [h4, real_inner_smul_left, hfo]
    simp
  · have ho : inner ℝ Ω (e i) = 0 := by
      have h1 : inner ℝ (T Ω) (e i) = inner ℝ Ω (T (e i)) := hs Ω (e i)
      rw [hT, he, real_inner_smul_left, inner_smul_right] at h1
      have h2 : (lam - ev i) * inner ℝ Ω (e i) = 0 := by linarith
      exact (mul_eq_zero.1 h2).resolve_left (sub_ne_zero.2 (Ne.symm hi))
    refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hev ?_ 2) (sq_nonneg _)
    rcases hev.eq_or_lt with h0 | h0
    · rw [← h0]; exact mul_nonneg hr hl.le
    · exact h (ev i) (e i) h0 (e.orthonormal.1 i) (he i) ho

end ratio

end RH.TransferOperator
