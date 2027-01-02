import Vendor.Whole.Jan02.ColourPoint.Levels

/-!
# The size of a state costs no more energy than the state

* `exists_weak`: a bounded list of states of finite energy whose images converge has a limit of finite energy, no larger.
* **`exists_abs`**: the absolute value of a state of finite energy has finite energy, no larger.
* **`res_nn`**: so the resolvent `(H + 1)⁻¹` keeps nonnegative states nonnegative.
* `ab_ground`: the absolute value of a state of lowest energy is one.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.ColourPoint

open MeasureTheory Filter Topology Complex Set RH.GravityLaw.ManyPoints
open scoped InnerProductSpace ContDiff ComplexConjugate NNReal

/-! ## 1. Limits -/

section general

variable {Q H : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem self_re (w : Q) : (⟪w, w⟫_ℂ).re = ‖w‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) w

/-- `A A†` is symmetric, and `‖A† f‖² = ⟨f, A A† f⟩`. -/
theorem adj_symm (A : Q →L[ℂ] H) (f g : H) : ⟪A (ContinuousLinearMap.adjoint A f), g⟫_ℂ = ⟪f, A (ContinuousLinearMap.adjoint A g)⟫_ℂ := by
  rw [← ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_left]

theorem adj_norm (A : Q →L[ℂ] H) (f : H) : ‖ContinuousLinearMap.adjoint A f‖ ^ 2 = (⟪f, A (ContinuousLinearMap.adjoint A f)⟫_ℂ).re := by
  rw [← self_re, ContinuousLinearMap.adjoint_inner_left]

/-- The square of the norm of an eigenstate. -/
theorem eig_norm (A : Q →L[ℂ] H) {c : ℝ} {x : H} (hx : (c : ℂ) • A (ContinuousLinearMap.adjoint A x) = x) :
    ‖(c : ℂ) • ContinuousLinearMap.adjoint A x‖ ^ 2 = c * ‖x‖ ^ 2 := by
  have h : ⟪(c : ℂ) • ContinuousLinearMap.adjoint A x, (c : ℂ) • ContinuousLinearMap.adjoint A x⟫_ℂ = c * ⟪x, x⟫_ℂ := by
    rw [inner_smul_right, ContinuousLinearMap.adjoint_inner_right, map_smul, hx]
  rw [← self_re, h, re_ofReal_mul, self_re]

/-- **Bounded lists have limits**: if `A u` comes as near to `x` as one likes with `‖u‖` at most `C` and a little, then `x = A v` with `‖v‖ ≤ C`. -/
theorem exists_weak (A : Q →L[ℂ] H) (x : H) {C : ℝ} (hC : 0 ≤ C) (h : ∀ ε : ℝ, 0 < ε → ∃ u, ‖u‖ ≤ C + ε ∧ ‖A u - x‖ ≤ ε) :
    ∃ v, A v = x ∧ ‖v‖ ≤ C := by
  choose u h1 h2 using fun n : ℕ => h (1 / ((n : ℝ) + 1)) (by positivity)
  have hb : ∀ n, ‖u n‖ ≤ C + 1 := fun n => (h1 n).trans (by
    have : 1 / ((n : ℝ) + 1) ≤ 1 := (div_le_one (by positivity)).2 (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
    linarith)
  have h0 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) (hyperfilter ℕ) (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.mono_left (Nat.hyperfilter_le_atTop)
  let D : ℕ → WeakDual ℂ Q := fun n => StrongDual.toWeakDual (InnerProductSpace.toDual ℂ Q (u n))
  have hK := WeakDual.isCompact_closedBall (𝕜 := ℂ) (0 : StrongDual ℂ Q) (C + 1)
  obtain ⟨l, -, hl⟩ := hK.ultrafilter_le_nhds' ((hyperfilter ℕ).map D) (Filter.univ_mem' (f := (hyperfilter ℕ : Filter ℕ)) fun n => by
    show InnerProductSpace.toDual ℂ Q (u n) ∈ Metric.closedBall 0 (C + 1)
    rw [mem_closedBall_zero_iff, LinearIsometryEquiv.norm_map]; exact hb n)
  set v := (InnerProductSpace.toDual ℂ Q).symm (WeakDual.toStrongDual l) with hv
  have hw : ∀ w, Tendsto (fun n => ⟪u n, w⟫_ℂ) (hyperfilter ℕ) (𝓝 ⟪v, w⟫_ℂ) := fun w => by
    have a := (WeakDual.eval_continuous w).continuousAt.tendsto.comp hl
    have e : ⟪v, w⟫_ℂ = l w := by rw [hv, InnerProductSpace.toDual_symm_apply]; rfl
    rw [e]
    exact a
  refine ⟨v, ?_, ?_⟩
  · refine ext_inner_right ℂ fun y => ?_
    have a := hw (ContinuousLinearMap.adjoint A y)
    simp only [ContinuousLinearMap.adjoint_inner_right] at a
    have b : Tendsto (fun n => A (u n)) (hyperfilter ℕ) (𝓝 x) :=
      tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _) h2 h0)
    exact tendsto_nhds_unique a (b.inner tendsto_const_nhds)
  · have a := (hw v).norm
    have b : ‖⟪v, v⟫_ℂ‖ ≤ (C + 0) * ‖v‖ := le_of_tendsto_of_tendsto a ((h0.const_add C).mul_const ‖v‖)
      (.of_forall fun n => (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (h1 n) (norm_nonneg _)))
    rw [inner_self_eq_norm_sq_to_K] at b
    simp only [add_zero, norm_pow, coe_algebraMap, norm_real, norm_norm] at b
    by_contra hc
    push Not at hc
    nlinarith [norm_nonneg v]

/-- A state of the least energy is an eigenstate. -/
theorem eig_of_min (A : Q →L[ℂ] H) {c : ℝ} (h : ∀ u, c * ‖A u‖ ^ 2 ≤ ‖u‖ ^ 2) {u : Q} (hu : ‖u‖ ^ 2 = c * ‖A u‖ ^ 2) :
    u = (c : ℂ) • ContinuousLinearMap.adjoint A (A u) := by
  set w := u - (c : ℂ) • ContinuousLinearMap.adjoint A (A u) with hw
  have e : ⟪w, w⟫_ℂ = ⟪u, w⟫_ℂ - c * ⟪A u, A w⟫_ℂ := by
    conv_lhs => rw [hw, inner_sub_left, inner_smul_left, conj_ofReal, ContinuousLinearMap.adjoint_inner_left, ← hw]
  have e' : ‖w‖ ^ 2 = (⟪u, w⟫_ℂ).re - c * (⟪A u, A w⟫_ℂ).re := by
    have a : (⟪w, w⟫_ℂ).re = ‖w‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) _
    rw [← a, e, sub_re, re_ofReal_mul]
  have key : ∀ t : ℝ, 2 * t * ‖w‖ ^ 2 ≤ t ^ 2 * (‖w‖ ^ 2 - c * ‖A w‖ ^ 2) := fun t => by
    have a := h (u - (t : ℂ) • w)
    rw [map_sub, map_smul, @norm_sub_sq ℂ, @norm_sub_sq ℂ, inner_smul_right, inner_smul_right, norm_smul, norm_smul, norm_real, mul_pow, mul_pow,
      Real.norm_eq_abs, sq_abs, hu] at a
    have b1 : RCLike.re ((t : ℂ) * ⟪u, w⟫_ℂ) = t * (⟪u, w⟫_ℂ).re := re_ofReal_mul _ _
    have b2 : RCLike.re ((t : ℂ) * ⟪A u, A w⟫_ℂ) = t * (⟪A u, A w⟫_ℂ).re := re_ofReal_mul _ _
    rw [b1, b2] at a
    rw [e'] at *
    nlinarith
  have hz : ‖w‖ ^ 2 ≤ 0 := by
    by_contra hc
    push Not at hc
    set q := ‖w‖ ^ 2 - c * ‖A w‖ ^ 2
    have a := key 1
    have q0 : 0 < q := by linarith
    have b := key (‖w‖ ^ 2 / q)
    have d : 2 * (‖w‖ ^ 2 / q) * ‖w‖ ^ 2 ≤ (‖w‖ ^ 2) ^ 2 / q := by
      calc _ ≤ (‖w‖ ^ 2 / q) ^ 2 * q := b
        _ = _ := by field_simp
    have f : 0 < (‖w‖ ^ 2) ^ 2 / q := by positivity
    have g : 2 * (‖w‖ ^ 2 / q) * ‖w‖ ^ 2 = 2 * ((‖w‖ ^ 2) ^ 2 / q) := by ring
    linarith
  exact sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm hz (sq_nonneg _))))

end general

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]

/-! ## 2. Sizes -/

theorem lip_abs : LipschitzWith 1 fun z : ℂ => ((‖z‖ : ℝ) : ℂ) := LipschitzWith.of_dist_le_mul fun z w => by
  rw [dist_eq_norm, dist_eq_norm, ← ofReal_sub, norm_real, NNReal.coe_one, one_mul]
  exact abs_norm_sub_norm_le z w

theorem lip_re : LipschitzWith 1 fun z : ℂ => ((z.re : ℝ) : ℂ) := LipschitzWith.of_dist_le_mul fun z w => by
  rw [dist_eq_norm, dist_eq_norm, ← ofReal_sub, norm_real, NNReal.coe_one, one_mul, ← sub_re]
  exact abs_re_le_norm _

theorem lip_im : LipschitzWith 1 fun z : ℂ => ((z.im : ℝ) : ℂ) := LipschitzWith.of_dist_le_mul fun z w => by
  rw [dist_eq_norm, dist_eq_norm, ← ofReal_sub, norm_real, NNReal.coe_one, one_mul, ← sub_im]
  exact abs_im_le_norm _

/-- The size of a state. -/
def ab (x : St ι) : St ι := lip_abs.compLp (by simp) x
/-- The real part. -/
def rp (x : St ι) : St ι := lip_re.compLp (by simp) x
/-- The imaginary part. -/
def ip (x : St ι) : St ι := lip_im.compLp (by simp) x

theorem ab_ae (x : St ι) : ∀ᵐ y, ab x y = ((‖x y‖ : ℝ) : ℂ) := lip_abs.coeFn_compLp _ x
theorem rp_ae (x : St ι) : ∀ᵐ y, rp x y = (((x y).re : ℝ) : ℂ) := lip_re.coeFn_compLp _ x
theorem ip_ae (x : St ι) : ∀ᵐ y, ip x y = (((x y).im : ℝ) : ℂ) := lip_im.coeFn_compLp _ x

/-- Nonnegative. -/
def NN (x : St ι) : Prop := ∀ᵐ y, x y = ((‖x y‖ : ℝ) : ℂ)
/-- Real. -/
def RR (x : St ι) : Prop := ∀ᵐ y, (x y).im = 0

theorem nn_ab (x : St ι) : NN (ab x) := by
  filter_upwards [ab_ae x] with y h
  rw [h, norm_real, norm_norm]

theorem NN.real {x : St ι} (h : NN x) : RR x := by
  filter_upwards [h] with y h
  rw [h, ofReal_im]

theorem rr_rp (x : St ι) : RR (rp x) := by filter_upwards [rp_ae x] with y h; rw [h, ofReal_im]
theorem rr_ip (x : St ι) : RR (ip x) := by filter_upwards [ip_ae x] with y h; rw [h, ofReal_im]

theorem add_ae (x y : St ι) : ∀ᵐ z, (x + y : St ι) z = x z + y z := Lp.coeFn_add x y
theorem sub_ae (x y : St ι) : ∀ᵐ z, (x - y : St ι) z = x z - y z := Lp.coeFn_sub x y
theorem smul_ae (c : ℂ) (x : St ι) : ∀ᵐ z, (c • x : St ι) z = c * x z := Lp.coeFn_smul c x
theorem zero_ae : ∀ᵐ z, (0 : St ι) z = 0 := Lp.coeFn_zero ℂ 2 (volume : Measure (ι → ℝ))

theorem split (x : St ι) : x = rp x + I • ip x := by
  refine Lp.ext ?_
  filter_upwards [add_ae (rp x) (I • ip x), smul_ae I (ip x), rp_ae x, ip_ae x] with y a b c d
  rw [a, b, c, d, mul_comm]; exact (re_add_im _).symm

/-- A real state is the difference of two nonnegative ones. -/
theorem nn_up {x : St ι} (h : RR x) : NN (ab x + x) := by
  filter_upwards [add_ae (ab x) x, ab_ae x, h] with y a b c
  have e : x y = (((x y).re : ℝ) : ℂ) := Complex.ext rfl (by rw [ofReal_im]; exact c)
  have n : ‖x y‖ = |(x y).re| := by rw [e, norm_real, ofReal_re, Real.norm_eq_abs]
  rw [a, b, n, e, ofReal_re, ← ofReal_add, norm_real, Real.norm_of_nonneg (by linarith [neg_abs_le (x y).re])]

theorem nn_down {x : St ι} (h : RR x) : NN (ab x - x) := by
  filter_upwards [sub_ae (ab x) x, ab_ae x, h] with y a b c
  have e : x y = (((x y).re : ℝ) : ℂ) := Complex.ext rfl (by rw [ofReal_im]; exact c)
  have n : ‖x y‖ = |(x y).re| := by rw [e, norm_real, ofReal_re, Real.norm_eq_abs]
  rw [a, b, n, e, ofReal_re, ← ofReal_sub, norm_real, Real.norm_of_nonneg (by linarith [le_abs_self (x y).re])]

theorem real_split (x : St ι) : x = (1 / 2 : ℂ) • (ab x + x) - (1 / 2 : ℂ) • (ab x - x) := by
  rw [← smul_sub, add_sub_sub_cancel, ← two_smul ℂ x, smul_smul]; norm_num

/-- What holds for nonnegative states, and for sums and multiples, holds for all whose parts it asks for. -/
theorem nn_induction {p : St ι → Prop} (hs : ∀ (c : ℂ) x, p x → p (c • x)) (ha : ∀ x y, p x → p y → p (x + y)) (x : St ι)
    (h1 : p (ab (rp x) + rp x)) (h2 : p (ab (rp x) - rp x)) (h3 : p (ab (ip x) + ip x)) (h4 : p (ab (ip x) - ip x)) : p x := by
  have e : ∀ z : St ι, p (ab z + z) → p (ab z - z) → p z := fun z a b => by
    rw [real_split z, sub_eq_add_neg, ← neg_smul]
    exact ha _ _ (hs _ _ a) (hs _ _ b)
  rw [split x]
  exact ha _ _ (e _ h1 h2) (hs _ _ (e _ h3 h4))

theorem norm_ab (x : St ι) : ‖ab x‖ = ‖x‖ := by
  rw [Lp.norm_def, Lp.norm_def]
  refine congrArg _ (eLpNorm_congr_norm_ae ?_)
  filter_upwards [ab_ae x] with y h
  rw [h, norm_real, norm_norm]

theorem ab_sub_le (x y : St ι) : ‖ab x - ab y‖ ≤ ‖x - y‖ := by
  have h := lip_abs.norm_compLp_sub_le (by simp) x y
  rwa [NNReal.coe_one, one_mul] at h

theorem re_inner (x y : St ι) : (⟪x, y⟫_ℂ).re = ∫ z, (⟪x z, y z⟫_ℂ).re := by
  rw [L2.inner_def]
  exact (integral_re (L2.integrable_inner (𝕜 := ℂ) x y)).symm

theorem integrable_re (x y : St ι) : Integrable fun z => (⟪x z, y z⟫_ℂ).re := (L2.integrable_inner (𝕜 := ℂ) x y).re

theorem inner_le_ab (x : St ι) {f : St ι} (hf : NN f) : (⟪x, f⟫_ℂ).re ≤ (⟪ab x, f⟫_ℂ).re := by
  rw [re_inner, re_inner]
  refine integral_mono_ae (integrable_re x f) (integrable_re (ab x) f) ?_
  filter_upwards [hf, ab_ae x] with y a b
  rw [b, a]
  simp only [RCLike.inner_apply, conj_ofReal, re_ofReal_mul, conj_re, ofReal_re]
  exact mul_le_mul_of_nonneg_left (re_le_norm _) (norm_nonneg _)

/-- Two nonnegative states at right angles are never both there. -/
theorem nn_orth {x f : St ι} (hx : NN x) (hf : NN f) (h : ⟪x, f⟫_ℂ = 0) : ∀ᵐ y, x y = 0 ∨ f y = 0 := by
  have h1 := re_inner x f
  rw [h, zero_re] at h1
  have e : ∀ᵐ z, (⟪x z, f z⟫_ℂ).re = ‖f z‖ * ‖x z‖ := by
    filter_upwards [hx, hf] with z a b
    rw [a, b]; simp [RCLike.inner_apply]
  have h2 := (integral_eq_zero_iff_of_nonneg_ae (e.mono fun z a => by rw [a]; exact mul_nonneg (norm_nonneg _) (norm_nonneg _)) (integrable_re x f)).1 h1.symm
  filter_upwards [h2, e] with z a b
  rw [b] at a
  rcases mul_eq_zero.1 a with c | c
  · exact Or.inr (norm_eq_zero.1 c)
  · exact Or.inl (norm_eq_zero.1 c)

/-! ## 3. The energy of the size -/

theorem norm_toSt_mono {f g : Test ι} (h : ∀ x, ‖f.1 x‖ ≤ ‖g.1 x‖) : ‖toSt f‖ ≤ ‖toSt g‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [norm_toSt, norm_toSt]
  exact integral_mono (integrable_sq f) (integrable_sq g) fun x => pow_le_pow_left₀ (norm_nonneg _) (h x) 2

/-- A function that varies less has less of a slope. -/
theorem pd_mono {f g : Test ι} (h : ∀ x y, ‖f.1 x - f.1 y‖ ≤ ‖g.1 x - g.1 y‖) (k : ι) (x : ι → ℝ) : ‖(pd k f).1 x‖ ≤ ‖(pd k g).1 x‖ := by
  have hd : ∀ f : Test ι, Tendsto (fun t : ℝ => ‖t⁻¹ • (f.1 (x + t • Pi.single k 1) - f.1 x)‖) (𝓝[≠] 0) (𝓝 ‖(pd k f).1 x‖) := fun f => by
    have a := ((diff f x).hasFDerivAt.hasLineDerivAt (Pi.single k 1)).tendsto_slope_zero
    exact a.norm
  refine le_of_tendsto_of_tendsto' (hd f) (hd g) fun t => ?_
  rw [norm_smul, norm_smul]
  exact mul_le_mul_of_nonneg_left (h _ _) (norm_nonneg _)

theorem ofTest_mono (W : Pot ι κ) {f g : Test ι} (h0 : ∀ x, ‖f.1 x‖ ≤ ‖g.1 x‖) (h1 : ∀ x y, ‖f.1 x - f.1 y‖ ≤ ‖g.1 x - g.1 y‖) :
    ‖ofTest W f‖ ≤ ‖ofTest W g‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [norm_dom, norm_dom]
  refine Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) ?_ 2
  rw [part_ofTest, part_ofTest]
  refine norm_toSt_mono fun x => ?_
  match i with
  | none => exact h0 x
  | some (.inl k) =>
    show ‖(W.s : ℂ) * (pd k f).1 x‖ ≤ ‖(W.s : ℂ) * (pd k g).1 x‖
    rw [norm_mul, norm_mul]
    exact mul_le_mul_of_nonneg_left (pd_mono h1 k x) (norm_nonneg _)
  | some (.inr c) =>
    show ‖(W.P c x : ℂ) * f.1 x‖ ≤ ‖(W.P c x : ℂ) * g.1 x‖
    rw [norm_mul, norm_mul]
    exact mul_le_mul_of_nonneg_left (h0 x) (norm_nonneg _)

/-- A smooth size: `√(|z|² + δ²) − δ`. -/
def sz (δ : ℝ) (z : ℂ) : ℝ := √(‖z‖ ^ 2 + δ ^ 2) - δ

theorem sz_sub_le (δ : ℝ) (z w : ℂ) : sz δ z - sz δ w ≤ ‖z - w‖ := by
  have h1 : ‖z‖ ≤ ‖w‖ + ‖z - w‖ := by have := norm_add_le w (z - w); rwa [add_sub_cancel] at this
  have h2 : ‖w‖ ≤ √(‖w‖ ^ 2 + δ ^ 2) := Real.le_sqrt_of_sq_le (by nlinarith)
  have h3 := Real.sq_sqrt (by positivity : 0 ≤ ‖w‖ ^ 2 + δ ^ 2)
  have h4 : √(‖z‖ ^ 2 + δ ^ 2) ≤ √(‖w‖ ^ 2 + δ ^ 2) + ‖z - w‖ := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    nlinarith [norm_nonneg z, norm_nonneg w, norm_nonneg (z - w), mul_le_mul_of_nonneg_right h2 (norm_nonneg (z - w)), pow_le_pow_left₀ (norm_nonneg z) h1 2]
  unfold sz; linarith

theorem sz_zero {δ : ℝ} (hδ : 0 < δ) : sz δ 0 = 0 := by simp [sz, Real.sqrt_sq hδ.le]

theorem sz_nonneg {δ : ℝ} (hδ : 0 < δ) (z : ℂ) : 0 ≤ sz δ z := sub_nonneg.2 (Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg ‖z‖]))

theorem sz_le {δ : ℝ} (hδ : 0 < δ) (z : ℂ) : sz δ z ≤ ‖z‖ := by
  have := sz_sub_le δ z 0; rwa [sz_zero hδ, sub_zero, sub_zero] at this

theorem le_sz {δ : ℝ} (hδ : 0 < δ) (z : ℂ) : ‖z‖ - δ ≤ sz δ z := sub_le_sub_right (Real.le_sqrt_of_sq_le (by nlinarith)) _

/-- The smooth size of a test function. -/
def sm (δ : ℝ) (hδ : 0 < δ) (f : Test ι) : Test ι :=
  ⟨fun x => (sz δ (f.1 x) : ℂ), ofRealCLM.contDiff.comp ((((smooth f).norm_sq ℝ).add contDiff_const).sqrt (fun x => by positivity) |>.sub contDiff_const),
    (cpt f).comp_left (g := fun z => (sz δ z : ℂ)) (by rw [sz_zero hδ, ofReal_zero])⟩

theorem sm_le (W : Pot ι κ) {δ : ℝ} (hδ : 0 < δ) (f : Test ι) : ‖ofTest W (sm δ hδ f)‖ ≤ ‖ofTest W f‖ := by
  refine ofTest_mono W (fun x => ?_) fun x y => ?_
  · show ‖(sz δ (f.1 x) : ℂ)‖ ≤ _
    rw [norm_real, Real.norm_of_nonneg (sz_nonneg hδ _)]; exact sz_le hδ _
  · show ‖(sz δ (f.1 x) : ℂ) - (sz δ (f.1 y) : ℂ)‖ ≤ _
    rw [← ofReal_sub, norm_real, Real.norm_eq_abs, abs_sub_le_iff]
    exact ⟨sz_sub_le _ _ _, by rw [norm_sub_rev]; exact sz_sub_le _ _ _⟩

/-- The smooth size is near the size. -/
theorem sm_near {δ : ℝ} (hδ : 0 < δ) (f : Test ι) : ‖toSt (sm δ hδ f) - ab (toSt f)‖ ^ 2 ≤ δ ^ 2 * volume.real (tsupport f.1) := by
  have hK : volume (tsupport f.1) ≠ ⊤ := (cpt f).isCompact.measure_ne_top
  have h1 : ENNReal.ofReal (‖toSt (sm δ hδ f) - ab (toSt f)‖ ^ 2) = ∫⁻ x, ‖(toSt (sm δ hδ f) - ab (toSt f) : St ι) x‖ₑ ^ 2 := by
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm_eq_enorm, Lp.enorm_def,
      eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num), ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  refine (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 ?_
  rw [h1, ENNReal.ofReal_mul (by positivity), ofReal_measureReal hK, ← lintegral_indicator_const (isClosed_tsupport f.1).measurableSet]
  refine lintegral_mono_ae ?_
  filter_upwards [sub_ae (toSt (sm δ hδ f)) (ab (toSt f)), toSt_ae (sm δ hδ f), ab_ae (toSt f), toSt_ae f] with x a b c d
  rw [a, b, c, d]
  show ‖(sz δ (f.1 x) : ℂ) - ((‖f.1 x‖ : ℝ) : ℂ)‖ₑ ^ 2 ≤ _
  by_cases hx : x ∈ tsupport f.1
  · rw [indicator_of_mem hx, ← ofReal_norm_eq_enorm, ← ENNReal.ofReal_pow (norm_nonneg _), ← ofReal_sub, norm_real]
    refine ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) ?_ 2)
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨by linarith [le_sz hδ (f.1 x)], by linarith [sz_le hδ (f.1 x)]⟩
  · rw [indicator_of_notMem hx, image_eq_zero_of_notMem_tsupport hx, sz_zero hδ]; simp

/-- **The size of a state of finite energy has finite energy, and no more.** -/
theorem exists_abs (W : Pot ι κ) (u : Dom W) : ∃ v : Dom W, (form W).emb v = ab ((form W).emb u) ∧ ‖v‖ ≤ ‖u‖ := by
  refine exists_weak _ _ (norm_nonneg u) fun ε hε => ?_
  obtain ⟨f, hf⟩ := Metric.denseRange_iff.1 (dense_ofTest W) u (ε / 2) (by positivity)
  rw [dist_eq_norm] at hf
  obtain ⟨δ, hδ, hδ2⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ^ 2 * volume.real (tsupport f.1) ≤ (ε / 2) ^ 2 := by
    have ht : Tendsto (fun δ : ℝ => δ ^ 2 * volume.real (tsupport f.1)) (𝓝[>] 0) (𝓝 (0 ^ 2 * volume.real (tsupport f.1))) :=
      ((by fun_prop : Continuous fun δ : ℝ => δ ^ 2 * volume.real (tsupport f.1)).tendsto 0).mono_left nhdsWithin_le_nhds
    have h0 : (0 : ℝ) ^ 2 * volume.real (tsupport f.1) < (ε / 2) ^ 2 := by rw [zero_pow two_ne_zero, zero_mul]; positivity
    obtain ⟨δ, a, b⟩ := ((ht.eventually (gt_mem_nhds h0)).and self_mem_nhdsWithin).exists
    exact ⟨δ, b, a.le⟩
  refine ⟨ofTest W (sm δ hδ f), (sm_le W hδ f).trans ?_, ?_⟩
  · have := norm_sub_norm_le (ofTest W f) u
    rw [norm_sub_rev] at this
    linarith
  · have a : ‖toSt (sm δ hδ f) - ab (toSt f)‖ ≤ ε / 2 := (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ((sm_near hδ f).trans hδ2)
    have b : ‖ab (toSt f) - ab ((form W).emb u)‖ ≤ ε / 2 := by
      refine (ab_sub_le _ _).trans ?_
      have c := (form W).contr (ofTest W f - u)
      rw [map_sub, norm_sub_rev (ofTest W f)] at c
      exact c.trans hf.le
    show ‖toSt (sm δ hδ f) - ab ((form W).emb u)‖ ≤ ε
    calc _ = ‖(toSt (sm δ hδ f) - ab (toSt f)) + (ab (toSt f) - ab ((form W).emb u))‖ := by rw [sub_add_sub_cancel]
      _ ≤ ε / 2 + ε / 2 := (norm_add_le _ _).trans (add_le_add a b)
      _ = ε := add_halves ε

/-! ## 4. The resolvent -/

/-- The way back from the states to the states of finite energy. -/
def back (W : Pot ι κ) : St ι →L[ℂ] Dom W := ContinuousLinearMap.adjoint (form W).emb

theorem inner_back (W : Pot ι κ) (v : Dom W) (f : St ι) : ⟪v, back W f⟫_ℂ = ⟪(form W).emb v, f⟫_ℂ := ContinuousLinearMap.adjoint_inner_right _ _ _

/-- The resolvent `(H + 1)⁻¹`. -/
def rs (W : Pot ι κ) : St ι →L[ℂ] St ι := (form W).emb ∘L back W

theorem rs_apply (W : Pot ι κ) (f : St ι) : rs W f = (form W).emb (back W f) := rfl

theorem rs_symm (W : Pot ι κ) (f g : St ι) : ⟪rs W f, g⟫_ℂ = ⟪f, rs W g⟫_ℂ := by
  exact adj_symm (form W).emb f g

theorem norm_back (W : Pot ι κ) (f : St ι) : ‖back W f‖ ^ 2 = (⟪f, rs W f⟫_ℂ).re := by
  exact adj_norm (form W).emb f

/-- **The resolvent keeps nonnegative states nonnegative.** -/
theorem res_nn (W : Pot ι κ) {f : St ι} (hf : NN f) : NN (rs W f) := by
  obtain ⟨v, hv, hn⟩ := exists_abs W (back W f)
  have h1 : ‖v - back W f‖ ^ 2 ≤ 0 := by
    rw [@norm_sub_sq ℂ, inner_back, hv]
    have a : ‖back W f‖ ^ 2 ≤ (⟪ab ((form W).emb (back W f)), f⟫_ℂ).re := by
      have b := inner_le_ab (rs W f) hf
      rw [rs_symm, ← norm_back] at b
      exact b
    have c : RCLike.re ⟪ab ((form W).emb (back W f)), f⟫_ℂ = (⟪ab ((form W).emb (back W f)), f⟫_ℂ).re := rfl
    rw [c]
    have d := pow_le_pow_left₀ (norm_nonneg _) hn 2
    linarith
  have h2 : v = back W f := sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h1 (sq_nonneg _))))
  rw [rs_apply, ← h2, hv]
  exact nn_ab _

/-- A state of the energy `c − 1`. -/
def Eig (W : Pot ι κ) (c : ℝ) (x : St ι) : Prop := (c : ℂ) • rs W x = x

/-- **The size of a state of the lowest energy is one.** -/
theorem ab_ground (W : Pot ι κ) {c : ℝ} (h : ∀ u : Dom W, c * ‖(form W).emb u‖ ^ 2 ≤ ‖u‖ ^ 2) {x : St ι} (hx : Eig W c x) : Eig W c (ab x) := by
  set u : Dom W := (c : ℂ) • back W x with hu
  have e : (form W).emb u = x := by rw [hu, map_smul]; exact hx
  have n : ‖u‖ ^ 2 = c * ‖x‖ ^ 2 := eig_norm _ hx
  obtain ⟨v, hv, hn⟩ := exists_abs W u
  rw [e] at hv
  have m : ‖v‖ ^ 2 = c * ‖(form W).emb v‖ ^ 2 := by
    refine le_antisymm ?_ (h v)
    rw [hv, norm_ab, ← n]
    exact pow_le_pow_left₀ (norm_nonneg _) hn 2
  have k := congrArg (form W).emb (eig_of_min _ h m)
  rw [map_smul, hv] at k
  exact k.symm

end RH.ColourPoint

end
