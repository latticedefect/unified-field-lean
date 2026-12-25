import Vendor.Whole.Dec25.CircleBox.SpacePositive
import Vendor.Whole.Dec25.CircleBox.CircleTrace

/-!
# The heat kernel of the table

`heatN T N h = e^{-hA}`, `A` the Hamiltonian of `N` uncoupled tables, `h ≥ 0`.

* `res_nonneg'`: the resolvent of any form that the modulus does not increase maps nonnegative states to nonnegative states: the argument
  of `ManyPoints.res_nonneg` (`GroundState.lean`), at every spectral parameter `(A + 1 + r)⁻¹`, `r ≥ 0`.
* `heatN_nonneg`: so does `e^{-hA} = lim (1 + hA/n)^{-n}`.
* `exists_tk`: **the heat kernel**: for each `s > 0` one measurable, symmetric `k ≥ 0` on pairs of points of the half plane such that for
  every number of tables `N` the operator `e^{-sA}` has the kernel `∏_i k(z_i, z'_i)`, square-integrable; on one table, with the waves as
  its eigenfunctions.

Used by name: `ManyPoints.abs_form` (`Modulus.lean`), `res_eq_iff`, `one_le_pert`, `spec0`, `exists_uncoupled`, `T.waveBasis`, `prodVec`;
`Evolution.diag`; `hasSum_zero` (`CircleTrace.lean`); `exists_kernel` (`SpacePositive.lean`). New: positivity of the semigroup, its kernel.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.GravityLaw.CircleBox

open RH.GravityLaw.ManyPoints MeasureTheory Filter Set Function UpperHalfPlane RH.BilliardBound

open scoped Topology ENNReal ComplexConjugate InnerProductSpace Real

/-! ## 1. Diagonal operators -/

section diag

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (b : HilbertBasis ℕ ℂ E)

theorem diag_basis {m : ℕ → ℂ} (h : ∀ j, ‖m j‖ ≤ 1) (i : ℕ) : Evolution.diag b m 1 h (b i) = m i • b i := by
  refine Evolution.ext_coef b fun j => ?_
  rw [Evolution.repr_diag, Evolution.repr_smul', Evolution.repr_basis]
  split_ifs with hj
  · rw [hj]
  · simp

/-- A bounded operator is determined by its values on a Hilbert basis. -/
theorem ext_basis {ι : Type*} (e : HilbertBasis ι ℂ E) {A B : E →L[ℂ] E} (h : ∀ i, A (e i) = B (e i)) : A = B := by
  refine ContinuousLinearMap.ext_on (s := range e) ?_ ?_
  · rw [Submodule.dense_iff_topologicalClosure_eq_top]; exact e.dense_span
  · rintro _ ⟨i, rfl⟩; exact h i

theorem norm_sq_repr (f : E) : HasSum (fun j => ‖b.repr f j‖ ^ 2) (‖f‖ ^ 2) :=
  (parseval b f).congr_fun fun j => by rw [HilbertBasis.repr_apply_apply]

theorem diag_tendsto {m : ℕ → ℕ → ℂ} {m' : ℕ → ℂ} (h : ∀ n j, ‖m n j‖ ≤ 1) (h' : ∀ j, ‖m' j‖ ≤ 1)
    (hl : ∀ j, Tendsto (fun n => m n j) atTop (𝓝 (m' j))) (f : E) :
    Tendsto (fun n => Evolution.diag b (m n) 1 (h n) f) atTop (𝓝 (Evolution.diag b m' 1 h' f)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h1 : ∀ n, ‖Evolution.diag b (m n) 1 (h n) f - Evolution.diag b m' 1 h' f‖ ^ 2 = ∑' j, ‖(m n j - m' j) * b.repr f j‖ ^ 2 := fun n => by
    rw [← (norm_sq_repr b _).tsum_eq]
    refine tsum_congr fun j => ?_
    rw [sub_mul, ← Evolution.repr_diag b (h n), ← Evolution.repr_diag b h', map_sub]
    rfl
  have h2 : Tendsto (fun n => ∑' j, ‖(m n j - m' j) * b.repr f j‖ ^ 2) atTop (𝓝 (∑' j, ‖(m' j - m' j) * b.repr f j‖ ^ 2)) := by
    refine tendsto_tsum_of_dominated_convergence (bound := fun j => 4 * ‖b.repr f j‖ ^ 2) ((norm_sq_repr b f).summable.mul_left 4)
      (fun j => (((hl j).sub_const _).mul_const _).norm.pow 2) (Eventually.of_forall fun n j => ?_)
    rw [Real.norm_of_nonneg (by positivity), norm_mul, mul_pow]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have := (norm_sub_le (m n j) (m' j)).trans (add_le_add (h n j) (h' j))
    nlinarith [norm_nonneg (m n j - m' j)]
  simp only [sub_self, zero_mul, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, tsum_zero, ← h1] at h2
  have h3 := (Real.continuous_sqrt.tendsto 0).comp h2
  rw [Real.sqrt_zero] at h3
  exact h3.congr fun n => Real.sqrt_sq (norm_nonneg _)

end diag

/-! ## 2. The uncoupled evolution -/

variable {κ : Type*} (T : WaveSystem κ) (N : ℕ) [NeZero N]

theorem spec0_lam (n : ℕ) : (spec0 T N).lam n = lamN T N n 0 := by
  have := separable_HN T N
  rw [lamN, lamAt_zero]

theorem lam0_pos (n : ℕ) : 0 < lamN T N n 0 := by
  have h := lamN_lower_bound T N le_rfl n
  have hN : (0 : ℝ) < N := by exact_mod_cast NeZero.pos N
  exact lt_of_lt_of_le (by positivity) h

theorem norm_exp_le_one {x : ℝ} (hx : 0 ≤ x) : ‖((Real.exp (-x) : ℝ) : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
  linarith

/-- **The uncoupled evolution** `e^{-hA}` of `N` tables. -/
def heatN {h : ℝ} (hh : 0 ≤ h) : HN N →L[ℂ] HN N :=
  Evolution.diag (spec0 T N).e (fun n => ((Real.exp (-(h * lamN T N n 0)) : ℝ) : ℂ)) 1
    fun n => norm_exp_le_one (mul_nonneg hh (lam0_pos T N n).le)

theorem repr_heatN {h : ℝ} (hh : 0 ≤ h) (f : HN N) (n : ℕ) :
    (spec0 T N).e.repr (heatN T N hh f) n = ((Real.exp (-(h * lamN T N n 0)) : ℝ) : ℂ) * (spec0 T N).e.repr f n :=
  Evolution.repr_diag _ _ f n

theorem heatN_basis {h : ℝ} (hh : 0 ≤ h) (n : ℕ) :
    heatN T N hh ((spec0 T N).e n) = ((Real.exp (-(h * lamN T N n 0)) : ℝ) : ℂ) • (spec0 T N).e n := diag_basis _ _ n

theorem heatN_waveBasis {h : ℝ} (hh : 0 ≤ h) (J : Fin N → κ) :
    heatN T N hh (T.waveBasis N J) = ((Real.exp (-(h * T.evN J)) : ℝ) : ℂ) • T.waveBasis N J := by
  obtain ⟨h1, h2⟩ := (exists_uncoupled T N).choose_spec.choose_spec
  set g := (exists_uncoupled T N).choose
  have e1 : (spec0 T N).e (g.symm J) = T.waveBasis N J := by
    have := h1 (g.symm J)
    rw [Equiv.apply_symm_apply] at this
    exact this
  have e2 : lamN T N (g.symm J) 0 = T.evN J := by
    rw [← spec0_lam]
    have := congrFun h2 (g.symm J)
    rw [comp_apply, Equiv.apply_symm_apply] at this
    exact this
  rw [← e1, heatN_basis, e2]

theorem heatN_comp {h h' : ℝ} (hh : 0 ≤ h) (hh' : 0 ≤ h') : heatN T N hh ∘L heatN T N hh' = heatN T N (add_nonneg hh hh') := by
  refine ext_basis (spec0 T N).e fun n => ?_
  rw [ContinuousLinearMap.comp_apply, heatN_basis, map_smul, heatN_basis, heatN_basis, smul_smul, ← Complex.ofReal_mul, ← Real.exp_add]
  congr 3
  ring

theorem heatN_symm {h : ℝ} (hh : 0 ≤ h) (f g : HN N) : ⟪heatN T N hh f, g⟫_ℂ = ⟪f, heatN T N hh g⟫_ℂ := by
  rw [← (spec0 T N).e.repr.inner_map_map, ← (spec0 T N).e.repr.inner_map_map, lp.inner_eq_tsum, lp.inner_eq_tsum]
  refine tsum_congr fun n => ?_
  rw [repr_heatN, repr_heatN, RCLike.inner_apply, RCLike.inner_apply, map_mul, Complex.conj_ofReal]
  ring

theorem norm_heatN_le {h : ℝ} (hh : 0 ≤ h) (f : HN N) : ‖heatN T N hh f‖ ≤ ‖f‖ := by
  have := Evolution.norm_diag_le (spec0 T N).e (fun n => norm_exp_le_one (mul_nonneg hh (lam0_pos T N n).le)) f
  rwa [one_mul] at this

/-! ## 3. Positivity -/

section positivity

variable {N : ℕ}

/-- **The resolvent of a form that the modulus does not increase is positive.** -/
theorem res_nonneg' {M : QN N →L[ℂ] QN N} (hM : 1 ≤ M)
    (hab : ∀ u, ∃ v, embN N v = absV (embN N u) ∧ (⟪v, M v⟫_ℂ).re ≤ (⟪u, M u⟫_ℂ).re) {f : HN N} (hf : Nonneg f) :
    Nonneg (res (formE T N) M f) := by
  set u : QN N := Ring.inverse M (ContinuousLinearMap.adjoint (formE T N).emb f) with hu
  have hinner : ∀ w : QN N, ⟪w, M u⟫_ℂ = ⟪embN N w, f⟫_ℂ := fun w => (res_eq_iff (formE T N) hM u f).1 rfl w
  obtain ⟨v, h1, h2⟩ := hab u
  have e1 : ⟪v - u, M (v - u)⟫_ℂ = ⟪v, M v⟫_ℂ - ⟪embN N v, f⟫_ℂ - conj ⟪embN N v, f⟫_ℂ + ⟪embN N u, f⟫_ℂ := by
    have k1 := hinner v
    have k2 := hinner u
    have k3 : ⟪u, M v⟫_ℂ = conj ⟪embN N v, f⟫_ℂ := by
      rw [← k1]
      exact (symm_of_one_le hM u v).symm.trans (inner_conj_symm (M u) v).symm
    rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right, k1, k2, k3]
    ring
  have k2 := hinner u
  have e2 : (⟪embN N u, f⟫_ℂ).re ≤ (⟪embN N v, f⟫_ℂ).re := by
    have i1 : Integrable (fun z => ⟪embN N u z, f z⟫_ℂ) (muN N) := L2.integrable_inner (embN N u) f
    have i2 : Integrable (fun z => ⟪embN N v z, f z⟫_ℂ) (muN N) := L2.integrable_inner (embN N v) f
    rw [L2.inner_def, L2.inner_def]
    have r1 : (∫ z, ⟪embN N u z, f z⟫_ℂ ∂muN N).re = ∫ z, (⟪embN N u z, f z⟫_ℂ).re ∂muN N := (integral_re i1).symm
    have r2 : (∫ z, ⟪embN N v z, f z⟫_ℂ ∂muN N).re = ∫ z, (⟪embN N v z, f z⟫_ℂ).re ∂muN N := (integral_re i2).symm
    rw [r1, r2]
    refine integral_mono_ae i1.re i2.re ?_
    rw [h1]
    filter_upwards [absV_ae (embN N u), hf] with z a b
    show (⟪embN N u z, f z⟫_ℂ).re ≤ (⟪absV (embN N u) z, f z⟫_ℂ).re
    rw [a]
    refine (Complex.re_le_norm _).trans ((norm_inner_le_norm _ _).trans (le_of_eq ?_))
    conv_rhs => rw [b]
    rw [RCLike.inner_apply, Complex.conj_ofReal, ← Complex.ofReal_mul, Complex.ofReal_re, mul_comm]
  have h3 := norm_sq_le_inner hM (v - u)
  rw [e1] at h3
  rw [k2] at h2
  simp only [Complex.add_re, Complex.sub_re, Complex.conj_re] at h3
  have h4 : ‖v - u‖ = 0 := by
    have : ‖v - u‖ ^ 2 ≤ 0 := by linarith
    exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm this (sq_nonneg _))
  have h5 : v = u := sub_eq_zero.1 (norm_eq_zero.1 h4)
  have h6 : res (formE T N) M f = embN N u := rfl
  rw [h6, ← h5, h1]
  exact nonneg_absV _

/-- `j† j` on the form domain. -/
def massOp (N : ℕ) : QN N →L[ℂ] QN N := ContinuousLinearMap.adjoint (embN N) ∘L embN N

theorem massOp_pos : (massOp N).IsPositive := ContinuousLinearMap.isPositive_adjoint_comp_self (embN N)

theorem inner_massOp (u v : QN N) : ⟪u, massOp N v⟫_ℂ = ⟪embN N u, embN N v⟫_ℂ := by
  rw [massOp, ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right]

/-- `(A + 1 + r)⁻¹`. -/
def resR (N : ℕ) (r : ℝ) : HN N →L[ℂ] HN N := res (formE T N) (pert (massOp N) r)

theorem resR_nonneg {r : ℝ} (hr : 0 ≤ r) {f : HN N} (hf : Nonneg f) : Nonneg (resR T N r f) := by
  refine res_nonneg' T (one_le_pert massOp_pos hr) (fun u => ?_) hf
  obtain ⟨v, h1, h2⟩ := abs_form T u
  refine ⟨v, h1, ?_⟩
  have hs : ∀ w : QN N, (⟪w, massOp N w⟫_ℂ).re = ‖embN N w‖ ^ 2 := fun w => by
    rw [inner_massOp]; exact inner_self_eq_norm_sq (𝕜 := ℂ) _
  rw [re_inner_pert, re_inner_pert, hs, hs, h1, norm_absV]
  have := pow_le_pow_left₀ (norm_nonneg _) h2 2
  linarith

theorem isClosed_nonneg : IsClosed {F : HN N | Nonneg F} := by
  have hc : Continuous (absV : HN N → HN N) := LipschitzWith.continuous_compLp lip_abs (by simp)
  have : {F : HN N | Nonneg F} = {F | absV F = F} := by
    ext F
    exact ⟨fun h => absV_of_nonneg h, fun h => by rw [mem_ofPred_eq] at h ⊢; rw [← h]; exact nonneg_absV F⟩
  rw [this]
  exact isClosed_eq hc continuous_id

theorem nonneg_smul {c : ℝ} (hc : 0 ≤ c) {F : HN N} (hF : Nonneg F) : Nonneg ((c : ℂ) • F) := by
  refine nonneg_of_ae (g := fun z => c * ‖F z‖) ?_ (ae_of_all _ fun z => by positivity)
  filter_upwards [Lp.coeFn_smul (c : ℂ) F, hF] with z a b
  rw [a, Pi.smul_apply, smul_eq_mul]
  conv_lhs => rw [b]
  push_cast
  rfl

end positivity

theorem resR_basis {r : ℝ} (hr : 0 ≤ r) (n : ℕ) :
    resR T N r ((spec0 T N).e n) = (((1 + r + lamN T N n 0)⁻¹ : ℝ) : ℂ) • (spec0 T N).e n := by
  have hl := lam0_pos T N n
  have hne : ((1 + r + lamN T N n 0 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by linarith : (1 + r + lamN T N n 0 : ℝ) ≠ 0)
  have h := (res_eq_iff (formE T N) (one_le_pert (B := massOp N) massOp_pos hr)
    ((((1 + r + lamN T N n 0)⁻¹ : ℝ) : ℂ) • (spec0 T N).φ n) ((spec0 T N).e n)).2 fun v => by
      have e1 := (spec0 T N).eig n v
      rw [one_apply_eq_self, spec0_lam] at e1
      have e2 : ⟪v, massOp N ((spec0 T N).φ n)⟫_ℂ = ⟪(formE T N).emb v, (spec0 T N).e n⟫_ℂ := by
        rw [inner_massOp, ← (spec0 T N).emb_φ]; rfl
      rw [map_smul, qsmul_right, inner_pert, e1, e2]
      push_cast at hne ⊢
      field_simp
      ring
  refine h.trans ?_
  rw [map_smul, (spec0 T N).emb_φ]

/-- **The uncoupled evolution maps nonnegative states to nonnegative states.** -/
theorem heatN_nonneg {h : ℝ} (hh : 0 ≤ h) {f : HN N} (hf : Nonneg f) : Nonneg (heatN T N hh f) := by
  rcases hh.eq_or_lt with rfl | hpos
  · have : heatN T N le_rfl = 1 := ext_basis (spec0 T N).e fun n => by rw [heatN_basis]; simp
    rw [this]; exact hf
  -- the multipliers `(1 + h λ / n)^{-n}`
  have hb : ∀ (n j : ℕ), ‖(((1 + h * lamN T N j 0 / n) ^ n)⁻¹ : ℝ)‖ ≤ 1 := fun n j => by
    have h1 : 1 ≤ 1 + h * lamN T N j 0 / n := le_add_of_nonneg_right (by have := lam0_pos T N j; positivity)
    rw [Real.norm_of_nonneg (by positivity)]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ h1)
  have hb' : ∀ (n j : ℕ), ‖((((1 + h * lamN T N j 0 / n) ^ n)⁻¹ : ℝ) : ℂ)‖ ≤ 1 := fun n j => by
    rw [Complex.norm_real]; exact hb n j
  have hlim := diag_tendsto (spec0 T N).e hb' (fun n => norm_exp_le_one (mul_nonneg hh (lam0_pos T N n).le)) (fun j => by
    refine (Complex.continuous_ofReal.tendsto _).comp ?_
    rw [Real.exp_neg]
    exact (Real.tendsto_one_add_div_pow_exp (h * lamN T N j 0)).inv₀ (Real.exp_pos _).ne') f
  refine isClosed_nonneg.mem_of_tendsto hlim ?_
  obtain ⟨n₀, hn₀⟩ := exists_nat_ge h
  filter_upwards [eventually_ge_atTop (n₀ + 1)] with n hn
  have hn1 : h ≤ n := hn₀.trans (by exact_mod_cast (Nat.le_succ n₀).trans hn)
  have hn0 : (0 : ℝ) < n := hpos.trans_le hn1
  have hr : 0 ≤ (n : ℝ) / h - 1 := by rw [sub_nonneg, le_div_iff₀ hpos]; linarith
  let X : HN N →L[ℂ] HN N := (((n : ℝ) / h : ℝ) : ℂ) • resR T N ((n : ℝ) / h - 1)
  have hX : ∀ j, X ((spec0 T N).e j) = (((1 + h * lamN T N j 0 / n)⁻¹ : ℝ) : ℂ) • (spec0 T N).e j := fun j => by
    show (((n : ℝ) / h : ℝ) : ℂ) • resR T N _ _ = _
    rw [resR_basis T N hr, smul_smul, ← Complex.ofReal_mul]
    congr 2
    have hl := lam0_pos T N j
    have hp : 0 < (n : ℝ) + h * lamN T N j 0 := by positivity
    rw [show 1 + ((n : ℝ) / h - 1) + lamN T N j 0 = ((n : ℝ) + h * lamN T N j 0) / h by field_simp; ring,
      show 1 + h * lamN T N j 0 / n = ((n : ℝ) + h * lamN T N j 0) / n by field_simp, inv_div, inv_div]
    field_simp
  have hXp : ∀ (m j : ℕ), (X ^ m) ((spec0 T N).e j) = (((1 + h * lamN T N j 0 / n)⁻¹ : ℝ) : ℂ) ^ m • (spec0 T N).e j := fun m j => by
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ', mul_apply_eq_comp, ih, map_smul, hX, smul_smul, pow_succ]
  have e : Evolution.diag (spec0 T N).e (fun j => ((((1 + h * lamN T N j 0 / n) ^ n)⁻¹ : ℝ) : ℂ)) 1 (hb' n) = X ^ n :=
    ext_basis (spec0 T N).e fun j => by
      rw [diag_basis, hXp, ← Complex.ofReal_pow, inv_pow]
  have hXn : ∀ m : ℕ, Nonneg ((X ^ m) f) := fun m => by
    induction m with
    | zero => simpa using hf
    | succ m ih =>
      rw [pow_succ', mul_apply_eq_comp]
      exact nonneg_smul (by positivity) (resR_nonneg T hr ih)
  show Nonneg _
  rw [e]
  exact hXn n

/-! ## 4. The kernel -/

theorem summable_exp_sq {s : ℝ} (hs : 0 < s) : Summable fun n => Real.exp (-(s * lamN T N n 0)) ^ 2 := by
  refine (hasSum_zero T N (mul_pos two_pos hs)).summable.congr fun n => ?_
  rw [← Real.exp_nat_mul]; congr 1; push_cast; ring

/-- **The heat kernel of the table.** -/
theorem exists_tk {s : ℝ} (hs : 0 < s) : ∃ k : ℍ → ℍ → ℝ≥0∞, Measurable (uncurry k) ∧ (∀ x y, k x y = k y x) ∧
    (∃ A : H →L[ℂ] H, HasK muT A k ∧ ∀ j, A (T.b j) = ((Real.exp (-(s * T.ev j)) : ℝ) : ℂ) • T.b j) ∧
    ∀ (N : ℕ) [NeZero N], HasK (muN N) (heatN T N hs.le) fun z z' => ∏ i, k (z i) (z' i) := by
  have hs2 : 0 < s / 2 := by linarith
  -- one point, half the time
  obtain ⟨K₀, h0⟩ := exists_kernel (ν := muN 1) (spec0 T 1).e (summable_exp_sq T 1 hs2) (heatN_basis T 1 hs2.le)
    fun f hf => heatN_nonneg T 1 hs2.le hf
  have h1 := h0.comp (h0.transpose (heatN_symm T 1 hs2.le))
  rw [heatN_comp] at h1
  have e0 : heatN T 1 (add_nonneg hs2.le hs2.le) = heatN T 1 hs.le := by congr 1; ring
  rw [e0] at h1
  set K₁ : (Fin 1 → ℍ) → (Fin 1 → ℍ) → ℝ≥0∞ := kc (muN 1) K₀ fun x y => K₀ y x with hK₁
  have hsymm : ∀ x y, K₁ x y = K₁ y x := fun x y => lintegral_congr fun z => mul_comm _ _
  let c : ℍ → Fin 1 → ℍ := fun x _ => x
  have hc : Measurable c := measurable_pi_lambda _ fun _ => measurable_id
  let k : ℍ → ℍ → ℝ≥0∞ := fun x y => K₁ (c x) (c y)
  have hk : Measurable (uncurry k) := h1.meas.comp (hc.prodMap hc)
  have hu : MeasurePreserving (MeasurableEquiv.funUnique (Fin 1) ℍ) (muN 1) muT := measurePreserving_funUnique muT (Fin 1)
  have hcu : ∀ z : Fin 1 → ℍ, c (MeasurableEquiv.funUnique (Fin 1) ℍ z) = z := fun z => by
    funext i; rw [Subsingleton.elim i 0]; rfl
  have hfin : hsq muT k ≠ ∞ := by
    have : hsq muT k = hsq (muN 1) K₁ := by
      unfold hsq
      rw [lint_mp hu (measurable_row hk)]
      refine lintegral_congr fun x => ?_
      rw [lint_mp hu (hk.of_uncurry_left.pow_const 2)]
      exact lintegral_congr fun y => by show K₁ (c _) (c _) ^ 2 = _; rw [hcu, hcu]
    rw [this]; exact h1.fin
  -- the waves are eigenfunctions of the kernel
  have hwave : ∀ j : κ, ∀ᵐ x ∂muT, ∫ y, ((k x y).toReal : ℂ) * (T.b j : ℍ → ℂ) y ∂muT =
      ((Real.exp (-(s * T.ev j)) : ℝ) : ℂ) * (T.b j : ℍ → ℂ) x := fun j => by
    have a1 := h1.ae (T.waveBasis 1 fun _ => j)
    rw [heatN_waveBasis, evN_one] at a1
    have a2 : (T.waveBasis 1 (fun _ => j) : (Fin 1 → ℍ) → ℂ) =ᵐ[muN 1] fun z => (T.b j : ℍ → ℂ) (z 0) := by
      have : T.waveBasis 1 (fun _ => j) = prodVec fun _ => T.b j := prodBasis_apply _ _
      rw [this]
      filter_upwards [prodVec_ae fun _ : Fin 1 => T.b j] with z hz
      rw [hz]; simp
    have a3 : ∀ᵐ z ∂muN 1, ∫ y, ((k (z 0) y).toReal : ℂ) * (T.b j : ℍ → ℂ) y ∂muT =
        ((Real.exp (-(s * T.ev j)) : ℝ) : ℂ) * (T.b j : ℍ → ℂ) (z 0) := by
      filter_upwards [a1, a2, Lp.coeFn_smul ((Real.exp (-(s * T.ev j)) : ℝ) : ℂ) (T.waveBasis 1 fun _ => j)] with z b1 b2 b3
      rw [b3, Pi.smul_apply, b2, smul_eq_mul] at b1
      rw [b1, ← hu.integral_comp' (g := fun y => ((k (z 0) y).toReal : ℂ) * (T.b j : ℍ → ℂ) y)]
      refine integral_congr_ae ?_
      filter_upwards [a2] with w hw
      rw [hw]
      show ((K₁ (c (z 0)) (c (MeasurableEquiv.funUnique (Fin 1) ℍ w))).toReal : ℂ) * _ = _
      have hz : c (z 0) = z := hcu z
      rw [hcu, hz]
      rfl
    have hcm : MeasurePreserving (MeasurableEquiv.funUnique (Fin 1) ℍ).symm muT (muN 1) := hu.symm
    exact hcm.quasiMeasurePreserving.ae a3
  obtain ⟨A₁, hA₁⟩ := exists_hasK (ν := muT) hk hfin
  have hA₁b : ∀ j, A₁ (T.b j) = ((Real.exp (-(s * T.ev j)) : ℝ) : ℂ) • T.b j := fun j => Lp.ext (by
    filter_upwards [hA₁.ae (T.b j), hwave j, Lp.coeFn_smul ((Real.exp (-(s * T.ev j)) : ℝ) : ℂ) (T.b j)] with x a b c
    rw [a, b, c, Pi.smul_apply, smul_eq_mul])
  refine ⟨k, hk, fun x y => hsymm _ _, ⟨A₁, hA₁, hA₁b⟩, fun N _ => ?_⟩
  have hm : Measurable (uncurry fun z z' : Fin N → ℍ => ∏ i, k (z i) (z' i)) := by
    refine Finset.measurable_fun_prod _ fun i _ => ?_
    exact hk.comp (g := uncurry k) (f := fun p : (Fin N → ℍ) × (Fin N → ℍ) => (p.1 i, p.2 i))
      (((measurable_pi_apply i).comp measurable_fst).prodMk ((measurable_pi_apply i).comp measurable_snd))
  have hf : hsq (muN N) (fun z z' : Fin N → ℍ => ∏ i, k (z i) (z' i)) ≠ ∞ := by
    have : hsq (muN N) (fun z z' : Fin N → ℍ => ∏ i, k (z i) (z' i)) = hsq muT k ^ N := by
      unfold hsq
      simp only [← Finset.prod_pow]
      have e1 : ∀ z : Fin N → ℍ, ∫⁻ z', ∏ i, k (z i) (z' i) ^ 2 ∂muN N = ∏ i, ∫⁻ y, k (z i) y ^ 2 ∂muT := fun z =>
        lint_pi muT (f := fun i y => k (z i) y ^ 2) fun i => hk.of_uncurry_left.pow_const 2
      simp only [e1]
      rw [lint_pi muT (f := fun (_ : Fin N) x => ∫⁻ y, k x y ^ 2 ∂muT) fun _ => measurable_row hk]
      simp
    rw [this]; exact ENNReal.pow_ne_top hfin
  obtain ⟨P, hP⟩ := exists_hasK (ν := muN N) hm hf
  have : P = heatN T N hs.le := by
    refine ext_basis (T.waveBasis N) fun J => ?_
    rw [heatN_waveBasis]
    have hb : (T.waveBasis N J : (Fin N → ℍ) → ℂ) =ᵐ[muN N] fun z => ∏ i, (T.b (J i) : ℍ → ℂ) (z i) := by
      have : T.waveBasis N J = prodVec fun i => T.b (J i) := prodBasis_apply _ _
      rw [this]; exact prodVec_ae _
    refine Lp.ext ?_
    have hall : ∀ᵐ z ∂muN N, ∀ i, ∫ y, ((k (z i) y).toReal : ℂ) * (T.b (J i) : ℍ → ℂ) y ∂muT =
        ((Real.exp (-(s * T.ev (J i))) : ℝ) : ℂ) * (T.b (J i) : ℍ → ℂ) (z i) := ae_all_iff.2 fun i =>
      (Measure.quasiMeasurePreserving_eval (μ := fun _ : Fin N => muT) i).ae (hwave (J i))
    filter_upwards [hP.ae (T.waveBasis N J), hb, Lp.coeFn_smul ((Real.exp (-(s * T.evN J)) : ℝ) : ℂ) (T.waveBasis N J), hall]
      with z b1 b2 b3 b4
    rw [b1, b3, Pi.smul_apply, b2, smul_eq_mul]
    calc ∫ z', ((∏ i, k (z i) (z' i)).toReal : ℂ) * T.waveBasis N J z' ∂muN N =
          ∫ z' : Fin N → ℍ, ∏ i, (((k (z i) (z' i)).toReal : ℂ) * (T.b (J i) : ℍ → ℂ) (z' i)) ∂muN N := by
          refine integral_congr_ae ?_
          filter_upwards [hb] with w hw
          rw [hw, ENNReal.toReal_prod, Finset.prod_mul_distrib]
          push_cast
          rfl
      _ = ∏ i, ∫ y, ((k (z i) y).toReal : ℂ) * (T.b (J i) : ℍ → ℂ) y ∂muT :=
          integral_fintype_prod_eq_prod (μ := fun _ : Fin N => muT) (𝕜 := ℂ)
            (f := fun i y => ((k (z i) y).toReal : ℂ) * (T.b (J i) : ℍ → ℂ) y)
      _ = _ := by
          simp only [b4]
          rw [Finset.prod_mul_distrib, ← Complex.ofReal_prod, ← Real.exp_sum, WaveSystem.evN, Finset.mul_sum, Finset.sum_neg_distrib]
  rw [← this]; exact hP

end RH.GravityLaw.CircleBox

#print axioms RH.GravityLaw.CircleBox.heatN_nonneg
#print axioms RH.GravityLaw.CircleBox.exists_tk
