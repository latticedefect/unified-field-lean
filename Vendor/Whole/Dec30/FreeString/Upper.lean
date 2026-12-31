import Vendor.Whole.Dec30.FreeString.Circ

/-!
# The energy of the vacuum is at most that of the string

* **`groundUpper`**: for every number of points `N` and every `δ > 0`, `g² λ_0(N, g⁻⁴) ≤ 2 ∑_{k<N} 2 sin(πk/N) + δ` for all small `g`. The number `∑_k 2 sin(πk/N)` is the
  zero-point energy of a closed string of `N` points, once for each of the two directions of the table. `lamN_le_sqrt` had the power of the coupling, with a constant not computed.
* `trial M s h`: the trial function `h(q)`, `q = ξ·Mξ + η·Mη`, `ξ, η` the coordinates round `¼ + 2i` in the unit `s = 2g`, `M = K + κ` (`stiff`), `K = circ id`. The profile `h` is
  `e^{−q/2}` for `q < A`, zero for `q ≥ 2A` (`exists_profile`): the function is Gaussian and its support is compact in the open table.
* `lapAt_trial`: its Laplacian. `energy_real`: the energy of a real function of the core is `∫ (F (−ΔF) + ε d² F²)`.
* `upper_at`: `g² λ_0 ≤ 2 tr M + O(e)` plus the cost of the cut-off, of the order `A^{N+1} e^{−A}`; `e` is the size of the support. The Gaussian solves
  `−∂² + |Mξ|² = tr M` in each direction, and `|Mξ|² ≥ |Kξ|² = ∑ (ξ_i − ξ_{i+1})²` is the flat coupling (`quad_sq`).
* The order of the choices: `κ`, then `A`, then `g`.

Used by name: `rayleigh`, `re_inner_formM`, `isCore_of_compact`, `lapAt_eq`, `green_diag` (`ManyPoints`), `muT_le`, `le_muT` (`SpeedGround.lean`), `quad_sq`, `sum_sq_act` (`Circ.lean`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.GravityLaw.FreeString

open MeasureTheory Set UpperHalfPlane Filter RH.BilliardBound RH.GravityLaw.ManyPoints RH.GravityLaw.RootIILimit RH.GravityLaw.CircleTime

open scoped Topology InnerProductSpace NNReal ENNReal ComplexConjugate Real

/-! ## 1. The profile `e^{−t/2}` with a smooth cut-off -/

/-- The first two derivatives of the smooth step are bounded. -/
theorem smoothStep_bounds : ∃ C : ℝ, 1 ≤ C ∧ ∀ x, |deriv Real.smoothTransition x| ≤ C ∧ |deriv (deriv Real.smoothTransition) x| ≤ C := by
  have c0 : ContDiff ℝ 2 Real.smoothTransition := Real.smoothTransition.contDiff
  have c1 : ContDiff ℝ 1 (deriv Real.smoothTransition) := ((contDiff_succ_iff_deriv (n := 1)).1 c0).2.2
  have z0 : ∀ x ∉ Icc (0 : ℝ) 1, deriv Real.smoothTransition =ᶠ[𝓝 x] fun _ => 0 := fun x hx => by
    rw [mem_Icc, not_and_or, not_le, not_le] at hx
    rcases hx with hx | hx
    · filter_upwards [Iio_mem_nhds hx] with y hy
      have e : Real.smoothTransition =ᶠ[𝓝 y] fun _ => 0 := by
        filter_upwards [Iio_mem_nhds hy] with w hw using Real.smoothTransition.zero_of_nonpos (le_of_lt hw)
      rw [e.deriv_eq, deriv_const]
    · filter_upwards [Ioi_mem_nhds hx] with y hy
      have e : Real.smoothTransition =ᶠ[𝓝 y] fun _ => 1 := by
        filter_upwards [Ioi_mem_nhds hy] with w hw using Real.smoothTransition.one_of_one_le (le_of_lt hw)
      rw [e.deriv_eq, deriv_const]
  obtain ⟨a, ha⟩ := isCompact_Icc.exists_bound_of_continuousOn (c1.continuous.continuousOn (s := Icc (0 : ℝ) 1))
  obtain ⟨b, hb⟩ := isCompact_Icc.exists_bound_of_continuousOn ((c1.continuous_deriv le_rfl).continuousOn (s := Icc (0 : ℝ) 1))
  refine ⟨max 1 (max a b), le_max_left _ _, fun x => ?_⟩
  by_cases hx : x ∈ Icc (0 : ℝ) 1
  · exact ⟨(ha x hx).trans ((le_max_left _ _).trans (le_max_right _ _)), (hb x hx).trans ((le_max_right _ _).trans (le_max_right _ _))⟩
  · have h0 : (0 : ℝ) ≤ max 1 (max a b) := zero_le_one.trans (le_max_left _ _)
    rw [(z0 x hx).deriv_eq, (z0 x hx).eq_of_nhds, deriv_const, abs_zero]
    exact ⟨h0, h0⟩

/-- **The profile**: `e^{−t/2}` for `t < A`, zero for `t ≥ 2A`, and with its two derivatives at most a constant times `e^{−t/2}`, the same for all `A`. -/
theorem exists_profile : ∃ C : ℝ, 1 ≤ C ∧ ∀ A : ℝ, 1 ≤ A → ∃ h h1 h2 : ℝ → ℝ, ContDiff ℝ 2 h ∧ (∀ t, HasDerivAt h (h1 t) t) ∧
    (∀ t, HasDerivAt h1 (h2 t) t) ∧ (∀ t, t < A → h t = Real.exp (-(t / 2)) ∧ h1 t = -(h t / 2) ∧ h2 t = h t / 4) ∧ (∀ t, 2 * A ≤ t → h t = 0) ∧
    ∀ t, |h t| ≤ C * Real.exp (-(t / 2)) ∧ |h1 t| ≤ C * Real.exp (-(t / 2)) ∧ |h2 t| ≤ C * Real.exp (-(t / 2)) := by
  obtain ⟨C, hC, hb⟩ := smoothStep_bounds
  refine ⟨3 * C, by linarith, fun A hA => ?_⟩
  have hA0 : 0 < A := by linarith
  have hAi : 0 < A⁻¹ := by positivity
  have hAi1 : A⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hA
  set θ := Real.smoothTransition with hθ
  have c0 : ContDiff ℝ 2 θ := Real.smoothTransition.contDiff
  have c1 : ContDiff ℝ 1 (deriv θ) := ((contDiff_succ_iff_deriv (n := 1)).1 c0).2.2
  have d0 : ∀ x, HasDerivAt θ (deriv θ x) x := fun x => (c0.differentiable (by norm_num) x).hasDerivAt
  have d1 : ∀ x, HasDerivAt (deriv θ) (deriv (deriv θ) x) x := fun x => (c1.differentiable (by norm_num) x).hasDerivAt
  have dl : ∀ t : ℝ, HasDerivAt (fun t : ℝ => 2 - t * A⁻¹) (-A⁻¹) t := fun t => by
    simpa using ((hasDerivAt_id t).mul_const A⁻¹).const_sub 2
  have de : ∀ t : ℝ, HasDerivAt (fun t : ℝ => Real.exp (-(t / 2))) (Real.exp (-(t / 2)) * (-(1 / 2))) t := fun t =>
    (((hasDerivAt_id t).div_const 2).neg).exp
  refine ⟨fun t => Real.exp (-(t / 2)) * θ (2 - t * A⁻¹),
    fun t => Real.exp (-(t / 2)) * (-(1 / 2)) * θ (2 - t * A⁻¹) + Real.exp (-(t / 2)) * (deriv θ (2 - t * A⁻¹) * (-A⁻¹)),
    fun t => Real.exp (-(t / 2)) * (1 / 4 * θ (2 - t * A⁻¹) + A⁻¹ * deriv θ (2 - t * A⁻¹) + A⁻¹ ^ 2 * deriv (deriv θ) (2 - t * A⁻¹)),
    ?_, fun t => ?_, fun t => ?_, fun t ht => ?_, fun t ht => ?_, fun t => ?_⟩
  · exact (Real.contDiff_exp.comp (by fun_prop)).mul (c0.comp (by fun_prop))
  · exact (de t).mul ((d0 _).comp t (dl t))
  · refine ((((de t).mul_const (-(1 / 2))).mul ((d0 _).comp t (dl t))).add ((de t).mul (((d1 _).comp t (dl t)).mul_const (-A⁻¹)))).congr_deriv ?_
    simp only [Function.comp]
    ring
  · have h1 : 1 < 2 - t * A⁻¹ := by
      have : t * A⁻¹ < 1 := by rw [← div_eq_mul_inv, div_lt_one hA0]; exact ht
      linarith
    have e : ∀ y : ℝ, 1 < y → θ =ᶠ[𝓝 y] fun _ => 1 := fun y hy => by
      filter_upwards [Ioi_mem_nhds hy] with w hw using Real.smoothTransition.one_of_one_le (le_of_lt hw)
    have e1 : deriv θ =ᶠ[𝓝 (2 - t * A⁻¹)] fun _ => 0 := by
      filter_upwards [Ioi_mem_nhds h1] with w hw
      rw [(e w hw).deriv_eq, deriv_const]
    simp only
    rw [e1.deriv_eq, e1.eq_of_nhds, (e _ h1).eq_of_nhds, deriv_const]
    refine ⟨by ring, by ring, by ring⟩
  · have h1 : 2 - t * A⁻¹ ≤ 0 := by
      have : 2 ≤ t * A⁻¹ := by rw [← div_eq_mul_inv, le_div_iff₀ hA0]; exact ht
      linarith
    have h2 : θ (2 - t * A⁻¹) = 0 := Real.smoothTransition.zero_of_nonpos h1
    show _ * θ _ = 0
    rw [h2, mul_zero]
  · set x := 2 - t * A⁻¹
    set E := Real.exp (-(t / 2)) with hE
    have hE0 : 0 < E := Real.exp_pos _
    obtain ⟨b1, b2⟩ := hb x
    have b0 : |θ x| ≤ C := by
      rw [abs_of_nonneg (Real.smoothTransition.nonneg x)]
      exact (Real.smoothTransition.le_one x).trans hC
    rw [abs_le] at b0 b1 b2
    have m1 : |A⁻¹ * deriv θ x| ≤ C := by
      rw [abs_mul, abs_of_pos hAi]
      exact (mul_le_of_le_one_left (abs_nonneg _) hAi1).trans (hb x).1
    have m2 : |A⁻¹ ^ 2 * deriv (deriv θ) x| ≤ C := by
      rw [abs_mul, abs_of_pos (by positivity)]
      exact (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ hAi.le hAi1)).trans (hb x).2
    rw [abs_le] at m1 m2
    refine ⟨?_, ?_, ?_⟩
    · rw [abs_mul, abs_of_pos hE0, mul_comm]
      exact mul_le_mul_of_nonneg_right (abs_le.2 ⟨by linarith, by linarith⟩) hE0.le
    · show |E * (-(1 / 2)) * θ x + E * (deriv θ x * (-A⁻¹))| ≤ _
      rw [show E * (-(1 / 2)) * θ x + E * (deriv θ x * (-A⁻¹)) = E * (-(1 / 2) * θ x - A⁻¹ * deriv θ x) by ring, abs_mul, abs_of_pos hE0, mul_comm]
      exact mul_le_mul_of_nonneg_right (abs_le.2 ⟨by linarith, by linarith⟩) hE0.le
    · rw [abs_mul, abs_of_pos hE0, mul_comm]
      exact mul_le_mul_of_nonneg_right (abs_le.2 ⟨by linarith, by linarith⟩) hE0.le

/-! ## 2. The quadratic form and its derivatives -/

variable {N : ℕ}

/-- A matrix applied to a vector. -/
def mv (M : Fin N → Fin N → ℝ) (u : Fin N → ℝ) (i : Fin N) : ℝ := ∑ j, M i j * u j

/-- The form of a matrix. -/
def qf (M : Fin N → Fin N → ℝ) (u : Fin N → ℝ) : ℝ := ∑ i, u i * mv M u i

/-- The coordinates of the chart round `¼ + 2i`, across and along the height, in the unit `s`. -/
def xi (s : ℝ) (ζ : Fin N → ℂ) (i : Fin N) : ℝ := s⁻¹ * ((ζ i).re - 1 / 4)

/-- The coordinate along the height. -/
def et (s : ℝ) (ζ : Fin N → ℂ) (i : Fin N) : ℝ := s⁻¹ * ((ζ i).im - 2)

/-- The form in both directions. -/
def qq (M : Fin N → Fin N → ℝ) (s : ℝ) (ζ : Fin N → ℂ) : ℝ := qf M (xi s ζ) + qf M (et s ζ)

/-- The real part of the point `i`. -/
def reL (i : Fin N) : (Fin N → ℂ) →L[ℝ] ℝ := Complex.reCLM ∘L ContinuousLinearMap.proj i

/-- The imaginary part of the point `i`. -/
def imL (i : Fin N) : (Fin N → ℂ) →L[ℝ] ℝ := Complex.imCLM ∘L ContinuousLinearMap.proj i

theorem reL_apply (i : Fin N) (v : Fin N → ℂ) : reL i v = (v i).re := rfl

theorem imL_apply (i : Fin N) (v : Fin N → ℂ) : imL i v = (v i).im := rfl

theorem hasFDerivAt_xi (s : ℝ) (ζ : Fin N → ℂ) (i : Fin N) : HasFDerivAt (fun ζ => xi s ζ i) (s⁻¹ • reL i) ζ :=
  ((reL i).hasFDerivAt.sub_const (1 / 4)).const_mul s⁻¹

theorem hasFDerivAt_et (s : ℝ) (ζ : Fin N → ℂ) (i : Fin N) : HasFDerivAt (fun ζ => et s ζ i) (s⁻¹ • imL i) ζ :=
  ((imL i).hasFDerivAt.sub_const 2).const_mul s⁻¹

section form

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {M : Fin N → Fin N → ℝ}

theorem hasFDerivAt_mv {u : E → Fin N → ℝ} {L : Fin N → E →L[ℝ] ℝ} {x : E} (hu : ∀ i, HasFDerivAt (fun x => u x i) (L i) x) (i : Fin N) :
    HasFDerivAt (fun x => mv M (u x) i) (∑ j, M i j • L j) x :=
  HasFDerivAt.fun_sum fun j _ => (hu j).const_mul (M i j)

theorem hasFDerivAt_qf (hM : ∀ i j, M i j = M j i) {u : E → Fin N → ℝ} {L : Fin N → E →L[ℝ] ℝ} {x : E}
    (hu : ∀ i, HasFDerivAt (fun x => u x i) (L i) x) : HasFDerivAt (fun x => qf M (u x)) (∑ i, (2 * mv M (u x) i) • L i) x := by
  refine (HasFDerivAt.fun_sum fun i _ => (hu i).mul (hasFDerivAt_mv (M := M) hu i)).congr_fderiv ?_
  ext v
  simp only [sum_apply, add_apply, smul_apply, smul_eq_mul, Finset.sum_add_distrib]
  have h1 : ∑ i, u x i * ∑ j, M i j * L j v = ∑ i, mv M (u x) i * L i v := by
    simp only [mv, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hM j i]; ring
  rw [h1, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

end form

section trial

variable {M : Fin N → Fin N → ℝ} (hM : ∀ i j, M i j = M j i) (s : ℝ)

/-- The derivative of the form. -/
def dqq (M : Fin N → Fin N → ℝ) (s : ℝ) (ζ : Fin N → ℂ) : (Fin N → ℂ) →L[ℝ] ℝ :=
  ∑ i, (2 * mv M (xi s ζ) i) • s⁻¹ • reL i + ∑ i, (2 * mv M (et s ζ) i) • s⁻¹ • imL i

include hM in
theorem hasFDerivAt_qq (ζ : Fin N → ℂ) : HasFDerivAt (qq M s) (dqq M s ζ) ζ :=
  (hasFDerivAt_qf hM fun i => hasFDerivAt_xi s ζ i).add (hasFDerivAt_qf hM fun i => hasFDerivAt_et s ζ i)

theorem dqq_one [dec : DecidableEq (Fin N)] (ζ : Fin N → ℂ) (i : Fin N) : dqq M s ζ (Pi.single i 1) = 2 * s⁻¹ * mv M (xi s ζ) i := by
  simp only [dqq, sum_apply, add_apply, smul_apply, smul_eq_mul, reL_apply, imL_apply, Pi.single_apply, apply_ite Complex.re, apply_ite Complex.im,
    Complex.one_re, Complex.one_im, Complex.zero_re, Complex.zero_im, ite_self, mul_zero, Finset.sum_const_zero, add_zero, mul_ite, mul_one,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]
  ring

theorem dqq_I [dec : DecidableEq (Fin N)] (ζ : Fin N → ℂ) (i : Fin N) : dqq M s ζ (Pi.single i Complex.I) = 2 * s⁻¹ * mv M (et s ζ) i := by
  simp only [dqq, sum_apply, add_apply, smul_apply, smul_eq_mul, reL_apply, imL_apply, Pi.single_apply, apply_ite Complex.re, apply_ite Complex.im,
    Complex.I_re, Complex.I_im, Complex.zero_re, Complex.zero_im, ite_self, mul_zero, Finset.sum_const_zero, zero_add, mul_ite, mul_one,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]
  ring

/-- **The trial function**: the profile of the form. -/
def trial (M : Fin N → Fin N → ℝ) (s : ℝ) (h : ℝ → ℝ) (ζ : Fin N → ℂ) : ℂ := ((h (qq M s ζ) : ℝ) : ℂ)

theorem fderiv_ofReal {r : (Fin N → ℂ) → ℝ} {r' : (Fin N → ℂ) →L[ℝ] ℝ} {ζ : Fin N → ℂ} (h : HasFDerivAt r r' ζ) (v : Fin N → ℂ) :
    fderiv ℝ (fun ζ => ((r ζ : ℝ) : ℂ)) ζ v = ((r' v : ℝ) : ℂ) := by
  have h1 := (Complex.ofRealCLM.hasFDerivAt (x := r ζ)).comp ζ h
  have h2 : fderiv ℝ (fun ζ => ((r ζ : ℝ) : ℂ)) ζ = Complex.ofRealCLM ∘L r' := h1.fderiv
  rw [h2]; rfl

theorem contDiff_qq : ContDiff ℝ 2 (qq M s) := by
  have hx : ∀ i, ContDiff ℝ 2 fun ζ : Fin N → ℂ => xi s ζ i := fun i => contDiff_const.mul ((reL i).contDiff.sub contDiff_const)
  have hy : ∀ i, ContDiff ℝ 2 fun ζ : Fin N → ℂ => et s ζ i := fun i => contDiff_const.mul ((imL i).contDiff.sub contDiff_const)
  exact (ContDiff.sum fun i _ => (hx i).mul (ContDiff.sum fun j _ => contDiff_const.mul (hx j))).add
    (ContDiff.sum fun i _ => (hy i).mul (ContDiff.sum fun j _ => contDiff_const.mul (hy j)))

variable {h h1 h2 : ℝ → ℝ} (hc : ContDiff ℝ 2 h) (d1 : ∀ t, HasDerivAt h (h1 t) t) (d2 : ∀ t, HasDerivAt h1 (h2 t) t)

include hc in
theorem contDiff_trial : ContDiff ℝ 2 (trial M s h) := Complex.ofRealCLM.contDiff.comp (hc.comp (contDiff_qq s))

include hM hc d1 d2 in
/-- **The Laplacian of the trial function.** -/
theorem lapAt_trial (i : Fin N) (z : Fin N → ℍ) : lapAt i (trial M s h) z =
    ((-(4 * s⁻¹ ^ 2 * (z i).im ^ 2 * (h2 (qq M s (cz z)) * (mv M (xi s (cz z)) i ^ 2 + mv M (et s (cz z)) i ^ 2) + h1 (qq M s (cz z)) * M i i)) : ℝ) : ℂ) := by
  have e : ∀ ζ v, fderiv ℝ (trial M s h) ζ v = ((h1 (qq M s ζ) * dqq M s ζ v : ℝ) : ℂ) := fun ζ v =>
    fderiv_ofReal ((d1 _).comp_hasFDerivAt ζ (hasFDerivAt_qq hM s ζ)) v
  have k : ∀ (v : Fin N → ℂ) (u : (Fin N → ℂ) → Fin N → ℝ) (L : Fin N → (Fin N → ℂ) →L[ℝ] ℝ), (∀ ζ, dqq M s ζ v = 2 * s⁻¹ * mv M (u ζ) i) →
      (∀ ζ j, HasFDerivAt (fun ζ => u ζ j) (s⁻¹ • L j) ζ) → (∀ j, L j v = if j = i then 1 else 0) →
      fderiv ℝ (fun ζ => fderiv ℝ (trial M s h) ζ v) (cz z) v =
        ((4 * s⁻¹ ^ 2 * h2 (qq M s (cz z)) * mv M (u (cz z)) i ^ 2 + 2 * s⁻¹ ^ 2 * h1 (qq M s (cz z)) * M i i : ℝ) : ℂ) := fun v u L hd hu hL => by
    rw [show (fun ζ => fderiv ℝ (trial M s h) ζ v) = fun ζ => ((h1 (qq M s ζ) * (2 * s⁻¹ * mv M (u ζ) i) : ℝ) : ℂ) from
      funext fun ζ => by rw [e, hd]]
    rw [fderiv_ofReal (r := fun ζ => h1 (qq M s ζ) * (2 * s⁻¹ * mv M (u ζ) i)) (((d2 _).comp_hasFDerivAt _ (hasFDerivAt_qq hM s _)).mul ((hasFDerivAt_mv (M := M) (hu (cz z)) i).const_mul (2 * s⁻¹)))]
    congr 1
    simp only [Function.comp, sum_apply, add_apply, smul_apply, smul_eq_mul, hd, hL, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    ring
  refine (lapAt_eq (contDiff_trial s hc).contDiffOn i z).trans ((congrArg₂ (fun a b : ℂ => -(((z i).im : ℂ) ^ 2) * (a + b))
    (k _ (xi s) reL (fun ζ => dqq_one (dec := instDecidableEqFin N) s ζ i) (fun ζ j => hasFDerivAt_xi s ζ j) fun j => ?_)
    (k _ (et s) imL (fun ζ => dqq_I (dec := instDecidableEqFin N) s ζ i) (fun ζ j => hasFDerivAt_et s ζ j) fun j => ?_)).trans ?_)
  · rw [reL_apply]
    by_cases hj : j = i
    · subst hj; simp
    · simp [hj]
  · rw [imL_apply]
    by_cases hj : j = i
    · subst hj; simp
    · simp [hj]
  push_cast
  ring

end trial

/-! ## 3. The energy of a real function of the core -/

/-- **The energy of a real function of the core** as one integral. -/
theorem energy_real (G : Core N) (f : (Fin N → ℍ) → ℝ) (l : Fin N → (Fin N → ℍ) → ℝ) (hf : ∀ z, G.1 (cz z) = ((f z : ℝ) : ℂ))
    (hl : ∀ i z, lapAt i G.1 z = ((l i z : ℝ) : ℂ)) (ε : ℝ) : Integrable (fun z => f z ^ 2) (muN N) ∧
    Integrable (fun z => f z * ∑ i, l i z + ε * (coupling z * f z ^ 2)) (muN N) ∧ ‖embN N (toQ G)‖ ^ 2 = ∫ z, f z ^ 2 ∂muN N ∧
    energyN N ε (toQ G) = ∫ z, (f z * ∑ i, l i z + ε * (coupling z * f z ^ 2)) ∂muN N := by
  have hG : IsCore G.1 := G.2
  have mf : MemLp f 2 (muN N) := (memLp_congr_ae (ae_of_all _ fun z => by show (G.1 (cz z)).re = _; rw [hf, Complex.ofReal_re])).1 hG.mem.re
  have ml : ∀ i, MemLp (l i) 2 (muN N) := fun i => (memLp_congr_ae (ae_of_all _ fun z => by show (lapAt i G.1 z).re = _; rw [hl, Complex.ofReal_re])).1 (hG.meml i).re
  have mc : MemLp (fun z => coupling z * f z) 2 (muN N) := (memLp_congr_ae (ae_of_all _ fun z => by
    show (((coupling z : ℝ) : ℂ) * G.1 (cz z)).re = _
    rw [hf, ← Complex.ofReal_mul, Complex.ofReal_re])).1 (memLp_coupling_core N hG).re
  have if2 : Integrable (fun z => f z ^ 2) (muN N) := (mf.integrable_mul mf).congr (ae_of_all _ fun z => (sq (f z)).symm)
  have ifl : ∀ i, Integrable (fun z => f z * l i z) (muN N) := fun i => mf.integrable_mul (ml i)
  have ifc : Integrable (fun z => coupling z * f z ^ 2) (muN N) := (mf.integrable_mul mc).congr (ae_of_all _ fun z => by
    show f z * (coupling z * f z) = _; ring)
  have en : ∀ᵐ z ∂muN N, ‖embN N (toQ G) z‖ ^ 2 = f z ^ 2 := by
    filter_upwards [cv_ae none G] with z hz
    have h1 : embN N (toQ G) z = ((f z : ℝ) : ℂ) := hz.trans (hf z)
    rw [h1, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hs : ∀ i, ‖(toQ G : GS N) (some (i, true))‖ ^ 2 + ‖(toQ G : GS N) (some (i, false))‖ ^ 2 = ∫ z, f z * l i z ∂muN N := fun i => by
    have h1 := congrArg Complex.re (green_diag i G)
    have h3 : ∀ c, (⟪cv c G, cv c G⟫_ℂ).re = ‖cv c G‖ ^ 2 := fun c => inner_self_eq_norm_sq (𝕜 := ℂ) _
    have h2 : ⟪cv none G, lv i G⟫_ℂ = ((∫ z, f z * l i z ∂muN N : ℝ) : ℂ) := by
      rw [L2.inner_def, ← integral_complex_ofReal]
      refine integral_congr_ae ?_
      filter_upwards [cv_ae none G, lv_ae i G] with z a b
      have a : cv none G z = ((f z : ℝ) : ℂ) := a.trans (hf z)
      rw [a, b, hl, RCLike.inner_apply, Complex.conj_ofReal, ← Complex.ofReal_mul, mul_comm]
    rw [h2, Complex.ofReal_re, Complex.add_re, h3, h3] at h1
    exact h1.symm
  refine ⟨if2, ?_, ?_, ?_⟩
  · simp only [Finset.mul_sum]
    exact (integrable_finsetSum _ fun i _ => ifl i).add (ifc.const_mul ε)
  · rw [← integral_norm_sq]
    exact integral_congr_ae en
  · have hc : ∫ z, coupling z * ‖embN N (toQ G) z‖ ^ 2 ∂muN N = ∫ z, coupling z * f z ^ 2 ∂muN N :=
      integral_congr_ae (by filter_upwards [en] with z hz; rw [hz])
    rw [energyN, Finset.sum_congr rfl fun i _ => hs i, ← integral_finsetSum _ fun i _ => ifl i, hc, ← integral_const_mul,
      ← integral_add (integrable_finsetSum _ fun i _ => ifl i) (ifc.const_mul ε)]
    simp only [Finset.mul_sum]

/-! ## 4. The inequality at one configuration -/

section point

variable {M : Fin N → Fin N → ℝ}

theorem sum_mv_sq_le (M : Fin N → Fin N → ℝ) (u : Fin N → ℝ) : ∑ i, mv M u i ^ 2 ≤ (∑ i, ∑ j, M i j ^ 2) * ∑ j, u j ^ 2 := by
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ => Finset.sum_mul_sq_le_sq_mul_sq _ _ _

theorem qf_le (M : Fin N → Fin N → ℝ) {u : Fin N → ℝ} (hu : ∀ i, |u i| ≤ 1) : qf M u ≤ ∑ i, ∑ j, |M i j| := by
  refine Finset.sum_le_sum fun i _ => ?_
  rw [mv, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => (le_abs_self _).trans ?_
  rw [abs_mul, abs_mul]
  calc |u i| * (|M i j| * |u j|) ≤ 1 * (|M i j| * 1) := by gcongr <;> exact hu _
    _ = _ := by ring

theorem diag_nonneg {κ : ℝ} (hκ : 0 ≤ κ) (hpos : ∀ u : Fin N → ℝ, κ * ∑ i, u i ^ 2 ≤ qf M u) (i : Fin N) : 0 ≤ M i i := by
  have h1 := hpos (Pi.single i 1)
  have h2 : qf M (Pi.single i 1) = M i i := by simp [qf, mv, Pi.single_apply]
  rw [h2] at h1
  exact (mul_nonneg hκ (Finset.sum_nonneg fun _ _ => sq_nonneg _)).trans h1

theorem re_eq {g : ℝ} (hg : 0 < g) (z : Fin N → ℍ) (i : Fin N) : (z i).re = 1 / 4 + 2 * g * xi (2 * g) (cz z) i := by
  have h : (cz z i).re = (z i).re := rfl
  rw [xi, h]; field_simp; ring

theorem im_eq {g : ℝ} (hg : 0 < g) (z : Fin N → ℍ) (i : Fin N) : (z i).im = 2 * (1 + g * et (2 * g) (cz z) i) := by
  have h : (cz z i).im = (z i).im := rfl
  rw [et, h]; field_simp; ring

/-- The coupling of two neighbours near the centre is that of the flat string, up to a factor near `1`. -/
theorem gap_sq_le {g e : ℝ} (hg : 0 < g) (he : e ≤ 1 / 4) (z : Fin N → ℍ) (hη : ∀ i, |g * et (2 * g) (cz z) i| ≤ e) (i : Fin N) :
    (g ^ 2)⁻¹ * gap i z ^ 2 ≤ (1 + 4 * e) * ((xi (2 * g) (cz z) i - xi (2 * g) (cz z) (finRotate N i)) ^ 2 +
      (et (2 * g) (cz z) i - et (2 * g) (cz z) (finRotate N i)) ^ 2) := by
  have he0 : 0 ≤ e := (abs_nonneg _).trans (hη i)
  set k := finRotate N i with hk
  set D := (xi (2 * g) (cz z) i - xi (2 * g) (cz z) k) ^ 2 + (et (2 * g) (cz z) i - et (2 * g) (cz z) k) ^ 2 with hD
  have hD0 : 0 ≤ D := by positivity
  have h1 : gap i z ≤ dist ((z i : ℍ) : ℂ) (z k) / √((z i).im * (z k).im) := dist_le_dist_coe_div_sqrt _ _
  have h2 : dist ((z i : ℍ) : ℂ) (z k) ^ 2 = 4 * g ^ 2 * D := by
    rw [Complex.dist_eq, Complex.sq_norm, Complex.normSq_apply]
    have a : (((z i : ℍ) : ℂ) - (z k : ℂ)).re = (z i).re - (z k).re := rfl
    have b : (((z i : ℍ) : ℂ) - (z k : ℂ)).im = (z i).im - (z k).im := rfl
    rw [a, b, re_eq hg, re_eq hg z k, im_eq hg, im_eq hg z k, hD]
    ring
  have hy : 0 < (z i).im * (z k).im := mul_pos (z i).im_pos (z k).im_pos
  have h3 : gap i z ^ 2 ≤ 4 * g ^ 2 * D / ((z i).im * (z k).im) := by
    refine (pow_le_pow_left₀ (gap_nonneg i z) h1 2).trans (le_of_eq ?_)
    rw [div_pow, h2, Real.sq_sqrt hy.le]
  have h4 : 4 * (1 - e) ^ 2 ≤ (z i).im * (z k).im := by
    rw [im_eq hg, im_eq hg z k]
    have a := (abs_le.1 (hη i)).1
    have b := (abs_le.1 (hη k)).1
    have : (1 - e) * (1 - e) ≤ (1 + g * et (2 * g) (cz z) i) * (1 + g * et (2 * g) (cz z) k) :=
      mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
    nlinarith
  have h5 : 0 < 4 * (1 - e) ^ 2 := by have : 0 < 1 - e := by linarith
                                      positivity
  calc (g ^ 2)⁻¹ * gap i z ^ 2 ≤ (g ^ 2)⁻¹ * (4 * g ^ 2 * D / (4 * (1 - e) ^ 2)) := by
        gcongr
        exact h3.trans (div_le_div_of_nonneg_left (by positivity) h5 h4)
    _ = D / (1 - e) ^ 2 := by
        have : (1 - e) ≠ 0 := by linarith
        field_simp
    _ ≤ (1 + 4 * e) * D := by
        rw [div_le_iff₀ (by linarith)]
        have : 1 ≤ (1 + 4 * e) * (1 - e) ^ 2 := by nlinarith [mul_nonneg he0 (sq_nonneg (1 - 2 * e)), mul_nonneg he0 (sub_nonneg.2 he)]
        nlinarith

/-- The inequality where the profile is the Gaussian. -/
theorem point_in {e h V S' Sm : ℝ} (he0 : 0 ≤ e) (X w m : Fin N → ℝ) (hX : ∀ i, 0 ≤ X i) (hm : ∀ i, 0 ≤ m i)
    (hw : ∀ i, 1 - 2 * e ≤ w i ∧ w i ≤ 1 + 3 * e) (hV : V ≤ (1 + 4 * e) * S') (hS : S' ≤ ∑ i, X i) (hSm : ∑ i, X i ≤ Sm) :
    h * ∑ i, -(4 * w i * (h / 4 * X i + -(h / 2) * m i)) + V * h ^ 2 ≤ (2 * ∑ i, m i + 6 * e * (∑ i, m i + Sm)) * h ^ 2 := by
  have h1 : h * ∑ i, -(4 * w i * (h / 4 * X i + -(h / 2) * m i)) ≤ h ^ 2 * ((1 + 3 * e) * (2 * ∑ i, m i) - (1 - 2 * e) * ∑ i, X i) := by
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    have a := mul_le_mul_of_nonneg_right (hw i).1 (hX i)
    have b := mul_le_mul_of_nonneg_right (hw i).2 (hm i)
    nlinarith [sq_nonneg h]
  have h2 : V ≤ (1 + 4 * e) * ∑ i, X i := hV.trans (mul_le_mul_of_nonneg_left hS (by linarith))
  have h3 := mul_le_mul_of_nonneg_right h2 (sq_nonneg h)
  have h4 : 6 * e * ∑ i, X i * h ^ 2 ≤ 6 * e * (Sm * h ^ 2) := by
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hSm (sq_nonneg h)) (by linarith)
  rw [← Finset.sum_mul] at h4
  nlinarith

/-- The inequality where the profile is cut off. -/
theorem point_out {e h h1 h2 E V S' Sm : ℝ} (he0 : 0 ≤ e) (he : e ≤ 1 / 4) (X w m : Fin N → ℝ) (hX : ∀ i, 0 ≤ X i) (hm : ∀ i, 0 ≤ m i)
    (hw : ∀ i, 0 ≤ w i ∧ w i ≤ 1 + 3 * e) (hV0 : 0 ≤ V) (hV : V ≤ (1 + 4 * e) * S') (hS : S' ≤ ∑ i, X i) (hSm : ∑ i, X i ≤ Sm)
    (b0 : |h| ≤ E) (b1 : |h1| ≤ E) (b2 : |h2| ≤ E) :
    h * ∑ i, -(4 * w i * (h2 * X i + h1 * m i)) + V * h ^ 2 ≤ E ^ 2 * (10 * Sm + 8 * ∑ i, m i) := by
  have hE : 0 ≤ E := (abs_nonneg _).trans b0
  have k1 : h * ∑ i, -(4 * w i * (h2 * X i + h1 * m i)) ≤ E ^ 2 * (8 * ∑ i, X i + 8 * ∑ i, m i) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => (le_abs_self _).trans ?_
    have a : |h2 * X i + h1 * m i| ≤ E * X i + E * m i := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg (hX i), abs_of_nonneg (hm i)]
      exact add_le_add (mul_le_mul_of_nonneg_right b2 (hX i)) (mul_le_mul_of_nonneg_right b1 (hm i))
    rw [abs_mul, abs_neg, abs_mul, abs_of_nonneg (mul_nonneg (by norm_num) (hw i).1)]
    have b : 4 * w i ≤ 8 := by linarith [(hw i).2]
    calc |h| * (4 * w i * |h2 * X i + h1 * m i|) ≤ E * (8 * (E * X i + E * m i)) := by
          refine mul_le_mul b0 (mul_le_mul b a (abs_nonneg _) (by norm_num)) (mul_nonneg (mul_nonneg (by norm_num) (hw i).1) (abs_nonneg _)) hE
      _ = _ := by ring
  have hX0 : 0 ≤ ∑ i, X i := Finset.sum_nonneg fun i _ => hX i
  have k2 : V ≤ 2 * ∑ i, X i := by
    have : (1 + 4 * e) * S' ≤ (1 + 4 * e) * ∑ i, X i := mul_le_mul_of_nonneg_left hS (by linarith)
    nlinarith
  have k3 : h ^ 2 ≤ E ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) b0 2
  have k4 : V * h ^ 2 ≤ 2 * ∑ i, X i * E ^ 2 := by
    rw [← Finset.sum_mul, ← mul_assoc]
    exact mul_le_mul k2 k3 (sq_nonneg _) (by linarith)
  rw [← Finset.sum_mul] at k4
  have k5 := mul_le_mul_of_nonneg_left hSm (sq_nonneg E)
  nlinarith

end point

/-! ## 5. The energy of the trial function -/

/-- The configurations with all points in the box of half side `r`. -/
def bxN (N : ℕ) (r : ℝ) : Set (Fin N → ℍ) := Set.pi univ fun _ => bh r

theorem measurableSet_bxN (r : ℝ) : MeasurableSet (bxN N r) := MeasurableSet.univ_pi fun _ => measurableSet_bh r

theorem muN_bxN (r : ℝ) : (muN N).real (bxN N r) = muT.real (bh r) ^ N := by
  rw [measureReal_def, bxN, Measure.pi_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ENNReal.toReal_pow]; rfl

theorem bxN_le {r : ℝ} (h0 : 0 ≤ r) (hr : r ≤ 1 / 8) : (muN N).real (bxN N r) ≤ (4 * r ^ 2) ^ N := by
  rw [muN_bxN]
  exact pow_le_pow_left₀ measureReal_nonneg (ENNReal.toReal_le_of_le_ofReal (by positivity) (muT_le h0 hr)) _

theorem le_bxN {r : ℝ} (h0 : 0 ≤ r) (hr : r ≤ 1 / 8) : (4 / 9 * r ^ 2) ^ N ≤ (muN N).real (bxN N r) := by
  rw [muN_bxN]
  exact pow_le_pow_left₀ (by positivity) ((ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).1 (le_muT h0 hr)) _

/-- **The energy of the trial function**: the constant of the string, an error `e` of the size of the support, and what the cut-off costs. -/
theorem upper_at {ι : Type*} (T : WaveSystem ι) [NeZero N] {M : Fin N → Fin N → ℝ} (hM : ∀ i j, M i j = M j i) {κ : ℝ} (hκ : 0 < κ)
    (hpos : ∀ u : Fin N → ℝ, κ * ∑ i, u i ^ 2 ≤ qf M u) (hsq : ∀ u : Fin N → ℝ, ∑ i, (u i - u (finRotate N i)) ^ 2 ≤ ∑ i, mv M u i ^ 2)
    {C A : ℝ} (hA : 0 < A) {h h1 h2 : ℝ → ℝ} (hc : ContDiff ℝ 2 h) (d1 : ∀ t, HasDerivAt h (h1 t) t) (d2 : ∀ t, HasDerivAt h1 (h2 t) t)
    (pin : ∀ t, t < A → h t = Real.exp (-(t / 2)) ∧ h1 t = -(h t / 2) ∧ h2 t = h t / 4) (pout : ∀ t, 2 * A ≤ t → h t = 0)
    (pb : ∀ t, |h t| ≤ C * Real.exp (-(t / 2)) ∧ |h1 t| ≤ C * Real.exp (-(t / 2)) ∧ |h2 t| ≤ C * Real.exp (-(t / 2)))
    {g e : ℝ} (hg : 0 < g) (hg1 : g ≤ 1 / 16) (he : 0 < e) (he1 : e ≤ 1 / 24) (hge : g ^ 2 * (2 * A / κ) = e ^ 2) {Q : ℝ}
    (hQ : Q = 2 * ∑ i, ∑ j, |M i j|) (hQA : Q < A) {Sm : ℝ} (hSm : Sm = (∑ i, ∑ j, M i j ^ 2) * (2 * A / κ)) :
    g ^ 2 * lamN T N 0 (g ^ 4)⁻¹ ≤ 2 * ∑ i, M i i + 6 * e * (∑ i, M i i + Sm) +
      C ^ 2 * Real.exp (-A) * (10 * Sm + 8 * ∑ i, M i i) * ((81 / 4 * (2 * A / κ)) ^ N * Real.exp Q) := by
  set R := 2 * A / κ with hR
  have hR0 : 0 < R := by positivity
  set tr := ∑ i, M i i with htr
  have hd := diag_nonneg hκ.le hpos
  have htr0 : 0 ≤ tr := Finset.sum_nonneg fun i _ => hd i
  have hSm0 : 0 ≤ Sm := by rw [hSm]; exact mul_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) hR0.le
  set s := 2 * g with hs
  have hs0 : 0 < s := by positivity
  -- the support
  have key : ∀ ζ : Fin N → ℂ, qq M s ζ < 2 * A → ∑ i, xi s ζ i ^ 2 + ∑ i, et s ζ i ^ 2 ≤ R := fun ζ hζ => by
    have a := hpos (xi s ζ)
    have b := hpos (et s ζ)
    rw [hR, le_div_iff₀ hκ]
    have : qq M s ζ = qf M (xi s ζ) + qf M (et s ζ) := rfl
    linarith
  have one : ∀ ζ : Fin N → ℂ, qq M s ζ < 2 * A → ∀ i, xi s ζ i ^ 2 + et s ζ i ^ 2 ≤ R := fun ζ hζ i => by
    have a := Finset.single_le_sum (f := fun i => xi s ζ i ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
    have b := Finset.single_le_sum (f := fun i => et s ζ i ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
    have c := key ζ hζ
    linarith
  have near : ∀ ζ : Fin N → ℂ, qq M s ζ < 2 * A → ∀ i, ‖ζ i - ctr‖ ≤ 2 * e := fun ζ hζ i => by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [Complex.sq_norm, Complex.normSq_apply]
    have a : (ζ i - ctr).re = s * xi s ζ i := by
      rw [xi, mul_inv_cancel_left₀ hs0.ne']; rfl
    have b : (ζ i - ctr).im = s * et s ζ i := by
      rw [et, mul_inv_cancel_left₀ hs0.ne']; rfl
    rw [a, b]
    have c := mul_le_mul_of_nonneg_left (one ζ hζ i) (sq_nonneg s)
    have d : s ^ 2 * R = (2 * e) ^ 2 := by rw [hs, mul_pow, mul_pow, mul_assoc, hge]
    nlinarith
  have hsupp : ∀ ζ : Fin N → ℂ, trial M s h ζ ≠ 0 → qq M s ζ < 2 * A := fun ζ hζ => by
    by_contra hn
    exact hζ (by rw [trial, pout _ (not_lt.1 hn), Complex.ofReal_zero])
  have cF : ContDiff ℝ 2 (trial M s h) := contDiff_trial s hc
  have hsup : tsupport (trial M s h) ⊆ Set.pi univ fun _ : Fin N => Metric.closedBall ctr (2 * e) := by
    refine closure_minimal (fun ζ hζ i _ => ?_) (isClosed_set_pi fun _ _ => Metric.isClosed_closedBall)
    rw [mem_closedBall_iff_norm]
    exact near ζ (hsupp ζ hζ) i
  have hcK : IsCompact (Set.pi univ fun _ : Fin N => Metric.closedBall ctr (2 * e)) := isCompact_univ_pi fun _ => isCompact_closedBall _ _
  have hcomp : HasCompactSupport (trial M s h) := hcK.of_isClosed_subset (isClosed_tsupport _) hsup
  have htc : tsupport (trial M s h) ⊆ tc N := fun ζ hζ i => by
    have h1 := hsup hζ i (mem_univ i)
    rw [mem_closedBall_iff_norm] at h1
    obtain ⟨a, b⟩ := near_ctr h1
    rw [abs_le] at a b
    refine ⟨by linarith, by linarith, ?_, by linarith⟩
    rw [Complex.normSq_apply]
    nlinarith [mul_self_nonneg (ζ i).re]
  let G : Core N := ⟨trial M s h, isCore_of_compact cF hcomp htc⟩
  let f : (Fin N → ℍ) → ℝ := fun z => h (qq M s (cz z))
  let l : Fin N → (Fin N → ℍ) → ℝ := fun i z => -(4 * s⁻¹ ^ 2 * (z i).im ^ 2 *
    (h2 (qq M s (cz z)) * (mv M (xi s (cz z)) i ^ 2 + mv M (et s (cz z)) i ^ 2) + h1 (qq M s (cz z)) * M i i))
  obtain ⟨i1, i2, n1, n2⟩ := energy_real G f l (fun z => rfl) (fun i z => lapAt_trial hM s hc d1 d2 i z) (g ^ 4)⁻¹
  -- the inequality at one configuration
  set B := C ^ 2 * Real.exp (-A) * (10 * Sm + 8 * tr) with hB
  have hB0 : 0 ≤ B := by positivity
  set c := 2 * tr + 6 * e * (tr + Sm) with hc'
  have hc0 : 0 ≤ c := by positivity
  have point : ∀ z, g ^ 2 * (f z * ∑ i, l i z + (g ^ 4)⁻¹ * (coupling z * f z ^ 2)) ≤ c * f z ^ 2 + (bxN N (3 * e)).indicator (fun _ => B) z := fun z => by
    have hi0 : 0 ≤ (bxN N (3 * e)).indicator (fun _ => B) z := indicator_nonneg (fun _ _ => hB0) z
    rcases lt_or_ge (qq M s (cz z)) (2 * A) with hz | hz
    swap
    · have h0 : f z = 0 := pout _ hz
      rw [h0, zero_mul, zero_pow two_ne_zero, mul_zero, mul_zero, add_zero, mul_zero, mul_zero, zero_add]
      exact hi0
    set ξ := xi s (cz z) with hξ
    set η := et s (cz z) with hη
    set t := qq M s (cz z) with ht
    have hge2 : ∀ i, |g * η i| ≤ e := fun i => by
      refine abs_le_of_sq_le_sq ?_ he.le
      rw [mul_pow, ← hge]
      exact mul_le_mul_of_nonneg_left (by have := one _ hz i; have := sq_nonneg (ξ i); linarith) (sq_nonneg g)
    let X : Fin N → ℝ := fun i => mv M ξ i ^ 2 + mv M η i ^ 2
    let w : Fin N → ℝ := fun i => (1 + g * η i) ^ 2
    have hX : ∀ i, 0 ≤ X i := fun i => by positivity
    have hw : ∀ i, 1 - 2 * e ≤ w i ∧ w i ≤ 1 + 3 * e := fun i => by
      obtain ⟨a, b⟩ := abs_le.1 (hge2 i)
      constructor
      · show _ ≤ (1 + g * η i) ^ 2; nlinarith [sq_nonneg (g * η i)]
      · show (1 + g * η i) ^ 2 ≤ _; nlinarith
    have hV : (g ^ 2)⁻¹ * coupling z ≤ (1 + 4 * e) * ∑ i, ((ξ i - ξ (finRotate N i)) ^ 2 + (η i - η (finRotate N i)) ^ 2) := by
      rw [coupling, Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ => gap_sq_le hg (by linarith) z hge2 i
    have hS : ∑ i, ((ξ i - ξ (finRotate N i)) ^ 2 + (η i - η (finRotate N i)) ^ 2) ≤ ∑ i, X i := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
      exact add_le_add (hsq ξ) (hsq η)
    have hXm : ∑ i, X i ≤ Sm := by
      rw [Finset.sum_add_distrib, hSm]
      refine (add_le_add (sum_mv_sq_le M ξ) (sum_mv_sq_le M η)).trans ?_
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left (key _ hz) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have hl : g ^ 2 * (f z * ∑ i, l i z + (g ^ 4)⁻¹ * (coupling z * f z ^ 2)) =
        h t * ∑ i, -(4 * w i * (h2 t * X i + h1 t * M i i)) + (g ^ 2)⁻¹ * coupling z * h t ^ 2 := by
      have e1 : ∀ i, g ^ 2 * l i z = -(4 * w i * (h2 t * X i + h1 t * M i i)) := fun i => by
        show g ^ 2 * -(4 * s⁻¹ ^ 2 * (z i).im ^ 2 * (h2 t * X i + h1 t * M i i)) = -(4 * (1 + g * η i) ^ 2 * (h2 t * X i + h1 t * M i i))
        rw [im_eq hg]
        show g ^ 2 * -(4 * (2 * g)⁻¹ ^ 2 * (2 * (1 + g * η i)) ^ 2 * (h2 t * X i + h1 t * M i i)) = _
        field_simp
      rw [Finset.sum_congr rfl fun i _ => (e1 i).symm, ← Finset.mul_sum]
      show g ^ 2 * (h t * ∑ i, l i z + (g ^ 4)⁻¹ * (coupling z * h t ^ 2)) = _
      field_simp
    rw [hl]
    rcases lt_or_ge t A with hA1 | hA1
    · obtain ⟨-, p1, p2⟩ := pin t hA1
      rw [p1, p2]
      exact (point_in he.le X w (fun i => M i i) hX hd hw hV hS hXm).trans (le_add_of_nonneg_right hi0)
    · have hmem : z ∈ bxN N (3 * e) := fun i _ => by
        obtain ⟨a, b⟩ := near_ctr (near _ hz i)
        have a' : |(z i).re - 1 / 4| ≤ 2 * e := a
        have b' : |(z i).im - 2| ≤ 2 * e := b
        rw [abs_le] at a' b'
        exact ⟨⟨by show 1 / 4 - 3 * e < (z i).re; linarith, by show (z i).re < 1 / 4 + 3 * e; linarith⟩, by show 2 - 3 * e < (z i).im; linarith,
          by show (z i).im < 2 + 3 * e; linarith⟩
      rw [indicator_of_mem hmem]
      obtain ⟨b0, b1, b2⟩ := pb t
      have hcp : 0 ≤ (g ^ 2)⁻¹ * coupling z := mul_nonneg (by positivity) (coupling_nonneg N z)
      refine (point_out he.le (by linarith) X w (fun i => M i i) hX hd (fun i => ⟨sq_nonneg _, (hw i).2⟩) hcp hV hS hXm b0 b1 b2).trans ?_
      have h3 : (C * Real.exp (-(t / 2))) ^ 2 ≤ C ^ 2 * Real.exp (-A) := by
        rw [mul_pow, ← Real.exp_nat_mul]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (sq_nonneg C)
        push_cast
        linarith
      exact (mul_le_mul_of_nonneg_right h3 (by positivity)).trans (le_add_of_nonneg_left (mul_nonneg hc0 (sq_nonneg _)))
  -- the integral
  have int1 : g ^ 2 * energyN N (g ^ 4)⁻¹ (toQ G) ≤ c * ‖embN N (toQ G)‖ ^ 2 + B * (muN N).real (bxN N (3 * e)) := by
    rw [n1, n2, ← integral_const_mul]
    have ii : Integrable ((bxN N (3 * e)).indicator fun _ => B) (muN N) := (integrable_const B).indicator (measurableSet_bxN _)
    refine (integral_mono (i2.const_mul _) ((i1.const_mul c).add ii) point).trans (le_of_eq ?_)
    have e1 := integral_add (i1.const_mul c) ii
    refine e1.trans ?_
    rw [integral_const_mul, integral_indicator_const _ (measurableSet_bxN _), smul_eq_mul, mul_comm B]
  have int2 : Real.exp (-Q) * (4 / 9 * s ^ 2) ^ N ≤ ‖embN N (toQ G)‖ ^ 2 := by
    refine (mul_le_mul_of_nonneg_left (le_bxN hs0.le (by linarith)) (Real.exp_pos _).le).trans ?_
    rw [n1, mul_comm, ← smul_eq_mul, ← integral_indicator_const _ (measurableSet_bxN _)]
    refine integral_mono ((integrable_const _).indicator (measurableSet_bxN _)) i1 fun z => ?_
    by_cases hz : z ∈ bxN N s
    · rw [indicator_of_mem hz]
      have h3 : ∀ i, |xi s (cz z) i| ≤ 1 ∧ |et s (cz z) i| ≤ 1 := fun i => by
        obtain ⟨⟨a, b⟩, c, d⟩ := hz i (mem_univ i)
        have a : 1 / 4 - s < (z i).re := a
        have b : (z i).re < 1 / 4 + s := b
        have c : 2 - s < (z i).im := c
        have d : (z i).im < 2 + s := d
        have k : ∀ x : ℝ, |x| ≤ s → |s⁻¹ * x| ≤ 1 := fun x hx => by
          rw [abs_mul, abs_of_pos (inv_pos.2 hs0), inv_mul_le_iff₀ hs0, mul_one]; exact hx
        exact ⟨k _ (abs_le.2 ⟨by show -s ≤ (z i).re - 1 / 4; linarith, by show (z i).re - 1 / 4 ≤ s; linarith⟩),
          k _ (abs_le.2 ⟨by show -s ≤ (z i).im - 2; linarith, by show (z i).im - 2 ≤ s; linarith⟩)⟩
      have h4 : qq M s (cz z) ≤ Q := by
        rw [hQ, two_mul]
        exact add_le_add (qf_le M fun i => (h3 i).1) (qf_le M fun i => (h3 i).2)
      show Real.exp (-Q) ≤ h (qq M s (cz z)) ^ 2
      rw [(pin _ (h4.trans_lt hQA)).1, ← Real.exp_nat_mul]
      refine Real.exp_le_exp.2 ?_
      push_cast
      linarith
    · rw [indicator_of_notMem hz]
      exact sq_nonneg _
  have int3 : (muN N).real (bxN N (3 * e)) ≤ (81 / 4 * R) ^ N * Real.exp Q * ‖embN N (toQ G)‖ ^ 2 := by
    refine (bxN_le (by positivity) (by linarith)).trans ?_
    have e1 : (4 * (3 * e) ^ 2) ^ N = (81 / 4 * R) ^ N * Real.exp Q * (Real.exp (-Q) * (4 / 9 * s ^ 2) ^ N) := by
      rw [mul_assoc, ← mul_assoc (Real.exp Q), ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul, ← mul_pow, hs, mul_pow 3 e, ← hge]
      congr 1
      ring
    rw [e1]
    exact mul_le_mul_of_nonneg_left int2 (by positivity)
  have hn : 0 < ‖embN N (toQ G)‖ ^ 2 := lt_of_lt_of_le (by positivity) int2
  have ray := rayleigh T N (cpl_nonneg g) (toQ G)
  have ray2 := re_inner_formM N (g ^ 4)⁻¹ (toQ G)
  have ray3 : lamN T N 0 (g ^ 4)⁻¹ * ‖embN N (toQ G)‖ ^ 2 ≤ energyN N (g ^ 4)⁻¹ (toQ G) := by linarith
  refine le_of_mul_le_mul_right ?_ hn
  have k1 := mul_le_mul_of_nonneg_left ray3 (sq_nonneg g)
  have k2 := mul_le_mul_of_nonneg_left int3 hB0
  calc g ^ 2 * lamN T N 0 (g ^ 4)⁻¹ * ‖embN N (toQ G)‖ ^ 2 = g ^ 2 * (lamN T N 0 (g ^ 4)⁻¹ * ‖embN N (toQ G)‖ ^ 2) := by ring
    _ ≤ c * ‖embN N (toQ G)‖ ^ 2 + B * ((81 / 4 * R) ^ N * Real.exp Q * ‖embN N (toQ G)‖ ^ 2) := by linarith
    _ = _ := by ring

/-- **The upper bound for a matrix `M`** that is symmetric, positive, and whose square is at least the form of the string. -/
theorem upper_of_matrix {ι : Type*} (T : WaveSystem ι) [NeZero N] {M : Fin N → Fin N → ℝ} (hM : ∀ i j, M i j = M j i) {κ : ℝ} (hκ : 0 < κ)
    (hpos : ∀ u : Fin N → ℝ, κ * ∑ i, u i ^ 2 ≤ qf M u) (hsq : ∀ u : Fin N → ℝ, ∑ i, (u i - u (finRotate N i)) ^ 2 ≤ ∑ i, mv M u i ^ 2)
    {δ : ℝ} (hδ : 0 < δ) : ∃ g₀ : ℝ, 0 < g₀ ∧ ∀ g : ℝ, 0 < g → g < g₀ → g ^ 2 * lamN T N 0 (g ^ 4)⁻¹ ≤ 2 * ∑ i, M i i + δ := by
  obtain ⟨C, hC, hprof⟩ := exists_profile
  set Q := 2 * ∑ i, ∑ j, |M i j| with hQ
  set tr := ∑ i, M i i with htr
  set P := ∑ i, ∑ j, M i j ^ 2 with hP
  have htr0 : 0 ≤ tr := Finset.sum_nonneg fun i _ => diag_nonneg hκ.le hpos i
  have hP0 : 0 ≤ P := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  -- the size of the support
  have lim : Tendsto (fun A : ℝ => C ^ 2 * Real.exp (-A) * (10 * (P * (2 * A / κ)) + 8 * tr) * ((81 / 4 * (2 * A / κ)) ^ N * Real.exp Q)) atTop (𝓝 0) := by
    have a := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (N + 1)).const_mul (C ^ 2 * (10 * (P * (2 / κ))) * ((81 / 4 * (2 / κ)) ^ N * Real.exp Q))
    have b := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero N).const_mul (C ^ 2 * (8 * tr) * ((81 / 4 * (2 / κ)) ^ N * Real.exp Q))
    have := a.add b
    rw [mul_zero, mul_zero, add_zero] at this
    refine this.congr fun A => ?_
    rw [show 81 / 4 * (2 * A / κ) = 81 / 4 * (2 / κ) * A by ring, mul_pow (81 / 4 * (2 / κ)) A, pow_succ]
    ring
  obtain ⟨A, hA1, hAQ, hAδ⟩ := ((eventually_ge_atTop (1 : ℝ)).and ((eventually_gt_atTop Q).and (lim.eventually_lt_const (half_pos hδ)))).exists
  have hA0 : 0 < A := by linarith
  obtain ⟨h, h1, h2, hc, d1, d2, pin, pout, pb⟩ := hprof A hA1
  -- the coupling
  set R := 2 * A / κ with hR
  have hR0 : 0 < R := by positivity
  have hr0 : 0 < √R := Real.sqrt_pos.2 hR0
  set Sm := P * R with hSm
  have hSm0 : 0 ≤ Sm := mul_nonneg hP0 hR0.le
  set K := 16 + 24 * √R + 12 * √R * (tr + Sm) / δ with hK
  have hK0 : 0 < K := by positivity
  refine ⟨K⁻¹, inv_pos.2 hK0, fun g hg hgK => ?_⟩
  have hgK1 : g * K < 1 := by rwa [← lt_inv_mul_iff₀' hK0, mul_one]
  have t1 : 0 < g * (24 * √R) := by positivity
  have t2 : 0 ≤ g * (12 * √R * (tr + Sm) / δ) := by positivity
  have hexp : g * K = g * 16 + g * (24 * √R) + g * (12 * √R * (tr + Sm) / δ) := by rw [hK]; ring
  have hge : g ^ 2 * R = (g * √R) ^ 2 := by rw [mul_pow, Real.sq_sqrt hR0.le]
  have hfin := upper_at T hM hκ hpos hsq hA0 hc d1 d2 pin pout pb hg (by linarith) (by positivity : 0 < g * √R) (by linarith) hge hQ hAQ hSm
  have h5 : 6 * (g * √R) * (tr + Sm) ≤ δ / 2 := by
    have h6 : g * (12 * √R * (tr + Sm) / δ) ≤ 1 := by linarith
    rw [← mul_div_assoc, div_le_one hδ] at h6
    linarith
  linarith

/-! ## 6. The string -/

/-- `K + κ`: the matrix of the frequency, moved by `κ`. -/
def stiff (N : ℕ) (κ : ℝ) (i j : Fin N) : ℝ := circ N id ((i : ℝ) - (j : ℝ)) + if i = j then κ else 0

theorem mv_stiff (κ : ℝ) (u : Fin N → ℝ) (i : Fin N) : mv (stiff N κ) u i = act id u i + κ * u i := by
  simp only [mv, stiff, act, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true]

theorem qf_stiff (κ : ℝ) (u : Fin N → ℝ) : qf (stiff N κ) u = quad id u u + κ * ∑ i, u i ^ 2 := by
  simp only [qf, mv_stiff, quad, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by ring

theorem sum_stiff_diag (κ : ℝ) [NeZero N] : ∑ i : Fin N, stiff N κ i i = ∑ k ∈ Finset.range N, nu N k + N * κ := by
  have hN : (N : ℝ) ≠ 0 := NeZero.ne _
  have h1 : ∀ i : Fin N, stiff N κ i i = circ N id 0 + κ := fun i => by rw [stiff, sub_self, if_pos rfl]
  rw [Finset.sum_congr rfl fun i _ => h1 i, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_add, circ, mul_inv_cancel_left₀ hN]
  congr 1
  exact Finset.sum_congr rfl fun k _ => by rw [mul_zero, zero_div, Real.cos_zero, mul_one]; rfl

/-- **The energy of the vacuum is at most that of the string**: `g² λ_0(N, g⁻⁴) ≤ 2 ∑_{k<N} 2 sin(πk/N) + δ` for all small `g`. The number `∑_k 2 sin(πk/N)` is the
zero-point energy of a closed string of `N` points, once for each of the two directions of the table. -/
theorem groundUpper {κ : Type*} (T : WaveSystem κ) (N : ℕ) [NeZero N] : GroundUpper T N := fun δ hδ => by
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  set a : ℝ := δ / (4 * N) with ha
  have ha0 : 0 < a := by positivity
  have q0 : ∀ u : Fin N → ℝ, 0 ≤ quad id u u := quad_nonneg fun k hk => nu_nonneg hk
  obtain ⟨g₀, h0, h1⟩ := upper_of_matrix T (M := stiff N a) (fun i j => by
      rw [stiff, stiff, ← neg_sub, circ_neg]
      simp only [eq_comm]) ha0
    (fun u => by rw [qf_stiff]; linarith [q0 u])
    (fun u => by
      have e1 : ∑ i, act id u i ^ 2 = ∑ i, (u i - u (finRotate N i)) ^ 2 := by rw [sum_sq_act, ← quad_sq]; rfl
      have e2 : ∑ i, mv (stiff N a) u i ^ 2 = ∑ i, act id u i ^ 2 + 2 * a * quad id u u + a ^ 2 * ∑ i, u i ^ 2 := by
        simp only [mv_stiff, quad, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [e2, e1]
      have := mul_nonneg (mul_nonneg zero_le_two ha0.le) (q0 u)
      have : 0 ≤ a ^ 2 * ∑ i, u i ^ 2 := mul_nonneg (sq_nonneg a) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      linarith) (half_pos hδ)
  refine ⟨g₀, h0, fun g hg hg0 => (h1 g hg hg0).trans (le_of_eq ?_)⟩
  rw [sum_stiff_diag, ha]
  field_simp
  ring

end RH.GravityLaw.FreeString
