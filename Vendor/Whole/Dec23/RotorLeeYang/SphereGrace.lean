import Vendor.Whole.Dec23.RotorLeeYang.HeatFlow
import Vendor.Whole.Dec23.RotorLeeYang.SphereMean

/-!
# The mean over the sphere of a polynomial with no zero in the Lie ball

`grace`: if `F`, homogeneous of degree `N ≥ 1` in `(X₀, X)`, has no zero at the points of the cone over the closed Lie ball, then
its mean over the real sphere is not zero. For the sphere `S²` this is Grace's theorem on polynomials in one variable.

If the mean is zero, the rescaled heat flow tends to a linear function `X₀^{N-1} a·X`; after a small change of `F` it has a zero in
the open ball, while it is a limit of zero-free polynomials.

Why it is here: it integrates out one spin of a rotor model and keeps the polynomial in the others zero-free.
-/

set_option autoImplicit false

namespace RH.RotorLeeYang

open MvPolynomial Filter Topology MeasureTheory

variable {m : ℕ}

theorem mean_add (F G : MvPolynomial (Idx m) ℂ) : mean (F + G) = mean F + mean G := by
  simp only [mean, map_add]
  exact integral_add (integrable_one1 (continuous_eval_one1 F)) (integrable_one1 (continuous_eval_one1 G))

theorem mean_smul (a : ℂ) (F : MvPolynomial (Idx m) ℂ) : mean (a • F) = a * mean F := by
  simp only [mean, smul_eval, integral_const_mul]

theorem mean_sum {ι : Type*} (S : Finset ι) (P : ι → MvPolynomial (Idx m) ℂ) : mean (∑ i ∈ S, P i) = ∑ i ∈ S, mean (P i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [mean]
  | insert a S ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, mean_add, ih]

theorem mean_X0_mul (n : ℕ) (P : MvPolynomial (Idx m) ℂ) : mean (X none ^ n * P) = mean P := by
  simp [mean, one1]

/-- The exponential of an operator on an eigenvector. -/
theorem exp_eigen {n : ℕ} (A : (Fin n → ℂ) →L[ℂ] (Fin n → ℂ)) {y : Fin n → ℂ} {l : ℂ} (h : A y = l • y) :
    NormedSpace.exp A y = Complex.exp l • y := by
  have hpow : ∀ k : ℕ, (A ^ k) y = l ^ k • y := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, ContinuousLinearMap.mul_apply, h, map_smul, ih, smul_smul, pow_succ']
  have h1 := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) A).mapL (ContinuousLinearMap.apply ℂ (Fin n → ℂ) y)
  have h2 := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) l).smul_const y
  rw [Complex.exp_eq_exp_ℂ]
  refine h1.unique (h2.congr_fun ?_)
  intro k
  simp only [ContinuousLinearMap.apply_apply, ContinuousLinearMap.smul_apply, hpow, smul_smul, smul_eq_mul]

theorem flow_eigen {N n : ℕ} (e : (Fin n → ℂ) ≃ₗ[ℂ] homogeneousSubmodule (Idx m) ℂ N) {y : Fin n → ℂ} {l : ℂ}
    (h : heatOp e y = l • y) (t : ℝ) : flow e 0 t y = Complex.exp (t * l) • y := by
  refine exp_eigen _ ?_
  have h1 : ((t : ℂ) • (heatOp e + ((0 : ℝ) : ℂ) • boostOp e)) y = (t : ℂ) • heatOp e y := by simp
  rw [h1, h, smul_smul]

/-- A linear function with `Re (b conj a) ≠ 0` has a zero in the disc of the chart. -/
theorem exists_root {a b : ℂ} (h : (b * starRingEnd ℂ a).re ≠ 0) :
    ∃ ζ : ℂ, ‖ζ‖ < 1 ∧ a * (1 - ζ ^ 2) + b * (2 * ζ) = 0 ∧ ∀ s : ℂ, ‖s‖ < 1 → s ≠ ζ → a * (1 - s ^ 2) + b * (2 * s) ≠ 0 := by
  have ha : a ≠ 0 := by rintro rfl; simp at h
  obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq ((b / a) ^ 2 + 1) (n := 2) two_pos
  -- the two roots `z₁`, `z₂` have product `-1`
  have key : ∀ z₁ z₂ : ℂ, z₁ * z₂ = -1 → z₁ + z₂ = 2 * (b / a) → ‖z₁‖ < 1 → ∃ ζ : ℂ, ‖ζ‖ < 1 ∧ a * (1 - ζ ^ 2) + b * (2 * ζ) = 0 ∧
      ∀ s : ℂ, ‖s‖ < 1 → s ≠ ζ → a * (1 - s ^ 2) + b * (2 * s) ≠ 0 := by
    intro z₁ z₂ hp hs h1
    have hfac : ∀ s : ℂ, a * (1 - s ^ 2) + b * (2 * s) = -a * ((s - z₁) * (s - z₂)) := by
      intro s
      have hb : b = a * (z₁ + z₂) / 2 := by rw [hs]; field_simp
      rw [hb]; linear_combination a * hp
    refine ⟨z₁, h1, by rw [hfac]; ring, fun s hs1 hne => ?_⟩
    rw [hfac]
    refine mul_ne_zero (neg_ne_zero.2 ha) (mul_ne_zero (sub_ne_zero.2 hne) (sub_ne_zero.2 ?_))
    rintro rfl
    have := congrArg norm hp
    rw [norm_mul, norm_neg, norm_one] at this
    nlinarith [norm_nonneg z₁, norm_nonneg s]
  have hprod : (b / a + w) * (b / a - w) = -1 := by linear_combination -hw
  rcases lt_trichotomy ‖b / a + w‖ 1 with h1 | h1 | h1
  · exact key _ _ hprod (by ring) h1
  · exfalso
    apply h
    -- both roots on the circle: `b / a` is imaginary
    have h2 : (b / a - w) = -starRingEnd ℂ (b / a + w) := by
      have h3 : (b / a + w) * starRingEnd ℂ (b / a + w) = 1 := by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, h1]; simp
      have h4 : b / a + w ≠ 0 := by rw [← norm_pos_iff, h1]; exact one_pos
      apply mul_left_cancel₀ h4; rw [hprod]; linear_combination h3
    have h5 : (b / a).re = 0 := by
      have := congrArg Complex.re h2
      simp only [Complex.sub_re, Complex.neg_re, Complex.conj_re, Complex.add_re] at this; linarith
    rw [Complex.div_re, ← add_div, div_eq_zero_iff] at h5
    have := h5.resolve_right (by simpa using ha)
    simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]; linarith
  · refine key (b / a - w) (b / a + w) (by rw [mul_comm]; exact hprod) (by ring) ?_
    have := congrArg norm hprod
    rw [norm_mul, norm_neg, norm_one] at this
    nlinarith [norm_nonneg (b / a - w)]

/-- The point `(s, 0, …, 0)` of the chart. -/
noncomputable def axis (s : ℂ) : Fin (m + 1) → ℂ := Pi.single 0 s

theorem qq_axis (s : ℂ) : qq (axis (m := m) s) = s ^ 2 := by
  rw [qq, Finset.sum_eq_single 0] <;> simp +contextual [axis]

theorem ball_axis {s : ℂ} (hs : ‖s‖ < 1) : Ball (axis (m := m) s) := by
  have h : nsq (axis (m := m) s) = ‖s‖ ^ 2 := by
    rw [nsq, Finset.sum_eq_single 0] <;> simp +contextual [axis]
  have h1 : ‖s‖ ^ 2 < 1 := by nlinarith [norm_nonneg s]
  refine ⟨by rw [h]; exact h1, ?_⟩
  rw [h, qq_axis, norm_pow]; nlinarith

/-- **The mean over the sphere does not vanish.** -/
theorem grace {F : MvPolynomial (Idx m) ℂ} {N : ℕ} (hN : 1 ≤ N) (hF : F.IsHomogeneous N)
    (hzf : ∀ q, CBall q → eval (conePt q) F ≠ 0) : mean F ≠ 0 := by
  intro hmean
  haveI : Module.Finite ℂ (homogeneousSubmodule (Idx m) ℂ N) := Module.Finite.iff_fg.2 (homogeneousSubmodule_fg (Idx m) ℂ N)
  let e : (Fin (Module.finrank ℂ (homogeneousSubmodule (Idx m) ℂ N)) → ℂ) ≃ₗ[ℂ] homogeneousSubmodule (Idx m) ℂ N :=
    (Module.finBasis ℂ (homogeneousSubmodule (Idx m) ℂ N)).equivFun.symm
  obtain ⟨c, hc1, hc2, hc3⟩ := spectral N F hF
  -- the means of the components
  have hcm : ∀ j, 1 ≤ j → mean (c j) = 0 := by
    intro j hj
    have h1 := mean_lap (hc1 j)
    rw [hc2 j, ← neg_smul, mean_smul] at h1
    refine (mul_eq_zero.1 h1).resolve_left (neg_ne_zero.2 ?_)
    have : 0 < j * (j + m) := by positivity
    exact_mod_cast this.ne'
  have hc0 : c 0 = 0 := by
    have h1 : mean F = mean (c 0) := by
      rw [hc3, mean_sum, Finset.sum_range_succ']
      simp only [mean_X0_mul]
      rw [Finset.sum_eq_zero fun j _ => hcm (j + 1) (by omega), zero_add]
    have h2 := hc1 0
    rw [← totalDegree_zero_iff_isHomogeneous, totalDegree_eq_zero_iff_eq_C] at h2
    have h3 : mean (c 0) = coeff 0 (c 0) := by rw [h2]; simp [mean]
    rw [h2, ← h3, ← h1, hmean, C_0]
  -- the linear part
  have hconst : ∀ {P : MvPolynomial (Idx m) ℂ} (_ : P.IsHomogeneous 1) (o : Idx m), pderiv o P = C (coeff 0 (pderiv o P)) := by
    intro P hP o
    have h : (pderiv o P).IsHomogeneous 0 := by simpa using hP.pderiv (i := o)
    rwa [← totalDegree_zero_iff_isHomogeneous, totalDegree_eq_zero_iff_eq_C] at h
  have hd0 : pderiv none (c 1) = 0 := by
    have h1 := lap_eq (k := 0) (by simpa using hc1 1)
    have h2 : ∀ j : Fin (m + 2), pderiv (some j) (pderiv (some j) (c 1)) = 0 := fun j => by rw [hconst (hc1 1) (some j), pderiv_C]
    have h3 : euler (pderiv none (c 1)) = 0 := by rw [hconst (hc1 1) none]; simp [euler]
    rw [hc2 1] at h1
    simp only [h2, h3, Finset.sum_const_zero, mul_zero, zero_add, Nat.cast_one, Nat.cast_zero, left_eq_add] at h1
    have h4 := (mul_eq_zero.1 h1).resolve_left (X_ne_zero _)
    refine (smul_eq_zero.1 h4).resolve_left ?_
    have : (0 : ℕ) < 1 + m := by omega
    exact_mod_cast this.ne'
  set a : Fin (m + 2) → ℂ := fun j => coeff 0 (pderiv (some j) (c 1)) with ha
  have hlin : ∀ Y : Idx m → ℂ, eval Y (c 1) = ∑ j, Y (some j) * a j := by
    intro Y
    have h1 := hom_jet1_self (hc1 1) Y
    rw [jet1_apply, Fintype.sum_option, hd0, Nat.cast_one, one_mul] at h1
    rw [← h1, map_zero, mul_zero, zero_add]
    exact Finset.sum_congr rfl fun j _ => by rw [hconst (hc1 1) (some j), eval_C]
  -- the perturbation
  let i1 : Fin (m + 2) := Fin.succ 0
  let ℓ : MvPolynomial (Idx m) ℂ := X (some 0) + X (some i1)
  have hℓ : ℓ.IsHomogeneous 1 := (isHomogeneous_X _ _).add (isHomogeneous_X _ _)
  have hℓlap : lap ℓ = -((1 * (1 + m) : ℂ) • ℓ) := by
    have h1 : euler ℓ = ℓ := by
      have h0 : pderiv none ℓ = 0 := by simp only [ℓ, map_add]; rw [pderiv_X_of_ne (by simp), pderiv_X_of_ne (by simp), add_zero]
      rw [euler_eq hℓ, h0, mul_zero, sub_zero, Nat.cast_one, one_smul]
    have h2 : ∀ j : Fin (m + 2), pderiv (some j) (pderiv (some j) ℓ) = 0 := fun j => by rw [hconst hℓ (some j), pderiv_C]
    simp only [lap, h1, h2, Finset.sum_const_zero, mul_zero, zero_sub, smul_eq_C_mul, map_mul, map_add, map_one]; ring
  have hXc : ∀ {j : ℕ} (_ : j ≤ N) {P : MvPolynomial (Idx m) ℂ} (_ : P.IsHomogeneous j), (X none ^ (N - j) * P).IsHomogeneous N := by
    intro j hj P hP
    have := ((isHomogeneous_X ℂ (none : Idx m)).pow (N - j)).mul hP
    rwa [show 1 * (N - j) + j = N by omega] at this
  obtain ⟨xF, hxF⟩ := poly_symm e hF
  obtain ⟨xℓ, hxℓ⟩ := poly_symm e (hXc hN hℓ)
  have hFz : xF ∈ ZeroFree e := fun q hq => by rw [hxF]; exact hzf q hq
  obtain ⟨δ, hδz, hδr⟩ : ∃ δ : ℝ, xF + (δ : ℂ) • xℓ ∈ ZeroFree e ∧ ((a i1 + δ) * starRingEnd ℂ (a 0 + δ)).re ≠ 0 := by
    have hcont : Continuous fun δ : ℝ => xF + (δ : ℂ) • xℓ := by fun_prop
    obtain ⟨r, hr, hrz⟩ := Metric.isOpen_iff.1 ((isOpen_zeroFree e).preimage hcont) 0 (by simpa using hFz)
    let p : Polynomial ℝ := Polynomial.X ^ 2 + Polynomial.C ((a i1).re + (a 0).re) * Polynomial.X
      + Polynomial.C ((a i1 * starRingEnd ℂ (a 0)).re)
    have hp : p ≠ 0 := by
      intro h
      have := congrArg (fun P : Polynomial ℝ => P.coeff 2) h
      simp [p, Polynomial.coeff_X, Polynomial.coeff_C] at this
    obtain ⟨δ, hδ1, hδ2⟩ := ((Set.Ioo_infinite hr).diff (Polynomial.finite_setOf_isRoot hp)).nonempty
    refine ⟨δ, hrz (by rw [mem_ball_zero_iff, Real.norm_of_nonneg hδ1.1.le]; exact hδ1.2), fun h => hδ2 ?_⟩
    change p.eval δ = 0
    simp only [p, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
    rw [← h]; simp; ring
  -- the components of the perturbed polynomial
  let c' : ℕ → MvPolynomial (Idx m) ℂ := fun j => if j = 1 then c 1 + (δ : ℂ) • ℓ else c j
  have hc'1 : ∀ j, (c' j).IsHomogeneous j := by
    intro j
    by_cases hj : j = 1
    · subst hj
      simp only [c', if_true]
      refine (hc1 1).add ?_
      have := (isHomogeneous_C (Idx m) (δ : ℂ)).mul hℓ
      rwa [zero_add, ← smul_eq_C_mul] at this
    · simp only [c', if_neg hj]; exact hc1 j
  have hc'2 : ∀ j, lap (c' j) = -((j * (j + m) : ℂ) • c' j) := by
    intro j
    by_cases hj : j = 1
    · subst hj
      simp only [c', if_true]
      rw [lap_add, lap_smul, hc2 1, hℓlap, Nat.cast_one]
      generalize ℓ = L
      simp only [smul_eq_C_mul]; ring
    · simp only [c', if_neg hj]; exact hc2 j
  have hy : ∀ j : ℕ, ∃ y, j ≤ N → poly e y = X none ^ (N - j) * c' j := by
    intro j
    by_cases hj : j ≤ N
    · obtain ⟨y, hy⟩ := poly_symm e (hXc hj (hc'1 j)); exact ⟨y, fun _ => hy⟩
    · exact ⟨0, fun h => absurd h hj⟩
  choose y hy using hy
  have hyh : ∀ j ≤ N, heatOp e (y j) = (-(j * (j + m) : ℂ)) • y j := by
    intro j hj
    apply poly_inj e
    rw [poly_heat, poly_smul, hy j hj, lap_mul_X0, hc'2 j, mul_neg, mul_smul_comm, neg_smul]
  have hsum : xF + (δ : ℂ) • xℓ = ∑ j ∈ Finset.range (N + 1), y j := by
    apply poly_inj e
    have hps : ∀ S : Finset ℕ, poly e (∑ j ∈ S, y j) = ∑ j ∈ S, poly e (y j) := by
      intro S
      induction S using Finset.induction_on with
      | empty => simpa using poly_smul e 0 0
      | insert a S ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, poly_add, ih]
    rw [poly_add, poly_smul, hxF, hxℓ, hps, Finset.sum_congr rfl fun j hj => hy j (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))]
    have h1 : (1 : ℕ) ∈ Finset.range (N + 1) := Finset.mem_range.2 (by omega)
    conv_lhs => rw [hc3]
    rw [← Finset.add_sum_erase _ _ h1, ← Finset.add_sum_erase _ _ h1]
    have h2 : ∑ j ∈ (Finset.range (N + 1)).erase 1, X none ^ (N - j) * c' j
        = ∑ j ∈ (Finset.range (N + 1)).erase 1, X none ^ (N - j) * c j :=
      Finset.sum_congr rfl fun j hj => by simp only [c', if_neg (Finset.ne_of_mem_erase hj)]
    rw [h2]; simp only [c', if_true, mul_add, mul_smul_comm]; ring
  -- the rescaled flow tends to the linear part
  let z : ℝ → Fin (Module.finrank ℂ (homogeneousSubmodule (Idx m) ℂ N)) → ℂ := fun t =>
    ((Real.exp ((1 + m) * t) : ℝ) : ℂ) • flow e 0 t (xF + (δ : ℂ) • xℓ)
  have hz : ∀ t, z t = ∑ j ∈ Finset.range (N + 1), ((Real.exp (((1 + m : ℝ) - j * (j + m)) * t) : ℝ) : ℂ) • y j := by
    intro t
    simp only [z]
    rw [hsum, map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [flow_eigen e (hyh j (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))), smul_smul]
    congr 1
    push_cast
    rw [← Complex.exp_add]; congr 1; ring
  have hy0 : y 0 = 0 := by
    apply poly_inj e
    have h1 : poly e 0 = 0 := by simpa using poly_smul e 0 0
    rw [hy 0 (Nat.zero_le _), h1]; simp [c', hc0]
  have hzlim : Tendsto z atTop (𝓝 (y 1)) := by
    have h1 : ∀ j ∈ Finset.range (N + 1), Tendsto (fun t : ℝ => ((Real.exp (((1 + m : ℝ) - j * (j + m)) * t) : ℝ) : ℂ) • y j) atTop
        (𝓝 (if j = 1 then y 1 else 0)) := by
      intro j _
      rcases Nat.lt_trichotomy j 1 with hj | hj | hj
      · have : j = 0 := by omega
        subst this; simp [hy0]
      · subst hj; simp
      · rw [if_neg hj.ne']
        have hneg : (1 + m : ℝ) - j * (j + m) < 0 := by
          have h2 : (2 : ℝ) ≤ j := by exact_mod_cast hj
          have h3 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
          nlinarith
        have h4 : Tendsto (fun t : ℝ => Real.exp (((1 + m : ℝ) - j * (j + m)) * t)) atTop (𝓝 0) :=
          Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg hneg)
        have h5 : Tendsto (fun t : ℝ => ((Real.exp (((1 + m : ℝ) - j * (j + m)) * t) : ℝ) : ℂ)) atTop (𝓝 ((0 : ℝ) : ℂ)) :=
          (Complex.continuous_ofReal.tendsto 0).comp h4
        simpa using h5.smul_const (y j)
    have h2 := tendsto_finset_sum (Finset.range (N + 1)) h1
    rw [Finset.sum_ite_eq' (Finset.range (N + 1)) 1, if_pos (Finset.mem_range.2 (by omega))] at h2
    exact h2.congr fun t => (hz t).symm
  have hcl : y 1 ∈ closure (ZeroFree e) := by
    refine isClosed_closure.mem_of_tendsto hzlim ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    have h1 := heat_closure e hN hδz ht
    refine map_mem_closure (f := fun x : Fin _ → ℂ => ((Real.exp ((1 + m) * t) : ℝ) : ℂ) • x) (by fun_prop) h1 ?_
    intro x hx q hq
    rw [poly_smul, smul_eval]
    exact mul_ne_zero (by exact_mod_cast (Real.exp_pos _).ne') (hx q hq)
  -- the linear part has a zero in the open ball
  obtain ⟨ζ, hζ, hζ0, hζne⟩ := exists_root (a := a 0 + δ) (b := a i1 + δ) hδr
  have hval : ∀ s : ℂ, eval (conePt (axis s)) (poly e (y 1)) = (1 + s ^ 2) ^ (N - 1) * ((a 0 + δ) * (1 - s ^ 2) + (a i1 + δ) * (2 * s)) := by
    intro s
    rw [hy 1 hN]
    simp only [c', if_true, map_mul, map_pow, map_add, eval_X, conePt_none, qq_axis, smul_eval, hlin, ℓ]
    have h1 : ∑ j : Fin (m + 2), conePt (axis s) (some j) * a j = (1 - s ^ 2) * a 0 + 2 * s * a i1 := by
      rw [Fin.sum_univ_succ, Finset.sum_eq_single 0]
      · rw [conePt_zero, qq_axis, conePt_succ]; simp only [axis, Pi.single_eq_same]; rfl
      · intro j _ hj; simp [axis, hj]
      · simp
    have h2 : conePt (axis (m := m) s) (some i1) = 2 * s := by simp only [i1, conePt_succ, axis, Pi.single_eq_same]
    rw [h1, h2, conePt_zero, qq_axis]; ring
  let K : (Fin (Module.finrank ℂ (homogeneousSubmodule (Idx m) ℂ N)) → ℂ) → ℂ → ℂ := fun x s => eval (conePt (axis (m := m) s)) (poly e x)
  have haxis : Continuous (axis (m := m)) := by
    refine continuous_pi fun i => ?_
    by_cases hi : i = 0
    · subst hi; exact continuous_id.congr fun s => by simp [axis]
    · exact (continuous_const (y := (0 : ℂ))).congr fun s => by simp [axis, hi]
  have hK : Continuous (Function.uncurry K) := continuous_ev e continuous_fst (haxis.comp continuous_snd)
  have hKd : ∀ x, Differentiable ℂ (K x) := by
    intro x
    have h1 : K x = fun s => eval ((0 : Fin (m + 1) → ℂ) + s • axis (m := m) 1) (pull (poly e x)) := by
      funext s; rw [eval_pull, zero_add]
      have : s • axis (m := m) 1 = axis s := by funext i; by_cases hi : i = 0 <;> simp [axis, hi]
      rw [this]
    rw [h1]; exact differentiable_eval_line _ _ _
  haveI : (𝓝[ZeroFree e] (y 1)).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hcl
  -- a point of the disc where the linear part is not zero
  obtain ⟨s₁, hs₁, hs₁ζ⟩ : ∃ s₁ : ℂ, ‖s₁‖ < 1 ∧ s₁ ≠ ζ := by
    by_cases h : ζ = 0
    · exact ⟨1 / 2, by norm_num, by rw [h]; norm_num⟩
    · exact ⟨0, by simp, Ne.symm h⟩
  have h1s : 1 + s₁ ^ 2 ≠ 0 := by
    intro h
    have h2 : s₁ ^ 2 = -1 := by linear_combination h
    have h3 := congrArg norm h2
    rw [norm_pow, norm_neg, norm_one] at h3
    nlinarith [norm_nonneg s₁]
  refine hurwitz_param (l := 𝓝[ZeroFree e] (y 1)) hK hKd nhdsWithin_le_nhds (Metric.isOpen_ball (x := (0 : ℂ)) (ε := 1))
    (convex_ball _ _).isPreconnected ?_ (z₁ := s₁) (by simpa using hs₁) ?_ ζ (by simpa using hζ) ?_
  · filter_upwards [self_mem_nhdsWithin] with x hx s hs
    exact hx _ (ball_axis (by simpa using hs)).cball
  · simp only [K]; rw [hval]
    exact mul_ne_zero (pow_ne_zero _ h1s) (hζne s₁ hs₁ hs₁ζ)
  · simp only [K]; rw [hval, hζ0, mul_zero]

/-- `grace` in every degree. -/
theorem grace' {F : MvPolynomial (Idx m) ℂ} {N : ℕ} (hF : F.IsHomogeneous N) (hzf : ∀ q, CBall q → eval (conePt q) F ≠ 0) :
    mean F ≠ 0 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · rw [← totalDegree_zero_iff_isHomogeneous, totalDegree_eq_zero_iff_eq_C] at hF
    have h1 := hzf (axis 0) (ball_axis (by simp)).cball
    rw [hF, eval_C] at h1
    rw [hF]; simpa [mean] using h1
  · exact grace hN hF hzf

end RH.RotorLeeYang
