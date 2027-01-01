import Vendor.Whole.Dec24.GravityLaw.FormFlow.Unique

/-!
# Smoothing the states of a form that depends on the time, with no eigenvectors

First file of the second half of Root II on the unfolded lattice. `Y` is a form that depends on the time (`FormFlow/Basic.lean`): the form `⟪u, M t v⟫` on `Q`, `j : Q → H`. For `Λ > 0` and `y` in `H` the vector `u = Y.sm Λ t y` of `Q` is the one with
`⟪v, M t u⟫ + Λ ⟪j v, j u⟫ = Λ ⟪j v, y⟫` for all `v`: the state `(1 + M/Λ)⁻¹ y`. So the form of `u` is given by the vector `Λ (y − u)` of `H`.

* `sm_eq`: this equation. **`sm_form`**: `form u ≤ form q` and `Λ ‖j q − j u‖² ≤ form q` for `y = j q`.
* `dsm`: `(M + Λ)⁻¹ (ε' B u)`. **`norm_dsm`**: `Λ ‖j (dsm)‖² ≤ |ε'| ⟪u, B u⟫/2`, if `0 ≤ B` and `|ε'| B ≤ 2 M`.
* **`hasDerivAt_sm`**: along a solution `q` of `i q' = r M q` the smoothed state is differentiable in the time, weakly in `Q`, with derivative `−i r Λ (q − u) − (M + Λ)⁻¹ (ε' B u)`, and it is Lipschitz in `Q`.
* **`hasDerivAt_quad`**: so for every bounded Hermitian form `K` on `Q` the number `⟪u, K u⟫` is differentiable, with derivative `2 Re ⟪u', K u⟫`.
* `solOn_of_dense`: an equation tested on a dense set of the form domain holds against all of it.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.FormFlow

open Set Filter RH.GravityLaw.ManyPoints

open scoped Topology InnerProductSpace NNReal

variable {Q H : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

namespace FSys

variable (Y : FSys Q H)

/-- The operator `j† j`. -/
def jj : Q →L[ℂ] Q := ContinuousLinearMap.adjoint Y.j.emb ∘L Y.j.emb

theorem inner_jj (u v : Q) : ⟪u, Y.jj v⟫_ℂ = ⟪Y.j.emb u, Y.j.emb v⟫_ℂ := by
  rw [jj, ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right]

/-- The operator of the form `M t + Λ`. -/
def NN (Λ t : ℝ) : Q →L[ℂ] Q := Y.M t + (Λ : ℂ) • Y.jj

theorem NN_apply (Λ t : ℝ) (v : Q) : Y.NN Λ t v = Y.M t v + (Λ : ℂ) • Y.jj v := rfl

theorem inner_NN (Λ t : ℝ) (u v : Q) : ⟪u, Y.NN Λ t v⟫_ℂ = ⟪u, Y.M t v⟫_ℂ + Λ * ⟪Y.j.emb u, Y.j.emb v⟫_ℂ := by
  rw [NN_apply, inner_add_right, inner_smul_right, inner_jj]

theorem NN_symm (Λ t : ℝ) (u v : Q) : ⟪Y.NN Λ t u, v⟫_ℂ = ⟪u, Y.NN Λ t v⟫_ℂ := by
  rw [← inner_conj_symm, inner_NN, map_add, map_mul, inner_conj_symm, inner_conj_symm, Complex.conj_ofReal, inner_NN, Y.M_symm]

theorem re_NN (Λ t : ℝ) (u : Q) : (⟪u, Y.NN Λ t u⟫_ℂ).re = (⟪u, Y.M t u⟫_ℂ).re + Λ * ‖Y.j.emb u‖ ^ 2 := by
  rw [inner_NN, Complex.add_re, inner_self_eq_norm_sq_to_K, Complex.re_ofReal_mul]
  norm_cast

theorem isUnit_NN {Λ : ℝ} (hΛ : 0 ≤ Λ) (t : ℝ) : IsUnit (Y.NN Λ t) := by
  refine ContinuousLinearMap.isUnit_of_forall_le_norm_inner_map _ (c := ⟨Y.μ t, (Y.pμ t).le⟩) (Y.pμ t) fun x => ?_
  have h1 := Y.coer' t x
  have h2 := Y.re_NN Λ t x
  have h3 : 0 ≤ Λ * ‖Y.j.emb x‖ ^ 2 := by positivity
  have h4 := Complex.abs_re_le_norm ⟪x, Y.NN Λ t x⟫_ℂ
  have h5 := le_abs_self (⟪x, Y.NN Λ t x⟫_ℂ).re
  rw [← Y.NN_symm] at h4 h5 h2
  show ‖x‖ ^ 2 * Y.μ t ≤ _
  linarith

/-- The inverse of `M t + Λ`. -/
def Ri (Λ t : ℝ) : Q →L[ℂ] Q := Ring.inverse (Y.NN Λ t)

theorem NN_Ri {Λ : ℝ} (hΛ : 0 ≤ Λ) (t : ℝ) (v : Q) : Y.NN Λ t (Y.Ri Λ t v) = v := by
  have := Ring.mul_inverse_cancel _ (Y.isUnit_NN hΛ t)
  exact congrArg (fun A : Q →L[ℂ] Q => A v) this

theorem Ri_NN {Λ : ℝ} (hΛ : 0 ≤ Λ) (t : ℝ) (v : Q) : Y.Ri Λ t (Y.NN Λ t v) = v := by
  have := Ring.inverse_mul_cancel _ (Y.isUnit_NN hΛ t)
  exact congrArg (fun A : Q →L[ℂ] Q => A v) this

theorem Ri_symm {Λ : ℝ} (hΛ : 0 ≤ Λ) (t : ℝ) (u v : Q) : ⟪Y.Ri Λ t u, v⟫_ℂ = ⟪u, Y.Ri Λ t v⟫_ℂ := by
  conv_lhs => rw [← Y.NN_Ri hΛ t v]
  rw [← Y.NN_symm, Y.NN_Ri hΛ]

/-- **The smoothed state** `(1 + M/Λ)⁻¹ y`. -/
def sm (Λ t : ℝ) (y : H) : Q := (Λ : ℂ) • Y.Ri Λ t (ContinuousLinearMap.adjoint Y.j.emb y)

theorem NN_sm {Λ : ℝ} (hΛ : 0 ≤ Λ) (t : ℝ) (y : H) : Y.NN Λ t (Y.sm Λ t y) = (Λ : ℂ) • ContinuousLinearMap.adjoint Y.j.emb y := by
  rw [sm, map_smul, Y.NN_Ri hΛ]

/-- **Its form is given by a vector of the state space.** -/
theorem sm_eq {Λ : ℝ} (hΛ : 0 ≤ Λ) (t : ℝ) (y : H) (v : Q) : ⟪v, Y.M t (Y.sm Λ t y)⟫_ℂ = Λ * ⟪Y.j.emb v, y - Y.j.emb (Y.sm Λ t y)⟫_ℂ := by
  have h := Y.inner_NN Λ t v (Y.sm Λ t y)
  rw [Y.NN_sm hΛ, inner_smul_right, ContinuousLinearMap.adjoint_inner_right] at h
  rw [inner_sub_right]
  linear_combination -h

/-- **Smoothing lowers the form, and it moves the state little.** -/
theorem sm_form {Λ : ℝ} (hΛ : 0 ≤ Λ) (t : ℝ) (q : Q) :
    (⟪Y.sm Λ t (Y.j.emb q), Y.M t (Y.sm Λ t (Y.j.emb q))⟫_ℂ).re + Λ * ‖Y.j.emb q - Y.j.emb (Y.sm Λ t (Y.j.emb q))‖ ^ 2 ≤ (⟪q, Y.M t q⟫_ℂ).re := by
  set u := Y.sm Λ t (Y.j.emb q)
  have h1 := Y.sm_eq hΛ t (Y.j.emb q) (q - u)
  have h2 : (⟪q - u, Y.M t (q - u)⟫_ℂ).re = (⟪q, Y.M t q⟫_ℂ).re - (⟪u, Y.M t u⟫_ℂ).re - 2 * (⟪q - u, Y.M t u⟫_ℂ).re := by
    have e : (⟪u, Y.M t q⟫_ℂ).re = (⟪q, Y.M t u⟫_ℂ).re := by rw [← Y.M_symm, ← inner_conj_symm, Complex.conj_re]
    simp only [map_sub, inner_sub_left, inner_sub_right, Complex.sub_re, e]
    ring
  have h3 : 0 ≤ (⟪q - u, Y.M t (q - u)⟫_ℂ).re := (mul_nonneg (Y.pμ t).le (by positivity)).trans (Y.coer' t (q - u))
  have h4 : (⟪q - u, Y.M t u⟫_ℂ).re = Λ * ‖Y.j.emb q - Y.j.emb u‖ ^ 2 := by
    rw [h1, map_sub, inner_self_eq_norm_sq_to_K, Complex.re_ofReal_mul]
    norm_cast
  have h5 : 0 ≤ Λ * ‖Y.j.emb q - Y.j.emb u‖ ^ 2 := by positivity
  linarith

/-- The smoothed state is no longer than the state. -/
theorem norm_sm_le {Λ : ℝ} (hΛ : 0 < Λ) (t : ℝ) (y : H) : ‖Y.j.emb (Y.sm Λ t y)‖ ≤ ‖y‖ := by
  set u := Y.sm Λ t y
  have h1 := congrArg Complex.re (Y.sm_eq hΛ.le t y u)
  have h3 : 0 ≤ (⟪u, Y.M t u⟫_ℂ).re := (mul_nonneg (Y.pμ t).le (by positivity)).trans (Y.coer' t u)
  rw [h1, Complex.re_ofReal_mul, inner_sub_right, Complex.sub_re, inner_self_eq_norm_sq_to_K] at h3
  have h4 : 0 ≤ (⟪Y.j.emb u, y⟫_ℂ).re - ‖Y.j.emb u‖ ^ 2 := by
    have := nonneg_of_mul_nonneg_right h3 hΛ
    norm_cast at this
  have h5 := (Complex.re_le_norm _).trans (norm_inner_le_norm (𝕜 := ℂ) (Y.j.emb u) y)
  rcases (norm_nonneg (Y.j.emb u)).eq_or_lt with h | h
  · rw [← h]; exact norm_nonneg _
  · nlinarith

/-- The term that comes from the change of the form in the time. -/
def dsm (Λ t : ℝ) (u : Q) : Q := Y.Ri Λ t ((Y.ε' t : ℂ) • Y.B u)

/-- **The change of the form in the time moves the smoothed state little**: if the form of `B` is nonnegative and `|ε'| ⟪v, B v⟫ ≤ 2 ⟪v, M v⟫`, then `Λ ‖j p‖² ≤ |ε'| ⟪u, B u⟫ / 2`. -/
theorem norm_dsm {Λ : ℝ} (hΛ : 0 ≤ Λ) (t : ℝ) (u : Q) (hB : ∀ v, 0 ≤ (⟪v, Y.B v⟫_ℂ).re) (hM : ∀ v, |Y.ε' t| * (⟪v, Y.B v⟫_ℂ).re ≤ 2 * (⟪v, Y.M t v⟫_ℂ).re) :
    Λ * ‖Y.j.emb (Y.dsm Λ t u)‖ ^ 2 ≤ |Y.ε' t| * (⟪u, Y.B u⟫_ℂ).re / 2 := by
  set p := Y.dsm Λ t u with hp
  have h1 : Y.NN Λ t p = (Y.ε' t : ℂ) • Y.B u := Y.NN_Ri hΛ t _
  have h2 := Y.re_NN Λ t p
  rw [h1, inner_smul_right, Complex.re_ofReal_mul] at h2
  -- the inequality of Cauchy and Schwarz for the form of `B`
  have h3 : |Y.ε' t| * |(⟪p, Y.B u⟫_ℂ).re| ≤ |Y.ε' t| * ((⟪p, Y.B p⟫_ℂ).re + (⟪u, Y.B u⟫_ℂ).re) / 2 := by
    have e : (⟪u, Y.B p⟫_ℂ).re = (⟪p, Y.B u⟫_ℂ).re := by rw [← Y.symB, ← inner_conj_symm, Complex.conj_re]
    have a := hB (p - u)
    have b := hB (p + u)
    simp only [map_sub, map_add, inner_sub_left, inner_sub_right, inner_add_left, inner_add_right, Complex.sub_re, Complex.add_re, e] at a b
    have c : |(⟪p, Y.B u⟫_ℂ).re| ≤ ((⟪p, Y.B p⟫_ℂ).re + (⟪u, Y.B u⟫_ℂ).re) / 2 := abs_le.2 ⟨by linarith, by linarith⟩
    have := mul_le_mul_of_nonneg_left c (abs_nonneg (Y.ε' t))
    linarith
  have h4 := hM p
  have h5 : Y.ε' t * (⟪p, Y.B u⟫_ℂ).re ≤ |Y.ε' t| * |(⟪p, Y.B u⟫_ℂ).re| := by rw [← abs_mul]; exact le_abs_self _
  linarith

/-! ## The time -/

/-- The inverse is differentiable in the time. -/
theorem hasDerivAt_Ri {Λ : ℝ} (hΛ : 0 ≤ Λ) (t : ℝ) : HasDerivAt (Y.Ri Λ) (-(Y.Ri Λ t * ((Y.ε' t : ℂ) • Y.B) * Y.Ri Λ t)) t := by
  have h1 : HasDerivAt (Y.NN Λ) ((Y.ε' t : ℂ) • Y.B) t := (Y.hasDerivAt_M t).add_const _
  obtain ⟨x, hx⟩ := Y.isUnit_NN hΛ t
  have h2 := hasFDerivAt_ringInverse (𝕜 := ℝ) x
  rw [hx] at h2
  have h3 := h2.comp_hasDerivAt t h1
  have e : ((x⁻¹ : (Q →L[ℂ] Q)ˣ) : Q →L[ℂ] Q) = Y.Ri Λ t := by rw [Ri, ← hx, Ring.inverse_unit]
  refine h3.congr_deriv ?_
  simp only [neg_apply, ContinuousLinearMap.mulLeftRight_apply, e]

/-- A function with values in the form domain that solves the equation on an open interval. -/
structure SolOn (q : ℝ → Q) (a b : ℝ) : Prop where
  bdd : ∃ C : ℝ, ∀ t ∈ Ioo a b, ‖q t‖ ≤ C
  weak : ∀ (φ : Q), ∀ t ∈ Ioo a b, HasDerivAt (fun τ => ⟪Y.j.emb φ, Y.j.emb (q τ)⟫_ℂ) (-Complex.I * (Y.r t : ℂ) * ⟪φ, Y.M t (q t)⟫_ℂ) t

variable {Y}

omit [CompleteSpace Q] in
/-- A function with bounded weak derivative is Lipschitz. -/
theorem lip_of_weak {p p' : ℝ → Q} {a b C : ℝ} (hC : ∀ t ∈ Ioo a b, ‖p' t‖ ≤ C) (h : ∀ φ, ∀ t ∈ Ioo a b, HasDerivAt (fun t => ⟪φ, p t⟫_ℂ) ⟪φ, p' t⟫_ℂ t) {t : ℝ} (ht : t ∈ Ioo a b) :
    (fun s => p s - p t) =O[𝓝 t] fun s => s - t := by
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC t ht)
  refine Asymptotics.IsBigO.of_bound C ?_
  filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
  set d := p s - p t with hd
  have h1 := (convex_Ioo a b).norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun t => ⟪d, p t⟫_ℂ) (C := ‖d‖ * C) (fun t ht => (h d t ht).hasDerivWithinAt)
    (fun t ht => (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hC t ht) (norm_nonneg _))) ht hs
  rw [← inner_sub_right, ← hd, inner_self_eq_norm_sq_to_K] at h1
  have h' : ‖d‖ ^ 2 ≤ ‖d‖ * C * ‖s - t‖ := by simpa using h1
  rcases (norm_nonneg d).eq_or_lt with h0 | h0
  · rw [← h0]; positivity
  · refine le_of_mul_le_mul_left ?_ h0
    linarith [sq ‖d‖]

/-- The derivative of the smoothed state. -/
def smd (Y : FSys Q H) (Λ t : ℝ) (q : Q) : Q := (-Complex.I * (Y.r t : ℂ) * Λ) • (q - Y.sm Λ t (Y.j.emb q)) - Y.dsm Λ t (Y.sm Λ t (Y.j.emb q))

/-- **The smoothed state along a solution is Lipschitz in the form domain and weakly differentiable.** -/
theorem SolOn.hasDerivAt_sm {q : ℝ → Q} {a b : ℝ} (hq : Y.SolOn q a b) {Λ : ℝ} (hΛ : 0 ≤ Λ) {t : ℝ} (ht : t ∈ Ioo a b) :
    (fun s => Y.sm Λ s (Y.j.emb (q s)) - Y.sm Λ t (Y.j.emb (q t))) =O[𝓝 t] (fun s => s - t) ∧
      ∀ φ, HasDerivAt (fun s => ⟪φ, Y.sm Λ s (Y.j.emb (q s))⟫_ℂ) ⟪φ, smd Y Λ t (q t)⟫_ℂ t := by
  obtain ⟨C, hC⟩ := hq.bdd
  -- `j† j q` is weakly differentiable in `Q`
  set p : ℝ → Q := fun s => Y.jj (q s) with hp
  set p' : ℝ → Q := fun s => (-Complex.I * (Y.r s : ℂ)) • Y.M s (q s) with hp'
  have w1 : ∀ φ, ∀ s ∈ Ioo a b, HasDerivAt (fun s => ⟪φ, p s⟫_ℂ) ⟪φ, p' s⟫_ℂ s := fun φ s hs => by
    have := hq.weak φ s hs
    simp only [hp, hp', inner_jj, inner_smul_right]
    exact this
  obtain ⟨a', b', ht', hsub⟩ : ∃ a' b', t ∈ Ioo a' b' ∧ Icc a' b' ⊆ Ioo a b := by
    refine ⟨(a + t) / 2, (t + b) / 2, ⟨by linarith [ht.1], by linarith [ht.2]⟩, fun s hs => ⟨by linarith [hs.1, ht.1], by linarith [hs.2, ht.2]⟩⟩
  obtain ⟨D, hD⟩ : ∃ D : ℝ, ∀ s ∈ Icc a' b', ‖(-Complex.I * (Y.r s : ℂ)) • Y.M s‖ ≤ D :=
    isCompact_Icc.exists_bound_of_continuousOn ((continuous_const.mul (Complex.continuous_ofReal.comp Y.cr)).smul Y.cM).continuousOn
  have hsub' : Ioo a' b' ⊆ Ioo a b := Ioo_subset_Icc_self.trans hsub
  have b1 : ∀ s ∈ Ioo a' b', ‖p' s‖ ≤ D * C := fun s hs => by
    have h1 := (((-Complex.I * (Y.r s : ℂ)) • Y.M s).le_opNorm (q s))
    exact h1.trans (mul_le_mul (hD s (Ioo_subset_Icc_self hs)) (hC s (hsub' hs)) (norm_nonneg _) ((norm_nonneg _).trans (hD s (Ioo_subset_Icc_self hs))))
  have l1 : (fun s => p s - p t) =O[𝓝 t] fun s => s - t := lip_of_weak b1 (fun φ s hs => w1 φ s (hsub' hs)) ht'
  have hR := Y.hasDerivAt_Ri hΛ t
  have e0 : ∀ s, Y.sm Λ s (Y.j.emb (q s)) = (Λ : ℂ) • Y.Ri Λ s (p s) := fun s => rfl
  have cR : (fun s => Y.Ri Λ s) =O[𝓝 t] fun _ => (1 : ℝ) := hR.continuousAt.isBigO_one ℝ
  constructor
  · simp only [e0, ← smul_sub]
    refine Asymptotics.IsBigO.const_smul_left ?_ _
    have e1 : ∀ s, Y.Ri Λ s (p s) - Y.Ri Λ t (p t) = Y.Ri Λ s (p s - p t) + (Y.Ri Λ s - Y.Ri Λ t) (p t) := fun s => by
      rw [map_sub, sub_apply]; abel
    simp only [e1]
    refine Asymptotics.IsBigO.add ?_ ?_
    · have h1 : (fun s => Y.Ri Λ s (p s - p t)) =O[𝓝 t] fun s => ‖Y.Ri Λ s‖ * ‖p s - p t‖ := Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun s => by
        rw [one_mul, Real.norm_of_nonneg (by positivity)]; exact ContinuousLinearMap.le_opNorm _ _)
      have h2 := cR.norm_left.mul l1.norm_left
      simpa using h1.trans h2
    · have h1 : (fun s => (Y.Ri Λ s - Y.Ri Λ t) (p t)) =O[𝓝 t] fun s => Y.Ri Λ s - Y.Ri Λ t := Asymptotics.IsBigO.of_bound ‖p t‖ (Eventually.of_forall fun s => by
        rw [mul_comm]; exact ContinuousLinearMap.le_opNorm _ _)
      exact h1.trans hR.isBigO_sub
  · intro φ
    -- `⟪φ, R p⟫ = ⟪R φ, p⟫`
    have hRφ : HasDerivAt (fun s => Y.Ri Λ s φ) ((-(Y.Ri Λ t * ((Y.ε' t : ℂ) • Y.B) * Y.Ri Λ t)) φ) t :=
      ((ContinuousLinearMap.apply ℂ Q φ).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t hR
    have h1 := Root.hasDerivAt_inner_weak hRφ (Uniq.continuousAt_of_lip l1) (w1 (Y.Ri Λ t φ) t ht)
    have h2 := h1.const_mul (Λ : ℂ)
    refine (h2.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)).congr_deriv ?_
    · simp only [e0, inner_smul_right, Y.Ri_symm hΛ]
    · have e2 : Y.Ri Λ t (Y.M t (q t)) = q t - Y.sm Λ t (Y.j.emb (q t)) := by
        have := Y.Ri_NN hΛ t (q t)
        rw [NN_apply, map_add, map_smul] at this
        rw [eq_sub_iff_add_eq]; exact this
      have e3 : ⟪(-(Y.Ri Λ t * ((Y.ε' t : ℂ) • Y.B) * Y.Ri Λ t)) φ, p t⟫_ℂ = -⟪φ, Y.Ri Λ t ((Y.ε' t : ℂ) • Y.B (Y.Ri Λ t (p t)))⟫_ℂ := by
        show ⟪-(Y.Ri Λ t ((Y.ε' t : ℂ) • Y.B (Y.Ri Λ t φ))), p t⟫_ℂ = _
        rw [inner_neg_left, Y.Ri_symm hΛ, inner_smul_left, Y.symB, ← Y.Ri_symm hΛ t φ, inner_smul_right, Complex.conj_ofReal]
      rw [e3, smd, inner_sub_right, inner_smul_right, ← e2, dsm, e0]
      rw [Y.Ri_symm hΛ t φ (Y.M t (q t))]
      simp only [inner_smul_right, map_smul]
      ring

/-- **A bounded Hermitian form along the smoothed state is differentiable.** -/
theorem SolOn.hasDerivAt_quad {q : ℝ → Q} {a b : ℝ} (hq : Y.SolOn q a b) {Λ : ℝ} (hΛ : 0 ≤ Λ) {t : ℝ} (ht : t ∈ Ioo a b) (K : Q →L[ℂ] Q) (hK : ∀ u v, ⟪K u, v⟫_ℂ = ⟪u, K v⟫_ℂ) :
    HasDerivAt (fun s => (⟪Y.sm Λ s (Y.j.emb (q s)), K (Y.sm Λ s (Y.j.emb (q s)))⟫_ℂ).re) (2 * (⟪smd Y Λ t (q t), K (Y.sm Λ t (Y.j.emb (q t)))⟫_ℂ).re) t := by
  obtain ⟨h1, h2⟩ := hq.hasDerivAt_sm hΛ ht
  set v : ℝ → Q := fun s => Y.sm Λ s (Y.j.emb (q s)) with hv
  have cv := Uniq.continuousAt_of_lip h1
  have h3 : HasDerivAt (fun s => ⟪v s, K (v t)⟫_ℂ) ⟪smd Y Λ t (q t), K (v t)⟫_ℂ t := by
    have h := (Complex.conjCLE.toContinuousLinearMap.hasFDerivAt).comp_hasDerivAt t (h2 (K (v t)))
    have e : ∀ x : Q, Complex.conjCLE.toContinuousLinearMap ⟪K (v t), x⟫_ℂ = ⟪x, K (v t)⟫_ℂ := fun x => inner_conj_symm _ _
    rw [e] at h
    exact h.congr_of_eventuallyEq (Eventually.of_forall fun s => (e (v s)).symm)
  have h4 : HasDerivAt (fun s => ⟪v t, K (v s)⟫_ℂ) ⟪K (v t), smd Y Λ t (q t)⟫_ℂ t :=
    (h2 (K (v t))).congr_of_eventuallyEq (Eventually.of_forall fun s => (hK _ _).symm)
  have h5 := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (Uniq.hasDerivAt_inner_lip h1 h3 (K.continuous.continuousAt.comp cv) h4)
  refine h5.congr_deriv ?_
  rw [Complex.reCLM_apply, Complex.add_re, ← inner_conj_symm (K (v t)), Complex.conj_re]
  show (⟪smd Y Λ t (q t), K (v t)⟫_ℂ).re + (⟪smd Y Λ t (q t), K (v t)⟫_ℂ).re = 2 * (⟪smd Y Λ t (q t), K (v t)⟫_ℂ).re
  ring

/-- **An equation tested on a dense set holds against the whole form domain.** -/
theorem solOn_of_dense {q : ℝ → Q} {a b C : ℝ} (hC : ∀ t ∈ Ioo a b, ‖q t‖ ≤ C) {ι : Type*} {e : ι → Q} (he : DenseRange e)
    (h : ∀ i, ∀ t ∈ Ioo a b, HasDerivAt (fun τ => ⟪Y.j.emb (e i), Y.j.emb (q τ)⟫_ℂ) (-Complex.I * (Y.r t : ℂ) * ⟪e i, Y.M t (q t)⟫_ℂ) t) : Y.SolOn q a b := by
  refine ⟨⟨C, hC⟩, fun φ t ht => ?_⟩
  obtain ⟨x, hx, hxφ⟩ := mem_closure_iff_seq_limit.1 (he φ)
  choose i hi using hx
  have hxe : Tendsto (fun n => e (i n)) atTop (𝓝 φ) := by simpa only [hi] using hxφ
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC t ht)
  obtain ⟨a', b', ht', hsub⟩ : ∃ a' b', t ∈ Ioo a' b' ∧ Icc a' b' ⊆ Ioo a b := by
    refine ⟨(a + t) / 2, (t + b) / 2, ⟨by linarith [ht.1], by linarith [ht.2]⟩, fun s hs => ⟨by linarith [hs.1, ht.1], by linarith [hs.2, ht.2]⟩⟩
  obtain ⟨D, hD⟩ : ∃ D : ℝ, ∀ s ∈ Icc a' b', ‖(-Complex.I * (Y.r s : ℂ)) • Y.M s‖ ≤ D :=
    isCompact_Icc.exists_bound_of_continuousOn ((continuous_const.mul (Complex.continuous_ofReal.comp Y.cr)).smul Y.cM).continuousOn
  have hsub' : Ioo a' b' ⊆ Ioo a b := Ioo_subset_Icc_self.trans hsub
  have hD0 : 0 ≤ D := (norm_nonneg _).trans (hD t (Ioo_subset_Icc_self ht'))
  refine hasDerivAt_of_tendstoUniformlyOn isOpen_Ioo (l := atTop) (f := fun n τ => ⟪Y.j.emb (e (i n)), Y.j.emb (q τ)⟫_ℂ)
    (f' := fun n τ => -Complex.I * (Y.r τ : ℂ) * ⟪e (i n), Y.M τ (q τ)⟫_ℂ) (g' := fun τ => -Complex.I * (Y.r τ : ℂ) * ⟪φ, Y.M τ (q τ)⟫_ℂ) ?_
    (Eventually.of_forall fun n s hs => h (i n) s (hsub' hs)) (fun s _ => ?_) ht'
  · rw [Metric.tendstoUniformlyOn_iff]
    intro δ hδ
    have h1 := (Metric.tendsto_atTop.1 hxe) (δ / (D * C + 1)) (by positivity)
    obtain ⟨n₀, hn₀⟩ := h1
    filter_upwards [eventually_ge_atTop n₀] with n hn s hs
    have h2 := hn₀ n hn
    rw [dist_eq_norm] at h2
    have e1 : ∀ z : Q, -Complex.I * (Y.r s : ℂ) * ⟪z, Y.M s (q s)⟫_ℂ = ⟪z, ((-Complex.I * (Y.r s : ℂ)) • Y.M s) (q s)⟫_ℂ := fun z => by
      rw [smul_apply, inner_smul_right]
    rw [e1, e1, dist_comm, dist_eq_norm, ← inner_sub_left]
    have h3 : ‖((-Complex.I * (Y.r s : ℂ)) • Y.M s) (q s)‖ ≤ D * C := (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul (hD s (Ioo_subset_Icc_self hs)) (hC s (hsub' hs)) (norm_nonneg _) hD0)
    have h4 := (norm_inner_le_norm (𝕜 := ℂ) (e (i n) - φ) (((-Complex.I * (Y.r s : ℂ)) • Y.M s) (q s))).trans (mul_le_mul_of_nonneg_left h3 (norm_nonneg _))
    rw [lt_div_iff₀ (by positivity)] at h2
    have : 0 ≤ ‖e (i n) - φ‖ := norm_nonneg _
    nlinarith
  · exact ((Y.j.emb.continuous.tendsto _).comp hxe).inner tendsto_const_nhds

end FSys

end RH.GravityLaw.FormFlow

#print axioms RH.GravityLaw.FormFlow.FSys.sm_form
#print axioms RH.GravityLaw.FormFlow.FSys.norm_dsm
#print axioms RH.GravityLaw.FormFlow.FSys.SolOn.hasDerivAt_sm
#print axioms RH.GravityLaw.FormFlow.FSys.SolOn.hasDerivAt_quad
#print axioms RH.GravityLaw.FormFlow.FSys.solOn_of_dense
