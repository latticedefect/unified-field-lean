import Vendor.Whole.Dec24.GravityLaw.FormFlow.Basic
import Vendor.Whole.Dec24.GravityLaw.Root.Galerkin
import Mathlib.Order.Filter.Ultrafilter.Basic

/-!
# Solutions in the energy class, without a basis of eigenvectors

`FSys.exists_sol`: for the data `Y : FSys Q H` there is, through every vector `q₀` of the form domain at every time `s`, a solution in the
energy class whose norm in `H` is never more than at the time `s`. Neither space is assumed separable.

* `Galer.J j S`: for a finite set `S` of vectors of `Q`, the projection of `H` onto the span of `j S`, read in `Q`. `emb_J`: `j (J x)` is the
  projection `P x`. `J_emb`: `J (j φ) = φ` for `φ` in the span of `S`.
* `Galer.A Y S t`: the bounded skew-adjoint operator `−i r(t) J† (1 + ε(t) B) J`. `Galer.stay`: a solution of `u' = A(t) u` through `j q₀`, `q₀` in the
  span of `S`, stays in the span of `j S`.
* `Galer.energy`: then `‖J u(t)‖ ≤ C ‖q₀‖` on `[−T, T]`, with `C` independent of `S`. `Galer.holder`: `‖u(t) − u(t')‖² ≤ L |t − t'|`, with `L`
  independent of `S`.
* `Galer.exists_approx`: the finite solutions as one family with the index `(S, n)`, `S` a finite set of vectors and `[−n, n]` the interval of time.
* `Galer.exists_weak_lim`: a bounded family of vectors of a Hilbert space has a weak limit along an ultrafilter.
* `Galer.equicont`: against a fixed vector of `Q` the finite solutions are continuous at each time, uniformly in the index.
* `Galer.weak_eq`: the equation passes to the weak limit.

The equation `Solves`, the existence of its solutions and the invariance of the norm are those of `Root/SkewOde.lean`; the energy and the modulus of
continuity follow `Root/Galerkin.lean`, whose data have a basis of eigenvectors. There the limit is a limit in norm; here it is a weak limit.

What is not here: that the solution is unique, that its norm in `H` is constant, and the unitary operators (`FSys.Unique`, `FSys.HasFlow`).

On the proof path: the existence half of the evolution for forms without a lowest state, such as that of the unfolded lattice.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.GravityLaw.FormFlow

open Set Filter RH.GravityLaw.ManyPoints RH.GravityLaw.Root

open scoped Topology InnerProductSpace

variable {Q H : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q] [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H]

namespace Galer

/-! ## 1. The finite pieces -/

section pieces

variable (j : FormEmb Q H) (S : Finset Q)

/-- The span of a finite set of vectors of the form domain. -/
abbrev W (S : Finset Q) : Submodule ℂ Q := Submodule.span ℂ (S : Set Q)

/-- Its image in the state space. -/
abbrev F : Submodule ℂ H := (W S).map (j.emb : Q →ₗ[ℂ] H)

/-- The projection of `H` onto the finite piece. -/
def P : H →L[ℂ] H := (F j S).starProjection

/-- The projection of `H` onto the finite piece, read in the form domain. -/
def J : H →L[ℂ] Q :=
  (W S).subtypeL ∘L (LinearMap.toContinuousLinearMap
    ((Submodule.equivMapOfInjective (j.emb : Q →ₗ[ℂ] H) j.inj (W S)).symm : F j S →ₗ[ℂ] W S)) ∘L (F j S).orthogonalProjectionOnto

theorem J_mem (x : H) : J j S x ∈ W S := Subtype.property _

theorem emb_J (x : H) : j.emb (J j S x) = P j S x := by
  have h := (Submodule.equivMapOfInjective (j.emb : Q →ₗ[ℂ] H) j.inj (W S)).apply_symm_apply ((F j S).orthogonalProjectionOnto x)
  exact congrArg Subtype.val h

variable {S} in
theorem J_emb {φ : Q} (hφ : φ ∈ W S) : J j S (j.emb φ) = φ := by
  refine j.inj ?_
  rw [emb_J]
  exact Submodule.starProjection_eq_self_iff.2 (Submodule.mem_map_of_mem hφ)

theorem J_P (x : H) : J j S (P j S x) = J j S x := by rw [← emb_J, J_emb j (J_mem j S x)]

theorem P_symm (x y : H) : ⟪P j S x, y⟫_ℂ = ⟪x, P j S y⟫_ℂ := Submodule.inner_starProjection_left_eq_right _ x y

end pieces

/-! ## 2. The finite equations -/

section finite

variable (Y : FSys Q H) (S : Finset Q)

/-- The bounded operator `J† (1 + ε(t) B) J` of a finite piece. -/
def G (t : ℝ) : H →L[ℂ] H := ContinuousLinearMap.adjoint (J Y.j S) ∘L Y.M t ∘L J Y.j S

theorem inner_G (t : ℝ) (x y : H) : ⟪x, G Y S t y⟫_ℂ = ⟪J Y.j S x, Y.M t (J Y.j S y)⟫_ℂ := by
  rw [G, ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.comp_apply]

theorem P_G (t : ℝ) (x : H) : P Y.j S (G Y S t x) = G Y S t x := by
  refine ext_inner_left ℂ fun y => ?_
  rw [← P_symm, inner_G, inner_G, J_P]

/-- The generator `−i r(t) J† (1 + ε(t) B) J` of the finite equation. -/
def A (t : ℝ) : H →L[ℂ] H := (-Complex.I * (Y.r t : ℂ)) • G Y S t

theorem A_apply (t : ℝ) (x : H) : A Y S t x = (-Complex.I * (Y.r t : ℂ)) • G Y S t x := rfl

theorem cA : Continuous (A Y S) := by
  have h1 : Continuous (G Y S) := continuous_const.clm_comp (Y.cM.clm_comp continuous_const)
  exact (continuous_const.mul (Complex.continuous_ofReal.comp Y.cr)).smul h1

theorem skew (t : ℝ) (x : H) : (⟪x, A Y S t x⟫_ℂ).re = 0 := by
  rw [A_apply, inner_smul_right, inner_G]
  simp only [Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
    Complex.ofReal_im, Y.im_form t]
  ring

end finite

section solution

variable {Y : FSys Q H} {S : Finset Q} {T : ℝ} {u : ℝ → H} (hu : Solves (A Y S) T u)
include hu

/-- **A solution through a vector of the finite piece stays in it.** -/
theorem stay {s t : ℝ} (hs : s ∈ Icc (-T) T) (ht : t ∈ Icc (-T) T) {q : Q} (hq : q ∈ W S) (h0 : u s = Y.j.emb q) :
    Y.j.emb (J Y.j S (u t)) = u t := by
  have h1 : ‖u t - P Y.j S (u t)‖ = ‖u s - P Y.j S (u s)‖ := by
    refine norm_eq_of_skew (u := fun t => u t - P Y.j S (u t)) (u' := fun _ => 0) (fun t ht => ?_) (fun t _ => by simp) hs ht
    have h2 : HasDerivWithinAt (fun t => P Y.j S (u t)) (P Y.j S (A Y S t (u t))) (Icc (-T) T) t :=
      ((P Y.j S).restrictScalars ℝ).hasFDerivAt.comp_hasDerivWithinAt t (hu t ht)
    refine ((hu t ht).sub h2).congr_deriv ?_
    rw [A_apply, map_smul, P_G, sub_self]
  have h3 : P Y.j S (u s) = u s := by rw [h0, ← emb_J, J_emb _ hq]
  rw [h3, sub_self, norm_zero, norm_eq_zero, sub_eq_zero] at h1
  rw [emb_J, ← h1]

/-- The finite equation against a vector of the finite piece. -/
theorem eqn {t : ℝ} (ht : t ∈ Icc (-T) T) {φ : Q} (hφ : φ ∈ W S) : HasDerivWithinAt (fun t => ⟪Y.j.emb φ, u t⟫_ℂ)
    (-Complex.I * (Y.r t : ℂ) * ⟪φ, Y.M t (J Y.j S (u t))⟫_ℂ) (Icc (-T) T) t := by
  have h := (hasDerivWithinAt_const t (Icc (-T) T) (Y.j.emb φ)).inner ℂ (hu t ht)
  rwa [inner_zero_left, add_zero, A_apply, inner_smul_right, inner_G, J_emb _ hφ] at h

/-- The energy changes only through the coupling. -/
theorem energy_deriv {t : ℝ} (ht : t ∈ Icc (-T) T) : HasDerivWithinAt (fun t => (⟪J Y.j S (u t), Y.M t (J Y.j S (u t))⟫_ℂ).re)
    (Y.ε' t * (⟪J Y.j S (u t), Y.B (J Y.j S (u t))⟫_ℂ).re) (Icc (-T) T) t := by
  have hw : HasDerivWithinAt (fun t => J Y.j S (u t)) (J Y.j S (A Y S t (u t))) (Icc (-T) T) t :=
    ((J Y.j S).restrictScalars ℝ).hasFDerivAt.comp_hasDerivWithinAt t (hu t ht)
  have hBw : HasDerivWithinAt (fun t => Y.B (J Y.j S (u t))) (Y.B (J Y.j S (A Y S t (u t)))) (Icc (-T) T) t :=
    (Y.B.restrictScalars ℝ).hasFDerivAt.comp_hasDerivWithinAt t hw
  have e : (fun t => (⟪J Y.j S (u t), Y.M t (J Y.j S (u t))⟫_ℂ).re) = fun t =>
      (⟪J Y.j S (u t), J Y.j S (u t)⟫_ℂ).re + Y.ε t * (⟪J Y.j S (u t), Y.B (J Y.j S (u t))⟫_ℂ).re := funext fun t => by
    rw [Y.inner_M, Complex.add_re, Complex.re_ofReal_mul]
  have h1 := Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt t (hw.inner ℂ hw)
  have h2 := Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt t (hw.inner ℂ hBw)
  have h3 := h1.add ((Y.dε t).hasDerivWithinAt.mul h2)
  rw [e]
  refine h3.congr_deriv ?_
  set q := J Y.j S (u t)
  set q' := J Y.j S (A Y S t (u t)) with hq'
  -- `Re ⟪q', M q⟫ = 0`
  have k1 : (⟪q', Y.M t q⟫_ℂ).re = 0 := by
    have h4 : ⟪q', Y.M t q⟫_ℂ = ⟪A Y S t (u t), G Y S t (u t)⟫_ℂ := (inner_G Y S t _ _).symm
    have h5 : (⟪G Y S t (u t), G Y S t (u t)⟫_ℂ).im = 0 := inner_self_im (𝕜 := ℂ) _
    rw [h4, A_apply, inner_smul_left]
    simp only [map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal, Complex.mul_re, Complex.mul_im,
      Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, h5]
    ring
  have k2 : (⟪q, q'⟫_ℂ).re = (⟪q', q⟫_ℂ).re := by rw [← inner_conj_symm, Complex.conj_re]
  have k3 : (⟪q, Y.B q'⟫_ℂ).re = (⟪q', Y.B q⟫_ℂ).re := by rw [← Y.symB, ← inner_conj_symm, Complex.conj_re]
  rw [Y.inner_M, Complex.add_re, Complex.re_ofReal_mul] at k1
  show (⟪q, q'⟫_ℂ + ⟪q', q⟫_ℂ).re + (Y.ε' t * (⟪q, Y.B q⟫_ℂ).re + Y.ε t * (⟪q, Y.B q'⟫_ℂ + ⟪q', Y.B q⟫_ℂ).re) = _
  rw [Complex.add_re, Complex.add_re, k2, k3]
  linear_combination 2 * k1

end solution

/-- A function whose velocity is at most `K` times its value grows at most by the factor `e^(2KT)` on `[−T, T]`, in both directions of time. -/
theorem growth {E E' : ℝ → ℝ} {K T : ℝ} (hK : 0 ≤ K) (hE : ∀ t, 0 ≤ E t) (hdE : ∀ t ∈ Icc (-T) T, HasDerivWithinAt E (E' t) (Icc (-T) T) t)
    (hbd : ∀ t ∈ Icc (-T) T, |E' t| ≤ K * E t) {s t : ℝ} (hs : s ∈ Icc (-T) T) (ht : t ∈ Icc (-T) T) :
    E t ≤ Real.exp (K * (2 * T)) * E s := by
  have hexp : ∀ κ t : ℝ, HasDerivAt (fun t => Real.exp (κ * t)) (Real.exp (κ * t) * κ) t := fun κ t =>
    (((hasDerivAt_id t).const_mul κ).exp).congr_deriv (by simp)
  have hEs := hE s
  have hint : interior (Icc (-T) T) ⊆ Icc (-T) T := interior_subset
  have hD : ∀ κ, ∀ t ∈ Icc (-T) T, HasDerivWithinAt (fun t => Real.exp (κ * t) * E t)
      (Real.exp (κ * t) * κ * E t + Real.exp (κ * t) * E' t) (Icc (-T) T) t :=
    fun κ t ht => (hexp κ t).hasDerivWithinAt.mul (hdE t ht)
  rcases le_total s t with hst | hst
  · have h1 : AntitoneOn (fun t => Real.exp (-K * t) * E t) (Icc (-T) T) :=
      antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _) (fun t ht => (hD _ t ht).continuousWithinAt)
        (fun t ht => (hD _ t (hint ht)).mono hint) fun t ht => by
          have := (abs_le.1 (hbd t (hint ht))).2
          have h2 := Real.exp_pos (-K * t)
          nlinarith
    have h2 := h1 hs ht hst
    beta_reduce at h2
    calc E t = Real.exp (K * t) * (Real.exp (-K * t) * E t) := by
          rw [← mul_assoc, ← Real.exp_add]; simp
      _ ≤ Real.exp (K * t) * (Real.exp (-K * s) * E s) := by gcongr
      _ = Real.exp (K * (t - s)) * E s := by rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
      _ ≤ _ := by gcongr; linarith [ht.2, hs.1]
  · have h1 : MonotoneOn (fun t => Real.exp (K * t) * E t) (Icc (-T) T) :=
      monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _) (fun t ht => (hD _ t ht).continuousWithinAt)
        (fun t ht => (hD _ t (hint ht)).mono hint) fun t ht => by
          have := (abs_le.1 (hbd t (hint ht))).1
          have h2 := Real.exp_pos (K * t)
          nlinarith
    have h2 := h1 ht hs hst
    beta_reduce at h2
    calc E t = Real.exp (-K * t) * (Real.exp (K * t) * E t) := by
          rw [← mul_assoc, ← Real.exp_add]; simp
      _ ≤ Real.exp (-K * t) * (Real.exp (K * s) * E s) := by gcongr
      _ = Real.exp (K * (s - t)) * E s := by rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
      _ ≤ _ := by gcongr; linarith [hs.2, ht.1]

variable (Y : FSys Q H)

/-- **The bound of the energy**, uniform in the finite piece. -/
theorem energy (T : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (S : Finset Q) (T' : ℝ) (u : ℝ → H) (s : ℝ) (q : Q), T ≤ T' → Solves (A Y S) T' u →
    s ∈ Icc (-T) T → q ∈ W S → u s = Y.j.emb q → ∀ t ∈ Icc (-T) T, ‖J Y.j S (u t)‖ ≤ C * ‖q‖ := by
  obtain ⟨c, hc0, hc⟩ := exists_bound_Icc Y.cε' T
  obtain ⟨m, hm0, hm⟩ := exists_bound_Icc Y.cM T
  obtain ⟨k, hk0, hk⟩ := exists_bound_Icc (Y.cμ.inv₀ fun t => (Y.pμ t).ne') T
  set K := c * (‖Y.B‖ * k) with hK
  have hK0 : 0 ≤ K := by positivity
  refine ⟨√(k * (Real.exp (K * (2 * T)) * m)), Real.sqrt_nonneg _, fun S T' u s q hT hu hs hq h0 t ht => ?_⟩
  have hsub : Icc (-T) T ⊆ Icc (-T') T' := Icc_subset_Icc (neg_le_neg hT) hT
  set E : ℝ → ℝ := fun t => (⟪J Y.j S (u t), Y.M t (J Y.j S (u t))⟫_ℂ).re with hE
  have hE0 : ∀ t, 0 ≤ E t := fun t => (mul_nonneg (Y.pμ t).le (sq_nonneg _)).trans (Y.coer' t _)
  have hEw : ∀ t ∈ Icc (-T) T, ‖J Y.j S (u t)‖ ^ 2 ≤ k * E t := fun t ht => by
    have h1 : (Y.μ t)⁻¹ ≤ k := (Real.le_norm_self _).trans (hk t ht)
    calc ‖J Y.j S (u t)‖ ^ 2 = (Y.μ t)⁻¹ * (Y.μ t * ‖J Y.j S (u t)‖ ^ 2) := by
          rw [← mul_assoc, inv_mul_cancel₀ (Y.pμ t).ne', one_mul]
      _ ≤ (Y.μ t)⁻¹ * E t := mul_le_mul_of_nonneg_left (Y.coer' t _) (inv_nonneg.2 (Y.pμ t).le)
      _ ≤ _ := mul_le_mul_of_nonneg_right h1 (hE0 t)
  have hbd : ∀ t ∈ Icc (-T) T, |Y.ε' t * (⟪J Y.j S (u t), Y.B (J Y.j S (u t))⟫_ℂ).re| ≤ K * E t := fun t ht => by
    rw [abs_mul, hK, mul_assoc]
    refine mul_le_mul (hc t ht) ?_ (abs_nonneg _) hc0
    calc _ ≤ ‖⟪J Y.j S (u t), Y.B (J Y.j S (u t))⟫_ℂ‖ := Complex.abs_re_le_norm _
      _ ≤ ‖J Y.j S (u t)‖ * (‖Y.B‖ * ‖J Y.j S (u t)‖) :=
          (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (Y.B.le_opNorm _) (norm_nonneg _))
      _ = ‖Y.B‖ * ‖J Y.j S (u t)‖ ^ 2 := by ring
      _ ≤ ‖Y.B‖ * (k * E t) := mul_le_mul_of_nonneg_left (hEw t ht) (norm_nonneg _)
      _ = _ := by ring
  have key : E t ≤ Real.exp (K * (2 * T)) * E s :=
    growth hK0 hE0 (fun t ht => (energy_deriv hu (hsub ht)).mono hsub) hbd hs ht
  have hEs : E s ≤ m * ‖q‖ ^ 2 := by
    calc E s ≤ ‖⟪J Y.j S (u s), Y.M s (J Y.j S (u s))⟫_ℂ‖ := Complex.re_le_norm _
      _ ≤ ‖J Y.j S (u s)‖ * (m * ‖J Y.j S (u s)‖) := (norm_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_left (((Y.M s).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hm s hs) (norm_nonneg _))) (norm_nonneg _))
      _ = m * ‖q‖ ^ 2 := by rw [h0, J_emb _ hq]; ring
  rw [← Real.sqrt_sq (norm_nonneg q), ← Real.sqrt_mul (by positivity)]
  refine Real.le_sqrt_of_sq_le ((hEw t ht).trans ?_)
  calc k * E t ≤ k * (Real.exp (K * (2 * T)) * (m * ‖q‖ ^ 2)) := by gcongr; exact key.trans (by gcongr)
    _ = _ := by ring

/-- **The modulus of continuity**, uniform in the finite piece. -/
theorem holder (T : ℝ) (q : Q) : ∃ L : ℝ, 0 ≤ L ∧ ∀ (S : Finset Q) (T' : ℝ) (u : ℝ → H) (s : ℝ), T ≤ T' → Solves (A Y S) T' u →
    s ∈ Icc (-T) T → q ∈ W S → u s = Y.j.emb q → ∀ t ∈ Icc (-T) T, ∀ t' ∈ Icc (-T) T, ‖u t - u t'‖ ^ 2 ≤ L * |t - t'| := by
  obtain ⟨C, hC0, hC⟩ := energy Y T
  obtain ⟨m, hm0, hm⟩ := exists_bound_Icc Y.cM T
  obtain ⟨ρ, hρ0, hρ⟩ := exists_bound_Icc Y.cr T
  set L := ρ * (C * ‖q‖ * (m * (C * ‖q‖))) with hL
  have hL0 : 0 ≤ L := by positivity
  refine ⟨2 * L, by positivity, fun S T' u s hT hu hs hq h0 t ht t' ht' => ?_⟩
  have hsub : Icc (-T) T ⊆ Icc (-T') T' := Icc_subset_Icc (neg_le_neg hT) hT
  have hw := hC S T' u s q hT hu hs hq h0
  have hn : ‖u t‖ = ‖u t'‖ := hu.norm_eq (skew Y S) (hsub ht') (hsub ht)
  have hd : ∀ x ∈ Icc (-T) T, HasDerivWithinAt (fun x => ⟪u t', u x⟫_ℂ) (⟪u t', A Y S x (u x)⟫_ℂ) (Icc (-T) T) x := fun x hx => by
    have := (hasDerivWithinAt_const x (Icc (-T') T') (u t')).inner ℂ (hu x (hsub hx))
    rw [inner_zero_left, add_zero] at this
    exact this.mono hsub
  have hb : ∀ x ∈ Icc (-T) T, ‖⟪u t', A Y S x (u x)⟫_ℂ‖ ≤ L := fun x hx => by
    rw [A_apply, inner_smul_right, inner_G, norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real]
    refine mul_le_mul (hρ x hx) ?_ (norm_nonneg _) hρ0
    refine (norm_inner_le_norm _ _).trans (mul_le_mul (hw t' ht') ?_ (norm_nonneg _) (by positivity))
    exact ((Y.M x).le_opNorm _).trans (mul_le_mul (hm x hx) (hw x hx) (norm_nonneg _) hm0)
  have h1 := (convex_Icc (-T) T).norm_image_sub_le_of_norm_hasDerivWithin_le hd hb ht' ht
  have h2 : ‖u t - u t'‖ ^ 2 = -2 * (⟪u t', u t⟫_ℂ - ⟪u t', u t'⟫_ℂ).re := by
    have e : (⟪u t', u t'⟫_ℂ).re = ‖u t'‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) _
    have e2 : ‖u t - u t'‖ ^ 2 = ‖u t‖ ^ 2 - 2 * (⟪u t, u t'⟫_ℂ).re + ‖u t'‖ ^ 2 := @norm_sub_sq ℂ _ _ _ _ _ _
    rw [e2, Complex.sub_re, e, hn, ← inner_conj_symm (u t), Complex.conj_re]
    ring
  rw [h2]
  have h3 := (Complex.abs_re_le_norm _).trans h1
  rw [Real.norm_eq_abs] at h3
  have h4 := (abs_le.1 h3).1
  linarith

/-! ## 3. The finite solutions as one family -/

/-- **The finite solutions through `q₀` at the time `s`**, with the index `(S, n)`: `S` a finite set of vectors of the form domain, `[−n, n]` the interval
of time. From some index on they are bounded in `Q` and have one modulus of continuity in `H` on `[−T, T]`, and solve the equation against `φ`. -/
theorem exists_approx (s : ℝ) (q₀ : Q) : ∃ p : Finset Q × ℕ → ℝ → Q,
    (∀ T, ∃ C L : ℝ, 0 ≤ C ∧ 0 ≤ L ∧ ∀ᶠ i in atTop, (∀ t ∈ Icc (-T) T, ‖p i t‖ ≤ C) ∧
      ∀ t ∈ Icc (-T) T, ∀ t' ∈ Icc (-T) T, ‖Y.j.emb (p i t) - Y.j.emb (p i t')‖ ^ 2 ≤ L * |t - t'|) ∧
    (∀ᶠ i in atTop, p i s = q₀) ∧ (∀ t, ∀ᶠ i in atTop, ‖Y.j.emb (p i t)‖ ≤ ‖Y.j.emb q₀‖) ∧
    ∀ (T : ℝ) (φ : Q), ∀ᶠ i in atTop, ∀ t ∈ Icc (-T) T, HasDerivWithinAt (fun τ => ⟪Y.j.emb φ, Y.j.emb (p i τ)⟫_ℂ)
      (-Complex.I * (Y.r t : ℂ) * ⟪φ, Y.M t (p i t)⟫_ℂ) (Icc (-T) T) t := by
  have h : ∀ i : Finset Q × ℕ, ∃ u : ℝ → H, s ∈ Icc (-(i.2 : ℝ)) i.2 → u s = Y.j.emb q₀ ∧ Solves (A Y i.1) i.2 u := fun i => by
    by_cases hi : s ∈ Icc (-(i.2 : ℝ)) i.2
    · obtain ⟨u, hu⟩ := exists_solves (cA Y i.1) (skew Y i.1) hi (Y.j.emb q₀)
      exact ⟨u, fun _ => hu⟩
    · exact ⟨0, fun h => absurd h hi⟩
  choose u hu using h
  have ev : ∀ (T : ℝ) (φ : Q), ∀ᶠ i : Finset Q × ℕ in atTop, T ≤ i.2 ∧ φ ∈ W i.1 := fun T φ => by
    filter_upwards [eventually_ge_atTop (({φ} : Finset Q), ⌈T⌉₊)] with i hi
    exact ⟨Nat.ceil_le.1 hi.2, Submodule.subset_span (hi.1 (Finset.mem_singleton_self φ))⟩
  refine ⟨fun i t => J Y.j i.1 (u i t), fun T => ?_, ?_, fun t => ?_, fun T φ => ?_⟩
  · set R := max |s| T
    have hs : s ∈ Icc (-R) R := abs_le.1 (le_max_left _ _)
    have hsub : Icc (-T) T ⊆ Icc (-R) R := Icc_subset_Icc (neg_le_neg (le_max_right _ _)) (le_max_right _ _)
    obtain ⟨C, hC0, hC⟩ := energy Y R
    obtain ⟨L, hL0, hL⟩ := holder Y R q₀
    refine ⟨C * ‖q₀‖, L, by positivity, hL0, ?_⟩
    filter_upwards [ev R q₀] with i hi
    have hsub' : Icc (-R) R ⊆ Icc (-(i.2 : ℝ)) i.2 := Icc_subset_Icc (neg_le_neg hi.1) hi.1
    obtain ⟨h0, h1⟩ := hu i (hsub' hs)
    refine ⟨fun t ht => hC i.1 _ _ s q₀ hi.1 h1 hs hi.2 h0 t (hsub ht), fun t ht t' ht' => ?_⟩
    rw [stay h1 (hsub' hs) (hsub' (hsub ht)) hi.2 h0, stay h1 (hsub' hs) (hsub' (hsub ht')) hi.2 h0]
    exact hL i.1 _ _ s hi.1 h1 hs hi.2 h0 t (hsub ht) t' (hsub ht')
  · filter_upwards [ev |s| q₀] with i hi
    rw [(hu i (abs_le.1 hi.1)).1, J_emb _ hi.2]
  · filter_upwards [ev (max |s| |t|) q₀] with i hi
    have hs : s ∈ Icc (-(i.2 : ℝ)) i.2 := abs_le.1 ((le_max_left _ _).trans hi.1)
    have ht : t ∈ Icc (-(i.2 : ℝ)) i.2 := abs_le.1 ((le_max_right _ _).trans hi.1)
    obtain ⟨h0, h1⟩ := hu i hs
    rw [stay h1 hs ht hi.2 h0, h1.norm_eq (skew Y i.1) hs ht, h0]
  · filter_upwards [ev (max |s| T) q₀, ev T φ] with i hi hφ t ht
    have hs : s ∈ Icc (-(i.2 : ℝ)) i.2 := abs_le.1 ((le_max_left _ _).trans hi.1)
    have hsub : Icc (-T) T ⊆ Icc (-(i.2 : ℝ)) i.2 := Icc_subset_Icc (neg_le_neg hφ.1) hφ.1
    obtain ⟨h0, h1⟩ := hu i hs
    refine ((eqn h1 (hsub ht) hφ.2).mono hsub).congr (fun τ hτ => ?_) ?_
    · rw [stay h1 hs (hsub hτ) hi.2 h0]
    · rw [stay h1 hs (hsub ht) hi.2 h0]

/-! ## 4. Weak limits along an ultrafilter -/

section weak

variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- A weak limit of vectors of norm at most `C` has norm at most `C`. -/
theorem norm_le_of_weak {l : Filter ι} [l.NeBot] {x : ι → E} {y : E} {C : ℝ} (h : Tendsto (fun i => ⟪y, x i⟫_ℂ) l (𝓝 ⟪y, y⟫_ℂ))
    (hC : ∀ᶠ i in l, ‖x i‖ ≤ C) : ‖y‖ ≤ C := by
  have hC0 : 0 ≤ C := by
    obtain ⟨i, hi⟩ := hC.exists
    exact (norm_nonneg _).trans hi
  have h1 : ‖⟪y, y⟫_ℂ‖ ≤ ‖y‖ * C := le_of_tendsto h.norm (by
    filter_upwards [hC] with i hi using (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hi (norm_nonneg _)))
  have h2 : ‖⟪y, y⟫_ℂ‖ = ‖y‖ * ‖y‖ := by rw [inner_self_eq_norm_sq_to_K]; simp [sq]
  rw [h2] at h1
  rcases (norm_nonneg y).eq_or_lt with h3 | h3
  · rw [← h3]; exact hC0
  · exact le_of_mul_le_mul_left h1 h3

/-- **A bounded family of vectors of a Hilbert space has a weak limit along an ultrafilter.** -/
theorem exists_weak_lim [CompleteSpace E] (U : Ultrafilter ι) {x : ι → E} {C : ℝ} (hC : ∀ᶠ i in (U : Filter ι), ‖x i‖ ≤ C) :
    ∃ y : E, ∀ φ, Tendsto (fun i => ⟪φ, x i⟫_ℂ) U (𝓝 ⟪φ, y⟫_ℂ) := by
  have h : ∀ φ : E, ∃ z : ℂ, ‖z‖ ≤ C * ‖φ‖ ∧ Tendsto (fun i => ⟪x i, φ⟫_ℂ) U (𝓝 z) := fun φ => by
    obtain ⟨z, hz, hl⟩ := (isCompact_closedBall (0 : ℂ) (C * ‖φ‖)).ultrafilter_le_nhds (U.map fun i => ⟪x i, φ⟫_ℂ) (le_principal_iff.2 (by
      change ∀ᶠ i in (U : Filter ι), ⟪x i, φ⟫_ℂ ∈ Metric.closedBall (0 : ℂ) (C * ‖φ‖)
      filter_upwards [hC] with i hi
      rw [mem_closedBall_zero_iff]
      exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hi (norm_nonneg _))))
    exact ⟨z, mem_closedBall_zero_iff.1 hz, hl⟩
  choose z hz hl using h
  let ℓ : E →ₗ[ℂ] ℂ :=
    { toFun := z
      map_add' := fun a b => tendsto_nhds_unique (hl (a + b)) (((hl a).add (hl b)).congr fun i => (inner_add_right _ _ _).symm)
      map_smul' := fun c a => tendsto_nhds_unique (hl (c • a)) (((hl a).const_mul c).congr fun i => (inner_smul_right _ _ _).symm) }
  refine ⟨(InnerProductSpace.toDual ℂ E).symm (ℓ.mkContinuous C hz), fun φ => ?_⟩
  have h1 : ⟪(InnerProductSpace.toDual ℂ E).symm (ℓ.mkContinuous C hz), φ⟫_ℂ = z φ := InnerProductSpace.toDual_symm_apply
  rw [← inner_conj_symm, h1]
  exact ((Complex.continuous_conj.tendsto _).comp (hl φ)).congr fun i => inner_conj_symm _ _

end weak

/-- **Against a fixed vector the family is continuous at each time, uniformly in the index.** -/
theorem equicont (j : FormEmb Q H) {ι : Type*} {l : Filter ι} {p : ι → ℝ → Q} {T C L : ℝ} (hC0 : 0 ≤ C)
    (hb : ∀ᶠ i in l, (∀ t ∈ Icc (-T) T, ‖p i t‖ ≤ C) ∧
      ∀ t ∈ Icc (-T) T, ∀ t' ∈ Icc (-T) T, ‖j.emb (p i t) - j.emb (p i t')‖ ^ 2 ≤ L * |t - t'|)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Icc (-T) T) (ψ : Q) {ω : ℝ} (hω : 0 < ω) :
    ∃ δ > 0, ∀ᶠ i in l, ∀ t ∈ Icc (-T) T, |t - t₀| < δ → ‖⟪ψ, p i t - p i t₀⟫_ℂ‖ ≤ ω := by
  obtain ⟨_, hy, ⟨y, rfl⟩⟩ := Metric.dense_iff.1 (dense_adjoint j) ψ (ω / (4 * (C + 1))) (by positivity)
  rw [Metric.mem_ball, dist_eq_norm, norm_sub_rev, lt_div_iff₀ (by positivity)] at hy
  have h2 : ∀ᶠ t in 𝓝 t₀, ‖y‖ * √(L * |t - t₀|) ≤ ω / 2 := by
    have c2 : Continuous fun t => ‖y‖ * √(L * |t - t₀|) := by fun_prop
    have t2 := c2.tendsto t₀
    simp only [sub_self, abs_zero, mul_zero, Real.sqrt_zero] at t2
    exact t2.eventually_le_const (by positivity)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 h2
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [hb] with i hi t ht htd
  have e : ⟪ψ, p i t - p i t₀⟫_ℂ =
      ⟪ψ - ContinuousLinearMap.adjoint j.emb y, p i t - p i t₀⟫_ℂ + ⟪y, j.emb (p i t) - j.emb (p i t₀)⟫_ℂ := by
    rw [← map_sub, ← ContinuousLinearMap.adjoint_inner_left, ← inner_add_left, sub_add_cancel]
  have k1 : ‖p i t - p i t₀‖ ≤ 2 * C := (norm_sub_le _ _).trans (by linarith [hi.1 t ht, hi.1 t₀ ht₀])
  have k2 : ‖j.emb (p i t) - j.emb (p i t₀)‖ ≤ √(L * |t - t₀|) := Real.le_sqrt_of_sq_le (hi.2 t ht t₀ ht₀)
  have k3 : ‖y‖ * √(L * |t - t₀|) ≤ ω / 2 := hball (by rwa [Real.dist_eq])
  rw [e]
  refine (norm_add_le _ _).trans ?_
  have k4 := (norm_inner_le_norm (𝕜 := ℂ) (ψ - ContinuousLinearMap.adjoint j.emb y) (p i t - p i t₀)).trans
    (mul_le_mul_of_nonneg_left k1 (norm_nonneg _))
  have k5 := (norm_inner_le_norm (𝕜 := ℂ) y (j.emb (p i t) - j.emb (p i t₀))).trans (mul_le_mul_of_nonneg_left k2 (norm_nonneg _))
  nlinarith [norm_nonneg (ψ - ContinuousLinearMap.adjoint j.emb y)]

/-- **The equation passes to the weak limit.** -/
theorem weak_eq {ι : Type*} {l : Filter ι} [l.NeBot] {p : ι → ℝ → Q} {q : ℝ → Q} {φ : Q} {t₀ C L : ℝ} (hC0 : 0 ≤ C)
    (hb : ∀ᶠ i in l, (∀ t ∈ Icc (-(|t₀| + 1)) (|t₀| + 1), ‖p i t‖ ≤ C) ∧
      ∀ t ∈ Icc (-(|t₀| + 1)) (|t₀| + 1), ∀ t' ∈ Icc (-(|t₀| + 1)) (|t₀| + 1), ‖Y.j.emb (p i t) - Y.j.emb (p i t')‖ ^ 2 ≤ L * |t - t'|)
    (hd : ∀ᶠ i in l, ∀ t ∈ Icc (-(|t₀| + 1)) (|t₀| + 1), HasDerivWithinAt (fun τ => ⟪Y.j.emb φ, Y.j.emb (p i τ)⟫_ℂ)
      (-Complex.I * (Y.r t : ℂ) * ⟪φ, Y.M t (p i t)⟫_ℂ) (Icc (-(|t₀| + 1)) (|t₀| + 1)) t)
    (hq : ∀ t ψ, Tendsto (fun i => ⟪ψ, p i t⟫_ℂ) l (𝓝 ⟪ψ, q t⟫_ℂ)) :
    HasDerivAt (fun τ => ⟪Y.j.emb φ, Y.j.emb (q τ)⟫_ℂ) (-Complex.I * (Y.r t₀ : ℂ) * ⟪φ, Y.M t₀ (q t₀)⟫_ℂ) t₀ := by
  set T := |t₀| + 1 with hT
  have ht₀ : t₀ ∈ Icc (-T) T := abs_le.1 (by linarith)
  -- the velocity is the pairing with `g t = r(t) M(t) φ`
  set g : ℝ → Q := fun t => (Y.r t : ℂ) • Y.M t φ with hg
  have cg : Continuous g := (Complex.continuous_ofReal.comp Y.cr).smul (Y.cM.clm_apply continuous_const)
  have eg : ∀ t v, -Complex.I * (Y.r t : ℂ) * ⟪φ, Y.M t v⟫_ℂ = -Complex.I * ⟪g t, v⟫_ℂ := fun t v => by
    rw [hg]
    beta_reduce
    rw [inner_smul_left, Complex.conj_ofReal, Y.M_symm, mul_assoc]
  simp only [eg] at hd ⊢
  have hF : ∀ t, Tendsto (fun i => ⟪Y.j.emb φ, Y.j.emb (p i t)⟫_ℂ) l (𝓝 ⟪Y.j.emb φ, Y.j.emb (q t)⟫_ℂ) := fun t => by
    simpa only [ContinuousLinearMap.adjoint_inner_left] using hq t (ContinuousLinearMap.adjoint Y.j.emb (Y.j.emb φ))
  rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ω hω
  obtain ⟨δ, hδ, h1⟩ := equicont Y.j hC0 hb ht₀ (g t₀) (half_pos hω)
  have h2 : ∀ᶠ t in 𝓝 t₀, ‖g t - g t₀‖ * C ≤ ω / 2 := by
    have c1 : Continuous fun t => ‖g t - g t₀‖ * C := (cg.sub continuous_const).norm.mul continuous_const
    have t1 := c1.tendsto t₀
    simp only [sub_self, norm_zero, zero_mul] at t1
    exact t1.eventually_le_const (by positivity)
  obtain ⟨δ', hδ', hball⟩ := Metric.eventually_nhds_iff.1 h2
  filter_upwards [Metric.ball_mem_nhds t₀ (show 0 < min (min δ δ') 1 by positivity)] with t ht
  rw [Metric.mem_ball, Real.dist_eq] at ht
  have near : ∀ y ∈ uIcc t₀ t, |y - t₀| ≤ |t - t₀| := fun y hy => abs_sub_left_of_mem_uIcc hy
  have memT : uIcc t₀ t ⊆ Icc (-T) T := fun y hy => by
    have k1 := (near y hy).trans_lt (ht.trans_le (min_le_right _ _))
    refine abs_le.1 ?_
    have := abs_sub_abs_le_abs_sub y t₀
    linarith
  have hlim := ((hF t).sub (hF t₀)).sub (((hq t₀ (g t₀)).const_mul (-Complex.I)).const_smul (t - t₀))
  refine le_of_tendsto hlim.norm ?_
  filter_upwards [hb, hd, h1] with i hbi hdi h1i
  have hD : ∀ y ∈ uIcc t₀ t, HasDerivWithinAt (fun τ => ⟪Y.j.emb φ, Y.j.emb (p i τ)⟫_ℂ - τ • (-Complex.I * ⟪g t₀, p i t₀⟫_ℂ))
      (-Complex.I * ⟪g y, p i y⟫_ℂ - (1 : ℝ) • (-Complex.I * ⟪g t₀, p i t₀⟫_ℂ)) (uIcc t₀ t) y := fun y hy =>
    ((hdi y (memT hy)).mono memT).sub ((hasDerivWithinAt_id y _).smul_const _)
  have hB : ∀ y ∈ uIcc t₀ t, ‖-Complex.I * ⟪g y, p i y⟫_ℂ - (1 : ℝ) • (-Complex.I * ⟪g t₀, p i t₀⟫_ℂ)‖ ≤ ω := fun y hy => by
    have k := (near y hy).trans_lt (ht.trans_le (min_le_left _ _))
    have e : -Complex.I * ⟪g y, p i y⟫_ℂ - (1 : ℝ) • (-Complex.I * ⟪g t₀, p i t₀⟫_ℂ) =
        -Complex.I * (⟪g y - g t₀, p i y⟫_ℂ + ⟪g t₀, p i y - p i t₀⟫_ℂ) := by
      rw [one_smul, inner_sub_left, inner_sub_right]; ring
    rw [e, norm_mul, norm_neg, Complex.norm_I, one_mul]
    have k1 := h1i y (memT hy) (k.trans_le (min_le_left _ _))
    have k2 : ‖g y - g t₀‖ * C ≤ ω / 2 := hball (by rw [Real.dist_eq]; exact k.trans_le (min_le_right _ _))
    have k3 := (norm_inner_le_norm (𝕜 := ℂ) (g y - g t₀) (p i y)).trans (mul_le_mul_of_nonneg_left (hbi.1 y (memT hy)) (norm_nonneg _))
    exact (norm_add_le _ _).trans (by linarith)
  have h3 := (convex_uIcc t₀ t).norm_image_sub_le_of_norm_hasDerivWithin_le hD hB left_mem_uIcc right_mem_uIcc
  refine le_trans (le_of_eq ?_) h3
  congr 1
  rw [sub_smul]
  abel

end Galer

open Galer

/-- **Existence in the energy class, with no basis of eigenvectors**: through every vector of the form domain at every time there is a solution, and its
norm in `H` is never more than at that time. -/
theorem FSys.exists_sol (Y : FSys Q H) : Y.Exists := by
  classical
  intro s q₀
  obtain ⟨p, hb, hs, hn, hd⟩ := exists_approx Y s q₀
  let U : Ultrafilter (Finset Q × ℕ) := Ultrafilter.of atTop
  have hU : (U : Filter (Finset Q × ℕ)) ≤ atTop := Ultrafilter.of_le _
  have hw : ∀ t, ∃ y : Q, ∀ ψ, Tendsto (fun i => ⟪ψ, p i t⟫_ℂ) U (𝓝 ⟪ψ, y⟫_ℂ) := fun t => by
    obtain ⟨C, L, -, -, h⟩ := hb |t|
    exact exists_weak_lim U (C := C) (by filter_upwards [hU h] with i hi using hi.1 t (abs_le.1 le_rfl))
  choose q hq using hw
  have hqH : ∀ t (y : H), Tendsto (fun i => ⟪y, Y.j.emb (p i t)⟫_ℂ) U (𝓝 ⟪y, Y.j.emb (q t)⟫_ℂ) := fun t y => by
    simpa only [ContinuousLinearMap.adjoint_inner_left] using hq t (ContinuousLinearMap.adjoint Y.j.emb y)
  refine ⟨q, ⟨fun T => ?_, ?_, fun φ t₀ => ?_⟩, ?_, fun t => norm_le_of_weak (hqH t _) (hU (hn t))⟩
  · obtain ⟨C, L, -, -, h⟩ := hb T
    exact ⟨C, fun t ht => norm_le_of_weak (hq t _) (by filter_upwards [hU h] with i hi using hi.1 t ht)⟩
  · rw [continuous_iff_continuousAt]
    intro t₀
    obtain ⟨C, L, -, -, h⟩ := hb (|t₀| + 1)
    have ht₀ : t₀ ∈ Icc (-(|t₀| + 1)) (|t₀| + 1) := abs_le.1 (by linarith)
    have h1 : ∀ᶠ t in 𝓝 t₀, ‖Y.j.emb (q t) - Y.j.emb (q t₀)‖ ≤ √(L * |t - t₀|) := by
      filter_upwards [Metric.ball_mem_nhds t₀ one_pos] with t ht
      rw [Metric.mem_ball, Real.dist_eq] at ht
      have htT : t ∈ Icc (-(|t₀| + 1)) (|t₀| + 1) := abs_le.1 (by linarith [abs_sub_abs_le_abs_sub t t₀])
      refine norm_le_of_weak (l := (U : Filter _)) (x := fun i => Y.j.emb (p i t) - Y.j.emb (p i t₀)) ?_ ?_
      · simp only [inner_sub_right _ (Y.j.emb (p _ t))]
        rw [inner_sub_right _ (Y.j.emb (q t))]
        exact (hqH t _).sub (hqH t₀ _)
      · filter_upwards [hU h] with i hi using Real.le_sqrt_of_sq_le (hi.2 t htT t₀ ht₀)
    rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
    have c2 : Continuous fun t => √(L * |t - t₀|) := by fun_prop
    have t2 := c2.tendsto t₀
    simp only [sub_self, abs_zero, mul_zero, Real.sqrt_zero] at t2
    exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) h1 t2
  · obtain ⟨C, L, hC0, -, h⟩ := hb (|t₀| + 1)
    exact weak_eq Y hC0 (hU h) (hU (hd _ φ)) hq
  · refine ext_inner_left ℂ fun ψ => tendsto_nhds_unique (hq s ψ) (tendsto_const_nhds.congr' ?_)
    filter_upwards [hU hs] with i hi
    rw [hi]

end RH.GravityLaw.FormFlow
