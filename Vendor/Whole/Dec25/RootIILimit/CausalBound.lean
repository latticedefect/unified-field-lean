import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

/-!
# A Lieb–Robinson bound in the interaction picture

A complex Hilbert space `E`, a finite set `ι` of bonds, for each bond `j` a bounded symmetric operator `b j t` that depends on the time (only strongly
continuous dependence is ever used, through the equation of motion), and a number `c t`. For a set `β` of bonds, `Evo (gen b c β) U` says that `U t s` is the unitary
propagator of `∑_{j ∈ β} b j t + c t`, in the strong sense.

The terms of the Hamiltonian that act at one site may be **unbounded**: they do not appear. In the application `b j t` is the bond term in the interaction
picture, `F(t)⁻¹ w_j F(t)`, with `F` the evolution of the sites without coupling.

* `Evo.commute`: an operator that commutes with every `b j t`, `j ∈ β`, commutes with the propagator of `β`.
* `hasDerivAt_mix`: `s ↦ U_β(τ, s) U(s, σ) x` is differentiable, with velocity `−i U_β(τ, s) (h − h_β)(s) U(s, σ) x`.
* **`lieb_robinson`**: `𝒢 0 ⊇ 𝒢 1 ⊇ …` are sets of operators (those far from the support, level after level), `β k` the bonds that commute with `𝒢 k`, `∂ k` the bonds that
  commute with `𝒢 (k + 1)`, and every other bond commutes with whatever commutes with `𝒢 k`. If `A` commutes with `𝒢 0`, and `B` with whatever commutes with `𝒢 k`, `k < r`, then
  `‖[U(σ,τ) A U(τ,σ), B]‖ ≤ 2 ‖A‖ ‖B‖ (Λ τ − Λ σ)^r / r!`, `Λ' = λ ≥ ∑_{j ∈ ∂ k} 2 ‖b j t‖`.

Nothing in it is special to the table: it holds for any bounded bonds on any space.

The proof compares, for `A` in a region, the whole evolution with that of the bonds inside the region; the difference comes only through the bonds on its boundary, so the
bonds inside do not enter the bound. New: all of it (no such bound was found in the tree or in Mathlib).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.GravityLaw.RootIILimit

open Set Filter

open scoped Topology InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- `U t s` is the unitary propagator of the bounded operators `h t`. -/
structure Evo (h : ℝ → E →L[ℂ] E) (U : ℝ → ℝ → E →L[ℂ] E) : Prop where
  refl : ∀ t, U t t = 1
  comp : ∀ t r s x, U t r (U r s x) = U t s x
  adj : ∀ t s x y, ⟪U t s x, y⟫_ℂ = ⟪x, U s t y⟫_ℂ
  ode : ∀ s x t, HasDerivAt (fun t => U t s x) (-Complex.I • h t (U t s x)) t

namespace Evo

variable {h h' : ℝ → E →L[ℂ] E} {U U' : ℝ → ℝ → E →L[ℂ] E}

theorem norm_map (H : Evo h U) (t s : ℝ) (x : E) : ‖U t s x‖ = ‖x‖ := by
  have h1 : ⟪U t s x, U t s x⟫_ℂ = ⟪x, x⟫_ℂ := by rw [H.adj, H.comp, H.refl]; rfl
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h1
  have h2 : ‖U t s x‖ ^ 2 = ‖x‖ ^ 2 := by exact_mod_cast h1
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h2

theorem inv (H : Evo h U) (t s : ℝ) (x : E) : U t s (U s t x) = x := by rw [H.comp, H.refl]; rfl

theorem opNorm_le (H : Evo h U) (t s : ℝ) : ‖U t s‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by rw [H.norm_map, one_mul]

theorem cont_left (H : Evo h U) (s : ℝ) (x : E) : Continuous fun t => U t s x :=
  continuous_iff_continuousAt.2 fun t => (H.ode s x t).continuousAt

/-- The propagator is strongly continuous in the earlier time also. -/
theorem cont_right (H : Evo h U) (t : ℝ) (x : E) : Continuous fun s => U t s x := by
  refine continuous_iff_continuousAt.2 fun s => ?_
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have h1 : Tendsto (fun r => ‖x - U r s x‖) (𝓝 s) (𝓝 0) := by
    have := (tendsto_const_nhds (x := x)).sub ((H.cont_left s x).tendsto s)
    rw [H.refl] at this
    simpa using this.norm
  refine h1.congr fun r => ?_
  rw [← H.norm_map t r, map_sub, H.comp]

/-- **An operator that commutes with the generators commutes with the propagator.** -/
theorem commute (H : Evo h U) (hs : ∀ t x y, ⟪h t x, y⟫_ℂ = ⟪x, h t y⟫_ℂ) {G : E →L[ℂ] E} (hG : ∀ t x, G (h t x) = h t (G x)) (t s : ℝ) (x : E) :
    G (U t s x) = U t s (G x) := by
  set v : ℝ → E := fun t => G (U t s x) - U t s (G x) with hv
  have h1 : ∀ t, HasDerivAt v (-Complex.I • h t (v t)) t := fun t => by
    have a := ((G.restrictScalars ℝ).hasFDerivAt).comp_hasDerivAt t (H.ode s x t)
    refine (a.sub (H.ode s (G x) t)).congr_deriv ?_
    show G (-Complex.I • h t (U t s x)) - _ = _
    rw [map_smul, hG, ← smul_sub, ← map_sub]
  have h2 : ∀ t, HasDerivAt (fun t => ⟪v t, v t⟫_ℂ) 0 t := fun t => by
    refine ((h1 t).inner ℂ (h1 t)).congr_deriv ?_
    rw [inner_smul_right, inner_smul_left, hs, map_neg, Complex.conj_I]
    ring
  have h3 : ⟪v t, v t⟫_ℂ = ⟪v s, v s⟫_ℂ :=
    is_const_of_deriv_eq_zero (fun t => (h2 t).differentiableAt) (fun t => (h2 t).deriv) t s
  have h4 : v s = 0 := by simp only [hv, H.refl]; simp
  rw [h4, inner_zero_left, inner_self_eq_zero] at h3
  exact sub_eq_zero.1 h3

end Evo

/-- The product rule for a strongly continuous family of isometries against a curve that vanishes at the point. -/
theorem hasDerivAt_isom {F : ℝ → E →L[ℂ] E} (hF : ∀ x, Continuous fun t => F t x) (hn : ∀ t x, ‖F t x‖ ≤ ‖x‖) {v : ℝ → E} {v' : E} {s : ℝ}
    (hv : HasDerivAt v v' s) (h0 : v s = 0) : HasDerivAt (fun t => F t (v t)) (F s v') s := by
  rw [hasDerivAt_iff_tendsto_slope] at hv ⊢
  have h1 : Tendsto (fun t => F t (slope v s t - v')) (𝓝[≠] s) (𝓝 0) := by
    refine squeeze_zero_norm (fun t => hn t _) ?_
    have := (hv.sub_const v').norm
    simpa using this
  have h2 : Tendsto (fun t => F t v') (𝓝[≠] s) (𝓝 (F s v')) := ((hF v').tendsto s).mono_left nhdsWithin_le_nhds
  have h3 := h1.add h2
  rw [zero_add] at h3
  refine h3.congr fun t => ?_
  rw [← map_add, sub_add_cancel, slope_def_module, slope_def_module, h0, map_zero, sub_zero, sub_zero]
  exact ((F t).restrictScalars ℝ).map_smul _ _

/-- **The mixed propagator**: with `h'` from `s` to `τ` and `h` from `σ` to `s`. -/
theorem hasDerivAt_mix {h h' : ℝ → E →L[ℂ] E} {U U' : ℝ → ℝ → E →L[ℂ] E} (H : Evo h U) (H' : Evo h' U') (τ σ s : ℝ) (x : E) :
    HasDerivAt (fun s => U' τ s (U s σ x)) (-Complex.I • U' τ s ((h s - h' s) (U s σ x))) s := by
  set v : ℝ → E := fun t => U t σ x - U' t s (U s σ x) with hv
  have h1 : HasDerivAt v (-Complex.I • (h s - h' s) (U s σ x)) s := by
    refine ((H.ode σ x s).sub (H'.ode s (U s σ x) s)).congr_deriv ?_
    rw [H'.refl, sub_apply, smul_sub]
    rfl
  have h0 : v s = 0 := by simp only [hv, H'.refl]; simp
  have h2 := (hasDerivAt_isom (H'.cont_right τ) (fun t y => (H'.norm_map τ t y).le) h1 h0).const_add (U' τ s (U s σ x))
  rw [map_smul] at h2
  refine h2.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
  show _ = U' τ s (U s σ x) + U' τ t (U t σ x - U' t s (U s σ x))
  rw [map_sub, H'.comp]
  abel

/-! ## The bound -/

section chain

variable {ι : Type*}

/-- The Hamiltonian of a set of bonds in the interaction picture, and a number. -/
def gen (b : ι → ℝ → E →L[ℂ] E) (c : ℝ → ℝ) (β : Finset ι) (t : ℝ) : E →L[ℂ] E := ∑ j ∈ β, b j t + (c t : ℂ) • 1

theorem gen_symm {b : ι → ℝ → E →L[ℂ] E} (hb : ∀ j t x y, ⟪b j t x, y⟫_ℂ = ⟪x, b j t y⟫_ℂ) (c : ℝ → ℝ) (β : Finset ι) (t : ℝ) (x y : E) :
    ⟪gen b c β t x, y⟫_ℂ = ⟪x, gen b c β t y⟫_ℂ := by
  simp only [gen, add_apply, sum_apply, smul_apply, one_apply_eq_self, inner_add_left, inner_add_right,
    sum_inner, inner_sum, hb, inner_smul_left, inner_smul_right, Complex.conj_ofReal]

/-- A commutator bounded on unit vectors by matrix elements. -/
theorem opNorm_le_of_inner {S : E →L[ℂ] E} {C : ℝ} (hC : 0 ≤ C) (h : ∀ x y, ‖⟪x, S y⟫_ℂ‖ ≤ C * ‖x‖ * ‖y‖) : ‖S‖ ≤ C := by
  refine ContinuousLinearMap.opNorm_le_bound _ hC fun y => ?_
  have h1 := h (S y) y
  rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_norm] at h1
  rcases eq_or_ne ‖S y‖ 0 with h2 | h2
  · rw [h2]; positivity
  · have h3 : 0 < ‖S y‖ := lt_of_le_of_ne (norm_nonneg _) h2.symm
    nlinarith

variable [CompleteSpace E] [Fintype ι] [DecidableEq ι]

/-- **The Lieb–Robinson bound.** -/
theorem lieb_robinson {b : ι → ℝ → E →L[ℂ] E} {c : ℝ → ℝ} (hb : ∀ j t x y, ⟪b j t x, y⟫_ℂ = ⟪x, b j t y⟫_ℂ)
    {U : Finset ι → ℝ → ℝ → E →L[ℂ] E} (HU : ∀ β, Evo (gen b c β) (U β))
    {𝒢 : ℕ → Set (E →L[ℂ] E)} (β δ : ℕ → Finset ι) (hd : ∀ k, Disjoint (β k) (δ k)) (hanti : ∀ k, 𝒢 (k + 1) ⊆ 𝒢 k)
    (hin : ∀ k, ∀ j ∈ β k, ∀ t, ∀ G ∈ 𝒢 k, Commute G (b j t)) (hbd : ∀ k, ∀ j ∈ δ k, ∀ t, ∀ G ∈ 𝒢 (k + 1), Commute G (b j t))
    (hout : ∀ k j, j ∉ β k → j ∉ δ k → ∀ t (A : E →L[ℂ] E), (∀ G ∈ 𝒢 k, Commute G A) → Commute (b j t) A)
    {lam Λ : ℝ → ℝ} (hΛ : ∀ t, HasDerivAt Λ (lam t) t) (hlam : ∀ k t, ∑ j ∈ δ k, 2 * ‖b j t‖ ≤ lam t)
    {B : E →L[ℂ] E} {σ : ℝ} (r : ℕ) : ∀ (k : ℕ), (∀ i, i < r → ∀ A : E →L[ℂ] E, (∀ G ∈ 𝒢 (k + i), Commute G A) → Commute A B) →
      ∀ (A : E →L[ℂ] E), (∀ G ∈ 𝒢 k, Commute G A) → ∀ τ, σ ≤ τ →
        ‖(U Finset.univ σ τ * A * U Finset.univ τ σ) * B - B * (U Finset.univ σ τ * A * U Finset.univ τ σ)‖ ≤
          2 * ‖A‖ * ‖B‖ * ((Λ τ - Λ σ) ^ r / r.factorial) := by
  have hlam0 : ∀ t, 0 ≤ lam t := fun t => (Finset.sum_nonneg fun j _ => by positivity).trans (hlam 0 t)
  have hmono : Monotone Λ := monotone_of_deriv_nonneg (fun t => (hΛ t).differentiableAt) fun t => by rw [(hΛ t).deriv]; exact hlam0 t
  set W := U Finset.univ with hW
  have HW : Evo (gen b c Finset.univ) W := HU Finset.univ
  induction r with
  | zero =>
    intro k _ A _ τ _
    have h1 : ‖W σ τ * A * W τ σ‖ ≤ ‖A‖ := by
      refine (norm_mul_le _ _).trans ((mul_le_mul (norm_mul_le _ _) (HW.opNorm_le _ _) (norm_nonneg _) (by positivity)).trans ?_)
      rw [mul_one]
      exact mul_le_of_le_one_left (norm_nonneg _) (HW.opNorm_le _ _)
    refine (norm_sub_le _ _).trans ?_
    have h2 := (norm_mul_le (W σ τ * A * W τ σ) B).trans (mul_le_mul_of_nonneg_right h1 (norm_nonneg B))
    have h3 := (norm_mul_le B (W σ τ * A * W τ σ)).trans (mul_le_mul_of_nonneg_left h1 (norm_nonneg B))
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, mul_one]
    linarith
  | succ r ih =>
    intro k hB A hA τ hτ
    set S := U (β k) with hS
    have HS : Evo (gen b c (β k)) S := HU (β k)
    -- `A` moved by the bonds inside stays in the region
    set As : ℝ → E →L[ℂ] E := fun s => S s τ * A * S τ s with hAs
    have hSc : ∀ G ∈ 𝒢 k, ∀ t s, Commute G (S t s) := fun G hG t s => by
      refine ContinuousLinearMap.ext fun x => HS.commute (gen_symm hb c (β k)) (fun t x => ?_) t s x
      simp only [gen, add_apply, sum_apply, smul_apply, one_apply_eq_self, map_add, map_sum, map_smul]
      congr 1
      exact Finset.sum_congr rfl fun j hj => congrArg (fun R : E →L[ℂ] E => R x) (hin k j hj t G hG)
    have hAsc : ∀ s, ∀ G ∈ 𝒢 k, Commute G (As s) := fun s G hG => ((hSc G hG _ _).mul_right (hA G hG)).mul_right (hSc G hG _ _)
    have nAs : ∀ s, ‖As s‖ ≤ ‖A‖ := fun s => by
      refine (norm_mul_le _ _).trans ((mul_le_mul (norm_mul_le _ _) (HS.opNorm_le _ _) (norm_nonneg _) (by positivity)).trans ?_)
      rw [mul_one]
      exact mul_le_of_le_one_left (norm_nonneg _) (HS.opNorm_le _ _)
    -- the bonds of the boundary
    set D : ℝ → E →L[ℂ] E := fun s => gen b c Finset.univ s - gen b c (β k) s with hD
    set P : ℝ → E →L[ℂ] E := fun s => ∑ j ∈ δ k, b j s with hP
    set C : ℝ → E →L[ℂ] E := fun s => P s * As s - As s * P s with hC
    have hDC : ∀ s, D s * As s - As s * D s = C s := fun s => by
      have e1 : D s = P s + ∑ j ∈ (Finset.univ \ β k) \ δ k, b j s := by
        simp only [hD, hP, gen]
        rw [add_sub_add_right_eq_sub, ← Finset.sum_sdiff (Finset.subset_univ (β k)), add_sub_cancel_right,
          ← Finset.sum_sdiff (s₁ := δ k) (s₂ := Finset.univ \ β k) fun j hj => by
            simp only [Finset.mem_sdiff, Finset.mem_univ, true_and]
            exact fun h => Finset.disjoint_left.1 (hd k) h hj, add_comm]
      have e2 : Commute (∑ j ∈ (Finset.univ \ β k) \ δ k, b j s) (As s) := Finset.sum_induction _ (fun R => Commute R (As s))
        (fun _ _ => Commute.add_left) (Commute.zero_left _) fun j hj => by
          simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at hj
          exact hout k j hj.1 hj.2 s _ (hAsc s)
      rw [e1, add_mul, mul_add, e2.eq]
      simp only [hC]
      abel
    have hCc : ∀ s, ∀ G ∈ 𝒢 (k + 1), Commute G (C s) := fun s G hG => by
      have e1 : Commute G (P s) := Finset.sum_induction _ (fun R => Commute G R) (fun _ _ => Commute.add_right) (Commute.zero_right _)
        fun j hj => hbd k j hj s G hG
      have e2 := hAsc s G (hanti k hG)
      exact (e1.mul_right e2).sub_right (e2.mul_right e1)
    have nC : ∀ s, ‖C s‖ ≤ lam s * ‖A‖ := fun s => by
      have h1 : ‖P s‖ ≤ ∑ j ∈ δ k, ‖b j s‖ := norm_sum_le _ _
      have h2 : ‖C s‖ ≤ 2 * ‖P s‖ * ‖A‖ := by
        refine (norm_sub_le _ _).trans ?_
        have a := (norm_mul_le (P s) (As s)).trans (mul_le_mul_of_nonneg_left (nAs s) (norm_nonneg _))
        have b := (norm_mul_le (As s) (P s)).trans (mul_le_mul_of_nonneg_right (nAs s) (norm_nonneg _))
        linarith
      refine h2.trans (mul_le_mul_of_nonneg_right (le_trans ?_ (hlam k s)) (norm_nonneg _))
      rw [← Finset.mul_sum]
      linarith
    -- the matrix elements
    have hder : ∀ (p q : E) (s : ℝ), HasDerivAt (fun s => ⟪S τ s (W s σ p), A (S τ s (W s σ q))⟫_ℂ)
        (Complex.I * ⟪p, (W σ s * C s * W s σ) q⟫_ℂ) s := fun p q s => by
      have a := hasDerivAt_mix HW HS τ σ s p
      have b' := hasDerivAt_mix HW HS τ σ s q
      have b2 := ((A.restrictScalars ℝ).hasFDerivAt).comp_hasDerivAt s b'
      refine (a.inner ℂ b2).congr_deriv ?_
      show ⟪S τ s (W s σ p), A (-Complex.I • S τ s (D s (W s σ q)))⟫_ℂ + ⟪-Complex.I • S τ s (D s (W s σ p)), A (S τ s (W s σ q))⟫_ℂ = _
      have hDs : ∀ x y, ⟪D s x, y⟫_ℂ = ⟪x, D s y⟫_ℂ := fun x y => by
        simp only [hD, sub_apply, inner_sub_left, inner_sub_right]
        rw [gen_symm hb, gen_symm hb]
      have e3 : ⟪p, (W σ s * C s * W s σ) q⟫_ℂ = ⟪W s σ p, D s (As s (W s σ q)) - As s (D s (W s σ q))⟫_ℂ := by
        rw [← hDC, HW.adj]; rfl
      rw [e3, map_smul, inner_smul_right, inner_smul_left, HS.adj, HS.adj, hDs, map_neg, Complex.conj_I, inner_sub_right]
      show -Complex.I * ⟪W s σ p, As s (D s (W s σ q))⟫_ℂ + - -Complex.I * ⟪W s σ p, D s (As s (W s σ q))⟫_ℂ = _
      ring
    refine opNorm_le_of_inner (by
      have := sub_nonneg.2 (hmono hτ)
      positivity) fun x y => ?_
    set φ : ℝ → ℂ := fun s => ⟪S τ s (W s σ x), A (S τ s (W s σ (B y)))⟫_ℂ -
      ⟪S τ s (W s σ (ContinuousLinearMap.adjoint B x)), A (S τ s (W s σ y))⟫_ℂ with hφ
    have hφd : ∀ s, HasDerivAt φ (Complex.I * ⟪x, ((W σ s * C s * W s σ) * B - B * (W σ s * C s * W s σ)) y⟫_ℂ) s := fun s => by
      refine ((hder x (B y) s).sub (hder (ContinuousLinearMap.adjoint B x) y s)).congr_deriv ?_
      rw [ContinuousLinearMap.adjoint_inner_left, ← mul_sub, ← inner_sub_right]
      rfl
    have hφσ : φ σ = 0 := by
      have e1 := hB 0 (Nat.succ_pos r) (As σ) (by rw [add_zero]; exact hAsc σ)
      have e2 : φ σ = ⟪x, (As σ * B - B * As σ) y⟫_ℂ := by
        have w0 : ∀ z, W σ σ z = z := fun z => by rw [HW.refl]; rfl
        rw [hφ]
        beta_reduce
        rw [w0, w0, w0, w0, HS.adj, HS.adj, sub_apply, inner_sub_right, ContinuousLinearMap.adjoint_inner_left]
        rfl
      rw [e2, e1.eq, sub_self]
      simp
    have hφτ : φ τ = ⟪x, ((W σ τ * A * W τ σ) * B - B * (W σ τ * A * W τ σ)) y⟫_ℂ := by
      have w0 : ∀ z, S τ τ z = z := fun z => by rw [HS.refl]; rfl
      rw [hφ]
      beta_reduce
      rw [w0, w0, w0, w0, HW.adj, HW.adj, sub_apply, inner_sub_right, ContinuousLinearMap.adjoint_inner_left]
      rfl
    rw [← hφτ]
    set K := 2 * ‖A‖ * ‖B‖ * ‖x‖ * ‖y‖ with hK
    have hK0 : 0 ≤ K := by positivity
    have hb1 : ∀ s, HasDerivAt (fun s => K * ((Λ s - Λ σ) ^ (r + 1) / (r + 1).factorial)) (K * (lam s * ((Λ s - Λ σ) ^ r / r.factorial))) s := fun s => by
      refine (((((hΛ s).sub_const (Λ σ)).pow (r + 1)).div_const _).const_mul K).congr_deriv ?_
      rw [Nat.factorial_succ]
      push_cast
      field_simp
    have key := image_norm_le_of_norm_deriv_right_le_deriv_boundary (f := φ) (a := σ) (b := τ)
      (fun s _ => (hφd s).continuousAt.continuousWithinAt) (fun s _ => (hφd s).hasDerivWithinAt) (by rw [hφσ, sub_self]; simp) hb1 (fun s hs => by
        rw [norm_mul, Complex.norm_I, one_mul]
        have h1 := ih (k + 1) (fun i hi A' hA' => hB (i + 1) (by omega) A' (by rwa [show k + (i + 1) = k + 1 + i by omega])) (C s) (hCc s) s hs.1
        have h2 := (norm_inner_le_norm (𝕜 := ℂ) x (((W σ s * C s * W s σ) * B - B * (W σ s * C s * W s σ)) y)).trans
          (mul_le_mul_of_nonneg_left (((W σ s * C s * W s σ) * B - B * (W σ s * C s * W s σ)).le_opNorm y) (norm_nonneg x))
        refine h2.trans ?_
        have h3 : 0 ≤ (Λ s - Λ σ) ^ r / r.factorial := by
          have := sub_nonneg.2 (hmono hs.1)
          positivity
        have h4 := h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (nC s) two_pos.le) (norm_nonneg B)) h3)
        calc _ ≤ ‖x‖ * (2 * (lam s * ‖A‖) * ‖B‖ * ((Λ s - Λ σ) ^ r / r.factorial) * ‖y‖) := by gcongr
          _ = _ := by rw [hK]; ring) (right_mem_Icc.2 hτ)
    refine key.trans (le_of_eq ?_)
    rw [hK]; ring

end chain

end RH.GravityLaw.RootIILimit

#print axioms RH.GravityLaw.RootIILimit.lieb_robinson
