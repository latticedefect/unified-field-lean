import Vendor.Whole.Dec25.RootIILimit.FlowUnique
import Vendor.Whole.Dec25.RootIILimit.TimesForm
import Vendor.Whole.Dec25.RootIILimit.ConeClassic

/-!
# A weighted energy along a time-dependent evolution, from a bound of its current on the finite approximations

Nothing here speaks of gravity. `Y : Root.Sys Q H` is a Hamiltonian that depends on the time, given by its form; `K`, `U` are two positive forms on the form domain, `wE Y K U t q = ⟪q, K q⟫ + ε(t) ⟪q, U q⟫`.

* `Flux Y K U σ τ c`: on the first `N` components the derivative of `wE` along the finite equation is at most `c e^{−t} wE`, up to an error that is small for large `N`, uniformly in the vector.
* **`evolve_le`**: then along the evolution `wE` grows from `σ` to `t` by at most the factor `exp (c (e^{−σ} − e^{−t}))`, on the whole form domain.
* `compact_tail`: a compact operator from the form domain is uniformly close to its first `N` components.

Used by name: `Sys` and `Sys.energy`, `Sys.J_emb_tendsto` (`Root/Galerkin.lean`), `sol_solves`, `lim_spec`, `ulf` (`Root/Propagator.lean`), `Sys.exists_form` (`FlowUnique.lean`), `weak_tendsto` (`TimesForm.lean`),
`cone_gronwall` (`ConeClassic.lean`). New: the statements above. The proof follows `energy_frozen` (`TimesForm.lean`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.GravityLaw.RootIILimit

open Set Filter MeasureTheory RH.GravityLaw.ManyPoints RH.GravityLaw.Root RH.GravityLaw.Root.Sys

open scoped Topology InnerProductSpace ComplexConjugate

universe w

variable {Q : Type*} {H : Type w} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q] [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H] (Y : Sys Q H)

/-- The projections onto the first components do not raise the norm. -/
theorem norm_P_le (N : ℕ) (x : H) : ‖Y.P N x‖ ≤ ‖x‖ := by
  have k1 : ‖Y.P N x‖ ^ 2 ≤ ‖x‖ * ‖Y.P N x‖ := by
    have k2 : (⟪Y.P N x, Y.P N x⟫_ℂ).re = ‖Y.P N x‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) _
    have k3 : Y.P N (Y.P N x) = Y.P N x := congrArg Y.j.emb (Y.J_P N x)
    rw [← k2, P_symm, k3]
    exact (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
  by_contra hc
  push Not at hc
  nlinarith [norm_nonneg x]

/-- **A compact operator is uniformly close to its first components.** -/
theorem compact_tail {S : Q →L[ℂ] H} (hS : IsCompactOperator S) {η : ℝ} (hη : 0 < η) : ∀ᶠ N in atTop, ∀ x, ‖S x - Y.P N (S x)‖ ≤ η * ‖x‖ := by
  have hK : IsCompact (closure (S '' Metric.closedBall 0 1)) := hS.isCompact_closure_image_closedBall _
  obtain ⟨t, ht, hcov⟩ := Metric.totallyBounded_iff.1 hK.totallyBounded (η / 3) (by positivity)
  have h1 : ∀ᶠ N in atTop, ∀ y ∈ t, ‖y - Y.P N y‖ < η / 3 := (Filter.eventually_all_finite ht).2 fun y _ => by
    have h2 : Tendsto (fun N => ‖y - Y.P N y‖) atTop (𝓝 0) := by simpa using ((tendsto_const_nhds (x := y)).sub (Y.P_tendsto y)).norm
    exact h2.eventually (gt_mem_nhds (by positivity))
  filter_upwards [h1] with N hN
  have key : ∀ x, ‖x‖ ≤ 1 → ‖S x - Y.P N (S x)‖ ≤ η := fun x hx => by
    obtain ⟨y, hy, hd⟩ := mem_iUnion₂.1 (hcov (subset_closure ⟨x, mem_closedBall_zero_iff.2 hx, rfl⟩))
    rw [Metric.mem_ball, dist_eq_norm] at hd
    have e : S x - Y.P N (S x) = (S x - y) + (y - Y.P N y) - Y.P N (S x - y) := by rw [map_sub]; abel
    rw [e]
    have a1 := norm_P_le Y N (S x - y)
    have a2 := hN y hy
    have a3 := norm_sub_le ((S x - y) + (y - Y.P N y)) (Y.P N (S x - y))
    have a4 := norm_add_le (S x - y) (y - Y.P N y)
    linarith
  intro x
  rcases eq_or_ne x 0 with h | h
  · subst h; simp
  · have hx : 0 < ‖x‖ := norm_pos_iff.2 h
    have h2 := key (((‖x‖⁻¹ : ℝ) : ℂ) • x) (by rw [norm_smul, Complex.norm_real, norm_inv, norm_norm, inv_mul_cancel₀ hx.ne'])
    rw [map_smul, map_smul, ← smul_sub, norm_smul, Complex.norm_real, norm_inv, norm_norm, inv_mul_le_iff₀ hx] at h2
    linarith

/-- **The weighted energy**, with the kinetic form `K` and the form `U` of the coupling. -/
def wE (K U : Q →L[ℂ] Q) (t : ℝ) (q : Q) : ℝ := (⟪q, K q⟫_ℂ).re + Y.ε t * (⟪q, U q⟫_ℂ).re

/-- **The bound of the current on the finite approximations**: the left side is the derivative of the weighted energy along the finite equation. -/
def Flux (K U : Q →L[ℂ] Q) (σ τ c : ℝ) : Prop := ∀ η : ℝ, 0 < η → ∀ᶠ N in atTop, ∀ t ∈ Icc σ τ, ∀ u : H,
  2 * (⟪Y.J N (Y.A N t u), K (Y.J N u)⟫_ℂ).re + Y.ε t * (2 * (⟪Y.J N (Y.A N t u), U (Y.J N u)⟫_ℂ).re) + Y.ε' t * (⟪Y.J N u, U (Y.J N u)⟫_ℂ).re ≤
    c * Real.exp (-t) * wE Y K U t (Y.J N u) + η * ‖Y.J N u‖ ^ 2

theorem re_swap {S : Q →L[ℂ] Q} (hS : S.IsPositive) (p q : Q) : (⟪p, S q⟫_ℂ).re = (⟪q, S p⟫_ℂ).re := by
  rw [← hS.inner_left_eq_inner_right, ← inner_conj_symm, Complex.conj_re]

/-- **The weighted energy grows no faster than its current allows**, on the form domain. -/
theorem evolve_le {K U : Q →L[ℂ] Q} (hK : K.IsPositive) (hU : U.IsPositive) {σ τ c : ℝ} (hc : 0 ≤ c) (hF : Flux Y K U σ τ c) {t : ℝ} (ht : t ∈ Icc σ τ) (q : Q) :
    ∃ q', Y.j.emb q' = Y.V t σ (Y.j.emb q) ∧ wE Y K U t q' ≤ wE Y K U σ q * Real.exp (c * (Real.exp (-σ) - Real.exp (-t))) := by
  set T := max |σ| |τ| with hT
  have hστ : σ ≤ τ := ht.1.trans ht.2
  have hσ : σ ∈ Icc (-T) T := abs_le.1 (le_max_left _ _)
  have hτ : τ ∈ Icc (-T) T := abs_le.1 (le_max_right _ _)
  have hsub : Icc σ τ ⊆ Icc (-T) T := Icc_subset_Icc hσ.1 hτ.2
  obtain ⟨C, hC0, hC⟩ := Y.energy T
  obtain ⟨_, _, hform⟩ := Y.exists_form T
  obtain ⟨q', e1, -⟩ := hform σ hσ t (hsub ht) q
  refine ⟨q', e1, ?_⟩
  set x : ℕ → ℝ → Q := fun N t => Y.J N (Y.sol N σ (Y.j.emb q) t) with hx
  set X := Real.exp (c * (Real.exp (-σ) - Real.exp (-t))) with hX
  -- along the finite solutions
  have h1 : ∀ η : ℝ, 0 < η → ∀ᶠ N : ℕ in (ulf : Filter ℕ), wE Y K U t (x N t) ≤ wE Y K U σ (Y.J N (Y.j.emb q)) * X + η * (C * ‖q‖) ^ 2 * (t - σ) * Real.exp (c * Real.exp (-σ)) := fun η hη => by
    filter_upwards [ulf_le (hF η hη), ev_mem T, ev_mem σ] with N hN hTN hsN
    have hsub' : Icc σ τ ⊆ Icc (-(N : ℝ)) N := hsub.trans (Icc_subset_Icc (neg_le_neg hTN.2) hTN.2)
    set u := Y.sol N σ (Y.j.emb q) with hu
    have hso : Solves (Y.A N) N u := sol_solves hsN _
    have hd : ∀ r ∈ Icc σ τ, HasDerivWithinAt (fun r => wE Y K U r (x N r))
        (2 * (⟪Y.J N (Y.A N r (u r)), K (Y.J N (u r))⟫_ℂ).re + Y.ε r * (2 * (⟪Y.J N (Y.A N r (u r)), U (Y.J N (u r))⟫_ℂ).re) + Y.ε' r * (⟪Y.J N (u r), U (Y.J N (u r))⟫_ℂ).re) (Icc σ τ) r := fun r hr => by
      have hw : HasDerivWithinAt (x N) (Y.J N (Y.A N r (u r))) (Icc σ τ) r := ((Y.J N).restrictScalars ℝ).hasFDerivAt.comp_hasDerivWithinAt r ((hso r (hsub' hr)).mono hsub')
      have hS : ∀ {S : Q →L[ℂ] Q}, S.IsPositive → HasDerivWithinAt (fun r => (⟪x N r, S (x N r)⟫_ℂ).re) (2 * (⟪Y.J N (Y.A N r (u r)), S (Y.J N (u r))⟫_ℂ).re) (Icc σ τ) r := fun {S} hS => by
        have h2 : HasDerivWithinAt (fun r => S (x N r)) (S (Y.J N (Y.A N r (u r)))) (Icc σ τ) r := (S.restrictScalars ℝ).hasFDerivAt.comp_hasDerivWithinAt r hw
        refine (Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt r (hw.inner ℂ h2)).congr_deriv ?_
        show (⟪x N r, S (Y.J N (Y.A N r (u r)))⟫_ℂ + ⟪Y.J N (Y.A N r (u r)), S (x N r)⟫_ℂ).re = _
        rw [Complex.add_re, re_swap hS]
        show _ + _ = 2 * (⟪Y.J N (Y.A N r (u r)), S (x N r)⟫_ℂ).re
        ring
      refine ((hS hK).add ((Y.dε r).hasDerivWithinAt.mul (hS hU))).congr_deriv ?_
      show _ + (Y.ε' r * (⟪Y.J N (u r), U (Y.J N (u r))⟫_ℂ).re + _) = _
      ring
    have hb : ∀ r ∈ Icc σ τ, 2 * (⟪Y.J N (Y.A N r (u r)), K (Y.J N (u r))⟫_ℂ).re + Y.ε r * (2 * (⟪Y.J N (Y.A N r (u r)), U (Y.J N (u r))⟫_ℂ).re) + Y.ε' r * (⟪Y.J N (u r), U (Y.J N (u r))⟫_ℂ).re ≤
        c * Real.exp (-r) * wE Y K U r (x N r) + η * (C * ‖q‖) ^ 2 := fun r hr => by
      refine (hN r hr (u r)).trans (add_le_add_right (mul_le_mul_of_nonneg_left ?_ hη.le) _)
      exact pow_le_pow_left₀ (norm_nonneg _) (hC N N u σ q hTN.2 hso hσ (sol_start hsN _) r (hsub hr)) 2
    have h3 := cone_gronwall hc (by positivity) hd hb ht
    have h4 : x N σ = Y.J N (Y.j.emb q) := by rw [hx]; beta_reduce; rw [sol_start hsN]
    rwa [h4] at h3
  -- bounded in the form domain, convergent in the state space
  have h2 : ∀ᶠ N : ℕ in (ulf : Filter ℕ), ‖x N t‖ ≤ C * ‖q‖ := by
    filter_upwards [ev_mem T, ev_mem σ] with N hTN hsN
    exact hC N N _ σ q hTN.2 (sol_solves hsN _) hσ (sol_start hsN _) t (hsub ht)
  have h3 : Tendsto (fun N => Y.j.emb (x N t)) (ulf : Filter ℕ) (𝓝 (Y.j.emb q')) := by
    rw [e1]
    have k1 := Y.lim_spec t σ (Y.j.emb q)
    have k2 : Tendsto (fun N => Y.sol N σ (Y.j.emb q) t - Y.P N (Y.sol N σ (Y.j.emb q) t)) (ulf : Filter ℕ) (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have k3 : Tendsto (fun N => ‖Y.j.emb q - Y.P N (Y.j.emb q)‖) (ulf : Filter ℕ) (𝓝 0) := by
        have := ((tendsto_const_nhds (x := Y.j.emb q)).sub (Y.P_tendsto (Y.j.emb q))).norm.mono_left ulf_le
        simpa using this
      refine k3.congr' ?_
      filter_upwards [ev_mem σ, ev_mem t] with N hsN htN
      rw [tail (sol_solves hsN _) hsN htN, sol_start hsN]
    have k4 := k1.sub k2
    rw [sub_zero] at k4
    exact k4.congr fun N => by rw [sub_sub_cancel]; rfl
  -- the form is convex
  have hconv : ∀ {S : Q →L[ℂ] Q}, S.IsPositive → ∀ y : Q, 2 * (⟪S q', y⟫_ℂ).re - (⟪q', S q'⟫_ℂ).re ≤ (⟪y, S y⟫_ℂ).re := fun {S} hS y => by
    have k1 : 0 ≤ (⟪y - q', S (y - q')⟫_ℂ).re := by
      have := hS.re_inner_nonneg_right (y - q')
      exact this
    rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right] at k1
    simp only [Complex.sub_re] at k1
    have k2 := re_swap hS y q'
    have k3 : (⟪S q', y⟫_ℂ).re = (⟪q', S y⟫_ℂ).re := by rw [hS.inner_left_eq_inner_right]
    linarith
  have h4 := weak_tendsto Y h2 h3 (K q')
  have h5 := weak_tendsto Y h2 h3 (U q')
  have hre : Tendsto Complex.re (𝓝 ⟪K q', q'⟫_ℂ) (𝓝 (⟪K q', q'⟫_ℂ).re) := Complex.continuous_re.tendsto _
  have h6 : Tendsto (fun N => (2 * (⟪K q', x N t⟫_ℂ).re - (⟪q', K q'⟫_ℂ).re) + Y.ε t * (2 * (⟪U q', x N t⟫_ℂ).re - (⟪q', U q'⟫_ℂ).re)) (ulf : Filter ℕ)
      (𝓝 ((2 * (⟪K q', q'⟫_ℂ).re - (⟪q', K q'⟫_ℂ).re) + Y.ε t * (2 * (⟪U q', q'⟫_ℂ).re - (⟪q', U q'⟫_ℂ).re))) :=
    ((((Complex.continuous_re.tendsto _).comp h4).const_mul 2).sub_const _).add ((((((Complex.continuous_re.tendsto _).comp h5).const_mul 2).sub_const _)).const_mul _)
  have e2 : (2 * (⟪K q', q'⟫_ℂ).re - (⟪q', K q'⟫_ℂ).re) + Y.ε t * (2 * (⟪U q', q'⟫_ℂ).re - (⟪q', U q'⟫_ℂ).re) = wE Y K U t q' := by
    rw [hK.inner_left_eq_inner_right, hU.inner_left_eq_inner_right, wE]; ring
  rw [e2] at h6
  have cE : Continuous (wE Y K U σ) := (Complex.continuous_re.comp (continuous_id.inner K.continuous)).add (continuous_const.mul (Complex.continuous_re.comp (continuous_id.inner U.continuous)))
  have h7 : Tendsto (fun N => wE Y K U σ (Y.J N (Y.j.emb q))) (ulf : Filter ℕ) (𝓝 (wE Y K U σ q)) := ((cE.tendsto q).comp (Y.J_emb_tendsto q)).mono_left ulf_le
  set B := (C * ‖q‖) ^ 2 * (t - σ) * Real.exp (c * Real.exp (-σ)) with hB
  have hB0 : 0 ≤ B := by have := sub_nonneg.2 ht.1; positivity
  have h8 : ∀ η : ℝ, 0 < η → wE Y K U t q' ≤ wE Y K U σ q * X + η * B := fun η hη => by
    refine le_of_tendsto_of_tendsto h6 ((h7.mul_const X).add_const (η * B)) ?_
    filter_upwards [h1 η hη] with N hN
    have a1 := hconv hK (x N t)
    have a2 := mul_le_mul_of_nonneg_left (hconv hU (x N t)) (Y.nε t)
    have a3 : wE Y K U t (x N t) = (⟪x N t, K (x N t)⟫_ℂ).re + Y.ε t * (⟪x N t, U (x N t)⟫_ℂ).re := rfl
    have a4 : η * (C * ‖q‖) ^ 2 * (t - σ) * Real.exp (c * Real.exp (-σ)) = η * B := by rw [hB]; ring
    linarith
  refine le_of_forall_pos_le_add fun κ hκ => ?_
  refine (h8 (κ / (B + 1)) (by positivity)).trans (add_le_add_right ?_ _)
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  nlinarith

end RH.GravityLaw.RootIILimit

#print axioms RH.GravityLaw.RootIILimit.compact_tail
#print axioms RH.GravityLaw.RootIILimit.evolve_le
