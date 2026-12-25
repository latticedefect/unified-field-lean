import Vendor.Whole.Dec25.RootIILimit.TimesForm

/-!
# The energy of a time-dependent evolution changes only by the work of the coupling

Nothing here speaks of gravity: the statements hold for any `Y : Root.Sys Q H`, a Hamiltonian `r(t) (h(t) − l(t))` given by the form `⟪q, (1 + ε(t) B) q⟫ − ‖q‖²_H`,
and for any closed form with a basis of eigenvectors.

* **`energy_law`**: along the evolution, from any state of the form domain, the form is differentiable in the time and its derivative is `ε'(t) ⟪q(t), B q(t)⟫`. The tree
  had this for the finite approximations (`Sys.energy_deriv`), and for the evolution itself only inequalities (`energy_frozen`, `Sys.exists_form_log`). `path_energy_eq` is the
  integrated form.
* `form_sub`: on bounded sets of the form domain `⟪x, B x⟫` is Lipschitz in the norm of the state space.
* **`hasSum_form`**: the form of `q` is the sum of `1 + λ_k` times the squares of its coefficients. The tree had the inequality (`Spectral.rayleigh_ge`).

Used by name: `Sys`, `energy_deriv`, `Sys.energy`, `tail`, `J_emb_tendsto`, `norm_J_emb` (`Root/Galerkin.lean`), `lim_spec`, `sol_solves`, `V_holder`, `lim_comp`
(`Root/Propagator.lean`), `Sys.exists_form` (`FlowUnique.lean`), `weak_tendsto` (`TimesForm.lean`), `Spectral` (`ManyPoints/Eigenvalues.lean`). New: the statements above.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.GravityLaw.RootIILimit

open Set Filter MeasureTheory RH.GravityLaw.ManyPoints RH.GravityLaw.Root RH.GravityLaw.Root.Sys

open scoped Topology InnerProductSpace ComplexConjugate

universe w

variable {Q : Type*} {H : Type w} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q] [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H]

/-! ## 1. The form in the basis of eigenvectors -/

/-- **The form is the sum of the eigenvalues times the weights of the state.** -/
theorem hasSum_form {j : FormEmb Q H} {M : Q →L[ℂ] Q} (S : Spectral j M) (hM : 1 ≤ M) (q : Q) :
    HasSum (fun k => (1 + S.lam k) * ‖⟪S.e k, j.emb q⟫_ℂ‖ ^ 2) (⟪q, M q⟫_ℂ).re := by
  set c : ℕ → ℂ := fun k => ⟪S.e k, j.emb q⟫_ℂ with hc
  set a : ℕ → ℝ := fun k => (1 + S.lam k) * ‖c k‖ ^ 2 with ha
  have ha0 : ∀ k, 0 ≤ a k := fun k => by have := S.nonneg hM k; positivity
  set w : Finset ℕ → Q := fun s => ∑ k ∈ s, c k • S.φ k with hw
  have hqφ : ∀ k, ⟪q, M (S.φ k)⟫_ℂ = (1 + S.lam k : ℂ) * conj (c k) := fun k => by rw [S.eig, hc, inner_conj_symm]
  have hqw : ∀ s, ⟪q, M (w s)⟫_ℂ = ((∑ k ∈ s, a k : ℝ) : ℂ) := fun s => by
    simp only [hw, ha]
    rw [map_sum, inner_sum]
    push_cast
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul, inner_smul_right, hqφ, ← Complex.mul_conj']
    ring
  have hww : ∀ s, ⟪w s, M (w s)⟫_ℂ = ((∑ k ∈ s, a k : ℝ) : ℂ) := fun s => by
    have h1 : ∀ k ∈ s, ⟪w s, M (S.φ k)⟫_ℂ = (1 + S.lam k : ℂ) * conj (c k) := fun k hk => by
      simp only [hw]
      rw [sum_inner, Finset.sum_eq_single k]
      · rw [inner_smul_left, S.inner_φ, if_pos rfl]; ring
      · intro m _ hm
        rw [inner_smul_left, S.inner_φ, if_neg hm, mul_zero]
      · exact fun h => absurd hk h
    conv_lhs => rw [show M (w s) = ∑ k ∈ s, c k • M (S.φ k) by simp only [hw, map_sum, map_smul]]
    rw [inner_sum]
    simp only [ha]
    push_cast
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [inner_smul_right, h1 k hk, ← Complex.mul_conj']
    ring
  have hwq : ∀ s, ⟪w s, M q⟫_ℂ = ((∑ k ∈ s, a k : ℝ) : ℂ) := fun s => by
    rw [← symm_of_one_le hM, ← inner_conj_symm, hqw, Complex.conj_ofReal]
  have hbes : ∀ s, ∑ k ∈ s, a k ≤ (⟪q, M q⟫_ℂ).re := fun s => by
    have h1 := (sq_nonneg _).trans (norm_sq_le_inner hM (q - w s))
    rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right, hqw, hww, hwq] at h1
    simp only [Complex.sub_re, Complex.ofReal_re] at h1
    linarith
  have sa : Summable a := summable_of_sum_le ha0 hbes
  have hnw : ∀ s, ‖w s‖ ^ 2 ≤ ∑ k ∈ s, a k := fun s => by
    have := norm_sq_le_inner hM (w s)
    rwa [hww, Complex.ofReal_re] at this
  have sw : Summable fun k => c k • S.φ k := by
    rw [summable_iff_vanishing_norm]
    intro δ hδ
    obtain ⟨s, hs⟩ := summable_iff_vanishing_norm.1 sa (δ ^ 2) (by positivity)
    refine ⟨s, fun t ht => ?_⟩
    have h1 := hs t ht
    rw [Real.norm_of_nonneg (Finset.sum_nonneg fun k _ => ha0 k)] at h1
    exact lt_of_pow_lt_pow_left₀ 2 hδ.le ((hnw t).trans_lt h1)
  obtain ⟨W, hW⟩ := sw
  have hWq : W = q := by
    have t1 : HasSum (fun k => c k • S.e k) (j.emb W) := by
      have := hW.mapL j.emb
      simpa only [map_smul, S.emb_φ] using this
    have t2 : HasSum (fun k => c k • S.e k) (j.emb q) := by
      have := S.e.hasSum_repr (j.emb q)
      simpa only [HilbertBasis.repr_apply_apply] using this
    exact j.inj (t1.unique t2)
  rw [hWq] at hW
  have h1 : Tendsto (fun s => (⟪w s, M (w s)⟫_ℂ).re) atTop (𝓝 (⟪q, M q⟫_ℂ).re) :=
    (Complex.continuous_re.tendsto _).comp (Tendsto.inner (𝕜 := ℂ) hW ((M.continuous.tendsto _).comp hW))
  exact h1.congr fun s => by rw [hww, Complex.ofReal_re]

/-! ## 2. The coupling on bounded sets -/

/-- On bounded sets of the form domain the mean of a positive form `⟪v, B q⟫ = ⟪j v, C q⟫` is Lipschitz in the norm of the state space. -/
theorem form_sub {j : FormEmb Q H} {B : Q →L[ℂ] Q} (hB : B.IsPositive) {C : Q →L[ℂ] H} (hC : ∀ v q, ⟪v, B q⟫_ℂ = ⟪j.emb v, C q⟫_ℂ) {x y : Q} {K : ℝ}
    (hx : ‖x‖ ≤ K) (hy : ‖y‖ ≤ K) : |(⟪x, B x⟫_ℂ).re - (⟪y, B y⟫_ℂ).re| ≤ 2 * (‖C‖ * K) * ‖j.emb x - j.emb y‖ := by
  have hs : ∀ u v, ⟪u, B v⟫_ℂ = ⟪C u, j.emb v⟫_ℂ := fun u v => by
    rw [← hB.inner_left_eq_inner_right, ← inner_conj_symm, hC, inner_conj_symm]
  have e : ⟪x, B x⟫_ℂ - ⟪y, B y⟫_ℂ = ⟪j.emb x - j.emb y, C x⟫_ℂ + ⟪C y, j.emb x - j.emb y⟫_ℂ := by
    have h1 : ⟪x, B x⟫_ℂ - ⟪y, B y⟫_ℂ = ⟪x - y, B x⟫_ℂ + ⟪y, B (x - y)⟫_ℂ := by
      rw [inner_sub_left, map_sub, inner_sub_right]; ring
    rw [h1, hC (x - y) x, hs y (x - y), map_sub j.emb]
  rw [← Complex.sub_re, e]
  have hK : ∀ z, ‖z‖ ≤ K → ‖C z‖ ≤ ‖C‖ * K := fun z hz => (C.le_opNorm z).trans (mul_le_mul_of_nonneg_left hz (norm_nonneg _))
  refine (Complex.abs_re_le_norm _).trans ((norm_add_le _ _).trans ?_)
  have h1 := (norm_inner_le_norm (𝕜 := ℂ) (j.emb x - j.emb y) (C x)).trans (mul_le_mul_of_nonneg_left (hK x hx) (norm_nonneg _))
  have h2 := (norm_inner_le_norm (𝕜 := ℂ) (C y) (j.emb x - j.emb y)).trans (mul_le_mul_of_nonneg_right (hK y hy) (norm_nonneg _))
  linarith

variable (Y : Sys Q H) (C : Q →L[ℂ] H) (hC : ∀ v q, ⟪v, Y.B q⟫_ℂ = ⟪Y.j.emb v, C q⟫_ℂ)

/-! ## 3. The evolution -/

section law

variable {s : ℝ} {x : H} {p : ℝ → Q} (hp : ∀ u, Y.j.emb (p u) = Y.V u s x)
include hp

theorem path_from (r u : ℝ) : Y.j.emb (p u) = Y.V u r (Y.j.emb (p r)) := by
  rw [hp, hp, V_apply, V_apply, V_apply, lim_comp]

theorem path_bounded (T : ℝ) : ∃ K : ℝ, 0 ≤ K ∧ ∀ u ∈ Icc (-T) T, ‖p u‖ ≤ K := by
  obtain ⟨D, hD0, hD⟩ := Y.exists_form |T|
  refine ⟨D * ‖p 0‖, by positivity, fun u hu => ?_⟩
  have hu' : u ∈ Icc (-|T|) |T| := ⟨by linarith [le_abs_self T, hu.1], hu.2.trans (le_abs_self T)⟩
  obtain ⟨q', h1, h2⟩ := hD 0 ⟨by linarith [abs_nonneg T], abs_nonneg T⟩ u hu' (p 0)
  obtain rfl : q' = p u := Y.j.inj (h1.trans (path_from Y hp 0 u).symm)
  exact h2

theorem continuous_path : Continuous fun u => Y.j.emb (p u) := by
  rw [funext hp]; exact V_continuous s x

include hC in
/-- The mean of the coupling is continuous along the evolution. -/
theorem continuous_path_coup : Continuous fun u => (⟪p u, Y.B (p u)⟫_ℂ).re := continuous_iff_continuousAt.2 fun t => by
  obtain ⟨K, hK0, hK⟩ := path_bounded Y hp (|t| + 1)
  have ht : ∀ᶠ u in 𝓝 t, u ∈ Icc (-(|t| + 1)) (|t| + 1) :=
    Icc_mem_nhds (by linarith [neg_abs_le t]) (by linarith [le_abs_self t])
  have h1 : Tendsto (fun u => 2 * (‖C‖ * K) * ‖Y.j.emb (p u) - Y.j.emb (p t)‖) (𝓝 t) (𝓝 0) := by
    have := ((((continuous_path Y hp).tendsto t).sub_const (Y.j.emb (p t))).norm).const_mul (2 * (‖C‖ * K))
    simpa using this
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h1
  filter_upwards [ht] with u hu
  exact form_sub Y.posB hC (hK u hu) (hK t ht.self_of_nhds)

/-- The finite approximations converge to the evolution uniformly on bounded intervals of times. -/
theorem unif_approx (r T : ℝ) (hr : r ∈ Icc (-T) T) {η : ℝ} (hη : 0 < η) : ∀ᶠ N : ℕ in (ulf : Filter ℕ), ∀ u ∈ Icc (-T) T,
    ‖Y.j.emb (Y.J N (Y.sol N r (Y.j.emb (p r)) u)) - Y.j.emb (p u)‖ ≤ η := by
  obtain ⟨L, hL0, h1, h2⟩ := V_holder (Y := Y) r T (abs_le.2 hr) (p r)
  set δ := (η / 4) ^ 2 / (L + 1) with hδ
  have hδ0 : 0 < δ := by positivity
  have hLδ : L * δ ≤ (η / 4) ^ 2 := by
    rw [hδ, mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg (η / 4)]
  obtain ⟨F, hFs, hF, hcov⟩ := (isCompact_Icc (a := -T) (b := T)).finite_cover_balls hδ0
  have h3 : ∀ᶠ N : ℕ in (ulf : Filter ℕ), ∀ i ∈ F, ‖Y.sol N r (Y.j.emb (p r)) i - Y.V i r (Y.j.emb (p r))‖ < η / 4 := by
    rw [eventually_all_finite hF]
    intro i _
    have := (tendsto_iff_norm_sub_tendsto_zero.1 (Y.lim_spec i r (Y.j.emb (p r)))).eventually_lt_const (show 0 < η / 4 by positivity)
    exact this
  have h4 : ∀ᶠ N : ℕ in (ulf : Filter ℕ), ‖Y.j.emb (p r) - Y.P N (Y.j.emb (p r))‖ < η / 4 := by
    have h5 := ((tendsto_const_nhds (x := Y.j.emb (p r))).sub (Y.P_tendsto (Y.j.emb (p r)))).norm.mono_left ulf_le
    rw [sub_self, norm_zero] at h5
    exact h5.eventually_lt_const (by positivity)
  filter_upwards [h1, h3, h4, ev_mem T] with N k1 k3 k4 hTN u hu
  have hsub : Icc (-T) T ⊆ Icc (-(N : ℝ)) N := Icc_subset_Icc (neg_le_neg hTN.2) hTN.2
  obtain ⟨i, hi, hui⟩ := mem_iUnion₂.1 (hcov hu)
  have hui : |u - i| < δ := hui
  have hiT := hFs hi
  have sm : ∀ {a : H}, ‖a‖ ^ 2 ≤ L * |u - i| → ‖a‖ ≤ η / 4 := fun {a} h =>
    le_of_sq_le_sq (h.trans ((mul_le_mul_of_nonneg_left hui.le hL0).trans hLδ)) (by positivity)
  have e1 := sm (k1 u hu i hiT)
  have e2 := sm (h2 u hu i hiT)
  have e3 : ‖Y.sol N r (Y.j.emb (p r)) u - Y.P N (Y.sol N r (Y.j.emb (p r)) u)‖ < η / 4 := by
    rw [tail (sol_solves (hsub hr) _) (hsub hr) (hsub hu), sol_start (hsub hr)]; exact k4
  have e4 := k3 i hi
  rw [path_from Y hp r u]
  show ‖Y.P N (Y.sol N r (Y.j.emb (p r)) u) - Y.V u r (Y.j.emb (p r))‖ ≤ η
  set a := Y.sol N r (Y.j.emb (p r)) u
  set b := Y.sol N r (Y.j.emb (p r)) i
  set d := Y.V i r (Y.j.emb (p r))
  set f := Y.V u r (Y.j.emb (p r))
  have e : Y.P N a - f = -(a - Y.P N a) + (a - b) + (b - d) + -(f - d) := by abel
  rw [e]
  have n1 := norm_add_le (-(a - Y.P N a) + (a - b) + (b - d)) (-(f - d))
  have n2 := norm_add_le (-(a - Y.P N a) + (a - b)) (b - d)
  have n3 := norm_add_le (-(a - Y.P N a)) (a - b)
  rw [norm_neg] at n1 n3
  linarith

include hC in
/-- One inequality of the energy law, forward or backward in the time. -/
theorem path_energy_le (r t : ℝ) : (⟪p t, Y.M t (p t)⟫_ℂ).re ≤ (⟪p r, Y.M r (p r)⟫_ℂ).re + ∫ u in r..t, Y.ε' u * (⟪p u, Y.B (p u)⟫_ℂ).re := by
  set T := max |r| |t| with hT
  have hr : r ∈ Icc (-T) T := abs_le.1 (le_max_left _ _)
  have ht : t ∈ Icc (-T) T := abs_le.1 (le_max_right _ _)
  obtain ⟨C₀, hC0, hC₀⟩ := Y.energy T
  obtain ⟨D, hD0, hD⟩ := path_bounded Y hp T
  obtain ⟨c, hc0, hc⟩ := exists_bound_Icc Y.cε' T
  set K := max (C₀ * ‖p r‖) D with hK
  have hK0 : 0 ≤ K := hD0.trans (le_max_right _ _)
  set b : ℝ → ℝ := fun u => (⟪p u, Y.B (p u)⟫_ℂ).re with hb
  have cb : Continuous fun u => Y.ε' u * b u := Y.cε'.mul (continuous_path_coup Y C hC hp)
  set Φ : ℝ → ℝ := fun u => ∫ v in r..u, Y.ε' v * b v with hΦ
  have dΦ : ∀ u, HasDerivAt Φ (Y.ε' u * b u) u := fun u => (cb.integral_hasStrictDerivAt r u).hasDerivAt
  have Φr : Φ r = 0 := intervalIntegral.integral_same
  set y : ℕ → ℝ → Q := fun N u => Y.J N (Y.sol N r (Y.j.emb (p r)) u) with hy
  refine le_of_forall_pos_le_add fun η hη => ?_
  set η₁ := η / (|t - r| + 1) with hη₁
  have hη₁0 : 0 < η₁ := by positivity
  set G := c * (2 * (‖C‖ * K)) with hG
  have hG0 : 0 ≤ G := by positivity
  have hyb : ∀ᶠ N : ℕ in (ulf : Filter ℕ), ∀ u ∈ Icc (-T) T, ‖y N u‖ ≤ K := by
    filter_upwards [ev_mem T, ev_mem r] with N hTN hrN u hu
    exact (hC₀ N N _ r (p r) hTN.2 (sol_solves hrN _) hr (sol_start hrN _) u hu).trans (le_max_left _ _)
  have h1 : ∀ᶠ N : ℕ in (ulf : Filter ℕ), (⟪y N t, Y.M t (y N t)⟫_ℂ).re ≤
      (⟪Y.J N (Y.j.emb (p r)), Y.M r (Y.J N (Y.j.emb (p r)))⟫_ℂ).re + Φ t + η := by
    filter_upwards [ev_mem T, ev_mem r, hyb, unif_approx Y hp r T hr (show 0 < η₁ / (G + 1) by positivity)] with N hTN hrN hN hu
    have hsub : Icc (-T) T ⊆ Icc (-(N : ℝ)) N := Icc_subset_Icc (neg_le_neg hTN.2) hTN.2
    have hd : ∀ u ∈ Icc (-T) T, HasDerivWithinAt (fun u => (⟪y N u, Y.M u (y N u)⟫_ℂ).re - Φ u)
        (Y.ε' u * (⟪y N u, Y.B (y N u)⟫_ℂ).re - Y.ε' u * b u) (Icc (-T) T) u := fun u hu =>
      ((energy_deriv (Y := Y) (sol_solves hrN (Y.j.emb (p r))) (hsub hu)).mono hsub).sub (dΦ u).hasDerivWithinAt
    have hbd : ∀ u ∈ Icc (-T) T, ‖Y.ε' u * (⟪y N u, Y.B (y N u)⟫_ℂ).re - Y.ε' u * b u‖ ≤ η₁ := fun u huT => by
      rw [← mul_sub, norm_mul]
      have k1 := form_sub Y.posB hC (hN u huT) ((hD u huT).trans (le_max_right _ _ : D ≤ K))
      have k2 := k1.trans (mul_le_mul_of_nonneg_left (hu u huT) (by positivity))
      calc ‖Y.ε' u‖ * ‖(⟪y N u, Y.B (y N u)⟫_ℂ).re - b u‖ ≤ c * (2 * (‖C‖ * K) * (η₁ / (G + 1))) :=
            mul_le_mul (hc u huT) k2 (norm_nonneg _) hc0
        _ = G / (G + 1) * η₁ := by rw [hG]; ring
        _ ≤ 1 * η₁ := mul_le_mul_of_nonneg_right ((div_le_one (by positivity)).2 (by linarith)) hη₁0.le
        _ = η₁ := one_mul _
    have h2 := (convex_Icc (-T) T).norm_image_sub_le_of_norm_hasDerivWithin_le hd hbd hr ht
    have h3 := (abs_le.1 h2).2
    beta_reduce at h3
    have h4 : y N r = Y.J N (Y.j.emb (p r)) := by simp only [hy]; rw [sol_start hrN]
    rw [h4, Φr] at h3
    have h5 : η₁ * ‖t - r‖ ≤ η := by
      rw [hη₁, Real.norm_eq_abs, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith [abs_nonneg (t - r)]
    linarith
  have h3 : Tendsto (fun N => Y.j.emb (y N t)) (ulf : Filter ℕ) (𝓝 (Y.j.emb (p t))) := by
    rw [Metric.tendsto_nhds]
    intro δ hδ
    filter_upwards [unif_approx Y hp r T hr (show 0 < δ / 2 by positivity)] with N hN
    rw [dist_eq_norm]
    exact (hN t ht).trans_lt (by linarith)
  have h4 := weak_tendsto Y (hyb.mono fun N h => h t ht) h3 (Y.M t (p t))
  have h5 : ∀ z : Q, 2 * (⟪Y.M t (p t), z⟫_ℂ).re - (⟪p t, Y.M t (p t)⟫_ℂ).re ≤ (⟪z, Y.M t z⟫_ℂ).re := fun z => by
    have k1 := (sq_nonneg ‖z - p t‖).trans (norm_sq_le_inner (Y.oneM t) (z - p t))
    rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right, ← symm_of_one_le (Y.oneM t) (p t) z, ← inner_conj_symm z (Y.M t (p t))] at k1
    simp only [Complex.sub_re, Complex.conj_re] at k1
    linarith
  have h6 : Tendsto (fun N => (⟪Y.J N (Y.j.emb (p r)), Y.M r (Y.J N (Y.j.emb (p r)))⟫_ℂ).re) (ulf : Filter ℕ) (𝓝 (⟪p r, Y.M r (p r)⟫_ℂ).re) :=
    ((Complex.continuous_re.tendsto _).comp ((Y.J_emb_tendsto (p r)).inner (((Y.M r).continuous.tendsto _).comp (Y.J_emb_tendsto (p r))))).mono_left ulf_le
  have h7 : 2 * (⟪Y.M t (p t), p t⟫_ℂ).re - (⟪p t, Y.M t (p t)⟫_ℂ).re ≤ (⟪p r, Y.M r (p r)⟫_ℂ).re + Φ t + η := by
    refine le_of_tendsto_of_tendsto ((((Complex.continuous_re.tendsto _).comp h4).const_mul 2).sub_const _) ((h6.add_const _).add_const _) ?_
    filter_upwards [h1] with N hN
    exact (h5 _).trans hN
  rw [symm_of_one_le (Y.oneM t)] at h7
  linarith

include hC in
/-- **The change of the form along the evolution is the work of the coupling.** -/
theorem path_energy_eq (r t : ℝ) : (⟪p t, Y.M t (p t)⟫_ℂ).re = (⟪p r, Y.M r (p r)⟫_ℂ).re + ∫ u in r..t, Y.ε' u * (⟪p u, Y.B (p u)⟫_ℂ).re := by
  have h1 := path_energy_le Y C hC hp r t
  have h2 := path_energy_le Y C hC hp t r
  rw [intervalIntegral.integral_symm] at h2
  linarith

include hC in
/-- **The energy law of the evolution**: the form is differentiable in the time, with derivative `ε'(t) ⟪q(t), B q(t)⟫`. -/
theorem energy_law (t : ℝ) : HasDerivAt (fun u => (⟪p u, Y.M u (p u)⟫_ℂ).re) (Y.ε' t * (⟪p t, Y.B (p t)⟫_ℂ).re) t := by
  have cb : Continuous fun u => Y.ε' u * (⟪p u, Y.B (p u)⟫_ℂ).re := Y.cε'.mul (continuous_path_coup Y C hC hp)
  rw [funext fun u => path_energy_eq Y C hC hp t u]
  exact ((cb.integral_hasStrictDerivAt t t).hasDerivAt).const_add _

end law

end RH.GravityLaw.RootIILimit

#print axioms RH.GravityLaw.RootIILimit.hasSum_form
#print axioms RH.GravityLaw.RootIILimit.path_energy_eq
#print axioms RH.GravityLaw.RootIILimit.energy_law
