import Vendor.Whole.Dec25.RootIILimit.FlowUnique

/-!
# The velocity of an insertion is controlled by the energy above the lowest one

Nothing here speaks of gravity. `Y : Root.Sys Q H` is a Hamiltonian `r(t) (h(t) − l(t))` that depends on the time, given by its form on the form domain `Q`;
`W` is a unitary operator of `H` that keeps `Q` (`emb ∘ m = W ∘ emb`, `emb ∘ m' = W⁻¹ ∘ emb`).

* `hop Y t`: the bounded operator of the form `h(t) − l(t)` on `Q`; `en Y t q = ⟪q, hop q⟫`: the energy of `q` above the level `l(t)`.
* `polar`: a symmetric form that is at most a positive one on the diagonal is at most the mean of its two values off the diagonal.
* **`overlap_le`**: for two solutions `u`, `v` of the weak equation the overlap `⟪u, W v⟫` moves at most at the rate `|r| ‖⟪m' u, hop v⟫ − ⟪u, hop m v⟫‖`, the
  matrix element of the commutator `[H(t), W]`.
* **`comm_le`**: if `h ≥ l`, and `W`, `W⁻¹` together raise the energy by at most `2 γ` (`en (m q) + en (m' q) ≤ 2 en q + 2 γ ‖q‖²`), that matrix element is at
  most `3 (en u + en v) + 4 γ (‖u‖² + ‖v‖²)`. Only the energy above the level `l` enters: the zero-point energy, which grows with the number of points, does not.
* **`energy_frozen`**: when the coupling does not depend on the time the energy above the level does not grow along the evolution.

Used by name: `Sys` and its bounds (`Root/Galerkin.lean`), `Sys.V`, `Sys.sol` (`Root/Propagator.lean`), `Sys.WeakAt`, `symm_C`, `exists_of_bounded`,
`J_P_le` (`FlowUnique.lean`). New: the statements above.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.GravityLaw.RootIILimit

open Set Filter MeasureTheory RH.GravityLaw.ManyPoints RH.GravityLaw.Root RH.GravityLaw.Root.Sys

open scoped Topology InnerProductSpace ComplexConjugate

universe w

/-! ## 1. Polarisation -/

/-- **A symmetric form bounded on the diagonal by a positive one is bounded off the diagonal by the mean of its values.** -/
theorem polar {Q : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] {K D : Q →L[ℂ] Q} (hK : ∀ p q, ⟪K p, q⟫_ℂ = ⟪p, K q⟫_ℂ)
    (h : ∀ x, |(⟪x, K x⟫_ℂ).re| ≤ (⟪x, D x⟫_ℂ).re) (p q : Q) :
    ‖⟪p, K q⟫_ℂ‖ ≤ ((⟪p, D p⟫_ℂ).re + (⟪q, D q⟫_ℂ).re) / 2 := by
  obtain ⟨c, hc, e⟩ : ∃ c : ℂ, ‖c‖ = 1 ∧ c * ⟪p, K q⟫_ℂ = (‖⟪p, K q⟫_ℂ‖ : ℂ) := by
    by_cases h0 : ⟪p, K q⟫_ℂ = 0
    · exact ⟨1, norm_one, by rw [h0]; simp⟩
    · have hn : (‖⟪p, K q⟫_ℂ‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 h0
      refine ⟨conj ⟪p, K q⟫_ℂ / ‖⟪p, K q⟫_ℂ‖, ?_, ?_⟩
      · rw [norm_div, RCLike.norm_conj, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 h0)]
      · rw [div_mul_eq_mul_div, Complex.conj_mul', div_eq_iff hn]; ring
  have k1 : (⟪p + c • q, K (p + c • q)⟫_ℂ).re - (⟪p - c • q, K (p - c • q)⟫_ℂ).re = 4 * ‖⟪p, K q⟫_ℂ‖ := by
    have a1 : ⟪p, K (c • q)⟫_ℂ = (‖⟪p, K q⟫_ℂ‖ : ℂ) := by rw [map_smul, inner_smul_right, e]
    have a2 : ⟪c • q, K p⟫_ℂ = (‖⟪p, K q⟫_ℂ‖ : ℂ) := by rw [← hK, ← inner_conj_symm, a1, Complex.conj_ofReal]
    have a3 : ⟪p + c • q, K (p + c • q)⟫_ℂ - ⟪p - c • q, K (p - c • q)⟫_ℂ = 4 * (‖⟪p, K q⟫_ℂ‖ : ℂ) := by
      rw [map_add, map_sub]
      simp only [inner_add_left, inner_add_right, inner_sub_left, inner_sub_right, a1, a2]
      ring
    have := congrArg Complex.re a3
    rw [Complex.sub_re] at this
    rw [this]
    simp
  have k2 : (⟪p + c • q, D (p + c • q)⟫_ℂ).re + (⟪p - c • q, D (p - c • q)⟫_ℂ).re = 2 * ((⟪p, D p⟫_ℂ).re + (⟪q, D q⟫_ℂ).re) := by
    have b1 : ⟪c • q, D (c • q)⟫_ℂ = ⟪q, D q⟫_ℂ := by
      rw [map_smul, inner_smul_left, inner_smul_right, ← mul_assoc, Complex.conj_mul', hc]; simp
    have b2 : ⟪p + c • q, D (p + c • q)⟫_ℂ + ⟪p - c • q, D (p - c • q)⟫_ℂ = 2 * (⟪p, D p⟫_ℂ + ⟪q, D q⟫_ℂ) := by
      rw [map_add, map_sub]
      simp only [inner_add_left, inner_add_right, inner_sub_left, inner_sub_right, b1]
      ring
    have := congrArg Complex.re b2
    rw [Complex.add_re] at this
    rw [this]
    simp
  have h1 := (abs_le.1 (h (p + c • q))).2
  have h2 := (abs_le.1 (h (p - c • q))).1
  linarith

variable {Q : Type*} {H : Type w} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q] [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H] (Y : Sys Q H)

/-! ## 2. The form above the level -/

/-- The operator on the form domain of the form `h(t) − l(t)`. -/
def hop (t : ℝ) : Q →L[ℂ] Q := Y.M t - ((1 + Y.l t : ℝ) : ℂ) • (ContinuousLinearMap.adjoint Y.j.emb ∘L Y.j.emb)

theorem inner_hop (t : ℝ) (p q : Q) : ⟪p, hop Y t q⟫_ℂ = ⟪p, Y.M t q⟫_ℂ - ((1 + Y.l t : ℝ) : ℂ) * ⟪Y.j.emb p, Y.j.emb q⟫_ℂ := by
  rw [hop, sub_apply, smul_apply, inner_sub_right, inner_smul_right, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.adjoint_inner_right]

theorem hop_symm (t : ℝ) (p q : Q) : ⟪hop Y t p, q⟫_ℂ = ⟪p, hop Y t q⟫_ℂ := by
  rw [← inner_conj_symm, inner_hop, inner_hop, map_sub, map_mul, Complex.conj_ofReal, inner_conj_symm, inner_conj_symm, symm_of_one_le (Y.oneM t)]

theorem continuous_hop : Continuous (hop Y) :=
  Y.cM.sub ((Complex.continuous_ofReal.comp (continuous_const.add Y.cl)).smul continuous_const)

/-- **The energy above the level `l(t)`**, of a vector of the form domain. -/
def en (t : ℝ) (q : Q) : ℝ := (⟪q, hop Y t q⟫_ℂ).re

theorem en_eq (t : ℝ) (q : Q) : en Y t q = (⟪q, Y.M t q⟫_ℂ).re - (1 + Y.l t) * ‖Y.j.emb q‖ ^ 2 := by
  have h : (⟪Y.j.emb q, Y.j.emb q⟫_ℂ).re = ‖Y.j.emb q‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) _
  rw [en, inner_hop, Complex.sub_re, Complex.re_ofReal_mul, h]

/-! ## 3. The commutator -/

section comm

variable {W : H ≃ₗᵢ[ℂ] H} {m m' : Q →L[ℂ] Q} (hm : ∀ q, Y.j.emb (m q) = W (Y.j.emb q)) (hm' : ∀ q, Y.j.emb (m' q) = W.symm (Y.j.emb q))
include hm hm'

/-- **The commutator of the Hamiltonian with a unitary operator that raises the energy little is bounded by the energy above the level.** -/
theorem comm_le {t γ : ℝ} (hγ : 0 ≤ γ) (hpos : ∀ q, 0 ≤ en Y t q) (hW : ∀ q, en Y t (m q) + en Y t (m' q) ≤ 2 * en Y t q + 2 * γ * ‖Y.j.emb q‖ ^ 2)
    (p q : Q) : ‖⟪m' p, hop Y t q⟫_ℂ - ⟪p, hop Y t (m q)⟫_ℂ‖ ≤
      3 * (en Y t p + en Y t q) + 4 * γ * (‖Y.j.emb p‖ ^ 2 + ‖Y.j.emb q‖ ^ 2) := by
  have hmm : m (m' p) = p := Y.j.inj (by rw [hm, hm', LinearIsometryEquiv.apply_symm_apply])
  set K : Q →L[ℂ] Q := hop Y t - ContinuousLinearMap.adjoint m ∘L hop Y t ∘L m with hK
  set D : Q →L[ℂ] Q := (3 : ℂ) • hop Y t + ((2 * γ : ℝ) : ℂ) • (ContinuousLinearMap.adjoint Y.j.emb ∘L Y.j.emb) with hD
  have iK : ∀ x y, ⟪x, K y⟫_ℂ = ⟪x, hop Y t y⟫_ℂ - ⟪m x, hop Y t (m y)⟫_ℂ := fun x y => by
    rw [hK, sub_apply, inner_sub_right, ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right,
      ContinuousLinearMap.comp_apply]
  have iD : ∀ x, (⟪x, D x⟫_ℂ).re = 3 * en Y t x + 2 * γ * ‖Y.j.emb x‖ ^ 2 := fun x => by
    have h : (⟪Y.j.emb x, Y.j.emb x⟫_ℂ).re = ‖Y.j.emb x‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) _
    have h3 : (3 : ℂ) = ((3 : ℝ) : ℂ) := by norm_num
    rw [hD, add_apply, smul_apply, smul_apply, inner_add_right, inner_smul_right, inner_smul_right, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.adjoint_inner_right, Complex.add_re, h3, Complex.re_ofReal_mul, Complex.re_ofReal_mul, h, en]
  have sK : ∀ x y, ⟪K x, y⟫_ℂ = ⟪x, K y⟫_ℂ := fun x y => by
    rw [← inner_conj_symm, iK, iK, map_sub, ← hop_symm, ← hop_symm, inner_conj_symm, inner_conj_symm]
  have key := polar sK (D := D) (fun x => by
    rw [iK, iD, Complex.sub_re]
    change |en Y t x - en Y t (m x)| ≤ _
    have h1 := hW x
    have h2 := hpos (m x)
    have h3 := hpos (m' x)
    have h4 := hpos x
    have h5 : 0 ≤ 2 * γ * ‖Y.j.emb x‖ ^ 2 := by positivity
    rw [abs_le]
    constructor <;> linarith) (m' p) q
  rw [iK, hmm, iD, iD] at key
  refine key.trans ?_
  have h1 := hW p
  have h2 := hpos (m p)
  have h3 : ‖Y.j.emb (m' p)‖ = ‖Y.j.emb p‖ := by rw [hm', LinearIsometryEquiv.norm_map]
  have h4 := hpos q
  have h5 : 0 ≤ γ * ‖Y.j.emb q‖ ^ 2 := by positivity
  rw [h3]
  linarith

end comm

/-! ## 4. The overlap of two solutions through a unitary operator -/

/-- The first components of vectors that converge in the form domain converge there. -/
theorem J_emb_tendsto' {x : ℕ → Q} {q : Q} (hx : Tendsto x atTop (𝓝 q)) : Tendsto (fun N => Y.J N (Y.j.emb (x N))) atTop (𝓝 q) := by
  have h1 : Tendsto (fun N => Y.J N (Y.j.emb (x N - q))) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun N => Y.norm_J_emb N _) ?_
    simpa using (hx.sub_const q).norm
  have h2 := h1.add (Y.J_emb_tendsto q)
  rw [zero_add] at h2
  exact h2.congr fun N => by rw [← map_add, ← map_add, sub_add_cancel]

section overlap

variable (C : Q →L[ℂ] H) (hC : ∀ v q, ⟪v, Y.B q⟫_ℂ = ⟪Y.j.emb v, C q⟫_ℂ)

/-- The velocity of the component number `k` in the weak equation. -/
def velC (u : ℝ → H) (k : ℕ) (t : ℝ) : ℂ :=
  -Complex.I * (Y.r t : ℂ) * (((Y.S.lam k - Y.l t : ℝ) : ℂ) * ⟪Y.S.e k, u t⟫_ℂ + (Y.ε t : ℂ) * ⟪C (Y.S.φ k), u t⟫_ℂ)

theorem continuous_velC {u : ℝ → H} (cu : Continuous u) (k : ℕ) : Continuous (velC Y C u k) := by
  have a1 := Complex.continuous_ofReal.comp Y.cr
  have a2 := Complex.continuous_ofReal.comp Y.cε
  have a3 : Continuous fun t => ((Y.S.lam k - Y.l t : ℝ) : ℂ) := Complex.continuous_ofReal.comp (continuous_const.sub Y.cl)
  exact (continuous_const.mul a1).mul ((a3.mul (continuous_const.inner cu)).add (a2.mul (continuous_const.inner cu)))

/-- The velocity of the first `N` components. -/
def velP (u : ℝ → H) (N : ℕ) (t : ℝ) : H := ∑ k ∈ Finset.range N, velC Y C u k t • Y.S.e k

include hC in
/-- Against a vector it is the form at its first `N` components. -/
theorem inner_velP {u : ℝ → H} {t : ℝ} {p : Q} (hp : Y.j.emb p = u t) (N : ℕ) (x : H) :
    ⟪x, velP Y C u N t⟫_ℂ = -Complex.I * (Y.r t : ℂ) * ⟪Y.J N x, hop Y t p⟫_ℂ := by
  rw [velP, inner_sum, J_apply, sum_inner, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have h1 : ⟪Y.S.φ k, p⟫_ℂ = (1 + Y.S.lam k : ℂ) * ⟪Y.S.e k, u t⟫_ℂ := by
    rw [← inner_conj_symm, eig, map_mul, inner_conj_symm, hp]
    congr 1
    rw [map_add, map_one, Complex.conj_ofReal]
  have h2 : ⟪Y.S.φ k, Y.B p⟫_ℂ = ⟪C (Y.S.φ k), u t⟫_ℂ := by rw [hC, Y.symm_C C hC, hp]
  rw [inner_smul_right, inner_smul_left, inner_conj_symm, inner_hop, inner_pert, h1, h2, Y.S.emb_φ, hp, velC]
  push_cast
  ring

include hC in
/-- **The overlap of two solutions through a unitary operator that keeps the form domain** moves at most at the rate of the matrix element of its commutator with
the Hamiltonian. -/
theorem overlap_le {W : H ≃ₗᵢ[ℂ] H} {m m' : Q →L[ℂ] Q} (hm : ∀ q, Y.j.emb (m q) = W (Y.j.emb q)) (hm' : ∀ q, Y.j.emb (m' q) = W.symm (Y.j.emb q))
    {u v : ℝ → H} (cu : Continuous u) (cv : Continuous v) (hu : Y.WeakAt C u) (hv : Y.WeakAt C v) {s t D K : ℝ}
    (hDu : ∀ r ∈ uIcc s t, ∃ q, Y.j.emb q = u r ∧ ‖q‖ ≤ D) (hDv : ∀ r ∈ uIcc s t, ∃ q, Y.j.emb q = v r ∧ ‖q‖ ≤ D)
    (hK : ∀ r ∈ uIcc s t, ∀ p q, Y.j.emb p = u r → Y.j.emb q = v r → |Y.r r| * ‖⟪m' p, hop Y r q⟫_ℂ - ⟪p, hop Y r (m q)⟫_ℂ‖ ≤ K) :
    ‖⟪u t, W (v t)⟫_ℂ - ⟪u s, W (v s)⟫_ℂ‖ ≤ K * |t - s| := by
  let Wc : H →L[ℂ] H := W.toContinuousLinearEquiv.toContinuousLinearMap
  have hWc : ∀ x, Wc x = W x := fun _ => rfl
  have hadj : ∀ x y, ⟪x, W y⟫_ℂ = ⟪W.symm x, y⟫_ℂ := fun x y => by
    rw [← W.inner_map_map (W.symm x), LinearIsometryEquiv.apply_symm_apply]
  have dP : ∀ {u : ℝ → H}, Y.WeakAt C u → ∀ N r, HasDerivAt (fun r => Y.P N (u r)) (velP Y C u N r) r := fun {u} hu N r => by
    have e : (fun r => Y.P N (u r)) = fun r => ∑ k ∈ Finset.range N, ⟪Y.S.e k, u r⟫_ℂ • Y.S.e k := funext fun r => Y.P_apply N _
    rw [e]
    exact HasDerivAt.fun_sum fun k _ => (hu k r).smul_const (Y.S.e k)
  have cP : ∀ {u : ℝ → H}, Continuous u → ∀ N, Continuous (velP Y C u N) := fun {u} cu N =>
    continuous_finsetSum _ fun k _ => (continuous_velC Y C cu k).smul continuous_const
  set F : ℕ → ℝ → ℂ := fun N r => ⟪Y.P N (u r), Wc (Y.P N (v r))⟫_ℂ with hF
  set F' : ℕ → ℝ → ℂ := fun N r => ⟪Y.P N (u r), Wc (velP Y C v N r)⟫_ℂ + ⟪velP Y C u N r, Wc (Y.P N (v r))⟫_ℂ with hF'
  have hder : ∀ N r, HasDerivAt (F N) (F' N r) r := fun N r => by
    have h1 : HasDerivAt (fun r => Wc (Y.P N (v r))) (Wc (velP Y C v N r)) r :=
      (Wc.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt r (dP hv N r)
    exact (dP hu N r).inner ℂ h1
  have cF' : ∀ N, Continuous (F' N) := fun N =>
    (((Y.P N).continuous.comp cu).inner (Wc.continuous.comp (cP cv N))).add ((cP cu N).inner (Wc.continuous.comp ((Y.P N).continuous.comp cv)))
  have hint : ∀ N, ∫ r in s..t, F' N r = F N t - F N s := fun N =>
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hder N r) ((cF' N).intervalIntegrable _ _)
  -- the velocity through the form
  have hval : ∀ N r p q, Y.j.emb p = u r → Y.j.emb q = v r → F' N r = -Complex.I * (Y.r r : ℂ) *
      (⟪Y.J N (Y.j.emb (m' (Y.J N (Y.j.emb p)))), hop Y r q⟫_ℂ - ⟪p, hop Y r (Y.J N (Y.j.emb (m (Y.J N (Y.j.emb q)))))⟫_ℂ) := fun N r p q hp hq => by
    have a1 : ⟪Y.P N (u r), Wc (velP Y C v N r)⟫_ℂ = -Complex.I * (Y.r r : ℂ) * ⟪Y.J N (Y.j.emb (m' (Y.J N (Y.j.emb p)))), hop Y r q⟫_ℂ := by
      rw [hWc, hadj, inner_velP Y C hC hq, hm', hp]; rfl
    have a2 : ⟪velP Y C u N r, Wc (Y.P N (v r))⟫_ℂ = Complex.I * (Y.r r : ℂ) * ⟪p, hop Y r (Y.J N (Y.j.emb (m (Y.J N (Y.j.emb q)))))⟫_ℂ := by
      rw [← inner_conj_symm, inner_velP Y C hC hp, map_mul, inner_conj_symm, hop_symm, map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal, hm, hq,
        neg_neg]
      rfl
    show ⟪Y.P N (u r), Wc (velP Y C v N r)⟫_ℂ + ⟪velP Y C u N r, Wc (Y.P N (v r))⟫_ℂ = _
    rw [a1, a2]; ring
  choose! p hp hpD using hDu
  choose! q hq hqD using hDv
  set G : ℝ → ℂ := fun r => -Complex.I * (Y.r r : ℂ) * (⟪m' (p r), hop Y r (q r)⟫_ℂ - ⟪p r, hop Y r (m (q r))⟫_ℂ) with hG
  have hGK : ∀ r ∈ uIcc s t, ‖G r‖ ≤ K := fun r hr => by
    rw [hG, norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    exact hK r hr _ _ (hp r hr) (hq r hr)
  obtain ⟨b, hb⟩ := (isCompact_uIcc (a := s) (b := t)).exists_bound_of_continuousOn (f := fun r => (Y.r r : ℂ) • hop Y r)
    ((Complex.continuous_ofReal.comp Y.cr).smul (continuous_hop Y)).continuousOn
  have hD0 : 0 ≤ D := (norm_nonneg _).trans (hpD s left_mem_uIcc)
  have hb0 : 0 ≤ b := (norm_nonneg _).trans (hb s left_mem_uIcc)
  have hlim : Tendsto (fun N => ∫ r in s..t, F' N r) atTop (𝓝 (∫ r in s..t, G r)) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => b * (‖m'‖ * D * D + D * (‖m‖ * D)))
      (Eventually.of_forall fun N => (cF' N).aestronglyMeasurable) (Eventually.of_forall fun N => ae_of_all _ fun r hr => ?_)
      intervalIntegrable_const (ae_of_all _ fun r hr => ?_)
    · have hr := uIoc_subset_uIcc hr
      have e : F' N r = -Complex.I * (⟪Y.J N (Y.j.emb (m' (Y.J N (Y.j.emb (p r))))), ((Y.r r : ℂ) • hop Y r) (q r)⟫_ℂ -
          ⟪p r, ((Y.r r : ℂ) • hop Y r) (Y.J N (Y.j.emb (m (Y.J N (Y.j.emb (q r))))))⟫_ℂ) := by
        rw [hval N r _ _ (hp r hr) (hq r hr), smul_apply, smul_apply, inner_smul_right, inner_smul_right]
        ring
      have n1 : ∀ (M : Q →L[ℂ] Q) (x : Q), ‖x‖ ≤ D → ‖Y.J N (Y.j.emb (M (Y.J N (Y.j.emb x))))‖ ≤ ‖M‖ * D := fun M x hx =>
        (Y.norm_J_emb N _).trans ((M.le_opNorm _).trans (mul_le_mul_of_nonneg_left ((Y.norm_J_emb N x).trans hx) (norm_nonneg _)))
      have n2 : ∀ x y : Q, ‖⟪x, ((Y.r r : ℂ) • hop Y r) y⟫_ℂ‖ ≤ b * (‖x‖ * ‖y‖) := fun x y => by
        refine (norm_inner_le_norm _ _).trans ?_
        have := ((((Y.r r : ℂ) • hop Y r).le_opNorm y).trans (mul_le_mul_of_nonneg_right (hb r hr) (norm_nonneg _)))
        calc ‖x‖ * ‖((Y.r r : ℂ) • hop Y r) y‖ ≤ ‖x‖ * (b * ‖y‖) := mul_le_mul_of_nonneg_left this (norm_nonneg _)
          _ = _ := by ring
      rw [e, norm_mul, norm_neg, Complex.norm_I, one_mul, mul_add]
      refine (norm_sub_le _ _).trans (add_le_add ((n2 _ _).trans ?_) ((n2 _ _).trans ?_))
      · exact mul_le_mul_of_nonneg_left (mul_le_mul (n1 m' _ (hpD r hr)) (hqD r hr) (norm_nonneg _) (by positivity)) hb0
      · exact mul_le_mul_of_nonneg_left (mul_le_mul (hpD r hr) (n1 m _ (hqD r hr)) (norm_nonneg _) hD0) hb0
    · have hr := uIoc_subset_uIcc hr
      have k1 := J_emb_tendsto' Y ((m'.continuous.tendsto _).comp (Y.J_emb_tendsto (p r)))
      have k2 := J_emb_tendsto' Y ((m.continuous.tendsto _).comp (Y.J_emb_tendsto (q r)))
      have k3 := ((k1.inner (𝕜 := ℂ) (tendsto_const_nhds (x := hop Y r (q r)))).sub
        ((tendsto_const_nhds (x := p r)).inner (𝕜 := ℂ) (((hop Y r).continuous.tendsto _).comp k2))).const_mul (-Complex.I * (Y.r r : ℂ))
      exact k3.congr fun N => (hval N r _ _ (hp r hr) (hq r hr)).symm
  have hend : ∀ r, Tendsto (fun N => F N r) atTop (𝓝 ⟪u r, W (v r)⟫_ℂ) := fun r =>
    (Y.P_tendsto (u r)).inner ((Wc.continuous.tendsto _).comp (Y.P_tendsto (v r)))
  have h1 := tendsto_nhds_unique (((hend t).sub (hend s)).congr fun N => (hint N).symm) hlim
  rw [h1]
  exact intervalIntegral.norm_integral_le_of_norm_le_const fun r hr => hGK r (uIoc_subset_uIcc hr)

end overlap

/-! ## 5. The energy when the coupling does not depend on the time -/

/-- A bounded sequence of the form domain whose images converge to that of `q` converges weakly to `q`. -/
theorem weak_tendsto {α : Type*} {l : Filter α} {x : α → Q} {q : Q} {C : ℝ} (hC : ∀ᶠ a in l, ‖x a‖ ≤ C)
    (hx : Tendsto (fun a => Y.j.emb (x a)) l (𝓝 (Y.j.emb q))) (z : Q) : Tendsto (fun a => ⟪z, x a⟫_ℂ) l (𝓝 ⟪z, q⟫_ℂ) := by
  have hd : Dense (LinearMap.range (ContinuousLinearMap.adjoint Y.j.emb : H →ₗ[ℂ] Q) : Set Q) := by
    rw [Submodule.dense_iff_topologicalClosure_eq_top, Submodule.topologicalClosure_eq_top_iff, eq_bot_iff]
    intro y hy
    rw [Submodule.mem_orthogonal] at hy
    refine Y.j.inj ?_
    rw [map_zero]
    refine ext_inner_left ℂ fun g => ?_
    rw [inner_zero_right, ← ContinuousLinearMap.adjoint_inner_left]
    exact hy _ ⟨g, rfl⟩
  rw [Metric.tendsto_nhds]
  intro η hη
  set c := |C| + ‖q‖ + 1 with hc
  have hc0 : 0 < c := by positivity
  obtain ⟨_, hz, ⟨g, rfl⟩⟩ := Metric.dense_iff.1 hd z (η / (4 * c)) (by positivity)
  have hz : ‖ContinuousLinearMap.adjoint Y.j.emb g - z‖ < η / (4 * c) := by rw [← dist_eq_norm]; exact hz
  have h1 : Tendsto (fun a => ⟪g, Y.j.emb (x a)⟫_ℂ) l (𝓝 ⟪g, Y.j.emb q⟫_ℂ) := tendsto_const_nhds.inner hx
  filter_upwards [hC, Metric.tendsto_nhds.1 h1 (η / 2) (by positivity)] with a h2 h3
  have e : ⟪z, x a⟫_ℂ - ⟪z, q⟫_ℂ = (⟪g, Y.j.emb (x a)⟫_ℂ - ⟪g, Y.j.emb q⟫_ℂ) - ⟪ContinuousLinearMap.adjoint Y.j.emb g - z, x a - q⟫_ℂ := by
    rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.adjoint_inner_left, inner_sub_left, inner_sub_right, inner_sub_right]
    ring
  rw [dist_eq_norm] at h3 ⊢
  rw [e]
  have h4 : ‖x a - q‖ ≤ c := (norm_sub_le _ _).trans (by linarith [le_abs_self C])
  have h5 : ‖⟪ContinuousLinearMap.adjoint Y.j.emb g - z, x a - q⟫_ℂ‖ ≤ η / 4 := by
    refine (norm_inner_le_norm _ _).trans ((mul_le_mul hz.le h4 (norm_nonneg _) (by positivity)).trans (le_of_eq ?_))
    field_simp
  have h6 := norm_sub_le (⟪g, Y.j.emb (x a)⟫_ℂ - ⟪g, Y.j.emb q⟫_ℂ) ⟪ContinuousLinearMap.adjoint Y.j.emb g - z, x a - q⟫_ℂ
  linarith

/-- **With a coupling and a level that do not depend on the time the energy above the level does not grow.** The rate may depend on the time. -/
theorem energy_frozen (h0 : ∀ t, Y.ε' t = 0) (hl : ∀ s t, Y.l s = Y.l t) (s t : ℝ) (q : Q) :
    ∃ q', Y.j.emb q' = Y.V t s (Y.j.emb q) ∧ en Y t q' ≤ en Y s q := by
  set T := max |s| |t| with hT
  have hs : s ∈ Icc (-T) T := abs_le.1 (le_max_left _ _)
  have ht : t ∈ Icc (-T) T := abs_le.1 (le_max_right _ _)
  have hM : ∀ a b, Y.M a = Y.M b := fun a b => by
    have : Y.ε a = Y.ε b := is_const_of_deriv_eq_zero (fun x => (Y.dε x).differentiableAt) (fun x => by rw [(Y.dε x).deriv, h0]) a b
    show pert Y.B (Y.ε a) = pert Y.B (Y.ε b)
    rw [this]
  obtain ⟨C, hC0, hC⟩ := Y.energy T
  obtain ⟨_, _, hform⟩ := Y.exists_form T
  obtain ⟨q', e1, -⟩ := hform s hs t ht q
  refine ⟨q', e1, ?_⟩
  set x : ℕ → Q := fun N => Y.J N (Y.sol N s (Y.j.emb q) t) with hx
  -- the energy of the finite solutions is constant
  have h1 : ∀ᶠ N : ℕ in (ulf : Filter ℕ), (⟪x N, Y.M t (x N)⟫_ℂ).re = (⟪Y.J N (Y.j.emb q), Y.M t (Y.J N (Y.j.emb q))⟫_ℂ).re := by
    filter_upwards [ev_mem s, ev_mem t] with N hsN htN
    have hd := fun y hy => energy_deriv (Y := Y) (sol_solves hsN (Y.j.emb q)) (t := y) hy
    have h2 := (convex_Icc (-(N : ℝ)) N).norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0) hd
      (fun y _ => by rw [h0, zero_mul, norm_zero]) hsN htN
    rw [zero_mul] at h2
    have h3 := sub_eq_zero.1 (norm_le_zero_iff.1 h2)
    beta_reduce at h3
    rw [sol_start hsN, hM s t] at h3
    exact h3
  have h2 : ∀ᶠ N : ℕ in (ulf : Filter ℕ), ‖x N‖ ≤ C * ‖q‖ := by
    filter_upwards [ev_mem T, ev_mem s] with N hTN hsN
    exact hC N N _ s q hTN.2 (sol_solves hsN _) hs (sol_start hsN _) t ht
  have h3 : Tendsto (fun N => Y.j.emb (x N)) (ulf : Filter ℕ) (𝓝 (Y.j.emb q')) := by
    rw [e1]
    have k1 := Y.lim_spec t s (Y.j.emb q)
    have k2 : Tendsto (fun N => Y.sol N s (Y.j.emb q) t - Y.P N (Y.sol N s (Y.j.emb q) t)) (ulf : Filter ℕ) (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have k3 : Tendsto (fun N => ‖Y.j.emb q - Y.P N (Y.j.emb q)‖) (ulf : Filter ℕ) (𝓝 0) := by
        have := ((tendsto_const_nhds (x := Y.j.emb q)).sub (Y.P_tendsto (Y.j.emb q))).norm.mono_left ulf_le
        simpa using this
      refine k3.congr' ?_
      filter_upwards [ev_mem s, ev_mem t] with N hsN htN
      rw [tail (sol_solves hsN _) hsN htN, sol_start hsN]
    have k4 := k1.sub k2
    rw [sub_zero] at k4
    exact k4.congr fun N => by rw [sub_sub_cancel]; rfl
  have h4 := weak_tendsto Y h2 h3 (Y.M t q')
  -- the form is convex
  have h5 : ∀ y : Q, 2 * (⟪Y.M t q', y⟫_ℂ).re - (⟪q', Y.M t q'⟫_ℂ).re ≤ (⟪y, Y.M t y⟫_ℂ).re := fun y => by
    have k1 := (sq_nonneg ‖y - q'‖).trans (norm_sq_le_inner (Y.oneM t) (y - q'))
    rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right, ← symm_of_one_le (Y.oneM t) q' y, ← inner_conj_symm y (Y.M t q')] at k1
    simp only [Complex.sub_re, Complex.conj_re] at k1
    linarith
  have h6 : Tendsto (fun N => (⟪Y.J N (Y.j.emb q), Y.M t (Y.J N (Y.j.emb q))⟫_ℂ).re) (ulf : Filter ℕ) (𝓝 (⟪q, Y.M t q⟫_ℂ).re) :=
    ((Complex.continuous_re.tendsto _).comp ((Y.J_emb_tendsto q).inner (((Y.M t).continuous.tendsto _).comp (Y.J_emb_tendsto q)))).mono_left ulf_le
  have h7 : 2 * (⟪Y.M t q', q'⟫_ℂ).re - (⟪q', Y.M t q'⟫_ℂ).re ≤ (⟪q, Y.M t q⟫_ℂ).re := by
    refine le_of_tendsto_of_tendsto ((((Complex.continuous_re.tendsto _).comp h4).const_mul 2).sub_const _) h6 ?_
    filter_upwards [h1] with N hN
    rw [← hN]
    exact h5 _
  rw [symm_of_one_le (Y.oneM t)] at h7
  rw [en_eq, en_eq, e1, LinearIsometryEquiv.norm_map, hl s t, hM s t]
  linarith

end RH.GravityLaw.RootIILimit

#print axioms RH.GravityLaw.RootIILimit.overlap_le
#print axioms RH.GravityLaw.RootIILimit.comm_le
#print axioms RH.GravityLaw.RootIILimit.energy_frozen
