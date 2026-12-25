import Vendor.Whole.Dec24.GravityLaw.Root.LatticeFlow

/-!
# The evolution of a time-dependent Hamiltonian is unique

`Root.IsLatticeFlow` asks of `V` only the weak equation `i d/dt ⟪f, V t σ x⟫ = ⟪H(t) f, V t σ x⟫`, `f` in a fixed domain. Here: this
determines `V`.

* `Sys.exists_form`: the evolution of `Root.Sys.exists_flow` keeps the form domain, with a bound of the form norm on every interval of times.
* `Sys.weak_unique`: a continuous solution `u` of the weak equation against the eigenvectors has a constant product with every solution
  that stays in the form domain.
* **`flow_unique`**: two evolutions with `IsLatticeFlow` for couplings with `eps` of class `C¹` and continuous `rate` are equal.
  `gowdyFlow_unique`: in particular for the couplings `gRen Z ħ`, `cCl ħ` of the Gowdy metric.
* **`flow_translation`**: so the evolution commutes with the translation of the circle by one step of the lattice.

Used by name: `Sys` and its bounds (`Root/Galerkin.lean`: `energy`, `J_emb_tendsto`, `norm_J_emb`, `inner_J`), `Sys.V`, `Sys.weak`
(`Root/Propagator.lean`), `ham_dom`, `coup_exists` (`Root/LatticeDomain.lean`), `ham_perm` (`ManyPoints/Shift.lean`).
New: the statements above; the tree had existence only.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.GravityLaw.Root.Sys

open Set Filter MeasureTheory RH.GravityLaw.ManyPoints

open scoped Topology InnerProductSpace ComplexConjugate

universe w

variable {Q : Type*} {H : Type w} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q] [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H] (Y : Sys Q H)

/-! ## 1. The evolution keeps the form domain -/

theorem J_P_le {M N : ℕ} (h : M ≤ N) (x : H) : Y.J M (Y.P N x) = Y.J M x := by
  rw [J_apply, J_apply]
  exact Finset.sum_congr rfl fun k hk => by rw [Y.inner_e_P N k ((Finset.mem_range.1 hk).trans_le h)]

/-- The square of the form norm of the first `N` components. -/
def sq (y : H) (N : ℕ) : ℝ := ∑ k ∈ Finset.range N, (1 + Y.S.lam k) * ‖⟪Y.S.e k, y⟫_ℂ‖ ^ 2

theorem sq_mono (y : H) : Monotone (Y.sq y) := monotone_nat_of_le_succ fun n => by
  rw [sq, sq, Finset.sum_range_succ]
  have := Y.S.nonneg le_rfl n
  exact le_add_of_nonneg_right (by positivity)

theorem inner_J_J (y : H) {M N : ℕ} (h : N ≤ M) : ⟪Y.J M y, Y.J N y⟫_ℂ = ((Y.sq y N : ℝ) : ℂ) := by
  rw [inner_J, sq, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have h1 := Y.inner_e_P M k ((Finset.mem_range.1 hk).trans_le h) y
  have h2 : ⟪Y.j.emb (Y.J M y), Y.S.e k⟫_ℂ = conj ⟪Y.S.e k, y⟫_ℂ := by rw [← h1, inner_conj_symm]; rfl
  rw [h2, Complex.mul_conj']
  push_cast
  ring

theorem norm_J_sq (y : H) (N : ℕ) : ‖Y.J N y‖ ^ 2 = Y.sq y N := by
  have h1 : (⟪Y.J N y, Y.J N y⟫_ℂ).re = ‖Y.J N y‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) _
  rw [← h1, Y.inner_J_J y le_rfl, Complex.ofReal_re]

theorem norm_J_sub_sq (y : H) {M N : ℕ} (h : N ≤ M) : ‖Y.J M y - Y.J N y‖ ^ 2 = Y.sq y M - Y.sq y N := by
  have h1 : ‖Y.J M y - Y.J N y‖ ^ 2 = ‖Y.J M y‖ ^ 2 - 2 * (⟪Y.J M y, Y.J N y⟫_ℂ).re + ‖Y.J N y‖ ^ 2 := @norm_sub_sq ℂ _ _ _ _ _ _
  rw [h1, Y.inner_J_J y h, norm_J_sq, norm_J_sq, Complex.ofReal_re]
  ring

/-- A vector whose first components are bounded in the form norm is in the form domain. -/
theorem exists_of_bounded (y : H) {C : ℝ} (hC : ∀ N, ‖Y.J N y‖ ≤ C) : ∃ q, Y.j.emb q = y ∧ ‖q‖ ≤ C := by
  have hb : BddAbove (range (Y.sq y)) := ⟨C ^ 2, by rintro _ ⟨N, rfl⟩; rw [← norm_J_sq]; exact pow_le_pow_left₀ (norm_nonneg _) (hC N) 2⟩
  have hlim := tendsto_atTop_ciSup (Y.sq_mono y) hb
  have hc : CauchySeq fun N => Y.J N y := by
    refine Metric.cauchySeq_iff'.2 fun δ hδ => ?_
    obtain ⟨N₀, h0⟩ := Metric.cauchySeq_iff'.1 hlim.cauchySeq (δ ^ 2) (by positivity)
    refine ⟨N₀, fun n hn => ?_⟩
    have h1 := h0 n hn
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 (Y.sq_mono y hn)), ← norm_J_sub_sq Y y hn] at h1
    rw [dist_eq_norm]
    exact lt_of_pow_lt_pow_left₀ 2 hδ.le h1
  obtain ⟨q, hq⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨q, ?_, le_of_tendsto hq.norm (Eventually.of_forall hC)⟩
  exact tendsto_nhds_unique ((Y.j.emb.continuous.tendsto q).comp hq) (Y.P_tendsto y)

/-- **The evolution keeps the form domain**, with a bound on every interval of times. -/
theorem exists_form (T : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ Icc (-T) T, ∀ t ∈ Icc (-T) T, ∀ q : Q,
    ∃ q', Y.j.emb q' = Y.V t s (Y.j.emb q) ∧ ‖q'‖ ≤ C * ‖q‖ := by
  obtain ⟨C, hC0, hC⟩ := Y.energy T
  refine ⟨C, hC0, fun s hs t ht q => Y.exists_of_bounded _ fun M => ?_⟩
  refine le_of_tendsto (((Y.J M).continuous.tendsto _).comp (Y.lim_spec t s (Y.j.emb q))).norm ?_
  have hM : ∀ᶠ N : ℕ in (ulf : Filter ℕ), M ≤ N := ulf_le (eventually_ge_atTop M)
  filter_upwards [ev_mem T, ev_mem s, hM] with N hTN hsN hMN
  have h1 := hC N N _ s q hTN.2 (sol_solves hsN _) hs (sol_start hsN _) t ht
  rw [Function.comp_apply, ← Y.J_P_le hMN]
  exact (Y.norm_J_emb M _).trans h1

/-! ## 2. Uniqueness -/

section unique

variable (C : Q →L[ℂ] H) (hC : ∀ v q, ⟪v, Y.B q⟫_ℂ = ⟪Y.j.emb v, C q⟫_ℂ)

/-- The weak equation against the eigenvectors of the uncoupled form. -/
def WeakAt (u : ℝ → H) : Prop := ∀ (k : ℕ) (t : ℝ), HasDerivAt (fun t => ⟪Y.S.e k, u t⟫_ℂ)
  (-Complex.I * (Y.r t : ℂ) * (((Y.S.lam k - Y.l t : ℝ) : ℂ) * ⟪Y.S.e k, u t⟫_ℂ + (Y.ε t : ℂ) * ⟪C (Y.S.φ k), u t⟫_ℂ)) t

include hC in
theorem weakAt_V (s : ℝ) (x : H) : Y.WeakAt C fun t => Y.V t s x := fun k t => by
  have h0 : ∀ v, ⟪v, Y.S.φ k⟫_ℂ = ⟪Y.j.emb v, ((1 + Y.S.lam k : ℝ) : ℂ) • Y.S.e k⟫_ℂ := fun v => by
    rw [eig, inner_smul_right]; push_cast; ring
  have h := weak (Y := Y) h0 (fun v => hC v (Y.S.φ k)) s x t
  rw [Y.S.emb_φ] at h
  refine h.congr_deriv ?_
  rw [gv, inner_sub_left, inner_add_left, inner_smul_left, inner_smul_left, inner_smul_left, Complex.conj_ofReal, Complex.conj_ofReal,
    Complex.conj_ofReal]
  push_cast
  ring

include hC in
/-- The coupling is symmetric. -/
theorem symm_C (p q : Q) : ⟪Y.j.emb p, C q⟫_ℂ = ⟪C p, Y.j.emb q⟫_ℂ := by
  rw [← hC, ← Y.posB.inner_left_eq_inner_right, ← inner_conj_symm, hC, inner_conj_symm]

include hC in
/-- **A solution of the weak equation has a constant product with every solution that stays in the form domain.** -/
theorem weak_unique {u v : ℝ → H} (cu : Continuous u) (cv : Continuous v) (hu : Y.WeakAt C u) (hv : Y.WeakAt C v) {s t : ℝ}
    {D : ℝ} (hD : ∀ r ∈ uIcc s t, ∃ q, Y.j.emb q = v r ∧ ‖q‖ ≤ D) : ⟪u t, v t⟫_ℂ = ⟪u s, v s⟫_ℂ := by
  -- the product of the first `N` components and its velocity
  set F : ℕ → ℝ → ℂ := fun N r => ⟪u r, Y.P N (v r)⟫_ℂ with hF
  set F' : ℕ → ℝ → ℂ := fun N r => Complex.I * (Y.r r : ℂ) * (Y.ε r : ℂ) * (⟪u r, C (Y.J N (v r))⟫_ℂ - ⟪C (Y.J N (u r)), v r⟫_ℂ) with hF'
  have hder : ∀ N r, HasDerivAt (F N) (F' N r) r := fun N r => by
    have e : F N = fun r => ∑ k ∈ Finset.range N, ⟪Y.S.e k, v r⟫_ℂ * conj ⟪Y.S.e k, u r⟫_ℂ := funext fun r => by
      simp only [hF]
      rw [P_apply, inner_sum]
      exact Finset.sum_congr rfl fun k _ => by rw [inner_smul_right, inner_conj_symm]
    rw [e]
    have h1 := HasDerivAt.fun_sum (u := Finset.range N) fun k _ => (hv k r).mul (hu k r).star
    refine h1.congr_deriv ?_
    simp only [hF']
    rw [J_apply, J_apply, map_sum, map_sum, inner_sum, sum_inner, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul, map_smul, inner_smul_left, inner_smul_right]
    simp only [Complex.star_def, map_mul, map_add, map_neg, Complex.conj_I, Complex.conj_ofReal, inner_conj_symm]
    ring
  have cJ : ∀ N (w : ℝ → H), Continuous w → Continuous fun r => C (Y.J N (w r)) := fun N w hw =>
    C.continuous.comp ((Y.J N).continuous.comp hw)
  have cF' : ∀ N, Continuous (F' N) := fun N => by
    have a1 := (Complex.continuous_ofReal.comp Y.cr)
    have a2 := (Complex.continuous_ofReal.comp Y.cε)
    exact ((continuous_const.mul a1).mul a2).mul ((cu.inner (cJ N v cv)).sub ((cJ N u cu).inner cv))
  have hint : ∀ N, ∫ r in s..t, F' N r = F N t - F N s := fun N =>
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hder N r) ((cF' N).intervalIntegrable _ _)
  have hval : ∀ r, Tendsto (fun N => F N r) atTop (𝓝 ⟪u r, v r⟫_ℂ) := fun r => tendsto_const_nhds.inner (Y.P_tendsto (v r))
  -- the second term with the coupling on the other side
  have hsw : ∀ r ∈ uIcc s t, ∃ q, Y.j.emb q = v r ∧ ‖q‖ ≤ D ∧ ∀ N, ⟪C (Y.J N (u r)), v r⟫_ℂ = ⟪Y.P N (u r), C q⟫_ℂ := fun r hr => by
    obtain ⟨q, h1, h2⟩ := hD r hr
    exact ⟨q, h1, h2, fun N => by rw [← h1, ← Y.symm_C C hC]; rfl⟩
  have hlim : Tendsto (fun N => ∫ r in s..t, F' N r) atTop (𝓝 (∫ _ in s..t, (0 : ℂ))) := by
    obtain ⟨m, hm⟩ := (isCompact_uIcc (a := s) (b := t)).exists_bound_of_continuousOn
      (f := fun r => (Y.r r : ℂ) * (Y.ε r : ℂ)) ((Complex.continuous_ofReal.comp Y.cr).mul (Complex.continuous_ofReal.comp Y.cε)).continuousOn
    obtain ⟨b, hb⟩ := (isCompact_uIcc (a := s) (b := t)).exists_bound_of_continuousOn cu.continuousOn
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => m * (b * (‖C‖ * D) + b * (‖C‖ * D)))
      (Eventually.of_forall fun N => (cF' N).aestronglyMeasurable) (Eventually.of_forall fun N => ae_of_all _ fun r hr => ?_)
      intervalIntegrable_const (ae_of_all _ fun r hr => ?_)
    · have hr := uIoc_subset_uIcc hr
      obtain ⟨q, h1, h2, h3⟩ := hsw r hr
      have hb0 : 0 ≤ b := (norm_nonneg _).trans (hb r hr)
      have hCq : ‖C q‖ ≤ ‖C‖ * D := (C.le_opNorm q).trans (mul_le_mul_of_nonneg_left h2 (norm_nonneg _))
      have hCJ : ‖C (Y.J N (v r))‖ ≤ ‖C‖ * D := by
        refine (C.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
        rw [← h1]; exact (Y.norm_J_emb N q).trans h2
      have hP : ‖Y.P N (u r)‖ ≤ ‖u r‖ := by
        have k1 : ‖Y.P N (u r)‖ ^ 2 ≤ ‖u r‖ * ‖Y.P N (u r)‖ := by
          have k2 : (⟪Y.P N (u r), Y.P N (u r)⟫_ℂ).re = ‖Y.P N (u r)‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) _
          have k3 : Y.P N (Y.P N (u r)) = Y.P N (u r) := congrArg Y.j.emb (Y.J_P N (u r))
          rw [← k2, P_symm, k3]
          exact (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
        by_contra hc
        push Not at hc
        nlinarith [norm_nonneg (u r)]
      have e : F' N r = Complex.I * ((Y.r r : ℂ) * (Y.ε r : ℂ)) * (⟪u r, C (Y.J N (v r))⟫_ℂ - ⟪Y.P N (u r), C q⟫_ℂ) := by
        simp only [hF']; rw [h3 N]; ring
      rw [e, norm_mul, norm_mul, Complex.norm_I, one_mul]
      refine mul_le_mul (hm r hr) ((norm_sub_le _ _).trans (add_le_add ?_ ?_)) (norm_nonneg _) ((norm_nonneg _).trans (hm r hr))
      · exact (norm_inner_le_norm _ _).trans (mul_le_mul (hb r hr) hCJ (norm_nonneg _) hb0)
      · exact (norm_inner_le_norm _ _).trans (mul_le_mul (hP.trans (hb r hr)) hCq (norm_nonneg _) hb0)
    · have hr := uIoc_subset_uIcc hr
      obtain ⟨q, h1, h2, h3⟩ := hsw r hr
      have k1 : Tendsto (fun N => ⟪u r, C (Y.J N (v r))⟫_ℂ) atTop (𝓝 ⟪u r, C q⟫_ℂ) := by
        rw [← h1]
        exact tendsto_const_nhds.inner ((C.continuous.tendsto _).comp (Y.J_emb_tendsto q))
      have k2 : Tendsto (fun N => ⟪C (Y.J N (u r)), v r⟫_ℂ) atTop (𝓝 ⟪u r, C q⟫_ℂ) :=
        ((Y.P_tendsto (u r)).inner tendsto_const_nhds).congr fun N => (h3 N).symm
      have k3 := (k1.sub k2).const_mul (Complex.I * (Y.r r : ℂ) * (Y.ε r : ℂ))
      rwa [sub_self, mul_zero] at k3
  have h1 : Tendsto (fun N => F N t - F N s) atTop (𝓝 (⟪u t, v t⟫_ℂ - ⟪u s, v s⟫_ℂ)) := (hval t).sub (hval s)
  rw [intervalIntegral.integral_zero] at hlim
  exact sub_eq_zero.1 (tendsto_nhds_unique (h1.congr fun N => (hint N).symm) hlim)

include hC in
/-- **An evolution that solves the weak equation is the evolution of `exists_flow`.** -/
theorem eq_V {V : ℝ → ℝ → H ≃ₗᵢ[ℂ] H} (h1 : ∀ τ, V τ τ = 1) (h2 : ∀ σ x, Continuous fun τ => V τ σ x)
    (h3 : ∀ σ x, Y.WeakAt C fun τ => V τ σ x) (t s : ℝ) : V t s = Y.V t s := by
  refine LinearIsometryEquiv.ext fun x => ?_
  obtain ⟨D, hD0, hD⟩ := Y.exists_form (max |s| |t|)
  have ms : s ∈ Icc (-(max |s| |t|)) (max |s| |t|) := abs_le.1 (le_max_left _ _)
  have mt : t ∈ Icc (-(max |s| |t|)) (max |s| |t|) := abs_le.1 (le_max_right _ _)
  have key : ∀ q, ⟪V t s x, Y.V t s (Y.j.emb q)⟫_ℂ = ⟪Y.V t s x, Y.V t s (Y.j.emb q)⟫_ℂ := fun q => by
    have k := Y.weak_unique C hC (h2 s x) (V_continuous s (Y.j.emb q)) (h3 s x) (Y.weakAt_V C hC s (Y.j.emb q)) (s := s) (t := t)
      (D := D * ‖q‖) fun r hr => hD s ms r (uIcc_subset_Icc ms mt hr) q
    rw [k, LinearIsometryEquiv.inner_map_map, h1]
    show ⟪x, Y.lim s s (Y.j.emb q)⟫_ℂ = _
    rw [lim_self]
  have hc : ∀ y, ⟪V t s x, y⟫_ℂ = ⟪Y.V t s x, y⟫_ℂ := fun y => by
    have hd : ∀ z, ⟪V t s x, Y.V t s z⟫_ℂ = ⟪Y.V t s x, Y.V t s z⟫_ℂ := fun z =>
      congrFun (Y.j.dense.equalizer (continuous_const.inner (Y.V t s).continuous) (continuous_const.inner (Y.V t s).continuous)
        (funext key)) z
    have := hd ((Y.V t s).symm y)
    rwa [LinearIsometryEquiv.apply_symm_apply] at this
  exact ext_inner_right ℂ hc

end unique

end RH.GravityLaw.Root.Sys

namespace RH.GravityLaw.RootIILimit

open MeasureTheory Set UpperHalfPlane Filter RH.BilliardBound RH.GravityLaw.ManyPoints RH.GravityLaw.Root

open scoped Topology InnerProductSpace NNReal

variable {κ : Type*} (T : WaveSystem κ)

/-! ## 3. The lattice -/

/-- The coupling of `N` points as a bounded operator from the form domain to the state space. -/
theorem exists_coupC (N : ℕ) [NeZero N] : ∃ C : QN N →L[ℂ] HN N, ∀ v q, ⟪v, coupOp N q⟫_ℂ = ⟪embN N v, C q⟫_ℂ := by
  choose c h1 h2 using coup_exists N
  have hu : ∀ {a b : HN N}, (∀ v, ⟪embN N v, a⟫_ℂ = ⟪embN N v, b⟫_ℂ) → a = b := fun {a b} h => by
    obtain ⟨T⟩ := exists_waveSystem
    exact ext_inner_left ℂ fun y => congrFun ((formE T N).dense.equalizer (continuous_id.inner continuous_const)
      (continuous_id.inner continuous_const) (funext h)) y
  refine ⟨LinearMap.mkContinuous { toFun := c, map_add' := fun p q => hu fun v => ?_, map_smul' := fun a q => hu fun v => ?_ } (16 * N) h2,
    fun v q => h1 q v⟩
  · rw [inner_add_right, ← h1, ← h1, ← h1, map_add, inner_add_right]
  · rw [RingHom.id_apply, inner_smul_right, ← h1, ← h1, map_smul, qsmul_right]

/-- The data of `exists_latticeFlow`. -/
@[reducible] def latSys (L : ℝ) (g c : ℕ → ℝ → ℝ) (n : ℕ) {ε' : ℝ → ℝ} (hd : ∀ τ, HasDerivAt (eps g n) (ε' τ) τ)
    (hc : Continuous ε') (hr : Continuous (rate L g c n)) : Sys (QN (n + 1)) (HN (n + 1)) where
  j := formE T (n + 1)
  S := spec0 T (n + 1)
  B := coupOp (n + 1)
  posB := coupOp_isPositive (n + 1)
  ε := eps g n
  ε' := ε'
  r := rate L g c n
  l := fun τ => lamN T (n + 1) 0 (eps g n τ)
  dε := hd
  cε' := hc
  nε := eps_nonneg g n
  cr := hr
  cl := (lamN_continuousOn T (n + 1) 0).comp_continuous (continuous_iff_continuousAt.2 fun τ => (hd τ).continuousAt)
    fun τ => eps_nonneg g n τ

theorem weakAt_of_flow {L : ℝ} {g c : ℕ → ℝ → ℝ} {n : ℕ} {ε' : ℝ → ℝ} (hd : ∀ τ, HasDerivAt (eps g n) (ε' τ) τ)
    (hc : Continuous ε') (hr : Continuous (rate L g c n)) {V : ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1)} (hV : IsLatticeFlow T L g c n V)
    (C : QN (n + 1) →L[ℂ] HN (n + 1)) (hC : ∀ v q, ⟪v, coupOp (n + 1) q⟫_ℂ = ⟪embN (n + 1) v, C q⟫_ℂ) (σ : ℝ) (x : HN (n + 1)) :
    (latSys T L g c n hd hc hr).WeakAt C fun τ => V τ σ x := fun k τ => by
  have h0 : ∃ h : (spec0 T (n + 1)).e k ∈ (ham T (n + 1) le_rfl).domain,
      ham T (n + 1) le_rfl ⟨(spec0 T (n + 1)).e k, h⟩ = ((spec0 T (n + 1)).lam k : ℂ) • (spec0 T (n + 1)).e k := by
    refine (mem_op_iff (formE T (n + 1)) (one_le_formM (n + 1) le_rfl) _ _).2 ⟨(spec0 T (n + 1)).φ k, (spec0 T (n + 1)).emb_φ k, fun v => ?_⟩
    have h1 := (spec0 T (n + 1)).eig k v
    rw [one_apply_eq_self] at h1
    rw [inner_pert, Complex.ofReal_zero, zero_mul, add_zero, h1, (spec0 T (n + 1)).emb_φ, inner_smul_right]
    ring
  obtain ⟨hm, e0⟩ := h0
  obtain ⟨φ, d, e1, -, e3, -, e4⟩ := ham_dom T (n + 1) ⟨_, hm⟩
  have hφ : φ = (spec0 T (n + 1)).φ k := embN_injective (e1.trans ((spec0 T (n + 1)).emb_φ k).symm)
  have hdC : d = C ((spec0 T (n + 1)).φ k) := by
    refine ext_inner_left ℂ fun y => congrFun ((formE T (n + 1)).dense.equalizer (continuous_id.inner continuous_const)
      (continuous_id.inner continuous_const) (funext fun v => ?_)) y
    show ⟪embN (n + 1) v, d⟫_ℂ = ⟪embN (n + 1) v, C _⟫_ℂ
    rw [← e3, ← hC, hφ]
  obtain ⟨h, h1⟩ := hV.schrodinger σ x ⟨_, hm⟩ τ
  obtain ⟨h', e5⟩ := e4 (eps_nonneg g n τ)
  have e6 : ham T (n + 1) (eps_nonneg g n τ) ⟨(spec0 T (n + 1)).e k, h⟩ =
      ((spec0 T (n + 1)).lam k : ℂ) • (spec0 T (n + 1)).e k + (eps g n τ : ℂ) • C ((spec0 T (n + 1)).φ k) := by
    rw [← hdC, ← e0]; exact e5
  refine h1.congr_deriv ?_
  show -Complex.I * ((rate L g c n τ : ℝ) * (⟪ham T (n + 1) (eps_nonneg g n τ) ⟨(spec0 T (n + 1)).e k, h⟩, V τ σ x⟫_ℂ -
    (lamN T (n + 1) 0 (eps g n τ) : ℝ) * ⟪(spec0 T (n + 1)).e k, V τ σ x⟫_ℂ)) =
    -Complex.I * (rate L g c n τ : ℂ) * ((((spec0 T (n + 1)).lam k - lamN T (n + 1) 0 (eps g n τ) : ℝ) : ℂ) *
      ⟪(spec0 T (n + 1)).e k, V τ σ x⟫_ℂ + (eps g n τ : ℂ) * ⟪C ((spec0 T (n + 1)).φ k), V τ σ x⟫_ℂ)
  rw [e6, inner_add_left, inner_smul_left, inner_smul_left, Complex.conj_ofReal, Complex.conj_ofReal]
  push_cast
  ring

/-- **The evolution of the lattice theory is unique**: `IsLatticeFlow` determines `V`. -/
theorem flow_unique {L : ℝ} {g c : ℕ → ℝ → ℝ} {n : ℕ} {ε' : ℝ → ℝ} (hd : ∀ τ, HasDerivAt (eps g n) (ε' τ) τ)
    (hc : Continuous ε') (hr : Continuous (rate L g c n)) {V V' : ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1)}
    (hV : IsLatticeFlow T L g c n V) (hV' : IsLatticeFlow T L g c n V') : V = V' := by
  obtain ⟨C, hC⟩ := exists_coupC (n + 1)
  funext t s
  rw [(latSys T L g c n hd hc hr).eq_V C hC hV.refl hV.continuous (weakAt_of_flow T hd hc hr hV C hC),
    (latSys T L g c n hd hc hr).eq_V C hC hV'.refl hV'.continuous (weakAt_of_flow T hd hc hr hV' C hC)]

theorem gRen_data {Z : ℝ → ℕ → ℝ} {ħ L : ℝ} (n : ℕ) (hn : 0 < ħ * Z ħ n) (hL : 0 < L) :
    (∀ τ, HasDerivAt (eps (gRen Z ħ) n) (-2 * Real.exp (-2 * τ) / (ħ * Z ħ n) ^ 2) τ) ∧
      (Continuous fun τ : ℝ => -2 * Real.exp (-2 * τ) / (ħ * Z ħ n) ^ 2) ∧ Continuous (rate L (gRen Z ħ) (cCl ħ) n) := by
  refine ⟨fun τ => ?_, by fun_prop, ?_⟩
  · rw [funext fun τ => gRen_eps n hn.le τ]
    exact ((((hasDerivAt_id τ).const_mul (-2)).exp).div_const _).congr_deriv (by simp; ring)
  · rw [funext (gRen_rate n hn hL)]
    exact continuous_const

/-- **The evolution of the quantised Gowdy wave map on `n + 1` points is unique.** -/
theorem gowdyFlow_unique {Z : ℝ → ℕ → ℝ} {ħ L : ℝ} (n : ℕ) (hn : 0 < ħ * Z ħ n) (hL : 0 < L)
    {V V' : ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1)} (hV : IsLatticeFlow T L (gRen Z ħ) (cCl ħ) n V)
    (hV' : IsLatticeFlow T L (gRen Z ħ) (cCl ħ) n V') : V = V' :=
  flow_unique T (gRen_data n hn hL).1 (gRen_data n hn hL).2.1 (gRen_data n hn hL).2.2 hV hV'

/-! ## 4. The translation of the circle -/

/-- The points permuted, as a unitary operator. -/
def RU {N : ℕ} (σ : Equiv.Perm (Fin N)) : HN N ≃ₗᵢ[ℂ] HN N where
  __ := (RN σ).toLinearMap
  invFun := RN σ⁻¹
  left_inv f := by have := RN_inv σ⁻¹ f; rwa [inv_inv] at this
  right_inv f := RN_inv σ f
  norm_map' f := (RN σ).norm_map f

theorem RU_apply {N : ℕ} (σ : Equiv.Perm (Fin N)) (f : HN N) : RU σ f = RN σ f := rfl

/-- The evolution seen from the moved circle is an evolution. -/
theorem flow_conj {L : ℝ} {g c : ℕ → ℝ → ℝ} {n : ℕ} {V : ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1)} (hV : IsLatticeFlow T L g c n V) :
    IsLatticeFlow T L g c n fun τ σ => (RU (finRotate (n + 1)))⁻¹ * V τ σ * RU (finRotate (n + 1)) where
  refl τ := by rw [hV.refl]; group
  comp ρ σ τ := by rw [← hV.comp ρ σ τ]; group
  continuous σ x := (RU (finRotate (n + 1))).symm.continuous.comp (hV.continuous σ _)
  schrodinger σ x f τ := by
    obtain ⟨_, _, _, _, _, _, k⟩ := ham_dom T (n + 1) f
    obtain ⟨h0, -⟩ := k (eps_nonneg g n τ)
    refine ⟨h0, ?_⟩
    obtain ⟨m, -⟩ := ham_translation T le_rfl f
    obtain ⟨h1, h2⟩ := hV.schrodinger σ (RU (finRotate (n + 1)) x) ⟨_, m⟩ τ
    obtain ⟨m', e⟩ := ham_translation T (eps_nonneg g n τ) ⟨(f : HN (n + 1)), h0⟩
    have mv : ∀ y z : HN (n + 1), ⟪y, (RU (finRotate (n + 1)))⁻¹ z⟫_ℂ = ⟪RN (finRotate (n + 1)) y, z⟫_ℂ := fun y z => by
      rw [← (RU (finRotate (n + 1))).inner_map_map]
      congr 1
      exact (RU (finRotate (n + 1))).apply_symm_apply z
    have e1 : (fun t => ⟪(f : HN (n + 1)), ((RU (finRotate (n + 1)))⁻¹ * V t σ * RU (finRotate (n + 1))) x⟫_ℂ) =
        fun t => ⟪RN (finRotate (n + 1)) f, V t σ (RU (finRotate (n + 1)) x)⟫_ℂ := funext fun t => mv _ _
    rw [e1]
    refine h2.congr_deriv ?_
    have e2 : ⟪ham T (n + 1) (eps_nonneg g n τ) ⟨f, h0⟩, ((RU (finRotate (n + 1)))⁻¹ * V τ σ * RU (finRotate (n + 1))) x⟫_ℂ =
        ⟪RN (finRotate (n + 1)) (ham T (n + 1) (eps_nonneg g n τ) ⟨f, h0⟩), V τ σ (RU (finRotate (n + 1)) x)⟫_ℂ := mv _ _
    have e3 : ⟪(f : HN (n + 1)), ((RU (finRotate (n + 1)))⁻¹ * V τ σ * RU (finRotate (n + 1))) x⟫_ℂ =
        ⟪RN (finRotate (n + 1)) f, V τ σ (RU (finRotate (n + 1)) x)⟫_ℂ := mv _ _
    rw [e2, e3, ← e]

/-- **The evolution commutes with the translation of the circle by one step of the lattice.** -/
theorem flow_translation {L : ℝ} {g c : ℕ → ℝ → ℝ} {n : ℕ} {ε' : ℝ → ℝ} (hd : ∀ τ, HasDerivAt (eps g n) (ε' τ) τ)
    (hc : Continuous ε') (hr : Continuous (rate L g c n)) {V : ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1)}
    (hV : IsLatticeFlow T L g c n V) (τ σ : ℝ) (x : HN (n + 1)) :
    V τ σ (RN (finRotate (n + 1)) x) = RN (finRotate (n + 1)) (V τ σ x) := by
  have h := congrFun (congrFun (flow_unique T hd hc hr (flow_conj T hV) hV) τ) σ
  have h1 : V τ σ * RU (finRotate (n + 1)) = RU (finRotate (n + 1)) * V τ σ := by
    conv_rhs => rw [← h]
    group
  exact congrArg (fun S : HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1) => S x) h1

end RH.GravityLaw.RootIILimit

#print axioms RH.GravityLaw.RootIILimit.flow_unique
#print axioms RH.GravityLaw.RootIILimit.gowdyFlow_unique
#print axioms RH.GravityLaw.RootIILimit.flow_translation
