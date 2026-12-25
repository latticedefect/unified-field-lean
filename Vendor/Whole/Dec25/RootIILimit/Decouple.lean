import Vendor.Whole.Dec25.RootIILimit.Statement

/-!
# The decoupling: what is uniform in the number of points

`Root.flow_decouples` gives for each number of points and each state a time `T0`. Here its constant is written out and the statement is carried to the fields.

* `Sys.exists_form_forward`: when the coupling decreases, the form norm of a state stays bounded for **all** later times, by a constant that does not
  depend on the time.
* **`flow_decouples_form`**: `‖V (τ+s) τ x − freeFlow s x‖² ≤ decK · e^{−2τ}` for every `x` of the form domain, with
  `decK = ρ (16 (n+1) ‖q‖ ‖x‖ + λ_0 ‖x‖²/π²)/(ħZ)²`, `ρ = ħZ(n+1)/2L`. **`decK_le`**: for states of energy at most `E` per point and
  `ħZ ≥ z`, `decK ≤ (n+1)² (16 √(E(n+1)) + e/π²)/(2Lz)`. So this proof gives `T0` of the size `(5/4) log (n+1)`: not uniform in `n`.
  `NoUniform.lean` says that for states nothing uniform in `n` can be had, under a condition on the waves.
* **`decouples_state`**: for every state `y` of the time `0`: `‖V (τ+s) 0 y − freeFlow s (V τ 0 y)‖ ≤ η` for `τ ≥ T0(n, y, η)`, `s ≥ 0`.
* `field_decouples`: so at each number of points the insertions at late times are those of independent billiards.
* **`UniformDecoupling`** (a hypothesis, not proved): the same with a `T0` that does not depend on `n`. `decouples_of_uniform`: it gives the clause
  `Decouples` of the limit. `uniformDecoupling_of_states`: it follows from the same uniformity for the states.

Used by name: `Sys.energy_deriv` (`Root/Galerkin.lean`), `ham_dom`, `freeFlow_dom`, `hasDerivAt_freeFlow`, `hasDerivAt_inner_weak`, `gRen_eps`, `gRen_rate`,
`lamN_bounds`, `mono_right`, `lam_le_evN`. The computation in `flow_decouples_dom'` is that of `Root.flow_decouples_dom`, whose statement hides the constant in an `∃`;
it is repeated with the form norm in place of `‖f‖ ‖ham f + f‖`. New: the statements above.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.GravityLaw.Root.Sys

open Set Filter RH.GravityLaw.ManyPoints

open scoped Topology InnerProductSpace

universe w

variable {Q : Type*} {H : Type w} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q] [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H] (Y : Sys Q H)

/-- **With a decreasing coupling the energy does not grow**: the form norm stays bounded for all later times. -/
theorem exists_form_forward (hε' : ∀ t, Y.ε' t ≤ 0) {s t : ℝ} (hst : s ≤ t) (q : Q) :
    ∃ q', Y.j.emb q' = Y.V t s (Y.j.emb q) ∧ ‖q'‖ ^ 2 ≤ ‖Y.M s‖ * ‖q‖ ^ 2 := by
  have h0 : 0 ≤ ‖Y.M s‖ * ‖q‖ ^ 2 := by positivity
  obtain ⟨q', h1, h2⟩ := Y.exists_of_bounded (Y.V t s (Y.j.emb q)) (C := √(‖Y.M s‖ * ‖q‖ ^ 2)) fun M => by
    refine le_of_tendsto (((Y.J M).continuous.tendsto _).comp (Y.lim_spec t s (Y.j.emb q))).norm ?_
    have hM : ∀ᶠ N : ℕ in (ulf : Filter ℕ), M ≤ N := ulf_le (eventually_ge_atTop M)
    filter_upwards [ev_mem t, ev_mem s, hM] with N htN hsN hMN
    rw [Function.comp_apply, ← Y.J_P_le hMN]
    refine (Y.norm_J_emb M _).trans (Real.le_sqrt_of_sq_le ?_)
    have hu : Solves (Y.A N) N (Y.sol N s (Y.j.emb q)) := sol_solves hsN _
    have hE : AntitoneOn (fun t => (⟪Y.J N (Y.sol N s (Y.j.emb q) t), Y.M t (Y.J N (Y.sol N s (Y.j.emb q) t))⟫_ℂ).re) (Icc (-(N : ℝ)) N) :=
      antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _) (fun t ht => (energy_deriv hu ht).continuousWithinAt)
        (fun t ht => (energy_deriv hu (interior_subset ht)).mono interior_subset)
        fun t _ => mul_nonpos_of_nonpos_of_nonneg (hε' t) (Y.posB.re_inner_nonneg_right _)
    have h3 := hE hsN htN hst
    beta_reduce at h3
    refine (norm_sq_le_inner (Y.oneM t) _).trans (h3.trans ?_)
    rw [sol_start hsN]
    have h4 := Y.norm_J_emb N q
    calc _ ≤ ‖⟪Y.J N (Y.j.emb q), Y.M s (Y.J N (Y.j.emb q))⟫_ℂ‖ := Complex.re_le_norm _
      _ ≤ ‖Y.J N (Y.j.emb q)‖ * (‖Y.M s‖ * ‖Y.J N (Y.j.emb q)‖) :=
          (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left ((Y.M s).le_opNorm _) (norm_nonneg _))
      _ = ‖Y.M s‖ * ‖Y.J N (Y.j.emb q)‖ ^ 2 := by ring
      _ ≤ _ := by gcongr
  exact ⟨q', h1, by rw [← Real.sq_sqrt h0]; exact pow_le_pow_left₀ (norm_nonneg _) h2 2⟩

end RH.GravityLaw.Root.Sys

namespace RH.GravityLaw.RootIILimit

open MeasureTheory Set UpperHalfPlane Filter RH.BilliardBound RH.GravityLaw.ManyPoints RH.GravityLaw.Root

open scoped Topology InnerProductSpace NNReal Real

variable {κ : Type*} (T : WaveSystem κ) (n : ℕ) {L : ℝ}

/-! ## 1. The constant -/

/-- The constant of the decoupling of a vector of the form domain. -/
def decK (L : ℝ) (Z : ℝ → ℕ → ℝ) (ħ : ℝ) (q : QN (n + 1)) : ℝ :=
  freeRate L Z ħ n * (16 * ((n + 1 : ℕ) : ℝ) * ‖q‖ * ‖embN (n + 1) q‖ +
    1 / π ^ 2 * lamN T (n + 1) 0 0 * (‖embN (n + 1) q‖ * ‖embN (n + 1) q‖)) / (ħ * Z ħ n) ^ 2

section decouple

variable {Z : ℝ → ℕ → ℝ} {ħ : ℝ} (hn : 0 < ħ * Z ħ n) (hL : 0 < L) {V : ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1)}
  (hV : IsLatticeFlow T L (gRen Z ħ) (cCl ħ) n V)
include hn hL

theorem freeRate_pos : 0 < freeRate L Z ħ n := by unfold freeRate; positivity

theorem lam_nonneg : 0 ≤ lamN T (n + 1) 0 0 := le_trans (by positivity) (lamN_lower_bound T (n + 1) le_rfl 0)

include hV

/-- The bound on the domain, with the form norm in the constant. -/
theorem flow_decouples_dom' (f : (ham T (n + 1) le_rfl).domain) {q : QN (n + 1)} (hq : embN (n + 1) q = f) (τ : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    ‖V (τ + s) τ (f : HN (n + 1)) - freeFlow T n (freeRate L Z ħ n) s f‖ ^ 2 ≤ decK T n L Z ħ q * Real.exp (-2 * τ) := by
  set ρ := freeRate L Z ħ n with hρ
  have hρ0 : 0 < ρ := freeRate_pos n hn hL
  set D := (ħ * Z ħ n) ^ 2 with hD
  have hD0 : 0 < D := by positivity
  set F := ham T (n + 1) le_rfl f with hF
  set N0 := ‖(f : HN (n + 1))‖ with hN0
  set l0 := lamN T (n + 1) 0 0 with hl0
  have hl : 0 ≤ l0 := lam_nonneg T n hn hL
  set Cc := 16 * ((n + 1 : ℕ) : ℝ) * ‖q‖ with hCc
  have eK : decK T n L Z ħ q = ρ * (Cc * N0 + 1 / π ^ 2 * l0 * (N0 * N0)) / D := by rw [decK, hq]
  rw [eK]
  set K2 := ρ * (Cc * N0 + 1 / π ^ 2 * l0 * (N0 * N0)) / D with hK2
  have hK20 : 0 ≤ K2 := by positivity
  -- the form norm of `f`
  have hqF : ‖q‖ ^ 2 = (⟪(f : HN (n + 1)), F + f⟫_ℂ).re := by
    obtain ⟨φ, _, e1, e2, _, _, _⟩ := ham_dom T (n + 1) f
    have : φ = q := embN_injective (e1.trans hq.symm)
    subst this
    have k2 : (⟪φ, φ⟫_ℂ).re = ‖φ‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) φ
    rw [← k2, e2, e1]
  set y : ℝ → HN (n + 1) := fun s => freeFlow T n ρ s f with hy
  set v : ℝ → HN (n + 1) := fun s => V (τ + s) τ (f : HN (n + 1)) with hv
  have ny : ∀ s, ‖y s‖ = N0 := fun s => LinearIsometryEquiv.norm_map _ _
  have nv : ∀ s, ‖v s‖ = N0 := fun s => LinearIsometryEquiv.norm_map _ _
  have hder : ∀ s, ∃ g' : ℂ, HasDerivAt (fun s => ⟪y s, v s⟫_ℂ) g' s ∧ ‖g'‖ ≤ K2 * Real.exp (-2 * (τ + s)) := fun s => by
    obtain ⟨hd, e0⟩ := freeFlow_dom T n ρ s f
    obtain ⟨φ, c, e1, e2, -, e4, e5⟩ := ham_dom T (n + 1) ⟨_, hd⟩
    have hε := eps_nonneg (gRen Z ħ) n (τ + s)
    set ε := eps (gRen Z ħ) n (τ + s) with hεd
    obtain ⟨h, h1⟩ := hV.schrodinger τ (f : HN (n + 1)) ⟨_, hd⟩ (τ + s)
    obtain ⟨h', e6⟩ := e5 hε
    have h2 : HasDerivAt (fun t => ⟪y s, v t⟫_ℂ) _ s := h1.comp_const_add τ s
    have cv : ContinuousAt v s := ((hV.continuous τ (f : HN (n + 1))).comp (continuous_const.add continuous_id)).continuousAt
    refine ⟨_, hasDerivAt_inner_weak (hasDerivAt_freeFlow T n ρ s f) cv h2, ?_⟩
    have e7 : ham T (n + 1) hε ⟨freeFlow T n ρ s f, h⟩ = freeFlow T n ρ s F + (ε : ℂ) • c := by rw [← e0]; exact e6
    have e8 : ⟪(-Complex.I * (ρ : ℂ)) • (freeFlow T n ρ s F - ((l0 : ℝ) : ℂ) • freeFlow T n ρ s f), v s⟫_ℂ +
        -Complex.I * ((rate L (gRen Z ħ) (cCl ħ) n (τ + s) : ℝ) * (⟪ham T (n + 1) hε ⟨freeFlow T n ρ s f, h⟩, V (τ + s) τ (f : HN (n + 1))⟫_ℂ -
          (lamN T (n + 1) 0 ε : ℝ) * ⟪freeFlow T n ρ s f, V (τ + s) τ (f : HN (n + 1))⟫_ℂ)) =
        -Complex.I * (ρ : ℂ) * ((ε : ℂ) * ⟪c, v s⟫_ℂ - ((lamN T (n + 1) 0 ε - l0 : ℝ) : ℂ) * ⟪y s, v s⟫_ℂ) := by
      rw [e7, show rate L (gRen Z ħ) (cCl ħ) n (τ + s) = ρ from gRen_rate n hn hL _]
      show ⟪(-Complex.I * (ρ : ℂ)) • (freeFlow T n ρ s F - ((l0 : ℝ) : ℂ) • y s), v s⟫_ℂ +
        -Complex.I * ((ρ : ℂ) * (⟪freeFlow T n ρ s F + (ε : ℂ) • c, v s⟫_ℂ - (lamN T (n + 1) 0 ε : ℝ) * ⟪y s, v s⟫_ℂ)) = _
      rw [inner_smul_left, inner_sub_left, inner_smul_left, inner_add_left, inner_smul_left, map_mul, map_neg,
        Complex.conj_I, Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_ofReal]
      push_cast
      ring
    refine le_trans (le_of_eq (congrArg norm e8)) ?_
    have k1 : ‖c‖ ≤ Cc := by
      refine e4.trans (mul_le_mul_of_nonneg_left (le_of_eq ?_) (by positivity))
      refine (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
      have k2 : (⟪φ, φ⟫_ℂ).re = ‖φ‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) φ
      rw [← k2, e2, e1, e0, hqF]
      show (⟪freeFlow T n ρ s f, freeFlow T n ρ s F + freeFlow T n ρ s f⟫_ℂ).re = _
      rw [← map_add, LinearIsometryEquiv.inner_map_map]
    have k3 := lamN_bounds T (n + 1) le_rfl hε 0
    have k4 : 0 ≤ lamN T (n + 1) 0 ε - l0 := sub_nonneg.2 k3.1
    have k5 : lamN T (n + 1) 0 ε - l0 ≤ ε * (1 / π ^ 2 * l0) := by have := k3.2; rw [sub_zero] at this; linarith
    have k6 : ‖⟪c, v s⟫_ℂ‖ ≤ Cc * N0 := (norm_inner_le_norm _ _).trans (by rw [nv]; exact mul_le_mul_of_nonneg_right k1 (norm_nonneg _))
    have k7 : ‖⟪y s, v s⟫_ℂ‖ ≤ N0 * N0 := (norm_inner_le_norm _ _).trans (by rw [nv, ny])
    have k8 : ε = Real.exp (-2 * (τ + s)) / D := gRen_eps n hn.le _
    rw [norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_of_nonneg hρ0.le]
    calc ρ * ‖(ε : ℂ) * ⟪c, v s⟫_ℂ - ((lamN T (n + 1) 0 ε - l0 : ℝ) : ℂ) * ⟪y s, v s⟫_ℂ‖
        ≤ ρ * (ε * (Cc * N0) + ε * (1 / π ^ 2 * l0) * (N0 * N0)) := by
          refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add ?_ ?_)) hρ0.le
          · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hε]
            exact mul_le_mul_of_nonneg_left k6 hε
          · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg k4]
            exact mul_le_mul k5 k7 (norm_nonneg _) (by positivity)
      _ = K2 * Real.exp (-2 * (τ + s)) := by rw [hK2, k8]; ring
  choose g' hg' hb using hder
  have h1 := mono_right (a := -1) (s := 0) (t := s) (f := fun s => (⟪y s, v s⟫_ℂ).re - K2 / 2 * Real.exp (-2 * (τ + s)))
    (f' := fun s => (g' s).re + K2 * Real.exp (-2 * (τ + s))) (fun r _ => by
      have k1 := Complex.reCLM.hasFDerivAt.comp_hasDerivAt r (hg' r)
      have k2 := ((((hasDerivAt_id r).const_add τ).const_mul (-2)).exp).const_mul (K2 / 2)
      exact (k1.sub k2).congr_deriv (by simp; ring)) (by norm_num) hs fun r _ _ => by
        have := (abs_le.1 ((Complex.abs_re_le_norm _).trans (hb r))).1
        linarith
  beta_reduce at h1
  have e0 : (⟪y 0, v 0⟫_ℂ).re = N0 ^ 2 := by
    have k1 : y 0 = f := by
      show freeFlow T n ρ 0 _ = _
      rw [freeFlow, Evolution.flow_zero]; rfl
    have k2 : v 0 = f := by
      show V (τ + 0) τ _ = _
      rw [add_zero, hV.refl]; rfl
    rw [k1, k2]
    exact inner_self_eq_norm_sq (𝕜 := ℂ) _
  rw [e0, add_zero] at h1
  have h2 : ‖v s - y s‖ ^ 2 = ‖v s‖ ^ 2 - 2 * (⟪v s, y s⟫_ℂ).re + ‖y s‖ ^ 2 := @norm_sub_sq ℂ _ _ _ _ _ _
  have h3 : (⟪v s, y s⟫_ℂ).re = (⟪y s, v s⟫_ℂ).re := by rw [← inner_conj_symm, Complex.conj_re]
  show ‖v s - y s‖ ^ 2 ≤ _
  rw [h2, h3, ny, nv]
  have h4 : 0 ≤ K2 / 2 * Real.exp (-2 * (τ + s)) := by positivity
  linarith

/-- **The decoupling of a state of the form domain, with its constant.** -/
theorem flow_decouples_form (q : QN (n + 1)) (τ : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    ‖V (τ + s) τ (embN (n + 1) q) - freeFlow T n (freeRate L Z ħ n) s (embN (n + 1) q)‖ ^ 2 ≤ decK T n L Z ħ q * Real.exp (-2 * τ) := by
  set Y := latSys T L (gRen Z ħ) (cCl ħ) n (gRen_data n hn hL).1 (gRen_data n hn hL).2.1 (gRen_data n hn hL).2.2 with hY
  have hmem : ∀ N, embN (n + 1) (Y.J N (embN (n + 1) q)) ∈ (ham T (n + 1) le_rfl).domain := fun N => by
    have e : embN (n + 1) (Y.J N (embN (n + 1) q)) = ∑ k ∈ Finset.range N, ⟪Y.S.e k, embN (n + 1) q⟫_ℂ • Y.S.e k := Y.P_apply N _
    rw [e]
    refine Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ ?_
    obtain ⟨h, -⟩ := (mem_op_iff (formE T (n + 1)) (one_le_formM (n + 1) le_rfl) ((spec0 T (n + 1)).e k)
      (((spec0 T (n + 1)).lam k : ℂ) • (spec0 T (n + 1)).e k)).2 ⟨(spec0 T (n + 1)).φ k, (spec0 T (n + 1)).emb_φ k, fun v => by
        have h1 := (spec0 T (n + 1)).eig k v
        rw [one_apply_eq_self] at h1
        rw [inner_pert, Complex.ofReal_zero, zero_mul, add_zero, h1, (spec0 T (n + 1)).emb_φ, inner_smul_right]
        ring⟩
    exact h
  have hq : Tendsto (fun N => Y.J N (embN (n + 1) q)) atTop (𝓝 q) := Y.J_emb_tendsto q
  have hx : Tendsto (fun N => embN (n + 1) (Y.J N (embN (n + 1) q))) atTop (𝓝 (embN (n + 1) q)) := ((embN (n + 1)).continuous.tendsto q).comp hq
  have h1 := ((((V (τ + s) τ).continuous.tendsto _).comp hx).sub
    (((freeFlow T n (freeRate L Z ħ n) s).continuous.tendsto _).comp hx)).norm.pow 2
  have h2 : Tendsto (fun N => decK T n L Z ħ (Y.J N (embN (n + 1) q)) * Real.exp (-2 * τ)) atTop (𝓝 (decK T n L Z ħ q * Real.exp (-2 * τ))) := by
    unfold decK
    exact ((((((hq.norm.const_mul _).mul hx.norm).add ((hx.norm.mul hx.norm).const_mul _)).const_mul _).div_const _).mul_const _)
  exact le_of_tendsto_of_tendsto' h1 h2 fun N => flow_decouples_dom' T n hn hL hV ⟨_, hmem N⟩ rfl τ hs

/-- **At each number of points every state becomes a state of independent billiards**: the state of the time `0`, at the time `τ + s`, is the free
evolution for the time `s` of what it is at the time `τ`. -/
theorem decouples_state (y : HN (n + 1)) {η : ℝ} (hη : 0 < η) : ∃ T0 : ℝ, ∀ τ s : ℝ, T0 ≤ τ → 0 ≤ s →
    ‖V (τ + s) 0 y - freeFlow T n (freeRate L Z ħ n) s (V τ 0 y)‖ ≤ η := by
  set Y := latSys T L (gRen Z ħ) (cCl ħ) n (gRen_data n hn hL).1 (gRen_data n hn hL).2.1 (gRen_data n hn hL).2.2 with hY
  obtain ⟨C, hC⟩ := exists_coupC (n + 1)
  have hVY : ∀ t s, V t s = Y.V t s := Y.eq_V C hC hV.refl hV.continuous (weakAt_of_flow T _ _ _ hV C hC)
  obtain ⟨_, hz, ⟨q, rfl⟩⟩ := Metric.dense_iff.1 (formE T (n + 1)).dense y (η / 3) (by positivity)
  have hz : dist (embN (n + 1) q) y < η / 3 := hz
  set B := ‖Y.M 0‖ * ‖q‖ ^ 2 with hB
  set K := freeRate L Z ħ n * (16 * ((n + 1 : ℕ) : ℝ) * √B * ‖embN (n + 1) q‖ +
    1 / π ^ 2 * lamN T (n + 1) 0 0 * (‖embN (n + 1) q‖ * ‖embN (n + 1) q‖)) / (ħ * Z ħ n) ^ 2 with hK
  have h1 : Tendsto (fun τ : ℝ => K * Real.exp (-2 * τ)) atTop (𝓝 0) := by
    have := (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by norm_num : (-2 : ℝ) < 0))).const_mul K
    rwa [mul_zero] at this
  obtain ⟨T1, hT1⟩ := eventually_atTop.1 (h1.eventually_le_const (show 0 < (η / 3) ^ 2 by positivity))
  refine ⟨max T1 0, fun τ s hτ hs => ?_⟩
  obtain ⟨q', e1, e2⟩ := Y.exists_form_forward (fun t => by
    show -2 * Real.exp (-2 * t) / (ħ * Z ħ n) ^ 2 ≤ 0
    exact div_nonpos_of_nonpos_of_nonneg (by nlinarith [Real.exp_pos (-2 * t)]) (by positivity)) ((le_max_right T1 0).trans hτ) q
  have e1 : embN (n + 1) q' = V τ 0 (embN (n + 1) q) := by rw [hVY]; exact e1
  have nq : ‖embN (n + 1) q'‖ = ‖embN (n + 1) q‖ := by rw [e1, LinearIsometryEquiv.norm_map]
  have hKq : decK T n L Z ħ q' ≤ K := by
    have h2 : ‖q'‖ ≤ √B := Real.le_sqrt_of_sq_le e2
    have := freeRate_pos n hn hL
    rw [decK, nq, hK]
    gcongr
  have h2 : ‖V (τ + s) τ (embN (n + 1) q') - freeFlow T n (freeRate L Z ħ n) s (embN (n + 1) q')‖ ≤ η / 3 := by
    refine le_of_sq_le_sq ((flow_decouples_form T n hn hL hV q' τ hs).trans ?_) (by positivity)
    exact (mul_le_mul_of_nonneg_right hKq (Real.exp_pos _).le).trans (hT1 τ ((le_max_left _ _).trans hτ))
  have hc : ∀ x, V (τ + s) 0 x = V (τ + s) τ (V τ 0 x) := fun x =>
    (congrArg (fun S : HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1) => S x) (hV.comp 0 τ (τ + s))).symm
  rw [dist_comm, dist_eq_norm] at hz
  have e : V (τ + s) 0 y - freeFlow T n (freeRate L Z ħ n) s (V τ 0 y) = V (τ + s) 0 (y - embN (n + 1) q) +
      (V (τ + s) τ (embN (n + 1) q') - freeFlow T n (freeRate L Z ħ n) s (embN (n + 1) q')) -
        freeFlow T n (freeRate L Z ħ n) s (V τ 0 (y - embN (n + 1) q)) := by
    rw [e1, ← hc, map_sub, map_sub, map_sub]; abel
  rw [e]
  refine (norm_sub_le _ _).trans ((add_le_add_left (norm_add_le _ _) _).trans ?_)
  rw [LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map]
  linarith

end decouple

/-- **How the constant grows with the number of points**, for a state of norm `1` whose energy is at most `E` per point, when `ħZ ≥ z`: at most
`(n+1)² (16 √(E(n+1)) + e/π²)/(2Lz)`, `e` the eigenvalue of any wave. -/
theorem decK_le {Z : ℝ → ℕ → ℝ} {ħ z E : ℝ} (hL : 0 < L) (hz : 0 < z) (hzn : z ≤ ħ * Z ħ n) (k : κ) {q : QN (n + 1)}
    (h1 : ‖embN (n + 1) q‖ = 1) (hE : ‖q‖ ^ 2 ≤ E * ((n : ℝ) + 1)) :
    decK T n L Z ħ q ≤ ((n : ℝ) + 1) ^ 2 * (16 * √(E * ((n : ℝ) + 1)) + T.ev k / π ^ 2) / (2 * L * z) := by
  have hn : 0 < ħ * Z ħ n := hz.trans_le hzn
  have h2 : ‖q‖ ≤ √(E * ((n : ℝ) + 1)) := Real.le_sqrt_of_sq_le hE
  have h3 : lamN T (n + 1) 0 0 ≤ ((n : ℝ) + 1) * T.ev k := by
    refine (lam_le_evN T (n + 1) fun _ => k).trans (le_of_eq ?_)
    rw [WaveSystem.evN, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
  have hev : 0 < T.ev k := T.ev_pos k
  have hl : 0 ≤ lamN T (n + 1) 0 0 := lam_nonneg T n hn hL
  have e : decK T n L Z ħ q = ((n : ℝ) + 1) / (2 * L * (ħ * Z ħ n)) * (16 * ((n : ℝ) + 1) * ‖q‖ + 1 / π ^ 2 * lamN T (n + 1) 0 0) := by
    rw [decK, h1, freeRate]
    push_cast
    have : ħ * Z ħ n ≠ 0 := hn.ne'
    field_simp
  rw [e]
  calc _ ≤ ((n : ℝ) + 1) / (2 * L * z) * (16 * ((n : ℝ) + 1) * √(E * ((n : ℝ) + 1)) + 1 / π ^ 2 * (((n : ℝ) + 1) * T.ev k)) := by gcongr
    _ = _ := by ring

/-! ## 2. The fields -/

section fields

variable {n} {A : ℝ → ℕ → ℕ → Obs} {V : ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1)}

/-- If two states of the time `0` are close, at the time `τ + s`, to the free evolutions of what they are at `τ`, the matrix elements of the insertion at
`τ + s` between them are close to those of the insertion of independent billiards. -/
theorem free_close (h1 : ∀ τ, V τ τ = 1) (h2 : ∀ ρ σ τ, V τ σ * V σ ρ = V τ ρ) {ρ τ s η : ℝ} {x y : HN (n + 1)} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1)
    (kx : ‖V (τ + s) 0 x - freeFlow T n ρ s (V τ 0 x)‖ ≤ η / 2) (ky : ‖V (τ + s) 0 y - freeFlow T n ρ s (V τ 0 y)‖ ≤ η / 2) (v : ℕ) (h : Test L) :
    ‖⟪x, latFree T n A V ρ τ s v h y⟫_ℂ - ⟪x, latU n A V (τ + s, v, h) y⟫_ℂ‖ ≤ η := by
  have adj : ∀ σ a b, ⟪a, V 0 σ b⟫_ℂ = ⟪V σ 0 a, b⟫_ℂ := fun σ a b => by
    rw [← (V 0 σ).inner_map_map (V σ 0 a) b]
    congr 1
    have := congrArg (fun S : HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1) => S a) (h2 0 σ 0)
    rw [h1] at this
    exact this.symm
  set P : HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1) := phaseU (smear L (A (τ + s)) n v h) with hP
  have e1 : ⟪x, latFree T n A V ρ τ s v h y⟫_ℂ = ⟪freeFlow T n ρ s (V τ 0 x), P (freeFlow T n ρ s (V τ 0 y))⟫_ℂ := by
    rw [latFree, adj, ← (freeFlow T n ρ s).inner_map_map, LinearIsometryEquiv.apply_symm_apply]
  have e2 : ⟪x, latU n A V (τ + s, v, h) y⟫_ℂ = ⟪V (τ + s) 0 x, P (V (τ + s) 0 y)⟫_ℂ := adj _ _ _
  rw [e1, e2, norm_sub_rev]
  refine (inner_close (by rw [LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map]; exact hy)
    (by rw [LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map]; exact hx)).trans ?_
  rw [← map_sub, LinearIsometryEquiv.norm_map]
  linarith

/-- **At each number of points the insertions at late times are those of independent billiards**, between any two states. -/
theorem field_decouples {Z : ℝ → ℕ → ℝ} {ħ : ℝ} (hn : 0 < ħ * Z ħ n) (hL : 0 < L) (hV : IsLatticeFlow T L (gRen Z ħ) (cCl ħ) n V)
    {x y : HN (n + 1)} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) {η : ℝ} (hη : 0 < η) : ∃ T0 : ℝ, ∀ τ s : ℝ, T0 ≤ τ → 0 ≤ s → ∀ (v : ℕ) (h : Test L),
      ‖⟪x, latFree T n A V (freeRate L Z ħ n) τ s v h y⟫_ℂ - ⟪x, latU n A V (τ + s, v, h) y⟫_ℂ‖ ≤ η := by
  obtain ⟨T1, h1⟩ := decouples_state T n hn hL hV x (half_pos hη)
  obtain ⟨T2, h2⟩ := decouples_state T n hn hL hV y (half_pos hη)
  exact ⟨max T1 T2, fun τ s hτ hs v h => free_close T hV.refl hV.comp hx hy (h1 τ s ((le_max_left _ _).trans hτ) hs)
    (h2 τ s ((le_max_right _ _).trans hτ) hs) v h⟩

end fields

section uniform

variable (g : ℕ → ℝ → ℝ) (A : ℝ → ℕ → ℕ → Obs) (V : ∀ n, ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1)) (ρ : ℕ → ℝ)

variable (L) in
/-- **Uniform decoupling of the fields** (a hypothesis): `field_decouples` between products of insertions, with a time `T0` that does not depend on the
number of points. At each number of points it holds (`field_decouples`); what is asked is the order of `T0` and `n`. -/
def UniformDecoupling : Prop :=
  ∀ (w w' : List (Insertion L)) (v : ℕ) (h : Test L) (η : ℝ), 0 < η → ∃ T0 : ℝ, ∀ τ s : ℝ, T0 ≤ τ → 0 ≤ s → ∀ᶠ n in atTop,
    ‖⟪latState T L g n A (V n) w, latFree T n A (V n) (ρ n) τ s v h (latState T L g n A (V n) w')⟫_ℂ -
      ⟪latState T L g n A (V n) w, latField L n A (V n) (τ + s, v, h) (latState T L g n A (V n) w')⟫_ℂ‖ ≤ η

variable (L) in
/-- Uniform decoupling of the states: stronger than that of the fields, and see `NoUniform.lean`. -/
def UniformStateDecoupling : Prop :=
  ∀ (w : List (Insertion L)) (η : ℝ), 0 < η → ∃ T0 : ℝ, ∀ τ s : ℝ, T0 ≤ τ → 0 ≤ s → ∀ᶠ n in atTop,
    ‖V n (τ + s) 0 (latState T L g n A (V n) w) - freeFlow T n (ρ n) s (V n τ 0 (latState T L g n A (V n) w))‖ ≤ η

variable {T g A V ρ}

theorem norm_latState (n : ℕ) (w : List (Insertion L)) : ‖latState T L g n A (V n) w‖ = 1 := by
  rw [latState_eq_act, norm_act, norm_vac]

theorem uniformDecoupling_of_states (hV : Laws V) (H : UniformStateDecoupling T L g A V ρ) : UniformDecoupling T L g A V ρ :=
  fun w w' v h η hη => by
    obtain ⟨T1, h1⟩ := H w (η / 2) (half_pos hη)
    obtain ⟨T2, h2⟩ := H w' (η / 2) (half_pos hη)
    refine ⟨max T1 T2, fun τ s hτ hs => ?_⟩
    filter_upwards [h1 τ s ((le_max_left _ _).trans hτ) hs, h2 τ s ((le_max_right _ _).trans hτ) hs] with n a b
    exact free_close T (hV.1 n) (hV.2 n) (norm_latState n w).le (norm_latState n w').le a b v h

/-- **The field of the limit becomes a field of independent billiards at the singularity**, under uniform decoupling of the lattice fields. -/
theorem decouples_of_uniform (H : UniformDecoupling T L g A V ρ) {r : ℕ → ℕ} (hr : Tendsto r atTop atTop) {Q : GowdyField L}
    (hQ : Q.IsLimit T g A V r) : Decouples T g A V r ρ Q := fun w w' v h η hη => by
  obtain ⟨T0, h0⟩ := H w w' v h (η / 2) (half_pos hη)
  refine ⟨T0, fun τ s hτ hs => ?_⟩
  have h1 := Metric.tendsto_nhds.1 (hQ w ((τ + s, v, h) :: w')) (η / 2) (half_pos hη)
  filter_upwards [hr.eventually (h0 τ s hτ hs), h1] with n a b
  rw [dist_eq_norm] at b
  have b' : ‖⟪latState T L g (r n) A (V (r n)) w, latField L (r n) A (V (r n)) (τ + s, v, h) (latState T L g (r n) A (V (r n)) w')⟫_ℂ -
    ⟪Q.state w, Q.W (τ + s) v h (Q.state w')⟫_ℂ‖ < η / 2 := b
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add a b'.le).trans (by linarith))

end uniform

end RH.GravityLaw.RootIILimit

#print axioms RH.GravityLaw.RootIILimit.flow_decouples_form
#print axioms RH.GravityLaw.RootIILimit.decouples_state
#print axioms RH.GravityLaw.RootIILimit.decK_le
#print axioms RH.GravityLaw.RootIILimit.field_decouples
#print axioms RH.GravityLaw.RootIILimit.uniformDecoupling_of_states
#print axioms RH.GravityLaw.RootIILimit.decouples_of_uniform
