import Vendor.Whole.Dec24.GravityLaw.Root.Galerkin
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.UniformLimitsDeriv

/-!
# The unitary evolution of a time-dependent Hamiltonian

`Sys.exists_flow`: for the data `Y : Sys Q H` there are unitary operators `V τ σ` with `V τ τ = 1`, `V τ σ V σ ρ = V τ ρ`, strongly continuous
in `τ`, such that `i d/dτ ⟪f, V τ σ x⟫ = ⟪r(τ) (h(τ) − l(τ)) f, V τ σ x⟫` for every state `x` and every `f` in the domain of the operators of both
forms.

They are the limits of the solutions of the finite equations of `Root.Galerkin` along an ultrafilter: a vector `j q` evolves in a
bounded set of the form domain, whose image in `H` is relatively compact, and what lies outside the first `N` components keeps the
norm it has at the start, which tends to `0`.

On the proof path: the evolution of the lattice theory with the couplings of the Gowdy metric.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.GravityLaw.Root

open Set Filter RH.GravityLaw.ManyPoints

open scoped Topology InnerProductSpace

universe w

variable {Q : Type*} {H : Type w} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q] [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H]

/-- An ultrafilter on the numbers of components, finer than `N → ∞`. -/
def ulf : Ultrafilter ℕ := Filter.hyperfilter ℕ

theorem ulf_le : (ulf : Filter ℕ) ≤ atTop := Nat.hyperfilter_le_atTop

namespace Sys

variable (Y : Sys Q H)

/-- The solution of the `N`-th finite equation on `[−N, N]` with the value `x` at the time `s`. -/
def sol (N : ℕ) (s : ℝ) (x : H) : ℝ → H :=
  open Classical in if h : s ∈ Icc (-(N : ℝ)) N then (exists_solves (Y.cA N) (Y.skew N) h x).choose else fun _ => x

variable {Y}

theorem sol_start {N : ℕ} {s : ℝ} (h : s ∈ Icc (-(N : ℝ)) N) (x : H) : Y.sol N s x s = x := by
  rw [sol, dif_pos h]; exact (exists_solves (Y.cA N) (Y.skew N) h x).choose_spec.1

theorem sol_solves {N : ℕ} {s : ℝ} (h : s ∈ Icc (-(N : ℝ)) N) (x : H) : Solves (Y.A N) N (Y.sol N s x) := by
  rw [sol, dif_pos h]; exact (exists_solves (Y.cA N) (Y.skew N) h x).choose_spec.2

theorem norm_sol {N : ℕ} {s t : ℝ} (h : s ∈ Icc (-(N : ℝ)) N) (ht : t ∈ Icc (-(N : ℝ)) N) (x : H) : ‖Y.sol N s x t‖ = ‖x‖ := by
  rw [(sol_solves h x).norm_eq (Y.skew N) h ht, sol_start h]

theorem dist_sol {N : ℕ} {s t : ℝ} (h : s ∈ Icc (-(N : ℝ)) N) (ht : t ∈ Icc (-(N : ℝ)) N) (x y : H) :
    ‖Y.sol N s x t - Y.sol N s y t‖ = ‖x - y‖ := by
  rw [(sol_solves h x).dist_eq (Y.skew N) (sol_solves h y) h ht, sol_start h, sol_start h]

theorem ev_mem (t : ℝ) : ∀ᶠ N : ℕ in (ulf : Filter ℕ), t ∈ Icc (-(N : ℝ)) N := by
  refine ulf_le ?_
  filter_upwards [eventually_ge_atTop ⌈|t|⌉₊] with N hN
  exact abs_le.1 (Nat.ceil_le.1 hN)

/-- Along the ultrafilter the finite solutions through a vector of the form domain converge. -/
theorem lim_emb (s t : ℝ) (q : Q) : ∃ y, Tendsto (fun N => Y.sol N s (Y.j.emb q) t) (ulf : Filter ℕ) (𝓝 y) := by
  obtain ⟨C, -, hC⟩ := Y.energy (max |s| |t|)
  have hK : IsCompact (closure (Y.j.emb '' Metric.closedBall 0 (C * ‖q‖))) :=
    Y.S.isCompact_emb.isCompact_closure_image_closedBall _
  have hev : ∀ᶠ N : ℕ in (ulf : Filter ℕ), max |s| |t| ≤ N := by
    refine ulf_le ?_
    filter_upwards [eventually_ge_atTop ⌈max |s| |t|⌉₊] with N hN using Nat.ceil_le.1 hN
  have hs : s ∈ Icc (-(max |s| |t|)) (max |s| |t|) := abs_le.1 (le_max_left _ _)
  have ht : t ∈ Icc (-(max |s| |t|)) (max |s| |t|) := abs_le.1 (le_max_right _ _)
  have h1 : ∀ᶠ N : ℕ in (ulf : Filter ℕ), Y.P N (Y.sol N s (Y.j.emb q) t) ∈ closure (Y.j.emb '' Metric.closedBall 0 (C * ‖q‖)) := by
    filter_upwards [hev, ev_mem s] with N hN hsN
    refine subset_closure ⟨Y.J N (Y.sol N s (Y.j.emb q) t), ?_, rfl⟩
    rw [mem_closedBall_zero_iff]
    exact hC N N _ s q hN (sol_solves hsN _) hs (sol_start hsN _) t ht
  obtain ⟨y, -, hy⟩ := hK.ultrafilter_le_nhds (ulf.map fun N => Y.P N (Y.sol N s (Y.j.emb q) t)) (le_principal_iff.2 h1)
  have h2 : Tendsto (fun N => Y.sol N s (Y.j.emb q) t - Y.P N (Y.sol N s (Y.j.emb q) t)) (ulf : Filter ℕ) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have h3 : Tendsto (fun N => ‖Y.j.emb q - Y.P N (Y.j.emb q)‖) (ulf : Filter ℕ) (𝓝 0) := by
      have := ((tendsto_const_nhds (x := Y.j.emb q)).sub (Y.P_tendsto (Y.j.emb q))).norm.mono_left ulf_le
      simpa using this
    refine h3.congr' ?_
    filter_upwards [ev_mem s, ev_mem t] with N hsN htN
    rw [tail (sol_solves hsN _) hsN htN, sol_start hsN]
  refine ⟨y, ?_⟩
  have hy : Tendsto (fun N => Y.P N (Y.sol N s (Y.j.emb q) t)) (ulf : Filter ℕ) (𝓝 y) := hy
  simpa using hy.add h2

/-- **Along the ultrafilter the finite solutions through every vector converge.** -/
theorem exists_lim (s t : ℝ) (x : H) : ∃ y, Tendsto (fun N => Y.sol N s x t) (ulf : Filter ℕ) (𝓝 y) := by
  have hc : Cauchy (map (fun N => Y.sol N s x t) (ulf : Filter ℕ)) := by
    rw [Metric.cauchy_iff]
    refine ⟨inferInstance, fun δ hδ => ?_⟩
    obtain ⟨_, hz, ⟨q, rfl⟩⟩ := Metric.dense_iff.1 Y.j.dense x (δ / 4) (by positivity)
    obtain ⟨y, hy⟩ := Y.lim_emb s t q
    refine ⟨Metric.ball y (δ / 2), ?_, fun a ha b hb => ?_⟩
    · rw [mem_map]
      filter_upwards [hy (Metric.ball_mem_nhds y (show 0 < δ / 4 by positivity)), ev_mem s, ev_mem t] with N h1 hsN htN
      have h1 : dist (Y.sol N s (Y.j.emb q) t) y < δ / 4 := h1
      have h2 : dist (Y.sol N s x t) (Y.sol N s (Y.j.emb q) t) < δ / 4 := by
        rw [dist_eq_norm, dist_sol hsN htN, ← dist_eq_norm, dist_comm]; exact hz
      show dist (Y.sol N s x t) y < δ / 2
      linarith [dist_triangle (Y.sol N s x t) (Y.sol N s (Y.j.emb q) t) y]
    · have := dist_triangle_right a b y
      rw [Metric.mem_ball] at ha hb
      linarith
  exact CompleteSpace.complete hc

/-- The limit of the finite solutions. -/
def lim (Y : Sys Q H) (t s : ℝ) (x : H) : H := (Y.exists_lim s t x).choose

theorem lim_spec (t s : ℝ) (x : H) : Tendsto (fun N => Y.sol N s x t) (ulf : Filter ℕ) (𝓝 (Y.lim t s x)) := (Y.exists_lim s t x).choose_spec

theorem norm_lim (t s : ℝ) (x : H) : ‖Y.lim t s x‖ = ‖x‖ :=
  tendsto_nhds_unique (Y.lim_spec t s x).norm (tendsto_const_nhds.congr' (by
    filter_upwards [ev_mem s, ev_mem t] with N hsN htN using (norm_sol hsN htN x).symm))

theorem lim_self (s : ℝ) (x : H) : Y.lim s s x = x :=
  tendsto_nhds_unique (Y.lim_spec s s x) (tendsto_const_nhds.congr' (by
    filter_upwards [ev_mem s] with N hsN using (sol_start hsN x).symm))

theorem lim_add (t s : ℝ) (x y : H) : Y.lim t s (x + y) = Y.lim t s x + Y.lim t s y :=
  tendsto_nhds_unique (Y.lim_spec t s (x + y)) (((Y.lim_spec t s x).add (Y.lim_spec t s y)).congr' (by
    filter_upwards [ev_mem s, ev_mem t] with N hsN htN
    exact ((sol_solves hsN x).add (sol_solves hsN y)).eq (Y.skew N) (sol_solves hsN (x + y)) hsN
      (by beta_reduce; rw [sol_start hsN, sol_start hsN, sol_start hsN]) htN))

theorem lim_smul (t s : ℝ) (c : ℂ) (x : H) : Y.lim t s (c • x) = c • Y.lim t s x :=
  tendsto_nhds_unique (Y.lim_spec t s (c • x)) (((Y.lim_spec t s x).const_smul c).congr' (by
    filter_upwards [ev_mem s, ev_mem t] with N hsN htN
    exact ((sol_solves hsN x).smul c).eq (Y.skew N) (sol_solves hsN (c • x)) hsN
      (by beta_reduce; rw [sol_start hsN, sol_start hsN]) htN))

theorem lim_comp (t r s : ℝ) (x : H) : Y.lim t r (Y.lim r s x) = Y.lim t s x := by
  have h1 : Tendsto (fun N => Y.sol N s x t - Y.sol N r (Y.lim r s x) t) (ulf : Filter ℕ) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have h2 : Tendsto (fun N => ‖Y.sol N s x r - Y.lim r s x‖) (ulf : Filter ℕ) (𝓝 0) := by
      simpa using ((Y.lim_spec r s x).sub_const (Y.lim r s x)).norm
    refine h2.congr' ?_
    filter_upwards [ev_mem s, ev_mem t, ev_mem r] with N hsN htN hrN
    rw [(sol_solves hsN x).dist_eq (Y.skew N) (sol_solves hrN (Y.lim r s x)) hrN htN, sol_start hrN]
  have h3 := (Y.lim_spec t r (Y.lim r s x)).add h1
  rw [add_zero] at h3
  exact tendsto_nhds_unique h3 ((Y.lim_spec t s x).congr fun N => by abel)

/-- **The evolution** from the time `s` to the time `t`. -/
def V (Y : Sys Q H) (t s : ℝ) : H ≃ₗᵢ[ℂ] H where
  toFun := Y.lim t s
  invFun := Y.lim s t
  left_inv x := by rw [lim_comp, lim_self]
  right_inv x := by rw [lim_comp, lim_self]
  map_add' := lim_add t s
  map_smul' := lim_smul t s
  norm_map' := norm_lim t s

theorem V_apply (t s : ℝ) (x : H) : Y.V t s x = Y.lim t s x := rfl

theorem V_holder (s T : ℝ) (hs : |s| ≤ T) (q : Q) : ∃ L : ℝ, 0 ≤ L ∧ (∀ᶠ N : ℕ in (ulf : Filter ℕ), ∀ t ∈ Icc (-T) T, ∀ t' ∈ Icc (-T) T,
    ‖Y.sol N s (Y.j.emb q) t - Y.sol N s (Y.j.emb q) t'‖ ^ 2 ≤ L * |t - t'|) ∧
    ∀ t ∈ Icc (-T) T, ∀ t' ∈ Icc (-T) T, ‖Y.V t s (Y.j.emb q) - Y.V t' s (Y.j.emb q)‖ ^ 2 ≤ L * |t - t'| := by
  obtain ⟨L, hL0, hL⟩ := Y.holder T q
  have h1 : ∀ᶠ N : ℕ in (ulf : Filter ℕ), ∀ t ∈ Icc (-T) T, ∀ t' ∈ Icc (-T) T,
      ‖Y.sol N s (Y.j.emb q) t - Y.sol N s (Y.j.emb q) t'‖ ^ 2 ≤ L * |t - t'| := by
    filter_upwards [ev_mem T, ev_mem s] with N hTN hsN
    exact hL N N _ s hTN.2 (sol_solves hsN _) (abs_le.1 hs) (sol_start hsN _)
  refine ⟨L, hL0, h1, fun t ht t' ht' => ?_⟩
  refine le_of_tendsto (((Y.lim_spec t s (Y.j.emb q)).sub (Y.lim_spec t' s (Y.j.emb q))).norm.pow 2) ?_
  filter_upwards [h1] with N hN using hN t ht t' ht'

/-- **The evolution is strongly continuous.** -/
theorem V_continuous (s : ℝ) (x : H) : Continuous fun t => Y.V t s x := by
  have h1 : ∀ q : Q, Continuous fun t => Y.V t s (Y.j.emb q) := fun q => by
    rw [Metric.continuous_iff]
    intro t δ hδ
    obtain ⟨L, hL0, -, hL⟩ := Y.V_holder s (max |s| (|t| + 1)) (le_max_left _ _) q
    refine ⟨min 1 (δ ^ 2 / (L + 1)), by positivity, fun t' ht' => ?_⟩
    rw [Real.dist_eq] at ht'
    have k1 : |t' - t| < 1 := ht'.trans_le (min_le_left _ _)
    have k2 : |t' - t| < δ ^ 2 / (L + 1) := ht'.trans_le (min_le_right _ _)
    have m1 : t ∈ Icc (-(max |s| (|t| + 1))) (max |s| (|t| + 1)) :=
      abs_le.1 ((by linarith : |t| ≤ |t| + 1).trans (le_max_right _ _))
    have m2 : t' ∈ Icc (-(max |s| (|t| + 1))) (max |s| (|t| + 1)) :=
      abs_le.1 (((abs_le.2 ⟨by linarith [neg_abs_le t, (abs_lt.1 k1).1], by linarith [le_abs_self t, (abs_lt.1 k1).2]⟩ :
        |t'| ≤ |t| + 1)).trans (le_max_right _ _))
    have h2 := hL t' m2 t m1
    rw [lt_div_iff₀ (by positivity)] at k2
    rw [dist_eq_norm]
    refine lt_of_pow_lt_pow_left₀ 2 hδ.le (h2.trans_lt ?_)
    nlinarith [abs_nonneg (t' - t)]
  refine continuous_of_uniform_approx_of_continuous fun u hu => ?_
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_uniformity_dist.1 hu
  obtain ⟨_, hz, ⟨q, rfl⟩⟩ := Metric.dense_iff.1 Y.j.dense x δ hδ
  refine ⟨_, h1 q, fun t => hsub ?_⟩
  rw [dist_eq_norm, ← map_sub, LinearIsometryEquiv.norm_map, ← dist_eq_norm, dist_comm]
  exact hz

/-- The vector `h(t) f − l(t) f` for `f` in the domains, `g₀ = (h₀ + 1) f`, `g₁ = B f`. -/
def gv (Y : Sys Q H) (f g₀ g₁ : H) (t : ℝ) : H := g₀ + (Y.ε t : ℂ) • g₁ - ((1 + Y.l t : ℝ) : ℂ) • f

theorem c_gv (f g₀ g₁ : H) : Continuous (Y.gv f g₀ g₁) :=
  (continuous_const.add ((Complex.continuous_ofReal.comp Y.cε).smul continuous_const)).sub
    ((Complex.continuous_ofReal.comp (continuous_const.add Y.cl)).smul continuous_const)

section weak

variable {φ : Q} {g₀ g₁ : H} (h₀ : ∀ v, ⟪v, φ⟫_ℂ = ⟪Y.j.emb v, g₀⟫_ℂ) (h₁ : ∀ v, ⟪v, Y.B φ⟫_ℂ = ⟪Y.j.emb v, g₁⟫_ℂ)
include h₀ h₁

/-- The form at the time `t` against a vector of the domains. -/
theorem form_dom (t : ℝ) (v : Q) : ⟪φ, Y.M t v⟫_ℂ = ⟪g₀ + (Y.ε t : ℂ) • g₁, Y.j.emb v⟫_ℂ := by
  rw [← symm_of_one_le (Y.oneM t), ← inner_conj_symm, inner_pert, h₀, h₁, ← inner_conj_symm (_ + _), inner_add_right, inner_smul_right]

/-- **The weak equation, for a vector of the form domain.** -/
theorem weak_emb (s : ℝ) (q : Q) (t₀ : ℝ) : HasDerivAt (fun t => ⟪Y.j.emb φ, Y.V t s (Y.j.emb q)⟫_ℂ)
    (-Complex.I * (Y.r t₀ : ℂ) * ⟪Y.gv (Y.j.emb φ) g₀ g₁ t₀, Y.V t₀ s (Y.j.emb q)⟫_ℂ) t₀ := by
  set f := Y.j.emb φ with hf
  set x := Y.j.emb q with hx
  set T := max |s| (|t₀| + 1) with hT
  have hs : |s| ≤ T := le_max_left _ _
  have ht₀ : t₀ ∈ Icc (-T) T := abs_le.1 ((by linarith : |t₀| ≤ |t₀| + 1).trans (le_max_right _ _))
  obtain ⟨L, hL0, hL, -⟩ := Y.V_holder s T hs q
  obtain ⟨C, hC0, hC⟩ := Y.energy T
  obtain ⟨m, hm0, hm⟩ := exists_bound_Icc Y.cM T
  obtain ⟨ρ, hρ0, hρ⟩ := exists_bound_Icc Y.cr T
  set gg : ℝ → H := fun t => g₀ + (Y.ε t : ℂ) • g₁ with hgg
  have cgg : Continuous gg := continuous_const.add ((Complex.continuous_ofReal.comp Y.cε).smul continuous_const)
  obtain ⟨γ, hγ0, hγ⟩ := exists_bound_Icc cgg T
  -- the velocity with the finite solution in place of the limit
  set G : ℝ → H := fun t => (Y.r t : ℂ) • Y.gv f g₀ g₁ t with hG
  have cG : Continuous G := (Complex.continuous_ofReal.comp Y.cr).smul (Y.c_gv f g₀ g₁)
  set d : ℕ → ℝ := fun N => ρ * (‖Y.J N f - φ‖ * (m * (C * ‖q‖)) + γ * ‖x - Y.P N x‖) with hd
  have hd0 : Tendsto d (ulf : Filter ℕ) (𝓝 0) := by
    have k1 : Tendsto (fun N => ‖Y.J N f - φ‖) atTop (𝓝 0) := by
      simpa using ((Y.J_emb_tendsto φ).sub_const φ).norm
    have k2 : Tendsto (fun N => ‖x - Y.P N x‖) atTop (𝓝 0) := by
      simpa using ((tendsto_const_nhds (x := x)).sub (Y.P_tendsto x)).norm
    have := (((k1.mul_const (m * (C * ‖q‖))).add (k2.const_mul γ)).const_mul ρ).mono_left ulf_le
    simpa using this
  -- the finite velocity
  have hvel : ∀ᶠ N : ℕ in (ulf : Filter ℕ), ∀ t ∈ Icc (-T) T,
      ‖⟪f, Y.A N t (Y.sol N s x t)⟫_ℂ - -Complex.I * ⟪G t, Y.sol N s x t⟫_ℂ‖ ≤ d N := by
    filter_upwards [ev_mem T, ev_mem s] with N hTN hsN t ht
    have hsub : Icc (-T) T ⊆ Icc (-(N : ℝ)) N := Icc_subset_Icc (neg_le_neg hTN.2) hTN.2
    set u := Y.sol N s x t with hu
    have hw : ‖Y.J N u‖ ≤ C * ‖q‖ := hC N N _ s q hTN.2 (sol_solves hsN _) (abs_le.1 hs) (sol_start hsN _) t ht
    have htail : ‖u - Y.P N u‖ = ‖x - Y.P N x‖ := by
      rw [hu, tail (sol_solves hsN _) hsN (hsub ht), sol_start hsN]
    have e1 : ⟪f, Y.A N t u⟫_ℂ - -Complex.I * ⟪G t, u⟫_ℂ =
        -Complex.I * (Y.r t : ℂ) * (⟪Y.J N f - φ, Y.M t (Y.J N u)⟫_ℂ - ⟪gg t, u - Y.P N u⟫_ℂ) := by
      have k1 : ⟪φ, Y.M t (Y.J N u)⟫_ℂ = ⟪gg t, Y.P N u⟫_ℂ := form_dom h₀ h₁ t _
      have k2 : ⟪G t, u⟫_ℂ = (Y.r t : ℂ) * (⟪gg t, u⟫_ℂ - ((1 + Y.l t : ℝ) : ℂ) * ⟪f, u⟫_ℂ) := by
        show ⟪(Y.r t : ℂ) • (gg t - ((1 + Y.l t : ℝ) : ℂ) • f), u⟫_ℂ = _
        rw [inner_smul_left, inner_sub_left, inner_smul_left, Complex.conj_ofReal, Complex.conj_ofReal]
      rw [A_apply, inner_smul_right, inner_sub_right, inner_smul_right, inner_G, k2, inner_sub_left, k1, inner_sub_right]
      ring
    rw [e1, norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real]
    refine mul_le_mul (hρ t ht) ((norm_sub_le _ _).trans (add_le_add ?_ ?_)) (norm_nonneg _) hρ0
    · refine (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
      exact ((Y.M t).le_opNorm _).trans (mul_le_mul (hm t ht) hw (norm_nonneg _) hm0)
    · rw [← htail]
      exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hγ t ht) (norm_nonneg _))
  rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro η hη
  -- near `t₀` the velocity changes little, uniformly in `N`
  have h2 : ∀ᶠ t in 𝓝 t₀, ‖G t - G t₀‖ * ‖x‖ ≤ η / 3 ∧ ‖G t₀‖ * √(L * |t - t₀|) ≤ η / 3 := by
    have c1 : Continuous fun t => ‖G t - G t₀‖ * ‖x‖ := (cG.sub continuous_const).norm.mul continuous_const
    have c2 : Continuous fun t => ‖G t₀‖ * √(L * |t - t₀|) := by fun_prop
    have t1 := c1.tendsto t₀
    have t2 := c2.tendsto t₀
    simp only [sub_self, norm_zero, zero_mul, abs_zero, mul_zero, Real.sqrt_zero] at t1 t2
    exact (t1.eventually_le_const (by positivity)).and (t2.eventually_le_const (by positivity))
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 h2
  have h3 : ∀ᶠ t in 𝓝 t₀, |t - t₀| < min δ 1 := by
    filter_upwards [Metric.ball_mem_nhds t₀ (show 0 < min δ 1 by positivity)] with t ht
    rwa [Metric.mem_ball, Real.dist_eq] at ht
  filter_upwards [h3] with t ht
  have near : ∀ y ∈ uIcc t₀ t, |y - t₀| ≤ |t - t₀| := fun y hy => abs_sub_left_of_mem_uIcc hy
  have memT : ∀ y ∈ uIcc t₀ t, y ∈ Icc (-T) T := fun y hy => by
    have k1 := (near y hy).trans_lt (ht.trans_le (min_le_right _ _))
    refine abs_le.1 (le_trans ?_ (le_max_right _ _))
    have := abs_sub_abs_le_abs_sub y t₀
    linarith
  -- the limit of the finite estimate
  have fin : ∀ᶠ N : ℕ in (ulf : Filter ℕ), ‖⟪f, Y.sol N s x t⟫_ℂ - ⟪f, Y.sol N s x t₀⟫_ℂ -
      ((t - t₀ : ℝ) : ℂ) * (-Complex.I * ⟪G t₀, Y.sol N s x t₀⟫_ℂ)‖ ≤ η * |t - t₀| := by
    filter_upwards [hvel, hL, ev_mem T, ev_mem s, hd0.eventually_le_const (show 0 < η / 3 by positivity)] with N hv hLN hTN hsN hdN
    have hsub : Icc (-T) T ⊆ Icc (-(N : ℝ)) N := Icc_subset_Icc (neg_le_neg hTN.2) hTN.2
    set c := -Complex.I * ⟪G t₀, Y.sol N s x t₀⟫_ℂ with hc
    have hder : ∀ y ∈ uIcc t₀ t, HasDerivWithinAt (fun y => ⟪f, Y.sol N s x y⟫_ℂ - (y : ℂ) * c)
        (⟪f, Y.A N y (Y.sol N s x y)⟫_ℂ - c) (uIcc t₀ t) y := fun y hy => by
      have k1 := (hasDerivWithinAt_const y (Icc (-(N : ℝ)) N) f).inner ℂ (sol_solves (Y := Y) hsN x y (hsub (memT y hy)))
      rw [inner_zero_left, add_zero] at k1
      have k2 : HasDerivAt (fun y : ℝ => (y : ℂ) * c) c y := by
        have k3 := (Complex.ofRealCLM.hasDerivAt (x := y)).mul_const c
        rwa [Complex.ofRealCLM_apply, Complex.ofReal_one, one_mul] at k3
      have k4 := (k1.mono fun z hz => hsub (memT z hz)).sub k2.hasDerivWithinAt
      exact k4
    have hbd : ∀ y ∈ uIcc t₀ t, ‖⟪f, Y.A N y (Y.sol N s x y)⟫_ℂ - c‖ ≤ η := fun y hy => by
      have k1 := hv y (memT y hy)
      have k2 : ‖Y.sol N s x y‖ = ‖x‖ := norm_sol hsN (hsub (memT y hy)) x
      obtain ⟨k3, -⟩ := hball (show dist y t₀ < δ by
        rw [Real.dist_eq]; exact (near y hy).trans_lt (ht.trans_le (min_le_left _ _)))
      obtain ⟨-, k4⟩ := hball (show dist y t₀ < δ by
        rw [Real.dist_eq]; exact (near y hy).trans_lt (ht.trans_le (min_le_left _ _)))
      have k5 : ‖Y.sol N s x y - Y.sol N s x t₀‖ ≤ √(L * |y - t₀|) := Real.le_sqrt_of_sq_le (hLN y (memT y hy) t₀ ht₀)
      have e : ⟪f, Y.A N y (Y.sol N s x y)⟫_ℂ - c = (⟪f, Y.A N y (Y.sol N s x y)⟫_ℂ - -Complex.I * ⟪G y, Y.sol N s x y⟫_ℂ) +
          -Complex.I * (⟪G y - G t₀, Y.sol N s x y⟫_ℂ + ⟪G t₀, Y.sol N s x y - Y.sol N s x t₀⟫_ℂ) := by
        rw [hc, inner_sub_left, inner_sub_right]; ring
      rw [e]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_neg, Complex.norm_I, one_mul]
      have k6 : ‖⟪G y - G t₀, Y.sol N s x y⟫_ℂ‖ ≤ η / 3 := (norm_inner_le_norm _ _).trans (by rw [k2]; exact k3)
      have k7 : ‖⟪G t₀, Y.sol N s x y - Y.sol N s x t₀⟫_ℂ‖ ≤ η / 3 :=
        (norm_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_left k5 (norm_nonneg _)).trans k4)
      have k8 := norm_add_le ⟪G y - G t₀, Y.sol N s x y⟫_ℂ ⟪G t₀, Y.sol N s x y - Y.sol N s x t₀⟫_ℂ
      linarith
    have k := (convex_uIcc t₀ t).norm_image_sub_le_of_norm_hasDerivWithin_le hder hbd left_mem_uIcc right_mem_uIcc
    rw [Real.norm_eq_abs] at k
    refine le_trans (le_of_eq (congrArg norm ?_)) k
    push_cast
    ring
  have lims := (((tendsto_const_nhds (x := f)).inner (𝕜 := ℂ) (Y.lim_spec t s x)).sub ((tendsto_const_nhds (x := f)).inner (𝕜 := ℂ)
    (Y.lim_spec t₀ s x))).sub ((((tendsto_const_nhds (x := G t₀)).inner (𝕜 := ℂ) (Y.lim_spec t₀ s x)).const_mul (-Complex.I)).const_mul
      ((t - t₀ : ℝ) : ℂ))
  have h4 := le_of_tendsto lims.norm fin
  rw [Real.norm_eq_abs]
  refine le_trans (le_of_eq (congrArg norm ?_)) h4
  have e : ⟪G t₀, Y.lim t₀ s x⟫_ℂ = (Y.r t₀ : ℂ) * ⟪Y.gv f g₀ g₁ t₀, Y.lim t₀ s x⟫_ℂ := by
    show ⟪(Y.r t₀ : ℂ) • Y.gv f g₀ g₁ t₀, _⟫_ℂ = _
    rw [inner_smul_left, Complex.conj_ofReal]
  rw [e, V_apply, V_apply, Complex.real_smul]
  ring

/-- **The weak equation, for every state.** -/
theorem weak (s : ℝ) (x : H) (t₀ : ℝ) : HasDerivAt (fun t => ⟪Y.j.emb φ, Y.V t s x⟫_ℂ)
    (-Complex.I * (Y.r t₀ : ℂ) * ⟪Y.gv (Y.j.emb φ) g₀ g₁ t₀, Y.V t₀ s x⟫_ℂ) t₀ := by
  obtain ⟨xs, hxs, hlim⟩ := mem_closure_iff_seq_limit.1 (Y.j.dense x)
  choose q hq using hxs
  obtain ⟨C, hC0, hC⟩ := exists_bound_Icc (((Complex.continuous_ofReal.comp Y.cr).smul (Y.c_gv (Y.j.emb φ) g₀ g₁))) (|t₀| + 1)
  refine hasDerivAt_of_tendstoUniformlyOn (l := atTop) (s := Ioo (t₀ - 1) (t₀ + 1)) isOpen_Ioo
    (f := fun n t => ⟪Y.j.emb φ, Y.V t s (Y.j.emb (q n))⟫_ℂ)
    (f' := fun n t => -Complex.I * (Y.r t : ℂ) * ⟪Y.gv (Y.j.emb φ) g₀ g₁ t, Y.V t s (Y.j.emb (q n))⟫_ℂ)
    (g' := fun t => -Complex.I * (Y.r t : ℂ) * ⟪Y.gv (Y.j.emb φ) g₀ g₁ t, Y.V t s x⟫_ℂ)
    ?_ (Eventually.of_forall fun n t _ => weak_emb h₀ h₁ s (q n) t) (fun t _ => ?_) ⟨by linarith, by linarith⟩
  · rw [Metric.tendstoUniformlyOn_iff]
    intro δ hδ
    have h1 : Tendsto (fun n => C * ‖x - Y.j.emb (q n)‖) atTop (𝓝 0) := by
      have := (((tendsto_const_nhds (x := x)).sub hlim).norm).const_mul C
      simp only [sub_self, norm_zero, mul_zero] at this
      exact this.congr fun n => by rw [hq]
    filter_upwards [h1.eventually_lt_const hδ] with n hn t ht
    have ht' : t ∈ Icc (-(|t₀| + 1)) (|t₀| + 1) :=
      ⟨by linarith [ht.1, neg_abs_le t₀], by linarith [ht.2, le_abs_self t₀]⟩
    rw [dist_eq_norm, ← mul_sub, ← inner_sub_right, ← map_sub]
    refine lt_of_le_of_lt ?_ hn
    have e : -Complex.I * (Y.r t : ℂ) * ⟪Y.gv (Y.j.emb φ) g₀ g₁ t, Y.V t s (x - Y.j.emb (q n))⟫_ℂ =
        -Complex.I * ⟪(Y.r t : ℂ) • Y.gv (Y.j.emb φ) g₀ g₁ t, Y.V t s (x - Y.j.emb (q n))⟫_ℂ := by
      rw [inner_smul_left, Complex.conj_ofReal]; ring
    rw [e, norm_mul, norm_neg, Complex.norm_I, one_mul]
    refine (norm_inner_le_norm _ _).trans ?_
    rw [LinearIsometryEquiv.norm_map]
    exact mul_le_mul_of_nonneg_right (hC t ht') (norm_nonneg _)
  · have h1 : Tendsto (fun n => Y.V t s (Y.j.emb (q n))) atTop (𝓝 (Y.V t s x)) :=
      (((Y.V t s).continuous.tendsto x).comp hlim).congr fun n => by rw [Function.comp_apply, hq]
    exact (tendsto_const_nhds (x := Y.j.emb φ)).inner (𝕜 := ℂ) h1

end weak

/-- **The unitary evolution of the time-dependent Hamiltonian exists.** -/
theorem exists_flow (Y : Sys Q H) : ∃ V : ℝ → ℝ → H ≃ₗᵢ[ℂ] H, (∀ τ, V τ τ = 1) ∧ (∀ ρ σ τ, V τ σ * V σ ρ = V τ ρ) ∧
    (∀ σ x, Continuous fun τ => V τ σ x) ∧
    ∀ (φ : Q) (g₀ g₁ : H), (∀ v, ⟪v, φ⟫_ℂ = ⟪Y.j.emb v, g₀⟫_ℂ) → (∀ v, ⟪v, Y.B φ⟫_ℂ = ⟪Y.j.emb v, g₁⟫_ℂ) → ∀ (σ : ℝ) (x : H) (τ : ℝ),
      HasDerivAt (fun t => ⟪Y.j.emb φ, V t σ x⟫_ℂ) (-Complex.I * (Y.r τ : ℂ) * ⟪Y.gv (Y.j.emb φ) g₀ g₁ τ, V τ σ x⟫_ℂ) τ :=
  ⟨Y.V, fun τ => LinearIsometryEquiv.ext fun x => lim_self τ x, fun ρ σ τ => LinearIsometryEquiv.ext fun x => lim_comp τ σ ρ x,
    V_continuous, fun _ _ _ h₀ h₁ σ x τ => weak h₀ h₁ σ x τ⟩

end Sys

end RH.GravityLaw.Root
