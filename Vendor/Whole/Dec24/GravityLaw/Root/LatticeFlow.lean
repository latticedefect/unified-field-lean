import Vendor.Whole.Dec24.GravityLaw.Root.Lattice
import Vendor.Whole.Dec24.GravityLaw.Root.Propagator
import Vendor.Whole.Dec24.GravityLaw.Root.Recollapse

/-!
# The evolution of the lattice theory with the couplings of the Gowdy metric

* `exists_latticeFlow`: for couplings `g`, `c` whose `eps` is of class `C¹` and whose `rate` is continuous there is an evolution with
  `IsLatticeFlow`. `exists_gowdyFlow`: in particular for `gRen Z ħ`, `cCl ħ`, the couplings of the quantised Gowdy wave map with any
  renormalisation, on any number of points.
* `freeFlow`: the evolution of `n + 1` independent billiards; `freeFlow_waves`: it multiplies a product of Hecke waves by the phase of the
  sum of their eigenvalues.
* `flow_decouples`: **decoupling of the evolution at the singularity.** For every evolution with `IsLatticeFlow` for the Gowdy couplings and
  every state `x`, `V (τ + s) τ x` tends to `freeFlow s x` as `τ → ∞`, uniformly for all later times `s ≥ 0`.

On the proof path: the clauses of `RH.GravityLaw.Root.RootII` about the evolution at a finite number of points hold, and at every finite
number of points the evolution becomes that of independent billiards at the singularity.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.GravityLaw.Root

open MeasureTheory Set UpperHalfPlane Filter RH.BilliardBound RH.GravityLaw.ManyPoints

open scoped Topology InnerProductSpace NNReal Real

variable {κ : Type*} (T : WaveSystem κ)

/-! ## 1. Existence -/

/-- **The lattice theory with time-dependent couplings has a unitary evolution.** -/
theorem exists_latticeFlow (L : ℝ) (g c : ℕ → ℝ → ℝ) (n : ℕ) {ε' : ℝ → ℝ} (hd : ∀ τ, HasDerivAt (eps g n) (ε' τ) τ)
    (hc : Continuous ε') (hr : Continuous (rate L g c n)) : ∃ V, IsLatticeFlow T L g c n V := by
  have ce : Continuous (eps g n) := continuous_iff_continuousAt.2 fun τ => (hd τ).continuousAt
  have cl : Continuous fun τ => lamN T (n + 1) 0 (eps g n τ) :=
    (lamN_continuousOn T (n + 1) 0).comp_continuous ce fun τ => eps_nonneg g n τ
  let Y : Sys (QN (n + 1)) (HN (n + 1)) :=
    { j := formE T (n + 1), S := spec0 T (n + 1), B := coupOp (n + 1), posB := coupOp_isPositive (n + 1), ε := eps g n, ε' := ε',
      r := rate L g c n, l := fun τ => lamN T (n + 1) 0 (eps g n τ), dε := hd, cε' := hc, nε := eps_nonneg g n, cr := hr, cl := cl }
  obtain ⟨V, h1, h2, h3, h4⟩ := Y.exists_flow
  refine ⟨V, h1, h2, h3, fun σ x f τ => ?_⟩
  obtain ⟨φ, k, e1, e2, e3, -, e4⟩ := ham_dom T (n + 1) f
  obtain ⟨h, e⟩ := e4 (eps_nonneg g n τ)
  refine ⟨h, ?_⟩
  have h5 := h4 φ (ham T (n + 1) le_rfl f + f) k e2 e3 σ x τ
  have e5 : Y.j.emb φ = (f : HN (n + 1)) := e1
  rw [e5] at h5
  refine h5.congr_deriv ?_
  have e6 : Y.gv (f : HN (n + 1)) (ham T (n + 1) le_rfl f + f) k τ =
      ham T (n + 1) (eps_nonneg g n τ) ⟨f, h⟩ - ((lamN T (n + 1) 0 (eps g n τ) : ℝ) : ℂ) • (f : HN (n + 1)) := by
    rw [e]
    show ham T (n + 1) le_rfl f + f + (eps g n τ : ℂ) • k - ((1 + lamN T (n + 1) 0 (eps g n τ) : ℝ) : ℂ) • (f : HN (n + 1)) = _
    push_cast
    rw [add_smul, one_smul]
    abel
  rw [e6, inner_sub_left, inner_smul_left, Complex.conj_ofReal]
  show -Complex.I * ((rate L g c n τ : ℝ) : ℂ) * _ = _
  ring

/-- With a renormalisation the rate is `ħZ/2a` at every time, `a = L/(n + 1)` the spacing. -/
theorem gRen_rate {Z : ℝ → ℕ → ℝ} {ħ L : ℝ} (n : ℕ) (hn : 0 < ħ * Z ħ n) (hL : 0 < L) (τ : ℝ) :
    rate L (gRen Z ħ) (cCl ħ) n τ = ħ * Z ħ n * ((n : ℝ) + 1) / (2 * L) := by
  rw [rate, scaleL, cCl, gRen_sq n hn.le, Real.coe_toNNReal _ (by positivity)]
  have e : Real.exp (-τ) * Real.exp τ = 1 := by rw [← Real.exp_add]; simp
  linear_combination ħ * Z ħ n * ((n : ℝ) + 1) / (2 * L) * e

/-- **The quantised Gowdy wave map on any number of points has a unitary evolution**, for every renormalisation `Z > 0`. -/
theorem exists_gowdyFlow {Z : ℝ → ℕ → ℝ} {ħ L : ℝ} (n : ℕ) (hn : 0 < ħ * Z ħ n) (hL : 0 < L) :
    ∃ V, IsLatticeFlow T L (gRen Z ħ) (cCl ħ) n V := by
  have e : eps (gRen Z ħ) n = fun τ => Real.exp (-2 * τ) / (ħ * Z ħ n) ^ 2 := funext fun τ => gRen_eps n hn.le τ
  refine exists_latticeFlow T L (gRen Z ħ) (cCl ħ) n (ε' := fun τ => -2 * Real.exp (-2 * τ) / (ħ * Z ħ n) ^ 2) (fun τ => ?_) (by fun_prop) ?_
  · rw [e]
    exact ((((hasDerivAt_id τ).const_mul (-2)).exp).div_const _).congr_deriv (by simp; ring)
  · rw [funext (gRen_rate n hn hL)]
    exact continuous_const

/-! ## 2. The evolution of independent billiards -/

variable (n : ℕ)

/-- **The evolution of `n + 1` independent billiards** at the rate `ρ`: `e^{−i s ρ (ham_0 − λ_0)}`, with no coupling of neighbouring points. -/
def freeFlow (ρ s : ℝ) : HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1) :=
  Evolution.flow (eigB T (n + 1) le_rfl) (fun j => ρ * (lamN T (n + 1) j 0 - lamN T (n + 1) 0 0)) s

/-- **On a product of Hecke waves it is the product of the phases of the waves**: the eigenvalues `s_{J i}(1 − s_{J i})` add. -/
theorem freeFlow_waves (ρ s : ℝ) (J : Fin (n + 1) → κ) : freeFlow T n ρ s (T.waveBasis (n + 1) J) =
    Complex.exp (-Complex.I * ((ρ * s : ℝ) : ℂ) * ((∑ i, T.s (J i) * (1 - T.s (J i))) - (lamN T (n + 1) 0 0 : ℝ))) • T.waveBasis (n + 1) J := by
  obtain ⟨h, e⟩ := ham_zero_waveBasis T (n + 1) J
  refine Evolution.ext_coef (eigB T (n + 1) le_rfl) fun j => ?_
  have h1 := repr_ham T (n + 1) le_rfl ⟨_, h⟩ j
  rw [e, Evolution.repr_smul'] at h1
  rw [freeFlow, Evolution.repr_flow, Evolution.repr_smul']
  by_cases h0 : (eigB T (n + 1) le_rfl).repr (T.waveBasis (n + 1) J) j = 0
  · rw [h0, mul_zero, mul_zero]
  · have h2 := mul_right_cancel₀ h0 h1
    rw [h2, Evolution.phase]
    congr 2
    push_cast
    ring

/-- The free evolution keeps the domain and commutes with the uncoupled Hamiltonian. -/
theorem freeFlow_dom (ρ s : ℝ) (f : (ham T (n + 1) le_rfl).domain) :
    ∃ h : freeFlow T n ρ s f ∈ (ham T (n + 1) le_rfl).domain, ham T (n + 1) le_rfl ⟨_, h⟩ = freeFlow T n ρ s (ham T (n + 1) le_rfl f) :=
  ham_of_coef T (n + 1) le_rfl fun j => by
    rw [freeFlow, Evolution.repr_flow, Evolution.repr_flow, repr_ham]; ring

/-- The Schrödinger equation of the free evolution. -/
theorem hasDerivAt_freeFlow (ρ s : ℝ) (f : (ham T (n + 1) le_rfl).domain) : HasDerivAt (fun t => freeFlow T n ρ t f)
    ((-Complex.I * (ρ : ℂ)) • (freeFlow T n ρ s (ham T (n + 1) le_rfl f) - ((lamN T (n + 1) 0 0 : ℝ) : ℂ) • freeFlow T n ρ s f)) s := by
  obtain ⟨hd, e⟩ := Evolution.gen_of_coef (eigB T (n + 1) le_rfl) (fun j => ρ * (lamN T (n + 1) j 0 - lamN T (n + 1) 0 0))
    (f := (f : HN (n + 1))) (g := (ρ : ℂ) • (ham T (n + 1) le_rfl f - ((lamN T (n + 1) 0 0 : ℝ) : ℂ) • (f : HN (n + 1)))) fun j => by
      rw [Evolution.repr_smul', map_sub, lp.coeFn_sub, Pi.sub_apply, Evolution.repr_smul', repr_ham]
      push_cast
      ring
  have h1 := Evolution.hasDerivAt_flow (eigB T (n + 1) le_rfl) (fun j => ρ * (lamN T (n + 1) j 0 - lamN T (n + 1) 0 0)) ⟨f, hd⟩ s
  rw [e] at h1
  refine h1.congr_deriv ?_
  show -Complex.I • freeFlow T n ρ s _ = _
  rw [map_smul, map_sub, map_smul, smul_smul]

/-! ## 3. Decoupling -/

/-- The product rule when one factor is differentiable and the other only against the value of the first. -/
theorem hasDerivAt_inner_weak {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {y v : ℝ → H} {y' : H} {d : ℂ} {s : ℝ}
    (hy : HasDerivAt y y' s) (hv : ContinuousAt v s) (hw : HasDerivAt (fun t => ⟪y s, v t⟫_ℂ) d s) :
    HasDerivAt (fun t => ⟪y t, v t⟫_ℂ) (⟪y', v s⟫_ℂ + d) s := by
  rw [hasDerivAt_iff_tendsto_slope] at hy hw ⊢
  have h1 := (hy.inner (𝕜 := ℂ) (hv.mono_left nhdsWithin_le_nhds)).add hw
  refine h1.congr fun t => ?_
  rw [slope_def_module, slope_def_module, slope_def_module, inner_smul_left_eq_smul, inner_sub_left, ← smul_add]
  congr 1
  ring

section decouple

variable {Z : ℝ → ℕ → ℝ} {ħ L : ℝ} (hn : 0 < ħ * Z ħ n) (hL : 0 < L) {V : ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1)}
  (hV : IsLatticeFlow T L (gRen Z ħ) (cCl ħ) n V)
include hn hL hV

/-- For a state of the domain the distance to the free evolution is at most a constant times `e^(−τ)`. -/
theorem flow_decouples_dom (f : (ham T (n + 1) le_rfl).domain) : ∃ K : ℝ, ∀ τ s : ℝ, 0 ≤ s →
    ‖V (τ + s) τ (f : HN (n + 1)) - freeFlow T n (ħ * Z ħ n * ((n : ℝ) + 1) / (2 * L)) s f‖ ^ 2 ≤ K * Real.exp (-2 * τ) := by
  set ρ := ħ * Z ħ n * ((n : ℝ) + 1) / (2 * L) with hρ
  have hρ0 : 0 < ρ := by positivity
  set D := (ħ * Z ħ n) ^ 2 with hD
  have hD0 : 0 < D := by positivity
  set F := ham T (n + 1) le_rfl f with hF
  set N0 := ‖(f : HN (n + 1))‖ with hN0
  set l0 := lamN T (n + 1) 0 0 with hl0
  have hl : 0 ≤ l0 := le_trans (by positivity) (lamN_lower_bound T (n + 1) le_rfl 0)
  set Cc := 16 * ((n + 1 : ℕ) : ℝ) * √(N0 * (‖F‖ + N0)) with hCc
  set K2 := ρ * (Cc * N0 + 1 / π ^ 2 * l0 * (N0 * N0)) / D with hK2
  have hK20 : 0 ≤ K2 := by positivity
  refine ⟨K2, fun τ s hs => ?_⟩
  set y : ℝ → HN (n + 1) := fun s => freeFlow T n ρ s f with hy
  set v : ℝ → HN (n + 1) := fun s => V (τ + s) τ (f : HN (n + 1)) with hv
  have ny : ∀ s, ‖y s‖ = N0 := fun s => LinearIsometryEquiv.norm_map _ _
  have nv : ∀ s, ‖v s‖ = N0 := fun s => LinearIsometryEquiv.norm_map _ _
  -- the velocity of the overlap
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
      refine e4.trans (mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le ?_) (by positivity))
      have k2 : (⟪φ, φ⟫_ℂ).re = ‖φ‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) φ
      rw [← k2, e2, e1]
      refine (Complex.re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
      rw [show ‖((⟨freeFlow T n ρ s f, hd⟩ : (ham T (n + 1) le_rfl).domain) : HN (n + 1))‖ = N0 from ny s]
      refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (le_of_eq ?_)) (norm_nonneg _)
      rw [e0, LinearIsometryEquiv.norm_map]
      congr 1
      exact ny s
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
        beta_reduce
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

/-- **The evolution of the lattice theory of the Gowdy metric becomes that of independent billiards at the singularity.** For every
evolution `V` with `IsLatticeFlow` for the couplings of the Gowdy wave map, every state `x` and every `η > 0` there is a time `T0` such that from
every time `τ ≥ T0` on, for all later times `τ + s`, the state `V (τ + s) τ x` is within `η` of the free evolution of `x` during `s`. -/
theorem flow_decouples (x : HN (n + 1)) {η : ℝ} (hη : 0 < η) : ∃ T0 : ℝ, ∀ τ s : ℝ, T0 ≤ τ → 0 ≤ s →
    ‖V (τ + s) τ x - freeFlow T n (ħ * Z ħ n * ((n : ℝ) + 1) / (2 * L)) s x‖ ≤ η := by
  have hd : Dense ((ham T (n + 1) le_rfl).domain : Set (HN (n + 1))) := dense_range_res (formE T (n + 1)) (one_le_formM (n + 1) le_rfl)
  obtain ⟨f, hf, hfd⟩ := Metric.dense_iff.1 hd x (η / 3) (by positivity)
  obtain ⟨K, hK⟩ := flow_decouples_dom T n hn hL hV ⟨f, hfd⟩
  have h1 : Tendsto (fun τ : ℝ => K * Real.exp (-2 * τ)) atTop (𝓝 0) := by
    have := (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by norm_num : (-2 : ℝ) < 0))).const_mul K
    rwa [mul_zero] at this
  obtain ⟨T0, hT0⟩ := eventually_atTop.1 (h1.eventually_le_const (show 0 < (η / 3) ^ 2 by positivity))
  refine ⟨T0, fun τ s hτ hs => ?_⟩
  set S := freeFlow T n (ħ * Z ħ n * ((n : ℝ) + 1) / (2 * L)) s
  have h2 : ‖V (τ + s) τ f - S f‖ ≤ η / 3 := le_of_sq_le_sq ((hK τ s hs).trans (hT0 τ hτ)) (by positivity)
  have h3 : ‖x - f‖ < η / 3 := by rw [← dist_eq_norm, dist_comm]; exact hf
  have e : V (τ + s) τ x - S x = V (τ + s) τ (x - f) + (V (τ + s) τ f - S f) - S (x - f) := by
    rw [map_sub, map_sub]; abel
  rw [e]
  refine (norm_sub_le _ _).trans ((add_le_add_left (norm_add_le _ _) _).trans ?_)
  rw [LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map]
  linarith

end decouple

end RH.GravityLaw.Root
