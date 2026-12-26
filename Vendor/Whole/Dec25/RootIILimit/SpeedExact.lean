import Vendor.Whole.Dec25.RootIILimit.WindowVelocity
import Vendor.Whole.Dec25.RootIILimit.CausalLocal
import Vendor.Whole.Dec24.GravityLaw.QuantumWalls.Abstract

/-!
# The commutator of the Hamiltonian with an insertion, exactly; the heat a moving field needs at one number of points; the derivative of an insertion in the time

Notation: `p' = e^{−is} p`, `q' = e^{is} q`, `M_ε` the form of the lattice at the coupling `ε`, `g_k = gphi a c k` the components of the hyperbolic gradient of the phase `s = ∑_i c_i a(z_i)`,
`∇_k q` the component `k` of `q` in the form domain. *Commutator form*: `⟪p', M_ε q⟫ − ⟪p, M_ε q'⟫`. The heat of a state is `|rate| · enN`.

* `coup_comm`, `comm_free`: the coupling drops out of the commutator form, so it is the same at every `ε`.
* **`comm_exact`**: the commutator form is `i ∑_k (⟪p', g_k ∇_k q⟫ − ⟪g_k ∇_k p, q'⟫)`, for every observable of class `C¹` with bounded hyperbolic gradient. No second derivative of the phase, no `ε`, no
  lowest energy. The sign was checked by computation on one point of an interval before the proof.
* `comm_current_eq`, **`comm_current`**: for ANY real function `β` (the same for the two states), with `b_q = ∑_k g_k ∇_k q + β q` and the same for `p`, the commutator form is `i (⟪p', b_q⟫ − ⟪b_p, q'⟫)`, so at most
  `‖p‖ ‖b_q‖ + ‖q‖ ‖b_p‖`. `latU_sub_sq_le_current`: the displacement of an insertion between two times from that bound.
* `ground_comm_zero`, **`vac_comm_zero`**: on a state of lowest energy, at its own coupling, the commutator form is `0`. `vac_mean_still`: the mean of an insertion in the lowest state of the time `0` has derivative
  `0` at the time `0`.
* **`hasDerivAt_latU`**: `d/dt ⟪y, latU (t, v, h) x⟫ = −i · rate · (commutator form)` for all `x`, `y` whose states at the time `t` are in the form domain, at every time.
* **`heat_of_speed`**: `speed_le` read backwards at one `n`, by the choice of its `δ`. `heat_of_speed_gowdy`: `(v₀ − 6C²Lb²·ħZ)² ≤ 16·C²Lb²·(ħZ·Q)`, `Q` a bound of the two heats. `heat_of_displacement`: the same for a
  displacement `d` between two times.

**Used by name**: `mem_form_of_weak`, `green_two_core`, `IsForm` (`ManyPoints/GreenTwo.lean`), `green_QN`, `embN_injective`, `dense_toQ` (`ManyPoints/Geometry.lean`), `inner_coupOp` (`ManyPoints/Coupling.lean`), `inner_pert`
(`ManyPoints/Perturbation.lean`), `phaseOp_adjoint` (`ManyPoints/Lattice.lean`), `IsGround` (`ManyPoints/GroundOne.lean`), `isGround_vac` (`ManyPoints/Vacuum.lean`), `comp_expF`, `gphi`, `exp_form`, `phase_form`
(`TimesPhase.lean`), `mulOp`, `mulOp_symm`, `mulOp_comm` (`CausalLocal.lean`), `weak_tendsto` (`TimesForm.lean`), `inner_tendsto_strong_weak`
(`QuantumWalls/Abstract.lean`), `path_bounded` (`FlipForm.lean`), `exists_path` (`FlipLaw.lean`), `latU_inner_eq` (`WindowVelocity.lean`),
`speed_le`, `latU_sub_sq_le` (`SpeedEnergy.lean`), `latSys`, `Sys.eq_V`, `weakAt_of_flow`, `gRen_data` (`FlowUnique.lean`), `gRen_rate` (`Root/LatticeFlow.lean`).

**New**: the statements above, and `form_of_weak_inner`: the vector that `mem_form_of_weak` returns pairs with the form domain as the weak gradient does (from its norm bound, applied to `X + r y` for all real `r`).
`phase_core` repeats the construction in the proof of `exp_core`, whose statement keeps only a norm.

**How thin each is.** `coup_comm` and `vac_comm_zero` are a few lines from `inner_coupOp` and from the definition of `IsGround`. `heat_of_speed` is a choice of `δ`; it is empty when `v₀` is below `6C²Lb²·ħZ`, and the displacement form
when `d²/(2|τ' − τ|)` is. `comm_exact` is an integration by parts; its content is that it holds with one derivative of the phase and on the whole form domain. `hasDerivAt_latU` turns the integral of `latU_inner_eq` into a derivative; what it
needs is that the commutator form is continuous along the evolution, and that comes from `comm_exact`. In `comm_current` the function `β` is free, but one `β` must serve both states. `comm_exact`, `comm_current` and `hasDerivAt_latU` use nothing particular to the billiard table or to the Gowdy couplings.

**What this does not say.** All of it is at one number of points. The components of `e^{is} u` in the form domain are not identified in this file (only its pairings are; `phase_comp` in `DirQuiet.lean` identifies them), so the exact commutator on a kicked lowest state, the exact heat of a kick and a motion
caused by it are not here. Nothing bounds the heat or `‖b_q‖` of the evolved states, from above or below, and `‖b_q‖² ≤ (slope) · heat` for a good `β` is not proved, so `comm_current` is not claimed to contain `speed_le`. For
test functions with `∫ h ≠ 0` the choice `β = 0` was computed, on a one-dimensional toy at zero coupling and not proved, to be in general no better than the slope times the kinetic form. The commutator form pairs the gradient of the phase with the gradient of the states; it is not a
Poisson bracket of two functions of the positions, which is `0`. `heat_of_speed` is a necessary condition on a field that moves; no field is shown to move, and nothing here discharges an input of Root II, or proves or refutes `RootIISplit`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.GravityLaw.RootIILimit

open MeasureTheory Set UpperHalfPlane Filter RH.BilliardBound RH.GravityLaw.ManyPoints RH.GravityLaw.Root RH.GravityLaw.Root.Sys

open scoped Topology InnerProductSpace NNReal ComplexConjugate BoundedContinuousFunction

variable {N : ℕ}

/-! ## 1. The coupling drops out -/

/-- **The coupling drops out of the commutator with a phase**: it is a multiplication, and so is the phase. -/
theorem coup_comm (s : C(Fin N → ℍ, ℝ)) {p q p' q' : QN N} (hp' : embN N p' = (phaseU s).symm (embN N p)) (hq' : embN N q' = phaseU s (embN N q)) :
    ⟪p', coupOp N q⟫_ℂ = ⟪p, coupOp N q'⟫_ℂ := by
  have hp1 : embN N p' = phaseOp (-s) (embN N p) := hp'
  have hq1 : embN N q' = phaseOp s (embN N q) := hq'
  rw [inner_coupOp, inner_coupOp]
  refine integral_congr_ae ?_
  filter_upwards [phaseOp_ae (-s) (embN N p), phaseOp_ae s (embN N q)] with z h1 h2
  rw [hp1, hq1, h1, h2, map_mul, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, ContinuousMap.neg_apply]
  push_cast
  rw [neg_mul_neg]
  ring

/-- So the commutator does not depend on the coupling: it is that of the kinetic form. -/
theorem comm_free (ε : ℝ) (s : C(Fin N → ℍ, ℝ)) {p q p' q' : QN N} (hp' : embN N p' = (phaseU s).symm (embN N p))
    (hq' : embN N q' = phaseU s (embN N q)) : ⟪p', formM N ε q⟫_ℂ - ⟪p, formM N ε q'⟫_ℂ = ⟪p', q⟫_ℂ - ⟪p, q'⟫_ℂ := by
  rw [inner_pert, inner_pert, coup_comm s hp' hq']
  ring

/-! ## 2. Pairings with the gradient of a product -/

/-- **`mem_form_of_weak` with its projection property**: the vector of the form domain over a state with a weak gradient pairs with every vector of the form domain as the
pair (state, weak gradient) does. -/
theorem form_of_weak_inner {κ : Type*} (T : WaveSystem κ) (X : GS N) (h : ∀ (J : Fin N → κ) i,
    ⟪X none, lv i (T.waveC J)⟫_ℂ = ⟪X (some (i, true)), cv (some (i, true)) (T.waveC J)⟫_ℂ +
      ⟪X (some (i, false)), cv (some (i, false)) (T.waveC J)⟫_ℂ) :
    ∃ u : QN N, embN N u = X none ∧ ∀ y : QN N, ⟪u, y⟫_ℂ = ⟪X, (y : GS N)⟫_ℂ := by
  obtain ⟨u, hu, -⟩ := mem_form_of_weak T X h
  have key : ∀ y : QN N, (⟪u, y⟫_ℂ).re = (⟪X, (y : GS N)⟫_ℂ).re := fun y => by
    have h1 : ∀ r : ℝ, ‖u‖ ^ 2 + 2 * (r * (⟪u, y⟫_ℂ).re) ≤ ‖X‖ ^ 2 + 2 * (r * (⟪X, (y : GS N)⟫_ℂ).re) := fun r => by
      set w : QN N := (r : ℂ) • y with hw
      obtain ⟨v, hv, hv2⟩ := mem_form_of_weak T (X + (w : GS N)) fun J i => by
        have k := green_QN i w (T.waveC J)
        rw [embN_apply] at k
        simp only [PiLp.add_apply, inner_add_left]
        rw [h, k]
        ring
      obtain rfl : v = u + w := embN_injective (by rw [hv, map_add, hu]; rfl)
      have h2 := pow_le_pow_left₀ (norm_nonneg _) hv2 2
      have a1 : ‖u + w‖ ^ 2 = ‖u‖ ^ 2 + 2 * (⟪u, w⟫_ℂ).re + ‖w‖ ^ 2 := @norm_add_sq ℂ _ _ _ _ _ _
      have a2 : ‖X + (w : GS N)‖ ^ 2 = ‖X‖ ^ 2 + 2 * (⟪X, (w : GS N)⟫_ℂ).re + ‖(w : GS N)‖ ^ 2 := @norm_add_sq ℂ _ _ _ _ _ _
      have a3 : ‖(w : GS N)‖ = ‖w‖ := rfl
      have a4 : (⟪u, w⟫_ℂ).re = r * (⟪u, y⟫_ℂ).re := by
        have k : ⟪u, w⟫_ℂ = (r : ℂ) * ⟪u, y⟫_ℂ := inner_smul_right u y (r : ℂ)
        rw [k, Complex.re_ofReal_mul]
      have a5 : (⟪X, (w : GS N)⟫_ℂ).re = r * (⟪X, (y : GS N)⟫_ℂ).re := by
        rw [hw, Submodule.coe_smul, inner_smul_right, Complex.re_ofReal_mul]
      rw [a1, a2, a3, a4, a5] at h2
      linarith
    by_contra hne
    have hd : (⟪u, y⟫_ℂ).re - (⟪X, (y : GS N)⟫_ℂ).re ≠ 0 := sub_ne_zero.2 hne
    have h3 := h1 ((‖X‖ ^ 2 - ‖u‖ ^ 2 + 1) / (2 * ((⟪u, y⟫_ℂ).re - (⟪X, (y : GS N)⟫_ℂ).re)))
    have h4 : (‖X‖ ^ 2 - ‖u‖ ^ 2 + 1) / (2 * ((⟪u, y⟫_ℂ).re - (⟪X, (y : GS N)⟫_ℂ).re)) * ((⟪u, y⟫_ℂ).re - (⟪X, (y : GS N)⟫_ℂ).re) =
        (‖X‖ ^ 2 - ‖u‖ ^ 2 + 1) / 2 := by field_simp
    rw [mul_sub] at h4
    linarith
  refine ⟨u, hu, fun y => Complex.ext (key y) ?_⟩
  have h5 := key (Complex.I • y)
  have h6 : ⟪u, Complex.I • y⟫_ℂ = Complex.I * ⟪u, y⟫_ℂ := inner_smul_right u y Complex.I
  rw [h6, Submodule.coe_smul, inner_smul_right, Complex.I_mul_re, Complex.I_mul_re] at h5
  linarith

theorem continuous_compQ (k : Comp N) : Continuous fun u : QN N => (u : GS N) k :=
  ((PiLp.proj 2 (fun _ : Comp N => HN N) k : GS N →L[ℂ] HN N) ∘L (QN N).subtypeL).continuous

section gradient

variable {a : ℂ → ℝ} (ha : ContDiffOn ℝ 1 a upper) {C : ℝ}
  (hC : ∀ z : ℍ, |z.im * fderiv ℝ a z 1| ≤ C ∧ |z.im * fderiv ℝ a z Complex.I| ≤ C)

/-- A component of the gradient of the phase, as a bounded continuous function. -/
def gradW (c : Fin N → ℝ) (k : Comp N) : (Fin N → ℍ) →ᵇ ℂ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun z => (gphi a c k z : ℂ)) (Complex.continuous_ofReal.comp (continuous_gphi c ha k)) (gbd C c k) fun z => by
    rw [Complex.norm_real]; exact abs_gphi_le hC c k z

/-- **Multiplication by a component of the gradient of the phase**, a bounded operator of the state space. -/
def gradM (c : Fin N → ℝ) (k : Comp N) : HN N →L[ℂ] HN N := mulOp (gradW ha hC c k)

theorem gradM_ae (c : Fin N → ℝ) (k : Comp N) (F : HN N) : (gradM ha hC c k F : (Fin N → ℍ) → ℂ) =ᵐ[muN N] fun z => (gphi a c k z : ℂ) * F z :=
  mulOp_ae (gradW ha hC c k) F

theorem gradM_symm (c : Fin N → ℝ) (k : Comp N) (F G : HN N) : ⟪gradM ha hC c k F, G⟫_ℂ = ⟪F, gradM ha hC c k G⟫_ℂ :=
  mulOp_symm (fun _ => Complex.conj_ofReal _) F G

theorem gradM_phase (c : Fin N → ℝ) (k : Comp N) (s : C(Fin N → ℍ, ℝ)) (F : HN N) : gradM ha hC c k (phaseOp s F) = phaseOp s (gradM ha hC c k F) := by
  rw [phaseOp_eq_mulOp]
  exact congrArg (fun S : HN N →L[ℂ] HN N => S F) (mulOp_comm (gradW ha hC c k) (phaseFn s))

theorem gphi_neg (c : Fin N → ℝ) (k : Comp N) (z : Fin N → ℍ) : gphi a (fun i => -c i) k z = -gphi a c k z := by
  rcases k with _ | ⟨i, _ | _⟩ <;> simp [gphi]

theorem gradM_neg (c : Fin N → ℝ) (k : Comp N) (F : HN N) : gradM ha hC (fun i => -c i) k F = -gradM ha hC c k F := by
  refine Lp.ext ?_
  filter_upwards [gradM_ae ha hC (fun i => -c i) k F, gradM_ae ha hC c k F, Lp.coeFn_neg (gradM ha hC c k F)] with z h1 h2 h3
  rw [h1, h3, Pi.neg_apply, h2, gphi_neg]
  push_cast
  ring

variable {κ : Type*} (T : WaveSystem κ)
include T

/-- On the core: `e^{is} F` pairs with the form domain through the gradient of the product. -/
theorem phase_core (c : Fin N → ℝ) (s : C(Fin N → ℍ, ℝ)) (hs : ∀ᵐ z ∂muN N, s z = phi a c (cz z)) (F : Core N) :
    ∃ v : QN N, embN N v = phaseOp s (cv none F) ∧
      ∀ y : QN N, ⟪v, y⟫_ℂ = ∑ k, ⟪phaseOp s (cv k F + Complex.I • gradM ha hC c k (cv none F)), (y : GS N) k⟫_ℂ := by
  have hc := IsCore.c1 F.2
  set G : Comp N → HN N := fun k => gradM ha hC c k (cv none F) with hG
  have hae : ∀ k, (phaseOp s (cv k F + Complex.I • G k) : (Fin N → ℍ) → ℂ) =ᵐ[muN N] comp (expF a c F.1) k := fun k => by
    filter_upwards [phaseOp_ae s (cv k F + Complex.I • G k), Lp.coeFn_add (cv k F) (Complex.I • G k), Lp.coeFn_smul Complex.I (G k),
      gradM_ae ha hC c k (cv none F), cv_ae k F, cv_ae none F, hs] with z h1 h2 h3 h4 h5 h6 h7
    rw [h1, h2, Pi.add_apply, h3, Pi.smul_apply, h4, h5, h6, h7, comp_expF c ha hc, smul_eq_mul]
    rfl
  have hform : IsForm (expF a c F.1) :=
    { smooth := expF_contDiffOn c ha hc
      walls := fun i z hz x y h1 h2 h3 h4 h5 => by
        show _ * sl F.1 (cz z) i _ = 0
        rw [IsCore.walls F.2 i z hz x y h1 h2 h3 h4 h5, mul_zero]
      memc := fun k => (Lp.memLp _).ae_eq (hae k) }
  let X : GS N := WithLp.toLp 2 fun k => (hform.memc k).toLp _
  have hX : ∀ k, (hform.memc k).toLp _ = phaseOp s (cv k F + Complex.I • G k) := fun k =>
    Lp.ext ((hform.memc k).coeFn_toLp.trans (hae k).symm)
  obtain ⟨v, h1, h2⟩ := form_of_weak_inner T X fun J i => green_two_core i hform (T.waveC J)
  refine ⟨v, h1.trans ?_, fun y => (h2 y).trans ?_⟩
  · refine (hX none).trans ?_
    have : G none = 0 := by
      refine Lp.ext ?_
      filter_upwards [gradM_ae ha hC c none (cv none F), Lp.coeFn_zero ℂ 2 (muN N)] with z h3 h4
      rw [h3, h4]; simp [gphi]
    rw [this, smul_zero, add_zero]
  · rw [PiLp.inner_apply]
    exact Finset.sum_congr rfl fun k _ => congrArg (fun A : HN N => ⟪A, (y : GS N) k⟫_ℂ) (hX k)

/-- **A phase times a vector of the form domain pairs with the form domain through the gradient of the product**, for a phase of class `C¹` only. -/
theorem phase_inner (c : Fin N → ℝ) (s : C(Fin N → ℍ, ℝ)) (hs : ∀ᵐ z ∂muN N, s z = phi a c (cz z)) {q q' : QN N}
    (hq' : embN N q' = phaseOp s (embN N q)) (y : QN N) :
    ⟪q', y⟫_ℂ = ∑ k, ⟪phaseOp s ((q : GS N) k + Complex.I • gradM ha hC c k (embN N q)), (y : GS N) k⟫_ℂ := by
  obtain ⟨m, -, hm, -, -⟩ := exp_form T ha hC c s hs
  obtain rfl : q' = m q := embN_injective (hq'.trans (hm q).symm)
  clear hq'
  refine (dense_toQ (N := N)).induction_on
    (p := fun q => ⟪m q, y⟫_ℂ = ∑ k, ⟪phaseOp s ((q : GS N) k + Complex.I • gradM ha hC c k (embN N q)), (y : GS N) k⟫_ℂ) q ?_ fun F => ?_
  · refine isClosed_eq (m.continuous.inner continuous_const) (continuous_finsetSum _ fun k _ => Continuous.inner ?_ continuous_const)
    exact (phaseOp s).continuous.comp ((continuous_compQ k).add (((gradM ha hC c k).continuous.comp (embN N).continuous).const_smul Complex.I))
  · obtain ⟨v, h1, h2⟩ := phase_core ha hC T c s hs F
    obtain rfl : v = m (toQ F) := embN_injective (h1.trans (hm (toQ F)).symm)
    exact h2 y

/-! ## 3. The commutator -/

/-- **The commutator of the Hamiltonian with an insertion, exactly.** With `p' = e^{−is} p`, `q' = e^{is} q` and `g_k` the components of the gradient of the phase:
`⟪p', M_ε q⟫ − ⟪p, M_ε q'⟫ = i ∑_k (⟪p', g_k ∇_k q⟫ − ⟪g_k ∇_k p, q'⟫)`. One derivative of the phase, no coupling, no lowest energy. -/
theorem comm_exact (c : Fin N → ℝ) (s : C(Fin N → ℍ, ℝ)) (hs : ∀ᵐ z ∂muN N, s z = phi a c (cz z)) (ε : ℝ) {p q p' q' : QN N}
    (hp' : embN N p' = (phaseU s).symm (embN N p)) (hq' : embN N q' = phaseU s (embN N q)) :
    ⟪p', formM N ε q⟫_ℂ - ⟪p, formM N ε q'⟫_ℂ =
      Complex.I * ∑ k, (⟪embN N p', gradM ha hC c k ((q : GS N) k)⟫_ℂ - ⟪gradM ha hC c k ((p : GS N) k), embN N q'⟫_ℂ) := by
  rw [comm_free ε s hp' hq']
  have hp1 : embN N p' = phaseOp (-s) (embN N p) := hp'
  have hq1 : embN N q' = phaseOp s (embN N q) := hq'
  have hs' : ∀ᵐ z ∂muN N, (-s) z = phi a (fun i => -c i) (cz z) := by
    filter_upwards [hs] with z hz
    rw [ContinuousMap.neg_apply, hz]
    simp only [phi, neg_mul, Finset.sum_neg_distrib]
  have e1 := phase_inner ha hC T (fun i => -c i) (-s) hs' hp1 q
  have e2 := phase_inner ha hC T c s hs hq1 p
  rw [← inner_conj_symm p q', e2, map_sum, e1, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have a1 : ⟪gradM ha hC c k (embN N p), phaseOp s ((q : GS N) k)⟫_ℂ = ⟪embN N p', gradM ha hC c k ((q : GS N) k)⟫_ℂ := by
    rw [gradM_symm, gradM_phase, hp1, phaseOp_adjoint, neg_neg]
  have a2 : ⟪(p : GS N) k, phaseOp s (gradM ha hC c k (embN N q))⟫_ℂ = ⟪gradM ha hC c k ((p : GS N) k), embN N q'⟫_ℂ := by
    rw [gradM_symm, hq1, gradM_phase]
  rw [inner_conj_symm, phaseOp_adjoint, neg_neg, map_add, map_smul, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, gradM_neg,
    inner_neg_left, a1, a2, Complex.conj_I]
  ring

omit T in
theorem sum_gradM_ae (c : Fin N → ℝ) (x : Comp N → HN N) (t : Finset (Comp N)) :
    ((∑ k ∈ t, gradM ha hC c k (x k) : HN N) : (Fin N → ℍ) → ℂ) =ᵐ[muN N] fun z => ∑ k ∈ t, (gphi a c k z : ℂ) * x k z := by
  filter_upwards [Lp.coeFn_fun_finsetSum t fun k => gradM ha hC c k (x k), ae_all_iff.2 fun k => gradM_ae ha hC c k (x k)] with z h1 h2
  rw [h1]
  exact Finset.sum_congr rfl fun k _ => h2 k

include ha hC

/-- **The commutator through one vector for each state, with a free real function `β`**: if `b_q = ∑_k g_k ∇_k q + β q` and `b_p = ∑_k g_k ∇_k p + β p`, the commutator is
`i (⟪p', b_q⟫ − ⟪b_p, q'⟫)`. The terms with `β` cancel because `β` is real and is the same for both states. -/
theorem comm_current_eq (c : Fin N → ℝ) (s : C(Fin N → ℍ, ℝ)) (hs : ∀ᵐ z ∂muN N, s z = phi a c (cz z)) (ε : ℝ) (β : (Fin N → ℍ) → ℝ) {p q p' q' : QN N}
    (hp' : embN N p' = (phaseU s).symm (embN N p)) (hq' : embN N q' = phaseU s (embN N q)) {bp bq : HN N}
    (hbq : (bq : (Fin N → ℍ) → ℂ) =ᵐ[muN N] fun z => ∑ k, (gphi a c k z : ℂ) * (q : GS N) k z + (β z : ℂ) * embN N q z)
    (hbp : (bp : (Fin N → ℍ) → ℂ) =ᵐ[muN N] fun z => ∑ k, (gphi a c k z : ℂ) * (p : GS N) k z + (β z : ℂ) * embN N p z) :
    ⟪p', formM N ε q⟫_ℂ - ⟪p, formM N ε q'⟫_ℂ = Complex.I * (⟪embN N p', bq⟫_ℂ - ⟪bp, embN N q'⟫_ℂ) := by
  have hp1 : embN N p' = phaseOp (-s) (embN N p) := hp'
  have hq1 : embN N q' = phaseOp s (embN N q) := hq'
  rw [comm_exact ha hC T c s hs ε hp' hq', Finset.sum_sub_distrib, ← inner_sum, ← sum_inner]
  set Sq : HN N := ∑ k, gradM ha hC c k ((q : GS N) k) with hSq
  set Sp : HN N := ∑ k, gradM ha hC c k ((p : GS N) k) with hSp
  have rq : ((bq - Sq : HN N) : (Fin N → ℍ) → ℂ) =ᵐ[muN N] fun z => (β z : ℂ) * embN N q z := by
    filter_upwards [hbq, sum_gradM_ae ha hC c (fun k => (q : GS N) k) Finset.univ, Lp.coeFn_sub bq Sq] with z h1 h2 h3
    rw [h3, Pi.sub_apply, h1, hSq, h2, add_sub_cancel_left]
  have rp : ((bp - Sp : HN N) : (Fin N → ℍ) → ℂ) =ᵐ[muN N] fun z => (β z : ℂ) * embN N p z := by
    filter_upwards [hbp, sum_gradM_ae ha hC c (fun k => (p : GS N) k) Finset.univ, Lp.coeFn_sub bp Sp] with z h1 h2 h3
    rw [h3, Pi.sub_apply, h1, hSp, h2, add_sub_cancel_left]
  have key : ⟪embN N p', bq - Sq⟫_ℂ = ⟪bp - Sp, embN N q'⟫_ℂ := by
    rw [hp1, hq1, phaseOp_adjoint, neg_neg, L2.inner_def, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [rq, rp, phaseOp_ae s (bq - Sq), phaseOp_ae s (embN N q)] with z h1 h2 h3 h4
    rw [h3, h4, h1, h2, RCLike.inner_apply, RCLike.inner_apply, map_mul, Complex.conj_ofReal]
    ring
  rw [inner_sub_right, inner_sub_left] at key
  linear_combination (-Complex.I) * key

/-- **The commutator is at most `‖p‖ ‖b_q‖ + ‖q‖ ‖b_p‖`**, where `b_q` is the derivative of `q` along the insertion plus `β q`, for any real function `β` (the same for the two states). No energy enters. -/
theorem comm_current (c : Fin N → ℝ) (s : C(Fin N → ℍ, ℝ)) (hs : ∀ᵐ z ∂muN N, s z = phi a c (cz z)) (ε : ℝ) (β : (Fin N → ℍ) → ℝ) {p q p' q' : QN N}
    (hp' : embN N p' = (phaseU s).symm (embN N p)) (hq' : embN N q' = phaseU s (embN N q)) {bp bq : HN N}
    (hbq : (bq : (Fin N → ℍ) → ℂ) =ᵐ[muN N] fun z => ∑ k, (gphi a c k z : ℂ) * (q : GS N) k z + (β z : ℂ) * embN N q z)
    (hbp : (bp : (Fin N → ℍ) → ℂ) =ᵐ[muN N] fun z => ∑ k, (gphi a c k z : ℂ) * (p : GS N) k z + (β z : ℂ) * embN N p z) :
    ‖⟪p', formM N ε q⟫_ℂ - ⟪p, formM N ε q'⟫_ℂ‖ ≤ ‖embN N p‖ * ‖bq‖ + ‖embN N q‖ * ‖bp‖ := by
  rw [comm_current_eq ha hC T c s hs ε β hp' hq' hbq hbp, norm_mul, Complex.norm_I, one_mul]
  have n1 : ‖embN N p'‖ = ‖embN N p‖ := by rw [hp', LinearIsometryEquiv.norm_map]
  have n2 : ‖embN N q'‖ = ‖embN N q‖ := by rw [hq', LinearIsometryEquiv.norm_map]
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · rw [← n1]; exact norm_inner_le_norm _ _
  · rw [← n2, mul_comm]; exact norm_inner_le_norm _ _

end gradient

/-! ## 4. The lowest state -/

section ground

variable {κ : Type*} (T : WaveSystem κ) [NeZero N]

/-- **On a state of lowest energy the commutator form is `0`**, for every phase, at the coupling at which the state is lowest. -/
theorem ground_comm_zero {ε : ℝ} (hε : 0 ≤ ε) {x : HN N} (hx : IsGround T N ε x) (s : C(Fin N → ℍ, ℝ)) {p p' q' : QN N} (hp : embN N p = x)
    (hp' : embN N p' = (phaseU s).symm (embN N p)) (hq' : embN N q' = phaseU s (embN N p)) :
    ⟪p', formM N ε p⟫_ℂ - ⟪p, formM N ε q'⟫_ℂ = 0 := by
  obtain ⟨u, h1, h2⟩ := hx
  obtain rfl : u = p := embN_injective (h1.trans hp.symm)
  have e : ⟪embN N p', x⟫_ℂ = ⟪x, embN N q'⟫_ℂ := by
    rw [hp', hq', hp, ← (phaseU s).inner_map_map ((phaseU s).symm x), LinearIsometryEquiv.apply_symm_apply]
  have k : ⟪u, formM N ε q'⟫_ℂ = (1 + lamN T N 0 ε : ℂ) * ⟪x, embN N q'⟫_ℂ := by
    rw [← symm_of_one_le (one_le_formM N hε), ← inner_conj_symm (formM N ε u) q', h2, map_mul, inner_conj_symm, map_add, map_one, Complex.conj_ofReal]
  rw [h2, k, e, sub_self]

/-- **On the vacuum the commutator form is exactly `0`.** -/
theorem vac_comm_zero {ε : ℝ} (hε : 0 ≤ ε) (s : C(Fin N → ℍ, ℝ)) {p p' q' : QN N} (hp : embN N p = vac T N hε)
    (hp' : embN N p' = (phaseU s).symm (embN N p)) (hq' : embN N q' = phaseU s (embN N p)) :
    ⟪p', formM N ε p⟫_ℂ - ⟪p, formM N ε q'⟫_ℂ = 0 :=
  ground_comm_zero T hε (isGround_vac T N hε) s hp hp' hq'

end ground

/-! ## 5. The derivative in the time -/

/-- The pairing of a convergent path with a bounded path of the form domain that converges in the state space converges. -/
theorem strong_weak {Q H : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (Y : Sys Q H) {α : Type*} {l : Filter α} {z x : α → Q} {z₀ q : Q} {D : ℝ} (hz : Tendsto z l (𝓝 z₀)) (hD : ∀ᶠ t in l, ‖x t‖ ≤ D)
    (hx : Tendsto (fun t => Y.j.emb (x t)) l (𝓝 (Y.j.emb q))) : Tendsto (fun t => ⟪z t, x t⟫_ℂ) l (𝓝 ⟪z₀, q⟫_ℂ) := by
  classical
  have e : ∀ᶠ t in l, (if ‖x t‖ ≤ D then x t else 0) = x t := hD.mono fun t ht => if_pos ht
  have hb : ∀ t, ‖if ‖x t‖ ≤ D then x t else 0‖ ≤ max D 0 := fun t => by
    split_ifs with ht
    · exact ht.trans (le_max_left _ _)
    · rw [norm_zero]; exact le_max_right _ _
  exact (QuantumWalls.inner_tendsto_strong_weak hb (fun v => (weak_tendsto Y hD hx v).congr' (e.mono fun t ht => by beta_reduce; rw [ht])) hz).congr'
    (e.mono fun t ht => by beta_reduce; rw [ht])

/-- The smeared field is, almost everywhere, the sum of the function that represents the observable on the table. -/
theorem smear_eq_phi {L : ℝ} {n v : ℕ} {B : ℕ → ℕ → Obs} {a : ℂ → ℝ} (hta : ∀ z ∈ tile, a z = (B n v).1 z) (h : Test L) :
    ∀ᵐ z ∂muN (n + 1), smear L B n v h z = phi a (wgt L n h) (cz z) := by
  filter_upwards [ae_mem_tile (n + 1)] with z hz
  rw [smear_apply, phi]
  exact Finset.sum_congr rfl fun i _ => by rw [cz, hta _ (hz i)]; rfl

variable {κ : Type*} (T : WaveSystem κ) {L : ℝ}

section one

variable {g c : ℕ → ℝ → ℝ} {n : ℕ} {B : ℕ → ℕ → Obs}

include T in
/-- The commutator form is continuous along bounded paths of the form domain that converge in the state space. -/
theorem comm_tendsto (Y : Sys (QN N) (HN N)) (hY : Y.j.emb = embN N) {A : Obs} {C : ℝ} (hA : Slope C A) (w : Fin N → ℝ) (s : C(Fin N → ℍ, ℝ))
    (hs : ∀ z, s z = ∑ i, w i * A.1 (z i)) {α : Type*} {l : Filter α} {p q p' q' : α → QN N} {p₀ q₀ p₀' q₀' : QN N} {D : ℝ}
    (hp' : ∀ t, embN N (p' t) = (phaseU s).symm (embN N (p t))) (hq' : ∀ t, embN N (q' t) = phaseU s (embN N (q t)))
    (hp₀' : embN N p₀' = (phaseU s).symm (embN N p₀)) (hq₀' : embN N q₀' = phaseU s (embN N q₀))
    (bp : ∀ᶠ t in l, ‖p t‖ ≤ D) (bq : ∀ᶠ t in l, ‖q t‖ ≤ D) (lp : Tendsto (fun t => embN N (p t)) l (𝓝 (embN N p₀)))
    (lq : Tendsto (fun t => embN N (q t)) l (𝓝 (embN N q₀))) :
    Tendsto (fun t => ⟪p' t, q t⟫_ℂ - ⟪p t, q' t⟫_ℂ) l (𝓝 (⟪p₀', q₀⟫_ℂ - ⟪p₀, q₀'⟫_ℂ)) := by
  obtain ⟨a, ha, h1, hC⟩ := hA
  have hs1 : ∀ᵐ z ∂muN N, s z = phi a w (cz z) := by
    filter_upwards [ae_mem_tile N] with z hz
    rw [hs, phi]
    exact Finset.sum_congr rfl fun i _ => by rw [cz, h1 _ (hz i)]
  let R : Comp N → QN N →L[ℂ] HN N := fun k =>
    gradM ha hC w k ∘L ((PiLp.proj 2 (fun _ : Comp N => HN N) k : GS N →L[ℂ] HN N) ∘L (QN N).subtypeL)
  have hR : ∀ k (u : QN N), R k u = gradM ha hC w k ((u : GS N) k) := fun _ _ => rfl
  have ex : ∀ {p q p' q' : QN N}, embN N p' = (phaseU s).symm (embN N p) → embN N q' = phaseU s (embN N q) → ⟪p', q⟫_ℂ - ⟪p, q'⟫_ℂ =
      Complex.I * ∑ k, (⟪ContinuousLinearMap.adjoint (R k) (embN N p'), q⟫_ℂ - conj ⟪ContinuousLinearMap.adjoint (R k) (embN N q'), p⟫_ℂ) :=
    fun {p q p' q'} hp hq => by
      rw [← comm_free 0 s hp hq, comm_exact ha hC T w s hs1 0 hp hq]
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_left, inner_conj_symm, hR, hR]
  rw [ex hp₀' hq₀']
  simp only [fun t => ex (hp' t) (hq' t)]
  have lp' : Tendsto (fun t => embN N (p' t)) l (𝓝 (embN N p₀')) := by
    simp only [hp', hp₀']
    exact ((phaseU s).symm.continuous.tendsto _).comp lp
  have lq' : Tendsto (fun t => embN N (q' t)) l (𝓝 (embN N q₀')) := by
    simp only [hq', hq₀']
    exact ((phaseU s).continuous.tendsto _).comp lq
  refine (tendsto_finsetSum _ fun k _ => ?_).const_mul _
  refine (strong_weak Y (((ContinuousLinearMap.adjoint (R k)).continuous.tendsto _).comp lp') bq (by rw [hY]; exact lq)).sub ?_
  exact (Complex.continuous_conj.tendsto _).comp
    (strong_weak Y (((ContinuousLinearMap.adjoint (R k)).continuous.tendsto _).comp lq') bp (by rw [hY]; exact lp))

/-- **The derivative in the time of a matrix element of an insertion**, for all states of the form domain, at every time: `−i · rate ·` the commutator form of the two states
carried to that time. -/
theorem hasDerivAt_latU {ε' : ℝ → ℝ} (hd : ∀ τ, HasDerivAt (eps g n) (ε' τ) τ) (hc : Continuous ε') (hr : Continuous (rate L g c n))
    {V : ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1)} (hV : IsLatticeFlow T L g c n V) {C : ℝ} {v : ℕ} (hC : Slope C (B n v)) (h : Test L)
    {x y : HN (n + 1)} {τ : ℝ} {p q p' q' : QN (n + 1)} (hp : embN (n + 1) p = V τ 0 y) (hq : embN (n + 1) q = V τ 0 x)
    (hp' : embN (n + 1) p' = (phaseU (smear L B n v h)).symm (embN (n + 1) p)) (hq' : embN (n + 1) q' = phaseU (smear L B n v h) (embN (n + 1) q)) :
    HasDerivAt (fun t => ⟪y, latU n (fun _ => B) V (t, v, h) x⟫_ℂ)
      (-Complex.I * (rate L g c n τ : ℂ) * (⟪p', formM (n + 1) (eps g n τ) q⟫_ℂ - ⟪p, formM (n + 1) (eps g n τ) q'⟫_ℂ)) τ := by
  set Y := latSys T L g c n hd hc hr with hY
  obtain ⟨Cc, hCc⟩ := exists_coupC (n + 1)
  have hVY : ∀ t s, V t s = Y.V t s := fun t s => Y.eq_V Cc hCc hV.refl hV.continuous (fun σ x => weakAt_of_flow T hd hc hr hV Cc hCc σ x) t s
  set U := phaseU (smear L B n v h) with hU
  obtain ⟨m, m', hm, hm', -⟩ := phase_form T hC (wgt L n h) (smear L B n v h) fun z => smear_apply L B n v h z
  have comp : ∀ r y, V r τ (V τ 0 y) = V r 0 y := fun r y => congrArg (fun S : HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1) => S y) (hV.comp 0 τ r)
  obtain ⟨P, hP⟩ := exists_path T hd hc hV hr τ p
  obtain ⟨R, hR⟩ := exists_path T hd hc hV hr τ q
  have hP0 : ∀ t, embN (n + 1) (P t) = V t 0 y := fun t => by rw [hP, hp, comp]
  have hR0 : ∀ t, embN (n + 1) (R t) = V t 0 x := fun t => by rw [hR, hq, comp]
  obtain rfl : P τ = p := embN_injective ((hP0 τ).trans hp.symm)
  obtain rfl : R τ = q := embN_injective ((hR0 τ).trans hq.symm)
  obtain rfl : p' = m' (P τ) := embN_injective (hp'.trans (hm' _).symm)
  obtain rfl : q' = m (R τ) := embN_injective (hq'.trans (hm _).symm)
  -- the commutator form along the two paths
  have cD : Continuous fun t => ⟪m' (P t), R t⟫_ℂ - ⟪P t, m (R t)⟫_ℂ := continuous_iff_continuousAt.2 fun t => by
    obtain ⟨K₁, -, h1⟩ := path_bounded Y (p := P) (s := 0) (x := y) (fun u => by rw [← hVY]; exact hP0 u) (|t| + 1)
    obtain ⟨K₂, -, h2⟩ := path_bounded Y (p := R) (s := 0) (x := x) (fun u => by rw [← hVY]; exact hR0 u) (|t| + 1)
    have ht : ∀ᶠ u in 𝓝 t, u ∈ Icc (-(|t| + 1)) (|t| + 1) := Icc_mem_nhds (by linarith [neg_abs_le t]) (by linarith [le_abs_self t])
    refine comm_tendsto T Y rfl hC (wgt L n h) (smear L B n v h) (fun z => smear_apply L B n v h z) (D := max K₁ K₂) (fun u => hm' _) (fun u => hm _) (hm' _) (hm _)
      (ht.mono fun u hu => (h1 u hu).trans (le_max_left _ _)) (ht.mono fun u hu => (h2 u hu).trans (le_max_right _ _)) ?_ ?_
    · simp only [hP0]; exact (hV.continuous 0 y).tendsto t
    · simp only [hR0]; exact (hV.continuous 0 x).tendsto t
  set G₀ : ℝ → ℂ := fun t => -Complex.I * (rate L g c n t : ℂ) * (⟪m' (P t), R t⟫_ℂ - ⟪P t, m (R t)⟫_ℂ) with hG₀
  have cG : Continuous G₀ := (continuous_const.mul (Complex.continuous_ofReal.comp hr)).mul cD
  have hF : ∀ t, ⟪y, latU n (fun _ => B) V (t, v, h) x⟫_ℂ = ⟪y, latU n (fun _ => B) V (τ, v, h) x⟫_ℂ + ∫ u in τ..t, G₀ u := fun t => by
    obtain ⟨G, -, h1, h2⟩ := latU_inner_eq T hd hc hr hV hm hm' (x := x) (y := y) τ t ⟨_, hR0 τ⟩ ⟨_, hP0 τ⟩
    have h3 : ∫ u in τ..t, G u = ∫ u in τ..t, G₀ u := intervalIntegral.integral_congr fun u hu => by
      rw [h1 u hu _ _ (hP0 u) (hR0 u), comm_free (eps g n u) (smear L B n v h) (hm' (P u)) (hm (R u))]
    rw [← h3, ← h2]; ring
  rw [funext hF, comm_free (eps g n τ) (smear L B n v h) (hm' (P τ)) (hm (R τ))]
  exact ((cG.integral_hasStrictDerivAt τ τ).hasDerivAt).const_add _

/-- **In the lowest state of the time `0` the mean of an insertion has derivative `0` at the time `0`**, at every rate and coupling. -/
theorem vac_mean_still {ε' : ℝ → ℝ} (hd : ∀ τ, HasDerivAt (eps g n) (ε' τ) τ) (hc : Continuous ε') (hr : Continuous (rate L g c n))
    {V : ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1)} (hV : IsLatticeFlow T L g c n V) {C : ℝ} {v : ℕ} (hC : Slope C (B n v)) (h : Test L) :
    HasDerivAt (fun t => ⟪vac0 T g n (), latU n (fun _ => B) V (t, v, h) (vac0 T g n ())⟫_ℂ) 0 0 := by
  obtain ⟨p, hp, -⟩ := isGround_vac T (n + 1) (eps_nonneg g n 0)
  obtain ⟨m, m', hm, hm', -⟩ := phase_form T hC (wgt L n h) (smear L B n v h) fun z => smear_apply L B n v h z
  have h0 : embN (n + 1) p = V 0 0 (vac0 T g n ()) := by rw [hV.refl]; exact hp
  have k := hasDerivAt_latU T hd hc hr hV hC h h0 h0 (hm' p) (hm p)
  rwa [vac_comm_zero T (eps_nonneg g n 0) (smear L B n v h) hp (hm' p) (hm p), mul_zero] at k

/-- **The displacement of an insertion between two times from the derivative of the states along it**: `latU_sub_sq_le` with the bound of `comm_current`. The function `β`
may depend on the time; at each time it is the same for the two states. -/
theorem latU_sub_sq_le_current {ε' : ℝ → ℝ} (hd : ∀ τ, HasDerivAt (eps g n) (ε' τ) τ) (hc : Continuous ε') (hr : Continuous (rate L g c n))
    {V : ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1)} (hV : IsLatticeFlow T L g c n V) {C : ℝ} {v : ℕ} {a : ℂ → ℝ} (ha : ContDiffOn ℝ 1 a upper)
    (hta : ∀ z ∈ tile, a z = (B n v).1 z) (hC : ∀ z : ℍ, |z.im * fderiv ℝ a z 1| ≤ C ∧ |z.im * fderiv ℝ a z Complex.I| ≤ C) (h : Test L) {x : HN (n + 1)}
    {τ τ' K : ℝ} (e1 : ∀ r ∈ uIcc τ τ', ∃ (p q : QN (n + 1)) (β : (Fin (n + 1) → ℍ) → ℝ) (bp bq : HN (n + 1)),
      embN (n + 1) p = V r 0 (latU n (fun _ => B) V (τ, v, h) x) ∧ embN (n + 1) q = V r 0 x ∧
      ((bq : (Fin (n + 1) → ℍ) → ℂ) =ᵐ[muN (n + 1)] fun z => ∑ k, (gphi a (wgt L n h) k z : ℂ) * (q : GS (n + 1)) k z + (β z : ℂ) * embN (n + 1) q z) ∧
      ((bp : (Fin (n + 1) → ℍ) → ℂ) =ᵐ[muN (n + 1)] fun z => ∑ k, (gphi a (wgt L n h) k z : ℂ) * (p : GS (n + 1)) k z + (β z : ℂ) * embN (n + 1) p z) ∧
      |rate L g c n r| * (‖embN (n + 1) p‖ * ‖bq‖ + ‖embN (n + 1) q‖ * ‖bp‖) ≤ K) :
    ‖latU n (fun _ => B) V (τ', v, h) x - latU n (fun _ => B) V (τ, v, h) x‖ ^ 2 ≤ 2 * (K * |τ' - τ|) := by
  have hS : Slope C (B n v) := ⟨a, ha, hta, hC⟩
  obtain ⟨m, m', hm, hm', -⟩ := phase_form T hS (wgt L n h) (smear L B n v h) fun z => smear_apply L B n v h z
  refine latU_sub_sq_le T hd hc hr hV hS h fun r hrr => ?_
  obtain ⟨p, q, β, bp, bq, h1, h2, h3, h4, h5⟩ := e1 r hrr
  exact ⟨p, q, m' p, m q, h1, h2, hm' p, hm q, (mul_le_mul_of_nonneg_left
    (comm_current ha hC T (wgt L n h) (smear L B n v h) (smear_eq_phi hta h) (eps g n r) β (hm' p) (hm q) h3 h4) (abs_nonneg _)).trans h5⟩

/-! ## 6. The heat a moving field needs -/

/-- **`speed_le` with its `δ` chosen, at one number of points** (not a converse of it): with `G = 2C²L²b²` and `ρ = |rate|/(n+1)`, a matrix element of the velocity of size `v₀ ≥ 6Gρ` needs `rate² enN/(n+1)` at least
`(v₀ − 6Gρ)²/(16G)` in one of the two states. It says nothing when `v₀ < 6Gρ`. -/
theorem heat_of_speed {ε' : ℝ → ℝ} (hd : ∀ τ, HasDerivAt (eps g n) (ε' τ) τ) (hc : Continuous ε') (hr : Continuous (rate L g c n)) {C b : ℝ} {v : ℕ}
    (hC : Slope C (B n v)) (h : Test L) (hb : ∀ x, |h.1 x| ≤ b) (r : ℝ) {p q p' q' : QN (n + 1)}
    (np : ‖embN (n + 1) p‖ ≤ 1) (nq : ‖embN (n + 1) q‖ ≤ 1) (hp' : embN (n + 1) p' = (phaseU (smear L B n v h)).symm (embN (n + 1) p))
    (hq' : embN (n + 1) q' = phaseU (smear L B n v h) (embN (n + 1) q)) {v₀ : ℝ}
    (hv : v₀ ≤ |rate L g c n r| * ‖⟪p', formM (n + 1) (eps g n r) q⟫_ℂ - ⟪p, formM (n + 1) (eps g n r) q'⟫_ℂ‖)
    (hw : 0 ≤ v₀ - 6 * (2 * C ^ 2 * (L ^ 2 * b ^ 2)) * (|rate L g c n r| / ((n : ℝ) + 1))) :
    (v₀ - 6 * (2 * C ^ 2 * (L ^ 2 * b ^ 2)) * (|rate L g c n r| / ((n : ℝ) + 1))) ^ 2 ≤ 16 * (2 * C ^ 2 * (L ^ 2 * b ^ 2)) *
      max (rate L g c n r ^ 2 / ((n : ℝ) + 1) * enN T n (eps g n r) p) (rate L g c n r ^ 2 / ((n : ℝ) + 1) * enN T n (eps g n r) q) := by
  set X := max (rate L g c n r ^ 2 / ((n : ℝ) + 1) * enN T n (eps g n r) p) (rate L g c n r ^ 2 / ((n : ℝ) + 1) * enN T n (eps g n r) q) with hX
  set G := 2 * C ^ 2 * (L ^ 2 * b ^ 2) with hG
  set ρ := |rate L g c n r| / ((n : ℝ) + 1) with hρ
  have hG0 : 0 ≤ G := by positivity
  have hX0 : 0 ≤ X := le_trans (mul_nonneg (by positivity) (enN_nonneg T n (eps_nonneg g n r) p)) (le_max_left _ _)
  have key : ∀ δ : ℝ, 0 < δ → v₀ ≤ 2 * X / δ + 2 * G * (δ + 3 * ρ) := fun δ hδ =>
    hv.trans (speed_le T hd hc hr hC h hb hδ r np nq hp' hq' (le_max_left _ _) (le_max_right _ _))
  set w := v₀ - 6 * G * ρ with hw'
  rcases hw.eq_or_lt with h0 | h0
  · rw [← h0, zero_pow two_ne_zero]; exact mul_nonneg (by positivity) hX0
  have key' : ∀ δ : ℝ, 0 < δ → w ≤ 2 * X / δ + 2 * G * δ := fun δ hδ => by have := key δ hδ; rw [hw']; linarith
  rcases hG0.eq_or_lt with g0 | g0
  · exfalso
    have k := key' (4 * X / w + 1) (by positivity)
    have k2 : 2 * X / (4 * X / w + 1) ≤ w / 2 := by
      rw [div_le_iff₀ (by positivity)]
      have : w / 2 * (4 * X / w + 1) = 2 * X + w / 2 := by field_simp; ring
      linarith
    rw [← g0] at k
    linarith
  · have k := key' (w / (4 * G)) (by positivity)
    have k2 : 2 * X / (w / (4 * G)) + 2 * G * (w / (4 * G)) = 8 * G * X / w + w / 2 := by field_simp; ring
    rw [k2] at k
    have k3 : w / 2 ≤ 8 * G * X / w := by linarith
    rw [le_div_iff₀ h0] at k3
    nlinarith

end one

section gowdy

variable {Z : ℝ → ℕ → ℝ} {ħ : ℝ} {n : ℕ} {B : ℕ → ℕ → Obs}

/-- **The heat a moving field needs, in the Gowdy units**: `(v₀ − 6C²Lb²·ħZ)² ≤ 16·C²Lb²·(ħZ·Q)`, `Q` a bound of the heats `|rate| · enN` of the two states. -/
theorem heat_of_speed_gowdy (hn : 0 < ħ * Z ħ n) (hL : 0 < L) {C b : ℝ} {v : ℕ} (hC : Slope C (B n v)) (h : Test L) (hb : ∀ x, |h.1 x| ≤ b) (r : ℝ)
    {p q p' q' : QN (n + 1)} (np : ‖embN (n + 1) p‖ ≤ 1) (nq : ‖embN (n + 1) q‖ ≤ 1)
    (hp' : embN (n + 1) p' = (phaseU (smear L B n v h)).symm (embN (n + 1) p)) (hq' : embN (n + 1) q' = phaseU (smear L B n v h) (embN (n + 1) q)) {v₀ Q : ℝ}
    (hv : v₀ ≤ |rate L (gRen Z ħ) (cCl ħ) n r| *
      ‖⟪p', formM (n + 1) (eps (gRen Z ħ) n r) q⟫_ℂ - ⟪p, formM (n + 1) (eps (gRen Z ħ) n r) q'⟫_ℂ‖)
    (hw : 6 * C ^ 2 * L * b ^ 2 * (ħ * Z ħ n) ≤ v₀) (hQp : |rate L (gRen Z ħ) (cCl ħ) n r| * enN T n (eps (gRen Z ħ) n r) p ≤ Q)
    (hQq : |rate L (gRen Z ħ) (cCl ħ) n r| * enN T n (eps (gRen Z ħ) n r) q ≤ Q) :
    (v₀ - 6 * C ^ 2 * L * b ^ 2 * (ħ * Z ħ n)) ^ 2 ≤ 16 * C ^ 2 * L * b ^ 2 * (ħ * Z ħ n * Q) := by
  obtain ⟨d1, d2, d3⟩ := gRen_data (Z := Z) (ħ := ħ) (L := L) n hn hL
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hR := gRen_rate (Z := Z) (ħ := ħ) (L := L) n hn hL r
  have hR0 : 0 < rate L (gRen Z ħ) (cCl ħ) n r := by rw [hR]; positivity
  have a1 : |rate L (gRen Z ħ) (cCl ħ) n r| / ((n : ℝ) + 1) = ħ * Z ħ n / (2 * L) := by rw [abs_of_pos hR0, hR]; field_simp
  have a2 : 6 * (2 * C ^ 2 * (L ^ 2 * b ^ 2)) * (|rate L (gRen Z ħ) (cCl ħ) n r| / ((n : ℝ) + 1)) = 6 * C ^ 2 * L * b ^ 2 * (ħ * Z ħ n) := by
    rw [a1]; field_simp
  have k := heat_of_speed T d1 d2 d3 hC h hb r np nq hp' hq' hv (by rw [a2]; linarith)
  rw [a2] at k
  have a3 : ∀ e : ℝ, |rate L (gRen Z ħ) (cCl ħ) n r| * e ≤ Q → rate L (gRen Z ħ) (cCl ħ) n r ^ 2 / ((n : ℝ) + 1) * e ≤ ħ * Z ħ n / (2 * L) * Q := fun e he => by
    have : rate L (gRen Z ħ) (cCl ħ) n r ^ 2 / ((n : ℝ) + 1) * e =
        |rate L (gRen Z ħ) (cCl ħ) n r| / ((n : ℝ) + 1) * (|rate L (gRen Z ħ) (cCl ħ) n r| * e) := by rw [← sq_abs]; ring
    rw [this, a1]
    exact mul_le_mul_of_nonneg_left he (by positivity)
  refine k.trans ((mul_le_mul_of_nonneg_left (max_le (a3 _ hQp) (a3 _ hQq)) (by positivity)).trans (le_of_eq ?_))
  field_simp

/-- **The heat a displacement needs**: if the insertion applied to `x` has moved by at least `d` between two times, then for every `D₁` below `d²/(2|τ' − τ|)` and above
`6C²Lb²·ħZ` there is a time between them at which one of the two states carried by the evolution has `16·C²Lb²·ħZ·heat ≥ (D₁ − 6C²Lb²·ħZ)²`. -/
theorem heat_of_displacement (hn : 0 < ħ * Z ħ n) (hL : 0 < L) {V : ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1)} (hV : IsLatticeFlow T L (gRen Z ħ) (cCl ħ) n V)
    {C b : ℝ} {v : ℕ} (hC : Slope C (B n v)) (h : Test L) (hb : ∀ x, |h.1 x| ≤ b) {x : HN (n + 1)} (nx : ‖x‖ ≤ 1) {τ τ' d D₁ : ℝ}
    (hx : ∃ q, embN (n + 1) q = V τ 0 x) (hd0 : 0 ≤ d) (hd : d ≤ ‖latU n (fun _ => B) V (τ', v, h) x - latU n (fun _ => B) V (τ, v, h) x‖)
    (h1 : 2 * (D₁ * |τ' - τ|) < d ^ 2) (h2 : 6 * C ^ 2 * L * b ^ 2 * (ħ * Z ħ n) ≤ D₁) :
    ∃ r ∈ uIcc τ τ', ∃ p q : QN (n + 1), embN (n + 1) p = V r 0 (latU n (fun _ => B) V (τ, v, h) x) ∧ embN (n + 1) q = V r 0 x ∧
      (D₁ - 6 * C ^ 2 * L * b ^ 2 * (ħ * Z ħ n)) ^ 2 ≤ 16 * C ^ 2 * L * b ^ 2 * (ħ * Z ħ n *
        max (|rate L (gRen Z ħ) (cCl ħ) n r| * enN T n (eps (gRen Z ħ) n r) p) (|rate L (gRen Z ħ) (cCl ħ) n r| * enN T n (eps (gRen Z ħ) n r) q)) := by
  obtain ⟨d1, d2, d3⟩ := gRen_data (Z := Z) (ħ := ħ) (L := L) n hn hL
  obtain ⟨m, m', hm, hm', -⟩ := phase_form T hC (wgt L n h) (smear L B n v h) fun z => smear_apply L B n v h z
  obtain ⟨q₀, hq₀⟩ := hx
  obtain ⟨R, hR⟩ := exists_path T d1 d2 hV d3 τ q₀
  obtain ⟨P, hP⟩ := exists_path T d1 d2 hV d3 τ (m q₀)
  have comp : ∀ r y, V r τ (V τ 0 y) = V r 0 y := fun r y => congrArg (fun S : HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1) => S y) (hV.comp 0 τ r)
  have inv0 : ∀ y, V τ 0 (V 0 τ y) = y := fun y => by
    have := congrArg (fun S : HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1) => S y) (hV.comp τ 0 τ)
    rw [hV.refl] at this
    exact this
  have hR0 : ∀ r, embN (n + 1) (R r) = V r 0 x := fun r => by rw [hR, hq₀, comp]
  have hP0 : ∀ r, embN (n + 1) (P r) = V r 0 (latU n (fun _ => B) V (τ, v, h) x) := fun r => by
    rw [hP, hm, hq₀, ← comp r (latU n (fun _ => B) V (τ, v, h) x)]
    exact congrArg _ (inv0 _).symm
  by_contra hcon
  push Not at hcon
  refine absurd (latU_sub_sq_le T d1 d2 d3 hV hC h (x := x) (τ := τ) (τ' := τ') (K := D₁) fun r hr =>
    ⟨P r, R r, m' (P r), m (R r), hP0 r, hR0 r, hm' _, hm _, ?_⟩) (not_le.2 (h1.trans_le (pow_le_pow_left₀ hd0 hd 2)))
  by_contra hlt
  refine absurd (heat_of_speed_gowdy T hn hL hC h hb r ?_ ?_ (hm' (P r)) (hm (R r)) (not_le.1 hlt).le h2 (le_max_left _ _) (le_max_right _ _))
    (not_le.2 (hcon r hr (P r) (R r) (hP0 r) (hR0 r)))
  · rw [hP0, LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map]; exact nx
  · rw [hR0, LinearIsometryEquiv.norm_map]; exact nx

end gowdy

end RH.GravityLaw.RootIILimit

#print axioms RH.GravityLaw.RootIILimit.coup_comm
#print axioms RH.GravityLaw.RootIILimit.form_of_weak_inner
#print axioms RH.GravityLaw.RootIILimit.phase_inner
#print axioms RH.GravityLaw.RootIILimit.comm_exact
#print axioms RH.GravityLaw.RootIILimit.comm_current_eq
#print axioms RH.GravityLaw.RootIILimit.comm_current
#print axioms RH.GravityLaw.RootIILimit.vac_comm_zero
#print axioms RH.GravityLaw.RootIILimit.hasDerivAt_latU
#print axioms RH.GravityLaw.RootIILimit.vac_mean_still
#print axioms RH.GravityLaw.RootIILimit.latU_sub_sq_le_current
#print axioms RH.GravityLaw.RootIILimit.heat_of_speed
#print axioms RH.GravityLaw.RootIILimit.heat_of_speed_gowdy
#print axioms RH.GravityLaw.RootIILimit.heat_of_displacement
