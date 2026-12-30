import Vendor.Whole.Dec30.FiveProved.TwistJoin
import Vendor.Whole.Dec29.ActionBound.Step

/-!
# The twist and the mean action: the twisted ratio falls with `β` exactly when the twist raises the mean action

Tom, 2026-12-30: "prove the twist raises the mean action".

**Used by name.** `RH.ToricCode.sigZ`, `sigAct`, `sigZ_one` (`FluxSwap.lean`); `RH.TwistJoin.partS_wilson_eq_sigZ`,
`twRatio_eq_flux`, `fluxW` (`TwistJoin.lean`); `RH.TwistBondMove.boxWTw`, `boxTw`, `twRatio` (`TwistBondMove.lean`);
`RH.SameTable.boxW` (`SameTable.lean`); `RH.WeakCoupling.partS_zero`; `RH.ActionBound.meanAct`, `hasDerivAt_log_siteZ`
(`Step.lean`); `RH.OneBox.act4`, `siteZ`, `continuous_plaq`; `YMCentre.Twist.ElectricRP.cs`.

**New here.**
* `meanSig sh s β`: the mean of the action `Σ_p (1 − Re tr(s_p U_p)/N)` in the ensemble with the central factors `s` on the faces;
  `meanSig_one`: with no factors it is the tree's `RH.ActionBound.meanAct`.
* **`hasDerivAt_log_sigZ`**: `d/dβ log Z_s = −⟨S_s⟩_s`, on any lattice, every `SU(N)`, every `β ∈ ℝ`.
* **`hasDerivAt_log_twR`**: `d/dβ log (Z_s/Z) = ⟨S⟩ − ⟨S_s⟩_s`, the untwisted mean action minus the twisted one.
* `antitoneOn_iff_log_deriv`: a positive function with `d/dβ log f = g` everywhere is antitone on `[0, ∞)` exactly when `g ≤ 0`
  on `(0, ∞)`.
* On the box `t × a × b × c` with Wilson's weight, every plane `q` and every set of places `τ` of the twist:
  `boxWTw_eq_sigZ`, `boxW_eq_sigZ`, `twRatio_eq_twR`; **`twRatio_anti_iff`**: the twisted ratio `twRatio (wilson 2 hβ) q τ t a b c`
  falls as `β` grows on `[0, ∞)` exactly when, at every `β > 0`, the twisted mean action is at least the untwisted one,
  `meanAct 2 (boxSh t a b c) β ≤ meanSig (boxSh t a b c) (boxSig q τ) β`. **`fluxFrac_mono_iff`**: for the 't Hooft twist the
  same is the flux fraction `fluxW/boxW` rising with `β`.

**What it does not do.** It does not prove the inequality of mean actions. It is the exact form of the statement: the
monotonicity of `twRatio` in `β` and "the twist raises the mean action" are one statement, neither is assumed here.

**Triviality check.** `hasDerivAt_log_sigZ` is the derivative of a moment generating function (Mathlib's `hasDerivAt_mgf`, as in
`RH.ActionBound.hasDerivAt_siteZ`). `twRatio_anti_iff` is calculus on that derivative; the content is that the box quantities
of `TwistBondMove` at Wilson's weight are `sigZ` with the centre signs of the twist as factors.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.TwistAction

open MeasureTheory StatementsV3 Filter Topology Real Set RH.HurwitzGauge RH.OneBox RH.WeakCoupling RH.SameTable
  RH.TwistBondMove RH.ToricCode RH.TwistJoin RH.TransferOperator
open YMCentre.Twist.ElectricRP (cs cs_zero cs_one)

/-! ## Any lattice: the derivative of the partition function with factors on the faces -/

section sites

variable {N : ℕ} {X : Type} [Fintype X] (sh : Fin 4 → X → X) (s : X → Fin 4 → Fin 4 → SUN N)

theorem continuous_sigAct : Continuous (sigAct sh s) := by
  unfold sigAct
  refine continuous_finsetSum _ fun x _ => continuous_finsetSum _ fun μ _ => continuous_finsetSum _ fun ν _ => ?_
  unfold plaq4
  exact (continuous_plaq N).comp (by fun_prop)

theorem int_sigZ (β : ℝ) : Integrable (fun U : X → Fin 4 → SUN N => exp (-(β * sigAct sh s U)))
    (Measure.pi fun _ : X => Measure.pi fun _ : Fin 4 => sunHaar N) := by
  have hc := continuous_sigAct sh s
  exact RH.TwistedTorus.compact_integrable (by fun_prop)

theorem sigZ_pos (β : ℝ) : 0 < sigZ sh s β :=
  integral_exp_pos (int_sigZ sh s β)

/-- **The mean action in the ensemble with the factors `s` on the faces.** -/
def meanSig (β : ℝ) : ℝ :=
  (∫ U : X → Fin 4 → SUN N, sigAct sh s U * exp (-(β * sigAct sh s U))
    ∂Measure.pi fun _ : X => Measure.pi fun _ : Fin 4 => sunHaar N) / sigZ sh s β

theorem hasDerivAt_sigZ (β : ℝ) :
    HasDerivAt (fun b => sigZ sh s b) (-∫ U : X → Fin 4 → SUN N, sigAct sh s U * exp (-(β * sigAct sh s U))
      ∂Measure.pi fun _ : X => Measure.pi fun _ : Fin 4 => sunHaar N) β := by
  set μ := Measure.pi fun _ : X => Measure.pi fun _ : Fin 4 => sunHaar N
  have hu : ProbabilityTheory.integrableExpSet (fun U : X → Fin 4 → SUN N => sigAct sh s U) μ = Set.univ :=
    Set.eq_univ_of_forall fun t => by
      have := int_sigZ sh s (-t)
      simpa [ProbabilityTheory.integrableExpSet] using this
  have h1 := ProbabilityTheory.hasDerivAt_mgf (X := fun U : X → Fin 4 → SUN N => sigAct sh s U) (μ := μ) (t := -β)
    (by rw [hu, interior_univ]; trivial)
  have h2 := h1.scomp β (hasDerivAt_neg β)
  have e1 : (fun b => sigZ sh s b) = ProbabilityTheory.mgf (fun U : X → Fin 4 → SUN N => sigAct sh s U) μ ∘ Neg.neg := by
    funext b
    show ∫ U : X → Fin 4 → SUN N, exp (-(b * sigAct sh s U)) ∂μ = ∫ U : X → Fin 4 → SUN N, exp (-b * sigAct sh s U) ∂μ
    simp only [neg_mul]
  rw [e1]
  convert h2 using 1
  simp only [neg_mul, neg_smul, one_smul]

/-- **`d/dβ log Z_s = −⟨S_s⟩_s`.** -/
theorem hasDerivAt_log_sigZ (β : ℝ) : HasDerivAt (fun b => log (sigZ sh s b)) (-meanSig sh s β) β := by
  have h := (hasDerivAt_sigZ sh s β).log (sigZ_pos sh s β).ne'
  rwa [neg_div] at h

/-- With no factors the mean is the tree's mean action. -/
theorem meanSig_one (β : ℝ) : meanSig sh (fun _ _ _ => (1 : SUN N)) β = RH.ActionBound.meanAct N sh β := by
  have e : sigAct sh (fun _ _ _ => (1 : SUN N)) = act4 sh := by
    funext U; unfold sigAct act4; simp only [one_mul]
  unfold meanSig RH.ActionBound.meanAct
  rw [sigZ_one, e]

/-- The partition function with the factors `s` over the one without. -/
def twR (β : ℝ) : ℝ := sigZ sh s β / sigZ sh (fun _ _ _ => (1 : SUN N)) β

theorem twR_pos (β : ℝ) : 0 < twR sh s β := div_pos (sigZ_pos sh s β) (sigZ_pos sh _ β)

/-- **`d/dβ log (Z_s/Z) = ⟨S⟩ − ⟨S_s⟩_s`**: the untwisted mean action minus the twisted one. -/
theorem hasDerivAt_log_twR (β : ℝ) :
    HasDerivAt (fun b => log (twR sh s b)) (RH.ActionBound.meanAct N sh β - meanSig sh s β) β := by
  have h1 := hasDerivAt_log_sigZ sh s β
  have h2 := hasDerivAt_log_sigZ sh (fun _ _ _ => (1 : SUN N)) β
  have e : (fun b => log (twR sh s b)) = fun b => log (sigZ sh s b) - log (sigZ sh (fun _ _ _ => (1 : SUN N)) b) := by
    funext b
    unfold twR
    rw [log_div (sigZ_pos sh s b).ne' (sigZ_pos sh _ b).ne']
  rw [e, ← meanSig_one]
  convert h1.sub h2 using 1
  ring

end sites

/-! ## Calculus: antitone on `[0, ∞)` from the sign of the logarithmic derivative -/

/-- A positive function whose logarithm has the derivative `g` everywhere is antitone on `[0, ∞)` exactly when `g ≤ 0` on
`(0, ∞)`. -/
theorem antitoneOn_iff_log_deriv {f g : ℝ → ℝ} (hf : ∀ b, 0 < f b)
    (hd : ∀ b, HasDerivAt (fun b => log (f b)) (g b) b) : AntitoneOn f (Ici 0) ↔ ∀ b, 0 < b → g b ≤ 0 := by
  constructor
  · intro hA b hb
    have hA' : AntitoneOn (fun b => log (f b)) (Ici 0) := fun x hx y hy hxy => log_le_log (hf _) (hA hx hy hxy)
    have h := hasDerivAt_iff_tendsto_slope.1 (hd b)
    have h' : Tendsto (slope (fun b => log (f b)) b) (𝓝[>] b) (𝓝 (g b)) :=
      h.mono_left (nhdsWithin_mono b fun y hy => ne_of_gt hy)
    refine le_of_tendsto h' ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    have hy' : b < y := hy
    rw [slope_def_field]
    have hle : log (f y) ≤ log (f b) := hA' (mem_Ici.2 hb.le) (mem_Ici.2 (hb.le.trans hy'.le)) hy'.le
    exact div_nonpos_iff.2 (Or.inr ⟨by linarith, by linarith⟩)
  · intro hg
    have hc : ContinuousOn (fun b => log (f b)) (Ici 0) := fun b _ => (hd b).continuousAt.continuousWithinAt
    have hA' : AntitoneOn (fun b => log (f b)) (Ici 0) := by
      refine antitoneOn_of_deriv_nonpos (convex_Ici 0) hc (fun b _ => (hd b).differentiableAt.differentiableWithinAt) ?_
      intro b hb
      rw [interior_Ici] at hb
      rw [(hd b).deriv]
      exact hg b hb
    intro x hx y hy hxy
    exact (log_le_log_iff (hf _) (hf _)).1 (hA' hx hy hxy)

/-! ## The box with Wilson's weight -/

/-- **The centre signs of the twist as factors on the faces of the box**: `−1` on the plaquettes of the plane `q` at the places
`τ`, `1` elsewhere. -/
def boxSig (q : Plane) (τ : ℕ → ℕ → Bool) {t a b c : ℕ} (x : Fin t × Fin a × Fin b × Fin c) (μ ν : Fin 4) : SUN 2 :=
  if h : μ < ν then cs (boxTw q τ x ⟨(μ, ν), h⟩) else 1

/-- **The twisted box at Wilson's weight is `sigZ` with the signs of the twist.** -/
theorem boxWTw_eq_sigZ {β : ℝ} (hβ : 0 ≤ β) (q : Plane) (τ : ℕ → ℕ → Bool) (t a b c : ℕ) :
    boxWTw (wilson 2 hβ) q τ t a b c = sigZ (boxSh t a b c) (boxSig q τ) β := by
  unfold boxWTw
  refine partS_wilson_eq_sigZ _ hβ _ _ fun x p => ?_
  unfold boxSig
  rw [dif_pos p.2]

/-- The plain box at Wilson's weight is `sigZ` with no factors. -/
theorem boxW_eq_sigZ {β : ℝ} (hβ : 0 ≤ β) (t a b c : ℕ) :
    boxW (wilson 2 hβ) t a b c = sigZ (boxSh t a b c) (fun _ _ _ => (1 : SUN 2)) β := by
  unfold boxW
  rw [← partS_zero]
  exact partS_wilson_eq_sigZ _ hβ _ _ fun x p => cs_zero

theorem twRatio_eq_twR {β : ℝ} (hβ : 0 ≤ β) (q : Plane) (τ : ℕ → ℕ → Bool) (t a b c : ℕ) :
    twRatio (wilson 2 hβ) q τ t a b c = twR (boxSh t a b c) (boxSig q τ) β := by
  unfold twRatio twR
  rw [boxWTw_eq_sigZ hβ, boxW_eq_sigZ hβ]

/-- **The twisted ratio of Wilson's box falls with `β` exactly when the twist raises the mean action.** For every box, plane and
set of places of the twist: `twRatio` is antitone in `β ≥ 0` if and only if at every `β > 0` the mean action of the twisted
ensemble is at least the tree's mean action `meanAct` of the plain box. -/
theorem twRatio_anti_iff (q : Plane) (τ : ℕ → ℕ → Bool) (t a b c : ℕ) :
    (∀ β₁ β₂ (h₁ : 0 ≤ β₁) (h₂ : 0 ≤ β₂), β₁ ≤ β₂ →
        twRatio (wilson 2 h₂) q τ t a b c ≤ twRatio (wilson 2 h₁) q τ t a b c) ↔
      ∀ β, 0 < β → RH.ActionBound.meanAct 2 (boxSh t a b c) β ≤ meanSig (boxSh t a b c) (boxSig q τ) β := by
  have key := antitoneOn_iff_log_deriv (twR_pos (boxSh t a b c) (boxSig q τ)) (hasDerivAt_log_twR (boxSh t a b c) (boxSig q τ))
  have e1 : (∀ β₁ β₂ (h₁ : 0 ≤ β₁) (h₂ : 0 ≤ β₂), β₁ ≤ β₂ →
      twRatio (wilson 2 h₂) q τ t a b c ≤ twRatio (wilson 2 h₁) q τ t a b c) ↔
      AntitoneOn (twR (boxSh t a b c) (boxSig q τ)) (Ici 0) := by
    constructor
    · intro h x hx y hy hxy
      have hx' : 0 ≤ x := mem_Ici.1 hx
      have hy' : 0 ≤ y := mem_Ici.1 hy
      have := h x y hx' hy' hxy
      rwa [twRatio_eq_twR hy', twRatio_eq_twR hx'] at this
    · intro h β₁ β₂ h₁ h₂ h12
      rw [twRatio_eq_twR, twRatio_eq_twR]
      exact h (mem_Ici.2 h₁) (mem_Ici.2 h₂) h12
  rw [e1, key]
  exact forall_congr' fun β => imp_congr_right fun _ => sub_nonpos

/-- **For the 't Hooft twist: the flux fraction rises with `β` exactly when the twist raises the mean action.** -/
theorem fluxFrac_mono_iff (q : Plane) (t a b c : ℕ) :
    (∀ β₁ β₂ (h₁ : 0 ≤ β₁) (h₂ : 0 ≤ β₂), β₁ ≤ β₂ →
        fluxW (wilson 2 h₁) q t a b c / boxW (wilson 2 h₁) t a b c ≤ fluxW (wilson 2 h₂) q t a b c / boxW (wilson 2 h₂) t a b c) ↔
      ∀ β, 0 < β → RH.ActionBound.meanAct 2 (boxSh t a b c) β ≤ meanSig (boxSh t a b c) (boxSig q hooft) β := by
  rw [← twRatio_anti_iff]
  refine forall_congr' fun β₁ => forall_congr' fun β₂ => forall_congr' fun h₁ => forall_congr' fun h₂ =>
    imp_congr_right fun _ => ?_
  rw [twRatio_eq_flux, twRatio_eq_flux]
  constructor <;> intro h <;> linarith

end RH.TwistAction

end

#print axioms RH.TwistAction.continuous_sigAct
#print axioms RH.TwistAction.sigZ_pos
#print axioms RH.TwistAction.hasDerivAt_sigZ
#print axioms RH.TwistAction.hasDerivAt_log_sigZ
#print axioms RH.TwistAction.meanSig_one
#print axioms RH.TwistAction.hasDerivAt_log_twR
#print axioms RH.TwistAction.antitoneOn_iff_log_deriv
#print axioms RH.TwistAction.boxWTw_eq_sigZ
#print axioms RH.TwistAction.boxW_eq_sigZ
#print axioms RH.TwistAction.twRatio_eq_twR
#print axioms RH.TwistAction.twRatio_anti_iff
#print axioms RH.TwistAction.fluxFrac_mono_iff
