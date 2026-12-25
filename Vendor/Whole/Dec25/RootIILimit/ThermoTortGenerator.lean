import Vendor.Whole.Dec25.RootIILimit.ThermoFlip
import Vendor.Whole.Dec25.RootIILimit.ThermoTortZeroth

/-!
# The length of the horizon's generator changes in proper time at the rate of the surface gravity

**Used by name.** `HoleEnd.generator_rate`, `HoleEnd.slope_tendsto` (`ThermoFlip.lean`): the limit of the quotient `g(χ, χ)/(−g(∂_τ, ∂_τ))`;
`HoleEnd.horizon_jet` (`ThermoTortZeroth.lean`); `quad_gowdy`; `hasDerivAt_tau` (`Gowdy/Null.lean`).

**New here.**
* `genLen P Q λ Ω Z t = √g(χ, χ)` at `(t, Z)`, `χ = Ω ∂_σ + ∂_δ`; `clockRate P Q λ Z t = √(−g(∂_τ, ∂_τ))`: the proper time per unit of `τ` of the observer at rest at `Z`.
* `hasDerivAt_genLen`: `∂_τ √g(χ, χ)` for any Gowdy metric.
* **`HoleEnd.generator_deriv`**: `(∂_τ √g(χ, χ))/√(−g(∂_τ, ∂_τ)) → −κ` at both horizons and every latitude.
* **`HoleEnd.generator_proper_rate`**: let `T` be a proper time, `dT/dτ = √(−g(∂_τ, ∂_τ))`, and `ℓ` the length as a function of it, `ℓ(T(τ)) = √g(χ, χ)`. Then
  `ℓ` is differentiable and `dℓ/dT → −κ`. **`HoleEnd.exists_proper_time`**: such `T` and `ℓ` exist.

**Triviality check.** `generator_rate` is a limit of a quotient of two components of the metric with no derivative in it. That it is the square of a derivative needs that
`log √g(χ, χ)` has the `τ`-derivative `−1` in the limit, which uses `P_τ → 1`, `e^P (Q + Ω) → 0` and `e^P Q_τ → 0`: facts
about the hole's fields at the horizon and not about Gowdy metrics in general. The sign is `−`: along `τ` the horizon is approached and the length goes to `0`.
-/

set_option autoImplicit false

attribute [-instance] Classical.decEq Classical.propDecidable

noncomputable section

namespace RH.GravityLaw.RootIILimit

open Real Filter Set RH.GravityLaw RH.GravityLaw.Calculus RH.GravityLaw.Gowdy RH.GravityLaw.KerrInterior
open scoped Topology

variable {m a k Z₀ : ℝ} {P Q lam : Coord 2 → ℝ} {Ω Z t : ℝ}

/-- The length of `χ = Ω ∂_σ + ∂_δ` at `(t, Z)`. -/
def genLen (P Q lam : Coord 2 → ℝ) (Ω Z t : ℝ) : ℝ := √(quad (gowdy P Q lam) ![t, Z, 0, 0] ![0, 0, Ω, 1])

/-- Proper time per unit of `τ` at rest at `Z`. -/
def clockRate (P Q lam : Coord 2 → ℝ) (Z t : ℝ) : ℝ := √(-quad (gowdy P Q lam) ![t, Z, 0, 0] ![1, 0, 0, 0])

theorem quad_gen (P Q lam : Coord 2 → ℝ) (Ω Z t : ℝ) : quad (gowdy P Q lam) ![t, Z, 0, 0] ![0, 0, Ω, 1] =
    exp (-t) * (exp (P (pt t Z)) * (Q (pt t Z) + Ω) ^ 2 + exp (-P (pt t Z))) := by
  rw [quad_gowdy, show base (![t, Z, 0, 0] : Coord 4) = pt t Z from rfl]
  simp
  ring

theorem quad_clock (P Q lam : Coord 2 → ℝ) (Z t : ℝ) : -quad (gowdy P Q lam) ![t, Z, 0, 0] ![1, 0, 0, 0] =
    exp ((t - lam (pt t Z)) / 2) * exp (-2 * t) := by
  rw [quad_gowdy, show base (![t, Z, 0, 0] : Coord 4) = pt t Z from rfl]
  simp

theorem quad_gen_pos (P Q lam : Coord 2 → ℝ) (Ω Z t : ℝ) : 0 < quad (gowdy P Q lam) ![t, Z, 0, 0] ![0, 0, Ω, 1] := by
  rw [quad_gen]; positivity

theorem clockRate_pos (P Q lam : Coord 2 → ℝ) (Z t : ℝ) : 0 < clockRate P Q lam Z t := by
  unfold clockRate; rw [quad_clock]; positivity

/-- **The logarithmic derivative of the length**, for any Gowdy metric; `u = e^P (Q + Ω)`. -/
theorem hasDerivAt_genLen (hP : DifferentiableAt ℝ P (pt t Z)) (hQ : DifferentiableAt ℝ Q (pt t Z)) :
    HasDerivAt (genLen P Q lam Ω Z) (genLen P Q lam Ω Z t * ((-1 + (coordPartial 0 P (pt t Z) * ((exp (P (pt t Z)) * (Q (pt t Z) + Ω)) ^ 2 - 1) +
      2 * (exp (P (pt t Z)) * (Q (pt t Z) + Ω)) * (exp (P (pt t Z)) * coordPartial 0 Q (pt t Z))) /
        ((exp (P (pt t Z)) * (Q (pt t Z) + Ω)) ^ 2 + 1)) / 2)) t := by
  have dP := hasDerivAt_tau hP
  have dQ := hasDerivAt_tau hQ
  have d := (hasDerivAt_exp_neg t).fun_mul (((dP.exp).fun_mul ((dQ.add_const Ω).fun_pow 2)).fun_add (dP.fun_neg.exp))
  have e : genLen P Q lam Ω Z = fun s => √(exp (-s) * (exp (P (pt s Z)) * (Q (pt s Z) + Ω) ^ 2 + exp (-P (pt s Z)))) := by
    funext s; unfold genLen; rw [quad_gen]
  have hpos : 0 < exp (-t) * (exp (P (pt t Z)) * (Q (pt t Z) + Ω) ^ 2 + exp (-P (pt t Z))) := by positivity
  rw [e]
  refine (d.sqrt hpos.ne').congr_deriv ?_
  have hs := Real.sqrt_pos.2 hpos
  have hsq := Real.sq_sqrt hpos.le
  rw [div_eq_iff (by positivity)]
  simp only
  generalize √(exp (-t) * (exp (P (pt t Z)) * (Q (pt t Z) + Ω) ^ 2 + exp (-P (pt t Z)))) = R at *
  have e2 : ∀ X : ℝ, R * (X / 2) * (2 * R) = R ^ 2 * X := fun X => by ring
  rw [e2, hsq, exp_neg (P (pt t Z))]
  have hx := exp_pos (P (pt t Z))
  generalize exp (P (pt t Z)) = X at *
  generalize exp (-t) = S at *
  generalize Q (pt t Z) + Ω = U at *
  have h1 : (X * U) ^ 2 + 1 ≠ 0 := by positivity
  have h2 := hx.ne'
  push_cast
  field_simp
  ring

/-- **The derivative of the generator's length per unit of proper time tends to `−κ`**, at both horizons and every latitude. -/
theorem HoleEnd.generator_deriv (h : HoleEnd m a k) (hZ : |Z₀| < k) :
    (∀ᶠ t in atTop, DifferentiableAt ℝ (genLen (kerrP m a k) (kerrQ m a k) (kerrLam m a k) (a / ((m + k) ^ 2 + a ^ 2)) Z₀) t) ∧
      Tendsto (fun t => deriv (genLen (kerrP m a k) (kerrQ m a k) (kerrLam m a k) (a / ((m + k) ^ 2 + a ^ 2)) Z₀) t /
        clockRate (kerrP m a k) (kerrQ m a k) (kerrLam m a k) Z₀ t) atTop (𝓝 (-endKappa m a k)) := by
  have hw : ∀ᶠ t in atTop, pt t Z₀ ∈ wedge k := (tendsto_path Z₀).eventually (end_lim h.hk hZ).1
  have hd := hw.mono fun t ht => hasDerivAt_genLen (P := kerrP m a k) (Q := kerrQ m a k) (lam := kerrLam m a k)
    (Ω := a / ((m + k) ^ 2 + a ^ 2)) (Z := Z₀) (t := t)
    ((h.contDiffAt_P ht (n := 1)).differentiableAt one_ne_zero) ((h.contDiffAt_Q ht (n := 1)).differentiableAt one_ne_zero)
  refine ⟨hd.mono fun t ht => ht.differentiableAt, ?_⟩
  obtain ⟨j1, -, -, -, j2⟩ := h.horizon_jet hZ
  have hP := along_path (f := coordPartial 0 (kerrP m a k)) j1
  have hQ := along_path (f := fun q => exp (kerrP m a k q) * coordPartial 0 (kerrQ m a k) q) j2
  have hu := along_path (f := fun q => exp (kerrP m a k q) * (kerrQ m a k q + a / ((m + k) ^ 2 + a ^ 2))) (h.slope_tendsto hZ)
  have t1 := ((((hP.mul ((hu.pow 2).sub_const 1)).add ((hu.const_mul 2).mul hQ)).div ((hu.pow 2).add_const 1) (by norm_num)).const_add (-1)).div_const 2
  have t2 := (h.generator_rate hZ).sqrt
  rw [Real.sqrt_sq h.endKappa_pos.le] at t2
  have t3 := t2.mul t1
  rw [show endKappa m a k * ((-1 + (1 * (0 ^ 2 - 1) + 2 * 0 * 0) / (0 ^ 2 + 1)) / 2) = -endKappa m a k by norm_num] at t3
  refine t3.congr' (hd.mono fun t ht => ?_)
  simp only [Pi.div_apply]
  rw [ht.deriv, Real.sqrt_div (quad_gen_pos _ _ _ _ _ _).le]
  unfold genLen clockRate
  ring

/-- **The rate of the generator in proper time is the surface gravity.** Let `T` be a proper time of the observer at rest at `Z₀`, `dT/dτ = √(−g(∂_τ, ∂_τ))` for `τ > t₀`, and
`ℓ` the length `√g(χ, χ)` as a function of the proper time. Then `ℓ` is differentiable at late times and `dℓ/dT → −κ`. -/
theorem HoleEnd.generator_proper_rate (h : HoleEnd m a k) (hZ : |Z₀| < k) {T ℓ : ℝ → ℝ} {t₀ : ℝ}
    (hT : ∀ t > t₀, HasDerivAt T (clockRate (kerrP m a k) (kerrQ m a k) (kerrLam m a k) Z₀ t) t)
    (hℓ : ∀ t > t₀, ℓ (T t) = genLen (kerrP m a k) (kerrQ m a k) (kerrLam m a k) (a / ((m + k) ^ 2 + a ^ 2)) Z₀ t) :
    (∀ᶠ t in atTop, DifferentiableAt ℝ ℓ (T t)) ∧ Tendsto (fun t => deriv ℓ (T t)) atTop (𝓝 (-endKappa m a k)) := by
  have hw : ∀ᶠ t in atTop, pt t Z₀ ∈ wedge k := (tendsto_path Z₀).eventually (end_lim h.hk hZ).1
  obtain ⟨g1, g2⟩ := h.generator_deriv hZ
  have key : ∀ᶠ t in atTop, HasDerivAt ℓ (deriv (genLen (kerrP m a k) (kerrQ m a k) (kerrLam m a k) (a / ((m + k) ^ 2 + a ^ 2)) Z₀) t /
      clockRate (kerrP m a k) (kerrQ m a k) (kerrLam m a k) Z₀ t) (T t) := by
    filter_upwards [hw, g1, eventually_gt_atTop t₀] with t ht hg h0
    have hc : ContinuousAt (clockRate (kerrP m a k) (kerrQ m a k) (kerrLam m a k) Z₀) t := by
      have e : clockRate (kerrP m a k) (kerrQ m a k) (kerrLam m a k) Z₀ =
          fun s => √(exp ((s - kerrLam m a k (pt s Z₀)) / 2) * exp (-2 * s)) := by
        funext s; unfold clockRate; rw [quad_clock]
      have hl := (hasDerivAt_tau ((h.contDiffAt_lam ht (n := 1)).differentiableAt one_ne_zero)).continuousAt
      rw [e]
      fun_prop
    have hs : HasStrictDerivAt T (clockRate (kerrP m a k) (kerrQ m a k) (kerrLam m a k) Z₀ t) t :=
      hasStrictDerivAt_of_hasDerivAt_of_continuousAt ((lt_mem_nhds h0).mono fun s hs => hT s hs) hc
    have hne := (clockRate_pos (kerrP m a k) (kerrQ m a k) (kerrLam m a k) Z₀ t).ne'
    have i1 := (hs.to_localInverse hne).hasDerivAt
    have i2 : hs.localInverse T _ t hne (T t) = t := (hs.hasStrictFDerivAt_equiv hne).localInverse_apply_image
    have i3 : ∀ᶠ y in 𝓝 (T t), T (hs.localInverse T _ t hne y) = y := (hs.hasStrictFDerivAt_equiv hne).eventually_right_inverse
    have i4 : ∀ᶠ y in 𝓝 (T t), t₀ < hs.localInverse T _ t hne y := by
      have := i1.continuousAt.tendsto
      rw [i2] at this
      exact this.eventually (lt_mem_nhds h0)
    have c := HasDerivAt.comp (T t) (h₂ := genLen (kerrP m a k) (kerrQ m a k) (kerrLam m a k) (a / ((m + k) ^ 2 + a ^ 2)) Z₀)
      (by rw [i2]; exact hg.hasDerivAt) i1
    rw [← div_eq_mul_inv] at c
    refine c.congr_of_eventuallyEq ?_
    filter_upwards [i3, i4] with y h3 h4
    rw [Function.comp_apply, ← hℓ _ h4, h3]
  exact ⟨key.mono fun t ht => ht.differentiableAt, g2.congr' (key.mono fun t ht => ht.deriv.symm)⟩

/-- A proper time and the length as a function of it exist. -/
theorem HoleEnd.exists_proper_time (h : HoleEnd m a k) (hZ : |Z₀| < k) : ∃ (T ℓ : ℝ → ℝ) (t₀ : ℝ),
    (∀ t > t₀, HasDerivAt T (clockRate (kerrP m a k) (kerrQ m a k) (kerrLam m a k) Z₀ t) t) ∧
      ∀ t > t₀, ℓ (T t) = genLen (kerrP m a k) (kerrQ m a k) (kerrLam m a k) (a / ((m + k) ^ 2 + a ^ 2)) Z₀ t := by
  have hw : ∀ᶠ t in atTop, pt t Z₀ ∈ wedge k := (tendsto_path Z₀).eventually (end_lim h.hk hZ).1
  obtain ⟨t₀, h0⟩ := eventually_atTop.1 hw
  set c := clockRate (kerrP m a k) (kerrQ m a k) (kerrLam m a k) Z₀ with hc
  have hcont : ContinuousOn c (Ioi t₀) := fun t ht => by
    have e : c = fun s => √(exp ((s - kerrLam m a k (pt s Z₀)) / 2) * exp (-2 * s)) := by
      funext s; rw [hc]; unfold clockRate; rw [quad_clock]
    have hl := (hasDerivAt_tau ((h.contDiffAt_lam (h0 t (le_of_lt ht)) (n := 1)).differentiableAt one_ne_zero)).continuousAt
    rw [e]
    exact ContinuousAt.continuousWithinAt (by fun_prop)
  have hd : ∀ t > t₀, HasDerivAt (fun t => ∫ s in (t₀ + 1)..t, c s) (c t) t := fun t ht => by
    have hsub : uIcc (t₀ + 1) t ⊆ Ioi t₀ := fun s hs => lt_of_lt_of_le (lt_min (by linarith) ht) hs.1
    exact intervalIntegral.integral_hasDerivAt_right (hcont.mono hsub).intervalIntegrable
      (hcont.stronglyMeasurableAtFilter isOpen_Ioi t ht) (hcont.continuousAt (Ioi_mem_nhds ht))
  have hinj : InjOn (fun t => ∫ s in (t₀ + 1)..t, c s) (Ioi t₀) := by
    refine (strictMonoOn_of_deriv_pos (convex_Ioi t₀) (fun t ht => (hd t ht).continuousAt.continuousWithinAt) fun t ht => ?_).injOn
    rw [interior_Ioi] at ht
    rw [(hd t ht).deriv]
    exact clockRate_pos _ _ _ _ _
  exact ⟨_, fun y => genLen (kerrP m a k) (kerrQ m a k) (kerrLam m a k) (a / ((m + k) ^ 2 + a ^ 2)) Z₀
    (Function.invFunOn (fun t => ∫ s in (t₀ + 1)..t, c s) (Ioi t₀) y), t₀, hd, fun t ht => congrArg _ (hinj.leftInvOn_invFunOn ht)⟩

end RH.GravityLaw.RootIILimit

#print axioms RH.GravityLaw.RootIILimit.hasDerivAt_genLen
#print axioms RH.GravityLaw.RootIILimit.HoleEnd.generator_deriv
#print axioms RH.GravityLaw.RootIILimit.HoleEnd.generator_proper_rate
#print axioms RH.GravityLaw.RootIILimit.HoleEnd.exists_proper_time
