import Vendor.Whole.Dec26.DiracTwistor.YanoCarter
import Vendor.Whole.Dec26.DiracTwistor.LinearPair

/-!
# Every body around the hole has its electron waves

Tom, 2026-12-26: "do all 3", the second being that the short waves exist.

`constant_tends_to_carter` (`YanoCarter.lean`) is about waves `e^{iλS} Ψ_λ`, `λ → ∞`, whose phase `S` has the momentum of a body as its gradient. Here they are.

* **`short_waves`**: for every body around the hole at every point of its path, light or with rest mass, mass and spin of the hole on: a box around the point and for every `λ` a field `e^{iλS} Ψ_λ` that solves
  Dirac's equation with the rest mass `λμ₀` exactly in the whole box, and has there the constant `λ l₀`, `l₀²` being Carter's constant of the body. The amplitude at the point is one `u ≠ 0` for all `λ`, and both
  operators, Dirac's and the twistor's, take `Ψ_λ` to zero there.
* `bodyPhase_grad`: the gradient of the phase is the momentum of the body.
* **`carter_limit_attained`**: so the family meets every condition of `constant_tends_to_carter`.

**What it teaches.** A body's path and its electron wave are the same algebra. Dirac's equation in the separated form is two pairs of linear equations, one in `r` and one in `θ`. Asking that a pair has a solution that
moves with the body's phase asks its determinant to be zero, and the two determinants are the tree's `radial_equation` and `polar_equation`. The body's equations of motion are the condition that the wave
exists. With the values of `AngularValues.lean` this is where whole numbers enter: a wave that also closes up around the poles has `λ l₀` near a whole number.

**Triviality check.** `λ`, the body and the point are arbitrary; `λ = 0` is allowed. The solutions come from the tree's existence theorem for linear equations; the amplitude at the point from the two determinants.

Here the amplitude is controlled at the point only. That it stays slow in the whole box, for all `λ ≥ 1` at once, with the body's action as the phase, is in `SlowWaves.lean`.

What is not here: packets that follow the
path; solutions out to the poles or the horizon.
-/

set_option autoImplicit false

noncomputable section

namespace RH.DiracTwistor

open Matrix Filter Topology Set RH.GravityLaw RH.GravityLaw.Horizon RH.GravityLaw.KerrGeodesic RH.GravityLaw.KerrWave

variable {M a : ℝ} {γ : ℝ → Coord 4} {t : ℝ}

/-- Two equations in two unknowns with determinant zero have a solution that is not zero. -/
theorem exists_kernel {α β γ' δ : ℂ} (h : α * δ = β * γ') : ∃ x y : ℂ, (x ≠ 0 ∨ y ≠ 0) ∧ α * x + β * y = 0 ∧ γ' * x + δ * y = 0 := by
  by_cases h1 : α = 0 ∧ β = 0
  · by_cases h2 : γ' = 0 ∧ δ = 0
    · exact ⟨1, 0, Or.inl one_ne_zero, by simp [h1.1], by simp [h2.1]⟩
    · refine ⟨-δ, γ', ?_, by simp [h1.1, h1.2], by ring⟩
      by_contra hc
      push Not at hc
      exact h2 ⟨hc.2, neg_eq_zero.1 hc.1⟩
  · refine ⟨-β, α, ?_, by ring, by linear_combination h⟩
    by_contra hc
    push Not at hc
    exact h1 ⟨hc.2, neg_eq_zero.1 hc.1⟩

/-- Around a point of the coordinates' domain there is a box in `r` and `θ` inside it. -/
theorem exists_box (hp : γ t ∈ kerrDomain M a) : ∃ δ > 0, ∀ q : Coord 4, q 1 ∈ Icc (γ t 1 - δ) (γ t 1 + δ) → q 2 ∈ Icc (γ t 2 - δ) (γ t 2 + δ) → q ∈ kerrDomain M a := by
  have ho : IsOpen {x : ℝ × ℝ | Sig a x.1 x.2 ≠ 0 ∧ Del M a x.1 ≠ 0 ∧ Real.sin x.2 ≠ 0} := by
    refine (isOpen_ne_fun ?_ continuous_const).inter ((isOpen_ne_fun ?_ continuous_const).inter (isOpen_ne_fun ?_ continuous_const))
    · unfold Sig; fun_prop
    · unfold Del; fun_prop
    · fun_prop
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 ho (γ t 1, γ t 2) hp
  refine ⟨ε / 2, by positivity, fun q h1 h2 => @hb (q 1, q 2) ?_⟩
  rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, abs_lt, abs_lt]
  exact ⟨⟨by linarith [h1.1], by linarith [h1.2]⟩, ⟨by linarith [h2.1], by linarith [h2.2]⟩⟩

/-- The phase of the body: a function whose gradient at the body's place is its momentum. -/
def bodyPhase (M a : ℝ) (γ : ℝ → Coord 4) (t : ℝ) (q : Coord 4) : ℝ :=
  -(energy M a γ t * q 0) + mom (kerrBL M a) γ t 1 * (q 1 - γ t 1) + mom (kerrBL M a) γ t 2 * (q 2 - γ t 2) + angMomZ M a γ t * q 3

theorem bodyPhase_diff (M a : ℝ) (γ : ℝ → Coord 4) (t : ℝ) (q : Coord 4) : DifferentiableAt ℝ (bodyPhase M a γ t) q := by unfold bodyPhase; fun_prop

theorem bodyPhase_grad (M a : ℝ) (γ : ℝ → Coord 4) (t : ℝ) (m : Fin 4) (q : Coord 4) : coordPartial m (bodyPhase M a γ t) q = mom (kerrBL M a) γ t m := by
  have hc : ∀ i : Fin 4, HasFDerivAt (fun q : Coord 4 => q i) (ContinuousLinearMap.proj i : Coord 4 →L[ℝ] ℝ) q := fun i => hasFDerivAt_apply i q
  have h := ((((hc 0).const_mul (energy M a γ t)).fun_neg.fun_add (((hc 1).sub_const (γ t 1)).const_mul (mom (kerrBL M a) γ t 1))).fun_add
    (((hc 2).sub_const (γ t 2)).const_mul (mom (kerrBL M a) γ t 2))).fun_add ((hc 3).const_mul (angMomZ M a γ t))
  have e : fderiv ℝ (bodyPhase M a γ t) q = _ := h.fderiv
  unfold coordPartial
  rw [e, energy_eq_mom, angMomZ_eq_mom]
  revert m
  refine all4 ?_ ?_ ?_ ?_ <;> simp

/-- **Short waves around the hole exist.** Take any body around the hole, light or with rest mass, at a point `γ t` of its path, a root `μ₀` of its rest mass squared and a root `l₀` of its Carter constant. There are a
box around the point and an amplitude `u ≠ 0`, the same for all `λ`, and for every `λ` a field `e^{iλS} Ψ_λ`, `S` the phase of the body, that in the whole box solves Dirac's equation with the rest mass `λμ₀` exactly and
is an eigenvector of the twistor's operator with the constant `λ l₀`. At the point `Ψ_λ = u`, and both operators take `Ψ_λ` to zero. -/
theorem short_waves (hp : γ t ∈ kerrDomain M a) {μ₀ l₀ : ℂ} (hμ : μ₀ ^ 2 = ((massSq M a γ t : ℝ) : ℂ)) (hl : l₀ ^ 2 = ((carter M a γ t : ℝ) : ℂ)) :
    ∃ δ > 0, ∃ u : Fin 4 → ℂ, u ≠ 0 ∧ ∃ Ψ : ℝ → Coord 4 → Fin 4 → ℂ, ∀ lam : ℝ,
      (∀ q : Coord 4, q 1 ∈ Ioo (γ t 1 - δ) (γ t 1 + δ) → q 2 ∈ Ioo (γ t 2 - δ) (γ t 2 + δ) → q ∈ kerrDomain M a ∧
        dirac (kerrBL M a) (kerrFrame M a) gam4 (fun q => Complex.exp (Complex.I * lam * bodyPhase M a γ t q) • Ψ lam q) q =
          (lam * μ₀) • (Complex.exp (Complex.I * lam * bodyPhase M a γ t q) • Ψ lam q) ∧
        holeOp M a (fun q => Complex.exp (Complex.I * lam * bodyPhase M a γ t q) • Ψ lam q) q = (lam * l₀) • (Complex.exp (Complex.I * lam * bodyPhase M a γ t q) • Ψ lam q)) ∧
      Ψ lam (γ t) = u ∧ (∀ s, DifferentiableAt ℝ (fun q => Ψ lam q s) (γ t)) ∧ dirac (kerrBL M a) (kerrFrame M a) gam4 (Ψ lam) (γ t) = 0 ∧ holeOp M a (Ψ lam) (γ t) = 0 := by
  have L := letters hp
  obtain ⟨hS, hD, hs⟩ := id hp
  have er := radial_equation hp
  have eθ := polar_equation (M := M) hS
  set E := energy M a γ t with hE
  set Lz := angMomZ M a γ t with hLz
  set p₁ := mom (kerrBL M a) γ t 1 with hp1
  set p₂ := mom (kerrBL M a) γ t 2 with hp2
  set r₀ := γ t 1 with hr0
  set θ₀ := γ t 2 with hθ0
  have e1 : Del M a r₀ * p₁ = Sig a r₀ θ₀ * vel γ t 1 := by
    rw [hp1, mom, mom_BL hS]
    show Del M a r₀ * (Sig a r₀ θ₀ / Del M a r₀ * vel γ t 1) = _
    field_simp
  have e2 : p₂ = Sig a r₀ θ₀ * vel γ t 2 := mom_two hS
  rw [← e1] at er
  rw [← e2] at eθ
  -- the body's momentum makes both pairs of equations singular
  have hDc : ((Del M a r₀ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hD
  have hsc : ((Real.sin θ₀ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hs
  have erC : ((Del M a r₀ : ℝ) : ℂ) ^ 2 * (p₁ : ℂ) ^ 2 = ((E : ℂ) * ((r₀ : ℂ) ^ 2 + (a : ℂ) ^ 2) - a * Lz) ^ 2 - (Del M a r₀ : ℝ) * (l₀ ^ 2 + μ₀ ^ 2 * (r₀ : ℂ) ^ 2) := by
    rw [hl, hμ]; exact_mod_cast (by rw [← er]; ring : Del M a r₀ ^ 2 * p₁ ^ 2 = _)
  have eθC : (p₂ : ℂ) ^ 2 = l₀ ^ 2 - ((a : ℂ) * E * (Real.sin θ₀ : ℝ) - Lz / (Real.sin θ₀ : ℝ)) ^ 2 - μ₀ ^ 2 * (a : ℂ) ^ 2 * ((Real.cos θ₀ : ℝ) : ℂ) ^ 2 := by
    rw [hl, hμ]; exact_mod_cast eθ
  obtain ⟨xm, xp, hx, kx1, kx2⟩ := exists_kernel (α := Complex.I * (((r₀ : ℂ) ^ 2 + (a : ℂ) ^ 2) * E - a * Lz) / (Del M a r₀ : ℝ) - Complex.I * p₁) (β := μ₀ * r₀ + Complex.I * l₀)
    (γ' := (μ₀ * r₀ - Complex.I * l₀) / (Del M a r₀ : ℝ)) (δ := -(Complex.I * (((r₀ : ℂ) ^ 2 + (a : ℂ) ^ 2) * E - a * Lz) / (Del M a r₀ : ℝ)) - Complex.I * p₁) (by
      have h1 : ∀ P : ℂ, (Complex.I * P / (Del M a r₀ : ℝ) - Complex.I * p₁) * (-(Complex.I * P / (Del M a r₀ : ℝ)) - Complex.I * p₁) = (P ^ 2 - ((Del M a r₀ : ℝ) : ℂ) ^ 2 * (p₁ : ℂ) ^ 2) / ((Del M a r₀ : ℝ) : ℂ) ^ 2 := fun P => by
        field_simp
        ring_nf
        simp only [Complex.I_sq]
        ring
      have h2 : (μ₀ * r₀ + Complex.I * l₀) * ((μ₀ * r₀ - Complex.I * l₀) / (Del M a r₀ : ℝ)) = (μ₀ ^ 2 * (r₀ : ℂ) ^ 2 + l₀ ^ 2) / (Del M a r₀ : ℝ) := by
        field_simp
        ring_nf
        simp only [Complex.I_sq]
        ring
      rw [h1, h2, erC]
      field_simp
      ring)
  obtain ⟨ym, yp, hy, ky1, ky2⟩ := exists_kernel (α := -((a : ℂ) * E * (Real.sin θ₀ : ℝ) - Lz / (Real.sin θ₀ : ℝ)) - Complex.I * p₂) (β := -Complex.I * (l₀ - μ₀ * a * (Real.cos θ₀ : ℝ)))
    (γ' := -Complex.I * (l₀ + μ₀ * a * (Real.cos θ₀ : ℝ))) (δ := ((a : ℂ) * E * (Real.sin θ₀ : ℝ) - Lz / (Real.sin θ₀ : ℝ)) - Complex.I * p₂) (by
      linear_combination (-1 : ℂ) * eθC + ((p₂ : ℂ) ^ 2 - (l₀ ^ 2 - μ₀ ^ 2 * (a : ℂ) ^ 2 * ((Real.cos θ₀ : ℝ) : ℂ) ^ 2)) * Complex.I_sq)
  obtain ⟨δ, hδ, hbox⟩ := exists_box hp
  -- the box, read as conditions on `r` and `θ`
  have hmid1 : r₀ ∈ Icc (r₀ - δ) (r₀ + δ) := ⟨by linarith, by linarith⟩
  have hmid2 : θ₀ ∈ Icc (θ₀ - δ) (θ₀ + δ) := ⟨by linarith, by linarith⟩
  have hDr : ∀ r ∈ Icc (r₀ - δ) (r₀ + δ), Del M a r ≠ 0 := fun r hr => (hbox ![0, r, θ₀, 0] hr hmid2).2.1
  have hsθ : ∀ θ ∈ Icc (θ₀ - δ) (θ₀ + δ), Real.sin θ ≠ 0 := fun θ hθ => (hbox ![0, r₀, θ, 0] hmid1 hθ).2.2
  have cD : Continuous fun r : ℝ => ((Del M a r : ℝ) : ℂ) := by unfold Del; fun_prop
  have cs : Continuous fun θ : ℝ => ((Real.sin θ : ℝ) : ℂ) := by fun_prop
  have hDr' : ∀ r ∈ Icc (r₀ - δ) (r₀ + δ), ((Del M a r : ℝ) : ℂ) ≠ 0 := fun r hr => by exact_mod_cast hDr r hr
  have hsθ' : ∀ θ ∈ Icc (θ₀ - δ) (θ₀ + δ), ((Real.sin θ : ℝ) : ℂ) ≠ 0 := fun θ hθ => by exact_mod_cast hsθ θ hθ
  have hs2 : ∀ θ ∈ Icc (θ₀ - δ) (θ₀ + δ), (2 * ((Real.sin θ : ℝ) : ℂ)) ≠ 0 := fun θ hθ => mul_ne_zero two_ne_zero (hsθ' θ hθ)
  have radial : ∀ lam : ℝ, ∃ f g : ℝ → ℂ, f r₀ = xm ∧ g r₀ = xp ∧ ∀ r ∈ Ioo (r₀ - δ) (r₀ + δ),
      HasDerivAt f (Complex.I * (((r : ℂ) ^ 2 + (a : ℂ) ^ 2) * (lam * E) - a * (lam * Lz)) / (Del M a r : ℝ) * f r + (lam * μ₀ * r + Complex.I * (lam * l₀)) * g r) r ∧
      HasDerivAt g ((lam * μ₀ * r - Complex.I * (lam * l₀)) / (Del M a r : ℝ) * f r + (-(Complex.I * (((r : ℂ) ^ 2 + (a : ℂ) ^ 2) * (lam * E) - a * (lam * Lz)) / (Del M a r : ℝ)) - (r - M) / (Del M a r : ℝ)) * g r) r :=
    fun lam => exists_pair_ode (m₁ := fun r : ℝ => Complex.I * (((r : ℂ) ^ 2 + (a : ℂ) ^ 2) * (lam * E) - a * (lam * Lz)) / (Del M a r : ℝ)) (m₂ := fun r : ℝ => lam * μ₀ * r + Complex.I * (lam * l₀))
      (m₃ := fun r : ℝ => (lam * μ₀ * r - Complex.I * (lam * l₀)) / (Del M a r : ℝ))
      (m₄ := fun r : ℝ => -(Complex.I * (((r : ℂ) ^ 2 + (a : ℂ) ^ 2) * (lam * E) - a * (lam * Lz)) / (Del M a r : ℝ)) - (r - M) / (Del M a r : ℝ)) hδ
      (ContinuousOn.div (by fun_prop) cD.continuousOn hDr') (by fun_prop) (ContinuousOn.div (by fun_prop) cD.continuousOn hDr')
      ((ContinuousOn.div (by fun_prop) cD.continuousOn hDr').neg.sub (ContinuousOn.div (by fun_prop) cD.continuousOn hDr')) xm xp
  have angular : ∀ lam : ℝ, ∃ f g : ℝ → ℂ, f θ₀ = ym ∧ g θ₀ = yp ∧ ∀ θ ∈ Ioo (θ₀ - δ) (θ₀ + δ),
      HasDerivAt f ((-((a : ℂ) * (lam * E) * (Real.sin θ : ℝ) - lam * Lz / (Real.sin θ : ℝ)) - (Real.cos θ : ℝ) / (2 * (Real.sin θ : ℝ))) * f θ + -Complex.I * (lam * l₀ - lam * μ₀ * a * (Real.cos θ : ℝ)) * g θ) θ ∧
      HasDerivAt g (-Complex.I * (lam * l₀ + lam * μ₀ * a * (Real.cos θ : ℝ)) * f θ + (((a : ℂ) * (lam * E) * (Real.sin θ : ℝ) - lam * Lz / (Real.sin θ : ℝ)) - (Real.cos θ : ℝ) / (2 * (Real.sin θ : ℝ))) * g θ) θ :=
    fun lam => exists_pair_ode (m₁ := fun θ : ℝ => -((a : ℂ) * (lam * E) * (Real.sin θ : ℝ) - lam * Lz / (Real.sin θ : ℝ)) - (Real.cos θ : ℝ) / (2 * (Real.sin θ : ℝ)))
      (m₂ := fun θ : ℝ => -Complex.I * (lam * l₀ - lam * μ₀ * a * (Real.cos θ : ℝ))) (m₃ := fun θ : ℝ => -Complex.I * (lam * l₀ + lam * μ₀ * a * (Real.cos θ : ℝ)))
      (m₄ := fun θ : ℝ => ((a : ℂ) * (lam * E) * (Real.sin θ : ℝ) - lam * Lz / (Real.sin θ : ℝ)) - (Real.cos θ : ℝ) / (2 * (Real.sin θ : ℝ))) hδ
      (((ContinuousOn.sub (by fun_prop) (ContinuousOn.div (by fun_prop) cs.continuousOn hsθ')).neg).sub (ContinuousOn.div (by fun_prop) (by fun_prop) hs2)) (by fun_prop) (by fun_prop)
      ((ContinuousOn.sub (by fun_prop) (ContinuousOn.div (by fun_prop) cs.continuousOn hsθ')).sub (ContinuousOn.div (by fun_prop) (by fun_prop) hs2)) ym yp
  choose Rm Rp Rm0 Rp0 hR using radial
  choose Sm Sp Sm0 Sp0 hA using angular
  -- the phase taken off
  let fr : ℝ → ℝ → ℂ := fun lam r => Complex.exp (-(Complex.I * lam * p₁ * (r - r₀)))
  let fθ : ℝ → ℝ → ℂ := fun lam θ => Complex.exp (-(Complex.I * lam * p₂ * (θ - θ₀)))
  have fr0 : ∀ lam, fr lam r₀ = 1 := fun lam => by simp [fr]
  have fθ0 : ∀ lam, fθ lam θ₀ = 1 := fun lam => by simp [fθ]
  have dfr : ∀ lam, HasDerivAt (fr lam) (-(Complex.I * lam * p₁)) r₀ := fun lam => by
    have h := (((Complex.ofRealCLM.hasDerivAt (x := r₀)).sub_const (r₀ : ℂ)).const_mul (Complex.I * lam * p₁)).fun_neg.cexp
    refine h.congr_deriv ?_
    simp
  have dfθ : ∀ lam, HasDerivAt (fθ lam) (-(Complex.I * lam * p₂)) θ₀ := fun lam => by
    have h := (((Complex.ofRealCLM.hasDerivAt (x := θ₀)).sub_const (θ₀ : ℂ)).const_mul (Complex.I * lam * p₂)).fun_neg.cexp
    refine h.congr_deriv ?_
    simp
  let Ψ : ℝ → Coord 4 → Fin 4 → ℂ := fun lam => kerrSpinor a 0 0 (fun r => fr lam r * Rm lam r) (fun r => fr lam r * Rp lam r) (fun θ => fθ lam θ * Sm lam θ) (fun θ => fθ lam θ * Sp lam θ)
  have hΨ : ∀ lam : ℝ, (fun q => Complex.exp (Complex.I * lam * bodyPhase M a γ t q) • Ψ lam q) = kerrSpinor a (lam * E) (lam * Lz) (Rm lam) (Rp lam) (Sm lam) (Sp lam) := fun lam => by
    funext q
    have e : Complex.exp (Complex.I * lam * bodyPhase M a γ t q) * fr lam (q 1) * fθ lam (q 2) = Complex.exp (-Complex.I * (lam * E) * q 0) * Complex.exp (Complex.I * (lam * Lz) * q 3) := by
      simp only [fr, fθ]
      rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
      congr 1
      rw [bodyPhase]
      push_cast
      ring
    have hm : ∀ R T : ℝ → ℂ, Complex.exp (Complex.I * lam * bodyPhase M a γ t q) * mode 0 0 (fun r => fr lam r * R r) (fun θ => fθ lam θ * T θ) q = mode (lam * E) (lam * Lz) R T q := fun R T => by
      simp only [mode, mul_zero, zero_mul, Complex.exp_zero, one_mul]
      linear_combination (R (q 1) * T (q 2)) * e
    funext s
    revert s
    simp only [Ψ, kerrSpinor, Pi.smul_apply, smul_eq_mul]
    refine all4 ?_ ?_ ?_ ?_ <;> simp only [cons_val', cons_val, cons_val_zero, cons_val_one, cons_val_fin_one, ← hm]
    · ring
    · ring
  have hm1 : r₀ ∈ Ioo (r₀ - δ) (r₀ + δ) := ⟨by linarith, by linarith⟩
  have hm2 : θ₀ ∈ Ioo (θ₀ - δ) (θ₀ + δ) := ⟨by linarith, by linarith⟩
  -- the four derivatives of the amplitude at the point
  have g1 : ∀ lam, HasDerivAt (fun r => fr lam r * Rm lam r) 0 r₀ := fun lam => by
    refine ((dfr lam).fun_mul (hR lam r₀ hm1).1).congr_deriv ?_
    rw [fr0, Rm0, Rp0]
    linear_combination (lam : ℂ) * kx1
  have g2 : ∀ lam, HasDerivAt (fun r => fr lam r * Rp lam r) (-((r₀ - M) / (Del M a r₀ : ℝ)) * xp) r₀ := fun lam => by
    refine ((dfr lam).fun_mul (hR lam r₀ hm1).2).congr_deriv ?_
    rw [fr0, Rm0, Rp0]
    linear_combination (lam : ℂ) * kx2
  have g3 : ∀ lam, HasDerivAt (fun θ => fθ lam θ * Sm lam θ) (-((Real.cos θ₀ : ℝ) / (2 * (Real.sin θ₀ : ℝ))) * ym) θ₀ := fun lam => by
    refine ((dfθ lam).fun_mul (hA lam θ₀ hm2).1).congr_deriv ?_
    rw [fθ0, Sm0, Sp0]
    linear_combination (lam : ℂ) * ky1
  have g4 : ∀ lam, HasDerivAt (fun θ => fθ lam θ * Sp lam θ) (-((Real.cos θ₀ : ℝ) / (2 * (Real.sin θ₀ : ℝ))) * yp) θ₀ := fun lam => by
    refine ((dfθ lam).fun_mul (hA lam θ₀ hm2).2).congr_deriv ?_
    rw [fθ0, Sm0, Sp0]
    linear_combination (lam : ℂ) * ky2
  have z1 : ∀ lam, rad0 M a 0 0 (fun r => fr lam r * Rm lam r) r₀ = 0 := fun lam => by rw [rad0, (g1 lam).deriv]; ring
  have z2 : ∀ lam, rad1 M a 0 0 (fun r => fr lam r * Rp lam r) r₀ = 0 := fun lam => by rw [rad1, (g2 lam).deriv, fr0, Rp0]; field_simp; ring
  have z3 : ∀ lam, angP a 0 0 (fun θ => fθ lam θ * Sm lam θ) θ₀ = 0 := fun lam => by rw [angP, (g3 lam).deriv, fθ0, Sm0]; ring
  have z4 : ∀ lam, angM a 0 0 (fun θ => fθ lam θ * Sp lam θ) θ₀ = 0 := fun lam => by rw [angM, (g4 lam).deriv, fθ0, Sp0]; ring
  refine ⟨δ, hδ, ![xm * ym / rhoC a (γ t), xp * yp, xp * ym, -(xm * yp) / rhoB a (γ t)], ?_, Ψ, fun lam => ⟨fun q hq1 hq2 => ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro h0
    have c0 : xm * ym / rhoC a (γ t) = 0 := congrFun h0 0
    have c1 : xp * yp = 0 := congrFun h0 1
    have c2 : xp * ym = 0 := congrFun h0 2
    have c3 : -(xm * yp) / rhoB a (γ t) = 0 := congrFun h0 3
    have c0' := (div_eq_zero_iff.1 c0).resolve_right L.R0
    have c3' := neg_eq_zero.1 ((div_eq_zero_iff.1 c3).resolve_right L.Q0)
    rcases hx with hx | hx <;> rcases hy with hy | hy
    · exact mul_ne_zero hx hy c0'
    · exact mul_ne_zero hx hy c3'
    · exact mul_ne_zero hx hy c2
    · exact mul_ne_zero hx hy c1
  · have hq := hbox q (Ioo_subset_Icc_self hq1) (Ioo_subset_Icc_self hq2)
    have LQ := letters hq
    obtain ⟨d1, d2⟩ := hR lam _ hq1
    obtain ⟨d3, d4⟩ := hA lam _ hq2
    have hDq : ((Del M a (q 1) : ℝ) : ℂ) ≠ 0 := LQ.D0
    have w1 : rad0 M a (lam * E) (lam * Lz) (Rm lam) (q 1) = (lam * μ₀ * q 1 + Complex.I * (lam * l₀)) * Rp lam (q 1) := by rw [rad0, d1.deriv]; ring
    have w2 : rad1 M a (lam * E) (lam * Lz) (Rp lam) (q 1) = (lam * μ₀ * q 1 - Complex.I * (lam * l₀)) * Rm lam (q 1) := by rw [rad1, d2.deriv]; field_simp; ring
    have w3 : angM a (lam * E) (lam * Lz) (Sp lam) (q 2) = -Complex.I * (lam * l₀ + lam * μ₀ * a * (Real.cos (q 2) : ℝ)) * Sm lam (q 2) := by rw [angM, d4.deriv]; ring
    have w4 : angP a (lam * E) (lam * Lz) (Sm lam) (q 2) = -Complex.I * (lam * l₀ - lam * μ₀ * a * (Real.cos (q 2) : ℝ)) * Sp lam (q 2) := by rw [angP, d3.deriv]; ring
    refine ⟨hq, ?_, ?_⟩
    · rw [hΨ lam, congrFun (hΨ lam) q, dirac_eq_iff hq d1.differentiableAt d2.differentiableAt d3.differentiableAt d4.differentiableAt, w1, w2, w3, w4, rhoB, rhoC]
      refine ⟨by ring, by ring, by ring, by ring⟩
    · rw [hΨ lam, congrFun (hΨ lam) q]
      exact holeOp_eigen hq d1.differentiableAt d2.differentiableAt d3.differentiableAt d4.differentiableAt w1 w2 w3 w4
  · funext s
    revert s
    refine all4 ?_ ?_ ?_ ?_ <;> simp only [Ψ, kerrSpinor, mode, cons_val', cons_val, cons_val_zero, cons_val_one, cons_val_fin_one, mul_zero, zero_mul, Complex.exp_zero, one_mul, ← hr0, ← hθ0, fr0, fθ0, Rm0, Rp0, Sm0, Sp0]
  · have q1 : DifferentiableAt ℝ (fun r => fr lam r * Rm lam r) (γ t 1) := (g1 lam).differentiableAt
    have q2 : DifferentiableAt ℝ (fun r => fr lam r * Rp lam r) (γ t 1) := (g2 lam).differentiableAt
    have q3 : DifferentiableAt ℝ (fun θ => fθ lam θ * Sm lam θ) (γ t 2) := (g3 lam).differentiableAt
    have q4 : DifferentiableAt ℝ (fun θ => fθ lam θ * Sp lam θ) (γ t 2) := (g4 lam).differentiableAt
    obtain ⟨dR, dQ⟩ := diff_rho a (γ t)
    refine all4 ?_ ?_ ?_ ?_
    · exact diffC_div (differentiableAt_mode q1 q3) dR L.R0
    · exact differentiableAt_mode q2 q4
    · exact differentiableAt_mode q2 q3
    · exact diffC_div (differentiableAt_mode q1 q4).fun_neg dQ L.Q0
  · rw [dirac_kerrSpinor hp (g1 lam).differentiableAt (g2 lam).differentiableAt (g3 lam).differentiableAt (g4 lam).differentiableAt, z1, z2, z3, z4]
    funext s; revert s
    refine all4 ?_ ?_ ?_ ?_ <;> simp
  · rw [holeOp_kerrSpinor hp (g1 lam).differentiableAt (g2 lam).differentiableAt (g3 lam).differentiableAt (g4 lam).differentiableAt, z1, z2, z3, z4]
    funext s; revert s
    refine all4 ?_ ?_ ?_ ?_ <;> simp

/-- **The limit to Carter's constant is about something**: every body has a family of waves that meets every condition of `constant_tends_to_carter`, and solves Dirac's equation. -/
theorem carter_limit_attained (hp : γ t ∈ kerrDomain M a) : ∃ (u : Fin 4 → ℂ) (Ψ : ℕ → Coord 4 → Fin 4 → ℂ) (l : ℕ → ℂ) (μ₀ : ℂ), u ≠ 0 ∧ μ₀ ^ 2 = ((massSq M a γ t : ℝ) : ℂ) ∧
    (∀ᶠ q in 𝓝 (γ t), ∀ n : ℕ, dirac (kerrBL M a) (kerrFrame M a) gam4 (fun q => Complex.exp (Complex.I * ((n + 1 : ℕ) : ℝ) * bodyPhase M a γ t q) • Ψ n q) q =
      (((n + 1 : ℕ) : ℝ) * μ₀) • (Complex.exp (Complex.I * ((n + 1 : ℕ) : ℝ) * bodyPhase M a γ t q) • Ψ n q)) ∧
    (∀ n, Ψ n (γ t) = u) ∧ (∀ n, holeOp M a (fun q => Complex.exp (Complex.I * ((n + 1 : ℕ) : ℝ) * bodyPhase M a γ t q) • Ψ n q) (γ t) =
      l n • (Complex.exp (Complex.I * ((n + 1 : ℕ) : ℝ) * bodyPhase M a γ t (γ t)) • Ψ n (γ t))) ∧
    Tendsto (fun n => (l n / ((n + 1 : ℕ) : ℝ)) ^ 2) atTop (𝓝 ((carter M a γ t : ℝ) : ℂ)) := by
  obtain ⟨μ₀, hμ⟩ := IsAlgClosed.exists_pow_nat_eq ((massSq M a γ t : ℝ) : ℂ) (n := 2) (by norm_num)
  obtain ⟨l₀, hl⟩ := IsAlgClosed.exists_pow_nat_eq ((carter M a γ t : ℝ) : ℂ) (n := 2) (by norm_num)
  obtain ⟨δ, hδ, u, hu, Ψ, H⟩ := short_waves hp hμ hl
  have hin : γ t 1 ∈ Ioo (γ t 1 - δ) (γ t 1 + δ) ∧ γ t 2 ∈ Ioo (γ t 2 - δ) (γ t 2 + δ) := ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  refine ⟨u, fun n => Ψ ((n + 1 : ℕ) : ℝ), fun n => ((n + 1 : ℕ) : ℝ) * l₀, μ₀, hu, hμ, ?_, fun n => (H _).2.1, fun n => ((H _).1 _ hin.1 hin.2).2.2, ?_⟩
  · have n1 : ∀ᶠ q : Coord 4 in 𝓝 (γ t), q 1 ∈ Ioo (γ t 1 - δ) (γ t 1 + δ) := (continuous_apply 1).continuousAt.eventually (Ioo_mem_nhds hin.1.1 hin.1.2)
    have n2 : ∀ᶠ q : Coord 4 in 𝓝 (γ t), q 2 ∈ Ioo (γ t 2 - δ) (γ t 2 + δ) := (continuous_apply 2).continuousAt.eventually (Ioo_mem_nhds hin.2.1 hin.2.2)
    filter_upwards [n1, n2] with q h1 h2 n
    exact ((H _).1 q h1 h2).2.1
  · refine constant_tends_to_carter hp (bodyPhase_diff M a γ t _) (fun m => bodyPhase_grad M a γ t m _) (lam := fun n => ((n + 1 : ℕ) : ℝ)) (fun n => by positivity)
      (Ψ := fun n => Ψ ((n + 1 : ℕ) : ℝ)) (fun n s => (H _).2.2.1 s) hu ?_ ?_ (fun n => ((H _).1 _ hin.1 hin.2).2.2)
    · simp only [(H _).2.1]; exact tendsto_const_nhds
    · simp only [(H _).2.2.2.2, smul_zero]; exact tendsto_const_nhds

end RH.DiracTwistor
