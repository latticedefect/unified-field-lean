import Vendor.Whole.Dec24.GravityLaw.Gowdy.Symbols

/-!
# The vacuum equations of the Gowdy metric

* `waveP`, `waveQ`: the two field equations' left sides; `conT`, `conX`: the two equations for `λ`.
* `ricci_gowdy`: the Ricci tensor of the Gowdy metric, from the definition.
* `gowdy_isVacuum_iff`: the vacuum equations over an open set of the `(τ, θ)` plane are exactly
  `P_ττ − e^(−2τ) P_θθ − e^(2P)(Q_τ² − e^(−2τ) Q_θ²) = 0`, `Q_ττ − e^(−2τ) Q_θθ + 2(P_τ Q_τ − e^(−2τ) P_θ Q_θ) = 0`,
  `λ_τ = P_τ² + e^(−2τ) P_θ² + e^(2P)(Q_τ² + e^(−2τ) Q_θ²)`, `λ_θ = 2(P_θ P_τ + e^(2P) Q_θ Q_τ)`.

On the proof path: it derives from Einstein's equations a circle of points moving in the half-plane.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.Gowdy

open RH.GravityLaw RH.GravityLaw.Calculus
open scoped BigOperators Topology Matrix
open Filter

/-! ## 1. The equations -/

/-- `P_ττ − e^(−2τ) P_θθ − e^(2P)(Q_τ² − e^(−2τ) Q_θ²)`. -/
def waveP (P Q : Coord 2 → ℝ) (r : Coord 2) : ℝ :=
  coordPartial 0 (coordPartial 0 P) r - Real.exp (-2 * r 0) * coordPartial 1 (coordPartial 1 P) r -
    Real.exp (2 * P r) * (coordPartial 0 Q r ^ 2 - Real.exp (-2 * r 0) * coordPartial 1 Q r ^ 2)

/-- `Q_ττ − e^(−2τ) Q_θθ + 2(P_τ Q_τ − e^(−2τ) P_θ Q_θ)`. -/
def waveQ (P Q : Coord 2 → ℝ) (r : Coord 2) : ℝ :=
  coordPartial 0 (coordPartial 0 Q) r - Real.exp (-2 * r 0) * coordPartial 1 (coordPartial 1 Q) r +
    2 * (coordPartial 0 P r * coordPartial 0 Q r - Real.exp (-2 * r 0) * (coordPartial 1 P r * coordPartial 1 Q r))

/-- The density `P_τ² + e^(−2τ) P_θ² + e^(2P)(Q_τ² + e^(−2τ) Q_θ²)`. -/
def density (P Q : Coord 2 → ℝ) (r : Coord 2) : ℝ :=
  coordPartial 0 P r ^ 2 + Real.exp (-2 * r 0) * coordPartial 1 P r ^ 2 +
    Real.exp (2 * P r) * (coordPartial 0 Q r ^ 2 + Real.exp (-2 * r 0) * coordPartial 1 Q r ^ 2)

/-- The flux `2(P_θ P_τ + e^(2P) Q_θ Q_τ)`. -/
def flux (P Q : Coord 2 → ℝ) (r : Coord 2) : ℝ :=
  2 * (coordPartial 1 P r * coordPartial 0 P r + Real.exp (2 * P r) * (coordPartial 1 Q r * coordPartial 0 Q r))

/-- The two field equations on `V`. -/
def FieldEquations (P Q : Coord 2 → ℝ) (V : Set (Coord 2)) : Prop :=
  ∀ r ∈ V, waveP P Q r = 0 ∧ waveQ P Q r = 0

/-- The two equations for `λ` on `V`. -/
def LambdaEquations (P Q lam : Coord 2 → ℝ) (V : Set (Coord 2)) : Prop :=
  ∀ r ∈ V, coordPartial 0 lam r = density P Q r ∧ coordPartial 1 lam r = flux P Q r

/-! ## 2. The Ricci tensor -/

/-- The field equations' left sides in the jet. -/
def wP (j : Jet) : ℝ := j.P00 - j.S ^ 2 * j.P11 - j.E ^ 2 * (j.Q0 ^ 2 - j.S ^ 2 * j.Q1 ^ 2)
@[inherit_doc wP]
def wQ (j : Jet) : ℝ := j.Q00 - j.S ^ 2 * j.Q11 + 2 * (j.P0 * j.Q0 - j.S ^ 2 * (j.P1 * j.Q1))

theorem exp_two (x : ℝ) : Real.exp (2 * x) = Real.exp x ^ 2 := by rw [← Real.exp_nat_mul]; norm_num

theorem exp_neg_two (x : ℝ) : Real.exp (-2 * x) = Real.exp (-x) ^ 2 := by
  rw [← Real.exp_nat_mul]; congr 1; push_cast; ring

theorem wP_jt (P Q lam : Coord 2 → ℝ) (p : Coord 4) : wP (jt P Q lam p) = waveP P Q (base p) := by
  have h : base p 0 = p 0 := rfl
  simp only [wP, waveP, jt, exp_two, exp_neg_two, h]

theorem wQ_jt (P Q lam : Coord 2 → ℝ) (p : Coord 4) : wQ (jt P Q lam p) = waveQ P Q (base p) := by
  have h : base p 0 = p 0 := rfl
  simp only [wQ, waveQ, jt, exp_neg_two, h]

/-- The Ricci tensor in the jet. -/
def ric (j : Jet) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![(2 * j.L0 + j.L00 - j.S ^ 2 * j.L11) / 4 - (j.P0 ^ 2 + j.E ^ 2 * j.Q0 ^ 2) / 2,
      (j.L1 - 2 * (j.P1 * j.P0 + j.E ^ 2 * (j.Q1 * j.Q0))) / 4, 0, 0;
    (j.L1 - 2 * (j.P1 * j.P0 + j.E ^ 2 * (j.Q1 * j.Q0))) / 4,
      (j.L11 - j.S⁻¹ ^ 2 * j.L00) / 4 - (j.P1 ^ 2 + j.E ^ 2 * j.Q1 ^ 2) / 2, 0, 0;
    0, 0, j.E * j.S⁻¹ * j.W⁻¹ / 2 * wP j, j.E * j.S⁻¹ * j.W⁻¹ / 2 * (j.Q * wP j + wQ j);
    0, 0, j.E * j.S⁻¹ * j.W⁻¹ / 2 * (j.Q * wP j + wQ j),
      j.S⁻¹ * j.W⁻¹ / 2 * ((j.E * j.Q ^ 2 - j.E⁻¹) * wP j + 2 * j.E * j.Q * wQ j)]

set_option maxHeartbeats 4000000 in
/-- The polynomial identity behind `ricci_gowdy`. -/
theorem ric_algebra {t : Jet} (hE : t.E ≠ 0) (hS : t.S ≠ 0) (hW : t.W ≠ 0) (k j : Fin 4) :
    (∑ l, ((![gamT t l j k, gamX t l j k, 0, 0] : Fin 4 → ℝ) l - (![gamT t l l k, gamX t l l k, 0, 0] : Fin 4 → ℝ) j +
      ∑ m, (gam t m j k * gam t l l m - gam t m l k * gam t l j m))) = ric t k j := by
  fin_cases k <;> fin_cases j <;>
    simp [gam, gamT, gamX, ric, wP, wQ, Fin.sum_univ_four] <;> field_simp <;> ring

/-- **The Ricci tensor of the Gowdy metric**, at a point where `P`, `Q`, `λ` are C². -/
theorem ricci_gowdy {P Q lam : Coord 2 → ℝ} {p : Coord 4} (hP : ContDiffAt ℝ 2 P (base p))
    (hQ : ContDiffAt ℝ 2 Q (base p)) (hL : ContDiffAt ℝ 2 lam (base p)) (k j : Fin 4) :
    ricci (gowdy P Q lam) k j p = ric (jt P Q lam p) k j := by
  have hb := continuous_base.continuousAt (x := p)
  have hG : ∀ l i j, christoffel (gowdy P Q lam) l i j =ᶠ[𝓝 p] fun q => gam (jt P Q lam q) l i j := by
    intro l i j
    filter_upwards [hb.eventually (eventually_differentiableAt hP), hb.eventually (eventually_differentiableAt hQ),
      hb.eventually (eventually_differentiableAt hL)] with q h1 h2 h3
    exact christoffel_gowdy h1 h2 h3 l i j
  rw [ricci_of_eventuallyEq (G := fun l i j q => gam (jt P Q lam q) l i j) hG]
  simp only [(hasPD_gam hP hQ hL _ _ _).part]
  exact ric_algebra (jt_E_ne _ _ _ _) (jt_S_ne _ _ _ _) (jt_W_ne _ _ _ _) k j

/-! ## 3. The vacuum equations -/

section Vacuum

variable {P Q lam : Coord 2 → ℝ} {V : Set (Coord 2)}

theorem coordPartial_exp_tau (i : Fin 2) (r : Coord 2) :
    coordPartial i (fun q : Coord 2 => Real.exp (-2 * q 0)) r = if i = 0 then -2 * Real.exp (-2 * r 0) else 0 := by
  rw [coordPartial_coord_fun (fun t => Real.exp (-2 * t)) i 0 r]
  have h : HasDerivAt (fun t : ℝ => Real.exp (-2 * t)) (-2 * Real.exp (-2 * r 0)) (r 0) := by
    simpa [mul_comm] using ((hasDerivAt_id' (r 0)).const_mul (-2)).exp
  rw [h.deriv]

/-- The partial derivatives of the density. -/
theorem coordPartial_density {r : Coord 2} (hP : ContDiffAt ℝ 2 P r) (hQ : ContDiffAt ℝ 2 Q r) (i : Fin 2) :
    coordPartial i (density P Q) r =
      2 * coordPartial 0 P r * coordPartial i (coordPartial 0 P) r +
      ((if i = 0 then -2 * Real.exp (-2 * r 0) else 0) * coordPartial 1 P r ^ 2 +
        Real.exp (-2 * r 0) * (2 * coordPartial 1 P r * coordPartial i (coordPartial 1 P) r)) +
      (Real.exp (2 * P r) * (2 * coordPartial i P r) *
          (coordPartial 0 Q r ^ 2 + Real.exp (-2 * r 0) * coordPartial 1 Q r ^ 2) +
        Real.exp (2 * P r) * (2 * coordPartial 0 Q r * coordPartial i (coordPartial 0 Q) r +
          ((if i = 0 then -2 * Real.exp (-2 * r 0) else 0) * coordPartial 1 Q r ^ 2 +
            Real.exp (-2 * r 0) * (2 * coordPartial 1 Q r * coordPartial i (coordPartial 1 Q) r)))) := by
  have dP : DifferentiableAt ℝ P r := hP.differentiableAt (by norm_num)
  have p0 := differentiableAt_coordPartial hP 0
  have p1 := differentiableAt_coordPartial hP 1
  have q0 := differentiableAt_coordPartial hQ 0
  have q1 := differentiableAt_coordPartial hQ 1
  have dt : DifferentiableAt ℝ (fun q : Coord 2 => Real.exp (-2 * q 0)) r := by fun_prop
  have dE : DifferentiableAt ℝ (fun q => Real.exp (2 * P q)) r := (dP.const_mul 2).exp
  have a1 := p0.fun_pow 2
  have a2 := dt.fun_mul (p1.fun_pow 2)
  have b1 := q0.fun_pow 2
  have b2 := dt.fun_mul (q1.fun_pow 2)
  unfold density
  rw [coordPartial_add (a1.fun_add a2) (dE.fun_mul (b1.fun_add b2)), coordPartial_add a1 a2,
    coordPartial_mul dt (p1.fun_pow 2), coordPartial_mul dE (b1.fun_add b2), coordPartial_add b1 b2,
    coordPartial_mul dt (q1.fun_pow 2), coordPartial_pow p0, coordPartial_pow p1, coordPartial_pow q0,
    coordPartial_pow q1, coordPartial_exp (dP.const_mul 2), coordPartial_const_mul, coordPartial_exp_tau]
  norm_num

/-- The partial derivatives of the flux. -/
theorem coordPartial_flux {r : Coord 2} (hP : ContDiffAt ℝ 2 P r) (hQ : ContDiffAt ℝ 2 Q r) (i : Fin 2) :
    coordPartial i (flux P Q) r =
      2 * (coordPartial i (coordPartial 1 P) r * coordPartial 0 P r +
          coordPartial 1 P r * coordPartial i (coordPartial 0 P) r +
        (Real.exp (2 * P r) * (2 * coordPartial i P r) * (coordPartial 1 Q r * coordPartial 0 Q r) +
          Real.exp (2 * P r) * (coordPartial i (coordPartial 1 Q) r * coordPartial 0 Q r +
            coordPartial 1 Q r * coordPartial i (coordPartial 0 Q) r))) := by
  have dP : DifferentiableAt ℝ P r := hP.differentiableAt (by norm_num)
  have p0 := differentiableAt_coordPartial hP 0
  have p1 := differentiableAt_coordPartial hP 1
  have q0 := differentiableAt_coordPartial hQ 0
  have q1 := differentiableAt_coordPartial hQ 1
  have dE : DifferentiableAt ℝ (fun q => Real.exp (2 * P q)) r := (dP.const_mul 2).exp
  unfold flux
  rw [coordPartial_const_mul, coordPartial_add (p1.fun_mul p0) (dE.fun_mul (q1.fun_mul q0)), coordPartial_mul p1 p0,
    coordPartial_mul dE (q1.fun_mul q0), coordPartial_mul q1 q0, coordPartial_exp (dP.const_mul 2),
    coordPartial_const_mul]

/-- The field equations and the equations for `λ` give the wave equation of `λ`. -/
theorem lambda_wave (hV : IsOpen V) {r : Coord 2} (hr : r ∈ V) (hP : ContDiffAt ℝ 2 P r) (hQ : ContDiffAt ℝ 2 Q r)
    (hF : waveP P Q r = 0 ∧ waveQ P Q r = 0) (hL : LambdaEquations P Q lam V) :
    coordPartial 0 (coordPartial 0 lam) r - Real.exp (-2 * r 0) * coordPartial 1 (coordPartial 1 lam) r =
      -2 * Real.exp (-2 * r 0) * (coordPartial 1 P r ^ 2 + Real.exp (2 * P r) * coordPartial 1 Q r ^ 2) := by
  obtain ⟨h1, h2⟩ := hF
  rw [coordPartial_congr_of_isOpen hV (fun q hq => (hL q hq).1) hr 0,
    coordPartial_congr_of_isOpen hV (fun q hq => (hL q hq).2) hr 1,
    coordPartial_density hP hQ, coordPartial_flux hP hQ, coordPartial_comm hP 1 0, coordPartial_comm hQ 1 0]
  simp only [waveP, waveQ, if_true] at h1 h2 ⊢
  linear_combination 2 * coordPartial 0 P r * h1 + 2 * Real.exp (2 * P r) * coordPartial 0 Q r * h2

/-- **The vacuum equations of the Gowdy metric.** For an open set `V` of the `(τ, θ)` plane on which `P`, `Q`, `λ` are C²,
the Gowdy metric over `V` solves Einstein's vacuum equations exactly when the two field equations and the two equations
for `λ` hold on `V`. -/
theorem gowdy_isVacuum_iff (hV : IsOpen V) (hP : ∀ r ∈ V, ContDiffAt ℝ 2 P r) (hQ : ∀ r ∈ V, ContDiffAt ℝ 2 Q r)
    (hL : ∀ r ∈ V, ContDiffAt ℝ 2 lam r) :
    IsVacuum (gowdy P Q lam) (base ⁻¹' V) ↔ FieldEquations P Q V ∧ LambdaEquations P Q lam V := by
  have key : ∀ p : Coord 4, base p ∈ V → ∀ k j, ricci (gowdy P Q lam) k j p = ric (jt P Q lam p) k j :=
    fun p hp => ricci_gowdy (hP _ hp) (hQ _ hp) (hL _ hp)
  constructor
  · intro h
    have h' : ∀ r ∈ V, ∃ p : Coord 4, base p = r ∧ p 0 = r 0 ∧ ∀ k j, ric (jt P Q lam p) k j = 0 := by
      intro r hr
      have e : base ![r 0, r 1, 0, 0] = r := by ext i; fin_cases i <;> rfl
      exact ⟨![r 0, r 1, 0, 0], e, rfl, fun k j => by
        rw [← key _ (by rw [e]; exact hr)]; exact h _ (by show base _ ∈ V; rw [e]; exact hr) k j⟩
    refine ⟨fun r hr => ?_, fun r hr => ?_⟩ <;> obtain ⟨p, rfl, -, hp⟩ := h' r hr <;>
      have hE := jt_E_ne P Q lam p <;> have hS := jt_S_ne P Q lam p <;> have hW := jt_W_ne P Q lam p
    · have h22 : (jt P Q lam p).E * (jt P Q lam p).S⁻¹ * (jt P Q lam p).W⁻¹ / 2 * wP (jt P Q lam p) = 0 := hp 2 2
      have h23 : (jt P Q lam p).E * (jt P Q lam p).S⁻¹ * (jt P Q lam p).W⁻¹ / 2 *
        ((jt P Q lam p).Q * wP (jt P Q lam p) + wQ (jt P Q lam p)) = 0 := hp 2 3
      have hc : (jt P Q lam p).E * (jt P Q lam p).S⁻¹ * (jt P Q lam p).W⁻¹ / 2 ≠ 0 := by positivity
      have e1 := (mul_eq_zero.1 h22).resolve_left hc
      have e2 := (mul_eq_zero.1 h23).resolve_left hc
      rw [e1, mul_zero, zero_add] at e2
      exact ⟨by rw [← wP_jt P Q lam]; exact e1, by rw [← wQ_jt P Q lam]; exact e2⟩
    · have h00 : (2 * (jt P Q lam p).L0 + (jt P Q lam p).L00 - (jt P Q lam p).S ^ 2 * (jt P Q lam p).L11) / 4 -
        ((jt P Q lam p).P0 ^ 2 + (jt P Q lam p).E ^ 2 * (jt P Q lam p).Q0 ^ 2) / 2 = 0 := hp 0 0
      have h01 : ((jt P Q lam p).L1 - 2 * ((jt P Q lam p).P1 * (jt P Q lam p).P0 +
        (jt P Q lam p).E ^ 2 * ((jt P Q lam p).Q1 * (jt P Q lam p).Q0))) / 4 = 0 := hp 0 1
      have h11 : ((jt P Q lam p).L11 - (jt P Q lam p).S⁻¹ ^ 2 * (jt P Q lam p).L00) / 4 -
        ((jt P Q lam p).P1 ^ 2 + (jt P Q lam p).E ^ 2 * (jt P Q lam p).Q1 ^ 2) / 2 = 0 := hp 1 1
      have h0 : base p 0 = p 0 := rfl
      have hs : (jt P Q lam p).S ^ 2 * (jt P Q lam p).S⁻¹ ^ 2 = 1 := by field_simp
      constructor
      · have : (jt P Q lam p).L0 = (jt P Q lam p).P0 ^ 2 + (jt P Q lam p).S ^ 2 * (jt P Q lam p).P1 ^ 2 +
            (jt P Q lam p).E ^ 2 * ((jt P Q lam p).Q0 ^ 2 + (jt P Q lam p).S ^ 2 * (jt P Q lam p).Q1 ^ 2) := by
          linear_combination 2 * h00 + 2 * (jt P Q lam p).S ^ 2 * h11 + (jt P Q lam p).L00 / 2 * hs
        simpa only [density, jt, exp_two, exp_neg_two, h0] using this
      · have : (jt P Q lam p).L1 = 2 * ((jt P Q lam p).P1 * (jt P Q lam p).P0 +
            (jt P Q lam p).E ^ 2 * ((jt P Q lam p).Q1 * (jt P Q lam p).Q0)) := by linear_combination 4 * h01
        simpa only [flux, jt, exp_two] using this
  · rintro ⟨hF, hLam⟩ p hp k j
    have hp' : base p ∈ V := hp
    rw [key p hp']
    have hS := jt_S_ne P Q lam p
    have e1 : wP (jt P Q lam p) = 0 := by rw [wP_jt]; exact (hF _ hp').1
    have e2 : wQ (jt P Q lam p) = 0 := by rw [wQ_jt]; exact (hF _ hp').2
    have h0 : base p 0 = p 0 := rfl
    have e3 : (jt P Q lam p).L0 = (jt P Q lam p).P0 ^ 2 + (jt P Q lam p).S ^ 2 * (jt P Q lam p).P1 ^ 2 +
        (jt P Q lam p).E ^ 2 * ((jt P Q lam p).Q0 ^ 2 + (jt P Q lam p).S ^ 2 * (jt P Q lam p).Q1 ^ 2) := by
      have := (hLam _ hp').1
      simpa only [density, jt, exp_two, exp_neg_two, h0] using this
    have e4 : (jt P Q lam p).L1 = 2 * ((jt P Q lam p).P1 * (jt P Q lam p).P0 +
        (jt P Q lam p).E ^ 2 * ((jt P Q lam p).Q1 * (jt P Q lam p).Q0)) := by
      have := (hLam _ hp').2
      simpa only [flux, jt, exp_two] using this
    have e5 : (jt P Q lam p).L00 - (jt P Q lam p).S ^ 2 * (jt P Q lam p).L11 = -2 * (jt P Q lam p).S ^ 2 *
        ((jt P Q lam p).P1 ^ 2 + (jt P Q lam p).E ^ 2 * (jt P Q lam p).Q1 ^ 2) := by
      have := lambda_wave hV hp' (hP _ hp') (hQ _ hp') (hF _ hp') hLam
      simpa only [jt, exp_two, exp_neg_two, h0] using this
    have hs : (jt P Q lam p).S ^ 2 * (jt P Q lam p).S⁻¹ ^ 2 = 1 := by field_simp
    generalize jt P Q lam p = t at *
    fin_cases k <;> fin_cases j <;> simp [ric, e1, e2]
    · linear_combination e3 / 2 + e5 / 4
    · linear_combination e4
    · linear_combination e4
    · linear_combination (-(t.S⁻¹ ^ 2) / 4) * e5 + (-(t.L11) / 4 + (t.P1 ^ 2 + t.E ^ 2 * t.Q1 ^ 2) / 2) * hs

end Vacuum

end RH.GravityLaw.Gowdy
