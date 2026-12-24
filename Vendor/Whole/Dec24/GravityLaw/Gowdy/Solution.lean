import Vendor.Whole.Dec24.GravityLaw.Gowdy.Ricci
import Vendor.Whole.Dec24.GravityLaw.Gowdy.Velocity

/-!
# The asymptotic velocity of a Gowdy space-time

* `IsGowdySolution P Q T0 ℓ`: `P`, `Q` are C³ on `{τ > T0}`, periodic in `θ` with period `ℓ`, and solve the two field
  equations.
* `cone_asymptotic_velocity`, `asymptotic_velocity`: at every `θ₀` the velocity `(P_τ, e^P Q_τ)` has a limit `(v, 0)`, and
  every term of the field equations that carries `e^(−2τ)` and a `θ`-derivative tends to `0`.
* `lambda_asymptotic`: the vacuum equations give `λ_τ → v²`.
* `vacuum_asymptotic_velocity`: the same for a metric that solves Einstein's vacuum equations.

On the proof path: as `τ → ∞` each point of space moves on its own in the half-plane; this is the statement that the
billiard of one point describes many points.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.Gowdy

open RH.GravityLaw RH.GravityLaw.Calculus
open scoped BigOperators Topology
open Filter Set

/-- The half-plane `{τ > T0}` of the `(τ, θ)` plane. -/
def late (T0 : ℝ) : Set (Coord 2) := {r | T0 < r 0}

theorem isOpen_late (T0 : ℝ) : IsOpen (late T0) := isOpen_lt continuous_const (continuous_apply 0)

/-- A solution of the two Gowdy field equations on `{τ > T0}`, C³ and periodic in `θ`. -/
structure IsGowdySolution (P Q : Coord 2 → ℝ) (T0 ℓ : ℝ) : Prop where
  pos : 0 < ℓ
  smP : ∀ r ∈ late T0, ContDiffAt ℝ 3 P r
  smQ : ∀ r ∈ late T0, ContDiffAt ℝ 3 Q r
  perP : ∀ t x, T0 < t → P (pt t (x + ℓ)) = P (pt t x)
  perQ : ∀ t x, T0 < t → Q (pt t (x + ℓ)) = Q (pt t x)
  eqs : FieldEquations P Q (late T0)

/-- The second component `e^P Dp Q` of the null velocity. -/
def velp (P Q : Coord 2 → ℝ) (r : Coord 2) : ℝ := Real.exp (P r) * Dp Q r
/-- The second component `e^P Dm Q` of the null velocity. -/
def velm (P Q : Coord 2 → ℝ) (r : Coord 2) : ℝ := Real.exp (P r) * Dm Q r

variable {P Q : Coord 2 → ℝ} {T0 ℓ : ℝ}

/-- **The null velocities of a Gowdy solution satisfy the first-order system.** -/
theorem IsGowdySolution.nullSys (h : IsGowdySolution P Q T0 ℓ) :
    NullSys T0 ℓ (Dp P) (velp P Q) (Dm P) (velm P Q) := by
  have t3 : (3 : WithTop ℕ∞) ≠ 0 := by norm_num
  have h23 : (2 : WithTop ℕ∞) + 1 ≤ 3 := by norm_num
  have l23 : (2 : WithTop ℕ∞) ≤ 3 := by norm_num
  have dP : ∀ r : Coord 2, T0 < r 0 → DifferentiableAt ℝ P r := fun r hr => (h.smP r hr).differentiableAt t3
  have dQ : ∀ r : Coord 2, T0 < r 0 → DifferentiableAt ℝ Q r := fun r hr => (h.smQ r hr).differentiableAt t3
  have pP : ∀ r : Coord 2, T0 < r 0 → ContDiffAt ℝ 2 P r := fun r hr => (h.smP r hr).of_le l23
  have pQ : ∀ r : Coord 2, T0 < r 0 → ContDiffAt ℝ 2 Q r := fun r hr => (h.smQ r hr).of_le l23
  have dpQ : ∀ r : Coord 2, T0 < r 0 → ContDiffAt ℝ 2 (Dp Q) r := fun r hr => contDiffAt_Dp (h.smQ r hr) h23
  have dmQ : ∀ r : Coord 2, T0 < r 0 → ContDiffAt ℝ 2 (Dm Q) r := fun r hr => contDiffAt_Dm (h.smQ r hr) h23
  refine
    { pos := h.pos
      sa1 := fun r hr => contDiffAt_Dp (h.smP r hr) h23
      sa2 := fun r hr => (pP r hr).exp.mul (dpQ r hr)
      sb1 := fun r hr => contDiffAt_Dm (h.smP r hr) h23
      sb2 := fun r hr => (pP r hr).exp.mul (dmQ r hr)
      pa1 := periodic_Dp dP h.perP
      pa2 := fun t x ht => by simp only [velp, h.perP t x ht, periodic_Dp dQ h.perQ t x ht]
      pb1 := periodic_Dm dP h.perP
      pb2 := fun t x ht => by simp only [velm, h.perP t x ht, periodic_Dm dQ h.perQ t x ht]
      ea1 := fun r hr => ?_
      ea2 := fun r hr => ?_
      eb1 := fun r hr => ?_
      eb2 := fun r hr => ?_ }
  all_goals
    have e1 := (h.eqs r hr).1
    have e2 := (h.eqs r hr).2
    simp only [waveP, waveQ, exp_two, exp_neg_two] at e1 e2
  · rw [Dm_Dp (pP r hr)]
    simp only [velp, velm, Dp, Dm]
    linear_combination e1
  · have hh : Dm (velp P Q) r = Real.exp (P r) * Dm P r * Dp Q r + Real.exp (P r) * Dm (Dp Q) r := by
      unfold velp
      rw [Dm_mul (dP r hr).exp ((dpQ r hr).differentiableAt two_ne), Dm_exp (dP r hr)]
    rw [hh, Dm_Dp (pQ r hr)]
    simp only [velp, velm, Dp, Dm]
    linear_combination Real.exp (P r) * e2
  · rw [Dp_Dm (pP r hr)]
    simp only [velp, velm, Dp, Dm]
    linear_combination e1
  · have hh : Dp (velm P Q) r = Real.exp (P r) * Dp P r * Dm Q r + Real.exp (P r) * Dp (Dm Q) r := by
      unfold velm
      rw [Dp_mul (dP r hr).exp ((dmQ r hr).differentiableAt two_ne), Dp_exp (dP r hr)]
    rw [hh, Dp_Dm (pQ r hr)]
    simp only [velp, velm, Dp, Dm]
    linear_combination Real.exp (P r) * e2

/-- `Dp Dp F + Dm Dm F = 2 (F_ττ + e^(−2τ) F_θθ)`. -/
theorem Dp_Dp_add {F : Coord 2 → ℝ} {r : Coord 2} (hF : ContDiffAt ℝ 2 F r) :
    Dp (Dp F) r + Dm (Dm F) r = 2 * (coordPartial 0 (coordPartial 0 F) r +
      Real.exp (-r 0) ^ 2 * coordPartial 1 (coordPartial 1 F) r) := by
  have h0 := differentiableAt_coordPartial hF 0
  have h1 := differentiableAt_coordPartial hF 1
  have he : DifferentiableAt ℝ (fun q : Coord 2 => Real.exp (-q 0)) r :=
    (contDiffAt_exp_neg (m := 1)).differentiableAt (by norm_num)
  have kp : ∀ i, coordPartial i (Dp F) r = coordPartial i (coordPartial 0 F) r +
      ((if i = 0 then -Real.exp (-r 0) else 0) * coordPartial 1 F r +
        Real.exp (-r 0) * coordPartial i (coordPartial 1 F) r) := fun i => by
    unfold Dp
    rw [coordPartial_add h0 (he.fun_mul h1), coordPartial_mul he h1, coordPartial_exp_neg]
  have km : ∀ i, coordPartial i (Dm F) r = coordPartial i (coordPartial 0 F) r -
      ((if i = 0 then -Real.exp (-r 0) else 0) * coordPartial 1 F r +
        Real.exp (-r 0) * coordPartial i (coordPartial 1 F) r) := fun i => by
    unfold Dm
    rw [coordPartial_sub h0 (he.fun_mul h1), coordPartial_mul he h1, coordPartial_exp_neg]
  have e1 : Dp (Dp F) r = coordPartial 0 (Dp F) r + Real.exp (-r 0) * coordPartial 1 (Dp F) r := rfl
  have e2 : Dm (Dm F) r = coordPartial 0 (Dm F) r - Real.exp (-r 0) * coordPartial 1 (Dm F) r := rfl
  rw [e1, e2, kp, kp, km, km]
  simp
  ring

/-- The limits at one point of the circle: velocity `(v, 0)`, and every other term of the field equations tends to `0`.
`l` is a filter on the `(τ, θ)` plane. -/
structure FreeLimit (P Q : Coord 2 → ℝ) (v : ℝ) (l : Filter (Coord 2)) : Prop where
  velP : Tendsto (coordPartial 0 P) l (𝓝 v)
  velQ : Tendsto (fun r => Real.exp (P r) * coordPartial 0 Q r) l (𝓝 0)
  gradP : Tendsto (fun r => Real.exp (-r 0) * coordPartial 1 P r) l (𝓝 0)
  gradQ : Tendsto (fun r => Real.exp (P r) * (Real.exp (-r 0) * coordPartial 1 Q r)) l (𝓝 0)
  accP : Tendsto (coordPartial 0 (coordPartial 0 P)) l (𝓝 0)
  accQ : Tendsto (fun r => Real.exp (P r) * coordPartial 0 (coordPartial 0 Q) r) l (𝓝 0)
  lapP : Tendsto (fun r => Real.exp (-2 * r 0) * coordPartial 1 (coordPartial 1 P) r) l (𝓝 0)
  lapQ : Tendsto (fun r => Real.exp (P r) * (Real.exp (-2 * r 0) * coordPartial 1 (coordPartial 1 Q) r)) l (𝓝 0)

theorem FreeLimit.mono {v : ℝ} {l l' : Filter (Coord 2)} (h : FreeLimit P Q v l) (hl : l' ≤ l) : FreeLimit P Q v l' :=
  ⟨h.velP.mono_left hl, h.velQ.mono_left hl, h.gradP.mono_left hl, h.gradQ.mono_left hl, h.accP.mono_left hl,
    h.accQ.mono_left hl, h.lapP.mono_left hl, h.lapQ.mono_left hl⟩

/-- **The decoupling of the points, uniformly on the shrinking interval.** For a C³ solution of the Gowdy field equations
periodic in `θ`, and every `θ₀`, there is a `v` such that along `τ → ∞`, `|θ − θ₀| ≤ e^(−τ)`: `P_τ → v`, `e^P Q_τ → 0`, and
`e^(−τ) P_θ`, `e^(P−τ) Q_θ`, `P_ττ`, `e^P Q_ττ`, `e^(−2τ) P_θθ`, `e^(P−2τ) Q_θθ` all tend to `0`. -/
theorem cone_asymptotic_velocity (h : IsGowdySolution P Q T0 ℓ) (θ : ℝ) : ∃ v, FreeLimit P Q v (coneF θ) := by
  have hs := h.nullSys
  obtain ⟨v, A1, A2, B1, B2⟩ := cone_velocity hs θ
  obtain ⟨C1, C2, D1, D2⟩ := cone_transverse hs A1 A2 B1 B2
  have ev := eventually_gt_coneF θ T0
  have t3 : (3 : WithTop ℕ∞) ≠ 0 := by norm_num
  have h23 : (2 : WithTop ℕ∞) + 1 ≤ 3 := by norm_num
  have l23 : (2 : WithTop ℕ∞) ≤ 3 := by norm_num
  have vP : Tendsto (coordPartial 0 P) (coneF θ) (𝓝 v) := by
    have := (A1.add B1).div_const 2
    rw [add_self_div_two] at this
    exact this.congr fun r => coordPartial_zero_eq.symm
  have vQ : Tendsto (fun r => Real.exp (P r) * coordPartial 0 Q r) (coneF θ) (𝓝 0) := by
    have := (A2.add B2).div_const 2
    rw [add_zero, zero_div] at this
    exact this.congr fun r => by simp only [velp, velm, Dp, Dm]; ring
  have gP : Tendsto (fun r => Real.exp (-r 0) * coordPartial 1 P r) (coneF θ) (𝓝 0) := by
    have := (A1.sub B1).div_const 2
    rw [sub_self, zero_div] at this
    exact this.congr fun r => by simp only [Dp, Dm]; ring
  have gQ : Tendsto (fun r => Real.exp (P r) * (Real.exp (-r 0) * coordPartial 1 Q r)) (coneF θ) (𝓝 0) := by
    have := (A2.sub B2).div_const 2
    rw [sub_self, zero_div] at this
    exact this.congr fun r => by simp only [velp, velm, Dp, Dm]; ring
  -- `P_ττ ± e^(−2τ) P_θθ`
  have mP : Tendsto (fun r => coordPartial 0 (coordPartial 0 P) r -
      Real.exp (-2 * r 0) * coordPartial 1 (coordPartial 1 P) r) (coneF θ) (𝓝 0) := by
    have := A2.mul B2
    rw [mul_zero] at this
    refine this.congr' (ev.mono fun r hr => ?_)
    have e1 := (h.eqs r hr).1
    simp only [waveP, exp_two, exp_neg_two] at e1
    simp only [velp, velm, Dp, Dm, exp_neg_two]
    linear_combination -e1
  have sP : Tendsto (fun r => coordPartial 0 (coordPartial 0 P) r +
      Real.exp (-2 * r 0) * coordPartial 1 (coordPartial 1 P) r) (coneF θ) (𝓝 0) := by
    have := (C1.add D1).div_const 2
    rw [add_zero, zero_div] at this
    refine this.congr' (ev.mono fun r hr => ?_)
    simp only [Dp_Dp_add ((h.smP r hr).of_le l23), exp_neg_two]; ring
  -- `e^P (Q_ττ ± e^(−2τ) Q_θθ)`
  have mQ : Tendsto (fun r => Real.exp (P r) * (coordPartial 0 (coordPartial 0 Q) r -
      Real.exp (-2 * r 0) * coordPartial 1 (coordPartial 1 Q) r)) (coneF θ) (𝓝 0) := by
    have := ((vP.mul vQ).sub (gP.mul gQ)).const_mul (-2)
    simp only [mul_zero, sub_zero] at this
    refine this.congr' (ev.mono fun r hr => ?_)
    have e1 := (h.eqs r hr).2
    simp only [waveQ, exp_neg_two] at e1
    simp only [exp_neg_two]
    linear_combination (-Real.exp (P r)) * e1
  have sQ : Tendsto (fun r => Real.exp (P r) * (coordPartial 0 (coordPartial 0 Q) r +
      Real.exp (-2 * r 0) * coordPartial 1 (coordPartial 1 Q) r)) (coneF θ) (𝓝 0) := by
    have := (((C2.sub (A1.mul A2)).add (D2.sub (B1.mul B2)))).div_const 2
    simp only [mul_zero, sub_zero, add_zero, zero_div] at this
    refine this.congr' (ev.mono fun r hr => ?_)
    have dP := (h.smP r hr).differentiableAt t3
    have d1 : DifferentiableAt ℝ (Dp Q) r := (contDiffAt_Dp (m := 2) (h.smQ r hr) h23).differentiableAt two_ne
    have d2 : DifferentiableAt ℝ (Dm Q) r := (contDiffAt_Dm (m := 2) (h.smQ r hr) h23).differentiableAt two_ne
    have e1 : Dp (velp P Q) r = Real.exp (P r) * Dp P r * Dp Q r + Real.exp (P r) * Dp (Dp Q) r := by
      unfold velp; rw [Dp_mul dP.exp d1, Dp_exp dP]
    have e2 : Dm (velm P Q) r = Real.exp (P r) * Dm P r * Dm Q r + Real.exp (P r) * Dm (Dm Q) r := by
      unfold velm; rw [Dm_mul dP.exp d2, Dm_exp dP]
    have e3 := Dp_Dp_add ((h.smQ r hr).of_le l23)
    simp only [e1, e2, exp_neg_two]
    simp only [velp, velm]
    linear_combination Real.exp (P r) / 2 * e3
  refine ⟨v, vP, vQ, gP, gQ, ?_, ?_, ?_, ?_⟩
  · have := (sP.add mP).div_const 2
    rw [add_zero, zero_div] at this
    exact this.congr fun r => by ring
  · have := (sQ.add mQ).div_const 2
    rw [add_zero, zero_div] at this
    exact this.congr fun r => by ring
  · have := (sP.sub mP).div_const 2
    rw [sub_zero, zero_div] at this
    exact this.congr fun r => by ring
  · have := (sQ.sub mQ).div_const 2
    rw [sub_zero, zero_div] at this
    exact this.congr fun r => by ring

/-- **The asymptotic velocity.** For a C³ solution of the Gowdy field equations periodic in `θ`, at every `θ₀` there is a
`v` such that, as `τ → ∞` with `θ = θ₀` fixed, the velocity `(P_τ, e^P Q_τ)` in the half-plane tends to `(v, 0)`, its speed
squared `P_τ² + e^(2P) Q_τ²` to `v²`, and `e^(−2τ) P_θ²`, `e^(2P−2τ) Q_θ²`, `e^(−2τ) P_θθ`, `e^(P−2τ) Q_θθ`, `P_ττ`, `e^P Q_ττ`
to `0`. -/
theorem asymptotic_velocity (h : IsGowdySolution P Q T0 ℓ) (θ : ℝ) :
    ∃ v,
      Tendsto (fun t => coordPartial 0 P (pt t θ)) atTop (𝓝 v) ∧
      Tendsto (fun t => Real.exp (P (pt t θ)) * coordPartial 0 Q (pt t θ)) atTop (𝓝 0) ∧
      Tendsto (fun t => coordPartial 0 P (pt t θ) ^ 2 + Real.exp (2 * P (pt t θ)) * coordPartial 0 Q (pt t θ) ^ 2)
        atTop (𝓝 (v ^ 2)) ∧
      Tendsto (fun t => Real.exp (-2 * t) * coordPartial 1 P (pt t θ) ^ 2) atTop (𝓝 0) ∧
      Tendsto (fun t => Real.exp (2 * P (pt t θ)) * (Real.exp (-2 * t) * coordPartial 1 Q (pt t θ) ^ 2)) atTop (𝓝 0) ∧
      Tendsto (fun t => Real.exp (-2 * t) * coordPartial 1 (coordPartial 1 P) (pt t θ)) atTop (𝓝 0) ∧
      Tendsto (fun t => Real.exp (P (pt t θ)) * (Real.exp (-2 * t) * coordPartial 1 (coordPartial 1 Q) (pt t θ)))
        atTop (𝓝 0) ∧
      Tendsto (fun t => coordPartial 0 (coordPartial 0 P) (pt t θ)) atTop (𝓝 0) ∧
      Tendsto (fun t => Real.exp (P (pt t θ)) * coordPartial 0 (coordPartial 0 Q) (pt t θ)) atTop (𝓝 0) := by
  obtain ⟨v, hv⟩ := cone_asymptotic_velocity h θ
  have c := tendsto_center θ
  have f1 := hv.velP.comp c
  have f2 := hv.velQ.comp c
  have f3 := hv.gradP.comp c
  have f4 := hv.gradQ.comp c
  refine ⟨v, f1, f2, ?_, ?_, ?_, hv.lapP.comp c, hv.lapQ.comp c, hv.accP.comp c, hv.accQ.comp c⟩
  · have := (f1.pow 2).add (f2.pow 2)
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero] at this
    exact this.congr fun t => by simp only [Function.comp, exp_two]; ring
  · have := f3.pow 2
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at this
    exact this.congr fun t => by simp only [Function.comp, exp_neg_two, pt_zero]; ring
  · have := f4.pow 2
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at this
    exact this.congr fun t => by simp only [Function.comp, exp_neg_two, exp_two, pt_zero]; ring

/-! ## The metric -/

/-- With the two equations for `λ`, the limits of its derivatives: `λ_τ → v²` and `e^(−τ) λ_θ → 0`. -/
theorem lambda_asymptotic {lam : Coord 2 → ℝ} {θ v : ℝ} (hv : FreeLimit P Q v (coneF θ))
    (hL : LambdaEquations P Q lam (late T0)) :
    Tendsto (coordPartial 0 lam) (coneF θ) (𝓝 (v ^ 2)) ∧
      Tendsto (fun r => Real.exp (-r 0) * coordPartial 1 lam r) (coneF θ) (𝓝 0) := by
  have ev := eventually_gt_coneF θ T0
  constructor
  · have := ((hv.velP.pow 2).add (hv.gradP.pow 2)).add ((hv.velQ.pow 2).add (hv.gradQ.pow 2))
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero] at this
    refine this.congr' (ev.mono fun r hr => ?_)
    rw [(hL r hr).1]; simp only [density, exp_two, exp_neg_two]; ring
  · have := ((hv.gradP.mul hv.velP).add (hv.gradQ.mul hv.velQ)).const_mul 2
    simp only [zero_mul, add_zero, mul_zero] at this
    refine this.congr' (ev.mono fun r hr => ?_)
    beta_reduce
    rw [(hL r hr).2]; simp only [flux, exp_two]; ring

/-- **Vacuum Gowdy space-times decouple.** Let `P`, `Q` be C³, `λ` be C² on `{τ > T0}`, with `P`, `Q` periodic in `θ`, and
let the Gowdy metric solve Einstein's vacuum equations there. Then at every point `θ₀` of the circle there is a `v` with
`P_τ → v`, `e^P Q_τ → 0`, `λ_τ → v²`, and every term with a `θ`-derivative tending to `0`, uniformly on
`|θ − θ₀| ≤ e^(−τ)` as `τ → ∞`. -/
theorem vacuum_asymptotic_velocity {lam : Coord 2 → ℝ} (hℓ : 0 < ℓ)
    (smP : ∀ r ∈ late T0, ContDiffAt ℝ 3 P r) (smQ : ∀ r ∈ late T0, ContDiffAt ℝ 3 Q r)
    (smL : ∀ r ∈ late T0, ContDiffAt ℝ 2 lam r) (perP : ∀ t x, T0 < t → P (pt t (x + ℓ)) = P (pt t x))
    (perQ : ∀ t x, T0 < t → Q (pt t (x + ℓ)) = Q (pt t x))
    (hvac : IsVacuum (gowdy P Q lam) (base ⁻¹' late T0)) (θ : ℝ) :
    ∃ v, FreeLimit P Q v (coneF θ) ∧ Tendsto (coordPartial 0 lam) (coneF θ) (𝓝 (v ^ 2)) ∧
      Tendsto (fun r => Real.exp (-r 0) * coordPartial 1 lam r) (coneF θ) (𝓝 0) := by
  have l23 : (2 : WithTop ℕ∞) ≤ 3 := by norm_num
  obtain ⟨hF, hL⟩ := (gowdy_isVacuum_iff (isOpen_late T0) (fun r hr => (smP r hr).of_le l23)
    (fun r hr => (smQ r hr).of_le l23) smL).1 hvac
  obtain ⟨v, hv⟩ := cone_asymptotic_velocity ⟨hℓ, smP, smQ, perP, perQ, hF⟩ θ
  exact ⟨v, hv, lambda_asymptotic hv hL⟩

end RH.GravityLaw.Gowdy
