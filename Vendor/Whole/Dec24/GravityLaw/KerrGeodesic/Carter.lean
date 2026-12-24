import Vendor.Whole.Dec24.GravityLaw.KerrGeodesic.Kerr

/-!
# The four conserved quantities of a Kerr geodesic

`energy` and `angMomZ` are the charges of the Killing fields `∂_t` and `∂_φ` (`E = −p_t`, `L = p_φ`), `massSq = −g(γ̇, γ̇)`, and
`carter = p_θ² + (a E sin θ − L/sin θ)² + μ² a² cos²θ` is Carter's constant. Along every twice differentiable geodesic in the domain of the
coordinates all four are constant (`energy_const`, `angMomZ_const`, `massSq_const`, `carter_const`), and the radial and polar motions
separate: `(Σ ṙ)² = (E (r² + a²) − a L)² − Δ (K + μ² r²)` (`radial_equation`), `(Σ θ̇)² = K − (a E sin θ − L/sin θ)² − μ² a² cos²θ`
(`polar_equation`).

On the proof path: the separated radial equation is what the stable orbits of `KerrGeodesic.Isco` are read from.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.KerrGeodesic

open Real Matrix Filter Topology RH.QueensKerr RH.GravityLaw.Horizon

variable {M a : ℝ}

/-- The energy `E = −g(∂_t, γ̇)`. -/
def energy (M a : ℝ) (γ : ℝ → Coord 4) (t : ℝ) : ℝ := -charge (kerrBL M a) (fun _ => Pi.single 0 1) γ t

/-- The angular momentum `L = g(∂_φ, γ̇)`. -/
def angMomZ (M a : ℝ) (γ : ℝ → Coord 4) (t : ℝ) : ℝ := charge (kerrBL M a) (fun _ => Pi.single 3 1) γ t

/-- The squared rest mass `μ² = −g(γ̇, γ̇)`: `0` for light, `1` for a clock in its own time. -/
def massSq (M a : ℝ) (γ : ℝ → Coord 4) (t : ℝ) : ℝ := -quad (kerrBL M a) (γ t) (vel γ t)

/-- Carter's constant `K = p_θ² + (a E sin θ − L/sin θ)² + μ² a² cos²θ`. -/
def carter (M a : ℝ) (γ : ℝ → Coord 4) (t : ℝ) : ℝ :=
  mom (kerrBL M a) γ t 2 ^ 2 + (a * energy M a γ t * sin (γ t 2) - angMomZ M a γ t / sin (γ t 2)) ^ 2 +
    massSq M a γ t * a ^ 2 * cos (γ t 2) ^ 2

theorem energy_eq_mom (M a : ℝ) (γ : ℝ → Coord 4) (t : ℝ) : energy M a γ t = -mom (kerrBL M a) γ t 0 := by
  simp [energy, charge]

theorem angMomZ_eq_mom (M a : ℝ) (γ : ℝ → Coord 4) (t : ℝ) : angMomZ M a γ t = mom (kerrBL M a) γ t 3 := by
  simp [angMomZ, charge]

section Values

variable {γ : ℝ → Coord 4} {t : ℝ}

theorem energy_eq (hS : Sig a (γ t 1) (γ t 2) ≠ 0) :
    energy M a γ t = (Del M a (γ t 1) * fW a (γ t 2) (vel γ t) + a * sin (γ t 2) ^ 2 * fX a (γ t 1) (vel γ t)) /
      Sig a (γ t 1) (γ t 2) := by
  rw [energy_eq_mom, mom, mom_BL hS]; simp

theorem angMomZ_eq (hS : Sig a (γ t 1) (γ t 2) ≠ 0) :
    angMomZ M a γ t = sin (γ t 2) ^ 2 * (a * Del M a (γ t 1) * fW a (γ t 2) (vel γ t) +
      (γ t 1 ^ 2 + a ^ 2) * fX a (γ t 1) (vel γ t)) / Sig a (γ t 1) (γ t 2) := by
  rw [angMomZ_eq_mom, mom, mom_BL hS]; simp

theorem mom_two (hS : Sig a (γ t 1) (γ t 2) ≠ 0) :
    mom (kerrBL M a) γ t 2 = Sig a (γ t 1) (γ t 2) * vel γ t 2 := by
  rw [mom, mom_BL hS]; simp

theorem massSq_eq (hS : Sig a (γ t 1) (γ t 2) ≠ 0) :
    massSq M a γ t = -(fB M a (γ t 1) (γ t 2) (vel γ t) + Sig a (γ t 1) (γ t 2) / Del M a (γ t 1) * vel γ t 1 ^ 2 +
      Sig a (γ t 1) (γ t 2) * vel γ t 2 ^ 2) := by
  rw [massSq, quad_BL hS]

/-- `a E sin θ − L/sin θ = −sin θ X`. -/
theorem polar_part (hS : Sig a (γ t 1) (γ t 2) ≠ 0) (hs : sin (γ t 2) ≠ 0) :
    a * energy M a γ t * sin (γ t 2) - angMomZ M a γ t / sin (γ t 2) = -(sin (γ t 2) * fX a (γ t 1) (vel γ t)) := by
  rw [energy_eq hS, angMomZ_eq hS]
  have e := Sig_sin a (γ t 1) (γ t 2)
  generalize Sig a (γ t 1) (γ t 2) = S at *
  field_simp
  subst e; ring

/-- `E (r² + a²) − a L = Δ W`. -/
theorem radial_part (hS : Sig a (γ t 1) (γ t 2) ≠ 0) :
    energy M a γ t * (γ t 1 ^ 2 + a ^ 2) - a * angMomZ M a γ t = Del M a (γ t 1) * fW a (γ t 2) (vel γ t) := by
  rw [energy_eq hS, angMomZ_eq hS]
  have e := Sig_sin a (γ t 1) (γ t 2)
  generalize Sig a (γ t 1) (γ t 2) = S at *
  field_simp
  subst e; ring

/-- **Carter's constant is a quadratic form in the velocity**: `K = Σ² θ̇² + sin²θ ((r² + a²) φ̇ − a ṫ)² − a² cos²θ g(γ̇, γ̇)`. -/
theorem carter_eq_quadratic (hS : Sig a (γ t 1) (γ t 2) ≠ 0) (hs : sin (γ t 2) ≠ 0) :
    carter M a γ t = Sig a (γ t 1) (γ t 2) ^ 2 * vel γ t 2 ^ 2 +
      sin (γ t 2) ^ 2 * ((γ t 1 ^ 2 + a ^ 2) * vel γ t 3 - a * vel γ t 0) ^ 2 -
      a ^ 2 * cos (γ t 2) ^ 2 * quad (kerrBL M a) (γ t) (vel γ t) := by
  rw [carter, polar_part hS hs, mom_two hS, massSq, fX]; ring

/-- **The polar equation.** -/
theorem polar_equation (hS : Sig a (γ t 1) (γ t 2) ≠ 0) :
    (Sig a (γ t 1) (γ t 2) * vel γ t 2) ^ 2 = carter M a γ t -
      (a * energy M a γ t * sin (γ t 2) - angMomZ M a γ t / sin (γ t 2)) ^ 2 - massSq M a γ t * a ^ 2 * cos (γ t 2) ^ 2 := by
  rw [carter, mom_two hS]; ring

/-- **The radial equation**: `(Σ ṙ)² = (E (r² + a²) − a L)² − Δ (K + μ² r²)`. -/
theorem radial_equation (hp : γ t ∈ kerrDomain M a) :
    (Sig a (γ t 1) (γ t 2) * vel γ t 1) ^ 2 =
      (energy M a γ t * (γ t 1 ^ 2 + a ^ 2) - a * angMomZ M a γ t) ^ 2 -
        Del M a (γ t 1) * (carter M a γ t + massSq M a γ t * γ t 1 ^ 2) := by
  obtain ⟨hS, hD, hs⟩ := hp
  rw [radial_part hS, carter, polar_part hS hs, mom_two hS, massSq_eq hS, fB]
  have e : Sig a (γ t 1) (γ t 2) = γ t 1 ^ 2 + a ^ 2 * cos (γ t 2) ^ 2 := rfl
  generalize Sig a (γ t 1) (γ t 2) = S at *
  generalize Del M a (γ t 1) = Δ at *
  generalize fW a (γ t 2) (vel γ t) = W at *
  generalize fX a (γ t 1) (vel γ t) = X at *
  have e2 : a ^ 2 * cos (γ t 2) ^ 2 = S - γ t 1 ^ 2 := by rw [e]; ring
  rw [mul_assoc _ (a ^ 2), e2]
  field_simp
  ring

/-- **Carter's constant has zero derivative along a geodesic.** -/
theorem hasDerivAt_carter (hp : γ t ∈ kerrDomain M a) (h : TwiceDiffAt γ t) (hγ : IsGeodesicAt (kerrBL M a) γ t) :
    HasDerivAt (carter M a γ) 0 t := by
  have hg := regular_BL hp
  have hm := (isGeodesicAt_iff_momentum hg h).1 hγ
  obtain ⟨hS, hD, hs⟩ := id hp
  have dE : HasDerivAt (energy M a γ) 0 t := by
    have h0 := hm 0
    rw [force_BL_t, mul_zero] at h0
    have e : energy M a γ = fun u => -mom (kerrBL M a) γ u 0 := funext fun u => energy_eq_mom M a γ u
    rw [e]; exact h0.fun_neg.congr_deriv neg_zero
  have dL : HasDerivAt (angMomZ M a γ) 0 t := by
    have h0 := hm 3
    rw [force_BL_φ, mul_zero] at h0
    have e : angMomZ M a γ = fun u => mom (kerrBL M a) γ u 3 := funext fun u => angMomZ_eq_mom M a γ u
    rw [e]; exact h0
  have dμ : HasDerivAt (massSq M a γ) 0 t :=
    (hasDerivAt_speed hg h hγ).fun_neg.congr_deriv neg_zero
  have dθ : HasDerivAt (fun u => γ u 2) (vel γ t 2) t := (h.1 2).hasDerivAt
  have ds := dθ.sin
  have dc := dθ.cos
  have dP := hm 2
  rw [force_BL_θ hp] at dP
  have d := ((dP.pow 2).add ((((dE.const_mul a).mul ds).sub (dL.div ds hs)).pow 2)).add
    ((dμ.mul_const (a ^ 2)).mul (dc.pow 2))
  refine d.congr_deriv ?_
  simp only [Pi.sub_apply, Pi.mul_apply, Pi.div_apply, Pi.pow_apply]
  have k1 := polar_part (M := M) hS hs
  rw [k1, mom_two hS, massSq_eq hS, energy_eq hS, angMomZ_eq hS, fB, fBθ]
  have e := Sig_sin a (γ t 1) (γ t 2)
  have eW : fW a (γ t 2) (vel γ t) = vel γ t 0 - a * sin (γ t 2) ^ 2 * vel γ t 3 := rfl
  have eX : fX a (γ t 1) (vel γ t) = (γ t 1 ^ 2 + a ^ 2) * vel γ t 3 - a * vel γ t 0 := rfl
  have e3 : Sig a (γ t 1) (γ t 2) * vel γ t 3 = fX a (γ t 1) (vel γ t) + a * fW a (γ t 2) (vel γ t) := by
    rw [e, eW, eX]; ring
  have e4 : vel γ t 3 = (fX a (γ t 1) (vel γ t) + a * fW a (γ t 2) (vel γ t)) / Sig a (γ t 1) (γ t 2) := by
    rw [← e3]; field_simp
  rw [e4]
  push_cast
  generalize Sig a (γ t 1) (γ t 2) = S at *
  generalize Del M a (γ t 1) = Δ at *
  generalize fW a (γ t 2) (vel γ t) = W at *
  generalize fX a (γ t 1) (vel γ t) = X at *
  generalize sin (γ t 2) = s at *
  generalize cos (γ t 2) = c at *
  generalize vel γ t 2 = v at *
  generalize vel γ t 1 = w at *
  generalize γ t 1 = r at *
  simp only [pow_one, zero_mul, zero_add, mul_zero, zero_sub]
  field_simp
  subst e
  ring

/-- For a ray in a principal direction Carter's constant is `0`. -/
theorem carter_principal {ε : ℝ} (hp : γ t ∈ kerrDomain M a) (hε : ε ^ 2 = 1)
    (hv : vel γ t = ![(γ t 1 ^ 2 + a ^ 2) / Del M a (γ t 1), ε, 0, a / Del M a (γ t 1)]) : carter M a γ t = 0 := by
  have hq : quad (kerrBL M a) (γ t) (vel γ t) = 0 := by
    rw [quad_BL hp.1, hv]
    have hD := hp.2.1
    have e := Sig_sin a (γ t 1) (γ t 2)
    have hS := hp.1
    simp only [fB, fW, fX]
    simp [hε]
    generalize Sig a (γ t 1) (γ t 2) = S at *
    generalize Del M a (γ t 1) = Δ at *
    field_simp
    subst e; ring
  rw [carter_eq_quadratic hp.1 hp.2.2, hq, hv]
  simp; right; ring

end Values

section Constants

variable {γ : ℝ → Coord 4} {S : Set ℝ}

/-- **The energy is constant along a geodesic.** -/
theorem energy_const (hS : IsOpen S) (hc : IsPreconnected S) (hU : ∀ t ∈ S, γ t ∈ kerrDomain M a) (h : ∀ t ∈ S, TwiceDiffAt γ t)
    (hγ : IsGeodesicOn (kerrBL M a) γ S) {s t : ℝ} (hs : s ∈ S) (ht : t ∈ S) : energy M a γ s = energy M a γ t :=
  congrArg Neg.neg (charge_const (ξ := fun _ => Pi.single 0 1) hS hc hU (fun _ hp => regular_BL hp) h hγ (fun _ _ _ => differentiableAt_const _)
    (isKilling_dt M a) hs ht)

/-- **The angular momentum is constant along a geodesic.** -/
theorem angMomZ_const (hS : IsOpen S) (hc : IsPreconnected S) (hU : ∀ t ∈ S, γ t ∈ kerrDomain M a)
    (h : ∀ t ∈ S, TwiceDiffAt γ t) (hγ : IsGeodesicOn (kerrBL M a) γ S) {s t : ℝ} (hs : s ∈ S) (ht : t ∈ S) :
    angMomZ M a γ s = angMomZ M a γ t :=
  charge_const (ξ := fun _ => Pi.single 3 1) hS hc hU (fun _ hp => regular_BL hp) h hγ (fun _ _ _ => differentiableAt_const _) (isKilling_dphi M a) hs ht

/-- **The rest mass is constant along a geodesic.** -/
theorem massSq_const (hS : IsOpen S) (hc : IsPreconnected S) (hU : ∀ t ∈ S, γ t ∈ kerrDomain M a) (h : ∀ t ∈ S, TwiceDiffAt γ t)
    (hγ : IsGeodesicOn (kerrBL M a) γ S) {s t : ℝ} (hs : s ∈ S) (ht : t ∈ S) : massSq M a γ s = massSq M a γ t :=
  congrArg Neg.neg (speed_const hS hc hU (fun _ hp => regular_BL hp) h hγ hs ht)

/-- **Carter's constant is constant along a geodesic.** -/
theorem carter_const (hS : IsOpen S) (hc : IsPreconnected S) (hU : ∀ t ∈ S, γ t ∈ kerrDomain M a) (h : ∀ t ∈ S, TwiceDiffAt γ t)
    (hγ : IsGeodesicOn (kerrBL M a) γ S) {s t : ℝ} (hs : s ∈ S) (ht : t ∈ S) : carter M a γ s = carter M a γ t :=
  const_of_hasDerivAt hS hc (fun u hu => hasDerivAt_carter (hU u hu) (h u hu) (hγ u hu)) hs ht

/-- The four constants for a geodesic on all of `ℝ` that stays in the domain. -/
theorem conserved (hU : ∀ t, γ t ∈ kerrDomain M a) (h : ∀ t, TwiceDiffAt γ t) (hγ : IsGeodesic (kerrBL M a) γ) (s t : ℝ) :
    energy M a γ s = energy M a γ t ∧ angMomZ M a γ s = angMomZ M a γ t ∧ massSq M a γ s = massSq M a γ t ∧
      carter M a γ s = carter M a γ t := by
  have h' := (isGeodesic_iff _ _).1 hγ
  exact ⟨energy_const isOpen_univ isPreconnected_univ (fun t _ => hU t) (fun t _ => h t) h' trivial trivial,
    angMomZ_const isOpen_univ isPreconnected_univ (fun t _ => hU t) (fun t _ => h t) h' trivial trivial,
    massSq_const isOpen_univ isPreconnected_univ (fun t _ => hU t) (fun t _ => h t) h' trivial trivial,
    carter_const isOpen_univ isPreconnected_univ (fun t _ => hU t) (fun t _ => h t) h' trivial trivial⟩

end Constants

end RH.GravityLaw.KerrGeodesic
