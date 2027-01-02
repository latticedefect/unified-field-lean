import Vendor.Whole.Dec24.GravityLaw.KerrGeodesic.Carter
import Vendor.Whole.Dec24.GravityLaw.KerrGeodesic.Photon
import Vendor.Nov17.KerrOrbits

/-!
# The radii 1, 2, 4, 9 of the fastest Kerr hole, on one metric; and where an orbit is marginal at every spin

Chapter 4 of the thesis (§4.1.5) starts from four radii of the Kerr hole with `a = M`: `1, 2, 4, 9` in units of its mass. Here each is read from the tree's metric `kerrBL`.

* `radialEq`: the right side of the radial equation on the equator for a body of mass one. **`equator_radial`**: along such a motion `(r² ṙ)²` is `radialEq`, from the tree's `radial_equation`.
* `Marginal M a E L r`: the energy `E` and the angular momentum `L` make `r` a triple root of it: the orbit is a circle (a double root), and the least and the greatest radius near it have come together.
* **`marginal_iff`**: at every spin there are such an `E` and `L` exactly when `(r² − 6Mr − 3a²)² = 64 M a² r` and `2M ≤ 3r`. `marginal_values`: then `E² = 1 − 2M/(3r)` and `(L − aE)² = r²/3`. `marginal_rest`: without spin it is `6M`.
* **`extremal_marginal`**: at `a = M` the radii are `M` and `9M` and no others. `extremal_signs`: at `9M` the body goes against the spin, with `E² = 25/27`, and at `M` with it, with `E² = 1/3`.
* **`landmarks`**: on the one metric with `a = M`: the horizon is at `M`, the surface where standing still is light's motion cuts the equator at `2M`, the circular orbits of light are at `M` and `4M`, the marginal ones at `M` and `9M`.

**Beside Tom's sentence.** `Framework/Substrate/KerrOrbitStructure.lean` says that `a = M` "has … exactly four distinct circular-orbit radii", `1, 2, 4, 9`. His September text corrects it, and so does this file: there are circular orbits at a whole range of radii; these four are landmarks among them; and `2` is where the static limit cuts the equator, not an orbit.

**What "marginal" is here.** The triple root. It is weaker than what `RH.GravityLaw.KerrGeodesic.isco` proves for a hole at rest, that all nearby motions stay near exactly outside `6M`. That is not proved here for a hole that spins.

**Triviality check.** The quartic is Bardeen, Press and Teukolsky's (1972). `RH.ThesisCh8.Cell.isco_extremal` has the two numbers `1` and `9` from their closed formula, with no orbit in it. New is the derivation from the tree's metric and both directions at every spin.

**What it is not.** Nothing here joins these radii to the numbers of the same size on the networks.
-/

set_option autoImplicit false

noncomputable section

namespace RH.NightSpace.KerrLandmarks

open Real RH.QueensKerr RH.GravityLaw RH.GravityLaw.Horizon RH.GravityLaw.KerrGeodesic YangMills.KerrOrbits

variable {M a E L r : ℝ}

/-- The right side of the radial equation on the equator, for a body of mass one. -/
def radialEq (M a E L r : ℝ) : ℝ := (E * (r ^ 2 + a ^ 2) - a * L) ^ 2 - Del M a r * ((a * E - L) ^ 2 + r ^ 2)

/-- **The motion on the equator**: for a body of mass one that does not leave the equator, `(r² ṙ)²` is `radialEq`. -/
theorem equator_radial {γ : ℝ → Coord 4} {t : ℝ} (hp : γ t ∈ kerrDomain M a) (h2 : γ t 2 = π / 2) (v2 : vel γ t 2 = 0) (h1 : massSq M a γ t = 1) :
    (γ t 1 ^ 2 * vel γ t 1) ^ 2 = radialEq M a (energy M a γ t) (angMomZ M a γ t) (γ t 1) := by
  have h := radial_equation hp
  have hS : Sig a (γ t 1) (γ t 2) = γ t 1 ^ 2 := by rw [h2, Sig, cos_pi_div_two]; ring
  have hc : carter M a γ t = (a * energy M a γ t - angMomZ M a γ t) ^ 2 := by
    rw [carter, mom_two hp.1, v2, h2, sin_pi_div_two, cos_pi_div_two]; ring
  rw [hS, hc, h1, one_mul] at h
  exact h

/-- As a polynomial in `r`, with `x = L − aE`. -/
theorem radial_poly (M a E L r : ℝ) : radialEq M a E L r =
    (E ^ 2 - 1) * r ^ 4 + 2 * M * r ^ 3 - ((L - a * E) ^ 2 + 2 * a * E * (L - a * E) + a ^ 2) * r ^ 2 + 2 * M * (L - a * E) ^ 2 * r := by
  rw [radialEq, Del]; ring

theorem radial_deriv (M a E L : ℝ) : deriv (radialEq M a E L) = fun r =>
    4 * (E ^ 2 - 1) * r ^ 3 + 6 * M * r ^ 2 - 2 * ((L - a * E) ^ 2 + 2 * a * E * (L - a * E) + a ^ 2) * r + 2 * M * (L - a * E) ^ 2 := by
  funext r
  have e : radialEq M a E L = fun r => (E ^ 2 - 1) * r ^ 4 + 2 * M * r ^ 3 - ((L - a * E) ^ 2 + 2 * a * E * (L - a * E) + a ^ 2) * r ^ 2 + 2 * M * (L - a * E) ^ 2 * r :=
    funext (radial_poly M a E L)
  rw [e]
  have h := ((((hasDerivAt_pow 4 r).const_mul (E ^ 2 - 1)).add ((hasDerivAt_pow 3 r).const_mul (2 * M))).sub
    ((hasDerivAt_pow 2 r).const_mul ((L - a * E) ^ 2 + 2 * a * E * (L - a * E) + a ^ 2))).add ((hasDerivAt_id r).const_mul (2 * M * (L - a * E) ^ 2))
  refine h.deriv.trans ?_
  push_cast; ring

theorem radial_deriv2 (M a E L r : ℝ) : deriv (deriv (radialEq M a E L)) r =
    12 * (E ^ 2 - 1) * r ^ 2 + 12 * M * r - 2 * ((L - a * E) ^ 2 + 2 * a * E * (L - a * E) + a ^ 2) := by
  rw [radial_deriv]
  have h := ((((hasDerivAt_pow 3 r).const_mul (4 * (E ^ 2 - 1))).add ((hasDerivAt_pow 2 r).const_mul (6 * M))).sub
    ((hasDerivAt_id r).const_mul (2 * ((L - a * E) ^ 2 + 2 * a * E * (L - a * E) + a ^ 2)))).add_const (2 * M * (L - a * E) ^ 2)
  refine h.deriv.trans ?_
  push_cast; ring

/-- **A marginal circular orbit**: `r` is a triple root of the radial equation. -/
def Marginal (M a E L r : ℝ) : Prop := radialEq M a E L r = 0 ∧ deriv (radialEq M a E L) r = 0 ∧ deriv (deriv (radialEq M a E L)) r = 0

/-- **What a triple root is**: three equations for the energy and the angular momentum. -/
theorem marginal_values (hM : 0 < M) (hr : 0 < r) : Marginal M a E L r ↔
    3 * r * E ^ 2 = 3 * r - 2 * M ∧ 3 * (L - a * E) ^ 2 = r ^ 2 ∧ (L - a * E) ^ 2 + 2 * a * E * (L - a * E) + a ^ 2 = 2 * M * r := by
  rw [Marginal, radial_deriv2, radial_poly, radial_deriv]
  beta_reduce
  generalize L - a * E = x
  have r0 := hr.ne'
  constructor
  · rintro ⟨h0, h1, h2⟩
    have g0 : (E ^ 2 - 1) * r ^ 3 + 2 * M * r ^ 2 - (x ^ 2 + 2 * a * E * x + a ^ 2) * r + 2 * M * x ^ 2 = 0 := by
      apply mul_left_cancel₀ r0; linear_combination h0
    have e1 : 3 * r * E ^ 2 = 3 * r - 2 * M := by
      apply mul_left_cancel₀ (pow_ne_zero 2 r0); linear_combination g0 - h1 + r / 2 * h2
    have e2 : 3 * x ^ 2 = r ^ 2 := by
      apply mul_left_cancel₀ hM.ne'
      linear_combination (3 / 2 : ℝ) * h1 - 3 * r / 2 * h2 + 4 * r ^ 2 * e1
    exact ⟨e1, e2, by linear_combination -(1 / 2 : ℝ) * h2 + 2 * r * e1⟩
  · rintro ⟨e1, e2, e3⟩
    refine ⟨?_, ?_, ?_⟩
    · linear_combination r ^ 3 / 3 * e1 - r ^ 2 * e3 + 2 * M * r / 3 * e2
    · linear_combination 4 * r ^ 2 / 3 * e1 - 2 * r * e3 + 2 * M / 3 * e2
    · linear_combination 4 * r * e1 - 2 * e3

/-- **Where an orbit is marginal, at every spin**: Bardeen, Press and Teukolsky's quartic, from the radial equation of the metric. -/
theorem marginal_iff (hM : 0 < M) (hr : 0 < r) :
    (∃ E L, Marginal M a E L r) ↔ (r ^ 2 - 6 * M * r - 3 * a ^ 2) ^ 2 = 64 * M * a ^ 2 * r ∧ 2 * M ≤ 3 * r := by
  simp only [marginal_values hM hr]
  constructor
  · rintro ⟨E, L, e1, e2, e3⟩
    refine ⟨?_, by nlinarith [mul_nonneg hr.le (sq_nonneg E)]⟩
    generalize L - a * E = x at *
    have k : (6 * M * r - r ^ 2 - 3 * a ^ 2) ^ 2 = 4 * a ^ 2 * r * (3 * r - 2 * M) := by
      have k1 : 6 * M * r - r ^ 2 - 3 * a ^ 2 = 6 * a * E * x := by linear_combination -3 * e3 + e2
      rw [k1]; linear_combination 12 * a ^ 2 * E ^ 2 * e2 + 4 * a ^ 2 * r * e1
    linear_combination k
  · rintro ⟨hq, hle⟩
    have hE : 0 ≤ (3 * r - 2 * M) / (3 * r) := div_nonneg (by linarith) (by linarith)
    obtain ⟨E, hE2⟩ : ∃ E : ℝ, E ^ 2 = (3 * r - 2 * M) / (3 * r) := ⟨_, Real.sq_sqrt hE⟩
    have e1 : 3 * r * E ^ 2 = 3 * r - 2 * M := by rw [hE2]; field_simp
    obtain ⟨y, hy⟩ : ∃ y : ℝ, y ^ 2 = r ^ 2 / 3 := ⟨_, Real.sq_sqrt (by positivity)⟩
    have e2 : 3 * y ^ 2 = r ^ 2 := by rw [hy]; ring
    have k : (6 * a * E * y) ^ 2 = (6 * M * r - r ^ 2 - 3 * a ^ 2) ^ 2 := by
      linear_combination 12 * a ^ 2 * E ^ 2 * e2 + 4 * a ^ 2 * r * e1 - hq
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 k with h | h
    · refine ⟨E, y + a * E, e1, ?_, ?_⟩
      · rw [add_sub_cancel_right]; exact e2
      · rw [add_sub_cancel_right]; linear_combination e2 / 3 + h / 3
    · refine ⟨E, -y + a * E, e1, ?_, ?_⟩
      · rw [add_sub_cancel_right]; linear_combination e2
      · rw [add_sub_cancel_right]; linear_combination e2 / 3 - h / 3

/-- **Without spin the marginal orbit is at `6M`**, the radius of `RH.GravityLaw.KerrGeodesic.isco`. -/
theorem marginal_rest (hM : 0 < M) (hr : 0 < r) : (∃ E L, Marginal M 0 E L r) ↔ r = 6 * M := by
  rw [marginal_iff hM hr]
  constructor
  · rintro ⟨h, -⟩
    have h1 : (r * (r - 6 * M)) ^ 2 = 0 := by linear_combination h
    have h2 := (mul_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h1)).resolve_left hr.ne'
    linarith
  · rintro rfl; exact ⟨by ring, by linarith⟩

/-- **The fastest hole has its marginal orbits at `M` and at `9M`, and nowhere else.** -/
theorem extremal_marginal (hM : 0 < M) (hr : 0 < r) : (∃ E L, Marginal M M E L r) ↔ r = M ∨ r = 9 * M := by
  rw [marginal_iff hM hr]
  constructor
  · rintro ⟨h, -⟩
    have h1 : (r - M) ^ 3 * (r - 9 * M) = 0 := by linear_combination h
    rcases mul_eq_zero.1 h1 with h2 | h2
    · exact Or.inl (sub_eq_zero.1 (pow_eq_zero_iff three_ne_zero |>.1 h2))
    · exact Or.inr (sub_eq_zero.1 h2)
  · rintro (rfl | rfl)
    · exact ⟨by ring, by linarith⟩
    · exact ⟨by ring, by linarith⟩

/-- **Which way the body goes**: at `9M` against the spin, at `M` with it. -/
theorem extremal_signs (hM : 0 < M) : (∀ E L, Marginal M M E L (9 * M) → E ^ 2 = 25 / 27 ∧ E * L < 0) ∧ (∀ E L, Marginal M M E L M → E ^ 2 = 1 / 3 ∧ 0 < E * L) := by
  have h9 : 0 < 9 * M := by linarith
  have m0 := hM.ne'
  refine ⟨fun E L h => ?_, fun E L h => ?_⟩
  · obtain ⟨e1, e2, e3⟩ := (marginal_values hM h9).1 h
    have a1 : E ^ 2 = 25 / 27 := by apply mul_left_cancel₀ m0; linear_combination e1 / 27
    have a2 : E * (L - M * E) = -5 * M := by apply mul_left_cancel₀ m0; linear_combination e3 / 2 - e2 / 6
    have a3 : E * L = -5 * M + M * (25 / 27) := by linear_combination a2 + M * a1
    exact ⟨a1, by rw [a3]; linarith⟩
  · obtain ⟨e1, e2, e3⟩ := (marginal_values hM hM).1 h
    have a1 : E ^ 2 = 1 / 3 := by apply mul_left_cancel₀ m0; linear_combination e1 / 3
    have a2 : E * (L - M * E) = M / 3 := by apply mul_left_cancel₀ m0; linear_combination e3 / 2 - e2 / 6
    have a3 : E * L = M / 3 + M * (1 / 3) := by linear_combination a2 + M * a1
    exact ⟨a1, by rw [a3]; linarith⟩

/-! ## The other landmarks -/

/-- **Where standing still is light's motion**: `g_tt = 0`. -/
theorem ergo_iff {p : Coord 4} (hS : Sig a (p 1) (p 2) ≠ 0) : kerrBL M a p 0 0 = 0 ↔ p 1 ^ 2 - 2 * M * p 1 + a ^ 2 * cos (p 2) ^ 2 = 0 := by
  have e : kerrBL M a p 0 0 = -(1 - 2 * M * p 1 / Sig a (p 1) (p 2)) := rfl
  rw [e, neg_eq_zero, sub_eq_zero, eq_div_iff hS, one_mul, Sig]
  constructor <;> intro h <;> linear_combination h

/-- On the equator, at every spin, it is at `2M`. -/
theorem ergo_equator {p : Coord 4} (hp : 0 < p 1) (h2 : p 2 = π / 2) : kerrBL M a p 0 0 = 0 ↔ p 1 = 2 * M := by
  have hS : Sig a (p 1) (p 2) ≠ 0 := by rw [Sig, h2, cos_pi_div_two]; positivity
  rw [ergo_iff hS, h2, cos_pi_div_two]
  constructor
  · intro h
    have h1 : p 1 * (p 1 - 2 * M) = 0 := by linear_combination h
    have := (mul_eq_zero.1 h1).resolve_left hp.ne'
    linarith
  · intro h; rw [h]; ring

/-- On the axis of the fastest hole it is at `M`, on the horizon. -/
theorem ergo_axis {p : Coord 4} (hp : 0 < p 1) (h2 : cos (p 2) ^ 2 = 1) : kerrBL M M p 0 0 = 0 ↔ p 1 = M := by
  have hS : Sig M (p 1) (p 2) ≠ 0 := by rw [Sig]; positivity
  rw [ergo_iff hS, h2]
  constructor
  · intro h
    have h1 : (p 1 - M) ^ 2 = 0 := by linear_combination h
    exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h1)
  · intro h; rw [h]; ring

/-- The circular orbits of light round the fastest hole are at `M` and at `4M`. -/
theorem extremal_photon (M r : ℝ) : PhotonOrbit M (M ^ 2) r ↔ r = M ∨ r = 4 * M := by
  constructor
  · intro h
    have h' : r * (r - 3 * M) ^ 2 = 4 * M ^ 2 * M := h
    have h1 : (r - M) ^ 2 * (r - 4 * M) = 0 := by linear_combination h'
    rcases mul_eq_zero.1 h1 with h2 | h2
    · exact Or.inl (sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h2))
    · exact Or.inr (sub_eq_zero.1 h2)
  · rintro (rfl | rfl)
    · exact (extremal_meet_vendored _).2
    · exact extremal_retrograde_vendored _

/-- **Light goes in a circle round the fastest hole at `M` and at `4M`**: null geodesics of the metric, in the coordinates that are regular at the horizon. -/
theorem extremal_light {r : ℝ} (hr : 0 < r) : (∃ Ω, IsNullGeodesic (kerrIn M M) fun s => ![s, r, π / 2, Ω * s]) ↔ r = M ∨ r = 4 * M := by
  rw [photonOrbit_iff_In hr.ne', extremal_photon]

/-- **The landmarks 1, 2, 4, 9 on one metric**, the Kerr hole with `a = M`: the horizon at `M`; the static limit on the equator at `2M`; light's circles at `M` and `4M`; the marginal orbits at `M` and `9M`. -/
theorem landmarks (hM : 0 < M) :
    (∀ r, Del M M r = 0 ↔ r = M) ∧
    (∀ p : Coord 4, 0 < p 1 → p 2 = π / 2 → (kerrBL M M p 0 0 = 0 ↔ p 1 = 2 * M)) ∧
    (∀ r, 0 < r → ((∃ Ω, IsNullGeodesic (kerrIn M M) fun s => ![s, r, π / 2, Ω * s]) ↔ r = M ∨ r = 4 * M)) ∧
    (∀ r, 0 < r → ((∃ E L, Marginal M M E L r) ↔ r = M ∨ r = 9 * M)) := by
  refine ⟨fun r => ?_, fun p h1 h2 => ergo_equator h1 h2, fun r hr => extremal_light hr, fun r hr => extremal_marginal hM hr⟩
  have e : Del M M r = (r - M) ^ 2 := by rw [Del]; ring
  rw [e, pow_eq_zero_iff two_ne_zero, sub_eq_zero]

end RH.NightSpace.KerrLandmarks

#print axioms RH.NightSpace.KerrLandmarks.equator_radial
#print axioms RH.NightSpace.KerrLandmarks.marginal_values
#print axioms RH.NightSpace.KerrLandmarks.marginal_iff
#print axioms RH.NightSpace.KerrLandmarks.marginal_rest
#print axioms RH.NightSpace.KerrLandmarks.extremal_marginal
#print axioms RH.NightSpace.KerrLandmarks.extremal_signs
#print axioms RH.NightSpace.KerrLandmarks.ergo_iff
#print axioms RH.NightSpace.KerrLandmarks.ergo_equator
#print axioms RH.NightSpace.KerrLandmarks.ergo_axis
#print axioms RH.NightSpace.KerrLandmarks.extremal_photon
#print axioms RH.NightSpace.KerrLandmarks.extremal_light
#print axioms RH.NightSpace.KerrLandmarks.landmarks
