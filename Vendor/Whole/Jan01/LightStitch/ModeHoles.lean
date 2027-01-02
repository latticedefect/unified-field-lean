import Vendor.Whole.Dec31.CarterHecke.CarterHecke
import Vendor.Whole.Dec31.DatedLeg.DatedLeg
import Vendor.Whole.Dec31.LateHorizon.LateHorizon
import Vendor.Whole.Jan01.HoleNetwork.Network
import Vendor.Whole.Jan01.InterferenceStitch.Satake

/-!
# Light round the holes of the network: only the photon's hole has a region light cannot leave

Tom, 2027-01-01: "stitch the next unused older folders on the list".

**What the tree had**, used by name. Carter's constant enters the radial motion round the hole of a step multiplied by Hecke's quadratic `H(X) = X² − λX + q` at `X = 2r` (`RH.CarterHecke.carter_hecke`, 31 December). On the networks every real mode but the photon has `λ² ≤ 4q` (`RH.HoleNetwork.mode_sq_le`, 1 January). The darkness of a pair of
Satake phases (`RH.InterferenceStitch.depth_is_darkness`). The mass of the network at `p` is `1/12` of one turn of Frobenius (`RH.DatedLeg.mass_is_a_turn`), and the hole with horizons `p` and `1` (`RH.LateHorizon.prime_hole`). No later folder used the three of 31 December.

* **`mode_no_horizon`**: for every mode of the network but the photon `H` is never negative.
* **`mode_light`**: so round its hole `(Σ ṙ)² ≤ P²`, `P = E(r² + a²) − aL`, wherever `K + μ²r² ≥ 0`. **`photon_light`**: round the photon's hole, between the horizons `½` and `q/2`, it is the other way: `P² ≤ (Σ ṙ)²`.
* **`photon_cannot_turn`**: so there, if `P ≠ 0`, nothing stops or turns round in `r`.
* **`nearest_is_darkness`**: for `λ = 2√q cos θ` the least value of `H` is `q sin²θ`, a quarter of what interference takes from the brightest strength `4q`.
* **`mass_is_horizons`**: the mass of the supersingular network at `p` is `1/12` of the distance between the horizons of the prime's hole.

**What it teaches.** Ramanujan's bound at a mode is that light round its hole has no place of no return; what is left between it and a horizon is the darkness of its two phases.

**Triviality check.** Each is a substitution: `mode_light` is the radial equation with the sign of `H`; `mass_is_horizons` is `(p − 1)/12 = (p − 1)/12`, and says no more than that.

**What it is not.** That the modes are holes in a physical sense: the hole of a step is the tree's reading of `X² − λX + q`. For `λ² < 4q` the metric has no horizon and its ring is bare.
-/

set_option autoImplicit false

noncomputable section

namespace RH.LightStitch

open Finset YangMills RH.GravityLaw RH.GravityLaw.Horizon RH.GravityLaw.KerrGeodesic RH.CarterHecke

theorem heckeQ_low (lam q X : ℝ) : q - lam ^ 2 / 4 ≤ heckeQ lam q X := by
  unfold heckeQ; nlinarith [sq_nonneg (X - lam / 2)]

section network
variable {ι : Type*} [Fintype ι] (F : HalfStepFamily ι)

/-- **Every mode but the photon has no horizon**: Hecke's quadratic is never negative. -/
theorem mode_no_horizon (h : F.Ramanujan) {u : ι → ℝ} (hu : u ≠ 0) {lam : ℝ} (he : ∀ i, ∑ j, (F.count i j : ℝ) * u j = lam * u i) (hne : lam ≠ (F.q : ℝ) + 1) (X : ℝ) :
    0 ≤ heckeQ lam F.q X := by
  have h1 := RH.HoleNetwork.mode_sq_le F h hu he hne
  have h2 := heckeQ_low lam F.q X
  linarith

/-- **Light round the hole of a mode** is never forced to move: `(Σ ṙ)² ≤ P²`. -/
theorem mode_light (h : F.Ramanujan) {u : ι → ℝ} (hu : u ≠ 0) {lam : ℝ} (he : ∀ i, ∑ j, (F.count i j : ℝ) * u j = lam * u i) (hne : lam ≠ (F.q : ℝ) + 1)
    {γ : ℝ → Coord 4} {t : ℝ} (hp : γ t ∈ kerrDomain (lam / 4) (√(F.q : ℝ) / 2))
    (hK : 0 ≤ carter (lam / 4) (√(F.q : ℝ) / 2) γ t + massSq (lam / 4) (√(F.q : ℝ) / 2) γ t * γ t 1 ^ 2) :
    (Sig (√(F.q : ℝ) / 2) (γ t 1) (γ t 2) * vel γ t 1) ^ 2 ≤
      (energy (lam / 4) (√(F.q : ℝ) / 2) γ t * (γ t 1 ^ 2 + (√(F.q : ℝ) / 2) ^ 2) - √(F.q : ℝ) / 2 * angMomZ (lam / 4) (√(F.q : ℝ) / 2) γ t) ^ 2 := by
  rw [carter_hecke (Nat.cast_nonneg F.q) hp]
  have := mul_nonneg (div_nonneg (mode_no_horizon F h hu he hne (2 * γ t 1)) (by norm_num : (0 : ℝ) ≤ 4)) hK
  linarith

end network

/-- **Round the photon's hole, between its horizons, it is the other way**: `P² ≤ (Σ ṙ)²`. -/
theorem photon_light {q : ℝ} (hq : 0 ≤ q) {γ : ℝ → Coord 4} {t : ℝ} (hp : γ t ∈ kerrDomain ((q + 1) / 4) (√q / 2)) (h1 : 1 / 2 ≤ γ t 1) (h2 : γ t 1 ≤ q / 2)
    (hK : 0 ≤ carter ((q + 1) / 4) (√q / 2) γ t + massSq ((q + 1) / 4) (√q / 2) γ t * γ t 1 ^ 2) :
    (energy ((q + 1) / 4) (√q / 2) γ t * (γ t 1 ^ 2 + (√q / 2) ^ 2) - √q / 2 * angMomZ ((q + 1) / 4) (√q / 2) γ t) ^ 2 ≤ (Sig (√q / 2) (γ t 1) (γ t 2) * vel γ t 1) ^ 2 := by
  rw [carter_prime_hole hq hp]
  have := mul_nonneg (mul_nonneg (sub_nonneg.2 h2) (sub_nonneg.2 h1)) hK
  nlinarith

/-- **There nothing stops or turns round.** -/
theorem photon_cannot_turn {q : ℝ} (hq : 0 ≤ q) {γ : ℝ → Coord 4} {t : ℝ} (hp : γ t ∈ kerrDomain ((q + 1) / 4) (√q / 2)) (h1 : 1 / 2 ≤ γ t 1) (h2 : γ t 1 ≤ q / 2)
    (hK : 0 ≤ carter ((q + 1) / 4) (√q / 2) γ t + massSq ((q + 1) / 4) (√q / 2) γ t * γ t 1 ^ 2)
    (hP : energy ((q + 1) / 4) (√q / 2) γ t * (γ t 1 ^ 2 + (√q / 2) ^ 2) - √q / 2 * angMomZ ((q + 1) / 4) (√q / 2) γ t ≠ 0) : vel γ t 1 ≠ 0 := fun h0 => by
  have h := photon_light hq hp h1 h2 hK
  rw [h0, mul_zero, zero_pow two_ne_zero] at h
  exact absurd h (not_le.2 (by positivity))

/-- **The nearest a mode comes to a horizon is its darkness.** -/
theorem nearest_is_darkness {q : ℝ} (hq : 0 < q) (θ X : ℝ) :
    q * Real.sin θ ^ 2 ≤ heckeQ (2 * √q * Real.cos θ) q X ∧ heckeQ (2 * √q * Real.cos θ) q (√q * Real.cos θ) = q * Real.sin θ ^ 2 ∧
      q * Real.sin θ ^ 2 = (4 * q - ‖RH.InterferenceStitch.phase q θ + RH.InterferenceStitch.phase q (-θ)‖ ^ 2) / 4 := by
  have hs := Real.sq_sqrt hq.le
  have h2 := Real.sin_sq_add_cos_sq θ
  have h3 : q * Real.sin θ ^ 2 = q - (√q * Real.cos θ) ^ 2 := by rw [mul_pow, hs]; linear_combination q * h2
  refine ⟨?_, ?_, ?_⟩
  · rw [h3]; unfold heckeQ; nlinarith [sq_nonneg (X - √q * Real.cos θ)]
  · rw [h3]; unfold heckeQ; ring
  · rw [← (RH.InterferenceStitch.depth_is_darkness hq θ 0).1]; field_simp

/-- **The mass of the network at `p` is a twelfth of the distance between the horizons of the prime's hole.** -/
theorem mass_is_horizons {p : ℕ} (hp : p.Prime) :
    ((ModularCurve.eichlerMass 1 p : ℚ) : ℝ) = 1 / 12 * (RH.KerrComplexTime.rp (((p : ℝ) + 1) / 2) √(p : ℝ) - RH.KerrComplexTime.rm (((p : ℝ) + 1) / 2) √(p : ℝ)) := by
  obtain ⟨-, h1, h2⟩ := RH.LateHorizon.prime_hole (p := (p : ℝ)) (by exact_mod_cast hp.one_lt)
  rw [RH.DatedLeg.mass_is_a_turn hp, RH.DatedLeg.turn_eq (by exact_mod_cast hp.pos), h1, h2]

end RH.LightStitch
