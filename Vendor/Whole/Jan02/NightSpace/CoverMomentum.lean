import Vendor.Whole.Dec24.GravityLaw.CoverPlanck
import Vendor.Whole.Dec24.GravityLaw.CoverGowdy

/-!
# Every Hecke cover keeps the momentum of a universe

A Gowdy universe has a torus of symmetries at each point of its circle. The covers of degree `n` of that torus give `σ₁(n)` universes, each again a solution of Einstein's equations, earlier in time and on a circle `n` times as long (`RH.GravityLaw.HoleLattice.deg_isGowdySolution`). Their sum over a wave is Hecke's operator.

* **`cover_momentum`**: the total momentum round the circle of a cover is that of the universe, at the corresponding time. The circle is `n` times longer and the momentum at each place `n` times less.
* **`cover_energy`**: the total energy of the waves of a cover is `n` times that of the universe.
* **`hecke_momentum`**, `hecke_energy`: so over all covers of degree `n` the momentum adds up to `σ₁(n)` times the momentum, and the energy to `n σ₁(n)` times the energy. **`prime_momentum`**: at a prime, `p + 1` times: the value of Hecke's operator on the wave that is the same everywhere.
* **`cover_closes`**: the momentum of a cover is the derivative of a function on its circle exactly when that of the universe is. This is the momentum constraint, the one of Einstein's equations that is a condition on the whole circle (`RH.ClosedSums.momentum_closes`).

**What it teaches.** What is kept is what every cover sees the same. A Hecke wave comes back from the `p + 1` covers multiplied by `λ_p`; the momentum comes back multiplied by their number.

**Triviality check.** Point by point the two laws are the tree's `flux_cover` and `density_cover`; here they are added up round the circle and over the covers. The argument is one change of variable.

**What it is not.** A statement on the quantum lattice, or that the momentum is a wave of the modular surface.
-/

set_option autoImplicit false

noncomputable section

namespace RH.NightSpace.CoverMomentum

open Finset RH.GravityLaw RH.GravityLaw.Gowdy RH.GravityLaw.HoleLattice
open RH.GravityLaw.CoverPlanck (flux_cover density_cover)

/-- The total momentum round a circle of length `ℓ` at the time `t`. -/
def momentum (P Q : Coord 2 → ℝ) (ℓ t : ℝ) : ℝ := ∫ θ in (0 : ℝ)..ℓ, Gowdy.flux P Q (pt t θ)

variable {P Q : Coord 2 → ℝ} {T0 ℓ : ℝ}

theorem diff_zoom (h : IsGowdySolution P Q T0 ℓ) {c t : ℝ} (ht : T0 - c < t) (θ : ℝ) :
    DifferentiableAt ℝ P (zoom c (pt t θ)) ∧ DifferentiableAt ℝ Q (zoom c (pt t θ)) := by
  have hz : zoom c (pt t θ) ∈ late T0 := mem_late_zoom (show T0 - c < (pt t θ) 0 from ht)
  exact ⟨(h.smP _ hz).differentiableAt (by norm_num), (h.smQ _ hz).differentiableAt (by norm_num)⟩

theorem flux_at (h : IsGowdySolution P Q T0 ℓ) (a b : ℝ) {c t : ℝ} (ht : T0 - c < t) (θ : ℝ) :
    Gowdy.flux (coverP P a c) (coverQ Q a b c) (pt t θ) = Real.exp (-c) * Gowdy.flux P Q (pt (t + c) (Real.exp (-c) * θ)) := by
  obtain ⟨hP, hQ⟩ := diff_zoom h ht θ
  rw [flux_cover a b hP hQ, zoom_pt]

theorem exp_back (c ℓ : ℝ) : Real.exp (-c) * (Real.exp c * ℓ) = ℓ := by rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]

/-- **A cover has the momentum of the universe.** -/
theorem cover_momentum (h : IsGowdySolution P Q T0 ℓ) (a b : ℝ) {c t : ℝ} (ht : T0 - c < t) :
    momentum (coverP P a c) (coverQ Q a b c) (Real.exp c * ℓ) t = momentum P Q ℓ (t + c) := by
  simp only [momentum, flux_at h a b ht]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.mul_integral_comp_mul_left (f := fun x => Gowdy.flux P Q (pt (t + c) x)) (c := Real.exp (-c)), mul_zero, exp_back]

/-- **A cover has the energy of the universe times the length of its circle.** -/
theorem cover_energy (h : IsGowdySolution P Q T0 ℓ) (a b : ℝ) {c t : ℝ} (ht : T0 - c < t) :
    energy (coverP P a c) (coverQ Q a b c) (Real.exp c * ℓ) t = Real.exp c * energy P Q ℓ (t + c) := by
  have e : ∀ θ, density (coverP P a c) (coverQ Q a b c) (pt t θ) = density P Q (pt (t + c) (Real.exp (-c) * θ)) := fun θ => by
    obtain ⟨hP, hQ⟩ := diff_zoom h ht θ
    rw [density_cover a b hP hQ, zoom_pt]
  simp only [energy, e]
  have k := intervalIntegral.mul_integral_comp_mul_left (a := 0) (b := Real.exp c * ℓ) (f := fun x => density P Q (pt (t + c) x)) (c := Real.exp (-c))
  rw [mul_zero, exp_back] at k
  rw [← k, Real.exp_neg]
  have := (Real.exp_pos c).ne'
  field_simp

/-! ## All covers of one degree -/

theorem deg_of {n : ℕ} {x : ℕ × ℕ} (hx : x ∈ n.divisorsAntidiagonal) : Real.log ((x.1 : ℝ) * x.2) = Real.log n ∧ Real.exp (Real.log n) = n := by
  obtain ⟨h1, h2⟩ := Nat.mem_divisorsAntidiagonal.1 hx
  exact ⟨by rw [← Nat.cast_mul, h1], Real.exp_log (by exact_mod_cast Nat.pos_of_ne_zero h2)⟩

theorem sum_covers (n : ℕ) (A : ℝ) : ∑ x ∈ n.divisorsAntidiagonal, ∑ _j ∈ range x.2, A = ArithmeticFunction.sigma 1 n * A := by
  rw [← cover_all_count n]
  push_cast
  rw [sum_mul]
  exact sum_congr rfl fun x _ => by rw [sum_const, nsmul_eq_mul]

/-- **Over all covers of degree `n` the momentum adds up to `σ₁(n)` times the momentum.** -/
theorem hecke_momentum (h : IsGowdySolution P Q T0 ℓ) {n : ℕ} {t : ℝ} (ht : T0 - Real.log n < t) :
    ∑ x ∈ n.divisorsAntidiagonal, ∑ j ∈ range x.2, momentum (degP P x.1 x.2) (degQ Q x.1 x.2 (j : ℝ)) (n * ℓ) t =
      ArithmeticFunction.sigma 1 n * momentum P Q ℓ (t + Real.log n) := by
  rw [← sum_covers]
  refine sum_congr rfl fun x hx => sum_congr rfl fun j _ => ?_
  obtain ⟨e1, e2⟩ := deg_of hx
  have k := cover_momentum h (Real.log ((x.1 : ℝ) / x.2)) ((j : ℝ) / x.2) ht
  rw [e2] at k
  rw [degP, degQ, e1]; exact k

/-- Over all covers of degree `n` the energy adds up to `n σ₁(n)` times the energy. -/
theorem hecke_energy (h : IsGowdySolution P Q T0 ℓ) {n : ℕ} {t : ℝ} (ht : T0 - Real.log n < t) :
    ∑ x ∈ n.divisorsAntidiagonal, ∑ j ∈ range x.2, energy (degP P x.1 x.2) (degQ Q x.1 x.2 (j : ℝ)) (n * ℓ) t =
      ArithmeticFunction.sigma 1 n * (n * energy P Q ℓ (t + Real.log n)) := by
  rw [← sum_covers]
  refine sum_congr rfl fun x hx => sum_congr rfl fun j _ => ?_
  obtain ⟨e1, e2⟩ := deg_of hx
  have k := cover_energy h (Real.log ((x.1 : ℝ) / x.2)) ((j : ℝ) / x.2) ht
  rw [e2] at k
  rw [degP, degQ, e1]; exact k

/-- **At a prime**: the `p + 1` covers have together `p + 1` times the momentum. -/
theorem prime_momentum (h : IsGowdySolution P Q T0 ℓ) {p : ℕ} (hp : p.Prime) {t : ℝ} (ht : T0 - Real.log p < t) :
    ∑ x ∈ p.divisorsAntidiagonal, ∑ j ∈ range x.2, momentum (degP P x.1 x.2) (degQ Q x.1 x.2 (j : ℝ)) (p * ℓ) t = (p + 1) * momentum P Q ℓ (t + Real.log p) := by
  rw [hecke_momentum h ht]
  congr 1
  rw [ArithmeticFunction.sigma_one_apply, hp.sum_divisors]; push_cast; ring

/-! ## The constraint -/

/-- **The constraint holds for a cover exactly when it holds for the universe**: the momentum is the derivative of a function on the circle. -/
theorem cover_closes (h : IsGowdySolution P Q T0 ℓ) (a b : ℝ) {c t : ℝ} (ht : T0 - c < t) :
    (∃ l : ℝ → ℝ, (∀ θ, HasDerivAt l (Gowdy.flux (coverP P a c) (coverQ Q a b c) (pt t θ)) θ) ∧ ∀ θ, l (θ + Real.exp c * ℓ) = l θ) ↔
      ∃ l : ℝ → ℝ, (∀ θ, HasDerivAt l (Gowdy.flux P Q (pt (t + c) θ)) θ) ∧ ∀ θ, l (θ + ℓ) = l θ := by
  have e1 : ∀ θ : ℝ, Real.exp (-c) * (Real.exp c * θ) = θ := exp_back c
  constructor
  · rintro ⟨l, h1, h2⟩
    refine ⟨fun θ => l (Real.exp c * θ), fun θ => ?_, fun θ => ?_⟩
    · have k := (h1 (Real.exp c * θ)).comp θ ((hasDerivAt_id θ).const_mul (Real.exp c))
      refine k.congr_deriv ?_
      rw [flux_at h a b ht, e1, mul_one, mul_right_comm, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
    · show l (Real.exp c * (θ + ℓ)) = l (Real.exp c * θ)
      rw [mul_add, h2]
  · rintro ⟨l, h1, h2⟩
    refine ⟨fun θ => l (Real.exp (-c) * θ), fun θ => ?_, fun θ => ?_⟩
    · have k := (h1 (Real.exp (-c) * θ)).comp θ ((hasDerivAt_id θ).const_mul (Real.exp (-c)))
      refine k.congr_deriv ?_
      rw [flux_at h a b ht, mul_one, mul_comm]
    · show l (Real.exp (-c) * (θ + Real.exp c * ℓ)) = l (Real.exp (-c) * θ)
      rw [mul_add, e1, h2]

end RH.NightSpace.CoverMomentum

#print axioms RH.NightSpace.CoverMomentum.cover_momentum
#print axioms RH.NightSpace.CoverMomentum.cover_energy
#print axioms RH.NightSpace.CoverMomentum.hecke_momentum
#print axioms RH.NightSpace.CoverMomentum.hecke_energy
#print axioms RH.NightSpace.CoverMomentum.prime_momentum
#print axioms RH.NightSpace.CoverMomentum.cover_closes
