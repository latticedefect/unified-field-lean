import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Ramanujan's operator `θ = q d/dq` on power series

`θ (∑ aₙ qⁿ) = ∑ n aₙ qⁿ`, over any commutative ring. It is a derivation (`theta_mul`), it kills constants, and it commutes
with every coefficient map (`map_theta`), so an identity proved over `ℤ` holds over `ZMod m` with `θ` read there.
-/

set_option autoImplicit false

namespace RH.LehmerClasses

open PowerSeries

variable {R S : Type*} [CommRing R] [CommRing S]

/-- `θ = q d/dq`: `θ (∑ aₙ qⁿ) = ∑ n aₙ qⁿ`. -/
noncomputable def theta (f : PowerSeries R) : PowerSeries R := PowerSeries.mk fun n => (n : R) * PowerSeries.coeff n f

@[simp] theorem coeff_theta (f : PowerSeries R) (n : ℕ) :
    PowerSeries.coeff n (theta f) = (n : R) * PowerSeries.coeff n f := by
  simp [theta]

theorem theta_add (f g : PowerSeries R) : theta (f + g) = theta f + theta g := by
  ext n; simp [mul_add]

theorem theta_sub (f g : PowerSeries R) : theta (f - g) = theta f - theta g := by
  ext n; simp [mul_sub]

theorem theta_neg (f : PowerSeries R) : theta (-f) = -theta f := by
  ext n; simp

/-- `θ` is a derivation. -/
theorem theta_mul (f g : PowerSeries R) : theta (f * g) = theta f * g + f * theta g := by
  ext n
  simp only [coeff_theta, PowerSeries.coeff_mul, map_add, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [Finset.mem_antidiagonal] at hp
  rw [← hp]
  push_cast
  ring

theorem theta_C (c : R) : theta (PowerSeries.C c) = 0 := by
  ext n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · simp [PowerSeries.coeff_C, hn.ne']

theorem theta_one : theta (1 : PowerSeries R) = 0 := by
  rw [← map_one (PowerSeries.C (R := R)), theta_C]

theorem theta_natCast (k : ℕ) : theta (k : PowerSeries R) = 0 := by
  rw [← map_natCast (PowerSeries.C (R := R)), theta_C]

@[simp] theorem theta_ofNat (k : ℕ) [k.AtLeastTwo] : theta (no_index (OfNat.ofNat k : PowerSeries R)) = 0 := by
  rw [← map_ofNat (PowerSeries.C (R := R)), theta_C]

theorem theta_C_mul (c : R) (f : PowerSeries R) : theta (PowerSeries.C c * f) = PowerSeries.C c * theta f := by
  rw [theta_mul, theta_C, zero_mul, zero_add]

theorem theta_ofNat_mul (k : ℕ) [k.AtLeastTwo] (f : PowerSeries R) :
    theta ((no_index (OfNat.ofNat k : PowerSeries R)) * f) = (OfNat.ofNat k : PowerSeries R) * theta f := by
  rw [theta_mul, theta_ofNat, zero_mul, zero_add]

theorem theta_sq (f : PowerSeries R) : theta (f ^ 2) = 2 * f * theta f := by
  rw [sq, theta_mul]; ring

theorem theta_pow_three (f : PowerSeries R) : theta (f ^ 3) = 3 * f ^ 2 * theta f := by
  rw [show f ^ 3 = f ^ 2 * f by ring, theta_mul, theta_sq]; ring

/-- `θ` commutes with every coefficient map. -/
theorem map_theta (φ : R →+* S) (f : PowerSeries R) :
    PowerSeries.map φ (theta f) = theta (PowerSeries.map φ f) := by
  ext n
  simp

/-- `θ²`. -/
theorem coeff_theta_theta (f : PowerSeries R) (n : ℕ) :
    PowerSeries.coeff n (theta (theta f)) = (n : R) ^ 2 * PowerSeries.coeff n f := by
  simp only [coeff_theta]; ring

end RH.LehmerClasses
