import Vendor.Whole.Dec27.DefectClimb.AxisField
import Vendor.Whole.Dec25.WeakCoupling.LinkTurn

/-!
# Two cycles through one point share a colour exactly when their holonomies commute

SU(2). `RH.AxisField.common_axis` has one direction: two holonomies with a small commutator nearly share an axis. Here is the other, a floor.

* **`deficit_floor`**: whatever axis `q` is carried round two cycles with holonomies `A`, `B`, the two deficits add up to at least the commutator of `A` and `B`.
* **`balanced_pair_iff`**: one axis goes round both free exactly when `A B = B A`. **`cost_floor`**: the same for the energies. `flux_floor`: with one unit of 't Hooft flux through the two cycles the floor is one.

Used in `Deficit`, whose header has what it is for.
-/

set_option autoImplicit false

noncomputable section

open StatementsV3 RH.SharedLink RH.AxisField RH.FixedBox

namespace RH.CarriedColour

/-! ## Two cycles through one point -/

theorem three_zero {x y z : ℝ} (h : (1 : ℝ) ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = 1) : x = 0 ∧ y = 0 ∧ z = 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> exact pow_eq_zero_iff two_ne_zero |>.1 (by linarith [sq_nonneg x, sq_nonneg y, sq_nonneg z])

theorem sz_eq_zero {g : SUN 2} : sz g = 0 ↔ g = 1 := by
  refine ⟨fun h => ?_, fun h => by rw [h, sz_one]⟩
  have h0 : c0 g = 1 := by have := sz_sq_c g; rw [h] at this; linarith
  have hs := sum_sq g
  rw [h0] at hs
  obtain ⟨h1, h2, h3⟩ := three_zero hs
  obtain ⟨o0, o1, o2, o3⟩ := c_one
  exact ext_c (h0.trans o0.symm) (h1.trans o1.symm) (h2.trans o2.symm) (h3.trans o3.symm)

theorem comm_iff {A B : SUN 2} : sz (A * B * A⁻¹ * B⁻¹) = 0 ↔ A * B = B * A := by
  rw [sz_eq_zero, mul_inv_eq_one, mul_inv_eq_iff_eq_mul]

theorem vv_le_one (A : SUN 2) : vv A ≤ 1 := by have := sum_sq A; unfold vv; linarith [sq_nonneg (c0 A)]

/-- Two vectors less their parts along a unit vector: Cauchy and Schwarz, with the determinant for the defect. -/
theorem across_le (q1 q2 q3 a1 a2 a3 b1 b2 b3 : ℝ) (hq : q1 ^ 2 + q2 ^ 2 + q3 ^ 2 = 1) :
    ((a1 * b1 + a2 * b2 + a3 * b3) - (q1 * a1 + q2 * a2 + q3 * a3) * (q1 * b1 + q2 * b2 + q3 * b3)) ^ 2 ≤
      ((a1 ^ 2 + a2 ^ 2 + a3 ^ 2) - (q1 * a1 + q2 * a2 + q3 * a3) ^ 2) * ((b1 ^ 2 + b2 ^ 2 + b3 ^ 2) - (q1 * b1 + q2 * b2 + q3 * b3) ^ 2) := by
  have key : ((a1 ^ 2 + a2 ^ 2 + a3 ^ 2) - (q1 * a1 + q2 * a2 + q3 * a3) ^ 2) * ((b1 ^ 2 + b2 ^ 2 + b3 ^ 2) - (q1 * b1 + q2 * b2 + q3 * b3) ^ 2) -
      ((a1 * b1 + a2 * b2 + a3 * b3) - (q1 * a1 + q2 * a2 + q3 * a3) * (q1 * b1 + q2 * b2 + q3 * b3)) ^ 2 =
      (q1 * (a2 * b3 - a3 * b2) - q2 * (a1 * b3 - a3 * b1) + q3 * (a1 * b2 - a2 * b1)) ^ 2 +
        (1 - (q1 ^ 2 + q2 ^ 2 + q3 ^ 2)) * ((a1 ^ 2 + a2 ^ 2 + a3 ^ 2) * (b1 ^ 2 + b2 ^ 2 + b3 ^ 2) - (a1 * b1 + a2 * b2 + a3 * b3) ^ 2) := by ring
  rw [hq, sub_self, zero_mul, add_zero] at key
  have := sq_nonneg (q1 * (a2 * b3 - a3 * b2) - q2 * (a1 * b3 - a3 * b1) + q3 * (a1 * b2 - a2 * b1))
  linarith

/-- The arithmetic of the floor. -/
theorem floor_real {A B α β m s t : ℝ} (s0 : 0 ≤ s) (t0 : 0 ≤ t) (hA : A ≤ 1) (hB : B ≤ 1) (hs : s ^ 2 = 4 * (A - α ^ 2)) (ht : t ^ 2 = 4 * (B - β ^ 2))
    (hm : (m - α * β) ^ 2 ≤ (A - α ^ 2) * (B - β ^ 2)) : 4 * (A * B - m ^ 2) ≤ (s + t) ^ 2 := by
  obtain ⟨p, rfl⟩ : ∃ p, m = α * β + p := ⟨m - α * β, by ring⟩
  rw [add_sub_cancel_left] at hm
  obtain rfl : A = α ^ 2 + s ^ 2 / 4 := by linarith
  obtain rfl : B = β ^ 2 + t ^ 2 / 4 := by linarith
  have hp : |p| ≤ s * t / 4 := by
    refine abs_le_of_sq_le_sq ?_ (by positivity)
    calc p ^ 2 ≤ _ := hm
      _ = _ := by ring
  have hab : |α * β| ≤ 1 := by
    refine abs_le_of_sq_le_sq ?_ zero_le_one
    have h1 : α ^ 2 ≤ 1 := by linarith [sq_nonneg s]
    have h2 : β ^ 2 ≤ 1 := by linarith [sq_nonneg t]
    calc (α * β) ^ 2 = α ^ 2 * β ^ 2 := by ring
      _ ≤ 1 * 1 := mul_le_mul h1 h2 (sq_nonneg _) zero_le_one
      _ = 1 ^ 2 := by ring
  have hx : -(α * β * p) ≤ s * t / 4 := by
    refine (neg_le_abs _).trans ?_
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hab).trans hp
  have f1 : α ^ 2 * t ^ 2 ≤ (1 - s ^ 2 / 4) * t ^ 2 := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg t)
  have f2 : β ^ 2 * s ^ 2 ≤ (1 - t ^ 2 / 4) * s ^ 2 := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg s)
  have f3 : 0 ≤ s ^ 2 * t ^ 2 := by positivity
  have e : 4 * ((α ^ 2 + s ^ 2 / 4) * (β ^ 2 + t ^ 2 / 4) - (α * β + p) ^ 2) = α ^ 2 * t ^ 2 + β ^ 2 * s ^ 2 + s ^ 2 * t ^ 2 / 4 + 8 * -(α * β * p) - 4 * p ^ 2 := by ring
  rw [e]
  linarith [sq_nonneg p]

/-- **The deficits of two cycles add up to at least the commutator of their holonomies**, whatever axis `q` is carried round both. -/
theorem deficit_floor (A B q : SUN 2) (hq : c0 q = 0) : sz (A * B * A⁻¹ * B⁻¹) ≤ sz (q * A * q⁻¹ * A⁻¹) + sz (q * B * q⁻¹ * B⁻¹) := by
  have q1 := vv_of_axis hq
  have hA := comm_sq q A
  have hB := comm_sq q B
  rw [q1, one_mul] at hA hB
  refine (abs_le_of_sq_le_sq' ?_ (add_nonneg (sz_nonneg _) (sz_nonneg _))).2
  rw [comm_sq A B]
  exact floor_real (sz_nonneg _) (sz_nonneg _) (vv_le_one A) (vv_le_one B) hA hB (across_le _ _ _ _ _ _ _ _ _ q1)

/-- **One axis goes round both cycles free exactly when the two holonomies commute.** -/
theorem balanced_pair_iff (A B : SUN 2) : (∃ q : SUN 2, c0 q = 0 ∧ q * A = A * q ∧ q * B = B * q) ↔ A * B = B * A := by
  constructor
  · rintro ⟨q, hq, h1, h2⟩
    have h := deficit_floor A B q hq
    rw [comm_iff.2 h1, comm_iff.2 h2, add_zero] at h
    exact comm_iff.1 (le_antisymm h (sz_nonneg _))
  · intro h
    obtain ⟨q, hq, h1, h2⟩ := common_axis A B le_rfl (comm_iff.2 h).le
    rw [Real.sqrt_zero, mul_zero] at h1 h2
    exact ⟨q, hq, comm_iff.1 (le_antisymm h1 (sz_nonneg _)), comm_iff.1 (le_antisymm h2 (sz_nonneg _))⟩

/-- **The floor for the energies**: carrying any axis round both cycles costs at least half the energy of the commutator. -/
theorem cost_floor (A B q : SUN 2) (hq : c0 q = 0) :
    (1 - c0 (A * B * A⁻¹ * B⁻¹)) / 2 ≤ (1 - c0 (q * A * q⁻¹ * A⁻¹)) + (1 - c0 (q * B * q⁻¹ * B⁻¹)) := by
  have h := pow_le_pow_left₀ (sz_nonneg (A * B * A⁻¹ * B⁻¹)) (deficit_floor A B q hq) 2
  have h1 := sz_sq_c (A * B * A⁻¹ * B⁻¹)
  have h2 := sz_sq_c (q * A * q⁻¹ * A⁻¹)
  have h3 := sz_sq_c (q * B * q⁻¹ * B⁻¹)
  have h4 := add_sq_le (a := sz (q * A * q⁻¹ * A⁻¹)) (b := sz (q * B * q⁻¹ * B⁻¹))
  linarith

/-- **A unit of 't Hooft flux**: when the two holonomies differ by the sign in the two orders, no axis goes round both for less than one, whatever the length of the cycles. -/
theorem flux_floor (A B q : SUN 2) (hq : c0 q = 0) (h : c0 (A * B * A⁻¹ * B⁻¹) = -1) :
    1 ≤ (1 - c0 (q * A * q⁻¹ * A⁻¹)) + (1 - c0 (q * B * q⁻¹ * B⁻¹)) := by
  have := cost_floor A B q hq
  rw [h] at this
  linarith

end RH.CarriedColour

end

#print axioms RH.CarriedColour.deficit_floor
#print axioms RH.CarriedColour.balanced_pair_iff
#print axioms RH.CarriedColour.cost_floor
#print axioms RH.CarriedColour.flux_floor
