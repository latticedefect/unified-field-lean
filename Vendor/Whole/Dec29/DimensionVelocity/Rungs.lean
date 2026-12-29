import Vendor.Whole.Dec29.DimensionVelocity.Spread
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.NumberTheory.Real.GoldenRatio

/-!
# Half kept, half hidden: the typical velocity is a unit exactly in dimensions 2, 4 and 8

A projection that keeps half of `D` dimensions has mean velocity `0` and mean square velocity `2/(D + 2)` (`Spread.lean`, `mean_sq_half`). So its
typical velocity is `typ D = √(2/(D + 2))`. The Doppler factor of a velocity is `doppler v = (1 + v)/(1 − v)`; on the velocity of a pair it is
the ratio of the pair (`doppler_velocity`), and its rapidity `½ log` is that of the velocity (`tanh_rapidity_doppler`).

* **`doppler_add_inv`**: `doppler (typ D) + 1/doppler (typ D) = 2 + 8/D`. **`sinh_typ`**: at the rapidity `η` of `typ D`, `sinh η = √(2/D)`.
* **`unit_iff`**: the Doppler factor and its inverse are both algebraic integers exactly when `D` divides `8`. **`unit_even`**: for even `D`, exactly
  for `D = 2, 4, 8`. **`typical_unit`**: the same on the vectors: for any vectors with the sphere's second and fourth moments and any projection that
  keeps half, the Doppler factor of the root mean square velocity is a unit exactly in dimensions 2, 4, 8.
* The three units: **`doppler_two`** `(1 + √2)²`, **`doppler_four`** `2 + √3`, **`doppler_eight`** `φ²`, in `ℚ(√2)`, `ℚ(√3)`, `ℚ(√5)`; the rapidity at 8 is
  `log φ` (`rapidity_eight`).
* **`ladder_unit`**: on the lengths `2^m` of the doubling ladder `ℤ², D₄, E₈, BW₁₆, BW₃₂, …` (`RH.DoublingLadder.doubling_ladder`) it is a unit
  exactly for `m ≤ 3`: the units stop at the length of `E₈`.
* `doppler_six`: at `D = 6` the factor is the whole number `3`. It is an algebraic integer and not a unit, which is why `unit_iff` asks for both.

**Test for triviality.** Once `mean_sq_half` is known the condition is "`8/D` is a whole number", one line of arithmetic; what is not by construction is
that the number is `8/D`, from the fourth moment of the sphere. The theorem singles out the dimensions 2, 4, 8 and gives no reason that involves the lattices;
that they are the lengths of the first three lattices of the ladder is an observation (`ladder_unit`).
-/

set_option autoImplicit false

noncomputable section

namespace RH.DimensionVelocity

open Finset Matrix YangMills.SurfaceGravity RH.BoostRotation
open scoped goldenRatio

/-! ## 1. The Doppler factor -/

/-- The Doppler factor of a velocity. -/
def doppler (v : ℝ) : ℝ := (1 + v) / (1 - v)

/-- On the velocity of a pair it is the ratio of the pair. -/
theorem doppler_velocity {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : doppler (velocity x y) = x / y := by
  have h : x + y ≠ 0 := (add_pos hx hy).ne'
  have e1 : 1 + (x - y) / (x + y) = 2 * x / (x + y) := by field_simp; ring
  have e2 : 1 - (x - y) / (x + y) = 2 * y / (x + y) := by field_simp; ring
  rw [doppler, velocity, e1, e2, div_div_div_cancel_right₀ h, mul_div_mul_left _ _ two_ne_zero]

theorem doppler_pos {v : ℝ} (h0 : -1 < v) (h1 : v < 1) : 0 < doppler v := div_pos (by linarith) (by linarith)

/-- The rapidity of the Doppler factor is the rapidity of the velocity. -/
theorem tanh_rapidity_doppler {v : ℝ} (h0 : -1 < v) (h1 : v < 1) : Real.tanh (rapidity (doppler v)) = v := by
  rw [tanh_rapidity (doppler_pos h0 h1), doppler]
  have h : 1 - v ≠ 0 := by linarith
  field_simp
  ring

/-! ## 2. The typical velocity -/

/-- The root mean square velocity of a projection that keeps half of `D` dimensions. -/
def typ (D : ℝ) : ℝ := √(2 / (D + 2))

theorem typ_sq {D : ℝ} (hD : 0 < D) : typ D ^ 2 = 2 / (D + 2) := Real.sq_sqrt (by positivity)

theorem typ_nonneg (D : ℝ) : 0 ≤ typ D := Real.sqrt_nonneg _

theorem typ_lt_one {D : ℝ} (hD : 0 < D) : typ D < 1 := by
  rw [typ, Real.sqrt_lt' one_pos, one_pow, div_lt_one (by linarith)]
  linarith

theorem doppler_typ_pos {D : ℝ} (hD : 0 < D) : 0 < doppler (typ D) :=
  doppler_pos (by linarith [typ_nonneg D]) (typ_lt_one hD)

/-- **The Doppler factor and its inverse add up to `2 + 8/D`.** -/
theorem doppler_add_inv {D : ℝ} (hD : 0 < D) : doppler (typ D) + (doppler (typ D))⁻¹ = 2 + 8 / D := by
  have h1 : 1 - typ D ≠ 0 := by linarith [typ_lt_one hD]
  have h2 : 1 + typ D ≠ 0 := by linarith [typ_nonneg D]
  have hs := typ_sq hD
  have e : doppler (typ D) + (doppler (typ D))⁻¹ = 2 * (1 + typ D ^ 2) / (1 - typ D ^ 2) := by
    rw [doppler, inv_div, show 1 - typ D ^ 2 = (1 - typ D) * (1 + typ D) by ring]
    field_simp
    ring
  rw [e, hs]
  have h3 : D + 2 ≠ 0 := by linarith
  rw [show 1 - 2 / (D + 2) = D / (D + 2) by field_simp; ring]
  field_simp
  ring

/-- **At the rapidity of the typical velocity `sinh` is `√(2/D)`.** -/
theorem sinh_typ {D : ℝ} (hD : 0 < D) : Real.sinh (rapidity (doppler (typ D))) = √(2 / D) := by
  set η := rapidity (doppler (typ D)) with hη
  have ht : Real.tanh η = typ D := tanh_rapidity_doppler (by linarith [typ_nonneg D]) (typ_lt_one hD)
  have hc := Real.cosh_pos η
  have hs : Real.sinh η = typ D * Real.cosh η := by rw [← ht, Real.tanh_eq_sinh_div_cosh]; field_simp
  have h0 : 0 ≤ Real.sinh η := by rw [hs]; exact mul_nonneg (typ_nonneg D) hc.le
  have h1 := Real.cosh_sq η
  have h2 : Real.sinh η ^ 2 = 2 / (D + 2) * (Real.sinh η ^ 2 + 1) := by rw [← h1, ← typ_sq hD, hs]; ring
  have h3 : Real.sinh η ^ 2 = 2 / D := by
    have h4 : D + 2 ≠ 0 := by linarith
    field_simp at h2 ⊢
    linarith
  rw [← h3, Real.sqrt_sq h0]

/-! ## 3. The units -/

/-- A real number whose sum with its inverse is a whole number is an algebraic integer. -/
theorem integral_of_add_inv {t : ℝ} (ht : t ≠ 0) {k : ℤ} (h : t + t⁻¹ = k) : IsIntegral ℤ t := by
  refine ⟨Polynomial.X ^ 2 - Polynomial.C k * Polynomial.X + Polynomial.C 1, by monicity!, ?_⟩
  simp only [Polynomial.eval₂_add, Polynomial.eval₂_sub, Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_C]
  simp only [algebraMap_int_eq, eq_intCast, Int.cast_one, ← h]
  field_simp
  ring

/-- **The typical Doppler factor is a unit exactly when `D` divides `8`.** -/
theorem unit_iff {D : ℕ} (hD : 0 < D) : (IsIntegral ℤ (doppler (typ D)) ∧ IsIntegral ℤ (doppler (typ D))⁻¹) ↔ D ∣ 8 := by
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  have hsum := doppler_add_inv hD'
  constructor
  · rintro ⟨h1, h2⟩
    have h := h1.add h2
    rw [hsum, show (2 + 8 / (D : ℝ)) = algebraMap ℚ ℝ (2 + 8 / D) by simp, isIntegral_algebraMap_iff (algebraMap ℚ ℝ).injective,
      IsIntegrallyClosed.isIntegral_iff] at h
    obtain ⟨k, hk⟩ := h
    have hDq : (D : ℚ) ≠ 0 := by exact_mod_cast hD.ne'
    have e : ((k - 2) * D : ℤ) = 8 := by
      have : ((k : ℚ) - 2) * D = 8 := by
        rw [show (k : ℚ) = 2 + 8 / D from by simpa using hk]
        field_simp
        ring
      exact_mod_cast this
    exact Int.natCast_dvd_natCast.1 ⟨k - 2, by push_cast; linarith⟩
  · rintro ⟨m, hm⟩
    have e : doppler (typ D) + (doppler (typ D))⁻¹ = ((2 + m : ℤ) : ℝ) := by
      rw [hsum]
      have : (8 : ℝ) = D * m := by exact_mod_cast hm
      rw [this]
      push_cast
      field_simp
    have h0 := (doppler_typ_pos hD').ne'
    exact ⟨integral_of_add_inv h0 e, integral_of_add_inv (inv_ne_zero h0) (by rw [inv_inv, add_comm]; exact e)⟩

/-- **For even `D`: exactly in dimensions 2, 4 and 8.** -/
theorem unit_even {D : ℕ} (hD : 0 < D) (h2 : Even D) :
    (IsIntegral ℤ (doppler (typ D)) ∧ IsIntegral ℤ (doppler (typ D))⁻¹) ↔ D = 2 ∨ D = 4 ∨ D = 8 := by
  rw [unit_iff hD]
  constructor
  · intro h
    have hle : D ≤ 8 := Nat.le_of_dvd (by norm_num) h
    interval_cases D <;> revert h h2 <;> decide
  · rintro (rfl | rfl | rfl) <;> decide

/-- **On the vectors.** For vectors with the second and fourth moments of the sphere and a projection that keeps half of the dimensions, the Doppler
factor of the root mean square velocity is a unit exactly in dimensions 2, 4 and 8. -/
theorem typical_unit {ι : Type*} {n : ℕ} {S : Finset ι} {x : ι → Fin n → ℝ} {r : ℝ} (h : Round4 S x r) (hS : S.Nonempty) (hr : 0 < r)
    {P : Matrix (Fin n) (Fin n) ℝ} (hP : IsOrthProj P) (hhalf : P.rank = (1 - P).rank) :
    √((∑ i ∈ S, vel P (x i) ^ 2) / S.card) = typ n ∧
      ((IsIntegral ℤ (doppler √((∑ i ∈ S, vel P (x i) ^ 2) / S.card)) ∧ IsIntegral ℤ (doppler √((∑ i ∈ S, vel P (x i) ^ 2) / S.card))⁻¹) ↔
        n = 2 ∨ n = 4 ∨ n = 8) := by
  have e : √((∑ i ∈ S, vel P (x i) ^ 2) / S.card) = typ n := by rw [(mean_sq_half h hS hr hP hhalf).2, typ]
  refine ⟨e, ?_⟩
  rw [e]
  have hn : 0 < n := by exact_mod_cast h.pos hS hr
  refine unit_even hn ⟨P.rank, ?_⟩
  have := hP.rank_add
  rw [← hhalf] at this
  exact_mod_cast this.symm

/-- **On the ladder.** At the lengths `2^m` of the doubling ladder the typical Doppler factor is a unit exactly for `m ≤ 3`. -/
theorem ladder_unit (m : ℕ) :
    (IsIntegral ℤ (doppler (typ ((2 ^ m : ℕ) : ℝ))) ∧ IsIntegral ℤ (doppler (typ ((2 ^ m : ℕ) : ℝ)))⁻¹) ↔ m ≤ 3 := by
  rw [unit_iff (by positivity), show (8 : ℕ) = 2 ^ 3 by norm_num, Nat.pow_dvd_pow_iff_le_right (by norm_num)]

/-! ## 4. The three units -/

/-- The Doppler factor of `1/√N`. -/
theorem doppler_inv_sqrt {N : ℝ} (hN : 1 < N) : doppler (1 / √N) = (√N + 1) ^ 2 / (N - 1) := by
  have h1 : 1 < √N := by rw [Real.lt_sqrt zero_le_one]; simpa using hN
  have h2 : √N * √N = N := Real.mul_self_sqrt (by linarith)
  have h3 : √N - 1 ≠ 0 := by linarith
  have h4 : N - 1 ≠ 0 := by linarith
  have h5 : √N ≠ 0 := by linarith
  have e : doppler (1 / √N) = (√N + 1) / (√N - 1) := by rw [doppler]; field_simp
  rw [e, div_eq_div_iff h3 h4]
  linear_combination (-(√N + 1)) * h2

theorem typ_two : typ 2 = 1 / √2 := by rw [typ, show (2 : ℝ) / (2 + 2) = 1 / 2 by norm_num, Real.sqrt_div zero_le_one, Real.sqrt_one]

theorem typ_four : typ 4 = 1 / √3 := by rw [typ, show (2 : ℝ) / (4 + 2) = 1 / 3 by norm_num, Real.sqrt_div zero_le_one, Real.sqrt_one]

theorem typ_eight : typ 8 = 1 / √5 := by rw [typ, show (2 : ℝ) / (8 + 2) = 1 / 5 by norm_num, Real.sqrt_div zero_le_one, Real.sqrt_one]

/-- Dimension 2: the unit `(1 + √2)²` of `ℚ(√2)`. -/
theorem doppler_two : doppler (typ 2) = (1 + √2) ^ 2 := by
  rw [typ_two, doppler_inv_sqrt (by norm_num)]
  norm_num
  ring

/-- Dimension 4: the unit `2 + √3` of `ℚ(√3)`. -/
theorem doppler_four : doppler (typ 4) = 2 + √3 := by
  have h : √3 * √3 = (3 : ℝ) := Real.mul_self_sqrt (by norm_num)
  rw [typ_four, doppler_inv_sqrt (by norm_num)]
  linear_combination (1 / 2 : ℝ) * h

/-- **Dimension 8: the unit `φ²` of `ℚ(√5)`.** -/
theorem doppler_eight : doppler (typ 8) = φ ^ 2 := by
  rw [typ_eight, doppler_inv_sqrt (by norm_num), Real.goldenRatio]
  ring

/-- **In dimension 8 the rapidity of the typical velocity is `log φ`.** -/
theorem rapidity_eight : rapidity (doppler (typ 8)) = Real.log φ := by
  rw [doppler_eight, rapidity, Real.log_pow]
  push_cast
  ring

/-- Dimension 6: the factor is `3`, an algebraic integer that is not a unit. -/
theorem doppler_six : doppler (typ 6) = 3 ∧ ¬ IsIntegral ℤ (doppler (typ 6))⁻¹ := by
  have h : typ 6 = 1 / 2 := by
    rw [typ, show (2 : ℝ) / (6 + 2) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have e : doppler (typ 6) = 3 := by rw [h, doppler]; norm_num
  refine ⟨e, fun hi => ?_⟩
  have h3 : IsIntegral ℤ (doppler (typ ((6 : ℕ) : ℝ))) := by
    rw [show ((6 : ℕ) : ℝ) = 6 by norm_num, e]
    exact_mod_cast (isIntegral_algebraMap (R := ℤ) (A := ℝ) (x := 3))
  have := (unit_iff (D := 6) (by norm_num)).1 ⟨h3, by rw [show ((6 : ℕ) : ℝ) = 6 by norm_num]; exact hi⟩
  revert this
  decide

end RH.DimensionVelocity
