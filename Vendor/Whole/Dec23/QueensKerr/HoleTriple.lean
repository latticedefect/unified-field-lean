import Vendor.Whole.Dec23.QueensKerr.RungDimension
import Vendor.Whole.Dec18.TurokCmHartnollMp.CornerSeam
import Vendor.Nov03.TriangleFamily
import Vendor.Nov01.E8Arithmetic
import OAI.NumberTheory.Beal.Main

/-!
# The triple of the extremal hole, and Beal

The extremal hole with equal spins in `2k + 4` spacetime dimensions carries three whole numbers (`hole_triple`): its `k + 1` rotation
planes, one less than that, and the ratio `a²/R² = 2k + 1` of its spin to its horizon. They satisfy `k + (k + 1) = 2k + 1`, and `k`,
`k + 1` are coprime. In dimensions `6, 8, 10, 12` they are `(1, 2, 3)`, `(2, 3, 5)`, `(3, 4, 7)`, `(4, 5, 9)`.

Read as the orders of a triangle and as the exponents of `x^k + y^(k+1) = z^(2k+1)`:

* **The triangle is spherical up to dimension 8** (`triple_area_neg_iff`), and hyperbolic from dimension 10 on
  (`triple_hyperbolic_iff`), in the groups of `RH.TriangleFamily`.
* **Coprime solutions exist up to dimension 8** (`triple_solution_iff`): `7 + 1² = 2³` and `654² + 127³ = 19⁵`; from dimension 10 on
  Beal's theorem (`OAI.NumberTheory.Beal.conjecture`) leaves none.
* **All three numbers are prime in dimension 8 only** (`triple_prime_iff`).
* So above dimension 6 the eight-dimensional cell is singled out three ways (`cell_tfae`).
* **The cell's triple is the icosahedral one** (`cell_icosahedral`): `2, 3, 5` are the orders above `1` of the 120 unit icosians modulo
  `±1` (`RH.IcosianCorners`), the area of the triangle is `−π/15`, and `2 · 3 · 5 = 30` is the order of the Coxeter element of `E₈`
  (`RH.Connect.E8Arithmetic`).

The hole gives the three numbers. That they are the exponents of the equation is a reading. `HorizonMap.lean` gives the cell another way
to the exponents `2, 3, 5`, through its horizon equation and the icosians, with two cited theorems on the way.

On the proof path: joins the holes of `MyersPerryErgo.lean` to Beal's theorem, the icosians and the triangle groups.
-/

set_option autoImplicit false

namespace RH.QueensKerr

open RH.TriangleFamily

/-! ## The three numbers of the hole -/

/-- **The hole's three numbers**: in `2k + 4` dimensions there are `k + 1` planes; the horizon is cold exactly when
`a²/R² = 2k + 1`; and `k + (k + 1) = 2k + 1` with `k`, `k + 1` coprime. -/
theorem hole_triple (k : ℕ) :
    RH.GluedGenus.rotationPlanes (2 * k + 4) = k + 1 ∧
      (∀ R a : ℝ, 0 < R → (mpKappa k R a = 0 ↔ a ^ 2 / R ^ 2 = (2 * k + 1 : ℕ))) ∧
      k + (k + 1) = 2 * k + 1 ∧ Nat.Coprime k (k + 1) := by
  refine ⟨(partner_planes k).1, fun R a hR => ?_, by omega, by simp⟩
  have h1 : 2 * R * (R ^ 2 + a ^ 2) ≠ 0 := by positivity
  rw [mpKappa, div_eq_zero_iff, or_iff_left h1, div_eq_iff (by positivity), sub_eq_zero]
  push_cast
  exact eq_comm

/-! ## The triangle -/

theorem invOrd_natCast (n : ℕ) : invOrd (n : ℕ∞) = 1 / (n : ℝ) := by simp [invOrd]

/-- The sum of the reciprocals passes `1` exactly for `k ≤ 2`, and is never `1`. -/
theorem triple_reciprocals {k : ℕ} (hk : 1 ≤ k) :
    (k ≤ 2 → (1 : ℝ) < 1 / (k : ℝ) + 1 / ((k + 1 : ℕ) : ℝ) + 1 / ((2 * k + 1 : ℕ) : ℝ)) ∧
      (3 ≤ k → 1 / (k : ℝ) + 1 / ((k + 1 : ℕ) : ℝ) + 1 / ((2 * k + 1 : ℕ) : ℝ) < 1) := by
  constructor
  · intro h
    interval_cases k <;> norm_num
  · intro h
    have h3 : (3 : ℝ) ≤ k := by exact_mod_cast h
    push_cast
    have a1 : 1 / (k : ℝ) ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) h3
    have a2 : 1 / ((k : ℝ) + 1) ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) (by linarith)
    have a3 : 1 / (2 * (k : ℝ) + 1) ≤ 1 / 7 := one_div_le_one_div_of_le (by norm_num) (by linarith)
    linarith

/-- **The triangle of the hole is spherical exactly up to dimension 8**: its area formula is negative iff `k ≤ 2`. -/
theorem triple_area_neg_iff {k : ℕ} (hk : 1 ≤ k) :
    groupArea (k : ℕ∞) ((k + 1 : ℕ) : ℕ∞) ((2 * k + 1 : ℕ) : ℕ∞) < 0 ↔ k ≤ 2 := by
  have hp := Real.pi_pos
  obtain ⟨h1, h2⟩ := triple_reciprocals hk
  rw [groupArea, invOrd_natCast, invOrd_natCast, invOrd_natCast]
  constructor
  · intro h
    by_contra hc
    have := h2 (by omega)
    have : 0 < 2 * Real.pi * (1 - 1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ) - 1 / ((2 * k + 1 : ℕ) : ℝ)) :=
      mul_pos (by positivity) (by linarith)
    linarith
  · intro h
    have := h1 h
    exact mul_neg_of_pos_of_neg (by positivity) (by linarith)

/-- **It is hyperbolic exactly from dimension 10 on.** -/
theorem triple_hyperbolic_iff {k : ℕ} (hk : 1 ≤ k) :
    (TriType.mk (k : ℕ∞) ((k + 1 : ℕ) : ℕ∞) ((2 * k + 1 : ℕ) : ℕ∞)).IsHyperbolic ↔ 3 ≤ k := by
  obtain ⟨h1, h2⟩ := triple_reciprocals hk
  constructor
  · rintro ⟨-, -, -, h⟩
    by_contra hc
    have := h1 (by omega)
    simp only [invOrd_natCast] at h
    linarith
  · intro h
    refine ⟨?_, ?_, ?_, ?_⟩
    · show (2 : ℕ∞) ≤ (k : ℕ∞); exact_mod_cast (by omega : 2 ≤ k)
    · show (2 : ℕ∞) ≤ ((k + 1 : ℕ) : ℕ∞); exact_mod_cast (by omega : 2 ≤ k + 1)
    · show (2 : ℕ∞) ≤ ((2 * k + 1 : ℕ) : ℕ∞); exact_mod_cast (by omega : 2 ≤ 2 * k + 1)
    · simp only [invOrd_natCast]; exact h2 h

/-! ## The equation -/

/-- **Coprime solutions of `a^k + b^(k+1) = c^(2k+1)` exist exactly up to dimension 8**: `7 + 1² = 2³` for `k = 1`,
`654² + 127³ = 19⁵` for `k = 2`, and none for `k ≥ 3`, by Beal's theorem. -/
theorem triple_solution_iff {k : ℕ} (hk : 1 ≤ k) :
    (∃ a b c : ℕ, 0 < a ∧ 0 < b ∧ 0 < c ∧ Nat.Coprime a b ∧ a ^ k + b ^ (k + 1) = c ^ (2 * k + 1)) ↔ k ≤ 2 := by
  constructor
  · rintro ⟨a, b, c, ha, hb, hc, hab, h⟩
    by_contra hk2
    obtain ⟨p, hp, h1, h2, -⟩ := OAI.NumberTheory.Beal.conjecture a b c k (k + 1) (2 * k + 1) ha hb hc (by omega) (by omega)
      (by omega) h
    exact hp.one_lt.ne' (Nat.dvd_one.1 (hab ▸ Nat.dvd_gcd h1 h2))
  · intro h
    interval_cases k
    · exact ⟨7, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨654, 127, 19, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- **All three numbers are prime in dimension 8 only.** -/
theorem triple_prime_iff (k : ℕ) : (k.Prime ∧ (k + 1).Prime ∧ (2 * k + 1).Prime) ↔ k = 2 := by
  constructor
  · rintro ⟨h1, h2, -⟩
    rcases h1.eq_two_or_odd' with h | h
    · exact h
    · have h3 := (h2.even_iff).1 h.add_one
      have := h1.two_le
      omega
  · rintro rfl; norm_num

/-! ## The cell -/

/-- **The eight-dimensional cell singled out**: for `k ≥ 2`, dimension `8` and above, these are the same: the dimension is `8`; the three
numbers are prime; the triangle is spherical; the equation has a coprime solution. -/
theorem cell_tfae {k : ℕ} (hk : 2 ≤ k) :
    List.TFAE [2 * k + 4 = 8, k.Prime ∧ (k + 1).Prime ∧ (2 * k + 1).Prime,
      groupArea (k : ℕ∞) ((k + 1 : ℕ) : ℕ∞) ((2 * k + 1 : ℕ) : ℕ∞) < 0,
      ∃ a b c : ℕ, 0 < a ∧ 0 < b ∧ 0 < c ∧ Nat.Coprime a b ∧ a ^ k + b ^ (k + 1) = c ^ (2 * k + 1)] := by
  tfae_have 1 ↔ 2 := by rw [triple_prime_iff]; omega
  tfae_have 1 ↔ 3 := by rw [triple_area_neg_iff (by omega)]; omega
  tfae_have 1 ↔ 4 := by rw [triple_solution_iff (by omega)]; omega
  tfae_finish

/-- **The cell's triple is the icosahedral one**: at `k = 2` the numbers are `2, 3, 5`; every unit icosian has order `1, 2, 3` or `5`
modulo `±1`, with `30, 40, 48` units of the orders `2, 3, 5`; the triangle's area is `−π/15`; and `2 · 3 · 5` is the order of the
Coxeter element of `E₈`. -/
theorem cell_icosahedral :
    ((2, 2 + 1, 2 * 2 + 1) : ℕ × ℕ × ℕ) = (2, 3, 5) ∧
    (∀ u ∈ GoldenIcosian.units, RH.IcosianCorners.ordPM u = 1 ∨ RH.IcosianCorners.ordPM u = 2 ∨
      RH.IcosianCorners.ordPM u = 3 ∨ RH.IcosianCorners.ordPM u = 5) ∧
    ((GoldenIcosian.units.filter fun u => RH.IcosianCorners.ordPM u == 2).length = 30 ∧
      (GoldenIcosian.units.filter fun u => RH.IcosianCorners.ordPM u == 3).length = 40 ∧
      (GoldenIcosian.units.filter fun u => RH.IcosianCorners.ordPM u == 5).length = 48) ∧
    groupArea 2 3 5 = -(Real.pi / 15) ∧ 2 * 3 * 5 = orderOf RH.Connect.E8Arithmetic.coxE8 :=
  ⟨rfl, fun u hu => (RH.CornerSeam.orders_235.2.2.2 u hu).1, RH.IcosianCorners.census.2, groupArea_icosahedral_vendored,
    RH.Connect.E8Arithmetic.coxE8_orderOf_vendored.symm⟩

end RH.QueensKerr
