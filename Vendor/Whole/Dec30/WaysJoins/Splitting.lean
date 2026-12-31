import Vendor.Whole.Dec25.HurwitzWalk.Equidistribution
import Vendor.Whole.Dec25.SpinCharacters.Table

/-!
# What a gravitational wave feels of the lattice, and its Frobenius

Tom, 2026-12-30: "see if we can use the mechanism of number theory frobiewus and get to the physics".

On the lattice a long gravitational wave does not run at one speed. The two shapes of the wave run at `1 + c q²` and `1 − c q²` times the speed of light, `q` its wave number, and `c` depends on the direction. This file has the algebra of that `c`. That the waves run so is proved in `WaveSpeed.lean` (`waves_part`, `speeds_near`, `split_spinor`).

**Computed first, and now proved.** A free wave of the curvature of the ways, `wayCurv ψ = 0` with a frequency in place of the wave number along time, has `ω = q (1 ± c q²)` to this order, with `c = |a⁸ + 14 a⁴b⁴ + b⁸| / 12`, where `(a, b)`, of length 1, is the spinor of the direction of the wave: `1/12` along an axis of space, `1/16` along a diagonal of a face, `0` along a diagonal of the cube. (By two programs, in eight directions, to three digits.)

**Used by name.** `RH.EichlerHurwitz.qmat`, `invDim_checks`; `RH.EichlerLink.eichler_link_one`; `RH.SpinCharacters.heckeTr_eight_two`, `heckeTr_eight_three` (the form is `RH.SpinCharacters.eigenform_eight`); `RH.HurwitzWalk.equidistribution_eight_three`.

* `across`, **`across_fourth`**: the complex direction `m` across a ray, `Σ mᵢ² = 0`, has `Σ mᵢ⁴ = 2 (a⁸ + 14 a⁴b⁴ + b⁸)`. So the form is what the axes of the lattice can tell of a wave of one handedness.
* **`eighth_kept`**: the 24 symmetries of the curve at 2 leave the form as it is. **`eighth_frobenius`**: Frobenius at 2 multiplies it by 16.
* **`eighth_eigenform`**: it is the only form of the eighth degree that they keep, and the sums over the stars of Hurwitz's quaternions are 24 times the coefficients of the eigenform of weight 10 on `Γ₀(2)`: `16` at 2, `−156` at 3.
* **`eighth_washed`**: along the powers of 3 the mean over a star goes to 0.

**What it teaches.** The number theory of the ways comes out in something one could measure in such a world: the two shapes of a gravitational wave part. How much, in which direction, is one polynomial, and it is the one that Hurwitz's units keep at spin 4, on which Hecke's operators act by the numbers of a form of weight 10.

**Triviality check.** `across_fourth` is an identity of polynomials. That `a⁸ + 14 a⁴b⁴ + b⁸` belongs to the symmetries of the cube is Klein's. The join is with the lattice's waves, and that is in `WaveSpeed.lean`. The 16 of `eighth_frobenius` is the scale of a quaternion of norm 2 in the eighth degree, `2⁴`; the direction it turns to has the same `c`.
**What it is not.** A statement on the world. The size is that of the lattice, `q²` in units of its links.
-/

set_option autoImplicit false

attribute [-instance] Classical.decEq
attribute [local instance 10000] instDecidableEqFin

open scoped Classical Quaternion

noncomputable section

namespace RH.WaysJoins

open Matrix Finset RH.DLadder.Four RH.EichlerHurwitz CongruenceSubgroup UpperHalfPlane ModularFormClass RH.EichlerLink RH.HurwitzWalk

/-- The form of the eighth degree in the two numbers of a spinor. -/
def eighth (a b : ℂ) : ℂ := a ^ 8 + 14 * a ^ 4 * b ^ 4 + b ^ 8

/-- The complex direction across a ray that the spinor `(a, b)` makes: its real and imaginary parts are at right angles to the ray and to each other. -/
def across (a b : ℂ) : Fin 3 → ℂ := ![a ^ 2 - b ^ 2, Complex.I * (a ^ 2 + b ^ 2), -2 * a * b]

/-- `Σ mᵢ² = 0`, and **`Σ mᵢ⁴` is twice the form**: what the axes of the lattice can tell of a wave of one handedness. -/
theorem across_fourth (a b : ℂ) : ∑ i, across a b i ^ 2 = 0 ∧ ∑ i, across a b i ^ 4 = 2 * eighth a b := by
  have i2 : Complex.I ^ 2 = -1 := Complex.I_sq
  have e : ∀ k, ∑ i, across a b i ^ k = (a ^ 2 - b ^ 2) ^ k + (Complex.I * (a ^ 2 + b ^ 2)) ^ k + (-2 * a * b) ^ k := fun k => by rw [Fin.sum_univ_three]; rfl
  constructor
  · rw [e]; linear_combination (a ^ 2 + b ^ 2) ^ 2 * i2
  · rw [e, eighth]; linear_combination (a ^ 2 + b ^ 2) ^ 4 * (Complex.I ^ 2 - 1) * i2

/-- A quaternion `q = r + s i + t j + u k` on a spinor, by `RH.EichlerHurwitz.qmat`. -/
theorem qmat_vec (q : ℍ[ℚ]) (a b : ℂ) : qmat q *ᵥ ![a, b] = ![(q.re + q.imI * Complex.I) * a + (q.imJ + q.imK * Complex.I) * b, (-q.imJ + q.imK * Complex.I) * a + (q.re - q.imI * Complex.I) * b] := by
  have m : ∀ r s : ℝ, (⟨r, s⟩ : ℂ) = r + s * Complex.I := fun r s => Complex.mk_eq_add_mul_I r s
  have q0 : qmat q = qmatFun q := rfl
  funext i; fin_cases i <;> simp [q0, qmatFun, Matrix.mulVec, dotProduct, Fin.sum_univ_two, m] <;> ring_nf <;> simp

/-- The form after a quaternion has acted on the spinor. -/
def carried (q : ℍ[ℚ]) (a b : ℂ) : ℂ := eighth ((qmat q *ᵥ ![a, b]) 0) ((qmat q *ᵥ ![a, b]) 1)

theorem carried_eq (q : ℍ[ℚ]) (a b : ℂ) : carried q a b = eighth ((q.re + q.imI * Complex.I) * a + (q.imJ + q.imK * Complex.I) * b) ((-q.imJ + q.imK * Complex.I) * a + (q.re - q.imI * Complex.I) * b) := by
  rw [carried, qmat_vec]; rfl

/-- **The form is one that the 24 symmetries of the curve leave as it is**: `i`, `j` and `ω = (1 + i + j + k)/2`, which make them all, do not change it. -/
theorem eighth_kept (q : ℍ[ℚ]) (h : (q.re = 0 ∧ q.imI = 1 ∧ q.imJ = 0 ∧ q.imK = 0) ∨ (q.re = 0 ∧ q.imI = 0 ∧ q.imJ = 1 ∧ q.imK = 0) ∨ (q.re = 1 / 2 ∧ q.imI = 1 / 2 ∧ q.imJ = 1 / 2 ∧ q.imK = 1 / 2)) (a b : ℂ) : carried q a b = eighth a b := by
  have i2 : Complex.I ^ 2 = -1 := Complex.I_sq
  have p : (1 + Complex.I) ^ 4 = -4 := by linear_combination (Complex.I ^ 2 + 4 * Complex.I + 5) * i2
  have m : (1 - Complex.I) ^ 4 = -4 := by linear_combination (Complex.I ^ 2 - 4 * Complex.I + 5) * i2
  rcases h with ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩ <;> rw [carried_eq, h0, h1, h2, h3]
  · have i4 : Complex.I ^ 4 = 1 := Complex.I_pow_four
    rw [eighth, eighth]; push_cast; linear_combination (a ^ 8 * (Complex.I ^ 4 + 1) + b ^ 8 * (Complex.I ^ 4 + 1) + 14 * a ^ 4 * b ^ 4 * (Complex.I ^ 4 + 1)) * i4
  · rw [eighth, eighth]; push_cast; ring
  · have e : eighth (((1 / 2 : ℚ) + (1 / 2 : ℚ) * Complex.I) * a + ((1 / 2 : ℚ) + (1 / 2 : ℚ) * Complex.I) * b) ((-(1 / 2 : ℚ) + (1 / 2 : ℚ) * Complex.I) * a + ((1 / 2 : ℚ) - (1 / 2 : ℚ) * Complex.I) * b)
        = ((1 + Complex.I) ^ 4 * (1 + Complex.I) ^ 4 * (a + b) ^ 8 + 14 * ((1 + Complex.I) ^ 4 * (1 - Complex.I) ^ 4) * (a + b) ^ 4 * (a - b) ^ 4 + (1 - Complex.I) ^ 4 * (1 - Complex.I) ^ 4 * (a - b) ^ 8) / 256 := by rw [eighth]; push_cast; ring
    rw [e, p, m, eighth]; ring

/-- **Frobenius at 2 multiplies it by 16**: the way `1 + i`, of norm 2, and so with `eighth_kept` every way. -/
theorem eighth_frobenius (q : ℍ[ℚ]) (h : q.re = 1 ∧ q.imI = 1 ∧ q.imJ = 0 ∧ q.imK = 0) (a b : ℂ) : carried q a b = 16 * eighth a b := by
  have i2 : Complex.I ^ 2 = -1 := Complex.I_sq
  have p : (1 + Complex.I) ^ 4 = -4 := by linear_combination (Complex.I ^ 2 + 4 * Complex.I + 5) * i2
  have m : (1 - Complex.I) ^ 4 = -4 := by linear_combination (Complex.I ^ 2 - 4 * Complex.I + 5) * i2
  obtain ⟨h0, h1, h2, h3⟩ := h
  have e : carried q a b = (1 + Complex.I) ^ 4 * (1 + Complex.I) ^ 4 * a ^ 8 + 14 * ((1 + Complex.I) ^ 4 * (1 - Complex.I) ^ 4) * a ^ 4 * b ^ 4 + (1 - Complex.I) ^ 4 * (1 - Complex.I) ^ 4 * b ^ 8 := by
    rw [carried_eq, h0, h1, h2, h3, eighth]; push_cast; ring
  rw [e, p, m, eighth]; ring

/-- **It is the only one, and its numbers at the primes are those of a form of weight 10**: the symmetries keep one form of the eighth degree, and the sums over the stars are 24 times the coefficients of one eigenform of weight 10 on `Γ₀(2)`, `16` at 2, as `eighth_frobenius` has it, and `−156` at 3. -/
theorem eighth_eigenform : invDim 8 = 1 ∧ ∃ g : CuspForm (Gamma0 2) (((8 : ℕ) : ℤ) + 2), IsNormalizedEigenformWt (((8 : ℕ) : ℤ) + 2) 2 g ∧ (∀ m, (heckeTr 8 m : ℂ) = 24 * (qExpansion 1 g).coeff m) ∧ (qExpansion 1 g).coeff 2 = 16 ∧ (qExpansion 1 g).coeff 3 = -156 := by
  obtain ⟨g, hg, hc⟩ := eichler_link_one (n := 8) (by norm_num) invDim_checks.2.1
  refine ⟨invDim_checks.2.1, g, hg, hc, ?_, ?_⟩
  · have h := hc 2; rw [RH.SpinCharacters.heckeTr_eight_two] at h; push_cast at h; linear_combination -h / 24
  · have h := hc 3; rw [RH.SpinCharacters.heckeTr_eight_three] at h; push_cast at h; linear_combination -h / 24

/-- **The steps at 3 wash it out**, with nothing assumed. -/
theorem eighth_washed : Filter.Tendsto (fun k => charAvg 8 (3 ^ k)) Filter.atTop (nhds 0) := equidistribution_eight_three

end RH.WaysJoins
