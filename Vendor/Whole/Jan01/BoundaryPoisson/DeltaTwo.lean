import Vendor.Dec13.Rank16Defs
import Mathlib.NumberTheory.Padics.Hensel

/-!
# `Δ` at 2: the Hecke polynomial `X² + 24X + 2¹¹`, its two `U₂`-eigenforms, and roots of 2-adic valuation 3 and 8

Mined from OpenAI's release of 31 December 2026, *The arithmetic tensor curve*, paper XXVII ("Local packets and the
dimensions of ordered eigenvarieties"), §1.1, and the guide, §6.2. There, at level `Γ₀(2)` the forms `Δ(z)` and `Δ(2z)` share
every odd Hecke eigenvalue. `U₂` sends `Δ(2z)` to `Δ(z)` and `Δ(z)` to `τ(2)Δ(z) − 2¹¹Δ(2z)`. The roots `A`, `B` of
`X² + 24X + 2¹¹` have 2-adic valuations 3 and 8. `Δ − BΔ(2z)` and `Δ − AΔ(2z)` are `U₂`-eigenforms with eigenvalues `A`
(slope 3) and `B` (slope 8). Neither slope is a filtration jump (0, 11), so neither stabilisation is ordinary. Either one
gives a triangulation.

**Used by name.** `RH.Rank16Holonomy.tau_two_vendored : tau 2 = -24` (`Vendor/Dec13/Rank16Defs.lean`).

**What is proved here.**
* **`uTwo_cayley`**: on the coordinates `(x, y)` of `xΔ(z) + yΔ(2z)`, `U₂` is the matrix `!![τ(2), 1; −2¹¹, 0]`.
  It satisfies `U₂² − τ(2)U₂ + 2¹¹·I = 0`, which is `U₂² + 24U₂ + 2¹¹ = 0` by the tree's `τ(2) = −24`.
* **`stabilisations`**: over any commutative ring, if `A + B = τ(2)` and `AB = 2¹¹`, then `(1, −B)` and `(1, −A)` are
  eigenvectors with eigenvalues `A` and `B`. These are the two stabilisations.
* **`two_adic_roots`**: in `ℤ₂` there are `A`, `B` with `A + B = −24`, `AB = 2¹¹`, `‖A‖ = 2⁻³`, `‖B‖ = 2⁻⁸`, by Hensel's
  lemma for `Y² + 3Y + 32` at `Y = 1` (`A = 8Y`).

**What it teaches.** One Hecke system gives two points above it, and the unordered polynomial does not say which is
which; the 2-adic slopes do. The small slope is `v₂(τ(2)) = v₂(24) = 3`, and the large is `11 − 3`. Neither is `0` or
`11`, so neither eigenline is a Galois subrepresentation.

**What is not proved here.** That `U₂` acts on the modular forms `Δ(z)`, `Δ(2z)` as the matrix says. That needs the
Hecke recurrence `τ(2n) = τ(2)τ(n) − 2¹¹τ(n/2)`, which is used but not proved. Also not proved: the crystalline
representation, its filtration and the triangulations.
-/

set_option autoImplicit false

noncomputable section

namespace RH.BoundaryPoisson

open Polynomial RH.GluedGenus RH.Rank16Holonomy

/-- `U₂` on `xΔ(z) + yΔ(2z)`, in the basis `(Δ(z), Δ(2z))`, as an integer matrix with first entry `t = τ(2)`. -/
def uTwo (t : ℤ) : Matrix (Fin 2) (Fin 2) ℤ := !![t, 1; -2 ^ 11, 0]

/-- **Cayley–Hamilton for `U₂`, with the tree's `τ(2) = −24`**: `U₂² + 24 U₂ + 2¹¹ = 0`. -/
theorem uTwo_cayley : uTwo (tau 2) * uTwo (tau 2) - (tau 2) • uTwo (tau 2) + (!![2 ^ 11, 0; 0, 2 ^ 11] : Matrix (Fin 2) (Fin 2) ℤ) = 0 ∧
    uTwo (tau 2) * uTwo (tau 2) + (24 : ℤ) • uTwo (tau 2) + (!![2 ^ 11, 0; 0, 2 ^ 11] : Matrix (Fin 2) (Fin 2) ℤ) = 0 := by
  rw [tau_two_vendored]
  constructor <;> (ext i j; fin_cases i <;> fin_cases j <;> simp [uTwo, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num)

/-- **The two stabilisations**: with `A + B = t` and `AB = 2¹¹`, `U₂(1, −B) = A(1, −B)` and `U₂(1, −A) = B(1, −A)`,
where `U₂(x, y) = (t x + y, −2¹¹ x)`. -/
theorem stabilisations {R : Type*} [CommRing R] {t A B : R} (hs : A + B = t) (hp : A * B = 2 ^ 11) :
    (t * 1 + -B = A * 1 ∧ -(2 ^ 11) * 1 = A * -B) ∧ (t * 1 + -A = B * 1 ∧ -(2 ^ 11) * 1 = B * -A) := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · rw [← hs]; ring
  · rw [← hp]; ring
  · rw [← hs]; ring
  · rw [← hp]; ring

/-- `Y² + 3Y + 32`. -/
def fY : ℤ_[2][X] := X ^ 2 + C 3 * X + C 32

theorem norm_five : ‖((5 : ℤ) : ℤ_[2])‖ = 1 := by
  have h1 := PadicInt.norm_le_one ((5 : ℤ) : ℤ_[2])
  have h2 : ¬ ‖((5 : ℤ) : ℤ_[2])‖ < 1 := by
    rw [PadicInt.norm_int_lt_one_iff_dvd]; norm_num
  linarith [not_lt.1 h2]

theorem norm_thirtysix : ‖((36 : ℤ) : ℤ_[2])‖ < 1 := by
  rw [PadicInt.norm_int_lt_one_iff_dvd]; norm_num

/-- **Roots of `X² + 24X + 2¹¹` in `ℤ₂` of norm `2⁻³` and `2⁻⁸`** (valuations 3 and 8). -/
theorem two_adic_roots : ∃ A B : ℤ_[2], A + B = -24 ∧ A * B = 2 ^ 11 ∧
    ‖A‖ = (2 : ℝ) ^ (-3 : ℤ) ∧ ‖B‖ = (2 : ℝ) ^ (-8 : ℤ) := by
  have e1 : fY.aeval (1 : ℤ_[2]) = ((36 : ℤ) : ℤ_[2]) := by simp [fY]; norm_num
  have e2 : (derivative fY).aeval (1 : ℤ_[2]) = ((5 : ℤ) : ℤ_[2]) := by simp [fY]; norm_num
  have hnorm : ‖fY.aeval (1 : ℤ_[2])‖ < ‖(derivative fY).aeval (1 : ℤ_[2])‖ ^ 2 := by
    rw [e1, e2, norm_five, one_pow]; exact norm_thirtysix
  obtain ⟨z, hz, hz1, -, -⟩ := hensels_lemma hnorm
  rw [e2, norm_five] at hz1
  have hzroot : z ^ 2 + 3 * z + 32 = 0 := by simpa [fY] using hz
  have hznorm : ‖z‖ = 1 := by
    have h := PadicInt.nonarchimedean z (-(z - 1))
    rw [show z + -(z - 1) = 1 by ring, norm_one, norm_neg] at h
    have := PadicInt.norm_le_one z
    rcases le_max_iff.1 h with h' | h'
    · linarith
    · linarith
  have n2 : ∀ n : ℕ, ‖(2 : ℤ_[2]) ^ n‖ = (2 : ℝ) ^ (-(n : ℤ)) := fun n => by
    have := PadicInt.norm_p_pow (p := 2) n; exact_mod_cast this
  refine ⟨8 * z, -24 - 8 * z, by ring, ?_, ?_, ?_⟩
  · linear_combination (-64 : ℤ_[2]) * hzroot
  · rw [norm_mul, hznorm, mul_one, show (8 : ℤ_[2]) = 2 ^ 3 by norm_num, n2]; norm_num
  · have hAB : (8 * z) * (-24 - 8 * z) = 2 ^ 11 := by linear_combination (-64 : ℤ_[2]) * hzroot
    have hn := congrArg norm hAB
    rw [norm_mul, n2, norm_mul, hznorm, mul_one, show (8 : ℤ_[2]) = 2 ^ 3 by norm_num, n2] at hn
    have h3 : (2 : ℝ) ^ (-((3 : ℕ) : ℤ)) ≠ 0 := by positivity
    rw [show (8 : ℤ_[2]) = 2 ^ 3 by norm_num]
    have : ‖(-24 - 2 ^ 3 * z : ℤ_[2])‖ = (2 : ℝ) ^ (-((11 : ℕ) : ℤ)) / (2 : ℝ) ^ (-((3 : ℕ) : ℤ)) := by
      rw [← hn]; field_simp
    rw [this, ← zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num

end RH.BoundaryPoisson

#print axioms RH.BoundaryPoisson.uTwo_cayley
#print axioms RH.BoundaryPoisson.stabilisations
#print axioms RH.BoundaryPoisson.two_adic_roots
