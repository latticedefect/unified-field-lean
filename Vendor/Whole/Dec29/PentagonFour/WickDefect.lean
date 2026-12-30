import Mathlib.NumberTheory.Zsqrtd.Basic
import Vendor.Whole.Dec26.TwinNode.PentagonQuasi
import Vendor.Whole.Nov17.YmGapNewer.WickAngle

/-!
# The five-fold defect is five Wick angles less a quarter turn

Tom, 2026-12-29: "wick rotation is the going to be the wick vs. magic angle", "because of the mod 4 ... we get mass and curvature", "chase alpha as
the defect angle".

**What the tree had**, used here by name: the tetrahedron's angle `tet = arccos (1/3)` and that five round an edge leave a gap
(`RH.TwistedNode.tet`, `gap`); its whole-number recursion (`RH.TwinNode.twoCos_eq`); the magic angle, `tan² = 2`, and the Wick angle of the step at 2,
`wickAngle 2 = 2 · magicAngle − π/2`, with sine `1/3` (`WickAngle.wickAngle_two`, `sin_wickAngle_two`).

* **`tet_wick`**: the tetrahedron's angle is a right angle less the Wick angle; `tet_magic`: a half turn less twice the magic angle.
* **`defect_wick`**: `n` tetrahedra round an edge miss the full turn by `n` Wick angles less `n − 4` quarter turns. Four cubes close; four
  tetrahedra miss by four Wick angles; for five a quarter turn has to be taken off. So modulo the quarter turn the defect is `n` Wick angles.
* **`five_defect`**: for five it is `5 · wickAngle 2 − π/2`, or `10 · magicAngle − 3π`: the Wick angle against the quarter turn.
* **`cos_five_defect`**: its cosine is `241/243`. **`sin_half_defect`**: the square of the sine of half of it is `1/3⁵`.
* **`magic_five`**: the reason it is small. The magic angle is the argument of `1 + √−2`, of norm 3, and `(1 + √−2)⁵ = 1 − 11√−2`: after five
  steps the real part is 1 again. `three_five`: `3⁵ = 1 + 2 · 11²`, that is `(3⁵ − 1)/(3 − 1) = 11²`, Ljunggren's equation.

**What it teaches.** The gap that five tetrahedra leave is an arithmetic near miss: a power of the prime above 3 in `ℤ[√−2]` that comes within one unit
of the imaginary axis.

**Triviality check.** `defect_wick` is `tet_wick` times `n`. The content is `tet_wick`, which puts the gap of `TwistedNode` on the ladder of `WickAngle`, and
`magic_five`, a finite computation. No physics is claimed: this angle is `0.1284`, and no coupling is read from it here.
-/

set_option autoImplicit false

noncomputable section

namespace RH.PentagonFour

open Real RH.TwistedNode WickAngle

/-- **The tetrahedron's angle is a right angle less the Wick angle.** -/
theorem tet_wick : tet = π / 2 - wickAngle 2 := by
  rw [wickAngle_eq_arcsin (by norm_num), tet, Real.arccos]; norm_num

/-- It is a half turn less twice the magic angle. -/
theorem tet_magic : tet = π - 2 * magicAngle := by rw [tet_wick, wickAngle_two]; ring

/-- **The defect of `n` tetrahedra round an edge**: `n` Wick angles less `n − 4` quarter turns. -/
theorem defect_wick (n : ℕ) : 2 * π - n * tet = n * wickAngle 2 - ((n : ℝ) - 4) * (π / 2) := by rw [tet_wick]; ring

/-- **The five-fold defect is five Wick angles less a quarter turn**, and ten magic angles less three half turns; and it is positive. -/
theorem five_defect : 2 * π - 5 * tet = 5 * wickAngle 2 - π / 2 ∧ 2 * π - 5 * tet = 10 * magicAngle - 3 * π ∧ 0 < 2 * π - 5 * tet :=
  ⟨by rw [tet_wick]; ring, by rw [tet_magic]; ring, by linarith [gap.1]⟩

/-- **Its cosine is `241/243`.** -/
theorem cos_five_defect : cos (2 * π - 5 * tet) = 241 / 243 := by
  have h := RH.TwinNode.twoCos_eq 5
  have h5 : RH.TwinNode.twoCos 5 = 482 / 243 := by norm_num [RH.TwinNode.twoCos]
  rw [h5] at h
  push_cast at h
  rw [cos_two_pi_sub]; linarith

/-- **The square of the sine of half the defect is `1/3⁵`.** -/
theorem sin_half_defect : sin ((2 * π - 5 * tet) / 2) ^ 2 = 1 / 3 ^ 5 := by
  rw [sin_sq_eq_half_sub, show 2 * ((2 * π - 5 * tet) / 2) = 2 * π - 5 * tet by ring, cos_five_defect]; norm_num

/-- **Five steps of `1 + √−2`** come back to real part 1. -/
theorem magic_five : (⟨1, 1⟩ : ℤ√(-2)) ^ 5 = ⟨1, -11⟩ := by decide

/-- `3⁵ = 1 + 2 · 11²`. -/
theorem three_five : (3 : ℤ) ^ 5 = 1 ^ 2 + 2 * 11 ^ 2 := by norm_num

/-- The magic angle is the argument of `1 + √−2`: its cosine and sine are `1/√3` and `√2/√3`. -/
theorem magic_arg : (√3 : ℂ) * Complex.exp (magicAngle * Complex.I) = 1 + √2 * Complex.I := by
  have h3 : √(1 + √2 ^ 2) = √3 := by rw [sq_sqrt (by norm_num)]; norm_num
  have h0 : (√3 : ℂ) ≠ 0 := by exact_mod_cast (sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)).ne'
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, magicAngle, cos_arctan, sin_arctan, h3]
  push_cast
  field_simp

end RH.PentagonFour

end
