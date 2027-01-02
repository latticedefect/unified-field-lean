import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Basic
import Mathlib.NumberTheory.Zsqrtd.Basic

/-!
# The pair 163, 167 is one Frobenius: `a₁₆₇ = −4` on the curve with complex multiplication by `ℚ(√−163)`

Tom, 2027-01-01: "has something to do with phase of the forbenius 163 167", then "Prove a₁₆₇ = 4".

**The curve.** `E : y² + y = x³ − 2174420 x + 1234136692` over `ℤ`, the minimal model of the rational curve with
complex multiplication by the ring of integers of `ℚ(√−163)` (LMFDB 26569.a1). Its discriminant is `−163³` (`E_Δ`) and
`c₄³ = j Δ` with `j = −640320³` (`E_j`), the `j` of `e^{π√163}`. At `167` it has good reduction (`E167_good`).

**The count.** Over `𝔽₁₆₇` the reduced curve has `171` affine points (`card_affine`), so `#E(𝔽₁₆₇) = 172` and the
trace of Frobenius is `a₁₆₇ = 168 − 172 = −4` (**`trace_eq`**). Its quadratic twist by `−1`, `y² = x³ + 87x + 113`
over `𝔽₁₆₇` (`twist_iff`: `E` is `y² = x³ + 87x + 54` there, `short_iff`, and `−1` is not a square mod `167`,
`neg_one_not_square`), has `163` affine points and trace `+4` (**`twist_trace_eq`**). The sign of `a₁₆₇` is the
model's; `|a₁₆₇| = 4` is the curve's.

**Frobenius.** `a² − 4·167 = −4·163` (`disc_eq`). So Frobenius at `167` is a root of `T² + 4T + 167`, and the root is
`π = −2 + √−163` in `ℤ[√−163]` (**`frobenius_root`**): `π π̄ = 167`, `π + π̄ = −4` (`frobenius_norm`, `frobenius_trace`).
Its phase has `cos θ = −2/√167`. The pair `163, 167` is `|π|²` and `(Im π)²`, and the gap `4 = 2²` is `(Re π)²`.

**What it teaches.** The gap of the pair is the square of the real part of one Frobenius. That needs the gap to be a
square and `ℚ(√−163)` to have class number one. The gap of a twin pair is `2`, which is not a square, so no twin pair is
a Frobenius in this way (ledger `dag/plans/2027-01-01_twin_primes_next.md`, last section). The same pair seen by
Kuznetsov's phase is `RH.TwinLink.rung_phase_163` (rung 2, middle 165).

**Triviality check.** `trace_eq` and `twist_trace_eq` are point counts over `𝔽₁₆₇` by the kernel (one count of
`167²` pairs each); `E_Δ`, `E_j` are integer arithmetic; `frobenius_root` is arithmetic in `ℤ[√−163]`. That `π` is the
Frobenius endomorphism of the reduced curve, and not only a root of its characteristic polynomial, is Deuring's theory of
complex multiplication, not proved here.
-/

set_option autoImplicit false

namespace RH.Frobenius163

open WeierstrassCurve

/-- The rational curve with complex multiplication by `ℚ(√−163)`, minimal model: `y² + y = x³ − 2174420 x + 1234136692`. -/
def E : WeierstrassCurve ℤ := ⟨0, 0, 1, -2174420, 1234136692⟩

/-- Its discriminant is `−163³`. -/
theorem E_Δ : E.Δ = -163 ^ 3 := by
  simp only [E, Δ, b₂, b₄, b₆, b₈]; norm_num

/-- Its `j`-invariant is `−640320³`: `c₄³ = −640320³ · Δ`. -/
theorem E_j : E.c₄ ^ 3 = -640320 ^ 3 * E.Δ := by
  simp only [E, c₄, Δ, b₂, b₄, b₆, b₈]; norm_num

/-- The reduction of `E` at `167`. -/
abbrev E167 : WeierstrassCurve (ZMod 167) := E.map (Int.castRingHom (ZMod 167))

/-- `E` has good reduction at `167`: `167 ∤ 163³`. -/
theorem E167_good : E167.Δ ≠ 0 := by
  rw [map_Δ, E_Δ]; decide

/-- The equation of `E` over `𝔽₁₆₇`: `y² + y = x³ + 87x + 12`. -/
theorem equation_iff (x y : ZMod 167) : E167.toAffine.Equation x y ↔ y ^ 2 + y = x ^ 3 + 87 * x + 12 := by
  rw [Affine.equation_iff]
  have h4 : (Int.castRingHom (ZMod 167)) (-2174420) = 87 := by decide
  have h6 : (Int.castRingHom (ZMod 167)) 1234136692 = 12 := by decide
  simp only [E167, E, map, map_zero, map_one, h4, h6]
  constructor <;> intro h <;> linear_combination h

/-- The affine points of `E` over `𝔽₁₆₇`: there are `171`. -/
theorem card_affine :
    (Finset.univ.filter fun P : ZMod 167 × ZMod 167 => P.2 ^ 2 + P.2 = P.1 ^ 3 + 87 * P.1 + 12).card = 171 := by
  decide +kernel

/-- The trace of Frobenius at `167`: `a₁₆₇ = 167 + 1 − #E(𝔽₁₆₇)`, the point at infinity counted. -/
noncomputable def trace167 : ℤ :=
  167 + 1 - (Nat.card {P : ZMod 167 × ZMod 167 // E167.toAffine.Equation P.1 P.2} + 1)

/-- **`a₁₆₇ = −4`** on the curve with complex multiplication by `ℚ(√−163)`. -/
theorem trace_eq : trace167 = -4 := by
  have e : Nat.card {P : ZMod 167 × ZMod 167 // E167.toAffine.Equation P.1 P.2} = 171 := by
    have q : {P : ZMod 167 × ZMod 167 // E167.toAffine.Equation P.1 P.2} ≃
        {P : ZMod 167 × ZMod 167 // P.2 ^ 2 + P.2 = P.1 ^ 3 + 87 * P.1 + 12} :=
      Equiv.subtypeEquivRight fun P => equation_iff P.1 P.2
    rw [Nat.card_congr q, Nat.card_eq_fintype_card, Fintype.card_subtype, card_affine]
  unfold trace167; rw [e]; norm_num

/-- Over `𝔽₁₆₇`, completing the square (`2 · 84 = 1`): `E` is `Y² = x³ + 87x + 54`, `Y = y + 84`. -/
theorem short_iff (x y : ZMod 167) : y ^ 2 + y = x ^ 3 + 87 * x + 12 ↔ (y + 84) ^ 2 = x ^ 3 + 87 * x + 54 := by
  have h : (167 : ZMod 167) = 0 := by decide
  constructor <;> intro k
  · linear_combination k + (y + 42) * h
  · linear_combination k - (y + 42) * h

/-- `−1` is not a square mod `167` (`167 ≡ 3 mod 4`). -/
theorem neg_one_not_square : ¬ IsSquare (-1 : ZMod 167) := by
  rintro ⟨r, hr⟩
  have h : ∀ r : ZMod 167, (-1 : ZMod 167) ≠ r * r := by decide +kernel
  exact h r hr

/-- The twist of `Y² = x³ + 87x + 54` by `−1`: a point `(x, Y)` of `−Y² = x³ + 87x + 54` is `(−x, Y)` on `Y² = x³ + 87x + 113`. -/
theorem twist_iff (x Y : ZMod 167) : -Y ^ 2 = x ^ 3 + 87 * x + 54 ↔ Y ^ 2 = (-x) ^ 3 + 87 * (-x) + 113 := by
  have h : (167 : ZMod 167) = 0 := by decide
  constructor <;> intro k
  · linear_combination -k - h
  · linear_combination -k - h

/-- The twist `y² = x³ + 87x + 113` over `𝔽₁₆₇` has `163` affine points. -/
theorem card_twist :
    (Finset.univ.filter fun P : ZMod 167 × ZMod 167 => P.2 ^ 2 = P.1 ^ 3 + 87 * P.1 + 113).card = 163 := by
  decide +kernel

/-- **`a₁₆₇ = +4` on the twist by `−1`.** -/
theorem twist_trace_eq :
    (167 + 1 - ((Finset.univ.filter fun P : ZMod 167 × ZMod 167 => P.2 ^ 2 = P.1 ^ 3 + 87 * P.1 + 113).card + 1) : ℤ) = 4 := by
  rw [card_twist]; norm_num

/-- `a² − 4·167 = −4·163`: the discriminant of Frobenius at `167` is `−163` times a square. -/
theorem disc_eq : trace167 ^ 2 - 4 * 167 = -4 * 163 := by
  rw [trace_eq]; norm_num

/-- Frobenius at `167`: `π = −2 + √−163`. -/
def frob : ℤ√(-163) := ⟨-2, 1⟩

/-- `π π̄ = 167`. -/
theorem frobenius_norm : frob * star frob = 167 := by decide

/-- `π + π̄ = a₁₆₇ = −4`. -/
theorem frobenius_trace : frob + star frob = (trace167 : ℤ√(-163)) := by
  rw [trace_eq]; decide

/-- **`π = −2 + √−163` is a root of `T² − a₁₆₇ T + 167`.** -/
theorem frobenius_root : frob ^ 2 - (trace167 : ℤ√(-163)) * frob + 167 = 0 := by
  rw [trace_eq]; decide

end RH.Frobenius163

#print axioms RH.Frobenius163.E_j
#print axioms RH.Frobenius163.E167_good
#print axioms RH.Frobenius163.trace_eq
#print axioms RH.Frobenius163.twist_trace_eq
#print axioms RH.Frobenius163.twist_iff
#print axioms RH.Frobenius163.frobenius_root
#print axioms RH.Frobenius163.frobenius_norm
#print axioms RH.Frobenius163.neg_one_not_square
#print axioms RH.Frobenius163.short_iff
