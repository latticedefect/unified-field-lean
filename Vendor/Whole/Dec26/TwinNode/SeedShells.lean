import Vendor.Whole.Dec26.TwinNode.PentagonQuasi

/-!
# The seed's shells do not factor over primes; its shadows' shells do

Tom, 2026-12-26: "so the seed is cubic, we get different shells and that is the field overlapping and resonating", "the miller planes cut up the crystal along those".

The shadows of the cubic seed along `(100)` and `(111)` are the square and the hexagonal lattices (`MillerCuts.lean`), and their shells are counted by primes: `4 Σ_{d ∣ n} χ₋₄(d)` and
`6 Σ_{d ∣ n} χ₋₃(d)`, multiplicative, the coefficients of the two primon gases (`CornerWave.lean`, `HolePrimon.lean`). The seed itself is not like that.

* **`cube_breaks`**: the cubic lattice has `6, 12, 8, 24` points at squared distance `1, 2, 3, 6`, and `24 · 6 = 144 ≠ 96 = 12 · 8`: its shell counts over six are not multiplicative, so
  its theta function has no product over primes.
* **`square_keeps`**: the square shadow keeps the product at `10 = 2 · 5`; **`hex_keeps`**: the hexagonal shadow at `12 = 3 · 4`.

So the field of the seed resonates as a gas of primes only through its shadows: cut along a Miller plane and look down its normal, and the shells factor.

**Triviality check.** Kernel computations on finite boxes. That the counts of three squares are class numbers (Gauss), with a theta function of weight `3/2`, is classical. New: the contrast in
the tree, beside the shadows.

What is not here: the class-number formula for the cube, and its theta function of half-integral weight, which the tree meets in Shimura's integral (`SymSqEntire/Shimura`).
-/

set_option autoImplicit false

noncomputable section

namespace RH.TwinNode

open Finset

/- The grh-compact port makes `Classical.decEq` an instance (see `RH.GlobalShtuka`); keep the computable ones. -/
attribute [local instance 10000] Int.instDecidableEq instDecidableEqProd

/-- The points of the cubic lattice at squared distance `n`. -/
def cubeShell (n : ℕ) : Finset (ℤ × ℤ × ℤ) :=
  (Icc (-(n : ℤ)) n ×ˢ Icc (-(n : ℤ)) n ×ˢ Icc (-(n : ℤ)) n).filter fun v => v.1 ^ 2 + v.2.1 ^ 2 + v.2.2 ^ 2 = n

/-- The points of the square lattice at squared distance `n`. -/
def squareShell (n : ℕ) : Finset (ℤ × ℤ) := (Icc (-(n : ℤ)) n ×ˢ Icc (-(n : ℤ)) n).filter fun v => v.1 ^ 2 + v.2 ^ 2 = n

/-- **The cube's shells break the product over primes**: `r₃(6) r₃(1) = 144` and `r₃(2) r₃(3) = 96`, so `r₃/6` is not multiplicative. -/
theorem cube_breaks : (cubeShell 1).card = 6 ∧ (cubeShell 2).card = 12 ∧ (cubeShell 3).card = 8 ∧ (cubeShell 6).card = 24 ∧
    (cubeShell 6).card * (cubeShell 1).card ≠ (cubeShell 2).card * (cubeShell 3).card := by
  decide +kernel

/-- **The square shadow's shells keep it**, at `10 = 2 · 5` (in general `4 Σ χ₋₄`, `RH.DLadder.Low.two_squares_count_vendored`). -/
theorem square_keeps : (squareShell 1).card = 4 ∧ (squareShell 2).card = 4 ∧ (squareShell 5).card = 8 ∧ (squareShell 10).card = 8 ∧
    (squareShell 10).card * (squareShell 1).card = (squareShell 2).card * (squareShell 5).card := by
  decide +kernel

/-- **The hexagonal shadow's shells keep it**, at `12 = 3 · 4` (in general `6 Σ χ₋₃`, `RH.TwinObjects.hex_card`). -/
theorem hex_keeps : (RH.TwinObjects.hex 1).card = 6 ∧ (RH.TwinObjects.hex 3).card = 6 ∧ (RH.TwinObjects.hex 4).card = 6 ∧ (RH.TwinObjects.hex 12).card = 6 ∧
    (RH.TwinObjects.hex 12).card * (RH.TwinObjects.hex 1).card = (RH.TwinObjects.hex 3).card * (RH.TwinObjects.hex 4).card := by
  decide +kernel

end RH.TwinNode

#print axioms RH.TwinNode.cube_breaks
#print axioms RH.TwinNode.square_keeps
#print axioms RH.TwinNode.hex_keeps
