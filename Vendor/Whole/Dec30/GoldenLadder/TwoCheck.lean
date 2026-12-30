import Vendor.Whole.Dec30.GoldenLadder.EverySplit

/-!
# The icosians modulo 2: the finite check

`2` stays prime in `ℤ[φ]`, with residue field `𝔽₄`, and modulo `2` the icosians are the `2 × 2` matrices over `𝔽₄`, 256 classes.
An icosian of reduced norm `2` reduces to a matrix of rank one, and its kernel is one of the five lines of `𝔽₄²`. The five steps
here are `1 + u` for five half-turns `u` (unit icosians of real part 0), one for each line.

The classes are read through the lattice coordinates of `E₈` (`ico`, the tree's fold): a class is `ico ε` for a vector `ε` of zeros
and ones. Whether an icosian is twice an icosian is read from its doubled coordinates by the norm form: the coordinates of an
icosian in the lattice basis are its pairings with the dual basis (`dualQ`, the columns of the inverse of the Cartan matrix of
`E₈`, which is integral), and the pairing is the first half of the reduced norm, `bilQ`.

**Checked by the kernel** (`chk_all`): for each of the 255 nonzero classes, the number of the five steps `s` for which the class
times `s̄` is twice an icosian is 1 if the reduced norm of the class is `0` modulo `2`, and `0` otherwise.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GoldenLadder

open GoldenIcosian RH.Connect.H4Fold RH.SeedShell CartanMatrix
open scoped Matrix

attribute [-instance] Classical.decEq Classical.propDecidable

/-- The inverse of the Cartan matrix of `E₈`. -/
def Cinv : Matrix (Fin 8) (Fin 8) ℤ :=
  !![4, 5, 7, 10, 8, 6, 4, 2; 5, 8, 10, 15, 12, 9, 6, 3; 7, 10, 14, 20, 16, 12, 8, 4; 10, 15, 20, 30, 24, 18, 12, 6;
     8, 12, 16, 24, 20, 15, 10, 5; 6, 9, 12, 18, 15, 12, 8, 4; 4, 6, 8, 12, 10, 8, 6, 3; 2, 3, 4, 6, 5, 4, 3, 2]

theorem E8_mul_Cinv : E₈ * Cinv = 1 := by decide +kernel

/-- The dual basis in doubled coordinates: `ico` of the columns of `Cinv`. -/
def dualQ : Fin 8 → Q8 :=
  ![⟨(0, 0), (0, 0), (2, 0), (0, -2)⟩, ⟨(0, 1), (0, 0), (3, 1), (1, -2)⟩, ⟨(0, 1), (0, 1), (4, 1), (0, -3)⟩,
    ⟨(0, 2), (1, 1), (6, 1), (1, -4)⟩, ⟨(1, 1), (1, 1), (5, 1), (1, -3)⟩, ⟨(1, 1), (1, 1), (3, 1), (1, -3)⟩,
    ⟨(1, 1), (1, 0), (2, 1), (0, -2)⟩, ⟨(1, 1), (0, 0), (1, 0), (0, -1)⟩]

theorem dualQ_eq : ∀ j : Fin 8, dualQ j = ico (fun i => Cinv i j) := by decide +kernel

/-- The first half of the polar form of the reduced norm, on doubled coordinates. -/
def bilQ (P Q : Q8) : ℤ := ((P.add Q).nrdRaw.1 - P.nrdRaw.1 - Q.nrdRaw.1) / 4

/-- All lattice coordinates even: the icosian is twice an icosian. -/
def evenQ (P : Q8) : Bool := decide (∀ j : Fin 8, bilQ P (dualQ j) % 2 = 0)

/-- The reduced norm is `0` modulo `2`. -/
def nz8 (P : Q8) : Bool := decide (P.nrdRaw.1 % 8 = 0 ∧ P.nrdRaw.2 % 8 = 0)

/-- Five half-turns, one for each line of `𝔽₄²`. -/
def uu : Fin 5 → Q8 :=
  ![⟨(0, 0), (2, 0), (0, 0), (0, 0)⟩, ⟨(0, 0), (1, 0), (-1, 1), (0, 1)⟩, ⟨(0, 0), (1, 0), (-1, 1), (0, -1)⟩,
    ⟨(0, 0), (1, 0), (1, -1), (0, 1)⟩, ⟨(0, 0), (1, 0), (1, -1), (0, -1)⟩]

theorem uu_mem : ∀ i : Fin 5, uu i ∈ units ∧ (uu i).x0 = zero := by decide +kernel

/-- **The five steps at 2**: `1 + u`. -/
def stp (i : Fin 5) : Q8 := one0.add (uu i)

theorem stp_nrdRaw : ∀ i : Fin 5, (stp i).nrdRaw = (8, 0) := by decide +kernel

/-- The class `ico ε` times the conjugate of step `i` is twice an icosian. -/
def evq (ε : Fin 8 → ℤ) (i : Fin 5) : Bool := evenQ ((Q8.mulRaw (ico ε) (stp i).conj).half)

/-- The check at one class. -/
def chk (ε : Fin 8 → ℤ) : Prop :=
  ε ≠ 0 → (Finset.univ.filter fun i : Fin 5 => evq ε i = true).card = if nz8 (ico ε) then 1 else 0

instance (ε : Fin 8 → ℤ) : Decidable (chk ε) := by unfold chk; infer_instance

set_option maxRecDepth 100000 in
/-- **The check, at all 256 classes.** -/
theorem chk_all : ∀ e0 e1 e2 e3 e4 e5 e6 e7 : Fin 2,
    chk (fun j => ((![e0, e1, e2, e3, e4, e5, e6, e7] j : ℕ) : ℤ)) := by
  decide +kernel

end RH.GoldenLadder

end
