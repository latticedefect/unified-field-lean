import Vendor.Whole.Dec18.TurokCmHartnollMp.RootlessRungs

/-!
# The weight-8 words of the two rank-32 codes, counted by the kernel

The record's mask bases of `RM(2, 5)` (`rmMasksF`) and `QR(31)` (`qrBasisF`) span the codes word by word: word `k` is
the xor of the masks at the bits of `k` (`wordOfF`). Over all `2¹⁶` words, in sixteen chunks of 4096, the kernel counts
the words of weight 8 (`rm_w8_c`, `qr_w8_c`): 620 in each code. Each mask basis has an explicit right inverse
(`rm_R`, `qr_R`), so the words are distinct. `RH.RootlessCount` turns these into the 146880 norm-4 vectors of the glued
lattices.
-/

set_option autoImplicit false

namespace RH.RootlessCount

open Matrix RH.OpenAIERH.Tensor

/- The grh-compact port makes `Classical.decEq` an instance (see `RH.GlobalShtuka`); the kernel checks below need the
computable instances. -/
attribute [local instance 10000] instDecidableEqFin Matrix.decidableEq ZMod.decidableEq

/-- The `16 × 32` generator matrix of a mask basis. -/
def Gm (g : Fin 16 → ℕ) : Matrix (Fin 16) (Fin 32) (ZMod 2) := Matrix.of fun j (x : Fin 32) => b2z ((g j).testBit x)

/-- Is word `k` of the mask basis `g` of weight 8. -/
def isW8 (g : Fin 16 → ℕ) (k : ℕ) : Bool := (setBits (wordOfF 16 g k)).length == 8

/-- `P` counted on the `2^j` numbers from `a`. -/
def countR (P : ℕ → Bool) : ℕ → ℕ → ℕ
  | 0, a => if P a then 1 else 0
  | j + 1, a => countR P j a + countR P j (a + 2 ^ j)

/-- A right inverse of the mask basis `rmMasksF`: `Gm rmMasksF * rmR = 1`. -/
def rmR : Matrix (Fin 32) (Fin 16) (ZMod 2) :=
  !![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1;
    0, 1, 0, 0, 0, 0, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0;
    0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 1, 1, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 0, 0, 1, 1, 0;
    0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 1;
    0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 0, 1, 1;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

theorem rm_R : Gm rmMasksF * rmR = 1 := by decide +kernel

theorem rm_w8_0 : countR (isW8 rmMasksF) 12 (4096 * 0) = 108 := by decide +kernel
theorem rm_w8_1 : countR (isW8 rmMasksF) 12 (4096 * 1) = 64 := by decide +kernel
theorem rm_w8_2 : countR (isW8 rmMasksF) 12 (4096 * 2) = 64 := by decide +kernel
theorem rm_w8_3 : countR (isW8 rmMasksF) 12 (4096 * 3) = 0 := by decide +kernel
theorem rm_w8_4 : countR (isW8 rmMasksF) 12 (4096 * 4) = 32 := by decide +kernel
theorem rm_w8_5 : countR (isW8 rmMasksF) 12 (4096 * 5) = 32 := by decide +kernel
theorem rm_w8_6 : countR (isW8 rmMasksF) 12 (4096 * 6) = 32 := by decide +kernel
theorem rm_w8_7 : countR (isW8 rmMasksF) 12 (4096 * 7) = 32 := by decide +kernel
theorem rm_w8_8 : countR (isW8 rmMasksF) 12 (4096 * 8) = 32 := by decide +kernel
theorem rm_w8_9 : countR (isW8 rmMasksF) 12 (4096 * 9) = 32 := by decide +kernel
theorem rm_w8_10 : countR (isW8 rmMasksF) 12 (4096 * 10) = 32 := by decide +kernel
theorem rm_w8_11 : countR (isW8 rmMasksF) 12 (4096 * 11) = 32 := by decide +kernel
theorem rm_w8_12 : countR (isW8 rmMasksF) 12 (4096 * 12) = 32 := by decide +kernel
theorem rm_w8_13 : countR (isW8 rmMasksF) 12 (4096 * 13) = 32 := by decide +kernel
theorem rm_w8_14 : countR (isW8 rmMasksF) 12 (4096 * 14) = 32 := by decide +kernel
theorem rm_w8_15 : countR (isW8 rmMasksF) 12 (4096 * 15) = 32 := by decide +kernel


/-- A right inverse of the mask basis `qrBasisF`: `Gm qrBasisF * qrR = 1`. -/
def qrR : Matrix (Fin 32) (Fin 16) (ZMod 2) :=
  !![1, 0, 0, 1, 0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 1, 1;
    1, 1, 0, 1, 1, 0, 0, 0, 1, 0, 0, 1, 0, 0, 1, 1;
    1, 1, 1, 1, 1, 1, 0, 0, 1, 0, 0, 0, 1, 1, 1, 1;
    0, 1, 1, 1, 1, 1, 1, 0, 0, 0, 1, 0, 1, 0, 1, 0;
    1, 0, 1, 0, 1, 1, 1, 1, 1, 1, 0, 1, 0, 0, 1, 0;
    1, 1, 0, 0, 0, 1, 1, 1, 0, 0, 1, 0, 1, 1, 1, 0;
    0, 1, 1, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1;
    1, 0, 1, 0, 0, 0, 0, 1, 0, 0, 1, 1, 1, 0, 1, 1;
    0, 1, 0, 1, 0, 0, 0, 0, 1, 1, 1, 1, 0, 0, 0, 0;
    0, 0, 1, 0, 1, 0, 0, 0, 0, 1, 1, 1, 1, 0, 0, 0;
    0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 1, 1, 1, 1, 0, 0;
    0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 1, 1, 1, 1, 0;
    0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 1, 0, 0, 0, 1, 1;
    0, 0, 0, 0, 0, 0, 1, 0, 1, 1, 0, 1, 1, 1, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 1, 0, 1, 1, 1, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 1, 0, 1, 1;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

theorem qr_R : Gm qrBasisF * qrR = 1 := by decide +kernel

theorem qr_w8_0 : countR (isW8 qrBasisF) 12 (4096 * 0) = 53 := by decide +kernel
theorem qr_w8_1 : countR (isW8 qrBasisF) 12 (4096 * 1) = 58 := by decide +kernel
theorem qr_w8_2 : countR (isW8 qrBasisF) 12 (4096 * 2) = 60 := by decide +kernel
theorem qr_w8_3 : countR (isW8 qrBasisF) 12 (4096 * 3) = 54 := by decide +kernel
theorem qr_w8_4 : countR (isW8 qrBasisF) 12 (4096 * 4) = 60 := by decide +kernel
theorem qr_w8_5 : countR (isW8 qrBasisF) 12 (4096 * 5) = 66 := by decide +kernel
theorem qr_w8_6 : countR (isW8 qrBasisF) 12 (4096 * 6) = 56 := by decide +kernel
theorem qr_w8_7 : countR (isW8 qrBasisF) 12 (4096 * 7) = 58 := by decide +kernel
theorem qr_w8_8 : countR (isW8 qrBasisF) 12 (4096 * 8) = 23 := by decide +kernel
theorem qr_w8_9 : countR (isW8 qrBasisF) 12 (4096 * 9) = 18 := by decide +kernel
theorem qr_w8_10 : countR (isW8 qrBasisF) 12 (4096 * 10) = 20 := by decide +kernel
theorem qr_w8_11 : countR (isW8 qrBasisF) 12 (4096 * 11) = 14 := by decide +kernel
theorem qr_w8_12 : countR (isW8 qrBasisF) 12 (4096 * 12) = 20 := by decide +kernel
theorem qr_w8_13 : countR (isW8 qrBasisF) 12 (4096 * 13) = 26 := by decide +kernel
theorem qr_w8_14 : countR (isW8 qrBasisF) 12 (4096 * 14) = 16 := by decide +kernel
theorem qr_w8_15 : countR (isW8 qrBasisF) 12 (4096 * 15) = 18 := by decide +kernel


end RH.RootlessCount
