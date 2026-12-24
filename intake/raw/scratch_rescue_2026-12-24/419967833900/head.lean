import Vendor.Whole.Dec18.TurokCmHartnollMp.RootlessRungs

/-!
# The 146880 norm-4 vectors of the rootless rank-32 lattices

`RH.RootlessRungs` glues the record's two rank-32 codes, `RM(2, 5)` and `QR(31)`, into rootless even unimodular
lattices `L = 2Λ₀ ∪ (𝟙 + 2Λ₀)` (`L32rm`, `L32qr`, form `⅛ x·y`). Here their norm-4 vectors (`z·z = 32`) are counted:
146880 in each (`rm_shell_ncard`, `qr_shell_ncard`), the `q²` coefficient of `Θ_BW` (`rm_theta_two`, `qr_theta_two`).

The vectors fall into three shells, as Leech's 196560 do (`RH.LeechLattice.leechMin_ncard`):
* `(±1³²)`, one per codeword: `−1` on the word (`oneVec`, `2¹⁶ = 65536`);
* `(±4², 0³⁰)` (`fourVec`, `4·C(32, 2) = 1984`);
* `(±2⁸, 0²⁴)`, on a weight-8 word with an even set of minus signs (`octVec`, `620 · 2⁷ = 79360`).

The 620 weight-8 words of each code are counted by the kernel over all `2¹⁶` words of the record's mask bases
(`rmMasksF`, `qrBasisF`), in 4096-word chunks (`rm_w8`, `qr_w8`). The count is generic in the code
(`shell_ncard`): a self-dual doubly-even code of length 32 and minimum weight 8 with 620 words of weight 8.
-/

set_option autoImplicit false

namespace RH.RootlessCount

open Matrix Finset RH.OpenAIERH.Tensor RH.CodeLadder RH.RootlessRungs

attribute [local instance 10000] instDecidableEqFin

/-! ## 1. The weight-8 words, counted by the kernel -/

/-- The `16 × 32` generator matrix of a mask basis. -/
def Gm (g : Fin 16 → ℕ) : Matrix (Fin 16) (Fin 32) (ZMod 2) := Matrix.of fun j (x : Fin 32) => b2z ((g j).testBit x)

/-- Is word `k` of the mask basis `g` of weight 8. -/
def isW8 (g : Fin 16 → ℕ) (k : ℕ) : Bool := (setBits (wordOfF 16 g k)).length == 8

/-- `P` counted on the `2^j` numbers from `a`. -/
def countR (P : ℕ → Bool) : ℕ → ℕ → ℕ
  | 0, a => if P a then 1 else 0
  | j + 1, a => countR P j a + countR P j (a + 2 ^ j)

theorem countR_spec (P : ℕ → Bool) (j a : ℕ) :
    countR P j a = ∑ i ∈ range (2 ^ j), if P (a + i) then 1 else 0 := by
  induction j generalizing a with
  | zero => simp [countR]
  | succ j ih =>
    simp only [countR]
    rw [ih, ih, pow_succ, mul_two, Finset.sum_range_add]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [add_assoc]

theorem countR_split (P : ℕ → Bool) (j : ℕ) : ∀ i a : ℕ,
    countR P (j + i) a = ∑ c ∈ range (2 ^ i), countR P j (a + 2 ^ j * c)
  | 0, a => by simp
  | i + 1, a => by
    rw [← add_assoc]
    simp only [countR]
    rw [countR_split P j i a, countR_split P j i (a + 2 ^ (j + i)), pow_succ, mul_two, Finset.sum_range_add]
    congr 1
    refine Finset.sum_congr rfl fun c _ => ?_
    congr 1
    ring

