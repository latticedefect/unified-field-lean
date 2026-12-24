import Vendor.Whole.Dec18.TurokCmHartnollMp.RootlessWords

/-!
# The 146880 norm-4 vectors of the rootless rank-32 lattices

`RH.RootlessRungs` glues the record's two rank-32 codes, `RM(2, 5)` and `QR(31)`, into rootless even unimodular
lattices `L = 2Λ₀ ∪ (𝟙 + 2Λ₀)` (`L32rm`, `L32qr`, form `⅛ x·y`). Here their norm-4 vectors (`z·z = 32`) are counted:
146880 in each (`rm_shell_ncard`, `qr_shell_ncard`), the `q²` coefficient of `Θ_BW` (`rm_theta_two`, `qr_theta_two`).

The vectors fall into three shells, as Leech's 196560 do (`RH.LeechLattice.leechMin_ncard`):
* `(±1³²)`, one per codeword: `−1` on the word (`oneVec`, `2¹⁶ = 65536`);
* `(±4², 0³⁰)` (`fourVec`, `4·C(32, 2) = 1984`);
* `(±2⁸, 0²⁴)`, on a weight-8 word with an even set of minus signs (`octVec`, `620 · 2⁷ = 79360`).

The count is generic (`shell_ncard`): a self-dual doubly-even code of length 32, minimum weight 8, with 620 words of
weight 8, given by 16 rows with a right inverse. The 620 are the kernel's chunk counts of `RH.RootlessCount`'s
`rm_w8_c`, `qr_w8_c` (`rm_w8`, `qr_w8`).
-/

set_option autoImplicit false

namespace RH.RootlessCount

open Matrix Finset RH.OpenAIERH.Tensor RH.CodeLadder RH.RootlessRungs

/- The grh-compact port makes `Classical.decEq` an instance (see `RH.GlobalShtuka`); keep the computable ones. -/
attribute [local instance 10000] instDecidableEqFin Matrix.decidableEq ZMod.decidableEq

/-! ## 1. From the kernel's chunks to the weight-8 words -/

theorem countR_spec (P : ℕ → Bool) (j a : ℕ) :
    countR P j a = ∑ i ∈ range (2 ^ j), if P (a + i) then 1 else 0 := by
  induction j generalizing a with
  | zero => simp only [countR, pow_zero, Finset.sum_range_one, add_zero]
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

/-- The count over `2¹⁶` numbers is the sum of the sixteen chunks of 4096. -/
theorem countR_sixteen (P : ℕ → Bool) : countR P 16 0 =
    countR P 12 (4096 * 0) + countR P 12 (4096 * 1) + countR P 12 (4096 * 2) + countR P 12 (4096 * 3) +
    countR P 12 (4096 * 4) + countR P 12 (4096 * 5) + countR P 12 (4096 * 6) + countR P 12 (4096 * 7) +
    countR P 12 (4096 * 8) + countR P 12 (4096 * 9) + countR P 12 (4096 * 10) + countR P 12 (4096 * 11) +
    countR P 12 (4096 * 12) + countR P 12 (4096 * 13) + countR P 12 (4096 * 14) + countR P 12 (4096 * 15) := by
  rw [show (16 : ℕ) = 12 + 4 from rfl, countR_split]
  simp [Finset.sum_range_succ]

/-- The bits of `a` as a number below `2¹⁶`. -/
def natOf (a : Fin 16 → ZMod 2) : Fin (2 ^ 16) :=
  finFunctionFinEquiv (fun j => (⟨(a j).val, ZMod.val_lt (a j)⟩ : Fin 2))

theorem vecNat_natOf (a : Fin 16 → ZMod 2) : vecNat (natOf a : ℕ) = a := by
  funext j
  have h := finFunctionFinEquiv_symm_apply_val (natOf a) j
  rw [natOf, Equiv.symm_apply_apply] at h
  show (((natOf a : ℕ) / 2 ^ (j : ℕ) % 2 : ℕ) : ZMod 2) = a j
  rw [natOf, ← h]
  exact ZMod.natCast_zmod_val (a j)

theorem natOf_bijective : Function.Bijective natOf := by
  have hinj : Function.Injective natOf := fun a b h => by
    rw [← vecNat_natOf a, ← vecNat_natOf b, h]
  exact (Fintype.bijective_iff_injective_and_card natOf).2 ⟨hinj, by simp [ZMod.card]⟩

theorem sum_fun_eq_range (f : (Fin 16 → ZMod 2) → ℕ) :
    ∑ v, f v = ∑ k ∈ range (2 ^ 16), f (vecNat k) := by
  rw [← Fin.sum_univ_eq_sum_range (fun k => f (vecNat k))]
  exact Fintype.sum_bijective natOf natOf_bijective f (fun x => f (vecNat x)) fun a => by
    show f a = f (vecNat (natOf a : ℕ))
    rw [vecNat_natOf]

theorem wt_vecNat (g : Fin 16 → ℕ) (k : ℕ) : wt (vecNat k ᵥ* Gm g) = (setBits (wordOfF 16 g k)).length := by
  rw [wt_eq_sum_val, setBits, ← card_filter_range, Finset.card_filter]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Gm, vecMul_mask_eq]
  cases h : (wordOfF 16 g k).testBit x <;> simp [b2z, h]

/-- The number of weight-8 words of the code spanned by a mask basis is the kernel's count. -/
theorem count_w8 (g : Fin 16 → ℕ) :
    (univ.filter fun v : Fin 16 → ZMod 2 => wt (v ᵥ* Gm g) = 8).card = countR (isW8 g) 16 0 := by
  rw [Finset.card_filter, countR_spec, sum_fun_eq_range]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [wt_vecNat, zero_add]
  simp only [isW8, beq_iff_eq]

/-- **`RM(2, 5)` has 620 words of weight 8.** -/
theorem rm_w8 : (univ.filter fun v : Fin 16 → ZMod 2 => wt (v ᵥ* Gm rmMasksF) = 8).card = 620 := by
  rw [count_w8, countR_sixteen, rm_w8_0, rm_w8_1, rm_w8_2, rm_w8_3, rm_w8_4, rm_w8_5, rm_w8_6, rm_w8_7, rm_w8_8,
    rm_w8_9, rm_w8_10, rm_w8_11, rm_w8_12, rm_w8_13, rm_w8_14, rm_w8_15]

/-- **`QR(31)` has 620 words of weight 8.** -/
theorem qr_w8 : (univ.filter fun v : Fin 16 → ZMod 2 => wt (v ᵥ* Gm qrBasisF) = 8).card = 620 := by
  rw [count_w8, countR_sixteen, qr_w8_0, qr_w8_1, qr_w8_2, qr_w8_3, qr_w8_4, qr_w8_5, qr_w8_6, qr_w8_7, qr_w8_8,
    qr_w8_9, qr_w8_10, qr_w8_11, qr_w8_12, qr_w8_13, qr_w8_14, qr_w8_15]

