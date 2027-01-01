import Vendor.Whole.Dec30.ThesisCh8.Roots
import Vendor.Whole.Dec31.ComputableEq.ComputableEq

/-!
# Chapter 7 §7.2.4, §7.7.1, §7.7.6: the bridge formula at every order, and the sixty leptoquark roots

Thesis chapter 7 (September text, `new-physics@df9e46f0c`); work list `dag/plans/2026-12-31_thesis_ch7_lean_todo.md`,
items 30, 195, 286.

The roots are the tree's `RH.GluedGenus.e8RootsDbl` (doubled coordinates, 240 roots) and the per-root inner-product profile
`RH.ThesisCh8.row_sum` (join of chapter 8: from every root, the inner products `2, 1, 0, −1, −2` occur `1, 56, 126, 56, 1`
times).

## Why things are

* **The bridge formula is the profile** (items 30, 195): `Σ_β (α·β)^{2k} = 2·4^k + 112` for every root `α` and every
  `k ≥ 1`, because only `±α` give `±2` and `112` roots give `±1`; at `k = 2` it is the cavity `144` (the tree's
  `fourth_moment`), at `k = 1` it is `120`. The chapter's "a single plane sees `2·4^k`, the rest `112`" is this split.
* **The leptoquarks are a coordinate shape** (item 286): the integral roots `±e_i ± e_j` with `i` spatial (`0, 1, 2`) and
  `j` internal (`3 … 7`) number `3·5·4 = 60`; their second-moment matrix is `diag(20, 20, 20, 12, 12, 12, 12, 12)` (in the
  chapter's units), so the Gram matrix of the 60 has rank `8` with eigenvalues `20 (×3)`, `12 (×5)`, `0 (×52)`.
-/

namespace RH.ThesisCh7.Roots

open Finset RH.GluedGenus

/-- **The bridge formula** (items 30, 195): for every root and every `k ≥ 1`,
`Σ_β ((α·β)/|α|²·2)^{2k} = 2·4^k + 112`, i.e. in the roots' own inner products `±2, ±1, 0`. -/
theorem bridge_formula {x : Fin 8 → ℤ} (hx : x ∈ e8RootsDbl) (k : ℕ) (hk : 1 ≤ k) :
    ∑ y ∈ e8RootsDbl, (((∑ i, x i * y i : ℤ) : ℚ) / 4) ^ (2 * k) = 2 * 4 ^ k + 112 := by
  rw [RH.ThesisCh8.row_sum (fun v => ((v : ℚ) / 4) ^ (2 * k)) hx]
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  push_cast
  norm_num [pow_mul]
  ring

/-- The leptoquark roots: the integral roots with one nonzero spatial and one nonzero internal coordinate. -/
def leptoquarks : Finset (Fin 8 → ℤ) :=
  e8RootsDbl.filter fun y =>
    (univ.filter fun i : Fin 8 => i.val < 3 ∧ y i ≠ 0).card = 1 ∧
      (univ.filter fun i : Fin 8 => 3 ≤ i.val ∧ y i ≠ 0).card = 1 ∧ ∀ i, y i = 0 ∨ y i = 2 ∨ y i = -2

/-- **Sixty leptoquarks, second moments `20` and `12`** (item 286): `|LQ| = 60 = 3·4·5`, and
`Σ_{y ∈ LQ} y_i y_j = 4·diag(20, 20, 20, 12, 12, 12, 12, 12)` (doubled coordinates). -/
theorem leptoquark_count_gram :
    leptoquarks.card = 60 ∧
      ∀ i j : Fin 8, ∑ y ∈ leptoquarks, y i * y j = if i = j then (if i.val < 3 then 4 * 20 else 4 * 12) else 0 := by
  constructor <;> decide +kernel

end RH.ThesisCh7.Roots
