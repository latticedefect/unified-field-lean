import Mathlib
import Vendor.Whole.Dec31.ComputableEq.ComputableEq
import Vendor.Whole.Dec31.ThesisCh4.HeckeLadder
import Vendor.Whole.Dec31.ThesisCh4.CharPoly
import Vendor.Whole.Dec31.ThesisCh5.HeckeTable

/-!
# Thesis chapter 8 (September text), §8.5.4: the Hecke family on the matter sector of level 167

Work list: `dag/plans/2026-12-31_thesis_ch8_lean_todo.md`.

**Used by name.** `RH.ThesisCh4.charpoly_eq`, `qbZ` (the characteristic polynomial of `B₂(167)` is
`(T − 3)(T² + T − 1)Q_b(T)`), `RH.ThesisCh4.HeckeLadder.golden_hecke_table` (every `B_q`, `3 ≤ q ≤ 97`, acts on the golden
plane as `a + b·B₂`), the tree's Hecke matrices `B3 … B97`, `RH.ThesisCh5.HeckeTable.hecke_traces`, `tower_walks`
(the level-197 traces), `RH.Thesis.Framework.Constants.σ_values`.

**The method.** `B_q` keeps the constant vector (eigenvalue `q + 1`, the Eisenstein photon) and the golden plane (the pair
`μ = a + bλ`, `λ² + λ − 1 = 0`, so `μ₁ + μ₂ = 2a − b`, `μ₁μ₂ = a² − ab − b²`); the twelve orbit-b eigenvalues are what is
left. So the orbit-b power sums are `p_k^{(b)}(T_q) = tr B_q^k − (q + 1)^k − (μ₁^k + μ₂^k)`, and `μ₁³ + μ₂³ = t³ − 3tn`.

**What is proved here.**
* **`orbitB_hashimoto`** (#124): `Q_b(2) = 13`, `Q_b(1) = −47`, for the tree's `Q_b` (a factor of the characteristic
  polynomial, `charpoly_eq`): the chapter's `N₊` and `−L₈`.
* **`orbitB_power_sums`** (#127): `p₁, p₃` of the twelve matter eigenvalues at `T₂, T₃, T₇, T₁₁, T₁₃, T₁₇, T₂₉`:
  `(2, 11)`, `(3, 12)`, `(11, 194)`, `(0, 36)`, `(9, 72)`, `(·, 192)`, `(·, −168)`, every entry of the chapter's two
  tables, computed from the tree's matrices.
* **`golden_split`** (#126, a correction): the golden pair of `T_q` has `(μ₁ − μ₂)² = 5b²`, so it collapses to one
  rational eigenvalue exactly when `b = 0`; on the tree's table that happens at **`q = 5, 11, 47`** (`golden_collapse`), and
  at `q = 5` the operator is `−1` on the plane.
* **`cross_level`** (#129): `137 = σ₂(197) + σ₂(167) + L₈ − N₊ = 53 + 50 + 47 − 13` on the tree's traces.

**Corrections to the chapter.** (1) "`T₅` is excluded because 5 ramifies in `ℚ(√5)`": the collapse of the golden pair is
`b_q = 0`, which also happens at `q = 11` (`a₁₁ = 0`) and `q = 47` (`a₄₇ = 7`), primes that are inert or split in `ℚ(√5)`,
not ramified. For the newform `167.2.a` (prime level, trivial character) there is no inner twist that forces `a₅ ∈ ℚ`;
`a₅ = −1` is a fact of this form, not the ramification mechanism. (2) "small `|Q_b^{(T_ℓ)}(2)|` at exactly `{2, 3, 7}`" is
a finite scan; only `Q_b^{(T₂)}(2) = 13` is proved here (the others need the orbit-b polynomials of `B₃`, `B₇`).

**What it teaches.** The matter sector is what the photon and the golden pair leave; every number in §8.5.4's tables is a
trace of the tree's Hecke matrices with those two removed. The golden plane is a `ℤ[φ]`-module on which every `T_q` is
`a + bφ`; its "force" structure is the integer `b_q`.

**Triviality check.** Traces of explicit `15 × 15` integer matrices, by the kernel; `golden_split` is algebra over any
commutative ring.
-/

set_option autoImplicit false

namespace RH.ThesisCh8.Sept

open Matrix Polynomial RH.ThesisCh4.HeckeLadder

/-- **The orbit-b Hashimoto values** `Q_b(2) = 13`, `Q_b(1) = −47`, with `Q_b` a factor of the characteristic polynomial. -/
theorem orbitB_hashimoto : RH.Connect.BrandtCharpoly.brandt167.charpoly = (X - 3) * (X ^ 2 + X - 1) * RH.ThesisCh4.qbZ ∧
    RH.ThesisCh4.qbZ.eval 2 = 13 ∧ RH.ThesisCh4.qbZ.eval 1 = -47 := by
  refine ⟨by rw [RH.ThesisCh4.charpoly_eq, RH.ThesisCh4.cpZ_factor], ?_, ?_⟩ <;>
  · simp [RH.ThesisCh4.qbZ]

/-- The orbit-b power sum `tr T^k − (q + 1)^k − (μ₁^k + μ₂^k)` for `k = 1, 3`, with `t = 2a − b`, `n = a² − ab − b²`. -/
def orbB1 (T : Matrix (Fin 15) (Fin 15) ℤ) (q a b : ℤ) : ℤ := T.trace - (q + 1) - (2 * a - b)
def orbB3 (T : Matrix (Fin 15) (Fin 15) ℤ) (q a b : ℤ) : ℤ :=
  (T ^ 3).trace - (q + 1) ^ 3 - ((2 * a - b) ^ 3 - 3 * (2 * a - b) * (a ^ 2 - a * b - b ^ 2))

/-- **The orbit-b power sums** at the Hecke operators of the chapter's tables (golden data from `golden_hecke_table`;
`T₂ = B₂` acts as `0 + 1·B₂`). -/
theorem orbitB_power_sums :
    (orbB1 RH.Connect.BrandtCharpoly.brandt167 2 0 1, orbB3 RH.Connect.BrandtCharpoly.brandt167 2 0 1) = (2, 11) ∧
    (orbB1 B3 3 (-1) (-1), orbB3 B3 3 (-1) (-1)) = (3, 12) ∧
    (orbB1 B7 7 (-2) 1, orbB3 B7 7 (-2) 1) = (11, 194) ∧
    (orbB1 B11 11 0 0, orbB3 B11 11 0 0) = (0, 36) ∧
    (orbB1 B13 13 (-3) (-1), orbB3 B13 13 (-3) (-1)) = (9, 72) ∧
    orbB3 B17 17 (-2) 1 = 192 ∧ orbB3 B29 29 3 (-2) = -168 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- **The golden pair's splitting**: if `λ₁ + λ₂ = −1`, `λ₁λ₂ = −1`, then `(a + bλ₁ − (a + bλ₂))² = 5b²`. -/
theorem golden_split {R : Type*} [CommRing R] (l1 l2 a b : R) (hs : l1 + l2 = -1) (hp : l1 * l2 = -1) :
    (a + b * l1 - (a + b * l2)) ^ 2 = 5 * b ^ 2 := by
  have : (l1 - l2) ^ 2 = 5 := by linear_combination (l1 + l2 - 1) * hs - 4 * hp
  linear_combination b ^ 2 * this

/-- **Where the golden pair collapses**: among the tree's table `b = 0` exactly at `q = 5, 11, 47`, with `T₅ = −1`,
`T₁₁ = 0`, `T₄₇ = 7` on the plane. -/
theorem golden_collapse : OnGolden B5 (-1) 0 ∧ OnGolden B11 0 0 ∧ OnGolden B47 7 0 ∧ OnGolden B3 (-1) (-1) ∧
    OnGolden B7 (-2) 1 := by
  obtain ⟨h3, h5, h7, h11, -, -, -, -, -, -, -, -, -, h47, -⟩ := golden_hecke_table
  exact ⟨h5, h11, h47, h3, h7⟩

/-- **The cross-level `137`**: `σ₂(197) + σ₂(167) + L₈ − N₊`. -/
theorem cross_level : (RH.ThesisCh4.Cascade.Bm RH.FillM8.c197 ^ 2).trace + RH.Thesis.Framework.Constants.σ 2 + 47 - 13 = 137 := by
  have h := RH.ThesisCh5.HeckeTable.tower_walks.1
  simp only [Prod.mk.injEq] at h
  rw [h.2.1, RH.Thesis.Framework.Constants.σ_values.2.1]
  norm_num

end RH.ThesisCh8.Sept
