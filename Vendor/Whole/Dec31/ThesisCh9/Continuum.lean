import Mathlib
import Vendor.Whole.Dec30.ThesisCh9.GapFloor
import Vendor.Whole.Dec28.SerreLaw.Joins
import Vendor.Whole.Nov17.YmGapNewer.Ramanujan167a
import Vendor.Whole.Dec31.ThesisCh4.Spectrum167
import Vendor.Whole.Dec31.ComputableEq.ComputableEq

/-!
# Thesis chapter 9 (September text) §9.1.3, §9.6: the vertical-tower limit and the Osterwalder–Schrader checks, by the tree's names

Work list `dag/plans/2026-12-31_thesis_ch9_lean_todo.md`, §9.1.3 and §9.6. The chapter's "five links" of the executed
vertical-tower limit (ch14 receipt 067: reflection positivity per level → Deligne floor per level → Serre convergence → explicit
limit object → limit gap) are all theorems of the tree:

* **Floor per level and its sharpness** (`tower_floor`): along the supersingular networks at every prime `ℓ`, every cusp value has
  gap `≥ (√ℓ − 1)²`, and `(√ℓ − 1)²` is the greatest lower bound (the tree's `RH.ThesisCh9.tower_gap`). The chapter's
  "the gap rides the tower onto the Deligne floor from above" is this, proved at every level, not measured at 156.
* **Serre's limit and the explicit tree** (`tree_moments_two`): at `ℓ = 2` the closed-walk counts per class tend to `3, 15, 87,
  543` (the tree's `RH.SerreLaw.walks_two`, `walks_four`, `walks_six_two`, `walks_eight_two`): the 3-regular tree's return
  counts, the chapter's "INTEGER moments".
* **OS-3 / OS-6 at level 167** (`reflection_167`): the Brandt mass `m` is stationary, `m B₂ = 3m` (the tree's
  `RH.ThesisCh4.stationary`), and `m_i B₅(i, j) = m_j B₅(j, i)` (`YangMills.Ramanujan167.brandt167q5_balance`): `B_q` is
  self-adjoint in the mass-weighted inner product, the "Brandt mass-weighted symmetrization" of OS-3; the photon is its top
  eigenvector (Perron, OS-6).

**What this does not do.** The Clay statement is about four-dimensional Yang–Mills; this is the one-point (class-graph)
model of the chapter. The tree's four-dimensional gap is `RH.PatchWide.uniformGap_wide` at strong coupling.
-/

set_option autoImplicit false

namespace RH.Thesis.Framework.YangMills

open Filter Topology

/-- **The floor at every level, and it is sharp** (the tree's `tower_gap`, first two parts). -/
theorem tower_floor (ℓ : Nat.Primes) :
    (∀ j, ∀ l ∈ (RH.PastExtremal.brandtStep (RH.PastExtremal.SupersingularSerre.net ℓ j)).vals,
        (√((ℓ : ℕ) : ℝ) - 1) ^ 2 ≤ (((ℓ : ℕ) : ℝ) + 1) - l) ∧
      IsGLB {g : ℝ | ∃ j, ∃ l ∈ (RH.PastExtremal.brandtStep (RH.PastExtremal.SupersingularSerre.net ℓ j)).vals,
        g = (((ℓ : ℕ) : ℝ) + 1) - l} ((√((ℓ : ℕ) : ℝ) - 1) ^ 2) :=
  ⟨(RH.ThesisCh9.tower_gap ℓ).1, (RH.ThesisCh9.tower_gap ℓ).2.1⟩

/-- **The 3-regular tree's moments `3, 15, 87, 543`** as the limits of the closed-walk counts along the tower at `ℓ = 2`. -/
theorem tree_moments_two :
    Tendsto (RH.SerreLaw.walks RH.SerreLaw.two 2) atTop (𝓝 3) ∧
      Tendsto (RH.SerreLaw.walks RH.SerreLaw.two 4) atTop (𝓝 15) ∧
      Tendsto (RH.SerreLaw.walks RH.SerreLaw.two 6) atTop (𝓝 87) ∧
      Tendsto (RH.SerreLaw.walks RH.SerreLaw.two 8) atTop (𝓝 543) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := RH.SerreLaw.walks_two RH.SerreLaw.two
    rw [RH.SerreLaw.two_coe] at h; convert h using 2; norm_num
  · have h := RH.SerreLaw.walks_four RH.SerreLaw.two
    rw [RH.SerreLaw.two_coe] at h; convert h using 2; norm_num
  · have h := RH.SerreLaw.walks_six_two
    convert h using 2; simp [Framework.YMClosure.Theorem_YM2.tree_walks_q2_len6]
  · have h := RH.SerreLaw.walks_eight_two
    convert h using 2; simp [Framework.YMClosure.Theorem_YM2.tree_walks_q2_len8]

/-- **Mass-weighted self-adjointness at 167** (OS-3, OS-6 of the chapter's one-point model). -/
theorem reflection_167 :
    Matrix.vecMul RH.Connect.BrandtGolden.mass167 RH.Connect.BrandtCharpoly.brandt167 = 3 • RH.Connect.BrandtGolden.mass167 ∧
      ∀ i j, YangMills.mass167 i * YangMills.Ramanujan167.brandt167q5 i j =
        YangMills.mass167 j * YangMills.Ramanujan167.brandt167q5 j i :=
  ⟨RH.ThesisCh4.stationary, YangMills.Ramanujan167.brandt167q5_balance⟩

end RH.Thesis.Framework.YangMills
