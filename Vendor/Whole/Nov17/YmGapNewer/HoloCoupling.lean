-- PORT: ym_gap `YMGap/HoloCoupling.lean` (latticedefect/ym_gap; on disk as `.lake/ym_gap/YMGap/HoloCoupling.lean`), brought
-- into the build beside `LadderGap` on 2026-12-24 by `scripts/ymgap_port/bring_in.py`. The import lines are rewritten to this
-- repository's modules; the imports `YMGap.FoldTerminal` are dropped; 1 ranges (182 of 276 lines) that need ym_gap's or
-- OpenAI's Yang-Mills library beyond the modules of `Ports/OpenaiYm` are cut, each marked `-- PORT` where it stood; 1 lines are
-- repaired for this pin, each marked `-- PORT`. Nothing else is changed.

import Vendor.Whole.Nov17.YmGapNewer.ErgoStiffness

/-!
# The weak coupling is the holographic coupling from node to node (2026-11-24)

Tom, 2026-11-24: "and the weak coupling is the holographic coupling from node to node please"; asked which reading,
"E₈ nodes, Kerr areas".

## What the record had

A pair of levels `x ≥ y > 0` is a Kerr hole with `2M = x + y`, `a² = xy` and horizons `x`, `y` (`KerrOrbits`); its
stiffness under a twist is `y/(x + y)` (`ErgoStiffness.pairStiff`), the ergoregion's share. On `E₈` the pair of an icosian
`v` is `(par v, perp v)` (`ErgoStiffness.stiffE`), and one rung is `E8Block.Ico.up`, multiplication by `φ`:
`par ↦ φ² par`, `perp ↦ ψ² perp = φ⁻² perp` (`Ico.par_up`, `Ico.perp_up`).

## What is here

1. **The coupling is the ratio of the horizon areas.** `kerrArea x y r = 4π(r² + xy)`, the area of the horizon at radius
   `r`; `areaOut = 4πx(x + y)`, `areaIn = 4πy(x + y)`. `holo x y = areaIn/areaOut`. **`holo_eq`**: it is `y/x`, the
   propagator. **`pairStiff_eq_share`**: the stiffness is the inner horizon's share of the horizon area.
   **`holo_odds`**: the stiffness's odds are the area ratio.
2. **A node's excited weight is its coupling to the power of the period.** `nodeSpec`: the two levels as a spectrum.
   **`excited_node`**: `ex(N) = holo^N`; **`p_node_le`**: the doubling defect is at most `2 holo^N`.
3. **From node to node on `E₈`.** `holoE v = holo (par v) (perp v)`. **`holoE_up`**: one rung multiplies the coupling
   by `φ⁻⁴`; **`holoE_up_iterate`**: `k` rungs by `φ^{−4k}`. The weak coupling weakens by a fixed holographic factor per
   node: the horizon areas move apart by `φ⁴`.
4. **The golden closure from node to node.** **`node_closure`**: along the ladder with periods `N_{k+1} ≥ φ N_k` (the
   golden inflation), the own-period excited weight `x_k = holoE(upᵏ v)^{N_k}` has `x_{k+1} ≤ x_k^φ`.
   **`node_tendsto`**: with `holoE v < 1` it tends to `0`.
5. **On their lattice.** **`HoloNodeAt g β`** (open): finite spectra, one per side, matching their partition functions at
   the two periods of the defect, whose excited weight at the torus's own period is at most an `E₈` node's coupling to
   that power, `ex_n(n) ≤ holoE(v)ⁿ`. **`defect_tendsto_of_holoNode`**: `P(β, n) → 0`. Doors: S5
   (`periodDefectConnected_of_trajectoryHoloNode`), the connected terminal with `FoldBlock`, and the terminal with
   `DoorWiring.ComponentsTerminal` (`jointExistenceWithGap_of_holoNode_foldCorr`).

## What it does not

`HoloNodeAt` at `bar` is a uniform gap there, quantised to `E₈`'s values (`perp/par` of an icosian, moving by `φ⁻⁴` a
rung); it is not weaker than the gap at `bar`. Nothing here makes their transfer pair a node of `E₈` (as for
`ErgoStiffness.A1gStiffRungsAt`); the areas are of the Kerr hole that reads the pair, not of a metric.

Standard axioms (checked 2026-11-24).
-/

set_option autoImplicit false

noncomputable section

namespace YangMills.HoloCoupling

open Filter Finset
open scoped Topology goldenRatio
-- PORT: the source opened `YM`, `YM.Lattice`, `YangMills.TorusLattice`, `CompressionDoor`, `ConnectedStart`, `VitaliDoor`, `TrajectoryDoor`, `TraceConcentration`, `E8Block` and `CubeSkeleton` here, used only in the range cut below.

/-! ## 1. The coupling is the ratio of the horizon areas -/

/-- The area of the horizon at radius `r` of the Kerr hole of the pair `(x, y)`: `4π(r² + a²)`, `a² = xy`. -/
def kerrArea (x y r : ℝ) : ℝ := 4 * Real.pi * (r ^ 2 + x * y)

/-- The outer horizon's area. -/
def areaOut (x y : ℝ) : ℝ := kerrArea x y x

/-- The inner horizon's area. -/
def areaIn (x y : ℝ) : ℝ := kerrArea x y y

lemma areaOut_eq (x y : ℝ) : areaOut x y = 4 * Real.pi * x * (x + y) := by unfold areaOut kerrArea; ring
lemma areaIn_eq (x y : ℝ) : areaIn x y = 4 * Real.pi * y * (x + y) := by unfold areaIn kerrArea; ring

/-- **The holographic coupling of a pair**: the inner horizon's area over the outer's. -/
def holo (x y : ℝ) : ℝ := areaIn x y / areaOut x y

/-- **The holographic coupling is the propagator `y/x`.** -/
theorem holo_eq {x y : ℝ} (hx : 0 < x) (hxy : 0 < x + y) : holo x y = y / x := by
  unfold holo
  rw [areaIn_eq, areaOut_eq]
  have := Real.pi_pos
  field_simp

/-- **The stiffness is the inner horizon's share of the horizon area.** -/
theorem pairStiff_eq_share {x y : ℝ} (hxy : 0 < x + y) :
    ErgoStiffness.pairStiff x y = areaIn x y / (areaOut x y + areaIn x y) := by
  unfold ErgoStiffness.pairStiff
  rw [areaIn_eq, areaOut_eq]
  have := Real.pi_pos
  field_simp

/-- **The stiffness's odds are the area ratio.** -/
theorem holo_odds {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    ErgoStiffness.pairStiff x y / (1 - ErgoStiffness.pairStiff x y) = holo x y := by
  rw [ErgoStiffness.pairStiff_odds hx hy, holo_eq hx (by linarith)]

-- PORT (unified-field-lean, 2026-12-24): the source's parts 2 to 5 (`nodeSpec`, `excited_node`, `p_node_le`; `holoE`,
-- `holoE_eq`, `psi_sq`, `holoE_up`, `holoE_up_iterate`; `holoE_nonneg`, `phi_inv_pow_le_one`, `node_closure`, `node_tendsto`;
-- `HoloNodeAt`, `defect_tendsto_of_holoNode`, `FamilyTrajectoryHoloNode`, `periodDefectConnected_of_trajectoryHoloNode`,
-- `jointExistenceWithGapConnected_of_holoNode_foldCorr`, `jointExistenceWithGap_of_holoNode_foldCorr`) are cut here: they need
-- `Spectrum` and `LevelCount` of ym_gap's `FoldTerminal` chain, `psi_sq_pos`, `par_iter_pos` and `perp_iter_pos` of ym_gap's
-- `PlaquetteLevels`, and OpenAI's `JointExistenceWithGap`, none of which is in this build. Source lines 94 to 275.
end YangMills.HoloCoupling
