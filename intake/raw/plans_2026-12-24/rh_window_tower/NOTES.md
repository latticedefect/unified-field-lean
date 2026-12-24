# The window realisation tower, restated as its refutation (2026-12-24)

Tom: "multiple agents to review the Riemann and Yang-Mills lean and look for areas that haven't been stitched together or
opens the ones that have been fixed and just go fix it." Brief: `plans_2026-12-23/stitch_review/briefs/rh_window_tower.json`,
candidates R1-21 and R2-12 (one correction, both kept by the checker).

## What changed in the Lean

The node `RH.NaturalHodgeWiring.windowRealisation_tower` stated `windowRealisation_tower_statement`
(`Nonempty WindowRealisationTower`) by `sorry`. The tree proves the negation twice, so the node now states the negation and
is closed:

- `Theorems/Thm_RH_NaturalHodgeWiring_windowRealisation_tower.lean`:
  `theorem RH.NaturalHodgeWiring.windowRealisation_tower : ¬ windowRealisation_tower_statement`, by
  `p2m_exact_reverting @P2MW.S_RH_NaturalHodgeWiring_windowRealisation_tower.solution`.
- `Solutions/S_RH_NaturalHodgeWiring_windowRealisation_tower.lean`:
  `theorem P2MW.S_RH_NaturalHodgeWiring_windowRealisation_tower.solution : ¬ RH.NaturalHodgeWiring.windowRealisation_tower_statement
  := RH.RealisationNoGo.windowRealisation_tower_false`.

Both modules built with `lake build <module>`. `Axioms.lean` here prints standard axioms for the node, its solution, the two
refutations and the door (`axioms.out`), and checks that the second refutation has the node's type.

## What it joins

A `WindowRealisationTower` asks, at every scale `x`, for a finite Brandt level `B x` at one prime `p` and a linear window map
`v x : (ℝ → ℝ) →ₗ[ℝ] (Fin H → ℂ)` with `weilForm x g = Re ⟪v g, v g⟫` on photon-free windows, Hecke-equivariant and
Fricke-fixed. The node now joins the natural Hodge route's input to the two constructions that rule it out:

1. **Fricke visibility** (`RH.RealisationNoGo`, `Vendor/Whole/Nov07/RealisationNoGo.lean`, the solution's proof). At `ℓ = p`
   Hecke equivariance and Fricke-fixedness give `v (heckeW_p g − g) = T_p v g − v g = 0`, so the Weil form vanishes on the
   Fricke defect (`weilForm_blind`). On a photon-free bump of half-width `a ≤ log p / 4` the defect is `−g` near 0 and
   carries at least `∫ g²`; its transform is at most `(2√p + 1) ∫ |g|`, so below a cutoff its energy is small for small `a`,
   and above the cutoff the archimedean kernel beats the prime sum (`weilForm_ge_energy`), giving
   `weilForm x (heckeW_p g − g) ≥ ½ ∫ (heckeW_p g − g)² > 0` (`frickeVisible`). Contradiction at the tower's prime
   (`not_windowRealisation_tower`, `windowRealisation_tower_false`).
2. **The level-2 rank count** (`RH.Connections.WindowTower.not_windowRealisation_tower`,
   `Vendor/Whole/Nov08/WindowTowerRefuted.lean`). The level-2 base proof (`RH.Stitch.B2.photonFree_le_two`) bounds the
   archimedean integral below by `cert · π ∫ h²` with the rational certificate `cert > 0` (`decide +kernel`), so the Weil
   form at level 2 is strictly positive on nonzero photon-free windows; a family of `2H + 2` windows maps into a space of real
   dimension `2H + 1`, so some nonzero photon-free window lies in the kernel of `v 2`, where the realisation makes the Weil
   form 0.

So the door `RH.NaturalHodgeWiring.riemannHypothesis_of_windowRealisation_tower` (Hodge hypothesis of each Brandt level →
natural Hodge level → `rh_of_natural`) has a refuted input as stated. The route's remaining form in the tree is the direct
limit: `RH.TowerLimitRealisation.limitWindowRealisation_statement` ⇒ RH
(`Theorems/Thm_RH_TowerLimitRealisation_riemannHypothesis_of_limitWindowRealisation.lean`). Neither refutation is applied
to it in the tree (searched: `grep -rnE "¬ *limitWindowRealisation_statement|not_limitWindowRealisation"` over every `.lean`,
no match). Whether the Fricke argument carries to the limit is the open question this correction leaves.

## Filed with it

`dag/transfer.yaml` (the solution's row), `dag/nodes.yaml` (tier and statement of the node), `dag/STATE.md` (the tower-limit
row, §6 and "Loose in the record": 4 open statements), `dag/backlog.tsv` (one row, no route), `Solutions.lean` (one line),
`scripts/holesview.py` and `scripts/mathview.py` (the node's open-statement entries removed; the holes note said
"Not proved in Lean", which was wrong since Nov 08).

## Not built

- No `Vendor/Whole/Dec24/WindowTowerCorrection/` folder: the correction is the node and its solution, nothing else to state.
- `dag/ROUTES.md`, `dag/graph.jsonl` and the viewer are not regenerated (run once, after everything is in).
- Not rebuilt: `Vendor.Dec13.TieOut` and the 280 `Solutions/S_RH_TieOut_*` that import it. TieOut imports the node's module
  but uses no constant of it (grep), so the next `lake build` recompiles them with no change.
