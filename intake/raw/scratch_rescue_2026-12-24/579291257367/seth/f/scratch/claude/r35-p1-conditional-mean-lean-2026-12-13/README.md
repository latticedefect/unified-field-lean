# R35 P1: conditional mean of the Wilson measure

This is an exact identity package over the actual 4D SU(2) Wilson measure, for every real β and every
periodic size L. It is not a decay estimate and not mass-gap progress: nothing is bounded by a number.

Base: `scratch/codex/r35-centered-wilson-2026-12-13` (CondMean, CondMeanMarkov); CondMeanFloor also
uses `scratch/codex/r35-visible-wilson-2026-12-13`. Namespace `R35.P1`. Notation: Ω = LatticeConfig 2 L,
E = wilsonExpectation 2 L, H = latticeHaar 2 L, S = wilsonAction 2 L β, A B D : Finset (Link L).

Definitions (CondMean.lean:157, :320; CondMeanMarkov.lean:39)
- `condMean β A F U = (∫ V, F (splice A U V) * exp (-S (splice A U V)) ∂H) / ∫ V, exp (-S (splice A U V)) ∂H`
- `rstar β D F U = condMean β D F U - E β F`
- `collarLinks A = ((Cut.boundary A).biUnion fun q => plaqLinks q.1 q.2.1 q.2.2) \ A`

Proved (F continuous unless noted; the verbatim hypotheses are in the files)
- T1 `condMean_cont`: Continuous (condMean β A F). `condMean_supports`: Supports Aᶜ (condMean β A F), any F.
- T2 `condMean_project`: J continuous, Supports Aᶜ J → E (F * J) = E (condMean β A F * J). `condMean_mean`: E (condMean β A F) = E F. `condMean_cross`: E (F * condMean) = E (condMean ^ 2).
- T3 `condMean_gain`: E (F ^ 2) - E (condMean ^ 2) = E ((F - condMean) ^ 2). `condMean_gain_nonneg`, `condMean_sq_le`.
- T4 `score_split`: hd, ∀ i, A i ⊆ D, ∀ i, Supports (A i) F → score β A F = E (rstar ^ 2) + E ((predictor β A F - rstar) ^ 2).
  `rstar_le_score`: same hypotheses → E (rstar ^ 2) ≤ score β A F.
- T8a `condMean_minimizes` (`condMean_closest`: the inequality): g continuous, Supports Aᶜ g →
  E ((F - g) ^ 2) = E ((F - condMean) ^ 2) + E ((condMean - g) ^ 2).
- T8 `jump_split`: Cut.average β (fun p => (F p.1 - F (exchange A p).1) ^ 2) =
  1 / 2 * E ((F - condMean) ^ 2) + Cut.average β (fun p => (condMean β A F p.1 - F (exchange A p).1) ^ 2).
  `jump_lower`: E ((F - condMean) ^ 2) ≤ 2 * that average. `jump_compose`: c ≥ 0, c * average ≤ κ → c / 2 * E (..) ≤ κ.
- T5 `condMean_tower`: A ⊆ B → condMean β B (condMean β A F) = condMean β B F. `condMean_nested_loss`: A ⊆ B → E ((F - condMean B) ^ 2) = E ((F - condMean A) ^ 2) + E ((condMean A - condMean B) ^ 2).
- T6 `rstar_nested` (exact difference), `rstar_antitone`: A ⊆ B → E (rstar B ^ 2) ≤ E (rstar A ^ 2).
- T7 `condMean_markov`: Supports A F (F need not be continuous) → Supports (collarLinks A) (condMean β A F).
- Floor (CondMeanFloor.lean), l any list of link sets inside D: `pass_floor` (exact); `direct_floor`: E F = 0 →
  E (rstar ^ 2) ≤ E (F ^ 2) - paid β l (diff F); `predictor_floor`: T4 hypotheses → E (rstar ^ 2) ≤ score β A F - paid β l (diff (predictor β A F)).

Not proved: any bound on E (rstar ^ 2), on the jump average or on a cap; any decay, spectral or mass-gap statement.
T8 writes the jump explicitly; the expression is the body of `R35.Cut.jump`
(`scratch/codex/r35-wilson-mixed-loss-2026-12-13/ContrastSite.lean:17`), which this packet does not import.

Replay: `R35_CACHE=<dir> bash replay.sh`; `<dir>` holds Codex's verified visible-packet snapshot
(`frozen-visible.oleans`, `frozen-visible/`; 248 objects, manifest digest pinned in `replay.sh`). It takes the
compute lock, recompiles VisibleBalance, VisibleCut, VisibleList (digests checked against Codex's record) and
this packet with strict flags in the pinned Lean 4.33.1 image, then runs `leanchecker` and the 70-name axiom
audit. Limitation: the 248 upstream objects are not rebuilt from source here. Evidence: `replay.txt`.
