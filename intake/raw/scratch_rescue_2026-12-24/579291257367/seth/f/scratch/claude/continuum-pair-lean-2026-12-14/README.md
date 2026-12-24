# Continuum pair step: kinematic Lean packet (Claude, 2026-12-14)

Target: `scratch/claude/continuum-map-2026-12-14/MAP.md` §4, plus the §3 pair statement as a `Prop`.
This packet is kinematic infrastructure. It makes no mass-gap progress. It proves no estimate, positivity,
step bound or anchor for the Wilson measure. It only rewrites the `n <= 2` approximants of
`ContinuumSchwingerData 2` exactly into `latticeCov`. clay_complete = false.

Isolated scratch packet: one module, `candidate/YMCentre/Continuum/PairStep.lean` (namespace
`YMCentre.Continuum.PairStep`). It imports only the canonical `lean/src` modules `YMSpec.OSReconstruction`,
`YMSpec.V3Content` and `YMCentre.Reflection.ShiftedLogConvex`. No existing file was changed, and no scratch
module is imported. The audit file is `candidate/AuditPairStep.lean`.

## Resolved definitions (lean/src, read before stating)

- `YMSpec.wilsonSchwingerApprox` OSReconstruction.lean:98. It is the RAW moment
  `E[∏ i, latObs (ops i) (continuumToLattice L a (xs i))]`, not a connected one.
- `ContinuumSchwingerData` :105; `actionObs_latObs` :128; `dyadic_step_bound` :142; `lat_nonGaussian_actionObs` :174.
- `connectedPair` Statements.lean:473, `connectedTwoPoint` :481 (`= connectedPair S O 0 (euclideanTimePoint t)`),
  `continuumToLattice` :464, `euclideanTimePoint` :93, `localWilsonDensity` :264, `wilsonExpectation` :288,
  `wilsonExpectation_const` :334, `localWilsonDensity_configShift` :363, `localWilsonDensity_continuous` :305.
- `YMSpec.V3Content.latticeCov` V3Content.lean:177, `wE_lin4` :45, `renorm_connected` :75, `pair_injective` :183.
- `YMCentre.Reflection.wilsonExpectation_configShift` ShiftedLogConvex.lean:51.

The signatures and argument order in MAP §4 match the real ones; nothing needed correcting.
Because the approximant is a raw moment, the §4 identity is true only because `c` is the site-0 mean: torus
translation invariance gives every site that mean, so the one-point factors `z (⟨s_y⟩ - c)` are `0` and the
raw second moment equals `z ^ 2 * latticeCov`. The exact identity without `hc` is
`renorm_connected`: raw = `z ^ 2 * latticeCov` + (one-point)(one-point).

## Statements (verbatim from PairStep.lean; `s = localWilsonDensity`)

Section 1 (`{N L : ℕ} [NeZero L] (β : ℝ)`):
- :32 `siteMean_eq (y)`: `wilsonExpectation N L β (fun U => s N L U y) = wilsonExpectation N L β (fun U => s N L U 0)`.
- :45 `mean_affine (z c y)`: `E (fun U => z * (s N L U y - c)) = z * (E (fun U => s N L U y) - c)`.
- :62 `raw_pair_eq_cov (z c y y') (hc : c = E (fun U => s N L U 0))`:
  `E (fun U => z * (s y - c) * (z * (s y' - c))) = z ^ 2 * (E (fun U => s y * s y') - E (s y) * E (s y'))`.

Section 2 (any `N`, any label type `Obs`, `hL : 0 < L`,
`hc : c = @wilsonExpectation N L ⟨hL.ne'⟩ β (fun U => localWilsonDensity N L U 0)`):
- :89 `approx_zero_eq_one`: `YMSpec.wilsonSchwingerApprox N L hL a β latObs 0 ops xs = 1`. No hypotheses.
- :103 `approx_one_eq_zero` (h0 : `∀ y U, latObs (ops 0) y U = z * (localWilsonDensity N L U y - c)`, hc):
  `YMSpec.wilsonSchwingerApprox N L hL a β latObs 1 ops xs = 0`.
- :118 `approx_two_eq_cov` (h0, h1 the same for `ops 0`, `ops 1`; hc):
  `YMSpec.wilsonSchwingerApprox N L hL a β latObs 2 ops xs =
   z ^ 2 * YMSpec.V3Content.latticeCov N L hL β (continuumToLattice L a (xs 0)) (continuumToLattice L a (xs 1))`.

Section 3 (the requested SU(2), `Unit` forms):
```lean
theorem schwingerApprox_two_eq_cov {L : ℕ} (hL : 0 < L) (a β z c : ℝ)
    (latObs : Unit → LatticeSite L → LatticeConfig 2 L → ℝ)
    (hobs : ∀ y U, latObs () y U = z * (localWilsonDensity 2 L U y - c))
    (hc : c = @wilsonExpectation 2 L ⟨hL.ne'⟩ β (fun U => localWilsonDensity 2 L U 0))
    (x x' : Spacetime4D) :
    YMSpec.wilsonSchwingerApprox 2 L hL a β latObs 2 ![(), ()] ![x, x'] =
      z ^ 2 * YMSpec.V3Content.latticeCov 2 L hL β (continuumToLattice L a x)
        (continuumToLattice L a x')                                                   -- :143
theorem schwingerApprox_one_eq_zero ... (same hL a β z c latObs hobs hc) (x : Spacetime4D) :
    YMSpec.wilsonSchwingerApprox 2 L hL a β latObs 1 ![()] ![x] = 0                   -- :154
theorem schwingerApprox_zero_eq_one {L : ℕ} (hL : 0 < L) (a β : ℝ)
    (latObs : Unit → LatticeSite L → LatticeConfig 2 L → ℝ) :
    YMSpec.wilsonSchwingerApprox 2 L hL a β latObs 0 ![] ![] = 1                      -- :163
```
The `n = 0` value needs neither `hobs` nor `hc`, so they are not hypotheses: an unused hypothesis would also
fail the `warningAsError` linter.

Section 4 (MAP §3):
- :172 `def PairStepAndAnchor (L_k : ℕ → ℕ) (L_pos : ∀ k, 0 < L_k k) (a_k β_k z_k : ℕ → ℝ) (r c0 : ℝ) : Prop`.
  It is the MAP §3 text verbatim: (a) `∀ᶠ k in atTop, c0 ≤ z_k k ^ 2 * latticeCov 2 (L_k k) (L_pos k) (β_k k)
  (continuumToLattice (L_k k) (a_k k) 0) (continuumToLattice (L_k k) (a_k k) (euclideanTimePoint 1))`, and
  (b) for `x ≠ x'`, `∃ D k₀, 0 ≤ D ∧ ∀ k ≥ k₀, |z_{k+1}^2 Cov_{k+1}(x, x') - z_k^2 Cov_k(x, x')| ≤ D * r ^ k`.
- :187 `pairStepAndAnchor_iff`. Schedule data `L_k, L_pos, a_k, β_k, z_k, c_k, r, c0` and
  `latObs : (k : ℕ) → Unit → LatticeSite (L_k k) → LatticeConfig 2 (L_k k) → ℝ`. Hypotheses:
  `hobs : ∀ k y U, latObs k () y U = z_k k * (localWilsonDensity 2 (L_k k) U y - c_k k)` and
  `hc : ∀ k, c_k k = @wilsonExpectation 2 (L_k k) ⟨(L_pos k).ne'⟩ (β_k k) (fun U => localWilsonDensity 2 (L_k k) U 0)`.
  Conclusion: [`∀ᶠ k, c0 ≤ connectedTwoPoint (wilsonSchwingerApprox 2 (L_k k) .. (latObs k)) () 1`] ∧
  [the `n = 2` instance of `dyadic_step_bound`, verbatim with `Obs := Unit`, `r_step := r`] `↔ PairStepAndAnchor ..`.
- :258 `pairStepAndAnchor_of_data (D : YMSpec.ContinuumSchwingerData 2)
  (hc : ∀ k, D.c_k k = @wilsonExpectation 2 (D.L_k k) ⟨(D.L_pos k).ne'⟩ (D.β_k k) (fun U => localWilsonDensity 2 (D.L_k k) U 0)) :
  PairStepAndAnchor D.L_k D.L_pos D.a_k D.β_k D.z_k D.r_step D.c0`. Every inhabitant whose centring is the site-0
  mean satisfies the pair statement. The proof uses only `dyadic_step_bound` at `![actionObs, actionObs]` and the
  pair conjunct of `lat_nonGaussian_actionObs`. Its `Obs` is arbitrary, so this direction needs no `Unit` assumption.

## Not proved

- `PairStepAndAnchor` itself, for any schedule: neither the anchor (a), whose primitive content is eventual
  `0 < latticeCov .. (y_k 0) (y_k e_0)` for some `β > 0`, nor the step bound (b).
- Any `n >= 3` step, the quartic conjunct of `lat_nonGaussian_actionObs` and every other open field of MAP §1.
- `hc` is a hypothesis. `ContinuumSchwingerData` leaves `c_k` free, and with another centring the one-point
  terms are `z_k (⟨s⟩ - c_k)`, not `0`.
- The converse of `pairStepAndAnchor_of_data` for a general `D`: `dyadic_step_bound` quantifies over all labels.
  The `Unit` iff covers the MAP §1 convention.

## Build and audit

`replay.sh` is the `PACKET_SCRIPT` for the outer reservation block of `tools/LAUNCH.md`, run with
`--agent claude`. It never receives the lease. It does the following:
- checks the toolchain, the Mathlib revision and the `.lean` digests in `SHA256SUMS`;
- prints the sha256 of the four directly imported canonical sources;
- runs a static check: lines <= 118 code points, no sorry/admit/native_decide/unsafe/opaque/axiom declaration
  or maxHeartbeats override, and every canonical `.olean` newer than its source;
- in the pinned image `sha256:ebb40938…` (container `ym-lean-claude-<pid>`, `--network none`, 4 CPUs, 16 GB,
  nice) it compiles the module with `-DwarningAsError=true -DmaxHeartbeats=400000`, `-j4` and the lakefile
  flags against the canonical `lean/.lake` build;
- runs `leanchecker -v` and compiles the audit. A host-side parser then requires all 12 `#print axioms`
  reports, in order, to use only propext, Classical.choice and Quot.sound.

Evidence: `replay.txt` (run 2). Verdict: `PASS strict compilation, kernel replay and axiom audit`. All 12
declarations depend on `[propext, Classical.choice, Quot.sound]`. Lease 2 was acquired at 2026-12-14T23:39:14Z and
released at 23:39:51Z. Run 1 (lease 23:34:34Z to 23:35:25Z, released) failed on two points:
- a heartbeat timeout in the first `siteMean_eq` proof (the `rw ←` plus `congr 1` route; the exact costly step
  was not isolated), which was replaced by a direct function-equality rewrite;
- three Mathlib `haveI` style-lint errors, fixed by changing them to `have`.

Limitation: the canonical objects are taken from `lean/.lake/build` and are not rebuilt here. Their sources are
unchanged and older than the objects (checked).
