# STATE — where the proof stands (2026-11-13)

The one page to read first. It is kept by hand, so every claim names the Lean statement or the generated file it rests on;
where it and a generated file differ, the generated file wins. Checked on 2026-11-13 against `dag/ROUTES.md` (generated
2026-11-10 at `df10a293`; no file of `Theorems/`, `Definitions/`, `Solutions/`, `Vendor/` has changed since), `dag/INVENTORY.md`
(generated 2026-11-13) and `compute/INDEX.md`. §10 is the reassessment of 2026-11-13: every door read off Lean, with the live path read statement by statement on 2026-11-14.

## 0. The documents: what each one is, and which are current

| document | what it is | current? |
|---|---|---|
| `dag/STATE.md` | this page: the live path, what is proved, every route with its door and open input, where the work is | yes (2026-11-13) |
| `dag/ROUTES.md` | generated from Lean: the live path, every sealed door and its hypotheses, which routes use each statement | yes (DAG unchanged since it was generated) |
| `dag/INVENTORY.md`, `dag/inventory/*.tsv` | generated: every Lean declaration in `intake/`, sealed or not, folder by folder, with `sorry`, axioms, compile records | yes (`scripts/inventory.py`) |
| `dag/viewer/index.html`, `dag/graph.jsonl`, `dag/intake_graph.jsonl` | generated: the clickable map of the frozen statements and, marked intake, the theorems of the 143 intake files of 2026-11-07 … 11-15 that compile 
as modules; not in the map: `plans_2026-11-12/odd_prime_two/OddPrimeTwoLevel.lean` with its certificate and `plans_2026-11-12/p2_theta/` (each compiled in a build folder of its own, `.lake/intake_build_oddcheck`, 
`.lake/intake_build_p2`, which `scripts/intake_graph.py` does not search) (`scripts/intake_modules.tsv`; `scripts/intake_graph.py` builds them into `.lake/intake_build/` and reads their dependencies, doors and axioms 
off Lean) | yes |
| `compute/INDEX.md` | generated: every receipt and its verdict | yes (`scripts/receipts-index.py`) |
| `intake/raw/plans_<date>/<folder>/NOTES.md` | the working notes of each intake folder (listed with their folders in `dag/INVENTORY.md` §2) | each as of its last edit; read the Lean beside it |
| `dag/plans/2026-11-10_wire_routes.md` | the build plan for the routes in intake (order of building) | yes; its route table is merged into §4 here |
| `dag/plans/` (the other 45) | dated plans of the units, 2026-10-25 to 11-09 | history |
| `LIVE_PROOF.md` | §8: the register of negatives, by date (the rule: a negative verdict goes there the same day); §0–§7: snapshots of 2026-10-24 to 10-31 and the map inherited from `new-physics/brandt_bridge` (2026-10-22) 
| §8 yes; §0–§7 history, superseded by this page |
| `dag/YM_MAP.md` | Yang–Mills: §8 is where the 4D mass gap stands; §§1–6 are the comparison written 2026-11-11 | §§7–8 yes (2026-12-23); §§1–6 not re-checked against Lean (Tom: built on stale docstrings and notes), so use §4 here 
for what is in Lean |
| `dag/backlog.tsv` | the filing list of intake files (generated 2026-11-06 for 2026-10-30 … 11-06, appended since) | partial; `dag/INVENTORY.md` is the complete list |
| `intake/MANIFEST.md` | every copy into `intake/`, from where and at which commit | yes |
| `dag/nodes.yaml`, `dag/transfer.yaml` | the node registry and the ledger | yes |
| `docs/ARCHITECTURE.md`, `TRUST.md`, `SWARM.md`, `docs/SESSION_NOTES.md` | the rules and how to work here | where they differ from `CLAUDE.md` (no branches since 2026-11-06; wiring first), `CLAUDE.md` wins |
| `paper/current/main.md` | the write-up of 2026-10-26 | not updated since |
| `README.md`, `SKILL.md`, `references/` | Prove2me's own platform docs | not about this proof |

## 1. The live path

```
RiemannHypothesis (Mathlib)
 └ RH.riemann_hypothesis
    └ RH.Stitch.riemannHypothesis_of_widen_core        the widening step at every n ≥ 2 gives RH
       ├ n = 2  RH.Stitch.TransferStep.widen_core_two   from level 3
       └ n ≥ 3  RH.Stitch.TransferStep.widen_core_ge_three   closed 2026-12-13: RH.ConnectLeeYang.widen_core_iff_riemannHypothesis
                applied to RH.OpenAIERH.riemannHypothesis (OpenAI's ERH proof as ported in the tree, standard axioms)
                ≡ RH.WidenRicci.widen_iff_ricci (intake, standard axioms): the step is the sign of the flowed bracket at Ricci
                  time t = (λ_n² − 1)/2, λ_n = log(n+1)/log n (the archimedean kernel at u/√(1+2t), the primes rigid at
                  log m/λ); the steps multiply to log N/log 3 (prod_stepDilation); poleOp_dilate: the dilated photon leg is
                  the Ricci-flowed one plus the mass (1 − λ⁻²)/4
                ≡ RH.WidenRicci.flowedPrimes_input_iff (intake, standard axioms): the record's Ricci-scaling door
                  (RH.Thesis.BanachWiden.riemannHypothesis_of_ricciScaling_approx) on the flow from the flowed primes
                  (flowedStart ≥ 0 by the level below) to the rigid ones: hscale free, hpos exactly the step;
                  widen_of_ricciScaling: for any family the door's hypotheses force the step
                ≡ RH.WidenRicci.widen_iff_moved (intake, standard axioms, on the explicit formula RH.EFBridge): W_n(g) is
                  λ_n² times the zero side of g(λ_n ·) with every zero moved to ½ + λ_n(ρ − ½) (weilForm_eq_moved; the edge
                  term at n + 1 vanishes, autocorr_edge_eq_zero): on the line the zeros only speed up, each off-line pair is
                  pushed out in both partners (scaleAbout_swap) and pays −B², B = ∫ h sinh(λδt) sin(λγt)
                from RH (RH.TieOut, plans_2026-12-13/rh_tie_out/, kernel-checked): the tied side of
                  RH.ConnectLeeYang.widen_core_iff_riemannHypothesis gives this statement, so it needs RH and nothing more
                  (DAG: RH.TieOut.Open.Stitch.TransferStep.widen_core_ge_three, unit 66); every statement the record proves equivalent to RH
                  is derived the same way: of 467 equivalences 118 tied and 39 consistent; of 607 doors 80 tie and 13 tie
                  given a prime parameter; no refuted statement (VacuousDoors included) follows from RH; DAG unit 65:
                  279 nodes Theorems/Thm_RH_TieOut_*, 68 more in Vendor.Dec13.TieOut (TIE_OUT.md)

GRH for Dirichlet L right of ½ (Mathlib's DirichletCharacter.LFunction; the comparator's GRH_for_comparator)
 └ RH.generalized_riemann_hypothesis   CLOSED 2026-12-14 (Tom: "Yes, close it"): Solutions/S_RH_generalized_riemann_hypothesis.lean
    is the term New.grh (grh-compact's GRH, ported whole at Ports/GrhCompact), standard axioms; the second root (Tom 2026-11-21)
    → RiemannHypothesis by the sealed RH.AlpoClose.riemannHypothesis_of_everyCharacter (EveryCharacter is this statement, rfl)
    → the strip forms GRH_zeros_for_comparator, GRH_primitive_zeros_for_comparator by GRHStrip.zeros_of_grh
      (verification/comparator/Solution.lean, standard axioms)
    ← RH.AlpoSkeleton.everyCharacter_of_stepanov (intake, standard axioms): from N4s alone, the Stepanov count on windows
      at every cyclic level, OPEN (stepanov_on_windows); the windowed Landau step formB_strip_cyc is proved
    ← RH.AlpoSkeleton.Slope.everyCharacter_of_inertAux (intake, standard axioms): from hosts on windows (host_on_windows,
      OPEN) and inert auxiliary integers on windows (inert_aux_on_windows, OPEN): the slope layer under Core's core_gm
    ← RH.AlpoSkeleton.Lift.everyCharacter_of_lift (intake, standard axioms): from hosts on windows and nearly orthogonal
      lifted rows on windows (lift_on_windows, OPEN): the construction under the slope layer
    ← RH.AlpoTopShape.everyCharacter_of_vWin_hyps (intake, standard axioms, plans_2026-11-21/alpo_topshape/): the outside
      tree's TopShape, TopPlug and Green's classification compiled here (17,293 modules copied unchanged, 0 failed), their
      EveryCharacter = ours by rfl; from VWin (OPEN here) and Nonempty HypsAlt (OPEN here)
      (the skeleton's Gz, gChi, L'/L(1, χ), primitive characters, ZeroFreeAll, windows, size windows and the N4 quantity
      (Level.cyc ψ).Gm checked equal to theirs in Lean, and our size_bound proves their GrowthSizeBound: RH.AlpoTranslit,
      standard axioms)
      → RH.AlpoTopKerr (standard axioms): the whole KerrPicture, the step across the ergospheres' touch at every rung
        (touch_step_of_vWin_hyps), the residual at every touch ratio, widen_core_ge_three; green_kerr_degree and
        green_degree_touch (no hypothesis: Green's cuspidal degrees as prod 2 g^(i/2) sinh(i touch))
    ← RH.FamilyUpper.everyCharacter_of_char_upper (intake): from Gz + 2 Re gChi(χ) ≤ C x^{1/2+ε} at all large x, OPEN
    ← RH.LevelZ.everyCharacter_of_systems (intake, standard axioms): from integer Stepanov systems on windows (Siegel's lemma;
      (a) collapse p^{mult p} ∣ Z, (b) Z ≠ 0, (c) log|Z| ≤ m·main + m x^{1/2+ε}), OPEN (system_on_windows); N4 in its one slot
      quick tests (level_z/NOTES.md): integer and Gaussian Vandermondes have linear excess (best 0.0083 x, 0.047 x); a smooth
      distance profile Π d^{R(d)} reaches ≈ 0.03 √(s x) at knot spacing s, and the optimal profile is the Möbius profile
      in OpenAI's prices (RH.OpenAIERH.Tensor, in the tree at Vendor/Whole/Dec12/OpenaiErh/, standard axioms): LevelZ is the one-site
      case (OneSitePrice.levelZ_price: p-adic price drop of Z = v_p(Z) log p, product formula caps the total at log|Z|); on many
      sites each block's collapse survives the sum up to W(s) log n (ManySiteLevelZ.levelZ_manySite); the many-site upper
      bound is OpenAI's ArithmeticBound, proved here on our pin, standard axioms (openai_erh/port/, d6cd2f384)
      watched on numbers (receipt 2026-12-14_tensor_watch, TEST POSITIVE): LevelZ's linear loss sits at moduli q > x/4
      (93–99.7 %), where ⌊j/p⌋ keeps ½ of the band's log 3; their tags give Dwork's k(p−1)/p² per power there, m per
      output from Frobenius at q, ledger loss O(√log m) against m log q (loss/count 3.3e−4 at X = 10⁸); one two-leg
      tensor without powers counts ~1e−6 of the integer; the m tags are their theorem, not measured
    ← RH.OpenAIERH (plans_2026-12-12/openai_erh/; 21 of its files in the tree at Vendor/Whole/Dec12/OpenaiErh/ (`RH.OpenAIERH.riemannHypothesis : RiemannHypothesis` on the standard axioms from the tree, through OpenAI's 
Main theorem); in intake: ERHUnder (rho-delta) and the node `heckeOfDirichlet` (HeckeOfDirichletNode.lean), which the GRH door takes as hypothesis, proved in the tree as `RH.BilliardBound.heckeOfDirichlet` 
(`Vendor/Whole/Dec22/HartnollAdelic/DirichletHecke.lean`: OpenAI's place-indexed idèles are Mathlib's as topological groups, `ideleEquiv`, and each Dirichlet character `χ` gives `heckeChar N χ`), so their route gives GRH 
for Dirichlet `L` with no hypothesis (`RH.BilliardBound.generalizedRH_openai`, `dirichletCriticalLine_openai`, standard axioms); its converse is proved too (`RH.BilliardBound.dirichlet_of_hecke`, `HeckeDirichlet.lean`); 
every door standard axioms): OpenAI's ERH (openai/math @0a7d702b,
      Dec 12 release) on our pin, their definitions and 40-module statement layer compiled as text (sources/, port_layer.py);
      dirichletCriticalLine_of_heckeCriticalStrip + generalizedRH_of_dirichletCriticalLine reach this root (RootCheck types it
      by the root constant), CriticalLine.riemannHypothesis reaches RH, Under.criticalLine_of_inputs is their
      critical_line_of_comparison; their proof cone (1080 files) is ported (copied, -- PORT: repairs) and in the tree as lean_lib
      OAIPort (Ports/OpenaiErh, e97c24673, built by targeted lake build):
      HasDigitPrimes (6daf6a9ff), PrimeTarget (f7e18a635) and ArithmeticBound (d6cd2f384) are proved here on our pin, standard
      axioms, and so are their strip doors heckeCriticalStrip_of_criticalLine and artinCriticalStrip_of_criticalLine (7c936f8bb);
      GainLowerBound is proved in the tree (OAIPort, its cone 559/559 modules, gainLowerBound on the standard axioms
      from the tree's build, openai_erh/port/axioms.out), and their whole Main cone builds in the tree (1077/1077, 85917352f; their
      abc cone too, 508/508, abc on the standard axioms, plans_2026-12-14/abc_port/): from
      the tree's build their four inputs, both strip doors, dedekindZeta_criticalLine and their riemannHypothesis :
      _root_.RiemannHypothesis are on the standard axioms (openai_erh/port/axioms.out); ERHNodes' three port-backed nodes are
      the port theorems (ERHDefs aliases the port's definitions, af662a974); closed here: our heckeOfDirichlet (`RH.BilliardBound.heckeOfDirichlet`, so `generalizedRH_openai` has no hypothesis); their
      FormalConjectures.lean proves GRH for primitive Dirichlet characters directly (through cyclotomic Artin L), so once
      GainLowerBound is in it gives this root a third way; joins: their
      Frobenius-class count = Dirichlet character sums (CountJoin, LevelJoin) = Alpöge's Gm at Level.cyc plus named terms
      (GmJoin.gm_cyc_eq); their prime excess Scale.Excess σ_a⁻¹ on ℚ(ζ_N) is a band inequality on those character sums with
      weight dLog at every t ∈ H, once N b² < X (ExcessJoin.excess_iff_charSums_of_large); with plans_2026-12-13/twin_gold_fqt
      (RH.TwinGoldFqt.windowed_pole, dictionary): the pole argument of Lichtman's F_q[T] twin primes and the windowed Landau
      step are one statement in two coordinates (α = q^ρ, x = q^s)
    ← grh-compact's New.grh (Alpöge's proof, Anthropic's rewrite, lsernau/grh-lean @72fead1), the whole cone of New.Main in
      the tree at Ports/GrhCompact (lean_lib GrhCompact, 795/795 built, 62 -- PORT: lines in 43 of the 290 files copied
      2026-12-14; Tom: "just port it", "just fix the errors"; intake/raw/plans_2026-12-14/grh_full_port/): New.grh :
      DirichletLNonvanishingRightOfHalf on [propext, Classical.choice, Quot.sound], New.zeta_zeros_on_line New.grh :
      RiemannHypothesis; New.grh has exactly the type of the GRH root RH.generalized_riemann_hypothesis (checked in
      grh_full_port/Axioms.lean); the root is closed by it (2026-12-14, Solutions/S_RH_generalized_riemann_hypothesis.lean); his lifted rows
      (New.Rows.*: MemberOrthogonality, Separation, RowVolume, StackedDeterminants) are built
    ← RH.ProfileZ.everyCharacter_of_profiles (intake, standard axioms): natural-number distance profiles with the level's
      twisted inequalities on windows, OPEN (profile_on_windows); exact by sz_eq_sum_moebius (Sz = Σ μ(j) Sl(x/j)), and
      riemannHypothesis_of_moebius_bound: a one-sided bound on that smoothed Möbius sum gives RH through the sealed GzDoor
    ← RH.IwasawaNode.everyCharacter_of_iwasawa (intake, standard axioms): the outside tree's Iwasawa-tower count VWin (Ш lengths
      of Tate twists over the 2-power cyclotomic pages, an input here) with UnitLink and HostSupply, OPEN; through the icosian
      field VWinIcosian (√5 ∈ E, the golden level); iwasawaCount_zero: with the lengths abstract the count is free
    ← RH.TowerDoors.riemannHypothesis_of_icosian_tower (intake, standard axioms): the tower door on the icosian Iwasawa tower
      (pages the icosian levels 𝔭ⁿ⁺¹ as half-step families at a split prime q, the bound of Ramanujan an input, degeneracy maps
      with totalMass_eq: the pages' mass grows as N𝔭ⁿ), and on any tower of families (riemannHypothesis_of_tower), OPEN (hconv
      along the tower); tower_input_iff_rh: the input is a DeficitLimit q, as strong as RH and no stronger; with its maps free it
      says nothing about the tower (intake RH.HconvLevels.tower_door_says_nothing: under RH every tower with a mass-zero vector
      of positive pencil per page meets it with Φ a multiple of that vector); hconv on the levels' own maps (Realisation: linear,
      Hecke-intertwining, mass-zero, Gram forms → W) gives the deficit doors' convergence (deficitLimit_of_realisation) and RH,
      but RH already follows from the Gram forms alone (riemannHypothesis_of_gram): the pages' Ramanujan is never used
      (on the Iwasawa tower the convergence is free, intake RH.IwasawaHconv, standard axioms: averaging down a layer does not
      raise the Gram form, gram_avg_le, so along a family compatible with the degeneracy maps the Gram forms normalised by N𝔭ⁿ
      increase, ngram_mono, and converge when bounded; an old form's stays flat, ngram_pullback; riemannHypothesis_of_iwasawa:
      linear compatible maps whose normalised Gram forms reach the Weil form in the supremum give RH; OPEN that identification;
      beyond RH it is exactly reach, zero_meets_all_but_reach; with T_q intertwined every page fills only measures on
      [−2√q, 2√q], localized_moment_nonneg; quick test hconv/scratch/iwasawa_fill.py: ζ's T_q-moment matrices meet those
      conditions on every span tested (q = 2, 3, levels 5, 11, 4 and 8 windows), and they catch a fake off-line zero at height 30
      that W alone does not; quick test hconv/scratch/tower_fill.py: the icosian pages of level 3ⁿ fill the interval up the
      tower, largest gap 0.043 at (2) and 0.019 at 11a at level 243, Kesten–McKay distance 0.034 and 0.036; left of reach: one
      linear compatible Hecke-intertwining family realising ζ's measures for all windows at once)
    ← RH.SpiralTime.riemannHypothesis_of_spiralTransport (intake, standard axioms): an external golden-spiral time field (the
      Kerr time flow at rate log φ, turn n: w ↦ g(φⁿw) at level x^{φ^{−n}}) takes every window to the proved base (turned_nonneg);
      the door's input, the spiral carrying positivity back, is equivalent to RH (spiralTransport_iff_rh); asked one half step
      (rate log φ / 2) at a time it chains to the base and is still equivalent to RH (halfStepTransport_iff_rh)
    ← RH.CrossThread.rh_iff_two_threads (intake, standard axioms): RH iff every nontrivial zero's eigenvalue p^ρ + p^(1−ρ) is
      real at 2 and at 3, with no bound (beside RH.LightCone.rh_iff_zeros_confined, one prime with the cone bound): real at
      both exactly when the Casimir is real (two_threads_iff_casimir); a twisting mode real at both is on the line
      (twisting_pinned), one that twists and advances is cross-threaded at 2 or 3; the photon's deficit is a pure boost,
      −4ℓ^x sinh²(x log ℓ / 2) (photon_deficit); open input: the zeros' reality at 2 and 3, which is RH; the icosian tower's
      cycles are duty cycles (intake RH.TowerCycle.tower_cycle: 2^k ≡ ±1 mod 5^{n+1} iff the twist π/(2·5ⁿ) lines up at rung k)
    ← RH.ModeClock.rh_iff_zeros_clocks (intake, standard axioms): RH iff every nontrivial zero's flow t ↦ e^{(ρ−½)t} (at t = log p
      the light-cone coordinate p^(ρ−½)) comes back; a flow comes back exactly on the line (periodic_iff_line), off it it never
      repeats, the photon's goes straight along the ray to √p (real_iff_ray, photon_at_prime); in imaginary time Wick rotation
      swaps the real modes and the line (flow_wick, wick_photon: the photon is ½ + i/2); open input: the zeros' flows come back,
      which is RH
    ← RH.DRHDoors.riemannHypothesis_of_deepRHZeta (intake, standard axioms): the deep RH for ζ in the record's form (the
      pole-corrected Euler products converge locally uniformly on Re s > ½, the comparator's DRH_zeta_for_comparator) gives
      RH through the sealed RH.DeepRH.zeta_pole_corrected_door; with the deep RH for characters on the critical line
      (DRH_for_comparator: convergence, to a nonzero limit wherever L(½ + it, χ) ≠ 0) everyCharacter_of_deepRH gives the GRH
      root's statement, proved with no sorry, OPEN only the two deep forms (Conrad's step primeSeriesRight_of_ne_zero_limit,
      lFunction_ne_zero_of_primeSeriesRight, and exists_LFunction_ne_zero_on_line: a non-principal L is not zero on the whole line, now proved for primitive χ by intake RH.DeepEquiv.exists_ne_zero_on_line from the 
outside tree's finiteness of the zeros in a window;
      each Euler factor on the line is its prime's Kerr hole and never vanishes, intake RH.KerrFactor.euler_factor_normSq,
      euler_factor_ge, which does not decide the limit of the infinite product)
      (one point of the line per character is enough, intake RH.ClockSum.everyCharacter_of_clockSums, standard axioms: if the
      clock sum Σ_{p≤x} (z_p + z_p²/2), z_p = χ(p)p^{−it}/√p (the coin times the clock over the horizon), converges at one height
      t, the products at ½ + it converge to a nonzero limit (tendsto_prod_of_clockSum; the cubic remainders are proved
      absolutely summable) and L(s, χ) ≠ 0 on Re s > ½ (lFunction_ne_zero_of_clockSum); DeepRHChar gives the clock sums
      (clockSum_of_deepRHChar); OPEN for characters: one height per χ where the clock sum converges, which is itself at least
      GRH for χ (by the same door); past second order everything is proved, so the open part is Σ_p χ(p)p^{−it}/√p; measured:
      compute/receipts/2026-10-30_deep_bridge (A))
      (with geometry, at every level: intake RH.GeometricClock.level_deepRH and RH.DeepEveryLevel.deepRH_every_level, standard
      axioms: from the FLT tree's λ² ≤ 4ℓ the Satake roots are on the circle, the level's clocks are pure twists, and its clock
      sum converges on the critical circle off its zeros; the photon's diverges; ζ's clocks p^{−it} are not the powers of one
      Frobenius, no_single_frobenius, nor of finitely many, intake RH.PhaseIndependence.no_finite_frobenius (the prime
      logarithms are ℚ-independent, log_primes_linearIndependent), so this stops at the passage from the levels to ζ, hconv)
      (the front smoothed, with a rate: intake RH.FrontWave, plans_2026-11-22/hecke_touch/, standard axioms, no route: the
      de la Vallée Poussin sum is the sharp clock sum with its front averaged over m, …, 2m − 1 (vp_eq_average_sharp); summed
      by parts twice its doubling step is at most 3/(m²|1 − w|²) for every clock on the circle (vp_doubling,
      dm_second_diff_le), so it converges at rate 4/(m²|1 − w|²) (vp_tendsto); on a page or a level the step is at most
      3/m² Σ_j 1/|1 − w_j|² (page_front_wave, level_front_wave); quick tests scratch/drh_wave.py: on the tower's pages the
      front taper falls faster than any power once N passes about 10h, where the sharp front rings at about 2h/N; the
      sharp front's ringing is what deep RH asks to vanish)
      (the explicit formula pulled from the outside tree: intake RH.ExplicitPull, same folder, standard axioms, no route:
      GlobalTheory.ExplicitFormulaClosed.explicit_formula_closed and ExplicitFormulaRight.recip_bound, compiled in
      .lake/alpo_topshape_scratch, give psi_grh_bound: under GRH for primitive χ, ψ₀(χ, u) = O(√u log² u); deep RH in
      Conrad's form is PsiLittleO, o(√u log u), one log u below)
      (smoothed deep RH at the centre, counting form: intake RH.SmoothedPsi and RH.ZeroSq, same folder, standard axioms, no
      route: under GRH the zeros' Σ 1/(|ρ||ρ + 1|) is bounded at every height (zsumR_recip_sq_le, from the outside window
      counts), so the prime sum averaged over the front [x, 2x] is O(√x) (avgPsi_grh_bound) and meets Conrad's condition
      (avgPsi_littleO); the sharp ψ₀ stays O(√x log² x) and its PsiLittleO is deep RH proper; heights t ≠ 0 not here;
      GRH wired, intake RH.GRHWire, standard axioms: grhChi_of_everyCharacter (EveryCharacter and the outside zero symmetry
      give every zero on the line), so avgPsi_littleO_of_everyCharacter and, through the compiled TopShape door,
      avgPsi_littleO_of_vWin_hyps: the smoothed half from the same two inputs as RH; at every height, intake RH.PsiOne and
      RH.TwistedPsi, standard axioms: under GRH Ψ₁ = ∫ψ₀ = O(u^{3/2}) (psiOne_bound), the prime sum at height t
      (Σ Λ(n)χ(n)n^{−it}, less the pole's part) is x^{−it}ψ₀ + it∫ψ₀ u^{−it−1} + [χ = 1] (psi0t_eq), and its front average is
      O((1 + |t|)²√x), so it meets Conrad's condition at every height (avgPsiT_littleO, ..._of_everyCharacter,
      ..._of_vWin_hyps); in Euler product form, intake RH.ZeroDist, RH.IntegralConv, RH.EulerLog, standard axioms: the Euler
      log truncated at prime powers is ψ₀(x)x^{−s}/log x + J(x) + [χ = 1]2^{1−s}/log 2 (eulerLog_eq), J converges under GRH
      when L(½ + it, χ) ≠ 0 (Jint_tendsto: windows of the outside explicit formula, each zero one oscillating integral at most
      (4|s| + 4)/(|γ − t| log X), summed by zsumR_recip_dist_le), the boundary term averaged over the front tends to 0, so the
      front-averaged Euler log converges at every non-zero point of the line (avgEulerLog_tendsto, ..._of_vWin_hyps); the sharp
      Euler log converges iff ψ₀(x)/(√x log x) → 0, deep RH proper, the one open term; the door, intake RH.DeepEquiv, standard
      axioms: sharpEuler_iff_psiLittleO (at every non-zero point of the line the sharp Euler product converges iff
      PsiLittleO χ), sharpEuler_height_independent, exists_ne_zero_on_line, deepRH_iff and deepRH_iff_of_vWin_hyps: deep RH in
      Euler product form everywhere on the line for every primitive character is the single open statement DeepRHPrimitive,
      ψ₀(x, χ) = o(√x log x) for every primitive χ; read as the stopped hole, intake RH.StoppedHole, standard axioms: the
      pixel ψ₀(v)v^{−½}/log v flowed for time δ (its front average over [x, (1 + δ)x]) is at most K/(δ log x) under GRH
      (flowPix_bound), tends to the pixel as δ → 0⁺ (flowPix_tendsto_pix), and PsiLittleO χ iff the flowed pixels tend to 0
      uniformly in δ ∈ (0, 1] (psiLittleO_iff_uniformStop); deepRH_iff_uniformStop: deep RH is that uniform stop, the
      price 1/δ removed; Hawking 1975 on the rungs, intake RH.HawkingRungs, standard axioms: the redshifted mode is a clock
      x^{iγ} and its continuation gives e^{−πγ} (hawking_continuation), κ(D) = (D − 2)/(D(D − 1)) with mirror D − 2 ↦ 2/(D − 2)
      and hottest rung 2 + √2 (kap_dual, kap_le), taken down to D = 2 the emission stops except the superradiant band ω < m
      (planck_cold, superradiance_survives) and the Hawking–Page matter lets go, leaving the Haar measure (zRung_cold): the
      cold limit darkens the clocks rather than restoring them; the Hawking–Page paper read again (its eq. 1 was already in
      RH.HorizonWindow, thesis_holonomy, 2026-11-16: T_HP at the photon rung, T_min at the rest rung D = 2 where the horizons
      of the Frobenius factor at 2 coincide); a second dictionary 1/κ(D) = 3 + 2πT_AdS((D − 2)/2),
      so the gravitational Hawking–Page point r = R is the photon rung and T_min the hottest rung (kap_eq_ads,
      hawkingPage_photon_rung, ads_min), confined iff r ≤ R (confined_iff_small_bh); below the rest rung 1D is a second
      Hagedorn point (hagedorn_one), the Polyakov mass is largest at D = 2 (polyakovMass_le_one), the horizons swap and the
      horizon turns at c only at D = 2, at 1/φ on the golden rungs (low_horizons, horizon_speed); Born with unitarity allows
      only fermion-sign modes where κ < 0 (born_ward); the first law holds along the ladder (first_law_high, first_law_low);
      with φ as the compressed external field (Ω in Hawking's factor), the rest rung is the near-BPS limit, κ/(1 − Ω) → ½
      (compressed_rest), capped below ½ above it (compressed_lt_half) and running through every value below it, φ⁻² at one
      rung (compressed_low, compressed_golden), with 0D a closed clock e^{2πim} = 1 (zero_dim), and below 1D the compressed
      ratio is the modular bootstrap's eighth-turn temperature on the unit circle, 0D its self-dual point (below_one_eighthTurn,
      2611.00174 eq. 9.3), where crossing is a reality condition (crossing_real_on_circle); why ½: past extremal the horizons
      are M ± i√(a² − M²) with real part M = D/4 = σ (kerr_complex_horizons), a zero ½ + iγ is the rest-rung hole with
      a² = ¼ + γ² (zero_rest_hole), and x^ρ + x^{1−ρ} = 0 forces Re ρ = ½ (mirror_cancel_half); from GRH, intake RH.SpinReal,
      standard axioms: every nontrivial zero of ζ and every strip zero of L(s, χ), χ primitive, is the rest rung's hole with
      real spin ρ(1 − ρ) = ¼ + γ² (zeta_spin_of_grh, lfun_spin_of_grh), and every rung's zeros lie on Re = ½ or on its spin
      axis (D − 1)/2, which is −½ at 0D where the flip is w ↦ −w (rung_zeros_on_horizons, zero_dim_flip); the left-over
      half: every rung's spin axis is whole planes plus spinAxis 2 = ½ and gluing keeps one half (leftover_half,
      leftover_is_rest, leftover_glue), y^s is a half-plane mode with eigenvalue s(1 − s) (half_plane_mode), and from GRH every
      zero is one with eigenvalue ¼ + γ² and amplitude √y (zeta_mode_of_grh, lfun_mode_of_grh); the rungs'
      own definiteness is RH, here from GRH; the lattice states, intake RH.LatticeStates, standard axioms: rungs 8, 16, 24
      deconfined and definite with only 12 and 20 not definite between them (states_free, defects_between), horizons ½ and
      7/2, 15/2, 23/2, κ₊ 3/28, 7/120, 11/276, S 14π, 60π, 138π, gluing adding spin axes plus ½, Hawking–Page temperatures the
      photon's T₂ eigenvalues 9, 129, 2049 scaled (paper/quantum_gravity_2026-11-22.md);
      deep RH for almost every x, intake RH.AlmostDeep, standard axioms: under GRH, for every ε > 0 the
      x > 1 with |ψ₀(χ, x)| > ε √x log x have finite logarithmic measure (deepRH_almost_every, Cramér's mean square on dyadic
      blocks: block_sq_le, pair_le, expSum_sq_le), so what is open is the exceptional set itself; squashing the zeros' heights, intake RH.SquashHeight, standard axioms: under GRH the zero sum cut
      at H(x) with log² H = o(log x) is o(√x log x) (squash_littleO) and the pixel flowed for time δ(x) with δ log x → ∞ tends
      to 0 (flow_squash), while ψ₀ needs the zeros up to height about √x log x, so deep RH is the band of heights between;
      on the dimension ladder, intake RH.GreenLadder, standard axioms: the outside tree's Green degrees for
      GL_d(𝔽_g) are the photon's momenta gⁱ − 1 on the rungs 4, …, 2d (green_degree_ladder), GL₁ is the rest rung (momentum 0,
      touch 0, gl_one_rest), beside deepRH_iff (gl_one_deepRH), and the flip g ↦ −g swaps momentum and energy on the odd rungs
      and fixes the rest rung (flip_odd, flip_even, flip_ladder); |GL_d(𝔽_g)| is g^{d(d−1)/2} times the momenta on the rungs
      4, …, 2d + 2 (card_GL_ladder); below the rest rung, s ↦ −s (D ↦ 4 − D) reverses the photon's momentum (mirror_rung), so
      1D and 0D are the mirrors of 3D and 4D (down_to_zero) and D = 2 is the only fixed rung; the digest's regularized
      prime sum G_χ(y) = −y ∫_y^∞ ψ₀/u² (QH.g_integral) is O(√y) for every y ≥ 1 under GRH alone (G_sqrt_of_grh, by parts
      against Ψ₁ = O(u^{3/2})), so ≤ y^{1/2+ε} (G_rpow_of_grh) and o(√y log y) (G_littleO_of_grh) without deep RH, intake
      RH.DigestLinks, standard axioms: the digest's output is GRH's strength, and an output of its form cannot see deep RH
      (budget_blind))
      (the Kerr picture of each Euler factor, RH.Bootstrap.Kerr.euler_term_kerr: the hole of rung p + 1 with horizons p/2 and ½;
      the pair law on its horizons, intake RH.KerrDoubling.horizon_pw_double_norm: t_{2k} = t_k² − 2 for t_k = (r₊^k + r₋^k)/a^k,
      and at the rung of p the normalised horizons are the photon's pair p^{±1/2}, rung_horizons_norm, rung_pw_norm; no sorry)
      (one dimension per prime: intake RH.PrimeDimensions.log_primes_independent, the logs of distinct primes independent over ℤ,
      and line_never_closes, ζ's line t ↦ (t log p)_p returns to the origin of no torus of two primes; no sorry; on the torus of
      2 and 3 it is the circle of fifths, intake RH.FifthsCircle, no route: log 3 / log 2 irrational, no stack of fifths lands on an
      octave, twelve fifths miss seven by the comma 0 < 12 log 3 − 19 log 2 < 1/64; the golden twist returns at the Fibonacci
      rungs, |F_{n+1} − φF_n| = φ^{−n}; with OpenAI's logarithm statement as hypothesis the prime touches ½ log p and π are
      algebraically independent, intake RH.PhaseIndependence.prime_touches_of_logIndependence, piPrimeLogs_of_logIndependence)
      (beside it, intake RH.IcosianTower, from ym_gap 266746aa1: the cyclotomic ℤ₅-tower over ℚ(√5), 2 inert up the tower,
      Ramanujan at every layer from the levels' bound, tower_of_level_bound; IwasawaZero ⇒ μ = λ = ν = 0; per level)
    ← RH.TowerDilation.riemannHypothesis_of_tower_pairsWithin (intake, standard axioms): the icosian tower joined to the
      dilation doors; heckePair_layer: ζ's pair N^ρ + N^{1−ρ} at the layer norm N = 2^{2·5ⁿ} is the tower rung of its pair at 2,
      the recursion the levels' eigenvalue runs; rh_iff_tower_pairsWithin: RH ⇔ every ξ-zero within 4N at every layer, OPEN
      (as strong as RH); rh_iff_secondDiff_layer: the window door at each layer's dilation 2·5ⁿ log 2; level_within_layer: the
      levels' side, proved from λ² ≤ 8
    ← RH.ThetaLifts.theta_bound_every_level (intake, standard axioms, the FLT statements as hypotheses): the equal-rank theta
      lift of every level family (Brandt theta coefficients θ_q(v, w) = Σ mᵢ vᵢ (Bw)ᵢ; Siegel–Weil at q, thetaCoeff_one) has the
      bound of Ramanujan (ramanujan_iff_theta), the form fltPencil takes; the outside tree's TLiftK (unitary lifts to rank
      d ≥ d₀) is not on our objects (our Brandt planes over ℚ(√−3) are ⟨1, p⟩, outside its X.J = 1; no forms on U(d), d > 2);
      its split-place string ℓ^{(r−1)/2−j} is never tempered (one_lt_stringParam_zero); rh_iff_exponent_in_half_lattice: RH ⇔
      every ξ-zero's exponent Re ρ − ½ in ½ℤ, OPEN (as strong as RH)
```

`lake build FinalCheck` (run 2026-12-14, after the GRH root was closed by grh-compact's `New.grh`; Tom: "Yes, close it"):
both guards pass. `'RH.riemann_hypothesis' depends on axioms: [propext, Classical.choice, Quot.sound]` (through the committed
compositions `widen_core_ge_three` → `widen_core` → the leaf `RH.zeta_ne_zero_of_half_lt_re` → the root, on OpenAI's ERH
port) and `'RH.generalized_riemann_hypothesis' depends on axioms: [propext, Classical.choice, Quot.sound]` (the term
`New.grh`). The two ports in one environment first clashed on seven shims both had added (`ite_eq_left` and kin); the
grh-compact copies were made identical to OpenAI's, which Lean merges on import (`intake/raw/plans_2026-12-14/grh_root/`).
The whole-library build (`Vendor.lean`) has not been rerun since 2026-12-13.

## 2. What is proved (no hypotheses, standard axioms)

| statement | what | where |
|---|---|---|
| `RH.Stitch.B2.photonFree_le_two` | photon-free positivity of `ζ`'s Weil form at every level `1 < x ≤ 2` | sealed |
| `RH.LevelThree.Band.Wire.weilForm_nonneg_of_le_seven_halves`, `pfLevel_of_le_seven_halves` | the whole Weil form (pole term included) at every level `≤ 7/2`; the `70 × 70` block by a kernel certificate | sealed |
| `RH.QiChain.pfLevelK_three`, **`RH.QiCheck.pfLevelK_four`**, **`RH.QiCheck5.pfLevelK_five`** | photon-free positivity of the `ℚ(i)` form `weilFormK = weilForm + weilFormChi` at levels 3, 4 and 5, so at every level `1 < 
x ≤ 5` (`pfLevelK_mono`); levels 4 and 5 by dual certificates the kernel checks on 496 and 664 pieces | in the tree: `Vendor.Nov11.QiChain`, `Vendor.Whole.Nov11.QiLevelFour.Cover`, 
`Vendor.Whole.Nov12.QiLevelFive.Cover5`, each with its certificate chunks; level 5 in the DAG as `RH.QiWire.pfLevelK_five` (unit 68) (folders `plans_2026-11-11/qi_chain/`, `qi_level_four/`, 
`plans_2026-11-12/qi_level_five/`) |
| **`RH.QiCriterion.weilCriterionK`**, `RH.QiCriterion.LFunction_chiL_ne_zero_of_real` | `WeilCriterionK` (an off-line zero of `ξ` gives an even window of zero pole moment with `weilFormK < 0`), with no explicit formula; 
`L(t, χ₋₄) ≠ 0` at every real `t > 0` | sealed whole (`Vendor/Whole/Nov16/QiCriterion.lean`, `ChiL.lean`), from `plans_2026-11-16/qi_criterion/` |
| **`RH.EisCriterion.weilCriterionE`**, `RH.EisCriterion.LFunction_chiNeg3_ne_zero_of_real` | `WeilCriterionE` (an off-line zero of `ξ` gives an even window of zero pole moment with `weilFormE < 0`), with no explicit 
formula; `L(t, χ₋₃) ≠ 0` at every real `t > 0` | sealed whole (`Vendor/Whole/Nov16/ECriterion.lean`, `ChiNeg3.lean`, `ChiGen.lean`, `GenDoor.lean`, `EFarPairing.lean`), from `plans_2026-11-16/eisenstein_criterion/` |
| `RH.YMPositivity.weilKernel_nnKernel_le_seven_halves` | the Weil kernel is a positive kernel at every level `≤ 7/2` (from the sealed level-3 theorem) | in the tree: `Vendor.Whole.Nov11.YmPositivity.WeilKernel`, on 
OpenAI's YM modules `Vendor.Whole.Nov11.YangmillsYm.*` (folder `plans_2026-11-11/ym_positivity/`) |

## 3. What the open statement is

The step at `n` is `PFLevel (n + 1)` (`RH.Stitch.TransferStep.widen_core_iff`), and the step at every `n ≥ 2` is RH
(`RH.ConnectLeeYang.widen_core_iff_riemannHypothesis`). `PFLevel x` for every `x` is Weil's positivity criterion with the windows
cut to `[−log x/2, log x/2]`. Proved equivalent in Lean (`RH.Connections.Wire.widen_core_iff_*`): the rung map at every rung, `Λ ≤ 0`
(de Bruijn–Newman), Li's criterion, photon-free positivity at every level, the thesis's RH, every fold rung definite, the curve-tower
limit, the Hodge index condition.

Why levels cannot be pushed one by one to the end (receipts): `ζ`'s photon-free minimum is `λ(3) = 9.5·10⁻⁴`, `λ(4) = 9.9·10⁻⁸`,
`λ(5) = 3.1·10⁻¹²`, `λ(6) = 8.2·10⁻¹⁷`, …, `λ(10) = 1.4·10⁻³⁶`, resolved between `J = 60` and `80` at 150 digits
(`2026-11-15_photon_lock`; in floating point only `λ(3)` had converged, `2026-11-01_widen_budget`, `2026-11-08_dedekind_gaussian_ladder`). The
`ℚ(i)` minima are far larger but also fall to 0: `λK = 1.51, 1.44, 1.18, 0.37, 0.092, 0.022, 0.0055, 0.0018, 6.5·10⁻⁴, 1.7·10⁻⁴` at
`x = 3 … 12` (`2026-11-08_dedekind_gaussian_ladder`; stable to a relative `1.6·10⁻³` between `J = 60` and `80`; its verdict is inconclusive
because `ζ`'s own `λ(x)` had converged only at `x = 3`; `photon_lock`'s values now cover `x = 3 … 10`, and the comparison has not been redone).
Each level needs a certificate of its own; every level together is RH.

