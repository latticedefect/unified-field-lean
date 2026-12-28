# blacker2026holographicbanners — "Holographic Banners" (Blacker, Hartnoll, 2026)

PDF: `blacker2026holographicbanners.pdf` (35 pages), arXiv:2604.02514v1 [hep-th], 2 Apr 2026, sha256 `84962f68…b68b0`, fetched from
`https://arxiv.org/pdf/2604.02514` on 2026-11-08 (Tom: "and look at the ensemble method and https://arxiv.org/abs/2604.02514").
Read in full, pp. 1–35. Nothing here is verified; the paper's claims are its own.

## What it claims
- The on-shell action of an eternal AdS black hole as a function of left/right/future/past boundary data, `S[φ^L, φ^R, φ^F, φ^P]`
  (a "holographic banner"), obeys the Hamilton–Jacobi equation in all four arguments (§§1, 3).
- For a scalar in planar AdS-Schwarzschild: matching across horizons (17)–(18), current conservation (27), the banner (37) in terms of
  exterior and interior Green's functions and the phase matrix `M = [[e^{iΘ}, e^{−iΘ}], [e^{−iΘ}, e^{iΘ}]]` (36); the future-interior
  semiclassical state (45)–(49). For BTZ explicitly (52)–(57), with `1/G^{F+}` containing `−Re ψ(½(Δ + iω̂))` (92).
- BKL (§5): on half the `SL(2, ℤ)` fundamental domain, wavepackets spread with Lyapunov exponent 1, mixing time `τ_mix = log(k₀/Δk)`
  (74), doubly exponential collapse of the volume (76); the ensemble of boundary theories (§5.2): `var = E[var] + var[E]` (81) and
  `τ_ens = log(k̄₀/Δ_cl k₀)` (82).

## What was tested
Throwaway runs at the pin, not filed: the factorisation (36) and `det M = 2i sin 2Θ`; the step `(iπ/2) coth(π/2 (ω̂ + iΔ)) =
(π/2) cot(π(Δ − iω̂)/2)` in (92). With the digamma reflection now in intake (`digamma_sub_digamma_one_sub`,
`intake/raw/plans_2026-11-08/dedekind_gaussian/`), (92) is `1/G^{F+} = log(z_F/z_H) − γ − ½[ψ(½(Δ + iω̂)) + ψ(½(2 − Δ + iω̂))]`; at
`Δ ∈ {½, 3/2}` the bracket is the `Γ_ℂ` factor, the sum of `ζ`'s and `L(·, χ₋₄)`'s digamma kernels (`RH.LPMargin.arch_split`); not
written in Lean.

## Bearing on this repository
No number theory: no ζ, no primes, no positivity statement. The ensemble of §5.2 is the law of total variance and a mixing time; it
supplies nothing to a route. The billiard is the 4D one already sealed as `RH.BerryKeating.Modular` (0 routes). Nothing in it
closes `widen_core`.

## Read in full against the tree, 2026-12-28

**How read.** The whole PDF through `pdftotext -layout`, pp. 1–35: §§1–6, Appendices A–B, every numbered equation (1)–(96), the
captions of Figs. 1–3 (Figs. 1 and 3 are diagrams; the text dump carries only their labels), and the reference list for what the
text cites ([9], [25]–[29], [42]–[45], [55]). The Lean names below were each found by `rg` and the statement read in the file; statements are quoted from the source with Finset, coercion and `Matrix` notation compacted.

### (a) What the paper does

- **The object.** For an eternal AdS black hole, the on-shell action as a function of the left, right, future and past boundary
  data, `S[φ^{(0)L}, φ^{(0)R}, φ^{(0)F}, φ^{(0)P}]`, the "holographic banner"; it obeys the Hamilton–Jacobi equation in each argument
  (§1, §3.2). The quantum version is the four-sided path integral (83) p. 26.
- **Derived, for a scalar in planar AdS-Schwarzschild** (4)–(10) pp. 7–8: tortoise coordinates and the four regions (11)–(14);
  matching across horizons `A^F = A^R`, `A^P = A^L` (17), `B^P = B^R`, `B^L = B^F` (18) (with the example of App. A, (84)–(85));
  near-boundary (20) and near-singularity (21) behaviour, the logarithmic "anomaly" at the singularity; the reality relations (22)–(23);
  the conserved current (24)–(27). The banner (28)–(37) pp. 13–14 in terms of `G^ext`, `G^int`, the phase `Θ` and ratio `X` (35),
  and `M = [[e^{iΘ}, e^{−iΘ}], [e^{−iΘ}, e^{iΘ}]]` (36). The interior classical solution (39), with trivial past (40)–(42); the
  semiclassical state (43)–(45), its phase (46), its spreading (47)–(49). BTZ explicitly (50)–(57) and App. B (86)–(96): the momentum
  `p_ω` (52), `S_cl = |p_ω|² log(z_F/z_H)` (53), spreading (54), (57); the interior Green's function (92), with `−Re ψ(½(Δ + iω̂))`.
  Higher dimensions and the map (58)–(59).
- **BKL (§5).** Points decouple (60); for 4D gravity the particle lives on `0 < x < 1/2`, `x² + y² ≥ 1` (61) with `π_τ² = y²(π_x² + π_y²)`
  (62) p. 21. Separated Hamilton–Jacobi solution (64), "the WKB limit of `K_{iε}(ky)`"; geodesics (66); wavepackets (67)–(69); the
  transverse spread `Δw = (Δk/k₀) cosh s` (71) and `s = τ − τ₀` (73): Lyapunov exponent 1; the mixing time `τ_mix = log(k₀/Δk)` (74)
  p. 23, after which "the wavefunction rapidly becomes uniform … a consequence of quantum unique ergodicity [45]". The volume
  `log √γ = −e^τ (1 − x + x² + y²)/(2y)` (75) and its doubly exponential collapse (76); the Planck comparison (78)–(79); the ensemble
  of boundary theories, `var = E[var] + var[E]` (81) and `τ_ens = log(k₀/Δ_cl k₀)` (82) p. 26.
- **Status.** §§2–4 are derivations for a fixed background. §5 is a semiclassical estimate: the classical billiard and its
  ergodicity are cited ([44]), QUE is cited ([45]), the volume formula (75) is quoted from Hartnoll–Yang [28], and (78)–(79) are
  explicitly "a very crude estimate". No numerics.

### (b) Where the paper and the tree touch

| paper (page) | the paper, in its symbols | the tree: name, `file:line`, statement | relation | the difference |
|---|---|---|---|---|
| (61) p. 21; Fig. 2 p. 6 | `0 < x < 1/2`, `x² + y² ≥ 1` | `RH.BilliardBound.table`, `Vendor/Whole/Dec21/BilliardBound/Table.lean:26`: `{p \| 0 < p.1 ∧ p.1 < 1/2 ∧ 0 < p.2 ∧ 1 < p.1^2 + p.2^2}`; `RH.GravityLaw.BianchiNine.table_of_bianchiNine`, `Vendor/Whole/Dec24/GravityLaw/BianchiNine.lean:52` | same statement | the tree derives it from vacuum Bianchi IX; the paper states it |
| (62), (73) pp. 21–23; p. 21 "an ergodic single-particle dynamics" | `π_τ² = y²(π_x² + π_y²)`; `τ` is hyperbolic length | `RH.GravityLaw.GaussErgodic.billiard_ergodic`, `Vendor/Whole/Dec24/GravityLaw/GaussErgodic.lean:69`: a.e. a unique billiard path, `IsErgodicFlow billiardFlow liouville`, `liouville univ = ENNReal.ofReal (π²/3)`, the return map conjugate to `bklTwo`, `(bklTwo z).2 = bkl z.2`, `Ergodic bklTwo (pm.restrict epDom)` | ours contains theirs | the paper cites ergodicity ([44]); the tree proves it |
| p. 23 | reflections `z ↦ −z̄`, `z ↦ 1 − z̄`, `z ↦ 1/z̄` | `RH.WallLattice.ae3_walls`, `Vendor/Whole/Dec22/HartnollAdelic/AE3Walls.lean:166`: `reflect3 (wall3 0) (betaVec s x y) = betaVec s (−x) y ∧ reflect3 (wall3 1) (betaVec s x y) = betaVec s (1 − x) y ∧ (y ≠ 0 → reflect3 (wall3 2) (betaVec s x y) = betaVec s (x/(x²+y²)) (y/(x²+y²)))` | same statement | the tree adds that the walls are AE₃'s simple roots |
| p. 23 "finite, order one proper area" | — | `RH.GravityLaw.TwoDim.lintegral_table_density`, `Vendor/Whole/Dec24/GravityLaw/TwoDim/Area.lean:121`: `∫⁻ q in table, (1/‖q.2‖₊)² = ENNReal.ofReal (π/6)`; `liouville_univ`, `GaussErgodic.lean:42` | ours makes theirs exact | area `π/6`, Liouville mass `π²/3` |
| (64) p. 21 | the WKB limit of `K_{iε}(ky)` | `RH.BilliardBound.whittaker_ode_bessel`, `Vendor/Whole/Dec22/HartnollAdelic/Whittaker.lean:240` (`√y K_ν(cy)` solves `y² W'' + (1/4 − ν² − c² y²) W = 0`); `BesselUnique.lean` (`whitSol_unique`) | same object, different statement | the paper uses the WKB phase; the tree has the exact Bessel profile, its uniqueness, and the Fourier expansion of the wave (`wave_fourier`) |
| (71), (74) pp. 22–23; p. 25 `λ_L = 1` | spread `∝ cosh s`, `τ_mix = log(k₀/Δk)`, classical mixing time 1 | `RH.GravityLaw.GaussErgodic.gauss_kuzmin`, `GaussErgodic/Mixing.lean:436`: `\|(volume.restrict (Ioc 0 1)).real (gaussMap^[n] ⁻¹' S) − gaussMeasure.real S\| ≤ (5/6)^n log 2`; `gauss_decay`, `:257`; `gauss_mixing`, `:319`; `levy_orbit`, `GaussErgodic/Levy.lean:34`: a.e. `(1/n) ∑_{k<n} −2 log (gaussMap^[k] x) → π²/(6 log 2)` | same object, different statement | theirs: geodesic spreading `e^s` in flow time; ours: decorrelation of the era map at rate at most `(5/6)ⁿ`, and the stretch `π²/(6 log 2)` per era a.e. The tree states no Lyapunov exponent of the flow (searched `lyapunov|ehrenfest|mixing time`: only a Lyapunov *function* in `BianchiNine/Decay.lean`) |
| p. 23 "uniform … a consequence of quantum unique ergodicity [45]" | QUE assumed | `RH.GravityLaw.ClassicalLimit.que_of_lindenstrauss_soundararajan`, `Vendor/Whole/Dec24/GravityLaw/ClassicalLimit.lean:175`: `(hL : LimitsAreArea) (hS : NoEscape) : QuantumUniqueErgodicity`; `RH.GravityLaw.NoEscapeProof.noEscape`, `Vendor/Whole/Dec25/NoEscape/Join.lean:54`: `NoEscape` (no hypothesis); `OpenInputs.limits_are_area`, `Vendor/Whole/Dec24/GravityLaw/Root/OpenInputs.lean:48` | disagreement in status | the paper treats QUE as available; in the tree it is conditional on Lindenstrauss's theorem, an open input of Root I. No-escape is proved |
| (75)–(76) p. 24 | `log √γ = −e^τ (1 − x + x² + y²)/(2y)`; doubly exponential collapse | `YangMills.LadderBridge.hyG`, `Vendor/Whole/Nov17/YmGapNewer/LadderBridge.lean:258`: `(x² − x + 1 + y²)/y` ("the sum of the three scale factors is `(z/√2) · hyG x y`"); `hyG_eq_iff`, `:275`: `hyG x y = √3 ↔ x = 1/2 ∧ y = √3/2`; `RH.Vesica.β₁, β₂, β₃`, `Vendor/Whole/Dec18/TurokCmHartnollMp/Vesica.lean:83–89`, whose sum is `s · hyG x y` | same object, different statement | the factor in (75) is `hyG/2`; the tree adds its minimum `√3` at the corner `ρ`. The collapse (76) is not a Lean statement |
| (60) p. 21, (77) | decoupled points, `⊗_x H_x` | `RH.GravityLaw.Root.RootI`, `Vendor/Whole/Dec24/GravityLaw/Root/Path.lean:70`; `OpenInputs.continuum_core`, `whole_metric` (`Root/OpenInputs.lean`) | same object, different statement | the tree has N points decoupling at the singularity in Root I; the continuum of points is an open input |
| (92) p. 30 | `1/G^{F+} = log(z_F/z_H) − γ_E − Re ψ(½(Δ + iω̂)) − (iπ/2) coth(π/2 (ω̂ + iΔ))` | `digamma_sub_digamma_one_sub`, `Theorems/Thm_RH_Plans_DedekindGaussian_digamma_sub_digamma_one_sub.lean:25`: `ψ(z) − ψ(1 − z) = −π cos(πz)/sin(πz)`; `RH.LPMargin.arch_split`, `Theorems/Thm_RH_LPMargin_arch_split.lean:30`: `2 Re ψ(1/2 + ir) − 2 log π = RH.Thesis.archKernel r + archOdd r + 2 log 2` | same object, different statement | with the reflection, (92) is `log(z_F/z_H) − γ_E − ½[ψ(½(Δ + iω̂)) + ψ(½(2 − Δ + iω̂))]` (rechecked by hand today); at `Δ = 3/2` (standard quantisation in `d = 1` needs `Δ > 1`) the bracket is `2ψ(1/2 + iω̂) − 2 log 2` by duplication, whose real part `arch_split` splits into the archimedean kernels of `ζ` and `L(·, χ₋₄)`, i.e. `Γ_ℂ`. Not written in Lean |
| §1 p. 7; §6 p. 28 | the banner as a bridge to the primon-gas duality [28, 29] | `RH.GravityLaw.Root.RootI`, `Root/Path.lean:70`; `RH.GravityLaw.DeWittWave.wdw_time`, `DeWittWave.lean:345` | same object, different statement | the paper cites the primon gas; the tree proves Root I at one point and the Wheeler–DeWitt states as Hecke waves with `|Ψ| = s^{−1/2}|ψ|` |
| (81)–(82) p. 26 | ensemble of boundary theories, total variance | — | analogy only | the law of total variance. `BKL_ARITHMETIC.md` §1.6 guessed "the ensemble would be the average over the boundary sources"; this paper is where that average is made |

The holographic banner itself, the matching (17)–(18), the Green's functions of §2–4, the BTZ hypergeometrics and the wavepacket
spreading have no counterpart in the Lean.

### (c) What the tree answers, and what the paper has that the tree lacks

**Answers.**
- *Ergodicity and the table are theorems.* The paper's §5 starts from "the canonical example of arithmetic chaos — an ergodic
  single-particle dynamics" as known; in the tree the table, the law of motion, its ergodicity, the BKL return map and the Hecke-wave
  basis are derived from vacuum Bianchi IX (`table_of_bianchiNine`, `billiard_ergodic`, `RH.GravityLaw.WaveBasis.exists_waveBasis`,
  `WaveBasis.lean:31`).
- *QUE is conditional.* The paper's end state (uniform after `τ_mix`) rests on QUE; the tree has QUE from Lindenstrauss and
  Soundararajan, with Soundararajan proved and Lindenstrauss an open input, so on the tree's ledger the paper's last step is
  conditional.
- *A second clock for mixing.* The paper's mixing is in flow time at rate 1. The tree's is in eras: the law of era `n + 1` is within
  `(5/6)ⁿ log 2` of Gauss–Kuzmin for a uniform start (`era_law_rate`, `GaussErgodic/Eras.lean:199`), and each era stretches by
  `π²/(6 log 2)` a.e. (`levy_orbit`). If Abramov's formula is granted (not in the Lean), an era lasts `π²/(6 log 2) ≈ 2.37` in `τ` on
  average and `τ_mix` is about `0.42 log(k₀/Δk)` eras. An inference.
- *The volume clock.* (75) is the tree's `hyG/2`, bounded below by `√3/2` with equality only at `ρ`: at a fixed `τ` the volume
  `√γ` is largest at the corner `ρ`.

**The paper has, the tree lacks.** The banner and its Hamilton–Jacobi equations; the horizon matching; exterior and interior
Green's functions; the conserved current (27); the BTZ formulae (86)–(96); the wavepackets (45), (56), (67)–(69); the Lyapunov
exponent of the flow; the doubly exponential collapse (76); the ensemble mixing time (82).

### (d) What is going on

The banner is a Hamilton–Jacobi object on the field-theory side of a black hole; it meets the tree in §5, where the
near-singularity state at each point of space is a wavepacket on the half-`SL(2, ℤ)` table. That table, its billiard, its ergodicity
with Liouville mass `π²/3`, its BKL return map, its Hecke-wave basis and Weyl law are theorems of the tree, derived from vacuum
Bianchi IX, where the paper cites them. The paper measures mixing by geodesic spreading at Lyapunov exponent 1 in flow time; the tree
measures it per era, by Gauss–Kuzmin decorrelation and Lévy's stretch, and the two clocks are tied by Abramov's formula, which is
not in the Lean. The paper's last step, uniformity after the mixing time, is QUE; in the tree that is conditional on Lindenstrauss,
with no-escape proved. Its volume clock is the tree's `hyG`, minimal at the corner `ρ`. And in its BTZ appendix the interior
Green's function at `Δ = 3/2` carries the `Γ_ℂ` archimedean factor (`arch_split`): the one number-theoretic object on the
field-theory side of the bridge the paper proposes to the primon gas.

### Earlier claims in this note that do not hold as written
- "The billiard is the 4D one already sealed as `RH.BerryKeating.Modular` (0 routes)." `RH.BerryKeating.Modular`
  (`Definitions/Def_RH_BerryKeating_Modular.lean`) is the dilation on the imaginary axis as geodesic flow and the Fricke involution
  as `S`; it has no table, billiard flow or ergodicity. The billiard of §5 is `RH.BilliardBound.table` with
  `RH.GravityLaw.GaussErgodic.billiard_ergodic`.
- The (92) rewrite and the `Γ_ℂ` reading hold: `RH.LPMargin.arch_split` is at `Theorems/Thm_RH_LPMargin_arch_split.lean:30`, and the
  rewrite was rechecked by hand. Still not written in Lean.
