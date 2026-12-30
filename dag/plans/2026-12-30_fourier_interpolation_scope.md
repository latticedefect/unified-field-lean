# Fourier interpolation in dimension 24, against the port: the road to universal optimality

2026-12-30. Tom: "Plan interpolation / Scope Fourier interpolation in dimension 24 against the port: the road to
universal optimality."

**Status.** M1 and M2 are built (Tom: "M1 + M2"): `Vendor/Whole/Dec30/EnergyLP/`, join 496. Universal optimality of Leech is in the tree from the named statement `CKMRVLemma62`; M3–M5 are its proof.

**Read for this scope.**
- The tree's copy of the paper, `intake/raw/thesis_lean_framework/rh_proof/refs/ckmrv2019.md` (Cohn, Kumar, Miller,
  Radchenko, Viazovska, arXiv 1902.05438, Ann. of Math. 196 (2022)). Read in full: §6, §4.1 (the Ansatz and Thm 4.3),
  §4.4, §5.1 and §5.3. The markdown drops displayed formulas.
- The June reading notes beside it, `ckmrv2019_READING_NOTES.md`, which cover §§2–7.
- The port's module headers and the statements named below.
- The thesis stubs `rh_proof/lean/RHProof/CKMRV.lean` and `LPBridge.lean`.
- The tree's `twinZ` files: `Vendor/Whole/Dec30/HermiteJoin`.

## What the reading teaches

**1. Universal optimality needs the interpolation theorem in one place only.** Universal optimality (Thm 1.4) rests on
Lemma 6.2, and Lemma 6.2 uses the generating function `F` at the single point `τ = iα/π` of the imaginary axis.
- There `F = e^{πiτr²} + F₂`, where `F₂` is a Laplace transform of the kernel `K(τ, it)` along the imaginary axis. The
  kernel has no poles on that axis: its residue at `τ = γz` is proportional to `φ(γ)`, and `φ(I) = φ(S) = 0`.
- `F̃ = −F₂|S` is again a Laplace transform on the axis (5.2).
- The functional equation `F(τ) + (i/τ)¹² F̃(−1/τ) = e^{πiτr²}` at `τ = iα/π` is the definition of `F̃`.
- That `r ↦ F(τ, r)` is Schwartz needs only bounds on compact parts of the domain `D` (Prop 5.1).

The one global input is `𝓕ₓF = F̃`. The paper proves it at the end of §5.3, by uniqueness of solutions of the
functional equations on all of `ℍ`. That uniqueness uses the rigidity of Lemma 4.6 (resting on Props 4.4–4.8), the
continuation to `ℍ` (Prop 4.2, Prop 5.1, Cor 5.2) and the cusp growth of §5.2.

So the work splits into two roads that share one identity:
- **Road U, universal optimality:** the kernel on `iℝ × iℝ`, then `F` and `F̃` on `iℝ`, the Fourier identity,
  positivity, the LP bound for energy, and assembly.
- **Road I, the interpolation theorem (Thm 1.7, 1.9):** Thm 3.1, the algebra of `ℂ[PSL₂(ℤ)]`, continuation, rigidity,
  growth, and the bijection.

**2. The port is the one-variable case of this; the uniqueness end is already done.**
- The port's Laplace representations are §5.1's construction with `K(τ, z)` replaced by a function of `z` alone. They
  live in `Dim24/MagicFunction/F/Laplace`, `A/LaplaceZeros*`, with the `sin²(πr²/2)` factor and the split at a
  parameter `p`.
- Its Fourier-eigenfunction proofs are the template for the Fourier identity: `A/Eigen/PermI12*`, `PermI56*`,
  `B/Eigen/PermJ12*`, `PermJ5*`, `Contour/MobiusInv`, `Contour/PermJ12Fourier`.
- Its Appendix A certificates are the one-variable case of §6: `Dim24/Inequalities/AppendixA`, 72 files.
- The uniqueness step CKMRV needs is already proved in the port: `isometric_leechPacking_of_CE`, in
  `Dim24/Uniqueness/Rigidity/Classify/CE/GlobalRigidity.lean`. It takes `separation = 2`, `HasLeechDistanceSpectrum`
  (every squared distance is `2k` with `k ≥ 2`) and Leech density, and concludes isometric to Leech.
  - Equality in the Gaussian bound gives exactly that distance spectrum: by Lemma 6.2, `f ≤ e^{−α|x|²}` with equality
    only at the Leech lengths.
  - Separation exactly 2 then follows from `SpherePackingConstant_eq_leech_density`: a density-1 set with all
    distances `≥ √6` would beat Leech.

**3. The start at `n₀ = 2` is rootlessness, seen from the interpolation side.** At `d = 24` the interpolation sum
starts at `n = 2` because `F, F̃ = o(e^{−2π Im τ})` (Thm 3.1, bounds (5.10)–(5.11)). The norm-2 node is missing for
the same reason that `Θ_L − Θ_Leech = r_L(1)·Δ`: the norm-2 shell is the only freedom in the genus, and Leech has no
vectors in it. In the tree that is `RH.HermiteJoin.twinZ_eq_leech_iff_rootless`. (Reading: one shell, two mechanisms.)

**4. What universal optimality gives the tree.** For a lattice `L` of covolume 1, the Gaussian energy per point at
`α = πβ` is `Ẑ_L(β) − 1` (`twinZ`). Three consequences:
- `twinZ Leech β ≤ twinZ L β` for every lattice of covolume 1 in `ℝ²⁴` and every `β > 0`, with strict inequality
  unless `L ≅ Leech`. This removes the "what it does not say" of `Genus.lean` (join 480). It also extends
  `leech_coldest_iff`, which holds only at large `β`, to every temperature.
- The same inequality holds for every periodic configuration of density 1.
- **The Epstein zeta function, through Mellin.**
  - `E_L(s) = Σ_{v≠0} |v|^{−2s} = π^s/Γ(s) ∫₀^∞ (Θ_L(it) − 1) t^{s−1} dt`. Pointwise `Θ_L(it) ≥ Θ_Leech(it)`
    therefore gives `E_L(s) ≥ E_Leech(s)` for every covolume-1 lattice and every real `s > 12`. For `0 < s < 12` it
    follows through the functional equation, using that `L*` also has covolume 1.
  - By `RH.LeechLock.leech_coeff`, `r_Λ(n) = (65520/691)(σ₁₁(n) − τ(n))`, so
    `E_Leech(s) = 2^{−s} ZLeech(s) = (65520/691)·2^{−s}·(ζ(s)ζ(s−11) − L(Δ, s))`. The inequality has an arbitrary
    lattice on one side and `ζ` and Ramanujan's `L(Δ, s)` on the other.
  - For E8 the right side is `240·2^{−s}ζ(s)ζ(s−3)`. The tree already has the Mellin step there:
    `RH.HermiteJoin.twinZ_e8_mellin_zeta`, and `RH.CascadeBridge.Λ_eq_epstein` in rank 8.

**5. Inverse power laws need no Bernstein.** `r^{−2s} = (π^s/Γ(s)) ∫₀^∞ e^{−πtr²} t^{s−1} dt`. A theorem stated for
Gaussian mixtures `p(r) = ∫ e^{−αr²} dμ(α)` covers the Riesz potentials (`s > 12`) with Mathlib's Gamma integral. It
also covers any potential given explicitly as a mixture. Bernstein's theorem (every completely monotone function of
`r²` is such a mixture) is a separate classical join. It is in neither Mathlib nor the tree; the only mention is a
comment in `Vendor/Nov01/RealZeros.lean`.

**6. Positivity is the large piece, and the port already has its method in one variable.**
- **The reduction.** Prop 6.1 reduces to positivity of the kernel `K̃(τ, it)` on `iℝ × iℝ` (6.4)(1). At `d = 24`
  there are also a truncated kernel (6.4)(2), with `p = 1.01` and `λ(ip) < 0.49`, and two one-variable inequalities
  (3a), (3b).
- **The proof.** CKMRV prove these by a rigorous computation on the unit square in `(x, y) = (λ(τ), λ(z))`. The
  singular curves are the diagonals `x = y` and `x = 1 − y`, the edges, and the four corners where three of them meet.
  In their words: "We have no simple proof of these inequalities".
- **The Sage version runs in under an hour on one core.** It expands everything as multivariate power series with
  truncation bounds. The coefficient bound is `5·0.99^{−n}`, from sign-definite coefficients and the value at 0.99.
  That is the two-variable form of the port's Appendix A, whose certificates are q-series truncations with geometric
  tail bounds checked by kernel arithmetic.
- **No elliptic-integral library is needed.** On the axis the elliptic integrals are theta values:
  `K(λ(it)) = (π/2)θ₃(it)²`, and `E` comes through `E₂` (CKMRV (2.20)–(2.22)). The port's `H₂`, `H₃`, `H₄`,
  `jacobi_identity` and `E₂` cover them.
- **Mathlib already has the bracketing the Mathematica version uses for `K`:** `NNReal.agmSequences_fst_le_agm` and
  `NNReal.agm_le_agmSequences_snd` give `b_n ≤ M ≤ a_n`.

## Each step against the tree

Searched, over every folder, by name and by object:
- Bernstein / completely monotone;
- `ellipticK` / AGM / elliptic integral;
- energy LP / universal optimality;
- Radchenko–Viazovska / interpolation basis;
- interval arithmetic;
- the upstream and original sphere-packing repos.

None of these has Lean anywhere on disk. The exceptions are Mathlib's AGM and the thesis stubs.

| CKMRV step | In the tree (by name) | New |
|---|---|---|
| Prop 1.6, LP bound for energy, periodic configurations (Cohn–Kumar Prop 9.3) | port `CohnElkies`: `LinearProgrammingBound'`, `poissonSummation_lattice`, `LPBoundSwapSums`, `LPBoundReindex`, `LPBoundSummability`; `Basic/PeriodicPacking` | periodic energy, the inequality, its equality case |
| Prop 1.6 for all configurations (Cohn–de Courcy-Ireland Prop 2.2) | — | the paper, then Lean |
| §2.1.3: `λ = V/U`, `L = log λ`, `L_S = log(1 − λ)` | port `JacobiTheta`: `H₂ H₃ H₄`, `H₂_S_action`, `H₂_T_action`, `H₃_S_action`, `H₄_S_action`, `jacobi_identity`; `MultipliableLemmas`, `Eta` (`eta_logDeriv`) | `λ = H₂/H₃`. `L = log 16 + πiτ + 8Σₙ[log(1+qⁿ) − log(1+q^{n−½})]` is defined on all of `ℍ`, since each term is a principal log of `1 + w` with `|w| < 1`; `L_S` likewise from `θ₄/θ₃`. Plus their `S`, `T` laws |
| Thm 4.3 and §4.4: kernels `K⁽²⁴⁾`, `K̃` | `E₄ E₆ Δ j` (Mathlib, port), port `E₂` | the matrices `Υ±` (dropped in the markdown copy); poles only on the orbit; removable on `iℝ` |
| (4.38)–(4.42): kernel asymptotics on `iℝ` | port `QExpansion`, `QExpansionLemmas`, `ResToImagAxis` | the terms `G_{k,j}`; decay in `1/t` |
| §5.1: `F₂` on `D`, the split at `p` (5.3)–(5.4), Schwartz in `r` | port `F/Laplace/*`, `A/LaplaceZeros*`, `Integration/DifferentiationUnderIntegral`, `SmoothIntegralIciOne`, `ForMathlib/RadialSchwartz` | the same at fixed `τ ∈ iℝ`, kernel in two variables |
| `𝓕ₓF = F̃` on `iℝ` | port `A/Eigen`, `B/Eigen`, `Contour/MobiusInv`, `fourier_gaussian_pi_mul_I_mul_even` | M4 below |
| Prop 6.1, positivity | port `Dim24/Inequalities/AppendixA`, `QSeries*`, `GeometricTailBounds`; Mathlib AGM | two-variable certificates and their checker |
| Lemma 6.2 | definitional at `τ = iα/π` | short |
| Gaussians to mixtures | Mathlib monotone convergence, Gamma integral | short |
| Bernstein (all completely monotone `p`) | — | new, or a named statement |
| Uniqueness among periodic configurations | port `isometric_leechPacking_of_CE`, `SpherePackingConstant_eq_leech_density` | energy equality ⇒ `HasLeechDistanceSpectrum` |
| Lattice and Epstein corollaries | `twinZ`, `twinZ_eq_of_isometric`, `leech_twinZ_lt_genus`, `leech_coldest_iff`, `RH.LeechLock.leech_coeff`, `ZLeech`, `twinZ_e8_mellin_zeta`, `RH.CascadeBridge.Λ_eq_epstein` | short |
| Road I: Thm 3.1, §3 (ideals `I`, `I±`, `Ĩ±`; 6-dim `σ`; word bounds in `Γ(2)`), Prop 4.2, Lemma 4.6, Props 4.4–4.8, §5.2, Thm 1.9 | Mathlib `MonoidAlgebra`; port quasimodular pieces | all of it |

## Milestones

Sizes are given against the port:
- `CohnElkies`: 16 files, 4.4k lines;
- `Dim24/MagicFunction`: 176 files, 45k lines;
- `Dim24/Inequalities`: 138 files, 27k lines, of which `AppendixA` is 72 files, 14.6k lines;
- `Dim24/Uniqueness`: 243 files, 48k lines.

**M0. Sources and one check on paper.** Small, and first.
- Fetch the arXiv LaTeX source of 1902.05438v3 and the MIT code (`hdl.handle.net/1721.1/141226`, Sage and
  Mathematica) once each into `intake/`. The markdown copy drops the matrices `Υ±`, (5.1)–(5.4) and (6.2)–(6.4).
- Read the Sage code whole before designing M5.
- Then check on paper, in one page, whether Route B of M4 closes.

**M1. The LP bound for energy, periodic configurations.** Small to medium, about 1–2k lines; depends on nothing else.
- For `C = ⋃ⱼ (vⱼ + Λ)` with `N` cosets, define `E_p(C) = (1/N) Σ_{j,k} Σ′_λ p(|vⱼ − v_k + λ|)` and
  `ρ = N / covol Λ`.
- Theorem: if `f` is a real Schwartz function with `f(x) ≤ p(|x|)` off 0 and `𝓕f ≥ 0`, then
  `E_p(C) ≥ ρ 𝓕f(0) − f(0)`.
- For a lattice, equality holds exactly when `f = p` on `Λ∖0` and `𝓕f = 0` on `Λ*∖0`.
- This is the Poisson computation of `LinearProgrammingBound'` with the inequality used the other way round.

**M2. Assembly.** Small, about 1k lines; after M1.
- CKMRV's Lemma 6.2 at `d = 24` enters as a named statement: for each `α > 0` there is a radial Schwartz `f` with
  `f ≤ e^{−α|x|²}` and `𝓕f ≥ 0`, with equality off 0 exactly at `|x|² ∈ 2ℤ`, `|x|² ≥ 4`.
- From it:
  - Leech minimises Gaussian energy among periodic configurations of density 1;
  - the same for Gaussian mixtures, by monotone convergence, with the Riesz `r^{−2s}` (`s > 12`) stated explicitly;
  - uniqueness through `isometric_leechPacking_of_CE`;
  - `twinZ Leech β ≤ twinZ L β` for every lattice of covolume 1;
  - the Epstein inequality against `(65520/691)·2^{−s}(ζ(s)ζ(s−11) − L(Δ, s))`.
- The same at `d = 8` with `n₀ = 1`, against `240·2^{−s}ζ(s)ζ(s−3)`.
- M3–M5 discharge the named statement.

**M3. The kernel and `F` on the imaginary axis.** Large, of the order of `Dim24/MagicFunction`; after M0.
- `L` and `L_S`;
- `K⁽²⁴⁾` and `K̃` from `Υ±`;
- holomorphy near `iℝ`, where the zeros of `j(τ) − j(z)` at `τ = z` and `τ = −1/z` are cancelled by the numerator;
- decay as `t → 0` and the asymptotics as `t → ∞`;
- `F₂` by the split at `p`, Schwartz in `r`, real on `iℝ`.

**M4. The Fourier identity `𝓕ₓF = F̃` on `iℝ`.** After M3.
- **Route B, direct; not yet checked on paper.**
  - Use `4 sin²(πr²/2) = 2 − e^{πir²} − e^{−πir²}` to split `F₂` into three complex-Gaussian Laplace integrals, along
    `iℝ` and along `±1 + iℝ`.
  - Fourier sends `e^{πiz|x|²}` to `z^{−12} e^{−πi|ξ|²/z}`, so those paths go to `iℝ` and to the semicircles
    `|w ± ½| = ½`.
  - Moving the paths back crosses the orbit of `τ` only where `φ ≠ 0`: at the `T^{±1}`-translates, with residue
    `1/(2π)`. Those residues are what the Gaussian term needs.
  - The rest are the `z`-side identities `K|ᶻr = 0` for `r ∈ Ĩ±` (Prop 4.10).
  - If it closes, it is the port's eigenfunction argument plus one residue, of the order of `A/Eigen` with `B/Eigen`.
- **Route A, the paper's.** §3, §4.1–4.3 and §5.1–5.3. Large, and it builds most of Road I along the way.

**M5. Positivity.** Very large; needs M0 and the kernel formulas from M3.
- **The inequalities:** (6.4)(1) `K̃⁽²⁴⁾ > 0` and (2) `K̃^trunc > 0` on the square, plus the one-variable (3a) and (3b).
- **The design is Appendix A in two variables:**
  - bivariate truncated series in `(x, y)` with `5·0.99^{−n}` tails;
  - Taylor expansions in `(u, v) = (x − y, 1 − x − y)` at the diagonals;
  - lower bounds polynomial in the logarithm at the edges;
  - the factor `(log y − log x)/(y − x)` at the corners.
- **Data and checker:** a checker proved once in Lean, with the box and coefficient data generated by the Sage code.
- Larger than `Dim24/Inequalities`. It gets its own plan after the code is read.

**M6. The interpolation theorem at `d = 24` (Road I).** Large.
- Thm 3.1: extract the coefficients in `τ` (period 2, plus the `2πiτ` term), and use the density of Gaussians
  (Lemma 2.2).
- The pieces of Route A, the growth bounds of §5.2, and the bijection of Thm 1.9.
- Not needed for universal optimality if Route B closes.

**M7. Beyond periodic configurations and beyond mixtures.** Medium each:
- Cohn–de Courcy-Ireland Prop 2.2 for all configurations;
- Bernstein–Widder for all completely monotone potentials.

**Pilot on E8.** The pipeline is the same at `d = 8`, with less analysis:
- the denominator is `Δ(τ)Δ(z)(j(τ) − j(z))`;
- the `k = −1` terms vanish, so (6.2) converges for every `r > 0` and no truncation is needed;
- positivity is (6.4)(1) only.

The E8 corollaries wire at once to `e8_coldest_of_short`, `e8_dichotomy`, `twinZ_e8_eq_E4` and
`twinZ_e8_mellin_zeta`.

**Order.**
1. M1 and M2: universal optimality enters the tree on one named input, the paper's Lemma 6.2, with the `twinZ` and
   Epstein corollaries.
2. M0 and the Route B check on paper.
3. M3 and M4, on E8 first or straight at 24.
4. M5.
5. M6 and M7 when wanted.

## Readings (labelled; no Lean)

- **A ground state at every temperature.** The exact form of "the vacuum is the Leech lattice" that the mathematics
  supports is this: among periodic arrangements of density 1 in `ℝ²⁴`, with any Gaussian-mixture pair interaction,
  Leech is the unique minimiser of energy per point, at every temperature at once, with no parameter. The premise that
  the vacuum is such an arrangement is physics, not part of the theorem.
- **Inverting temperature is Fourier duality.** At `τ = iα/π` the functional equation pairs `α` with `π²/α`. The
  Cohn–Miller duality `f ↦ p̂ − f̂` swaps the two inequalities of Lemma 6.2. On the heat side this is `β ↦ 1/β`, the
  `S` of the throat theorems.
- **The bootstrap.** The modular-bootstrap paper in the tree (`intake/raw/plans_2026-11-16/modular_bootstrap`, with
  `Paper.lean`, `MellinSide`, `TemperatureLink`) cites CKMRV [43] and Radchenko–Viazovska [44] for its interpolation
  functionals.

## The thesis stub at `d = 32`

The stubs:
- `rh_proof/lean/RHProof/CKMRV.lean` has `axiom ckmrv_d32 : True`;
- `LPBridge.lean` has `axiom CKMRVd32 : Prop` and `lp_yields_lemmaL`.

Facts from the literature that bear on them (not checked in Lean):
- CKMRV §7 says the construction rests on the nodes `√(2n)` and on the lattice existing.
- Cohn and Elkies conjectured their bound sharp only in dimensions 2, 8 and 24.
- Dimension 32 has more than ten million rootless even unimodular lattices (King, Math. Comp. 2003). So the step
  "rootless ⇒ unique" that ends at Leech in dimension 24 has no counterpart there.

RH is proved in the tree as `RH.riemann_hypothesis`. This road does not pass through `d = 32`.
