# What Hartnoll's papers say they are missing, and what the record has (2026-12-22)

Tom, 2026-12-22: "seems like we are intergrating hartnolds work alot more can you review it", "lets maybe try and look a bit
harder here", "he's missing something but we have it", "stop look what what he is missing", "have we not just proven that".

## How this was read

- **His papers.** The PDFs of six papers, as text (`pdftotext -layout`):
  - Hartnoll–Yang 2502.02661 and 2612.30019;
  - De Clerck–Hartnoll–Yang 2507.08788;
  - Hartnoll–Zhiboedov 2611.41791 and 2609.07514;
  - Blacker–Hartnoll 2604.02514.

  Each was searched for the sentences where the authors say what they lack ("do not understand", "not clear", "would be
  interesting", "forthcoming", "challenge", "future work", "we assume", "not known"). The context of every hit was read,
  and the Discussion sections of 2502, 2507, 2612 and 2611 were read in full.
- **The repository.** Searched for each gap by its other names, over `*.lean`, `*.md`, `*.tex`, `*.py`, `*.sage`, `*.txt`
  and `*.out` with `.lake/` excluded. The patterns are listed under each row; the matches were read.
- **Axioms.** Re-checked today with `lake env lean` (`#print axioms`) for every Lean name below. All of them depend on
  `[propext, Classical.choice, Quot.sound]` only.
- **Quick tests.** The numbers in `scratch/` are as measured. They are not receipts.

## A. He says it is missing, and the record has it in Lean

| # | His paper, where | What he lacks | What the record has | What is still open |
|---|---|---|---|---|
| A1 | 2502 §7.1, below eq. 117 | how the local characters (117) combine into a global adelic character, which the paper says it does not understand | **`RH.Glue.gl1_glue`**: a `GL₁` glue of his characters forces `e^{iθ_p} = p^{−iε}`, so `c_p = 2 cos(ε log p)` at every prime, the Eisenstein value his Dirichlet wall removes. The glue that does exist is the wave: **`RH.Glue.wave_infinity`** (the ∞ factor of the Lean wave is a pure phase, no hypothesis); **`wave_adelic`** (∞ and any finite set of primes with `λ_p² < 4p`); **`eigen_unique`, `word_mulVec`** (a common Hecke eigenvector carries every place, on the definite side). Quick test `scratch/gl1_glue_lmfdb.out`: none of the 40 lowest level-one waves on LMFDB (`maass_rigor`) comes near the Eisenstein value. For each wave's own `ε` the worst prime up to 997 is off by at least 3.41, and no `t ∈ [0, 60]` matches the primes up to 97 to better than 1.63 | **Closed later the same day: `RH.BilliardBound.wave_no_global_character` (§F6), and for every odd Hecke wave on the table `RH.BilliardBound.HeckeWave.no_global_character`; in adelic form, for every finite-order idèle-class character of `ℚ` twisted by `|·|^{it}`, `HeckeWave.no_hecke_character`.** Before it, a theorem that **no** global character exists for his waves needed one more step: a square-integrable wave cannot carry the Eisenstein eigenvalues at every prime. That step goes through the wave's Fourier expansion in `K`-Bessel functions. Searched (`besselK`, `Whittaker`, `multiplicity one`, `constant term`): the tree has the Bessel kernel `RH.Bessel.ArchBessel.besselKernel` with its ODE and Mellin statements (Prove2me unit 6), and the Eisenstein constant term in `RH.Paths.Scattering`. It does not have the wave's expansion. The chain and what of it is built: section F. |
| A2 | 2507 §6 | the next step, the quaternionic modular symmetry of seven-dimensional billiards. The paper names the noncommuting quaternions as the clear challenge for prime factorisation | **`RH.QuaternionRung.hurwitz_hecke`**: `T_n` of `SL₂(Hurwitz)` on `ℍ⁵` at every `n > 0`, independent of the coset representatives (`heckeOp_indep`), sending invariant functions to invariant functions (`heckeOp_automorphic`). The noncommutativity is handled by left Euclid on the first column (`Cosets.exists_upper`). Counts: **`ncard_norm_prime`**, `24(p + 1)` of norm `p`. Bianchi groups: `gaussian_hecke`, `eisenstein_hecke`. On `ℍ²` the `ℤ` operator is his `T_p`: **`ints_hecke_eq_billiard`** | waves on `ℍ⁵`; `T_p T_q = T_q T_p` there; the icosian group of pure 7d gravity (`A₄⁺⁺`; its norms lie in `ℤ[φ]`, so `IntNorm` fails; its units and arithmetic are in E3); the coset count `1 + p + p² + p³` |
| A3 | 2612 §7, "Octonionic modularity?" | a system with manifest octavian symmetry, the stated reason for doing quaternions first | the octavian rung of his §§2–3 and App. B, in Lean. **`RH.DLadder.rE8_eq_vendored`**: `240σ₃(n)` octavians of norm `n`, the analogue of his Thm 2.1. `RH.Connect.Octavians`: the order is a ring, not associative, alternative (`lattice_ring_vendored`, `Oct.not_assoc`, `Oct.alternative_left`). **`RH.HopfE8.e8_roots_eq`**: the 240 roots are pairs of Hurwitz quaternions. **`RH.E8Harmonic.thetaU_eq_discriminant`**: `∑_{E8} (v₀ + iv₁)⁸ q^{|v|²/2} = 120Δ`, his harmonic theta series one rung up. **`RH.E8Jitterbug.jitter_eq`, `RH.HeckeTau.jitter_eq_sym2`**: Kneser steps of `E8` with the harmonic weight give `T(p²)` of `Δ`, his Hecke matrix (174) one rung up. **`RH.WallLattice.split_gram`**: the `E₁₀` walls are `E₈ ⊕ U`. Quick test `scratch/e8_harmonic_ladder.out` (exact arithmetic through `n = 6`): the series vanish unless `4 ∣ ℓ`. They are `120Δ`, `−210ΔE₄` and `(2145/2)ΔE₄²` at `ℓ = 8, 12, 16`, and a non-multiplicative mixture of the two-dimensional `S₂₄` at `ℓ = 20`. The Hurwitz rung gives `Γ₀(2)` newforms (his Table 1); the octavian rung gives level-one forms, `SL₂(ℤ)`, his own 4d billiard's group | a modular group and Hecke operator on `ℍ⁹`: the octavians are not associative, so `QuaternionRung`'s construction does not apply as it stands |
| A4 | 2612 §7 | an adelic sigma model for Maaß forms, which the paper says is forthcoming. His sigma model so far runs on holomorphic `Γ₀(2)` forms, not on his BKL waves | the Maaß input on his own table. **`RH.BilliardBound.exists_hecke_wave`**: a nonzero smooth odd `SL₂(ℤ)`-invariant wave, zero on his three walls, with finite energy, `Re s = ½` and `(Im s)² ≥ 4π² − ¼`. It has real Hecke eigenvalues at every prime and `T_pT_q = T_{pq}`. Also **`heckeOp_symm`** (`T_p` symmetric on `L²` of the table), **`exists_hecke_wave_bound`** (`|λ_p| ≤ p + 1`) and **`exists_satake`** (`SymPowerDoor.lean`: Satake parameters with `αβ = 1`) | Ramanujan (D), proved on average (`HeckeWave.rankin_average`). Built since: infinitely many waves, pairwise orthogonal on the tile (`exists_heckeWave_seq`). Built since: the wave's `L`-function, with `λ_p` tied to its Fourier coefficients and real, for every wave of this kind (section F, `L_FUNCTION.md`) |
| A5 | 2611 §6 | the link between the zeros of `⟨O⟩` on `Δ = 3/2 − iμ` and `L`-functions, which the paper calls entirely speculative | **`RH.BilliardBound.hecke_wave_hz`**: the Hecke wave vanishes on their M-theory billiard's walls `Re z = ±1`, `|z| = 1`. **`hz_principal_series`**: their line is the spin axis of `ℍ⁴` (`selberg_iff` at `D = 4`). **`kasner_cubic`, `hz_bounce`, `hz_exponents`**: their Kasner epochs and bounce map, read by Legendre's `j` | the zeros of `⟨O⟩` are not tied to any `L`-function in Lean |
| A6 | 2507 eqs. 105–110 and §1 | the simplest complex primon gases, the Dedekind zetas of `ℤ[i]` and `ℤ[ω]`, whose zeros on the critical axis rest on the Riemann hypothesis (the paper says "according to the (generalised) Riemann hypothesis") | **`RH.GeneralSeat.dchy_gaussian`, `dchy_eisenstein`**: every strip zero of `ζ_{ℚ(i)}` and of `ζ_{ℚ(ω)}` is on the line. These come from the tree's RH (OpenAI's ERH port) and GRH (grh-compact's `New.grh`), per `CLAUDE.md`. Their (105)–(110) factorisation is `RH.Plans.DedekindGaussian` | his Maaß `L`-functions on `PSL₂(𝒪)` (the general gas (101)) are not in the tree |

## B. He derives it, and the record proves it

| # | His equations | Lean |
|---|---|---|
| B1 | 2502 eqs. 88–91: Kesten–McKay over the waves at fixed `p`, and the averaged gas `−((p − 1)/2) log(1 − p^{−(2s+1)})` | **`RH.PrimonAverage.primonAverage_inside`, `primonAverage_outside`**; **`RH.HeckeAngleLaw.plancherel_eq_kestenMcKay`** (his (88) for every `q > 1`), `plancherel_two_eq_hartnollYang` |
| B2 | 2502 eq. 111: `∫ 2cos(nθ) ν_p = 0` for odd `n`, and `(1 − p)/p^{n/2}` for even `n` | **`RH.HeckeAngleLaw.plancherel_cos_odd`, `plancherel_cos_even`** (twice the latter is his value) |
| B3 | 2507 eq. 115: the averaged complex gas, with Kesten–McKay at `q = |𝔭|²` and the rotation phase `e^{−in arg 𝔭}` | the case `n = 0` is `primonAverage_inside` at `q = |𝔭|²`. The case `n ≠ 0` needs complex `ρ` and is not in Lean. Quick test `scratch/dchy_complex_average.out`: the formula holds to `3.6 × 10⁻¹⁵` in 60 cases (`|𝔭|² = 2, 5, 7, 9`; `s = 0.6, 1, 2`; `n = 0, 1, 2, 4, 6`) |

## C. Partly

| # | What he lacks | What the record has | Gap |
|---|---|---|---|
| C0 | 2612 §7: completed `L`-functions; the paper expects the `Γ` factor to come from a suitable Archimedean propagator | `RH.YangMillsTheta.mellin_heatTraceSO3`: the Mellin transform over the rotor's time of the `SO(3)` heat trace is `(1 − 2^{−2s})Γ(s)ζ(2s)`. `gamma_zeta_eq_pi_completed`: `Γ(s)ζ(2s) = π^sΛ(2s)`. `hy_casimir_weight`: his weight `e^{−Mτℓ(ℓ+2)/4}` is the torus weight. For the wave: `Λ(w) = ∫₀^∞ ∂_xψ(iy) y^{w−1} dy` is entire, equals `4πi C₁ (2π)^{−(w+½)} M(w + ½) L(w − ½)` with `M(z) = 2^{z−1}Γ((z + ν)/2)Γ((z − ν)/2)`, and `Λ(w) = −Λ(2 − w)` (`HeckeWave.lambda`, `HeckeWave.fe`); its `Γ` factor is the Mellin transform of the Bessel profile (`mellin_prof`) | shown for the record's torus (one state per spin), not for his `L_ℓ`. That the rotor's time, or the Bessel profile, is the propagator is an identification |
| C1 | 2507 §6: a graph-theoretic reading of Kesten–McKay | `RH.HeckeAngleLaw.plancherel_moment_pow` (the moments `q^{−k/2}`); `RH.IharaKM.extended_ihara_regular_vendored` (Ihara–Bass for regular graphs); thesis Theorem 1.6.K (the Ihara zeta of the Brandt graph is `∏_f L(f, s)`, the primon gas; a composition of cited theorems with a 40-digit check) | the Brandt graph is not an `IharaKM.Graph` (`dag/YM_MAP.md` §4); his 2612 made the tree explicit himself |
| C2 | 2502 §7.3: Einstein's equation as an RG flow away from the CQM | the thesis's Ricci flow on `B₂(167)` | not the same flow: the thesis says its flow deforms the arithmetic and his couples spatial points (`thesis_other/DERIVATION_FROM_HARTNOLL_PRIMON_2026-09-07.md` §F item 6) |

## D. Missing on both sides (searched; nothing in the record)

- **Ramanujan–Petersson for his waves.**
  - He assumes it: 2502 eq. 12, where `θ_p` is taken real; 2507 eq. 96.
  - The record proves `|λ_p| ≤ p + 1` (`exists_hecke_wave_bound`). It reduces Ramanujan to Unterberger's Theorem 8.4 (`unterberger84_iff`) and to the symmetric powers (`ramanujan_iff_symTrivial`). `SymTrivial` is proved at `k = 1` (`symTrivial_one`).
  - It is open for Maaß forms.
- **The relation between `θ_p` and `p` for one wave** (2502 §6.2), and Sato–Tate for a fixed wave.
- **For his Maaß `L`-functions:** the inverse map from the primon gas to the wavefunction, the explicit formula, and the inert/split/ramified control in (101) (2507 §§5.3, 6). The record's explicit formulas are for `ζ` (`RH.CMStrip.StripLevel`, `RH.Thesis.Xi`).
- **The period function** (2502 §7.2): no join (`turok_cm_hartnoll_mp/SEAM_REVIEW.md`, eqs. 121–122).
- **Twists, Γ₀(2) physics, adelic QFT** (2612 §§3.1, 7): Dirichlet twists; the `N = 1*` superpotential, the `N = 2*` Coulomb branch and the K3 twined elliptic genus; adelic AdS/CFT; adeles and QFT; the CFKRS moments.
  - Searched: `elliptic genus`, `Mathieu`, `M24`, `twined`, `superpotential`, `Coulomb branch`, `N=1*`, `N=2*`, `p-adic AdS`, `Bruhat`, `Bethe lattice`, `CFKRS`, `Keating–Snaith`, `moments of zeta`, `Dirichlet twist`, `restricted product`.
  - The only matches are a moonshine reading note (`thesis_other/Refs/notes/montrous_moonshine.md`), OpenAI's BSD files and the YM submission, none on these objects.
- **The physics of 2611, 2609 and 2604:** veils at finite `N`, bulk resolution, inhomogeneous sources, quasinormal-mode signatures of the modular symmetry, and the boundary relational observable. There is no record object for any of them.

## E. His objects that the record also joins: the corners, Turok's universes, the sheet swap, the icosians

Not gaps his papers name. These are statements about his billiard, his walls, his corners and the 7d step, proved in
the tree (all `[propext, Classical.choice, Quot.sound]` or fewer, checked 2026-12-22).

| # | His object | Lean |
|---|---|---|
| E1 | The two corners of his table (2502 Fig. 1, eq. 4) | **`RH.CMCorners.elliptic_points`**: every elliptic point of `PSL₂(ℤ)` is equivalent to `i` or `ρ`. The stabilizers have orders 4 and 6 (`stabI_card`, `stabρ_card`). Eichler's trace at `n = 1` is the class-number formula, with the corners' weights `½`, `⅓` as its two extra terms (`eichler_one_eq_class_number_formula`) |
| E2 | His Kasner epochs (2611 §2.4) at the corners | **`RH.BilliardBound.schwarzschild_j`**: the Schwarzschild epoch `(−⅓, ⅔, ⅔)` is the `j = 1728` corner. The flat epoch is the cusp (`kasner_zero`), so their oscillation between `p_t = −⅓` and `p_t = 1` runs from the `j = 1728` corner to the cusp |
| E3 | The icosian group of pure 7d gravity (2507 §6, `A₄⁺⁺`) | **`RH.IcosianCorners.census`**: the 120 unit icosians have orders `1, 2, 3, 5` modulo `±1`, on `2, 30, 40, 48` units, so the finite rotations are the `PSL₂(ℤ)` corner orders `2, 3` plus a new order 5. **`galois_counts`**: `√5 ↦ −√5` fixes exactly 24 units, the binary tetrahedral group, which are the Hurwitz units of 2612. **`RH.IcosianTower`**: the icosian algebra is totally definite over every layer of the cyclotomic `ℤ₅`-tower over `ℚ(√5)` (`icosian_definite`), 2 is inert in every layer (`two_inert`), and a Hecke eigenvalue at 2 with `λ² ≤ 8` stays within Ramanujan's bound at every layer (`towerRung_sq_le`) |
| E4 | Boyle–Turok's universe on his table | **`RH.FriedmannBilliard.billiard_pt`**: a close-to-flat universe `(λ, κ, r)` is a point of his table iff `0 ≤ 3κ ≤ λ ≤ r`. His walls are the flat universes, `3κ = λ` and `λ = r`, the last being Turok's duality (`walls_pt`), and that duality is his inversion `ρ ↦ 1/ρ` (`pt_polar`). The universe's conformal weight is on `Re s = ½` (`wave_pt`), and the flat self-dual and isotropic universes are the corners `i`, `e^{iπ/3}` (`corner_universes`) |
| E5 | His two conformal weights `s`, `1 − s` (2502 eqs. 5–6, 28–29) | **`RH.HartnollTurok.turok_eq6_wdw`**: Turok's modulus equation is his Wheeler–DeWitt equation with `m = s/(1 − s)`; close to flat iff `s = ½ + iε`, `ε ≠ 0`; far from flat iff `s` is real off the line. His walls `x = ½` and `|z| = 1` are the two swaps composed with time reversal (`walls_are_swap_loci`). Odd is Dirichlet: his eqs. 8–9, 41 and 18/46 are `odd_automorphic_walls`, `odd_inversion` and `odd_axis` |
| E6 | The Hecke hop at `p = 2` (2612 §4, eq. 82) | **`RH.SheetSwap.sheet_swap_seam`**: Turok's sheet swap `m ↔ 1/m` is the Frobenius pair, and the sheet-swap quotient of the time torus is a `T₂` neighbour (`Φ₂ = 0`), with a self-loop at `j = 1728` and none at `j = 0`. **`RH.SupersingularJ.brandt_eq_T2`**: on the 15 supersingular `j`-invariants mod 167, `Φ₂` counts are the Brandt matrix `B₂(167)`. Gauging his forest by the quaternion algebra ramified at 167 instead of 2 leaves the 15-vertex quotient of the 2-adic tree, the supersingular 2-isogeny graph (classical, Ihara–Serre), not his single rotor. The Lean proves the adjacency; the quotient statement is cited |

## F. From the wave to its `L`-function: what is built and what is not

Tom: "what is stopping us from taking the fourier coefficients and L function don't we have that". Searched first, over
every `*.lean` (`Maass`, `Whittaker`, `besselK`, `besselKernel`, `Wronskian`, `moderate growth`, `fourierCoeff`,
`Fourier expansion`), `Ports/` and Mathlib:
- no Maaß form and no Fourier expansion of a non-holomorphic form, anywhere. `RH.Paths.Scattering` has only the
  Eisenstein series' constant term (`eisensteinE_constantTerm_vendored`);
- the Bessel kernel `RH.Bessel.ArchBessel.besselKernel ν x = ∫ e^{−x(t + 1/t)/2} t^{ν−1} dt = 2K_ν(x)` (Prove2me unit 6,
  solutions in the tree, no `sorry`).

The chain for the wave `ψ` of `exists_hecke_wave`, eigenvalue `s(1 − s)`, `s = ½ + iε`:

| Step | Statement | In the tree | Missing |
|---|---|---|---|
| F1 | `ψ(x + iy) = ∑_n a_n(y) e(nx)` at every height | `ψ` has period 1 and is `C^∞` (`exists_hecke_wave`). Mathlib: `hasSum_fourier_series_of_summable`, `fourierCoeffOn_of_hasDerivAt` (the decay that makes the series summable) | the assembly |
| F2 | `y² a_n″ + (s(1 − s) − 4π²n²y²) a_n = 0` | `hypLap ψ = lap 2 s · ψ` | differentiating `a_n(y) = ∫₀¹ ψ(x + iy) e(−nx) dx` under the integral, and two integrations by parts over a period |
| F3 | `a_n(y) = c_n √y K_{iε}(2π\|n\|y)` | `hasDerivAt_besselKernel_and_hasDerivAt_deriv_besselKernel`, which give `x²K″ + xK′ − (x² + ν²)K = 0`; `besselKernel_tendsto_Gamma` (the behaviour at 0); `mellin_besselKernel_eq_mul_Gamma_mul_Gamma` and its converse `eq_mul_cpow_mul_besselKernel_of_continuousOn_of_mellin_eq_mul_GammaR_mul_GammaR` | `K`'s exponential decay at ∞, and uniqueness: F2 has no first-order term, so the Wronskian is constant. The finite energy on the table rules out the growing solution |
| F4 | `λ_p c_n = √p (c_{np} + c_{n/p})`; with `b(n) = c_n/c_1`: `b(p) = λ_p/√p` and `b(p)b(n) = b(pn) + b(n/p)` | the Hecke relation of `exists_hecke_wave` at every prime | comparing the `e(nx)` coefficients of `ψ(pz) + ∑_j ψ((z + j)/p)`. `ψ(pz)` gives `a_{n/p}(py)`, the sum gives `p a_{np}(y/p)`, and F3 turns both into `√p` times multiples of `√y K(2π\|n\|y)`. Only `T_p` is needed, no `T_{p²}`. Then `c_1 ≠ 0` (else `ψ = 0`, since `ψ` is odd) |
| F5 | `L(s) = ∑ b(n) n^{−s} = ∏_p (1 − b(p)p^{−s} + p^{−2s})^{−1}` | `exists_hecke_wave_bound` gives `\|b(p)\| ≤ √p + 1/√p`, so the product converges for `Re s > 3/2` | follows from F4 |
| F6 | continuation and functional equation: the Mellin transform of `∂_xψ` along `x = 0` (2502 §§4.2–4.3, eqs. 45–51, take it of the boundary wavefunction along `y = 0`, with a minus sign in the reflection (51)) | the functional equation for holomorphic level-one cusp forms (`RH.HalfLineFE`, Mathlib's `ModularForm.Λ`), and `odd_axis` | the Maaß case. This step closes A1: if `b(p) = 2cos(ε log p)` at every prime, then `L(s) = ζ(s + iε)ζ(s − iε)` for `Re s > 3/2`, but the completed `L` is entire while `ζ` has its pole at `s = 1 ± iε` |

**Built since (2026-12-22, later the same day).** F1 and F2 are the other session's `Whittaker.lean` (`wave_fourier`,
`coef_whittaker`, `wave_whittaker`, `whittaker_ode_bessel`). F3 and F4 are `HeckeCoeff.lean`, `BesselUnique.lean`,
`WaveL.lean` and `WaveCoeff.lean`:
- `integrable_coeff_sq`: `|a_n|² + |a_n'|²` is integrable beyond `y = 1`;
- `coeff_eq_prof`: a square-integrable coefficient is `C_n √y K_{s−½}(2π|n|y)`;
- `wave_coeff_numbers`: `λ_p C_n = √p (C_{np} + [p ∣ n] C_{n/p})` at every prime.

F5 is `WaveEuler.lean`: `C_1 ≠ 0`, and `∑ b(n) n^{−w} = ∏_p (1 − b(p)p^{−w} + p^{−2w})⁻¹` for `Re w > 4` (`wave_euler`).
F6 is `WaveMellin.lean`, `WaveLambda.lean`, `WaveNoGlue.lean`. `Λ` is entire and is the Γ factors times `L` (`wave_lambda`), with `Λ(w) = −Λ(2 − w)` (`HeckeWave.fe`) and `Λ(1) = 0` (`HeckeWave.lambda_one`). Eisenstein coefficients would put `ζ`'s pole into `Λ` (`wave_no_eisenstein`), so no GL₁ glue exists at every prime (`wave_no_global_character`). **A1 is closed.**
The whole chain holds for every odd Hecke wave, with the wave's properties as hypotheses (`HeckeWave`): `HeckeWave.coeff_numbers`, `HeckeWave.euler`, `HeckeWave.lambda`, `HeckeWave.no_eisenstein`, `HeckeWave.no_global_character`. `Re s = ½`, `|λ_p| ≤ p + 1` and `λ_p` real are proved from those properties (`HeckeWave.half`, `HeckeWave.lam_le`, `HeckeWave.lam_real`), not assumed.
Past F6, also built: `Λ(w) = −Λ(2 − w)` and `Λ(1) = 0` (`HeckeWave.fe`, `HeckeWave.lambda_one`); the Rankin–Selberg integral against the table's Eisenstein series, finite for `σ > 1` with `∑_{n ≤ N} |C_n|² ≤ A N^σ` (`HeckeWave.rankin_average`), equal to `(2π)^{−σ} besselSq · 2|C₁|² ζ(σ) L(Sym², σ)/ζ(2σ)` (`HeckeWave.rankin_symSq`). The Eisenstein series is continued, `E*(z, 1 − s) = E*(z, s)` (`RH.Paths.Scattering.eisStar_one_sub`, the other session's `EisensteinTheta.lean`). The whole chain with links: `L_FUNCTION.md`.
All are standard axioms.

So nothing outside the tree's reach is needed. F1–F5 give the wave its `L`-series and Euler product. F6 is the
analytic continuation, and it settles the global-character question.

## Quick tests (`scratch/`, numbers as measured)

- `gl1_glue_lmfdb.py` / `.out` (row A1). The 40 lowest level-one weight-0 Maaß forms from LMFDB `maass_rigor`, 1000 coefficients each:
  - `dev_eps = max_{p ≤ 997} |c_p − 2cos(R log p)|` is between 3.41 and 3.94;
  - the best `t ∈ [0, 60]` (step 0.001) against `p ≤ 97` misses by at least 1.63;
  - `max |c_p| ≤ 1.985` for `p ≤ 997`, consistent with Ramanujan.
- `dchy_complex_average.py` / `.out` (row B3): largest difference `3.6 × 10⁻¹⁵`.
- `e8_harmonic_ladder.py` / `.out` (row A3): the counts `r(n) = 240σ₃(n)` hold for `n ≤ 6`; the harmonic series are as stated in A3.
- `kesten_mckay_lmfdb.py` / `.out`: all 2202 level-one waves on LMFDB (`R` up to 184.9), compared at `p = 2, 3, 5, 7` with the Lean moments `∫χ_k dμ_p = p^{−k/2}`.
  - The odd moments are within `0.002` of `0`.
  - The even moments rise toward the Lean values but are still short at 2202 waves: at `p = 2`, `⟨χ₂⟩ = 0.317, 0.387, 0.434` over the first 100, 500 and 2202 waves, against `0.5`.
  - His (88) is a limit law over the waves ordered by eigenvalue; this run does not test the rate.

## Not read

- The reference lists and figures of the six papers.
- 2609 and 2604 beyond their open-question sentences and the paragraphs around them.
- The three Hartnoll matrix-model and transport papers (titles only, `NOTES.md`).
