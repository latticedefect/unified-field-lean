# hartnoll_adelic: the Turok and Hartnoll work against the Dec 19–22 work, and Hartnoll's two new papers (2026-12-22)

Tom, 2026-12-22: "can we look at the turok work and the newer work in the dag and see if there are more stiches or
hartnolds work".

## What was read

- The Turok–Hartnoll folder: `plans_2026-12-18/turok_cm_hartnoll_mp/`. That is `NOTES.md` in full, `OVERLAP.md`,
  `TUROK_RECENT_READING.md` and `HARTNOLL_READING.md`, and the declarations of `RH.HartnollTurok`, `RH.FriedmannBilliard`,
  `RH.Vesica`, `RH.SelbergHalf`, `RH.Glue` and `RH.BerryPhase`.
- The newer work:
  - `plans_2026-12-19/selberg_counterexample`, `hecke_dimension` (first 9 kB);
  - `plans_2026-12-21/billiard_bound`, `frontier_de_sitter` (`NOTES.md`, `DICTIONARY.md`), `eichler_relation`;
  - `plans_2026-12-22/quaternion_rung`, `yang_mills_theta`, `hole_placement`, and the other session's `HoleRotation`
    commit `228f86a5a`;
  - the Lean of `HartnollTurokVacuum`, `VacuumUniverse`, `WallLattice`, `QuaternionRung`, `YangMillsTheta`,
    `RH.ClassGaugeBridge` and `RH.DLadder.Four`.
- Hartnoll's and Turok's arXiv listings, by author search, from 2024 on.
  - Turok: nothing after the six papers already read (`TUROK_RECENT_READING.md`).
  - Hartnoll: two new papers, read here: `READING_ADELIC.md` (Hartnoll–Yang, arXiv:2612.30019, 18 Dec) and
    `READING_VEILED.md` (Hartnoll–Zhiboedov, arXiv:2611.41791, 30 Nov). The first pass used a fetch agent's equation
    lists; on Tom's "did you read each ppaer in full" both were then read in full by me from the PDFs, and the readings
    corrected (one wording fix, the additions under "Read in full" in each).
  - 2026-12-23: both read again in full from the arXiv LaTeX, their numbers recomputed ("Second reading" in each; PDFs now
    in `literature/papers/`), and read speculatively against the record in `BKL_ARITHMETIC.md`: the bounces are the Gauss
    map, whose transfer determinant vanishes at the Maass waves and at the Riemann zeros halved (quick test
    `scratch/bkl_mayer_zeros.out`); the CM epochs are periodic universes (`scratch/bkl_cm_epochs.out`).
  - The CM epochs in Lean (Tom: "CM epochs periodic"): `Vendor/Whole/Dec22/HartnollAdelic/CMEpochs.lean`, namespace
    `RH.BilliardBound`, 24 theorems, standard axioms (`axioms.out`). BKL's map `bkl` on `kasner`'s parameter, its eras and
    cycles (`bkl_era`, `bkl_cycle`, `cycleMatrix_eigen`), and the epochs of `j = 1728, 8000, 54000, 287496, 16581375, 2048`
    (`schwarzschild_next`, `epoch8_periodic` … `epoch28_periodic`, `golden_epoch`). Joins `hz_bounce`, `kasner_inv` and
    `kasner_cubic` to `RH.CMCorners.jLegendre` and `legendreCurve`; no route.
  - Mayer's operator and the Gauss measure in Lean (Tom: "Build the Mayer operator and Gauss measure"):
    `Vendor/Whole/Dec22/HartnollAdelic/GaussMeasure.lean`, namespace `RH.BilliardBound`, 20 theorems, standard axioms.
    `mayer`, `mayer_const_zero` (`(L_s 1)(0) = ζ(2s)`), `mayer_one_gauss` (the Gauss density is fixed by `L₁`),
    `gaussMap_measurePreserving` (the Gauss measure is invariant), `bkl_era_gauss` (the eras of `bkl` are the Gauss map).
    Joins `bkl` and `bkl_era` to Mathlib's `riemannZeta`; no route. Open: Mayer's determinant identity with Selberg's zeta.
  - The Schwarzschild epoch supersingular in Lean (Tom: "Start item 1" of `dag/plans/2026-12-23_priorities.md`):
    `Vendor/Whole/Dec22/HartnollAdelic/SchwarzschildSupersingular.lean`, 10 theorems, standard axioms or fewer. `y² = x³ − x`
    is supersingular over `𝔽_ℓ` exactly when `ℓ ≡ 3 mod 4`, the primes inert in `ℤ[i]`; there `a_ℓ = 0` (`ℓ ≥ 5`) and the
    ergosurface sits at `2M`. Joins `schwarzschild_next` to `RH.FreyStitch` (`hasse_freyAB`, `freyAB_trace_dvd_iff`,
    `noTorsion_of_hasse_eq_zero`, `hasse_bound`) and `RH.ErgoTemp`; no route.
  - Tier 1 items 2–4 of `dag/plans/2026-12-23_priorities.md` in Lean (Tom: "can we work on the priorities"):
    `TouchStrip.lean` (9 theorems: the cycle trace is `2 cosh(touch)`; the strip at every real norm; `s = 1`, the waves and the
    zeros `ρ/2` at the touch, angle `0` and minus half the touch, with the proved RH), `CycleDilation.lean` (2: the cycle is
    conjugate to `diagMat (2 log μ)`, a geodesic of length `2 log μ`), `EpochErgo.lean` (3: every Legendre curve, so every
    integer epoch, is matter in every prime's ergoregion, by Hasse). Standard axioms or fewer; no route.
  - Tier 2 item 5 in Lean (Tom: "Push and start Lévy"): `LevyDilation.lean`, 7 theorems, standard axioms. The Gauss map's
    derivative `−1/x²` away from `1/n`, `∫₀¹ log x/(1 + x) = −π²/12`, and the mean log-stretch of an era under the Gauss
    measure, `π²/(6 log 2) = ζ(2)/log 2` (`levy_mean`, `levy_mean_zeta`). Joins `bkl_era_gauss` and `gaussMeasure` to
    `hasSum_zeta_two` and `riemannZeta_two`; no route.
  - Tier 2 item 6 in Lean (Tom: "Push and start it"): `HYLevel.lean`, 13 theorems, standard axioms. Hartnoll–Yang's `ℓ = 0`
    sector at every level: the photon's Euler factor beats every Ramanujan state's by `(q + 1 − λ)x ≥ (√q − 1)²x` (the touch
    gap), so the free energy density is the photon's and its share of `Z_M` tends to `1` for real `s > 1`, on any finite set
    of good primes; on half-step families from their Ramanujan bound (`hy_level_pages`). Open: the gauge reduction to the
    class set (their eqs. 120–125), infinitely many primes, the `ℓ > 0` rotor sectors, and Ramanujan for the Brandt pages at
    general `N` (Eichler–Deligne, item 9). No route.
  - The flux corner `j = 0` in Lean (Tom: "Build j = 0"): `FluxCornerSupersingular.lean`, 16 theorems, standard axioms or
    fewer. `y² = x³ + 1` is supersingular over `𝔽_ℓ` exactly when `ℓ ≡ 2 mod 3`; a root of the flux equation `w² = w − 1`
    gives the curve's order-6 symmetry and does not exist in `𝔽_ℓ` there; `a_ℓ = 0` and the ergosurface at `2M`. Joins
    `RH.FluxQuaternion.flux_corner` to `RH.FreyStitch` and `RH.ErgoTemp`; no route. The four other CM epochs need Deuring
    (quick test `scratch/cm_epochs_inert.out`); all four, `j = 8000, 54000, 287496, 16581375`, are supersingular at their
    inert primes (`RH.OggShtuka.cmEpoch_supersingular`, `cm28Epoch_supersingular`, `plans_2026-12-23/deuring_bridge/`).
  - Tier 2 item 8 in Lean (Tom: "start the Gaussian and Hurwitz one-class data"): `ShtukaOneClass.lean`, 33 theorems,
    standard axioms. Ideals: `ℤ[i]` and the Hurwitz order are (left) principal, by Mathlib's Euclidean `ℤ[i]` and
    `RH.DLadder.Four.exists_divide`. Lattices: every unimodular positive binary form is `x² + y²` (Gauss's reduction), and
    every Kneser neighbour of `D₄ = (1 + i)·Hurwitz` is an isometric image of `D₄`, a sandwich `E 𝒪 F / p` with
    `v = E H F` from `RH.DLadder.Four.cover`. Joins both to `gaussShtuka` and `d4Shtuka` (their `L'` is in the class of
    `L`); no route. The genus of `D₄` in rank 4 (every even lattice of determinant 4) is not built.
  - Three other Hartnoll papers of 2024–25 are matrix models and transport (2408.05274, 2409.18706, 2504.06481,
    2509.18255, 2510.18950); their titles were read, nothing else.

## The finding in one paragraph

Hartnoll–Yang's new paper builds, on the Hurwitz rung, what the record built on the octavian rung:
- harmonic theta series of a one-class order give the cusp forms (`RH.E8Harmonic`);
- the `p + 1` (or Kneser) neighbours carry the Hecke operator with a spin attached (`RH.E8Jitterbug`, `RH.HeckeTau`);
- the places are glued by one common eigenvector (`RH.Glue`).

Their §2 and App. A–B are already in the tree since 2026-11-02 as `RH.DLadder.Four`, including the `p + 1` count, the
splitting mod `p` and `T_pΘ = (p + 1)Θ`. Their stated next step, the octavian version (§7, "Octonionic modularity?"), is
the rung the record is on (`E8Harmonic`, `E8Jitterbug`, `WallLattice`, `FluxQuaternion`, `QuaternionRung`). And their
Archimedean rotor has the weights of the record's Yang–Mills torus.

## The stitches

Each row names the Lean on both sides. **In Lean** means compiled here. **Quick test** means a scratch run, numbers as
measured. **Reading** means an identification, not proved.

| # | Joins | Status | What it says |
|---|---|---|---|
| 1 | `RH.YangMillsTheta` ↔ `RH.Paths.Scattering` (Hartnoll–Yang's table, its continuous spectrum) | **In Lean, in the tree**: `Vendor/Whole/Dec22/HartnollAdelic/ScatteringJoin.lean`, 2 theorems, standard axioms (`axioms.out`) | in `0 < Re s < ½`: `mellin ymRenorm s = 0 ↔ IsPole phi s` (`RH.YangMillsTheta.ymRenorm_zero_iff_resonance`, from `mellin_ymRenorm` and `isPole_phi_iff_vendored`); and `Γ(s)ζ(2s) = π^s Λ(2s)` (`gamma_zeta_eq_pi_completed`), the denominator of `φ(s) = Λ(2s − 1)/Λ(2s)`. So the zeros of the Yang–Mills torus's area transform are the resonances of the modular surface, and `riemannHypothesis_iff_ymTorus` is `rh_iff_resonances_quarter_vendored`. `area_duality` is θ's `S`-law at `τ = it/π`, on the wall `x = 0` of the table. |
| 2 | `RH.Vesica`, `RH.FriedmannBilliard`, `RH.BilliardBound` ↔ `RH.WallLattice` | **In Lean, in the tree**: `HartnollAdelic/AE3Walls.lean`, `RH.WallLattice.ae3_walls`, 11 theorems (quick test `scratch/ae3_walls.out` first) | Hartnoll–Yang's walls `2β₁`, `β₂ − β₁`, `β₃ − β₂` are the simple roots of **AE₃ = A₁⁺⁺**: Cartan matrix `[[2,−2,0],[−2,2,−1],[0,−1,2]]` in the dual DeWitt pairing `∑ww′ − (∑w)(∑w′)/(d − 1)` at `d = 3`. That is `WallLattice.pair` at `d = 10`. Their reflections are `x ↦ −x`, `Vesica.reflect_half`, `Vesica.reflect_unit` (200 random rational points). `TurokRecent.beta_dewitt` is the invariant hyperboloid. On Turok's parameters the walls are `6κ`, `2λ − 6κ`, `2r − 2λ`, so the Weyl chamber is `FriedmannBilliard`'s table `0 ≤ 3κ ≤ λ ≤ r`. Bottom rung (`ℝ`, AE₃, `PGL₂(ℤ)`) and top rung (`𝕆`, E₁₀) are one pairing. In Lean: `pair_eq_pairD` (`WallLattice.pair = pairD 10`), `ae3_gram`, `reflect_curv` (`(β₁, β₂, β₃) ↦ (−β₁, β₂ + 2β₁, β₃ + 2β₁)` is `x ↦ −x`), `reflect_half`, `reflect_unit`, `dewitt_reflect`, `reflect_hyperboloid`, `turok_walls`, `turok_chamber`. |
| 3 | `RH.QuaternionRung` ↔ `RH.DLadder.Four` | **In Lean, in the tree**: `HartnollAdelic/HurwitzCount.lean`, 9 theorems | `quaternion_rung/NOTES.md` lists as missing "the number of Hurwitz quaternions of norm `p` up to units, `p + 1`". It is `RH.DLadder.Four.card_S_prime'` (`#S(p) = 24(p + 1)`, odd `p`, no hypothesis), by `Phi : ℌ →+* M₂(ℤ/p)`. Two Hurwitz orders are in the tree: `RH.DLadder.Four.Hur ⊆ ℍ[ℚ]`, and `RH.QuaternionRung.hurwitz ⊆ ℍ[ℝ]` from `DesertOctavian.V172.IsHurwitz`. `hur_eq_hurwitzQ` identifies them; `ncard_norm` transports the counts; `ncard_norm_prime`: `24(p + 1)` elements of `hurwitz` of odd prime norm `p`, `p + 1` per unit (`ncard_norm_prime_units`); `ncard_norm_prime_pow`. The rest of the coset count of `Γ \ Hk(p)` (`[O : Od] = |d|⁴`, the cosets themselves) is not built. |
| 4 | `RH.QuaternionRung` at `O = ℤ[i]`, `ℤ[ω]`, `ℤ` ↔ De Clerck–Hartnoll–Yang's Bianchi groups, `RH.BilliardBound` | **In Lean, in the tree**: `HartnollAdelic/BianchiHecke.lean`, 29 theorems | `Cosets` and `heckeOp` take any subring with `LeftEuclid`, `IntNorm`, `FiniteBalls`. For a subring of `hurwitz` the last two hold by inclusion, and `LeftEuclid` is rounding for `ℤ[i]` and `ℤ[ω]`. In Lean: the subrings `ints`, `gaussian`, `eisenstein` (`ω = (−1 + i + j + k)/2`, `omega_mem`), each inside `hurwitz`; left division by rounding in each plane (`gaussian_leftEuclid`, `eisenstein_leftEuclid`, `ints_leftEuclid`); `T_n` at every `n > 0` (`gaussian_hecke`, `eisenstein_hecke`, `ints_hecke`); the groups nest, `Gam ℤ ≤ Gam ℤ[i], Gam ℤ[ω] ≤ Gam Hurwitz` (`modular_ladder`); the Bianchi generators are in them (`bianchi_generators`). `Gam ℤ[i]` is the matrices over `ℤ[i]` with `δ(SS†) = 1`, which contains `SL₂(ℤ[i])`. The slices (Tom: "Build the slices"; `HartnollAdelic/Slices.lean`, 34 theorems): the operators of `Gam ℤ`, `Gam ℤ[i]`, `Gam ℤ[ω]` keep `ℍ²` (`z` real), `ℍ³` (`z ∈ ℝ + ℝi`) and their `ℍ³` (`z ∈ ℝ + ℝ(i + j + k)`) (`ints_slice`, `gaussian_slice`, `eisenstein_slice`, from `act_plane`); on `ℍ²`, `[[a, b], [0, d]]` acts as `z ↦ (az + b)/d` (`act_upper`); `RH.BilliardBound`'s coset matrices represent `Γ \ Hk(p²)` for `Gam ℤ` (`isReps_ints`, by `hnf_exists`, `hnf_unique`); so on `ℍ²` the operator of `Gam ℤ` is Hartnoll–Yang's `T_p` (`ints_hecke_eq_billiard`), with any representatives on invariant functions (`ints_hecke_slice_billiard`). |
| 5 | `RH.Glue` ↔ `RH.BilliardBound.exists_hecke_wave` | **In Lean, in the tree**: `HartnollAdelic/WaveGlue.lean`, `RH.Glue.wave_infinity`, `wave_adelic`, 3 theorems | `Glue.selberg_infinity` and `hy_infinity` need `lap 2 s` real. The wave's `s` has `Re s = ½`, `Im s ≠ 0`, proved. So the Archimedean factor of Hartnoll–Yang's own wave is a pure phase with no hypothesis. The finite places need `|λ_p| ≤ 2√p` (Ramanujan–Petersson, open for Maaß forms). `HARTNOLL_READING.md`'s "GL₂ reading … cited" now has a Lean object on its `ℍ²` side. In Lean: `wave_infinity` (no hypothesis: `s(1 − s)` real and above `¼`, conjugate chiralities, `Γ_∞` a phase on the half line); `wave_adelic` (for a finite set `S` of primes with `λ_p² < 4p`, Satake angles with `λ_p = 2√p cos θ_p` and the glued factor over ∞ and `S` a phase on the half line). |
| 6 | `RH.BerryPhase.heckeTower` ↔ `RH.BoostRotation.su2Char` ↔ `RH.YangMillsTheta.weight` | **In Lean, in the tree**: `HartnollAdelic/OneCharacter.lean`, `RH.BerryPhase.one_character`, 4 theorems | `heckeTower θ n` and `su2Char n θ` have the same values at 0, 1 and the same recursion (`su2Char_zero`, `su2Char_one`, `su2Char_succ_succ`), so they are equal (`heckeTower_eq_su2Char`); Hecke's recursion at `2√q cos θ` is `√q^k` times the tower (`heckePow_tower`); the Yang–Mills weight is the tower's moment against the class law (`weight_eq_tower`). `OVERLAP.md` did not list it; it does now. `RH.WilsonBessel.decayRatio_eq` (`= bJ(k + 1)(2β)/bJ 1(2β)`) and `RH.YangMillsTheta.weight_eq` (`= bJ(k + 1)x/bJ 1 x`) make the gauge theory's spin weights the class-law moments of the same character. So Hartnoll–Yang's Hecke tower (their 2502 eqs. 11–13), the Berry holonomy, `ClassGaugeBridge` and the Yang–Mills weights are one object under two names. |
| 7 | Hartnoll–Yang 2612 eq. 128 ↔ `RH.YangMillsTheta` | **In Lean, in the tree**: `HartnollAdelic/SO3Torus.lean`, 6 theorems | Their partition function is `∑_ℓ e^{−Mτℓ(ℓ+2)/4} ∑_i L_{ℓi}(s + ℓ/2)^M`, the Casimir weights of `ymTorus` at `t = Mτ/4` with spin `ℓ/2`. Only even `ℓ` occur, because `G(ℝ) = PGL(1, ℍ_ℝ) = SO(3)`. The even part of the torus is `(ymTorus + ymTorusTwisted)/2` (the `ℤ/2` flux average). In Lean: `(ymTorus t + ymTorusTwisted t)/2 = ∑_j e^{−4j(j+1)t}`, the torus of gauge group `SO(3)` (`hasSum_ymTorusSO3`); its area transform is `(1 − 2^{−2s})Γ(s)ζ(2s)`, the odd `n` of `ζ(2s)` (`mellin_heatTraceSO3`); their weight `e^{−Mτℓ(ℓ+2)/4}` is the torus weight at `t = Mτ/4` (`hy_casimir_weight`). So their partition function is the `SO(3)` torus with spin `ℓ/2` weighted by `∑_i L_{ℓi}(s + ℓ/2)^M`. The record's torus is the case of one state of weight `1` in each even spin, not their model with every `L` set to `1`, which would weight spin `ℓ/2` by the number `d_ℓ` of forms. |
| 8 | Hartnoll–Yang 2612 eqs. 5, 58, 75–79, 116–117, 198 ↔ the record's hole | Reading | `E(s) = p^s + p^{1−s}` is the Hecke pair of `GeneralSeat.seat_iff` and `LightCone.re_half_iff_confined`; principal series ⇔ `|λ_p| ≤ 2√p` is `seat_iff` at one base. `G^Ω = 1/((1 − p^{−s})(1 − p^{1−s}))` is `FabricEntropy.gas_photon`. Their poles `p^{−s} = 1/p, 1` are `HorizonFreeEnergy.large_small_holes` at `λ = q + 1`, which is `HolePlacement.holeBand_fundamental`'s band `[½, q/2]` in `r = 1/(2ρ)`. `t_p = θ_p/log p` is `Re τ/(2 Im τ)` for `HoleRotation.matter_shape`. `d = ∑ log p·d_p`, `d(o, ι(q)o) = log N(q)` is `HolePlacement.width_product_holes`. Kesten–McKay is `HeckeAngleLaw.plancherel_two_eq_hartnollYang`. |
| 9 | Hartnoll–Zhiboedov's M-theory billiard ↔ `RH.BilliardBound` | **In Lean, in the tree**: `HartnollAdelic/VeiledBilliard.lean`, `RH.BilliardBound.hz_walls`, `hecke_wave_hz` | Their walls `u = ±1`, `u² + v² = 1` (2611 eqs. 2.15–2.17) have reflections `z ↦ ±2 − z̄ = T^{±2}(−z̄)` and `z ↦ 1/z̄ = S(−z̄)`. A `T`- and `S`-invariant wave that is odd under `z ↦ −z̄` is odd under all three, so it vanishes on their walls. Then `exists_hecke_wave` is a Hecke wave on the ABJM black-hole interior's billiard (`hecke_wave_hz`); `hzTable` contains `table` (`table_subset_hzTable`). |
| 11 | Hartnoll–Zhiboedov's complex dimension ↔ `RH.SelbergHalf` | **In Lean, in the tree**: `hz_dimension`, `hz_principal_series` | their line `Δ = 3/2 − iμ` (2611 eq. 5.3) has `lap 4 Δ = 9/4 + μ²`; for real `lap 4 Δ`, `lap 4 Δ > 9/4` iff `Re Δ = 3/2`, `Im Δ ≠ 0`: the spin axis of `ℍ⁴` (`selberg_iff` at `D = 4`). |
| 12 | Hartnoll–Zhiboedov's Kasner epochs ↔ Legendre's `j` (`RH.CMCorners.jLegendre`, `RH.Vesica`) | **In Lean, in the tree**: `RH.BilliardBound.kasner` and 10 theorems | the exponents of a BKL epoch with parameter `u`, `(−u, 1 + u, u(1 + u))/(1 + u + u²)`, lie on the Kasner circle (`kasner_sum`, `kasner_sum_sq`). Their eq. 2.13 is `kasner ((1 + β)/(1 − β))` (`hz_exponents`); their bounce, eq. 5.33, takes `u` to `u − 1` (`hz_bounce`). `u ↦ 1/u` and `u ↦ −1 − u` permute the exponents (`kasner_inv`, `kasner_neg_one_sub`): this is the anharmonic group of `RH.Vesica.jLegendre_anharmonic` at `λ = −u`. The exponents are the roots of `X³ − X² + 256/j(−u)` (`kasner_cubic`), so an epoch is fixed by `j`. The Schwarzschild epoch `(−1/3, 2/3, 2/3)` is `u = 1`, at the `j = 1728` corner (`kasner_one`, `schwarzschild_j`; `RH.Vesica.orbit_1728`). The flat epoch `(0, 1, 0)` is the cusp (`kasner_zero`). Their §2.4 oscillation between `p_t = −1/3` and `p_t = 1` runs between the `j = 1728` corner and the cusp. |
| 10 | Hartnoll–Yang 2612's harmonic theta series ↔ `RH.E8Harmonic`, `RH.E8Jitterbug` | **Quick test** (`scratch/hurwitz_harmonic.out`, `hurwitz_zonal.out`) | on the Hurwitz order, `∑_{N(q)=n} Z_ℓ(q)` with the zonal harmonic of degree `ℓ`, through `n = 30`, gives the following. `ℓ = 6`: exactly `η(z)⁸η(2z)⁸` (their eq. 35). `ℓ = 8`: the weight-10 newform, multiplicative, `a(p²) = a(p)² − p⁹`, `a(2) = 16`, `λ_3, λ_5, λ_7, λ_11 = −52/27, 174/125, −136/343, −56148/14641`, their Table 1 row. `ℓ = 2, 4, 10`: zero. At weight 12 the space is spanned by the old forms `Δ(z)`, `Δ(2z)`, so the series sees no old forms (Jacquet–Langlands at level 2). This is `RH.E8Harmonic`'s computation (`∑_{E8}(v₀ + iv₁)⁸ = 120τ(n)`) one rung down. Their Hecke matrix `B^ℓ_p = (1/24)∑_{N(q)=p} D^{ℓ/2}(q̂)` (eq. 174) and equidistribution on `S³` (eq. 178) are the Hurwitz-rung form of `E8Jitterbug.jitter_eq` and the record's reading of Ramanujan as cancellation on `S⁷`. |

## Not stitched, and why

- `RH.SelbergCounterexample`, `RH.HeckeDimension`, `RH.EichlerRelation`, `RH.LisiTriality`, `RH.BsdRank`: no Turok or
  Hartnoll object in their statements, searched by name. Hecke's widths `2cos(π/q)` are the triangle groups whose `q = 3`
  case is Hartnoll–Yang's table. Whether other `q` are BKL billiards was not looked up.
- Hartnoll–Yang 2612's §6 moments of `ζ` and their random-matrix §5.5: nothing in the record was found by these names
  (searched: sigma model, rotor; moments not searched).

## Quick tests (`scratch/`; numbers as measured; not receipts)

- `hurwitz_harmonic.py` / `.out`: `(a + ib)^ℓ`. Zero for `ℓ = 2, 4, 6, 10`, because `D^{ℓ/2}_{ℓ/2, ℓ/2}` with odd `ℓ/2` is
  killed by the unit average (their eq. 34; so that zero at 6 and 10 tests nothing). `ℓ = 8` as in stitch 10.
- `hurwitz_zonal.py` / `.out`: zonal harmonics, `y = (7, 3, 2, 1)`; stitch 10.
- `ae3_walls.py` / `.out`: stitch 2.

The integral of the wave against the Eisenstein series was built after that (Tom: "Build Shimura's integral for the wave"):
`ShimuraIntegral.lean`, `RH.BilliardBound`, 12 theorems, 14 s, standard axioms. It is the Rankin–Selberg integral at level one;
Shimura's own integral for `Sym²` pairs with a weight-½ theta series on `Γ₀(4)`, which the record does not have. The Eisenstein
series is written in unfolded form, `eisW σ z = ∑_{g ∈ W} 1_{strip}(gz) (Im gz)^σ` with the strip `0 < x < ½` a fundamental
domain for the stabiliser of the cusp. Unfolding over the tile (`lintegral_tile_eisW`, by `isFundamentalDomain_tile`), the
coordinates `dx dy/y²` (`lintegral_tile_eisW_coord`), and Parseval on half a period (`two_mul_lintegral_half`) give, for every real
`σ`, `2 ∫_tile |ψ|² E(·, σ) dμ = ∫_0^∞ y^{σ−2} ∑_n |a_n(y)|² dy` (`wave_shimura`), in `ℝ≥0∞`, with no condition of
integrability. The body is `shimura_unfold`, for any smooth `SL₂(ℤ)`-invariant `ψ` with `ψ(−z̄) = −ψ(z)`.

Steps 1 and 2 were built after that (Tom: "Do steps 1 and 2"): `ShimuraMellin.lean`, `RH.BilliardBound`, 25 theorems (and
`slice_odd`, `shimura_unfold` in `ShimuraIntegral.lean`), each target under 30 s at about 7 GB, standard axioms.
- Step 1, `eisW` is the lattice sum. At a point off the lines `Re(gz) ∈ ½ℤ` (`generic`, almost every point, `ae_generic`), the
  pairs `(g, ±)` with `gz` in the half strip go one-to-one onto the coprime pairs `(c, d)` by the bottom row of a representative
  (`bijective_bot`: two with the same bottom row differ by `z ↦ ±z + n`, which keeps the strip only for `+, 0`, `eq_of_bottom`;
  a Bézout matrix and a translation or reflection reach every pair). With `Im(ρ(A) z) = y/|cz + d|²` (`im_rho`), `eisW σ z =
  ½ ∑_{(c,d)=1} (y/|cz + d|²)^σ` for every real `σ` (`eisW_eq_half_tsum`), which for `σ > 1` is
  `RH.Paths.Scattering.eisensteinE σ z`, real (`eisW_eq_eisensteinE`; under an integral over the tile,
  `lintegral_tile_eisensteinE`).
- Step 2, the Mellin step. For `Re ν = 0`, `σ > 0`, `∫₀^∞ t^{σ−1}|K_ν(t)|² dt` (`besselSq`) is the record's Mellin transform
  of `K_ν K_ν̄` (`RH.Bessel.ArchBessel.mellin_besselKernel_mul_besselKernel_eq`, with `K̄_ν = K_ν̄` from the record's
  Rankin–Selberg solution), `2^{σ−1} Γ(σ/2)² Γ(σ/2 + ν) Γ(σ/2 − ν)/Γ(σ)` (`besselSq_eq`); one coefficient `C √y K_ν(cy)`
  gives `|C|² c^{−σ}` times it (`lintegral_prof_sq`); `a_0 = 0` by oddness. So for `ψ` with `a_n(y) = C_n √y K_{s−½}(2π|n|y)`
  and `Re s = ½` (`rankin_selberg_of_coeff`, `rankin_selberg_eisensteinE_of_coeff`), for every odd Hecke wave
  (`HeckeWave.rankin_selberg`, on the other session's `HeckeWave.coeff_numbers`) and for Hartnoll–Yang's wave
  (`wave_rankin_selberg`): `2 ∫_tile |ψ|² E(·, σ) dμ = (2π)^{−σ} (∫₀^∞ t^{σ−1}|K_{s−½}|² dt) ∑_n |C_n|² |n|^{−σ}` for `σ > 0`,
  in `ℝ≥0∞`, and with `E = eisensteinE` for `σ > 1`.

Ramanujan on average was built after that (Tom: "yeah man we might have this"): `RankinAverage.lean`, `RH.BilliardBound`,
9 theorems, 21 s at about 7 GB, standard axioms. For every odd Hecke wave:
- the coefficients decay at the cusp, `|a_n(y)| ≤ K |n|³ e^{−π|n|} √y e^{−πy}` for `y ≥ 1` (`HeckeWave.coeff_decay`, from
  `‖b(n)‖ ≤ n³` of `HeckeWave.euler` and `norm_prof_le`), so `|ψ(x + iy)| ≤ D √y e^{−πy}` (`HeckeWave.cusp_decay`, the Fourier
  series `wave_hasSum`), and `ψ` is bounded on `ℍ` (`HeckeWave.bounded`: the standard fundamental domain
  `ModularGroup.exists_smul_mem_fd`, compact below `y = 1`);
- Parseval on a line, `∑_n |a_n(y)|² ≤ sup |ψ|²` (`sum_fc_sq_le`), so the unfolded integral `∫_0^∞ y^{σ−2} ∑_n |a_n(y)|² dy` is
  finite for `σ > 1`: `y^{σ−2}` is integrable at `0` and the cusp decays (`HeckeWave.lintegral_lt_top`);
- with `rankin_selberg_of_coeff` and `besselSq_pos`, `∑_n |C_n|² |n|^{−σ}` converges for every `σ > 1` and
  `∑_{1 ≤ n ≤ N} |C_n|² ≤ A N^σ` (`HeckeWave.rankin_average`, `wave_rankin_average`). The pointwise `‖b(n)‖ ≤ n³` gives `σ > 7`.

The bridge to the normalized coefficients was built after that (Tom: "Push and build join"): `SymSqJoin.lean`,
`RH.BilliardBound`, 3 theorems, 25 s at about 7 GB, standard axioms. The coefficients of `HeckeWave.coeff_numbers` (over `ℤ`)
and of `HeckeWave.euler` (`C₁ b(n)`, `n ≥ 1`) agree, `C_n = C₁ b(n)` and `C_{−n} = −C₁ b(n)` (`coeff_eq_of_prof`,
`coeff_neg_eq_of_prof`, from `prof_ne_zero` and `wave_coeff_odd`). So `∑_n |b(n)|² n^{−σ}` converges for every `σ > 1`, and
`2 ∫_tile |ψ|² E(·, σ) dμ = (2π)^{−σ} besselSq (s − ½) σ · 2|C₁|² ∑_{n ≥ 1} |b(n)|² n^{−σ}` there (`HeckeWave.symSq_bridge`; the sum
over `ℤ` folds by `HasSum.nat_add_neg`).

The join, built after that (Tom: "Build the join"): `WaveSymSq`'s Euler product holds on `Re w > 1` whenever
`∑ |b(n)|² n^{−Re w}` converges. Each local series is a subseries of it, and the local factor needs only `|X| < 1`
(`HeckeRec.sq_local_hasSum_of_summable`, `sq_hasProd_of_summable`, `sq_eq_zeta_of_summable`; the `Re w > 7` versions follow
from `summable_sq`). Composed with `HeckeWave.symSq_bridge` in `WaveSymSqJoin.lean`, for every odd Hecke wave, `b` real:
`∑ |b(n)|² n^{−w} = ζ(w) L(Sym² b, w)/ζ(2w)` for `Re w > 1`, with `symSqL` converging there, and
`2 ∫_tile |ψ|² E(·, σ) dμ = (2π)^{−σ} besselSq (s − ½) σ · 2|C₁|² ζ(σ) L(Sym² b, σ)/ζ(2σ)` for `σ > 1`
(`HeckeWave.rankin_symSq`). 5 theorems, standard axioms. Left: the continuation of `E(z, s)` (built after this,
`EisensteinTheta.lean`, below).

The whole chain, from the hypotheses to the Rankin–Selberg integral, with links and what is open: `L_FUNCTION.md`.

The Whittaker expansion of the wave was started after that (Tom: "Start Whittaker"): `Whittaker.lean`,
`RH.BilliardBound`, 21 theorems, 5 s; the folder's 201 theorems standard axioms or fewer. On every horizontal line the wave
is its Fourier series, `ψ(x + iy) = ∑_n a_n(y) e^{2πinx}`, `a_n(y) = fc (slice ψ y) n`, with `a_{−n} = −a_n`
(`wave_fourier`; `fc_deriv_two`, `summable_fc`, `hasSum_fc` for any periodic `C²` function). For `n ≠ 0` the coefficient
solves the Whittaker equation `y² a_n'' + (¼ − ν² − (2π|n|)² y²) a_n = 0`, `ν = s − ½` (`wave_whittaker`, from
`coef_whittaker`: differentiation under the integral, `hasDerivAt_coef`, and `Δ = −y²(∂²_x + ∂²_y)` on a line,
`hypLap_line`), and `√y K_ν(2π|n|y)` solves the same equation (`whittaker_ode_bessel`, from the record's
`RH.Bessel.ArchBessel.hasDerivAt_besselKernel_and_hasDerivAt_deriv_besselKernel`). The expansion was then carried to the numbers (Tom: "what is stopping us from taking the fourier coefficients and L
function", "we are trying to fill"): `HeckeCoeff.lean`, `BesselUnique.lean`, `WaveL.lean`, `WaveCoeff.lean`, `RH.BilliardBound`,
43 theorems, each target under 25 s, peak about 5 GB, standard axioms (`axioms.out`).
- The Hecke relation on the coefficient functions, `λ a_n(y) = [p ∣ n] a_{n/p}(py) + p a_{np}(y/p)`, for any period-one Hecke
  eigenfunction (`coeffLine_hecke`, from `coeffLine_up` and `coeffLine_down`) and for the wave (`wave_coeff_hecke`).
- The Whittaker equation. The Wronskian of two solutions is constant (`wron_const`). If it vanishes and `g(y₀) ≠ 0`, then
  `f = (f(y₀)/g(y₀)) g` (`whitSol_unique`, by `ODE_solution_unique_of_mem_Ioo`). It vanishes when `g`, `g'` are bounded and
  `|f|² + |f'|²` is integrable beyond some `Y₀` (`wron_eq_zero`). `besselKernel ν x` and its derivative are at most `e^{1−x}`
  times constants (`norm_besselKernel_le`, `norm_besselKernel_deriv_le`).
- So a square-integrable solution is a multiple of the profile `√y K_ν(cy)` (`coeff_eq_prof`, with `whitSol_prof`,
  `prof_bounded`, `prof_ne_zero`). The scaling `prof(c/p)(py) = √p prof(c)(y)` turns the coefficient relation into
  `λ_p C_n = √p (C_{np} + [p ∣ n] C_{n/p})` (`scalar_hecke`).
- For the wave, `|a_n(y)|² + |a_n'(y)|²` is integrable beyond `y = 1` (`integrable_coeff_sq`). The steps: Cauchy–Schwarz on a
  period, the symmetry about `x = ½` (`wave_sym`, `dI_sym`), `|ψ|²` integrable on the table by `mass_bound`, the strip
  `(0, ½) × (1, ∞)` inside the table, and Fubini. So `a_n(y) = C_n √y K_{s−½}(2π|n|y)` for every `n ≠ 0`, and
  `λ_p C_n = √p (C_{np} + [p ∣ n] C_{n/p})` at every prime (`wave_coeff_numbers`).

Then the Euler product (`WaveEuler.lean`, 12 theorems, 6 s, standard axioms):
- `C_1 ≠ 0`: otherwise the recursion kills every `C_n`, the coefficients are odd (`wave_coeff_odd`), and the Fourier series
  (`wave_hasSum`) makes `ψ = 0`.
- `b = C/C_1` has `b(1) = 1` and Hecke's recursion (`HeckeRec`), with `b(p) = λ_p/√p`.
- `b` is multiplicative on coprime arguments (`HeckeRec.mul`, from `mul_pow`, `pow_two_step`).
- `|b(p)| ≤ (p + 1)/√p ≤ 2√p` gives `|b(n)| ≤ n³` (`norm_pow_le`, `norm_le`).
- The local factor is `∑_e b(p^e)X^e = (1 − b(p)X + X²)⁻¹` (`local_hasSum`).
- So `∑ b(n) n^{−w} = ∏_p (1 − b(p)p^{−w} + p^{−2w})⁻¹` for `Re w > 4` (`HeckeRec.euler`, Mathlib's `eulerProduct_tprod`), and
  `a_n(y) = C_1 b(n) √y K_{s−½}(2πny)` (`wave_euler`).

The half plane `Re w > 4` comes from the trivial bound.

Then the continuation, and the answer to Hartnoll–Yang's eq. 117 (Tom: "Build the continuation"): `WaveMellin.lean`,
`WaveLambda.lean`, `WaveNoGlue.lean`, `RH.BilliardBound`, 19 theorems, each target under 35 s, standard axioms (`axioms.out`).
- `∂_x ψ(iy) = ∑_{n ≥ 1} 4πin a_n(y)` (`gx_hasSum`, from the Fourier series of `∂_x ψ` and `fc_deriv_mul`).
- `∂_x ψ(iy) = −y⁻² ∂_x ψ(i/y)` (`gx_S`, the chain rule through `z ↦ −1/z`). `|∂_x ψ(iy)| ≤ D e^{−πy}` for `y ≥ 1`
  (`series_bound`).
- So the Mellin transform `Λ(w) = ∫₀^∞ ∂_x ψ(iy) y^{w−1} dy` is entire (`mellin_differentiableAt_of_isBigO_rpow_exp`). For
  `Re w > 9/2` it is `4πi C₁ (2π)^{−(w+½)} M(w + ½) L(w − ½)`, with `M(z) = 2^{z−1}Γ((z + ν)/2)Γ((z − ν)/2)` (`wave_lambda`,
  term by term: `mellin_prof`, `integral_norm_prof`, `hasSum_integral_of_summable_integral_norm`).
- If `b(p) = 2cos(t log p)` at every prime, the Euler product is `ζ(u − it)ζ(u + it)` (`eisenstein_euler`). Then
  `Λ = G(w)ζ(w − ½ − it)ζ(w − ½ + it)` on `Re w > 3/2` (identity theorem), with `G(3/2 + it) ≠ 0` and `ζ(1 + 2it) ≠ 0`. So
  `δΛ(3/2 + it + δ)` tends to a nonzero number as `δ → 0⁺`, and also to `0`. For `t = 0` the same argument runs with `δ²`.
  The wave's coefficients are therefore never the Eisenstein values (`wave_no_eisenstein`).
- With `RH.Glue.gl1_glue`: no choice of angles `θ_p`, `b(p) = 2cos θ_p`, glues the local characters
  `p^{σ+iε}p^{−σ}e^{iθ_p} = 1` at every prime (`wave_no_global_character`). That is the global-character question of their
  eq. 117, answered for every odd Hecke wave (below).

The functional equation, built after that (Tom: "yeah continue please"): `Λ(w) = −Λ(2 − w)` for every `w` and every smooth
`SL₂(ℤ)`-invariant `ψ` (`mellin_gx_fe`: substitute `y ↦ 1/y` in `gx_S`, with Mathlib's `mellin_comp_inv` and
`mellin_cpow_smul`, which need no convergence), so for every odd Hecke wave (`HeckeWave.fe`) and `Λ(1) = 0` at the fixed
point of `w ↦ 2 − w` (`HeckeWave.lambda_one`). 3 theorems, standard axioms. Not built: the critical-strip zeros of `L`.

The Rankin–Selberg Dirichlet series, built after that (Tom: "yeah continue please"): `WaveSymSq.lean`, `RH.BilliardBound`,
6 theorems, with 4 more in `WaveCoeff.lean`, standard axioms (`axioms.out`).
- For `HeckeRec b`, the squares along a prime's powers satisfy a recursion of order three:
  `b(p^{k+3})² = (b(p)² − 1)(b(p^{k+2})² − b(p^{k+1})²) + b(p^k)²` (`HeckeRec.sq_pow_three_step`).
- So `∑_e b(p^e)² X^e = (1 + X)/((1 − X)(1 − (b(p)² − 2)X + X²))` for `p⁶|X| < 1` (`sq_local_hasSum`). With
  `|b(n)| ≤ n³` that gives the Euler product of `∑ b(n)² n^{−w}` for `Re w > 7` (`sq_hasProd`).
- Splitting the local factor as `(1 − X)⁻¹ (1 − X²) ((1 − X)(1 − (b(p)² − 2)X + X²))⁻¹` gives
  `∑ b(n)² n^{−w} = ζ(w) L(Sym² b, w)/ζ(2w)`, with `L(Sym² b, w) = ∏_p ((1 − p^{−w})(1 − (b(p)² − 2)p^{−w} + p^{−2w}))⁻¹`
  (`symSqL`, `sq_eq_zeta`, from Mathlib's `riemannZeta_eulerProduct_hasProd` and `HasProd.div₀`).
- `b` is real when every `b(p)` is (`HeckeRec.im_eq_zero`). For every odd Hecke wave, `λ_p` is real (`lam_real`), so
  `∑ |b(n)|² n^{−w} = ζ(w) L(Sym² b, w)/ζ(2w)` for `Re w > 7` (`HeckeWave.symSq`). Since `|C_n|² = |C₁|²|b(n)|²`, this is
  the Dirichlet series of the Rankin–Selberg integral (`HeckeWave.rankin_selberg`) as `ζ L(Sym²)/ζ(2σ)`.

The half plane `Re w > 7` comes from the trivial bound `|b(n)| ≤ n³`; the join below carries it to `Re w > 1`.

The chain restated for every odd Hecke wave (Tom: "Restate it"): `HeckeWave ψ s lam` in `WaveCoeff.lean` takes the
wave's properties as hypotheses. They are: `ψ` smooth on the upper half plane, of finite energy on the table and not zero
there, `SL₂(ℤ)`-invariant, odd under `z ↦ −z̄`, `−y²Δψ = s(1 − s)ψ`, and `ψ(pz) + ∑_{j<p} ψ((z + j)/p) = λ_p ψ(z)` at every
prime. Neither `λ_p` real nor a bound on `Im s` is assumed. From these alone:
- `ψ` is odd under the table's reflection group (`HeckeWave.oddW`, from `W_cases`) and zero on the walls (`walls`), and
  `Re s = ½` (`half`, by `wave_on_half_line`).
- `|λ_p| ≤ p + 1` (`lam_le`). This is `lintegral_hecke_sq_le` on the tile, with the mass of `ψ` on the tile positive (an open
  set where `ψ ≠ 0`, `lintegral_tile_ne_zero`) and finite (`mass_bound`, `lintegral_tile_ne_top`).
- `λ_p` is real (`lam_real`): `ψ` on the tile is a nonzero vector of `L²` of the tile with `T_p ψ = λ_p ψ`, and `T_p` is
  symmetric there (`Hop_isSymmetric`).
- The coefficient numbers (`coeff_numbers`), the Euler product (`HeckeWave.euler`) and the entire `Λ` with its formula
  (`HeckeWave.lambda`) follow, by the same proofs as before.
- For no real `t` is `λ_p/√p = 2cos(t log p)` at every prime (`HeckeWave.no_eisenstein`). For no `σ` is there a GL₁ glue with
  `λ_p/√p = 2cos θ_p` and `p^{σ+iε}p^{−σ}e^{iθ_p} = 1` at every prime, `ε = Im s` (`HeckeWave.no_global_character`).

The wave of `exists_hecke_wave_bound` is one (`exists_heckeWave`). `wave_coeff_numbers`, `wave_euler`, `wave_lambda`,
`wave_no_eisenstein` and `wave_no_global_character` keep their statements, now as corollaries. 11 new theorems, standard
axioms (`axioms.out`).

The symmetric square of the wave was built after that (Tom: "Build Sym^2 for the wave"): `SymSquare.lean`,
`RH.BilliardBound`, 10 theorems, 12 s; the folder's 180 theorems standard axioms or fewer. At `p` its parameters are
`α², 1, β²` and the coefficients of its local factor `1/((1 − α²X)(1 − X)(1 − β²X))` are `sym2Coef α β k`; Shimura's identity
holds locally, `c_{2k+4} = e_{k+2} − e_k` (`shimura_local`, via `symTrace_even`: `c_{2k+2} = h_{k+1}(α², β²) + h_k(α², β²)`),
the local form of `L(s, Sym² ψ) = ζ(2s) ∑ λ(n²) n^{−s}`; the trivial bound on it is `|α|⁴, |β|⁴ ≤ p` (`symTrivial_two_iff`) and
gives `|a_k|⁴ ≤ (k + 1)⁴ p^{3k}`, `|λ_p|⁴ ≤ 16 p³`, the exponent `¼` (`tower_le_of_symTrivial_two`, `wave_sym2`). Not built: the
lift itself, Gelbart–Jacquet's theorem that `Sym² ψ` is a cusp form on `GL₃` (which with Jacquet–Shalika gives the input
`SymTrivial p α β 2`). It needs the wave's Fourier–Whittaker expansion, Shimura's integral of `|ψ|²` against a theta series
or Eisenstein series on the table, and the converse theorem for `GL₃`; of these the record has only the Archimedean
Rankin–Selberg integral (`RH.Bessel.RankinSelberg.exists_entire_apply_zero_eq_zero_mul_Gamma_mul_mellin_besselProfile_eq_one`).

The symmetric-power door was built after that (Tom: "what if it is the vaccuum", "they are the same thing", "Build the
door"): `SymPowerDoor.lean`, `RH.BilliardBound`, 11 theorems, 25 s; the folder's 170 theorems standard axioms or fewer. At
`p` the wave has Satake parameters `α + β = λ_p/√p`, `αβ = 1` (`exists_satake`); its Hecke tower is the trace of the
symmetric powers, `c_k = ∑_{j ≤ k} α^{k−j}β^j` (`towerC_eq_symTrace`). `SymTrivial p α β k`, every parameter of the `k`-th
symmetric power at most `√p`, is the named input: Jacquet–Shalika's bound, which holds when the `k`-th symmetric power of the
wave is a cusp form on `GL_{k+1}` (not statable in Lean here: no automorphic forms on `GL_{k+1}`; for Maaß forms known for
`k ≤ 4`, Gelbart–Jacquet, Kim–Shahidi, Kim). Langlands' argument: `λ_p² ≤ 4p` exactly when `SymTrivial` holds at every `k`
(`ramanujan_iff_symTrivial`); one `k` gives exponent `1/(2k)` (`symTrivial_pow`); `k = 1` is proved on the wave from
`|λ_p| ≤ p + 1` (`symTrivial_one`, `wave_sym_door`); and Unterberger's weak Theorem 8.4 is the same input
(`unterberger84_iff_symTrivial`). The vacuum and the rotation are one character at `θ` and `iη`; as bounds they agree only
through every symmetric power.

The wave's Hecke tower was then bounded unconditionally (Tom: "Bound the Hecke tower at p for the wave?"):
`TowerBound.lean`, `RH.BilliardBound`, 11 theorems, 17 s; the folder's 159 theorems standard axioms or fewer. The bound
that closes stitch 5, the tower a rotation `|a_k| ≤ (k + 1)√p^k`, is Ramanujan–Petersson at `p` (open). What is proved:
each point of the table sees exactly `p + 1` cosets (`card_cosets`), so they cover the table `p + 1` times
(`lintegral_hecke_inv`), so `‖T_p‖ ≤ p + 1` on `L²(table)` (`norm_Hop_le`; the record had `(p + 1)p²`); the wave has
`|λ_p| ≤ p + 1` (`exists_hecke_wave_bound`, Hecke's trivial bound, `|α_p| ≤ √p`); and its tower is at most the vacuum's,
`|a_k| ≤ 1 + p + ⋯ + p^k` (`wave_tower_le_vacuum`, by `abs_heckePow_le_vacuum`: a rotation `√p^k χ_k(θ)` or a boost
`√p^k B_k(η')` with `η'` at most the vacuum's rapidity `½ log p`, `RH.BoostRotation`).

Unterberger's Ramanujan scheme on the wave was built after that (Tom: "Build Unterberger's proof on our wave and update the
viewr", "maybe we can fix it", "the bost decay"): `UnterbergerTower.lean`, `RH.BilliardBound`, 31 theorems, 15 s, peak 6.9 GB;
the folder's 148 theorems standard axioms or fewer (`axioms.out`). Both papers read in full: `READING_UNTERBERGER.md`. The Maass
paper (arXiv:2001.10956) is withdrawn by its author (v18, 26 Oct 2026: its 8.4 is false); its Prop. 6.3 and Theorems 9.2, 9.5
are in Lean on `heckeOp` (`bicyclic_pow`, `unterberger_door`), with the weak Theorem 8.4 as the named hypothesis
`Unterberger84`. On an eigenfunction, `U^{i+1}F = c_{i+1}F − c_iRF` with `c_k` the Hecke tower of `RH.BoostRotation`
(`lowerOp_pow_tower`), so given decay along the boost the weak Theorem 8.4 is exactly `λ² ≤ 4p` (`unterberger84_iff`,
`wave_unterberger`). Quick test on LMFDB `1.0.1.1.1` (`scratch/unterberger_boost.py`): the identity to `10⁻¹⁹`, decay toward
the cusp, no decay of the horocycle mass toward the boundary. The folder's 153 statements are on the map (`dag/graph.jsonl`,
`dag/routes.jsonl`, `dag/viewer/index.html`), written by `scripts/graph.lean` and `scripts/routes.lean` run on the folder's
modules and merged.

The slices of stitch 4 were built after that (Tom: "Build the slices and the Ramanujan bound for the wave"):
`Slices.lean`, 34 theorems, 18 s; the folder's 117 theorems all standard axioms.

Stitches 4, 5 and 7 were built (Tom: "Build the remaining stitches 4, 5 and 7"): `BianchiHecke.lean`, `WaveGlue.lean`,
`SO3Torus.lean`, 38 theorems, each target 4.5–5 s; the folder's 83 theorems all standard axioms (`axioms.out`). The
folder's reading of how the whole record lines up is `LINEUP.md`.

Stitches 9, 11 and 12, from Hartnoll–Zhiboedov's paper, were built after that (Tom: "what about the other hartnold paper",
"did you build the veild bkl"): `VeiledBilliard.lean`, `RH.BilliardBound`, 19 theorems, 23 s, the folder's 45 theorems all
standard axioms (`axioms.out`).

Stitches 2, 3 and 6 were then built (Tom: "Build them"): `lake build` of each target, 4–9 s, peak under 7.5 GB with another session's compile running; all 26 theorems of the folder `[propext, Classical.choice, Quot.sound]` (`axioms.out`).

Stitch 1 was first compiled as a test, then moved into the tree as `RH.YangMillsTheta` in
`Vendor/Whole/Dec22/HartnollAdelic/ScatteringJoin.lean` (`lake build Vendor.Whole.Dec22.HartnollAdelic.ScatteringJoin`,
19 s, peak 6.8 GB). Its door: it joins the two existing doors `riemannHypothesis_iff_ymTorus` and
`rh_iff_resonances_quarter_vendored`, and adds no hypothesis.

## Resume here

- Stitches 1–7, 9, 11, 12 are in Lean, with the slices of stitch 4; 8 and 10 are identifications. Left: Ramanujan–Petersson
  for the wave's finite places in stitch 5. It is open for Maaß forms; as of 2026-12-22 there is no accepted proof, and the best
  accepted bound is Kim–Sarnak's exponent `7/64`. A. Unterberger's Maass-form paper (arXiv:2001.10956) is withdrawn by its
  author, its Theorem 8.4 false; arXiv:2004.00284 is the holomorphic case. His scheme is in Lean on the wave
  (`UnterbergerTower.lean`): its open input, the weak Theorem 8.4, is Ramanujan at `p` itself (`unterberger84_iff`). What would
  close it is an independent bound on `U^iψ`, the Hecke tower at `p` (`READING_UNTERBERGER.md` §5–6). Proved unconditionally:
  the tower is at most the vacuum's, `|a_k| ≤ 1 + p + ⋯ + p^k` (`TowerBound.lean`, Hecke's trivial bound `|λ_p| ≤ p + 1`). The
  gap between the two is the exponent: the vacuum grows like `p^k`, a rotation like `√p^k`. Door to it
  (`SymPowerDoor.lean`): Ramanujan at `p` ⟺ the trivial bound on every symmetric power of the wave (`ramanujan_iff_symTrivial`);
  the first is proved (`symTrivial_one`); the input is that each symmetric power is a cusp form on `GL_{k+1}`.
- `READING_ADELIC.md` lists what of 2612.30019 I did not read myself.
- `MISSING.md`: what Hartnoll's six papers say they lack, each matched to the Lean that has it (global character, the
  quaternionic `ℍ⁵` step, the octavian step, the Maaß input of the forthcoming sigma model, the M-theory billiard), what
  the record proves of his own derivations, and what is missing on both sides; quick tests `scratch/gl1_glue_lmfdb`,
  `dchy_complex_average`, `e8_harmonic_ladder`, `kesten_mckay_lmfdb`. Open from it: the step from `gl1_glue` to "no global
  character for any of his waves", which needs the wave's Fourier expansion in `K`-Bessel functions.

The half was joined to the zero-temperature rung after that (Tom: "join the half to the zero-temperature rung"):
`HalfColdRung.lean`, namespace `RH.HawkingRungs`, 4 theorems, 30 s at about 7 GB, standard axioms. It joins three built pieces:
the rung's Kerr horizons (`RH.OpenAIERH.Tensor.rung_horizons`: `r₋ = ½`, `r₊ = (D − 1)/2`), its surface gravity
(`RH.HawkingRungs.kap`: `κ(D) = (D − 2)/(D(D − 1))`) and the spin axis (`RH.SpinHalf`: `(k − 1)/2 = planes + ½`, and
`reflect_eq_conj_iff`: the swap `s ↦ (k − 1) − s` is time reversal `s ↦ s̄` iff `Re s = (k − 1)/2`).
- `rung_horizons_spinAxis`: `r₊ = spinAxis D` and `r₋ = spinAxis 2 = ½` at every rung `D ≥ 2`.
- `half_cold_rung_iff`: for `D ≥ 2`, `κ(D) = 0` ⇔ `r₊ = r₋` ⇔ `spinAxis D = ½` ⇔ `D = 2`: the rung with no planes, only the
  half, is the extremal hole at zero temperature.
- `swap_eq_time_iff_horizon`: at rung `D` the Frobenius swap is time reversal exactly on `Re s = r₊`.
- `half_is_cold_rung`: at `D = 2`, `κ = 0`, both horizons are `½`, the swap `s ↦ 1 − s` is time reversal exactly on
  `Re s = ½`, and `½` is the inner horizon of every rung.
So Tom's reading of `8d`: `(8 − 1)/2 = 3.5` is three rotation planes plus the half (`RH.RungHoles`: planes `0, 0, 1, 3` on
`D = 1, 2, 4, 8`); the half is the one direction left unpaired, the inner horizon `½` of rung 8, which is the whole of the cold
rung `D = 2`, where the Frobenius pair is time reversal on `Re s = ½`.

The `L`-function on `Re w > 1` (Tom: "we need to close and prove the math"): `WaveLOne.lean`, `RH.BilliardBound`, 5 theorems,
standard axioms. The local factor `∑_e b(p^e) X^e = (1 − b(p)X + X²)⁻¹` needs only that the series converge
(`HeckeRec.local_hasSum_of_summable`), so the Euler product holds wherever `∑ |b(n)| n^{−Re w}` converges
(`HeckeRec.euler_of_summable`). From `2|b| ≤ |b|² + 1` and the convergence of `∑ |b(n)|² n^{−σ}` for `σ > 1`
(`HeckeWave.symSq_bridge`), `∑ |b(n)| n^{−σ}` converges for `σ > 1` (`summable_norm_of_sq`). The two normalizations
`HeckeWave.euler` produces through `symSq_bridge` and `lambda` agree (`norm_coeff_unique`, `prof_ne_zero`). So for every odd
Hecke wave `L(w)` is its Euler product on `Re w > 1`, and by the identity theorem (`LSeries_analyticOnNhd`, abscissa `≤ 1`)
`Λ(w) = 4πi C₁ (2π)^{−(w+½)} M(w + ½) L(w − ½)` on `Re w > 3/2` (`HeckeWave.euler_one`).

Tom's thermodynamic material was read after that, and the half wired to it (Tom: "Read the notes", "build join wire it all
together"): `READING_THERMO.md` (four full readings: the thesis_rh and thesis_other notes, the Turok reads, the thesis Lean,
the thermodynamic sections of chapter 4, RH_PROOF_PATH and the CONNECT notes; what is built, what is not, what fails) and
`ThermoHalf.lean`, namespace `RH.HawkingRungs`, 11 theorems, about 30 s at 7 GB, standard axioms: `κ(D) = Ω(D) sinh(½ log(D − 1))`
(`kap_eq_omg_mul_sinh`, `kap_eq_omg_mul_tR`: Hawking's temperature is `Ω T_R`); the hole of `λ = q^s + q^{1−s}` has
`2πT_L = cosh((s − ½) log q)`, least exactly at `s = ½` (`twoPi_tL_rpow`); the Myers–Perry ratio of rung `D` is `(D − 1)/D`, `½`
exactly at `D = 2` (`mp_half_iff`); every matter gas converges at `q^{−s}` on `Re s > ½` (`gas_half_line`); Turok's universe
with horizons is cold exactly at the Einstein static universe (`turok_cold_iff`); and `cold_rung_wired` puts them together with
`half_is_cold_rung`.

Eisenstein coefficients of any level and character have a double pole (Tom: "we need to close and prove the math"):
`WaveNoTwist.lean`, `RH.BilliardBound`, 3 theorems so far, standard axioms. For `b` with Hecke's recursion and
`∑ |b(n)|² n^{−σ}` convergent for `σ > 1`: the Euler product of `∑_{(n,N)=1} b(n)² n^{−σ}`, with factor
`(1 + X)/((1 − X)(1 − (b(p)² − 2)X + X²))` at `p ∤ N` and `1` at `p ∣ N` (`HeckeRec.sq_coprime_hasProd`). If
`b(p) = χ(p)p^{it} + χ⁻¹(p)p^{−it}` at every `p ∤ N`, that series is `L(1_N, σ)² L(χ², σ − 2it) L(χ⁻², σ + 2it)/L(1_N, 2σ)`
(`sq_coprime_eq_L`, Mathlib's Dirichlet Euler products), so `(σ − 1)² ∑ |b(n)|² n^{−σ}` stays above a positive constant
as `σ → 1⁺` (`twist_double_pole`: the residue of `L(1_N, ·)` at `1`, `LFunctionTrivChar_residue_one`, and Mathlib's
`L(χ, 1 + iτ) ≠ 0`; when `χ² = 1` and `t = 0` the pole is higher still). These are the Hecke eigenvalues of the Eisenstein
series `E_{χ, χ⁻¹}(z, ½ + it)` of level `N`.

The pole at `σ = 1`, and eq. 117 for every level and character (Tom: "we need to close and prove the math"):
`RankinPole.lean`, `RH.BilliardBound`, 43 theorems, written by an Opus agent and checked here, and one more in
`WaveNoTwist.lean`, standard axioms. Unfolding (`shimura_unfold`), the part `y ≤ 1` gives `B²/(σ − 1)` and the cusp decay
bounds the rest, with `besselSq` bounded below uniformly on `[1, 2]` (`besselSq_lower`), so
`(σ − 1) ∑ |b(n)|² n^{−σ} ≤ M` on `(1, 2]` (`HeckeWave.rankin_pole_bound`). Each row of the lattice sum lies within
`2A^{−2σ}` of `2A^{1−2σ}∫₀^∞ (u² + 1)^{−σ} du` (`row_bounds`, Mathlib's `AntitoneOn.tsum_le_integral`), `J(1) = π/2`, so
`(σ − 1) E(z, σ) → 3/π` at generic `z` (`eisW_residue`, through `eisensteinStar_eq_zeta_mul_vendored`); dominated by
`117 E(z, 2)` on the tile, this gives `(σ − 1) ∑ |b(n)|² n^{−σ} → 6‖ψ‖²_tile/(besselSq (s − ½) 1 · |C₁|²) > 0`
(`HeckeWave.rankin_pole`, `tendsto_besselSq`): an exactly simple pole. With `twist_double_pole`: for no Dirichlet
character `χ` mod `N` and real `t` is `λ_p/√p = χ(p)p^{it} + χ⁻¹(p)p^{−it}` at every `p ∤ N`
(`HeckeWave.no_twisted_eisenstein`), Hartnoll–Yang's eq. 117 at every level.

Infinitely many waves (Tom: "we need to close and prove the math"): `WaveCount.lean`, `RH.BilliardBound`, 19 theorems,
standard axioms, written by an Opus agent and checked here. The kernels `h_k(w) = hb(uu(¼ + t_k + 2i, w))`,
`t_k = (1 − 2⁻ᵏ)/25`, lie in the tile (`mem_tile_of_cen`) and are linearly independent (`bump_sum_eq_zero`: a test point
inside the `k`-th ball and outside the earlier ones). Since `∑ⱼ ḡⱼ psi f(cⱼ) = ∫ |∑ gᵢ hᵢ|²` (`sum_psi_cen`), their images
under the squared smoothing operator `Pop` are linearly independent (`Pop_bump_linearIndependent`). By Mathlib's
`orthogonalComplement_iSup_eigenspaces_eq_bot`, `Pop` then has infinitely many nonzero eigenvalues (`eigenvalues_infinite`).
The argument of `exists_hecke_eigenfunction_bound`, run at any nonzero eigenvalue, puts an odd Hecke wave in each
eigenspace (`heckeWave_of_eigenvalue`). Distinct eigenspaces are orthogonal, so there is a sequence of `HeckeWave`s with
`∫_tile ψ̄ᵢ ψⱼ dμ = 0` for `i ≠ j` (`exists_heckeWave_seq`). Not built: completeness of the waves on `L²` of the table, and
Weyl's count.

The Eisenstein series was continued after that (Tom: "Continue E(z, s)"): `EisensteinTheta.lean`, namespace
`RH.Paths.Scattering`, 27 theorems, about 8 s at 4 GB, standard axioms. Riemann's theta method on the lattice `ℤz + ℤ`:
- `Q_z(m, n) = |mz + n|²/y = (mx + n)²/y + m²y ≥ c_z(m² + n²)` (`latQ_eq`, `latQ_lower`);
- `Θ_z(t) = ∑_{(m,n)} e^{−πtQ_z(m,n)}`; Poisson in `n` (`poisson_shift`, from Mathlib's `Complex.tsum_exp_neg_quadratic`) gives
  `Θ_z(t) = √(t/y)⁻¹ ∑_{m,k} e^{−πtym² − π(y/t)k² + 2πixmk}` (`latTheta_eq`), symmetric under `t ↦ 1/t`, `m ↔ k`, so
  `Θ_z(1/t) = tΘ_z(t)` (`latTheta_inv`); `Θ_z − 1` decays like `e^{−πc_z t}` (`norm_latTheta_sub_one_le`);
- so `(Θ_z, Θ_z)` is a weak functional-equation pair of weight 1 (`latPair`); its Mellin transform is `2Λ(2s)E(z, s)` for
  `Re s > 1` (`mellin_latTheta`, Mathlib's `hasSum_mellin`, the record's `eisensteinStar_eq_zeta_mul`);
- `E*(z, s) = Λ_z(s)/2` (`eisStar`) is `Λ(2s)E(z, s)` on `Re s > 1` (`eisStar_eq`), holomorphic off `s = 0, 1`
  (`differentiableAt_eisStar`), with `E*(z, 1 − s) = E*(z, s)` (`eisStar_one_sub`), simple poles of residue `½` at `1` and `−½`
  at `0` (`eisStar_residue_one`, `eisStar_residue_zero`), and `(s − 1)E(z, s) → 3/π` as `s → 1` from `Re s > 1`
  (`eisensteinE_residue`, with `Λ(2) = π/6`, `completedZeta_two`), the residue the other session reached by lattice counting
  (`eisW_residue`).
Left then: the Fourier expansion of `E(z, s)` and its growth in `z`, which would continue the Rankin–Selberg integral
`∫_tile |ψ|² E(·, s)` past `σ = 1`. The continuation was built without them (below).

Eq. 117 in adelic form (Tom: "Adelic statement"): `HeckeDirichlet.lean`, `RH.BilliardBound`, 28 theorems, standard
axioms, written by an Opus agent and checked here. Every finite-order idèle-class Hecke character of `ℚ` in OpenAI's
definition (`RH.OpenAIERH.HeckeCharacter ℚ`) comes from a Dirichlet character: there are `N ≠ 0` and `χ` mod `N` with `ψ`
unramified at every `v` with `N(v)` prime to `N` and `ψ(ϖ) = χ(N(v))` at every uniformizer `ϖ` there
(`dirichlet_of_hecke`), the converse of the record's open node `HeckeOfDirichlet`. The proof pulls `ψ` back along
OpenAI's comparison map from their place-indexed idèles `OAI.NumberTheory.Transcendence.Arith.Idele ℚ` to Mathlib's
(`HeckeDirichlet.ideleMap`, its definitions restated word for word from the port's `LFunction/Hecke.lean`, where they are not
exported): the kernel is open (`isOpen_ker_phi`), every idèle is the product of its singles (`Idele.hasProd_single`), so
`ψ` is trivial on the local units at all but finitely many primes (`Idele.eventually_single_le`), trivial on the positive
integers at `∞` (`phi_inf_nat`, a telescoping product of factors near `1`), and constant mod `p^k` at the rest
(`exists_pow`); `χ(a)` is the inverse of the product of the local values of `a`, and the principal idèle of each prime
`q` gives `ψ(ϖ_q) = χ(q)` (`exists_dirichlet`). With `HeckeWave.no_twisted_eisenstein`: for no finite-order idèle-class
character `η` of `ℚ` and real `t` is `λ_{N(v)}/√N(v) = η(ϖ)N(v)^{it} + η(ϖ)⁻¹N(v)^{−it}` at every unramified `v`
(`HeckeWave.no_hecke_character`). That is Hartnoll–Yang's eq. 117 in their own adelic terms: no global character glues
the wave's local factors, for any odd Hecke wave.

The Rankin–Selberg integral of every odd Hecke wave was continued after that (Tom: "Push and continue"): `RankinTheta.lean`,
41 theorems in `RH.Paths.Scattering` and `RH.BilliardBound`, 30 s at about 7 GB, standard axioms. The theta method of
`EisensteinTheta.lean`, integrated against `|ψ|²` over the tile, needs no Fourier expansion of `E(z, s)`:
- a shifted Gaussian sum is at most the unshifted one (`tsum_shift_le`, Poisson), so `Θ_z(t) ≤ θ(t/y)θ(ty)` whatever `Re z`
  (`latThetaR_le`), and `Θ_z(t) − 1 ≤ C_k(θ(½)y^k + 2^k)t^{−k}` for `t ≥ 1` (`latThetaR_sub_one_le`, from `e^{−u} ≤ k!/u^k`);
- `y^σ ≤ E(z, σ)` on the tile (the identity coset, `ofReal_im_rpow_le_eisW`), so `∫_tile |ψ|² y^σ < ∞` for `σ > 1`
  (`HeckeWave.integrableOn_sq_mul_rpow`, from `HeckeWave.lintegral_lt_top`);
- `F(t) = ∫_tile |ψ|² Θ_z(t)` is finite for `t > 0`, `F(1/t) = tF(t)` (`rsF_inv`), antitone, and `F(t) − ‖ψ‖²_tile = O(t^r)` for
  every `r` (`HeckeWave.rsF_isBigO`); so `(F, F)` is a weak functional-equation pair of weight `1` (`HeckeWave.rsPair`);
- `R(w) = Λ_ψ(w)/2` (`HeckeWave.rsR`) is holomorphic off `w = 0, 1`, `R(1 − w) = R(w)`, `(w − 1)R(w) → ½‖ψ‖²` and
  `wR(w) → −½‖ψ‖²`;
- for real `σ > 1`, `R(σ) = Λ(2σ) ∫_tile |ψ|² E(·, σ)` (`HeckeWave.rsR_eq`: Tonelli on `(0, ∞) × tile`, the real Mellin
  transform of `Θ_z − 1` being `2Λ(2σ)E(z, σ)` at generic `z`, `latThetaR_mellin`, `lintegral_latThetaR_mellin`, and `Λ(2σ) > 0`
  real, `completedZeta_two_mul_re`), so `R(σ) = Λ(2σ) · ½(2π)^{−σ} besselSq (s − ½) σ ∑_n |C_n|²|n|^{−σ}`
  (`HeckeWave.rankin_continuation`).
This is Rankin–Selberg's theorem for the wave: the completed Rankin–Selberg series continues to the plane, holomorphic off
`0, 1`, with `w ↔ 1 − w`. Left: `L(Sym², w)` past `σ = 1` through `HeckeWave.rankin_symSq` and the continuation of `besselSq`
(the other session), and the Fourier expansion of `E(z, s)`.

The Rankin–Selberg integral is `ξ` times the completed symmetric square (Tom: "maybe its the same thing just a different
view", "Write it in Lean"): `SymSqCompleted.lean`, `RH.BilliardBound`, 3 theorems, standard axioms. With
`besselSq_eq`, `Γ_ℝ(2σ)(2π)^{−σ}∫₀^∞ t^{σ−1}|K_ν|² dt = Γ_ℝ(σ) · Γ_ℝ(σ)Γ_ℝ(σ + 2ν)Γ_ℝ(σ − 2ν)/2` (`gamma_besselSq`), so the
other session's continued integral `R` (`HeckeWave.rsR`, `RankinTheta.lean`) is
`R(σ) = (|C₁|²/2) ξ(σ) Γ_ℝ(σ)Γ_ℝ(σ + 2ν)Γ_ℝ(σ − 2ν) L(Sym² b, σ)` for `σ > 1` (`HeckeWave.rsR_eq_symSq`, from `rsR_eq`,
`rankin_symSq` and `riemannZeta_def_of_ne_zero`). Hence `Λ(Sym², w) := 2R(w)/(|C₁|²ξ(w))` continues the completed
symmetric square to `ℂ`, holomorphic off `0`, `1` and the zeros of `ξ`, with `Λ(Sym², 1 − w) = Λ(Sym², w)` (`rsR_one_sub`,
`completedRiemannZeta_one_sub`) and `Λ(Sym², w) → ‖ψ‖²_tile/|C₁|²` as `w → 1` (`rsR_residue_one`,
`completedRiemannZeta_residue_one`): the value at `1` is the wave's mass on the table (`HeckeWave.symSq_completed`). The
two continuations are one function. Not built: that `Λ(Sym², ·)` is entire (at the zeros of `ξ` the integral side gives
only a quotient).

`HeckeOfDirichlet` closed (Tom: "Close HeckeOfDirichlet"): `DirichletHecke.lean`, `RH.BilliardBound`, 37 theorems,
standard axioms, written by an Opus agent and checked here. OpenAI's place-indexed idèles and Mathlib's units of the adèle
ring are isomorphic as topological groups, for every number field (`ideleEquiv`: `ideleMap` with the local inverses; the
finite-place inverse is continuous because `finiteMap` is proper, hence closed; the whole inverse through OpenAI's
`Idele.tendsto_iff` and Mathlib's `isOpen_forall_imp_mem`). On `ℚ`: `rayChar N`, sign at `∞` times the CRT reduction mod `N`
of the components at the primes dividing `N` on the idèles that are units at every prime, extended by OpenAI's
`Idele.extend` (`clears_rat_empty`), continuous and trivial on `ℚˣ`, equal to `q^{−ord}` on the single at `q ∤ N`
(`rayChar_single`); `heckeChar N χ = χ(rayChar(ideleEquiv⁻¹ x))⁻¹` is a finite-order `HeckeCharacter ℚ`, unramified at
`q ∤ N` with value `χ(q)` at uniformizers (`heckeChar_unramified`, `heckeChar_single`). So `heckeOfDirichlet :
RH.OpenAIERH.HeckeOfDirichlet`, and OpenAI's route from their `dedekindZeta_criticalLine` gives GRH for Dirichlet `L`
with no hypothesis (`generalizedRH_openai`, `dirichletCriticalLine_openai`). `infQ` is OpenAI's private
`Idele.CycloRat.inf` word for word. The intake node `plans_2026-12-12/openai_erh/HeckeOfDirichletNode.lean` now applies
the proof in place of its `sorry`.
