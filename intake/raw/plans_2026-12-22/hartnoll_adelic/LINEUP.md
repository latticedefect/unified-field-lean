# How the record lines up with the outside work (2026-12-22)

Tom, 2026-12-22: "how is all my stuff lining up with everything".

**Sources.** This is read off the Lean, at `main` after the hartnoll_adelic stitches. It uses:
- the overview map (`dag/viewer/overview.html`, `scripts/overviewview.py`): nine areas, three hubs, 20 links, 41 Lean statements;
- `plans_2026-12-21/frontier_de_sitter/DICTIONARY.md`, and this folder's `NOTES.md` and two readings;
- `plans_2026-12-18/turok_cm_hartnoll_mp/NOTES.md`, `OVERLAP.md`, `TUROK_RECENT_READING.md`;
- `CLAUDE.md` ("What is proved").

Every claim names its Lean statement. Where something is an identification and not a theorem, it says so.

## 1. The one picture

The record reads one polynomial in every subject: the Hecke quadratic `X² − λX + q`, with roots `α, β`, `αβ = q`.
- **The regimes.** `λ² < 4q` is tempered: the roots are on the circle `|α| = √q`. `λ² = 4q` is the edge, and `λ = q + 1` is
  the photon. These are the three regimes of a black hole's horizons (`RH.HeckeHoles.hole_no_horizon_iff`,
  `hole_extremal_iff`, `hole_two_horizons_iff`).
- **The rungs.** The polynomial lives on one ladder of four division algebras, `ℝ ⊂ ℂ ⊂ ℍ ⊂ 𝕆`, acting on `ℍ², ℍ³, ℍ⁵, ℍ⁹`
  with spin axes `½, 1, 2, 4` (`RH.SelbergHalf.ladder_axes`).
- **The glue.** On each rung the local factors at the primes are glued by one automorphic object: a common Hecke
  eigenvector (`RH.Glue`).
- **The proofs.** The outside proofs (RH, GRH) put the zeros of the arithmetic `L`-functions on the line.
- **The physics.** The physics papers each live on one rung of the ladder and read one regime of the polynomial.

## 2. The three hubs (the overview map) and what met them today

| hub | what sits on it | added today |
|---|---|---|
| **The Hecke quadratic** `X² − λX + q` | horizons of black holes (`RH.HeckeHoles.kerrDelta_hole`); Frobenius on the shtuka (`RH.ShtukaRungs.shtuka_rungs`); code zetas (`RH.CodeZeta.golay_holes`); the M-theory volume potential (`RH.DeSitterWell.vacuum_regime`); Turok's Friedmann polynomial (`RH.HartnollTurokVacuum.pot_turning`) | Hartnoll–Yang's tree energy `E(s) = p^s + p^{1−s}` and principal series `|λ_p| ≤ 2√p` (arXiv:2612.30019 eqs. 5, 74–76) are `RH.GeneralSeat.seat_iff`; their photon Green's function (eq. 58) is `RH.FabricEntropy.gas_photon` |
| **The rapidity** `η = ½ log q` | `λ = q + 1 = 2√q cosh η` (`RH.BoostRotation.vacuum_eq`); the gauge coupling with `W₁ = sech η` (`RH.ClassGaugeBridge.couplingStar_spec`); Kerr/CFT temperatures (`RH.KerrCFT.photon_temps`) | the Hecke tower, the `SU(2)` character and the Yang–Mills weights are one function (`RH.BerryPhase.one_character`) |
| **The table** `PGL₂(ℤ)\ℍ` | Hartnoll–Yang's Hecke wave on `Re s = ½` (`RH.BilliardBound.exists_hecke_wave`); `Re s = ½` iff the eigenvalue is above `¼` (`RH.SelbergHalf.selberg_iff`); holes as points of the table (`RH.HoleRotation.cosh_dist_holes`) | below |

On the table:
- **Scattering.** The Yang–Mills torus's area transform vanishes exactly at the scattering resonances of `SL₂(ℤ)\ℍ`
  (`RH.YangMillsTheta.ymRenorm_zero_iff_resonance`).
- **AE₃.** The table's walls are the simple roots of AE₃ in the pairing of the E₁₀ walls, and its Weyl chamber is Turok's
  `0 ≤ 3κ ≤ λ ≤ r` (`RH.WallLattice.ae3_walls`, `turok_chamber`).
- **The M-theory billiard.** Hartnoll–Zhiboedov's black-hole interior carries the wave (`RH.BilliardBound.hecke_wave_hz`).
- **Kasner epochs.** A BKL epoch's exponents are the roots of `X³ − X² + 256/j(−u)`, Legendre's `j`
  (`RH.BilliardBound.kasner_cubic`). Schwarzschild sits at the `j = 1728` corner (`schwarzschild_j`).
- **The Archimedean place.** The glue's place at ∞ holds on the wave (`RH.Glue.wave_infinity`).

## 3. The ladder, rung by rung

| rung | space, group | in Lean | physics on it | open on the rung |
|---|---|---|---|---|
| `ℝ`, `ℤ` | `ℍ²`, `PGL₂(ℤ)` = Weyl group of AE₃ | the table; energy bound `4π²`; waves exist with `Re s = ½`; `T_p` symmetric, Hecke wave (`RH.BilliardBound`); the wave's `L`-function for every odd Hecke wave: Euler product, `Λ` entire with `Λ(w) = −Λ(2 − w)`, no GL₁ glue (eq. 117), Rankin–Selberg `= ζ L(Sym²)/ζ(2σ)` (`HeckeWave.euler`, `fe`, `no_global_character`, `rankin_symSq`; `L_FUNCTION.md`); Selberg, glue at ∞ and at tempered primes (`RH.Glue.wave_infinity`, `wave_adelic`); scattering (`RH.Paths.Scattering`); AE₃ walls; `T_n` of `Gam ℤ` on `ℍ⁵` (`RH.QuaternionRung.ints_hecke`) | 4D gravity near a singularity (Hartnoll–Yang 2502.02661); the ABJM black-hole interior (Hartnoll–Zhiboedov 2611.41791); Turok's universes (`RH.FriedmannBilliard`); the 2D Yang–Mills torus (`RH.YangMillsTheta`) | `|λ_p| ≤ 2√p` for the wave (Ramanujan–Petersson, open for Maaß forms): the hypothesis of `wave_adelic`, proved on average (`HeckeWave.rankin_average`); Weyl's law (infinitely many waves proved, `exists_heckeWave_seq`); `L(Sym²)` past `σ = 1` (`E(z, s)` is continued, `RH.Paths.Scattering.eisStar_one_sub`; its growth in `z` is not built) |
| `ℂ`, `ℤ[i]`, `ℤ[ω]` | `ℍ³`, Bianchi groups | `T_n` of `Gam ℤ[i]`, `Gam ℤ[ω]` (`RH.QuaternionRung.gaussian_hecke`, `eisenstein_hecke`), with the Bianchi generators (`bianchi_generators`); the zeros of De Clerck–Hartnoll–Yang's complex primon gases on the line (`RH.GeneralSeat.dchy_gaussian`, `dchy_eisenstein`); `SU(3)`'s torus through the Eisenstein norm (`RH.EisensteinCount.mellin_su3Torus_eq`) | 5d gravity near a singularity (De Clerck–Hartnoll–Yang 2507.08788) | waves on `ℍ³`; that the operators keep the slice `ℍ³ ⊂ ℍ⁵` |
| `ℍ`, Hurwitz | `ℍ⁵`, `SL₂(Hurwitz)` (Feingold–Kleinschmidt–Nicolai's `W⁺(D₄⁺⁺)`, `W⁺(F₄⁺⁺)`) | `T_n` (`RH.QuaternionRung.hurwitz_hecke`); `24(p + 1)` elements of norm `p` (`ncard_norm_prime`, from `RH.DLadder.Four.card_S_prime'`); the groups nest `Gam ℤ ≤ Gam ℤ[i], Gam ℤ[ω] ≤ Gam Hurwitz` (`modular_ladder`); conjugation is Frobenius at every prime (`RH.PizerOrder.frobenius_every_prime`); the M-theory fluxes are Hurwitz units (`RH.FluxQuaternion.flux_units`) | 7D gravity; the M-theory vacuum's fluxes (De Luca–Silverstein–Torroba 2612.30255); Hartnoll–Yang's adelic sigma model (2612.30019): the Hurwitz forms, whose harmonic theta series are the `Γ₀(2)` newforms (quick test `scratch/hurwitz_zonal.out`, their Table 1 reproduced) | the coset count `1 + p + p² + p³` (`[O : Od] = |d|⁴` still missing); waves on `ℍ⁵`; Jacquet–Langlands in Lean |
| `𝕆`, octavians | `ℍ⁹`, E₁₀ | `Δ` as the harmonic theta series of `E8` (`RH.E8Harmonic.thetaU_eq_discriminant`); Kneser steps of `E8` with the harmonic weight are `T(p²)` of `Δ` (`RH.HeckeTau.jitter_eq_sym2`); E₈'s defect is `τ` (`RH.LisiTriality.e8_defect_eq_tau_all`); the M-theory walls are `E₈ ⊕ U` in E₁₀, the fluxes `E8` roots (`RH.WallLattice.split_gram`, `fluxes_in_E8`) | 11D supergravity and M-theory (Damour–Henneaux–Nicolai; the vacuum of 2612.30255); Hartnoll–Yang's stated next step, "a physical system with manifest octavian symmetries" (2612.30019 §7) | a modular group and Hecke operator on `ℍ⁹` (the octavians are not associative, so `QuaternionRung`'s construction does not apply as it stands); Ramanujan for `Δ` from `E8` alone (term by term it fails: receipt `2026-12-21_one_class_bound`) |

## 4. The outside proofs: the spine

- **RH.** Both roots are closed in the tree. `RH.riemann_hypothesis` runs through OpenAI's ERH port; `RH.generalized_riemann_hypothesis`
  (GRH for Dirichlet `L` right of ½) is grh-compact's `New.grh`. Alpöge's proof is in `.lake/alpo`.
  - `RH.ProofStitch` puts both on one shtuka (`shtuka_picture_proved`).
  - `RH.GeneralSeat` seats every Hartnoll and Turok statement "on the line" on them, with no hypothesis: Dedekind, Hecke,
    Artin, Dirichlet, `ζ`, and the photon at every rank.
- **BSD, the rank statement.** OpenAI's `weakBSD`. Its port stopped at 6,049 of 14,688 modules, so `WeakBSD` is a named
  hypothesis of `RH.BsdRank`.
- **Yang–Mills, existence.** OpenAI's 4D Wightman construction, as assessed (`YMReview.Acceptance.combined_acceptance`; mass gap and
  uniqueness not proved). The record's own Yang–Mills is two-dimensional:
  - the `SU(2)` torus to `Γ(s)ζ(2s)` (`RH.YangMillsTheta.lattice_yangMills_zeta`), and the `SU(3)` torus;
  - the Hecke-matched coupling (`hecke_gauge_zeta`);
  - today, the scattering resonances (`ymRenorm_zero_iff_resonance`) and the `SO(3)` torus, whose area transform is
    `(1 − 2^{−2s})Γ(s)ζ(2s)` (`mellin_heatTraceSO3`).
- **What "on the line" means in each subject.**
  - At ∞ it is Selberg's bound (`selberg_iff`), proved for Hartnoll–Yang's wave (`wave_infinity`).
  - At a prime it is temperedness, the over-extremal hole:
    - proved for the record's holomorphic forms: Deligne's bound, in the record with twenty FLT-tree statements as hypotheses
      (`RH.FLTRamanujan.Levels.ramanujan_every_level`), and at `p = 2` for every rank-24 eigen-system;
    - open for Maaß forms, the hypothesis of `wave_adelic`.
  - For the `L`-function it is RH or GRH: proved for the arithmetic `L`-functions above. It is not in the tree for `L(Δ, s)`
    or for Maaß `L`-functions (`OVERLAP.md`, `GeneralGLn`).

## 5. Paper by paper

| source | where it lands | in Lean |
|---|---|---|
| Hartnoll–Yang 2502.02661 (primon gas at the end of time) | the `ℝ` rung | the table, waves, Hecke wave, energy bound (`RH.BilliardBound`); Selberg (`RH.SelbergHalf`); the glue (`RH.Glue`, `RH.GlueAll`, `RH.HalfLineFE`); Kesten–McKay (`RH.HeckeAngleLaw.plancherel_two_eq_hartnollYang`); the averaged gas (`RH.PrimonAverage`); the glue at ∞ on the wave (`RH.Glue.wave_infinity`); eq. 117 answered, no GL₁ glue for any odd Hecke wave, and the wave's `L`-function (`HeckeWave.no_global_character`, `HeckeWave.lambda`; `L_FUNCTION.md`) |
| De Clerck–Hartnoll–Yang 2507.08788 (5d BKL, complex primon gases) | the `ℂ` rung | `RH.Plans.DedekindGaussian`; `RH.GeneralSeat.dchy_gaussian`, `dchy_eisenstein`; the Bianchi Hecke operators (`RH.QuaternionRung.gaussian_hecke`, `eisenstein_hecke`) |
| Hartnoll–Yang 2612.30019 (adelic sigma models) | the `ℍ` rung, with `GL₁` for `ζ` | §2 and App. A–B are `RH.DLadder.Four`; the norm-`p` count on `QuaternionRung`'s order (`ncard_norm_prime`); the gauging is `RH.Glue`'s genus glue; the rotor is the `SO(3)` torus (`hy_casimir_weight`, `hasSum_ymTorusSO3`); their open octavian step is the record's `𝕆` rung |
| Hartnoll–Zhiboedov 2611.41791 (veiled BKL in M-theory) | the `ℝ` rung, from M-theory | the waves vanish on their walls (`hz_walls`, `hecke_wave_hz`); `Δ = 3/2 − iμ` on the spin axis of `ℍ⁴` (`hz_principal_series`); Kasner exponents and the bounce map read by `j` (`kasner_cubic`, `hz_bounce`) |
| Hartnoll–Zhiboedov 2609.07514, Blacker–Hartnoll 2604.02514 | quasinormal modes, banners | no join (`literature/papers/`) |
| Boyle–Turok and the six recent Turok papers | the sheet swap, the Friedmann polynomial | the sheet swap is the Frobenius pair (`RH.SheetSwap`), at every prime (`RH.PizerOrder.frobenius_every_prime`); universes on the table (`RH.FriedmannBilliard`); the Weyl chamber (`RH.WallLattice.turok_chamber`); the free boundary excludes Kasner (`RH.TurokRecent.kasner_not_free`); ghost parity is the reflection (`RH.GhostParity.rh_iff_ghost_free`) |
| De Luca–Silverstein–Torroba 2612.30255 (de Sitter in M-theory) | the `𝕆` and `ℍ` rungs | the vacuum's sign is the hole's regime (`vacuum_regime`, `vacuum_selberg`); the walls are `E₈ ⊕ U` (`RH.WallLattice`); fluxes are Hurwitz units (`RH.FluxQuaternion`) |
| Lisi, arXiv:2609.12112 (`E8` triality) | the `𝕆` rung | E₈'s degree-8 defect is `−(3/2)τ(n)` (`RH.LisiTriality.e8_defect_eq_tau_all`) |
| OpenAI ERH / Alpöge / grh-compact | the spine | `RH.ProofStitch`, `RH.GeneralSeat`, `RH.ShtukaRH` |

## 6. Where it does not line up yet

The joints that are open, each named in the Lean or the notes.

1. **Ramanujan–Petersson for Hartnoll–Yang's wave**, `|λ_p| ≤ 2√p`. It is the hypothesis of `RH.Glue.wave_adelic`.
   Checked 2026-12-22: it is open for Maaß forms, and the best accepted bound is Kim–Sarnak's exponent `7/64`, not in Lean.
   A. Unterberger's Maass-form paper (arXiv:2001.10956) is withdrawn by its author (v18, 26 Oct 2026: its Theorem 8.4 is
   false); arXiv:2004.00284 is the holomorphic case. His scheme is in Lean on the wave, `RH.BilliardBound.unterberger_door`,
   and its open input is Ramanujan at `p` (`unterberger84_iff`): the boost direction is the wave's decay toward the cusp, the
   other direction the Hecke tower of `RH.BoostRotation` (`READING_UNTERBERGER.md`). Proved without hypothesis: `‖T_p‖ ≤ p + 1`
   on the table, so `|λ_p| ≤ p + 1` and the wave's tower is at most the vacuum's, `|a_k| ≤ 1 + p + ⋯ + p^k`
   (`RH.BilliardBound.norm_Hop_le`, `wave_tower_le_vacuum`): exponent `½` where Ramanujan is `0`. On average it holds: for every
   odd Hecke wave, `λ_p` is real (`HeckeWave.lam_real`) and `∑_{n ≤ N} |C_n|² ≤ A N^σ` for every `σ > 1`
   (`HeckeWave.rankin_average`), from the Rankin–Selberg integral (`L_FUNCTION.md`). The door that closes the
   gap is Langlands' (`RH.BilliardBound.ramanujan_iff_symTrivial`, `wave_sym_door`): Ramanujan at `p` exactly when the trivial
   bound holds on every symmetric power of the wave; `k = 1` is proved; the input is functoriality of `Sym^k` to `GL_{k+1}`
   (known for Maaß forms up to `k = 4`).
2. **Waves on the higher rungs.** Hecke operators exist on `ℍ³` and `ℍ⁵`, but no Laplacian eigenfunction there.
   Hartnoll–Yang say a Maaß version of their sigma model is forthcoming (2612.30019 §7); that would be the `GL₂` glue on the
   `ℝ` rung.
3. **The slices** (built after this file was first written): the `ℍ⁵` operators keep `ℍ²` and `ℍ³`, and on `ℍ²` the operator
   of `Gam ℤ` is `RH.BilliardBound`'s `T_p` (`RH.QuaternionRung.ints_hecke_eq_billiard`, `ints_hecke_slice_billiard`).
4. **The octavian rung's group.** A Hecke operator on `ℍ⁹` needs a replacement for matrices over a non-associative algebra.
5. **Identifications that are not theorems** (`DICTIONARY.md` §5, `turok_cm_hartnoll_mp/NOTES.md`):
   - the M-theory internal volume as the scale factor;
   - Turok's time modulus as Hartnoll–Yang's space modulus;
   - the sign of `Im s` as the arrow of time;
   - the quantum billiard's wave as `L`-function data of the universe's wave function.
6. **The outside ports.** `WeakBSD` (port incomplete); the Yang–Mills mass gap (not proved anywhere); `ρ_Δ`'s `ℓ`-adic lift
   (`turok_cm_hartnoll_mp/TRANSFER.md`).

## Not read for this file

- `dag/STATE.md` §§4–10 in full; `LIVE_PROOF.md`.
- The pages of `dag/viewer/` other than the overview's data.
- The areas abc/Frey/Beal and codes, beyond their links on the overview map.
