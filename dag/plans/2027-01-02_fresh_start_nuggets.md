# fresh_start: every small nugget, checked against the tree (2027-01-02)

Tom: "anything else we missed from fresh derivation", "there was a lot of little nuggets", "can't you run through them and see".
The ledger is `2027-01-01_fresh_start_second_reading.md`; the statements are the readers' (`intake/raw/plans_2027-01-01/fresh_start_second/reader_*.md`,
section "new and provable"). Each was searched in the tree by its mathematics and its Lean names before being called open.

## Already in Lean (built by later sessions, or there all along)

| nugget | reader | in the tree |
|---|---|---|
| Kerr's Kepler law with spin, `r³Ω² = M(1 − aΩ)²` | F N4(a) | `Dec24/GravityLaw/KerrGeodesic/Photon.lean:146` (inside the photon orbit) |
| Five shells of E₈ under the golden frame, `24, 24, 144, 24, 24` | B N3 | `RH.ThesisCh12.Moments` (`Jan01/ThesisCh12/Moments.lean:180`) |
| The A₂ count, six modes up to `l = 11` | D N1 (first half) | `RH.Thesis.Framework.YangMills.a2_count` (`Dec31/ThesisCh9/Condensates.lean:145`) |
| E₈'s mixed fourth moment | A 3 (the input) | `RH.ThesisCh12.Stencil.mixed_sq`, `mixed_moment` |
| Genus 14, the two 168s, no rank-24 theta eigenform | item 10 | joins 894 |

## Open, by size

**Batch 1 (small, `Vendor/Whole/Jan02/FreshNuggets/`). [all seven done: `Small.lean`, `A2Mirrors.lean`, join 1012]**
1. Every split of E₈: `Σ_roots |Px|²|(1 − P)x|² = 12k(8 − k)`; the golden frames give `5·192 = 960` (A 3).
2. No integer matrix has `Tr M = 1`, `Tr M² = −2`: `Tr M² ≡ Tr M (mod 2)` at every size (C 5b).
3. The jitterbug's square faces: `(1, ±t, 0)`, `(t, 0, ±1)` coplanar iff `t ∈ {0, 1}`, determinant `4t(1 − t)` (B N5).
4. Schwinger's term is a turn of the jitterbug: `JitterbugPhase.magnet (−α/4) = SpinSlip.magnet α` (E N3).
5. The archimedean kernel is Bose ± Fermi: `e^{±x/2}/(eˣ − e^{−x}) = ¼(csch ± sech)(x/2) = ½e^{x/2}(bose ± fermi)(x)`, on the tree's
   `bose` and `fermi` (G, 77:88–91, one sign corrected).
6. The matter modes of 167 sit in the ergoregion of the hole of 2: `cusp_ramanujan` + `ergo_outside_iff_ramanujan` (F N6).
7. An A₂ mode of odd degree is not blocked: `f(σv) = (−1)^{l+1} f(v)` on the diagonal mirrors, `xyz` the witness; of the six modes
   of `a2_count` the two even ones vanish on the mirrors, the four odd ones need not (D N1).

**Batch 2 (medium).**
8. **[done: `FanoTwo.fano_iff_two`, join 1012]** Seven vectors of `K³` with exactly the Fano dependences exist iff `char K = 2` (F N2).
9. `PG(m, 2)`: two points on one line, `NNᵀ = (2^m − 2)I + J`, the weight-3 words of the Hamming code (G, 77:104–110).
10. **[done: `RH.NightMatter.MatterTones.tone_field_atom`, join 1031]** `ℚ(α)` for orbit-b has no proper subfield, from `galois_S12` and the primitivity of `S₁₂` (C 5c).
11. **[done: `RH.NightSpace.KerrLandmarks.marginal_iff`, join 1040]** Kerr's marginal stability at every spin: triple root iff `(r² − 6Mr − 3a²)² = 64Ma²r` (F N4(b)).
12. **[done: `SpinOff.extremal_spins_on`, join 1012]** No extremal hole with a spin off (A 6), extending `extremal_ratio`.
13. **[done: `RH.NightLight.TravellingPhoton.photon_flows`, join 1045]** The travelling photon in ℝ³ solves Navier–Stokes with `p = 0`, infinite energy (D N2).
14. **[done: `Clock.clock_decay`, join 1012]** The clock of the network: the Kuramoto–Sakaguchi state on `B` and its decay `≥ K cos α (√q − 1)²` (B N4).
15. The jitterbug's volume `(4/3)(1 + 3t + t³)` (C 5a).

**Batch 3 (larger).**
16. The mod-12 asymmetry of `B₂(p)` at every `p ≥ 13`, replacing the lookup `chiralCount` (item 6).
17. Knill–Laflamme for the Hecke algebra at 167 forces rank ≤ 1 (G).
18. **[done: `RH.NightMatter.ColourActs.colour_acts`, join 1047]** `su(3)` acts on the equal-spin cell by Killing fields (F N1).
19. Ihara's zeta as a Gaussian partition function with the links held (D N3).
20. **[done but for the integral: `RH.NightSpace.CrystalDefect.defect`, join 1081]** The FCC defect threshold `V_c = 12/W` (item 4).
21. Inside items 1–3: `W` at weight 4; `Tr B(64) = Tr p₆(B(2))` at every level; `Σ 1/width = (p − 1)/12` on the supersingular places.

## What the open ones need

- 9, `PG(m, 2)`: a counting of the lines through a point at every `m` (a fixed-point-free involution `b ↦ p + b` on `V ∖ {0, p}`); `m = 2`
  is the tree's `fano_is_pg22`, `hamming_lines`.
- 10, `ℚ(α)`: the Galois correspondence on `RH.DedekindGalois.Qb` with `galois_S12`'s map read as the action on the twelve roots, and the
  maximality of a point stabiliser of `S₁₂` (Mathlib's preprimitive actions).
- 11, marginal stability: an elimination certificate for `R = R′ = R″ = 0` on the equatorial radial function of `radial_equation`, and
  the Bardeen–Press–Teukolsky `E`, `L` for the converse.
- 13, the travelling photon: `fderiv` of `e^{−ν|k|²t} cos⟪k, x⟫ ε` with the tree's `pd`, `lap`, `divergence` (`Dec25/ColeyProblems`).
- 15, the jitterbug's volume: a triangulation of the hull of `P t` (20 triangles), or the volume as a sum of signed tetrahedra.

## Wired (join 1018, `Wired.lean`)

The clock and the ergoregion at every prime level through `RH.HoleNetwork.holes_every_level` (the hypothesis `λ ≤ 2√q` is now the
tree's Ramanujan bound); the Fano result into PlaneSeven: the seven colours' corner triples have no straight drawing in the real plane.
