# hartnoll2026veiledbkl — "A veiled BKL singularity and its holographic probes" (Hartnoll, Zhiboedov, 2026-11-30)

PDF: `hartnoll2026veiledbkl.pdf` (57 pages), arXiv:2611.41791v1 [hep-th], CERN-TH-2026-316, CC BY 4.0, added 2026-12-23. Earlier
readings, kept where they are: `intake/raw/plans_2026-12-22/hartnoll_adelic/READING_VEILED.md` (read in full twice, 2026-12-22 and
2026-12-23, with an equation table and a quick test of Table 1), `BKL_ARITHMETIC.md`, `LINEUP.md`, `NOTES.md` in the same folder. The
Lean written for it is `Vendor/Whole/Dec22/HartnollAdelic/VeiledBilliard.lean` and the files that import it (`CMEpochs.lean`,
`GaussMeasure.lean`, `LevyDilation.lean`, `EpochErgo.lean`, `TouchStrip.lean`). Nothing in the paper is verified here; its claims are
its own.

## Read in full against the tree, 2026-12-28

**How read.** The whole PDF through `pdftotext -layout`, pp. 1–57: §§1–6, Appendices A–D, every numbered equation (1.1)–(D.8),
Tables 1–2, the figure captions, and the reference list for what the text cites ([55]–[60], [68]–[73], [81]–[88], [96]–[98], [104],
[105]). Page 34 was also read as an image, because the text dump garbles the constant `k` of (5.28). The figures themselves (plots)
were read through their captions only. The Lean names below were each found by `rg` and the statement read in the file; statements are quoted from the source with Finset, coercion and `Matrix` notation compacted.

### (a) What the paper does

- **Setting (§2).** 11d supergravity truncated on `S⁷` to 4d Einstein–`SU(2)` Yang–Mills with `Λ` (2.1)–(2.3) pp. 5–6; magnetically
  sourced planar black branes, ansatz (2.4) with `s, f, B, w_x, w_y`; sources `W_x, W_y` (2.6); temperature (2.7); dictionary
  (2.8)–(2.9); nematic phase below `T_c ≈ 0.0107 W` (2.10) p. 7, Fig. 1. Instantaneous exponents (2.11) p. 8; over an epoch
  (2.12) and `p_t = (β² − 1)/(β² + 3)`, `p_x = 2(1 − β)/(β² + 3)`, `p_y = 2(1 + β)/(β² + 3)` (2.13) p. 9. Reduced Hamiltonian (2.14);
  after the canonical map of App. B, `H_τ² = v²(π_u² + π_v²) + V_τ` (2.15) with the potential (2.16), whose walls confine to
  `−1 < u < 1`, `u² + v² > 1` (2.17) p. 10: "half of a fundamental domain of Γ(2)", Misner's domain. Magnetic bounces off the
  semicircle, electric off the vertical walls (Fig. 3). Symmetric interiors (`B = 0`, `w_x = w_y`): oscillation between
  `p_t = −1/3` and `p_t = 1`, "oscillatory mass inflation" (2.18)–(2.20) pp. 11–12; no inner horizon (App. A, from (A.7)).
- **Veils (§3).** Shear perturbation (3.1)–(3.5); Schrödinger form (3.6)–(3.8) with `h = sf`; mixed boundary condition (3.9);
  optical distance `X(z)` (3.10). Anti-Stokes lines (3.13)–(3.14); `Z_QNM` (3.15), `ωₙ ≈ πn/Z_QNM` (3.16). A veil is a square-root
  branch point of `h`, a stationary point of the transverse area `A = 1/z²` (3.18)–(3.22) pp. 16–17. A magnetic bounce, solved
  exactly with `q = h/z³` (3.24), has `d log A < 0` on the physical range (3.25) and a veil at `q = 0` (3.26), at `z_v^{(n)}` (3.27);
  Table 1 p. 19 compares (3.27) with veils found numerically. Footnote 2 p. 18: a magnetic bounce inverts `β_out = 1/β_in`;
  `q_in/q_out = ((u + 1)/(u − 1))²`. Electric bounces keep `q` constant: no veil (3.28).
- **Large overtones and overdamped modes.** The anti-Stokes lines end on a complex magnetic Reissner–Nordström singularity (3.29),
  potential (3.30), `ω_{n0} = (π/Z_QNM)(n − 1/4 + i log 3/(4π))` (3.31) from `1 − i√3 e^{2iωZ_QNM} = 0`, correction (3.32) with
  `Γ(1/6)`, `Γ(2/3)`, `Γ(5/6)`; `Z_QNM ≠ Z_R`. Overdamped modes `γ_j ≈ (π/Z_I)(j + 1/2)` from the product formula (3.33)–(3.37),
  `Z_I = −2 Im Z_cut` (3.38) p. 23; complex-time singularities (3.39)–(3.43).
- **Entanglement (§4).** The strip (4.1)–(4.6); complexified, `lim A'(ℓ)/L_y = 1/z_v²` (4.4), (4.9); entanglement folds
  (4.10)–(4.13), Fig. 8.
- **One-point functions (§5).** Grinberg–Maldacena (5.1); `αφW²` (5.2); `Δ = 3/2 − iμ`, `−μ² = m² + 9/4` (5.3); (5.4)–(5.7);
  the proper-length contour (5.8)–(5.13); exact Schwarzschild (5.14)–(5.17), (5.16); WKB (5.18)–(5.26); Kasner (5.27)–(5.29) with
  `k = (4/3)(1 − Σpᵢ²)² − 16 p_t p_x p_y`; the ideal bounce (5.30)–(5.36), the epochs before and after (5.33) p. 35, `W²` with a
  double zero at the wall (5.34); the inversion (5.38), "μ is a clock"; the ratio `R(u)` of the first two zeros (5.39), Fig. 11;
  four bounces of the numerical interior read back from zeros, Fig. 14.
- **What is derived, assumed, checked.** Derived: (2.14)–(2.17) (App. B), the bounce solution and veil positions (3.24)–(3.27), the
  no-inner-horizon argument (App. A), (3.31)–(3.32) by the method of the previous paper, (4.8)–(4.13), (5.16), (5.29), (D.1).
  Assumed: the anti-Stokes geometry found numerically (Fig. 5); an extra linearly spaced family (3.34) in (3.33). Checked
  numerically: Table 1 (veils), Fig. 6 and Table 2 (modes, `π/(T Z_I) ≈ 661.5` (C.1)), (3.38), Fig. 16, Figs. 10, 13–14. The
  authors' caveat (p. 30): one higher-derivative term only, not a controlled ABJM computation. Speculative by their own word (§6
  p. 40): the link to `ζ` and `L`-functions, through the principal series of `SO(3, 2)` and the automorphic forms of the billiard.

### (b) Where the paper and the tree touch

| paper (page) | the paper, in its symbols | the tree: name, `file:line`, statement | relation | the difference |
|---|---|---|---|---|
| (2.13) p. 9 | `(p_t, p_x, p_y) = (β² − 1, 2(1 − β), 2(1 + β))/(β² + 3)` | `RH.BilliardBound.hz_exponents`, `Vendor/Whole/Dec22/HartnollAdelic/VeiledBilliard.lean:147`: `β ≠ 1 → (β²−1)/(β²+3) = kasner ((1+β)/(1−β)) 0 ∧ 2(1−β)/(β²+3) = kasner ((1+β)/(1−β)) 1 ∧ 2(1+β)/(β²+3) = kasner ((1+β)/(1−β)) 2` | same statement | — |
| (2.13) p. 9 | `Σ pₐ = Σ pₐ² = 1` | `RH.BilliardBound.kasner_sum`, `:131`; `kasner_sum_sq`, `:139`: `∑ i, kasner u i ^ 2 = 1`; `RH.GravityLaw.Kasner.kasner_epoch_isVacuum`, `Vendor/Whole/Dec24/GravityLaw/Kasner/Epochs.lean:154`: `IsVacuum (kasnerMetric (kasner u)) future` | same statement | the tree also solves Einstein's vacuum equations for the metric |
| (2.15)–(2.17) pp. 9–10 | the domain `−1 < u < 1`, `u² + v² > 1`, Misner's ideal triangle | `RH.BilliardBound.hzTable`, `VeiledBilliard.lean:41`; `table_subset_hzTable`, `:44`: `table ⊆ hzTable`; `RH.GravityLaw.BianchiNine.bigTable`, `Vendor/Whole/Dec24/GravityLaw/BianchiNine/Walls.lean:129`: `{z \| 0 < z.re ∧ z.re < 1 ∧ z.re < z.re^2 + z.im^2}`; `table_of_bianchiNine`, `BianchiNine.lean:52` | same object, different statement | `hzTable` is `bigTable` under `w = 2z − 1` (not a Lean lemma). The tree derives `bigTable` from the curvature walls of vacuum Bianchi IX and folds it to `tile` by the relabellings of the axes; the paper gets it from Yang–Mills walls, two electric (`π_x`, `π_y`) and one magnetic (`w_x² w_y²`). The fold erases the electric/magnetic label |
| Fig. 3 p. 10; reflections | the three walls | `RH.BilliardBound.hz_walls`, `VeiledBilliard.lean:74`: for `ψ` invariant under `SL(2, ℤ)` and odd under `z ↦ −z̄`, `(re z = 1 → ψ z = 0) ∧ (re z = −1 → ψ z = 0) ∧ (‖z‖ = 1 → ψ z = 0)`; `hecke_wave_hz`, `:97` | ours adds to theirs | the paper has no waves on its domain until §6's remark |
| footnote 2 p. 18 | `β_out = 1/β_in`; `q_in/q_out = ((u + 1)/(u − 1))²` | `hz_exponents` with `RH.BilliardBound.kasner_neg_one_sub`, `VeiledBilliard.lean:182`: `kasner (-1-u) 0 = kasner u 1 ∧ kasner (-1-u) 1 = kasner u 0 ∧ kasner (-1-u) 2 = kasner u 2` | same statement, composed from two lemmas | `u(1/β) = −u(β) = −1 − (u − 1)`: the outgoing exponents are those of `u − 1` with the first two exchanged, the BKL step of `hz_bounce`. The composite is not a named theorem |
| (5.33) p. 35 | before `(−u, u(u+1), u+1)/(u²+u+1)`, after `(u, u(u−1), 1−u)/(u²−u+1)` | `RH.BilliardBound.hz_bounce`, `VeiledBilliard.lean:162`: the before-triple is `(kasner u 0, kasner u 2, kasner u 1)`, the after-triple `(kasner (u−1) 1, kasner (u−1) 2, kasner (u−1) 0)` | same statement | — |
| Table 1 p. 19 | `q_in/q_out` of bounces M2–M7 | `RH.BilliardBound.bkl`, `Vendor/Whole/Dec22/HartnollAdelic/CMEpochs.lean:43`: `if 2 ≤ u then u − 1 else (u − 1)⁻¹`; `RH.GravityLaw.GaussErgodic.epochs_eq`, `GaussErgodic/Eras.lean:43`: `epochs u = ⌊u⌋₊`; `era_eq`, `:66`: `era u = (Int.fract u)⁻¹`; `RH.BilliardBound.bkl_era`, `CMEpochs.lean:80` | ours predicts theirs (a numerical check) | from the ratios, `u_M2 = 1.47867`; the map gives `2.0891, 1.0891, 11.2199, 10.2199, …, 2.2199`: eras of 1, 2, 11 epochs, and in the 11-epoch era a magnetic bounce every other epoch, `10.21994, 8.21994, 6.21994, 4.21994, 2.21994`, Table 1's M3–M7 to the digits shown (computed 2026-12-28 from the table). M1 (ratio `54`, two digits) gives `1.315`, which does not land on M2 after the two electric bounces of Fig. 12; the paper flags M1 as the least accurate |
| §2.4 pp. 11–12 | symmetric interiors oscillate between `p_t = −1/3` and `p_t = 1` | `RH.BilliardBound.kasner_one`, `VeiledBilliard.lean:205`; `schwarzschild_j`, `:212`: `jLegendre (−1) = 1728`; `kasner_zero`, `:219`: `kasner 0 = (0, 1, 0)`, so by `kasner_neg_one_sub` `kasner (−1) = (1, 0, 0)`; `kasner_cubic`, `:191`, needs `u ≠ −1`; `RH.CMCorners.jLegendre`, `Vendor/Whole/Dec14/CMCorners/CMCorners.lean:364`: `256 (m² − m + 1)³/(m² (m − 1)²)` | same object, different statement | the two symmetric exponent triples are `u = 1` (`j = 1728`) and `u = −1` (`λ = 1`, the nodal curve, `j = ∞`): mass inflation oscillates between the `j = 1728` corner and the cusp of the `j`-line |
| §2.3 p. 11; §2.4 | trajectories into a cusp are exceptional; `B = 0` confines to `u = 0` | `RH.GravityLaw.BianchiNine.Flow.cusp_equal`, `BianchiNine/Cusp.lean:155`: `(∀ κ > 0, ∀ᶠ t in atBot, −(b 0 t + b 1 t) ≤ κ · −sumB b t) → ∃ t < t₀, gapE b v t = 0`; `equal_everywhere`, `:76`; `Flow.off_cusp`, `:343` | same object, different statement | vacuum Bianchi IX against Einstein–Yang–Mills Bianchi I: in the tree, entering a cusp forces two equal scale factors, and then they are equal for all time; in the paper equal scale factors keep bouncing (the Yang–Mills walls) and do not settle into the cusp |
| (5.3) p. 29; §6 p. 40 | `Δ = 3/2 − iμ`; principal series of `SO(3, 2)` | `RH.BilliardBound.hz_dimension`, `VeiledBilliard.lean:108`: `RH.SelbergHalf.lap 4 (3/2 − μ I) = 9/4 + μ²`; `hz_principal_series`, `:114`: `(lap 4 Δ).im = 0 → (9/4 < (lap 4 Δ).re ↔ Δ.re = 3/2 ∧ Δ.im ≠ 0)`; `RH.SelbergHalf.selberg_iff`, `Vendor/Whole/Dec18/TurokCmHartnollMp/SelbergHalf.lean:82` | same statement | — |
| (5.27)–(5.29) p. 34 | `W² = k/(ρ + iτ_s)⁴`, `k = (4/3)(1 − Σpᵢ²)² − 16 p_t p_x p_y`; `O(μ) ∝ k √(a_t a_x a_y)` | `kasner_cubic`, `VeiledBilliard.lean:191`: `u ≠ −1 → (X − kasner u 0)(X − kasner u 1)(X − kasner u 2) = X³ − X² + 256/jLegendre (−u)` | same object, different statement | in vacuum `k = −16 p_t p_x p_y = 4096/j(−u)` (the product of the roots is `−256/j`): the one-point amplitude of an epoch is proportional to `1/j(−u)`. Schwarzschild: `4096/1728 = 64/27`, which agrees with (5.24) and `a_t a_x a_y = 3/2`. `k = 0` exactly at the flat epochs `u ∈ {0, −1, ∞}`. Derived from the Lean statement, not in the Lean |
| (5.27) p. 34 | Kasner with `Σpⱼ = 1`, "`Σpᵢ² = 1` need not hold" | `RH.GravityLaw.Kasner.kasner_isVacuum_iff`, `Kasner/Epochs.lean:122`: `IsVacuum (kasnerMetric p) future ↔ p = 0 ∨ (∑ p = 1 ∧ ∑ p² = 1)` | ours is a special case of theirs | (5.29) is checked on EinSV1 `(−1/7, 4/7, 4/7)`, off the vacuum circle |
| §6 p. 41 | "semiclassical quantisation of BKL chaos leads to automorphic forms on the billiard; their `L`-functions have chaotic zeros on a critical axis" (speculative) | `RH.GravityLaw.DeWittWave.wdw_time`, `Vendor/Whole/Dec24/GravityLaw/DeWittWave.lean:345`: for a Hecke wave, `wdwWave ψ s₀ (betaVec s x y) = s^{−1/2} e^{−i Im s₀ log s} ψ(x + iy)`; `RH.GravityLaw.WaveBasis.exists_waveBasis`, `WaveBasis.lean:31`; `RH.GravityLaw.ClassicalLimit.waves_and_cycles`, `ClassicalLimit.lean:69`: Mayer's operator nuclear for `Re s > 1/2`, `detMinus · detPlus` is the product over hyperbolic classes for `Re s > 1`, and for every `HeckeWave ψ s lam`: `s.re = 1/2 ∧ s ≠ 1/2 ∧ detPlusC s = 0`; `RH.BilliardBound.bounce_strip`, `TouchStrip.lean:90` | the paper's speculation is a special case of ours, on the 4D table | the tree proves it for the `PGL(2, ℤ)` table: Wheeler–DeWitt states are Hecke waves, the transfer operator of the bounce map vanishes at each, and `ζ`'s zeros enter as `ρ/2` on `Re s = 1/4` (`bounce_strip`, with the proved RH). The paper's billiard is the six-fold cover, and its zeros (§5) are not these (see (c)) |
| §2.3 p. 10; §6 | the 11d billiard: octonionic domain in `ℍ⁹` | `RH.WallLattice.ae3_walls`, `AE3Walls.lean:166`: `pair = pairD 10 ∧ (∀ i j, pairD 3 (wall3 i) (wall3 j) = cartanAE3 i j) ∧ …` | same object, different statement | the tree has the ten-scale-factor wall pairing and AE₃ at three, not the domain in `ℍ⁹` |
| (3.38) p. 23; p. 24 | overdamped spacing from the veil cut, "analogous to the way such modes are produced by an inner horizon" | `RH.KerrComplexTime.tortoise_split`, `Vendor/Whole/Nov07/KerrComplexTime.lean:126`: `(r²+a²)/((r−r₋)(r−r₊)) = 1 + (1/(2κ₊))/(r − r₊) − (1/(2κ₋))/(r − r₋)` | same object, different statement | the tree's Kerr has the inner-horizon residue `−1/(2κ₋)` that a real-axis contour picks up; the paper's backgrounds have no inner horizon (A.7), and the veil cut supplies `Z_cut` in its place |

Nothing in the Lean is about veils, the complexified geometry, the electric/magnetic distinction, `Z_QNM`, overdamped modes,
complexified entanglement, the one-point function or `R(u)`. Searched: `rg --no-ignore -n -i 'veil|holographic banner|Zhiboedov'`
over `Vendor Theorems Definitions` (only the `HartnollAdelic` headers), and `quasinormal|ringdown|overtone` (nothing).

### (c) What the tree answers, and what the paper has that the tree lacks

**Answers.**
- *The map the paper names but does not use.* The paper speaks of epochs and eras (Fig. 2) but never writes the bounce map. With
  `bkl`, `era_eq` and `epochs_eq`, M2 alone predicts M3–M7, and the ratios say which bounces are magnetic: in an era in which `t` is
  one of the two oscillating axes every other bounce is a `g_tt` bounce; in an era in which `t` is the slow axis there is none, so no
  veil. (The alternation of axes inside an era is a reading of `hz_bounce` and `bkl_kasner`, one bounce at a time; it is not one Lean
  statement.)
- *The one-point amplitude reads `j`.* (5.29) with `k = 4096/j(−u)` (vacuum) says the Grinberg–Maldacena probe of an epoch is
  proportional to `1/j` of the epoch's Legendre curve, and vanishes at the cusps of the `j`-line, the flat epochs.
- *Mass inflation.* The two symmetric triples are `u = 1` and `u = −1`: the Schwarzschild corner and the degenerate (nodal) Legendre
  curve that `kasner_cubic` excludes.
- *§6's speculation, in part.* For the 4D table it is a theorem chain of the tree (row "§6 p. 41"). It also separates the two zero
  sets the paper juxtaposes: the principal-series line `Re Δ = 3/2` is `selberg_iff` at `D = 4`; the zeros of `O(μ)` come two per
  bounce from the double zero of `W²` at `σ = 0` (5.34), and if `μ` is a clock conjugate to proper time (5.38) the bounce scales
  accumulate doubly exponentially, so their count up to `μ` grows like `log log μ` (an inference, `READING_VEILED.md`), against Weyl's
  law `T²/24` for the table's waves (`RH.GravityLaw.WeylLaw.table_weyl_law`, `Vendor/Whole/Dec24/GravityLaw/WeylLaw/OnTable.lean:33`).
  The analogy fails on counting.

**The paper has, the tree lacks.** The Einstein–Yang–Mills equations (A.1)–(A.5) and their conservation laws (A.6)–(A.7), the
no-inner-horizon theorem, the Lifshitz instability (A.10)–(A.11); the reduced Hamiltonian and canonical map (App. B); the exact
magnetic bounce in `q` and the veil positions; the complex magnetic singularity (3.29)–(3.32); the product-formula argument for
the overdamped family; the complexified Ryu–Takayanagi surfaces; the one-point integral and its zeros. On the tree's side the
missing link to this paper is the wall label: the tree's fold by relabellings (`table_of_bianchiNine`) makes the three walls one, so
"magnetic bounce" has no Lean name.

### (d) What is going on

The paper builds Misner's mixmaster inside an M-theory black hole; the tree derives the same ideal triangle from vacuum Bianchi IX
and its epochs and bounce are the tree's `kasner` and `hz_bounce`, so the two meet on one object, the BKL map on `u`. Two
structures ride on it. The dynamics of `u` — eras, the Gauss map, its invariant measure — is proved in the tree. The `S₃` label,
which axis is the boundary time, the paper needs (only `g_tt` bounces make veils) and the tree folds away. Restoring the label by
hand, Table 1 is one era of eleven epochs with a magnetic bounce every other epoch, predicted from M2. The probes then read
arithmetic of the epoch: the one-point amplitude of a vacuum epoch is `4096/j(−u)`, Legendre's `j` again, and mass inflation
oscillates between `j = 1728` and the cusp `j = ∞`. The paper's closing speculation — automorphic forms, `L`-function zeros, the
principal series — is on the 4D table the tree's chain: Wheeler–DeWitt states are Hecke waves, the bounce map's transfer
determinant vanishes at each, `ζ` enters at `ρ/2`, and `Δ = 3/2 − iμ` is the `D = 4` Selberg line. The one-point zeros are a
different object, two per bounce and doubly exponentially spaced. The veils, overdamped modes and complexified entanglement, the
paper's own results, have no counterpart in the tree.

### Earlier claims that do not hold as written
- `READING_VEILED.md`, row (2.15)–(2.17): "the kinetic term is Hartnoll–Yang's (`RH.SelbergHalf.lap 2`)". `lap 2 s = s(1 − s)` is the
  eigenvalue, not the kinetic term `v²(π_u² + π_v²)`; the kinetic term is the hyperbolic Laplacian (`RH.Paths.Scattering.hypLap`) /
  the DeWitt form in polar coordinates (`RH.GravityLaw.DeWittWave`, `Polar.lean`, `polar_form`).
- Same row: "its area is `π`, six copies of the table". True (`QuantumWalls.lean`: the `L²` mass over `bigTable` is six times that
  over `tile`), but the Lean never identifies `hzTable` with `bigTable`; `VeiledBilliard.lean` proves only `table ⊆ hzTable`.
- `BKL_ARITHMETIC.md`, "Not held: Mayer's theorem in Lean": out of date. `RH.GravityLaw.ClassicalLimit.waves_and_cycles` proves
  nuclearity, the product of the determinants as the Selberg product over hyperbolic classes, and that every odd Hecke wave is a
  zero of `det(1 + L_s)`. The other half (even waves and `ρ/2` as zeros of `det(1 − L_s)`) was not found: no `detMinus` theorem
  states it (`determinants_not_entire` gives its pole at `s = 1/2`).
- `BKL_ARITHMETIC.md`, "`WeakBSD` in the tree: not held … OpenAI's proof is not ported": out of date;
  `RH.DensityFunctional.weakBSD_rat`, `Vendor/Whole/Dec24/DensityFunctional/WeakBSDProof.lean:44`.
