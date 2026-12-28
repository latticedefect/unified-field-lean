# hartnoll2026hearsingularity — "Can one hear the shape of a black hole singularity?" (Hartnoll, Zhiboedov, 2026-09-07)

PDF: `hartnoll2026hearsingularity.pdf` (45 pages), arXiv:2609.07514v1 [hep-th], CERN-TH-2026-217, fetched from
`https://arxiv.org/pdf/2609.07514` on 2026-11-08 at Tom's request ("read https://arxiv.org/pdf/2609.07514"); the bib entry is
from the title page. Read 2026-11-08: pp. 1–27 (abstract, §§1–5, acknowledgements) and appendices A–C in full; appendices
D–F (numerical method, first- and second-order monodromy integrals) skimmed. Nothing here is verified; the paper's claims are its
own.

## What it claims
Large-overtone quasinormal frequencies ωₙ of planar asymptotically AdS black holes whose interior ends in a Kasner
epoch encode the near-singularity Kasner exponents. Method: the monodromy (anti-Stokes line) WKB of Cardoso–Natário–Schiappa,
with a first-order correction from the subleading near-singularity potential.
- Leading order (3.8), p. 11: ωₙ ≈ (π/Z₊)(n + (ν−1)/2 + i log 2/(2π)), from the quantisation condition
  1 + 2e^{i(2ωZ₊ − πν)} = 0 (3.7). Z± = P∫₀^∞ dr/h ± i/(4T) (2.15), p. 9: the complex boundary time for a null ray to reach
  the singularity; its imaginary part is a quarter of the thermal circle.
- Main result (1.2)–(1.4), p. 4, derived as (3.16), p. 13: ∂ωₙ/∂k²|₀ = d(α)/n^α + O(1/n), α = 2(1 − pᵢ)/(1 − pₜ), with d(α)
  an explicit ratio of Γ-functions times Z₊, f₀, h₀. Schwarzschild-AdS₄ (pₜ = −1/3) gives α = 1/2. General Kasner (3.28), p. 18,
  needs pₜ + Σpᵢ = 1 and every exponent < 1; either sign of pₜ.
- Checks: Table 1 (p. 15) and Fig. 4 (p. 16), four backgrounds (Schwarzschild-AdS₄, a numerical Einstein–scalar solution, two
  exact solutions); the relative error of d(α) decreases with n.
- One Kasner transition (§§4.1–4.2): a 5D Einstein–Maxwell–dilaton black hole at small charge Q; the effective exponent moves
  from 2/3 to 10/11 across n ~ N_Q = |Z₊|(1 + Q)^{4/5}/(π Q^{3/2}) (Table 2 p. 19, Fig. 5 p. 21, endpoint corrections (4.11) p. 22).
- BKL (§4.3, heuristic, homogeneous only, assumes Z₊ finite): epoch m is heard near n₍ₘ₎ ~ |Z₊|/(π x₍ₘ₎) (4.20), p. 24, with
  log log n₍ₘ₎ ~ m/log m (4.22), p. 25: doubly exponentially large mode numbers.
- Stated assumptions: the anti-Stokes topology of Schwarzschild-AdS and no singularity of 1/h between that line and the real
  axis (§3.1, checked numerically, not proved); formulas derived for 0 < α < 1 continued analytically beyond.
- Appendix B: the thermal product formula of Dodelson–Iossa–Karlsson–Zhiboedov, ∂_ω log G₁₂ = −Σₙ 2ω/(ω² − ωₙ²) + (ωₙ ↔ ωₙ*),
  recovers the large-E two-sided correlator with its non-analytic correction (B.9).
- Acknowledgements, p. 27: the numerical code was written by OpenAI's ChatGPT and Codex agents.

## Bearing on this repository (an assessment, not a result)
Nothing here is importable and nothing bears on the live path: the paper has no positivity statement, no ζ, no primes and no
Weil form, so it supplies nothing toward `RH.Stitch.TransferStep.widen_core`. Points of contact, as readings only:
- The product formula (App. B) has the shape of the Hadamard product for ξ′/ξ, but the asymptotic mode spacing is constant
  (π/Z₊) while the zeros of ζ have density log t/(2π); the asymptotics do not transfer.
- Im Z₊ = 1/(4T) is a quarter thermal circle, the object of `kerr_complex_time`'s thermal circles (`rotation_periodic`). The
  paper's backgrounds are static with one horizon (no inner horizon, no κ₋), so nothing about the two fixed points or the sheet
  swap; §5 (p. 25) notes that scalar deformations typically remove Cauchy horizons, which bears on the reading that passes
  through the inner horizon.
- §5 (p. 25) names the 4D billiard as half the fundamental domain of SL(2, ℤ) with bounces controlled by the Gauss map, as an
  open question only; nothing is computed, so nothing new for `BKModular`.
- Formalisable pieces are algebra only (the roots of (3.7), the Kasner identity P(2 − 2pₜ − P) = (1 − pₜ)² when pₜ + P = 1,
  the trigonometric identity of App. E); none serves a hypothesis on any route.

Cited at: not cited in `LIVE_PROOF.md` or `dag/nodes.yaml`.

## Read in full against the tree, 2026-12-28

**How read.** The whole PDF through `pdftotext -layout`, pp. 1–45: §§1–5, the acknowledgements, Appendices A–F in full (D: the
Frobenius series at boundary and horizon, the Wronskian at the midpoint (D.5), Newton with `j_max = 240 + 10n` and tolerance
`10⁻⁷⁰`, the overlapping-series mesh for EinS with Tables 3–4; E: the Hankel continuations (E.1)–(E.2), the integrals (E.4)–(E.5),
the identities (E.6)–(E.7) and (E.8); F: the second-order monodromy (F.1)–(F.16), `C_{4/3,2/3} ≈ 16.324 ≈ 3√3π`,
`C_{32/11,10/11} ≈ 35.376 + 10.387i`, the continuation by cutoff subtraction). Figures were read through their captions only. Of the
references, [49]–[56] were read for what the text cites them for. The Lean names below were each found by `rg` and the statement
read in the file; statements are quoted from the source with Finset, coercion and `Matrix` notation compacted.

### (a) What the paper does

- **Setting.** Planar AdS_{d+2} black holes whose interior ends in a Kasner epoch (1.1), (2.3); a probe scalar in Schrödinger form
  (2.6)–(2.7) p. 7, `h = e^{−χ/2} f`, `h² = −g_tt/g_rr`; near the singularity `h_K = −h₀ r³`,
  `V_K = −h₀² r⁴ (1 + k²/(f₀ r^{2α}))` (2.9) p. 7. The optical distance `Z± = P∫₀^∞ dr/h ± i/(4T)` (2.15) p. 9, and
  `G₁₂(−iE) ≈ e^{−2E Re Z₊}` (2.16).
- **Derived (WKB, under stated assumptions).** The quantisation `1 + 2e^{i(2ωZ₊ − πν)} = 0` (3.7) p. 11 and `ω₀ₙ` (3.8); the first-order
  monodromy shift (3.12)–(3.14) pp. 12–13, hence (3.15) and the dispersion `∂ωₙ/∂k²|₀ = d(α)/n^α` (3.16) p. 13 = (1.2)–(1.4) p. 4,
  `α = 2(1 − pᵢ)/(1 − p_t)`. Done for `0 < α < 1` and continued analytically; resonances at integer α (p. 14: `α = 2j + 1`
  logarithmic, `α = 2j` dispersion vanishes, `α = 0` the BTZ / `pᵢ = 1` case). General Kasner (3.23)–(3.28) pp. 17–18 under
  `p_t + P = 1` (3.25) and all exponents `< 1`, either sign of `p_t` (3.29). The second-order computation (App. F) gives the
  endpoint corrections (4.11).
- **Assumed, not proved.** The anti-Stokes topology of Schwarzschild-AdS and no singularity of `1/h` between line A and the real
  axis (pp. 10–11); for §4.3 also `Z₊` finite (footnote 1, p. 22).
- **Checked numerically.** Fig. 4 with Table 1 p. 15 (four backgrounds; the relative error (3.22) decreases); Fig. 5 with Table 2
  p. 19 (the 5D Einstein–Maxwell–dilaton transition `α: 2/3 → 10/11`, collapsed in `ξₙ = |Nₙ|/N_Q` (4.5)–(4.6)); (4.11) against it.
- **Heuristic.** §4.3: (4.13) `log log(1/√γ) = 2T`, quoted from Blacker–Hartnoll [50]; `T(m) ∼ m/log m` (footnote 2: eras of `k`
  epochs with `P(k) ∼ 1/k²`, cutoff `k_max ∼ N`, `N log N` epochs after `N` eras); (4.14)–(4.16); the band condition (4.18), the
  equation (4.19), the transitions `n(m) ∼ |Z₊|/(π x(m))` (4.20), the partial optical distances `Z₊(m)` (p. 24), the sequence (4.21),
  and `log log n(m) ∼ m/log m` (4.22) p. 25.
- **Open (§5, pp. 25–26).** How the modular symmetries of the billiard (half the `SL(2, ℤ)` domain, bounces "controlled by the
  Gauss map" [55, 56]; the 10/11d billiards [57–60]) show in the quasinormal modes; inhomogeneous sources (`n^{−α(x)}`); finite
  `N` (`n|_Pl ∼ N`).

### (b) Where the paper and the tree touch

| paper (page) | the paper, in its symbols | the tree: name, `file:line`, statement | relation | the difference |
|---|---|---|---|---|
| (1.1), (3.25) pp. 3, 17 | Kasner metric with `p_t + Σpᵢ = 1` | `RH.GravityLaw.Kasner.kasner_isVacuum_iff`, `Vendor/Whole/Dec24/GravityLaw/Kasner/Epochs.lean:122`: `IsVacuum (kasnerMetric p) future ↔ p = 0 ∨ (∑ i, p i = 1 ∧ ∑ i, p i ^ 2 = 1)`; `RH.BilliardBound.kasner_sum`, `Vendor/Whole/Dec22/HartnollAdelic/VeiledBilliard.lean:131`: `∑ i, kasner u i = 1` | ours is a special case of theirs | they need only `Σp = 1`; the vacuum circle adds `Σp² = 1`. Table 1's EinS, EinSV1 `(−1/7, 4/7, 4/7)` (`Σp² = 33/49`) and EinSV2 `(1/5, 2/5, 2/5)` (`Σp² = 9/25`) are off it; only Schw is on it |
| p. 3; Table 1 row Schw p. 15 | Schwarzschild-AdS₄: `p_t = −1/3`, `p₁ = p₂ = 2/3`, `α = 1/2` | `RH.BilliardBound.kasner_one`, `VeiledBilliard.lean:205`: `kasner 1 0 = -1/3 ∧ kasner 1 1 = 2/3 ∧ kasner 1 2 = 2/3`; `schwarzschild_j`, `:212`: `RH.CMCorners.jLegendre (-1 : ℝ) = 1728 ∧ ∀ X, (X + 1/3)(X − 2/3)(X − 2/3) = X³ − X² + 256/1728` | same statement | the tree adds that this epoch is the `j = 1728` corner |
| (1.3), (2.9), (3.28) pp. 4, 7, 18 | `α = 2(1 − pᵢ)/(1 − p_t)` | `RH.BilliardBound.kasner`, `VeiledBilliard.lean:125`: `![-u/(1+u+u^2), (1+u)/(1+u+u^2), u*(1+u)/(1+u+u^2)]` | same object, different statement | α is not in the Lean. With `t` the contracting axis (`kasner u 0`): `1 − p_t = (1+u)²/(1+u+u²)`, `α_x = 2u²/(1+u)²`, `α_y = 2/(1+u)²`, so `u = √(α_x/α_y)`; `u = 1` gives the paper's `α = 1/2`. One line of algebra from the definition |
| (4.21) p. 24 | the sequence of exponents `α(m)` | `RH.BilliardBound.kasner_cubic`, `VeiledBilliard.lean:191`: `u ≠ -1 → (X − kasner u 0)(X − kasner u 1)(X − kasner u 2) = X³ − X² + 256 / jLegendre (−u)` | same object, different statement | each band of overtones hears one `u`, and `u` fixes the epoch's Legendre curve `y² = x(x − 1)(x + u)`. A reading, not a Lean theorem |
| p. 14, `α = 0` | resonant case `pᵢ = 1` (BTZ-like, no bouncing geodesic) | `RH.GravityLaw.Kasner.bkl_one`, `Kasner/Epochs.lean:312`: `bkl 1 = 0 ∧ kasner (bkl 1) = ![0, 1, 0]` | same object, different statement | the BKL successor of the Schwarzschild epoch is the flat epoch `(0, 1, 0)`, where `α = 0` along the axis with `p = 1`: the case the paper sets aside |
| (4.12) p. 23; §5 p. 25 | the epoch sequence; "sequential bounces are controlled by the Gauss map [55, 56]" (cited) | `RH.GravityLaw.GaussErgodic.returnMap_conjugate`, `Vendor/Whole/Dec24/GravityLaw/GaussErgodic/Return.lean:532`: `BijOn returnMap goodSec goodSec ∧ BijOn bklTwo goodEp goodEp ∧ BijOn secC goodSec goodEp ∧ ∀ z ∈ goodSec, secC (returnMap z) = bklTwo (secC z)`; `returnMap_bkl`, `:544`; `RH.BilliardBound.bkl_era_gauss`, `GaussMeasure.lean:350`: `Int.fract (bkl^[⌊u⌋₊] u) = gaussMap (Int.fract u)` | the paper's statement is a special case of ours | the paper cites it; the tree derives it from the billiard law on the table (`billiard_ergodic`) |
| §5 p. 25 | "the billiard is half the fundamental domain of `SL(2, ℤ)` [49]" | `RH.BilliardBound.table`, `Vendor/Whole/Dec21/BilliardBound/Table.lean:26`: `{p \| 0 < p.1 ∧ p.1 < 1/2 ∧ 0 < p.2 ∧ 1 < p.1^2 + p.2^2}`; `RH.GravityLaw.BianchiNine.table_of_bianchiNine`, `BianchiNine.lean:52` (the potential tends to `0` on `bigTable` and to `+∞` beyond its walls; walls, reflections and relabellings give `W` with fundamental domain `tile`); `RH.GravityLaw.GaussErgodic.billiard_ergodic`, `GaussErgodic.lean:69` | ours derives their citation | the tree gets the table from vacuum Bianchi IX and proves the flow ergodic with Liouville mass `π²/3` |
| footnote 2 p. 23 | eras of `k` epochs, `P(k) ∼ 1/k²` | `RH.GravityLaw.GaussErgodic.epochs_eq`, `GaussErgodic/Eras.lean:43`: `1 ≤ u → epochs u = ⌊u⌋₊`; `era_eq`, `:66`: `1 < u → Irrational u → era u = (Int.fract u)⁻¹`; `era_frequency`, `:159`: `∀ᵐ u, 1 < u → ∀ k ≥ 1, Tendsto (#{j < n \| epochs (era^[j] u) = k}/n) atTop (𝓝 (Real.logb 2 (1 + 1/(k(k+2)))))`; `era_law_rate`, `:199` | theirs is the tail of ours | an exact a.e. law; its tail `Σ_{k≥K} = log₂(1 + 1/K)`, so `P(k) ∼ 1/(k² ln 2)` |
| (4.13)–(4.14) p. 23 | `T(m) ∼ m/log m`, `log log(1/τ(m)) ∼ m/log m` | `RH.GravityLaw.GaussErgodic.levy_orbit`, `GaussErgodic/Levy.lean:34`: `∀ᵐ x ∂gaussMeasure, Tendsto ((1/n) ∑_{k<n} −2 log (gaussMap^[k] x)) atTop (𝓝 (π²/(6 log 2)))`; `RH.BilliardBound.levy_mean`, `LevyDilation.lean:179`; `crossTime`, `Return.lean:296`: `log (p²(1 − a)/(b − 1))/2`; `cross`, `:300` (until `crossTime` the path is off the wall, then on it with pair `bklTwo (a, b)`) | same object, different statement | the tree has the a.e. stretch per era and the exact billiard time of one epoch; it does not state the a.e. billiard time per era (Abramov's formula), which joins them |
| (4.20)–(4.22) pp. 24–25 | doubly exponential `n(m)` | `levy_denominators`, `Levy.lean:140`: `∀ᵐ x ∂gaussMeasure, Tendsto ((1/n) log (GenContFract.of x).dens n) atTop (𝓝 (π²/(12 log 2)))`; `RH.CollatzTable.convergent_era`, `Vendor/Whole/Dec28/CollatzTable/CollatzTable.lean:81`: `u.convergent (n + 1) = epochs u + ((era u).convergent n)⁻¹` | same object, different statement | the tree counts in eras (continued-fraction digits), the paper in epochs |
| §5 p. 25 | 10/11d billiards, "exotic modular symmetries" | `RH.WallLattice.ae3_walls`, `Vendor/Whole/Dec22/HartnollAdelic/AE3Walls.lean:166`: `pair = pairD 10 ∧ (∀ i j, pairD 3 (wall3 i) (wall3 j) = cartanAE3 i j) ∧` the three wall reflections act as `x ↦ −x`, `x ↦ 1 − x`, `z ↦ z/\|z\|²` | same object, different statement | the tree has the ten-scale-factor pairing and AE₃ at three; nothing about modes |
| (2.15) p. 9 | `Im Z± = ±1/(4T)`, a quarter of the thermal circle | `RH.KerrComplexTime.tortoise_split`, `Vendor/Whole/Nov07/KerrComplexTime.lean:126`: `(r² + a²)/((r − r₋)(r − r₊)) = 1 + (1/(2κ₊))/(r − r₊) − (1/(2κ₋))/(r − r₋)`; `rotation_periodic`, `:171`: `exp(Iκ(τ + 2π/κ)) = exp(Iκτ)` | same object, different statement | the same mechanism (half the residue at a simple horizon zero, `iπ/(2κ₊) = i/(4T₊)`) on Kerr; the tree states the residue and the period, not `Im Z` |
| App. B (B.2) p. 28 | `∂_ω log G₁₂ = −Σ 2ω/(ω² − ωₙ²) + (ωₙ ↔ ωₙ*)` | `RH.GravityLaw.ClassicalLimit.waves_and_cycles`, `Vendor/Whole/Dec24/GravityLaw/ClassicalLimit.lean:69`: for `1 < Re s`, `HasProd (fun p : HypClass × ℕ => 1 − exp(−((s + p.2) · classLen p.1))) (detMinus s * detPlus s)`, and `detPlusC s = 0` for every `HeckeWave ψ s lam` | analogy only | both are spectral products; theirs runs over quasinormal modes of constant spacing `π/Z₊`, ours over closed geodesics, with zeros at the waves (counted by `T²/24`, `table_weyl_law`) |
| (3.24)–(3.25) p. 17 | `P(2 − 2p_t − P) = (1 − p_t)²` | — | — | algebra, not in the Lean |

No quasinormal mode, WKB, anti-Stokes, monodromy-of-ODE or optical-depth statement is in the Lean: `rg --no-ignore -il
'quasinormal|quasi-normal|QNM|ringdown|overtone'` over `Vendor Theorems Definitions` returns nothing; the `monodromy` hits are
algebraic-geometric (`ToricMonodromyPart`, `HahnSeries_Monodromy`).

### (c) What the tree answers, and what the paper has that the tree lacks

**Answers.**
- *How the modular structure shows in the modes (§5's question).* In a vacuum 4D epoch with `t` the contracting axis the two
  directional exponents give `u = √(α_x/α_y)`. Along the BKL sequence (4.21) `u` moves by `bkl` (`returnMap_bkl`, `bkl_kasner`); the
  eras are Gauss iterates (`era_iterate`, `fract_era_iterate`) and their lengths are the continued-fraction digits of `u`
  (`convergent_era`). So, on the paper's own band picture, the overtone bands read the continued fraction of the initial Kasner
  parameter, one digit per era; the symmetry acting is `PGL(2, ℤ)` on `u`. (Lean for the dynamics; the reading of α is algebra.)
- *How long an era is in billiard time.* From `crossTime` and `bklTwo` (both in the Lean) the times of the `k` epochs of an era
  starting at the pair `(a, b)`, `b = k + x`, telescope to `E = ½ log(b(k − a)/((b − k)(−a))) = ½ log((k + x)/x) + ½ log((k + |a|)/|a|)`,
  about `log k` for long eras: `k` epochs in time `log k`, the "long incursions into the cusp" of footnote 2, now an identity
  (mine, from the Lean definitions; not a Lean theorem).
- *The constant in (4.22).* The paper's `P(k) ∼ 1/k²` is `era_frequency`'s tail. Two steps outside the Lean would finish it:
  Abramov's formula (mean billiard time per era = the Gauss map's Lyapunov exponent `π²/(6 log 2)`, `levy_mean`, over the flow's
  exponent 1), and Khinchin's weak law (`Σ_{j<N} k_j ∼ N log N/log 2` in probability). With the paper's (4.13) they give
  `log log n ≈ (π²/(3 log 2)) N` after `N` eras, and `log log n(m) ≈ (π²/3) m/log m` after `m` epochs, in probability: the paper's
  `∼` with its constant. This is an inference, not proved here.
- *Footnote 1's worry (`p_t → 1`, α large).* In a long era the epoch tends to `(0, 0, 1)` (`RH.GravityLaw.Kasner.tendsto_kasner_atTop`,
  `Kasner/Epochs.lean:204`: `Tendsto kasner atTop (𝓝 ![0, 0, 1])`). If the boundary time is the slow axis (`kasner u 2`),
  `1 − p_t = 1/(1 + u + u²)` and α along the other axes is `2(1 + u)²` and `2u²`. Eras with at least `K` epochs have a.e.
  frequency `log₂(1 + 1/K)` (`era_frequency`, summed), so the paper's difficulty recurs with positive frequency along almost every
  history.

**The paper has, the tree lacks.** The WKB matching, the monodromy of Hankel functions, `Z₊` and `Im Z₊ = 1/(4T)` for planar AdS,
`d(α)` with its Γ-functions, the integrals (E.4)–(E.5), `C ≈ 3√3π`, the thermal product formula and (B.9); Abramov's formula and
Khinchin's law; and the axis bookkeeping (which of `t, x, y` carries which exponent along `bkl`) as one statement — the tree has it
one bounce at a time (`hz_bounce`, `bkl_kasner`).

### (d) What is going on

The paper's one new observable, the exponent `α = 2(1 − pᵢ)/(1 − p_t)`, is a coordinate on the Kasner circle. On the vacuum
circle the tree parametrises that circle by BKL's `u` (`kasner`), and `α_x/α_y = u²`, so to hear the singularity is to hear `u`,
and through `kasner_cubic` the epoch's Legendre curve: Schwarzschild is `u = 1`, `j = 1728`, `α = 1/2`, and its BKL successor is the
flat epoch where `α = 0`, the case the paper sets aside. For many epochs the paper conjectures bands of overtones and their doubly
exponential growth from a heuristic; the tree proves the map behind the bands — the billiard's return map is `bkl`, its eras are
Gauss iterates with the Gauss–Kuzmin law, and the stretch per era is Lévy's constant along almost every history — and its exact
crossing time shows a `k`-epoch era costs `log k` of billiard time. The paper's question how modular symmetry appears in the modes
then has an answer on its own band picture: the bands spell the continued fraction of `u`. What the tree does not have is the bridge
itself: no wave equation on the black hole, no quasinormal mode, no optical depth, and no Abramov identity turning Lévy's constant
into billiard time.

### Earlier claims in this note that do not hold as written
- "`kerr_complex_time`'s thermal circles (`rotation_periodic`)": there is no declaration `kerr_complex_time`; the file is
  `Vendor/Whole/Nov07/KerrComplexTime.lean`, namespace `RH.KerrComplexTime`. `rotation_periodic` is the period `2π/κ` of
  `e^{iκτ}`; the paper's quarter circle corresponds to the residue `1/(2κ₊)` of `tortoise_split`. Same mechanism, not the same
  statement.
- "§5 names the Gauss map as an open question only; … nothing new for `BKModular`": the paper cites the Gauss-map control of the
  bounces as known, and the tree now proves it for the table (`returnMap_conjugate`, `bkl_era_gauss`, `era_frequency`). The
  billiard is not in `RH.BerryKeating.Modular` (`Definitions/Def_RH_BerryKeating_Modular.lean`: the dilation on the imaginary
  axis and `S`), but in `RH.GravityLaw.GaussErgodic`.
