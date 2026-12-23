# Hartnoll–Yang, *Adelic sigma models and L-functions* (arXiv:2612.30019v1), every numbered equation against the record

Tom, 2026-12-22: "can we look at the turok work and the newer work in the dag and see if there are more stiches or hartnolds
work". The arXiv listing for Hartnoll (search by author, newest first) shows two papers after the record's last Hartnoll
reading: this one (18 Dec 2026, CC BY 4.0, 57 pages, 213 numbered equations) and Hartnoll–Zhiboedov 2611.41791
(`READING_VEILED.md`). Neither number occurred anywhere in the repository before this file (`grep -rE '2612\.30019|2611\.41791'`).

**How read.**
- The whole paper, read by me from the PDF's text (`pdftotext`, 57 pages): §§1–7, Appendices A–E, every numbered equation
  (1)–(213). Not read: the figures (images) and the reference list past [14].
- The LaTeX of eqs. 1–189 in the tables was first pulled from arXiv's HTML by a fetch agent; I checked each against the
  PDF text on reading. Eqs. 190–213 are from my reading.
- No equation of the agent's list was wrong. The additions from my reading are below the tables ("Read in full: what the
  first pass did not have").
- The PDF is `literature/papers/hartnoll2026adelicsigma.pdf` (added 2026-12-23). It was read again in full that day from the arXiv
  LaTeX source, with Figs. 10, 12 and 14; see "Second reading" at the end.
- "—" means: not used in the record. Lean names were read off the tree on 2026-12-22.

## What the paper does

- **The objects.** The Hurwitz order `O` and its theta series `Θ`. The harmonic theta series `Θ_f`, weighted by Wigner `D`
  functions on `S³`, which are the newforms of `Γ₀(2)` (Jacquet–Langlands).
- **The tree.** The Hecke operator `T_p` as hopping on the `(p + 1)`-regular Bruhat–Tits tree. The local factor
  `L^{(p)}(s + ℓ/2)` is the tree's Green's function `p^s/(E(s) − T_p)` at `E(s) = p^s + p^{1−s}`.
- **The forest.** The forest `S² × ∏_p PGL(2, ℚ_p)/PGL(2, ℤ_p)`, with the rational quaternions `G(ℚ)` gauged diagonally.
  The `p + 1` Hurwitz primes of norm `p` are the hops; a unit quaternion rotates the spin on `S²` (Lubotzky–Phillips–Sarnak).
- **The partition function.** Gauging leaves one rotor (`X'_phys = S²/A₄`, eq. 101). The partition function at fixed spin
  `ℓ/2` is `∑_i L_{ℓi}(s + ℓ/2)^M` (eq. 129).
- **The `GL(1)` model** (§6) gives Gaussian-weighted moments of `ζ` (eq. 158).
- **Open (§7).** An adelic sigma model for Maaß forms (forthcoming), and an **octavian** version, "a stepping stone towards
  ... manifest octavian symmetries". Also completed `L`-functions from a better Archimedean propagator, and Dirichlet twists.

## Equations

### §1 (eqs. 1–8)

| Eq. | Content | Record |
|---|---|---|
| (1) | `ζ(s) = ∏(1 − p^{−s})⁻¹ = Tr e^{−s∑ log p N_p}`, the primon gas | `RH.FabricEntropy` §3 (`gas_frobenius`); `RH.PrimonAverage` |
| (2) | modular form → `L`-function by Mellin | `RH.HalfLineFE` (Mathlib's `ModularForm.Λ`) |
| (3) | Euler product of a weight `ℓ + 2` form on `Γ₀(2)`, ramified at 2 | `RH.HeckeTau.DeltaEuler` (`hasProd_LDelta_holes`) at level 1 |
| (4) | `λ_p = a_p/p^{ℓ/2} ∈ [−2√p, 2√p]` (Deligne) | `RH.HeckeHoles.tempered_overExtremal`: the over-extremal hole |
| (5) | `p^s/(E(s) − T_p) = L^{(p)}(s + ℓ/2)`, `E(s) = p^s + p^{1−s}` | the record's Hecke pair `p^ρ + p^{1−ρ}` (`RH.GeneralSeat.Seat`, `RH.LightCone.re_half_iff_confined`, `RH.ProofStitch.kerrPicture_openai`); `RH.HorizonFreeEnergy.hasDerivAt_offShell` (slope of the off-shell free energy = Hecke factor) |
| (6), (7) | the gauged partition function; `Z_M(s, ℓ) = ∑_i L_{ℓi}(s + ℓ/2)^M` | — (see eq. 128) |
| (8) | `z_M = (1/2π)∫ e^{−Mτv²} |ζ(s + iv)|^{2M} dv` | — |

### §2: the Hurwitz order (eqs. 9–20)

| Eq. | Content | Record |
|---|---|---|
| (9)–(15) | quaternions, `Φ : ℍ → M₂(ℂ)`, norm, unit quaternions in `SU(2)` | Mathlib's `Quaternion`; `RH.CayleyDickson.quat_assoc` |
| (16) | the Hurwitz order, 24 units, the `F₄` root lattice | `RH.DLadder.Four.Hur` (`Vendor/Nov02/DLadderFour.lean`); `DesertOctavian.V172.IsHurwitz`; `RH.CdBalance.hurwitzOrder`, `isMaximalOrder_hurwitzOrder`; `RH.QuaternionRung.hurwitz`; `RH.LadderSeam.ladder_census` (24 units on the Hurwitz rung) |
| (17) | `q` irreducible ⇔ `N(q)` prime | — as a statement; `RH.DLadder.Four.cover` (`p ∣ N x ⇒ x = y g`, `N g = p`) |
| Thm 2.1 | `p + 1` Hurwitz primes of norm `p`, `p` odd, up to units | **`RH.DLadder.Four.card_S_prime'`**: `#S(p) = 24(p + 1)` for odd `p`, hypothesis-free, by `ℌ → ℍ[𝔽_p] ≅ M₂(𝔽_p)` and `ℙ¹(𝔽_p)`, as the paper proves it (App. A) |
| (18)–(20) | factorisation over Hurwitz primes, unique up to unit migration | `RH.DLadder.Four.bezout`, `exists_divide` (Euclid), `card_mul` (`#S(n)#S(m) = 24#S(mn)`, coprime) |

### §3: quaternionic modular forms (eqs. 21–51)

| Eq. | Content | Record |
|---|---|---|
| (21) | `Γ₀(2)` | — (the record's forms are level 1, `RH.HeckeDimension.LevelOne`) |
| (22)–(26) | `Θ(z) = ∑_{q∈O} e^{2πizN(q)} = θ₃(2z)⁴ + θ₂(2z)⁴ = 1 + 24(Q + Q² + 4Q³ + …)`; Poisson with `O^∨ = O(1 + i)` (the `D₄` lattice) | coefficients: **`RH.DLadder.Four.jacobi_four_squares_vendored`** (Lipschitz `ℤ⁴`) and `card_S`; quick test `scratch/hurwitz_harmonic.out` reproduces `r_O(n)/24 = 1, 1, 4, 1, 6, 4, 8, 1, 13, 6, 12, 4` |
| (27), (28) | `T_p`, weight 2; `T_pΘ = (p + 1)Θ` | **`RH.DLadder.Four.count_rec`**: `#S(pm) + p·#(S(pm) ∩ pℌ) = (p + 1)#S(m)`, which is App. B's eqs. 168–171 |
| (29)–(34) | harmonic weights `f(q) = N(q)^{ℓ/2} D^{ℓ/2}_{m_L m_R}(q̂)`; `Θ_f` modular of weight `ℓ + 2`; nonzero only for even `m_R` | the record's method one rung up: **`RH.E8Harmonic.thetaU_eq_discriminant`**, `harmCoeff_eq` (`∑_{E8} (v₀ + iv₁)⁸ q^{|v|²/2} = 120Δ`), `harmSum_S` |
| (35) | `Θ^{(6)} = η(z)⁸η(2z)⁸ = Q − 8Q² + 12Q³ + 64Q⁴ − 210Q⁵ − …` | quick test `scratch/hurwitz_zonal.out`: the zonal harmonic of degree 6 gives exactly this, through `n = 30` |
| (36)–(40) | `T_p` in weight `ℓ + 2`; eigenforms `Θ_{ℓi}`; `|λ_p| ≤ 2√p`; `λ_p = 2√p cos θ_p`, Sato–Tate | `RH.HeckeTau.heckeT` (level 1); `RH.Glue.satake`; `RH.BerryPhase.satake_is_berry` |
| (41)–(43) | completed `Λ_ℓ`; functional equation `s ↔ ℓ + 2 − s` with `2^{s−1−ℓ/2}` | `RH.HalfLineFE.functional_equation` (level 1); `across_half_line` |
| (44)–(49) | `a_{mp} + p^{1+ℓ}a_{m/p}`; multiplicativity; `a_{p^{k+1}} = a_p a_{p^k} − p^{1+ℓ}a_{p^{k−1}}`; `a_{2^k} = a_2^k` | `RH.HeckeTau.heckeMF_coeff`, `tau_sq`; `RH.BoostRotation.heckePow`; quick test checks all three for the weight-10 form |
| (50) | Euler product | `RH.HeckeTau.DeltaEuler` |
| (51) | `ζ_O(s) = ζ(s)ζ(s − 1)(1 − 2^{1−s})` | — (the record's rank-4 series is Lipschitz, `jacobi_four_squares_vendored`, with `1 − 4^{1−s}` in its variable) |

### §4: the Bruhat–Tits tree (eqs. 52–82)

| Eq. | Content | Record |
|---|---|---|
| (52)–(55) | `T_p` the adjacency of the `(p + 1)`-regular tree; `[E(s) − T_p]G = p^s` | — as a tree in Lean; the factor is the record's Hecke quadratic (`RH.HeckeHoles.kerrDelta_hole`) |
| (56)–(59) | uniform state, `T_p Ω = (p + 1)Ω`, `G^Ω = 1/((1 − p^{−s})(1 − p^{1−s}))` = local factor of `ζ_O` | **the photon**: `RH.FabricEntropy.gas_photon` (gas of `λ = q + 1` sums to `1/((1 − ρ)(1 − qρ))`); `RH.HeckeHoles.photon_hole` (horizons `q/2`, `1/2`); `RH.HolePlacement.holeBand_horizons` |
| (60) | `⟨α|G|β⟩ = p^{−s d}/(1 − p^{−2s})` | — |
| (61), (62) | `Δ_p = (p + 1) − T_p`; `G = p^s ∫ e^{−m²τ}e^{−Δτ}`, `m² = E(s) − E(0)` | `RH.Thesis.GraphCasimir` (the Casimir `s(1 − s)` of the graph Laplacian; `RH.SelbergHalf.casimir_eq_lap`) |
| (63)–(68) | `p`-adic numbers, balls as vertices | — |
| (69)–(72) | `PGL(2, ℚ_p)` generators on the tree, commuting with `T_p` | — |
| (73)–(76) | spherical state `ψ(σ)`, `T_p ψ = (p^σ + p^{1−σ})ψ`; unramified principal series `σ = ½ + it` ⇔ `|λ_p| ≤ 2√p` | **`RH.GeneralSeat.seat_iff`** (last clause: `p^s + p^{1−s}` real with square `≤ 4p`), `RH.LightCone.re_half_iff_confined` (on the line iff tempered at every base) |
| (77)–(79) | `L^{(p)} = G_p^{t}(s − ℓ/2)`, `t_p = θ_p/log p` | `RH.HoleRotation.matter_shape` (another session, 2026-12-22): the hole's torus has shape `θ/(2π) + i log q/(4π)`, so `t_p = Re τ/(2 Im τ)`; `RH.Glue.gl1_glue` (a `GL₁` glue forces `θ_p = −ε log p`, one `t` for all `p`) |
| (80), (81) | the modular form as a tree eigenstate | — |
| (82) | `p = 2`: a two-node graph | `RH.FluxQuaternion.swap_frobenius` (Hurwitz at 2: conjugation is `q ↦ q²` mod `1 + i`) |

### §5: the adelic forest (eqs. 83–145)

| Eq. | Content | Record |
|---|---|---|
| (83)–(85) | target `S² × ℤ/2 × ∏ PGL(2, ℚ_p)/PGL(2, ℤ_p)`; rotor `D^{ℓ/2}(q̂)` | — |
| (86), (87) | `ι_p : O → M₂(ℤ_p)`, `r_p² + t_p² = −1` | **`RH.DLadder.Four.Phi : ℌ →+* M₂(ℤ/p)`**, `ι_p` mod `p` (`rho : ℌ →+* ℍ[𝔽_p]` then `phi0 : ℍ[K] →+* M₂(K)` with `σ² + τ² = −1`); `exists_sq_add_sq_eq_neg_one` (`intake/raw/lattice_collab/src/formal/modern/OddModSplit.lean`) |
| (88)–(91) | hops by Hurwitz primes; `ι_2` | `RH.QuaternionRung.hurwitz_hecke` (the Hecke set of `SL₂(Hurwitz)` on `ℍ⁵`, a different space) |
| (92) | gauge constraint `ι(q) ⊗ D(q̂)|Ψ⟩ = |Ψ⟩` | **`RH.Glue`**: `eigen_unique`, `word_mulVec`, `word_perm` (a common eigenvector of a glued genus carries every place) |
| (93)–(109) | `G(ℚ) = PGL(1, ℍ_ℚ)`; restricted product; `X'_phys = S²/G(ℤ)`; `X' = G(𝔸)/stab` | the definite side of `RH.Glue`; one class: `E8` (receipt `2026-12-21_one_class_bound`), `RH.DLadder.Four.bezout` (Hurwitz is one class) |
| (110)–(119) | the chain, link weight `ζ(2s)e^{−sd}k_τ`, `d = ∑ log p·d_p`, `d(o, ι(q)o) = log N(q)`; sphere heat kernel `e^{−τj(j+1)}` | `d`: `RH.HolePlacement.width_product_holes` (OpenAI's mean width of two holes is `log(pq)` in any directions); heat kernel: see eq. 128 |
| (120)–(127) | gauge fixed: `Z_M = ∑_j e^{−Mτj(j+1)} Tr[L_{2j}(s + j)^M]`, transfer matrix `U` | — |
| (128), (129) | `Z_M = ∑_ℓ e^{−Mτℓ(ℓ+2)/4} ∑_i L_{ℓi}(s + ℓ/2)^M` | **`RH.YangMillsTheta.ymTorus`**: the same Casimir weights `e^{−k(k+2)t}` at `t = Mτ/4`, `k = ℓ`; even `ℓ` only, since `G(ℝ) = SO(3)` (eq. 104); see `NOTES.md` stitch 7 |
| (130)–(136) | thermodynamic limit, `−log L` of the dominant form; Hecke observable; no-boundary state, `d_ℓ ≈ ℓ/12` | — |
| (137)–(145) | CFKRS and orthogonal random matrices on `s = 1 + iv` (conjectural, as the paper says) | — |

### §6: the zeta model (eqs. 146–162)

| Eq. | Content | Record |
|---|---|---|
| (146)–(149) | `Y' = GL(1, 𝔸)/(±1 × ∏ GL(1, ℤ_p))`, physical `ℝ_{>0}` | OpenAI's idèle-class `HeckeCharacter` (`RH.GeneralSeat.hecke_unit`, `hecke_factor`) |
| (150)–(157) | chain on `Y'`; `d = ∑ log p |k′_p − k_p|`; Gaussian heat kernel | — |
| (158)–(162) | `z_M = (1/2π)∫ e^{−Mτv²}|ζ(s + iv)|^{2M}`; `f = min_v(τv² − 2 log|ζ(s + iv)|)`; propagator | — (moments of `ζ` not searched for in the record beyond these names) |

### Appendices (eqs. 163–213)

| Eq. | Content | Record |
|---|---|---|
| (163)–(165) | `O/pO ≅ M₂(𝔽_p)`, `α² + β² = −1` | `RH.DLadder.Four` (`rho`, `phi0`), as in eq. 86 |
| (166), (167) | unit migration | — |
| (168)–(171) | `T_pΘ = (p + 1)Θ` by double counting | **`RH.DLadder.Four.count_rec`** |
| (172)–(177) | `P_ℓ`, the Hecke matrix `B^ℓ_p = (1/24)∑_{N(q)=p} D^{ℓ/2}(q̂)`, Hermitian and commuting; `λ_2 = ±1` | the octavian analogue: `RH.E8Jitterbug.jitter_eq`, `RH.HeckeTau.jitter_eq_sym2` (Kneser steps of `E8` with the harmonic `P8` give `T(p²)` of `Δ`) |
| (178) | `|(1/24)∑ D|/(p + 1) ≤ 2√p/(p + 1)`: Hurwitz primes equidistribute on `S³` | the record's reading of Ramanujan on `E8` as square-root cancellation on `S⁷` (`turok_cm_hartnoll_mp/NOTES.md`, "the jitterbug on `E8`"; receipt `2026-12-21_one_class_bound`) |
| (179)–(182) | the spin-3 and spin-4 eigenvectors; `H₆ ∝ n_x n_y n_z`, `H₈ ∝ 5∑n⁴ − 3` | `RH.LisiTriality` (the `W(E8)`-invariant degree-8 harmonic `P8`) one rung up |
| (183)–(188) | the tree Green's function solved | — |
| (189)–(193) | vertices as cosets (Iwasawa); `T_y`, `D_α`, `S` on balls | — |
| (194)–(198) | scattering states; Fourier–Helgason; **Kesten–McKay** `μ_p(t)` | **`RH.HeckeAngleLaw.plancherel_two_eq_hartnollYang`** (Hartnoll–Yang 2502's eq. 88) |
| (199), (200) | `U(g)` on scattering states; the form as a tree eigenstate | — |
| (201)–(204) | `ι_p(q)` for `N(q) = p` as one hop | `RH.DLadder.Four.cover` |
| (205)–(209) | the 3-adic hops of the four norm-3 primes | — |
| (210)–(212) | `L^{(p)} ≤ 1/(1 − p^{1/2−s})²`; dominance of `ζ_O` for `s > s⋆ ≈ 1.8685` | `RH.HeckeHoles.edge_extremal` (the extremal hole bounds every over-extremal factor) |
| (213) | the zeta model's momentum-space propagator `(e^{−τv²}ζ(s + iv)ζ(s − iv))^M` | — |

## Read in full: what the first pass did not have

- **§3.1, after eq. 26.** `Θ(z)` is the superpotential of `N = 1*` `SU(2)` Yang–Mills; `Γ₀(2)` is the part of its `S`-duality
  group that fixes the Higgs vacuum. It also fixes the singularities of the `N = 2*` `SU(2)` Coulomb branch, and it appears
  in the K3 twined elliptic genus. The paper asks whether the sigma model bears on these. The record's Yang–Mills
  (`RH.YangMillsTheta`) is the 2D lattice theory; nothing in the record joins it to `Θ` or to `Γ₀(2)`.
- **§3.1, eq. 25.** Poisson resummation gives the Fricke involution `Θ(−1/2z) = −2z²Θ(z)`, which is not in `Γ₀(2)`. With
  translations it generates `Γ₀(2)`.
- **§3.2.** All higher cusp forms of `Γ₀(2)` are `η(z)⁸η(2z)⁸` times a polynomial in `Θ` and `E₄`. App. B: the first nonzero
  harmonic forms are at `ℓ = 6, 8` (one each) and `ℓ = 12` (two). This matches the quick test `scratch/hurwitz_zonal.out`:
  zero at `ℓ = 2, 4, 10`, one form at 6 and at 8, a mixture of two at 12.
- **§4.1.** The `(p + 1)p^{r−1}` primitive words of length `r` in the norm-`p` Hurwitz primes (no prime followed by its
  conjugate) are the vertices at distance `r` on the `(p + 1)`-regular tree.
- **App. A, proof of Thm 2.1.** Irreducible `q` of norm `p` up to left units ↔ left ideals `Oq` ↔ kernels of rank-one matrices
  in `M₂(𝔽_p)` ↔ `ℙ¹(𝔽_p)`. This is the route of `RH.DLadder.Four.card_S_prime_vendored`.
- **§5.3, footnote.** The Archimedean Green's function `∫dτ e^{−mτ}k_τ` in place of the heat kernel changes `e^{−τj(j+1)}`
  into `1/(m² + j(j + 1))`.
- **§5.5.** The large-`ℓ` statements rest on the CFKRS moment conjecture, as the paper says. The random-matrix limit is
  `N = ⌊2 log((ℓ + 1)/(2√2 π))⌋`.
- **§6.** The directed ("chiral") version of the zeta model gives `ζ^M` in place of `|ζ|^{2M}`.
- **App. D.** The proof of eq. 106, `X′ = G(𝔸)/(T(ℝ) × ∏_p G(ℤ_p))`. The bound (210)–(212) behind `s⋆ ≈ 1.8685`.
- **App. E.** The zeta model at `s < 1` is defined by continuing the momentum-space propagator (213) and then
  transforming back. At `s = ½` that propagator decays like `e^{−|Δu′|/2}`.

## Second reading (2026-12-23): the argument in one paragraph, and its numbers recomputed

**The argument.** Gauging `G(ℚ)` lets every position on every tree be moved to the origin, so only the gauge links are left: one
primitive Hurwitz integer `q` per time step, at cost `N(q)^{−s}`, turning the rotor by `q̂`. One time step is therefore the matrix
`(ζ(2s)/24) ∑_{q prim} D^j(q̂)/N(q)^s`, which is the matrix of `L`-functions (eqs. 123–125; the transfer matrix is eq. 127); its eigenvectors are the `A₄`-invariant
harmonics and its eigenvalues the `L_{ℓi}`. The tree picture explains each Euler factor; the averaging over the 24 units and the
sum over `q` select which `λ_p` occur together. The sum converges for `s > 2`; everything on the critical line `s = 1 + iv` is by
continuation.

**What is proved, quoted, conjectured.** The evaluation of `Z_M` is a derivation. Deligne's bound, Jacquet–Langlands and
multiplicity one are quoted. The large-`ℓ` averages (eqs. 137–145) adapt the CFKRS moment conjecture and are compared with
numerics at `ℓ = 202`.

**Quick test** `scratch/hy_adelic_check.py` / `.out` (not a receipt), from the Hurwitz integers alone:
- `#{N q = p}/24 = 4, 6, 8, 12` at `p = 3, 5, 7, 11`.
- The eigenvalues of `B_p` (eq. 174) give all 20 entries of Table 1, `a_2 = −8, 16, −64, 64, −128`, and no form at weights 4, 6, 12.
- One time step at `ℓ = 6` (eqs. 123–125, `s = 5`, norms `≤ 12`) equals the `η(z)⁸η(2z)⁸` series to 15 digits.
- `s⋆ = 1.868466` (eq. 212); `τ_c = 2.98865 × 10⁻³`, first jump to `v = 17.651` (eq. 159 and the text after eq. 160; Fig. 12); Kesten–McKay has mass 1 (eq. 198).
- The constant `6/π²` of the variance (eqs. 142–143) is the diagonal's `½ ∏_{p>2}(1 + p^{−2})`: the `½` is the missing pole factor at the
  ramified prime 2.
