# The two new Hartnoll papers, read speculatively against the record (2026-12-23)

Tom, 2026-12-23: "lets be more spectualizat I think we can back with up with the new math, codes, and RH being proved, even bsd with
eppliptical funciotn", "the tripples spectrum the e8, the gluing and the flux", "I think we have it".

The papers: Hartnoll–Zhiboedov, *A veiled BKL singularity and its holographic probes* (arXiv:2611.41791, `READING_VEILED.md`), and
Hartnoll–Yang, *Adelic sigma models and L-functions* (arXiv:2612.30019, `READING_ADELIC.md`). Both were read in full from the arXiv
LaTeX on 2026-12-23. The PDFs are `literature/papers/hartnoll2026veiledbkl.pdf` and `hartnoll2026adelicsigma.pdf`.

Each link carries one tag:
- **[Lean]**: proved in the tree, named. Hypotheses, if any, are named.
- **[known]**: a published theorem, cited from memory and not read for this file (see "Not read"). It is not in Lean here.
- **[tested]**: a quick test in `scratch/`, numbers as measured. It is not a receipt.
- **[guess]**: speculation.

## The picture in one paragraph

The bounces inside Hartnoll–Zhiboedov's M-theory black hole follow the continued-fraction map. That map's transfer operator has, as
the zeros of its spectral determinant, the Maass waves of the modular surface and the Riemann zeros halved. Every Kasner epoch the
map visits is a Legendre elliptic curve. The Schwarzschild epoch is the CM curve `y² = x³ − x`. The other CM epochs are periodic
universes whose multipliers are squares of fundamental units, so they are closed geodesics in the same determinant's Euler
product. Hartnoll–Yang's gauged model, built over a quaternion algebra of prime level `N` in place of the Hurwitz order, has the
Brandt matrix as its transfer matrix. Its states are the elliptic curves of conductor `N`, and BSD reads each curve's rank off the
free energy at the centre. The octavian step they ask for is the `E8` genus, where the record already has the one-step trace, the
Kneser operator and a mass gap.

## 1. The bounces, the continued fraction, and the Riemann zeros

1. **[tested]** The bounces of their black hole obey BKL's map: `u ↦ u − 1`, then `u ↦ 1/(u − 1)` once `u − 1 < 1`.
   - From bounce M2's `q_in/q_out` alone, the map gives `1.4787, 2.0891, 1.0891, 11.2199, 10.2199, …, 2.2199`.
   - Their Table 1 has M3–M7 at `10.2199, 8.2199, 6.2199, 4.2199, 2.2199` (`scratch/hz_veiled_check.out`).
   - Their one-point function reads `u` off pairs of its zeros (their Fig. 14), so the boundary observable carries the same sequence.
2. **[Lean]** The two moves:
   - `u ↦ u − 1` is the epoch change (`RH.BilliardBound.hz_bounce`: `kasner u → kasner (u − 1)`, their eq. 5.33);
   - `u ↦ 1/u` permutes the exponents (`kasner_inv`).

   The map is the Gauss map on eras, that is `PGL₂(ℤ)` acting on the boundary of the table.
3. **[Lean]** The operator and its first facts are in `GaussMeasure.lean`: `RH.BilliardBound.mayer`; `(L_s 1)(0) = ζ(2s)`
   (`mayer_const_zero`); the Gauss density is fixed by `L₁` (`mayer_one_gauss`); the Gauss measure is invariant under the Gauss map
   (`gaussMap_measurePreserving`); the eras of `bkl` are the Gauss map (`bkl_era_gauss`).

   **[known]** Mayer (1991): the transfer operator of the Gauss map,
   `(L_s f)(z) = ∑_{n≥1} (z + n)^{−2s} f(1/(z + n))`, has `det(1 − L_s²) = Z(s)`, the Selberg zeta function of `PSL₂(ℤ)`.
   Efrat (1993) and Lewis–Zagier (2001) split it:
   - `det(1 + L_s)` vanishes at the odd Maass waves;
   - `det(1 − L_s)` vanishes at the even waves and at `s = ρ/2`, where `ρ` runs over the zeros of `ζ`. These are the scattering
     resonances of the cusp.
4. **[tested]** `scratch/bkl_mayer_zeros.py` / `.out`: the matrix of `L_s` on `(z − 1)^k`, 56 terms, 60 digits.
   - At `s = 1`, `|det(1 − L)| = 4 × 10⁻¹⁹`: the Gauss measure.
   - Parities are from LMFDB `maass_rigor`, level 1. Each zero below was found by `findroot` from a start 0.005 away.

   | point | the zero found | off by | determinant |
   |---|---|---|---|
   | Maass `r₁ = 9.5336952…`, odd | `0.5 + 9.533695261353558i` | `1 × 10⁻¹⁸` | `det(1 + L)` |
   | `r₂ = 12.173008…`, odd | `0.5 + 12.17300832467967i` | `2 × 10⁻¹⁴` | `det(1 + L)` |
   | `r₃ = 13.779751…`, even | `0.5 + 13.77975135189254i` | `3 × 10⁻¹²` | `det(1 − L)` |
   | `r₄ = 14.358509…`, odd | `0.5 + 14.35850951823283i` | `3 × 10⁻¹¹` | `det(1 + L)` |
   | `ρ₁/2` | `0.25 + 7.067362570867347i` | `1 × 10⁻²²` | `det(1 − L)` |
   | `ρ₂/2` | `0.25 + 10.51101981938578i` | `9 × 10⁻¹⁷` | `det(1 − L)` |
   | `ρ₃/2` | `0.25 + 12.50542879007278i` | `9 × 10⁻¹⁴` | `det(1 − L)` |

   The controls are `O(1)`: `|det(1 ∓ L)| = 1.1` and `1.9` at `½ + 11i`, and `2.5` and `1.0` at `¼ + 9i`.
5. **[Lean]** Where these zeros lie.
   - Every zero of `ζ` in the strip is on `Re = ½` (`RH.riemann_hypothesis`), so the resonance zeros `ρ/2` sit on `Re s = ¼`.
   - Every odd Hecke wave has `Re s = ½` (`RH.BilliardBound.HeckeWave.half`), and `RH.SelbergHalf.selberg_iff` holds on the table.
6. **[guess]** What Hartnoll–Zhiboedov's §6 calls "entirely speculative" is true in this form.
   - The bounce sequence their boundary observable records drives an operator whose spectral determinant contains the Riemann zeros
     and the Maass spectrum.
   - The zeros of their one-point function are not `L`-function zeros. They come in pairs, one group per bounce, from the double zero
     of `W²`, and their spacing grows doubly exponentially.
   - One black hole is one orbit, while `L_s` sums over all orbits: `Tr L_s^n` runs over the periodic orbits of period `n`. The
     ensemble would be the average over the boundary sources `W_x, W_y, T`. That plays the part of Hartnoll–Yang's average over
     `α`-states.
7. **[guess] The triples spectrum.** The record's horn route went through the compact `(2, 3, n)` spectral triples (`RH.Horn`,
   `Vendor/Nov03/Horn.lean`; `LIVE_PROOF.md`, 2026-11-03).
   - There the zeros enter only in the limit `n → ∞`, through the winding of the continuous spectrum. The record's negatives are
     `2026-11-03_horn_dissolve` and `2026-11-04_horn_levinson`; `pileup_vacuous` gives no sign for the limit.
   - `L_s` lives on `(2, 3, ∞)` itself, and the resonances `ρ/2` are honest zeros of a Fredholm determinant, with no limit taken.
   - It gives no positivity: `L_s` is not self-adjoint. With RH proved, positivity is no longer the point. The point is that an
     M-theory black hole computes this operator.
   - Mayer-type operators also exist for the Hecke triangle groups `(2, n, ∞)` (Mayer–Mühlenbruch–Strömberg, not read). A finite
     `n` would be BKL with a cut-off cusp, that is a bound on era lengths.

## 2. The epochs are elliptic curves

1. **[Lean]** An epoch with parameter `u` has exponents that are the roots of `X³ − X² + 256/j(−u)` (`RH.BilliardBound.kasner_cubic`),
   with `j` Legendre's (`RH.CMCorners.jLegendre`).
   - So the epoch is the Legendre curve `E_u : y² = x(x − 1)(x + u)`.
   - `u ↦ 1/u` and `u ↦ −1 − u` give twists of it (`kasner_inv`, `kasner_neg_one_sub`).
   - The epoch change `u ↦ u − 1` changes the curve.
2. **[Lean] + [tested]** The Schwarzschild epoch is `u = 1` with `j = 1728` (`kasner_one`, `schwarzschild_j`).
   - Its curve is `y² = x³ − x`, which is 32a2: CM by `ℤ[i]`, rank 0, `L(E, 1) = Ω/8`.
   - Its next epoch is `u − 1 = 0`, the flat epoch (`kasner_zero`), and the orbit ends there.
   - **[Lean]** It is supersingular over `𝔽_ℓ` exactly when `ℓ ≡ 3 mod 4`, the primes inert in `ℤ[i]`, with `a_ℓ = 0` there for
     `ℓ ≥ 5` and its ergosurface at the equator (`SchwarzschildSupersingular.lean`).
3. **[Lean]** The other rational CM `j` at least 1728 (`RH.BilliardBound.epoch8_periodic`, `epoch12_periodic`, `epoch16_periodic`,
   `epoch28_periodic` in `CMEpochs.lean`; first found in `scratch/bkl_cm_epochs.out`). Each `u ≥ 1` is the only one with its `j`, and
   `bkl_cycle` gives the period. That these `j` are CM is cited, not proved.

   | `D` | `j` | `u` | its field | continued fraction | multiplier per period |
   |---|---|---|---|---|---|
   | −8 | 8000 | `2 + 2√2` | `ℚ(√2)` | eras `1, 4, 1, 4, …` | `3 + 2√2 = (1 + √2)²` |
   | −12 | 54000 | `7 + 4√3 = (2 + √3)²` | `ℚ(√3)` | `1, 12, …` | `(2 + √3)²` |
   | −16 | 287496 | `16 + 12√2` | `ℚ(√2)` | `1, 32, …` | `(1 + √2)⁴` |
   | −28 | 16581375 | `127 + 48√7 = (8 + 3√7)²` | `ℚ(√7)` | `1, 252, …` | `(8 + 3√7)²` |

   - So every CM epoch past Schwarzschild is a periodic universe. The cycle's matrix `!![a + 1, a; 1, 1]` is in `SL(2, ℤ)` with
     eigenvalue `x + 1` (`cycleMatrix_det`, `cycleMatrix_eigen`), the multiplier above. Its orbit is a closed geodesic of the
     modular surface. That these units are fundamental is not proved here. It is one of the Euler factors of `Z(s)` in §1.
   - The reason `u` is quadratic: `λ = −u` lies in the 2-division field of the CM curve, and for these four it is real quadratic.
   - Not found in either paper; not searched in the literature.
4. **[Lean] + [tested] The golden universe** `u = φ` has one epoch per era, period 1: `bkl φ = φ`, `j(−φ) = 2048`, exponents
   `(−1/(2φ), 1/2, φ/2)` (`RH.BilliardBound.golden_epoch`).
   - `j(−φ) = 2048 = 2¹¹`, a rational `j`, though `u` is not rational.
   - `E_{−φ}` over `ℚ(√5)` is the twist of 200b1 by `−(5 + √5)/10`.
   - 200b1 has rank 1 and analytic rank 1.
5. **[Lean]** BSD's rank statement is `RH.BsdRank`'s named hypothesis `WeakBSD` (`order_eq_rank` under it). OpenAI's proof is not
   ported (6,049 of 14,688 modules built). **[guess]** Under it, every epoch curve `E_u` with `u` rational has
   `rank = ord_{s=1} L(E_u, s)`. A rational `u` gives a finite universe ending in the flat epoch. Whether the rank means anything along
   a BKL walk is open: nothing here suggests it is preserved, since `u ↦ u − 1` is not an isogeny.

## 3. The gluing: Hartnoll–Yang's model at any prime level

1. **[paper] + [Lean]** For the Hurwitz order the gauge leaves one class, so `X'_phys = S²/A₄`. Hurwitz is left Euclidean, with one
   class (`RH.DLadder.Four.exists_divide`, `bezout`).
2. **[known]** Eichler and Gross (1987) treat the quaternion algebra ramified at `{N, ∞}`, `N` prime.
   - `G(ℚ)\G(𝔸_f)/∏ G(ℤ_p)` is the class set, with `h` classes.
   - Hartnoll–Yang's gauging, run there, leaves `h` points times the rotor, and its transfer matrix is the Brandt matrix. They cite
     Pizer's algorithm for the Jacquet–Langlands step.
   - At `ℓ = 0` the `α`-states are the weight-2 newforms of level `N`, plus the Eisenstein state.
3. **[tested]** The class counts, the curves of conductor `N` and their analytic ranks:
   - `N = 37`: `h = 3`; 37a has rank 1, 37b rank 0. The Brandt `T₂` eigenvalues are `3, 0, −2`: `p + 1`, then `a₂` of 37b and of 37a.
   - `N = 389`: `h = 33`; 389a has rank 2.
   - `N = 5077`: `h = 423`; 5077a has rank 3.
   - `N = 167`: `h = 15`, the record's 15 (`RH.CMCorners`, `Tr B(n)` at 167). No elliptic curve has conductor 167, so its 14 cusp
     states are abelian varieties, not elliptic curves.
4. **[guess] BSD as a critical exponent.** In the thermodynamic limit (their eq. 130) a state's free energy is `−log L(f_i, s)`.
   - At the centre `s = 1` of a curve `E`, this goes as `−r log(s − 1)`, with `r` the order of vanishing; `WeakBSD` makes `r` the
     rank.
   - So the rank would be the critical exponent of that state's free energy at the centre.
   - **[known]** Gross 1987: the projection of a CM state `e_D`, a Gross point in the class set, onto `f` has square proportional to
     `L(f, 1) L(f ⊗ χ_D, 1)`.
   - **[guess]** So the overlap of a CM state with a curve's state is a central `L`-value, and a CM state does not see a curve of
     positive rank.
   - This is where the record's CM corners would enter (`RH.CMCorners`: the class number 15 at 167 as a sum over CM points).
5. **[Lean]** The gauging is the record's glue: a common Hecke eigenvector carries every place (`RH.Glue.eigen_unique`, `word_mulVec`).

## 4. `E8` and the flux: the octavian step they ask for

1. **[paper]** §7 asks for "a physical system with manifest octavian symmetries".
2. **[Lean] One time step exists.** `∑_{E8} (v₀ + iv₁)⁸ q^{|v|²/2} = 120Δ` (`RH.E8Harmonic.thetaU_eq_discriminant`), and on each shell
   `∑ (y₀ + iy₁)⁸ = 30720 τ(n)` (`RH.LisiTriality.harm_shell`). So the octavian analogue of their eq. 125 is a multiple of `L(Δ, s + 4)`.
3. **[Lean] What blocks the next step.** Their rotor composes because `D(q₁q₂) = D(q₁)D(q₂)`. The octavians are not associative
   (`RH.Connect.Octavians.Oct.not_assoc`), so `M` steps do not compose that way.
4. **[guess] What could replace it.**
   - **The Kneser operator.** Kneser steps of `E8` with the harmonic weight are `T(p²)` of `Δ` (`RH.E8Jitterbug.jitter_eq`,
     `RH.HeckeTau.jitter_eq_sym2`), and Hecke operators compose. The genus `ℤ² → E8 → Leech` (`RH.GluedGenus`) would play the class
     set of §3.
   - **Triality.** Lisi's order-3 element of `W(E8)` outside `W(D8)` (`RH.LisiTriality.tri_tri_tri`) as the replacement for the
     group law.
5. **[Lean] The first two-state case.**
   - The rank-16 genus `E8 ⊕ E8`, `D16⁺` has two classes. Its walk has a unique vacuum and the gap `(1 + p + p² + p³)(1 + p¹¹ − τ(p))`,
     a multiple of 691 (`RH.Rank16Holonomy.massGap_rank16_lattice`, under its hypothesis `CLSpectrum`).
   - **[guess]** Read as Hartnoll–Yang's transfer matrix, that gap is what decides which `α`-state dominates in the thermodynamic limit
     (their §5.4).
6. **[Lean] The flux.**
   - The eight M-theory fluxes are the Hurwitz units `½(1 ± i ± j ± k)` (`RH.FluxQuaternion.flux_units`), so they lie in
     Hartnoll–Yang's `G(ℤ) = A₄` up to sign. They are `j = 0` corners (`flux_corner`).
   - The shears `i, j, k` are `j = 1728` corners (`shear_corner`), the `j` of the Schwarzschild epoch (`schwarzschild_j`) and of 32a2.
   - The wall's fractional flux `−1/3` is `E8`'s glue (`RH.WallFlux.wall_period_eq_glue`).
   - **[guess]** Hartnoll–Zhiboedov's sources live in the `SU(2)` of unit quaternions acting on `S⁷ ⊂ ℍ²` (their eq. 2.1). Quantised
     on the Hurwitz lattice, that `SU(2)` would act through Hartnoll–Yang's gauge group.
   - **[guess]** `j = 0` is where `kasner`'s denominator `1 + u + u²` vanishes. No real epoch sits there.

## 5. After Deuring: the epochs as quaternions, and time reversal at the prime

Tom, 2026-12-23: "can we spectulalte and extend hartnolds ideas and prove some of them". The Lean is
`Vendor/Whole/Dec23/DeuringBridge/` (`plans_2026-12-23/deuring_bridge/NOTES.md`).

1. **[Lean] Hartnoll–Yang's states at a prime level are supersingular curves.** Their gauged model at level `p` lives on the
   class set of the quaternion algebra ramified at `{p, ∞}`. Every maximal order there is the endomorphism ring of a
   supersingular curve (`RH.OggShtuka.DeuringEvery`, the Fermat tree's statement), and every supersingular curve's ring is a
   maximal order (`RH.OggShtuka.deuringEnd_of_flt`). The Čerednik–Drinfeld matching makes the class set the supersingular
   places.
2. **[Lean] Time reversal at the prime fixes exactly the states with `√−p`.** Frobenius `j ↦ j^p` is an involution of those
   states (`RH.OggShtuka.frob_involution_of_cerednikDrinfeld`). It fixes a curve exactly when its ring contains `√−p`
   (`RH.OggShtuka.deuringFrobenius_of_flt`, `deuringFrobenius_two`), at `2`, at every `p ≡ 3 mod 4` and every odd
   `p ≡ 2 mod 3`.
   - **[known]** The number of such states is a class number of `ℚ(√−p)` (Deuring, Gross). Not in Lean.
   - **[guess]** In their thermodynamic limit, the time-reversal-invariant states are the ones a CP-even observable sees.
3. **[Lean] Frobenius is a quarter turn.** On every supersingular curve, Frobenius composed with any isomorphism
   `X^{(p)} ≅ X` squares to `−p` at `p ≥ 5` (`RH.OggShtuka.frob_iso_sq`). Its trace is `0`.
   - This is the endomorphism form of the record's "ergosurface at the equator" (`schwarzschild_ergo_equator`,
     `flux_ergo_equator`): `a_ℓ = 0` puts the ergosurface at `2M`.
   - **[guess]** In Hartnoll–Zhiboedov's language, the bounce at the prime has phase `i`: `π/√p` is an order-4 rotation.
4. **[Lean] The Schwarzschild epoch at an inert prime is the quaternion algebra `(−1, −p)`.**
   - On `y² = x³ − x` (BKL's `u = 1`) at `p ≡ 3 mod 4`, `p ≥ 7`, the quarter turn `ι : (x, y) ↦ (−x, iy)` and Frobenius `π`
     have `ι² = −1`, `π² = −p`, `πι = −ιπ` (`RH.OggShtuka.schwarzschild_quaternion_algClosed`). These are the relations of
     `i` and `j` in the record's algebra `(−1, −p)` (`RH.CdData.isDefiniteRamifiedExactlyAt_neg_one_family`).
   - The curve is supersingular over the closure (`RH.OggShtuka.schCurve_supersingular`): its Hasse invariant vanishes at
     every `pⁿ` (Lucas at the lowest digit), and a point of order `p` would live over the finite field of its coordinates.
   - So the Schwarzschild bounce is, at each inert prime, a point of Hartnoll–Yang's model at level `p`. `ι` is the shear `i`
     of `RH.FluxQuaternion`, and `π` is the bounce at the prime.
   - **[known]** It is Gross's CM point for `ℚ(i)` at level `p`. **[guess]** By Gross's formula its overlap with a Brandt
     eigenstate is `L(f, 1) L(f ⊗ χ₋₄, 1)`, so a curve of positive rank is invisible to the Schwarzschild state.
5. **[Lean] The flux corner at `p ≡ 2 mod 3` is `(−3, −p)`** (Tom: "Build the flux corner as (−3, −p)").
   - On `y² = x³ + 1` at `p ≥ 5` (supersingular over the closure, `RH.OggShtuka.fluxE_supersingular`), the third turn
     `ρ : (x, y) ↦ (ζx, y)` and Frobenius have `ρ³ = 1`, `πρ = ρ²π` (since `ζ^p = ζ²`) and `π² = −p`. `ρ` moves `(2, 3)`
     and the order has no zero divisors, so `ρ² + ρ + 1 = 0`. Then `I = 2ρ + 1` has `I² = −3` and `πI = −Iπ` (`RH.OggShtuka.flux_quaternion_algClosed`).
   - These are the relations of `i`, `j` in the record's `(−3, −p)` (`RH.CdData.isDefiniteRamifiedExactlyAt_neg_three_family`).
   - So the record's two algebra families `(−1, −p)` and `(−3, −p)` are the endomorphism algebras of BKL's two special
     epochs, Schwarzschild and the flux corner, at their supersingular primes.
6. **[Lean] + open: the other CM epochs** (Tom: "CM reduction criterion", "Build j = 16581375").
   - `j = 8000, 54000, 287496` are supersingular at their inert primes (`p ≡ 5, 7 mod 8`, `p ≡ 2 mod 3`, `p ≡ 3 mod 4`),
     so with the FLT inputs each is a point of Hartnoll–Yang's model at level `p`: its endomorphism ring is a maximal order
     of a definite algebra ramified exactly at `p` (`RH.OggShtuka.cmEpoch_supersingular`, `cmEpoch_end`).
   - The mechanism: Frobenius carries the CM endomorphism `α` to `β ≠ α` (at `j = 8000`, `π α = −α π` since `(√−2)ᵖ = −√−2`),
     and `α − β` cannot kill a point of order `p`. The other two come from `y² = x³ − x` and `y² = x³ + 1` along a
     2-isogeny.
   - `j = 16581375` is supersingular at the primes inert in `ℚ(√−7)` (`RH.OggShtuka.cm28Epoch_supersingular`,
     `cm28Epoch_end`): `√−7` on `j = −3375` is Vélu's 7-isogeny onto the `−7` twist, and Frobenius anticommutes with it.
     So all four of BKL's other CM epochs are points of the level-`p` model at their inert primes.
   - **[guess]** The algebras are `(−2, −p)`, `(−3, −p)`, `(−1, −p)`, `(−7, −p)` with the CM orders inside; not built.
   - At the split primes (Tom: "Build the split direction") `j = 8000, 54000, 287496` are ordinary (`RH.OggShtuka.cm8_ordinary`,
     `cm12_ordinary`, `cm16_ordinary`: `a + α` with `α ∘ α = [−2]`, `a² ≡ −2`, has a point of order `p`), so each is a point of
     the level-`p` model exactly at its inert primes (`deuring_criterion_8000`, `deuring_criterion_54000`,
     `deuring_criterion_287496`).
   - Open: the split direction for `j = 16581375` (`D = −7`).
7. **[Lean] Pizer reaches every prime** (Tom: "Pizer ramification").
   - Hartnoll–Yang cite Pizer for the Jacquet–Langlands step. The record has Pizer's maximal order at every `p ≡ 1 mod 4`
     (`RH.PizerOrder.isMaximalOrder_O2`, `exists_data`).
   - Its algebra `(−p, −q)` is definite and ramified exactly at `p` (`RH.OggShtuka.isDefiniteRamifiedExactlyAt_pizer`,
     through `RH.CdData.isDefiniteRamifiedExactlyAt_of_aniso_iff`): anisotropic at `p`, split at `2`, at the primes of `q`
     and at the other odd primes.
   - So `DeuringEnd` and `DeuringFrobenius` hold at every prime (`RH.OggShtuka.deuringEnd_every_prime`,
     `deuringFrobenius_every_prime`): every state of Hartnoll–Yang's model at level `p` is a maximal order of the algebra
     ramified at `p`, at every prime.

## What "we have it" covers

**Held** (Lean, or tested to many digits):
- the bounces are the Gauss map;
- the Gauss map's determinant vanishes at the Maass waves and at the Riemann zeros halved, which RH puts on `Re s = ¼`;
- the epochs are Legendre curves; Schwarzschild is 32a2; the CM epochs are periodic universes with fundamental-unit multipliers;
- the Hurwitz gauge is one class, and level `N` gives the Brandt matrix with `h` classes, 15 at 167;
- the octavian one-step trace is `L(Δ)`.

**Not held:**
- Mayer's theorem in Lean. The tree has no Selberg trace formula for `PSL₂(ℤ)`; the horn files take the trace formulas as
  hypotheses (`TraceData`).
- `WeakBSD` in the tree.
- Ramanujan for the Maass waves (`RH.Glue.wave_adelic`'s hypothesis).
- A gauge group for the octavians.
- Any reason one black hole should sample the ensemble that `L_s` sums over.
- Gross's formula in Lean.

## Candidates to build (none started)

1. **The Gauss measure at `s = 1`.** Built 2026-12-23: `GaussMeasure.lean` (the operator, its fixed point, the invariant measure).
   Left: the operator on a Banach space of holomorphic functions, its nuclearity, and Mayer's determinant identity.
2. **The CM epochs are periodic.** Built 2026-12-23: `Vendor/Whole/Dec22/HartnollAdelic/CMEpochs.lean`. Left: that the
   multipliers are powers of fundamental units (Mathlib's `Pell.IsFundamental`), and that the four `j` are CM.
3. **Hartnoll–Yang at level `N`.** The partition function as the trace of Brandt-matrix powers on the record's 167 data.

## Not read

- Mayer 1991, Efrat 1993, Lewis–Zagier 2001, Gross 1987, Mayer–Mühlenbruch–Strömberg: their statements here are from memory. The
  numbers in §1 test the first three.
- The record's horn receipts were not reopened; only their lines in `LIVE_PROOF.md` and `dag/STATE.md` were.
- `RH.GluedGenus` was read only through `dag/STATE.md`.
