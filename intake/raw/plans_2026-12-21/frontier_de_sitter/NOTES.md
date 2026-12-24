# frontier_de_sitter: the volume potential of an M-theory vacuum on the record's Hecke quadratic

Tom, 2026-12-21: pasted arXiv:2612.30255 (De Luca, Silverstein, Torroba, *A Frontier de Sitter model in M theory*), then
"read then apply to lean here"; then, on the reference minimum as a certificate, "Build it", "should be in lean", and "how does
this connect with my space time lean"; then "don't we have more stuff with hartnold turok and", "think about this more" and
"keep going with the E8 connection", "Prove it", "Build it on Lam0", "Build it", "Quantum numbers". Every numbered equation is accounted for in `READING.md`.

The reading at a distance, with the literature, the de Sitter–Ramanujan dictionary and what it gives: `DICTIONARY.md`.

## Where the Lean went

`Vendor/Whole/Dec21/FrontierDeSitter/`, 443 theorems, standard axioms (`Axioms.lean`, `axioms.out`).

| Module | Namespace | Theorems | On |
|---|---|---|---|
| `HeckeWell` | `RH.DeSitterWell` | 26 | `RH.HeckeHoles`, `RH.FreyStitch.hasse_bound` |
| `WallFlux` | `RH.WallFlux` | 39 | `RH.HeckeGauge.centreSU3`, the record's `E8` (`RH.GluedGenus.InE8Dbl`, `e8RootsDbl`) |
| `ReferencePotential`, `ReferenceLattice`, `WindingTail`, `ReferenceJet`, `ReferenceMoments`, `MomentValues1`, `MomentValues2`, `ReferenceCentre`, `ReferenceCasimir`, `ReferenceForm`, `ReferenceChart`, `ReferenceGain`, `ReferenceMinimum` | `RH.ReferenceWell` | 213 | Mathlib only |
| `VacuumUniverse` | `RH.VacuumUniverse` | 5 | `RH.ReferenceWell`, `RH.FriedmannBilliard`, `RH.BilliardBound` (`table`) |
| `HartnollTurokVacuum` | `RH.HartnollTurokVacuum` | 11 | `RH.HartnollTurok`, `RH.TurokRecent`, `RH.HorizonFreeEnergy` (`mp5`), `RH.VacuumUniverse` |
| `WallLattice` | `RH.WallLattice` | 16 | `RH.ReferenceWell`, `RH.ModularHole`, `RH.Connect.Octavians.cartanE8`, `RH.OpenAIERH.Tensor.rmWord` |
| `FluxQuaternion` | `RH.FluxQuaternion` | 50 | `RH.WallLattice`, `DesertOctavian.V172` (Hurwitz order), `RH.CdBalance`, `RH.Connect.Octavians`, `RH.LadderSeam`, `RH.SheetSwap` |
| `RamifiedFrobenius` | `RH.RamifiedFrobenius` | 40 | `RH.Thesis.Ricci.CMOrders` (`Lam1`), `RH.Thesis.Ricci.FLTAtkinLehner` (`jB`, `normIdeal_Lam1_vendored`), `RH.Order167`, `RH.SupersingularJ` |
| `PizerOrder` | `RH.PizerOrder` | 38 | `RH.RamifiedFrobenius`, `RH.CdBalance` (`trd_nrd_int_gen`, `hurwitzOrder`), `RH.MaximalLam1`, `RH.FluxQuaternion`, Mathlib's Dirichlet theorem |
| `FluxQuantumNumbers` | `RH.FluxQuantumNumbers` | 5 | `RH.FluxQuaternion`, `RH.WallLattice` |

## 1. The potential is a Hecke factor (`HeckeWell`)

The paper's radial potential is `x⁶(A − Bx + Cx²)` at `x = ρ⁻³`. For any `n ≥ 1`, `xⁿ(A − Bx + Cx²)` is the record's Hecke
quadratic at `λ = B`, `q = AC`.

- **The sign of the vacuum energy is the regime of the hole** (`vacuum_regime`). At a well the energy is positive exactly
  when the hole of `RH.HeckeHoles` has no real horizon, zero exactly when it is extremal, negative exactly when it has two.
- **The window is an angle** (`deSitter_angle`). With `B = 2√(AC) cos θ`, a well of positive energy exists exactly when
  `sin θ < 1/(n + 1)`. The paper's `1/4 < AC/B² < 49/192` (`paper_window`) is `sin θ < 1/7` (`paper_angle`).
- **The first balance is at the edge** (`first_balance_extremal`): `λ = 2√q` for every `A, B > 0`, so its hole is extremal
  and its energy is zero. The product of twist and flux is the plane charge, which makes the tension the cross term
  (`tension_completes_square`).
- **At a finite field.** `xⁿ(1 − ax + qx²)` is `xⁿ` times a local factor. For every elliptic curve over a finite field the
  energy is nowhere negative, by Hasse's bound (`curve_energy_nonneg`), and the curves with a well of positive energy are
  those with `a > 0`, `a² < 4q`, `n(n + 2)(4q − a²) < a²` (`curve_deSitter_iff`). The photon eigenvalue `q + 1` has a well
  of negative energy at every `q > 1` (`photon_antiDeSitter`).

## 2. The fractional flux is the glue of E8 (`WallFlux`)

- The paper's flat connection has the clock and shift matrices as face identifications (`clock_shift`), and its
  Chern–Simons integral is `−1/3` for every `C¹` profile (`wall_period`), computed from the transport matrix and its
  derivatives (`hasDerivAt_transport_sigma`, `_u`, `_v`, `trace_density`).
- On the record's `E8`, the `A2` parts of two vectors pair to `−t t′/3` modulo 1 and the complementary parts to `+t t′/3`
  (`a2_pairing`, `complement_pairing`). The half-integral root `½(1,1,−1,1,1,1,1,−1)` has `A2` part `⅓(1,1,−2)`, which is
  the paper's `Q` and `V_m`, of norm `2/3`; the period is that norm modulo 1 (`wall_period_eq_glue`).
- The two cycles allow exactly `p₃′ = 20/3 + 8m` (`flux_iff`). The flux left in the potential is `2/3 − 4m`, smallest at
  `m = 0`, where it is the norm of the same root (`residual_flux_min`).

## 3. The reference minimum (`ReferenceMinimum`)

**`exists_deSitter_minimum`**: the potential `V_ref/M₄⁴` of eqs. 4.6, 4.7, 4.15, 4.16, with the full sum over `(ℤ + ½)⁵`, has a
local minimum in all eleven fields, with lengths within one per cent of eq. 4.25, `b = 0`, and value between `6.96·10⁻³⁵` and
`7.04·10⁻³⁵`.

1. `casimir_const`, `casimir_zeta`: the Casimir constant is `60480 q`; with lengths over `2π` it is `945/π⁶ = 1/ζ(6)`.
2. `windSum_eq`: the lattice sum is sixteen times a reduced sum. `winding_tail`: beyond length `R` it is at most
   `(17/10)/(uvzwf R⁶)`, by Poisson summation on each shell.
3. `moment_00` … `moment_55`: 21 integers, sums over the 1,991 windings of length at most `200·2π`, evaluated by the kernel.
4. `casimir_bound`: near the centre the infinite sum is at most a quadratic form in the kernel's moments plus the tail.
5. `dominant`, `form_ge`: in new variables the whole second-order form is at least `(509/1000)|y|²`, by diagonal dominance
   checked in the kernel. These are the seven lengths and `d_w`; `d_x`, `d_y`, `b` are done by squares (`shear`).
6. `gain`, `interior`: the potential is higher on the boundary of a compact neighbourhood than at the centre.

The scripts `scratch/size_minimum.sage`, `make_certificate.py` and `check_certificate.py` found the centre and the change of
variables. The Lean takes those numbers as data and recomputes everything it uses.

## 4. The spacetime files (`VacuumUniverse`)

`RH.FriedmannBilliard` takes a dark energy `λ > 0`. Here `λ` is the certified `V_ref/M₄⁴`.
- `vacuum_universe`: every close-to-flat universe with that vacuum energy is a point of the half plane at a root of its turning
  equation, and is on the open table of `RH.BilliardBound` exactly when `0 < 3κ < λ < r`.
- `curvature_bound`: on the table, `κ < 2.4·10⁻³⁵`. `flat_point`: a flat universe is `i√(r/λ)`. `hubble`: `√(λ/3)` is between
  `4.81·10⁻¹⁸` and `4.85·10⁻¹⁸`.
- Through `HeckeWell` the same potential's radial dependence is on `RH.HeckeHoles`. No theorem yet places the certified point
  itself on its hole.

## 5. Hartnoll, Turok and Myers–Perry (`HartnollTurokVacuum`, `RH.HartnollTurokVacuum`, 11 theorems)

Tom: "don't we have more stuff with hartnold turok and". The first pass wired only `RH.FriedmannBilliard`. The better join:

- **The volume potential is `xⁿ` times Boyle–Turok's Friedmann polynomial** (`pot_turning`): `Cx² − Bx + A` is
  `RH.SheetSwap.turning` with dark energy `C`, curvature `3κ = B`, radiation `A`.
- **The sign of the vacuum energy is Selberg's trichotomy** (`vacuum_selberg`, on `RH.HartnollTurok.turok_eq6_wdw`): with
  `s(1 − s) = AC/B²`, positive iff `s = ½ + iε`, `ε ≠ 0`; zero iff `s(1 − s) = ¼`; negative iff `s` is real off the line.
- **The paper's window starts at Selberg's `¼`** (`window_selberg`): `¼ < AC/B² < ¼ + 1/(4n(n + 2))`, that is
  `0 < ε² < 1/192` at `n = 6` (`window_weight`). It lies below every wave on the table, whose eigenvalue is at least `4π²`
  (`window_below_waves`): the vacuum has a weight on the line but is not one of the table's waves.
- **Myers–Perry** (`pot_myersPerry`, `vacuum_myersPerry`): the quadratic is `mp5` with mass `A + B + C` and spins `√A`, `√C`,
  and the energy is positive iff that five-dimensional hole has no horizon.
- **The certified vacuum**: its universes are holes (`certified_holes`); a Hecke wave on the table is a universe of it for
  every curvature (`certified_waves`); the black-mirror equation with `H² = λ/3` has its horizon at `1/H`, between
  `2.06·10¹⁷` and `2.08·10¹⁷` (`certified_mirror`).

These are identities on one quadratic. They do not say the internal volume and the scale factor are the same field.

## 6. The energies are roots of the octonionic billiard (`WallLattice`, `RH.WallLattice`, 16 theorems)

Tom: "think about this more". The earlier joins use the potential's quadratic; this one uses its exponents. Near a spacelike
singularity eleven-dimensional supergravity is a billiard in ten logarithmic scale factors with walls the roots of `E₁₀`
([Damour–Henneaux](https://arxiv.org/abs/hep-th/0012172), [Damour–Henneaux–Nicolai](https://arxiv.org/abs/hep-th/0212256)). That is
the `𝕆` rung of the ladder in `RH.SelbergHalf.ladder_axes`; the even Weyl group is `PSL₂` of the integral octonions
([Feingold–Kleinschmidt–Nicolai](https://arxiv.org/abs/0805.3018)). Each energy term of the paper's eq. 4.15 is a wall
(`energies_are_walls`), and walls pair by `∑ wᵢw′ᵢ − (∑ w)(∑ w′)/9`.

- **The classical energies have norm 2** (`wall_gram`): curvature and the four fluxes, pairwise orthogonal except that
  curvature and the flux sourced by the five-planes pair to `−2`.
- **The five-planes are a null root** (`null_root`): curvature plus sourced flux is `δ`, null and orthogonal to all five,
  and the tension is `δ/2`.
- **Why the first balance is extremal** (`balance_parabolic`, `parabolic_pairing`): the product of the reflections in two
  norm-2 walls that pair to `t` has trace `t² − 2`; at `t = −2` it is parabolic, whose hole (`RH.ModularHole`) is extremal.
  `RH.DeSitterWell.first_balance_extremal` is that balance on the coefficients.
- **The lattice of walls is `E₈ ⊕ U`** (`split_gram`, `split_mem`, `split_span`), with the record's `cartanE8` and `δ` in `U`.
  The four fluxes are roots of that `E₈` with no part in `U`; the curvature is `δ` minus the sourced flux (`fluxes_in_E8`).
- **The four fluxes are code words** (`flux_words`, `flux_words_span`): on the cube `(space, F, X, V, Y, U, W, Z)` they are
  weight-4 words of `RH.OpenAIERH.Tensor.rmWord` and span the words that vanish at `Z`. The pairs exchanged by the paper's
  glides are antipodes (`glide_pairs`).
- **The certified minimum** (`stiff_direction`): its stiffest direction `RH.ReferenceWell.sV` is the curvature wall minus the
  sourced-flux wall.
- The magnetic energy of the `E8` wall has norm 1, half that of a root (`gauge_wall`). That is the ratio of short to long roots in
  `BE₁₀`, the billiard of the heterotic string (Damour–Henneaux); that the two agree is not proved here.

Prior art: real roots as fluxes and null roots as branes is
[Brown–Ganor–Helfgott](https://arxiv.org/abs/hep-th/0401053); null roots as the twisted-sector branes of `ℤ₂` orbifolds is
[Brown–Ganguli–Ganor–Helfgott](https://arxiv.org/abs/hep-th/0409037). Both were
seen as search results, not read in full. The computation for this vacuum is here; whether it is new was not established.

Limits: this classifies the exponents of the energy terms. It does not say that the vacuum is near a singularity, that
M-theory has an `E₁₀` symmetry, or that the `E₈` of the wall lattice is the gauge `E8` of the Hořava–Witten wall. That the
walls of the full theory generate `E₁₀` is taken from the literature. Quick tests: `scratch/check_roots.py`,
`scratch/e10_split.sage` (the splitting was found there; the Lean checks it).

## 7. The fluxes are Hurwitz units (`FluxQuaternion`, `RH.FluxQuaternion`, 50 theorems)

Tom: "keep going with the E8 connection"; "the paris are corners, shhet swap frobiues atkin leher".

- **Eight fluxes** (`kept_fluxes`, `flux_walls`): the quotient of the paper's eq. 2.17 keeps exactly the four-forms with one leg
  from each pair `(X, U)`, `(Y, V)`, `(F, W)` and the leg `Z`.
- **They are the Hurwitz units `½(1 ± i ± j ± k)`** (`flux_units`), and the three shears are `i, j, k` (`shear_units`). In the words
  of `RH.LadderSeam`, every flux is a `j = 0` corner (`flux_corner`) and every shear a `j = 1728` corner (`shear_corner`).
- **The swap.** Exchanging the members of each pair is `q ↦ q̄` (`swap_star`), which exchanges the roots of `X² − tr X + N`
  (`sheet_swap`). The four-cycle of directions `Y → F → V → W → Y` is conjugation by `1 + i` (`cycle_conj`), the Atkin–Lehner
  element at the ramified prime 2. **For every Hurwitz quaternion both are `q ↦ q²` modulo `1 + i`** (`swap_frobenius`,
  `atkinLehner_frobenius`), on a residue ring with the four elements `0, 1, ω, ω²` (`residues`, `residues_distinct`).
- **The reference energy uses one residue class** (`reference_fluxes`, `flux_residue`): its four fluxes are `≡ ω`, the other four
  `≡ ω²`. So the swap is not a symmetry of that energy: it carries its fluxes to the four that are not in it.
- **On the cube** (`corner_words`) the exchange of opposite corners complements each reference flux and fixes the glides' two
  sets of reversed directions. It also exchanges space with `Z`; the isometry of the walls is the exchange of the three pairs only.
- **The quotient inside `E₈`.** A wall is kept by both glides iff its quaternion is Hurwitz (`glides_hurwitz`); all others are in
  `(1 + i)⁻¹` times the order (`wall_dual`). The inversion at the five-planes acts by `(−1)^{(δ|w)}`, `δ` twice their tension
  (`inversion_null_root`), so on `E₈ = δ^⊥/δ` it is trivial and the reflection at the `E8` wall is the product of the two glides
  (`wall_reflection`).
- **The octavians.** `toOct` is an isometry of `δ^⊥/δ` onto the record's octavians (`oct_basis`, `oct_lattice`, `oct_kernel`,
  `oct_dot`); the fluxes are the eight units of real part `½` on the Hurwitz line (`flux_octavians`). Of the 240 roots each of the
  three reflections keeps 112, and together they keep 48 = 24 + 24 (`glide_counts`); in the quick test these are `D₈` and
  `D₄ ⊕ D₄`.
- **Curvature and sourced flux** are exchanged by the reflection in the stiffest direction (`stiff_swap`), by Turok's duality on
  the coefficients (`coefficient_swap`), and as the simple reflections of affine `SL₂` by the Atkin–Lehner matrix
  (`atkinLehner_affine`).
- **The wall's magnetic energies** (`wall_modes`): the flux wall has quaternion 0; the wall of the amplitude `b` is `½(i + j)`.

Prior art: that a `ℤ₂` quotient of M-theory acts on `E₁₀` through the imaginary root of its twisted-sector branes is
[Brown–Ganguli–Ganor–Helfgott](https://arxiv.org/abs/hep-th/0409037) (abstract); `inversion_null_root` is that relation computed for
the five-planes here.

Limits: these are statements about the lattice of energy exponents and the Hurwitz order at the prime 2. The Frobenius here is
that of the residue field at 2; the same statement at every prime, and at 167 on the field of `frob167`, is §8.
Quick tests: `scratch/e8_swap.py`, `scratch/e8_octavian.py`.

## 8. The sheet swap is Frobenius at every ramified prime (`RamifiedFrobenius`, `RH.RamifiedFrobenius`, 40 theorems)

Tom: "Prove it" (the statement of §7 at every prime, to reach `frob167`); "Build it on Lam0".

- **Every order, every prime** (`star_frobenius`): for a subring `O` of any `ℍ[ℚ, c₁, c₂]` with integral traces and norms,
  and a ring map `ρ` from `O` to a field of characteristic `p` whose kernel has traces in `pℤ`, `ρ(x̄) = ρ(x)^p`. Behind it:
  Frobenius permutes the roots of `X² − tr X + N` (`frob_root`), and its fixed points are the prime field (`fixed_intCast`).
- **The family `p = 4m + 3`**, on the tree's order `Λ₁` (`RH.Thesis.Ricci.CMOrders.Lam1`): the residue map `resid` onto
  `𝔽_p[i] = 𝔽_{p²}` is a ring map (`resid`, `resid_surjective`) whose kernel is FLT's `normIdeal Λ₁ p`, the prime `jΛ₁`
  (`ker_resid`, through `normIdeal_Lam1_vendored`); `j` has norm `p` and square `−p` (`jB_prime`). The sheet swap is
  Frobenius (`family_star`), and so is Atkin–Lehner: `j x = y j` with `ρ y = ρ(x)^p` (`family_atkinLehner`).
- **The family `p = 3m + 2`, `p` odd**, on the tree's order `Λ₀ = ℤ⟨1, (1 + i)/2, (j + k)/2, (i + k)/3⟩` of `ℍ[ℚ, −3, −p]`
  (`RH.Thesis.Ricci.CMOrders.Lam0`): the residue map `resid0` onto `𝔽_p[√−3] = 𝔽_{p²}` reads `re x + imI x · √−3` mod `p`; it is
  a ring map, onto (`resid0_surjective`), with kernel FLT's `normIdeal Λ₀ p` (`ker_resid0`, through `normIdeal_Lam0_vendored`);
  the sheet swap and Atkin–Lehner (`j x = y j`, `j² = −p`, `jA_prime`) are both `z ↦ z^p` (`family0_star`,
  `family0_atkinLehner`).
- **Which primes** (`ramified1`, `ramified0`, `maximal1`, `maximal0`, `covers`): both algebras are definite and ramified
  exactly at `p` (`RH.CdData`), and both orders are maximal there (`RH.MaximalLam1`, `RH.MaximalLam0`). With the Hurwitz order at 2, the two families reach every prime `p` with `p % 12 ≠ 1`.
- **At 167** (`frob167_frobenius`): `Λ₁` at `m = 41` is maximal (`RH.Order167.isMaximalOrder_Lam1_41`); its residue map
  lands on `RH.SupersingularJ.F = 𝔽₁₆₇[i]`, the field of the fifteen supersingular `j`-invariants; there the sheet swap and
  Atkin–Lehner are `z ↦ z¹⁶⁷`, which permutes the fifteen as `frob167` (`RH.SupersingularJ.frob_pow`).

The case `p = 2` is `RH.FluxQuaternion.swap_frobenius` on the Hurwitz order.

Limits: `star_frobenius` takes the residue map as input. It is constructed here for `p ≡ 3 mod 4`, for odd `p ≡ 2 mod 3`
and, in §7, at 2; §9 adds every `p ≡ 1 mod 4`. At 167 the join is one field and one
automorphism: the sheet swap on the order's residues and `frob167` on the `j`-invariants are the same `z ↦ z¹⁶⁷` on
`𝔽₁₆₇[i]`. That the fifteen cells are the ideal classes of `Λ₁` with Atkin–Lehner acting on classes as `frob167` is
Deuring's correspondence, the open input of `RH.Thesis.Bridge167`; it is not proved here.

## 9. Pizer's order at `p ≡ 1 mod 4`, and every prime (`PizerOrder`, `RH.PizerOrder`, 38 theorems)

Tom: "Build it" (a maximal order and its residue map at the primes `≡ 1 mod 12`). The order built covers all `p ≡ 1 mod 4`.

- **The data** (`Data`): integers `q, c, s, t` with `q + 1 = 4s`, `q > 0`, `qt = pc² + 1`, and `−q` not a square mod `p`.
- **The order** `O = ℤ⟨(1 + j)/2, (i + k)/2, (j + ck)/q, k⟩` in `ℍ[ℚ, −p, −q]` (Pizer, Prop. 5.2): its product table is integral
  with `s` and `t` where Pizer divides (`comb_mul`), so it is an order (`isOrder_O2`).
- **Maximal** (`isMaximalOrder_O2`): an order `Λ ⊇ O` has integral traces against `O`, so `i x ∈ O` for `x ∈ Λ` (`dual`);
  `p` divides the norm of `i x`, and an element of `O` with norm divisible by `p` is `i z`, `z ∈ O` (`prime_dvd_norm`,
  `dvd_of_sq`, `mul_iQ`); so `x = z` (`iQ_cancel`).
- **The residue map** `resid2 : O → 𝔽_p[√−q]` reads `re x + imJ x · √−q`; it is a ring map onto (`resid2_surjective`), with
  kernel the elements of norm divisible by `p`, the prime `iO` (`ker_resid2`). The sheet swap and Atkin–Lehner (conjugation
  by `i`, `i² = −p`) are `z ↦ z^p` (`pizer_star`, `pizer_atkinLehner`).
- **The data exist at every `p ≡ 1 mod 4`** (`exists_data`): a non-square `n` mod `p`, a prime `q ≡ 3 mod 4` with `q ≡ n mod p`
  by Dirichlet's theorem (Mathlib's `Nat.forall_exists_prime_gt_and_modEq`), then quadratic reciprocity makes `−p` a square
  mod `q`, which gives `c`.
- **Every prime** (`frobenius_every_prime`): at 2 the Hurwitz order (maximal, `RH.CdBalance.isMaximalOrder_hurwitzOrder`;
  conjugation is `q ↦ q²` mod `1 + i`), at `p ≡ 3 mod 4` the order `Λ₁`, at `p ≡ 1 mod 4` Pizer's order; in each a maximal
  order whose residue map onto `𝔽_{p²}` carries conjugation to `z ↦ z^p`.

Quick test (`scratch/pizer_order.sage`, output `pizer_order.out`): the product table in `p, q, c`, and for `p = 13, 17, 73, 37,
61` the order has discriminant `p` and the algebra is ramified at `p` only, as Sage computes them.

Limits: for Pizer's algebra `ℍ[ℚ, −p, −q]` FLT's `IsDefiniteRamifiedExactlyAt` is not proved here (it is for `Λ₁`, `Λ₀`:
`ramified1`, `ramified0`); it is `RH.OggShtuka.isDefiniteRamifiedExactlyAt_pizer` in `plans_2026-12-23/deuring_bridge/`.
The order is maximal and its residue ring at `p` is `𝔽_{p²}`, which Sage confirms on five primes.

## 10. The quantum numbers of the fluxes (`FluxQuantumNumbers`, `RH.FluxQuantumNumbers`, 5 theorems)

Tom: "Quantum numbers", "Yeah go for it".

- **Each flux** `u = ½(1 + ε₁i + ε₂j + ε₃k)` (`quantum_numbers`) carries three parities `εₐ = ±1` (which member of each corner
  pair is a leg), a `ℤ₃` charge `Q` with `u ≡ ω^Q` modulo `1 + i` (`ω = ½(1 + i + j + k)`, `𝔽₄^× = {1, ω, ω²}`), `Q = 1` exactly
  when `ε₁ε₂ε₃ = 1` (`parity_sector`); `u + ū = 1`, `u ū = 1`, so `u, ū` are the two roots of `X² − X + 1`, and `u³ = −1`.
- **The swap** of every corner pair is `u ↦ ū`, which is `u²` modulo `1 + i` (Frobenius), and sends `Q` to `3 − Q`
  (`swap_sector`).
- **The vacuum is the sector `Q = 1`, picked by the curvature** (`curvature_selects`): its four fluxes are the sourced flux
  (pairing `−2` with the curvature wall) and the three fluxes orthogonal to the curvature wall; the four of `Q = 2` pair to
  `±1`. The curvature reflection times a flux reflection is then parabolic, of order 2 (`j = 1728` corner) or of order 3
  (`j = 0` corner) (`corner_types`, with `RH.WallLattice.twoReflections_spec`).

Limits: this explains the vacuum's charge sector from the paper's choice of twist (the curvature wall); it does not derive
the twist. The quantum numbers are those of the energy exponents on the billiard's walls.

## Quick test (`scratch/check_wells.py`, output `check_wells.out`; not a receipt)

- The angle window against direct minimisation: 200,000 random wells, `n = 1..9`, no mismatch.
- The paper's minimum recomputed from its fluxes, radii and shears: `V/M₄⁴ = 7.03·10⁻³⁵`, `H₄/M₄ = 4.84·10⁻¹⁸`, as printed.
  With the shears at zero it is `1.02·10⁻³⁴`; the shears lower it by about a third.
- At that point, shears at zero: `AC/B² = 0.25108`, `sin θ = 0.0655`, inside `sin θ < 1/7`.
- First primes with a trace in the window at `n = 6`: `(43, 13)`, `(73, 17)`, `(101, 20)`. `(43, 13)` and the miss
  `(31, 11)` are `window_at_43`.

## What is not proved

- Nothing here proves that the M-theory vacuum exists. The paper's own claim is conditional on source matching and power
  counting, and those estimates (its §5 and Appendix C) were read, not checked.
- `exists_deSitter_minimum` is about the reference potential. It does not cover the inhomogeneous modes, the corrections or
  the three compact angles, which are flat at this order. The paper's Hessian table (its Table 1) was not recomputed.
- The window of §1 is for the radial ray of the reference potential at fixed shape with the shears at zero (eq. 4.19).
- The join of §1 is an identity of quadratics. The paper says nothing about primes, and no map from the compactification
  to a curve is claimed.
- Taken from the paper as inputs: the curvature `−½(NF/XY)²`, the charge `N c₀ = −32`, the wall condition (flux period =
  Chern–Simons period), the trace conversion in `E6 ⊂ E8`, the equality of the `3 × 3` integral with the period in a
  periodic frame (its Appendix A.2), and `2h ≡ −1/3`, `3h ≡ 1/2` on the smaller cycle.
- The authors' own Lean and Python were not fetched. `wall_period` was proved here from their eqs. 2.33–2.38.

## Attack points

- The hole of the certified point: bounds on the radial coefficients at the minimum, so that `vacuum_regime` applies to it.
- The curvature input from the metric (2.15), so that `A` in the potential has no input left.
