# The dictionary

The same object under three names: number theory, gravity, gauge theory.

[The record](README.md) · [The front page](../../README.md)

Drawn on the site: [Overview](https://latticedefect.github.io/unified-field-lean/overview.html).

Every row is an identity proved in Lean. Nothing here is an analogy.

| Number theory | Gravity | Gauge theory | Lean |
|---|---|---|---|
| Hecke polynomial `X² − λX + q`, Frobenius roots `α, β` | horizon equation of the Kerr hole `M = λ/4`, `a = √q/2`, and of the anti-de Sitter hole in every dimension | Ihara factor `1 − λu + qu²` of the hopping operator | `kerrDelta_hole`, `horizon_is_hecke_factor`, `ihara_factor_hopping` |
| trivial eigenvalue `q + 1` | Hawking–Page point; the two ergosurfaces close | the vacuum; critical hopping `1/(q + 1)` | `hawkingPage_is_vacuum_boost`, `ergo_photon`, `hopping_at_pole` |
| the pole of `ζ`; the photon, with Hecke eigenvalue `p + 1` | the ample class: the one positive direction of a Hodge form; `U ⊕ E8(−1)` has signature `(1, 9)` | | `rh_iff_weilHodgeIndex`, `lattice_signature_1_9`, `poleMoment_heckeW` |
| Ramanujan's bound `λ² ≤ 4q` | no two real horizons; below the coldest hole; inside the light cone; vacuum energy not negative | every cusp mode below the area law | `ergo_outside_iff_ramanujan`, `ramanujan_le_hecke`, `re_half_iff_confined`, `vacuum_regime`, `cusp_below_wilson` |
| `λ = 2√q cosh m`; the Satake angle | `cosh m`, `sinh m` are the left and right temperatures; the rotation `Ω` is the potential of the charge | an imaginary chemical potential for the charge, exactly under Ramanujan's bound; colour triality | `ramanujan_iff_imaginary`, `potential_temps`, `hawking_unique_min`, `flux_triality` |
| `Re s = ½` | the cold hole; the fixed point of the horizon swap | left temperature least | `cold_rung_wired`, `cold_kerr_fixed_point`, `twoPi_tL_rpow` |
| `s ↦ 1 − s`, `α ↦ q/α` | exchange of the two horizons; small and large hole; the two sheets of the universe | | `kerr_inversion`, `hecke_exchange`, `turok_swap_is_inversion` |
| `½ log q` | the rapidity: temperatures `cosh η`, `sinh η`; the angle where the ergosurfaces meet | the coupling with Wilson weight `sech η`; string tension `log((q + 1)/(2√q))` | `photon_temps`, `couplingStar_spec`, `tension_one_couplingStar` |
| Hecke operator `T_p`; `T_{p^k}` | sum over the degree-`p` covers of a solution of Einstein's equations | Clebsch–Gordan; the spin-`k/2` character of a Wilson loop | `coverOp_eq_heckeOp`, `clebschGordan`, `heckeSeq_satake` |
| the Euler factor `(1 − λ_p x + p x²)⁻¹`; the Euler product | the sum of a wave over the covers of `p`-power degree of a universe, with poles at the hole's horizons; the product over the primes of those sums | | `cover_euler`, `euler_pole_iff_horizon`, `cover_product` |
| `ζ(s)` | the lag between a prime's two clocks, multiplied over the primes | area transform of Yang–Mills on a torus, `Γ(s)ζ(2s)`; genus `g`: `ζ(2s + 2g − 2)` | `lag_product`, `mellin_ymTorus`, `mellin_ymGenus` |
| a zero `½ + iγ` | the hole of mass `½` spun past extremal, `a² = ¼ + γ²` | a zero of the gauge theory's area transform | `zero_rest_hole`, `ymTorus_zeros_on_line` |
| the band `2√q < λ < q + 1` between Ramanujan's bound and the trivial eigenvalue; `½ < s < 1` | hysteresis: two wells, the hole's above thermal AdS; the jump `1/(d − 1)` in the slope of the free energy at Hawking–Page | the confined phase and the deconfined hole both wells; the Polyakov loop massless at the top | `band_eq`, `window_is_strip`, `latent`, `ladder_loop` |
| the gap below the trivial eigenvalue | boost against rotation, `2√q(cosh η − cos θ)`; the share Penrose can mine | the mass gap of the transfer operator; the area law at strong coupling | `gap_eq`, `mined_eq_stiffness`, `transfer_hasRatio`, `wilson_area_strong_su` |
| Maaß forms on `PGL₂(ℤ)\ℍ` | the states of a universe near its singularity | | `RH.GravityLaw.Root.RootI`, `exists_hecke_wave` |
| `E8`; 691 at rank 16 | the fluxes of a de Sitter vacuum | `E8` as four colours; the parity rule of flux at a face | `fluxes_in_E8`, `e8_glue`, `four_cubes_glue`, `rank16_genus_law` |
| the even unimodular lattices of rank 8, 16, 24: one, two, twenty-four classes | the states of the vacuum at that rank; the one with no roots at rank 24 is the densest packing | the walk between the two states of rank 16 has gap `691 t(p)`, `405 t(p)` the number of neighbours of one in the class of the other; roots are the charged states | `niemeier`, `niemeier_optimal_iff`, `massGap16_of_ward` |
| the elements of norm `p` in the Gaussian integers, the Hurwitz quaternions and `E8`: `4(1 + χ₄(p))`, `24(p + 1)` for odd `p`, `240(p³ + 1)` | the change at 2 at ranks 2, 4, 8, each the restriction of the next, balanced at infinity | SU(2) with Hurwitz plaquettes: the torus's partition function in the Hecke eigenvalues of level 2 | `two_squares_count`, `card_S_prime`, `rE8_eq`, `cd_ladder_two`, `hurwitz_torus` |
| Kneser's neighbour step at `p`: the change of the shtuka | a Lorentz boost of rapidity `log p` between two shears; the photon's hole at `q = p²` between two extremal holes; curvature against flux | the Lorentz shift of the Yang–Mills Minkowski space | `map_nbrIso`, `step_holes`, `balance_shear`, `boostU_shift` |
| the two legs of the shtuka, `p` and `∞` | the step is rational, integral away from `p`, and not unitary at infinity, where the boost stretches the plane by `p` | unipotent, Levi element `(p, 1)`, unipotent in the unitary group of the proof of GRH | `spStep_moves`, `spStep_frame_int_at`, `spStep_not_adapted_inf` |
| the number of `p`-neighbours of an even unimodular lattice | `pᵏ Σ 2 cosh(j log p)`: the traces of the boosts of rapidity `j log p` | the lines on the quadric `L/pL` | `nbSet_boosts`, `kneser_of_line`, `quadric_count` |
| an isogeny of degree `p` and its dual | half a step each: the height pairing scaled by `p`, rapidity `½ log p` | a Brandt entry: sub-ideals of norm `ℓ`, kernels of order `ℓ` | `canon_velu_odd`, `velu2_isDualPair`, `three_counts` |
| the rank of `E(ℚ)`; for a wave within Ramanujan's bound, its central order | minus the residue of the excess of the primes' densities (Hohenberg–Kohn) | | `rank_density_curve_unconditional`, `wave_rank_residue`, `hohenberg_kohn` |
| the Frey curve of `a + b = c`; Szpiro | the sheet quotient of the universe's time torus | | `frey_is_sheet_quotient`, `frey_szpiro_legs` |
