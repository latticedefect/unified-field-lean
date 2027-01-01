# One curve, all primes, one fluid — 2027-01-01

Item 43 of `dag/plans/2026-12-31_emad_physics_list.md`: the open end of join 809 (`Jan01/FrictionJoin/NOTES.md`, "Left" 1).

## Found (searched before any Lean)

| idea | what ours has, Lean name and file | what was missing |
|---|---|---|
| viscosity of the Hecke gas, `(c²/r)⟨v²⟩(q+1)/(q+1−λ)` | `RH.Friction.family_eigen`, `family_points`, `family_mixes`, `walk_step`, `exists_echo`, `kinetic_limit` (`Jan01/FrictionJoin/Networks.lean`, `Streams.lean`) | the curve: `family_points` takes the eigenvalue as a trace as a hypothesis |
| Ramanujan's family at every prime level | `RH.FltInputs.ramanujan_every_level` (`Dec23/FltInputs/EveryLevel.lean`); `RH.Friction.viscosity_every_level_free` | — |
| one eigenvector of every `B(ℓ)` | `RH.BrandtCommute.eigenform_every_level`, `B`, `Good`, `B_comm`, `B_col` (`Dec30/BrandtCommute/`) | which curve's eigenvalues |
| Brandt eigenvalue is a `T_ℓ` eigenvalue (JL, curves → forms) | `RH.Physics.brandt_hecke_exact_every_level`, `brandt_kill_every_level` (`Dec29/RHPhysics/HeckeLattice.lean`); `jl_every_level` (`Dec31/JLEveryLevel`); `jl167_joint` (`Dec31/JL167`) | forms → curves at general `p` (record: `docs/record/jacquet-langlands.md` "Open") |
| `dim S₂(Γ₀(p)) + 1 = #nodes`; one wave at 11 | `RH.RootTriangle.waves_add_one`, `nodes_formula`, `first_wave`, `nodes_eleven` (`Dec31/RootTriangle/OneNode.lean`) | 17 and 19 |
| Eichler's trace formula | `Jan01/EichlerTrace/` (join 807) | not needed here |
| modularity with level | OpenAI `LT.modularity : XL.Modularity`, `XL.Classic.Atlas.StrongAt` (cusp form on `Γ₀(N)`, `Score`, level from reduction) (`Ports/OpenaiErh/OAI/NumberTheory/RankCircuits/XL/`) | that `N = p` for conductor `p`; `a_ℓ` as the trace of `T_ℓ` |
| `q`-expansion of `T_p` | Fermat tree `UpperHalfPlane.qCoeff_heckeT`, `ModularForm.coeffHeckeT_apply`; used in `RH.EichlerLink.heckeTLin_eq_smul` (`Dec25/EichlerLink/Eigenform.lean`) | — |
| `#E(𝔽_ℓ) = ℓ + 1 − a` | Mathlib `WeierstrassCurve.localPolynomial`; `RH.OneFrobenius.count_eq_mass_deficit` | — |
| rank on the densities | `RH.DensityFunctional.rank_density_curve_unconditional`, `exists_presentation`, `Presentation.residue_entire`, `order_curveL_eq_finrank` (`Dec24/DensityFunctional/`) | which densities (`√ℓ c_ℓ = a_ℓ`) |
| RH for `L(E,s)` | `RH.DensityFunctional.curveL_zero_re_eq_one` (`WeakBSDApplied.lean`) | its join to the partial Euler products (Goldfeld) |
| Goldfeld / Kuo–Murty, partial products | `DeepRHCentre`, `density_centre_asymptotic` (`Dec28/DensityFabric/DeepCentre`, named hypothesis); `dag/plans/2026-12-31_conrad_found.md` | not used; the growth of `Π #E(𝔽_ℓ)/ℓ` stays open |

Searches: `scripts/search_tree.sh find` modularity, jacquet, eigenform (`@eigenform`); `rg` over Vendor, Ports, docs, dag/plans for
`jl167_joint|JL_every|EichlerTrace`, `heckeTLin.*qExpansion|qCoeff_heckeT`, `finrank ℂ (CuspForm`, `localPolynomial`, `Atlas`, `StrongAt`,
`goldfeld`, `conrad`, `11a|X₀(11)|level11`, `strictPeriods_Gamma0`. Not found is the result of these searches, not a proof of absence.

## His files, read whole (github.com/emad-ii/physics, `Derivations/`)

| file | what it proves | verdict |
|---|---|---|
| Transport | two-speed exchange gas: semigroup, generator, `clock_unique`, slow branch, `shear_limit` to viscosity `c²/(2r)`, shear solves Navier–Stokes | taken in join 809 (`RH.Friction.two_streams`, `kinetic_limit`); nothing new here |
| KineticFlow | quartet response, one-period energy selection, on-shell Pauli gain−loss, collision invariants are affine in the gap, entropy sign | fermion kinetics; no curve; nothing for this item |
| CollisionOrbit | the thermal pulse on a quartic CAR transition: orbit, `finite_pulse`, kinetic derivative, one-body data blind to the derivative (`loss`), entropy rate ≥ 0 | same; not for us here |
| BeatSpectrum | heat coefficients as limits of ratios of CAR contrasts (`ratio_limit`, `heat_iff`, `all_modes`) | his round-sphere heat; not for this item |
| BeatMass | reference frequency = gap of the five modes; integral of the profile | not for us |
| AdvectedFlow | tracial autocorrelation of a band, moving Taylor–Green vortex | viscosity a free number (join 809 "Not taken") |
| ResolvedTransport | stationarity of occupations, `binary` (Pauli balance iff gaps balance), `collision_test`, Taylor–Green, `viscosity_iff` | same |
| RotatedTransport | nonselective readout, `diffusion` to `decay(δ²t)`, `half_beat`, `swap_iff` | Zeno/diffusion of a two-mode contrast; not for this item |
| HiddenTransport | the nine hidden curvature coordinates in a parallel frame; `silent`, `free` | gravity jets; not for this item |
| FlowSymmetry | flow symmetry + pair moments characterise KMS (`clock_and_pairs`, `universalClock`) | thermal uniqueness; not for this item |

None of his files is about curves; the item is number theory on our side. Nothing of his is new here.

## Built (all `propext, Classical.choice, Quot.sound`)

- `Modular.lean`: `PrimeConductor`, `pts`, `lp_good`, `lp_mult`, `atlas_good`, `atlas_mult`, **`level_eq`** (the form of a curve of
  conductor `p` is on `Γ₀(p)`), `atlas_coeff_one`, `atlas_coeff_prime`, `qCoeff_of_score`, **`qCoeff_heckeT_one`**, **`curve_form`**.
- `Eigen.lean`: `qCoeff_smul`, `form_ne_zero`, **`hecke_eigenvalue`**, **`curve_eigenvalue`**, **`curve_speeds`**, `speeds_eleven`.
- `Levels.lean`: `finrank_of_nodes`, `finrank_seventeen`, `finrank_nineteen`, `speeds_seventeen`, `speeds_nineteen`.
- `Fluid.lean`: `real_eigen`, `walk_eigen`, `meanSq_eq`, **`curve_fluid`**, `viscosity_product` (algebra).
- `Eleven.lean` (coordinator's request, same day): `val_Δ_le_minimal` (Mathlib's chosen minimal model has `|Δ|` at least that of any
  integral model), `goodReduction_of_unit`, `val_Δ_minimal` (with `c₄` a unit the change of variables has `|u| = 1`), `multReduction_of_c₄`,
  **`primeConductor_of`** (integer model, `Δ = ±p`, `p ∤ c₄` ⟹ conductor `p`), the curves `e11 : y² + y = x³ − x²` (11a3, `Δ = −11`,
  `c₄ = 16`), `e17 : y² + xy + y = x³ − x² − x` (17a4, `Δ = 17`, `c₄ = 33`), `e19 : y² + y = x³ + x² + x` (19a3, `Δ = −19`, `c₄ = −32`),
  **`conductor_eleven`**, `conductor_seventeen`, `conductor_nineteen`, and **`fluid_eleven`**, `fluid_seventeen`, `fluid_nineteen`:
  `curve_fluid` with no hypothesis left. Searched first: Mathlib `EllipticCurve/Reduction.lean` (only the definitions and the
  good/multiplicative/additive trichotomy), `VariableChange.lean` (`variableChange_Δ`, `variableChange_c₄`), `rg` over Vendor, Ports, FLT,
  Definitions, Theorems for `HasGoodReduction|HasMultiplicativeReduction|IsMinimal ℤ_|.minimal`. **Found only after the proof was written:**
  OpenAI's `IntegralEquation.isMinimalByScaling_of_semistable` (`Δ` or `c₄` a unit ⟹ minimal) and `isMinimal_of_integral_variableChange`
  (`Ports/OpenaiErh/OAI/ArithmeticGeometry/WeierstrassCurve/IntegralEquation/Minimal.lean`): the same fact in their framework. Ours is a
  40-line direct proof on Mathlib's `minimal`; the two could be joined by name.
- `Rank.lean`: `den_zero_good`, **`rank_of_counts`**, `rank_of_fluid` (restatement).

## Verdict

(1) **Real, proved at the levels with one wave (11, 17, 19), every curve of that conductor, every prime `ℓ ≠ p`, by theory.** The link
that was missing for these levels is not the converse of Jacquet–Langlands: the tree's direction (curves → forms) plus `dim = 1` plus the
form's first coefficient is enough. At `37` and beyond the converse direction (or multiplicity one on the network) is the missing link and
is not built.

(2) The product identity is algebra once (1) and the fluid are joined; said so.

(3) The rank is minus the residue of the excess of densities `c_ℓ = a_ℓ/√ℓ` at almost every good prime (`rank_of_counts`), so of
`c_ℓ = (ℓ + 1)(1 − 1/η_ℓ)/√ℓ` in the viscosities. The growth of `Π η_ℓ` (BSD's first form; Goldfeld with RH for `L(E,s)`) is not proved.

## Left

1. Forms → curves at general prime level (multiplicities), to have the speeds of every curve of prime conductor (37a, 37b, …).
2. Done in `Eleven.lean` for 11a3, 17a4, 19a3. The classical 11a1 (`Δ = −11⁵`) would need `|Δ_min| = |Δ|` at 11, which `val_Δ_minimal`
   gives (`11 ∤ c₄ = 496`); not written.
3. Goldfeld: RH for `L(E,s)` (in the tree) and the growth of `Π_{ℓ≤x} #E(𝔽_ℓ)/ℓ`, i.e. of `Π η_ℓ`; Mertens for `Π (1 + 1/ℓ)`.

Vendor.lean lines (not added by this agent):

    import Vendor.Whole.Jan01.CurveFluid.Axioms
