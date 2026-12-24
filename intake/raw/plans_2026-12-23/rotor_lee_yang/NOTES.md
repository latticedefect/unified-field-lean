# rotor_lee_yang: Lee–Yang for rotors coupled by a Hecke operator (2026-12-23)

Tom, 2026-12-23, with the link https://hexagonmath.org/2612.05780v1: "does this help our lee yang work?", "Add the Hecke join",
"Start the proof",
"Prove RotorDecay", "Build the SU(2) join", "Build step 1" (the 4D action with one direction of links free).

The Lean is in the tree: `Vendor/Whole/Dec23/RotorLeeYang/`, modules `Vendor.Whole.Dec23.RotorLeeYang.*`, namespace
`RH.RotorLeeYang`, imported by `Vendor.lean`. `Axioms.lean` here prints the axioms of its 388 theorems into `axioms.out`: all
`[propext, Classical.choice, Quot.sound]` or fewer.

## Source

I. D'Ambrosio, "Partition function zeros of ferromagnetic classical rotors with any number of components are purely imaginary",
hexagon:2612.05780v1 (22 December 2026, CC BY 4.0, 21 pp.), read in full from its LaTeX. Its page says: text primarily
AI-generated, no part checked and understood by a human. Its Lean is at
`github.com/Nth-Research-Collective/research`, `projects/lee-yang-rotors/lean` (commit 85a81da1; Lean 4.32.2, Mathlib v4.32.2;
12,725 lines): a text search finds no `sorry`, `axiom` or `native_decide`. **It was not built here**, and nothing of it is copied:
its written proof was the map, and the definitions and proofs in this folder are written for this tree. Of its Lean only the
statement file and the check file were read.

## What the record had before this folder

Tom, 2026-12-23: "Check the rotor and genus g work too". Searched after building, over every `*.lean`, `*.md` and `*.tex` in `Vendor`, `Ports`, `Theorems`, `Definitions`,
`intake/raw` (the submissions and the thesis included), `.lake/ym_gap/YMGap`, `dag`, `docs`, `paper`, `literature`: Lee–Yang, rotor, n-vector, O(N), multicomponent, Dunlop, Lieb–Sokal,
XY, Heisenberg, ferromagnet; Grace, Walsh, Szegő, apolar, Asano, Lie ball, stable polynomial; exponential decay, clustering, Dobrushin, correlation, three lines, Harnack; `S³` or unit
quaternions with Haar measure.

| Here | Before |
|---|---|
| spins with `D ≥ 2` components | not found; Lee–Yang was there for Ising spins, `D = 1`: `RH.Ruelle.NSpinFull`, `RH.HeckeLeeYang.leeYang_circle` |
| a Hecke operator as a ferromagnet, with Lee–Yang for it | `RH.HeckeLeeYang` (Ising), and the thesis's remark that `B₂(p)` is one (`intake/raw/thesis_rh/RH_PROOF_PATH_2026-09-11.md`, row 1); the step to rotors is what this folder adds |
| `rotorDecay` | not found; other decay theorems are for the Wilson action at small coupling and no field: `ym_gap`'s `TimeClustering`, `PlaquetteWeightClustering` |
| `map_sphereMap`, `integral_isometry` (the sphere's measure is invariant under rotations) | the same fact in `Ports/OpenaiErh/OAI/Probability/Perceptron/Sphere/SphereIsometryMap.lean` (`sphereIsometryMap_preserving`) and `intake/raw/lattice_collab/src/formal/modern/SphereMeasure.lean` (`sphereRotation_measurePreserving`) |
| `map_toSU` (Haar measure of `SU(2)` is the uniform measure of `S³`) | in Hopf coordinates, in the tree: `hopfIntegral_eq_integral_sunHaar` (`Seth/YMCentre/Compactified/HopfHaarUniqueness.lean`) |
| `grace`, the heat flow, `su2_leeYang`, `wilson_oneDir` | not found |

## What is proved

| Theorem | Statement |
|---|---|
| **`leeYangRotors`** | for every `D ≥ 2`, every finite set of rotors, `J x y = J y x ≥ 0`, `c ≥ 0` and unit vector `e`, the zeros in `z` of the partition function in the field `z c_x e` are purely imaginary; no hypothesis |
| `hecke_rotor_zeros'` | so for every reciprocal gluing `B ≥ 0` and every `β ≥ 0`: every Hecke operator of every genus |
| `grace` | a polynomial homogeneous in `(X₀, X)` with no zero on the cone over the closed Lie ball has a mean over the real sphere that is not zero |
| `heat_closure`, `no_first_zero` | the heat flow on the sphere creates no zeros in the Lie ball |
| `flux_row_le` | the row sums of `β · flux` are at most `β N` for weights in `[0, 1]` and rows of `B` at most `N` |
| **`rotorDecay`** | for every `D ≥ 2`, `K` and compact `C ⊂ {Re z > 0}` there are `A, μ > 0` such that for every finite set, `J ≥ 0` symmetric with row sums at most `K`, and uniform field `z ∈ C`, the truncated correlations at distance `d` are at most `A e^{-μ d}`; no hypothesis |
| `hecke_rotor_decay'` | so for the rotors on the classes of a genus, with `A, μ` depending on `D, β, N, z` and not on the number of classes |

`LeeYangRotors` is the paper's Theorem 1.1, second part (`Challenge.Thm_1_1_b`), and `RotorDecay` its Corollary 1.5(c)
(`Challenge.Cor_1_5_c`): each is its statement at `Type`, by `Iff.rfl` in Lean on our pin against the paper's statement file, and
`leeYangRotors` and `rotorDecay` were accepted there as proofs of `Challenge.Thm_1_1_b` and `Challenge.Cor_1_5_c`.

`RH.HeckeLeeYang.leeYang_circle` is the statement for Ising spins (`D = 1`). A Brandt matrix `B(p)` has rows summing to `p + 1`
and weights `1/w_i ≤ 1`, so at a fixed prime the rate of `hecke_rotor_decay'` is one for every level.

## The join to the gauge group: spins in `SU(2)`

`D = 4` is the group: `toSU` sends the unit sphere of `ℝ⁴` onto `SU(2)`, `½ Re tr (toSU s · (toSU t)⁻¹) = s · t` (`halfReTr_toSU`), and it
carries the uniform measure of the sphere to `StatementsV3.sunHaar 2`, the Haar measure of the Yang–Mills files (`map_toSU`: left
multiplication by a group element is a rotation of the sphere, and Haar measure is unique). So the two theorems hold for spins
`U_x ∈ SU(2)` coupled by `J x y · ½ Re tr (U_x U_y⁻¹)`, `J ≥ 0`, on any finite set.

| Theorem | Statement |
|---|---|
| **`su2_leeYang`** | in the field `z c_x · ½ Re tr (U_x E⁻¹)`, `c ≥ 0`, `E ∈ SU(2)`, every zero has `Re z = 0`; no hypothesis |
| **`su2_decay`** | in the uniform field `z · ½ Re tr U_x`, `z` in a compact set of `Re z > 0`, the truncated correlation of `½ Re tr (U_x A⁻¹)` and `½ Re tr (U_y B⁻¹)` is at most `A₀ e^{-μ d}`, with `A₀, μ` from the row sums of `J` and the set only; no hypothesis |
| `hecke_su2_zeros`, `hecke_su2_decay` | both for `SU(2)` spins on the classes of a genus, one rate for every genus at a fixed degree |
| `plaquette_zeros`, `plaquette_real` | `∫ exp (z · ½ Re tr U) dU` has only imaginary zeros; at real `z = β` it is `YMCentre.Toy2D.Zβ β` |
| `timeAction_eq` | with time links equal to one, `-β ∑_t RH.TransferOperator.timeAction` over consecutive slices is the pair energy of such a ferromagnet on the spatial links, up to a constant |
| `slices_leeYang` | so with those plaquettes alone, for every `β ≥ 0`, side `L` and number of slices, every zero in a uniform field on the spatial links has `Re z = 0` |

What it does not cover. The spatial plaquettes couple four links, not two, and are not in `slices_leeYang`; without them the spatial links
are independent chains in time, one for each link, so the statement is about a one-dimensional model and says nothing about the 4D gap.
The field on the links is not gauge invariant, and the decay needs it to be nonzero.

### The whole 4D action with one direction of links free (`SU2Wilson`)

On the torus `(ℤ/L)⁴` set the links of three directions equal to one and leave the links `V x` of the direction `ρ` free. No plaquette of
`StatementsV3.wilsonAction 2 L β` is dropped: one in the plane of `ρ` and `ν` is `V x · V(x + e_ν)⁻¹`, one in two other directions is `1`.

| Theorem | Statement |
|---|---|
| **`wilson_oneDir`** | `−wilsonAction 2 L β` of that configuration is the pair energy of `SU(2)` spins on the sites, coupled between neighbours in the three directions other than `ρ`, up to a constant; every `L`, `L = 1, 2` included |
| **`wilson_dir_leeYang`** | for every `β ≥ 0`, `L`, `ρ`: every zero in a field `z c_x · ½ Re tr (V x E⁻¹)`, `c ≥ 0`, has `Re z = 0` |
| **`wilson_dir_decay`** | in the uniform field `z`, in a compact set of `Re z > 0`, the truncated correlations are at most `A₀ e^{−μ d}`, `d` the distance on the torus in the three directions, with `A₀, μ` that do not depend on `L` |
| `wilson_dir_layers` | links with different `ρ`-coordinates are uncorrelated: the model is `L` copies of a three-dimensional one |

What it does not say. Three directions are held at one, not integrated: it is a statement on part of the configurations. The decay needs a
nonzero field; without it this three-dimensional rotor model is expected to order at large `β`, so its decay is not the gap of the gauge
theory. With two directions free the plaquettes in their plane have four free links, and there the statement itself fails for this field (next section).

### Four free links: a field on the links fails, the flux glues

**A uniform field on the links.** For one plaquette with all four links free, `Z(β, z) = Σ_d c_d(β) c_d(z)⁴ / d³`, `c_d(z) = 2 d I_d(z)/z`. At
`z = it` every term is `≥ 0`, since `i^{4d} = 1`, and not all vanish, since `J_1` and `J_2` have no common zero `t ≠ 0`: so for every `β > 0` no
zero is imaginary. The zeros exist and are off the axis: the first at `0.960 + 2.918i` for `β = 1`, `1.120 + 2.570i` for `β = 3` (quick test,
`scratch/plaquette_link_field.py`, the formula checked against sampling). Not in Lean. So the rotor theorems stop at two free links per plaquette
in this variable, by the statement and not only by the method.

**The flux through the plaquettes.** Its gluing is in the tree: characters across a shared link, `RH.MigdalJoin.migdal_torus` and, with a
unit of 't Hooft flux, `migdal_torus_twisted`. What it does to the zeros:

| Glued surface | Zeros in the complex coupling `β` |
|---|---|
| open sheet, any number of plaquettes | `Zβ^A`: all imaginary (`plaquette_zeros`) |
| torus, `A ≡ 0 mod 4`, no flux; torus, `A ≡ 2 mod 4`, one unit of flux | none imaginary: every term `(±1)^k W_k^A` is `≥ 0` at `β = it` |
| cube (closed surface of six plaquettes), no flux | 12 of 24 on the axis in `|Re β| < 14`, `0.3 < Im β < 14.6` (quick test, `scratch/flux_glued_zeros.py`) |

So in the coupling the gluing carries until the surface closes. **In the area it carries further**: the glued torus in the continuum has all zeros of
its transform on one line, `Re s = 1/4` (`RH.YangMillsTheta.ymTorus_zeros_on_line`, by the proved root). For a closed surface of genus `g` the
same gluing gives the weights `n^{2−2g} e^{−n² t}`, with transform `Γ(s) ζ(2s + 2g − 2)`, and the zeros of its continuation in
`1 − g < Re s < 3/2 − g` are on `Re s = 5/4 − g` (`RH.YangMillsTheta.genus_zeros_on_line`, from the lattice by `tendsto_genus`). In four dimensions the six faces of a cube carry one flux, and the fluxes of cubes
that share a face combine by Clebsch and Gordan's rule (`RH.CubeGlue`, `plans_2026-12-23/cube_glue/`); no transform or line of zeros is known there.

### Why not `SU(3)` in the same field

Quick test, `scratch/su_n_one_site.py`, output `su_n_one_site.out`: the one-spin integral `F(z) = ∫ exp(z Re tr U) dU`, by Toeplitz
determinants of Bessel functions. For `SU(2)` the zeros are imaginary, `1.916i, 3.508i, …`. For `SU(3)` the first is `1.106 + 2.502i`, for
`SU(4)` `±2.158 + 2.925i`, for `SU(5)` `−1.025 + 3.980i`, for `U(2)` `±1.280 + 2.980i`: off the axis, with no coupling at all. The reason,
not in Lean: `F` is entire of order one, real on the real line, with `F(0) = 1`; were all its zeros imaginary it would be
`e^{az} ∏ (1 + z²/t_j²)`, so the third cumulant of `Re tr U` would be zero and the fourth negative. For `SU(3)` the third is `1/4`; for
`SU(4)` the fourth is `1/8`; for `SU(5)` and `U(2)` it is `0`. So the one-plaquette integral of `SU(3)` has zeros in complex coupling off the
imaginary axis too. What passes to `SU(N)` is the field on one matrix element: a column of `U ∈ SU(N)` is uniform on the sphere of `ℝ^{2N}`,
a rotor with `D = 2N`.

## The proof, module by module

| Module | What it does |
|---|---|
| `Jets` | `P(x + t h) = P(x) + t P'(x)h + t² ρ(x, h, t)` with `ρ` continuous (`exists_jet`); Hurwitz's theorem with a parameter (`hurwitz_param`) |
| `LieBall` | the ball `|q|² < 1`, `2|q|² < 1 + |q·q|²` of the null cone; moving inwards (`ball_mix`); the weights do not vanish on it |
| `FlatTube` | the sign: at a boundary zero of a polynomial with no zero in the flat tube, `Im (□G/∂₀G) ≥ 0` (`flat_sign`) |
| `LorentzFrame` | a Lorentz frame at every boundary point, by one reflection |
| `SphereChart` | the Laplacian of the sphere is `□` in the flat chart (`box_eq_lap`); a curve in the closed ball that follows it (`static_curve`) |
| `HeatFlow` | no first zero for generic starts (Mathlib's dimension form of Sard), then the closure |
| `SphereMean` | rotation invariance, the mean of the Laplacian is zero, the spectral decomposition by division by `X₀` |
| `SphereGrace` | `t → ∞`: the mean is not zero |
| `RotorWeights` | one spin after another |
| `RotorProof` | `leeYangRotors`: `M → ∞` by this tree's Vitali and Hurwitz theorems (`RH.VitaliLeeYang.tendstoLocallyUniformlyOn_of_segment`, `RH.Hurwitz.hurwitz_ne_zero`); any direction of the field |
| `DecayInterp` | the three-lines theorem on the ellipse `c + cosh(L s)`, `0 ≤ Re s ≤ 1` (`ellipse_interp`); Harnack on a disc |
| `StrongField` | one rotor in a strong real field: concentration, and small dependence of its law on the energy |
| `StrongDecay` | averaging over one spin after another: `4·2^{-d}` at real fields `h ≥ h₀(D, K)` (`strong_decay`) |
| `RotorTube` | the polynomial approximation along a holomorphic family of fields of the tube, with one extra linear factor (`limit_ne_zero`) |
| `RotorMean` | Lee–Yang in the tube (`tube_ne_zero`), means with non-negative real part (`mean_re_nonneg`), the bound uniform in the volume (`deriv_mean_le`) |
| `RotorDecayProof` | `rotorDecay` and `hecke_rotor_decay'` |
| `SU2Haar` | the sphere `S³` is `SU(2)`, the uniform measure is Haar measure (`map_toSU`) |
| `SU2Rotor` | the two theorems for `SU(2)` spins, on the classes of a genus, on one plaquette and on the time plaquettes |
| `SU2Wilson` | the two theorems for the whole 4D action with one direction of links free |

Where it differs from the paper: the ball is given by its two inequalities and never by the Lie norm; the first zero is excluded by
one rescaling and Hurwitz's theorem, not Rouché's; the generic starts are parametrised by subtracting the first-order Taylor
polynomial; the mean of the Laplacian uses rotations rational in the half-tangent; the limit uses Vitali's theorem. For the decay:
that a mean `M` has non-negative real part is read from `1 + a M ≠ 0` for `Re a > 0`, the zero-free statement with one more linear
factor, not from logarithmic derivatives of the approximants; the strong-field step compares two single-spin laws directly, with no
derivative in the field, and uses explicit bounds on oscillations instead of their suprema.

## What the paper does not give the record

- **`ξ`.** Rotor partition functions are a new family with real zeros in `t` (`z = it`), but the doors
  (`RH.ConnectLeeYang.rh_iff_realRooted_approximants`, `RH.ConnectRuelle.XiIsLeeYangLimit`) are open at the convergence to
  `ξ`, and the paper says nothing about it.
- **The 4D gap.** Its zeros are in an external field; the inputs of `ym_gap` are the ratios of the transfer
  (`FoldTrajectory.RatioBaseAt`) and zeros in the complex coupling (`VitaliDoor.StripBoundAt`). Its decay needs a nonzero field; at zero field in two dimensions, `D ≥ 3`, every `β`, the decay is `RH.RotorGap.rotorGap2D` (`plans_2026-12-23/rotor_gap/`).
- **Its method on a plaquette.** The proof integrates out one spin at a time and needs each factor zero-free on the tube
  `Re s₁ > |Im s_⊥|` of the complex sphere. For `D = 4` a point of the sphere is `g ∈ SL₂(ℂ)` and the tube is `g + g* > 0`
  (`g + g* = 2(Re s₁ − Im s_⊥ · σ)`), the condition `Matrix.IsAccretive` of `Ports/GrhCompact`. The pair factor
  `1 + ε tr(g h⁻¹)/2` has no zero there for `0 ≤ ε ≤ 1` (its Lemma 2.2). The plaquette factor has: at `g = diag(w, w⁻¹)`,
  `w = e^{iπ/4 − t}`, which is in the tube, `1 + ε tr(g⁴)/2 = 1 − ε cosh 4t`, zero at `cosh 4t = 1/ε`. So the method does not
  pass to the Wilson action. That the statement fails for a uniform field on four free links is above.

## Open

Nothing the two theorems here depend on. Not proved in this tree, of the paper: fields in the whole tube `Re h₁ > |Im h_⊥|` (here: along
two components, `|β| < ⅔ Re α`), anisotropic couplings, `φ⁴`, the pressure, the bound of the truncated by the transverse correlations.
