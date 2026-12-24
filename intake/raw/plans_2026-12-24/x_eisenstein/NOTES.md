# x_eisenstein: the SU(3) torus at the CM point ρ, and Deuring's criterion in ideal form

Brief: `intake/raw/plans_2026-12-23/stitch_review/briefs/x_eisenstein.json`, candidates X1-04 (kept) and X1-02 (fixed),
with the checker's notes 2 (use `RH.JitterbugStates.triSpectrum_eq`) and 4 (the Schwarzschild half of DeuringBridge).

The Lean went raw into the tree: `Vendor/Whole/Dec24/EisensteinTorus/`, namespace `RH.EisensteinTorus`, four modules.
Each was checked with `lake env lean` and built with `lake build <module>` under a memory guard. Peak was about 8 GB, most
of it the imports. `Axioms.lean` here prints all 36 theorems. `axioms.out` is its output: every theorem depends on standard
axioms only (`propext`, `Classical.choice`, `Quot.sound`, or a subset). No `sorry`.

| module | theorems |
|---|---|
| `Vendor.Whole.Dec24.EisensteinTorus.RhoLattice` | 11 |
| `Vendor.Whole.Dec24.EisensteinTorus.TorusEisenstein` | 14 |
| `Vendor.Whole.Dec24.EisensteinTorus.InertCorners` | 8 |
| `Vendor.Whole.Dec24.EisensteinTorus.RhoZeros` | 3 |

Notation. `rho = ½ + i√3/2 : ℍ`. `E*(z, s) = RH.Paths.Scattering.eisStar z s`, the completed Eisenstein series of
HartnollAdelic's `EisensteinTheta`, continued by the theta method. `Leta0 = ζ · L(χ₋₃)` (`RH.PhotonSector.Leta0`).

## 1. `RhoLattice`: the lattice of ρ is the Eisenstein lattice (X1-04, first half)

- `rho`, `rho_re`, `rho_im`: the point and its coordinates.
- `latQ_rho p : latQ rho p = 2/√3 · (p.1² + p.1 p.2 + p.2²)`. It joins `RH.Paths.Scattering.latQ`, the form under the
  Eisenstein series, to the norm form of `ℤ[ω]`.
- `eisForm`, `form_rot`, `form_rot_iter`: `RH.EisensteinCount.rot`, the 60° rotation, and its iterates keep
  `m² + mn + n²`.
- `rot_iter_six`: `rot^[6] = id`.
- `sixFold (k, (a, b)) = rot^[k] (a + 1, b)`. `sixFold_injective` and `sixFold_surj` make it a bijection
  `Fin 6 × ℕ² → ℤ² ∖ 0`. `sixFold_ne_zero` says its values are nonzero, and `form_sixFold` says the form of
  `sixFold (k, (a, b))` is `RH.SU3Torus.eisNorm (a + 1) b`. These use EisensteinCount's `exists_rot` and `rot_iter`.
- **`hasSum_lattice`**: for `Re s > 1`, `HasSum (p ↦ if p = 0 then 0 else (p.1² + p.1 p.2 + p.2²)^{−s}) (6 · Leta0 s)`.
  It joins EisensteinCount's sector sum (`hasSum_sec_dedekindZeta`, `dedekindZeta_eq_leta0` at `CyclotomicField 3 ℚ`)
  to the full lattice `ℤ² ∖ 0`, through the six rotations (`HasSum.mul` over `Fin 6 × ℕ²`, then
  `Function.Injective.hasSum_iff`).

## 2. `TorusEisenstein`: the SU(3) torus is E*(ρ, s) minus its edge (X1-04, second half, and note 2)

- `hasSum_mellin_latTheta z`: for `Re s > 1` and any `z`, the Mellin transform of `Θ_z − 1` is
  `Σ_{p ≠ 0} Γ(s) (π latQ z p)^{−s}`. This is the first half of `mellin_latTheta`'s proof, restated as a sum over the
  lattice and not over the Eisenstein summands.
- `rho_scale_pos`, `eisForm_pos`: `2π/√3 > 0`, and `m² + mn + n² > 0` for `p ≠ 0`, from `latQ_pos` and `latQ_rho`.
- `mellin_latTheta_rho`: `mellin (Θ_ρ − 1) s = Γ(s) ((2π/√3)^s)⁻¹ · 6 Leta0 s` for `Re s > 1`.
- **`eisStar_rho`**: `E*(ρ, s) = 3 (√3/2π)^s Γ(s) Leta0(s)` for `Re s > 1`. It joins EisensteinTheta's `eisStar`, through
  `latPair rho`'s `hasMellin` as `eisStar_eq` uses it, to `Leta0`.
- **`su3Torus_eq_eisStar`**: for `Re s > 1`, `mellin (e^{−t} su3Torus t) s = (2π√3)^s/3 · E*(ρ, s) − Γ(s) 3^s ζ(2s)`. It
  joins YangMillsTheta's SU(3) torus (`RH.EisensteinCount.mellin_su3Torus_eq`) to Hartnoll–Yang's Eisenstein series at
  the CM point. The subtracted term is the edge `n = 0` of the sector.
- **`eisStar_rho_eq_triSpectrum`**: `E*(ρ, s) = (√3/2π)^s Γ(s) triSpectrum(s)/2` for `Re s > 1`. It joins
  `RH.JitterbugStates.triSpectrum`, the count of the jitterbug's triangle lattice. The checker named that join in note 2.
- `rho_scale_cpow_ne_zero`, `gamma_ne_zero_of_half`: the nonzero factors.
- `rhoSpectrum s = 2 E*(ρ, s)/((√3/2π)^s Γ(s))`. `differentiableAt_rhoSpectrum` shows it is holomorphic on `Re s > ½`,
  `s ≠ 1`, from `differentiableAt_eisStar` and `Complex.differentiableAt_Gamma`. `rhoSpectrum_eq_triSpectrum` shows it
  equals `triSpectrum` on `Re s > 1`.
- **`eisStar_rho_of_half`**: `E*(ρ, s) = 3 (√3/2π)^s Γ(s) Leta0(s)` for `Re s > ½`, `s ≠ 1`, by
  `RH.JitterbugStates.triangle_continuation_eq` applied to `rhoSpectrum`. This carries the identity into the strip, which
  the brief's "value" line asked for: the SU(3) transform's closed form inherits EisensteinTheta's continuation.
- **`eisStar_rho_ne_zero_iff`**: `(∀ s, ½ < Re s → s ≠ 1 → E*(ρ, s) ≠ 0) ↔ ∀ s, ½ < Re s → Leta0 s ≠ 0`.
- **`riemannHypothesis_of_eisStar_rho`**: if `E*(ρ, s) ≠ 0` on `Re s > ½`, `s ≠ 1`, then `RiemannHypothesis`. This is
  the triangle door, `RH.JitterbugStates.riemannHypothesis_of_triangle_state`, with `rhoSpectrum` as its continuation.

## 3. `InertCorners`: Deuring's criterion in ideal form (X1-02 as corrected, and note 4)

- **`flux_supersingular_iff_inertiaDegIn`**: for `ℓ ≥ 5` prime and `K` a `{3}`-cyclotomic extension of `ℚ`, the Hasse
  invariant of `RH.BilliardBound.fluxCurve (ZMod ℓ)` (`y² = x³ + 1`) is `0` exactly when
  `(span {ℓ}).inertiaDegIn (𝓞 K) = 2`. It joins `flux_hasse_eq_zero_iff` to `RH.EisensteinCount.eis_splitting`.
- **`flux_supersingular_iff_chi`**: the same Hasse invariant is `0` exactly when `chiNeg3 (ℓ : ZMod 3) = −1`.
- **`eisLocal_of_supersingular`**: at such `ℓ`, `RH.EisensteinCount.eisLocal ℓ s = ((1 − ℓ^{−s})(1 + ℓ^{−s}))⁻¹`. This is
  the local factor of the SU(3) torus transform's `ζ_{ℚ(ζ₃)} = Leta0`.
- **`schwarzschild_supersingular_iff_inertiaDegIn`**: for `ℓ ≠ 2` prime and `K` a `{4}`-cyclotomic extension, the Hasse
  invariant of `RH.FreyStitch.freyAB 1 1` (`y² = x³ − x`) is `0` exactly when `(span {ℓ}).inertiaDegIn (𝓞 K) = 2`. It
  joins `schwarzschild_hasse_eq_zero_iff` to `RH.ShtukaRH.gauss_splitting`.
- **`schwarzschild_supersingular_iff_chi`**: the same Hasse invariant is `0` exactly when
  `RH.Plans.DedekindGaussian.chiC (ℓ : ZMod 4) = −1`. It goes through `RH.ShtukaRH.chiC_natCast` and Mathlib's
  `ZMod.χ₄_nat_{one,three}_mod_four`.
- **`gaussLocal_of_supersingular`**: at such `ℓ`, `RH.ShtukaRH.gaussLocal ℓ s = ((1 − ℓ^{−s})(1 + ℓ^{−s}))⁻¹`.
- **`flux_quaternion_of_inert`**: given `hD : RH.OggShtuka.DeuringEvery`, the FLT inputs `hCD` and `hfin`, `p ≥ 5` with
  inertia degree `2` in `ℚ(ζ₃)`, and `κ` algebraically closed and algebraic over `𝔽_p`, there are `ρ, π` in
  `rationalEndSubring κ (fluxE κ)` with the six `(−3, −p)` relations. This is `RH.OggShtuka.flux_quaternion_algClosed`
  with `p % 3 = 2` read as inertness. It keeps that theorem's three inputs, as the checker required.
- **`schwarzschild_quaternion_of_inert`**: the same for `schCurve κ`, inertia degree `2` in `ℚ(i)`, and the `(−1, −p)`
  relations `ι² = −1`, `π² = −p`, `πι = −ιπ`. This is `RH.OggShtuka.schwarzschild_quaternion_algClosed` with `p % 4 = 3`
  read as inertness (checker note 4).

Taken together, for each corner three conditions are equivalent: supersingularity, inertness in the CM field, and
`χ(ℓ) = −1`. Each gives the Euler-factor shape `((1 − ℓ^{−s})(1 + ℓ^{−s}))⁻¹` and, with the FLT inputs, the quaternion
structure ramified at `p`.

## 4. `RhoZeros`: where the zeros of E*(ρ, ·) lie

- **`eisStar_rho_ne_zero`**: `E*(ρ, s) ≠ 0` for `Re s > ½`, `s ≠ 1`. It comes from `eisStar_rho_ne_zero_iff` and
  `RH.FieldLines.Eisenstein.leta0_ne_zero`, the GRH root at modulus 3 and the leaf `zeta_ne_zero_of_half_lt_re`.
- **`eisStar_rho_ne_zero_openai`**: the same from `RH.FieldLines.Eisenstein.leta0_ne_zero_openai`, OpenAI's ERH at
  `ℚ(ζ₃)`. It does not use `New.grh`.
- **`eisStar_rho_zero_re`**: if `E*(ρ, s) = 0` with `s ≠ 0, 1`, then `Re s = ½`. The functional equation `eisStar_one_sub`
  reflects `Re s < ½` onto `Re s > ½`.

## Departures from the brief

- Namespace. The brief proposed `RH.SU3Eisenstein` (X1-04) and `RH.DeuringIdeal` (X1-02). Everything is in
  `RH.EisensteinTorus`, as the task asked.
- Names. `flux_supersingular_iff_inert` is now `flux_supersingular_iff_inertiaDegIn`, and
  `schwarzschild_supersingular_iff_inert` is now `schwarzschild_supersingular_iff_inertiaDegIn`. The name
  `RH.BilliardBound.schwarzschild_supersingular_iff_inert` already exists, in the `¬ IsSquare (−1)` form, and the suffix
  keeps the two from becoming ambiguous when both namespaces are open.
- `hasSum_lattice` uses EisensteinCount's sector sum, one of the two routes the checker allowed. `triSpectrum_eq` is joined
  one level up instead, in `eisStar_rho_eq_triSpectrum` and the continuation.
- Added beyond the brief: the χ₄ and `gaussLocal` halves of the Schwarzschild corner, `schwarzschild_quaternion_of_inert`
  (note 4), the continuation `eisStar_rho_of_half`, the zero equivalence, the triangle door through `E*(ρ, ·)`, and
  `RhoZeros`.
- An import makes `Classical.decEq` and `Classical.propDecidable` global instances. `RhoLattice` and `TorusEisenstein`
  turn them off locally (`attribute [-instance]`), as `RH.ColourLattice` does. Without that, `fin_cases`/`simp` in
  `sixFold_injective` produced a kernel `decide` mismatch.

## Not built

- The converse of `eisLocal_of_supersingular` (the Euler-factor shape at `ℓ` implies supersingularity) was not stated.
  The brief asked only for the forward direction.
- The SU(3) Mellin integral itself is defined only for `Re s > 1`. `eisStar_rho_of_half` continues its closed form, not
  the integral.
- The other X1 candidates in the checker's notes (1, 3, 5–9: TowerDilation at 3, X1-10, the Hurwitz orders, X1-05, X1-12,
  X1-15, X1-14) are not in this brief.

## Filing left to the session that files the wave

These shared files were not touched here:
- `Vendor.lean`: run `sh scripts/mk_roots.sh`.
- `scripts/intake_modules.tsv`: no intake rows; the Lean was written straight into the tree.
- `dag/backlog.tsv`: four rows, one per module. The joins are listed above. `riemannHypothesis_of_eisStar_rho` is a door
  whose input `eisStar_rho_ne_zero` discharges.
- `scripts/viewer.py`: `AREA_OF_PREFIX` needs an area for the new namespace `RH.EisensteinTorus`.
- `dag/STATE.md`: the SU(3) torus row and the flux/Schwarzschild rows.
