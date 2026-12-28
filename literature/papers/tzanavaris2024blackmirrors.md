Tzanavaris, Boyle, Turok, *Black Mirrors: CPT-Symmetric Alternatives to Black Holes*, arXiv:2412.09558 (v2, 20 May 2025); text read: `intake/raw/thesis_other/notes/Turok Correspondance/turok papers/2024_tzanavaris_boyle_turok_black_mirrors_2412.09558.txt` (849 lines, whole).

## Read in full against the tree, 2026-12-28

**The text copy.** Figures 1–7 are absent. Equations are numbered in the paper as (1)–(6) in the body and (A1)–(A18),
(B1)–(B4), (C1)–(C5), (D1)–(D9) in the appendices; the arXiv HTML numbers them consecutively, and
`TUROK_RECENT_READING.md` uses the HTML numbers (its (10) is (A4), (14)–(16) are (A8)–(A10), (17)–(20) are
(A11)–(A14), (25) is (B1), (44) is (D9)). Layout-degraded in the text copy: (3), (5), (6), (A1)–(A3), (A5)–(A12),
(A17)–(A18), (B3), (C4)–(C5). Each was reconstructed from the fragments; (6) was re-derived from (5) (below) and
agrees with the fragments. (C5), the explicit `v(r)` of an infalling geodesic, is not legible in full.

### (a) What the paper does

**Setting.** The Schwarzschild exterior, and in App. A the general stationary Kerr–Newman–(A)dS exterior. In place of the
Kruskal completion (two exteriors I, I′, two interiors II, II′ with singularities), the horizon is glued to the CPT
mirror image of the exterior.

**Derived.**
- (1) `ds² = −f dt² + dr²/f + r²dΩ²`, `f = 1 − 2m/r`. (2) `t = −iτ`, `r(σ) = 2m[1 + (σ/4m)²]`. (3) the Euclidean metric
  `(2m/r(σ))(σ/4m)² dτ² + (r(σ)/2m) dσ² + r(σ)² dΩ²`. (4) near `σ = 0`: `(σ/4m)²dτ² + dσ² + (2m)²dΩ²`, a cone `C²` times a
  sphere of radius `2m`; the period `τ ∼ τ + 8πm` removes the cone point, `T_BH = 1/8πm`. Letting `σ < 0` (Einstein–Rosen's
  `u = σ/√(8m)`) gives two exteriors glued at the `S²` of area `16πm²`, with nothing corresponding to an interior.
- (5) the Lorentzian metric in Eddington–Finkelstein time, `−(2m/r)(σ/4m)²dv±² ± (σ/2m)dσ dv± + r²dΩ²`. Extending `v₊`
  across the black horizon forces the identification of antipodal points of the upper and lower black horizons (P ∼ P′),
  and likewise for the white horizons. Two patches `(v₊, σ)`, `(v₋, σ)` form an atlas; metric, Riemann tensor and
  Kretschmann scalar are smooth, analytic and finite; `R_μν = 0`.
- (6) "No free lunch": the two non-angular eigenvalues of `g_μν` in `(v, σ)`,
  `λ± = (σ/4r(σ))(−σ/4m ± √(r(σ)²/m² + σ²/16m²))`, satisfy `λ₊(σ) = λ₋(−σ)` and each has a simple zero at `σ = 0`;
  `g^{μν}` has simple poles there, which the authors call a genuine but mild singularity, "akin to the poles we go around in
  defining the Feynman propagator". (Rechecked: the eigenvalues of `[[−σ²/(8mr), σ/4m], [σ/4m, 0]]` are exactly this.)
- App. A: the Kerr–Newman–(A)dS tetrad (A1) with `Δ_r = (r² + a²)(1 + r²/ℓ²) − 2mr + q²`, `Ξ = 1 − a²/ℓ²` (A2); sub-extremal
  `m > m_extr` assumed ("the black hole is sub-extremal, with two real roots, r₋ and r₊"); (A4) `A_BH = 4π(r₊² + a²)/Ξ`;
  the Euclidean continuation `t = iτ, a = iâ, q = iq̂` and `r = r̂₊ + α²σ²` (A8); the extended metric has "a new Z₂ isometry
  σ → −σ"; smoothness at the tip forces (A11) `(τ, φ) ∼ (τ + 2πβ̂, φ + 2πiΩ̂β̂)`; back in Lorentzian signature (A13)
  `(t, φ) ∼ (t + 2πiβ, φ + 2πiΩβ)` with (A14) `β = 2(r₊² + a²)/Δ′_r(r₊)`, `Ω = aΞ/(r₊² + a²)`. The paper calls `β` "the
  temperature"; it is the inverse surface gravity (the period of `t` is `2πiβ`).
- App. B: (B1) the CPT map `φ_CPT : (t, σ, θ, φ) → (t, −σ, π − θ, π + φ)`, "the unique involutive isometry which commutes
  with all of the continuous isometries, and has no fixed points" (after Gibbons), distinguished from
  `φ_PT : (t, σ, θ, φ) → (t, −σ, θ, φ)`. The black mirror identifies each point of the horizon bounding I with its CPT image
  on the horizon bounding I′. Kruskal (B2)–(B4). B.2: the two-sided Kruskal hole has total charge and Komar mass zero.
  B.3: the black mirror has the same charge and the same positive Komar mass on both sides (total `2Q`, `2M`) with no source
  on the mirror ("charge without charge").
- App. C: radial geodesics in `(v₊, σ)`; with `r = 1 + σ²/4` (units `2m = 1`), `v(σ)` is smooth and even and "turns
  around" at the horizon: a particle and its CPT image meet and annihilate there.
- App. D: the reduced action (D3) on the spherically symmetric ansatz (D2); (D4)–(D5); CPT makes `a(x)` odd; (D6)
  `x = m(2χ + sinh 2χ)`, `r = 2m cosh²χ`, `a = tanh χ`; (D7) `ds² = −tanh²χ dt² + (4m)²cosh⁴χ dχ² + (2m)²dΩ²`; the total
  action (bulk plus GHY) vanishes on a symmetric range because the integrand is odd. Electrovac with `Λ`: (D8)
  `ds² = −a²dt² + dx² + r²dΩ²`, `a = r′`, (D9) `r′² = 1 − 2m/r + q_e²/r² − Λr²`; roots `r₋` (Cauchy), `r₊` (event), `r_c`
  (cosmological); `a² ≥ 0` gives `r ∈ [r₊, r_c]`; CPT gives `r′(0) = 0`, so `r(0)` is a root; "If r(0) = r_c then the
  function r = r(x) is a constant. Thus, the only physical initial conditions for r are r(0) = r₊ and r′(0) = 0."

**Proposed, not derived.** §III: the collapse black mirror, with the apparent horizon as the matching surface (a conjecture);
the reading of the two-sided geometry as a pure state and of the one-sided entropy as entanglement entropy (from the
vanishing two-sided action); hints (i)–(vi): CPT-symmetric boundary conditions on the path integral select the mirror as
saddle; information is confined to the horizon; global charge is not erased; the sheets of the CPT cosmos "split at the
Bang, and merge at BHs". The blow-up treatment of the mirror singularity is deferred to follow-up work.

### (b) Overlap table

| Paper | What the paper says | The library's statement | Relation | Difference |
|---|---|---|---|---|
| (1) | `f(r) = 1 − 2m/r`, horizon at its root `r = 2m` | `RH.HeckeHoles.kerrDelta`, `Vendor/Whole/Dec18/TurokCmHartnollMp/HeckeHoles.lean:75`: `def kerrDelta (M a r : ℝ) : ℝ := r ^ 2 - 2 * M * r + a ^ 2` | same object, different statement | `r²f = kerrDelta m 0 r`; the tree's object is the two-root Kerr polynomial, the paper's Schwarzschild `f` has one root |
| (2), (3) | `r(σ) = 2m(1 + (σ/4m)²)`; the `dτ²` coefficient of (3) is `(2m/r)(σ/4m)²` | `RH.TurokRecent.mirror_coordinate`, `TurokRecent.lean:153`: `1 - 2 * m / (2 * m * (1 + (σ / (4 * m)) ^ 2)) = 2 * m / (2 * m * (1 + (σ / (4 * m)) ^ 2)) * (σ / (4 * m)) ^ 2 ∧ 2 * m * (1 + (-σ / (4 * m)) ^ 2) = 2 * m * (1 + (σ / (4 * m)) ^ 2)` | same statement | the first clause is the algebra behind (3); the second is `r(−σ) = r(σ)`, the Z₂ of App. A |
| (A2), (A4) | sub-extremal assumed; two real roots `r₋ < r₊`; `A_BH = 4π(r₊² + a²)/Ξ` | `RH.FabricEntropy.area`, `Vendor/Whole/Dec14/FabricEntropy/FabricEntropy.lean:99`: `def area (M a : ℝ) : ℝ := 4 * π * (rp M a ^ 2 + a ^ 2)`; `RH.FabricEntropy.cardy_eq_area`, same file `:199`: `cardy (lam / 4) (√q / 2) = area (lam / 4) (√q / 2) / 4 ∧ area (lam / 4) (√q / 2) / 4 = π * (rp (lam / 4) (√q / 2) ^ 2 + (√q / 2) ^ 2)` (hypotheses `0 < q`, `4 * q ≤ lam ^ 2`) | ours is a special case of theirs (area at `Ξ = 1`, `q = 0`); same object, different statement (entropy) | the tree gets `S = A/4` from Cardy's formula on Kerr/CFT; the paper gets the entropy as one sheet's entanglement entropy from a two-sided action that vanishes |
| (A2) "sub-extremal", §II and App. A | the mirror needs a real outer root `r₊` of `Δ_r` | `RH.HeckeHoles.hole_no_horizon_iff`, `HeckeHoles.lean:91`: `(∀ r : ℝ, kerrDelta (lam / 4) (√q / 2) r ≠ 0) ↔ lam ^ 2 < 4 * q`; `hole_two_horizons_iff`, `:104`; `hole_extremal_iff`, `:121` | same object, different statement | the tree classifies all three cases (none, double, two roots); the paper uses only the sub-extremal one |
| (A11)–(A14) | `(t, φ) ∼ (t + 2πiβ, φ + 2πiΩβ)`, `β = 2(r₊² + a²)/Δ′_r(r₊)`, `Ω = aΞ/(r₊² + a²)` | `RH.TurokRecent.mirror_period`, `TurokRecent.lean:176`: `2 * (RH.KerrComplexTime.rp M a ^ 2 + a ^ 2) / (2 * RH.KerrComplexTime.rp M a - 2 * M) = 2 * M * RH.KerrComplexTime.rp M a / (RH.KerrComplexTime.rp M a - M)` (`a < M`, `0 < a`) | ours is a special case of theirs (`Ξ = 1`, `q = 0`, `ℓ → ∞`) | the Lean rewrites `β` by `r₊² + a² = 2Mr₊`; it does not state `β = 1/κ₊` |
| (A13) | the joint complex shift of `t` and `φ` | `RH.HoleComplexTime.kerr_complex_period`, `Vendor/Whole/Dec25/HoleComplexTime/ComplexTime.lean:170`: `2 * π * Complex.I / ((kp M a : ℂ) + Complex.I * omp M a) = 4 * π * rp M a * ((a : ℂ) / M + Complex.I * ((D M a : ℂ) / M))`; `one_shift_all_planes`, same file `:94`: `wave ω m (fun i => f i + Complex.I * b * Ω i) (s + Complex.I * b) = (Real.exp (b * (ω - ∑ i, m i * Ω i)) : ℂ) * wave ω m f s` | same object, different statement | the paper states the identification; the tree states what it does to a wave (Boltzmann factor with `Ω` as chemical potential) and the single complex period `2πi/(κ + iΩ)` |
| (4), "`τ ∼ τ + 8πm`" | the Euclidean period that removes the cone point | `RH.HoleComplexTime.period_no_spin`, `ComplexTime.lean:193`: `kerrPeriod M 0 = 8 * π * M * Complex.I`; `RH.KerrComplexTime.rotation_periodic`, `Vendor/Whole/Nov07/KerrComplexTime.lean:171`: `Complex.exp (Complex.I * κ * (τ + 2 * π / κ)) = Complex.exp (Complex.I * κ * τ)` | same statement (the number `8πm`) | the tree's period is that of the exponential; the paper's comes from smoothness at the tip, which the tree's file says it does not prove ("What is not here: that fields must be smooth at the horizon") |
| (B1), App. A "Z₂ isometry σ → −σ" | `φ_CPT` inverts the sphere and has no fixed points; `φ_PT` fixes the horizon sphere pointwise | `RH.TurokRecent.mirror_coordinate` (second clause, `r(−σ) = r(σ)`); `RH.OddDirichlet.odd_fixed`, `Vendor/Whole/Dec18/TurokCmHartnollMp/OddDirichlet.lean:34`: `(f : α → R) (σ : α → α) (hodd : ∀ x, f (σ x) = -f x) {p : α} (hp : σ p = p) : f p = 0` | analogy only | the tree's reflection `σ ↦ −σ` is the paper's `φ_PT`, not its `φ_CPT`; `odd_fixed` needs a fixed point and `φ_CPT` has none |
| (D9) | `r′² = 1 − 2m/r + q_e²/r² − Λr²` | `RH.TurokRecent.mirror_radial`, `TurokRecent.lean:165`: `r ^ 2 * (1 - 2 * m / r + q ^ 2 / r ^ 2 - Λ * r ^ 2) = RH.HeckeHoles.kerrDelta m q r - Λ * r ^ 4 ∧ r ^ 2 * (1 - 2 * m / r + q ^ 2 / r ^ 2 - Λ * r ^ 2) = turning (-Λ) (-(1 / 3)) (q ^ 2) (r ^ 2) - 2 * m * r` | same statement (first clause); same object, different statement (second clause) | the charge `q` sits in the spin slot of `kerrDelta`; the Friedmann reading needs `λ = −Λ`, `3κ = −1`, radiation `= q²`, `A = r²`, and the mass term `−2mr` is not a term of `turning` (it is odd in `√A`) |
| (D9) with `m = q = 0` | the only positive root is `r_c`; "If r(0) = r_c then the function r = r(x) is a constant" | `RH.HartnollTurokVacuum.certified_mirror`, `Vendor/Whole/Dec21/FrontierDeSitter/HartnollTurokVacuum.lean:236`: `… ∀ r : ℝ, 0 < r → (kerrDelta 0 0 r - H ^ 2 * r ^ 4 = 0 ↔ r = 1 / H)` with `2.06 * 10 ^ 17 < 1 / H ∧ 1 / H < 2.08 * 10 ^ 17` | same object, different statement | the tree's "horizon" of the certified vacuum is `r_c = 1/H`, the root the paper rules out as a mirror throat; with `m = q = 0` the paper has no black mirror |
| App. B.3 | Komar mass positive and equal on both sides | `RH.GravityLaw.RootIILimit.HoleEnd.komar_mass`, `Vendor/Whole/Dec25/RootIILimit/ThermoTortKomar.lean:167`: `IsHorizonCharge k (fun q => 1 / (8 * π) * (2 * π * komarDensity (gowdy (kerrP m a k) (kerrQ m a k) (kerrLam m a k)) ![0, 0, 0, 1] ![q 0, q 1, σ, δ])) m` | same object, different statement | the tree computes the one-sided Komar integral `= m` on the Kerr horizon from the Gowdy form of the metric; the two-sided total `2M` and its sign are not in the tree |
| §II "Further evidence", App. D | Gibbons–Hawking's entropy comes from the GHY term of the one-sided Euclidean action; the two-sided action vanishes | `RH.GravityLaw.AdsHole.tendsto_action_sub`, `Vendor/Whole/Dec24/GravityLaw/AdsHole/Action.lean:243` (the one-sided Euclidean action, bulk plus `−(1/8πG)∮√h K` at the wall `r = R`, of the AdS hole minus thermal AdS tends to `β · (ω Lⁿ/(16πG)) · freeEnergy (n + 2) (r₊/L)`); `RH.GravityLaw.AdsHole.entropy_of_action`, same file `:354`: `period n L rp * energy n L G rp - actionLimit n L G rp = omega n * rp ^ (n + 1) / (4 * G)` | same object, different statement | the tree derives `A/4G` from the one-sided action, for the AdS hole; the paper's reading (zero two-sided action, one-sided entropy as entanglement entropy) is not in the tree |
| §II, Fig. 1/3, App. A ("the interiors II, II′ and their curvature singularities … are removed"; discrete symmetries `(t, r, π − θ, ϕ)`, `(−t, r, θ, −ϕ)`) | the black mirror has no interior | `RH.GravityLaw.KerrWhole.kerr_whole_isVacuum`, `Vendor/Whole/Dec24/GravityLaw/KerrWhole.lean:262`: `IsVacuum (wholeMetric M a k) interior`; `RH.GravityLaw.KerrWhole.hole_reversal`, `:616` (`u ↦ π − u`, `θ ↦ π − θ` sends the interior fields at mass `M` to those at `−M`); `RH.GravityLaw.KerrMirror.kerrP_mirror`, `Vendor/Whole/Dec24/GravityLaw/KerrMirror.lean:487`: `kerrP M a k ![q 0, -q 1] = kerrP M a k q` | same object, different statement | no logical conflict (both completions solve the vacuum equations), but opposite choices: the tree builds and uses the Kerr interior between `r₊` and `r₋` (vacuum, Gowdy form, zero flux `kerr_flux_zero`, `:563`); the paper's black mirror deletes that region. The two are different completions of the same exterior, and the tree's "mirror" (`KerrMirror`) is a reflection inside the interior, not Turok's |
| (6) | `λ₊(σ) = λ₋(−σ)`, simple zeros at `σ = 0` | none found (searched `rg --no-ignore` over `Vendor Theorems Definitions` for the eigenvalue swap, `Kruskal`, `Lambert`, `antipodal`, `conic`) | — | not in the tree |

### (c) What each side has that the other lacks

- **The tree places the black mirror on the far-from-flat side of Turok's own dictionary.** The paper needs a real outer root
  `r₊` (sub-extremal, App. A). By `RH.SheetSwap.close_to_flat_iff` (`SheetSwap.lean:144`: `(3 * κ) ^ 2 < 4 * lam * r ↔ ∀ ρ : ℝ,
  RH.HeckeHoles.kerrDelta ((3 * κ / lam) / 4) (√(r / lam) / 2) ρ ≠ 0`) a close-to-flat Boyle–Turok universe is an
  over-extremal hole, which has no `r₊` and so no black mirror; `far_from_flat_iff` (`:159`) gives the two roots the mirror
  needs. This is the paper's hypothesis read through a tree theorem, not a single Lean statement.
- **Two different involutions on one quadratic.** The paper's mirror reflects about one root: `σ ↦ −σ` at `r₊`, with the Cauchy
  root `r₋` never reached (`r ∈ [r₊, r_c]`). The tree's swap exchanges the two roots: `RH.KerrComplexTime.sheet_swap_horizons`
  (`KerrComplexTime.lean:215`) sends `M(1 + √5/5)` to `M(1 − √5/5)` under `√5 ↦ −√5`, and `kappa_ratio` (`:115`) gives
  `κ₋/κ₊ = r₊/r₋`. The paper has no use for `r₋`; the tree has no statement about the gluing at `σ = 0`.
- **The paper's `β` is the tree's `1/κ₊`.** With `Δ′(r₊) = r₊ − r₋` and `kp = (r₊ − r₋)/(2(r₊² + a²))` (`KerrComplexTime.lean:63`),
  (A14) at `Ξ = 1` is `1/kp`; `mirror_period` stops one line short of saying so.
- **What the paper has and the tree lacks:** the eigenvalue swap (6); the gluing of I to I′ and the atlas; the two-sided charge
  and mass (B.3); the vanishing two-sided action (App. D); the geodesics of App. C; any statement on CPT as an isometry of a
  Lorentzian manifold.
- **What the tree has and the paper lacks:** the complex period `2πi/(κ + iΩ)` and its Boltzmann factor for every plane of
  rotation (`HoleComplexTime`); the Komar integrals from the metric (`ThermoTortKomar`); `S = A/4` from Cardy (`cardy_eq_area`).

### (d) What is going on

The black mirror is the static version of the two-sheeted universe: a horizon glued to its own image, the way the bang is
in Boyle–Turok's cosmology. In the tree both are readings of one quadratic, the horizon function `r² − 2Mr + a²`. The
mirror coordinate makes `f` a perfect square in `σ` at the horizon (`mirror_coordinate`), and the mirror's radial
equation is that quadratic less `Λr⁴` (`mirror_radial`), so the same polynomial carries the black mirror and, with the
mass dropped and the parameters renamed, the Friedmann universe. The paper uses only the outer root and its period, which
is data the tree has in full (`mirror_period`, `kerr_complex_period`, `period_no_spin`). Where the two part is the
involution. Turok's mirror reflects about the outer root and discards the inner one. The tree's swap exchanges the two
roots and needs both, and the tree's gravity work builds the region between them as a vacuum Gowdy spacetime
(`kerr_whole_isVacuum`), which is the region the mirror deletes. The tree's dictionary also places every close-to-flat universe at a hole with no horizon, where no
mirror can form. The paper's distinctive content (the eigenvalue swap, charge without charge, the two-sided action) has no
counterpart in Lean yet.

### Earlier claims that did not hold, or held only in part

- `TUROK_RECENT_READING.md`, row (25): `RH.OddDirichlet.odd_fixed` listed against the CPT map (B1). `odd_fixed` needs a fixed
  point; the paper's `φ_CPT` "has no fixed points". The reflection that fixes the horizon is `φ_PT`, which the paper (App.
  B.1) says is PT, not CPT.
- `TurokRecent.lean` docstring (l. 23–24) and `TUROK_RECENT_READING.md` finding 5: "the mirror `σ ↦ −σ` fixes the horizon". True of `σ ↦ −σ` acting on `r`;
  the paper's black mirror is built with the antipodal map on the sphere, which fixes no point of the horizon.
- `TUROK_RECENT_READING.md` finding 5 and `scripts/hartnollview.py` §rec-s: "without mass his Friedmann polynomial". The Lean
  holds, at `λ = −Λ`, `3κ = −1` (open curvature), radiation `= q²`; a positive paper `Λ` is a negative Friedmann `λ`. The
  sentence leaves out this sign.
- `RH.HartnollTurokVacuum.certified_mirror` docstring, "Boyle–Turok's black mirror in the certified vacuum … its horizon is
  at `r = 1/H`": by (D9) and the paragraph after it, `r = 1/H` at `m = q = 0` is the cosmological root `r_c`, which the
  paper rules out as the mirror's throat. The Lean statement is correct; calling the result a black mirror is not.
- `10_2412.09558_black_mirrors_2024_READ.md`: eq. (3) is written with `(r(σ)/2m)² dσ²`; the coefficient is `r(σ)/2m`
  (from `dr = (σ/4m)dσ` and `dr²/f`). It labels `r = 2m + u²` as (1); that relation is in the introduction, unnumbered, and
  (1) is the Schwarzschild metric. Its other content checks against the text.
