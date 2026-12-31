# The Lax–Phillips wave system on the space of lattices (plan, 2026-12-30)

Tom, 2026-12-30: "build the generator from the lattices alone", "Build the wave system", "Start the real one", "make a plan for
this you lilkey need to dpeloy agents".

**Goal.** Build Lax and Phillips's automorphic wave system on `SL₂(ℤ)\ℍ` (the space of 2-dimensional lattices) and prove
`RH.Paths.Scattering.LaxPhillips.ModularSpectrum` for it: the compressed wave group's eigenvalues are exactly `s − ½` at the
poles of `φ` in `0 < Re s < ½`. Then the tree's `rh_iff_LP_decay`, `rh_iff_LP_vertical` are statements about the modular surface,
and the generator of `Vendor/Whole/Dec30/LatticeHP/LatticeGenerator.lean` is identified with Lax–Phillips's.

## What the tree has (read 2026-12-30)

* **The continuation of `E(z, s)` to every `s`**, by Riemann's theta method on the lattice:
  `Vendor/Whole/Dec22/HartnollAdelic/EisensteinTheta.lean` — `latTheta_inv` (`Θ_z(1/t) = t Θ_z(t)`, Poisson),
  `latTheta_sub_one_isBigO`, `eisStar` (`E* = Λ(2s) E`), `eisStar_eq` (`Re s > 1`), `differentiableAt_eisStar` (off `0, 1`),
  `eisStar_one_sub` (`E*(z, 1 − s) = E*(z, s)`), `eisStar_residue_one`, `eisStar_residue_zero`, `eisensteinE_residue` (`3/π`).
* **Scattering**: `Definitions/Def_RH_Triangle_Scattering.lean`, `Vendor/Nov01/Scattering.lean` — `eisensteinE` (the sum over
  primitive lattice vectors), `phi = Λ(2s − 1)/Λ(2s)`, `eisensteinE_constantTerm` (`Re s > 1` only), `isPole_phi_iff`,
  `rh_iff_resonances_quarter`, `norm_phi_of_re_eq_half`, `phi_mul_one_sub_iff`; the abstract `LaxPhillips` structure with `Z`,
  `IsEigen`, and `ModularSpectrum` as a named property; `rh_iff_LP_decay`, `rh_iff_LP_vertical` from it.
* **The odd sector, resolved**: `Vendor/Whole/Dec21/BilliardBound/` (393 theorems: the table as a fundamental domain
  `isFundamentalDomain_tile`, a compact symmetric smoothing operator `Pop_compact` commuting with the Laplacian `Lh_comm`, the
  energy bound and Selberg's `Re s = ½` for odd waves, `exists_wave`, `exists_hecke_wave`) and
  `Vendor/Whole/Dec24/GravityLaw/WaveBasis/` (`exists_waveBasis_joint`: a Hilbert basis of `L²(tile)` of odd Hecke waves). The
  odd sector has no continuous spectrum; `ζ` lives in the even sector, through `E`.
* **Maass–Selberg** (`RH.EisensteinRung.msKernel`, `ms_line_nonneg`, `MaassSelbergRealisation` named), the Lax–Phillips margin
  (`plans_2026-11-02/lp_margin/`, `Vendor/Nov02/LPMargin.lean`).
* **Bessel**: `RH.Bessel.ArchBessel.besselKernel` (`= 2K_ν`), its Mellin transform, the Mellin characterization
  `eq_mul_cpow_mul_besselKernel_of_…_mellin_eq_…`, Whittaker-ODE uniqueness; the Fourier coefficients `a_n(y)` of waves
  (`Vendor/Whole/Dec22/HartnollAdelic/WaveCoeff.lean`).
* **Today**: `LatticeGenerator.lean` (resonances = zeros/2, the generator, the model semigroup at rate `¼`).

## What is missing

The even sector of `L²(Γ\ℍ)` (constants, even cusp forms, the Eisenstein integral) and its spectral decomposition; the energy
space and wave group; Lax–Phillips's translation representation at the cusp; the abstract Lax–Phillips theorem (eigenvalues of
the compressed group = poles of the scattering function), which needs a Hardy/Paley–Wiener model Mathlib does not have.

## Layers

**L1. The Eisenstein series on the line and in the cusp.**
* 1a (me, now) `eisCont z s = eisStar z s / Λ(2s)`: equal to the lattice sum for `Re s > 1`; holomorphic on `Re s = ½`, `s ≠ ½`
  (`Λ(1 + 2it) ≠ 0`); `E(z, s) = φ(s) E(z, 1 − s)`; `|E(z, ½ + it)| = |E(z, ½ − it)|`.
* 1b (Track A) joint continuity and local bounds of `eisStar` in `(z, s)` from the theta representation (`latC` continuous in
  `z`; the bound on `Θ_z − 1` uniform on compacts), so that `s ↦ ∫₀¹ E(x + iy, s) dx` is holomorphic.
* 1c (Track A) the constant term everywhere: `∫₀¹ E(x + iy, s) dx = y^s + φ(s) y^{1−s}` off the poles (identity theorem from
  `eisensteinE_constantTerm`): the incoming and outgoing waves at the cusp, `φ` the reflection coefficient.
* 1d (Track A) `E(z, s) − y^s − φ(s) y^{1−s} = O(y^{−N})` as `y → ∞`, uniformly for `s` in compacts off the poles.

**L2. The even sector.**
* 2a (Track C) `L²` of the even table (Neumann walls) and the Laplacian there, reusing `BilliardBound`'s fundamental domain and
  smoothing operator; compactness on the cuspidal part (zero constant term above a height).
* 2b (Track C) the Maass–Selberg relations for truncated Eisenstein series, from 1c–1d (proving `MaassSelbergRealisation` or its
  truncated form).
* 2c (Track C/D) the Eisenstein transform `f ↦ ⟨f, E(·, ½ + it)⟩` as an isometry from the continuous subspace onto `L²(ℝ₊)`, and
  `L²_even = ℂ·1 ⊕ cusp ⊕ ∫ E`: Roelcke–Selberg for the even half. **The largest step.**

**L3. The wave group** (Track D, after 2c): `u_tt = (Δ + ¼)u` on the continuous subspace is diagonal in the Eisenstein transform;
energy space; unitary wave group.

**L4. The abstract Lax–Phillips theorem** (Track B, independent, now): for a system with a translation representation in which
scattering is multiplication by an inner function `S`, the compressed group's eigenvalues are the zeros of `S` in the half-plane.
Needs a Paley–Wiener model on `L²(ℝ)` (functions supported on a half-line ↔ a Hardy space), built on Mathlib's Fourier transform.

**L5. Assembly** (me): the Lax–Phillips system of the modular surface from L1–L4 (incoming and outgoing data at the cusp,
translation representation = Eisenstein transform then Fourier in `log y`, scattering `φ(½ + iσ)`); `ModularSpectrum` as a
theorem; joined to `LatticeGenerator.lean`.

Dependencies: 1c needs 1b; 2b needs 1c, 1d; 2c needs 2a, 2b; L3 needs 2c; L5 needs all. L4 is independent.

## Agents

* **Wave 1, in parallel**: Track A (L1b–1d, Opus), Track B (L4, Opus), Survey S (Sonnet, read-only: what of `BilliardBound`,
  `WaveBasis`, `HartnollAdelic`, `LimitsAreArea`, `EisensteinRung`, `LPMargin` transfers to the even sector, with a table of
  names and statements). Me: 1a.
* **Wave 2**: Track C (2a–2b, Opus), briefed from S's table.
* **Wave 3**: 2c and L3 (Opus), then L5 (me).

Rules for every agent: never Fable (`model` set to `opus` or `sonnet`); the brief opens with the CLAUDE.md search rule and the
hits above, with files and statements; the agent sends its table of tree hits before any Lean; Lean goes in
`Vendor/Whole/Dec30/WaveSystem/<Track>/`; one Lean build at a time per agent, at most two at once on the Mac, always
`sh scripts/memguard.sh 1500 0 3600 sh scripts/lean_queue.sh <Module>`; no commits by agents (I commit through a private index).

## Status (2026-12-30)

* **L4, Track B, done in its exponential form** (`WaveSystem/TrackB/`, 7 modules, 99 theorems, standard axioms; build checked
  here). `ExpSystem`: a unitary group, an incoming space, and profiles with `U(−t)e ≡ e^{conj(μ) t} e (mod Dm)` give a
  `LaxPhillips` structure (`toLP`) whose every eigenvalue is a rate (`isEigen_imp`, no hypothesis); conversely each minimal
  profile is an eigenvector (`isEigen_of_minimal`). Realised on `L²(ℝ)` by translations and the Laplace kernels
  `1_{x≥0} e^{conj(μ) x}` (`HalfLine`), on `ℓ²(ι, L²(ℝ))` (`hsLP_isEigen_iff`), and for finitely many rates on one line
  (`lineLP_isEigen_iff_of_finite`, from Dedekind independence). **`cuspLP_modularSpectrum`**: the cusp model (one channel
  per resonance) satisfies `ModularSpectrum`, so `rh_iff_LP_vertical`, `rh_iff_LP_decay` hold of it with no hypothesis. A model:
  the identification with the surface's wave group is L2c, L3, L5. Not done: the one-channel converse for infinitely many rates
  (minimality = Blaschke condition) and the general inner-function theorem; missing from Mathlib: L² Fourier = integral Fourier
  on L¹ ∩ L², Fourier intertwining translation and modulation, H²(ℂ₊) with Paley–Wiener, Fatou boundary values.
* **L1b–1d, Track A, done** (`WaveSystem/TrackA/`, 8 modules, 78 theorems, standard axioms; build checked here). The
  Poisson-summed lattice theta splits into the axis modes `mk = 0` (`ctTheta`, independent of `x`) and the off-axis modes
  (`rTheta`, each of size `e^{−πy(tm² + k²/t)}`, `tm² + k²/t ≥ 2`); `ctPair` is a weak FE pair, `rPair` a strong one, so
  `E* = Λ_ct/2 + Λ_r/2` with `Λ_r` entire (`eisStar_split`). 1b: `continuousOn_eisStar₂` (jointly off `0, ½, 1`),
  `differentiableOn_integral_eisStar` (including `½`). 1c: **`integral_eisStar_eq`**, `∫₀¹ E* dx = Λ(2s) y^s + Λ(2s − 1) y^{1−s}`
  at every `s ∉ {0, ½, 1}`; the two poles at `½` cancel in the sum. 1d: **`cusp_bound`**, `‖E* − Λ_ct/2‖ ≤ C √y e^{−2πy}` for
  `y ≥ 1`, uniform in `x` and in vertical strips; `cusp_bound_eis` for `E − y^s − φ(s) y^{1−s}`. Not done here: bounds on
  `z`-derivatives of `E` in the cusp (C2's `py_Fs_le` gives the growth it needs); joint continuity at `s = ½` is in `HalfPoint`.
* **Track C1, done: `E` is a Laplace eigenfunction** (`WaveSystem/TrackC1/`, 5 modules, 43 theorems, standard axioms; build
  checked here). The tree's open `hypLap_eisensteinE` (cut from `intake/raw/plans_2026-11-01/scattering/Scattering.lean:1046`,
  same statement) is proved without differentiating the lattice sum: a point-pair operator commutes with every motion, so it
  scales each `Im(γz)^s` by `hsel k s` (`opk_eisSummandS`, via `rowM`) and hence `E` (`opk_eisensteinE`); smoothing then
  differentiating is smoothing by `D k` (`Lh_op`), tested on `y^s` this is `hsel (D k) s = −s(1−s) hsel k s` (`hsel_D`), and the
  shrinking kernels give some `k` with `hsel k s ≠ 0` (`exists_hsel_ne`, from `op_kap_tendsto`). General tool: `hypLap_of_opk`
  (any continuous point-pair eigenfunction is smooth with the eigenvalue of `y^s`). Continued: `lap1_eisStar`, `lap1_eisCont`
  for `s ∉ {0, ½, 1}`, `lap1_eisCont_line` (eigenvalue `t² + ¼`, `t ≠ 0`). The point `s = ½`, left open here,
  is closed in `WaveSystem/HalfPoint.lean` (below).
* **L1 closed at `s = ½`** (`WaveSystem/HalfPoint.lean`, me, 10 theorems, standard axioms). With `Λ = Λ₀ − 1/u − 1/(1 − u)` the two
  waves' poles at `½` combine into `(y^{1−s} − y^s)/(1 − 2s) = y^s ∫₀¹ log y · e^{τ(1−2s) log y} dτ` (`ctFill`, `ctFill_eq`),
  continuous through `½` (`continuousAt_ctFill₂`); so `Λ_ct/2 = ctFill` at every `s ≠ 0, 1` (`ctPair_eq_ctFill`) and
  **`continuousOn_eisStar_all`**: `E*` is jointly continuous on `ℍ × (ℂ \ {0, 1})`. Through C1's reduction:
  **`lap1_eisStar_all`**, **`lap1_eisCont_all`** (`ΔE = s(1 − s)E` at every `s ≠ 0, 1`), **`lap1_eisStar_half`**
  (`ΔE*(·, ½) = ¼ E*(·, ½)`, the bottom of the continuous spectrum), **`integral_eisStar_half`** (its constant term
  `√y (log y + 2Λ₀(1) − 2)`, the degenerate wave where `y^s` and `y^{1−s}` coincide).
* **L2b, Track C2, done: Maass–Selberg** (`WaveSystem/TrackC2/`, 11 modules, 142 theorems, standard axioms; build checked
  here). **`maassSelbergRealisation : ∀ T ≥ 1, RH.EisensteinRung.MaassSelbergRealisation T`**, realised in `L²(tile)` by
  `√2 · truncEis T s`, `truncEis` the class of `E(·, s) − 1_{y>T}(y^s + φ(s) y^{1−s})` (`inner_truncEis`:
  `⟪Λ^T E_t, Λ^T E_s⟫_{tile} = ½ msKernel T s t`, the ½ the tile's share of the `SL₂(ℤ)` domain). So the tree's
  `ms_line_nonneg_vendored` holds with no hypothesis (`RH.WaveSystem.TrackC2.ms_line_nonneg`, `T ≥ 1`). Route: `E*` is
  invariant under `z + 1`, `−1/z`, `−z̄` (`eisStar_T`, `eisStar_S`, `eisStar_J`, by reindexing `ℤ²`), so its normal derivative
  vanishes on the three walls (`px_zero`, `px_half`, `radial_zero`); Green's second identity on the table cut at `Y`
  (`green2_trunc`, the round wall by the substitution `y = √(1 − x²)`, `arc_subst`) moves the bulk to the flux at the top; above
  `T` only the constant terms survive, as a Wronskian (`ms_abstract`, `wr_ctE`); `wave_Es` checks every hypothesis for `E` from
  Tracks A and C1, and `py_Fs_le` (derivative growth in the cusp) comes from writing `E* = hsel⁻¹ · op(Phi k) E*`. Also
  L2a pieces: `extE`, `KopE`, `KopE_symm` (the even smoothing operator, self-adjoint), `wirtinger_half`
  (`4π² ∫₀^{½}|f|² ≤ ∫₀^{½}|f′|²` for zero mean). Not done: the constant-term map on `L²` commuting with smoothing (step 2) and
  the compactness of `KopE²` on the cuspidal even part (step 4); heights `0 < T < 1`.
* **Next**: 2c (the Eisenstein transform, Roelcke–Selberg for the even half) and L3 (the wave group), then L5. Maass–Selberg
  is the Gram identity 2c needs: it is the isometry of the Eisenstein transform on truncated packets.

## 2c: the Eisenstein transform (started 2026-12-30)

Tom, 2026-12-30: "Start 2c, the Eisenstein transform".

**First input, proved (me):** `RH.WaveSystem.norm_phi_le` (`WaveSystem/PhiBound.lean`): `‖φ(s)‖ ≤ 1 + (2 Re s − 1)/|Im s|` for
`Re s > ½`, `Im s ≠ 0`, from Maass–Selberg at height `1` (`(1 − |φ|²)/(2σ − 1) − Im φ/t = ‖Λ¹E(·, s)‖² ≥ 0`), and
`norm_phi_le_two_mul` (`≤ 2σ₀` on `½ < Re s ≤ σ₀`, `|Im s| ≥ 1`). No bound on `1/ζ` is needed to move contours. Shared
conventions in `WaveSystem/Profile.lean`: `Profile` (smooth compactly supported `k`, `h(y) = k(log y)`), `hhat P s = ∫ k(u)e^{−su}du`,
`Profile.lap` (`k′ − k″`), `ipLine g h σ`, `eisT P t = ĥ(½ + it) + φ(½ − it) ĥ(½ − it)`.

**The argument** (pseudo-Eisenstein series; Iwaniec, *Spectral Methods*, ch. 7):
1. `Ψ_P(z) = Σ_{W∞\W} h(Im gz)` (the tree's `incEis`, complex-valued) is `W`-invariant, bounded, and vanishes on the tile above the
   top of `supp h`, so it lies in `L²(tile)`. Unfolding: `∫_tile conj(F) Ψ_P = ½ ∫₀^∞ h(y) conj(ct F(y)) dy/y²`.
2. Hence `⟪1, Ψ_P⟫ = ½ ĥ(1)`, `⟪E(·, ½ + it), Ψ_P⟫ = ½ eisT P t`, `(span Ψ)ᗮ` = the even functions with zero constant term, and
   `ΔΨ_P = Ψ_{P.lap}` with `ĥ_{P.lap}(s) = s(1 − s) ĥ(s)`.
3. For `σ > 1`: `Ψ_P = (1/2πi) ∫_{(σ)} ĥ(s) E(·, s) ds`, so `ct Ψ_h(y) = h(y) + (1/2π) ∫ φ(s) ĥ_h(s) y^{1−s} dt`, and
   `⟪Ψ_g, Ψ_h⟫ = ½ ipLine g h σ`.
4. `ĥ` decays like `C/(1 + t²)` in strips and `φ` is bounded there (1st input), so the line moves to `Re s = ½` past the one pole
   `s = 1` (residue `3/π`): `ipLine g h σ = (3/π) ĥ_h(1) conj ĥ_g(1) + (1/4π) ∫ eisT_h(t) conj eisT_g(t) dt`.
5. Plancherel: `⟪Ψ_g, Ψ_h⟫ = ⟪Ψ_g, 1⟫⟪1, Ψ_h⟫/vol(tile) + (1/2π) ∫ conj⟪E_t, Ψ_g⟫ ⟪E_t, Ψ_h⟫ dt`. The Eisenstein transform
   `f ↦ (t ↦ ⟪E(·, ½ + it), f⟫)` extends from `span Ψ ⊖ ℂ·1` to an isometry of the continuous subspace into `L²(ℝ, dt/2π)`, and
   `L²_even = ℂ·1 ⊕ L²_cont ⊕ L²_cusp`, with the Laplacian acting on `L²_cont` as multiplication by `¼ + t²`.

**Step 4, Track D2, done** (`WaveSystem/TrackD2/`, 6 modules, 52 theorems, standard axioms; build checked here).
**`ipLine_eq`**: `ipLine g h σ = (3/π) ĥ_h(1) conj ĥ_g(1) + (1/4π) ∫ eisT_h(t) conj eisT_g(t) dt` for `σ > 1`, in `Profile.lean`'s
terms. Transform basics from the tree's paper Fourier transform (`Zeta23.paperFT`, its derivative, size and inversion lemmas):
`differentiable_hhat`, `norm_hhat_le` (`C/(1 + t²)` in strips), `hhat_inversion`, `hhat_lap`. `parseval_half` (Plancherel for
`k(u)e^{−u/2}` via `HasCompactSupport.toSchwartzMap`). `phiT = update φ ½ (−1)` is holomorphic on `Re s ≥ ½` off `1`
(`phiT_differentiableAt`, the removable point by `tendsto_phi_half`), unitary on the whole line, bounded by `norm_phi_le_two_mul`;
`phi_mul_sub_pole` gives the simple pole at `1` with residue `3/π` (FLT's `eisensteinScattering_residue_one`). `contour`: the
residue theorem on `[½, σ] × [−T, T]` (PNT+'s `residueTheorem_finset`), `T → ∞`. `ipLine_self`: `(3/π)‖ĥ(1)‖² + (1/4π)∫‖eisT‖²`,
real and nonnegative. The symmetrisation `t ↔ −t` is the scattering identity `|φ(½ − it)| = 1`; the zeros of `ζ` never enter.

**Steps 1–3, Track D1, done** (`WaveSystem/TrackD1/`, 7 modules, 89 theorems, standard axioms; build checked here). `pseis P`
(`Σ_W 1_{strip}(gz) h(Im gz)`), W-invariant, absolutely summable, zero above `e^R` on the tile, bounded there (`eisW_le`, every
image of `z` at height `Im z` or `≤ 1/Im z`), `pseisH P : H`. Unfolding (`integral_tile_pseis`, complex, from the tree's ENNReal
`lintegral_tile_incEis` for integrability). **`inner_one_pseis`** (`⟪1, Ψ⟫ = ½ ĥ(1)`), **`inner_Es_pseis`**
(`∫_tile conj E(·, ½ + it) Ψ = ½ eisT P t`, `t ≠ 0`; `E*` W-invariant from S, T, J), **`orthogonal_pseis`** (`(span Ψ)ᗮ` = zero
constant term a.e., by the fundamental lemma in `u = log y`), `tsum_strip_cpow` (the W-sum of `Im^s` is `eisensteinE` for
`Re s > 1`), `pseis_eq_integral` (`Ψ_P = (1/2π) ∫ ĥ(σ + it) E(·, σ + it) dt`), **`inner_pseis`** (`⟪Ψ_g, Ψ_h⟫ = ½ ipLine g h σ`).
Not done: `hypLap (pseis P) = pseis P.lap` (needs a locally constant choice of coset representatives).

**Step 5, the join (me, `WaveSystem/Plancherel.lean`, 6 theorems, standard axioms).** **`plancherel_pseis`**:
`⟪Ψ_g, Ψ_h⟫ = (3/2π) ĥ_h(1) conj ĥ_g(1) + (1/8π) ∫ eisT_h conj eisT_g` (`inner_pseis` then `ipLine_eq`, at `σ = 2`);
**`plancherel_pseis_spectral`**: `⟪Ψ_g, Ψ_h⟫ = ⟪Ψ_g, 1⟫⟪1, Ψ_h⟫/vol(tile) + (1/2π) ∫ conj⟪E_t, Ψ_g⟫⟪E_t, Ψ_h⟫ dt`;
**`norm_sq_pseis`**; **`decomp_pseis`**: `closure(span Ψ) ⊔ cusp = ⊤` in `L²(tile)`, `mem_cusp_iff` (zero constant term). This is
Roelcke–Selberg for the even continuous spectrum on the pseudo-Eisenstein series: constants with weight `1/vol` and the
Eisenstein series on the line with `dt/2π`, nothing else. **Open in 2c:** the Eisenstein transform as an isometry of the
continuous subspace onto `L²(ℝ₊, dt/π)` (extension from the span by continuity, linear in the profile, surjective by density of
the `ĥ`), and `Δ` acting as `¼ + t²` there (needs D1's open `hypLap (pseis P) = pseis P.lap`; D2's `hhat_lap` is ready).

**Δ = ¼ + t², Track E2, done** (`WaveSystem/TrackE2/`, 6 modules, 54 theorems, standard axioms; build checked here).
`pseisS P z = ½ Σ_{(c,d)=1} h(Im z/|cz + d|²)`, the smooth pseudo-Eisenstein series, the cosets `W∞\W` labelled by bottom rows as
the tree's `eisensteinE` is: no indicator, every point (walls included) sees every coset once; `pseisS_eq_pseis` (generic
points), `pseisH_ae_pseisS`, `pseisS_smul` (W-invariant everywhere), `eventually_ht_lt`/`local_sum` (locally a finite sum),
`C2_pseisS`. `lap1_h`: `Δ h(Im z) = (P.lap).h(Im z)`; **`lap_pseisS`**: `ΔΨ_P = Ψ_{P.lap}` at every point (term by term, Δ
commuting with W, `lap1_W`, `lap1_sum`); `toLp_lap_pseisS`: the class of `ΔΨ_P` is `pseisH P.lap`. Transform side: **`eisT_lap`**
(`eisT P.lap = (¼ + t²) eisT P`), `hhat_lap_one`, **`plancherel_lap`** (`⟪Ψ_g, ΔΨ_h⟫ = (1/8π) ∫ (¼ + t²) eisT_h conj eisT_g`),
`inner_lap_symm`, **`inner_lap_ge_norm`** (`Re⟪Ψ_h, ΔΨ_h⟫ ≥ ¼ ‖Ψ_h − constant part‖²`: the spectral gap ¼ off the constants),
`laplacian_eisenstein_transform` (all of it in one statement), `lap1_iterate_pseisS`, `eisT_iterate`. Not done: C^∞ (C² suffices);
the closure of Δ from the span to the continuous subspace (with E1's isometry).

**The isometry, Track E1, done** (`WaveSystem/TrackE1/`, 7 modules, 150 theorems, standard axioms; build checked here).
`AddCommGroup`/`Module ℂ Profile`, everything linear in the profile (`pseisL : Profile →ₗ H`). **`oneH_mem_closure`**: the constants
are limits of pseudo-Eisenstein series whose profiles are pushed down to `y → 0` (distance to the mean `≤ ∫‖k‖²e^{−u}`, which shrinks
like `e^{−n}` with `ĥ(1)` fixed): the residue of `φ` at `1` is a limit of the continuous family. **`decomp_three`**:
`L²(tile) = ℂ·1 ⊕ Hc ⊕ cusp`, pairwise orthogonal, `Hc = closure(span Ψ) ⊓ 1ᗮ`. **`eisTransform : Hc →ₗᵢ L²(ℝ)`**
(`LinearMap.extendOfNorm` from `Ψ_P − c_P·1 ↦ (8π)^{−½} eisT P`, `denseRange_QcL`); **`range_eisTransform`**: onto
`Sym = {F : F(−t) = φ(½ + it) F(t)}` (`eisT_neg`; density of `ĥ(½ + i·)` by the unitary L² Fourier transform and the fundamental
lemma, `orth_range_AL`); `exists_eisTransform_ne_zero`. **`eisHalf : Hc ≃ₗᵢ L²(ℝ₊)`** (`symEquiv`: an element of `Sym` is free on
`t > 0` and fixed on `t < 0` by `|φ| = 1`), `eisHalf_pseis_ae`: `↦ (4π)^{−½} eisT P`, i.e. `f ↦ π^{−½}⟪E_t, f⟫` unitary onto
`L²(ℝ₊, dt)`: `L²(ℝ₊, dt/π)` in `⟪E_t, f⟫`.

**2c complete (me, `WaveSystem/ContinuousSpectrum.lean`, 5 theorems, standard axioms).** `Qv_lap`: `Ψ_{P.lap}` has no constant part
and is the class of `ΔΨ_P`; **`eisTransform_lap`**, **`eisHalf_lap`**: in the Eisenstein transform `Δ` is multiplication by
`¼ + t²`; **`continuous_spectrum`**: `L²(tile) = ℂ·1 ⊕ Hc ⊕ cusp` and a unitary `U : Hc ≃ₗᵢ L²(ℝ₊)`, `(4π)^{−½} eisT` on the dense
family, carrying `Δ` to `¼ + t²`. The even continuous spectrum of the space of lattices is one copy of `L²(ℝ₊)`, each eigenvalue in
`[¼, ∞)` once. Open: `Δ` as a self-adjoint operator on all of `Hc` (closure from the dense family); cuspidal compactness (2a step 4);
L3, L5.

**Tracks:** D1 (Opus, `WaveSystem/TrackD1/`): steps 1–3, the automorphic side. D2 (Opus, `WaveSystem/TrackD2/`): the transform's
basics (holomorphy, decay, inversion, `hhat_lap`) first, then step 4. Step 5 is the assembly, after both.

## L3: the wave group on the continuous part (started 2026-12-30)

Tom, 2026-12-30: "Commit, start L3 / Commit E1 and the join, then build the wave group on the continuous part".

**What the tree has.** `LPMargin.lean` (paper setup): in the cusp `u = y^{½} v(log y, t)` turns `u_tt = −(Δ − ¼)u` into `v_tt = v_rr`,
the wave group is translation in `r = log y`, `D±` are data supported high / low in the cusp and outgoing / incoming, the inner
function is `Θ(w) = φ(½ + w)(w − ½)/(w + ½)`. `Evolution/Diagonal.lean` (`flow`, `gen`, `hasDerivAt_flow`): unitary groups for
discrete spectrum only. TrackB `transl` (translation on `L²(ℝ)`). No automorphic wave group, energy space or translation
representation anywhere.

**The argument.**
1. The profile shift `(S_τ k)(u) = e^{−τ/2} k(u + τ)` has `ĥ_{S_τ P}(s) = e^{τ(s−½)} ĥ_P(s)`: on the line `e^{±iτt} ĥ(½ ± it)`, and in
   `κ = k e^{−u/2}` (`= y^{−½} h`) it is pure translation `κ ↦ κ(· + τ)`: the cusp is a free wave line in `log y`.
2. On `H_c ≅ L²(ℝ₊)` (`eisHalf`) the functions of `√(Δ − ¼)` are multiplications. The half-wave group `e^{iτ√(Δ−¼)}` is
   multiplication by `e^{iτt}`; `cos(τ√(Δ−¼))` and `sin(τ√(Δ−¼))/√(Δ−¼)` by `cos τt`, `sin τt / t`. Since
   `cos(τt) eisT_P = ½(eisT_{S_τ P} + eisT_{S_{−τ} P})`, **d'Alembert**: `cos(τ√(Δ−¼)) Ψ_P = ½(Ψ_{S_τ P} + Ψ_{S_{−τ} P})` (mean-free parts).
3. The wave equation `u'' = −(Δ − ¼)u` holds for dense data, `(Δ − ¼)` on the dense family being `Ψ_{P.lap} − ¼Ψ_P ↔ t²`; energy
   `‖√(Δ−¼) u‖² + ‖u′‖²` is conserved.
4. Energy space in spectral coordinates: `G(t) = t û(t) − i v̂(t)`, `G(−t) = t û(t) + i v̂(t)` for `t > 0` (`û = eisHalf u`): unitary
   onto `L²(ℝ)`, and the wave group becomes multiplication by `e^{iτt}` on all of `ℝ`; the L² Fourier transform turns it into
   translation: the **translation representation**. For cusp data the outgoing representation is `κ` itself.

**Steps 1–3, Track F1, done** (`WaveSystem/TrackF1/`, 6 modules, 114 declarations, standard axioms; build checked here).
`Profile.shift`, **`hhat_shift`** (`ĥ_{S_τ P}(s) = e^{τ(s−½)} ĥ(s)`), `eisT_shift`, **`cos_mul_eisT`**, `cconst_shift` (`e^{τ/2}`),
**`kappa_shift`** (`κ_{S_τ P}(u) = κ_P(u + τ)`: translation in `log y`). `mulL`, `mulIso` (multiplication operators on `L²(μ)`),
`continuousAt_of_ae`, `hasDerivAt_of_ae` (L²-valued continuity and derivatives by domination). **`halfWave : Hc ≃ₗᵢ Hc`**
(`e^{iτt}` in the spectral variable), `halfWave_mul`, `halfWave_zero`, `continuous_halfWave`, **`halfWave_pi_ne`** (not the
identity), `cosWave`, `sinWave`, **`dAlembert`**: `cos(τ√(Δ−¼))(Ψ_P − c_P) = ½(Ψ_{S_τ P} − c + Ψ_{S_{−τ} P} − c)`;
`dAlembert_pseis` (on the series themselves the constant comes with `cosh(τ/2)`: the mode `Δ = 0` is `t = ±i/2`, where
`cos(τt) = cosh(τ/2)` grows, so `H_c` is exactly where the evolution is unitary). `Aqc` (`Δ − ¼` on the dense family, `t²`
spectrally), **`hasDerivAt_cosWave`**, **`hasDerivAt_sinWave`**, `hasDerivAt_wave`, `hasDerivAt_waveVel`, **`wave_equation`**
(`u″ = −(Δ − ¼)u`), **`energy_conservation`** (frequency by frequency), `energy_norm`. Not done: `Δ − ¼` and `√(Δ − ¼)` as closed
operators on all of `H_c`; `sinWave`/`halfWave` have no single-profile form (φ couples `t` and `−t`).

**Step 4, Track F2, done; L3 complete** (`WaveSystem/TrackF2/`, 9 modules, 191 declarations, standard axioms; build checked
here). `modL2` (multiplication by `e^{iτt}` on `L²(ℝ)`, strongly continuous); **`fourier_transl`**: `FT (transl τ f) =
modL2 (−2πτ) (FT f)` on all of `L²` (Schwartz functions, then `DenseRange.equalizer`), `fourier_modL2`; `dil` (dilations). Energy
space `En = WithLp 2 (L²(ℝ₊) × L²(ℝ₊))`, **`gluE : En ≃ₗᵢ L²(ℝ)`** (`G(s) = a − ib`, `G(−s) = a + ib`, over `√2`),
**`gluE_waveFun`**: the free wave evolution is `modL2 τ`; `wave τ : En ≃ₗᵢ En`. **`transRep = FT ∘ dil 2π ∘ gluE`**,
**`transRep_wave`**: the wave group is translation by exactly `τ`. `inRep`, `outRep` (multipliers `mIn`, `mOut = φ(½ + is) mIn`),
`scat = 𝓕⁻¹ φ(½ + i·) 𝓕`, `outRep_eq_scat` (by definition of `mOut`). Automorphic link: `memLp_tEis`, `energyData P R = (tû₀, v̂₀)`,
**`norm_sq_energyData`** (`= Re⟪u₀, Δu₀⟫ − ¼‖u₀‖² + ‖v₀‖²`, the conserved energy). Cusp data: `velP P` (`k₁ = ½k − k′`,
`ĥ_{P₁}(s) = (½ − s)ĥ(s)`, `κ_{P₁} = −κ_P′`); **`outRep_outData`**: the outgoing representation of outgoing cusp data is
`−i κ_{P₁}`, its own profile; **`outRep_mem_Dp`** (profile supported in `u ≥ 0`, `τ ≥ 0`: in TrackB's `DmL2ᗮ`); **`inRep_inData`**,
**`inRep_mem_Dm`**; `outRep_inData`: incoming cusp data comes out as `scat` of its reflected profile; `energy_outData`.
Correction to the brief: one half of `G` vanishing is a Paley–Wiener condition, not "outgoing"; outgoing is `mOut` stripping
the phase. Not done: `D±` as closed subspaces of `En` with `D₊ ⊥ D₋`; energy data on all of `H_c`; `scat` inner (Paley–Wiener).

**Next: L5.** `D₊ = outRep⁻¹(L²[0, ∞))`, `D₋ = inRep⁻¹(L²(−∞, 0])`, the cusp data dense in each; `K = (D₊ ⊕ D₋)ᗮ`; a
`RH.Paths.Scattering.LaxPhillips En` from `wave`, `D±`; `Z(τ) = P_K wave(τ)|_K`; its eigenvalues vs the zeros of the inner function
`Θ(w) = φ(½ + w)(w − ½)/(w + ½)` (LPMargin), which is where TrackB's abstract theorem (exponential data, or Hardy space for the
general inner case) meets the surface.

**Tracks:** F1 (Opus, `WaveSystem/TrackF1/`): steps 1–3 (the shift, multiplication operators on `L²(ℝ₊)`, the half-wave group, the
cosine and sine families, d'Alembert, the wave equation and energy for dense data). F2 (Opus, `WaveSystem/TrackF2/`): step 4 (the
energy space in `G`-coordinates, the free wave group on `L²(ℝ)`, the L² Fourier transform intertwining modulation and translation,
the translation representation). L5 then needs `D±`, `K = (D₊ ⊕ D₋)ᗮ` and the scattering operator `𝓕⁻¹ φ(½ + i·) 𝓕`.

## L5: the Lax–Phillips system of the surface (started 2026-12-30)

Tom, 2026-12-30: "Commit, start L5 / Commit F2, then build D±, K and the Lax–Phillips system of the surface".

**The choice of D±.** In F2's representations: `D₊ = outRep⁻¹(L²[0, ∞))`, `D₋ = inRep⁻¹({g ∈ L²(−∞, 0] : ∫ g(u) e^{u/2} du = 0})`.
Orthogonality is `⟨f, 𝓕⁻¹ φ(½ + i·) 𝓕 g⟩ = 0` for `f` on `[0, ∞)`, `g` on `(−∞, 0]`: push the contour into the half-plane where both
Fourier transforms continue (`Re s > ½`, where `φ` is holomorphic but for `s = 1`) and let it go to infinity; the one obstruction is
the pole of `φ` at `s = 1` (the constant mode, residue `3/π`), whose residue is proportional to `∫ g e^{u/2}`, so `D₋` carries that
one constraint. In Hardy terms the constraint is the Blaschke factor of LPMargin's `Θ(w) = φ(½ + w)(w − ½)/(w + ½)`: `D₋ ↔ Θ·H²₋`,
`K ≅ H²₋ ⊖ Θ H²₋` (the model space), whose eigenvalues are `s − ½` at the poles of `φ` in `0 < Re s < ½`: `ModularSpectrum`.
Inputs for the contour: `phiT` holomorphic on `Re s ≥ ½` off `1` (D2), `norm_phi_le` for `|Im s| ≥ 1`, and for `Re s ≥ 3/2` the bound
from `P2MW.S_Zeta23_WeilEF_zeta_logDeriv_partial_fraction.norm_riemannZeta_le_of_two_le_re` / `_ge_` (`‖ζ‖ ∈ [2 − π²/6, π²/6]` on
`Re ≥ 2`) and the Gamma ratio by the Beta integral; Fourier transforms of functions of compact support on a half-line decay
exponentially in the half-plane.

**Tracks.** G1 (Opus, `WaveSystem/TrackG1/`): `scat_orth` (the orthogonality above, by density to compactly supported smooth `f`, `g`
and the contour); stretch: for a nontrivial zero `ρ`, the exponential of the resonance is orthogonal to `scat` of the constrained
incoming space (one more residue, killed by `ζ(ρ) = 0`): the resonance vectors lie in `K`. G2 (Opus, `WaveSystem/TrackG2/`): `Dp`,
`Dm` as closed subspaces of `En`, invariance, `surfaceLP : RH.Paths.Scattering.LaxPhillips En` (orthogonality from G1's
`scat_orth`), `K`, `Z`, the tree's `Z_add`, `norm_Z_le`, `eigen_re_nonpos` for it, and density of the actual cusp data in `D±`.

**L5 status (2026-12-30).**
* **G1 done** (`WaveSystem/TrackG1/`, 10 modules, 122 declarations, standard axioms; build checked here). **`scat_mem_DmL2`**: `scat`
  maps `L²(−∞, 0] ∩ expLᗮ` into `L²(−∞, 0]` (scattering keeps incoming data incoming), hence **`scat_orth`** and `Dp_orth_Dm`;
  `exists_nontrivial`. Proof: both slots reduced to test functions by the fundamental lemma, the contour pushed to `Re s = +∞`
  (D2's `contour` by name; `norm_phi_le_far`: `‖φ‖ ≤ C` on `Re s ≥ 3/2` by the Beta and ζ bounds; one-sided supports decay like
  `e^{−εσ}`, `norm_hhat_le_of_ge`), the one residue at `s = 1` killed by the constraint. Resonances: `contour_gen`, `resL`
  (`1_{u<0} e^{(s̄₀ − ½)u}`), `Rf_symm_resL`, `res_orth_of`, **`phiT_one_sub_half`** (`φ(1 − ρ/2) = 0` at a nontrivial zero),
  **`res_orth`**, **`res_mem_K`**, **`shift_resL`**, `neg_resA_one_sub_half`.
* **G2 done** (`WaveSystem/TrackG2/`, 7 modules, 104 declarations, standard axioms). `Dp`, `Dm` (closed, invariant),
  **`surface : LaxPhillips En`** (no hypothesis: `scatOrth` from G1), `surface_mem_K_iff`, the tree's `Z_add`, `norm_Z_le`,
  `eigen_re_nonpos` for it; **`closure_span_outData`**, **`closure_span_inData`** (`D±` are the closed spans of the cusp waves leaving
  and entering, by du Bois-Reymond, `dbr`, with one constraint for `D₋`); **`inData_mem_Dm_iff`** (the constraint is `ĥ_P(1) = 0`, the
  mean of the profile); `Dp_ne_bot`, `Dm_ne_bot`.
* **The join (me, `WaveSystem/Resonances.lean`, 8 theorems, standard axioms).** `resVec_mem_K`; **`Z_resVec`**: `Z(τ) e_ρ =
  e^{conj(ρ/2 − ½)τ} e_ρ` (`U(τ)e_ρ − e^{−aτ}e_ρ ∈ D₊ ⊥ K`); **`surface_isEigen_of_pole`**, **`surface_modularSpectrum_mpr`**: every pole
  `s` of `φ` in `0 < Re s < ½` gives the eigenvalue `s − ½` of the surface's semigroup, the `⇐` half of `ModularSpectrum`;
  **`surface_resonance_decay`** (each decays at exactly `e^{−τ/4}`, the tree's RH); **`surface_vertical_imp_rh`** (if every eigenvalue
  has real part `−¼`, RH). **Open:** the `⇒` half (no other eigenvalues: completeness of the `e_ρ` in `K`, the model-space statement
  for `Θ`), hence `surface.ModularSpectrum`.

**The ⇒ half (started 2026-12-30; Tom: "Commit, attack ⇒ half").** Every eigenvalue of `surface` is a resonance, without the
model-space completeness:
1. On `D₋ᗮ` (which `U(τ)`, `τ ≥ 0`, keeps) the projection onto `K` is `1 − P_{D₊}`, and `P_{D₊}` is multiplication by `1_{[0, ∞)}` in
   the outgoing representation. So for `x ∈ K`, `outRep(Z(τ)x) = 1_{u<0} · transl τ (outRep x)`: `Z` is truncated translation.
2. An eigenvector `Z(τ)x = e^{μτ}x` therefore has `f = outRep x` with `f(u − τ) = e^{μτ} f(u)` a.e. on `u < 0`: `f = C e^{−μu} 1_{u<0}`,
   `Re μ < 0`, i.e. `f = C · resL s₀` with `s₀ = ½ − μ̄`, `Re s₀ > ½`.
3. `x ∈ K` says `⟪resL s₀, scat g⟫ = 0` for every `g ∈ L²(−∞, 0] ∩ expLᗮ`. The contour with the residue at `s₀` kept gives
   `⟪resL s₀, scat g⟫ = φ(s₀) ⟪resL s₀, g⟫` (G1's `res_orth_of` is the case `φ(s₀) = 0`); for `s₀ ≠ 1` some admissible `g` has
   `⟪resL s₀, g⟫ ≠ 0`, so `φ(s₀) = 0`; `s₀ = 1` (`resL 1 = expL`) is excluded since `scat` does not keep `L²(−∞, 0] ∩ expLᗮ`
   (the residue of `φ` at `1` is not zero).
4. `φ(s₀) = 0`, `Re s₀ > ½` gives `Λ(2s₀ − 1) = 0`, so `½ < Re s₀ < 1`, and `s = 1 − s̄₀` is a pole of `φ` in `0 < Re s < ½` with
   `μ = s − ½`.
Then `surface.ModularSpectrum`, and the original open `laxPhillips_modular_exists` (`intake/.../Scattering.lean:1219`) with `H` the
automorphic energy space. **Tracks:** H1 (Opus, `TrackH1/`): steps 1–2. H2 (Opus, `TrackH2/`): step 3 and the zero-to-pole
translation of step 4. The assembly is mine.

**H1 done** (`WaveSystem/TrackH1/`, 4 modules, 25 declarations, standard axioms; build checked here). `wave_sub_Z_mem_Dp`
(`U(τ)x − Z(τ)x ∈ D₊` for `x ∈ K`, from the tree's `U_mem_Dm_orth_vendored`, `mem_Dp_of_vendored`); **`outRep_Z`**: on `K`, `Z(τ)` is
the truncated right shift `1_{u<0} f(u − τ)` in the outgoing representation (Lax–Phillips' model operator);
**`exists_const_of_shift`** (by Fubini, `Measure.ae_ae_comm`), **`re_neg_of_memLp`**; **`eigen_exp`**: an eigenvector has
`outRep x = C · resL(½ − μ̄)`, `C ≠ 0`, `Re μ < 0`; `Z_of_outRep_eq` (the converse); **`isEigen_iff_orth`**: `surface.IsEigen μ ↔
Re μ < 0 ∧ resL(½ − μ̄) ⊥ scat(L²(−∞, 0] ∩ expLᗮ)`; `expVec_eq_resVec`; **`exists_isEigen_hardy`**: for every `T` there is `t > T`
with `surface.IsEigen (−¼ − it/2)` (Hardy's theorem, `RH.Hardy.hardy_zeta_vendored`): infinitely many eigenvalues, no hypothesis.
The ⇒ half now rests on H2's step 3 alone.

**H2 done** (`WaveSystem/TrackH2/`, 5 modules, 44 declarations, standard axioms; build checked here), for every `Re s₀ > ½`,
`s₀ ≠ 1`: `res_line_eq_zero_gen`; **`inner_resL_scat_eq`**: `⟪resL s₀, scat g⟫ = φ(s₀) ⟪resL s₀, g⟫` for admissible `g` (on the Fourier
side `resL s₀` is the half-plane kernel `1/(s̄₀ − ½ + it)`, so pairing evaluates at `s₀`); **`inner_resL_resL`**: the Gram matrix
`(a + b̄ − 1)⁻¹` (the Szegő kernel of `Re s > ½`); `gT = resL 2 − ½ expL`, **`exists_g_ne`**, **`orth_iff_phiT_eq_zero`** (the `K` condition
on an exponential is `φ(s₀) = 0`: the model-space picture for one exponential, without completeness); **`inner_expL_scat_gT`**:
`⟪expL, scat gT⟫ = 3/(4π)` (the limit `s₀ → 1`: the zero of the pairing meets the pole of `φ`, the residue `3/π` survives), so
`s₀ = 1` is never an eigenvalue; **`re_lt_one_of_phi_zero`**, **`pole_of_phi_zero`**, **`modular_of_orth`**.

**L5 complete: `ModularSpectrum` for the surface** (me, `WaveSystem/ModularSpectrum.lean`, 6 theorems, standard axioms).
**`surface_modularSpectrum : surface.ModularSpectrum`** (H1's `isEigen_iff_orth`, H2's `modular_of_orth`, and
`surface_modularSpectrum_mpr`); **`surface_isEigen_iff_zeta`**: the eigenvalues are exactly `ρ/2 − ½`, `ρ` a nontrivial zero;
**`laxPhillips_modular_exists`**: the second open declaration of the scattering file (`intake/.../Scattering.lean:1219`), word for
word, with `H = En`, the energy space of the even continuous spectrum in spectral coordinates (via the unitary `eisHalf`), and `D±`
the closed spans of the cusp waves; **`surface_rh_iff_vertical`**, **`surface_rh_iff_decay`** with no hypothesis;
**`surface_spectrum_vertical`** (the tree's RH: every eigenvalue on `Re μ = −¼`). Both open declarations of the original
scattering file (`hypLap_eisensteinE`, Track C1; `laxPhillips_modular_exists`, here) are now theorems. The goal stated at the top of
this plan is met. Not needed and not done: completeness of the resonance vectors in `K`; the even cusp forms (2a step 4).

## After L5: chasing Lax–Phillips further (2026-12-30)

Tom: "shouldnl't we chase lax philips more", "and big mathemtical phyiscs open theories", then "Deploy the cusp forms and the graph
with a cusp".

* **J1 (Opus, `WaveSystem/TrackJ1/`): the waves die, and the even cusp forms.** Every `x ∈ K` has `Z(t)x → 0` (from H1's `outRep_Z`:
  `‖Z(t)x‖² = ∫_{v < −t} |outRep x|²`). The cuspidal part: the constant term commutes with the smoothing operator (C2's step 2),
  the tail bound from `wirtinger_half` and `gradE_sq`, and compactness of `KopE²` on `cusp` by the `Pop_near` skeleton; so the cusp
  part splits into finite-dimensional Laplace eigenspaces, the standing waves of the full Lax–Phillips system.
* **J2 (Opus, `WaveSystem/TrackJ2/`): the graph with a cusp.** The 167 network (`OpenEnd/At167`, `Resonances167`) with Serre's ray
  attached at a cell, the discrete twin of the surface: the ray is the continuum, the echo `S = −D(z⁻¹)/D(z)` (`echo`, `echo_unit`) is
  `φ`, the vacuum's bound state `D(1/√2) = 0` (`At167.photon`) is the pole of `φ` at `s = 1`, the closed modes the cell cannot see
  (the golden pair, `ramanujan_two`) are the cusp forms. Target: the Lax–Phillips theorem there, the eigenvalues of the compressed
  discrete wave group are exactly the network's resonances (the roots of the secular equation, `secular`), with the vacuum's pole
  removed by one constraint as on the surface.
* **Physics, in chat first:** black-hole ringdown (quasinormal modes as Lax–Phillips resonances; LIVE_PROOF A4 has Kerr scattering on
  the real axis only, and the near-region Casimir `−s(1−s)`); Yang–Mills: whether a curvature gap separates SU(N) from U(1).

## Size and honest risk

L1: one or two sessions. L4: several (Paley–Wiener from scratch). 2c is a classical theorem of real depth and is the risk: weeks.
If it stalls, the fallback that still stands is the cusp reduction: L1c gives the cusp's reflection coefficient `φ`, and L4 gives
the Lax–Phillips system on the cusp line with that scattering, whose eigenvalues are then the resonances; equality with the
surface's own system is what 2c adds.

## L6: Selberg's even count (started 2026-12-30)

Tom: "what about selberg?", then "Build it: Truncated Laplacian on the even sector, box bracketing, minus φ's winding: infinitely many even cusp
forms". The one named input left in L5 and J1–K2 is `cusp ≠ ⊥` (an even Maaß cusp form exists; `TrackK2.exists_evenWave` takes it).
The odd half of Selberg's count is `RH.GravityLaw.WeylLaw.table_weyl_law` (box bracketing, `T²/24` within `23 T^{5/3}`).

**The argument (Lax–Phillips / Colin de Verdière, by contradiction for existence).** Fix a height `a ≥ 1`.
1. **L6a, test space** (`TrackL1/`): for every large `T` an orthonormal family `f_1, …, f_N` in `H`, `N ≥ c T²`, of walled modes of the squares
   of `WeylLaw.Lower` (`loBoxes`, `md`, `cut_norm`, `cut_parts`) lying below height `a`, with `∫ |∇f|² ≤ T² ‖f‖²` on their span. The modes vanish
   on the squares' sides, so they are admissible for the even (Neumann-walled) sector as they were for the odd one.
2. **L6b, the transform of a test function** (`TrackL2/`): for `f` continuous, compactly supported in the open table, `F(t) = ⟪f, E(·, ½ + it)⟫`;
   the projection of `f` to `Hc` has Eisenstein transform `F` (`TrackE1.range_eisTransform`, `TrackD1.inner_pseis`), and `Δf` has transform
   `(¼ + t²) F` (Green on the compact support, `lap1_eisStar_all`). Hence, if `cusp = ⊥` and `⟪f, 1⟫ = 0`:
   `‖f‖² = (1/8π) ∫ |F|²` and `∫ |∇f|² = (1/8π) ∫ (¼ + t²) |F|²`.
3. **L6c, the truncation bound** (`TrackL3/`): for `f` supported below `a`, `⟪f, E_t⟫ = ⟪f, Λ^a E_t⟫` (`TrackC2.lamT`), so for an orthonormal
   family `Σ_i |F_i(t)|² ≤ ‖Λ^a E(·, ½ + it)‖²` (Bessel). Maaß–Selberg on the line (the limit `σ → ½⁺` of `maassSelbergRealisation`):
   `‖Λ^a E(½ + it)‖² = 2 log a − φ′/φ(½ + it) + (φ(½ − it) a^{2it} − φ(½ + it) a^{−2it})/(2it)`, and `−φ′/φ(½ + it) = 4 Re Λ′/Λ(1 + 2it)`, whose
   integral over `[0, T]` is `O(T log T)` (Stirling for `Γ(½ + it)`; `arg ζ(1 + it) = O(log t)`, the Riemann–von Mangoldt pieces of
   `Vendor/P2M/Sol/S_Zeta23_RvM_*`). So `∫_{−T}^{T} ‖Λ^a E(½ + it)‖² dt ≤ C T log T`.
4. **L6d, assembly** (`TrackL4/`): if `cusp = ⊥`, for a unit `f` in the span orthogonal to `1`, `(1/8π) ∫_{|t| ≤ 2T} |F|² ≥ ¾`; summed over an
   orthonormal basis, `¾ (N − 1) ≤ (1/8π) ∫_{|t| ≤ 2T} ‖Λ^a E_t‖² ≤ C T log T`, against `N ≥ c T²`. **So `cusp ≠ ⊥`**: Selberg's existence of
   even cusp forms. With the cusp part kept, the same inequality bounds below the low-energy part of `cusp` by `¾ (N − 1) − C T log T`, and
   with J1's eigenspaces that is infinitely many even cusp forms, `≫ T²` below `T`.
5. **L6e**: feed `cusp ≠ ⊥` to `TrackK2.exists_evenWave` (it asks for `f ∈ cusp` with `KopE f ≠ 0`; `KopE` vanishing on all of `cusp` has to be
   excluded, through its Selberg transform or a second profile).

Tracks L1 and L3 run first (independent); L2 after L1; L4 and L5 here.
