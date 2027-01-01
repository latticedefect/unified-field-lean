# Theta series of level N: modularity for Γ₀(N) with character, then the level-167 spaces of chapter 8

Tom, 2027-01-01: "Start it" (the build that unblocks chapter 8's last items: `dim S₃(Γ₀(167), χ₁₆₇)^new = 27` and the
weight-4 matter bridge). Work list for the whole build; each step says what the tree already has (searched 01-01) and what
is new.

## What the tree has (searched by concept, `search_tree.sh find theta / unimodular / Bruhat`)

- **Poisson summation on a lattice, with a shift**: `SPPort…SchwartzMap.poissonSummation_lattice f v`
  (`Vendor/Whole/Dec14/LeechLattice/SP/CohnElkies/PoissonSummationGeneral.lean`):
  `∑_{ℓ ∈ L} f(v + ℓ) = covol⁻¹ ∑_{m ∈ L*} 𝓕f(m) e(⟨v, m⟩)`.
- **The theta `S`-transform of any lattice in every rank**: `…RankN…thetaSeries_transform_S`
  (`Vendor/Whole/Dec24/WittSixteen/RankEight/SPn/ThetaTransform.lean`), `Θ_L(−1/τ) = covol⁻¹ (τ/i)^{n/2} Θ_{L*}(τ)`;
  `DualLattice`, covolume of the dual (`SPn/DualCovolume`), finiteness of `L*/L` (`SPn/DualLatticeFinite`).
- **Level one**: Hecke's theorem at every rank (`Dec24/ThetaEveryRank/Hecke`), harmonic theta series of weight `n/2 + 2`
  (`HarmThetaN`, `HarmFourierN`: the Fourier transform of `⟨v, e⟩²·Gaussian`), `rank_dvd_eight`.
- **The Bruhat–Tits tree** (`@bruhattits`): `Dec26/QUE/HeckeTree`, `HeckeSpheres`, `Dec30/OpenEnd/Ray`; its level-167 quotient
  at 2 is `B₂(167)`. Two of the fifteen maximal orders at 167 with their Gross lattices (`Nov07/GrossLattice`: `Lam1 41`,
  `j = 1728`; `Nov07/MaximalLam0`: `Lam0 55`, `j = 0`).
- **Mathlib**: `ModularForm`, `SlashInvariantForm` for subgroups of `SL₂(ℤ)` and `Γ₀(N)` (`CongruenceSubgroup.Gamma0`),
  quadratic Gauss sums over `ZMod p` (`gaussSum`), quadratic reciprocity, the Jacobi symbol.

Not in the tree or Mathlib: theta with characteristics, the `T`-law for cosets, Gauss sums of a quadratic lattice mod `c`,
the `Γ₀(N)` law, the fifteen ideal lattices of `B(167, ∞)`, the binary forms of discriminant `−167` as lattices.

## Steps

1. **[done 01-01: `Vendor/Whole/Jan01/LevelTheta/Characteristic.lean`, `thetaChar_S`]** Theta with characteristics `θ_{L,v}(τ) = ∑_{ℓ ∈ L} e^{πiτ|v+ℓ|²}` and
   their `S`-transform `θ_{L,v}(−1/τ) = covol⁻¹ (τ/i)^{n/2} ∑_{m ∈ L*} e(⟨v, m⟩) e^{πiτ|m|²}`, from the shifted Poisson
   summation (the tree's proof of `thetaSeries_transform_S` with `v` in place of `0`).
2. **[done 01-01: `thetaChar_T`]** The `T`-law: for `L` even (`|ℓ|² ∈ 2ℤ`) and `v ∈ L*`,
   `θ_{L,v}(τ + 1) = e^{πi|v|²} θ_{L,v}(τ)`.
3. The finite Weil representation: on `ℂ[L*/L]`, `S` and `T` act by the matrices of steps 1–2 (well defined on cosets).
4. **The Gauss sums**: `G(a, c) = ∑_{x ∈ L/cL} e(a|x|²/(2c))` for `N ∣ c`, `gcd(a, c) = 1`: `G(a, c) = χ_L(a)·G(1, c)`
   and `|G(1, c)|² = c^n |L*/L|`-normalised, with `χ_L` the Kronecker character of the discriminant. First for the two cases
   needed (rank 2, discriminant `−167`; rank 4, discriminant `167²`), by diagonalising over `ℤ_p`, `p ∣ c`.
5. **[done 01-01 up to the phase of one Gauss sum: `theta_gamma`; G1 `gauss_vanish`/`gauss_zero_off`, G2 `gauss_square`, the collapse `theta_level` (`Θ_L(γτ) = covol⁻¹((τ+d/c)/i)^{n/2} G_c(a,0) Θ_L(τ)`), the modulus `gauss_abs_sq` (`|G_c(a,0)|² = c^r|L*/L|`), join 823; left: the phase, step 4]** For `ad − bc = 1`, `c ≥ 1`, `τ' = τ + d/c`:
   `Θ_L(γτ) = covol⁻¹ (τ'/i)^{n/2} ∑_{m ∈ L*} e^{πiτ'|m|²} G_c(a, m)`, `G_c(a, m) = ∑_{x ∈ L/cL} e^{πi(a/c)|x|²} e^{2πi⟨x,m⟩/c}`
   (`cosetEquiv`: `L = ⊔ (x + cL)`; `theta_cosets`; `thetaChar_S`). **Left, all finite:** (G1) for `N ∣ c` and `m ∈ L* \ L`,
   `G_c(a, m) = 0` (translate `x ↦ x + cw`, `w ∈ L*`); (G2) for `m ∈ L`, `G_c(a, m) = e(−dQ(m)/c) G_c(a, 0)` (complete the
   square with `ad ≡ 1 mod c`), which turns the sum back into `Θ_L(τ)`; (G3) `G_c(a, 0) = χ_L(d) covol(L) (ci)^{n/2}`: the
   modulus by orthogonality (`|G|² = cⁿ |L*/L|`), the phase by the Gauss sums of step 4. **The `Γ₀(N)` law** (Schoeneberg) **[done 01-01: `theta_multiplier`, join 837]**: for `γ = (a b; c d) ∈ Γ₀(N)`, `Θ_L(γτ) = χ_L(d)(cτ + d)^{n/2} Θ_L(τ)`, by splitting `L`
   into `x + cL` and Poisson on each coset (steps 1, 4). With a harmonic polynomial of degree `ν`: weight `n/2 + ν`
   (`HarmFourierN` for `ν = 2`).
6. **[done 01-01 for the orders: `LevelTheta/Orders167.lean`]** **Data**: the fifteen left ideal classes of a maximal order of `B(−1, −167)` as quaternary Gram matrices (Sage,
   `BrandtModule(167).right_ideals()`, left orders), checked in the kernel: positive definite (`sos`), every vector of norm
   `≤ 7` in an explicit box (`complete`, from `coord_sq_le`), units `2wᵢ` = the tree's Eichler weights (`units_eq`), the
   diagonals of the tree's `B₂(167)`, `B₃(167)` (`brandt_two_diag`, `brandt_three_diag`). Still to do: that they are orders
   (closure under the product of `B(−1, −167)`), the identification with `Lam0 55`, `Lam1 41`, and the eleven reduced binary
   forms of discriminant `−167`.
7. **[law done 01-01: `theta_multiplierP`, `binary_weight_three`, `weight_three_167`, join 841; independence `independent_167`, join 845; left: the 27]** **Weight 3, character `χ₋₁₆₇`**: the eleven CM forms as weight-3 harmonic theta series of the binary forms (step 5 at
   `n = 2`, `ν = 2`), independent (`q`-expansions), so `dim ≥ 11` for the CM part; the full `27` needs a dimension formula
   (Cohen–Oesterlé) or a trace formula with character: a further step.
8. **[done 01-01: traces `weight_four_traces`; the split `41 = 26 + 15` and the traces `11, 34, 83` on the 26, `LevelTheta/FrickeSplit.lean`, `fricke_split`, by kernel counts on the prime over 167 in each order, join 887]** **Weight 4**: `∑ᵢ (1/|Oᵢ^×|) ∑_{N(x)=p} (trd(x)² − p) = −2, −2, 8, −2` at
   `p = 2, 3, 5, 7`, Sage's `tr T_p | S₄(Γ₀(167))` (`dim 41`), as Eichler's trace formula says. Still to do: the degree-2 harmonic Brandt matrices on the fifteen lattices; their `T₃, T₅, T₇` on the 26-dimensional
   piece, traces `11, 34, 83` (the chapter's matter bridge), by kernel counts of lattice vectors.

## Order and size

Steps 1–2 are short (the tree's Poisson). Step 4 is the core and the largest. Step 5 follows the classical proof once
4 is in. Steps 6–8 are data plus kernel counts.

## Step 4, the phase of `G_c(a, 0)`: the route (Tom 2027-01-01 "Go on to step 4")

Searched first (Tom: "are you sure this doesn't exist in the thesis already"): the thesis has no lattice theta multiplier; it
cites Eichler (`intake/raw/thesis_lean_framework/Framework/Riemann/ComposedProof.lean`). The tree has the one-variable pieces:
`Dec25/SymSqEntire/Shimura` (`gaussSign`: Gauss's sign; `gaussTwist`, `oddG_mul`: twisted multiplicativity, with the CRT
reindexing `GaussTwistAux.sum_range_mul`; `OddValues`; `thetaMultiplier`: `θ` on `Γ₀(4)`), `Dec25/EichlerTheta` (`Γ₀(2)` by
generators), `Dec24/WittSixteen/RankEight/SPn/DualCovolume` (`covol(L*) = covol(L)⁻¹`). No lattice `Θ_L → 1` at `i∞`.

4a. **[done 01-01: `theta_cusp_tendsto`, join 833]** **Leading term** (`Asymptotic.lean`): `∑_{m ∈ L*} e^{−πy|m|²} G_c(a, m) → G_c(a, 0)` as `y → ∞` (dominated convergence,
    `|G_c(a, m)| ≤ c^r`).
4b. **[done 01-01: `gauss_reciprocity_dual`, `G^L_c(a,0) = covol(√c L*)⁻¹ (ic²/a)^k G^{√c L*}_a(−1,0)`, join 833]** **Reciprocity** (Krazer–Milgram for lattices): with `M = √c L*` (even and integral at level `N ∣ c`), compare the two
    leading terms of `Θ_L` at the cusp `a/c` (4a for `L` at `a/c`; `S` and 4a for `M` at `−1/a`):
    `G^L_c(a, 0) = (c/(ia))^{n/2} covol(L)⁻¹ c^{−n/2}·G^M_a(−1, 0)`-type identity, moving the modulus from `c` to `a`.
4c. **`a` odd**: `γ ↦ T^k γ` changes `a` by multiples of `c` and leaves `Θ_L(γτ)` unchanged (`thetaChar_T`).
4d. **CRT**: `G_{c₁c₂}(a) = G_{c₁}(ac₂) G_{c₂}(ac₁)` for coprime moduli (lattice form of `sum_range_mul`).
4e. **Local, `p ∤ 2N`**: `G_{p^k} = p^n G_{p^{k−2}}` (translation by `p^{k−1}L`, as G1), and at `k = 1` Mathlib's
    `QuadraticForm.equivalent_weightedSumSquares` over `𝔽_p` with `gaussSign`: `G_p(b) = ((−1)^{n/2} det L · b^n / p) p^{n/2}`.
4c–4f. **[done 01-01: `theta_multiplier`, `theta_multiplier_dirichlet`, join 837; `a` made prime by Dirichlet, so no CRT or prime powers]** 4f. **Assembly**: `v(γ) = χ_L(d)`, `χ_L(d) = ((−1)^{n/2} det L / d)`, for `n` even.
