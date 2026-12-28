# declerck2025wdwbianchi — "Wheeler-DeWitt wavefunctions for 5d BKL dynamics, automorphic L-functions and complex primon gases" (De Clerck, Hartnoll, Yang, 2025)

PDF: `declerck2025wdwbianchi.pdf` (40 pages), arXiv:2507.08788v1 [hep-th], 11 Jul 2025 (JHEP 11 (2025) 160), sha256 `7d708769…eb24`,
fetched from `https://arxiv.org/pdf/2507.08788` on 2026-11-08 (Tom: "try looking at this", "I would take this paper a bit more
sersiouly"). Read in full, pp. 1–40. Nothing here is verified; the paper's claims are its own.

## What it claims
- The 5d (and 4d EMAD) BKL billiards are fundamental domains of the Bianchi groups `PSL(2, ℤ[ω])`, `PSL(2, ℤ[i])` (and index-2
  extensions) on `ℍ₃` (§§2–3); the Wheeler–DeWitt eigenfunctions are odd Maass cusp forms.
- Mellin in the dilatation direction and Fourier in the rotation angle give `L_n(1 + it)` on the critical axis, with
  `ξ_n(s) = (2/α)^s Γ(½(|n| + s − iε)) Γ(½(|n| + s + iε)) L_n(s)` and `ξ_{±n}(s) = ξ_{∓n}(2 − s)` (§4, (73)–(79), (91)).
- Hecke relations and the Euler product (93)/(97), local factor `1 − c_𝔭 e^{−in arg 𝔭}|𝔭|^{−s} + e^{−2in arg 𝔭}|𝔭|^{−2s}`, `c_𝔭 = 2cos θ_𝔭`
  (Ramanujan, numerically), written as a trace over charged oscillators per complex prime (101) (§5.2).
- §5.3: the "simplest complex primon gas" is the Dedekind ζ, `ζ_𝒪(s)/ζ(s/2) = n_u L(s/2, χ_𝒪)` (109), `χ_{ℤ[i]}(n) = sin(nπ/2)` (111).
- §5.5: averaging `log L_n` over the energy levels with the Kesten–McKay law (114) gives (115), a fermionic primon gas with
  degeneracy `(|𝔭|² − 1)/2`; (117)–(118) are heuristic.

## What was extracted and tested
- `intake/raw/plans_2026-11-08/dedekind_gaussian/` (`DedekindGaussian.lean`, 13 theorems, standard axioms): §5.3 as a second route beside
  `widen_core` (the `ℚ(i)` Weil form, the level-3 reduction, `k_χ − k = π sech(πτ) + log 4`, the zero-set door into RH). Receipts
  `compute/receipts/2026-11-08_dedekind_gaussian_ladder/` (the `ℚ(i)` ladder's minima, inconclusive by its rule) and
  `compute/receipts/2026-11-08_dedekind_transfer/` (`widen_budget`'s K3 holds at steps 2–4, fails from step 5; NEG, narrow).
- Checked in throwaway runs at the pin and not filed: (115) at `|u| = 1` against the thesis's `axiom km_log_potential_formula`
  (density dictionary, boundary value, series step); (111) with `ZMod.χ₄`; the Gaussian case of (105)–(111) from the sealed
  `RH.DLadder.Low.two_squares_count`; the Γ-pair of (79) from the sealed `mellin_besselKernel_eq_mul_Gamma_mul_Gamma`; (93) = (97);
  (84) gives Chebyshev `U_m(cos θ)`; the `n = 0` local factor is the sealed `heckePoly (c√N) N (s/2 + ½)` and is Lee–Yang by the sealed
  `siteProd_LY`.

## Bearing on this repository
The local factors are the sites of the sealed Lee–Yang doors (`riemannHypothesis_of_leeYang_stages`, `rh_of_siteProd_approximants`),
whose open hypothesis (convergence of the products on `Re s > ½`) the paper does not supply: its products converge for `Re s > 2`
(`Re s > 1` averaged). Nothing in it closes `widen_core`.

Cited at: `intake/raw/plans_2026-11-08/dedekind_gaussian/NOTES.md`, `LIVE_PROOF.md` §8 (2026-11-08, the ℚ(i) route).

## Read in full against the tree, 2026-12-28

Read again whole from the PDF (`pdftotext -layout`, pp. 1–40: §§1–6, Appendices A–C, equations (1)–(158)); figures read from their
captions only, references not checked against their sources. Every Lean name below was opened and its statement read on 2026-12-28.

### (a) What the paper does, in its own terms

**Setting (§2, pp. 5–8).** Near a spacelike singularity BKL decouples spatial points. For three theories the Hamiltonian constraint
becomes free motion on `ℍ³` after a Milne-type change of variables, `π_τ² = y²(π_{x₁}² + π_{x₂}² + π_y²)` (14), between walls:
- 5d pure gravity: walls (15), the dome `x₁² + x₂² + y² ≥ 1` over an equilateral triangle (Eisenstein, `A₂`);
- 5d Einstein–Maxwell (and minimal 5d sugra): walls (19), the hemi-equilateral triangle (`G₂`);
- 4d Einstein–Maxwell–axion–dilaton (`N = 4` sugra truncated): walls (24), the isosceles right triangle (Gaussian, `C₂`).

**Quantisation (§3, pp. 9–15).** WDW modes `Ψ = Σ_k c_k ψ_k e^{−τ}e^{iε_kτ}` (26) with `−∇²_{ℍ³}ψ = (1 + ε²)ψ` (27), Dirichlet on the walls
(28). Mode expansions (29)–(43): finite trigonometric sums on the triangles times `y K_{iε}(λy)`; (37) and (41) are the Fourier
expansions over `ℤ[i]` and `ℤ[ω]`, with the sign rules (36), (42). §3.4: `PSL(2, ℂ)` on `ℍ³` (44)–(49); generators (50)–(53); the
Bianchi groups `PSL(2, ℤ[i]) = ⟨S, T₁, T_i, L_i⟩`, `PSL(2, ℤ[ω]) = ⟨S, T₁, T_ω, L_ω⟩` (55); the billiard waves are odd Maaß cusp
forms of `PSL(2, ℤ[ω])` (56), of its index-2 extension `⋊ 2` by `A` (57)–(58), and of `PSL(2, ℤ[i]) ⋊ 2` by `B` (59)–(60). The
Eisenstein series is even under `z ↦ −z̄` and is excluded.

**L-functions (§4, pp. 16–18).** `sl(2, ℂ)` generators (61)–(64), `[R, D] = 0` (65); the Casimir is the Laplacian (66), a principal
series with boundary dimensions `y^{1 ± iε}`. Fourier in `φ` (Jacobi–Anger (70), (72)) and Mellin in `ρ` give
`M_n(t, ϑ) = L⁻_n(1 + it) F_n(t, ϑ)` (73), `L⁻_n(s) = Σ_μ b_μ e^{−in arg μ}|μ|^{−s}` (74), with a hypergeometric angular factor (75).
The inversion followed by the reflection gives `ψ(ρ) = −ψ(1/ρ)` (76), `M_n` entire (footnote 3, (77)), and
`ξ⁻_n(s) = −ξ⁻_n(2 − s)` (78) with `ξ⁻_n(s) = (2/α)^s Γ(½(|n| + s − iε)) Γ(½(|n| + s + iε)) L⁻_n(s)` (79), `α = 2π` (ℤ[i]) or `4π/√3` (ℤ[ω]).
The axis is `Re s = 1` because the Dirichlet series is in `|μ|`, not in the norm `|μ|²`.

**Primon gases (§5, pp. 18–28).** Hecke eigenforms `f = Σ c_μ y K_{iε}(α|μ|y) e^{iα⟨μ, iz⟩}` (80); Hecke relations
`c_μ c_ν = Σ×_{d | (μ, ν)} c_{μν/d²}` (81), hence `c_{μν} = c_μ c_ν` for coprime (83) and `c_{p^{n+1}} = c_{p^n}c_p − c_{p^{n−1}}` (84);
Gaussian and Eisenstein primes, split/inert/ramified (85)–(86). The reflection `z ↦ −z̄` does not commute with the Hecke operators,
so **no odd Maaß form is a Hecke eigenform** (`b₁ = 0`, p. 21); odd forms are `½[f(z) − f(−z̄)]` (87)–(88), and
`L±_n = ½[L_n ± L_{−n}]` (89)–(90), `ξ_{±n}(s) = ξ_{∓n}(2 − s)` (91). Euler product (92)–(93) with local factor
`1 − c_p e^{−in arg p}|p|^{−s} + e^{−2in arg p}|p|^{−2s}`, unit prefactor `A_n` (94)–(95). Assuming Ramanujan, `c_p = 2cos θ_p` (96) and
(97); charged oscillators `H_p, Q_p, L_p` (98)–(100) give `L_n(s) = A_n tr exp Σ_p(−sH_p + iθ_pQ_p − inL_p)` (101), and per prime
`z_p = tr (1/p)^{A_{s+n}}(1/p̄)^{A_{s−n}}` (102)–(104), `t_p = θ_p/log|p|`, a resemblance to a torus CFT partition function. §5.3: the
simplest gas is the Dedekind zeta (105)–(109), `ζ_O(s)/ζ(s/2) = n_u L(s/2, χ_O)`, with `χ_{ℤ[i]}(n) = sin(nπ/2)`,
`χ_{ℤ[ω]}(n) = (2/√3) sin(2nπ/3)` (110)–(112). §5.4: Hejhal's algorithm; Sato–Tate histograms (113), Figs. 4–5. §5.5: Kesten–McKay
with `p → |p|²` (114), the averaged gas (115), its split/inert form (116) and asymptotics (117)–(118), Fig. 6.

**Appendices.** A (pp. 30–33): additive characters of `ℚ(i)` at ∞, split, inert, ramified places (119)–(126); the adelic product
(127)–(128); multiplicative characters (129)–(131); local Γ factors (132)–(137), unramified
`Γ^{n,it}_p(s) = (1 − e^{in arg p}|p|^{s−2+it})/(1 − e^{−in arg p}|p|^{−s−it})` (135); the reflection (91) as
`∏_α Γ_α^{n,it_α}(s) Γ_α^{n,−it_α}(s) = 1` (138), `t_∞ = ε`, `t_p = θ_p/log|p|` (139). B (pp. 33–34): `T_ν f(z, y) = |ν|⁻¹ Σ×_{ad=ν, b mod d}
f((az + b)/d, |ν|y/|d|²)` (141), the derivation of (81) as (142)–(146). C (pp. 34–37): Hejhal's linear system (147)–(150), the
inversion from odd coefficients to Hecke eigenvalues (151)–(158), Kesten–McKay histograms (Fig. 7).

**Proved, assumed, checked.**
- *Derived in the paper (standard or by direct computation):* the billiard domains (quoted from Damour–Henneaux–Nicolai and
  Damour–de Buyl–Henneaux–Schomblond), the mode expansions, the Bianchi-group identification (quoted from
  Feingold–Kleinschmidt–Nicolai), (73)–(79), (81)–(84) (App. B, following Steil), (93), (101) as an identity, (105)–(112),
  the local Γ factors (133), (135), (137).
- *Assumed:* Ramanujan `|c_p| ≤ 2` ("corroborated numerically", p. 22), needed for (96)–(104); the zeros on `Re s = 1` ("according to
  the (generalised) Riemann hypothesis", pp. 3, 18); Kesten–McKay for Bianchi forms, Sarnak's theorem with `p → |p|²` (p. 26).
- *Numerical:* Figs. 4, 5 (Sato–Tate and its convolution), 6 (the averaged gas), 7 (Kesten–McKay over 995 levels).
- *Heuristic:* (116)–(118) and the cancellation for `n ≠ 0` ("We believe", p. 27).
- *Open, in their words (§6):* the quaternionic step (noncommuting primes); an inverse map from the gas to the wavefunction without
  continuation; the explicit formula between the zeros and the gas; a graph-theoretic reading of Kesten–McKay.

### (b) Overlap table

| Paper (eq., page) | The paper, in its symbols | The library: Lean name, `file:line`, statement as read | Relation | The difference |
|---|---|---|---|---|
| §1.2, p. 4 | the tower `ℝ, ℂ, ℍ, 𝕆` gives billiards in `ℍ², ℍ³, ℍ⁵, ℍ⁹` | `RH.SelbergHalf.ladder_axes`, `Vendor/Whole/Dec18/TurokCmHartnollMp/SelbergHalf.lean:49`: `spinAxis 2 = 1 / 2 ∧ spinAxis 3 = 1 ∧ spinAxis 5 = 2 ∧ spinAxis 9 = 4` | same object, different statement | the Lean only computes `(D − 1)/2` on the four rungs; the paper names the rungs |
| (26)–(27), p. 9; (66), p. 16 | `−∇²ψ = (1 + ε²)ψ`, time dependence `e^{−τ}e^{iετ}`, boundary dimensions `y^{1±iε}` | `RH.SelbergHalf.lap`, `SelbergHalf.lean:46`: `lap D s = s * ((D − 1) − s)`; `lap_horizons` (`:54`): `r² − 2 spinAxis D r + lap D s = (r − s)(r − ((D − 1) − s))`; `sheet_decay` (`:160`): `Re s = spinAxis D → ‖exp(−τ s)‖ = exp(−τ spinAxis D)` | the paper's statement is a special case of ours | `D = 3`, `s = 1 + iε`: `lap 3 s = 1 + ε²`, the decay `e^{−τ}`; the Lean holds for every `D` |
| (27)–(28), §3.4, pp. 9, 15 | cusp forms, discrete real `ε`, i.e. eigenvalue `> 1` | `RH.SelbergHalf.selberg_iff`, `SelbergHalf.lean:82`: `(lap D s).im = 0 → (spinAxis D ^ 2 < (lap D s).re ↔ s.re = spinAxis D ∧ s.im ≠ 0)` | same object, different statement | the Lean gives the equivalence on any `ℍ^D`; that the odd Bianchi waves have eigenvalue `> 1` is proved only on `ℍ²` (`RH.BilliardBound.wave_on_half_line`), not on `ℍ³` |
| (55), p. 14 | `PSL(2, ℤ[i]) = ⟨S, T₁, T_i, L_i⟩`, `PSL(2, ℤ[ω]) = ⟨S, T₁, T_ω, L_ω⟩` | `RH.QuaternionRung.bianchi_generators`, `Vendor/Whole/Dec22/HartnollAdelic/BianchiHecke.lean:277`: `upper 1`, `upper i`, `swap2` lie in `Gam gaussian`; `upper 1`, `upper ω` (`ω = qmk (−½) ½ ½ ½`), `swap2` lie in `Gam eisenstein` | same object, different statement | membership, not generation; inside `ℍ[ℝ]` acting on `ℍ⁵`, with `ω = (−1 + i + j + k)/2`; `L_i`, `L_ω` not listed |
| (56)–(60), pp. 14–15 | index-2 extensions `⋊ 2` by `A`, `B` (rotations `z ↦ −ω²z`, `z ↦ iz`) | `RH.QuaternionRung.Gam`, `Vendor/Whole/Dec22/QuaternionRung/HeckeOperator.lean:60`: invertible `g` with `g, g⁻¹` over `O` and `δ(g g†) = 1`; `modular_ladder`, `BianchiHecke.lean:125`: `Gam ints ≤ Gam gaussian ≤ Gam hurwitz`, `Gam ints ≤ Gam eisenstein ≤ Gam hurwitz` | same object, different statement | `Gam gaussian` allows any unit determinant, so `diag(i, 1)` (the rotation `z ↦ iz`, their `B`) is in it by the definition; no Lean theorem states this or the `⋊ 2` structure |
| App. B (141), p. 33 | `T_ν f = |ν|⁻¹ Σ×_{ad=ν, b mod d} f((az + b)/d, |ν|y/|d|²)`, self-adjoint, commuting | `RH.QuaternionRung.gaussian_hecke`, `eisenstein_hecke`, `BianchiHecke.lean:246, 256`: for `n > 0` a finite `R` with `IsReps O n R`, `heckeOp R` keeps `IsAutomorphic O`, independent of `R`; `IsReps` = one matrix of `Hk O n = {S over O, δ(S S†) = n}` per left coset (`HeckeOperator.lean:151, 164`); `gaussian_slice`, `eisenstein_slice` (`Slices.lean:128, 133`): the operator keeps the `ℍ³` slice | same object, different statement | the Lean `T_n` is the sum over all `ν` of norm `n` of the paper's `|ν| T_ν`, on `ℍ⁵` restricted to `ℍ³`; self-adjointness, commutation, and the eigen-relations (81), (145) are not in Lean on `ℍ³` |
| (84), p. 19 | `c_{p^{n+1}} = c_{p^n}c_p − c_{p^{n−1}}` | `RH.BerryPhase.heckeTower`, `Vendor/Whole/Dec18/TurokCmHartnollMp/BerryPhase.lean:163`: `heckeTower θ 0 = 1`, `1 ↦ 2cos θ`, `n + 2 ↦ 2cos θ · heckeTower θ (n + 1) − heckeTower θ n`; `heckeTower_eq_su2Char`, `Vendor/Whole/Dec22/HartnollAdelic/OneCharacter.lean:28`: `heckeTower θ n = su2Char n θ` | same statement | with `c_p = 2cos θ_p`, `c_{p^n} = heckeTower θ_p n`; the Lean adds that it is the SU(2) character (`one_character`, `OneCharacter.lean:49`, also the 2D Yang–Mills weight) |
| (93)–(97), pp. 22–23 | local factor `1 − c_pY + Y²`, `Y = e^{−in arg p}|p|^{−s}`, split as `(1 − e^{iθ_p}Y)(1 − e^{−iθ_p}Y)` | `RH.Glue.satake`, `Vendor/Whole/Dec18/TurokCmHartnollMp/Glue.lean:137`: `0 < q → a² < 4q → ∃ θ, sin θ ≠ 0 ∧ a = 2√q cos θ ∧ ∀ X, 1 − aX + qX² = (1 − √q e^{iθ}X)(1 − √q e^{−iθ}X)` | the paper's statement is a special case of ours | `q = 1`, `X = Y`; the Lean needs strict `|c_p| < 2` |
| (93), p. 22 | Euler product of the `ℍ³` Hecke eigenform over complex primes | `RH.BilliardBound.HeckeWave.euler`, `Vendor/Whole/Dec22/HartnollAdelic/WaveEuler.lean:339`: for every odd Hecke wave on `ℍ²`, `b p = λ_p/√p`, `‖b n‖ ≤ n³`, `∏_p (1 − b p · p^{−w} + p^{−2w})⁻¹ = Σ b n · n^{−w}` for `Re w > 4` | analogy only | the Lean is the `ℍ²` rung (Hartnoll–Yang 2502); no `ℍ³` wave or Euler product over `ℤ[i]`, `ℤ[ω]` primes is in Lean |
| (98)–(101), p. 23 | `z_p = tr exp(−sH_p + iθ_pQ_p − inL_p)` over two oscillators `b_p, c_p` | `RH.FabricEntropy.gas`, `Vendor/Whole/Dec14/FabricEntropy/FabricEntropy.lean:425`: `gas α β ρ (m, n) = α^m β^n ρ^{m+n}`; `gas_matter` (`:454`): `0 < q → ‖ρ‖ < 1/√q → HasSum (gas (√q e^{iθ}) (√q e^{−iθ}) ρ) (1/(1 − 2√q cos θ ρ + qρ²))` | the paper's statement is a special case of ours | `q = |p|²`, `θ = θ_p`, complex `ρ = e^{−in arg p}|p|^{−s−1}` gives term by term `e^{iθ_p(m−n)} e^{−in arg p(m+n)} |p|^{−s(m+n)}`, their trace; convergence for `Re s > 0` |
| (96), (101), pp. 22–23 | `iθ_p` an imaginary chemical potential, given Ramanujan | `RH.ChemicalPotential.ramanujan_iff_imaginary`, `Vendor/Whole/Dec23/ChemicalPotential/ChargedGas.lean:209`: `0 < q → (|λ| ≤ 2√q ↔ ∃ θ : ℝ, λ = 2√q cosh(θ i))` | the paper's statement is a special case of ours | the paper uses one direction under an assumption; the Lean proves the equivalence (`q = |p|²`, `λ = |p| c_p`) |
| (102)–(104), p. 23 | `z_p` as `tr q^{L₀} q̄^{L̄₀}` with nome `1/p`; `t_p = θ_p/log|p|` | `RH.HoleRotation.matter_shape`, `Vendor/Whole/Dec22/HolePlacement/HoleRotation.lean:94`: `shape (matterLog q θ) = θ/(2π) + i log q/(4π)` | same object, different statement | at `q = |p|²`, `θ = −arg p` this is the modulus `τ` of their nome `1/p`; at `θ = θ_p`, `Re τ/Im τ = t_p`. Computed here, not stated in Lean |
| (105)–(109), p. 24 | `ζ_O(s) = Σ|μ|^{−s} = n_u ∏(1 − |p|^{−s})⁻¹`, `ζ_O(s)/ζ(s/2) = n_u L(s/2, χ_O)` | `RH.ShtukaRH.dedekindZeta_eq_gaussLFun`, `Vendor/Whole/Dec16/ShtukaRH/ShtukaRH.lean:492`: `1 < Re s → dedekindZeta K s = riemannZeta s * LFunction chiC s` (`K = ℚ(i)`); `RH.EisensteinCount.dedekindZeta_eq_leta0`, `Vendor/Whole/Dec22/YangMillsTheta/EisensteinCount.lean:156`: `1 < Re s → dedekindZeta K s = Leta0 s` (`K = ℚ(ζ₃)`, `Leta0 = ζ · L(χ₋₃)` by `leta0_hasProd`) | same statement | in the variable `w = s/2` (`ζ_O(s) = n_u ζ_K(s/2)`); proved from OpenAI's Euler product over the places of `K` |
| (105)–(109) | the same two gases | `RH.CornerWave.mass_primon`, `Vendor/Whole/Dec25/AbcStacking/CornerWave.lean:192`: `1 < Re s → 2 E*(i, s) = 4 π^{−s} Γ(s) ζ(s) L(χ₄, s)`; `RH.EisensteinTorus.eisStar_rho`, `Vendor/Whole/Dec24/EisensteinTorus/TorusEisenstein.lean:132`: `E*(ρ, s) = 3 (√3/2π)^s Γ(s) Leta0 s` | same object, different statement | the Lean reads the two `ℍ³` gases as the level-one Eisenstein series of the `ℍ²` table at its two corners `i`, `ρ` |
| pp. 3, 18 and §5.3 | zeros of `ζ_O` on `Re s = 1` "according to the (generalised) Riemann hypothesis" | `RH.GeneralSeat.dchy_gaussian`, `Vendor/Whole/Dec18/TurokCmHartnollMp/GeneralSeat.lean:185`: `0 < Re w < 1 → gaussLFun w = 0 → Seat w ∧ (2w).re = spinAxis 3 ∧ (3 − 1) − 2w = conj(2w)`; `dchy_eisenstein` (`:194`): strip zeros of `(s − 1) ζ_{ℚ(ζ₃)}` are `Seat` | same statement | proved in the tree (OpenAI's RH and Dedekind ERH) where the paper conditions on GRH; only for the simplest gas, not for the cusp-form `L_n` of (89) |
| (79), p. 18 (at `n = 0`) | `Γ(½(s − iε)) Γ(½(s + iε))` | `RH.Bessel.ArchBessel.mellin_besselKernel_eq_mul_Gamma_mul_Gamma`, `Theorems/Thm_RH_Bessel_ArchBessel_mellin_besselKernel_eq_mul_Gamma_mul_Gamma.lean`: `|Re ν| < Re s → mellin (besselKernel ν) s = 2^{s−1} Γ((s + ν)/2) Γ((s − ν)/2)` (proof in `Solutions/`) | the paper's statement is a special case of ours | `ν = iε`, `n = 0`; the `J_n` hypergeometric factor (75) for `n ≠ 0` is not in Lean |
| (76)–(78), p. 18 | `ψ(ρ) = −ψ(1/ρ)`; `ξ⁻_n(s) = −ξ⁻_n(2 − s)`; `M_n` entire | `RH.HartnollTurok.odd_inversion`, `HartnollTurok.lean:295`: `w 1 = 1 → (∀ x > 0, ψ x = −(w x ψ(1/x))) → ψ 1 = 0`; `odd_axis` (`:303`): `(∀ s, ξ((D − 1) − s) = −ξ s) → ξ (spinAxis D) = 0` | same object, different statement | the paper's (78) is the hypothesis of `odd_axis` at `D = 3`; the Lean draws `ξ⁻_n(1) = 0`, which the paper does not write |
| (76)–(78), footnote 3 | the reflection and entirety for `ℍ³` waves | `RH.BilliardBound.HeckeWave.fe`, `WaveLambda.lean:289`: `mellin (gx ψ) w = −mellin (gx ψ) (2 − w)`; `HeckeWave.lambda` (`:131`): `mellin (gx ψ)` entire and `= Γ·L` for `Re w > 9/2` | analogy only | proved on `ℍ²` for every odd Hecke wave, from the wave's properties; the `ℍ³` statement has no Lean counterpart |
| (114), p. 26 | `n_p(x) = (1 + |p|²)√(4 − x²)/(2π[(1 + |p|²)²/|p|² − x²])` | `RH.HeckeAngleLaw.plancherel_eq_kestenMcKay`, `Vendor/Whole/Dec14/HeckeAngleLaw/HeckeAngleLaw.lean:413`: `1 < q → 0 ≤ θ ≤ π → plancherel q θ = 2 sin θ · (q + 1)√(4 − (2cos θ)²)/(2π((q + 1)²/q − (2cos θ)²))`; `plancherel_moment_pow` (`:455`): `∫ su2Char k · plancherel q = q^{−k/2}` (even `k`), `0` (odd) | same object, different statement | the Lean proves the density, mass and moments at every `q > 1` (so at `q = |p|²`); equidistribution of the `c_p^k` (Sarnak, Serre) is cited in the Lean's header, not proved, and not stated for Bianchi groups |
| (115), p. 26 | `⟨log L_n/A_n⟩ = Σ_p ((|p|² − 1)/2) log(1 − e^{−2in arg p}|p|^{−2(s+1)})` | `RH.PrimonAverage.primonAverage_inside`, `Vendor/Whole/Dec14/PrimonAverage/PrimonAverage.lean:169`: `1 < q → qρ² < 1 → ∫₀^π log(1 − 2√q cos θ ρ + qρ²) plancherel q θ dθ = −((q − 1)/2) log(1 − ρ²)`; `primonAverage_outside` (`:290`) for `qρ² > 1` | the paper's statement is a special case of ours (at `n = 0`) | `q = |p|²`, real `ρ = |p|^{−s−1}`, per prime; `n ≠ 0` needs complex `ρ` and is not in Lean |
| App. A (127), (131), pp. 31–32 | `∏_α e_α(z) = 1`, `∏_α χ^{n,it}_α(s, z) = 1` on `K = ℚ(i)` | Mathlib `NumberField.prod_abs_eq_one`, `.lake/packages/mathlib/Mathlib/NumberTheory/NumberField/ProductFormula.lean:97`: `x ≠ 0 → (∏_w w x ^ w.mult) · ∏ᶠ_w w x = 1` | ours is a special case of theirs | the absolute values only (`n = 0`, `t = 0`); the angular Grössencharakter `(z/|z|)^{−n}` and the additive product (127) are not in the tree |
| App. A (135), (138), pp. 32–33 | `Γ^{n,it}_p(s) = (1 − e^{in arg p}|p|^{s−2+it})/(1 − e^{−in arg p}|p|^{−s−it})`; `∏_α Γ_α(t_α)Γ_α(−t_α) = 1` | `RH.SelbergHalf.gammaP_phase`, `SelbergHalf.lean:223`: `0 < p → Re s = ½ → ‖(1 − e^{−iθ}p^{s−1})/(1 − e^{iθ}p^{−s})‖ = 1`; `RH.Glue.glued_phase`, `Glue.lean:177`: the product over any finite set of places is a phase | the paper's statement is a special case of ours | substitute `p ↦ |p|²`, `s ↦ (s + it_p)/2`, `θ ↦ −n arg p`: each unramified `Γ^{n,it}_p` is a pure phase exactly on `Re s = 1`; the ramified factor (137) is not |
| §5.5, §6, pp. 26, 30 | Kesten–McKay counts closed walks on graphs "where each node has degree `|p|²`" | `HeckeAngleLaw.lean` header and `plancherel` (`:69`): the law of the `(q + 1)`-regular tree | disagreement | the law with numerator `1 + |p|²` in (114) is that of the `(|p|² + 1)`-regular tree; "degree `|p|²`" in the text is off by one |

### (c) Where the library answers the paper, and where the paper has what the library lacks

**The library answers or extends:**
- *§6, the quaternionic step* ("a clear challenge ... the noncommuting nature of quaternions"). `RH.QuaternionRung.hurwitz_hecke`
  (`Vendor/Whole/Dec22/QuaternionRung/Hurwitz.lean:155`) builds `T_n` of `SL₂(Hurwitz)` on `ℍ⁵` for every `n > 0`, independent of
  representatives, preserving automorphy; the noncommutativity is handled by left Euclid. `RH.QuaternionRung.ncard_norm_prime`
  (`Vendor/Whole/Dec22/HartnollAdelic/HurwitzCount.lean:90`): `24(p + 1)` Hurwitz quaternions of odd prime norm `p`. The same
  construction gives the paper's own `ℍ³` operators (`gaussian_hecke`, `eisenstein_hecke`), and on `ℍ²` it is Hartnoll–Yang's `T_p`
  (`RH.QuaternionRung.ints_hecke_eq_billiard`, `Slices.lean:361`). No waves on `ℍ³` or `ℍ⁵` are built.
- *§1, §5.3, GRH for the simplest gas.* Proved: `dchy_gaussian`, `dchy_eisenstein`.
- *(115) beyond its range.* The paper averages inside absolute convergence. The Lean gives the per-prime average on both sides of the
  Ramanujan radius (`primonAverage_outside`) and the kink there (`kink_third`, `PrimonAverage.lean:705`); in the paper's variables
  the radius is `s = 0` at every prime.
- *§6, the graph reading of Kesten–McKay.* The Lean writes the law as the `(q + 1)`-regular tree's Plancherel measure, as an SU(2)
  class law with one adjoint letter, with its moments (`HeckeAngleLaw.lean` header, `plancherel_moment_pow`).

**The paper has, the library lacks:**
- Any Laplace or Hecke eigenfunction on `ℍ³`; the Fourier expansion over `ℤ[i]`, `ℤ[ω]`; the `L_n` of (89), their Euler product (93),
  reflection (78)/(91), and the statement that odd Bianchi forms are not Hecke eigenforms.
- Hecke relations over `O` ((81), (83)) as statements about coefficients; self-adjointness and commutation of the Bianchi `T_ν`.
- The index-2 extensions as theorems; the generation statement (55).
- Ramanujan for Bianchi cusp forms (assumed in the paper, open); Sato–Tate for a fixed form; Kesten–McKay equidistribution
  (cited in the Lean, not proved).
- The averaged gas at `n ≠ 0` (complex `ρ`); the asymptotics (116)–(118).
- App. A: the additive characters, the Grössencharakter of infinite order `(z/|z|)^{−n}`, and the ramified factor (137). OpenAI's
  `HeckeCharacter` (`Ports/OpenaiErh/.../LFunction/EulerFactors.lean`) is finite order (`finite_order` field), so
  `RH.GeneralSeat.hecke` does not cover the paper's angular character.

### (d) What is going on

De Clerck–Hartnoll–Yang move Hartnoll–Yang's construction one rung up the ladder `ℝ ⊂ ℂ ⊂ ℍ ⊂ 𝕆`: the billiard is `ℍ³` modulo a Bianchi
group, the waves are odd Maaß forms there, and Mellin plus Fourier turn them into `L`-functions on the axis `Re s = 1`, which is the
spin axis `(D − 1)/2` of `ℍ³`, the same place `Re s = ½` occupies on `ℍ²`. The library has the rung's skeleton but not its waves. It has
the axis and Selberg's dichotomy on every `ℍ^D` (`lap`, `selberg_iff`), the Hecke operators of the Bianchi groups as slices of one
quaternionic construction that also gives the `ℍ²` operator and the Hurwitz one, the local algebra at each complex prime (the Hecke
tower is the SU(2) character, the two-oscillator trace is `gas_matter`, Ramanujan is an imaginary chemical potential, each local `Γ`
is a phase on the axis), the Kesten–McKay law with its average, and the two simplest gases with their zeros on the line, proved
rather than assumed. The analytic heart of the paper, a Bianchi cusp form with its Euler product and reflection, is exactly what the
library proved on `ℍ²` (`HeckeWave.euler`, `HeckeWave.fe`) and has not built on `ℍ³`. One structural difference between the rungs
matters for that build: on `ℍ²` the odd billiard waves are Hecke eigenforms (the Lean's `HeckeWave` is both), while on `ℍ³` the
reflection does not commute with `T_ν`, so the billiard waves are differences of two Hecke eigenforms and the primon gas belongs to
the eigenform, not to the wave. And the library shows something the paper does not: the two simplest `ℍ³` gases, `ζ_{ℚ(i)}` and
`ζ_{ℚ(ω)}`, are the `ℍ²` Eisenstein series at the corners `i` and `ρ` of Hartnoll–Yang's table (`mass_primon`, `eisStar_rho`).

### Earlier claims that the Lean does not support as written

- `intake/raw/plans_2026-12-22/hartnoll_adelic/LINEUP.md` §3 and §5 ("the zeros of De Clerck–Hartnoll–Yang's complex primon gases on the
  line", `dchy_gaussian`, `dchy_eisenstein`): the Lean covers only the Dedekind gases of §5.3. The paper's complex primon gases are the
  cusp-form `L_n` of (101), for which no zero statement exists in the tree.
- `intake/raw/plans_2026-12-18/turok_cm_hartnoll_mp/OVERLAP.md` (GeneralSeat table, `dchy_gaussian, dchy_eisenstein`: "zeros seated, on
  the axis `Re s = 1` of their variable"): `dchy_eisenstein` states only `Seat s` for the strip zeros of `(s − 1) ζ_{ℚ(ζ₃)}`; the axis
  clause is in `dchy_gaussian` alone.
- `OVERLAP.md` ("OpenAI's `HeckeCharacter K` ... for `GL₁` this is the global adelic character Hartnoll–Yang say they cannot form"):
  OpenAI's structure is a finite-order idèle-class character. It is not the paper's angular character (infinite order), and for
  Hartnoll–Yang's local characters the tree proves the opposite, that no such character, twisted by `|·|^{it}`, matches them
  (`RH.BilliardBound.HeckeWave.no_hecke_character`, `Vendor/Whole/Dec22/HartnollAdelic/HeckeDirichlet.lean:519`).
- `Vendor/Whole/Dec22/HartnollAdelic/BianchiHecke.lean` header ("`Gam ℤ[i]` and `Gam ℤ[ω]` contain the Bianchi groups"): true by the
  definition of `Gam`, but not stated as a theorem; `bianchi_generators` gives membership of three generators each, not containment
  of the groups.
- `intake/raw/plans_2026-12-22/hartnoll_adelic/MISSING.md` B3 and A2 hold as written.

Not read for this section: the cited sources (Steil, Aurich–Steiner–Then, Feingold–Kleinschmidt–Nicolai) and the figure data.
