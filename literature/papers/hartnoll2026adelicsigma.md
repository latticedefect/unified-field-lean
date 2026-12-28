# hartnoll2026adelicsigma — "Adelic sigma models and L-functions" (Hartnoll, Yang, 2026)

PDF: `hartnoll2026adelicsigma.pdf` (57 pages), arXiv:2612.30019v1 [hep-th], 18 Dec 2026, sha256 `97a479d4aae3…`, added to the tree
in commit `9f495acf5` (2026-12-23). Earlier equation-by-equation readings: `intake/raw/plans_2026-12-22/hartnoll_adelic/READING_ADELIC.md`
(all 213 equations, 2026-12-22, second reading 2026-12-23), `BKL_ARITHMETIC.md`, `LINEUP.md`, `MISSING.md`, `NOTES.md` in the same folder.
The paper's claims are its own.

## Read in full against the tree, 2026-12-28

Read whole from the PDF (`pdftotext -layout`, pp. 1–57: §§1–7, Appendices A–E, equations (1)–(213), the reference list); figures
read from their captions only. Every Lean name below was opened and its statement read on 2026-12-28. The tree has grown since the
2026-12-22 reading: the level-2 Hurwitz work of 2026-12-25 (`Vendor/Whole/Dec25/EichlerTheta`, `EichlerHurwitz`, `EichlerLink`,
`HurwitzWalk`, `HurwitzGauge`, `SpinCharacters`) is the formal counterpart of the paper's §3.2 and Appendix B, and several "—" rows of
`READING_ADELIC.md` are now filled.

### (a) What the paper does, in its own terms

**Aim (§1, pp. 3–6).** Replace the free-oscillator primon gas (1) by a system whose symmetries force `L`-functions: a particle on an
adelic homogeneous space with the diagonal rational symmetry gauged. Central result (7): at fixed rotor spin `ℓ/2` the partition
function is `Z_M(s, ℓ) = Σ_i L_{ℓi}(s + ℓ/2)^M`, a sum over the `L`-functions of the weight-`ℓ + 2` newforms of `Γ₀(2)`.

**§2 Hurwitz integers (pp. 7–9).** Quaternions and `Φ : ℍ → M₂(ℂ)` (9)–(15); the Hurwitz order `O`, 24 units (binary tetrahedral),
the `F₄` lattice (16); `q` irreducible iff `N(q)` prime (17); Thm 2.1, `p + 1` Hurwitz primes of norm `p` (odd) up to units; Thm 2.2,
factorisation for any ordering of the prime norms (18); rational part and primitive part (19); uniqueness up to unit migration (20).

**§3 Quaternionic modular forms (pp. 9–15).** `Γ₀(2)` (21). `Θ(z) = Σ_{q∈O} e^{2πizN(q)}` (22), dual lattice `D₄` (23), `O^∨ = O(1 + i)`
(24), Poisson and the Fricke involution (25), `Θ = 2E₂(2z) − E₂(z) = θ₃(2z)⁴ + θ₂(2z)⁴ = 1 + 24(Q + Q² + 4Q³ + …)` (26), `T_p` (27),
`T_pΘ = (p + 1)Θ` (28). Harmonic weighting (29)–(32), the Wigner-`D` matrix of forms (33)–(34) (only even `m_R`, hence even `ℓ`), the
first form `η(z)⁸η(2z)⁸` (35), weight-`ℓ + 2` Hecke operators (36), eigenforms (37)–(38), Deligne `|λ_p| ≤ 2√p` (39), angles (40). Completed
`L`-matrix (41)–(42), reflection (43); Fourier expansion (44), Hecke relations (45)–(49) (`a_{2^k} = a_2^k` at the ramified prime),
Euler product (50), `ζ_O(s) = ζ(s)ζ(s − 1)(1 − 2^{1−s})` (51) "obtained purely from the fact that `Θ` is a Hecke eigenform".

**§4 The Bruhat–Tits tree (pp. 15–21).** `T_p` as tree adjacency (52), resolvent `[E(s) − T_p]G = p^s` with `E(s) = p^s + p^{1−s}`
(53)–(55); uniform state and the `ζ_O` factor (56)–(59); position-space Green's function `p^{−sd}/(1 − p^{−2s})` (60); tree Laplacian and
`m_p² = E(s) − E(0)` (61)–(62); `p`-adic balls (63)–(68); `PGL(2, ℚ_p)` generators and their action (69)–(72); plane waves
`T_p|ψ(σ)⟩ = (p^σ + p^{1−σ})|ψ(σ)⟩` (73)–(74), principal series `σ = ½ + it` (75), so `|λ_p| ≤ 2√p` (76), the same as (39); the Euler
factor is the Green's function in a representation, `L^{(p)}(s) = G_p^{t_p}(s − ℓ/2)`, `t_p = θ_p/log p` (77)–(79); a tree state built
from the form (80)–(81); `p = 2`, the two-node graph (82).

**§5 The adelic forest (pp. 22–35).** Configuration space `S² × ℤ/2 × ∏_p PGL(2, ℚ_p)/PGL(2, ℤ_p)` (83)–(84); rotor action (85);
`ι_p : O → M₂(ℤ_p)` with `r_p² + t_p² = −1` (86)–(87); hops (88)–(90), `ι₂` (91); the gauge constraint `ι(q) ⊗ D^{ℓ/2}(q̂)|Ψ⟩ = |Ψ⟩` (92),
`G(ℚ) = PGL(1, ℍ_ℚ)` (93); origin (94); states fixed by their value at the origin (95)–(96); restricted product (97)–(98);
`G(ℤ) = A₄` (99); `X′ = S² × G(ℚ)/G(ℤ)` (100), `X′_phys = S²/G(ℤ)` (101) — physical states are `A₄`-invariant harmonics, in bijection with
the newforms of `Γ₀(2)` (Jacquet–Langlands, quoted). §5.2: adeles (102)–(103), `X′ = G(𝔸)/(T(ℝ) × ∏ G(ℤ_p))` (104)–(109). §5.3: the chain
(110)–(113), link weight `ζ(2s)e^{−sd}k_τ` (114)–(116), `d(o, ι(q)o) = log N(q)` (117), sphere heat kernel (118)–(119), gauge fixing
(120)–(122), the transfer matrix of `L`-functions (123)–(125). §5.4: `Z_M = Tr U^M`, `U = ⊕_j e^{−τj(j+1)}L_{2j}(s + j)` (126)–(127),
`Z_M = Σ_ℓ e^{−Mτℓ(ℓ+2)/4} Σ_i L_{ℓi}(s + ℓ/2)^M` (128), fixed-`ℓ` (129), free energy (130), `⟨O₃⟩ = λ₃` (131), phase transitions (Figs. 8–9),
`ℓ = 0` dominates for `s > s⋆ ≈ 1.8685` (App. D). §5.5: baby universes, `α`-states (132)–(136), CFKRS adapted (137)–(140), variance and
orthogonal random matrices (141)–(144), the strip of width `1/N` (145).

**§6 The zeta model (pp. 35–39).** `GL(1, 𝔸)` configuration space (146)–(149), chain and weights (150)–(153), gauge fixing (154)–(156),
`z_M(s, τ) = (1/2π)∫ e^{−Mτv²}|ζ(s + iv)|^{2M}dv` (157)–(158), the chiral variant `ζ^M`; free energy `min_v(τv² − 2 log|ζ(s + iv)|)`
(159), `−2 log ζ(s)` for `s > 1` (160), propagator and symmetry breaking (161)–(162), `τ_c ≈ 2.9887 × 10⁻³` (numerical).

**§7 Discussion (pp. 39–41).** Adelic AdS/CFT; a dual for BKL chaos (an adelic sigma model for Maaß forms "in forthcoming work");
octonionic modularity; adeles and QFT; arithmetic models of black holes; completed `L`-functions from a better Archimedean propagator;
Dirichlet twists; Bethe lattices in condensed matter.

**Appendices.** A (pp. 41–44): Lipschitz not Euclidean; Euclid and principal ideals; `O/pO ≅ M₂(𝔽_p)` with `α² + β² = −1` (163)–(165);
proofs of (17), Thm 2.1 (rank-one kernels, `ℙ¹(𝔽_p)`), Thm 2.2; unit migration (166)–(167). B (pp. 44–46): (28) by double counting
(168)–(171); the unit projector `P_ℓ` (172) and its rank; (37) via `B_p^ℓ = (1/24)Σ_{N(q)=p} D^{ℓ/2}(q̂)` (173)–(176), Hermitian and
commuting (footnote 4); `λ₂ = ±1` (177); equidistribution of Hurwitz primes from Deligne (178); the `ℓ = 6, 8` eigenvectors and harmonics
(179)–(182). C (pp. 47–50): (60) solved (183)–(188); Iwasawa cosets (189)–(193); scattering states, Fourier–Helgason, Kesten–McKay
`μ_p(t)` (194)–(198); `U(g)` on them (199); proof of (81) (200). D (pp. 50–52): proof of (89) (201)–(204); the 3-adic hops (205)–(209);
proof of (106); the bound (210)–(212) and Fig. 14. E (p. 52): the zeta model continued below `s = 1` through (213).

**Proved, quoted, conjectured.** Derived in the paper: §2 and App. A (standard), (28), (32), (43), (45)–(51), the tree results of §4
and App. C, the gauge fixing (120)–(129), (156)–(158), (210)–(212). Quoted: Deligne (39), multiplicity one, Jacquet–Langlands, the
`Γ₀(2)` structure theorem of [23]. Conjectural or numerical: §5.5 (CFKRS adapted; compared with `ℓ = 202` numerics), the phase
diagrams (Figs. 8, 9, 12, 14), `τ_c`. Open, in their words: §7 as listed.

### (b) Overlap table

| Paper (eq., page) | The paper, in its symbols | The library: Lean name, `file:line`, statement as read | Relation | The difference |
|---|---|---|---|---|
| Thm 2.1, p. 8; App. A, p. 43 | `p + 1` Hurwitz primes of norm `p` up to units, `24(p + 1)` irreducibles; proof by rank-one kernels in `M₂(𝔽_p)` | `RH.DLadder.Four.card_S_prime'`, `Vendor/Nov02/DLadderFour.lean:1338`: `p.Prime → p ≠ 2 → (S p).card = 24 * (p + 1)`; `RH.QuaternionRung.ncard_norm_prime`, `Vendor/Whole/Dec22/HartnollAdelic/HurwitzCount.lean:90` (the same on `QuaternionRung`'s order) | same statement | same route: `Phi = phi0 ∘ rho : ℌ → M₂(ℤ/p)`, nonzero vectors of `𝔽_p²` kill unit orbits (`DLadderFour.lean` header) |
| (16), p. 8 | the Hurwitz order, 24 units | `RH.DLadder.Four.card_S_one`, `DLadderFour.lean:424`: `(S 1).card = 24`; `RH.CdBalance.isMaximalOrder_hurwitzOrder`, `Vendor/Whole/Dec14/CdBalance/CdGammaTwo.lean:182` | same statement | the Lean adds maximality of the order |
| (163)–(165), p. 42 | `Ψ : O/pO → M₂(𝔽_p)`, `α² + β² = −1` | `RH.DLadder.Four.Phi`, `DLadderFour.lean:1037`: `Phi : ℌ →+* Matrix (Fin 2) (Fin 2) (ZMod p) := (phi0 σ τ hst).comp (rho h2)`; `phi0` (`:923`) needs `σ² + τ² = −1` | same object, different statement | the ring map with `det Φ(x) = N x` is in Lean; the isomorphism is not stated by name |
| (86)–(87), pp. 22–23 | `ι_p : O → M₂(ℤ_p)`, `r_p² + t_p² = −1` in `ℤ_p` | the same `Phi` | ours is a special case of theirs | mod `p` only; the `p`-adic lift is not in Lean |
| (17), Thm 2.2, (18)–(20), pp. 8–9, 43–44 | irreducible iff prime norm; factorisation for any order of norms; unique up to unit migration | `RH.DLadder.Four.cover`, `DLadderFour.lean:597`: `p ∣ nrm x → ∃ y g, nrm g = p ∧ x = y * g`; `exists_divide` (`:272`, left Euclid); `bezout` (`:286`) | same object, different statement | one prime factor at a time, Euclid and Bézout; the full factorisation and unit migration are not stated |
| (22)–(26), pp. 9–10 | `Θ = 1 + 24(Q + Q² + 4Q³ + …)`, weight 2 on `Γ₀(2)` | `RH.EichlerTheta.eichler_theta_weight_two_jacobi`, `Vendor/Whole/Dec25/EichlerTheta/ThetaForm.lean:290`: `∃ f : ModularForm (Gamma0 2) 2, coeff 0 = 1 ∧ ∀ m > 0, coeff m = 24 * Fo m`; `RH.DLadder.Four.card_S_eq_vendored`, `DLadderFour.lean:1429`: `(S n).card = 24 * Fo n` | same statement | proved in Lean; the paper argues by Poisson and the Fricke involution |
| (28), p. 10; (168)–(171), p. 44 | `T_pΘ = (p + 1)Θ` by double counting | `RH.DLadder.Four.count_rec`, `DLadderFour.lean:753`: `#S(pm) + p·#(S(pm) ∩ pℌ) = (p + 1)·#S(m)` | same statement | coefficientwise, `#(S(pm) ∩ pℌ) = #S(m/p)` |
| (51), p. 14 | `ζ_O(s) = ζ(s)ζ(s − 1)(1 − 2^{1−s})` from the Hecke eigen-property alone | `RH.CascadeBridge.photon_carries_zeta_vendored`, `Vendor/Nov02/CascadeBridge.lean:345`: Hecke operators with `T_p v = (p + 1)v` (`p ≠ q`), `T_q v = v`, `T(q^k) = T(q)^k` give `c(n) = σ₁^{(q)}(n)` and `LSeries c s = ζ(s)ζ(s − 1)(1 − q^{1−s})`, `Re s > 2` | the paper's statement is a special case of ours | `q = 2`; the Lean proves the same derivation for an abstract Hecke module at any prime `q` |
| (29)–(32), p. 11 | harmonic theta series `Θ_f`, degree `ℓ`, modular of weight `ℓ + 2` on `Γ₀(2)` | `RH.EichlerTheta.eichler_theta`, `ThetaForm.lean:269`: `1 ≤ n → P ∈ isoSpan 4 n → ∃ f : CuspForm (Gamma0 2) (n + 2), ∀ m, coeff m = Σ_{x ∈ S m} P (coords x)` | same statement | proved, and cuspidal for `n ≥ 1` |
| (33)–(34), p. 11 | the matrix `[Θ_ℓ]_{m_Lm_R} = Σ_q N(q)^{ℓ/2} D^{ℓ/2}_{m_Lm_R}(q̂) e^{2πizN(q)}` | `RH.EichlerTheta.eichler_matrixCoeff`, `Vendor/Whole/Dec25/EichlerTheta/Join.lean:236`: `∀ u v, ∃ f : CuspForm (Gamma0 2) (n + 2), ∀ m, coeff m = u ⬝ᵥ (B n m *ᵥ v)`; `RH.EichlerHurwitz.B`, `Vendor/Whole/Dec25/EichlerHurwitz/HurwitzRep.lean:147`: `B n m = Σ_{x ∈ S m} ρ n x` | same statement | `ρ n x` is `Sym^n` of the quaternion's matrix, `N(x)^{n/2}D^{n/2}(x̂)` |
| text after (34), p. 11; App. B, p. 45 | only even `ℓ`; no forms at weights 4, 6, 12 | `RH.EichlerHurwitz.heckeTr_eq_zero`, `Vendor/Whole/Dec25/EichlerHurwitz/UnitInvariants.lean:261`: `Odd n ∨ n = 2 ∨ n = 4 ∨ n = 10 → heckeTr n m = 0` | same statement | — |
| (172), p. 45; (134) and footnote 2, p. 33 | `P_ℓ = (1/24)Σ_u D(u)` a projector, its rank the number of forms: one at `ℓ = 6, 8`, two at 12; `d_ℓ = ℓ/12 + O(1)` | `RH.EichlerHurwitz.P`, `UnitInvariants.lean:91`: `P n = (1/24) • B n 1` (`P_mul_B`, `B_mul_P`); `invDim` (`:201`): `if n % 2 = 1 then 0 else n/12 + [n % 12 ∈ {0, 6, 8}]`; `RH.EichlerLink.card_invariant`, `Vendor/Whole/Dec25/EichlerLink/Eigenbasis.lean:232`: exactly `invDim n` joint eigenvectors are unit-invariant; `invDim_checks`, `EichlerHurwitz/Hecke.lean:356`: `invDim 6 = 1, 8 = 1, 10 = 0, 12 = 2, 14 = 1` | the paper's statement is a special case of ours | the Lean has the exact count; the paper the asymptotic and the first values |
| (173)–(176), footnote 4, p. 45 | `B_p^ℓ` Hermitian and commuting; common eigenvectors `v_{ℓi}`; `Θ_{ℓi} = v†Θ_ℓv` a Hecke eigenform | `RH.EichlerHurwitz.isSymmetric_TU`, `commute_TU`, `Hecke.lean:339, 344`; `RH.EichlerLink.exists_eigenform`, `Vendor/Whole/Dec25/EichlerLink/Eigenform.lean:144`: `eigenval n a 1 = 1 → ∃ g : CuspForm (Gamma0 2) (n + 2), (∀ m, coeff m = eigenval n a m) ∧ IsNormalizedEigenformWt (n + 2) 2 g ∧ ∀ odd p, heckeTLin g = qCoeff g p • g` | same statement | the Lean symmetrises with the Gram matrix (`TU = √G T √G⁻¹`, `T = B/24`) |
| (37)–(38), p. 12; end of §5.1, p. 26 | the `Θ_{ℓi}` are the newforms of `Γ₀(2)` (Jacquet–Langlands, multiplicity one: quoted) | `RH.EichlerLink.eichler_link`, `Vendor/Whole/Dec25/EichlerLink/Link.lean:67`: `1 ≤ n → ∃ g : Fin (invDim n) → CuspForm (Gamma0 2) (n + 2), (∀ i, IsNormalizedEigenformWt (n + 2) 2 (g i)) ∧ ∀ m ≥ 1, heckeTr n m = 24 * Σ_i coeff_m (g i)` | same object, different statement | the Lean proves the direction quaternions → eigenforms with Eichler's trace identity; that every newform arises (surjectivity) and multiplicity one at level 2 are not stated |
| (45)–(49), p. 14; (177), p. 46 | `a_{p^{k+1}} = a_pa_{p^k} − p^{1+ℓ}a_{p^{k−1}}`; `a_{2^k} = a_2^k`; `λ₂ = ±1` | `RH.EichlerLink.eigenval_prime_pow`, `Eigenbasis.lean:101`: `λ(p^{k+2}) = λ(p)λ(p^{k+1}) − p^{n+1}λ(p^k)` (odd `p`); `eigenval_two_pow` (`:113`): `λ(2^{k+1}) = λ(2)λ(2^k)` | same statement | `λ₂ = ±1` not found as a statement |
| (35), p. 12; Table 1 column `p = 3`, p. 5 | `η(z)⁸η(2z)⁸ = Q − 8Q² + 12Q³ + …`; `λ₃ = 4/9, −52/27, 2084/729` at weights 8, 10, 16 | `RH.EichlerLink.eichler_link_six`, `Check.lean:71` (`a(2) = −8`, `a(3) = 12`); `heckeTr_six_three` (`Check.lean:65`): `heckeTr 6 3 = 288`; `RH.HurwitzWalk.ramanujanAtTwo_six_three`, `_eight_three`, `_fourteen_three`, `Vendor/Whole/Dec25/HurwitzWalk/Ramanujan.lean:249, 258, 267`: invariant eigenvalue at `3` equal to `12`, `−156`, `6252`, within `2·3^{(n+1)/2}` | same statement | `12/3³ = 4/9`, `−156/3⁴ = −52/27`, `6252/3⁷ = 2084/729`: Table 1's first column, computed in the kernel from the 96 Hurwitz quaternions of norm 3 |
| (39), p. 12; (4), p. 4 | Deligne `|λ_p| ≤ 2√p` (quoted) | `RH.SpinCharacters.FormsRamanujan`, `Vendor/Whole/Dec25/SpinCharacters/HurwitzMoments.lean:159` (a `Prop`, used as a hypothesis); `HurwitzWalk/Shapes.lean` header: no theorem of the tree proves `RamanujanAtTwo n p` for non-vacuous `n` | same statement (as a named hypothesis) | proved only at `p = 3` for `n = 6, 8, 14`, and vacuously |
| (73)–(76), p. 20 | `T_p|ψ(σ)⟩ = (p^σ + p^{1−σ})|ψ(σ)⟩`; `σ = ½ + it ⇒ |λ_p| ≤ 2√p`, "the same as" (39) | `RH.LightCone.re_half_iff_confined`, `Vendor/Whole/Nov16/LightCone.lean:64`: `1 < p → (s.re = ½ ↔ (lam p s).im = 0 ∧ (lam p s).re² ≤ 4p)`, `lam p s = p^s + p^{1−s}` (`:33`); `RH.HurwitzWalk.ramanujanAtTwo_iff_local_rh`, `LocalRH.lean:49`; `ramanujanAtTwo_iff_roots`, `Shapes.lean:131` | the paper's statement is a special case of ours | the paper proves one direction and notes the coincidence; the Lean proves the equivalence at a single base, and for the Hurwitz forms proves Deligne's bound equivalent to the local RH of their factors |
| (5), p. 4; (77)–(78), pp. 20–21 | `p^s/(E(s) − λ_p) = L^{(p)}(s + ℓ/2)`; `G_p|ψ(½ + it)⟩ = 1/(1 − 2p^{½−s}cos(t log p) + p^{1−2s})` | `RH.FabricEntropy.gas_matter`, `Vendor/Whole/Dec14/FabricEntropy/FabricEntropy.lean:454`: `‖ρ‖ < 1/√q → HasSum (gas (√q e^{iθ}) (√q e^{−iθ}) ρ) (1/(1 − 2√q cos θ ρ + qρ²))`; `RH.BilliardBound.hyFactor`, `Vendor/Whole/Dec22/HartnollAdelic/HYLevel.lean:40` | the paper's statement is a special case of ours | `q = p`, `θ = t log p`, `ρ = p^{−s}`; `‖ρ‖ < 1/√q` is the paper's normalisability `Re s > ½` ((188)) |
| (56)–(59), pp. 15–16 | `T_pΩ = (p + 1)Ω`, `G^Ω = 1/((1 − p^{−s})(1 − p^{1−s}))` | `RH.FabricEntropy.gas_photon`, `FabricEntropy.lean:527`: `1 ≤ q → 0 ≤ ρ → (Summable (gas q 1 ρ) ↔ ρ < 1/q) ∧ (ρ < 1/q → HasSum (gas q 1 ρ) (1/(1 − (q + 1)ρ + qρ²)))`; `RH.HurwitzWalk.hurwitz_walk_photon_and_cusp`, `Vendor/Whole/Dec25/HurwitzWalk/Photon.lean:153`: at spin 0 the walk's eigenvalue is `p + 1 = 2√p cosh(touch)`, and `¬ RamanujanAtTwo 0 p` | same statement | `ρ = p^{−s}`; the Lean adds the per-prime threshold `s > 1` and that the uniform state breaks Ramanujan's bound |
| (61)–(62), pp. 16–17 | `Δ_p = (p + 1) − T_p`, `m_p² = E(s) − E(0)` | `RH.Thesis.GraphCasimir.casimir`, `Definitions/Def_RH_Thesis_GraphCasimir.lean:46`: `casimir s = s * (1 − s)` | analogy only | `m_p² = −(p^s − 1)(p^{1−s} − 1)`, which is `−s(1 − s)(log p)²` only to leading order in `log p`; the Lean's Casimir is the Archimedean one |
| (67), (71), (89), pp. 18, 20, 23 | the `p + 1` hops `x ↦ m + px`, `x ↦ x/p`; `ι_p(q) = [[1,0],[0,p]]K` or `[[p,m],[0,1]]K` | `RH.BilliardBound.heckeOp`, `Vendor/Whole/Dec21/BilliardBound/Hecke.lean:91`: `heckeOp F z = F (up p z) + Σ_{j<p} F (down p j z)`; `RH.QuaternionRung.isReps_ints`, `Vendor/Whole/Dec22/HartnollAdelic/Slices.lean:319`: those matrices represent the cosets of `Gam ℤ` in the integer matrices of determinant `±p` | same object, different statement | the same `p + 1` coset representatives, acting on `ℍ²` in the Lean and on the `p`-adic tree in the paper; the tree, `PGL(2, ℚ_p)` and strong approximation are not in Lean |
| (92)–(101), pp. 24–26 | gauging leaves one rotor; `X′_phys = S²/A₄`; physical states are unit-invariant harmonics | `RH.EichlerLink.card_invariant` (above); `RH.HurwitzWalk.oneClass_ramanujan`, `Photon.lean:141` (the Hurwitz order's one class carries no information, "the content is in the spins") | same object, different statement | the unit projector and the one class are in Lean; the forest, the gauge field and gauge fixing are not |
| (114)–(129), pp. 28–31 | `Z_M = Tr U^M`, `U = ⊕_j e^{−τj(j+1)}L_{2j}(s + j)`; `Z_M = Σ_ℓ e^{−Mτℓ(ℓ+2)/4}Σ_i L_{ℓi}(s + ℓ/2)^M` | `RH.HurwitzGauge.hurwitz_torus`, `Vendor/Whole/Dec25/HurwitzGauge/HurwitzPlaquette.lean:263`: for odd `p` and area `k ≥ 4`, `hurwitzTorus p k = 1 + Σ_n (Σ_i a_{g_{n,i}}(p)/((p + 1)√p^{n+1}(n + 2)))^k`; `RH.YangMillsTheta.ymTorus`, `Vendor/Whole/Dec22/YangMillsTheta/ContinuumLimit.lean:241`: `Σ_k exp(−k(k + 2)t)`; `hasSum_ymTorusSO3`, `Vendor/Whole/Dec22/HartnollAdelic/SO3Torus.lean:39` | same object, different statement | the Lean's plaquette is conjugated by Haar measure, so each spin enters through the trace of the Hecke matrix, `(Σ_i λ_i)^k`, at one prime; the paper's gauge-fixed rotor keeps the matrix and all primes, `Σ_i L_{ℓi}^M`. The Casimir weights are the same function |
| (126)–(127), (131), pp. 30–31 | the transfer matrix `U`; the Hecke observable `⟨O₃⟩ = λ₃` | `RH.HurwitzGauge.spin_hasRatio_three`, `Vendor/Whole/Dec25/HurwitzGauge/WalkTransfer.lean:273`: `HasRatio (spinStep 11 3) (2√3/4)` with no hypothesis; `hurwitz_three_no_positive_step`, `TimeStep.lean:97`: at `p = 3`, spin 4, the one-step correlation is `(−13/243)^t`, carried by no positive symmetric contraction | same object, different statement | the Lean shows the single Hurwitz step at 3 has a spectral gap and is not reflection positive; the paper's `U` is the all-primes transfer matrix |
| (130), (210)–(212), Fig. 14, pp. 31, 52 | thermodynamic limit; `ℓ = 0` (`ζ_O`) dominates for `s > s⋆ ≈ 1.8685` | `RH.BilliardBound.hy_cusp_lt_photon`, `HYLevel.lean:67`: `|λ| ≤ 2√q → 0 < x → qx < 1 → 0 < hyFactor q λ x < hyFactor q (q + 1) x`; `hyL_lt_photon` (`:113`); `hy_level_photon` (`:176`): for real `s > 1` and a finite set of primes the free energy density tends to `−log L_photon(s)` | same object, different statement | the Lean compares Euler products over finite sets of primes for every real `s > 1`; the paper compares the continued `ζ_O`, which changes sign below `s = 2`, and needs `s > s⋆`; `hy_level_photon` concerns the weight-2 sector of class sets at any level, where at the paper's level 2 that sector has the single state `ζ_O` |
| (178), p. 46; (131) | Deligne implies the Hurwitz primes equidistribute on `S³` (LPS) | `RH.HurwitzWalk.ramanujanAtTwo_iff_walk`, `Ramanujan.lean:169`: `RamanujanAtTwo n p ↔` the normalised walk has norm `≤ 2√p/(p + 1)` on invariants; `RH.HurwitzWalk.deligne_at_two_gives_all`, `OneHypothesis.lean:56`: `FormsRamanujan →` the walk bound at every spin and odd `p`, `charAvg n (p^k) → 0`, and Sato–Tate for the Hurwitz angles as `p → ∞` (`RH.SpinCharacters.hurwitz_satoTate`, `HurwitzLaw.lean:45`) | same object, different statement | the walk-norm equivalence is exactly (178)'s inequality; the Lean's equidistribution is for class functions (angles), the paper's for every `D^{ℓ/2}_{m_Lm_R}`; the Lean adds the limit along `p^k` |
| (194)–(198), p. 49 | Fourier–Helgason with the Kesten–McKay density `μ_p(t)` | `RH.HeckeAngleLaw.plancherel_eq_kestenMcKay`, `Vendor/Whole/Dec14/HeckeAngleLaw/HeckeAngleLaw.lean:413`; `plancherel_two_eq_hartnollYang` (`:430`) | same statement | `θ = t log p`; both say it is distinct from Sato–Tate (the Lean header cites Serre) |
| (117), p. 29 | `d(o, ι(q)o) = log N(q)` | `RH.HolePlacement.width_product_holes`, `Vendor/Whole/Dec22/HolePlacement/HolePlacement.lean:274`: the mean width of `{o, o + u} + {0, v}` is `log(pq)` when `‖u‖ = log p`, `‖v‖ = log q` | analogy only | additivity of `log N` in two different geometries |
| (82), §4.6, p. 21 | `p = 2`: two-node graph, `U₂² = 1`, `(1 + i)² = 2i` | `RH.FluxQuaternion.swap_frobenius`, `Vendor/Whole/Dec21/FrontierDeSitter/FluxQuaternion.lean:241`: `IsHurwitz a → ∃ b, IsHurwitz b ∧ star a = a² + (1 + i)·b`; `RH.PizerOrder.frobenius_every_prime`, `PizerOrder.lean:621` | same object, different statement | the ramified prime read as Frobenius on `O/(1 + i)`; the two-node walk is not in Lean |
| §7 "Octonionic modularity?", p. 40 | a system with manifest octavian symmetry | `RH.E8Harmonic.thetaU_eq_discriminant`, `Vendor/Whole/Dec18/TurokCmHartnollMp/E8HarmonicTheta.lean:648`: `thetaU τ = 120 * discriminant τ`; `RH.HeckeTau.jitter_eq_sym2`, `HeckeTauWire.lean:46` | analogy only | (30) and (174) one rung up, at level one; no modular group or Hecke operator on `ℍ⁹` |
| §7 completed `L`-functions; footnote 1, p. 29 | the Γ factor from an Archimedean propagator | `RH.YangMillsTheta.mellin_heatTraceSO3`, `SO3Torus.lean:86`: `½ < Re s → mellin heatTraceSO3 s = (1 − 2^{−2s})Γ(s)ζ(2s)`; `RH.BilliardBound.HeckeWave.lambda`, `WaveLambda.lean:131` (the Γ factor as the Mellin transform of the Bessel profile) | analogy only | for the `SO(3)` heat trace and for the Maaß wave, not for the paper's `L_{ℓi}` |

### (c) Where the library answers the paper, and where the paper has what the library lacks

**The library answers or extends:**
- *§3.2 and App. B as theorems.* The paper derives modularity of the harmonic theta matrix by Poisson resummation and quotes
  multiplicity one and Jacquet–Langlands. The tree proves the theta matrix is a matrix of `Γ₀(2)` cusp forms (`eichler_matrixCoeff`), the
  unit projector and its exact rank (`invDim`, `card_invariant`), the joint eigenbasis, and that each invariant eigenvector is a
  normalised Hecke eigenform (`exists_eigenform`), with Eichler's trace identity (`eichler_link`).
- *(51) in general.* `photon_carries_zeta_vendored` is the paper's own remark ("obtained purely from the fact that `Θ` is a Hecke
  eigenform") as a theorem about any Hecke module, in the tree since 2026-11-02.
- *(39) and (178).* Every Ramanujan statement of the walk (operator norm, walk norm `2√p/(p + 1)`, real angle, roots on the circle,
  local RH, no two real horizons) is one statement, and all of them follow from Deligne at level 2 alone (`deligne_at_two_gives_all`);
  at `p = 3` they are proved for spins 3, 4, 7.
- *§5.4 thermodynamics.* The finite-prime photon dominance for every real `s > 1` at every level (`hy_level_photon`), with the chemical
  potential named (`RH.ChemicalPotential.level_pressure`, `Vendor/Whole/Dec23/ChemicalPotential/HartnollLevel.lean:96`).
- *A gauge theory the paper does not have.* The Hurwitz step as a 2D plaquette weight: the torus partition function in the level-2
  Hecke eigenvalues with no hypothesis (`hurwitz_torus`), and an area law at every odd prime with no hypothesis (`hurwitz_loop_gap`,
  `HurwitzPlaquette.lean` header).
- *§7, the Maaß model "in forthcoming work".* The Maaß input on the BKL table is built for every odd Hecke wave: Euler product, entire
  `Λ` with `Λ(w) = −Λ(2 − w)`, zeros in the strip, no zero on its edge, multiplicity one, Rankin–Selberg and `Sym²`, and no `GL₁` glue
  (`hartnoll2025primongas.md`).

**The paper has, the library lacks:** the Bruhat–Tits tree, `PGL(2, ℚ_p)` and its principal series (only the Kesten–McKay measure is in
Lean); the position-space Green's function (60); the adelic forest `G(𝔸)/stab`, the gauged chain and its gauge fixing (110)–(125); the
Dirichlet series (42) of the harmonic `L`-matrix with its reflection (43) and the ramified Euler product (50) (the Lean's general Euler
product `RH.BilliardBound.HeckeRec.euler`, `Vendor/Whole/Dec22/HartnollAdelic/WaveEuler.lean:244`, is for the unramified recursion
`HeckeRec`, `WaveEuler.lean:33`, which at `p = 2` differs from (49)); Jacquet–Langlands surjectivity and
multiplicity one at level 2; `λ₂ = ±1` as a statement; Deligne at level 2 (a named hypothesis); §5.5 and §6 (no Gaussian moments of `ζ`,
CFKRS or random-matrix statements are in the tree: searched for "moments of", "zeta moment", `^ (2 * M)`); App. E; the `N = 1*`,
`N = 2*` and K3 links of §3.1.

### (d) What is going on

The adelic sigma model is Eichler's construction of the level-2 newforms from the Hurwitz order, written as statistical mechanics:
one Hurwitz prime per time step, a rotor in `Sym^ℓ`, gauging by the rational quaternions, and physical states the unit-invariant
vectors. The library built the same object independently on 2026-12-25 and proved most of it: `B n m = Σ_{N x = m} Sym^n(x)` is the
paper's matrix (34) and (174), `P n` its projector (172), `invDim n` its `d_ℓ`, `exists_eigenform` its (176), and the kernel's values at
`p = 3` are its Table 1. Where they part is instructive. The paper puts each Euler factor on the `p`-adic tree; the Lean puts the
identical factor on the Archimedean side as the two-oscillator gas (`gas_matter`), so the tree adds a geometry but not a new number.
The paper's partition function keeps the Hecke matrix and sums `L_{ℓi}^M` over eigenforms; the Lean's Hurwitz gauge theory averages
the step over `SU(2)` and keeps only its trace, which is why its torus has `(Σ_i λ_i)^k`. The paper quotes Deligne; the Lean shows that
every bound the model needs is Deligne at level 2 and nothing more. And the order is used in two different ways that the earlier
ladder notes merged: here the units and primes act on `S³` and the trees and the forms live on `ℍ²` at level 2, while De
Clerck–Hartnoll–Yang's quaternionic step is `SL₂(Hurwitz)` on `ℍ⁵` (`RH.QuaternionRung.hurwitz_hecke`), which this paper never uses.

### Earlier claims that the Lean does not support as written

- `READING_ADELIC.md` row (51) ("—"): the tree has it, `RH.CascadeBridge.photon_carries_zeta_vendored` (2026-11-02).
- `READING_ADELIC.md` rows (61), (62) (`RH.Thesis.GraphCasimir`, "the Casimir `s(1 − s)` of the graph Laplacian"): `casimir s = s(1 − s)` is
  the Archimedean Casimir; the tree's `m_p²(s) = p^s + p^{1−s} − p − 1` is a different function.
- `READING_ADELIC.md` row (210)–(212) (`RH.HeckeHoles.edge_extremal`, "the extremal hole bounds every over-extremal factor"):
  `edge_extremal` (`Vendor/Whole/Dec18/TurokCmHartnollMp/HeckeHoles.lean:178`) states only `kerrDelta (2√q/4) (√q/2) r = (r − √q/2)²`. No bound
  is stated there; the comparison the tree proves is `hy_cusp_lt_photon` (cusp factor below the photon's), not the paper's (210) (below
  the edge factor `1/(1 − p^{½−s})²`).
- `READING_ADELIC.md` rows (29)–(34), (36)–(40), (120)–(127), (172)–(177) (level-one or `E₈` analogues, or "—"): superseded by the level-2
  statements of `Vendor/Whole/Dec25/EichlerTheta`, `EichlerHurwitz`, `EichlerLink`, `HurwitzWalk`, `HurwitzGauge`, written after that reading.
- `LINEUP.md` §5 ("the rotor is the `SO(3)` torus (`hy_casimir_weight`, `hasSum_ymTorusSO3`)"): `hy_casimir_weight` (`SO3Torus.lean:60`) is the
  identity `exp(−Mτℓ(ℓ + 2)/4) = exp(−ℓ(ℓ + 2)(Mτ/4))`, true by `ring`. The weights agree; the substantive comparison is `hurwitz_torus`,
  which differs from (128) by trace against matrix.
- `LINEUP.md` §5 ("the gauging is `RH.Glue`'s genus glue"): `RH.Glue` works on a `GluedGenus` of several classes; at the Hurwitz order there
  is one class and the content is in the spins (`oneClass_ramanujan`). The matching Lean is `EichlerLink.card_invariant`, `exists_eigenform`.
- `LINEUP.md` §3 (the `ℍ` rung, "`ℍ⁵`, `SL₂(Hurwitz)` … Hartnoll–Yang's adelic sigma model (2612.30019): the Hurwitz forms"): the paper's forms
  are on `ℍ²` (`Γ₀(2)`), its quaternions act on `S³` and on Bruhat–Tits trees; it does not use `ℍ⁵` or `SL₂(O)`.
- `HYLevel.lean` header ("it is Hartnoll–Yang's thermodynamic limit (their §5.4, `ℓ = 0`) as a theorem at every level"): at the paper's level
  the `ℓ = 0` sector has one state, and the theorem is for finite sets of primes and real `s > 1`, not for the continued `L`-functions the paper
  uses below `s = 2`.

Not read for this section: the cited sources ([10, 11], [23], [26], [37]) and the data behind Figs. 8–14.
