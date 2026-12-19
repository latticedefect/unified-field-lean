# Turok's recent papers, every numbered equation, against the Lean (2026-12-19)

Tom, 2026-12-19: "why are you not rading the papers", "recent turok papers".

The earlier pass of this day had read one of these at four equations and left the rest on a "not read" list. This is
the reading.

**Which papers.** arXiv's listing for Neil Turok, newest first, down to 2024:

| arXiv | Date | Title | Authors | In the record before today |
|---|---|---|---|---|
| 2609.11750 | 2026-09-10 | Might the radiation era extend back to the Big Bang? On dark matter production and the relic graviton background in quadratic gravity | Boyle, Turok, Vaibhav | no (not in `dag/STATE.md`, `literature/`, or the thesis copies) |
| 2608.12210 | 2026-08-12 | On divergences in a four-derivative scalar field theory | Anderson, Bateman, Herzog, Turok | thesis copies only (`intake/raw/thesis_other/notes/Turok Correspondance/`) |
| 2607.00096 | 2026-06-30 | Escape from Ostrogradsky via Hidden Ghost Parity | Bateman, Turok | `plans_2026-11-17/ghost_parity/` (`RH.GhostParity`) |
| 2606.18128 | 2026-06-16 | The free boundary problem in general relativity | Tzanavaris, Boyle, Turok | thesis copies only |
| 2509.09346 | 2025-09-11 | Fixed points of classical gravity coupled with a Standard-Model-like theory | Boyle, Turok, Vaibhav | thesis copies only |
| 2412.09558 | 2024-12-12 | Black Mirrors: CPT-Symmetric Alternatives to Black Holes | Tzanavaris, Boyle, Turok | thesis copies only |

**How read.** Each paper's HTML on arXiv (`arxiv.org/html/<id>`), every numbered equation printed in order with its
LaTeX and read; the surrounding text where an equation's meaning needed it. Nothing is copied here beyond the
equations' content in my words. "—" means not used in the record.

**The Lean.** `Vendor/Whole/Dec18/TurokCmHartnollMp/TurokRecent.lean`, `RH.TurokRecent`, 14 theorems, standard axioms
(`axioms_seam.out`). Only statements about the record's own quadratic were kept. Rechecks of the papers' arithmetic (the
cross sections of 2609.11750, the counterterms of 2608.12210) were written, compiled and then removed: they test the
papers, not the record.

## What the reading found

1. **Turok's cubic vertex is half a discriminant** (2608.12210 eq. 7). On `p₃ = −p₁ − p₂` the vertex is
   `2(p₁·p₂)² − 2p₁²p₂²`, minus twice the Gram determinant. That is half of `(3κ)² − 4λr` for the form with `λ = p₁²`,
   `3κ = 2p₁·p₂`, `r = p₂²`: the same discriminant that sorts his universes into close to flat, Einstein static and far
   from flat, and that is Hartnoll–Yang's Casimir (`RH.TurokRecent.cubic_vertex`; `SEAM_REVIEW.md` §3).
2. **The perfect square is a line** (2608.12210 eq. 3, 49, 72): `λ₃ = −λ`, `λ₄ = −½λ₃²` (`perfect_square_line`). On it
   the paper's one- and two-loop counterterms (eq. 60–67) do agree, `10λ²/ε` and `30λ⁴/ε`, with the `1/ε²` terms
   cancelling; checked by hand from the tables, not kept in Lean.
3. **The free boundary condition excludes exactly Hartnoll–Yang's Kasner epochs.** For a power law `K μ̄ = α t^{3α−1}`
   tends to zero iff `3α > 1`, which is `w < 1`. For Kasner exponents `K μ̄ = pᵢ` for all `t`, never zero for all `i`
   (`power_law_free`, `free_iff_w`, `kasner_not_free`). Chapter 4 (xv) reads the two boundary conditions as one; in the
   papers' own variables Turok's condition removes the regime in which Hartnoll–Yang's billiard lives.
4. **Hartnoll–Yang's three exponents lie on a hyperboloid, and its quadratic is Turok's discriminant.**
   `β₁β₂ + β₂β₃ + β₃β₁ = s²` (`beta_dewitt`), and in `(λ, κ, r)` the same quadratic is `4λr − (3κ)²`
   (`dewitt_disc`). The Kasner light cone is discriminant zero.
5. **The black mirror is a perfect square at the horizon.** In the mirror coordinate `r = 2m(1 + (σ/4m)²)` the horizon
   function is `(2m/r)(σ/4m)²`, and the mirror `σ ↦ −σ` fixes the horizon (`mirror_coordinate`). The mirror's radial
   equation (eq. 44) is the record's `kerrDelta m q r` minus `Λr⁴`, and at `m = 0` it is the Friedmann polynomial
   `turning (−Λ) (−⅓) q²` at `A = r²` (`mirror_radial`): his black mirror and his universe share one polynomial.
6. **The ghost is the second root.** `1/(k²(k² + M²)) = (1/M²)(1/k² − 1/(k² + M²))` (`ghost_pole`, `two_pole`): the
   two roots of the quadratic enter with opposite signs, and the generalized Born rule (2607.00096 eq. 8) is already
   `RH.GhostParity.ZeroHost.weakGhost_nonneg`.
7. **A number, recorded and not explained.** 2609.11750 eq. 9–10: `C_UV/C_IR = 1/768`, `768 = 3·4⁴` (checked by hand).
   The thesis's digit system has `det A = −768` (Ch 6). No join is claimed.

## arXiv:2609.11750 — Boyle, Turok, Vaibhav (131 equation numbers)

Numbers 6–8 are the unnumbered-tag display of `Γ̄(T)` in the HTML and 117–119 its repeat in Appendix E.3; their
content is eq. 9, 120.

| Eq. | Content | Lean |
|---|---|---|
| (1) | the action `½M²R + R²/(6f₀²) − C²/(2f₂²) − ρ` | — |
| (2), (3) | the propagator: massless graviton, massive spin-2 with the opposite sign, massive scalar; the projectors `P⁽⁰⁾`, `P⁽²⁾` | **`ghost_pole`** |
| (4), (5) | its infrared and ultraviolet forms, `1/k²` and `1/k⁴` | `two_pole` (the double pole is the limit `α = β`) |
| (9a), (9b) | `C_IR = 1393/(25216π³)`, `C_UV = 1393/(19365888π³)` | — |
| (10) | `T_* = (C_UV/C_IR)^{1/4} f₂M_pl = f₂M_pl/(3^{1/4}·4)` | — |
| (11) | `H = (π²g_*/90)^{1/2} T²/M_pl` | — |
| (12)–(16) | the dark-matter yield; `n_dm/s ≈ 2.3·10⁻⁶ f₂³`; the observed value | — |
| (17)–(25) | curvature conventions and expansions in `h`; `C² = 2R_{αβ}² − (2/3)R² + E` | — |
| (26)–(30) | the Klein–Gordon propagator | — |
| (31)–(41) | the Maxwell propagator; `t`, `ℓ` projectors | — |
| (42)–(50) | the Einstein–Hilbert propagator; `I`, `J`, `K` | — |
| (51)–(57) | quadratic gravity: the operator by parts; the projectors | — |
| (58), (59) | `O = −k²(k² + M₂²)/(2f₂²) P⁽²⁾ + k²(k² + M₀²)/f₀² P⁽⁰⁾ + …`; `M₀² = 2f₀²/κ²`, `M₂² = 2f₂²/κ²` | **`ghost_pole`** |
| (60)–(63) | the `iε` prescription; the propagator | — |
| (64) | the propagator as four poles with signs `+, −, −, +` | **`ghost_pole`** |
| (65)–(67) | pure quadratic gravity: double poles | `two_pole` (limit) |
| (68)–(76) | fermion vertex and amplitude; Mandelstam variables | — |
| (77) | `abs M² = f₂⁴(4cos⁴θ − 3cos²θ + 1)/256` | — |
| (78), (79) | `dσ/dΩ = abs M²/(64π²s)`; `σ = f₂⁴/(5120πs)` | — |
| (80)–(84) | scalar vertex and amplitude | — |
| (85), (86) | `abs M² = f₂⁴cos²θ(1 − cos²θ)/32`; `σ = f₂⁴/(3840πs)` | — |
| (87)–(89) | gauge vertex and amplitude | — |
| (90), (91) | `abs M² = f₂⁴(15 + 5cos²θ − 6cos⁴θ)/512`; `σ = 29f₂⁴/(15360πs)` | — |
| (92)–(102) | the Boltzmann equation; `Γ̄`; `g_{*n}` | — |
| (103)–(116) | thermal averages with Bessel functions; `Γ^UV`, `Γ^IR` | — |
| (120a), (120b) | `C_UV`, `C_IR` again | — |
| (121) | `g_*^{(sm)} = 441/4` | — (the field counts behind it are not displayed) |
| (122) | `g_*^{(ν)} = (7/8)(2 + 2 + 3 + 3) + 2 = 43/4` | — |
| (123), (124) | `T_ν/T_gw = (441/43)^{1/3}`, `T_γ/T_ν = (11/4)^{1/3}` | — |
| (125)–(127) | `(ρ_ν + ρ_gw)/ρ_γ` and `N_eff` | — |
| (128), (129) | `N_eff = 3.046 + ΔN_eff`, `ΔN_eff = (8/7)(43/441)^{4/3} ≈ 0.05129` | — |
| (130), (131) | the measured `N_eff` | — |

## arXiv:2608.12210 — Anderson, Bateman, Herzog, Turok (84 equation numbers)

Numbers 30–32 have no tag in the HTML (a diagram block in §3). Eq. 2, 4, 36, 41, 43, 45 are Feynman diagrams.

| Eq. | Content | Lean |
|---|---|---|
| (1) | `S = −½∫(□σ)²` | `RH.BrandtCells.ker_Hsq` is the record's finite perfect square `H²` |
| (2) | the propagator (diagram) | — |
| (3) | `L = −½σ□²σ + λ₃(∂σ)²□σ + λ₄(∂σ)⁴` | **`perfect_square_line`** |
| (4) | the vertices (diagram) | — |
| (5), (6) | `V₃`, `V₄` | **`cubic_vertex`** (`V₃`) |
| (7) | `V₃(p₁, p₂, −p₁ − p₂) = 2(p₁·p₂)² − 2p₁²p₂² = −2 det Gram` | **`cubic_vertex`** |
| (8)–(11) | renormalisation constants; the beta functions | — |
| (12)–(21) | loop counting; `Γ_n`; `Z₁`, `Z₂`; `β^{(ℓ)} = ℓλK(δ^{(ℓ)})`; `γ_σ^{(ℓ)} = −½ℓK(δ_σ^{(ℓ)})` | — |
| (22)–(29) | power counting: `ω′ = 4`, `ω = 4 − n − v₃,₁`, `n₄ ≥ n − 2` | — |
| (33) | `Z₁ = Z₃Z_σ^{3/2} = 1` | — |
| (34) | the shift symmetry `δφ = b_μx^μ` | — |
| (35)–(48) | infrared finiteness; the double-bubble example | — |
| (49) | `L_PS = −½(□σ + λ(∂σ)²)²` | **`perfect_square_line`** |
| (50), (51) | the `O(N)` model; `L_ΩΥ = ∂Ω∂Υ − (g/6)(ΩΥ)²` | `ghost_swap` (the two null fields) |
| (52) | the path-integral identity between the two | — |
| (53), (54) | `Ω = e^{λσ}`, `λ² = −g/3` | `ghost_swap` |
| (55), (56) | `β_λ = −β_g/(6λ)`; `Z₃Z_σ^{1/2} = Z₄Z_σ = 1` | — |
| (57)–(59) | the `R*` method | — |
| (60), (61) | `δ_σ^{(1)} = 10λ₃²/ε`; `δ_σ^{(2)}` | — |
| (62) | `δ_σ^{(3)}` | — |
| (63), (64) | `δ₁^{(1)} = −20λ₄/ε`; `δ₁^{(2)}` | — |
| (65) | `δ₁^{(3)}` | — |
| (66), (67) | `δ₂^{(1)} = −20λ₄/ε`; `δ₂^{(2)}` | — |
| (68) | `δ₂^{(3)}` | — |
| (69)–(71) | `β₃`, `β₄`, `γ_σ` to three loops | — |
| (72) | `λ₄ = −½λ₃²` | **`perfect_square_line`**, — |
| (73), (74) | `β_λ = −(ε/2)λ − 5λ³ − 30λ⁵ − (192ζ₃ + 617/2)λ⁷`; `γ_σ` | — |
| (75), (76) | `δ_σ = δ₁ = δ₂`; `Z_σ = Z₁ = Z₂` | — |
| (77)–(80) | `Z₄ = Z₃² = Z_σ⁻¹`; the renormalised perfect square | — |
| (81)–(83) | `g = −3λ²`; the known `φ⁴` beta function for comparison | — |
| (84) | `γ_σ = ε/2 + β_λ/λ` | — |

## arXiv:2607.00096 — Bateman, Turok (34 equations)

| Eq. | Content | Lean |
|---|---|---|
| (1) | `𝒦 = 𝒦₊ ⊕ 𝒦₋` | `RH.GhostParity.ZeroHost`; `RH.TurokLetter.inertia_eight_seven` |
| (2) | `S = −½∫(□φ + λ(∂φ)²)²` | `perfect_square_line` |
| (3)–(5) | the commutator and Wightman function, `δ′(p²)` | — |
| (6) | `Prob(A) = tr(A†A) = tr(S†P_out S P_in)` | — |
| (7), (8) | `A = B + C`; `Prob(A) = tr(B†κBκ) ≥ 0` | `RH.GhostParity.ZeroHost.weakGhost_nonneg` |
| (9)–(13) | the cross section, `3λ⁴/(32π²s)` | — |
| (14) | `S₁,₁ = ∫(∂Ω∂Υ + ½λ²Ω²Υ²)` | — |
| (15) | the ghost symmetry `φ ↦ −φ + λ⁻¹ ln(□φ + λ(∂φ)²)` | **`ghost_swap`** |
| (16) | `R†ΩR = e^{λφ}/λ`, `R†ΥR = e^{−2λφ}□e^{λφ}/λ` | **`ghost_swap`** |
| (17)–(21) | `S_φ = R†S_{ΩΥ}R`; the projectors under `R_t` | — |
| (22), (23) | coherent states; consistency with Ostrogradsky | — |
| (24)–(28) | the vertices, the amplitude, the window functions | — |
| (29)–(34) | mode expansions; the `R_t` homomorphism; `Q_t` | — |

## arXiv:2606.18128 — Tzanavaris, Boyle, Turok (48 equations)

| Eq. | Content | Lean |
|---|---|---|
| (1) | the variation of an action on a domain | — |
| (2) | composition of amplitudes | — |
| (3)–(5) | the gravitational action with boundary term; its variation at `t ↓ 0` | — |
| (6) | **the free boundary condition** `K^i_j μ̄_t → 0` | **`power_law_free`** |
| (7), (8) | FRW; radiation: `K μ̄ = ½t^{1/2} Vol + O(t^{3/2}) → 0` | **`radiation_free`** |
| (9) | Kasner `−dt² + Σ t^{2pᵢ} eⁱ⊗eⁱ` | **`kasner_not_free`** |
| (10) | reflecting initial conditions `∂_ηφ_B = ∂_ηh_{ij} = 0` at `η = 0` | — |
| (11)–(16) | the fluid Lagrangian and its variation | — |
| (17), (18) | `a ∼ t^{2/(3(1+w))}`, `ρ ∼ t⁻²` | **`free_iff_w`** |
| (19), (20) | the perturbed condition | — |
| (21)–(23) | ADM form; `K_{ij}` and its variation | — |
| (24), (25) | scalar perturbations | — |
| (26)–(30) | vector perturbations; `𝒱 = B − ∂_ηE` | — |
| (31)–(33) | tensor perturbations | — |
| (34)–(37) | the scalar equation near the bang; `δ^{(S)}(Kμ̄) ∼ η⁻²` | — |
| (38)–(40) | the vector equation; `F_{ij}` | — |
| (41)–(43) | the tensor equation; `∂_ηh ∼ a⁻²` | — |
| (44), (45) | `(Δ_γ + 2𝒦)𝒱 = 0` | — |
| (46)–(48) | the perturbed frame and its bounds | — |

## arXiv:2509.09346 — Boyle, Turok, Vaibhav (17 equations)

| Eq. | Content | Lean |
|---|---|---|
| (1) | the matter action: gauge, spinor, conformal scalar, four-derivative scalar `½φΔ₄φ` | — |
| (2) | the gravitational action with `λ₁C² + λ₂E + λ₃R² + λ₄□R` | — |
| (3), (4) | the Wetterich equation and its trace for free fields | — |
| (5)–(10) | heat-kernel expansion; `Q_n`; the trace as `k⁴B₀ + k²B₂ + B₄` terms | — |
| (11) | the flow of the gravitational action | — |
| (12) | the five beta functions | **`RH.HartnollTurok.btv_fixed_ray`** |
| (13) | their solutions | — |
| (14) | `Λ̃*`, `G̃* = 12π/(n½ − 4n₁ + n₀′)` | **`RH.HartnollTurok.btv_standard_model`** |
| (15), (16) | `k̃² = 1/G(k)`; the action at the fixed point | — |
| (17) | `n½ = 4n₁`, `n₀′ = 3n₁`, `n₀ = 0` | **`btv_fixed_ray`** |

The text after eq. 17 says the condition makes `β_{Λ/G}`, `β₁`, `β₂` and `β₃` vanish (`β₃` is identically zero), which
is what `btv_fixed_ray` proves, and that the coefficient of `R` diverges in the ultraviolet.

## arXiv:2412.09558 — Tzanavaris, Boyle, Turok (44 equations)

| Eq. | Content | Lean |
|---|---|---|
| (1) | Schwarzschild | `RH.HeckeHoles.kerrDelta` at `a = 0` |
| (2) | `t = −iτ`, `r(σ) = 2m(1 + (σ/4m)²)` | **`mirror_coordinate`** |
| (3), (4) | the Euclidean metric in `σ`; near `σ = 0` it is flat polar | **`mirror_coordinate`** |
| (5), (6) | the metric in `v_±`; its eigenvalues `λ_±` | — |
| (7)–(9) | the Kerr–Newman–AdS frame, `ρ²`, `Ξ`, the potential | — |
| (10) | `A_BH = 4π(r₊² + a²)/Ξ` | `RH.FabricEntropy.cardy_eq_area` (Kerr) |
| (11)–(13) | the Euclidean frame | — |
| (14)–(16) | `r → r̂₊ + α²σ²`; the near-horizon metric | `mirror_coordinate` (Schwarzschild case) |
| (17)–(20) | the identifications; `β = 2(r₊² + a²)/Δ′(r₊)`, `Ω = aΞ/(r₊² + a²)` | **`mirror_period`**; `RH.KerrComplexTime` |
| (21)–(24) | Eddington–Finkelstein coordinates | — |
| (25) | the mirror `(t, σ, θ, φ) ↦ (t, −σ, π − θ, π + φ)` | **`mirror_coordinate`**; `RH.OddDirichlet.odd_fixed` |
| (26)–(28) | Kruskal coordinates; the volume form | — |
| (29)–(35) | geodesics | — |
| (36)–(40) | the reduced action and its equations | — |
| (41), (42) | `x = m(2χ + sinh 2χ)`; the metric in `χ` | — |
| (43) | the static ansatz | — |
| (44) | `r′² = 1 − 2m/r + q_e²/r² − Λr²` | **`mirror_radial`** |

## Proved, cited, identified

- **Proved:** the 14 theorems of `RH.TurokRecent`.
- **Cited:** every equation above.
- **Identified, not proved:** that the ghost parity `κ` of eq. 8 is the sheet swap of `RH.SheetSwap`; that the mirror
  `σ ↦ −σ` is the same swap; that Kasner's exclusion and Hartnoll–Yang's Dirichlet walls are one boundary condition
  (finding 3 says they are not the same statement).

## Not read

- The papers' prose beyond what the equations needed, and their figures.
- Earlier Turok papers of 2021–2023 (2110.06258, 2201.07279, 2208.10396, 2210.01142, 2302.00344) and the companion
  1803.08930: only through the thesis's `_READ.md` files, which are side readings, not the papers.
- Boyle–Mygdalas (2601.07769) and Boyle–Deng (2511.11548): Turok is not an author; not read here.
