Turok, Boyle, *A Minimal Explanation of the Primordial Cosmological Perturbations*, arXiv:2302.00344 (v1, 1 Feb 2023); text read: `intake/raw/thesis_other/notes/Turok Correspondance/turok papers/2023_turok_boyle_minimal_explanation_primordial_perturbations_2302.00344.txt` (418 lines, whole).

## Read in full against the tree, 2026-12-28

**The text copy.** Equations (1)–(17) survive; (2)–(5), (10)–(13) and (17) are broken across lines and legible. No
figures. In (1) the coefficients read `a = 7/(90(4π)²)`, `c = −1/(15(4π)²)`, `ξ = 16/(135(4π)²)` for one dimension-zero
field.

### (a) What the paper does

**Setting.** The CPT-symmetric, radiation-dominated universe of the earlier papers, continued through a purely conformal
singularity `g = Ω²ĝ` (the Newman–Tod class `ds² = η²(−dη² + h_ij dxⁱdxʲ)`, `h_ij = h⁰_ij + h²_ijη² + …`), with
`T: η → −η` an isometry. Kasner/BKL singularities are excluded as non-stationary points of the action (proposed). The
Standard Model with `N₀ = 36` dimension-zero scalars (2110.06258), the Higgs not fundamental.

**Derived.**
- (1) the Weyl anomaly of one dimension-zero field; the effective action (2) `Γ^ϕ = −½a∫ϕΔ₄ϕ + ΔΓ^ϕ`,
  `ΔΓ^ϕ = ∫[a(E − (2/3)□R) + cC² + dT_β^SM]ϕ/2`; the trace (3) `T^{ϕλ}_λ = 2aΔ₄ϕ = a(E − (2/3)□R) + cC² + dT_β^SM`;
  the global anomaly cancels for `d = −1/N₀ = −1/36`.
- (4) the high-temperature Standard Model trace (cited, Ref. [26] eq. 5.1),
  `T_β^SM = [(125/108)α_Y² − (95/72)α₂² − (49/6)α₃²]T⁴ ≡ c_β^SM T⁴`.
- (5) the fluid action with the coupling, `S = −∫√−g ρ(1 + c_χχ)`, `c_χ = (15/π²)(c_β^SM/N_eff)`,
  `χ = N₀⁻¹Σϕ_j`; `N_eff = 108` for three generations with `ν_R`, less `7/4` for the stable `ν_R`.
- (6) `⟨δϕ_iδϕ_j⟩ = δ_ij/(4ak³)` (scale invariant); only `χ` couples, so the perturbations are adiabatic.
- (7) the perturbed Friedmann equation `(∂_ηa)² ≈ (8πG/3)ρa⁴(1 + c_χδχ)`, so `a(η, x) ≈ c_rη(1 + ½c_χδχ)`: a conformal
  perturbation; (8) in proper time `ds² ≈ (1 + 2σ)(−dt² + a²dx²)`, `σ = ½c_χδχ`.
- (9)–(10) comoving gauge: `R ≈ σ − 2(σ − H⁻¹∂_tσ)/(3(1 + w)) ≈ ½σ = ¼c_χδχ` for `w = 1/3`; (11) the Newtonian-gauge
  form, `R ≈ −5Φ/3` in the matter era.
- (12) `⟨|R_k|²⟩ = c_χ²/(64k³aN₀)`; (13) `P_R = (32·5³/(7(2π)⁴))(c_β^SM/N_eff)²`, `N_eff = 106¼`.
- (14)–(15) the tilt: with `T_λ^λ = ¼F²β_α/α`, `β_α = −(11 − (2/3)n_f)α²/2π`, and `⟨F²⟩_T` read off the factorised
  high-`T` anomaly, `n_s − 1 = d ln P_R/d ln k = 2β_α/α ≈ −7α₃/π` (`n_f = 6`).

**Assumed (stated by the authors).** That the Planck-scale expressions hold on comoving Planck-length scales at the Planck
time, and that `n_s` is a constant scaling dimension of `R`, so it can be extrapolated over 30 decades.

**Compared with data.** With `α_Y = 0.0181`, `α₂ = 0.0203`, `α₃ = 0.0189` at the Planck scale, `c_β = −0.0031`
(95% SU(3)); (16) `n_s ≈ 1 − 7α₃(M_P)/π = 0.958` against Planck's `0.9587 ± 0.0056`; (17) with
`(k_*/k_P)^{n_s−1} = 14.8 ± 5.1`, `A = 12.9 ± 4.5 × 10⁻¹⁰` against `21 ± 0.3 × 10⁻¹⁰` (under 2σ). No free parameters.
**Open:** constancy of `n_s`, higher orders in the couplings, global instanton structure and boundary effects at the bang,
the late-time dimension-zero dynamics and Higgs condensation.

### (b) The overlap table

| Paper | What it says | The library: name, `file:line`, statement | Relation | Difference |
|---|---|---|---|---|
| §I, the conformal singularity and `T: η → −η` | `a ∝ η` at the bang, the extension has a time-reversal isometry | `RH.GravityLaw.Friedmann.exists_two_sheeted`, `Vendor/Whole/Dec24/GravityLaw/Friedmann/Solutions.lean:107` (an odd `C²` radiation solution with `a 0 = 0`, `deriv a 0 = √(8πGρ₀/3)`); `pullback_reversal_of_odd`, `…/Friedmann/Swaps.lean:81`: "`pullback reversal (flrw a K) = flrw a K`" | ours is a special case of theirs | the Lean is homogeneous FRW; the paper's class allows an arbitrary spatial metric `h⁰_ij(x)` |
| §I, Kasner/BKL excluded | generic singularities are not stationary points and cancel | `RH.TurokRecent.kasner_not_free`, `Vendor/Whole/Dec18/TurokCmHartnollMp/TurokRecent.lean:116`: "`(hp : p₁ + p₂ + p₃ = 1) : (∀ t : ℝ, 0 < t → ∀ p : ℝ, p / t * t ^ (p₁ + p₂ + p₃) = p) ∧ (p₁ ≠ 0 ∨ p₂ ≠ 0 ∨ p₃ ≠ 0)`" | same object, different statement | the Lean shows Kasner violates Tzanavaris–Boyle–Turok's free-boundary condition `Kμ̄ → 0` (2606.18128), a later and sharper form of this paper's exclusion; `power_law_free` (`:99`) and `free_iff_w` (`:109`) give the radiation case |
| §II, `N₀ = 36` | 36 dimension-zero fields cancel the local anomalies and the vacuum energy iff three generations | `RH.HartnollTurok.btv_fixed_ray`, `Vendor/Whole/Dec18/TurokCmHartnollMp/HartnollTurok.lean:337`: "`… ↔ (nh = 4 * n1 ∧ n0' = 3 * n1 ∧ n0 = 0)`"; `btv_standard_model`, `:349` | same statement | the linear algebra of 2110.06258 (17); see `boyle2021dimensionzero.md` |
| (7), the background | `a ≈ c_rη` near the bang | `exists_two_sheeted` (`deriv a 0 = √(8 * Real.pi * G * ρ₀ / 3)`) | same statement | `c_r = √(8πGρa⁴/3)`; the perturbation `1 + ½c_χδχ` is not in the tree |
| (15), `7 = 11 − (2/3)·6` | the one-loop QCD coefficient sets the tilt | `YangMills.RicciFlow.transfer_ricci`, `intake/raw/ym_gap_wick_2026-12-14/YMGap/RicciFlow.lean:179`: "`|A.β N p (m + 1) - A.β N p m - 11 / (6 * Real.pi ^ 2) * ricci G * Real.log (A.S.block m).val| ≤ (A.levels.clock.params (m + 1)).drift`" (with `ricci G = casimir/4`, `:87`) | same object, different statement | the `11` is the gluon one-loop coefficient in both; the ym_gap flow is pure gauge (no quarks, no `−(2/3)n_f`) and runs a lattice coupling, not `α₃` at the Planck scale |
| (15), the `11` | — | `RH.Thesis.Framework.Brandt.p3b_is_beta0`, `Vendor/Nov01/RicciBrandt/BrandtMatrix167.lean:149`: "`(B167 ^ 3).trace - 27 + 4 = 11`"; `Framework.YMClosure.Theorem_YM3.YM_3_3_beta_0_decomp`, `Vendor/Whole/Nov17/ThesisFinalX15SelfEnergySynthesis/YMClosure/Theorem_YM3.lean:117`: "`beta_0 = 7 + 4`" | analogy only | integer identities about a level-167 matrix and a definition `beta_0 := 11`; no Lean connects them to a beta function |
| (1)–(5), (9)–(13), (16)–(17) | the anomaly coupling, `R = ¼c_χδχ`, `P_R`, `n_s = 0.958`, `A = 12.9 × 10⁻¹⁰` | none | — | `rg -i 'curvature perturbation|power spectrum|trace anomaly|N_eff'` over `Vendor Theorems Definitions`: the hits are identifiers such as `n_eff`, `tension_eff`; no physics |

### (c) Where each answers the other

**The library answers** nothing this paper leaves open. It holds the paper's classical premise, the odd radiation
background through `a = 0` with its isometry, and, through the later free-boundary paper, a theorem that Kasner
singularities fail Turok's condition.

**The paper has, the library lacks.** The whole mechanism: the dimension-zero effective action and its stress tensor, the
fluid coupling, the conformal perturbation of `a`, `R`, the amplitude and the tilt. The September notes' competing value
`n_s = 27/28` (`2_where_ours_fills_and_grows.md`, Q9) is not a match. It is a different number (0.9643 against 0.958), and
its Lean is `intake/raw/thesis_lean_framework/Framework/Cascade/SpectralIndex.lean`, which proves `28 - 1 = 27` and
`4 * 7 = 28` `by sage` and derives nothing.

### (d) What is going on

This paper builds the perturbations on top of the CPT background, and the tree has the background and not the building.
The classical premise (a conformal zero of `a`, odd continuation, a time-reversal isometry) is proved in the tree for
homogeneous FRW with radiation, `Λ` and curvature. The field content (36, 48, no Higgs) is the linear algebra of
`btv_fixed_ray`. The exclusion of BKL, which the paper asserts from the path integral, has a sharper Lean form in
`kasner_not_free`. That form is in tension with the tree's own reading of Hartnoll–Yang's billiard as the approach to the
singularity, a tension the tree's Hartnoll page already records. The physical content (the dimension-zero vacuum
`1/(4ak³)`, its coupling to the Standard Model trace anomaly, `R = ¼c_χδχ`, and a tilt set by the running of `α₃`) has
no Lean. The one shared number is the gluon coefficient 11. The tree has it as a real one-loop coefficient in Tom's ym_gap
flow (pure gauge), and separately as integer identities on the level-167 Brandt matrix. The second is not a beta function.
