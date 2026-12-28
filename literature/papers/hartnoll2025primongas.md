# hartnoll2025primongas — "The Conformal Primon Gas at the End of Time" (Hartnoll, Yang, 2025)

arXiv:2502.02661 (v2, 7 Jun 2025), JHEP 07 (2025) 281. **The PDF is not on disk** (searched 2026-12-28: `find . -iname '*.pdf'` and
`*2502*02661*` over the whole tree). Nothing was fetched from the web for this note.

**Where its content was read from.**
- `intake/raw/thesis_other/Refs/notes/hartnoll2025.md` (980 lines): an automatic text conversion of the paper. It carries the paper's own
  prose for every section (§§1–7, pp. 1–31) and the reference list, but **every displayed equation is replaced by "picture omitted"**; only
  inline symbols survive. Read whole for this note.
- `intake/raw/thesis_other/Refs/notes/hartnoll2025_READ.md` (99 lines): an equation-complete reading made from the PDF on 2026-05-31 by an
  earlier session. It writes out eqs. (1)–(24) and (78)–(122); it summarises §4 and §5 (eqs. (25)–(77)) from the introduction and §3 rather
  than writing their equations. Read whole.
- `intake/raw/plans_2026-12-18/turok_cm_hartnoll_mp/HARTNOLL_READING.md` (built from the reading above) and
  `intake/raw/plans_2026-12-22/hartnoll_adelic/MISSING.md`, `L_FUNCTION.md` (which quote eqs. 12, 45–51, 88–91, 111, 117–122).

So the paper was **not read from its own typeset text**. Its prose was read from a conversion; its displayed equations are known only
through the 2026-05-31 reading, and those of §§4–5 only as that reading and the prose describe them. Equation forms below are given at
that strength.

## Read in full against the tree, 2026-12-28

Every Lean name below was opened and its statement read on 2026-12-28.

### (a) What the paper does, in its own terms

**§2 (pp. 5–7).** BKL near a spacelike singularity, at each spatial point separately: Iwasawa metric (1), the constraint with
infinite-step walls (2), a Milne-type change of variables (3) giving `π_τ² = y²(π_x² + π_y²)` on `0 ≤ x ≤ ½`, `x² + y² ≥ 1`, half the
modular domain (4). WDW: `−y²(∂_x² + ∂_y²)Ψ_k = (¼ + ε_k²)Ψ_k`, Dirichlet on the three walls (5), `Ψ = Σ α_kΨ_ke^{−τ/2}e^{iε_kτ}` (6).
Separation gives the Maaß form `Σ c_n √y K_{iε}(2πny) sin(2πnx)` (7); oddness (8) and automorphy (9) make the Dirichlet problem the
odd automorphic forms of `SL(2, ℤ)`. Hecke relations (10)–(11); assuming Ramanujan, `c_p = 2cos θ_p` (12), `c_{p^n} = sin((n + 1)θ_p)/sin θ_p`
(13). Footnote 1: BKL decoupling within inhomogeneous evolution "is yet to be established".

**§3 (pp. 8–10).** `L_k(s) = Σ c_n n^{−s} = ∏_p (1 − c_p p^{−s} + p^{−2s})⁻¹`, `Re s > 1` (14)–(15); chirality `L_{k±} = ∏(1 − e^{±iθ_p}p^{−s})⁻¹`
(16); `ξ_k(s) = ½π^{−s}Γ((s + 1 + iε)/2)Γ((s + 1 − iε)/2)L_k(s)` (17) with `ξ_k(s) = −ξ_k(1 − s)` (18) (cited from [42, 43]); zeros
"believed" on `½ + it` (19); Hadamard product (20); Mellin over `ρ` in `x + iy = ρe^{iθ}` (21)–(24), with `Ψ(1/ρ, π − θ) = Ψ(ρ, θ)` giving (18).

**§4 (pp. 10–17).** The `SL(2, ℝ)` generators and Casimir (25)–(28), conformal weight `Δ = ½ + iε`, a principal series (29); `T` and `S`
invariance as algebraic conditions (30)–(32); `T_p` from the generators (33)–(35). A CQM in the noncompact picture (36)–(37); `S` and `T`
on the wavefunction (38), oddness (39)–(41); the boundary wavefunction vanishes at every rational. Dilatation eigenstates (43)–(44);
the dilatation-basis wavefunction `φ(t)` (45) with reflection (46); with `ψ` periodic and odd (47), `φ` is built from `L̃(s) = Σ a_n n^{−iε}n^{−s}`
(48)–(50), reflection forces (51), and by uniqueness of the form at given `ε` `a_n = c_n n^{iε}` (52), so `φ(t) ∝ ξ(½ + it)` (53) vanishes exactly
at the zeros (54). Boundary-state reading (55)–(58); `L(s)` on the real axis as an overlap with polylogarithmic states (59)–(62).

**§5 (pp. 17–20).** An approximate functional equation, argued heuristically and checked numerically (63)–(69) (zeros below `t = 100` from
fifteen coefficients, to three figures); its inverse, the Fourier coefficients from the critical-line `L` (70)–(77).

**§6 (pp. 20–28).** The local factor as a trace over charged bosons, `L^{(p)} = Tr e^{−sH^{(p)} + iθ_pQ^{(p)}}`, `ω_p = log p` (78)–(80); path
integral (81)–(87). Kesten–McKay over the forms at fixed `p`, "known (and proven)" (88); the averaged logarithm
`⟨log L_k(s)⟩ = Σ_p ((p − 1)/2) log(1 − p^{−(2s+1)})` (89)–(91), a fermionic Witten index (92)–(95); the large-prime divergence
`≈ ½ log(s − ½)` (96); the angular measure `ν_p(θ) = (2/π)p(1 + p) sin²θ/(1 + p² − 2p cos 2θ)` (97)–(98). Charged fermions, `W_k = 1/L_k`
(99)–(100), averaged (101)–(102), energy and Hagedorn growth (103)–(104), a `2 + 1`-dimensional action (105)–(106). The explicit formula
(107)–(110), the averages `∫ 2cos(nθ)ν_p = 0` (odd `n`), `(1 − p)/p^{n/2}` (even `n`) (111), and the averaged sum rule
`lim_{x→∞}⟨Σ_n x^{it_n}⟩ = ½` (112)–(114).

**§7 (pp. 28–31).** The adelic reading: `p`-adic norms (115), `∏_ν|x|_ν = 1` (116), local characters
`χ_∞ = sgn(x)|x|^{s+iε}`, `χ_p = |x|_p^s e^{iθ_p ord_p(x)}` (117) — "We do not understand at this point how the expressions in (117) should be
combined into a 'global' adelic character" — local Γ factors (118)–(119), `Γ_p = (1 − e^{−iθ_p}p^{s−1})/(1 − e^{iθ_p}p^{−s})`, and (18) as
`∏_ν Γ_ν Γ̄_ν = 1` (120). The Lewis–Zagier period function and its three-term relation (121)–(122). Superposing levels; tensoring the
points into a many-body CQM; "Einstein's equation emerges as a renormalisation group flow away from the CQM" (§7.3). Superspace
holography and CFT₂ (§7.4).

**Proved, quoted, conjectured.** Derived: the CQM reading (§4), (53)–(54), (59), (78), (91) given (88), (107)–(110), (118)–(120) as a
rewriting. Quoted: (18), (10)–(11), (88), the period-function theorem. Assumed: Ramanujan (12); GRH (19); uniqueness of the form at a given
`ε` (before (52)). Heuristic: §5.1 ("Our discussion will be heuristic"), (96), (114), §7.3. Numerical: Figs. 4–6.

### (b) Overlap table

| Paper (eq., page) | The paper, in its symbols | The library: Lean name, `file:line`, statement as read | Relation | The difference |
|---|---|---|---|---|
| (1)–(4), pp. 5–6 | the BKL walls (2) and the reduction to `π_τ² = y²(π_x² + π_y²)` on the half modular domain (4) | `RH.GravityLaw.BianchiNine.table_of_bianchiNine`, `Vendor/Whole/Dec24/GravityLaw/BianchiNine.lean:52`: the wall potential tends to `0` inside `bigTable` and to `+∞` beyond each wall; the walls' reflections generate `W` with fundamental domain `tile`; `RH.GravityLaw.DeWittWave.polar_form_hypLap`, `Vendor/Whole/Dec24/GravityLaw/DeWittWave/Polar.lean:229`: `wdwOp F (betaVec s x y) = −½ s⁻² (∂_s(s² ∂_s F) + hypLap F)` | ours is a special case of theirs | derived from the vacuum equations for homogeneous Bianchi IX; the paper's claim is at every point of an inhomogeneous solution, which its footnote 1 calls unestablished |
| §1, §2.1 (text) | a conservative chaotic billiard | `RH.GravityLaw.GaussErgodic.billiard_ergodic`, `Vendor/Whole/Dec24/GravityLaw/GaussErgodic.lean:69`: a.e. unique paths, the flow ergodic for Liouville measure of mass `π²/3`, its return map conjugate to the two-sided BKL map, which is ergodic | same object, different statement | the paper asserts chaos; the Lean proves ergodicity and the BKL return map |
| (5)–(6), p. 6 | `−y²ΔΨ = (¼ + ε²)Ψ`; `e^{−τ/2}e^{iετ}` | `RH.SelbergHalf.lap`, `Vendor/Whole/Dec18/TurokCmHartnollMp/SelbergHalf.lean:46`; `sheet_decay` (`:160`); `selberg_iff` (`:82`); `casimir_eq_lap` (`:231`) | the paper's statement is a special case of ours | `D = 2`, `s = ½ + iε`; the Lean holds on every `ℍ^D` |
| (5) with Dirichlet, (29), pp. 6, 11 | discrete real `ε_k`, weight `Δ = ½ + iε` (taken as given) | `RH.BilliardBound.wave_on_half_line`, `Vendor/Whole/Dec21/BilliardBound/WaveDoor.lean:108`: a `C²` wave with `Walls ψ`, finite energy, nonzero, `hypLap ψ = lap 2 s · ψ` on the table, has `s.re = ½ ∧ s.im ≠ 0 ∧ 4π² − ¼ ≤ s.im²`; `exists_wave` (`Existence.lean:274`); `RH.GravityLaw.WeylLaw.table_weyl_law` (`WeylLaw/OnTable.lean:33`): a Hilbert basis of such waves with Weyl's count | same statement | proved in the Lean (energy `≥ 4π²` on the narrow table, `energy_bound`, `EnergyBound.lean:86`), with existence and completeness; the paper assumes it |
| (7), p. 7 | `Ψ = Σ c_n √y K_{iε}(2πny) sin(2πnx)` | `RH.BilliardBound.HeckeWave.coeff_numbers`, `Vendor/Whole/Dec22/HartnollAdelic/WaveCoeff.lean:340`: `∃ C, coeffLine ψ n y = C n · prof (s − ½) (freq n) y` and `λ_p C_n = √p (C_{np} + [p ∣ n] C_{n/p})`; `coef_whittaker` (`Whittaker.lean:371`); `coeff_eq_prof` (`WaveL.lean:121`) | same statement | the Lean derives the Bessel expansion for every odd Hecke wave from its properties (Whittaker's equation, decay, the Wronskian) |
| (8)–(9), p. 7 | odd and automorphic iff Dirichlet on the three walls | `RH.HartnollTurok.odd_automorphic_walls`, `HartnollTurok.lean:263`: `Ψ(z + 1) = Ψ z`, `Ψ(−1/z) = Ψ z`, `Ψ(−z̄) = −Ψ z` imply `Ψ = 0` on `Re z = 0`, `Re z = ½`, `‖z‖ = 1`; `RH.BilliardBound.HeckeWave.walls` (`WaveCoeff.lean:238`) | same statement | the direction odd-and-automorphic ⇒ Dirichlet; the converse (every Dirichlet solution extends) is not stated by name |
| (10)–(13), pp. 7–8 | Hecke relations; `c_p = 2cos θ_p`; `c_{p^n} = sin((n + 1)θ_p)/sin θ_p` | `RH.BilliardBound.HeckeRec`, `Vendor/Whole/Dec22/HartnollAdelic/WaveEuler.lean:33`: `b 1 = 1 ∧ b p · b n = b(pn) + [p ∣ n] b(n/p)`; `RH.BilliardBound.HeckeWave.lambda` (`WaveLambda.lean:131`) gives `HeckeRec b` with `b p = λ_p/√p` for every odd Hecke wave; `RH.BerryPhase.heckeTower_eq_su2Char`, `Vendor/Whole/Dec22/HartnollAdelic/OneCharacter.lean:28`, with `su2Char k θ = Σ_j cos((k − 2j)θ)` (`BoostRotation.lean:258`) | same statement | (13) is `su2Char`; the Lean adds that it is the SU(2) character and the 2D Yang–Mills weight (`one_character`) |
| (12), p. 8 | Ramanujan, `θ_p` real (assumed) | `RH.BilliardBound.HeckeWave.lam_real` (`WaveCoeff.lean:309`): `λ_p` real; `lam_le` (`:295`): `‖λ_p‖ ≤ p + 1`; `HeckeWave.rankin_average` (`RankinAverage.lean:237`): Ramanujan on average; `RH.ChemicalPotential.ramanujan_iff_imaginary` (`ChargedGas.lean:209`) | same object, different statement | the bound itself is open (a named open input of Root I); the Lean proves reality, the trivial bound and the average |
| (14)–(15), p. 8 | `L_k = Σ c_n n^{−s} = ∏_p(1 − c_p p^{−s} + p^{−2s})⁻¹`, `Re s > 1` | `RH.GravityLaw.WaveRamanujan.wave_L_inputs`, `Vendor/Whole/Dec24/GravityLaw/WaveRamanujan/Zeros.lean:89`: for every `HeckeWave`, `HasProd (1 − b p · p^{−w} + p^{−2w})⁻¹ (Σ b n · n^{−w})` for `Re w > 1`, `Λ` entire with `Λ(w) = −Λ(2 − w)`, and `Λ = Γ·L` on `Re w > 3/2` | same statement | the Lean's convergence on `Re w > 1` comes from Rankin–Selberg, with no Ramanujan assumed |
| (16), p. 8 | chirality factorisation; `L_{k+} = L_{k−}*` for real `s` | `RH.Glue.satake`, `Glue.lean:137` (factorisation when `a² < 4q`); `RH.SelbergHalf.chirality_swap`, `SelbergHalf.lean:203`: for real `θ` and `Re s = ½`, `conj(1 − e^{iθ}p^{−s}) = 1 − e^{−iθ}p^{s−1}` | same object, different statement | the paper's conjugation is on the real axis; the Lean's on the critical line, where it swaps chirality and `s ↔ 1 − s` |
| (17)–(18), p. 9 | `ξ_k(s) = ½π^{−s}Γ((s + 1 ± iε)/2)L_k(s)`, `ξ_k(s) = −ξ_k(1 − s)` (cited) | `RH.BilliardBound.HeckeWave.lambda`, `WaveLambda.lean:131`: `Λ = mellin (gx ψ)` entire, and for `Re w > 9/2` equal to `4πi C₁ (2π)^{−(w+½)} M(w + ½) L(w − ½)`, `M(z) = 2^{z−1}Γ((z + ν)/2)Γ((z − ν)/2)`, `ν = s − ½`; `HeckeWave.fe` (`:289`): `Λ(w) = −Λ(2 − w)` | same statement | in the paper's variable `s_HY = w − ½` the Γ pair is theirs and `Λ(w) = −Λ(2 − w)` is (18); proved in the Lean for every odd Hecke wave |
| after (18); §6.2, p. 23 | `ξ_k(½) = 0`: odd `L`-functions vanish at the centre | `RH.BilliardBound.HeckeWave.lambda_one`, `WaveLambda.lean:293`: `mellin (gx ψ) 1 = 0` | same statement | — |
| (19)–(20), p. 9 | zeros "believed" on `Re s = ½` | `RH.GravityLaw.WaveRamanujan.zeros_in_strip`, `WaveRamanujan/ZeroFree.lean:177`: every zero of `Λ` has `½ ≤ Re w ≤ 3/2`; `RH.GravityLaw.Root.waveEdge`, `Vendor/Whole/Dec25/WaveEdge/Edge.lean:23`: no zero on `Re w = 3/2` (`WaveEdge`, `Root/OpenInputs.lean:33`) | same object, different statement | the closed strip and its edges are proved; the line itself is an open input of Root I (`zeros_on_line_of_edge`, `ZeroFree.lean:183`, reduces it to the open strip) |
| (21)–(24), p. 9 | Mellin over the radius `ρ`; `Ψ(1/ρ, π − θ) = Ψ(ρ, θ)` gives (18) | `RH.BilliardBound.gx_S`, `Vendor/Whole/Dec22/HartnollAdelic/WaveMellin.lean:113`: `gx ψ y = −(y²)⁻¹ gx ψ (y⁻¹)`; `mellin_gx_fe` (`WaveLambda.lean:107`) | same object, different statement | the Lean transforms `∂_xψ` along the axis `x = 0`, where the odd wave itself vanishes; the paper transforms `Ψ` along each ray. Both get the reflection from `S` |
| (30), (38)–(41), pp. 11–13 | `S`-invariance of the odd boundary wavefunction; it vanishes at every rational | `RH.HartnollTurok.odd_inversion`, `HartnollTurok.lean:295`: `w 1 = 1 → (∀ x > 0, ψ x = −(w x · ψ(1/x))) → ψ 1 = 0` | same object, different statement | the Lean draws the zero at `x = 1` only |
| (33)–(35), p. 12 | `T_p` from the generators, acting on automorphic states | `RH.BilliardBound.heckeOp`, `Vendor/Whole/Dec21/BilliardBound/Hecke.lean:91`; `heckeOp_symm` (`HeckeSymm.lean:115`): `T_p` symmetric on odd functions in `L²` of the table | same object, different statement | the Lean's operator is the coset sum; its symmetry gives real `λ_p` |
| before (52), p. 14 | "There is a unique automorphic form at a given energy level `ε`" (assumed) | `RH.GravityLaw.WaveRamanujan.multiplicityOne`, `WaveRamanujan/MultOneFull.lean:107`: two odd Hecke waves with the same `λ_p` at every prime have `s₂ = s₁` or `s₂ = 1 − s₁` | same object, different statement | the Lean's is multiplicity one in the Hecke eigenvalues; the paper's is in the Laplace eigenvalue, which the Lean does not state |
| (78)–(80), p. 21 | `L^{(p)} = Σ_{m,n} e^{−s(m+n) log p + iθ_p(m−n)} = Tr e^{−sH + iθQ}` | `RH.FabricEntropy.gas`, `Vendor/Whole/Dec14/FabricEntropy/FabricEntropy.lean:425`: `gas α β ρ (m, n) = α^m β^n ρ^{m+n}` (docstring cites their eq. (78)); `gas_matter` (`:454`): `‖ρ‖ < 1/√q → HasSum (gas (√q e^{iθ}) (√q e^{−iθ}) ρ) (1/(1 − 2√q cos θ ρ + qρ²))` | the paper's statement is a special case of ours | `q = p`, `ρ = p^{−s−½}`: the terms are `e^{iθ_p(m−n)}p^{−s(m+n)}`, convergent for `Re s > 0` |
| (88), p. 22 | Kesten–McKay `(1 + p)√(4 − x²)/(2π[(√p + 1/√p)² − x²])`, "known (and proven)" over the forms | `RH.HeckeAngleLaw.plancherel_eq_kestenMcKay`, `Vendor/Whole/Dec14/HeckeAngleLaw/HeckeAngleLaw.lean:413`; `plancherel_two_eq_hartnollYang` (`:430`): at `q = 2`, `3√(4 − x²)/(2π(9/2 − x²))` | same object, different statement | density, mass and moments are proved; the equidistribution over the forms (Sarnak, Serre) is cited in the Lean, not proved |
| (89)–(91), p. 22 | `⟨log L_k(s)⟩ = Σ_p ((p − 1)/2) log(1 − p^{−(2s+1)})` | `RH.PrimonAverage.primonAverage_inside`, `Vendor/Whole/Dec14/PrimonAverage/PrimonAverage.lean:169`: `1 < q → qρ² < 1 → ∫ log(1 − 2√q cos θ ρ + qρ²) plancherel q θ = −((q − 1)/2) log(1 − ρ²)` | same statement | per prime, `q = p`, `ρ² = p^{−(2s+1)}`, valid for `s > 0`; the Lean also has the other side (`primonAverage_outside`, `:290`) and the kink at `s = 0` (`kink_third`, `:705`) |
| (97), p. 24 | `ν_p(θ) = (2/π)p(1 + p) sin²θ/(1 + p² − 2p cos 2θ)` | `RH.HeckeAngleLaw.plancherel_apply`, `HeckeAngleLaw.lean:75`: `μ_q(θ) = (2/π) sin²θ (1 + 1/q)/(1 − (2/q) cos 2θ + 1/q²)` | same statement | multiply through by `q²` |
| (111), p. 27 | `∫ 2cos(nθ)ν_p = 0` (odd `n`), `(1 − p)/p^{n/2}` (even `n`) | `RH.HeckeAngleLaw.plancherel_cos_odd` (`:501`); `plancherel_cos_even` (`:513`): `∫ cos((2m + 2)θ) plancherel q θ = −(q − 1)/(2q^{m+1})` | same statement | twice the Lean's even value is the paper's |
| (116), p. 28 | `∏_ν |x|_ν = 1` | Mathlib `NumberField.prod_abs_eq_one`, `.lake/packages/mathlib/Mathlib/NumberTheory/NumberField/ProductFormula.lean:97` | the paper's statement is a special case of ours | for every number field; the paper's at `ℚ` |
| (117), p. 28 | the local characters; "We do not understand … combined into a 'global' adelic character" | `RH.Glue.gl1_glue`, `Glue.lean:59`: `p^{s+iε}(p^{−s}e^{iθ}) = 1 ↔ e^{iθ} = p^{−iε}`, and then `cos θ = cos(ε log p)`; `RH.BilliardBound.HeckeWave.no_eisenstein`, `WaveNoGlue.lean:90`: `∀ t, ¬∀ p, λ_p/√p = 2cos(t log p)`; `HeckeWave.no_global_character` (`:251`); `HeckeWave.no_hecke_character`, `HeckeDirichlet.lean:519`: no finite-order idèle-class character of `ℚ`, twisted by `|·|^{it}`, matches `λ_p/√p` at every unramified place | the library answers the paper's open question | for every odd Hecke wave no `GL₁` global character combines (117); the object that glues the places is the wave's own Euler product |
| (118)–(119), p. 29 | `Γ_p = (1 − e^{−iθ_p}p^{s−1})/(1 − e^{iθ_p}p^{−s})`; `Γ_∞` | `RH.SelbergHalf.gammaP_phase`, `SelbergHalf.lean:223`: `Re s = ½ → ‖Γ_p(s)‖ = 1` (real `θ`); `RH.Glue.hy_infinity`, `Glue.lean:241`: `Re s = ½ → ‖Γ_ℝ(1 + iε)(s)/Γ_ℝ(1 − iε)(1 − s)‖ = 1`; `RH.Glue.wave_infinity` (`WaveGlue.lean:33`), `wave_adelic` (`:71`) | same object, different statement | each place is a pure phase on the critical line; at a finite place this needs real `θ_p`, i.e. Ramanujan there (`wave_adelic`'s hypothesis `λ_p² < 4p`) |
| (120), p. 29 | `∏_ν Γ_νΓ̄_ν = 1`, equivalent to (18) | `RH.GlueAll.glue_all`, `Vendor/Whole/Dec18/TurokCmHartnollMp/GlueAll.lean:138`: on `Re s = ½` every partial product `Γ_∞∏_{p≤N}Γ_p` is a phase and a subsequential limit exists and is a phase; for `Re s > 1` the Euler product converges and conjugation swaps the chiralities at every place | same object, different statement | the paper's product is formal; the Lean states what holds for partial products, and the functional equation itself is `HeckeWave.fe` |
| (121)–(122), p. 29 | the period function and its three-term relation (Lewis–Zagier) | `RH.BilliardBound.mayer`, `Vendor/Whole/Dec22/HartnollAdelic/GaussMeasure.lean:38`: `(L_s f)(z) = Σ_{n≥1}(z + n)^{−2s} f(1/(z + n))`; `mayer_const_zero` (`:42`): `(L_s 1)(0) = ζ(2s)`; `mayer_one_gauss` (`:59`) | same object, different statement | the Lean has Mayer's transfer operator, whose `±1` eigenfunctions are the period functions; the three-term relation is not in Lean |
| §7.3, p. 30 | points decouple near the singularity; a many-body CQM; Einstein's equation as an RG flow away from it | `RH.GravityLaw.Gowdy.points_decouple`, `Vendor/Whole/Dec24/GravityLaw/Gowdy.lean:49`; `RH.GravityLaw.Root.flow_decouples`, `Root/LatticeFlow.lean:242`: the lattice evolution approaches the free flow at late times | same object, different statement | Gowdy symmetry and a lattice of points, not the paper's many-body CQM; no RG statement |

### (c) Where the library answers the paper, and where the paper has what the library lacks

**The library answers or extends:**
- *Eq. (117), the open question.* For every odd Hecke wave on the table, no global `GL₁` character combines the local characters: they
  would force `c_p = 2cos(ε log p)`, the Eisenstein values, and then `Λ` would inherit `ζ`'s pole, while `Λ` is entire
  (`gl1_glue`, `no_eisenstein`, `no_global_character`); in adelic form, no finite-order idèle-class character of `ℚ` twisted by `|·|^{it}`
  does (`no_hecke_character`). The glue is `GL₂`: the wave and its Euler product.
- *What the paper cites or assumes, proved.* Re s = ½ for every finite-energy Dirichlet wave (`wave_on_half_line`), existence, a complete
  basis and Weyl's law; the Bessel expansion and the Hecke relations from the wave's properties; the Euler product on `Re w > 1` without
  Ramanujan; `Λ` entire with (18) and the central zero; the zeros confined to the closed strip with no zero on its edge; multiplicity one in
  the Hecke eigenvalues; `λ_p` real with `|λ_p| ≤ p + 1` and Ramanujan on average. All of it, from Kasner and the bounce to these
  `L`-functions and a unitary evolution, is one conjunction, `RH.GravityLaw.Root.RootI` (`Vendor/Whole/Dec24/GravityLaw/Root/Path.lean:70`,
  45 clauses, "none with an open input").
- *The averaged gas past its range.* (91) holds per prime for `s > 0`; the Lean gives the closed form on the far side and the kink at the
  Ramanujan radius, which in these variables is `s = 0`, not the paper's `s = ½` divergence (that one comes from the sum over primes).
- *§7.3, many points.* Decoupling at late times is proved for Gowdy and for a lattice of points (`points_decouple`, `flow_decouples`).

**The paper has, the library lacks:** the CQM of §4 (the dilatation basis, `φ(t) ∝ ξ(½ + it)`, the boundary state, the polylogarithmic
overlaps) — `L_FUNCTION.md` already notes that the paper's boundary `L̃` and the Lean's bulk `L` are not shown to agree; the approximate
functional equation and its inverse (§5); the path integral (81)–(87); the explicit formula and the averaged sum rule (107)–(114); the
fermionic and Hagedorn statements (99)–(106); the `½ log(s − ½)` divergence (96); the three-term relation (122); Ramanujan for the waves
and the zeros on the line (both open inputs of Root I); BKL decoupling for inhomogeneous solutions at every point.

### (d) What is going on

The paper reads one object three ways: a Wheeler–DeWitt wave on Hartnoll–Yang's table, a state of a conformal quantum mechanics on its
boundary, and a primon gas whose chemical potentials are the Satake angles. The library has formalised the first and the third, and the
bridge between them, almost completely, and from first principles rather than by citation: Root I derives the table from Einstein's
equations for Bianchi IX, proves that every finite-energy wave on it sits on the critical line (because the table is narrow, energy
`≥ 4π²`), and builds for every odd Hecke wave the very `L`-function the paper quotes, entire, odd under `s ↔ 1 − s`, vanishing at the
centre, with its Euler product. At one prime the paper's gas is the Lean's two-oscillator gas, and the paper's average over the forms is
the Lean's Plancherel average of the horizon factor. The one question the paper leaves open, a global character for its local ones, the
library settles in the negative: the Lean shows the only `GL₁` candidates are the Eisenstein values, which the Dirichlet walls exclude,
so the global object is the wave's own `GL₂` Euler product. What is missing is the paper's middle, the conformal quantum mechanics
(dilatation basis, approximate functional equation, explicit formula), and the two deep inputs it assumes, Ramanujan for the waves and
the zeros on the line, which remain the named open inputs of Root I.

### Earlier claims that the Lean does not support as written

- `HARTNOLL_READING.md` (2026-12-19), "No character glues a cusp form (`gl1_glue`)": `gl1_glue` proves only the reduction at one prime
  (a glue forces `e^{iθ_p} = p^{−iε}`, so `c_p = 2cos(ε log p)`). That no cusp form has those coefficients was proved on 2026-12-22,
  by `HeckeWave.no_eisenstein` (`Λ` entire against `ζ`'s pole). The claim stands now, by that later theorem.
- `scripts/hartnollview.py`, §"The primon gas": "Hartnoll and Yang add the waves up along the axis `iy` against the tones `y^{s−1}`". That
  is the tree's construction (`Λ = mellin (gx ψ)`, `∂_xψ` on `x = 0`, where the odd wave vanishes); the paper's (21)–(24) Mellin-transforms
  `Ψ` along rays `θ` fixed, and its §4 transforms the boundary wavefunction. The two give the same completed `L` (`HeckeWave.lambda`), but the
  sentence attributes the tree's route to the paper.
- `PrimonAverage.lean` header ("Hartnoll–Yang's one-prime charged-fermion Witten index `1 − 2r cos θ + r²` (their eqs. (99)–(100))", "(91) for
  one prime (`ρ² = p^{−(2s+1)}`)") and `HeckeAngleLaw.lean` ("Hartnoll–Yang's `3√(4 − x²)/(2π(9/2 − x²))`"): checked against the equation forms
  of `hartnoll2025_READ.md`; they hold.
