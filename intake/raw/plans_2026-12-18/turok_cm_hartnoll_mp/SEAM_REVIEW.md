# Hartnoll and Turok: the existing work reviewed, the thesis and the papers read, and the two joined directly (2026-12-19)

Tom, 2026-12-19:
- "can you review in depth the hartnold ans turok work from the exisiting work, pull from the thesis final new physics
  and he also the publications and tie this toegther more tighherly";
- "okay lets ee if we can move away from 167 and a more generalized theory please";
- "did you read the papers".

## 1. What the review found

**Correction (same day, `OVERLAP.md`).** This section first said the two sides had never met in Lean. That is false
of the record. `RH.BerryKeating.Modular.dirichlet_on_axis` and `fricke_dictionary` (2026-11-02),
`RH.Plans.DedekindGaussian` (2026-11-08, De Clerck–Hartnoll–Yang §5.3), `RH.JitterbugStates.hartnoll_wall` and `turokJ`
(2026-11-18) and `RH.BrandtTower.odd_vanishes_at_fixed` (every prime level) were already there. `OVERLAP.md` marks every
theorem of this pass against them. What follows is true of this folder's modules only.

**Inside this folder the two sides did not meet.** The 29 modules of `Vendor/Whole/Dec18/TurokCmHartnollMp/` were read
by their imports and statements.
- The Hartnoll side is `SelbergHalf → Glue → GlueAll → HalfLineFE` (and `BerryPhase`, `SpinHalf`).
- The Turok side is `SheetSwap → SupersingularJ`, with `Vesica`, `BrandtCells` and `CornerSeam` below it.
- `SelbergHalf` imports `SheetSwap` through the chain, but no theorem of the Hartnoll modules names `turokX`, `turning`
  or the sheet swap, and no Turok module names `lap`.
- Each side was joined to the Kerr hole only: `lap_horizons`, `lap_hole_iff` on one side, `turning_kerr`,
  `close_to_flat_iff` on the other.

**Everything that tied them was at level 167.** The joins that did mention both programmes (`CornerSeam`,
`sheet_swap_seam`, the Brandt cells) are statements about `brandt167`.

**Four corrections to the record's own notes.**
1. `CH4_READING.md` lists `DERIVATION_FROM_HARTNOLL_PRIMON`, `E8_CM_BPS_HARTNOLL_BRIDGE`, `AUDIT_TUROK_WRITEUP` and
   `notes/Turok Correspondance/` as "in new-physics, not reopened here". Copies are in this repository, at
   `intake/raw/thesis_other/` (same byte sizes as the GitHub files). The copy of Chapter 4 there is older: 11,774 lines
   against 12,956 on GitHub `master`.
2. Chapter 4 §4.5.6 point 1 quotes the anomaly coefficients "slide-level". They are Boyle–Turok–Vaibhav's eq. (12)
   rescaled: Weyl² is `(2/3)β₁`, Euler is `−2β₂`, vacuum energy is `β_{Λ/G}`. The paper has two more beta functions,
   `β_{1/G} ∝ n½ − 4n₁ + n₀′` and `β₄ ∝ n₀ + 3n½ − 18n₁ + 12n₀′`. On the fixed ray they are `3n₁` and `30n₁`, not zero:
   Newton's constant runs to the fixed point `G̃* = 12π/(3n₁)` of their eq. (14).
3. Chapter 4 (xv)(a) checks "Dirichlet for the odd sector only" at the four CM cells `0, 11, 12, 14` numerically. It
   holds at all eleven cells the sheet swap fixes, and no eigenvector vanishes at any of the four swapped cells. Both are
   now theorems (`RH.DirichletCells`).
4. `NOTES.md` lists "Turok's time modulus = Hartnoll–Yang's space modulus" as identification only. Section 3 below
   gives an exact dictionary between the two papers' variables that does not use that identification.

## 2. The Lean added (four modules, 74 theorems, standard axioms)

In `Vendor/Whole/Dec18/TurokCmHartnollMp/`, each built as its own target; `AxiomsSeam.lean` here prints the axioms of
all of them into `axioms_seam.out`: every one is `[propext, Classical.choice, Quot.sound]`.

| Module | Level | What it proves |
|---|---|---|
| `OddDirichlet` (`RH.OddDirichlet`, 6) | none: any finite set, any field, any matrix | `odd_fixed`; `krylov_dot`, `span_dot`; `odd_of_dirichlet`, `dirichlet_iff_odd` under `EvenCyclic`; `not_evenCyclic_of_even` |
| `HartnollTurok` (`RH.HartnollTurok`, 23) | none | `cay`, `turokX_lap`, `turokX_cay`, `cay_swap`, `cay_conj`, `cay_modular`, `cayγ_trace`, `cay_im`, `cay_norm_iff`; `walls_are_swap_loci`, `cay_σHalf`; `turok_eq6_wdw`, `einstein_static_bottom`; `cay_corners`, `wdw_isotropic`; `odd_automorphic_walls`, `odd_inversion`, `odd_axis`, `odd_centre`, `odd_centre_18`, `odd_centre_22`; `btv_fixed_ray`, `btv_standard_model`; `hartnoll_turok` |
| `FriedmannBilliard` (`RH.FriedmannBilliard`, 18) | none | `pt`, `turning_pt`, `pt_normSq`; `beta_pt`, `walls_pt`, `isotropic_pt`, `billiard_pt`; `pt_duality`, `pt_flip`, `pt_reflect_half`, `disc_invariant`; `pt_polar`, `turokX_pt`, `wave_pt`; `corner_universes`; `friedmann_billiard` |
| `DirichletCells` (`RH.DirichletCells`, 27) | 167, as the instance | 15 kernel certificates; `golden_of_dirichlet`, `zero_of_dirichlet_swapped`, `boundary_conditions_coincide`, `even_nowhere_zero`, `golden_eigenvalue`, `photon_even`; `evenCyclic_167`, `dirichlet_iff_odd_167` (the general theorem applied) |

## 3. The dictionary (level-free)

Hartnoll–Yang's wave has two conformal weights `s`, `1 − s` (their eq. 5–6, 28–29). Boyle–Turok's universe has two
turning points `A₁`, `A₂` of `λA² − 3κA + r` (their eq. 3). Both are the two roots of one quadratic.

| Hartnoll–Yang (2502.02661) | Boyle–Turok (2109.06204) | Lean |
|---|---|---|
| the weights `s`, `1 − s`; `Δ = ½ + iε` (eq. 29) | the modulus `m = A₁/A₂` (eq. 6) | `cay s = s/(1 − s)`; `wave_pt`: `s = pt/(2 Re pt)`, `cay s = pt/conj pt` |
| the eigenvalue `¼ + ε²` (eq. 5, 28) | `x = (1 + m)²/m = (3κ)²/(λr)` (eq. 6) | `turokX_cay`: `x = 1/(s(1 − s))`; `turok_eq6_wdw` |
| the sheet swap `s ↦ 1 − s` (`ε ↦ −ε`, eq. 6) | "either root" `m ↦ 1/m` | `cay_swap` |
| `S` and `T` in `SL₂(ℤ)` (eq. 9, 30) | — | `cay_modular`: `cay` is `[[1, 0], [−1, 1]]`, a parabolic element (`cayγ_trace`) |
| Selberg's bound `λ > ¼`, `s` on the line | close to flat, `(3κ)² < 4λr` | `turok_eq6_wdw` |
| the bottom `λ = ¼`, `s = ½` | the Einstein static universe, `m = 1` | `einstein_static_bottom` |
| an exceptional eigenvalue, `s` real | far from flat | `turok_eq6_wdw` |
| the point `x + iy` of the half plane (eq. 3–4) | the turning point in `ℍ` | `pt λ κ r`, `turning_pt` |
| `β₁ : β₂ : β₃` (eq. 3) | `3κ : 2λ − 3κ : 2r − 3κ` | `beta_pt` |
| the wall `β₁ = 0`, `x = 0` | flat, `κ = 0`; the reflection is `κ ↦ −κ` | `walls_pt`, `pt_flip` |
| the wall `β₁ = β₂`, `x = ½` | `3κ = λ`; the reflection is `3κ ↦ 2λ − 3κ`, `r ↦ r + λ − 3κ` | `walls_pt`, `pt_reflect_half` |
| the wall `β₂ = β₃`, `x² + y² = 1` | `λ = r`; the reflection is Turok's duality `λ ↔ r` (eq. 4) | `walls_pt`, `pt_duality` |
| the billiard table `0 ≤ x ≤ ½`, `x² + y² ≥ 1` (eq. 4) | `0 ≤ 3κ ≤ λ ≤ r` | `billiard_pt` |
| isotropy, the corner `e^{iπ/3}` | `3κ = λ = r` | `isotropic_pt`, `corner_universes` |
| the corner `i` | flat and self-dual: `κ = 0`, `λ = r` | `corner_universes` |
| polar radius `ρ` (eq. 56; DCHY eq. 54, 67); inversion `ρ ↦ 1/ρ` | `ρ² = r/λ`; the duality | `pt_polar` |
| polar angle `θ` | `x = 4cos²θ` | `turokX_pt` |
| the Casimir `Δ(Δ − 1)` (eq. 27–28) | the discriminant `(3κ)² − 4λr`, fixed by all three reflections | `disc_invariant`; `RH.SelbergHalf.casimir_eq_lap` |
| the wall `x = ½` is where `1 − τ = τ̄` | the wall `|τ| = 1` is where `1/τ = τ̄` | `walls_are_swap_loci`; `cay_σHalf`, `cay_norm_iff`: `cay` carries the first wall to the second |

**Two readings of Turok's modulus, kept apart.** The record already had Turok's `m` as a Legendre modulus, with `j`
from `jTurok` (thesis Ch 4 (i), (x); `RH.CMCorners`). There the isotropic `j = 0` universe is `x = 3`. Here the
universe is the root `pt` of its own quadratic form, and isotropy `β₁ = β₂ = β₃` is `3κ = λ = r`, which is `x = 1`. The
two readings are different maps to the modular curve. `wdw_isotropic` gives the first in Hartnoll–Yang's variable:
`x = 3` is the wave `s = ½ + i/(2√3)`, eigenvalue `⅓`. Which one is physics is not decided by either paper.

**Odd is Dirichlet.** One lemma (`RH.OddDirichlet.odd_fixed`): a function odd under an involution vanishes at its fixed
points. Its instances in the two programmes:

| Where | The swap | Fixed locus | Source | Lean |
|---|---|---|---|---|
| the billiard | the three wall reflections | the walls | HY eq. 8–9 | `odd_automorphic_walls` |
| the boundary state | `x ↦ 1/x`, Turok's swap on real moduli | `x = 1` | HY eq. 41; DCHY eq. 76 | `odd_inversion` |
| the critical line | `s ↦ (D − 1) − s` | `s = spinAxis D` | HY eq. 18, 46; DCHY eq. 78 | `odd_axis`, `odd_centre`, `odd_centre_18`, `odd_centre_22` |
| the bang | `τ ↦ −τ` | `τ = 0` | Boyle–Finn–Turok eq. 1 | `odd_fixed` (the tetrad is odd, so it vanishes at the bang) |
| a finite set of cells | any map `F` of the cells | the cells `F` fixes | thesis Ch 4 (xv) | `RH.OddDirichlet.dirichlet_iff_odd` |

The converse (vanishing at one fixed cell forces the odd sector) is a statement about the operator, and it has a
hypothesis: the cell is *even-cyclic*, i.e. the rows `e_c Bᵏ` span every even functional `e_i + e_{F i}`.
`RH.OddDirichlet.odd_of_dirichlet` proves it for any matrix over any field. `not_evenCyclic_of_even` shows the
hypothesis cannot be dropped.

## 4. Quick tests (numbers as measured; no receipt)

Scripts in `scratch/` here. None of these is cited in `dag/STATE.md` or a docstring.

- `dirichlet_test.py` (exact integers). At 167 the rows `e_c Bᵏ` have rank 13 at each of the eleven fixed cells and 15
  at each of `4, 6, 7, 8`. The even space has dimension 13.
- `dirichlet_cert.py` produces the 15 certificates of `RH.DirichletCells`. The integers `d` run from 61578 to 18966024.
- `dirichlet_levels.sage` (Sage, `BrandtModule(p)`, the swap `hecke_matrix(p)`, 76 primes `5 ≤ p < 400`). Every fixed
  cell is even-cyclic for `T₂` at 67 levels, and for the Hecke algebra of `T₂, T₃, T₅, T₇` at 68.
  - The seven thesis levels `23, 67, 107, 167, 197, 263, 349` are all among the 68.
  - It fails at `109, 139, 179, 199, 227, 307, 313, 389` (and at `113` for `T₂` alone, which has a repeated
    eigenvalue there).
- `dirichlet_failures.sage`. At those eight levels:
  - every swap-odd Hecke factor vanishes at every fixed cell and has `L(A, 1) = 0`;
  - each failure is a swap-even factor that vanishes at some fixed cells: the elliptic curves of conductor 109, 139 and
    179, the four of conductor 307, two-dimensional factors at 199, 227 and 313, each with `L(A, 1)/Ω ≠ 0`; and at 389
    the rank-two curve, with `L(A, 1) = 0`, at 5 of the 11 fixed cells.

**Reading, cited and not checked here.** Gross's formula (Gross 1987, *Heights and the special values of L-series*)
gives the component of a CM divisor on a Hecke eigenvector as `L(f, 1) L(f ⊗ χ_D, 1)` up to a non-zero factor. On that
reading the even-cyclic hypothesis is the non-vanishing of central values, and a zero of an even form at a cell is a
vanishing twist. The quick test is consistent with it at 389. It was not verified cell by cell.

## 5. Thesis Chapter 4 (GitHub `master`, 12,956 lines): the parts read in this pass

Lines 1676–2100, 9526–9712, 9713–10195. Earlier passes read 1116–1700 and parts of §4.5.6 (`CH4_READING.md`).

| Chapter 4 | Status there | In the Lean |
|---|---|---|
| (xiii) the Ollivier–Ricci flow sheds CM cells at the seven levels, l.1691–1723 | computation | not in the Lean (a numerical flow) |
| (xiv) the 76-level scan: the shed set is invariant under the sheet swap; the golden field is a weight-2 phenomenon; the odd dimension by weight, l.1725–1800 | computation | not in the Lean |
| (xv)(a) Dirichlet for the odd sector only, at the four corner cells, l.1802–1811 | computation | **`RH.DirichletCells.boundary_conditions_coincide`, `even_nowhere_zero`**: at all eleven fixed cells, with the converse |
| (xv)(b) the extrinsic-curvature density on the four dead edges goes to zero along the flow, l.1811–1815 | computation | not in the Lean (the flow) |
| (xv) "the photon is the equal-weight superposition of all fifteen universes", l.1819–1826 | identification | `RH.DirichletCells.photon_even`: the photon is an even eigenvector, amplitude one at every cell |
| the direction notes (Hartnoll–Yang's RG against the Ricci flow), l.1828–1866 | reading with a stated obstruction | not Lean |
| (xvi) the `α` digit rows are characters of `SL₂(ℤ)^{ab}`, order 12, l.1868–1885 | theorem + computation | not in the Lean in this folder (`RH.AlphaDigits` exists; not compared) |
| (xvii) the four rings at the seam and the self-loop table at `q ≤ 13`, l.1887–1930 | computation + identification | `RH.BrandtCells.cm_cells`, `cell12_loops` at `q = 2`; `B₃` is `B3_167`; `B₅, B₇, B₁₁, B₁₃` are not in the tree |
| (xviii) the Kohnen form vanishes at every inert discriminant, l.1921–1942 | cited theorems | not in the Lean |
| (xix) `S = 3`, `2S = 6`, `4S = 12` as group orders at the corner, l.1944–1986 | computation + identification | `stabρ_card` and the stabilisers in `RH.CMCorners`; `SL₂(ℤ)^{ab}` not in the Lean |
| (ix) what the subsection claims and does not, l.1988–2022 | — | the claim "Turok's family on Hartnoll's walls" is now `walls_pt`, in the root reading of §3 |
| the Krein signature ladder at `q = 2, …, 13`, l.2066–2085 | computation | `q = 2`: `RH.TurokLetter.inertia_eight_seven`; other `q` not in the Lean |
| §4.5.5 the Bianchi ladder: `ℍ², ℍ³, ℍ⁵, ℍ⁹`, l.9526–9575 | their words | `RH.SelbergHalf.ladder_axes`; `odd_axis` at every `D` |
| §4.5.5 the two local factors are one polynomial, `v = √q u`, l.9590–9600 | computation | `RH.Glue.split_cos`, `satake`; `RH.BerryPhase.satake_is_berry` |
| §4.5.5 Hartnoll–Yang assume Ramanujan, the Brandt side has Deligne, l.9601–9612 | their words | the record's Ramanujan statements at 167 |
| §4.5.5 167 is inert in `ℤ[i]` and `ℤ[ω]`, l.9667–9673 | computation | `RH.CMCorners.jacobi_values_167` |
| §4.5.5 the volumes `Cl₂(π/3)/6`, `G/3`, l.9675–9688 | computation | not in the Lean |
| §4.5.6 `W² = I`, `[W, T_q] = 0`, `15 = 13 + 2`, l.9731–9748 | theorem | `RH.CMCorners.mirror` |
| §4.5.6 `Θ U_s Θ⁻¹ = U_{−s}`; the commutator `[B, 𝒥_g] = −√5 σₓ` on the golden plane, l.9750–9795 | theorem/computation | the swap-as-time-reversal statements `RH.SpinHalf.reflect_eq_conj_iff`, `walls_are_swap_loci`; the commutator is not in the Lean |
| §4.5.6 the `[111]` locking, the colour walk, the `A₂` shell counts, l.9797–9955 | theorem/computation + identification | not in the Lean in this folder |
| §4.5.6 the sign convention `U_p = a_p = −w_p`, l.9960–9974 | computation | not in the Lean |
| §4.5.6 point 1, the Boyle–Turok–Vaibhav counts `12, 48, 36, 0` and the ray `1 : 4 : 0 : 3`, l.9978–10003 | computation | **`btv_fixed_ray`, `btv_standard_model`**, from the paper's eq. (12), (14) |
| §4.5.6 point 2, the free boundary condition against the Ramanujan gap, l.10005–10014 | theorem + identification | the gap is in the record; no join |
| §4.5.6 point 3, Kähler–Dirac fermions, l.10016–10024 | identification | not Lean |
| §4.5.6 point 4, the finite Krein space, inertia `(8, 7)`, l.10026–10055 | computation | `RH.TurokLetter.inertia_eight_seven` |
| §4.5.6 point 5, `H²`, sector energies `{0, 7, 34}`, `{0, 27, 134}`; the field norm 16 on the roots, l.10057–10144 | computation | `RH.BrandtCells.ker_Hsq`, `RH.TurokLetter.golden_trace_H_sq` (27); the `H4Fold` norm in `ym_gap`; the other energies not in the Lean |
| §4.5.6 the Ward comparison, l.10159–10182 | computation + identification | `RH.BrandtCells.ward`, `Hlap_one` |

Also read, from `intake/raw/thesis_other/notes/`: `hartnoll_turok_packing_bridge_2026-09-06.md` in full.
- Its §3.1 (the base change `B_{167,∞} ⊗ ℚ(√5) ≅ (−1, −1)_{ℚ(√5)}`, the angle doubling `A = a² − 4` at the inert prime
  2, the two quartics) is not in the Lean of this folder; `RH.IcosianTower` was not compared.
- Its §5–6 ask for the Kneser neighbour operators on the genera of rank 8, 16, 24 as "the missing operator". The record
  has them: `RH.GluedGenus`, and `RH.Glue.eigen_unique`, `cusp16_glue`, `rank24_glue`.

## 6. The papers, equation by equation

Read from arXiv's HTML (the text copies in `thesis_final/Refs/papers/` drop the equations of the two Hartnoll papers,
the CPT paper and Tzanavaris–Boyle–Turok). "—" means not used in the record.

### Hartnoll–Yang, arXiv:2502.02661

Eq. (1)–(24) and (78)–(122) are in `HARTNOLL_READING.md` and `hartnoll2025_READ.md`. New here:

| Eq. | Content | Lean |
|---|---|---|
| (3) | `β₁ = s x/y`, `β₂ = s(1 − x)/y`, `β₃ = s(x(x − 1) + y²)/y`, `s = e^τ/√2` | `RH.Vesica.β₁…β₃`; **`beta_pt`** |
| (4) | `π_τ² = y²(π_x² + π_y²)`, `0 ≤ x ≤ ½`, `x² + y² ≥ 1` | **`billiard_pt`** |
| (8), (9) | odd parity; automorphy | **`odd_automorphic_walls`** |
| (25) | `H = −i∂_x`, `D = i(x∂_x + y∂_y)`, `K = −i((x² − y²)∂_x + 2xy∂_y)` | — |
| (26) | `[D, H] = −iH`, `[D, K] = iK`, `[H, K] = 2iD` | — |
| (27) | `C₂ = KH − D² + iD = y²(∂_x² + ∂_y²)` | — (as an operator) |
| (28) | `C₂Ψ = −(¼ + ε²)Ψ = Δ(Δ − 1)Ψ` | `RH.SelbergHalf.lap`, `casimir_eq_lap` |
| (29) | `Δ = ½ + iε` | `selberg_iff`; `turok_eq6_wdw` |
| (30) | `e^{iH}Ψ = Ψ`, `e^{iπ(H + K)/2}Ψ = Ψ` | hypotheses of `odd_automorphic_walls` |
| (31), (32) | the flow of `H + K`: `ż = 1 + z²` | — |
| (33) | `T_pΨ = p^{−½}(Ψ(px, py) + Σ_j Ψ((x + j)/p, y/p))` | — (the Hecke tower is `RH.BerryPhase.heckeTower`) |
| (34) | `T_p = p^{−½}(p^{−iD} + p^{iD}(e^{iH} − 1)/(e^{iH/p} − 1))` | — |
| (35) | the second term on `sin(2πnx)`: `0` if `p ∤ n`, `p sin(2πnx/p)` otherwise | — |
| (36), (37) | the principal series on `ψ(x)` | — |
| (38) | `ψ(x) = ψ(x + 1)`, `ψ(x) = |x|^{−2Δ}ψ(−1/x)` | — |
| (39) | `ψ(x) = −ψ(−x)` | `odd_fixed` |
| (40), (41) | on `x ≥ 0`: `ψ(x) = −x^{−2Δ}ψ(1/x)` | **`odd_inversion`** |
| (43) | `ψ_t = x^{−½ − i(ε + t)}`, `Dψ_t = tψ_t` | — |
| (44), (45) | the inner product; `φ(t)`, the Mellin transform | — |
| (46) | `φ(t) = −φ(−t)` | **`odd_axis`** (`D = 2`) |
| (47) | `ψ(x) = Σ a_n sin(2πnx)` | — |
| (48)–(50) | `φ(t) = Φ(½ + it)`, `Φ` in terms of `L̃` | — |
| (51) | the functional equation of `L̃`, sign `−1` | `odd_axis`; for holomorphic forms `RH.HalfLineFE.across_half_line`, `odd_centre` |
| (52), (53) | `a_n = n^{iε}c_n`; `φ(t) ∝ ξ(½ + it)` | — |
| (54) | `φ(t_n) = 0` | — |
| (55)–(58) | the boundary state and the bulk-to-boundary kernel | — |
| (59)–(61) | `L(s) = ⟨ψ_s|ψ⟩`, `ψ_s = 2 Im Li_s(e^{2πix})` on `[0, 1]` | — |
| (62) | `⟨ψ_s|ψ_{s′}⟩ = 2ζ(s + s′)` | — (a Gram kernel; not compared with the record's Gram statements) |
| (63)–(69) | the approximate functional equation, `Θ(t)`, `Z(t)` | — |
| (70)–(77) | the Fourier coefficients from the zeros; stationary phase | — |
| (121), (122) | the period function; the three-term relation with `z ↦ z + 1`, `z ↦ (z + 1)/z` | — (`cay⁻¹` is `m ↦ m/(1 + m)`; no join made) |

### De Clerck–Hartnoll–Yang, arXiv:2507.08788

Eq. (1)–(35) are in `clerck2025_READ.md`. New here:

| Eq. | Content | Lean |
|---|---|---|
| (36), (37) | the Gaussian coefficients' symmetries and expansion | — |
| (38)–(43) | the Eisenstein domain: symmetries, dual lattice, `λ²`, expansion, parity | — |
| (44)–(49) | `M`, the metric, `M ↦ γMγ†`, the action on `(z, y)` | — |
| (50)–(52) | `T_X`, `L_ω`, `L_i` | — |
| (53), (54) | `S`; `|z|² + y² ↦ 1/(|z|² + y²)` | `pt_polar` at `D = 2` |
| (55) | generators of the two Bianchi groups | — |
| (56), (58), (60) | the three theories' invariance and parity | `odd_fixed` |
| (57), (59) | `A`, `B` | — |
| (61)–(65) | `T₁, T₂, R, D, K₁, K₂`; `[R, D] = 0` | — |
| (66) | `C₂ = K₁T₁ + K₂T₂ + D(D − 2) − R² = y²Δ − y∂_y` | `RH.SelbergHalf.lap 3` |
| (67), (68) | spherical coordinates; `R = ∂_φ`, `D = ρ∂_ρ` | `pt_polar` (the radius) |
| (69)–(75) | Fourier and Mellin decompositions; `L⁻_n`, `F_n` | — |
| (76) | `ψ(ρ, ϑ, φ) = −ψ(1/ρ, ϑ, φ)` | **`odd_inversion`** |
| (78) | `ξ⁻_n(s) = −ξ⁻_n(2 − s)` | **`odd_axis`** (`D = 3`, centre `s = 1 = spinAxis 3`) |
| (79) | `ξ⁻_n` | — |
| (80)–(86) | Hecke relations over `𝒪`; examples | `RH.BerryPhase.heckeTower` (the recursion at one prime) |
| (87)–(90) | even and odd parts; `L_n`, `L±_n` | — |
| (91) | `ξ_{±n}(s) = ξ_{∓n}(2 − s)`: the swap reverses the rotation `n` | — |
| (92), (93) | the Euler product with the phase `e^{−in arg 𝔭}` | `RH.Glue.split_cos` (without the rotation) |
| (94), (95) | `A_n`; `A = 4` and `6` | the unit counts in `RH.CMCorners.corner_weights` |
| (96), (97) | `c_𝔭 = 2cos θ_𝔭`; the two chiralities | `RH.Glue.satake` |
| (98)–(104) | `H_𝔭, Q_𝔭, L_𝔭`; the trace; `z_𝔭`, `A^𝔭_x`, `t_𝔭` | — |
| (105) | `ζ_𝒪(s) = n_u ∏ (1 − |𝔭|^{−s})⁻¹` | — |
| (106)–(109) | `ζ_𝒪(s)/ζ(s/2) = n_u ∏_p (1 − χ_𝒪(p)p^{−s/2})⁻¹` by split, inert, ramified | `RH.Plans.DedekindGaussian` (read and built 2026-11-08); `RH.RungSeries.gauss_blocks` |
| (110), (111) | `χ_{ℤ[i]}`, `χ_{ℤ[ω]}` | `ZMod.χ₄`; `χ₃` not joined |
| (112) | `L(s, χ)` as `Im Li_s` | — |
| (113) | the Sato–Tate semicircle | — |
| (114) | Kesten–McKay at `q = |𝔭|²` | `RH.HeckeAngleLaw.plancherel_two_eq_hartnollYang` is the rational case; the `q = |𝔭|²` case not compared |
| (115)–(118) | the averaged gas and its singularities at `s = ½`, `s = 1` | `RH.PrimonAverage` at a rational prime; not compared at `|𝔭|²` |
| (119)–(131) | the additive and multiplicative characters at every place | — |
| (132)–(137) | the local `Γ` factors | `RH.SelbergHalf.gammaP_phase` is `D = 2`; the `D = 3` factor `(1 − e^{inφ}|𝔭|^{s−2+it})/(1 − e^{−inφ}|𝔭|^{−s−it})` is not in the Lean |
| (138), (139) | the global reflection formula | `RH.Glue`, `RH.GlueAll` at `D = 2` |
| (140) | `α = 4π/√|d_K|` | — |
| (141)–(146) | Hecke operators over `𝒪` | — |
| (147)–(158) | Hejhal's algorithm; modes against eigenforms | — |

### Boyle–Finn–Turok, arXiv:1803.08928 (nine numbered equations)

| Eq. | Content | Lean |
|---|---|---|
| (1) | `e^a_μ(τ, x) = −e^a_μ(−τ, x)` | `odd_fixed`: an odd tetrad vanishes at `τ = 0` |
| (3), (4) | `ψ = a^{3/2}Ψ`, `μ = am`; `(i∂̸ − μ)ψ = 0` | — |
| (5)–(8) | the mode expansion and the Bogoliubov rotation | — |
| (9) | the neutrino's equation, `μ = γτ` | — |

Eq. (2) has no number tag in the HTML and was not seen.

### Boyle–Turok–Vaibhav, arXiv:2509.09346 (all 17 equations are in `TUROK_RECENT_READING.md`)

| Eq. | Content | Lean |
|---|---|---|
| (11) | the flow of the gravitational effective action | — |
| (12) | the five beta functions | **`btv_fixed_ray`** (`β_{Λ/G}`, `β₁`, `β₂`) |
| (13) | their solutions | — |
| (14) | `Λ̃*`, `G̃*` | **`btv_standard_model`** (`n½ − 4n₁ + n₀′ = 36`) |

Its eq. (1)–(10) and (15) onward were not read.

## 7. Proved, cited, identified

- **Proved:** the 74 theorems of §2. `OVERLAP.md` says which of them restate the record.
- **Cited:** the papers' equations; Gross's formula (§4).
- **Identified, not proved:**
  - that a universe's turning point `pt` is the point of Hartnoll–Yang's half plane (the dictionary of §3 is exact
    algebra in both papers' variables; that the two half planes are one is the identification);
  - that `T`, `z ↦ z + 1`, means anything for a Friedmann universe (the two reflections `κ ↦ −κ` and `λ ↔ r` are in
    Turok's papers; the third is not);
  - that the even-cyclic hypothesis is a non-vanishing of central values.

## 8. Not read (resume points)

- Chapter 4 outside the lines of §5 and of `CH4_READING.md`: §4.1.4–4.1.4d apart from the seam, §4.3.2, §4.3.7, §4.5.7,
  §4.6.4–4.6.9.
- `thesis_final/publication_draft/04_chapter.md` (fetched; nine mentions of Hartnoll or Turok; not read).
- `DERIVATION_FROM_HARTNOLL_PRIMON`, `E8_CM_BPS_HARTNOLL_BRIDGE`, `AUDIT_TUROK_WRITEUP`, `notes/Turok Correspondance/`
  (local copies in `intake/raw/thesis_other/`): not reread in this pass.
- Blacker–Hartnoll and Hartnoll–Zhiboedov: read by earlier sessions (`literature/papers/`), not reread.
- Turok's six recent papers were read afterwards, every numbered equation: `TUROK_RECENT_READING.md`.
- Boyle–Mygdalas; Boyle–Deng.
