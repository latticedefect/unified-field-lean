Boyle, Mygdalas, *Spacetime Quasicrystals*, arXiv:2601.07769 (v2, 12 Feb 2026); text read: `intake/raw/thesis_other/notes/Turok Correspondance/turok papers/2026_boyle_mygdalas_spacetime_quasicrystals.txt` (2362 lines, whole, appendices and tables included).

## Read in full against the tree, 2026-12-28

**The text copy.** Figs. 1–17 are absent (tilings, Coxeter diagrams of Figs. 2, 4, 9, 10, 15–17, the quasicrystal patches of
Fig. 11). The Coxeter–Dynkin diagrams of Figs. 9–10 survive only through their fundamental roots (caption of Fig. 10, Tables
I–IV). Matrix displays (the `B₄` roots, the AB projectors, the `I₃,₁` and `II₉,₁` Schläfli and Coxeter matrices, the
projectors after them, (50)) are layout-damaged but legible; Table V is legible except the closed forms in its footnotes.
Turok is not an author.

### (a) What the paper does

**Setting.** Self-similar quasicrystals (Penrose, Ammann–Beenker, Elser–Sloane) built by cut-and-project from a lattice with
a non-crystallographic symmetry, carried from Euclidean space to Minkowski space.

**Derived (mathematics).**
- §II: lattices (1)–(8); Coxeter theory (9)–(16), with `⟨rᵢ, rⱼ⟩/(rᵢ²rⱼ²)^{1/2} = −cos(π/mᵢⱼ)` (12) and `(RᵢRⱼ)^{mᵢⱼ} = 1` (13);
  spherical, affine, hyperbolic and higher-rank types by the signature of the Schläfli matrix; folding (Fig. 4: grouping the
  eight `E₈` generators in commuting pairs, `ρ₁ = R₄R₈`, …, gives `H₄`); Coxeter elements `C = R₁⋯Rₙ` (17), Coxeter number
  `h` (18), eigenvalues `ζ_h^{mᵢ}` with `mᵢ` coprime to `h`, Coxeter planes; algebraic number theory, units, Dirichlet's unit
  theorem (19)–(20).
- §III: cut-and-project with a window (23) or a weighting function (24); densities (26)–(27); the diffraction pattern by
  Poisson summation (29); self-dual crystals (30)–(31) and self-dual quasicrystals (lattice self-dual, `t = 0`,
  `W(x) = Ŵ(−x)`); the symmetric scheme (sC&P); Ammann–Beenker from `ℤ⁴` and `B₄` (`C⁸ = 1`, eigenvalues (32), the octagon
  window, Fig. 6–7); its self-dual variant with `W = exp(−πv²)` (34); torus parametrization (35)–(36); quasi-translational,
  orientational and scale invariance (37)–(39); local scale invariance (40)–(41); global scale invariance with power-law
  weights (42)–(43).
- §IV: Lorentzian lattices (44); `I_{s,t}` and `II_{s,t}` (45); Vinberg's reflective cases `s + 1 ≤ 20` (Figs. 9–10, App. A);
  hyperbolic Coxeter elements: `k` reciprocal pairs `λⱼ^± = 1/λⱼ^∓` (46), one real pair `λ₀⁺ > 1 > λ₀⁻` (47), a Salem number,
  the rest on the unit circle; a Newman–Penrose frame of null eigenvectors with `⟨v₀⁺, v₀⁻⟩ = −1`; the splitting
  `(s, 1) = (1, 1) ⊕ (2, 0) ⊕ …` (49) and `C` as a boost on `V₀` and rotations on the `Vⱼ` (50); the spacetime scheme with
  `V_ph = V₀ ⊕` some `Vⱼ` (51) and circularly symmetric windows (52). Consequences: a point set but no tiling, no preferred
  window size, no local scale invariance; self-duality and global scale invariance remain.
- Examples: (1 + 1)D from `I₃,₁`, `C` of eigenvalues `(2.08102)^{±1}` and `−0.78078 ± 0.62481i`, Coxeter polynomial
  `λ⁴ − λ³ − 2λ² − λ + 1 = λ²(µ² − µ − 4)` (B1)–(B2), scale factor the unit `4 + √17`; (3 + 1)D from `II₉,₁ = E₁₀`, `C` with
  eigenvalues `(1.17628)^{±1}` (Lehmer's number) and four unit-circle pairs, four inequivalent splittings `R^{9,1} = R^{3,1} ⊕
  R^{6,0}`. App. B: the scale factors are the units of the maximal real subfield `K′` of the splitting field; Table V for
  `I_{s,1}` to `s + 1 = 10` and `II₉,₁` (`µ₀ = 2.02642`).

**Proposed, not derived.** §V: our `R^{3,1}` as an irrational slice densely filling Moore's torus `T^{9,1} = R^{9,1}/II₉,₁` (no
closed timelike curves on the slice); a "volume seesaw" `V₃₊ₙ = V₃Vₙ` with Planck-length thickness, de Sitter volume and
ADD-type Planck masses giving `M_vac M_Pl^{(n²−n+6)/6n} ≈ M_EW^{(2+n)(3+n)/6n}` (63), which is `M_EW² ≈ M_vac M_Pl` exactly at
`n = 6` (checked: `36/36 = 1`, `72/36 = 2`); quasicrystals as discretisations of scale-invariant systems, causal sets, links to
asymptotic safety, IKKT, `E₁₀` in string theory and cosmology (refs. 66–70, Damour–Henneaux–Nicolai), holography and error
correction. Footnote 1 separates these quasicrystals from the "time quasicrystals" of refs. 22–25.

### (b) Overlap table

| Paper | What the paper says | The library's statement | Relation | Difference |
|---|---|---|---|---|
| §II.B, Fig. 4; §III, Elser–Sloane | `E₈` folds to `H₄`; the 4D Elser–Sloane quasicrystal has golden scale factor | `RH.Connect.E8Fold.golden_split_vendored`, `Vendor/Nov01/E8Fold.lean:564`: the `1/φ` and `−φ` eigenspaces of `G = C⁶ + C²⁴` on `ℝ⁸` have `finrank 4` and are complementary; `RH.Connect.E8Fold.two_shells_vendored`, `:703`: the 240 roots project onto two shells of squared length `1 ± √5/5`, in ratio `φ²`; `RH.Connect.H4Fold.fold_real_conj`, `Vendor/Whole/Nov18/H4Fold/H4Fold.lean:432` ("the internal coordinate of the cut-and-project scheme is the fold's Galois conjugate"); `RH.InversionPath.e8_two_copies_of_phi5`, `Vendor/Whole/Dec24/InversionPath/Nodes.lean:212`: `coxE8 ^ 6 * foldBasis = foldBasis * phi5Block ∧ … ∧ 1 + phi5Block + phi5Block ^ 2 + phi5Block ^ 3 + phi5Block ^ 4 = 0` (in an integral basis `C⁶` is two copies of the companion of `X⁴ + X³ + X² + X + 1`) | same object, different statement | the paper folds by multiplying commuting simple reflections; the tree uses powers of the Coxeter element and Moxness's matrix; the tree builds no point set, window or diffraction pattern |
| §II.D, (17)–(18) | for finite `G` the eigenvalues of `C` are `ζ_h^{mᵢ}`, `mᵢ` coprime to `h` | `RH.Connect.E8Fold.coxE8_pow_thirty_vendored`, `E8Fold.lean:42`: `coxE8 ^ 30 = 1`; `RH.SheetSwap.coxE8_phi30`, `Vendor/Nov03/SheetSwap.lean:1039`: `coxE8 ^ 8 + coxE8 ^ 7 - coxE8 ^ 5 - coxE8 ^ 4 - coxE8 ^ 3 + coxE8 + 1 = 0`; `exps_are_units_vendored`, `:1046`; `seven_swaps_exps_vendored`, `:1050` | the paper's statement is a special case of ours (for `E₈` the tree proves it, with the Galois element that swaps the two classes) | the tree has `h = 30` and the exponent classes `{1, 11, 19, 29}`, `{7, 13, 17, 23}` exchanged by `k ↦ 7k`; the paper uses the same Galois swap of physical and internal planes (its Ammann–Beenker `√2 ↦ −√2`) without naming `E₈`'s |
| (12)–(13); §IV.A.2, `mᵢⱼ = ∞` | two roots at angle `π/m` give `(RᵢRⱼ)^m = 1`; mirrors meeting at infinity have `m = ∞` | `RH.WallLattice.twoReflections_spec`, `Vendor/Whole/Dec21/FrontierDeSitter/WallLattice.lean:114`; `RH.WallLattice.parabolic_pairing`, `:140`: `(twoReflections t).trace = t ^ 2 - 2 ∧ ((twoReflections t).trace = 2 ↔ t ^ 2 = 4)` | same statement | for norm-2 roots pairing to `t = −2cos(π/m)`, `t² − 2 = 2cos(2π/m)`; the tree states the trace and the parabolic case `t² = 4` (the paper's `m = ∞`), not the order `m` |
| §IV.A.3, (46)–(47); App. B, (B1) | a hyperbolic Coxeter element has reciprocal eigenvalue pairs; `χ_C(λ) = λᵏQ(λ + 1/λ)` with `µ₀ > 2 > µⱼ` | `RH.GeneralGLn.swap_roots`, `Vendor/Whole/Dec18/TurokCmHartnollMp/GeneralGLn.lean:61`: `(h : Mᵀ * J * M = c • J) … M.charpoly.IsRoot α → M.charpoly.IsRoot (c / α)`; `RH.ModularHole.hyperbolic_iff`, `ModularHole.lean:62` (`4 < g.trace ^ 2 ↔` two real horizons) and `RH.ModularHole.elliptic_iff`, `:51` (`g.trace ^ 2 < 4 ↔` none), for `det g = 1` | same object, different statement | at `c = 1`, `J = η`, `swap_roots` is the pairing (46); each Coxeter-plane block of (50) is a determinant-one `2 × 2` matrix of trace `µⱼ`, so `µ₀ > 2` is the tree's sub-extremal hole (horizons `λ₀^{±1}/2`) and `|µⱼ| < 2` its over-extremal hole; the Salem property (exactly one block off the circle) is not in Lean |
| (50), Newman–Penrose frame | on `V₀`, `C` is a discrete boost with null eigenvectors, `⟨v₀⁺, v₀⁻⟩ = −1` | `RH.KerrComplexTime.boost_mul`, `Vendor/Whole/Nov07/KerrComplexTime.lean:165`: `(Real.exp (-κ * t) * u) * (Real.exp (κ * t) * v) = u * v` | same object, different statement | the tree's boost of the horizon's null coordinates keeps `uv`; the paper's discrete boost by `λ₀` keeps the null pair `v₀^±`; neither cites the other |
| §IV.D.2, `II₉,₁` (the `E₁₀` root lattice), refs. 66–70 | the (3 + 1)D example and Moore's torus use `II₉,₁` | `RH.WallLattice.split_gram`, `WallLattice.lean:162`: the Gram matrix of eight walls and two null vectors is `cartanE8 ⊕ U`; `RH.WallLattice.split_span`, `:172`: those ten vectors span the lattice of walls (integer vectors with `3 ∣ Σw`) | same object, different statement | the tree proves that the wall lattice of the eleven-dimensional billiard (Damour–Henneaux, cited in both) is `E₈ ⊕ U ≅ II₉,₁`; it has no Coxeter element of `E₁₀` and no Lehmer number |
| §IV.B.1, item 2 (Lorentzian root lattices of crystallographic hyperbolic Coxeter groups) | the construction applies to them | `RH.WallLattice.ae3_walls`, `Vendor/Whole/Dec22/HartnollAdelic/AE3Walls.lean:166` (Hartnoll–Yang's three walls have Gram matrix `cartanAE3 = [[2, −2, 0], [−2, 2, −1], [0, −1, 2]]`; their reflections act as `x ↦ −x`, `x ↦ 1 − x`, inversion in `|z| = 1`) | same object, different statement | `AE₃` is such a group (edges labelled 3 and ∞); its Coxeter element is not in Lean (see (c)) |
| §III.A.3, (30)–(31), (34); §IV.C.4 | a self-dual lattice with Gaussian weight is its own Fourier transform | `RH.GhostParity.poisson_dilate`, `Vendor/Whole/Nov17/GhostHost.lean:327`; `RH.GhostParity.theta_fourier`, `:355`: `theta (𝓕 (f : ℝ → ℂ)) w = theta f (-w)`; `theta_even_of_fourier_eq`, `:379`; `RH.E8Modular.thE8_S`, `Vendor/Whole/Dec18/TurokCmHartnollMp/E8ThetaModular.lean:103`: `thE8 (-1 / τ) = τ ^ 4 * thE8 τ` | same object, different statement | the tree's Poisson self-duality is for `ℤ` with dilations and for the `E₈` theta series (`τ = i` is the self-dual Gaussian width); the paper applies it to projected lattices in a cut-and-project scheme |
| §III.C.4–6, (39), (43); Penrose, Elser–Sloane | the scale factor of Penrose and Elser–Sloane is `φ`; a lattice automorphism preserving the split rescales the physical space | `RH.PenroseTiles.inflate_eigen`, `Vendor/Whole/Dec25/PenroseTiles/PenroseTiles.lean:57`: `inflate.mulVec ![φ, 1] = φ ^ 2 • ![φ, 1]`; `RH.PenroseTiles.no_periodic`, `:80`; `RH.HoleQuasicrystal.golden_inflation`, `Vendor/Whole/Dec25/HoleQuasicrystal/HoleQuasicrystal.lean:244`: `spiral ![w, φ * w] (φ * t) = cat (spiral ![w, φ * w] t)` | same object, different statement | the tree's inflation is of tile counts (`φ²`, area) and of a line of slope `φ` on `T²` under the Fibonacci automorphism (`φ`, length); the paper's is the scale factor `λ_ph` of (39) |
| §V.A.1, Fig. 12 | a line of irrational slope never closes on `T²` and fills it densely; a rational one closes | `RH.HoleQuasicrystal.fills`, `HoleQuasicrystal.lean:178`: `Irrational (w₁ / w₂) → DenseRange (spiral ![w₁, w₂])`; `never_closes`, `:164`; `closes`, `:144` | same statement (for `T²`) | the paper's case is `R^{3,1}` in `T^{9,1}`, which needs Kronecker's theorem in higher dimension; the tree's file says `fills` is for two planes only |
| Footnote 1 | these are not the "time quasicrystals" of refs. 22–25 | `RH.HoleQuasicrystal` (a spiral of incommensurate rates, "a quasicrystal in time"); `RH.AbcStacking.time_quasicrystal`, `Vendor/Whole/Dec25/AbcStacking/TimeCrystal.lean` | analogy only | the tree's quasicrystals in time are the dynamical sense the paper sets aside |
| (20) | Dirichlet's unit theorem | Mathlib's `NumberField.Units` Dirichlet theorem, ported in `Vendor/Whole/Dec19/MordellWeil/MathlibDirichletUnits.lean` | same statement | Mathlib's; the tree does not compute the units of Table V |

Searched with no further hit (`rg --no-ignore -i`, `*.lean`): `Salem`, `Vinberg`, `Lorentzian lattice`, `hyperbolic Coxeter`,
`Coxeter plane`, `Ammann`, `silver ratio`, `II_{25`, `T^{9,1}`; `Newman.Penrose` appears only in a docstring of `Vendor/Whole/Dec25/PenroseTwistor/KerrTwistor.lean` (Kerr's spin coefficients, not a Coxeter eigenframe); `cut.and.project` only in the `H4Fold`, `GoldenFoldVacuous` and `InversionPath/Nodes` files cited here. The `Lehmer` hits are `Vendor/Whole/Dec24/LehmerClasses`
(Lehmer's conjecture on `τ(n)`), a different Lehmer problem.

### (c) What each side has that the other lacks

- **The tree's hole trichotomy is the eigen-structure the paper uses.** By (B1) the Coxeter polynomial of a hyperbolic
  Coxeter element factors over `K′` into `λ² − µⱼλ + 1`. In the tree each factor is the horizon function of a hole at
  `q = 1` (`RH.ModularHole.charpoly_hole`, `ModularHole.lean:33`). The paper's statement that exactly one `µ₀ > 2` and the
  others have `|µⱼ| < 2` then says: a hyperbolic Coxeter element is one sub-extremal hole and `k − 1` over-extremal holes.
  Its Salem number is twice the outer horizon of the one real hole. Down Table V, `µ₀` falls from `3.73` (`I₂,₁`) to `2.03`
  (`II₉,₁`), so the real hole approaches the extremal one as the dimension grows. Lehmer's conjecture becomes the claim that
  this approach stops at `µ₀ = 2.02642`. This is a reading through `swap_roots` and `charpoly_hole`; no Lean statement joins
  them to a Coxeter element.
- **`AE₃`, computed here by hand, not in Lean.** Hartnoll–Yang's walls are the simple roots of `AE₃` (`ae3_walls`). With
  `sᵢ(v) = v − (αᵢ, v)αᵢ` and `cartanAE3`, the Coxeter element `C = s₁s₂s₃` is `[[3, 0, −2], [2, 0, −1], [0, 1, −1]]` in the root
  basis, with trace 2, determinant −1 and characteristic polynomial `λ³ − 2λ² − 2λ + 1 = (λ + 1)(λ² − 3λ + 1)`. Its
  eigenvalues are `−1, φ², φ⁻²`. The quadratic is the tree's golden hole (`RH.ModularHole.golden_hole`, trace 3, horizons
  `φ^{±2}/2`) and the Penrose inflation (`inflate_eigen`). The polynomial is reducible, which breaks the paper's irreducibility
  requirement (App. B, "corresponds to the fact that G is non-crystallographic"). The plane `V₀ = ker(C² − 3C + 1)` is therefore
  rational, and the billiard group of Hartnoll–Yang gives a (1 + 1)D Lorentzian lattice with a boost symmetry of factor `φ²`,
  not a spacetime quasicrystal. The golden irrationality sits only in the null directions of `V₀`.
- **What the paper has and the tree lacks:** the cut-and-project scheme itself (point sets, windows, weightings, diffraction),
  Lorentzian lattices `I_{s,1}`, `II_{s,1}` and Vinberg's diagrams, hyperbolic Coxeter elements, Salem numbers, the units of
  Table V, the `T^{9,1}` scenario and the seesaw (63).
- **What the tree has and the paper lacks:** the `E₈` Coxeter element and its golden split, kernel-checked; the identification
  of the eleven-dimensional billiard's wall lattice with `E₈ ⊕ U`; `AE₃` and `E₁₀` walls on one pairing (`pairD 3`, `pairD 10`);
  `S = A/4`, the Kerr horizons, and the hole dictionary, none of which the paper uses.

### (d) What is going on

Boyle–Mygdalas is not about Turok's cosmology, but it reaches the same lattices the tree and Turok's other papers keep
returning to. Its Example 2 lattice `II₉,₁ = E₁₀` is the wall lattice of the BKL billiard in eleven dimensions. The tree
proves that wall lattice is `E₈ ⊕ U` (`split_gram`, `split_span`). Its smallest crystallographic cousins include Hartnoll–Yang's
`AE₃`, which the tree has as the walls of the billiard table (`ae3_walls`). The free boundary paper removes exactly that
billiard as a classical approach to the bang. The quasicrystal paper instead takes the billiard's lattice as the torus our
spacetime wraps densely. In the tree's language its Coxeter elements are sums of holes: one sub-extremal block (the boost,
the Salem number) and the rest over-extremal (rotations on the unit circle). For `E₈` the tree already proves the finite
case with the golden split (`golden_split_vendored`, `coxE8_phi30`). For `AE₃` the same construction lands on the golden hole
`λ² − 3λ + 1` and fails the irreducibility the paper needs. The paper's physics (§V) is speculation the tree does not touch.

### Earlier claims that did not hold, or held only in part

- `14_2601.07769_spacetime_quasicrystals_boyle_mygdalas_2026_READ.md`: its equations, numbers and tables agree with the text.
  Its pointer "the thesis's §4.5.4 'λ₀ ≈ φ^{1/3}' comparison is against this number" refers to a near miss, not an identity:
  `φ^{1/3} = 1.17398…`, Lehmer's `λ₀ = 1.17628…` (0.20% apart; degree 6 against degree 10). The correspondence notes
  (`2_where_ours_fills_and_grows.md`, `6_thesis_fix_flags.md` item 11) already mark it "not built on"; no Lean states it.
  The exact golden number belongs to `AE₃` (its Coxeter element has `φ²`, computed in (c)), not to `E₁₀`.
- `TUROK_RECENT_READING.md` lists this paper as not read (Turok not an author); superseded here.
- The tree's own caution on cut-and-project language: `Vendor/Nov06/GoldenFoldVacuous.lean` (`RH.GoldenFold.golden_fold_hyps_of_nonneg_vendored`)
  shows that the sealed golden-fold door `RH.Window.zeta_ne_zero_of_golden_fold`, phrased as a split into a physical part and an
  internal part contracted by `φ⁻¹`, has hypotheses equivalent to Weil positivity, so `φ` does no work there. For that split to
  be a cut-and-project scheme in Boyle–Mygdalas's sense the map must be linear and the contraction the internal projection;
  the file says so. Any reading of that door as a quasicrystal holds only with that change.
- `HoleQuasicrystal.lean` calls the horizon spiral "a quasicrystal in time"; its own docstring says this is "the mathematical word
  (a line of irrational slope in a torus)", which is consistent with the paper's footnote 1 distinction. No conflict, but the
  tree's "quasicrystal" and Boyle–Mygdalas's are different objects.
