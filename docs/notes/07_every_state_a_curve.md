# Every state above the vacuum is an elliptic curve

Written 2026-12-27. Tom: "Prove it on Eⁿ", "Write the non-CM case", "how does it write to everything else? we have a
lot", "make all the connections please, prove chase, and then write it up".

**Where it sits.** This is the quadratic `X² − λX + q` of the [README](README.md) read once more, now as an elliptic
curve. Its root in the upper half-plane is the shape `τ` of a torus `E_τ = ℂ/(ℤτ + ℤ)`. Note 6 ([the corners](06_the_corners.md))
found the extra symmetry of that torus at the CM shapes. This note finds every algebraic cycle on every power of it. It then
shows that the root of the proof, "every state above the vacuum is past extremal", says every such state *is* such a
torus.

## The result

For every shape `τ` off the real line and every `n`, every Hodge class on `Eⁿ_τ` is a rational combination of
products of divisor classes (`RH.CMTorus.HodgeRing.hodge_classes_generated_by_divisors_all`). Three readings of the same
divisor classes are proved:
- they are the Riemann forms of grh-compact's line bundles (`hodge_classes_generated_by_line_bundles_all`);
- on `E × E` they are the Néron–Severi lattice of `CMTorus`, with the ring's cup product as its intersection form
  (`Phi_mul`, `Hdg_one_eq_Phi`);
- every state of the root that lies strictly inside the band is such a curve (`strictRoot_hodge`). This is proved for the
  supersingular network at every prime level (`network_hodge`) and for the 4D lattice at strong coupling
  (`strong_coupling_curves`).

Every statement in this note is a Lean theorem in `Vendor/Whole/Dec27/CMTorus/`, and each prints
`[propext, Classical.choice, Quot.sound]` (`docs/notes/check/EveryStateACurve.lean`). Unqualified names are in
`RH.CMTorus.HodgeRing`.

## 1. The model

`H*(Eⁿ_τ, ℂ)` is the exterior algebra `Λ n` on `dx₁ … dxₙ dy₁ … dyₙ`, with these structures (`HodgeRing.lean`):
- **Rational classes** are the `ℚ`-span of wedges of the `dxᵢ, dyᵢ` (`RatH`).
- **The Hodge decomposition** comes from `dzᵢ = τ dxᵢ + dyᵢ`: `H^{p,q}` is spanned by `dz_I ∧ dz̄_J` (`Hpq`).
- **A Hodge class** of degree `2p` is a rational class in `H^{p,p}` (`Hdg`).

Two families of classes do all the work: `Dᵢⱼ = dxᵢdyⱼ − dyᵢdxⱼ` and
`Sᵢⱼ = 2|τ|² dxᵢdxⱼ + (τ + τ̄)(dxᵢdyⱼ + dyᵢdxⱼ) + 2dyᵢdyⱼ`. Both have type `(1,1)` at every shape.

## 2. At a corner

At a CM shape, `τ + τ̄` and `|τ|²` are rational (`cm_trace_norm`). So the `Sᵢⱼ` are rational, and with the `Dᵢⱼ` they span
`H^{1,1}`, because `dzᵢ dz̄ⱼ = ½Sᵢⱼ + ½(τ − τ̄)Dᵢⱼ` (`pair_mem_span_Hdg`). Since `H^{p,p} = (H^{1,1})^p` (`Hpq_eq_pow`),
products of these classes fill every `H^{p,p}`. Descent from `ℂ` to `ℚ` (`descent`) makes the coefficients rational
(`hodge_classes_generated_by_divisors`).

## 3. Off the corners

Off the corners the `Sᵢⱼ` are not rational, and the `Dᵢⱼ` alone do not span `H^{1,1}`. The argument changes from the
torus of the complex structure to the whole `sl₂` acting on `H¹(E) = ℂ²`.

- **The `sl₂`** (`HodgeDer.lean`). An endomorphism `A` of `ℂ^{2n}` extends to a derivation `der A` of `Λ`, built from
  Mathlib's contraction (`der_mul`), and `[der A, der B] = der [A, B]` (`der_comm`). Take `E: α ↦ β`, `F: β ↦ α`,
  `H: α ↦ α, β ↦ −β`. Then `[F, E] = H`, `[H, E] = −2E`, `[H, F] = 2F` (`Fo_Eo`, `Ho_Eo`, `Ho_Fo`), and all three keep
  rational classes rational (`der_ratH`).
- **The complex structure** is `(Re τ · H + E − |τ|² F)/Im τ` (`K_e`, `K_eb`), and it kills `H^{p,p}` (`der_K_Hpq`).
- **The reduction** (`sl2_kills`). For a Hodge class `x`, the rational vectors `Hx, Ex, Fx` satisfy
  `Re τ · Hx + Ex − |τ|² Fx = 0`. Off the corners `Re τ` and `|τ|²` are not both rational (`isCM_of_rat`), and three cases
  remain:
  1. `Re τ` rational;
  2. `|τ|² = q₀ + q₁ Re τ` with `q₀, q₁` rational;
  3. `1, Re τ, |τ|²` independent over `ℚ`.

  In each, irrationality (`prim2`, `prim3`) and the three brackets give `Hx = Ex = Fx = 0`. The one factor that could
  vanish, in case 2, is `4q₀ + q₁²`. It is the discriminant of a quadratic whose value at `Re τ` is `(Im τ)² > 0`, so it
  does not vanish.
- **The first fundamental theorem for `SL₂` on `⋀(ℂ² ⊗ ℂⁿ)`** (`fft`). Every `sl₂`-invariant is a polynomial in the
  `Dᵢⱼ`. The induction is on `n`, through the highest-weight vectors: if `Fy = 0` and `Hy = ky`, then
  `y ∈ span(α_I) · ℂ[D]` (`fft_cov`).
  - The new pair `αₙ, βₙ` splits `y = y₀ + αₙy₁ + βₙy₂ + αₙβₙy₃` uniquely (`dec_exists`, `dec_eq_zero`).
  - On this form `F` and `H` act by explicit formulas (`Fo_dec`, `Ho_dec`).
  - The middle term closes by `αₙE(α_J) − |J|βₙα_J = D_{j₀n}α_{J'} − α_{j₀}(…)` (`pol`).
  - Highest-weight vectors of negative weight vanish (`neg_weight_zero`), because `F Eʲ⁺¹ y = (j+1)(k−j) Eʲ y` and
    eigenvectors of distinct eigenvalues are independent in the finite-dimensional `Λ n`.
  - The grading puts an invariant of degree `2p` in `(span D)^p` (`Dalg_homog`).
- **Off the corners**, every Hodge class is a rational combination of products of the `Dᵢⱼ` (`hodge_noncm`), and `Hdg¹`
  is their span (`Hdg_one_noncm`).

## 4. The divisor classes are line bundles, and the point class is grh-compact's

- **Line bundles** (`HodgeRingTheta.lean`). grh-compact's complex abelian varieties carry a line bundle as an
  Appell–Humbert datum: a form `B` with `Re B` symmetric and a semicharacter `χ` (`IsAppellHumbert`). The class is the
  Riemann form `Im(B − Bᵀ)/2π`, read in `dx, dy` (`riemannClass`).
  - `Re B` symmetric is the `(1,1)` condition (`riemannForm_I_smul`, `riemannClass_mem_Hpq`).
  - The semicharacter forces integrality (`riemannForm_int_of_isAppellHumbert`).
  - So every Appell–Humbert datum on `Eⁿ_τ` has a Hodge class (`riemannClass_mem_Hdg_of_isAppellHumbert`).
- **Hermitian pairs.** The Hermitian pair `w ūₖvₗ + w̄ ūₗvₖ` has class `(Im w/2π)Sₖₗ − (Im τ Re w/π)Dₖₗ`
  (`riemannClass_hermPair`). So each `Dₖₗ` is a line-bundle class at every shape (`Dset_subset_formClasses`).
  - At a corner, `Hdg¹` is exactly the set of such classes (`Hdg_one_eq_formClasses`).
  - At every shape, the Hodge ring is generated by them (`hodge_classes_generated_by_line_bundles_all`).
- **The point class** (`HodgeRingGrh.lean`). grh-compact's Hodge coefficient at the test pair `(ℂ, ℂ²ⁿ)` is the ring `Λ n`
  itself (`exteriorAlg_test`). The point class `∏ dxᵢdyᵢ` is `±` its top `formBasis` element (`pointClass_eq_formBasis`).
  The point class is also a product of `n` divisor classes (`pointClass_eq_prod`), by the same product rule that gives
  grh-compact's `cl(z) × cl(w) = cl(z, w)` (`formBasis_mul_disjoint`).

## 5. `E × E`: the lattice is the ring

`CMTorus` models `NS(E_τ × E_τ)` as `End ⊕ U` with the form `ns (|τ|²) (2 Re τ) 1`. This is the form whose Hodge index
gives the Weil bound (`RH.CMTorus.HodgeLocus.hodgeHyp_tau`, `weil_tau`), and on which Tom's Frobenius graphs of `C × C`
were read (`graph_powers_numbers`, `ramanujan_of_end`). The map `Φ τ` (`HodgeNS.lean`) sends:
- the fibres to `dx₀dy₀` and `dx₁dy₁`;
- the identity endomorphism to `D₀₁`;
- `τ` to `|τ|² dx₀dx₁ + 2 Re τ dx₀dy₁ + dy₀dy₁ = (2 Re τ D₀₁ + S₀₁)/2`.

What is proved about it:
- **The cup product of the ring is the lattice's intersection form**: `Φ X · Φ Y = ns(X, Y) · pt` (`Phi_mul`).
- Every `Φ X` has type `(1,1)` (`Phi_mem_Hpq`). At a corner, `Φ` of a rational point is a divisor class (`Phi_mem_Hdg`),
  and every divisor class is a rational combination of such (`Hdg_one_eq_Phi`).
- Off the corners the divisor classes are the part of the lattice without `τ` (`Hdg_one_noncm_Phi`): rank 3, the count
  of `HodgeLocus` read from the ring.
- The Hodge index holds in the ring: a lattice class orthogonal to the ample `f₁ + f₂` has non-positive square
  (`ring_hodge_index`).

So the Weil route of the tree, `HodgeHyp` on `NS`, is the positivity of the cup product on the `(1,1)` classes of `E × E`.
On `Eⁿ` there are no further cycles: §3 says every Hodge class is a product of these.

## 6. The root, read in curves

The root (`RH.PastExtremal`) reads a state of value `l` above a vacuum as a hole of value `h = (q + 1)l/vac` at `q`, and
asks for `h² ≤ 4q` (`Band`). The hole's horizon function is the Hecke quadratic `τ² − hτ + q` (`kerrDelta_hole`). The
hole's shape is `holeShape q h = (h + i√(4q − h²))/2` (`HodgeRoot.lean`).

- **A state is in the band exactly when its shape is a root of its Hecke quadratic** (`band_iff_holeShape_root`,
  `root_iff_shapes`). It is strictly inside exactly when that root is in `ℍ` (`holeShape_im_pos`): an elliptic curve with
  `|τ|² = q` and `τ + τ̄ = h`.
- **The vacuum's shape is real** (`vacuum_shape_real`): the vacuum is the one state that is not a curve.
- **Every state of a strict root is a curve whose powers have their Hodge classes generated by divisors**
  (`strictRoot_hodge`). At a rational `q` it is CM, with `NS` of rank 4, exactly when the state's value is rational
  (`holeShape_isCM_iff`, `holeShape_nsRank`).

The three instances of the root (`HodgeJoins.lean`; `CurveState`, `CurvesAt`):

| instance | status | theorem |
|---|---|---|
| the supersingular network, every prime level, every `ℓ ≠ p` | **proved**: every state is a curve state | `network_hodge` (from `every_level_root`) |
| the odd Hecke waves, every prime | under Ramanujan–Petersson | `rp_hodge` (from `rp_iff_root`) |
| the 4D lattice | **proved** for SU(2) at `β ≤ 2/5` and every SU(N) at `β ≤ 1/14`; under the uniform gap at every `β` | `strong_coupling_curves_two`, `strong_coupling_curves`, `uniformGap_curves` |

## 7. The other joins

- **The fabric.** A hole's shape is the fabric's attractor point (`holeShape_eq_attractor`, by `rfl` with
  `RH.FabricEntropy.attractor`).
- **Over-extremal holes.** A hole is over-extremal exactly when its shape is in `ℍ` (`overExtremal_iff_shape`).
- **Integer holes, `s² < 4n`** (`attractor_hodge`), are CM corners: `NS` of rank 4, with the `Sᵢⱼ` divisor classes on every
  power. These are the points that carry Eichler's elliptic terms (`eichler_terms_on_locus`).
- **The Gowdy torus.** At every point of every Gowdy metric, the metrics of Root II, the powers of the symmetry torus have
  their Hodge classes generated by divisors (`gowdy_hodge`). `NS` has rank 4 exactly where the shape is imaginary
  quadratic, and those points are dense (`gowdy_locus_dense`).
- **Turok's universes.** The Legendre curves of `x = 3`, `x = 0` and `x = 9/2` are the curves of `ρ` and `i`, where the
  `Sᵢⱼ` are divisor classes (`turok_three_hodge`, `turok_zero_hodge`, `turok_nine_halves_hodge`).
- **The SU(3) torus** is the `ρ` corner (`su3_corner_hodge`).

## What it teaches

- **The root is a statement about curves.** Both open targets say every state above the vacuum is an elliptic curve,
  and the vacuum is the one state that is not. The edge of the band is the extremal hole, where the curve degenerates to
  a real point, and its Hodge theory degenerates with it.
- **Arithmetic states are exactly the CM curves.** The extra cycles `Sᵢⱼ` appear exactly at the states of rational
  value. On `E × E` they are the graph classes of Tom's surface.
- **Rational relations decide everything off the corners.** There the Hodge classes are invariants of all of `sl₂`. Which
  case of the reduction holds is decided by the `ℚ`-linear relations among `1, Re τ, |τ|²`. Its one possible obstruction
  is positive for the same reason as the Hodge index: `(Im τ)² > 0`.
- **The positivity sits on `E × E`.** The ring's cup product on `E × E` is the lattice whose Hodge index gives the Weil
  bound. A state realised as the trace of an endomorphism satisfies the root by that index, which is why the network is
  proved. The odd Hecke waves have no such realisation in the tree, and that is exactly the open part.

## The chase

The links, each a theorem; every one is in `docs/notes/check/EveryStateACurve.lean`.

| link | theorem | file |
|---|---|---|
| corner: Hodge ring generated by divisors | `hodge_classes_generated_by_divisors` | `HodgeRing.lean` |
| derivations and their brackets | `der_mul`, `der_comm`, `Fo_Eo`, `Ho_Eo`, `Ho_Fo` | `HodgeDer.lean` |
| complex structure kills `H^{p,p}` | `der_K_Hpq` | `HodgeDer.lean` |
| off the corners, Hodge classes are `sl₂`-invariant | `sl2_kills` | `HodgeSl2.lean` |
| negative weights vanish | `neg_weight_zero` | `HodgeFFT.lean` |
| decomposition over the new pair | `dec_exists`, `dec_eq_zero` | `HodgeStep.lean` |
| polarization | `pol` | `HodgeInv.lean` |
| first fundamental theorem | `fft` | `HodgeInv.lean` |
| off the corners, generated by the `Dᵢⱼ` | `hodge_noncm` | `HodgeInv.lean` |
| every shape | `hodge_classes_generated_by_divisors_all` | `HodgeInv.lean` |
| Appell–Humbert data are Hodge classes | `riemannClass_mem_Hdg_of_isAppellHumbert` | `HodgeRingTheta.lean` |
| at a corner `Hdg¹` = line-bundle classes | `Hdg_one_eq_formClasses` | `HodgeRingTheta.lean` |
| every shape, generated by line bundles | `hodge_classes_generated_by_line_bundles_all` | `HodgeAllShapes.lean` |
| point class = grh-compact's top wedge | `pointClass_eq_formBasis` | `HodgeRingGrh.lean` |
| cup product = `ns` | `Phi_mul` | `HodgeNS.lean` |
| `Hdg¹(E×E)` = `NS ⊗ ℚ` at a corner | `Hdg_one_eq_Phi` | `HodgeNS.lean` |
| Hodge index in the ring | `ring_hodge_index` | `HodgeNS.lean` |
| band ⟺ shape is a root | `band_iff_holeShape_root` | `HodgeRoot.lean` |
| strict root ⟹ curves with Hodge generation | `strictRoot_hodge` | `HodgeRoot.lean` |
| rank 4 ⟺ rational state | `holeShape_nsRank` | `HodgeRoot.lean` |
| network, proved | `network_hodge` | `HodgeJoins.lean` |
| waves, under Ramanujan–Petersson | `rp_hodge` | `HodgeJoins.lean` |
| lattice, proved at strong coupling | `strong_coupling_curves` | `HodgeJoins.lean` |
| lattice, under the gap | `uniformGap_curves` | `HodgeJoins.lean` |
| fabric, holes, Gowdy, corners | `holeShape_eq_attractor`, `overExtremal_iff_shape`, `attractor_hodge`, `gowdy_hodge`, `turok_three_hodge`, `su3_corner_hodge` | `HodgeJoins.lean` |

## What is not proved

- **The model's identity with the manifold.** That `Λ n` with `Hpq` is the cohomology of the complex manifold `Eⁿ_τ`,
  with its Hodge decomposition, is cited, not proved. No Lean on disk computes `H*(Eⁿ)` as a ring.
- **Sections of the line bundles.** That each Appell–Humbert form is a line bundle with sections needs a semicharacter for
  each form, which was not constructed.
- **Deuring lifts.** That the curve of a rational state is the canonical lift of the reduction of an elliptic curve over
  `ℚ` is Deuring's theorem, cited.
- **The two open roots.** Neither open root is made easier. For the waves the root is Ramanujan–Petersson. For the gauge
  field the curves are a reading of the band, with no arithmetic, because `q` is not arithmetic there.
- **Other abelian varieties.** General abelian varieties are not treated. OpenAI's result 032 covers the CM ones; its Lean
  is not on disk.
