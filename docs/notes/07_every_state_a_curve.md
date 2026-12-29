# Every state above the vacuum is an elliptic curve

Written 2026-12-27. Tom: "Prove it on Eⁿ", "Write the non-CM case", "how does it write to everything else? we have a
lot", "make all the connections please, prove chase, and then write it up", "what else does it unlock", "it arhtium with
teh galois, frobiene and all the communicaite addivitiy", "join it all up".

**Where it sits.** This is the quadratic `X² − λX + q` of the [README](README.md) read once more, now as an elliptic
curve. Its root in the upper half-plane is the shape `τ` of a torus `E_τ = ℂ/(ℤτ + ℤ)`. Note 6 ([the
corners](06_the_corners.md)) found the extra symmetry of that torus at the CM shapes. This note finds every algebraic
cycle on every power of it. It then shows that the root of the proof, "every state above the vacuum is past extremal",
says every such state *is* such a torus.

## The result

For every shape `τ` off the real line and every `n`, every Hodge class on `Eⁿ_τ` is a rational combination of
products of divisor classes (`RH.CMTorus.HodgeRing.hodge_classes_generated_by_divisors_all`). Three readings of the same
divisor classes are proved:
- they are the Riemann forms of grh-compact's line bundles (`hodge_classes_generated_by_line_bundles_all`);
- on `E × E` they are the Néron–Severi lattice of `CMTorus`, with the ring's cup product as its intersection form
  (`Phi_mul`, `Hdg_one_eq_Phi`);
- every state of the root that lies strictly inside the band is such a curve (`strictRoot_hodge`). This is proved for
  the supersingular network at every prime level (`network_hodge`) and for the 4D lattice at strong coupling
  (`strong_coupling_curves`).

Frobenius is read the same way. For every ordinary elliptic curve over a finite field, Frobenius acts on the cohomology
of each power as a CM corner. Its Tate classes are the Hodge classes of that corner, so Tate's theorem holds for every
power (`tate_ordinary`, §8).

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

At a CM shape, `τ + τ̄` and `|τ|²` are rational (`cm_trace_norm`). So the `Sᵢⱼ` are rational, and with the `Dᵢⱼ` they
span `H^{1,1}`, because `dzᵢ dz̄ⱼ = ½Sᵢⱼ + ½(τ − τ̄)Dᵢⱼ` (`pair_mem_span_Hdg`). Since `H^{p,p} = (H^{1,1})^p`
(`Hpq_eq_pow`), products of these classes fill every `H^{p,p}`. Descent from `ℂ` to `ℚ` (`descent`) makes the
coefficients rational (`hodge_classes_generated_by_divisors`).

## 3. Off the corners

Off the corners the `Sᵢⱼ` are not rational, and the `Dᵢⱼ` alone do not span `H^{1,1}`. The argument changes from the
torus of the complex structure to the whole `sl₂` acting on `H¹(E) = ℂ²`.

- **The `sl₂`** (`HodgeDer.lean`). An endomorphism `A` of `ℂ^{2n}` extends to a derivation `der A` of `Λ`, built from
  Mathlib's contraction (`der_mul`), and `[der A, der B] = der [A, B]` (`der_comm`). Take `E: α ↦ β`, `F: β ↦ α`,
  `H: α ↦ α, β ↦ −β`. Then `[F, E] = H`, `[H, E] = −2E`, `[H, F] = 2F` (`Fo_Eo`, `Ho_Eo`, `Ho_Fo`), and all three keep
  rational classes rational (`der_ratH`).
- **The complex structure** is `(Re τ · H + E − |τ|² F)/Im τ` (`K_e`, `K_eb`), and it kills `H^{p,p}` (`der_K_Hpq`).
- **The reduction** (`sl2_kills`). For a Hodge class `x`, the rational vectors `Hx, Ex, Fx` satisfy `Re τ · Hx + Ex −
  |τ|² Fx = 0`. Off the corners `Re τ` and `|τ|²` are not both rational (`isCM_of_rat`), and three cases remain:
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
- **The point class** (`HodgeRingGrh.lean`). grh-compact's Hodge coefficient at the test pair `(ℂ, ℂ²ⁿ)` is the ring `Λ
  n` itself (`exteriorAlg_test`). The point class `∏ dxᵢdyᵢ` is `±` its top `formBasis` element
  (`pointClass_eq_formBasis`). The point class is also a product of `n` divisor classes (`pointClass_eq_prod`), by the
  same product rule that gives grh-compact's `cl(z) × cl(w) = cl(z, w)` (`formBasis_mul_disjoint`).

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

So the Weil route of the tree, `HodgeHyp` on `NS`, is the positivity of the cup product on the `(1,1)` classes of `E ×
E`. On `Eⁿ` there are no further cycles: §3 says every Hodge class is a product of these.

## 6. The root, read in curves

The root (`RH.PastExtremal`) reads a state of value `l` above a vacuum as a hole of value `h = (q + 1)l/vac` at `q`, and
asks for `h² ≤ 4q` (`Band`). The hole's horizon function is the Hecke quadratic `τ² − hτ + q` (`kerrDelta_hole`). The
hole's shape is `holeShape q h = (h + i√(4q − h²))/2` (`HodgeRoot.lean`).

- **A state is in the band exactly when its shape is a root of its Hecke quadratic** (`band_iff_holeShape_root`,
  `root_iff_shapes`). It is strictly inside exactly when that root is in `ℍ` (`holeShape_im_pos`): an elliptic curve
  with `|τ|² = q` and `τ + τ̄ = h`.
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
- **Integer holes, `s² < 4n`** (`attractor_hodge`), are CM corners: `NS` of rank 4, with the `Sᵢⱼ` divisor classes on
  every power. These are the points that carry Eichler's elliptic terms (`eichler_terms_on_locus`).
- **The Gowdy torus.** At every point of every Gowdy metric, the metrics of Root II, the powers of the symmetry torus
  have their Hodge classes generated by divisors (`gowdy_hodge`). `NS` has rank 4 exactly where the shape is imaginary
  quadratic, and those points are dense (`gowdy_locus_dense`).
- **Turok's universes.** The Legendre curves of `x = 3`, `x = 0` and `x = 9/2` are the curves of `ρ` and `i`, where the
  `Sᵢⱼ` are divisor classes (`turok_three_hodge`, `turok_zero_hodge`, `turok_nine_halves_hodge`).
- **The SU(3) torus** is the `ρ` corner (`su3_corner_hodge`).

## 8. The arithmetic: Frobenius and Galois

`HodgeTate.lean`, `HodgeTateCurves.lean`.

**Frobenius is a corner.** Frobenius of trace `a` and degree `q` acts on `H¹(Eⁿ)` by `αᵢ ↦ βᵢ`, `βᵢ ↦ −q αᵢ + a βᵢ`
(`frob`). It acts on the ring by the algebra map this induces (`Fr`). The map is multiplicative, so a product of
eigenvectors is an eigenvector. Put `π = holeShape q a = (a + i√(4q − a²))/2`. This is the Frobenius root, and it is
also the shape of the hole of value `a` at `q` in §6. With `τ = π − a`:
- `dz = τ dx + dy` and `dz̄` are eigenvectors, with eigenvalues `π` and `π̄` (`frob_e`, `frob_eb`);
- so Frobenius acts on `H^{p,q}_τ` by `π^p π̄^q` (`Fr_Hpq`);
- `τ` is a root of `τ² + aτ + q`, so the shape is always a CM corner (`frob_shape_isCM`).

**The additive half.** Every class of degree `m` is a sum of classes of the types `(s, m − s)` (`ext_le_PSum`).
- Frobenius scales the type `(s, 2k − s)` by `π^s π̄^{2k−s}`.
- When no power of `π/π̄` is one, that eigenvalue is `q^k` only at `s = k`.
- Eigenspaces of distinct eigenvalues are independent. So a Tate class, a rational `x` with `Fr x = q^k x`, has type
  `(k, k)` (`tate_mem_Hpq`).

So the Tate classes are the Hodge classes of the shape `π − a` (`tateCl_eq_Hdg`).

**Tate's theorem for `Eⁿ` over `𝔽_q`** (`tate_classes_generated_by_divisors`). Every Tate class is a rational
combination of products of Tate classes of degree 2, the divisor classes. It is the corner theorem of §2 at the shape
`π − a`.

**On the tree's curves** (`HodgeTateCurves.lean`). Hasse puts every elliptic curve over a finite field in the band:
`a² ≤ 4q` (`RH.FreyStitch.hasse_bound`, from P2M's `hasse_elliptic_curve` on the FLT tree's `traceOfFrobenius`).
- **The count is read off the model.** Every layer of the tower has `#W(𝔽_{qᵐ}) = qᵐ + 1 − (πᵐ + π̄ᵐ)`
  (`card_tower_shape`). This is the alternating sum of the powers of the Frobenius eigenvalues on `H⁰`, `H¹`, `H²`.
- **Ordinary curves.** Take a trace prime to `q`.
  - It is strictly inside the band (`strict_of_coprime`).
  - No power of `π/π̄` is one (`hgen_of_coprime`): `π^d = π̄^d` would make the Lucas number `U_d(a, q)` vanish, but
    `U_d` is prime to `q` (`RH.LucasDiophantine.isCoprime_lucasU_Q`).
- **So every ordinary elliptic curve over a finite field satisfies Tate's theorem for all its powers in the model**
  (`tate_ordinary`). Its Tate classes are the Hodge classes of a CM torus (`tate_ordinary_eq_Hdg`).
- **The supersingular trace `a = 0` is the boundary.** There `π² = π̄²` (`hgen_zero_fails`): a power of Frobenius is a
  scalar, and every class of even degree becomes Tate over an extension.

**The Frey curve and abc.** The Frey curve of `A + B = C` is `E_{A,B} : y² = x(x − A)(x + B)` (`RH.FreyStitch.freyAB`),
with `Δ = 16 (ABC)²`.
- **It is elliptic modulo an odd prime exactly off `ABC`** (`frey_isElliptic_iff`).
- **At every such prime its Frobenius is a CM corner.** `a_p² < 4p` strictly (`RH.FreyStitch.freyAB_matter`: equality
  would make `p` a square), so `dz`, `dz̄` of the shape `π − a_p` are eigenvectors and the shape is CM (`frey_corner`).
  The count of every layer of its tower is read off the model (`frey_card_shape`).
- **Tate's theorem at every ordinary prime.** The supersingular primes are the zeros of Deuring's polynomial
  (`RH.FreyStitch.apOfModel_freyAB_dvd_iff`). At every odd prime off `ABC` and off `deuring ((p − 1)/2) A B`, Tate's
  theorem holds for all powers of `E_{A,B}` (`frey_tate_deuring`). At `p ≥ 5` the condition is `a_p ≠ 0`
  (`frey_tate_of_ne_zero`).
- **At the primes of `ABC` the curve leaves the corners.** It collapses to the node `y² = x²(x + c)`
  (`RH.FreyCollapse.frey_node_mod_p`). In the split case its smooth points are the multiplicative group
  (`RH.FreyCollapse.freyAB_split_units`), and `a_p = 1 + ε` (`RH.FreyCollapse.apOfModel_frey_bad`).
- **abc bounds the discriminant by the primes off the corners** (`abc_frey_corners`). abc is proved in the tree
  (`RH.AbcRow.conjecture`), and through `RH.FreyStitch.freyDiscSzpiro` it gives `|Δ(E_{A,B})| ≤ K rad(ABC)^{6+ε}`.
  `rad(ABC)` is the product of the primes where the curve is not a corner, times at most `2`.

So abc is a statement about where the Frey curve leaves the corners. `16 (ABC)²` counts those primes with
multiplicity, `rad(ABC)` counts them once, and the first is bounded by a power of the second.

**Galois** (`sl2_invariant_rational`). Let `x` be a rational class of degree `2k` killed by `F` and `H`. Then `x` is a
rational combination of products of `k` of the `Dᵢⱼ`. This is the shape of the Galois argument for a curve without CM
over a number field:
- Serre's open image theorem (cited; no Lean on disk states it) puts `sl₂` inside the Lie algebra of the `ℓ`-adic
  Galois image;
- so a Tate class is an `sl₂`-invariant;
- the invariants are the polynomials in the `Dᵢⱼ` (`fft`).

It is §3 with Galois in place of the complex structure.

## 9. One Frobenius

`HodgeTateJoins.lean`. Tom: "join it all up". The model's Frobenius of §8 is the Frobenius of every other part of the
tree.

- **The corner torus has complex multiplication by Frobenius** (`root_mem_endSet`). `π · 1 = τ + a` and `π · τ = −q` are
  periods of `ℤτ + ℤ`, `τ = π − a`: the Deuring lift, in the model. The model's Frobenius is the pullback of
  multiplication by `π` (`frob_pullback`), and it satisfies `X² − aX + q` (`frob_quadratic`).
- **Tate's theorem for `E × E` is the Néron–Severi lattice** (`tate_two_eq_NS`). The Tate classes of degree 2 are the
  rational points of `CMTorus`'s `NS = End ⊕ U` under `Φ` (§5). The cup product is `ns(q, −a, 1)`, which on
  `End = ℤ + ℤτ` is the norm `x² − axy + qy²` of `ℤ[π]`.
- **FLT's isogeny degree is the norm of the corner** (`deg_frob_line`, `deg_eq_normSq`). For an elliptic curve over a
  finite field, FLT's degree on `ℤ[π]` is `d(m + nπ) = m² + mnt + n²q = |m + n·holeShape q t|²`, with `t` the degree
  trace of `WeilPos`. FLT's positivity of `d` gives Hasse for `t` by the Weil route (`WeilPos.frobeniusTrace_sq_le`).
  It is the positivity of the norm on the corner, the Hodge index of §5.
- **The Galois Frobenius** (`RH.FreyStitch.LAdicTrace`, `RH.FreyStitch.TateModule`).
  - Over `𝔽_p` the degree trace is strictly inside the band, since `4p` is not a square (`galois_strict`). Its corner is
    CM, with `π` as an endomorphism (`galois_corner`).
  - On `E[ℓ]`, where Frobenius is not a scalar, there is a basis in which the Galois Frobenius has the model's formulas
    `α ↦ β`, `β ↦ −pα + tβ` (`galois_companion`).
  - On the Tate module, `σ² − tσ + p = 0` (`frobenius_quadratic_tate`), the relation of `frob_quadratic`.
  - Where `p ∤ t`, Tate's theorem holds in the model for the Galois Frobenius's own trace (`galois_tate`).
  - **The degree trace is the point-count trace**, `t = a_p`, with no hypothesis
    (`RH.FrobeniusCount.frobeniusTrace_eq_traceOfFrobenius`). So `#Fix(π) = d(1 − π)` (`card_fixed_eq_deg`), and
    Frobenius satisfies `π² − a_p π + p = 0` on `W(k)` and on `T_ℓ` with the companion basis on `E[ℓ]`
    (`frobenius_charPoly_ap`, `frobenius_quadratic_tate_ap`, `galois_companion_ap`). The proof needs no separability:
    kernels are at most degrees (`card_ker_le_of_xRep`), and `ker(1 − π)`, `ker(1 − π²)` are the points over `𝔽_p` and
    `𝔽_{p²}`.
- **The Hodge filtration and Banach's fixed points** (`Dec28/FrobeniusCount/UnitRoot.lean`).
  - At an ordinary prime the unit root of Frobenius is a Banach fixed point: `x ↦ a − p/x` contracts the unit sphere
    of `ℚ_p` by `1/p`, and its fixed point is the unique root of `X² − aX + p` of norm `1`. The other root has norm
    `1/p` (`unit_root`).
  - So the Newton slopes are `0` and `1`, the Hodge numbers `h^{1,0} = h^{0,1} = 1`: Mazur's Newton polygon meets the
    Hodge polygon exactly at the ordinary curves (`ordinary_iff_unit_root`). The supersingular slope is `1/2`
    (`supersingular_slope`).
  - At a prime of `ABC` the Frey curve has `|j|_p > 1` (`frey_norm_j`). So its Tate parameter, the Banach fixed point of
    FLT's `jInversionStep`, exists (`frey_tateParameter`). The node of §8 is its reduction.
- **`F¹` and the slopes** (`Dec28/FrobeniusCount/HodgeSlope.lean`). Frobenius generates `ℤ[ω]`, `ω² = aω − p`. Over it
  the companion Frobenius has the universal `F¹` line, the eigenline of `ω` (`universal_F1`), and its conjugate, the
  eigenline of `ω̄ = a − ω` (`universal_gr0`).
  - The complex embedding `ω ↦ π` (the root with `Im π > 0`, `hodge_unique`) sends them to `dz` and `dz̄`:
    `F¹ = H^{1,0}` (`complex_F1`).
  - The slope-1 embedding `ω ↦ w = p/u` (the one with `‖ψ ω‖ < 1`, `slope_one_unique`) sends `F¹` to a line on which
    Frobenius is `p · u⁻¹` with `‖u⁻¹‖ = 1`: **Frobenius is divisible by `p` on `F¹`** (`frobenius_F1_divisible`). On the
    conjugate line it is the unit `u` (`frobenius_gr0_unit`).
  - On `H^{s,t}` Frobenius acts by the image of `ω^s ω̄^t`, whose slope-1 image has norm `p^{−s}`
    (`frobenius_Hpq_slope`). So on `F^i` it is divisible by `p^i`: Mazur's theorem in the model, with the Newton and
    Hodge polygons equal.
- **The `ℓ`-adic Frobenius** (`Dec28/FrobeniusCount/TateTrace.lean`). On the FLT tree's Tate module `T_ℓ`, free of
  rank two over `ℤ_ℓ`, the Galois Frobenius satisfies `σ² − a_p σ + p = 0` (`tate_frobenius_quadratic`). With FLT's
  `det = p` and Cayley–Hamilton, `tr(σ | T_ℓ) = a_p` for every prime `ℓ ≠ p` (`trace_frobenius_tateModule`). So the
  characteristic polynomial of Frobenius on `T_ℓ` is `X² − a_p X + p`: integral, independent of `ℓ`, and that of the
  model's `frob`.
- **The Satake angle.** No power of `π/π̄` is one exactly when no Lucas number `U_d(a, q)` vanishes
  (`hgen_iff_lucasU`). At `a = 2√q cos θ` this says no `sin dθ` vanishes, i.e. `θ/π` is irrational (`hgen_iff_angle`,
  through `RH.LucasDiophantine.lucasU_rotation`). So the Frobenius angle of every ordinary elliptic curve over a finite
  field is an irrational multiple of `π` (`ordinary_angle`, on `RH.FreyStitch.spin_angle`).
- **The root's states are Frobenius roots** (`state_frobenius`). A state of value `h` at `q`, strictly inside the band,
  has its shape as the eigenvalue of the model's Frobenius of trace `h`. This holds at every state of the supersingular
  network at every prime level (`network_frobenius`).

So there is one Frobenius:
- its root `π` is the shape of a hole;
- it is complex multiplication on the corner torus;
- in a cyclic basis its matrix is the Galois Frobenius on `E[ℓ]`;
- its degree form is the norm of the corner;
- its angle is the Satake angle;
- its Tate classes are the Néron–Severi lattice.

## 10. The hole is cohomology

`Vendor/Whole/Dec28/OneFrobenius/` (`RH.OneFrobenius`). Tom: "you're not specultaing enough look at where we are", "go ham
claude its candy land here".

The root reads a state as a hole whose horizons are half the roots of `z² − λz + q`
(`RH.HeckeHoles.kerrDelta_hole_eq_zero_iff`, December 18). Those roots are Frobenius eigenvalues, one degree of cohomology
each (`HoleCohomology.lean`):
- **The vacuum is `H⁰ ⊕ H²`.** Its horizon function is `(r − ½)(r − q/2)` (`vacuum_kerrDelta`, `step_vacuum_kerrDelta`):
  half of `1` and `q`, the eigenvalues of Frobenius on `H⁰` and on `H^{1,1}` of the model curve (`vacuum_frobenius`).
- **A state is `H¹`.** Inside the band the horizon function is `(r − π/2)(r − π̄/2)` over `ℂ` (`hole_kerrDelta_complex`),
  with `π` and `π̄` the eigenvalues on `dz` and `dz̄` (`RH.OneFrobenius.state_frobenius`).
- **The count is the mass the state lacks.** `#W(𝔽_{pⁿ}) = 4(M_vac − M_state)` at `q = pⁿ` (`count_eq_mass_deficit`,
  December 25's `RH.CurveZeta.count_eq` read in holes). On the Tate module `#W(𝔽_{pⁿ}) = 1 − tr(σⁿ | T_ℓ) + det(σⁿ | T_ℓ)`
  (`lefschetz_tate_pow`): the vacuum's two horizons, doubled, are the `H⁰` and `H²` terms.
- **Every curve over `𝔽_p` is a strict root** (`trace_sq_lt`, `curve_strictRoot`). Over `𝔽_{pⁿ}` it is a root at `q = pⁿ`
  (`curve_root_pow`). A supersingular curve reaches the edge at `q = p²` (`supersingular_edge`): the supersingular curves
  are the extremal holes.

**The `Sym^k` stalks** (`SymStalk.lean`). TauSheaf's summand `h₁₀(a_E, q)` is the trace of Frobenius on the stalk of
`Sym¹⁰ R¹π_*ℚ_ℓ` at `E`. It is computed on the curve three ways:
- on `T_ℓ`: `h_{k+2}(a_p, p) = tr(σ^{k+2} | T_ℓ) + p·h_k(a_p, p)` (`symStalk_tate`), the virtual decomposition
  `Sym^{k+2} = ψ^{k+2} + det ⊗ Sym^k` (`symTrace_add_two`);
- from point counts: `h₁₀(a_p, p) = Σ_{j<5} pʲ(p^{10−2j} + 1 − #W(𝔽_{p^{10−2j}})) + p⁵` (`sym10_counts`);
- on the Kuga–Sato classes `dz₁ ∧ … ∧ dz_s ∧ dz̄_{s+1} ∧ … ∧ dz̄_{s+t}` of `E^{s+t}`: each is nonzero
  (`ksClass_ne_zero`), Frobenius acts on it by `π^s π̄^t` (`Fr_ksClass`) of size `q^{(s+t)/2}` (`kugaSato_pure`), and the
  eigenvalues over `s + t = k` sum to `h_k` (`kugaSato_trace`). For a curve over `𝔽_p` at `k = 10` this is TauSheaf's
  summand, each of the eleven eigenvalues of size `p⁵` (`sym10_model`).

**The legs** (`Legs.lean`). At every good prime of a curve over `ℤ` the tree has the local data of a leg: the étale trace
`a_p` and determinant `p` for every `ℓ ≠ p` (`local_legs`; for the Frey curve `frey_local_legs`), and at an ordinary
prime the crystalline slopes `0` and `1` and the degree `log p` (`leg_degree`). The degree `log p` is also the logarithm
of the `ℓ`-adic determinant and the weight `Λ(p^m)` of the explicit formula (`one_degree`). That the legs glue to a
representation of `Gal(ℚ̄/ℚ)` is named, not proved: `LegsGlue`, and `FreyHasGaloisRep A B` is `LegsGlue (freyAB A B)`
(`freyHasGaloisRep_iff`).

**Correction to §9.** The trace half of `trace_frobenius_tateModule` was already in the Fermat tree
(`WeierstrassCurve.trace_frobenius_tateModule_eq_card_add_one_sub`), and `RH.CurveZeta` (December 25) has it for every
power of Frobenius, with the point count over every `𝔽_{pⁿ}`. §9's proof is a second route. `no_freyPackage` takes no
Galois input: it is unconditional through OpenAI's Beal (`RH.BealBridge.no_freyPackage`); `FreyHasGaloisRep` is the
hypothesis of `freyGaloisRep_supersingular` only.

## What it teaches

- **The root is a statement about curves.** Both open targets say every state above the vacuum is an elliptic curve,
  and the vacuum is the one state that is not. The edge of the band is the extremal hole, where the curve degenerates to
  a real point, and its Hodge theory degenerates with it.
- **Arithmetic states are exactly the CM curves.** The extra cycles `Sᵢⱼ` appear exactly at the states of rational
  value. On `E × E` they are the graph classes of Tom's surface.
- **Rational relations decide everything off the corners.** There the Hodge classes are invariants of all of `sl₂`.
  Which case of the reduction holds is decided by the `ℚ`-linear relations among `1, Re τ, |τ|²`. Its one possible
  obstruction is positive for the same reason as the Hodge index: `(Im τ)² > 0`.
- **The positivity sits on `E × E`.** The ring's cup product on `E × E` is the lattice whose Hodge index gives the Weil
  bound. A state realised as the trace of an endomorphism satisfies the root by that index, which is why the network is
  proved. The odd Hecke waves have no such realisation in the tree, and that is exactly the open part.
- **Frobenius is a corner.** The Frobenius root of a curve over `𝔽_q` is the hole's shape, and the torus it defines is
  always CM. Arithmetic Frobenius plays the part of the complex structure, with `π` in place of `i`. Tate's theorem for
  `Eⁿ` is the Hodge theorem at that corner, and Hasse is the band. Two halves do the work: Frobenius is multiplicative
  on the ring, and the ring is the sum of its types. The reading breaks only at the supersingular curves, where a power
  of Frobenius is a scalar.
- **One Frobenius.** The model's Frobenius, the Galois Frobenius on `E[ℓ]` and `T_ℓ`, complex multiplication on the
  corner torus, the Satake angle and the root's states are one object. The positivity behind Hasse reads the same three
  ways: FLT's degree, the norm of the corner torus, and the Hodge index of `E × E`.
- **The hole is cohomology.** The vacuum of the root is `H⁰ ⊕ H²` and a state is `H¹`: the vacuum's horizons are half of
  `1` and `q`, a state's half of `π` and `π̄`, and the number of points of the curve is the vacuum's trace minus the
  state's, four times the mass the state's hole lacks. The supersingular curves are the extremal holes over `𝔽_{p²}`.
  Every proved instance of the root has one input, that the step's roots occur in cohomology (`InCohomology`,
  `RH.GLnPolarized.WeilRoots`); the two open instances, the Maass waves and the 4D lattice at weak coupling, are the steps with no
  variety behind them.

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
| `sl₂`-invariant rational classes are polynomials in the `Dᵢⱼ` | `sl2_invariant_rational` | `HodgeTate.lean` |
| `dz`, `dz̄` are Frobenius eigenvectors | `frob_e`, `frob_eb` | `HodgeTate.lean` |
| Frobenius on `H^{p,q}` is `π^p π̄^q` | `Fr_Hpq` | `HodgeTate.lean` |
| every class is a sum over types | `ext_le_PSum` | `HodgeTate.lean` |
| a Tate class has type `(k, k)` | `tate_mem_Hpq` | `HodgeTate.lean` |
| Tate classes = Hodge classes at `π − a` | `tateCl_eq_Hdg` | `HodgeTate.lean` |
| Tate's theorem for `Eⁿ` over `𝔽_q` | `tate_classes_generated_by_divisors` | `HodgeTate.lean` |
| the count from the model's Frobenius | `card_tower_shape` | `HodgeTateCurves.lean` |
| ordinary ⟹ strict band, no root of unity | `strict_of_coprime`, `hgen_of_coprime` | `HodgeTateCurves.lean` |
| every ordinary curve over a finite field | `tate_ordinary`, `tate_ordinary_eq_Hdg` | `HodgeTateCurves.lean` |
| Frey curve elliptic mod `p` ⟺ `p ∤ ABC` | `frey_isElliptic_iff` | `HodgeTateCurves.lean` |
| Frey Frobenius is a corner; its count | `frey_corner`, `frey_card_shape` | `HodgeTateCurves.lean` |
| Frey Tate off `ABC` and Deuring | `frey_tate_deuring`, `frey_tate_of_ne_zero` | `HodgeTateCurves.lean` |
| abc on the corners | `abc_frey_corners` | `HodgeTateCurves.lean` |
| Frobenius root is CM on the corner torus; `frob` is its pullback | `root_mem_endSet`, `frob_pullback` | `HodgeTateJoins.lean` |
| Tate classes on `E × E` = `NS` with `ns(q, −a, 1)` | `tate_two_eq_NS` | `HodgeTateJoins.lean` |
| FLT's degree on `ℤ[π]` = norm of the corner | `deg_frob_line`, `deg_eq_normSq` | `HodgeTateJoins.lean` |
| Galois Frobenius: strict band, CM corner, companion basis on `E[ℓ]`, relation on `T_ℓ` | `galois_strict`, `galois_corner`, `galois_companion`, `frobenius_quadratic_tate` | `HodgeTateJoins.lean` |
| Tate for the Galois trace | `galois_tate` | `HodgeTateJoins.lean` |
| Satake angle: the hypothesis of the Tate statement ⟺ `θ/π` irrational; ordinary angles | `hgen_iff_lucasU`, `hgen_iff_angle`, `ordinary_angle` | `HodgeTateJoins.lean` |
| the root's states are Frobenius roots | `state_frobenius`, `network_frobenius` | `HodgeTateJoins.lean` |
| `t = a_p` and `#Fix(π) = d(1 − π)`, no hypothesis | `frobeniusTrace_eq_traceOfFrobenius`, `card_fixed_eq_deg` | `Dec28/FrobeniusCount/FixedPoints.lean` |
| Frobenius with `a_p` on `W(k)`, `T_ℓ`, `E[ℓ]` | `frobenius_charPoly_ap`, `frobenius_quadratic_tate_ap`, `galois_companion_ap` | `Dec28/FrobeniusCount/Joins.lean` |
| unit root by Banach; Newton slopes = Hodge numbers iff ordinary; Frey Tate parameter | `unit_root`, `ordinary_iff_unit_root`, `frey_tateParameter` | `Dec28/FrobeniusCount/UnitRoot.lean` |
| Frobenius is `p`·unit on `F¹`, a unit on `F⁰/F¹`, `p^s`·unit on `H^{s,t}` | `frobenius_F1_divisible`, `frobenius_gr0_unit`, `frobenius_Hpq_slope`, `slope_one_unique`, `complex_F1` | `Dec28/FrobeniusCount/HodgeSlope.lean` |
| the `ℓ`-adic Frobenius on `T_ℓ`: `σ² − a_p σ + p = 0`, trace `a_p`, det `p` | `tate_frobenius_quadratic`, `trace_frobenius_tateModule` | `Dec28/FrobeniusCount/TateTrace.lean` |
| vacuum `= H⁰ ⊕ H²`, state `= H¹`; count `=` mass deficit; Lefschetz on `T_ℓ` | `vacuum_kerrDelta`, `vacuum_frobenius`, `hole_kerrDelta_complex`, `count_eq_mass_deficit`, `lefschetz_tate_pow` | `Dec28/OneFrobenius/HoleCohomology.lean` |
| strict root over `𝔽_p`, root over `𝔽_{pⁿ}`, supersingular edge | `trace_sq_lt`, `curve_strictRoot`, `curve_root_pow`, `supersingular_edge` | `Dec28/OneFrobenius/HoleCohomology.lean` |
| `Sym^k` stalks on `T_ℓ`, from counts, on the Kuga–Sato classes | `symStalk_tate`, `sym10_counts`, `Fr_ksClass`, `ksClass_ne_zero`, `kugaSato_trace`, `sym10_model` | `Dec28/OneFrobenius/SymStalk.lean` |
| the legs at the good primes; one degree | `local_legs`, `frey_local_legs`, `leg_degree`, `one_degree`, `freyHasGaloisRep_iff` | `Dec28/OneFrobenius/Legs.lean` |

## What is not proved

- **The model's identity with the manifold.** That `Λ n` with `Hpq` is the cohomology of the complex manifold `Eⁿ_τ`,
  with its Hodge decomposition, is cited, not proved. No Lean on disk computes `H*(Eⁿ)` as a ring.
- **Sections of the line bundles.** That each Appell–Humbert form is a line bundle with sections needs a semicharacter
  for each form, which was not constructed.
- **Deuring lifts.** That the curve of a rational state is the canonical lift of the reduction of an elliptic curve over
  `ℚ` is Deuring's theorem, cited.
- **The two open roots.** Neither open root is made easier. For the waves the root is Ramanujan–Petersson. For the gauge
  field the curves are a reading of the band, with no arithmetic, because `q` is not arithmetic there.
- **`ℓ`-adic cohomology.** On the Tate module the Galois Frobenius has trace `a_p` and determinant `p` for every `ℓ ≠ p`
  (`RH.FrobeniusCount.trace_frobenius_tateModule`; the trace half is also the Fermat tree's
  `trace_frobenius_tateModule_eq_card_add_one_sub`), the characteristic polynomial of the model's `frob`. Not proved:
  - the isomorphism of `Λ n` with `⋀ (T_ℓ ⊗ ℚ̄_ℓ)ⁿ` as Frobenius modules (the two have the same characteristic
    polynomial with distinct roots, so it exists; it is not written);
  - any join to AxiomMath's étale cohomology (`Ports/AxiomWeil`).

  The model has rational and complex coefficients, not `ℚ_ℓ`.
- **Supersingular curves.** `hgen` excludes them. There a power of Frobenius is a scalar, and `NS(E × E)` has rank 6,
  more than `h^{1,1} = 4`, so no complex torus models it.
- **Serre's open image theorem** is cited. No Lean on disk states it.
- **Which embeddings pair.** In the model the complex embedding (`Im > 0`) and the slope-1 embedding (`‖·‖_p < 1`) are
  each canonical, and the theorems say what each does to the same universal line. That they correspond under an
  isomorphism `ℂ ≅ ℚ̄_p`, so that `F¹ = H^{1,0}` of the canonical lift is the slope-1 line, is the content of Mazur's
  comparison. Its proof, through crystalline cohomology, is not in the tree.
- **A companion basis of `T_ℓ`.** The companion basis is built on `E[ℓ]`. On `T_ℓ` the Fermat tree's
  `TateModule.basisOfCard` is a `ℤ_ℓ`-basis (`trace_frobenius_tateModule` uses it), but no companion basis of `T_ℓ` is
  constructed.
- **Eichler–Shimura.** That the network's states are Frobenius traces of curves, and not only of the model's
  Frobenius, is the hypothesis of the `WireWeil` doors.
- **Other abelian varieties.** General abelian varieties are not treated. OpenAI's result 032 covers the CM ones; its
  Lean is not on disk.
- **The legs glue.** `LegsGlue` (a continuous representation of `Gal(ℚ̄/ℚ)` with the local traces) is a named Prop. The
  action of `Gal(ℚ̄/ℚ)` on `T_ℓ(E_{ℚ̄})` and the Frobenius-equivariance of reduction are not written.
- **The Kuga–Sato variety and the sheaf `Sym¹⁰ R¹π_*ℚ_ℓ`.** Only the fibre classes in the model and the stalk traces are
  proved. The variety, the sheaf, and Weil II on the `j`-line (TauSheaf's `Sym10Sheaf`) are not.
- **The guesses not written as Lean.** That the supersingular networks' twisted Gram is a Hodge index whose limit is the
  Weil form's positivity (the decomposition `W_x = archPart + E − diagEnergy` is `RH.SerreLaw.weilForm_eq_potential`, and
  `network_bound` gives the inequality from RH). That purity at the archimedean leg of a Maass wave carries to its finite
  legs: for the waves this is `RamanujanPetersson` restated, since the archimedean purity is a clause of `RootI`.
