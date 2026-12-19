# The transfer node: what is in the tree, what is not (2026-12-19)

Tom: "Go after transfer". The record's route to `ρ_Δ` (and to the Frobenius equation of every member,
`RH.FamilyNodes.globalHolonomy_of_family_nodes`) goes through a unitary group over a CM field. These are the pieces, read
from the Lean.

## In the tree, proved (standard axioms)

- **Existence for every eigenform on a definite unitary group, every rank.** grh-compact,
  `Ports/GrhCompact/Lib/GaloisRep/Main/SphericalAllRanks.lean:16`, `sphericalCompat_std`, `#print axioms`:
  `[propext, Classical.choice, Quot.sound]`. Its statement is `SphericalCompat`
  (`Lib/GaloisRep/Main/AttachedDefs.lean:25`). It covers:
  - every CM field `E` with `WeilData`;
  - every rank `n`;
  - every weight `κ`;
  - every eigenform `f` on the standard definite space (`(stdSpace E n).forms κ`).

  For such `f` it gives:
  - an attached `r : GalRep ℓ E n`, i.e. `Gal(Ω/E) →* GL_n(ℚ̄_ℓ)`, continuous, semisimple, with characteristic
    polynomials ℓ-adically close to the Hecke polynomials at most Frobenius elements (`Attached`, `AttachedDefs.lean:16`);
  - at a spherical place, every attached `r` is unramified or crystalline, with the weights of `κ`, and the Hecke
    polynomial kills Frobenius.

  Source as cited there: Chenevier–Harris, *Construction of automorphic Galois representations II*, Thm 3.2.3. Even rank
  is reached by theta lifts. The odd-rank seed is `exists_rep_of_cuspidal_type`
  (`Main/SeedRepresentation.lean:23`, same axioms).
- **The same objects as the record.**
  - `Ω := AlgebraicClosure ℚ` (`Lib/ClassField/Places/GaloisDefs.lean:15`), so `Gal(Ω/E)` sits inside the record's
    `Field.absoluteGaloisGroup ℚ`.
  - `GalRep` has coefficients `PadicAlgCl ℓ` (`Main/LocalEmbedding.lean:15`), as `RH.Rank16Holonomy.DeligneDelta` does.
  - The CM fields carry `WeilData` (`New/Data/WeilDataOfE.lean:225`, `Parameters.instWeilDataE`).
- **Transfer between unitary groups.**
  - `exists_theta_lift_heckePoly` (`Lib/GaloisRep/EvenRank/ThetaLift.lean:26`): a form on `U(n)` lifts to `U(n + s)`
    with Hecke polynomial `P · ∏_{l<s} (X − θ_l)`.
  - `hecke_transfer_of_equivariant` (`Lib/Weil/Unramified/HeckeTransfer.lean:86`): the Eichler commutation relation
    for a unitary dual pair, `P^ρ_w(X) = ∏_{l<k} (1 − q^{l+n/2} χ_S(w) X) · P^π_{w̄}(q^{k/2} χ_S χ_T⁻¹(w) X)`.

  Both move unitary forms to unitary forms and add only the CM characters `θ_l`.

## Not in the tree

- **Base change onto a definite unitary group.** No theorem in the tree puts `Δ` (a `GL₂/ℚ` form) or an eigen-system of
  the orthogonal genus (`RH.GluedGenus`, definite `O(8k)`) onto `(stdSpace E n).forms κ` as an eigenform with the matching
  Hecke polynomials. That step is Labesse's CM base change and descent (*Changement de base CM et séries discrètes*,
  2011), with the endoscopic classification behind it: a trace-formula theorem. grh-compact cites it, and uses it only
  inside its own unitary setting.
- **No unitary-only route reaches Δ.** The theta lifts above add only Hecke characters, so starting from characters they
  cannot reach a non-CM form like `Δ`.

## The record's node is mis-normalized

`RH.GluedGenus.UnitaryTransfer` (`Definitions/Def_U64_UnitaryTransfer.lean:221`) asks for the same eigenvalue,
`b p = a p`, at split primes. The `RH.FamilyNodes` notes flagged this on paper. grh-compact's own Hecke transfer
(above) rescales the Hecke polynomial by `q^{k/2}`. Likewise the orthogonal `p`-neighbour eigenvalue carries `p^{n/2−1}`
(the photon at rank 16 is `p⁷` times the standard trace, `RH.Rank16Holonomy.N16`), while the unitary one at a split
place carries `p^{(n−1)/2}`. So the statement should be written with Hecke polynomials and their scaling, not equal
eigenvalues. `RH.ShtukaFamily.UnitaryHolonomy5040` (`ShtukaFamily.lean:511`) is a hypothesis described as
grh-compact's theorem. Its content is `sphericalCompat_std`, in grh-compact's terms.

## The two steps from here

1. **The bridge (in reach).** State `sphericalCompat_std` in the record's terms. Take a grh-compact CM field `E`,
   viewed as a subgroup `Gal(Ω/E)` of `Field.absoluteGaloisGroup ℚ`, and an eigenform `F` on the standard definite space.
   Then a continuous `ℓ`-adic representation has traces given by `F`'s Hecke polynomials at the split primes. This
   replaces the hypothesis `UnitaryHolonomy5040` with grh-compact's theorem. The transfer then becomes one input,
   correctly normalized: an eigenform `F` with the base-changed Hecke polynomials of the target system.
2. **The transfer itself.** Either formalize the base change for the case needed, or build the unitary eigenform
   explicitly. The explicit route needs:
   - a genus of definite Hermitian lattices over a grh-compact CM field (for instance `L ⊗ 𝒪_E` for the record's
     lattices);
   - its eigenforms computed;
   - one eigenform identified, at every split prime, with the base change of `Δ` or of the rank-16 matter.

   The identification at every prime is the hard part; finitely many primes do not give it.

## The bridge, started (Tom: "Start the bridge")

`Vendor/Whole/Dec18/TurokCmHartnollMp/UnitaryBridge.lean` (`RH.UnitaryBridge`, 7 theorems, standard axioms).
- **Groups:** `toAbs : Gal(Ω/E) →* Field.absoluteGaloisGroup ℚ`, injective. `omegaEquiv` identifies grh-compact's `Ω`
  with `AlgebraicClosure ℚ`.
- **Frobenius elements:** `isFrobeniusAt_of_isFrob`. A grh-compact arithmetic Frobenius at a place `A` of `Ω` over `p` is
  a record Frobenius element at `p`, the record's prime of `ℤ̄` being the centre of `A`. Algebraic integers lie in every
  place (`mem_of_isIntegral`).
- **Killing:** `exists_attached_killed`. One attached `r` from `sphericalCompat_std`, killed by the Hecke polynomial
  at every good split place.
- **Rank two:** `bridge_rank_two`, from `trace_eq_of_kill`. At a split place of prime norm `p` with Hecke polynomial
  `X² − tX + d`, `s⁻¹` is a record Frobenius element at `p` and `tr r(s) = t`, given `det r(s) = d`.

Found on the way:
- grh-compact states local-global compatibility as polynomials killing Frobenius ("without local Langlands", its
  docstring), not as equal characteristic polynomials. A kill fixes the eigenvalues but not their multiplicities.
- In rank two the determinant settles the multiplicities. In higher rank something more is needed.

**The determinant** (Tom: "Do the determinant"): `det_at_frob`.
- grh-compact's `Attached.exists_det_eq_avatar` (`Lib/GaloisRep/Main/AttachedDeterminant.lean:241`) gives
  `det r = avatar θ` for an algebraic Hecke character `θ`, with `θ(x) = (−1)ⁿ Q(0)` at every uniformiser `x` of a split
  place where `f` has Hecke polynomial `Q`.
- `avatarCompatAt_of_stablyUnram` (`Lib/GaloisRep/Main/AvatarCompatibility.lean:162`) gives, at a geometric Frobenius
  `s`, a uniformiser `x` with `X − ι θ(x)` killing the avatar. In rank one a kill is an equality.
- So `det r(s) = ι((−1)ⁿ Q(0))` at every good split place. No unramifiedness of `θ` is needed, because the clause holds
  for every uniformiser.

`bridge_rank_two'` is the rank-two bridge with no hypothesis left. Both are on the standard axioms.

Next steps of the bridge:
1. The image of `toAbs` as the record's `galE D` / `galE5040 D`, for grh-compact's fields `P.E s`.
2. Ranks above two. There a killing polynomial and the determinant fix the eigenvalues but not always their
   multiplicities.

## A route with no transfer: pseudocharacters (Tom: "Start pseudocharacters")

`Vendor/Whole/Dec18/TurokCmHartnollMp/PseudoDelta.lean` (`RH.PseudoDelta`, 5 theorems, standard axioms).
- grh-compact proves the Procesi–Taylor theorem, `exists_rep_of_pseudo`
  (`Lib/GaloisRep/Pseudocharacter/FibreSum.lean:140`): a function satisfying every polynomial identity among traces is
  the trace of a semisimple representation. It also proves `IsTraceNondeg.continuous_of_trace`
  (`SemisimpleReps.lean:159`): such a representation is continuous when its trace is.
- `eval_eq_zero_of_limit`, `exists_rep_of_trace_limit`: the identities pass to pointwise limits of traces, so a
  continuous limit of traces is a trace.
- `deligneDelta_of_trace_limit`: a continuous limit `T` of traces of 2-dimensional representations of `Gal(ℚ̄/ℚ)` with
  `T(Frob_p) = τ(p)` gives `DeligneDelta`.
- `first_approximation`: at `ℓ = 691`, the Eisenstein block `diag(1, χ¹¹)` is the first term. Its Frobenius trace
  `1 + p¹¹` is within `1/691` of `τ(p)`.

What remains is the sequence: representations whose traces approximate `τ` to every 691-adic order. Mod 691 the block
does it. Each further power of 691 needs a representation in the tree whose traces agree with `τ` to that order, on
all of `Gal(ℚ̄/ℚ)`, not only at Frobenius elements. Characters alone cannot supply it: their traces factor through the
abelianisation, and `Δ` is not CM.

## Search: the non-abelian Galois representations the tree constructs (Tom: "Search the tree")

Question: which representations, already constructed in the tree and not assumed, could supply the terms after the
Eisenstein block in `RH.PseudoDelta`'s approximating sequence for `τ`? Searched: every theorem name in `Vendor/` and
`Solutions/` (50,853), `Ports/GrhCompact`, `Ports/OpenaiErh`, the vendored FLT files, and Mathlib.

| Source | What it is | Non-abelian? | Proved or assumed |
|---|---|---|---|
| Characters: the cyclotomic character (`cyclotomicAt_vendored`, `cycZl`), `χ₄`, Dirichlet characters (`galChar`), the mod-691 character (`RH.RamanujanBlock.chiBar`), avatars of Hecke characters (grh-compact) | one-dimensional | no | proved |
| Sums and tensors of characters: the photon and doubling blocks (`RH.GaloisBlocks.repAt_*`, `RH.CayleyDickson.repAt_tower`, `hasGaloisRep_N16`, `hasGaloisRep_e8`, `hasGaloisRep_octGenus`, `RH.PseudoDelta.diagPow`) | diagonal | no | proved |
| Torsion of an elliptic curve: `galoisRepModuleEnd`, `galoisTrace` (FLT, `Vendor/FLT/Definitions/Def_EllipticCurve_FrobeniusTrace.lean`); for the Frey curve and over finite fields, trace = `a_p` mod `n` (`RH.FreyStitch`, `FrobeniusTrace.lean:164`, `LAdicTrace.lean:187`) | `GL₂(ℤ/n)`, weight 2 | yes | the action is constructed; traces proved only for those cases |
| grh-compact: `sphericalCompat_std` | `ℓ`-adic representations of `Gal(Ω/E)`, `E` CM, one for each eigenform on the definite unitary space | yes | proved |
| Everything that names `ρ_Δ`: `hasGaloisRep_mu16`, `repAt_of_deligneDelta`, `RH.RhoDelta`, `RH.MassCongruence`, `RH.FamilyNodes` | — | — | `ρ_Δ` is a hypothesis |
| OpenAI's port: `sym : AGL ι R →* GL (Mon ι d) R`, the symmetric powers in its tensor library | representations of the affine group on symmetric powers | — | proved, but not Galois representations |

Reading:
- The abelian sources cannot reach `τ`. Their traces factor through the abelianisation, and `Δ` is not CM.
- Elliptic curves cannot either. They have weight 2. Even mod 691 the match fails: an elliptic curve `E` with
  `a_p(E) ≡ τ(p) ≡ 1 + p¹¹ (mod 691)` would need a reducible `E[691]`, i.e. a rational 691-isogeny, which Mazur's theorem
  rules out.
- The one proved non-abelian `ℓ`-adic engine is grh-compact's. Using it for the sequence needs, for each `n`, a unitary
  eigenform over a CM field whose Hecke eigenvalues agree with `Δ`'s base change mod `691ⁿ`. That is the transfer again,
  in congruence form.
- The symmetric powers are where `Δ` lives classically. Eichler–Shimura: `S₁₂ ⊕ S̄₁₂ ⊕ E₁₂ ≅ H¹(SL₂(ℤ), Sym¹⁰ ℂ²)`, and
  Deligne's `ρ_Δ` is the `Δ`-part of the ℓ-adic cohomology of the Kuga–Sato variety over the modular curve (`Sym¹⁰` of the
  elliptic curve's `H¹`). The cohomology machine is in the tree, in grh-compact (next section). The modular curve as a
  proper scheme, and its Kuga–Sato variety, are not.

So both routes to `ρ_Δ` end at the same missing input: `Δ` in the cohomology of a variety the machine accepts.
- Deligne: the Kuga–Sato variety over a modular curve, with its congruence relation.
- Labesse: the transfer of `Δ` onto grh-compact's definite unitary groups, whose Kuga–Sato models are built. This works
  exactly or mod `691ⁿ`.

## The étale route (Tom: "the answer will be with étale cohomology, the Zariski set being where it vanishes")

Correction. The search above said étale cohomology of the modular curve is not in the tree, and left the impression
that the étale machine was missing. The machine is in the tree, in grh-compact, and it is how `sphericalCompat_std`
makes its representations: Deligne's construction (*Formes modulaires et représentations ℓ-adiques*, 1969, Thm 4.9)
for unitary Shimura varieties.

| Step | grh-compact (`Ports/GrhCompact/Lib/`) | What it says |
|---|---|---|
| ℓ-adic cohomology with Galois action | `ellAdicCohom`, `ellAdicCohom.galoisAction` (`Cohomology/Etale/EllAdicCohomology.lean:42, 47`) | `Vⁿ(X) = ℚ_ℓ ⊗ Hⁿ(X_Ω, ℤ_ℓ)` for any `R`-scheme `X`, built as Ext groups on test rings (torsion étale cohomology by v-descent) |
| The vanishing set | `CongruenceRelation` (`General/Geometry/LocalTerms.lean:92`) | at every point of the special fibre (where `𝔭` vanishes), `∑ mᵢ [Frob^{aᵢ} ∘ uᵢ] = 0`: there the Hecke correspondence is a sum of Frobenius graphs |
| From the vanishing set to cohomology | `ellAdicCohom.congruence_relation` (`PadicComparison/CrystallineFrobenius/CrystallineCohomology.lean:169`), `galoisAction_eq_one_of_inertia`, `isCrystalline_and_linearFrob_rel` (`:218`) | for `W`, `Y` proper over `R` with `Y` smooth (charted), a relation on special-fibre points holds for Frobenius on `Vⁿ(Y)`; inertia acts trivially; `Vⁿ(Y)` is crystalline. Generic: any proper smooth scheme |
| The variety | `Model` (`Shimura/Uniformisation/RiemannFormAdelic.lean:54`), `exists_model` (`Shimura/IntegralModel/ModelExistence.lean:26`) | integral Kuga–Sato models over the `GU(1, n−1)` Shimura varieties of a CM field (Harris–Taylor III.4, Kottwitz §5): the `ν`-fold power of the universal abelian scheme with multiplications `m α`, Hecke covers, the congruence relation at safe places |
| Definite side = Shimura variety | `sum_countTerm_marked_eq_definite` (`Shimura/TraceFormula/MarkedEqDefinite.lean:42`), `trace_definiteForms` (`Shimura/TraceFormula/DefiniteTrace.lean:33`) | Dummigan's simple trace formula: marked counts on the Shimura variety equal orbit counts on the definite Hermitian genus (`n` odd, neat level, `E⁺ ≠ ℚ`) |
| Occurrence | `ellAdicCohom.woods_hole` (`Cohomology/PointClass/GaloisRep.lean:175`), `OccursInWeight` (`General/Geometry/Lefschetz.lean:179`) | half of holomorphic Lefschetz: a Hecke eigensystem that occurs on the definite side is not killed on cohomology |
| The representation | `Model.exists_galois_rep` (`Cohomology/PointClass/GaloisRep.lean:226`), used by `exists_rep_of_cuspidal_type` (`GaloisRep/Main/SeedRepresentation.lean:23`) | the eigen-quotient of cohomology cut out by `θ`: continuous, unramified and crystalline at safe places, Hecke polynomial kills Frobenius |

So the record's `ρ` already runs this way. The Hermitian genus (definite unitary forms) feeds the étale cohomology of
the Kuga–Sato model, which gives `ρ` over `E` (`RH.RhoDelta`, `plans_2026-12-13/rho_delta/`). The twist mod 5040 is
pinned at the shell primes 2, 3, 5, 7 (`RH.ShellDoor`, `RH.ShellInertia`, `RH.FamilyNodes.twists_of_agree5040`), and
`RH.UnitaryBridge` reads the result in rank two.

### The vanishing set on the modular curve: Kronecker's congruence, proved

On the `j`-line the Hecke correspondence `T_ℓ` is the plane curve `Φ_ℓ(X, Y) = 0`. Mod `ℓ` it is the union of two
Zariski closed sets: the graph of Frobenius `X = Y^ℓ` and its transpose `Y = X^ℓ`. That is Kronecker's congruence,
`Φ_ℓ ≡ (X − Y^ℓ)(X^ℓ − Y) mod ℓ`. It is the shape of `CongruenceRelation` above on the modular curve: `T_ℓ = Fr + Ver`.
It was an open input of the record, the FLT statement `RHIntake.FLTInputs.ModularCurve_kroneckerCongruence` and the
hypothesis `hKr` of the Brandt–Ramanujan, Ogg, Čerednik–Drinfeld and mixed Eichler–Shimura doors. It is now proved
for every prime `ℓ`: `RH.KroneckerVanishing.kroneckerCongruence` (`Vendor/Whole/Dec18/TurokCmHartnollMp/KroneckerVanishing.lean`,
standard axioms). The proof has four steps:
1. FLT's `j(q^ℓ) ≡ j(q)^ℓ mod ℓ` puts the Frobenius graph on `Φ̄_ℓ = 0`.
2. FLT's symmetry `Φ_ℓ(X, Y) = Φ_ℓ(Y, X)` puts the transpose there.
3. FLT's transcendence of `j` over `𝔽_ℓ` turns both into polynomial identities.
4. A base-`ℓ` count (`K[T]` is free over `K[T^ℓ]` on `1, …, T^{ℓ−1}`) pins the second factor.

Doors (`KroneckerDoors.lean`):
- `modularCurve_kroneckerCongruence` proves the FLT input.
- `roots_kroneckerFibre_residue'` is the congruence relation on points, `T_ℓ ≡ Fr_* + Fr^*`, with no hypothesis.

In the plane the two branches meet at every `j` with `j^{ℓ²} = j`. On the curve `X₀(ℓ)` mod `ℓ` (Deligne–Rapoport;
cited) its two components cross exactly at the supersingular points, the zero set of the Hasse invariant. These are
the record's Brandt cells (`Vendor/Nov01/Brandt167Isogeny.lean`: `B₂(167)` is the `Φ₂`-correspondence on the 15
supersingular `j`'s mod 167). Mod `p`, this matches what grh-compact does with the trace formula: the definite side
(the class set of the quaternion algebra ramified at `p` and ∞, Deuring) against the curve.

### `τ(p)` as a point count at rank 16 (Tom: "dig into etale here on 16")

The rank-16 node's trace `τ(p)` is the Frobenius trace on `H¹` of the `j`-line with `Sym¹⁰` coefficients, and
Grothendieck–Lefschetz computes it from the points mod `p`. `RH.LefschetzTau` (`LefschetzTau.lean`) has the kernel check
three faces at `p = 5, …, 19` against the record's `tau`:
- Lefschetz (`lefschetz_tau`): `∑_{E/𝔽_p} h₁₀(a_E, p)/|Aut E| = −1 − τ(p)`.
- Deuring's count by trace (`deuring_count`): `(p − 1)/2 · H(4p − t²)` models with trace `t`.
- Eichler–Selberg (`eichler_selberg_tau`).

Quick tests reach 37 (Lefschetz) and 43 (Deuring). For every `p` these are Grothendieck–Lefschetz, Deuring's CM theory
and the trace formula, none in the tree. Point counts give the traces at Frobenius elements, not a continuous
representation, so `DeligneDelta` still needs the cohomology group itself.

### What the étale route still needs for `Δ`, read from the Lean
- grh-compact's machine takes an eigensystem `θ` on the definite Hermitian genus of a `CMBase` field (`OccursInWeight`).
  `Δ` is a `GL₂/ℚ` form. It sits on the record's orthogonal rank-16 genus (Chenevier–Lannes `Δ₁₁[4] ⊕ [7] ⊕ [1]`; the node
  `CLSpectrum`, reduced to the genus's own data by `RH.GluedGenus.clSpectrum_of_count`), not on a Hermitian one. Moving it there is the base change, as before. grh-compact's fields contain `ℚ(ζ₅₀₄₀)`, so explicit
  Hermitian genera over them are out of computational reach.
- Deligne's own route uses the modular curve directly. `ellAdicCohom.congruence_relation` and
  `isCrystalline_and_linearFrob_rel` are generic, so they would apply to a Kuga–Sato variety over a compactified `X(N)`,
  `N ≥ 3`, once that variety exists as a proper smooth scheme with `T_ℓ`. Now in the tree: the congruence relation on
  points of the `j`-line (above), FLT's function-field model of `X₀(N)`, Frobenius on its places, and the
  mixed Eichler–Shimura chain to `J₀(N)` (`RH.MixedEichlerShimura`, open node `JZeroReduction`). Not in the tree: the
  modular curve as a proper scheme over `ℤ[1/N]`, the Kuga–Sato variety, and `Δ` occurring in its cohomology (the
  Eichler–Shimura isomorphism with a comparison).
