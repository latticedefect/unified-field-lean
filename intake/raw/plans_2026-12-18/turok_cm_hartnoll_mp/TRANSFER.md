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
  Deligne's `ρ_Δ` is the `Δ`-part of the étale cohomology of the modular curve with coefficients `Sym¹⁰` of the elliptic
  curve's `H¹` (Kuga–Sato). The tensor is there, in OpenAI's library and the record's codes. What carries the Galois
  action is étale cohomology of the modular curve, which is not in the tree or in Mathlib.

So both routes to `ρ_Δ` end at the same missing geometry:
- the étale cohomology of the modular curve with `Sym¹⁰` coefficients (Deligne), or
- the transfer onto grh-compact's unitary groups (Labesse), exactly or mod `691ⁿ`.
