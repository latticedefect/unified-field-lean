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
