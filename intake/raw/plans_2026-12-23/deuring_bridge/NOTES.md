# deuring_bridge: Deuring both ways from the Fermat tree's statements

Tom, 2026-12-23: "Start item 9, the Deuring bridge" (item 9 of `dag/plans/2026-12-23_priorities.md`).

Lean in the tree: `Vendor/Whole/Dec23/DeuringBridge/DeuringEnd.lean` (`Vendor.Whole.Dec23.DeuringBridge.DeuringEnd`,
namespace `RH.OggShtuka`), 9 theorems, standard axioms (`Axioms.lean`, `axioms.out`).

## What it proves

- `exists_isMaximalOrder`: every `ℍ[ℚ, a, b]` with `a, b ≠ 0` has a maximal order. `Λ₀ = ℤ⟨1, ui, wj, uwk⟩`
  (`u, w` the denominators of `a, b`) is an order (`isOrder_baseOrder`). An order `Λ ⊇ Λ₀` has integral traces
  (`RH.CdBalance.trd_nrd_int_gen` with `RH.MaximalLam1.isIntegral_of_isOrder_vendored`), and the traces of `y`, `y·ui`,
  `y·wj`, `y·uwk` give `(2AB)² y ∈ Λ₀` with `A = au²`, `B = bw²` (`smul_mem_baseOrder`). The lattices between `Λ₀` and
  `K⁻¹Λ₀` are finitely many (`RH.CdData.finite_overlattices`), so a maximal one among the orders containing `Λ₀` is a
  maximal order.
- `mem_ssJSet_of_supersingular`: a supersingular curve's `j` is in the Fermat tree's `ssJSet` (every curve with that `j`
  is a change of variables of it).
- `deuringEnd_of_flt`: `RH.OggShtuka.DeuringEnd` (every supersingular curve's endomorphism ring is a maximal order of the
  definite algebra ramified exactly at `p`) from `DeuringEvery`, the Čerednik–Drinfeld matching at level one
  (`RHIntake.FLTInputs.CerednikDrinfeld_exists_classSet_equiv_ssPlaces_one_kernelIdealSet_of_rationalEndSubring`) and
  `RHIntake.FLTInputs.ModularCurve_ssPlaces_finite`. The class set is finite by `RH.CdData.finite_classSet_of_isOrder`;
  the level-one moduli place of `X` is a supersingular place with `V(j) = j(X)` (`RH.CdData.exists_ssPlace_of_moduliPlace_one`);
  `V = Φ₁(x)` and the matching gives `End(X) ≅ x Λ x⁻¹`, maximal by the Fermat tree's `IsMaximalOrder.conjByFiniteIdele`.
- `oggRings_of_flt`: `OggRings` from `OggCurves`, `DeuringFrobenius` and the Fermat tree's statements (the door
  `oggRings_of_deuring` with `DeuringEnd` discharged).
- `deuring_both_ways`: the capstone (maximal orders exist, `DeuringEvery`, `DeuringEnd`).

## What item 9 still needs

- `DeuringFrobenius` (`j^p = j` iff the endomorphism ring contains `√−p`) is still a node: it needs an endomorphism of
  degree `p` of a supersingular curve to factor through Frobenius, isogeny theory the tree does not have.
- Deuring's reduction criterion for CM curves (a curve with CM by `K` is supersingular at `p` exactly when `p` does not
  split in `K`), which the four CM epochs of `CMEpochs` need (priorities item 7), is not this theorem and is not built.
- Eichler–Shimura and Jacquet–Langlands at level `N` (Hartnoll–Yang at level `N`, Gross's CM states) are not touched.

No route of its own: `deuringEnd_of_flt` feeds `RH.OggShtuka.oggRings_of_deuring`.
