-- PORT: declarations of Mathlib 16edf57 `Mathlib.RingTheory.AdjoinRoot` that our pin (0df444a) lacks, copied with their proofs.
module

public import Mathlib.RingTheory.AdjoinRoot
public import WeilPortMathlib.Backport.RingTheory.PrincipalIdealDomain
public import WeilPortMathlib.Reducible.Data.Finset.Preimage  -- PORT: 16edf57 reducibility
public import WeilPortMathlib.Reducible.SetTheory.Ordinal.Basic  -- PORT: 16edf57 reducibility

@[expose] public section

noncomputable section

open Algebra (FinitePresentation FiniteType)
open Ideal Module Polynomial

variable {R K : Type*}

namespace AdjoinRoot

section CommRing

variable [CommRing R] (f g : R[X])

-- PORT: 16edf57 (copied)
variable {f} in
lemma nontrivial_iff_of_monic (monic : f.Monic) : Nontrivial (AdjoinRoot f) ↔ 0 < f.degree := by
  rw [AdjoinRoot, Quotient.nontrivial_iff, ne_eq, span_singleton_eq_top, monic.isUnit_iff,
    monic.degree_pos]

variable {f g}

-- PORT: 16edf57 (copied)
theorem of.injective_of_monic_of_degree_pos (monic : f.Monic) (deg : 0 < f.degree) :
    Function.Injective (AdjoinRoot.of f) := by
  rw [injective_iff_map_eq_zero]
  intro r hr; by_contra ne_zero
  exact mk_ne_zero_of_degree_lt monic (C_ne_zero.mpr ne_zero) (degree_C ne_zero ▸ deg) hr

-- PORT: 16edf57 (copied)
lemma faithfulSMul_of_monic_of_degree_pos (monic : f.Monic) (deg : 0 < f.degree) :
    FaithfulSMul R (AdjoinRoot f) :=
  (faithfulSMul_iff_algebraMap_injective R (AdjoinRoot f)).mpr <|
    of.injective_of_monic_of_degree_pos monic deg

end CommRing

section Irreducible

variable [Field K] {f : K[X]}

-- PORT: 16edf57 (copied)
theorem isField_iff_irreducible : IsField (AdjoinRoot f) ↔ Irreducible f :=
  (Ideal.Quotient.maximal_ideal_iff_isField_quotient _).symm.trans
    (Ideal.irreducible_iff_isMaximal_span_singleton_of_not_isField (Polynomial.not_isField K)).symm

end Irreducible

section PowerBasis

variable [CommRing R] {g : R[X]}

-- PORT: 16edf57 (copied)
open Algebra in
lemma isIntegral_of_monic (monic : g.Monic) : Algebra.IsIntegral R (AdjoinRoot g) := by
  rw [← AlgEquiv.isIntegral_iff ((Subalgebra.equivOfEq R[root g] ⊤ adjoinRoot_eq_top).trans
    Subalgebra.topEquiv)]
  exact .adjoin (by simpa using isIntegral_root' monic)

end PowerBasis

end AdjoinRoot
