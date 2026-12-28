-- PORT: declarations of Mathlib 16edf57 `Mathlib.RingTheory.PowerSeries.Substitution` that our pin (0df444a) lacks, copied with their proofs.
module

public import Mathlib.RingTheory.PowerSeries.Substitution

@[expose] public section

namespace PowerSeries

variable
  {A : Type*} [CommRing A]
  {R : Type*} [CommRing R] [Algebra A R]
  {τ : Type*}
  {S : Type*} [CommRing S]

open MvPowerSeries.WithPiTopology

section

variable [Algebra R S]

variable {a : MvPowerSeries τ S}

-- PORT: 16edf57 (copied)
theorem constantCoeff_subst_of_constantCoeff_zero (ha : a.constantCoeff = 0) (f : PowerSeries R) :
    MvPowerSeries.constantCoeff (subst a f) = algebraMap R S f.constantCoeff := by
  rw [constantCoeff_subst (HasSubst.of_constantCoeff_zero ha),
    finsum_eq_single _ 0 (fun d hd ↦ by rw [map_pow, ha, zero_pow hd, smul_zero])]
  simp [Algebra.algebraMap_eq_smul_one, coeff_zero_eq_constantCoeff_apply]

end

section substInv

section IsUnit

variable (P : R⟦X⟧) (hP : P.constantCoeff = 0) (hP' : IsUnit (P.coeff 1))

-- PORT: 16edf57 (copied)
include hP hP' in
/-- A right compositional inverse `Q` of `P` is equal to `P.substInvOfIsUnit hP'`. -/
lemma eq_substInvOfIsUnit_of_subst_eq_X {Q : R⟦X⟧} (hQ : HasSubst Q) (hPQ : P.subst Q = X) :
    Q = P.substInvOfIsUnit hP' := calc
  _ = PowerSeries.subst Q X := (subst_X hQ).symm
  _ = _ := by
    rw [← P.subst_substInvOfIsUnit_left hP hP',
      subst_comp_subst_apply (HasSubst.of_constantCoeff_zero' hP) hQ _, hPQ, X_subst _]

-- PORT: 16edf57 (copied)
include hP hP' in
/-- A right compositional inverse `Q` of `P` is also a left compositional inverse. -/
lemma subst_eq_X_of_subst_eq_X {Q : R⟦X⟧} (hQ : HasSubst Q) (hPQ : P.subst Q = X) :
    Q.subst P = X := by
  rw [P.eq_substInvOfIsUnit_of_subst_eq_X hP hP' hQ hPQ, P.subst_substInvOfIsUnit_left hP hP']

end IsUnit

end substInv

end PowerSeries
