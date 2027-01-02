import Vendor.Whole.Jan02.ClassComparison.RelCover

/-!
# (I), part 5a: the family of ordered-root covers along `a(t) = (1 − t)a + tb` has dimension at most `D + 1`

Tom, 2027-01-02: "Go on".

Lichtman's Prop. 1 compares the classes `a` and `b` along the line `a(t) = (1 − t)a + tb`. The family of ordered-root covers over the line
`𝔸¹ = Spec F[t]` is the cover over the base `k = F[t]` with `a(t)` in place of `a` (`familyA`, `familyRing`); by
`rel_ringKrullDim_cover_le` and `dim F[t] = 1` it has dimension at most `1 + (N − deg g) = D + 1` (**`ringKrullDim_family_le`**), the bound
of Artin vanishing in I.5b.
-/

set_option autoImplicit false

noncomputable section

open Polynomial

namespace RH.ClassComparison

variable {F : Type} [Field F]

/-- `a(t) = (1 − t)a + tb` in `F[t][T]`. -/
def familyA (a b : F[X]) : (F[X])[X] := C (1 - X) * a.map C + C X * b.map C

/-- The ring of the family of ordered-root covers over the line `Spec F[t]`. -/
abbrev familyRing (n : ℕ) (g a b : F[X]) : Type := relCoverRing n (g.map C) (familyA a b)

/-- **The family has dimension at most `D + 1`.** -/
theorem ringKrullDim_family_le (n : ℕ) {g : F[X]} (hg : g.Monic) (hm : g.natDegree ≤ n + 1) (a b : F[X])
    [Nontrivial (familyRing n g a b)] :
    ringKrullDim (familyRing n g a b) ≤ 1 + (n + 1 - g.natDegree : ℕ) := by
  have h := rel_ringKrullDim_cover_le n (g := g.map C) (hg.map C) (by rw [natDegree_map]; exact hm) (familyA a b)
  rw [natDegree_map, Polynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field, zero_add] at h
  exact h

end RH.ClassComparison

#print axioms RH.ClassComparison.ringKrullDim_family_le
