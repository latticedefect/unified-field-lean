import Vendor.Whole.Jan01.NumberFieldBSD.Statement

/-!
# What OpenAI's strong BSD over number fields says, unfolded

On `RH.NumberFieldBSD.NumberFieldBSDStatement` (`Statement.lean`), for every abelian variety `A` over every number field `K`
(the tree's `OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Points`, `IsAV`):

* `mordellWeil`: `A(K)` is a finitely generated abelian group;
* `sha_finite`: every Tate–Shafarevich group `Ш(A/K)` is finite;
* `rank_eq_order`: for every Hasse–Weil `L`-function of `A`, `ord_{s=1} L = rank A(K)`; `exists_L` says one exists;
* `L_one_ne_zero_iff`: `L(A, 1) ≠ 0` exactly when `rank A(K) = 0`;
* `leading_eq`: the leading Taylor coefficient `L^{(r)}(1)/r!` is the BSD quotient `X.B` of every choice of arithmetic data `X`.

**Not here.** The bridge from a `WeierstrassCurve` over `ℚ` to `Points ℚ`, which would identify this with the tree's `weakBSD_rat` and
`RH.StrongBSD.StrongBSD` for elliptic curves; it is not in the tree.

No `sorry`, no `axiom`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.NumberFieldBSD

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian OAI.AlgebraicGeometry.AbelianVariety

variable (H : NumberFieldBSDStatement) {K : Type} [Field K] [NumberField K] (A : Points K) (hA : A.IsAV)
include H hA

theorem mordellWeil : Module.Finite ℤ A.rational := (H K A hA).1

theorem sha_finite (C) : Finite (Sha A C) := (H K A hA).2.1 C

theorem exists_L : ∃ L, IsHasseWeilLFunction A L := (H K A hA).2.2.2.1

theorem rank_eq_order {L : ℂ → ℂ} (hL : IsHasseWeilLFunction A L) : analyticOrderAt L 1 = A.rank := by
  obtain ⟨c, -, -, h⟩ := (H K A hA).2.2.2.2
  exact (h L hL).1

theorem leading_eq {L : ℂ → ℂ} (hL : IsHasseWeilLFunction A L) (X : Arithmetic A) :
    iteratedDeriv A.rank L 1 / A.rank.factorial = (X.B : ℂ) := by
  obtain ⟨c, -, hX, h⟩ := (H K A hA).2.2.2.2
  rw [(h L hL).2, hX X]

theorem L_one_ne_zero_iff {L : ℂ → ℂ} (hL : IsHasseWeilLFunction A L) : L 1 ≠ 0 ↔ A.rank = 0 := by
  have h := rank_eq_order H A hA hL
  have han : AnalyticAt ℂ L 1 := hL.1 1 (Or.inr rfl)
  rw [← han.analyticOrderAt_eq_zero] at *
  constructor
  · intro h0; exact_mod_cast h ▸ h0
  · intro h0; rw [h]; exact_mod_cast h0

end RH.NumberFieldBSD

#print axioms RH.NumberFieldBSD.mordellWeil
#print axioms RH.NumberFieldBSD.sha_finite
#print axioms RH.NumberFieldBSD.rank_eq_order
#print axioms RH.NumberFieldBSD.leading_eq
#print axioms RH.NumberFieldBSD.L_one_ne_zero_iff
