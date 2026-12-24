import Vendor.Whole.Dec12.VonKoch.NFVonKoch
import Vendor.Whole.Dec24.CyclotomicStitch.GaussianFE

/-!
Quick test. `RH.NFExplicit.IsContinuation`, `completed` and `HeckeFE` are restated here verbatim from
`intake/raw/plans_2026-12-13/nf_explicit/NFExplicit.lean` (lines 51–67, with that file's `open` line). NFExplicit has
two `sorry` nodes and no olean, so it cannot be imported. The test checks that `HeckeFE` at `ℚ(ζ_3)`, `ℚ(i)`, `ℚ(ζ_5)`,
and at `ℚ(ζ_p)` under Gauss's sign, is the tree theorem `RH.CyclotomicStitch.FE.completedDedekind_one_sub*` as it stands,
with no conversion.
-/

set_option autoImplicit false

namespace RH.NFExplicit

open NumberField NumberField.InfinitePlace RH.NFIdeals RH.NFVonKoch

variable (K : Type) [Field K] [NumberField K]

def IsContinuation (g : ℂ → ℂ) : Prop :=
  Differentiable ℂ g ∧ g 1 ≠ 0 ∧ ∀ s : ℂ, 1 < s.re → g s = (s - 1) * dedekindZeta K s

noncomputable def completed (g : ℂ → ℂ) (s : ℂ) : ℂ :=
  ((|discr K| : ℝ) : ℂ) ^ (s / 2) * Complex.Gammaℝ s ^ nrRealPlaces K * Complex.Gammaℂ s ^ nrComplexPlaces K *
    (g s / (s - 1))

def HeckeFE (g : ℂ → ℂ) : Prop := ∀ s : ℂ, (∀ n : ℤ, s ≠ n) → completed K g (1 - s) = completed K g s

theorem heckeFE_cyclotomic (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2)
    (hsign : ∀ χ : DirichletCharacter ℂ p, χ ≠ 1 → χ⁻¹ = χ → χ.rootNumber = 1)
    (g : ℂ → ℂ) (hg : IsContinuation (CyclotomicField p ℚ) g) : HeckeFE (CyclotomicField p ℚ) g :=
  RH.CyclotomicStitch.FE.completedDedekind_one_sub p hp2 hsign g hg.1 hg.2.2

theorem heckeFE_three (g : ℂ → ℂ) (hg : IsContinuation (CyclotomicField 3 ℚ) g) :
    HeckeFE (CyclotomicField 3 ℚ) g :=
  RH.CyclotomicStitch.FE.completedDedekind_one_sub_three g hg.1 hg.2.2

theorem heckeFE_four (g : ℂ → ℂ) (hg : IsContinuation (CyclotomicField 4 ℚ) g) :
    HeckeFE (CyclotomicField 4 ℚ) g :=
  RH.CyclotomicStitch.FE.completedDedekind_one_sub_four g hg.1 hg.2.2

theorem heckeFE_five (g : ℂ → ℂ) (hg : IsContinuation (CyclotomicField 5 ℚ) g) :
    HeckeFE (CyclotomicField 5 ℚ) g :=
  RH.CyclotomicStitch.FE.completedDedekind_one_sub_five g hg.1 hg.2.2

end RH.NFExplicit

#print axioms RH.NFExplicit.heckeFE_cyclotomic
#print axioms RH.NFExplicit.heckeFE_three
#print axioms RH.NFExplicit.heckeFE_four
#print axioms RH.NFExplicit.heckeFE_five
