import Vendor.Whole.Dec24.SorryFill.RootFills
import Vendor.Whole.Nov01.Doors.Ghost.Ghost
import Theorems.Thm_RH_GhostDigamma_negExists_level

/-!
# Door 1's ghost: the negative vector is GhostDigamma's, the ghost follows with RH

* `Ghost.negExists_level` (`RH.Ghost.negExists_level`, `Vendor/Whole/Nov01/Doors/Ghost/Ghost.lean`): a window of level
  `n + 1` with negative pole-free form at cut `n`, for every `n ≥ 2`. It is `RH.GhostDigamma.negExists_level`
  (`Theorems/Thm_RH_GhostDigamma_negExists_level.lean`, the bump `S(4(½ − w)) S(4(½ + w))` with `Aq ≤ −0.0575`), whose
  `Bq`, `Aq`, `NegExists` are Ghost's, verbatim. It does not use RH.
* `Door1.ghost_approx` (`RH.Door1.ghost_approx`, `Vendor/Whole/Nov01/Doors/Door1/Door1.lean`): the weak ghost at
  `(n, n + 1)`. From `RH.Ghost.ghost_of_pf_neg` (a negative vector and photon-free positivity give the ghost) with the
  negative vector above and photon-free positivity `PFq n (n + 1)` from the widening step
  `RH.SorryFill.WidenCoreHammer.hole` (`RH.Ghost.widenCore_iff_pfq`). It follows from RH and the digamma estimate; with
  RH a theorem it is unconditional.
-/

set_option autoImplicit false

noncomputable section

namespace RH.SorryFill

namespace Ghost

/-- **A negative vector at every Door 1 level (`RH.Ghost.negExists_level`).** For `n ≥ 2` some window of level `n + 1`
has `Aq n g < 0`: `RH.GhostDigamma.negExists_level`, the same statement on verbatim copies of Door 1's `Bq`, `Aq`,
`NegExists`. Not RH: a digamma estimate on one bump window. -/
theorem negExists_level {n : ℕ} (hn : 2 ≤ n) : RH.Ghost.NegExists (n : ℝ) ((n : ℝ) + 1) :=
  RH.GhostDigamma.negExists_level hn

example : type_of% @RH.Ghost.negExists_level := @negExists_level

/-- **Photon-free positivity of the pole-free form at `(n, n + 1)`.** `RH.Ghost.widenCore_iff_pfq` with the widening step
`WidenCoreHammer.hole`; it follows from RH alone. -/
theorem pfq {n : ℕ} (hn : 2 ≤ n) : RH.Ghost.PFq (n : ℝ) ((n : ℝ) + 1) := by
  have hn1 : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  exact (RH.Ghost.widenCore_iff_pfq n).1
    (WidenCoreHammer.hole n hn fun g hg _ => RH.TieOutFill.stability (n : ℝ) hn1 g hg)

/-- **The ghost at `(n, n + 1)` in Ghost's form.** `RH.Ghost.ghost_of_pf_neg` with `negExists_level` and `pfq`. -/
theorem ghostApprox {n : ℕ} (hn : 2 ≤ n) : RH.Ghost.GhostApprox (n : ℝ) ((n : ℝ) + 1) :=
  RH.Ghost.ghost_of_pf_neg (negExists_level hn) (pfq hn)

end Ghost

namespace Door1

/-- **The weak ghost (`RH.Door1.ghost_approx`).** For `n ≥ 2` there is `δ > 0` such that every pole-free window `w` of
level `n + 1` is, for every `ε > 0`, almost orthogonal (`|Bq n e w| < ε`) to a window `e` of level `n + 1` with
`Aq n e ≤ −δ`. Door 1's `GhostApprox` is Ghost's, verbatim, so this is `Ghost.ghostApprox`. It follows from RH and
GhostDigamma's negative vector. -/
theorem ghost_approx {n : ℕ} (hn : 2 ≤ n) : RH.Door1.GhostApprox (n : ℝ) ((n : ℝ) + 1) :=
  Ghost.ghostApprox hn

example : type_of% @RH.Door1.ghost_approx := @ghost_approx

end Door1

end RH.SorryFill

#print axioms RH.SorryFill.Ghost.negExists_level
#print axioms RH.SorryFill.Ghost.ghostApprox
#print axioms RH.SorryFill.Door1.ghost_approx
