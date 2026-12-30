import Vendor.Whole.Dec29.StrongBSD.Curve
import Vendor.Whole.Dec29.StrongBSD.ShaDensities

/-!
# The order clause of strong BSD needs no hypothesis

Tom, 2026-12-30: "they are hiding everywhere find it and solve it". The search of this pass found three theorems of
`RH.StrongBSD` that take the named hypothesis `StrongBSD E` and use only its order clause: `exists_continues`, `order_of_continues`
(`DensityLeading.lean`) and `leading_ne_zero_of_continues` (`ShaDensities.lean`). The rank statement of BSD is proved in the tree
(`RH.DensityFunctional.order_curveL_eq_finrank`), and every continuation of `L(E, s)` is the tree's `curveL E`:

* **`continues_eq_curveL`**: an entire `L` equal to `L(E, s)` on `Re s > 3/2` is `curveL E` (the identity theorem on `ℂ`, with
  `RH.StrongBSD.curveL_continues`).
* **`exists_continues'`**, **`order_of_continues'`**, **`leading_ne_zero_of_continues'`**: the three, with no hypothesis.
* **`strongBSD_order_clause`**: for every elliptic curve over `ℚ`, `L(E, s)` has an entire continuation, and every continuation has
  order at `1` equal to the rank and a nonzero leading coefficient there. What strong BSD still adds is the value of that leading
  coefficient, `Ω R |Ш| ∏ c_p / |T|²`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.FiveProved

open RH.StrongBSD

variable {E : WeierstrassCurve ℚ} [E.IsElliptic]

/-- **Every continuation of `L(E, s)` is `curveL E`.** -/
theorem continues_eq_curveL {L : ℂ → ℂ} (hL : Continues E L) : L = RH.DensityFunctional.curveL E := by
  have h1 : AnalyticOnNhd ℂ L Set.univ := fun z _ => hL.1.analyticAt z
  have h2 : AnalyticOnNhd ℂ (RH.DensityFunctional.curveL E) Set.univ := fun z _ => (curveL_continues E).1.analyticAt z
  have hopen : IsOpen {s : ℂ | 3 / 2 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have hmem : (2 : ℂ) ∈ {s : ℂ | 3 / 2 < s.re} := by norm_num
  have hev : L =ᶠ[nhds (2 : ℂ)] RH.DensityFunctional.curveL E :=
    Filter.eventually_of_mem (hopen.mem_nhds hmem) fun s hs => by
      rw [hL.2 s hs, (curveL_continues E).2 s hs]
  funext s
  exact h1.eqOn_of_preconnected_of_eventuallyEq h2 isPreconnected_univ (Set.mem_univ _) hev (Set.mem_univ s)

/-- `L(E, s)` has an entire continuation, with no hypothesis. -/
theorem exists_continues' : ∃ L, Continues E L := ⟨_, curveL_continues E⟩

/-- **Its order at `1` is the rank**, with no hypothesis. -/
theorem order_of_continues' {L : ℂ → ℂ} (hL : Continues E L) :
    analyticOrderAt L 1 = (Module.finrank ℤ E.toAffine.Point : ℕ∞) := by
  rw [continues_eq_curveL hL, ← RH.DensityFunctional.order_curveL_eq_finrank E]
  exact (Nat.cast_analyticOrderNatAt (RH.DensityFunctional.analyticOrderAt_curveL_ne_top E)).symm

/-- **Its leading coefficient at `1` is not zero**, with no hypothesis. -/
theorem leading_ne_zero_of_continues' {L : ℂ → ℂ} (hL : Continues E L) :
    iteratedDeriv (Module.finrank ℤ E.toAffine.Point) L 1 / (Module.finrank ℤ E.toAffine.Point).factorial ≠ 0 := by
  rw [continues_eq_curveL hL]
  exact leading_ne_zero E

/-- **The order clause of strong BSD is a theorem**: for every elliptic curve over `ℚ`, `L(E, s)` continues to an entire function,
and every continuation has order at `1` equal to the rank and a nonzero leading coefficient there. -/
theorem strongBSD_order_clause (E : WeierstrassCurve ℚ) [E.IsElliptic] :
    (∃ L, Continues E L) ∧ ∀ L : ℂ → ℂ, Continues E L →
      analyticOrderAt L 1 = (Module.finrank ℤ E.toAffine.Point : ℕ∞) ∧
        iteratedDeriv (Module.finrank ℤ E.toAffine.Point) L 1 / (Module.finrank ℤ E.toAffine.Point).factorial ≠ 0 :=
  ⟨exists_continues', fun _ hL => ⟨order_of_continues' hL, leading_ne_zero_of_continues' hL⟩⟩

end RH.FiveProved

end
