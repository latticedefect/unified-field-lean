import Vendor.Whole.Dec24.ThetaEveryRank.Rank32
import Vendor.Whole.Dec24.ThetaEveryRank.Instances

/-!
# Thesis chapter 14, §14.8: the 240 bridge is the root count of a rank-32 lattice

Tom, 2026-12-29: "lets read just the thesis final chapter number theory in sections and see if they start to wire into our
lean now". Theorem 14.8.1 of `thesis_final/14_number_theory` reads `Θ_BW₃₂ = Θ_Λ₂₄ · Θ_E₈ − 240 f₁₆`, `f₁₆ = E₄Δ`, and names
the 240 as the root count of `E₈`. Its proof is the two-dimensionality of `M₁₆`. The tree has that argument at every rank
32 lattice (`RH.ThetaEveryRank.theta32`: `Θ_L = Θ_BW + N E₄Δ`, `N` the number of roots), and the closed forms
`Θ_BW = E₄⁴ − 960 E₄Δ` (`thetaBW_apply`) and `Θ_Λ = E₄³ − 720 Δ` (`thetaLeech_eq_oneCusp`).

* **`thetaLeech_apply`**: `Θ_Λ = E₄³ − 720 Δ`, as a function.
* **`bridge240`** (Thm. 14.8.1): `Θ_Λ · E₄ = Θ_BW + 240 E₄Δ`.
* **`theta32_leech`**: for every even unimodular `L ⊂ ℝ³²` with `N` roots, `Θ_L = Θ_Λ · E₄ + (N − 240) E₄Δ`.
* **`bridge240_lattices`**: the same with the factors as lattices: `L ⊂ ℝ³²`, `M ⊂ ℝ²⁴` rootless and `E ⊂ ℝ⁸`, all even
  unimodular: `Θ_L = Θ_M Θ_E + (N − 240) E₄Δ`. **`rootless_bridge`**: a rootless `L` (`BW₃₂`, `L32rm`, `L32qr`) has
  `Θ_L = Θ_M Θ_E − 240 E₄Δ`, which is the thesis's statement. **`roots240_product`**: `N = 240` gives `Θ_L = Θ_M Θ_E`.

**What it teaches.** The 240 of the bridge is `N(Λ₂₄ ⊕ E₈) − N(BW₃₂) = 240 − 0`: the difference of two root counts, read off
the one cusp form of weight 16. It is `E₈`'s root count only because `Λ₂₄` has none. Any even unimodular rank-32 lattice sits
on the same line through `Θ_BW` in `M₁₆`, at the point fixed by its root count.

**Triviality.** Once the closed forms are known, `bridge240` is `(E₄³ − 720Δ)E₄ − (E₄⁴ − 960E₄Δ) = 240E₄Δ`, a ring identity.
The content is in `thetaBW_eq_oneCusp`, `thetaLeech_eq_oneCusp` and `theta32` (Hecke's theorem and Sturm's bound), which are
the tree's. `theta32_leech` is not vacuous: `L32rm` and `L32qr` are even unimodular of rank 32 (`rootless_theta`).
-/

set_option autoImplicit false

noncomputable section

namespace RH.ThesisCh14

open Complex UpperHalfPlane ModularForm EisensteinSeries RH.LeechLock RH.ThetaEveryRank
open scoped MatrixGroups ModularForm

/-- `Θ_Λ = E₄³ − 720 Δ`. -/
theorem thetaLeech_apply (z : ℍ) : ThetaLeech z = E₄ z ^ 3 - 720 * discriminant z := by
  rw [thetaLeech_eq_oneCusp]
  show e4pow 3 z + (0 - 240 * ((3 : ℕ) : ℂ)) * e4Delta 3 le_rfl z = _
  rw [e4pow_apply, e4Delta_apply]
  simp only [Nat.sub_self, pow_zero, one_mul]
  push_cast
  ring

/-- **Theorem 14.8.1 (the 240 bridge)**: `Θ_Λ · E₄ = Θ_BW + 240 E₄Δ`. -/
theorem bridge240 (z : ℍ) : ThetaLeech z * E₄ z = ThetaBW z + 240 * (E₄ z * discriminant z) := by
  rw [thetaLeech_apply, thetaBW_apply]
  ring

/-- **Every even unimodular `L ⊂ ℝ³²`**: `Θ_L = Θ_Λ · E₄ + (N − 240) E₄Δ`, `N` the number of roots. -/
theorem theta32_leech {L : AddSubgroup (Fin 32 → ℝ)} (hL : EvenUni L) (z : ℍ) :
    Theta L z = ThetaLeech z * E₄ z + ((cnt L 1 : ℂ) - 240) * (E₄ z * discriminant z) := by
  rw [theta32 hL, bridge240]
  ring

/-- **The bridge with lattices for factors**: `L ⊂ ℝ³²`, `M ⊂ ℝ²⁴` without roots and `E ⊂ ℝ⁸`, all even unimodular:
`Θ_L = Θ_M Θ_E + (N − 240) E₄Δ`. -/
theorem bridge240_lattices {L : AddSubgroup (Fin 32 → ℝ)} {M : AddSubgroup (Fin 24 → ℝ)} {E : AddSubgroup (Fin 8 → ℝ)}
    (hL : EvenUni L) (hM : EvenUni M) (hM1 : cnt M 1 = 0) (hE : EvenUni E) (z : ℍ) :
    Theta L z = Theta M z * Theta E z + ((cnt L 1 : ℂ) - 240) * (E₄ z * discriminant z) := by
  rw [theta32_leech hL, theta24 hM, hM1, (theta_eq_E4_pow (k := 1) rfl (by norm_num) hE).1 z]
  push_cast
  ring

/-- **The thesis's statement, for every rootless even unimodular `L ⊂ ℝ³²`**: `Θ_L = Θ_M Θ_E − 240 E₄Δ`. -/
theorem rootless_bridge {L : AddSubgroup (Fin 32 → ℝ)} {M : AddSubgroup (Fin 24 → ℝ)} {E : AddSubgroup (Fin 8 → ℝ)}
    (hL : EvenUni L) (hL1 : cnt L 1 = 0) (hM : EvenUni M) (hM1 : cnt M 1 = 0) (hE : EvenUni E) (z : ℍ) :
    Theta L z = Theta M z * Theta E z - 240 * (E₄ z * discriminant z) := by
  rw [bridge240_lattices hL hM hM1 hE, hL1]
  push_cast
  ring

/-- **240 roots**: an even unimodular `L ⊂ ℝ³²` with 240 roots has `Θ_L = Θ_M Θ_E`. -/
theorem roots240_product {L : AddSubgroup (Fin 32 → ℝ)} {M : AddSubgroup (Fin 24 → ℝ)} {E : AddSubgroup (Fin 8 → ℝ)}
    (hL : EvenUni L) (hL1 : cnt L 1 = 240) (hM : EvenUni M) (hM1 : cnt M 1 = 0) (hE : EvenUni E) (z : ℍ) :
    Theta L z = Theta M z * Theta E z := by
  rw [bridge240_lattices hL hM hM1 hE, hL1]
  push_cast
  ring

end RH.ThesisCh14
