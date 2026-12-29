import Vendor.Whole.Dec29.DeuringCount.DeuringClosed
import Vendor.Whole.Dec29.WeilES.TraceClassSum

/-!
# Eichler–Selberg in weights 4 and 6 at every prime, and `τ`'s floor as weight 12, with no hypothesis

Tom, 2026-12-29: "wire that up its huge". With Deuring's count proved (`deuringCount_proved`), every weighted sum over the
elliptic curves over `𝔽_p` is a weighted class-number sum (`RH.WeilES.lefschetzSum_eq_classSum`). The tree's fibre-product
counts in weights 4 and 6 (`RH.WeilES.lefschetzSum_two`, `lefschetzSum_four`) then give the Eichler–Selberg trace formula for
`T_p` on `S₄ = S₆ = 0`, and in weight 12 the same identity is `τ`'s first floor:

* `weightedClassSum p 0 = 2p` (Kronecker–Hurwitz, `h₀ = 1`; `RH.DeuringCount.khPrime`),
* `weightedClassSum p 2 = −2` and `weightedClassSum p 4 = −2` (no cusp forms in weights 4 and 6),
* `weightedClassSum p k = 0` for odd `k`,
* `TowerOne p ↔ EichlerSelberg12 p` (weight 12, `S₁₂ = ℂΔ`, `weightedClassSum p 10 = −2(1 + τ(p))`).

One weighted tiling of the `PSL₂(ℤ)` tree carries all of them; the weight `h_k(t, p)` is the trace of `Sym^k` of Frobenius.
-/

set_option autoImplicit false

namespace RH.DeuringCount

open RH.WeilES RH.LefschetzTau

variable {p : ℕ} [Fact p.Prime]

/-- **Every weighted curve sum is a class-number sum**, at every prime `p ≥ 5`, with no hypothesis. -/
theorem lefschetzSum_eq_classSum_proved (h5 : 5 ≤ p) (k : ℕ) :
    (lefschetzSum k p : ℚ) = ((p : ℚ) - 1) / 2 * weightedClassSum p k :=
  lefschetzSum_eq_classSum p h5 (deuringCount_proved h5) k

/-- **Weight 0 is Kronecker–Hurwitz**: `weightedClassSum p 0 = Σ_{t² < 4p} H(4p − t²) = 2p` at every prime `p ≥ 5`. -/
theorem classSum_zero (h5 : 5 ≤ p) : weightedClassSum p 0 = 2 * p := by
  have h := khPrime (Fact.out : p.Prime) h5
  unfold KHPrime at h
  unfold weightedClassSum
  simpa [symTrace] using h

/-- **Eichler–Selberg in weight 4**:`Σ_{t² < 4p} (t² − p) H(4p − t²) = −2` at every prime `p ≥ 5`. -/
theorem classRelation_two_proved (h5 : 5 ≤ p) : weightedClassSum p 2 = -2 :=
  classRelation_two p h5 (deuringCount_proved h5)

/-- **Eichler–Selberg in weight 6**: `Σ_{t² < 4p} h₄(t, p) H(4p − t²) = −2` at every prime `p ≥ 5`. -/
theorem classRelation_four_proved (h5 : 5 ≤ p) : weightedClassSum p 4 = -2 :=
  classRelation_four p h5 (deuringCount_proved h5)

/-- For odd `k` the weighted class sum vanishes, at every prime `p ≥ 5`. -/
theorem classRelation_odd_proved (h5 : 5 ≤ p) {k : ℕ} (hk : Odd k) : weightedClassSum p k = 0 :=
  classRelation_odd p h5 (deuringCount_proved h5) hk

/-- **`τ`'s first floor is Eichler–Selberg in weight 12**, at every prime `p ≥ 5`, with no hypothesis. -/
theorem towerOne_iff_eichlerSelberg_proved (h5 : 5 ≤ p) : TowerOne p ↔ EichlerSelberg12 p :=
  towerOne_iff_eichlerSelberg p h5 (deuringCount_proved h5)

end RH.DeuringCount
