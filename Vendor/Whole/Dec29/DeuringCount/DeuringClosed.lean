import Vendor.Whole.Dec29.DeuringCount.CountCheck
import Vendor.Whole.Dec29.DeuringCount.Orientation

/-!
# Deuring's count of elliptic curves over `𝔽_p` by trace, at every prime `p ≥ 5`

Tom, 2026-12-29: "prove Deuring's count by trace then", "close Deuring's count". For every prime `p ≥ 5` and every `t`
with `t² < 4p`, the short Weierstrass models over `𝔽_p` with trace of Frobenius `t` number `(p − 1)/2 · H(4p − t²)`;
equivalently `Σ_{E/𝔽_p, a_E = t} 1/#Aut_{𝔽_p}(E) = H(4p − t²)/2` (`RH.WeilES.DeuringCount`, `deuringCount_iff_classes`).

The proof, by the pieces of this folder:
* the Kronecker–Hurwitz relation `Σ_t H(4p − t²) = 2p` (`khPrime`, Popa–Zagier), so the count is its upper bound;
* the upper bound from an injection of classes into reduced forms (`deuringUpper_of_deuringInjection`);
* the injection from FLT's Deuring lifting of `π + n` re-proved at one fixed place (`FixedLift`, `exists_lift`), the
  comparison and Frobenius descent (`cls_eq_of_liftIso`), `Ω ≅ ℂ` and the multiplier (`exists_multiplier`), the
  oriented reduced form and the isomorphism from equal forms (`exists_reducedForm`, `exists_liftIso`),
  `formAut ≤ #Aut` (`formAut_le_card_aut`), all assembled in `deuringLattice_of_orientation`;
* the orientation: the multiplier of `π + n` reduces to `n` (`multiplierMemMaximal`, by the Vélu–℘ identity), and at
  `t = 0` the swap `√−p ↦ −√−p` keeps the lift at the one place (`swapLift`, by the uniqueness of the place).
-/

set_option autoImplicit false

namespace RH.DeuringCount

open RH.LefschetzTau RH.WeilES

variable {p : ℕ} [Fact p.Prime]

/-- **Deuring's count by trace**, at every prime `p ≥ 5`: the short Weierstrass models over `𝔽_p` with trace `t`
number `(p − 1)/2 · H(4p − t²)` for every `t² < 4p`. -/
theorem deuringCount_proved (h5 : 5 ≤ p) : DeuringCount p :=
  deuringCount_of_orientation h5 multiplierMemMaximal swapLift

/-- **Deuring's count in its classical form**: `Σ_{E/𝔽_p, a_E = t} 1/#Aut_{𝔽_p}(E) = H(4p − t²)/2`. -/
theorem deuringCount_classes (h5 : 5 ≤ p) :
    ∀ t ∈ hasseRange p, ∑ ω ∈ Finset.univ.filter (fun ω : Cls p => traceCls p ω = t),
      (1 : ℚ) / Nat.card (Aut p ω.out) = hurwitzH (4 * p - t ^ 2).toNat / 2 :=
  (deuringCount_iff_classes p h5).1 (deuringCount_proved h5)

/-- **Deuring's count in the kernel's integer form**, at every prime `p ≥ 5`:
`24 · #{(A, B) : a = t} = (p − 1) · 12H(4p − t²)`, the statement `RH.LefschetzTau.deuring_count` checks at `p ≤ 19`. -/
theorem deuringCount_list (h5 : 5 ≤ p) :
    ∀ t ∈ hasseRange p, 24 * RH.LefschetzTau.deuringCount p t = (p - 1) * RH.Gross23.hurwitz12 (4 * p - t ^ 2).toNat :=
  deuringCount_list_of_orientation h5 multiplierMemMaximal swapLift

/-- **The upper bound and the injection**, unconditionally. -/
theorem deuringInjection (h5 : 5 ≤ p) : DeuringInjection p :=
  deuringInjection_of_deuringLattice p h5 (deuringLattice_of_orientation h5 multiplierMemMaximal swapLift)

theorem deuringUpper (h5 : 5 ≤ p) : DeuringUpper p :=
  deuringUpper_of_deuringInjection p h5 (deuringInjection h5)

/-- **`τ`'s first floor from Eichler–Selberg alone**: with Deuring's count proved, `TowerOne p` follows from the
Eichler–Selberg trace formula for `T_p` on `S₁₂` at every prime `p ≥ 5`. -/
theorem towerOne_of_eichlerSelberg (h5 : 5 ≤ p) (hE : EichlerSelberg12 p) : TowerOne p :=
  towerOne_of_orientation h5 multiplierMemMaximal swapLift hE

end RH.DeuringCount
