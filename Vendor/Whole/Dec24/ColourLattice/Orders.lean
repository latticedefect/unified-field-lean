import Vendor.Whole.Dec14.CdBalance.CdGammaTwo
import Vendor.Whole.Dec22.HartnollAdelic.HurwitzCount
import Vendor.Whole.Dec18.SethWilsonNotes.BrandtLoops
import Vendor.Whole.Nov21.IcosianTower.IcosianTower
import Vendor.Whole.Nov21.ClosedPolynomial.ExponentEveryLevel

/-!
# One Hurwitz order, one rung recursion

* **`hurwitzOrder_eq_hurwitzQ`**, `hur_eq_hurwitzOrder`: the maximal order `RH.CdBalance.hurwitzOrder` of Deuring's prime `2`,
  the order `RH.QuaternionRung.hurwitzQ` of the Hecke operators on `ℍ⁵`, and `RH.DLadder.Four.Hur` are one set.
* `hurwitzQ_isMaximalOrder`: the order of the Hecke operators on `ℍ⁵` is a maximal order.
* **`ncard_hurwitzQ_norm_prime`**, **`ncard_hurwitzOrder_nrd_prime`**: it has `24 (p + 1)` elements of norm `p`, for every
  odd prime `p`; in the reduced norm of `ℍ[ℚ, −1, −1]`.
* **`ihPow_eq_dk`**, `icosianTower_dk_eq`, `ihPow_eq_exponentEveryLevel_dk`, `icosianTower_pw_eq`: the cycle weights of one
  Brandt mode and the rung recursions of the icosian tower and of the exponent ladder are one recursion.
-/

set_option autoImplicit false

noncomputable section

namespace RH.ColourLattice

open scoped Quaternion
open QuaternionAlgebra DesertOctavian.V172

/-! ## The rational Hurwitz orders -/

/-- **The maximal order of Deuring's prime `2` is the order of the Hecke operators on `ℍ⁵`**, as sets of rational
quaternions.

On the path: joins `RH.CdBalance.hurwitzOrder` (the one-class maximal order behind the `p = 2` case of the Deuring criterion)
to `RH.QuaternionRung.hurwitzQ` (the order of the Hecke operators of `SL₂(H)` on `ℍ⁵`). -/
theorem hurwitzOrder_eq_hurwitzQ :
    (RH.CdBalance.hurwitzOrder : Set ℍ[ℚ, -1, -1]) = (RH.QuaternionRung.hurwitzQ : Set ℍ[ℚ]) :=
  Set.ext fun _ => Iff.rfl

/-- **`RH.DLadder.Four.Hur` is the maximal order of Deuring's prime `2`.**

On the path: Jacobi's count of `RH.DLadder.Four` is a count in `RH.CdBalance.hurwitzOrder`. -/
theorem hur_eq_hurwitzOrder :
    (RH.DLadder.Four.Hur : Set ℍ[ℚ]) = (RH.CdBalance.hurwitzOrder : Set ℍ[ℚ, -1, -1]) := by
  rw [RH.QuaternionRung.hur_eq_hurwitzQ, hurwitzOrder_eq_hurwitzQ]

/-- **The order of the Hecke operators on `ℍ⁵` is a maximal order**: a maximal `ℤ`-order of `ℍ[ℚ, −1, −1]` has carrier
`RH.QuaternionRung.hurwitzQ`.

On the path: the Hecke operators of `RH.QuaternionRung` are taken over the maximal order that `RH.CdBalance` uses at
`p = 2`. -/
theorem hurwitzQ_isMaximalOrder : ∃ Λ : Submodule ℤ ℍ[ℚ, -1, -1], QuaternionAlgebra.IsMaximalOrder Λ ∧
    (Λ : Set ℍ[ℚ, -1, -1]) = (RH.QuaternionRung.hurwitzQ : Set ℍ[ℚ]) :=
  ⟨RH.CdBalance.hurwitzOrder, RH.CdBalance.isMaximalOrder_hurwitzOrder, hurwitzOrder_eq_hurwitzQ⟩

/-- **`24 (p + 1)` elements of norm `p` in the rational Hurwitz order**, `p` an odd prime.

On the path: carries `RH.QuaternionRung.ncard_norm_prime` from `ℍ[ℝ]` to the rational order `hurwitzQ`. -/
theorem ncard_hurwitzQ_norm_prime {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    Set.ncard {x : ℍ[ℚ] | x ∈ RH.QuaternionRung.hurwitzQ ∧ Quaternion.normSq x = p} = 24 * (p + 1) := by
  have e : {x : ℍ[ℝ] | x ∈ RH.QuaternionRung.hurwitz ∧ Quaternion.normSq x = p} =
      RH.QuaternionRung.castQ '' {x : ℍ[ℚ] | x ∈ RH.QuaternionRung.hurwitzQ ∧ Quaternion.normSq x = p} := by
    ext y
    constructor
    · rintro ⟨hy, hn⟩
      obtain ⟨q, hq, rfl⟩ := RH.QuaternionRung.mem_hurwitz.1 hy
      refine ⟨q, ⟨hq, ?_⟩, rfl⟩
      rw [RH.QuaternionRung.normSq_castQ] at hn
      exact_mod_cast hn
    · rintro ⟨q, ⟨hq, hn⟩, rfl⟩
      refine ⟨RH.QuaternionRung.mem_hurwitz.2 ⟨q, hq, rfl⟩, ?_⟩
      rw [RH.QuaternionRung.normSq_castQ, hn]
      push_cast
      rfl
  rw [← Set.ncard_image_of_injective _ RH.QuaternionRung.castQ_injective, ← e]
  exact RH.QuaternionRung.ncard_norm_prime hp hp2

/-- **`24 (p + 1)` elements of reduced norm `p` in the maximal order of Deuring's prime `2`**, `p` an odd prime.

On the path: the norm counts of the Hecke operators on `ℍ⁵` (`RH.QuaternionRung.ncard_norm_prime`) are counts in
`RH.CdBalance.hurwitzOrder` with the reduced norm `QuaternionAlgebra.nrd` that `RH.CdBalance` uses. -/
theorem ncard_hurwitzOrder_nrd_prime {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    Set.ncard {x : ℍ[ℚ, -1, -1] | x ∈ RH.CdBalance.hurwitzOrder ∧ QuaternionAlgebra.nrd x = p} = 24 * (p + 1) := by
  have e : {x : ℍ[ℚ, -1, -1] | x ∈ RH.CdBalance.hurwitzOrder ∧ QuaternionAlgebra.nrd x = p} =
      {x : ℍ[ℚ] | x ∈ RH.QuaternionRung.hurwitzQ ∧ Quaternion.normSq x = p} := by
    ext x
    have h := RH.CdBalance.nrd_toH (RH.CdBalance.ofH x)
    rw [RH.CdBalance.toH_ofH] at h
    show (IsHurwitz (RH.CdBalance.ofH x) ∧ QuaternionAlgebra.nrd x = p) ↔
      (IsHurwitz (RH.CdBalance.ofH x) ∧ Quaternion.normSq (RH.CdBalance.ofH x) = p)
    rw [h]
  rw [e]
  exact ncard_hurwitzQ_norm_prime hp hp2

/-! ## One rung recursion -/

/-- **The cycle weights of one Brandt mode are the rungs of the icosian tower**: `ihPow q λ m = dk λ q m`.

On the path: joins `RH.BrandtLoops.ihPow` (the Ihara cycle weights of a Brandt mode) to `RH.IcosianTower.dk` (the rung
recursion of the icosian tower); the two are one recursion `p_{m+2} = λ p_{m+1} − q p_m`. -/
theorem ihPow_eq_dk (q lam : ℝ) : ∀ m : ℕ, RH.BrandtLoops.ihPow q lam m = RH.IcosianTower.dk lam q m
  | 0 => rfl
  | 1 => rfl
  | m + 2 => by
    show lam * RH.BrandtLoops.ihPow q lam (m + 1) - q * RH.BrandtLoops.ihPow q lam m = _
    rw [RH.IcosianTower.dk_succ_succ, ihPow_eq_dk q lam m, ihPow_eq_dk q lam (m + 1)]

/-- **The rung recursion of the icosian tower is the rung recursion of the exponent ladder**, over every commutative ring.

On the path: joins `RH.IcosianTower.dk` to `RH.ExponentEveryLevel.dk`, the recursion of every rung from the first. -/
theorem icosianTower_dk_eq {R : Type*} [CommRing R] (lam q : R) :
    ∀ m : ℕ, RH.IcosianTower.dk lam q m = RH.ExponentEveryLevel.dk lam q m
  | 0 => rfl
  | 1 => rfl
  | m + 2 => by
    rw [RH.IcosianTower.dk_succ_succ, RH.ExponentEveryLevel.dk_succ_succ, icosianTower_dk_eq lam q m,
      icosianTower_dk_eq lam q (m + 1)]

/-- **The cycle weights of one Brandt mode are the rungs of the exponent ladder.**

On the path: joins `RH.BrandtLoops.ihPow` to `RH.ExponentEveryLevel.dk`. -/
theorem ihPow_eq_exponentEveryLevel_dk (q lam : ℝ) (m : ℕ) :
    RH.BrandtLoops.ihPow q lam m = RH.ExponentEveryLevel.dk lam q m := by
  rw [ihPow_eq_dk, icosianTower_dk_eq]

/-- **The power sums of the icosian tower are the power sums of the exponent ladder.**

On the path: joins `RH.IcosianTower.pw` to `RH.ExponentLadder.pw`, so `RH.IcosianTower.pw_eq_dk` and
`RH.ExponentEveryLevel.pw_eq_dk` are one statement. -/
theorem icosianTower_pw_eq {R : Type*} [CommRing R] (a b : R) (k : ℕ) :
    RH.IcosianTower.pw a b k = RH.ExponentLadder.pw a b k := rfl

end RH.ColourLattice
