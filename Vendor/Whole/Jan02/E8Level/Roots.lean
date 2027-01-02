import Vendor.Whole.Jan02.E8Level.Level
import Vendor.Whole.Jan01.CuspDressing.CurveOnRoots
import Vendor.Whole.Dec15.CdData.Families

/-!
# One algebra on both sides of the 240: `(−1, −167)` acts on the roots of `E₈`, and its network counts them

Tom, 2027-01-02: "Join them", of `RH.E8Level` (join 990) and `RH.CuspDressing.CurveOnRoots` (joins 984–986).

**What was there.**
* `RH.CuspDressing.CurveOnRoots`: the quaternions `ℤ⟨ι, π⟩` with `ι² = −1`, `π² = −167`, `πι = −ιπ` are endomorphisms of the
  supersingular curve `y² = x³ − x` at 167 and act on `E₈` with no element lost (`curve_and_roots`, `order_on_roots`); the quarter
  turn `ι` carries the 240 roots to the 240 roots and fixes none (`turn_roots`).
* `RH.E8Level`: at every prime level `p ≥ 5`, for every definite algebra ramified exactly at `p` and every maximal order,
  `6 tr B(2)² − 4h` is the number of roots of `E₈` exactly when `p = 167` (`e8_roots_fix_the_level`).
* `RH.CdData.isDefiniteRamifiedExactlyAt_neg_one_family`: `(−1, −p)` is ramified exactly at `p` when `p ≡ 3 (mod 4)`.

**Proved.**
* **`network_counts_roots`**: for every maximal order of `(−1, −167)` over `ℚ`, `6 tr B(2)² − 4h` of its class set is the number of
  roots of `E₈`.
* **`roots_on_both_sides`**: one algebra on both sides. Its ring `ℤ⟨ι, π⟩` is the curve's and acts on `E₈`, its quarter turn
  permutes the 240 roots; the network of its maximal orders has two-step count 240; and no other prime level has.

**What it teaches.** The two links of `E₈` to the network at 167 are about one quaternion algebra. Its integral quaternions turn the
roots; the Hecke step of its maximal orders counts them; and the count picks out its level among all primes.

**What it is not.** Still not a map from the walks to the roots. The action does not single out 167 (`CurveOnRoots` says so); the
count does. `ℤ⟨ι, π⟩` is not maximal; the count is over the maximal orders of the same algebra.

**Triviality check.** Three theorems of the tree and one of join 990, on one algebra. The content is theirs.
-/

set_option autoImplicit false

noncomputable section

namespace RH.E8Level

open scoped Quaternion
open RH.EichlerTrace QuaternionAlgebra CerednikDrinfeld RH.CuspDressing.CurveOnRoots RH.Thesis.PackingE8

/-- `(−1, −167)` is ramified exactly at 167 and at infinity. -/
theorem ramified_167 : IsDefiniteRamifiedExactlyAt (-1 : ℚ) (-((167 : ℕ) : ℚ)) 167 :=
  RH.CdData.isDefiniteRamifiedExactlyAt_neg_one_family 167 (by norm_num) (by norm_num)

/-- **The network of `(−1, −167)` counts the roots of `E₈`**: for every maximal order, `6 tr B(2)² − 4h = 240`. -/
theorem network_counts_roots [Fact (Nat.Prime 167)] (Λ : Submodule ℤ ℍ[ℚ, -1, -((167 : ℕ) : ℚ)]) (hΛ : IsMaximalOrder Λ)
    [Fintype (ClassSet (Submodule.finiteIdeleStabilizer Λ))] :
    6 * (((classSetHeckeMatrix (Submodule.finiteIdeleStabilizer Λ) (primeHeckeSet Λ 2) *
        classSetHeckeMatrix (Submodule.finiteIdeleStabilizer Λ) (primeHeckeSet Λ 2)).trace : ℤ) : ℚ) -
      4 * (Fintype.card (ClassSet (Submodule.finiteIdeleStabilizer Λ)) : ℚ) = (e8RootsDbl.card : ℚ) :=
  (e8_roots_fix_the_level 167 (by norm_num) ramified_167 Λ hΛ).2 rfl

/-- **One algebra on both sides of the 240.** The quaternions `ℤ⟨ι, π⟩`, `ι² = −1`, `π² = −167`, go into the endomorphisms of the
curve `y² = x³ − x` over every algebraic closure of the field with 167 elements and act on `E₈` with no element lost, `ι` as the
quarter turn, which carries the 240 roots to the 240 roots; the algebra `(−1, −167)` over `ℚ` is ramified exactly at 167; for every
maximal order of it, `6 tr B(2)² − 4h` is the number of roots of `E₈`; and at every other prime level `p ≥ 5` it is not. -/
theorem roots_on_both_sides [Fact (Nat.Prime 167)] :
    (∀ (κ : Type) [Field κ] [IsAlgClosed κ] [DecidableEq κ] [CharP κ 167] [Algebra (ZMod 167) κ] [Algebra.IsAlgebraic (ZMod 167) κ],
      ∃ (f : ℍ[ℤ, -1, 0, -167] →ₐ[ℤ] ↥(WeierstrassCurve.rationalEndSubring κ (RH.OggShtuka.schCurve κ)))
        (g : ℍ[ℤ, -1, 0, -167] →ₐ[ℤ] AddMonoid.End E8),
        g ⟨0, 1, 0, 0⟩ = turn ∧ g ⟨0, 0, 1, 0⟩ = frob 0 0 0 4 4 3 ∧ Function.Injective g ∧
          f ⟨0, 1, 0, 0⟩ * f ⟨0, 1, 0, 0⟩ = -1 ∧ f ⟨0, 0, 1, 0⟩ * f ⟨0, 0, 1, 0⟩ = -167) ∧
    (∀ v ∈ e8RootsDbl, g4 v ∈ e8RootsDbl ∧ g4 v ≠ v) ∧
    IsDefiniteRamifiedExactlyAt (-1 : ℚ) (-((167 : ℕ) : ℚ)) 167 ∧
    (∀ (Λ : Submodule ℤ ℍ[ℚ, -1, -((167 : ℕ) : ℚ)]), IsMaximalOrder Λ →
      ∀ [Fintype (ClassSet (Submodule.finiteIdeleStabilizer Λ))],
        6 * (((classSetHeckeMatrix (Submodule.finiteIdeleStabilizer Λ) (primeHeckeSet Λ 2) *
            classSetHeckeMatrix (Submodule.finiteIdeleStabilizer Λ) (primeHeckeSet Λ 2)).trace : ℤ) : ℚ) -
          4 * (Fintype.card (ClassSet (Submodule.finiteIdeleStabilizer Λ)) : ℚ) = (e8RootsDbl.card : ℚ)) ∧
    (∀ p : ℕ, p.Prime → 5 ≤ p → (twoStep p = 240 ↔ p = 167)) :=
  ⟨fun κ _ _ _ _ _ _ => curve_and_roots κ, fun _ hv => turn_roots hv, ramified_167,
    fun Λ hΛ _ => network_counts_roots Λ hΛ, fun p hp h5 => twoStep_eq_240_iff p hp h5⟩

end RH.E8Level
