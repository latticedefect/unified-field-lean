import Vendor.Whole.Dec29.DeuringCount.LatticeProof

/-!
# Check: the count from the orientation statements is the kernel's `deuring_count`

Tom, 2026-12-29: "close Deuring's count".

* **`deuringCount_list_of_deuringCount`**: `RH.WeilES.DeuringCount p` in the list form of `RH.LefschetzTau.deuring_count`,
  `24 · #{(A, B) : a_E = t} = (p − 1) · 12H(4p − t²)` (`card_modelsWithTrace`);
* **`deuringCount_list_of_orientation`**: that list form at every prime `p ≥ 5` from `MultiplierMemMaximal p` and
  `SwapLift p`;
* `check_five`, `check_seven`: at `p = 5, 7` the statement reached is word for word the kernel's
  `RH.LefschetzTau.deuring_count`, which `decide` proves from the point counts.
-/

set_option autoImplicit false

noncomputable section

open RH.LefschetzTau RH.WeilES

namespace RH.DeuringCount

variable {p : ℕ} [hp : Fact p.Prime]

/-- **`DeuringCount p` in the list form of the kernel's `deuring_count`.** -/
theorem deuringCount_list_of_deuringCount (h5 : 5 ≤ p) (hD : DeuringCount p) :
    ∀ t ∈ hasseRange p, 24 * deuringCount p t = (p - 1) * RH.Gross23.hurwitz12 (4 * p - t ^ 2).toNat := by
  intro t ht
  have h := hD t ht
  have hc : ((modelsWithTrace p t).card : ℚ) = (deuringCount p t : ℚ) := by
    exact_mod_cast card_modelsWithTrace p h5 t
  rw [hc, hurwitzH] at h
  apply Nat.cast_injective (R := ℚ)
  push_cast [Nat.cast_sub hp.out.one_lt.le]
  rw [h]
  ring

/-- **Deuring's count in list form at every prime `p ≥ 5`, from the orientation statements.** -/
theorem deuringCount_list_of_orientation (h5 : 5 ≤ p) (hO2 : MultiplierMemMaximal p) (hO3 : SwapLift p) :
    ∀ t ∈ hasseRange p, 24 * deuringCount p t = (p - 1) * RH.Gross23.hurwitz12 (4 * p - t ^ 2).toNat :=
  deuringCount_list_of_deuringCount h5 (deuringCount_of_orientation h5 hO2 hO3)

/-- At `p = 5` the conditional count and the kernel's `deuring_count` are one statement. -/
theorem check_five [Fact (Nat.Prime 5)] (hO2 : MultiplierMemMaximal 5) (hO3 : SwapLift 5) :
    (∀ t ∈ hasseRange 5, 24 * deuringCount 5 t = (5 - 1) * RH.Gross23.hurwitz12 (4 * 5 - t ^ 2).toNat) ∧
      (∀ t ∈ hasseRange 5, 24 * deuringCount 5 t = (5 - 1) * RH.Gross23.hurwitz12 (4 * 5 - t ^ 2).toNat) :=
  ⟨deuringCount_list_of_orientation (by norm_num) hO2 hO3, deuring_count 5 (by simp)⟩

/-- At `p = 7` the conditional count and the kernel's `deuring_count` are one statement. -/
theorem check_seven [Fact (Nat.Prime 7)] (hO2 : MultiplierMemMaximal 7) (hO3 : SwapLift 7) :
    (∀ t ∈ hasseRange 7, 24 * deuringCount 7 t = (7 - 1) * RH.Gross23.hurwitz12 (4 * 7 - t ^ 2).toNat) ∧
      (∀ t ∈ hasseRange 7, 24 * deuringCount 7 t = (7 - 1) * RH.Gross23.hurwitz12 (4 * 7 - t ^ 2).toNat) :=
  ⟨deuringCount_list_of_orientation (by norm_num) hO2 hO3, deuring_count 7 (by simp)⟩

end RH.DeuringCount
