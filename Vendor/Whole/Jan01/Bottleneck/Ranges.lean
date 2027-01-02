import Vendor.Whole.Jan01.Bottleneck.Lattice
import Vendor.Whole.Dec31.CurvatureGap.Gap

/-!
# Where the vacuum is proved to have no bottleneck

Tom, 2027-01-02: "Write it now".

`uniformGap_iff_noBottleneck` at the couplings where the tree has the gap (`RH.CurvatureGap.gap_ranges`). A reading of those theorems:
it widens none of the ranges, and weak coupling stays open.

* **`noBottleneck_ranges`**: SU(2) at `β ≤ 11/25`, SU(3) at `β < 9/40`, SU(N), `N ≥ 4`, at `β < N²/40`: one `h > 0` for every large
  side.
-/

set_option autoImplicit false

namespace RH.Bottleneck

open RH.TransferOperator

/-- One bottleneck constant for every large side. -/
def VacuumOpen (N : ℕ) (β : ℝ) : Prop :=
  ∃ h : ℝ, 0 < h ∧ ∃ L₀ : ℕ, ∀ (L : ℕ) [NeZero L], L₀ ≤ L → LatticeNoBottleneck N L β h

theorem uniformGap_iff_vacuumOpen {N : ℕ} {β : ℝ} (hβ : 0 ≤ β) : UniformGap N β ↔ VacuumOpen N β :=
  uniformGap_iff_noBottleneck hβ

/-- **The vacuum has no bottleneck**, in every large volume, at every coupling where the gap is proved. -/
theorem noBottleneck_ranges :
    (∀ β : ℝ, 0 ≤ β → β ≤ 11 / 25 → VacuumOpen 2 β) ∧
      (∀ β : ℝ, 0 ≤ β → β < 9 / 40 → VacuumOpen 3 β) ∧
      ∀ N : ℕ, 4 ≤ N → ∀ β : ℝ, 0 ≤ β → β < (N : ℝ) ^ 2 / 40 → VacuumOpen N β :=
  ⟨fun β h0 h1 ↦ (uniformGap_iff_vacuumOpen h0).1 (RH.CurvatureGap.gap_ranges.1 β h0 h1).2,
    fun β h0 h1 ↦ (uniformGap_iff_vacuumOpen h0).1 (RH.CurvatureGap.gap_ranges.2.1 β h0 h1).2,
    fun N hN β h0 h1 ↦ (uniformGap_iff_vacuumOpen h0).1 (RH.CurvatureGap.gap_ranges.2.2 N hN β h0 h1).2⟩

end RH.Bottleneck
