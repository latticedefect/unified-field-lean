import Vendor.Whole.Jan02.E8Level.Readings
import Vendor.Whole.Jan01.OneLagrangian.Derivation

/-!
# α at the level the roots of `E₈` pick: the network of α's derivation is the one whose two-step count is the root count

Tom, 2027-01-02: "Make the level an output of α's derivation: alpha_chain at the prime whose count is E₈'s roots"
(`dag/plans/2027-01-02_e8_level_next.md`, item 2).

**What was there.** `RH.OneLagrangian.alpha_chain` (join 965) derives `1/α = 137.0359991494…` from four premises; the first is that a site
has the network at 167 inside (`goesOut`, with the spectrum `spec167` of the tree's `B₂(167)`), the second that matter goes by the roots
of `E₈` (`e8RootsDbl`). Join 990: at every prime level `p ≥ 5`, for every maximal order of every definite algebra ramified exactly at `p`,
`6 tr B(2)² − 4h` is the number of roots of `E₈` exactly when `p = 167` (`e8_roots_fix_the_level`). Ch. 6: the tree's `B₂(167)` has
`6σ₂ − 4H = 240` (`D4_167_eq_roots_E8`), with `σ₂ = tr B₂(167)² = 50` and `H = 15` (`σ_values`).

**Proved.**
* **`counts_167`**: at the level 167 Eichler gives `tr B(2)² = E(4) + 2E(1) = 50` and `h = E(1) = 15`: the two counts of the tree's
  `B₂(167)` (`tree_has_the_level's_counts`).
* **`alpha_at_root_level`**: for every prime level `p ≥ 5`, every definite algebra ramified exactly at `p` and every maximal order whose
  network has `6 tr B(2)² − 4h` equal to the number of roots of `E₈`: `p = 167`, and for every chance on the roots that treats them
  alike and loses nothing, light on the network of that level has exactly one `b` with nothing lost, `137.035999149400900 < b <
  137.035999149400901`.

**What it changes.** The first premise named a level. Now the level is what the second premise, the roots matter goes by, selects among
all prime levels by the count `6 tr B(2)² − 4h`; the network of the derivation has that level's counts.

**What it is not.** The network in `goesOut` is the tree's matrix `B₂(167)`; that it is FLT's class set at 167 up to the order of the
classes is not proved here. What is proved is that the two have the same `tr B(2)²` and `h`, and that the level is the one the roots
select. The premise that matter goes by the roots of `E₈`, and the coefficients 6 and −4 of Ch. 6's count, stay put in.

**Triviality check.** Join 990 and join 965 side by side, with the counts at 167 by the kernel.
-/

set_option autoImplicit false

noncomputable section

namespace RH.E8Level

open scoped Quaternion
open RH.EichlerTrace QuaternionAlgebra CerednikDrinfeld RH.Thesis.PackingE8

/-- **At the level 167 Eichler gives the tree's two counts**: `tr B(2)² = 50`, `h = 15`. -/
theorem counts_167 : eichlerSumP 167 4 + 2 * eichlerSumP 167 1 = 50 ∧ eichlerSumP 167 1 = 15 := by
  constructor <;> decide +kernel

/-- **The tree's `B₂(167)` has the counts of the level the roots pick**: `σ₂ = 50`, `H = 15`, as Eichler at 167, and
`6σ₂ − 4H` is the number of roots of `E₈`. -/
theorem tree_has_the_levels_counts :
    RH.Thesis.Framework.Constants.σ 2 = 50 ∧ RH.Thesis.Framework.Constants.H_167 = 15 ∧
      eichlerSumP 167 4 + 2 * eichlerSumP 167 1 = 50 ∧ eichlerSumP 167 1 = 15 ∧
      6 * RH.Thesis.Framework.Constants.σ 2 - 4 * (RH.Thesis.Framework.Constants.H_167 : ℤ) = e8RootsDbl.card := by
  refine ⟨RH.Thesis.Framework.Constants.σ_values.2.1, rfl, counts_167.1, counts_167.2, ?_⟩
  rw [RH.Thesis.Framework.Alpha.Ch6.D4_167_eq_roots_E8, RH.Thesis.Framework.Constants.roots_E8_card]

/-- **α at the level the roots pick.** If the network of a maximal order of a definite algebra ramified exactly at a prime `p ≥ 5`
has `6 tr B(2)² − 4h` equal to the number of roots of `E₈`, then `p = 167`, and for every chance on the roots that treats them alike
and loses nothing, light on the network of that level has exactly one `b > 3` at which nothing is lost, and
`137.035999149400900 < b < 137.035999149400901`. -/
theorem alpha_at_root_level (p : ℕ) [Fact p.Prime] (h5 : 5 ≤ p) {a b : ℚ} (hdef : IsDefiniteRamifiedExactlyAt a b p)
    (Λ : Submodule ℤ ℍ[ℚ, a, b]) (hΛ : IsMaximalOrder Λ) [Fintype (ClassSet (Submodule.finiteIdeleStabilizer Λ))]
    (hroots : 6 * (((classSetHeckeMatrix (Submodule.finiteIdeleStabilizer Λ) (primeHeckeSet Λ 2) *
        classSetHeckeMatrix (Submodule.finiteIdeleStabilizer Λ) (primeHeckeSet Λ 2)).trace : ℤ) : ℚ) -
      4 * (Fintype.card (ClassSet (Submodule.finiteIdeleStabilizer Λ)) : ℚ) = (e8RootsDbl.card : ℚ)) :
    p = 167 ∧
      ∀ {w : (Fin 8 → ℤ) → ℝ}, RH.CuspDressing.Alike w → ∑ v ∈ e8RootsDbl, w v = 1 → ∀ {v : Fin 8 → ℤ}, v ∈ e8RootsDbl →
        ∀ {L : Fin 15}, RH.GapSurvival.spec167 L = 3 → ∀ {δ : ℝ}, (δ : ℂ) = RH.OneLagrangian.hopBesideSea L (w v) →
          ∃ β₀ : ℝ, (137035999149400900 / 10 ^ 15 : ℝ) < β₀ ∧ β₀ < 137035999149400901 / 10 ^ 15 ∧
            ∀ β : ℝ, 3 < β → (RH.OneLagrangian.goesOut δ β = 1 ↔ β = β₀) :=
  ⟨(e8_roots_fix_the_level p h5 hdef Λ hΛ).1 hroots,
    fun {_} alike kept {_} hv {_} light {_} hδ => RH.OneLagrangian.alpha_chain alike kept hv light hδ⟩

end RH.E8Level
