import Vendor.Whole.Dec23.TransferOperator.SliceKernel
import YmGapWick.SpecialUnitary

/-!
# `SU(n + 1)` of the lattice specification is the submission's gauge group `suGauge n`

`StatementsV3.SUN (n + 1)` (the group under every 4D lattice object of the tree) and `(suGauge n).El` (the
submission's gauge group `YM.Gauge` at `SU(n + 1)`, in ym_gap's `YangMills.SpecialUnitary`) are the same matrices.

* `suEquiv n`: the two groups are isomorphic as topological groups, by the identity on matrices.
* `map_sunHaar`, `measurePreserving_suEquiv`: it carries `sunHaar (n + 1)` to `(suGauge n).probHaar`.
* `price_suEquiv`, `price_suEquiv_eq_plaq`: the submission's plaquette price `1 - Re tr g / (n + 1)` is the tree's
  plaquette density `RH.TransferOperator.plaq (n + 1)`.

Why it is here: every identification of the tree's 4D lattice with OpenAI's lattice law is a product of this one.
-/

set_option autoImplicit false

noncomputable section

namespace RH.OpenaiLawBridge

open MeasureTheory StatementsV3 YangMills.SpecialUnitary

/-- An element of `SU(n + 1)` as an element of the submission's `suGauge n`. -/
def toSu (n : ℕ) (U : SUN (n + 1)) : (suGauge n).El :=
  ⟨⟨U.1, (Matrix.mem_specialUnitaryGroup_iff.1 U.2).1⟩,
    (mem_suSubgroup n _).2 (Matrix.mem_specialUnitaryGroup_iff.1 U.2).2⟩

/-- An element of `suGauge n` as an element of `SU(n + 1)`. -/
def ofSu (n : ℕ) (g : (suGauge n).El) : SUN (n + 1) :=
  ⟨g.1.1, Matrix.mem_specialUnitaryGroup_iff.2 ⟨g.1.2, (mem_suSubgroup n g.1).1 g.2⟩⟩

/-- **`SU(n + 1)` of the specification is the submission's `suGauge n`**, as topological groups. -/
def suEquiv (n : ℕ) : SUN (n + 1) ≃ₜ* (suGauge n).El where
  toFun := toSu n
  invFun := ofSu n
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  continuous_toFun := continuous_induced_rng.2 (continuous_induced_rng.2 continuous_subtype_val)
  continuous_invFun := continuous_induced_rng.2 (suGauge n).continuous_mat

theorem suEquiv_apply (n : ℕ) (U : SUN (n + 1)) : suEquiv n U = toSu n U := rfl

theorem suEquiv_symm_apply (n : ℕ) (g : (suGauge n).El) : (suEquiv n).symm g = ofSu n g := rfl

/-- **The matrix of `suEquiv n U` is the matrix of `U`.** -/
theorem suEquiv_mat (n : ℕ) (U : SUN (n + 1)) :
    (suGauge n).mat (suEquiv n U) = (U : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) := rfl

/-- `suEquiv n` as a measurable equivalence (both sides carry their Borel σ-algebras). -/
def suMeas (n : ℕ) : SUN (n + 1) ≃ᵐ (suGauge n).El := (suEquiv n).toHomeomorph.toMeasurableEquiv

theorem suMeas_apply (n : ℕ) (U : SUN (n + 1)) : suMeas n U = suEquiv n U := rfl

theorem suMeas_symm_apply (n : ℕ) (g : (suGauge n).El) : (suMeas n).symm g = (suEquiv n).symm g := rfl

/-- **`suEquiv n` carries the tree's Haar measure to the submission's probability Haar measure.** -/
theorem map_sunHaar (n : ℕ) : Measure.map (suEquiv n) (sunHaar (n + 1)) = (suGauge n).probHaar := by
  have : IsProbabilityMeasure (Measure.map (suEquiv n) (sunHaar (n + 1))) :=
    Measure.isProbabilityMeasure_map (suEquiv n).continuous.measurable.aemeasurable
  exact Measure.isHaarMeasure_eq_of_isProbabilityMeasure _ _

theorem measurePreserving_suEquiv (n : ℕ) :
    MeasurePreserving (suEquiv n) (sunHaar (n + 1)) (suGauge n).probHaar :=
  ⟨(suEquiv n).continuous.measurable, map_sunHaar n⟩

theorem measurePreserving_suMeas (n : ℕ) :
    MeasurePreserving (suMeas n) (sunHaar (n + 1)) (suGauge n).probHaar :=
  measurePreserving_suEquiv n

/-- **The submission's price of `suEquiv n U` is `1 - Re tr U / (n + 1)`.** -/
theorem price_suEquiv (n : ℕ) (U : SUN (n + 1)) :
    (suGauge n).price (suEquiv n U) =
      1 - (Matrix.trace (U : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)).re / ((n + 1 : ℕ) : ℝ) := rfl

/-- **The submission's price is the tree's plaquette density** `RH.TransferOperator.plaq (n + 1)`. -/
theorem price_suEquiv_eq_plaq (n : ℕ) (U : SUN (n + 1)) :
    (suGauge n).price (suEquiv n U) = RH.TransferOperator.plaq (n + 1) U := rfl

end RH.OpenaiLawBridge
