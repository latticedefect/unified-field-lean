import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R36WilsonBlocks.BLResidual

-- PORT: the next two options are the build options of the source project (its lakefile).
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000

set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory Filter R35.Block.Reflected StatementsV3 R35.Spokes R35.Cut R35.Block YMIRBasin.ConcreteLink
open YMCentre.Twist.ElectricRP R35.Twist R35.Twist.Binary
noncomputable section

#print axioms MeasureTheory.Integrable.integral_eq_integral_meas_lt
#print axioms MeasureTheory.MeasurePreserving.setLIntegral_comp_preimage
#print axioms MeasureTheory.withDensity_mono
#print axioms MeasureTheory.prod_withDensity
#print axioms MeasureTheory.Measure.prod_prod
#print axioms MeasureTheory.ext_of_forall_integral_eq_of_IsFiniteMeasure
#print axioms setIntegral_withDensity_eq_setIntegral_toReal_smul
#print axioms Real.add_one_le_exp
#print axioms Real.exp_one_gt_d9
#print axioms R35.Cut.field_boundary
#print axioms R35.Cut.field_cap
#print axioms R35.Cut.exchange_integral
#print axioms R35.Twist.row_obstruction
#print axioms R35.Twist.row_cov
#print axioms R35.Twist.residual_decay
#print axioms R35.Twist.Binary.tailInt
#print axioms R35.Twist.Binary.cInt
#print axioms R35.Twist.Binary.sweep
#print axioms R35.Twist.Binary.centre
#print axioms R35.Twist.Binary.wing_level
#print axioms R35.Twist.Binary.wing_sweep
#print axioms R35.Twist.Binary.scaled_square
#print axioms R35.Twist.Binary.wing_sum
#print axioms R35.Twist.Binary.wing_loss
#print axioms R35.Twist.Binary.centered_square
#print axioms R35.Twist.Binary.cuts_loss
#print axioms R35.Twist.rowLaw_finite
#print axioms R35.Twist.rowLaw_integral
#print axioms R35.Twist.rowLaw_loss
#print axioms R35.Twist.Binary.crossing_le
#print axioms R35.Twist.Binary.failed_upper
#print axioms R35.Twist.half_cuts
#print axioms R35.Twist.cut_sign
#print axioms R35.Twist.residual_of_cuts
#print axioms R35.Twist.cut_decay
#print axioms R35.Twist.cheap_step
#print axioms R35.Twist.binary_obstruction
#print axioms R35.Twist.Binary.swap_preserves
#print axioms R35.Twist.Binary.twin_swap
#print axioms R35.Twist.Binary.twin_cont
#print axioms R35.Twist.Binary.twin_density
#print axioms R35.Twist.Binary.swap_integral
#print axioms R35.Twist.Binary.odds_arith
#print axioms R35.Twist.Binary.error_odds
#print axioms R35.Twist.Binary.error_preimage
#print axioms R35.Twist.Binary.odds_identity
#print axioms R35.Twist.Binary.small_moment
#print axioms R35.Twist.Binary.log_barrier
#print axioms R35.Twist.Binary.tolerance
#print axioms R35.Twist.Binary.obstruction_from_error
#print axioms R35.Twist.Binary.size_barrier
#print axioms R35.Twist.Binary.read_pin
#print axioms R35.Twist.Binary.sheet_obstruction

example {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℝ}
    (hi : Integrable f μ) (hp : 0 ≤ᵐ[μ] f) :
    (∫ z, f z ∂μ) = ∫ t in Set.Ioi 0, μ.real {z | t < f z} :=
  hi.integral_eq_integral_meas_lt hp

example {α : Type*} [MeasurableSpace α] [TopologicalSpace α] [CompactSpace α]
    [OpensMeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ] {u v : α → ℝ}
    (hu : Continuous u) (hv : Continuous v) (hz : ∫ z, u z ∂μ = 0)
    (hc : Cuts μ u v (1/2)) :
    (1/15:ℝ) * (∫ z, u z ^ 2 ∂μ) ≤ ∫ z, (u z - v z)^2 ∂μ :=
  cuts_loss μ hu hv hz hc (t := 1/4) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

variable {n h : ℕ} [NeZero (n*h)]
local notation "Λ" => LatticeConfig 2 (n*h)

example (β : ℝ) (hn : 8 ≤ n) (hh : 2 ≤ h) (i j : Fin n)
    (ha : ¬ Apart i j) (hord : j.val.succ = i.val ∨ j.val.succ = n + i.val)
    (x : Λ) (X Y : C(Λ,ℝ)) (K : ℕ → ℕ) (hk : Monotone K) (hd : K 24 + 2 < h) :
    let A := mask (h:=h) 0 i
    let B := mask (h:=h) 0 j
    let S := A ∪ B
    (∀ a < 24, RowCuts β S B x (cutTime h j (K a)) (cutTime h j (K (a+1))) (1/2)) →
    Supports (spatialRim 0 A B) X → Supports (spatialRim 0 B A) Y →
    Quiet B X → conditionalMean β S X x = 0 →
    2 * conditionalMean β S (X*Y) x ≤
      15/34 * (conditionalMean β S (X*X) x + conditionalMean β S (Y*Y) x) := by
  intro A B S hc hx hy hq hz
  exact sub_nonpos.mp (cut_sign β hn hh i j ha hord x (half_cuts β i j x K hk hd hc)
    X Y hx hy hq hz)

example (β : ℝ) (hn : 8 ≤ n) (hh : 2 ≤ h) (hc : CutCriterion β n h) :
    Residual β n h := residual_of_cuts β hn hh hc

example (β : ℝ) (hn : 8 ≤ n) (hh : 11 ≤ h) (i j : Fin n)
    (ha : ¬ Apart i j) (hord : j.val.succ = i.val ∨ j.val.succ = n + i.val)
    (x : Λ) (X Y : C(Λ,ℝ)) :
    let A := mask (h:=h) 0 i
    let B := mask (h:=h) 0 j
    let S := A ∪ B
    let Q := fun a => rowPred β S (B \ A) x X a
    let μ := rowLaw β S x
    let ν := μ.prod μ
    let d := h - 3
    let b := (d:ℝ)/8
    Supports (spatialRim 0 A B) X → Supports (spatialRim 0 B A) Y →
    Quiet B X → conditionalMean β S X x = 0 → 0 < signedPair β S (15/34) X Y x →
    ∃ a < d, ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∃ l r : ℝ,
      let P := {z | l < σ * pin S x (Q a) z}
      let R := {z | r < σ * pin S x (Q (a+1)) z}
      let D := (P ∩ R) ×ˢ (Pᶜ ∩ Rᶜ)
      0 < μ.real P ∧ 2 * μ.real P ≤ μ.real Set.univ ∧
      errorMass μ P R < Real.sqrt (8/(d:ℝ)) * μ.real P ∧
      Reads (spatialRow (cutTime h j a)) P ∧ Reads (spatialRow (cutTime h j (a+1))) R ∧
      Reads (spatialRow (cutTime h j a))ᶜ R ∧
      0 < ν.real D ∧
      ∀ T : Finset (Link (n*h)), Reads T P → Reads Tᶜ R →
        b * (∫ p in D, Real.exp (-2 * field β T (twin S x p)) ∂ν) < ν.real D ∧
        Real.log b * ν.real D < 2 * (∫ p in D, field β T (twin S x p) ∂ν) ∧
        Real.log b < 4 * |β| * (R35.Cut.boundary T).card :=
  sheet_obstruction β hn hh i j ha hord x X Y
