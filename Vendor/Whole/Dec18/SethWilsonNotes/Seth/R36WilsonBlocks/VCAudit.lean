import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R36WilsonBlocks.VCResidual

-- PORT: the next two options are the build options of the source project (its lakefile).
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000

set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory Filter R35.Block.Reflected StatementsV3 R35.Spokes R35.Cut R35.Block YMIRBasin.ConcreteLink
open YMCentre.Twist.ElectricRP
noncomputable section
open R35.Twist

#print axioms MeasureTheory.condExp_condExp_of_le
#print axioms MeasureTheory.norm_condExpL2_le
#print axioms ProbabilityTheory.integral_condVar_add_variance_condExp
#print axioms Real.log_le_sub_one_of_pos
#print axioms Real.log_div
#print axioms Real.log_mul
#print axioms Real.log_lt_log
#print axioms Finset.sum_range_sub
#print axioms Finset.prod_range_succ
#print axioms ZMod.val_natCast_of_lt
#print axioms R35.Block.mean_rim
#print axioms R35.Block.quiet_mean
#print axioms R35.Twist.edge_log
#print axioms R35.Twist.shear_refresh
#print axioms R35.Twist.residual_decay
#print axioms R35.Twist.FrontBase.sub_cross
#print axioms R35.Twist.FrontBase.sub_total
#print axioms R35.Twist.FrontBase.exclusive_distance
#print axioms R35.Twist.FrontBase.band_mono
#print axioms R35.Twist.FrontBase.band_inside
#print axioms R35.Twist.front_mono
#print axioms R35.Twist.front_sub
#print axioms R35.Twist.front_start
#print axioms R35.Twist.front_inside
#print axioms R35.Twist.front_local
#print axioms R35.Twist.pred_high
#print axioms R35.Twist.pred_le
#print axioms R35.Twist.pred_zero
#print axioms R35.Twist.front_row
#print axioms R35.Twist.one_row
#print axioms R35.Twist.pin_total_vc
#print axioms R35.Twist.pin_mul_vc
#print axioms R35.Twist.pin_zero_vc
#print axioms R35.Twist.row_cov
#print axioms R35.Twist.row_ceiling
#print axioms R35.Twist.pred_row
#print axioms R35.Twist.row_floor
#print axioms R35.Twist.log_loss
#print axioms R35.Twist.RowMove.id
#print axioms R35.Twist.RowMove.comp
#print axioms R35.Twist.rowMove_shear
#print axioms R35.Twist.RowMove.foldr
#print axioms R35.Twist.paired_square
#print axioms R35.Twist.move_le
#print axioms R35.Twist.move_le_cov
#print axioms R35.Twist.zero_gain
#print axioms R35.Twist.row_obstruction
#print axioms R35.Twist.rigid_row
#print axioms R35.Twist.row_sign
#print axioms R35.Twist.three_rows
#print axioms R35.Twist.residual_of_rows
#print axioms R35.Twist.row_decay
#print axioms R35.Twist.move_modulus
#print axioms R35.Twist.shear_action
#print axioms R35.Twist.shear_cost
#print axioms R35.Twist.cut_link
#print axioms R35.Twist.shear_obstruction

example {α : Type*} {m₁ m₂ m₀ : MeasurableSpace α} (h₁ : m₁ ≤ m₂) (h₂ : m₂ ≤ m₀)
    {μ : @Measure α m₀} [SigmaFinite (μ.trim h₂)] (f : α → ℝ) :
    (condExp m₁ μ (condExp m₂ μ f)) =ᵐ[μ] (condExp m₁ μ f) :=
  MeasureTheory.condExp_condExp_of_le h₁ h₂

variable {n h : ℕ} [NeZero (n*h)]
local notation "Λ" => LatticeConfig 2 (n*h)

example (β : ℝ) (hn : 8 ≤ n) (hh : 2 ≤ h) (i j : Fin n)
    (ha : ¬ Apart i j) (hord : j.val.succ = i.val ∨ j.val.succ = n + i.val)
    (x : Λ) (X Y : C(Λ,ℝ)) (K : ℕ → ℕ) (hk : Monotone K) (hd : K 3 + 2 < h) :
    let A := mask (h:=h) 0 i
    let B := mask (h:=h) 0 j
    let S := A ∪ B
    (∀ a < 3, RowGain β S B x (cutTime h j (K a)) (cutTime h j (K (a+1))) (7/16)) →
    Supports (spatialRim 0 A B) X → Supports (spatialRim 0 B A) Y →
    Quiet B X → conditionalMean β S X x = 0 →
    2 * conditionalMean β S (X*Y) x ≤
      15/34 * (conditionalMean β S (X*X) x + conditionalMean β S (Y*Y) x) := by
  intro A B S hgain hx hy hq hz
  exact sub_nonpos.mp (row_sign β hn hh i j ha hord x (three_rows β i j x K hk hd hgain)
    X Y hx hy hq hz)

example (β : ℝ) (hn : 8 ≤ n) (hh : 4 ≤ h) (hr : RowCriterion β n h) :
    Residual β n h := residual_of_rows β hn (by omega) hr

example (β : ℝ) (hn : 8 ≤ n) (hh : 4 ≤ h) (i j : Fin n)
    (ha : ¬ Apart i j) (hord : j.val.succ = i.val ∨ j.val.succ = n + i.val)
    (x : Λ) (X Y : C(Λ,ℝ)) :
    let A := mask (h:=h) 0 i
    let B := mask (h:=h) 0 j
    let S := A ∪ B
    Supports (spatialRim 0 A B) X → Supports (spatialRim 0 B A) Y →
    Quiet B X → conditionalMean β S X x = 0 → 0 < signedPair β S (15/34) X Y x →
    ∃ a < h-3, ∃ U : C(Λ,ℝ), Supports (spatialRow (cutTime h j a)) U ∧ Quiet B U ∧
      conditionalMean β S U x = 0 ∧ 0 < total β S x (U*U) ∧
      (∀ g : C(Λ,Λ), RowMove S (S \ spatialRow (cutTime h j (a+1))) x g →
        moveCost β S x U g < (-Real.log ((15/34:ℝ)^2) / ((h-3:ℕ):ℝ)) * total β S x (U*U)) ∧
      ∀ e ∈ spatialRow (cutTime h j a), ∀ M : C(Λ,SUN 2),
        (∀ u v : Λ, M (splice {e} u v) = M u) →
        (∀ u, 16*|β| * phase (M u) ≤ 1) →
        let D := U - U.comp ⟨shear e M, shear_cont e M⟩
        total β S x (D*D) < 2 * (1 + Real.exp 1) * (-Real.log ((15/34:ℝ)^2) / ((h-3:ℕ):ℝ)) * total β S x (U*U) :=
  shear_obstruction β hn hh i j ha hord x X Y

example (M n : ℕ → ℕ → ℕ) (H s : ℕ → ℕ)
    [∀ k v, NeZero (M k v)] [∀ k v, NeZero (n k v*H k)]
    (β : ℕ → ℝ)
    (F : ∀ k v, C(LatticeConfig 2 (2*M k v), ℝ))
    (hh : ∀ k, 2 ≤ H k) (hvol : ∀ k, Tendsto (M k) atTop atTop)
    (hL : ∀ k v, 2*M k v = n k v*H k)
    (ht : ∀ᶠ k in atTop, ∀ᶠ v in atTop,
      RowCriterion (β k) (n k v) (H k))
    (hF : ∀ᶠ k in atTop, ∀ᶠ v in atTop, InTimes 0 (fun p => p < s k*H k) (F k v))
    (hC : ∀ᶠ k in atTop, ∃ C : ℝ, ∀ᶠ v in atTop, sigmaW (β k) (F k v) ≤ C)
    {B : ℝ} (hB : ∀ᶠ k in atTop,
      limsup (fun v => connected (β k) (F k v) (H k) 0) atTop ≤ B) (m : ℕ) :
    let G := fun j k => limsup (fun v => connected (β k) (F k v) (H k) j) atTop
    0 ≤ limsup (G m) atTop ∧
      limsup (G m) atTop ≤ (16/25:ℝ)^m * limsup (G 0) atTop :=
  row_decay M n H s β F hh hvol hL ht hF hC hB m
