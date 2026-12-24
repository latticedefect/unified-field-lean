import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R36WilsonBlocks.CKScale

-- PORT: the next two options are the build options of the source project (its lakefile).
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000

set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory Filter R35.Block.Reflected StatementsV3 R35.Spokes R35.Cut R35.Block YMIRBasin.ConcreteLink
open YMCentre.Twist.ElectricRP
noncomputable section
namespace R35.Twist
namespace Short
open YMCentre.Compactified (halfReTr)

variable {L : ℕ} [NeZero L]
local notation "Ω" => LatticeConfig 2 L
local notation "H" => latticeHaar 2 L

open YMCentre.Compactified (cartan)
open YMCentre.Toy2D (cartan_zero_zero cartan_zero_one cartan_one_zero cartan_one_one)
open Real

def turn (e : Link L) (g : SUN 2) : C(Ω,Ω) :=
  ⟨shear e (ContinuousMap.const Ω g),shear_cont _ _⟩

omit [NeZero L] in
theorem on_link (e : Link L) (g : SUN 2) (u : Ω) :
    turn e g u e.1 e.2 = g * u e.1 e.2 := if_pos (show (e.1,e.2) = e from rfl)

omit [NeZero L] in
theorem off_link (e : Link L) (g : SUN 2) (u : Ω) (b : Link L) (hb : b ≠ e) :
    turn e g u b.1 b.2 = u b.1 b.2 := if_neg hb

omit [NeZero L] in
theorem back (e : Link L) (g : SUN 2) (u : Ω) :
    turn e g⁻¹ (turn e g u) = u := by
  funext z d
  by_cases h : (z,d) = e
  · subst e
    simp only [turn, ContinuousMap.coe_mk, shear, if_true, ContinuousMap.const_apply,
      inv_mul_cancel_left]
  · simp only [turn, ContinuousMap.coe_mk, shear, if_neg h]

/-- Includes a Wilson loop passing through the link once. The other
factors and all real coefficients may depend on every other link. -/
def LinearAt (e : Link L) (X : C(Ω,ℝ)) : Prop :=
  ∀ (g : SUN 2) (a : ℝ), Mix (1/2) a g g⁻¹ 1 → ∀ u : Ω,
    X (turn e g u) + X (turn e g⁻¹ u) = 2*a * X u

def D (β : ℝ) := 128 * (1 + |β|)
def coeff (β : ℝ) := 1 - 1 / D β

theorem D_pos (β : ℝ) : 0 < D β := by unfold D; positivity

theorem coeff_bounds (β : ℝ) : 0 ≤ coeff β ∧ coeff β ≤ 1 := by
  have hp := D_pos β
  have h : 1 ≤ D β := by unfold D; linarith [abs_nonneg β]
  exact ⟨sub_nonneg.mpr ((div_le_iff₀ hp).mpr (by simpa only [one_mul] using h)),
    sub_le_self _ (by positivity)⟩

private theorem dr_mix (x y p : ℝ) (hs : p * sin x = (1-p) * sin y) :
    Mix p (p*cos x + (1-p)*cos y) (diagU x) (diagU (-y)) 1 := by
  change p • (cartan x).val + (1-p) • (cartan (-y)).val =
    (p*cos x + (1-p)*cos y) • (1 : Matrix (Fin 2) (Fin 2) ℂ)
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [cartan_zero_zero, cartan_zero_one, cartan_one_zero, cartan_one_one] <;>
    simp only [← Complex.ofReal_sin, Complex.ofReal_re] <;>
    linarith only [hs]

theorem rotation (β : ℝ) :
    ∃ g : SUN 2, Mix (1/2) (coeff β) g g⁻¹ 1 := by
  let t := arccos (coeff β)
  have h : diagU (-t) = (diagU t)⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [← diagU_add, neg_add_cancel, diagU_zero]
  have hc : cos t = coeff β := cos_arccos (by linarith [(coeff_bounds β).1]) (coeff_bounds β).2
  have ht := dr_mix t t (1/2) (by ring)
  rw [h, hc, show 1/2 * coeff β + (1-1/2) * coeff β = coeff β by ring] at ht
  exact ⟨_,ht⟩

theorem min_weight (β : ℝ) :
    7/8 ≤ exp (-(16 * |β| * (1-coeff β))) := by
  apply le_trans _ (Real.add_one_le_exp _)
  unfold coeff
  rw [sub_sub_cancel, ← mul_div_assoc, mul_one]
  have h : 16*|β| / D β ≤ 1/8 := (div_le_iff₀ (D_pos β)).mpr (by unfold D; linarith)
  linarith only [h]

theorem turn_weight (β : ℝ) (hL : 2 ≤ L) (e : Link L) (g : SUN 2)
    (hg : Mix (1/2) (coeff β) g g⁻¹ 1) (u : Ω) :
    7/4 * mass β u ≤ mass β (turn e g u) + mass β (turn e g⁻¹ u) := by
  have h := spread_mass β (1/2) (coeff β) (by norm_num) (by norm_num)
    (coeff_bounds β).2 {e} hL (by simp) (turn e g u) (turn e g⁻¹ u) u
    (by
      intro b hb
      have hb' := Finset.mem_singleton.mp hb
      subst b
      rw [on_link, on_link]
      simpa only [one_mul] using hg.right (u e.1 e.2))
    (fun b hb => ⟨off_link e g u b (by simpa using hb),
      off_link e g⁻¹ u b (by simpa using hb)⟩)
  rw [Finset.card_singleton, Nat.cast_one, mul_one] at h
  have hw : 0 < mass β u := Real.exp_pos _
  linarith only [h, mul_le_mul_of_nonneg_right (min_weight β) hw.le]

/-- The same sign is good for both rotations. -/
theorem two_steps (β : ℝ) (hL : 2 ≤ L) (e : Link L) (g : SUN 2)
    (hg : Mix (1/2) (coeff β) g g⁻¹ 1) (u : Ω) :
    let good := fun r => mass β u ≤ 2 * mass β (turn e r u) ∧
      mass β u ≤ 2 * mass β (turn e r (turn e r u))
    good g ∨ good g⁻¹ := by
  have hn : 0 < mass β u := Real.exp_pos _
  have h := turn_weight β hL e g hg u
  rcases le_total (mass β (turn e g⁻¹ u)) (mass β (turn e g u)) with hs|hs
  · left
    have ha := turn_weight β hL e g hg (turn e g u)
    rw [back] at ha
    constructor <;> linarith only [hn,h,ha,hs]
  · right
    have ha := turn_weight β hL e g hg (turn e g⁻¹ u)
    rw [show turn e g (turn e g⁻¹ u) = u by simpa only [inv_inv] using back e g⁻¹ u] at ha
    constructor <;> linarith only [hn,h,ha,hs]

end Short
end R35.Twist
