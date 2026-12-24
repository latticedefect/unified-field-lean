import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R36WilsonBlocks.SLRotate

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

/-- A three-point recurrence separates the constant from the linear
coefficient. The two rotations have the same sign. -/
theorem three (a x y z b : ℝ) (ha : 0 ≤ a) (hb : a ≤ 1) (hx : z+x = 2*a*y) :
    (1-a)^2 * x^2 ≤ 3 * ((x-b)^2 + (y-b)^2 + (z-b)^2) := by
  let r := (1-2*a)*(x-b)
  let s := 2*a*(y-b)
  let t := -(z-b)
  have he : 2*(1-a)*x = r+s+t := by unfold r s t; linarith only [hx]
  have h₁ : r^2 ≤ (x-b)^2 := by
    unfold r
    rw [mul_pow]
    exact mul_le_of_le_one_left (sq_nonneg _)
      (by linarith only [mul_nonneg ha (sub_nonneg.mpr hb)])
  have h₂ : s^2 ≤ 4*(y-b)^2 := by
    unfold s
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (by nlinarith only [ha,hb]) (sq_nonneg _)
  have h₃ : t^2 = (z-b)^2 := neg_sq _
  have ht : (r+s+t)^2 ≤ 3*(r^2+s^2+t^2) := by
    linarith only [sq_nonneg (r-s), sq_nonneg (s-t), sq_nonneg (t-r)]
  rw [← he] at ht
  linarith only [ht,h₁,h₂,h₃,sq_nonneg (x-b),sq_nonneg (z-b)]

def point (β : ℝ) (X : C(Ω,ℝ)) (u : Ω) := X u ^ 2 * mass β u

theorem point_nonneg (β : ℝ) (X : C(Ω,ℝ)) (u : Ω) : 0 ≤ point β X u :=
  mul_nonneg (sq_nonneg _) (Real.exp_pos _).le

theorem forward (β : ℝ) (e : Link L) (g : SUN 2)
    (hg : Mix (1/2) (coeff β) g g⁻¹ 1)
    (X Y : C(Ω,ℝ)) (hx : LinearAt e X) (hy : Supports ({e} : Finset (Link L))ᶜ Y)
    (u : Ω) (h₁ : mass β u ≤ 2 * mass β (turn e g u))
    (h₂ : mass β u ≤ 2 * mass β (turn e g (turn e g u))) :
    (1-coeff β)^2 * point β X u ≤
      6 * (point β (X-Y) u + point β (X-Y) (turn e g u) +
        point β (X-Y) (turn e g (turn e g u))) := by
  have h := hx g _ hg (turn e g u)
  rw [back] at h
  have hv (v : Ω) : Y (turn e g v) = Y v :=
    hy _ _ fun b hb => off_link e g v b (by simpa using hb)
  have hw : 0 < mass β u := Real.exp_pos _
  have ht := mul_le_mul_of_nonneg_right
    (three _ _ _ _ (Y u) (coeff_bounds β).1 (coeff_bounds β).2 h) hw.le
  simp only [point, ContinuousMap.sub_apply, hv]
  linarith only [ht, mul_le_mul_of_nonneg_left h₁ (sq_nonneg (X (turn e g u) - Y u)),
    mul_le_mul_of_nonneg_left h₂ (sq_nonneg (X (turn e g (turn e g u)) - Y u)),
    mul_nonneg (sq_nonneg (X u - Y u)) hw.le]

theorem stencil (β : ℝ) (hL : 2 ≤ L) (e : Link L) (g : SUN 2)
    (hg : Mix (1/2) (coeff β) g g⁻¹ 1)
    (X Y : C(Ω,ℝ)) (hx : LinearAt e X) (hy : Supports ({e} : Finset (Link L))ᶜ Y)
    (u : Ω) :
    let P := point β (X-Y)
    (1-coeff β)^2 * point β X u ≤ 6 * (P u + P (turn e g u) +
      P (turn e g (turn e g u)) + P (turn e g⁻¹ u) + P (turn e g⁻¹ (turn e g⁻¹ u))) := by
  intro P
  have hn (v : Ω) : 0 ≤ P v := point_nonneg _ _ _
  rcases two_steps β hL e g hg u with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
  · have ht := forward β e g hg X Y hx hy u h₁ h₂
    unfold P at *
    linarith only [ht, hn (turn e g⁻¹ u), hn (turn e g⁻¹ (turn e g⁻¹ u))]
  · have hi : Mix (1/2) (coeff β) g⁻¹ (g⁻¹)⁻¹ 1 := by
      simpa only [inv_one] using hg.inv
    have ht := forward β e g⁻¹ hi X Y hx hy u h₁ h₂
    unfold P at *
    linarith only [ht, hn (turn e g u), hn (turn e g (turn e g u))]

end Short
end R35.Twist
