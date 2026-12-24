import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35WilsonMixedLoss.ContrastBalance
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35WilsonMixedLoss.ContrastSite
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35WilsonMixedLoss.ContrastFresh
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35WilsonMixedLoss.ContrastHarmonic

set_option autoImplicit false
set_option maxHeartbeats 240000

open StatementsV3 MeasureTheory YMIRBasin.ConcreteLink

noncomputable section
namespace R35.Cut

variable {L : ℕ}
local notation "Ω" => LatticeConfig 2 L
local notation "H" => latticeHaar 2 L

theorem exchange_splice (A : Finset (Link L)) (x y u v : Ω) :
    exchange A (splice A x u, splice A y v) = (splice A x v, splice A y u) := by
  apply Prod.ext <;> funext z i <;> by_cases h : (z,i) ∈ A <;> simp [exchange, splice, h]

private theorem harmonic_ratio {a b c d : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    2 * (a * d) * (b * c) / (a * d + b * c) = harmonic a b c d := by
  rw [harmonic, div_eq_div_iff (by positivity) (by positivity)]
  field_simp

variable [NeZero L] (β : ℝ) (A : Finset (Link L))

/-- The unnormalized full Wilson density with the A-links supplied by u. -/
def fiberWeight (u x : Ω) : ℝ :=
  Real.exp (-wilsonAction 2 L β (splice A x u))

omit [NeZero L] in
theorem splice_diff_cont {F : Ω → ℝ} (hf : Continuous F) (u v : Ω) :
    Continuous (fun x => F (splice A x u) - F (splice A x v)) :=
  (hf.comp (splice_cont A u)).sub (hf.comp (splice_cont A v))

theorem fiberWeight_cont (u : Ω) : Continuous (fiberWeight β A u) :=
  Real.continuous_exp.comp ((wilsonAction_continuous 2 L β).comp (splice_cont A u)).neg

theorem fiberWeight_pos (u x : Ω) : 0 < fiberWeight β A u x := Real.exp_pos _

private theorem harmonic_density (x y u v : Ω) :
    let p := (splice A x u, splice A y v)
    Real.exp (exponent β p) * (1 - contrast β A p) =
      harmonic (fiberWeight β A u x) (fiberWeight β A v x)
        (fiberWeight β A u y) (fiberWeight β A v y) := by
  dsimp only
  rw [contrast, field, exp_tanh_balance _ _, exchange_splice]
  simp only [exponent, Real.exp_add]
  exact harmonic_ratio (fiberWeight_pos β A u x) (fiberWeight_pos β A v x)
    (fiberWeight_pos β A u y) (fiberWeight_pos β A v y)

def mixedDensity (F : Ω → ℝ) (p : Pair L) : ℝ :=
  Real.exp (exponent β p) * jumpCross β A F p

theorem mixedDensity_cont {F : Ω → ℝ} (hf : Continuous F) :
    Continuous (mixedDensity β A F) :=
  (Real.continuous_exp.comp (continuous_exponent β)).mul (jumpCross_cont β A hf)

theorem mixedDensity_eq (F : Ω → ℝ) (x y u v : Ω) :
    mixedDensity β A F (splice A x u, splice A y v) =
      harmonic (fiberWeight β A u x) (fiberWeight β A v x)
        (fiberWeight β A u y) (fiberWeight β A v y) *
        ((F (splice A x u) - F (splice A x v)) * (F (splice A y u) - F (splice A y v))) := by
  rw [mixedDensity, jumpCross, ← mul_assoc, harmonic_density]
  simp only [jump, returnJump, exchange_splice]

/-- A signed reading at fixed u,v. The two exterior integrations use
independent full Haar configurations, including the unused A-coordinates. -/
def signedFiber (F : Ω → ℝ) (u v : Ω) : ℝ :=
  ∫ x, 2 * fiberWeight β A u x / (fiberWeight β A u x / fiberWeight β A v x + 1) *
    (F (splice A x u) - F (splice A x v)) ∂H

theorem signedFiber_sq {F : Ω → ℝ} (hf : Continuous F) (u v : Ω) :
    signedFiber β A F u v ^ 2 ≤
      ∫ x, ∫ y, mixedDensity β A F (splice A x u, splice A y v) ∂H ∂H := by
  simp_rw [mixedDensity_eq]
  exact harmonic_floor H (fiberWeight β A u) (fiberWeight β A v)
    (fun x => F (splice A x u) - F (splice A x v))
    (fiberWeight_cont β A u) (fiberWeight_cont β A v) (splice_diff_cont A hf u v)
    (fiberWeight_pos β A u) (fiberWeight_pos β A v)

theorem jumpCross_fresh {F : Ω → ℝ} (hf : Continuous F) :
    average β (jumpCross β A F) =
      (∫ u, ∫ v, ∫ x, ∫ y, mixedDensity β A F (splice A x u, splice A y v) ∂H ∂H ∂H ∂H) /
        (2 * wilsonPartitionFunction 2 L β ^ 2) :=
  congrArg (· / (2 * wilsonPartitionFunction 2 L β ^ 2))
    (integral_fresh A (mixedDensity_cont β A hf))

theorem jumpCross_nonneg {F : Ω → ℝ} (hf : Continuous F) :
    0 ≤ average β (jumpCross β A F) := by
  rw [jumpCross_fresh β A hf]
  exact div_nonneg (integral_nonneg fun u => integral_nonneg fun v =>
    (sq_nonneg _).trans (signedFiber_sq β A hf u v)) (by positivity)

end R35.Cut
