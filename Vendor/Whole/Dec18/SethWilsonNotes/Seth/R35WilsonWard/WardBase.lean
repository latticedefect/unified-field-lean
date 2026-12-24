import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35CenteredWilson.CutBoundary

set_option autoImplicit false

open StatementsV3

noncomputable section
namespace R35.Ward

variable {L : ℕ}
local notation "Ω" => LatticeConfig 2 L

def delta (g : Ω) (u : Ω → ℝ) (U : Ω) : ℝ := u U - u (g * U)

theorem delta_cont (g : Ω) {u : Ω → ℝ} (hu : Continuous u) : Continuous (delta g u) :=
  hu.sub (hu.comp (continuous_const.mul continuous_id))

variable [NeZero L]

def rate (β : ℝ) (g U : Ω) : ℝ :=
  Real.exp (-wilsonAction 2 L β (g * U)) /
    (Real.exp (-wilsonAction 2 L β U) + Real.exp (-wilsonAction 2 L β (g * U)))

def K (β : ℝ) (g : Ω) (u : Ω → ℝ) (U : Ω) : ℝ :=
  rate β g U * delta g u U + rate β g⁻¹ U * delta g⁻¹ u U

theorem rate_ratio (β : ℝ) (g U : Ω) :
    rate β g U = 1 / (1 +
      Real.exp (wilsonAction 2 L β (g * U) - wilsonAction 2 L β U)) := by
  rw [rate, show wilsonAction 2 L β (g * U) - wilsonAction 2 L β U =
    -wilsonAction 2 L β U - -wilsonAction 2 L β (g * U) from by ring, Real.exp_sub]
  field_simp
  ring

theorem rate_cont (β : ℝ) (g : Ω) : Continuous (rate β g) := by
  have hc := Real.continuous_exp.comp (wilsonAction_continuous 2 L β).neg
  have hg := hc.comp (show Continuous (fun U : Ω => g * U) from continuous_const.mul continuous_id)
  exact hg.div (hc.add hg) fun _ => (add_pos (Real.exp_pos _) (Real.exp_pos _)).ne'

theorem K_cont (β : ℝ) (g : Ω) {u : Ω → ℝ} (hu : Continuous u) :
    Continuous (K β g u) :=
  ((rate_cont β g).mul (delta_cont g hu)).add ((rate_cont β g⁻¹).mul (delta_cont g⁻¹ hu))

end R35.Ward
