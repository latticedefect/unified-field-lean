import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35WilsonWard.WardCross

set_option autoImplicit false

open StatementsV3 MeasureTheory

noncomputable section
namespace R35.Ward

variable {L : ℕ} [NeZero L]
local notation "Ω" => LatticeConfig 2 L
local notation "E" => wilsonExpectation 2 L

/-- The terms introduced when a finite difference hits a rate in K. -/
def defect (β : ℝ) (g h : Ω) (v : Ω → ℝ) (U : Ω) : ℝ :=
  delta g (rate β h) U * delta h v (g * U) +
    delta g (rate β h⁻¹) U * delta h⁻¹ v (g * U)

theorem defect_eq (β : ℝ) (g h : Ω) (v : Ω → ℝ) (hgh : Commute g h) (U : Ω) :
    delta g (K β h v) U = K β h (delta g v) U + defect β g h v U := by
  have p : h * (g * U) = g * (h * U) := by rw [← mul_assoc, hgh.eq.symm, mul_assoc]
  have q : h⁻¹ * (g * U) = g * (h⁻¹ * U) := by
    rw [← mul_assoc, hgh.inv_right.eq.symm, mul_assoc]
  simp only [defect, delta, K, p, q]
  ring

private theorem reinsert (β : ℝ) {a b c : Ω → ℝ}
    (ha : Continuous a) (hb : Continuous b) (hc : Continuous c)
    (he : E β a = E β b) : E β c = E β (fun U => b U + (c U - a U)) := by
  have hw := Real.continuous_exp.comp (wilsonAction_continuous 2 L β).neg
  have add (f : Ω → ℝ) (hf : Continuous f) :
      E β (fun U => f U + (c U - a U)) = E β f + E β (fun U => c U - a U) := by
    have hI {k : Ω → ℝ} (hk : Continuous k) :
        Integrable (fun U => k U * Real.exp (-wilsonAction 2 L β U)) (latticeHaar 2 L) :=
      YMIRBasin.ConcreteLink.integrable_config_of_continuous (hk.mul hw)
    simp only [wilsonExpectation, add_mul, integral_add (hI hf) (hI (k := fun U => c U - a U) (hc.sub ha)), add_div]
  rw [add b hb, ← he, ← add a ha]
  simp only [add_sub_cancel]

/-- For commuting rotations, even on a common face, both corrections
retain their signs. Neither rate is required to be invariant. -/
theorem correction (β : ℝ) (g h : Ω) {u v : Ω → ℝ} (hu : Continuous u) (hv : Continuous v)
    (hgh : Commute g h) :
    E β (fun U => K β g u U * K β h v U) =
      E β (fun U =>
        rate β g U * rate β h U * delta h (delta g u) U * delta h (delta g v) U +
        rate β h U * delta h (rate β g) U * delta g u (h * U) * delta h (delta g v) U +
        rate β g U * delta g u U * defect β g h v U) := by
  let f := fun U => rate β g U * delta g u U
  have hf : Continuous f := (rate_cont β g).mul (delta_cont g hu)
  have hd := delta_cont g hv
  have ha : Continuous (fun U => f U * K β h (delta g v) U) := hf.mul (K_cont β h hd)
  have hb : Continuous (fun U => rate β h U * delta h f U * delta h (delta g v) U) :=
    ((rate_cont β h).mul (delta_cont h hf)).mul (delta_cont h hd)
  have hc : Continuous (fun U => rate β g U * delta g (K β h v) U * delta g u U) :=
    ((rate_cont β g).mul (delta_cont g (K_cont β h hv))).mul (delta_cont g hu)
  rw [show (fun U => K β g u U * K β h v U) = (fun U => K β h v U * K β g u U)
    from funext fun _ => mul_comm _ _, ward β g (K_cont β h hv) hu,
    reinsert β ha hb hc (ward β h hf hd)]
  refine congrArg (E β) (funext fun U => ?_)
  rw [defect_eq β g h v hgh U]
  simp only [delta, f]
  ring

end R35.Ward
