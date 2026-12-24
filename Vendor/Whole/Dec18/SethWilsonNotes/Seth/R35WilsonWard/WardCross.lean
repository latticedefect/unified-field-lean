import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35WilsonWard.WardIdentity

set_option autoImplicit false

open StatementsV3

namespace R35.Ward

variable {L : ℕ} [NeZero L]
local notation "Ω" => LatticeConfig 2 L
local notation "E" => wilsonExpectation 2 L

theorem delta_K (β : ℝ) (g h : Ω) (v : Ω → ℝ)
    (hgh : Commute g h) (hh : ∀ U, rate β h (g * U) = rate β h U)
    (hi : ∀ U, rate β h⁻¹ (g * U) = rate β h⁻¹ U) :
    delta g (K β h v) = K β h (delta g v) := by
  funext U
  have p : h * (g * U) = g * (h * U) := by rw [← mul_assoc, hgh.eq.symm, mul_assoc]
  have q : h⁻¹ * (g * U) = g * (h⁻¹ * U) := by
    rw [← mul_assoc, hgh.inv_right.eq.symm, mul_assoc]
  simp only [delta, K, hh, hi, p, q]
  ring

/-- With separate trials the cross entry retains its sign. The mixed
difference becomes a square when the two trials agree. -/
theorem cross (β : ℝ) (g h : Ω) {u v : Ω → ℝ} (hu : Continuous u) (hv : Continuous v)
    (hgh : Commute g h)
    (hg : ∀ U, rate β g (h * U) = rate β g U)
    (hh : ∀ U, rate β h (g * U) = rate β h U)
    (hi : ∀ U, rate β h⁻¹ (g * U) = rate β h⁻¹ U) :
    E β (fun U => K β g u U * K β h v U) =
      E β (fun U => rate β g U * rate β h U * delta h (delta g u) U * delta h (delta g v) U) := by
  let f := fun U => rate β g U * delta g u U
  have hf : Continuous f := (rate_cont β g).mul (delta_cont g hu)
  have he : E β (fun U => K β g u U * K β h v U) = E β (fun U => f U * K β h (delta g v) U) := by
    rw [show (fun U => K β g u U * K β h v U) = (fun U => K β h v U * K β g u U)
      from funext fun _ => mul_comm _ _, ward β g (K_cont β h hv) hu, delta_K β g h v hgh hh hi]
    exact congrArg (E β) (funext fun _ => mul_right_comm _ _ _)
  rw [he, ward β h hf (delta_cont g hv)]
  refine congrArg (E β) (funext fun U => ?_)
  simp only [delta, f, hg]
  ring

end R35.Ward
