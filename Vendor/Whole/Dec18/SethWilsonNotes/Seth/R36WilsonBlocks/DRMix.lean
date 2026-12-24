import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R36WilsonBlocks.EXCircle

-- PORT: the next two options are the build options of the source project (its lakefile).
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000

set_option autoImplicit false
set_option relaxedAutoImplicit false
open StatementsV3 YMCentre.Compactified
noncomputable section
namespace R35.Twist

def Mix (p a : ℝ) (g h k : SUN 2) : Prop :=
  p • g.val + (1-p) • h.val = a • k.val

variable {p a : ℝ} {g h k : SUN 2}

theorem Mix.left (hm : Mix p a g h k) (r : SUN 2) : Mix p a (r*g) (r*h) (r*k) := by
  change p • (r.val * g.val) + (1-p) • (r.val * h.val) = a • (r.val * k.val)
  rw [← mul_smul_comm, ← mul_smul_comm, ← mul_add, show p • g.val + (1-p) • h.val = _ from hm,
    mul_smul_comm]

theorem Mix.right (hm : Mix p a g h k) (r : SUN 2) : Mix p a (g*r) (h*r) (k*r) := by
  change p • (g.val * r.val) + (1-p) • (h.val * r.val) = a • (k.val * r.val)
  rw [← smul_mul_assoc, ← smul_mul_assoc, ← add_mul, show p • g.val + (1-p) • h.val = _ from hm,
    smul_mul_assoc]

theorem Mix.inv (hm : Mix p a g h k) : Mix p a g⁻¹ h⁻¹ k⁻¹ := by
  unfold Mix at hm
  have ht := congrArg Matrix.conjTranspose hm
  rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_smul, star_trivial, star_trivial, star_trivial] at ht
  exact ht

theorem Mix.trace (hm : Mix p a g h k) :
    p * halfReTr g + (1-p) * halfReTr h = a * halfReTr k := by
  unfold Mix at hm
  have ht := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => (Matrix.trace M).re) hm
  simp only [Matrix.trace_add, Matrix.trace_smul, Complex.add_re, Complex.smul_re,
    smul_eq_mul] at ht
  change p * ((Matrix.trace g.val).re / 2) + (1-p) * ((Matrix.trace h.val).re / 2) =
    a * ((Matrix.trace k.val).re / 2)
  linarith only [ht]

end R35.Twist
