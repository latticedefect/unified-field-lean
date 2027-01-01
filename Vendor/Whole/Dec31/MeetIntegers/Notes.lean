import Vendor.Whole.Dec31.MeetIntegers.Winding
import Vendor.P2M.Theorems.Thm_Zeta23_WeilEF_completedZeta_zeros_strip

/-!
# The zeros are the notes of a flow whose time is the line's time: the trace formula of the line

Tom, 2026-12-31: "tie the zeros to the line".

`Winding.lean` had the zeros as what the returns of the line leave: an equality of sums. Here the zeros are eigenvalues. constantterm/gln's flow (`RH.GLnRoots.PointsFlow`, on the points of `y² = x³ − x`; one of their 29 accepted statements) is a unitary flow, with a time `pos z` for each of its elements, whose eigenspace at `s` has the
dimension of the zero of the completed `ζ` at `s`.

* **`flowLine`**, `flowLine_mul`: each element of their flow is a time on the line of `ℤ`, and composing elements is moving along the line. So their time is the line's time.
* **`note_on_line`**: an eigenvector for the zero `ρ = ½ + iγ` turns by `e^{iγξ}` when the line moves by `ξ`. It is a note of frequency `γ` in the line's time.
* `count_eq`: in the strip the dimension of the eigenspace is the multiplicity of the zero of `ζ` (from `Zeta23.WeilEF.completedZeta_zeros_strip`).
* **`flow_trace`**: **the trace formula of the line.** For a test function `A` on `ξ > 0`: the notes of the flow, each counted by the dimension of its eigenspace, played against `A`, are the two poles, less the infinite place, less the returns of the line to all the loops, each weighed by the length of its loop. One side is the spectrum of a flow, the other its closed orbits, as in Selberg's trace formula for a surface.

**What is assumed.** The flow: it is constantterm/gln's accepted theorem `points_are_zeros_definition`, named here (`PointsFlow`), not built. Nothing else: the returns and the explicit formula are proved here.

**What this is not.** The notes and the returns are on two spaces: the flow acts on the points of a curve, the returns are those of subgroups of `ℝ`. They share the time. No one space carries both; that would be Connes' adèle class space, and it is not built here.
-/

set_option autoImplicit false

noncomputable section

namespace RH.MeetIntegers

open MeasureTheory Set Complex
open RH.Thesis RH.Thesis.LevyEnergy RH.Thesis.CC RH.ConnesVSQuad ConnesRZ
open RH.GLnRoots

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (F : PointsFlow H)

/-! ## 1. Their time is the line's -/

/-- **An element of their flow is a time on the line.** -/
def flowLine (z : F.Z) : AddSubgroup ℝ := line (F.pos z)

/-- Composing two elements is moving along the line. -/
theorem flowLine_mul (z z' : F.Z) : @flowLine H _ _ F (@HMul.hMul F.Z F.Z F.Z (@instHMul F.Z F.group.toMul) z z') = flow (F.pos z) (flowLine F z') := by
  rw [flowLine, flowLine, F.pos_mul, line_flow]

/-- **A note on the line**: an eigenvector for `ρ = ½ + iγ` turns by `e^{iγξ}` at the time `ξ = pos z`. -/
theorem note_on_line {ρ : ℂ} {v : H} (hv : v ≠ 0) (h : F.Eig ρ v) (z : F.Z) : F.U z v = Complex.exp ((ρ.im * F.pos z : ℝ) * I) • v := by
  have hr := F.re_eq_half hv h
  have h1 := h z
  have hs : (√(Real.exp (F.pos z)) : ℝ) = Real.exp (F.pos z / 2) := (Real.exp_half _).symm
  have hs0 : (Real.exp (F.pos z / 2) : ℂ) ≠ 0 := by exact_mod_cast (Real.exp_pos _).ne'
  rw [hs] at h1
  have e : Complex.exp (ρ * F.pos z) = (Real.exp (F.pos z / 2) : ℂ) * Complex.exp ((ρ.im * F.pos z : ℝ) * I) := by
    rw [Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    conv_lhs => rw [← Complex.re_add_im ρ, hr]
    push_cast; ring
  rw [e, mul_smul, ← Complex.coe_smul] at h1
  exact smul_right_injective H hs0 h1

/-! ## 2. Counting the notes -/

/-- The dimension of the eigenspace of the flow at `s`. -/
def count (s : ℂ) : ℕ := (Module.rank ℂ (Submodule.span ℂ {v : H | F.Eig s v})).toNat

theorem count_eq_order (s : ℂ) : count F s = analyticOrderNatAt completedRiemannZeta s := by
  rw [count, show Module.rank ℂ (Submodule.span ℂ {v : H | F.Eig s v}) = _ from F.dim s, Cardinal.toNat_natCast]

/-- **In the strip the dimension of the eigenspace is the multiplicity of the zero of `ζ`.** -/
theorem count_eq {s : ℂ} (h0 : 0 < s.re) (h1 : s.re < 1) : count F s = zeroMult s := by
  rw [count_eq_order, zeroMult, analyticOrderNatAt, analyticOrderNatAt, (Zeta23.WeilEF.completedZeta_zeros_strip h0 h1).2]

/-! ## 3. The trace formula -/

/-- **The trace formula of the line**: the notes of the flow, counted by the dimension of their eigenspaces, are the poles, less the infinite place, less the returns of the line. -/
theorem flow_trace {A : ℝ → ℝ} (hA : IsPos A) : HasSum (fun ρ : {s : ℂ // IsCriticalZero s} => (count F ρ.1 : ℂ) * ∫ ξ : ℝ, (A ξ : ℂ) * Complex.exp (ρ.1 * ξ))
    (((∫ ξ, A ξ) + (∫ ξ, Real.exp ξ * A ξ) - ∫ ξ, A ξ ∂((volume.restrict (Ioi 0)).withDensity (fun ξ => .ofReal (1 - Real.exp (-2 * ξ))⁻¹) + returns lattices) : ℝ) : ℂ) := by
  have h := zeros_from_returns hA
  have e : (fun ρ : {s : ℂ // IsCriticalZero s} => (count F ρ.1 : ℂ) * ∫ ξ : ℝ, (A ξ : ℂ) * Complex.exp (ρ.1 * ξ)) = fun ρ => (zeroMult ρ.1 : ℂ) * ∫ ξ : ℝ, (A ξ : ℂ) * Complex.exp (ρ.1 * ξ) :=
    funext fun ρ => by rw [count_eq F ρ.2.2.1 ρ.2.2.2]
  rw [e]; exact h

/-- **The notes of the flow are exactly the zeros**, each with its multiplicity. -/
theorem notes_are_zeros {s : ℂ} (h0 : 0 < s.re) (h1 : s.re < 1) : (∃ v, v ≠ 0 ∧ F.Eig s v) ↔ IsCriticalZero s := by
  rw [F.exists_eig_iff, order_ne_zero_iff h0 h1]
  exact ⟨fun h => ⟨h, h0, h1⟩, fun h => h.1⟩

end RH.MeetIntegers

end

#print axioms RH.MeetIntegers.flowLine_mul
#print axioms RH.MeetIntegers.note_on_line
#print axioms RH.MeetIntegers.count_eq
#print axioms RH.MeetIntegers.flow_trace
#print axioms RH.MeetIntegers.notes_are_zeros
