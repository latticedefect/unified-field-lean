import Vendor.Whole.Jan02.NightLight.CurveBody
import Vendor.Whole.Jan02.NightLight.CrystalMotion
import Vendor.Whole.Dec29.HurwitzP2.Reduction

/-!
# Frobenius turns the crystal of light about the curve's own displacement

Tom, 2027-01-02: "relativistic equations =, frobenius summing and multiplying". Frobenius has `α + β = a`, `αβ = p`; here it is a motion of the crystal of light, and what it keeps at rest is the curve.

**What the tree had**, used by name. Binary quadratic forms under whole matrices (`RH.HurwitzP2.act`, `val`, `disc`). The displacement `(#E(𝔽_p), 1, p)` of a curve (`CurveBody.curveVec`, `curve_body`). What a whole matrix does to the crystal (`CrystalMotion.lor`).

* `form x`: a displacement as a binary quadratic form. **`interval_is_disc`**: the interval is minus the discriminant. **`form_lor`**: a matrix acts on the crystal as it acts on forms.
* `frob a p = (0 p; −1 a)`: the matrix of trace `a` and determinant `p`. **`frobenius_fixes_body`**: with the trace of a curve it takes the curve's displacement to `p` times itself: that direction does not turn.
* **`trace_is_turn`**: for `a = 2√p cos θ` the trace on the crystal is `p (1 + 2 cos 2θ)`, that of a turn by `2θ` with the scale `p`.
* **`half_turn`**: for trace 0 two steps are the scale `p²` and nothing else: one is a half-turn.

**What it teaches.** Hecke's step is a boost (`HeckeBoost.lean`) and Frobenius is a turn, in one space with one form. A turn has something at rest; here it is the curve itself, as its numbers of points.

**Triviality check.** The action on forms is the symmetric square, and the form kept is the norm of `ℤ[π]`: both known. New is that it is the curve's displacement in the crystal.

**Beside `RH.LightVortex.curve_moves`.** There the spin matrix `diag(α, α⁻¹)` turns space-time by the same `2θ` and boosts it by `log p`. Here `p` is a scale and no boost. They are different motions with the same turn.
-/

set_option autoImplicit false

noncomputable section

namespace RH.NightLight.FrobeniusTurns

open RH.ColourStack RH.HurwitzP2 RH.NightLight.CurveBody RH.NightLight.CrystalMotion Matrix

/-- A displacement as a binary quadratic form. -/
def form (x : Disp) : ℤ × ℤ × ℤ := (x 1, x 0 - x 1 - x 2, x 2)

theorem val_form (x : Disp) (u v : ℤ) : val (form x) u v = worth x u v := rfl

/-- **The interval is minus the discriminant.** -/
theorem interval_is_disc (x : Disp) : interval x = -disc (form x) := by simp only [interval, disc, form]; ring

/-- **A matrix acts on the crystal as it acts on forms.** -/
theorem form_lor (M : Matrix (Fin 2) (Fin 2) ℤ) (x : Disp) : form (lor M x) = act (form x) M := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [form, lor, act, val, worth] <;> ring

/-- The matrix of Frobenius on `1`, `−π`: trace `a`, determinant `p`. -/
def frob (a p : ℤ) : Matrix (Fin 2) (Fin 2) ℤ := !![0, p; -1, a]

theorem frob_det (a p : ℤ) : (frob a p).det = p := by rw [frob, det_fin_two_of]; ring

theorem frob_trace (a p : ℤ) : (frob a p).trace = a := by simp [frob, trace_fin_two]

/-- **Frobenius keeps the direction of its own curve's displacement** and stretches it by `p`. -/
theorem frobenius_fixes_body {p : ℕ} [Fact p.Prime] (W : WeierstrassCurve (ZMod p)) [W.IsElliptic] :
    lor (frob W.traceOfFrobenius p) (curveVec W) = (p : ℤ) • curveVec W := by
  have h := card_eq W
  ext i
  fin_cases i <;> simp [lor, frob, worth, curveVec, h] <;> ring

/-- **The trace on the crystal is that of a turn by `2θ`**, times `p`, for `a = 2√p cos θ`. -/
theorem trace_is_turn {a p : ℤ} (hp : 0 ≤ p) {θ : ℝ} (h : (a : ℝ) = 2 * √(p : ℝ) * Real.cos θ) :
    ((∑ i, lor (frob a p) (Pi.single i 1) i : ℤ) : ℝ) = p * (1 + 2 * Real.cos (2 * θ)) := by
  have hs : √(p : ℝ) ^ 2 = p := Real.sq_sqrt (by exact_mod_cast hp)
  rw [trace_lor, frob_det, frob_trace]
  push_cast
  rw [h, Real.cos_two_mul]
  linear_combination (4 * Real.cos θ ^ 2) * hs

/-- **With trace 0 two steps of Frobenius are the scale `p²` and nothing else**: one is a half-turn. -/
theorem half_turn (p : ℤ) (x : Disp) : lor (frob 0 p) (lor (frob 0 p) x) = p ^ 2 • x := by
  ext i
  fin_cases i <;> simp [lor, frob, worth] <;> ring

end RH.NightLight.FrobeniusTurns

#print axioms RH.NightLight.FrobeniusTurns.interval_is_disc
#print axioms RH.NightLight.FrobeniusTurns.form_lor
#print axioms RH.NightLight.FrobeniusTurns.frobenius_fixes_body
#print axioms RH.NightLight.FrobeniusTurns.trace_is_turn
#print axioms RH.NightLight.FrobeniusTurns.half_turn
