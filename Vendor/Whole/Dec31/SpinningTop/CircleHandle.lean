import Vendor.Whole.Dec31.SpinningTop.EulerFactors

/-!
# The circle and the handle

Tom, 2026-12-31: "the circle is ramajana and the off the line is the handle racket".

One statement for a body with whole moments `0 < a < b < c`:

* **The moving body is on Ramanujan's circle.** At every odd prime where the top is on the level of no axis, the Euler factor is `(1 − αX)(1 − ᾱX)` with `|α| = √p` (`factor_turn`).
* **The handle is a line.** Over `ℝ` the smooth points of the node of the steady spin about the middle axis are the group `ℝˣ`, a line of boosts, along which the flip walks (`racket_units`, `flip_is_boost`).
* **The two stable axes are circles.** Over `ℝ` the smooth points of their nodes embed, as a group, in the unit circle of `ℂ`, by the Cayley map `t ↦ (t − s)/(t + s)` with `s = i√(−C)` (`real_node_circle`).
* **Frobenius says which.** At every prime `ℓ ≡ −1 (mod 4N)`, its sign is `+1` (the line) at the middle axis and `−1` (the circle) at the other two (`frobenius_reads_stability`).

**What it teaches.** The racket has three circles and one line. When the body moves, Frobenius turns on Ramanujan's circle. When it spins steadily about a stable axis, its node is a circle too, a rotation that brings a wobble back. Only the
handle, the middle axis, is a line, a boost with no way back, and that is the flip.

**Triviality check.** Each piece is in the tree. New: the circle of the stable nodes over `ℝ` (`real_node_circle`), and the one statement.
-/

set_option autoImplicit false
set_option linter.unusedVariables false

noncomputable section

namespace RH.SpinningTop

open RH.FreyStitch (freyAB)
open RH.FreyCollapse (freyC nodal nodalAt shift uIn toUnitsIn cayley tOf)
open WeierstrassCurve Polynomial ComplexConjugate

/-- The Cayley map of a real node with `C < 0`, `s = i√(−C)`, takes every smooth point to the unit circle. -/
theorem uIn_norm_one {C r : ℝ} (hr : r ≠ 0) (P : (nodal C).toAffine.Point) :
    ‖uIn Complex.ofRealHom ((r : ℂ) * Complex.I) P‖ = 1 := by
  rcases P with _ | ⟨x, y, h⟩
  · simp [uIn, tOf, cayley]
  · simp only [uIn, tOf, Option.map_some, cayley, Complex.ofRealHom_eq_coe]
    set t : ℝ := y / x
    have e : (t : ℂ) - r * Complex.I = conj ((t : ℂ) + r * Complex.I) := by simp [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]; ring
    have hne : (t : ℂ) + r * Complex.I ≠ 0 := fun h0 => hr (by have := congrArg Complex.im h0; simpa using this)
    rw [norm_div, e, Complex.norm_conj, div_self (norm_ne_zero_iff.2 hne)]

/-- **A real node with `C < 0` is a circle**: its smooth points embed, as a group, in the unit circle of `ℂ`. -/
theorem real_node_circle {A B : ℝ} (hab : ¬(A = 0 ∧ B = 0)) (h : A * B * (A + B) = 0) (hneg : freyC A B < 0) :
    ∃ φ : (freyAB A B).toAffine.Point →+ Additive ℂˣ, Function.Injective φ ∧ ∀ P, ‖((Additive.toMul (φ P) : ℂˣ) : ℂ)‖ = 1 := by
  classical
  have hc : freyC A B ≠ 0 := hneg.ne
  have hK : ringChar ℝ ≠ 2 := by rw [ringChar.eq_zero]; norm_num
  set r := √(-freyC A B) with hr
  have hr0 : r ≠ 0 := (Real.sqrt_pos.2 (neg_pos.2 hneg)).ne'
  have hs : ((r : ℂ) * Complex.I) ^ 2 = Complex.ofRealHom (freyC A B) := by
    rw [mul_pow, Complex.I_sq, ← Complex.ofReal_pow, hr, Real.sq_sqrt (neg_pos.2 hneg).le, Complex.ofRealHom_eq_coe]; push_cast; ring
  rw [RH.FreyCollapse.freyAB_eq_nodalAt hab h]
  refine ⟨(toUnitsIn hK hc Complex.ofRealHom hs).comp (shift (RH.FreyCollapse.freyR A B) (freyC A B)).toAddMonoidHom,
    fun P Q e => (shift _ _).injective (RH.FreyCollapse.toUnitsIn_injective hK hc Complex.ofRealHom hs (by exact e)), fun P => ?_⟩
  simpa [toUnitsIn] using uIn_norm_one hr0 (shift (RH.FreyCollapse.freyR A B) (freyC A B) P)

/-- **The circle and the handle.** -/
theorem circle_and_handle {a b c w : ℤ} (ha : 0 < a) (hab : a < b) (hbc : b < c) (hw : w ≠ 0) :
    Nonempty ((freyAB (legA (a : ℝ) b c 0 w 0) (legB (a : ℝ) b c 0 w 0)).toAffine.Point ≃+ Additive ℝˣ) ∧
      (∃ φ : (freyAB (legA (a : ℝ) b c w 0 0) (legB (a : ℝ) b c w 0 0)).toAffine.Point →+ Additive ℂˣ,
        Function.Injective φ ∧ ∀ P, ‖((Additive.toMul (φ P) : ℂˣ) : ℂ)‖ = 1) ∧
      (∃ φ : (freyAB (legA (a : ℝ) b c 0 0 w) (legB (a : ℝ) b c 0 0 w)).toAffine.Point →+ Additive ℂˣ,
        Function.Injective φ ∧ ∀ P, ‖((Additive.toMul (φ P) : ℂˣ) : ℂ)‖ = 1) ∧
      (∀ (ℓ : ℕ) [Fact ℓ.Prime], (ℓ : ZMod (4 * (modulus a b c).natAbs)) = -1 → ¬ (ℓ : ℤ) ∣ w →
        frobSign ℓ a b c w 0 0 = -1 ∧ frobSign ℓ a b c 0 w 0 = 1 ∧ frobSign ℓ a b c 0 0 w = -1) ∧
      (∀ (x y z : ℤ) (p : ℕ) [Fact p.Prime], p ≠ 2 →
        ¬ (p : ℤ) ∣ legA a b c x y z * legB a b c x y z * (legA a b c x y z + legB a b c x y z) →
        ∃ α : ℂ, ‖α‖ = √(p : ℝ) ∧ ∀ T : ℂ, (factor (topQ a b c x y z) p).eval₂ (Int.castRingHom ℂ) T = (1 - α * T) * (1 - conj α * T)) := by
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have hab' : (a : ℝ) < b := by exact_mod_cast hab
  have hbc' : (b : ℝ) < c := by exact_mod_cast hbc
  have hw' : (w : ℝ) ≠ 0 := by exact_mod_cast hw
  have hb' := ha'.trans hab'
  have hc' := hb'.trans hbc'
  obtain ⟨r1, -, r3⟩ := rate_signs ha' hab' hbc' hw'
  refine ⟨racket_units ha' hab' hbc' hw', ?_, ?_, fun ℓ _ hℓ hℓw => frobenius_reads_stability ha hab hbc hℓ hℓw,
    fun x y z p _ hp2 hp => factor_turn hp2 hp⟩
  · obtain ⟨n1, n2, n3⟩ := node_first ha'.ne' hb'.ne' hc'.ne' hw' hab'.ne' (hab'.trans hbc').ne'
    refine real_node_circle (fun e => n2 e.1) (by rw [n1, mul_zero, zero_mul]) ?_
    rw [n3]; exact mul_neg_of_pos_of_neg (by positivity) r1
  · obtain ⟨n1, n2, n3⟩ := node_last ha'.ne' hb'.ne' hc'.ne' hw' hbc'.ne' (hab'.trans hbc').ne'
    refine real_node_circle (fun e => n2 e.2) (by rw [n1, zero_mul, zero_mul]) ?_
    rw [n3]; exact mul_neg_of_pos_of_neg (by positivity) r3

end RH.SpinningTop
