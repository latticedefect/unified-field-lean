import Vendor.Whole.Dec25.PenroseTwistor.KerrTwistor
import Vendor.Whole.Dec25.PositiveGeometry.Amplituhedron
import Vendor.Whole.Dec25.PositiveGeometry.Wavefunction

/-!
# The poles of the amplituhedron and of the wavefunction are Penrose's light cone

Tom, 2026-12-25: "can you connect with penrose and other things".

**Penrose**: a point of space-time is a line in twistor space, the twistors of the light rays through it, and two points are joined by a light ray exactly
when their lines meet. The tree has his twistor of a point and a light direction, `RH.PenroseTwistor.twistor p Y = (Y, ζ − Y v, u + Y ζ')`. The external data
of the amplituhedron at `m = 4` are such twistors (A. Hodges, arXiv:0905.1473; Arkani-Hamed and Trnka, arXiv:1312.2007, notation section), and its boundaries are at
`⟨i i+1 j j+1⟩ = 0`.

* `tw p l`: the twistor in homogeneous coordinates; `tw_eq_twistor`: at `l = (1, Y)` it is the tree's `twistor p Y`.
* **`bracket_eq_interval`**: over any commutative ring `⟨a b c d⟩ = ⟨ab⟩ ⟨cd⟩ · interval p q` for `a, b` on the line of `p` and `c, d` on the line of `q`.
  `interval_nullPt`: on the tree's null coordinates the interval is half of `Δx² + Δy² + Δz² − Δt²`.
* **`share_ray_iff`**: two points have a common light ray exactly when their interval is zero; `bracket_eq_zero_iff`: exactly when the bracket is zero.
* `bracketFour_zero`, **`positive_never_light`**: at `k = 0` the bracket of `Amplituhedron.lean` is this one, and for positive external data the interval between
  the points of two separate pairs is never zero: positivity keeps the corners of the polygon off each other's light cones.
* **`propagator_eq_interval`**, `amp_eq_interval`: the propagator `1/(y² − E²)` of the wavefunction's residue, `y = |k|`, is one over twice the interval from the
  origin to `(E, k)`. So the poles of both objects are at light-like separation.

**Triviality check.** `bracket_eq_interval` is a determinant; the content is what it identifies: the boundary brackets of one file are the light cone of another. The
data of the amplituhedron in Minkowski space are complex; `positive_never_light` is about real twistors, that is signature `(2, 2)`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.PositiveGeometry

open Matrix RH.PenroseTwistor

section Ring

variable {R : Type*} [CommRing R]

/-- The twistor of the point `p = (u, ζ, ζ', v)` and the light direction `l`, in homogeneous coordinates. -/
def tw (p : R × R × R × R) (l : R × R) : Fin 4 → R :=
  ![l.1, l.2, l.1 * p.2.1 - l.2 * p.2.2.2, l.1 * p.1 + l.2 * p.2.2.1]

/-- The interval between two points: `Δu Δv + Δζ Δζ'`. -/
def interval (p q : R × R × R × R) : R := (q.1 - p.1) * (q.2.2.2 - p.2.2.2) + (q.2.1 - p.2.1) * (q.2.2.1 - p.2.2.1)

/-- The bracket of four twistors. -/
def br4 (a b c d : Fin 4 → R) : R := (Matrix.of ![a, b, c, d]).det

/-- **The bracket of two lines of twistors is the interval between their points.** -/
theorem bracket_eq_interval (p q : R × R × R × R) (a b c d : R × R) :
    br4 (tw p a) (tw p b) (tw q c) (tw q d) = (a.1 * b.2 - a.2 * b.1) * (c.1 * d.2 - c.2 * d.1) * interval p q := by
  simp [br4, tw, interval, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
  ring

end Ring

/-- At `l = (1, Y)` the homogeneous twistor is the tree's `twistor p Y`. -/
theorem tw_eq_twistor (p : Pt) (Y : ℂ) : tw p (1, Y) = ![1, (twistor p Y).1, (twistor p Y).2.1, (twistor p Y).2.2] := by
  simp [tw, twistor]

/-- **On the null coordinates of two events the interval is Minkowski's**, up to the factor `½`. -/
theorem interval_nullPt (t x y z t' x' y' z' : ℝ) : interval (nullPt t x y z) (nullPt t' x' y' z') =
    (((x' - x) ^ 2 + (y' - y) ^ 2 + (z' - z) ^ 2 - (t' - t) ^ 2 : ℝ) : ℂ) / 2 := by
  have h := sqrt_two_sq
  have h0 := sqrt_two_ne
  unfold interval nullPt
  push_cast
  field_simp
  rw [h]
  linear_combination (-(2 : ℂ) * ((y' : ℂ) - y) ^ 2) * Complex.I_sq

section Field

variable {K : Type*} [Field K]

/-- **Two points are on one light ray exactly when their interval is zero.** -/
theorem share_ray_iff (p q : K × K × K × K) : (∃ l : K × K, l ≠ 0 ∧ tw p l = tw q l) ↔ interval p q = 0 := by
  have hdet : (!![q.2.1 - p.2.1, -(q.2.2.2 - p.2.2.2); q.1 - p.1, q.2.2.1 - p.2.2.1] : Matrix (Fin 2) (Fin 2) K).det = interval p q := by
    rw [Matrix.det_fin_two_of, interval]
    ring
  rw [← hdet, ← Matrix.exists_mulVec_eq_zero_iff]
  constructor
  · rintro ⟨l, hl, h⟩
    refine ⟨![l.1, l.2], fun h0 => hl (Prod.ext (congrFun h0 0) (congrFun h0 1)), ?_⟩
    have h2 := congrFun h 2
    have h3 := congrFun h 3
    simp only [tw, Matrix.cons_val] at h2 h3
    ext i
    fin_cases i
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      linear_combination -h2
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      linear_combination -h3
  · rintro ⟨v, hv, h⟩
    refine ⟨(v 0, v 1), fun h0 => hv ?_, ?_⟩
    · ext i
      fin_cases i
      · exact congrArg Prod.fst h0
      · exact congrArg Prod.snd h0
    · have h2 := congrFun h 0
      have h3 := congrFun h 1
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h2 h3
      ext i
      fin_cases i
      · rfl
      · rfl
      · simp only [tw, Fin.reduceFinMk, Matrix.cons_val]
        linear_combination -h2
      · simp only [tw, Fin.reduceFinMk, Matrix.cons_val]
        linear_combination -h3

/-- **The bracket vanishes exactly when the two points are joined by a light ray**, for two different rays taken through each. -/
theorem bracket_eq_zero_iff {p q : K × K × K × K} {a b c d : K × K} (hab : a.1 * b.2 - a.2 * b.1 ≠ 0) (hcd : c.1 * d.2 - c.2 * d.1 ≠ 0) :
    br4 (tw p a) (tw p b) (tw q c) (tw q d) = 0 ↔ ∃ l : K × K, l ≠ 0 ∧ tw p l = tw q l := by
  rw [share_ray_iff, bracket_eq_interval, mul_eq_zero, or_iff_right (mul_ne_zero hab hcd)]

end Field

/-- At `k = 0` the bracket of the amplituhedron's boundaries is the bracket of four twistors. -/
theorem bracketFour_zero (Y : Matrix (Fin 0) (Fin (0 + 4)) ℝ) (z z' w w' : Fin 4 → ℝ) : bracketFour Y z z' w w' = br4 z z' w w' := by
  unfold bracketFour br4
  congr 1
  ext i j
  fin_cases i
  · exact (addRow_castSucc _ w' 0 j).trans ((addRow_castSucc _ w 0 j).trans ((addRow_castSucc _ z' 0 j).trans (addRow_last Y z j)))
  · exact (addRow_castSucc _ w' 1 j).trans ((addRow_castSucc _ w 1 j).trans (addRow_last _ z' j))
  · exact (addRow_castSucc _ w' 2 j).trans (addRow_last _ w j)
  · exact addRow_last _ w' j

/-- **Positive external data keep off the light cone**: if two of the twistors are on the line of `p` and two later ones on the line of `q`, the interval between `p` and
`q` is not zero. -/
theorem positive_never_light {n : ℕ} {Z : Matrix (Fin n) (Fin 4) ℝ} (hZ : PosData Z) {i i' j j' : Fin n} (h1 : i < i') (h2 : i' < j) (h3 : j < j')
    {p q : ℝ × ℝ × ℝ × ℝ} {a b c d : ℝ × ℝ} (hi : Z i = tw p a) (hi' : Z i' = tw p b) (hj : Z j = tw q c) (hj' : Z j' = tw q d) :
    0 < (a.1 * b.2 - a.2 * b.1) * (c.1 * d.2 - c.2 * d.1) * interval p q := by
  have hg : StrictMono ![i, i', j, j'] := by
    intro x y hxy
    fin_cases x <;> fin_cases y <;> simp at hxy ⊢ <;> first
      | exact h1
      | exact h2
      | exact h3
      | exact h1.trans h2
      | exact h2.trans h3
      | exact h1.trans (h2.trans h3)
  have h := hZ _ hg
  rw [← bracket_eq_interval, ← hi, ← hi', ← hj, ← hj']
  have e : (Matrix.of ![Z i, Z i', Z j, Z j']) = Z.submatrix ![i, i', j, j'] id := by
    ext x y
    fin_cases x <;> rfl
  unfold br4
  rw [e]
  exact h

/-- **The propagator is the light cone**: `y² − E² = 2 · interval`, from the origin to the event `(E, k)`, when `y = |k|`. -/
theorem propagator_eq_interval {y E k₁ k₂ k₃ : ℝ} (h : y ^ 2 = k₁ ^ 2 + k₂ ^ 2 + k₃ ^ 2) :
    ((y ^ 2 - E ^ 2 : ℝ) : ℂ) = 2 * interval (nullPt 0 0 0 0) (nullPt E k₁ k₂ k₃) := by
  rw [interval_nullPt, h]
  push_cast
  ring

/-- **The amplitude's poles are light-like**: the factor of an edge that carries the momentum `k` and the energy below it is one over twice the interval. -/
theorem amp_eq_interval {y k₁ k₂ k₃ : ℝ} (h : y ^ 2 = k₁ ^ 2 + k₂ ^ 2 + k₃ ^ 2) (S T : Diagram ℝ) :
    (((Diagram.graft y S T).amp : ℝ) : ℂ) = S.amp * T.amp * (2 * interval (nullPt 0 0 0 0) (nullPt T.energy k₁ k₂ k₃))⁻¹ := by
  rw [← propagator_eq_interval h, Diagram.amp]
  push_cast
  ring

end RH.PositiveGeometry

#print axioms RH.PositiveGeometry.bracket_eq_interval
#print axioms RH.PositiveGeometry.interval_nullPt
#print axioms RH.PositiveGeometry.share_ray_iff
#print axioms RH.PositiveGeometry.bracket_eq_zero_iff
#print axioms RH.PositiveGeometry.positive_never_light
#print axioms RH.PositiveGeometry.amp_eq_interval
