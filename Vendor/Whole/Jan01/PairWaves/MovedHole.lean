import Vendor.Whole.Jan01.PairWaves.BodyField
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# A hole that moves, in the field of another body

What is the field near a body that moves, where another body has the potential `c`? The body is a hole of the mass `m`, and the answer is the exact hole, seen by other clocks and rulers.

* `toOwn`: the change to the body's own coordinates: first to the clocks and rulers of the place, which the other body has slowed and stretched, then to those that go with it (Lorentz). `lorentz_sq`, **`seen`**: what a metric with one rate for clocks and one for rulers looks like from the place, exactly. `own_far`: how far a place is from the body by its own rulers.
* `roundHole`, `movedHole`: the hole at rest in round places, and its pullback. `moved_eq`.
* **`hole_moved`**: to the order that is asked its metric is that of `slowMetric` for `U = c + m/r`, `V = m v/r` and `ψ = m (2v² − ½(n·v)² − c)/r`.

**What it teaches.** The term `−c m/r` in `ψ` is no new force. The hole has its own mass by its own rulers, and the rulers there are longer: seen from far away it weighs less, by the share of the other's potential. That is the energy between the two, in the field.
**Triviality check.** An exact change of coordinates and one expansion. That a potential that is the same everywhere can be taken away by clocks and rulers is the principle of equivalence, here without acceleration.
-/

set_option autoImplicit false

noncomputable section

namespace RH.PairWaves

open Filter Topology RH.GravityLaw RH.GravityLaw.Linearised RH.GravityLaw.Calculus
open scoped Matrix

/-! ## 1. The change of coordinates -/

/-- The product of two vectors of space, and the square of the length. -/
def dot3 (a b : Fin 3 → ℝ) : ℝ := a 0 * b 0 + a 1 * b 1 + a 2 * b 2

/-- The rate of clocks and of rulers where the other bodies have the potential `c`, to the order that is asked: `α² = 1 − 2sc + 2s²c²`, `β² = 1 + 2sc`, `s = ε²`. -/
def rateA (s c : ℝ) : ℝ := √(1 - 2 * s * c + 2 * s ^ 2 * c ^ 2)
def rateB (s c : ℝ) : ℝ := √(1 + 2 * s * c)

/-- The velocity by those clocks and rulers, and the factor of Lorentz. -/
def own (s c : ℝ) (v : Fin 3 → ℝ) (i : Fin 3) : ℝ := rateB s c / rateA s c * v i
def lorentz (s c : ℝ) (v : Fin 3 → ℝ) : ℝ := (√(1 - s * dot3 (own s c v) (own s c v)))⁻¹

/-- **To the body's own clock and rulers**: first to those of the place, then to those that move with it. -/
def toOwn (ε c : ℝ) (v : Fin 3 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  let α := rateA (ε ^ 2) c; let β := rateB (ε ^ 2) c; let w := own (ε ^ 2) c v; let γ := lorentz (ε ^ 2) c v; let κ := γ ^ 2 / (γ + 1)
  !![γ * α, -(γ * ε * β * w 0), -(γ * ε * β * w 1), -(γ * ε * β * w 2);
     -(γ * ε * α * w 0), β * (1 + κ * ε ^ 2 * w 0 * w 0), β * (κ * ε ^ 2 * w 0 * w 1), β * (κ * ε ^ 2 * w 0 * w 2);
     -(γ * ε * α * w 1), β * (κ * ε ^ 2 * w 1 * w 0), β * (1 + κ * ε ^ 2 * w 1 * w 1), β * (κ * ε ^ 2 * w 1 * w 2);
     -(γ * ε * α * w 2), β * (κ * ε ^ 2 * w 2 * w 0), β * (κ * ε ^ 2 * w 2 * w 1), β * (1 + κ * ε ^ 2 * w 2 * w 2)]

/-- A metric with one rate for clocks and one for rulers. -/
def twoRates (N R : ℝ) : Matrix (Fin 4) (Fin 4) ℝ := Matrix.diagonal ![-N, R, R, R]

section change
variable {ε c : ℝ} {v : Fin 3 → ℝ}

/-- What is small enough. -/
structure SmallO (ε c : ℝ) (v : Fin 3 → ℝ) : Prop where
  a : 0 < 1 - 2 * ε ^ 2 * c + 2 * ε ^ 4 * c ^ 2
  b : 0 < 1 + 2 * ε ^ 2 * c
  v : ε ^ 2 * ((1 + 2 * ε ^ 2 * c) * dot3 v v) < 1 - 2 * ε ^ 2 * c + 2 * ε ^ 4 * c ^ 2

theorem small_ev (c : ℝ) (v : Fin 3 → ℝ) : ∀ᶠ ε in 𝓝 (0 : ℝ), SmallO ε c v := by
  have h1 : ContinuousAt (fun ε : ℝ => 1 - 2 * ε ^ 2 * c + 2 * ε ^ 4 * c ^ 2) 0 := by fun_prop
  have h2 : ContinuousAt (fun ε : ℝ => 1 + 2 * ε ^ 2 * c) 0 := by fun_prop
  have h3 : ContinuousAt (fun ε : ℝ => 1 - 2 * ε ^ 2 * c + 2 * ε ^ 4 * c ^ 2 - ε ^ 2 * ((1 + 2 * ε ^ 2 * c) * dot3 v v)) 0 := by fun_prop
  filter_upwards [h1.eventually (lt_mem_nhds (by norm_num : (0 : ℝ) < 1 - 2 * 0 ^ 2 * c + 2 * 0 ^ 4 * c ^ 2)), h2.eventually (lt_mem_nhds (by norm_num : (0 : ℝ) < 1 + 2 * 0 ^ 2 * c)),
    h3.eventually (lt_mem_nhds (by norm_num : (0 : ℝ) < 1 - 2 * 0 ^ 2 * c + 2 * 0 ^ 4 * c ^ 2 - 0 ^ 2 * ((1 + 2 * 0 ^ 2 * c) * dot3 v v)))] with ε a b d
  exact ⟨a, b, by linarith⟩

theorem rate_sq (h : SmallO ε c v) : 0 < rateA (ε ^ 2) c ∧ rateA (ε ^ 2) c ^ 2 = 1 - 2 * ε ^ 2 * c + 2 * ε ^ 4 * c ^ 2 ∧ 0 < rateB (ε ^ 2) c ∧ rateB (ε ^ 2) c ^ 2 = 1 + 2 * ε ^ 2 * c := by
  have e : 1 - 2 * ε ^ 2 * c + 2 * (ε ^ 2) ^ 2 * c ^ 2 = 1 - 2 * ε ^ 2 * c + 2 * ε ^ 4 * c ^ 2 := by ring
  unfold rateA rateB; rw [e]
  exact ⟨Real.sqrt_pos.2 h.a, Real.sq_sqrt h.a.le, Real.sqrt_pos.2 h.b, Real.sq_sqrt h.b.le⟩

theorem lorentz_sq (h : SmallO ε c v) : 0 < lorentz (ε ^ 2) c v ∧ lorentz (ε ^ 2) c v ^ 2 * (1 - ε ^ 2 * dot3 (own (ε ^ 2) c v) (own (ε ^ 2) c v)) = 1 := by
  obtain ⟨a0, a2, b0, b2⟩ := rate_sq h
  have e : dot3 (own (ε ^ 2) c v) (own (ε ^ 2) c v) = (1 + 2 * ε ^ 2 * c) * dot3 v v / (1 - 2 * ε ^ 2 * c + 2 * ε ^ 4 * c ^ 2) := by
    rw [← a2, ← b2]; unfold dot3 own; field_simp
  have p : 0 < 1 - ε ^ 2 * dot3 (own (ε ^ 2) c v) (own (ε ^ 2) c v) := by
    rw [e, sub_pos, ← mul_div_assoc, div_lt_one h.a]; exact h.v
  refine ⟨inv_pos.2 (Real.sqrt_pos.2 p), ?_⟩
  rw [lorentz, inv_pow, Real.sq_sqrt p.le, inv_mul_cancel₀ p.ne']

/-- The entries of a metric with two rates, seen from the place. -/
theorem seen (h : SmallO ε c v) (N R : ℝ) : (toOwn ε c v)ᵀ * twoRates N R * toOwn ε c v = Matrix.of fun a b : Fin 4 =>
    let α := rateA (ε ^ 2) c; let β := rateB (ε ^ 2) c; let γ := lorentz (ε ^ 2) c v; let u : Fin 4 → ℝ := ![α, -(ε * β * own (ε ^ 2) c v 0), -(ε * β * own (ε ^ 2) c v 1), -(ε * β * own (ε ^ 2) c v 2)]
    R * (if a = b then (if a = 0 then -α ^ 2 else β ^ 2) else 0) + (R - N) * (γ ^ 2 * (u a * u b)) := by
  obtain ⟨g0, g2⟩ := lorentz_sq h
  have g1 : lorentz (ε ^ 2) c v + 1 ≠ 0 := by positivity
  generalize hγ : lorentz (ε ^ 2) c v = γ at *
  generalize hw : own (ε ^ 2) c v = w at *
  have k1 : γ ^ 2 / (γ + 1) * (ε ^ 2 * dot3 w w) = γ - 1 := by
    field_simp; linear_combination -g2
  have k2 : γ ^ 2 / (γ + 1) * (1 + γ) = γ ^ 2 := by field_simp; ring
  generalize hκ : γ ^ 2 / (γ + 1) = κ at *
  ext a b
  simp only [toOwn, twoRates, hγ, hw, hκ]
  generalize rateA (ε ^ 2) c = α
  generalize rateB (ε ^ 2) c = β
  unfold dot3 at g2 k1
  fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply, Fin.sum_univ_four, Matrix.diagonal_apply, Matrix.transpose_apply] <;>
  first
  | linear_combination (-(R * α ^ 2)) * g2
  | linear_combination (-(R * γ * ε * α * β * w 0)) * k1
  | linear_combination (-(R * γ * ε * α * β * w 1)) * k1
  | linear_combination (-(R * γ * ε * α * β * w 2)) * k1
  | linear_combination (R * β ^ 2 * κ * ε ^ 2 * w 0 * w 0) * k1 + (R * β ^ 2 * ε ^ 2 * w 0 * w 0) * k2
  | linear_combination (R * β ^ 2 * κ * ε ^ 2 * w 0 * w 1) * k1 + (R * β ^ 2 * ε ^ 2 * w 0 * w 1) * k2
  | linear_combination (R * β ^ 2 * κ * ε ^ 2 * w 0 * w 2) * k1 + (R * β ^ 2 * ε ^ 2 * w 0 * w 2) * k2
  | linear_combination (R * β ^ 2 * κ * ε ^ 2 * w 1 * w 1) * k1 + (R * β ^ 2 * ε ^ 2 * w 1 * w 1) * k2
  | linear_combination (R * β ^ 2 * κ * ε ^ 2 * w 1 * w 2) * k1 + (R * β ^ 2 * ε ^ 2 * w 1 * w 2) * k2
  | linear_combination (R * β ^ 2 * κ * ε ^ 2 * w 2 * w 2) * k1 + (R * β ^ 2 * ε ^ 2 * w 2 * w 2) * k2

/-- The place `x` from the body, at the time at which it is there, in its own rulers: how far it is. -/
theorem own_far (h : SmallO ε c v) (x : Fin 3 → ℝ) : (toOwn ε c v *ᵥ ![0, x 0, x 1, x 2]) 1 ^ 2 + (toOwn ε c v *ᵥ ![0, x 0, x 1, x 2]) 2 ^ 2 + (toOwn ε c v *ᵥ ![0, x 0, x 1, x 2]) 3 ^ 2 =
    rateB (ε ^ 2) c ^ 2 * (dot3 x x + ε ^ 2 * (lorentz (ε ^ 2) c v ^ 2 * dot3 (own (ε ^ 2) c v) x ^ 2)) := by
  obtain ⟨g0, g2⟩ := lorentz_sq h
  have g1 : lorentz (ε ^ 2) c v + 1 ≠ 0 := by positivity
  generalize hγ : lorentz (ε ^ 2) c v = γ at *
  generalize hw : own (ε ^ 2) c v = w at *
  have k1 : γ ^ 2 / (γ + 1) * (ε ^ 2 * dot3 w w) = γ - 1 := by field_simp; linear_combination -g2
  have k2 : γ ^ 2 / (γ + 1) * (1 + γ) = γ ^ 2 := by field_simp; ring
  generalize hκ : γ ^ 2 / (γ + 1) = κ at *
  simp only [toOwn, hγ, hw, hκ]
  generalize rateA (ε ^ 2) c = α
  generalize rateB (ε ^ 2) c = β
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  have e : dot3 w x = w 0 * x 0 + w 1 * x 1 + w 2 * x 2 := rfl
  have e' : dot3 x x = x 0 * x 0 + x 1 * x 1 + x 2 * x 2 := rfl
  have e'' : dot3 w w = w 0 * w 0 + w 1 * w 1 + w 2 * w 2 := rfl
  rw [e''] at k1
  rw [e, e']
  linear_combination (β ^ 2 * κ * ε ^ 2 * (w 0 * x 0 + w 1 * x 1 + w 2 * x 2) ^ 2) * k1 + (β ^ 2 * ε ^ 2 * (w 0 * x 0 + w 1 * x 1 + w 2 * x 2) ^ 2) * k2
end change

/-! ## 2. The hole -/

/-- **The hole of the mass `M` at rest, in round places** (`hole_round`): the square of the rate of its clocks, and of its rulers. -/
def holeN (M k : ℝ) : ℝ := ((1 - M * k / 2) / (1 + M * k / 2)) ^ 2
def holeR (M k : ℝ) : ℝ := (1 + M * k / 2) ^ 4
def roundHole (M : ℝ) : MetricField 4 := fun Y => twoRates (holeN M (√(Y 1 ^ 2 + Y 2 ^ 2 + Y 3 ^ 2))⁻¹) (holeR M (√(Y 1 ^ 2 + Y 2 ^ 2 + Y 3 ^ 2))⁻¹)

/-- **The hole that goes by with the velocity `v`, where the other bodies have the potential `c`**: the hole at rest, seen from the place. -/
def movedHole (ε m c : ℝ) (v : Fin 3 → ℝ) : MetricField 4 := pullback (fun X => toOwn ε c v *ᵥ X) (roundHole (ε ^ 2 * m))

theorem moved_eq (ε m c : ℝ) (v : Fin 3 → ℝ) (X : Coord 4) : movedHole ε m c v X = (toOwn ε c v)ᵀ * roundHole (ε ^ 2 * m) (toOwn ε c v *ᵥ X) * toOwn ε c v := by
  have j : jacobian (fun X : Coord 4 => toOwn ε c v *ᵥ X) X = toOwn ε c v := by
    ext a i
    have e : (fun q : Coord 4 => (toOwn ε c v *ᵥ q) a) = fun q => ∑ b, toOwn ε c v a b * q b := rfl
    rw [jacobian, Matrix.of_apply, e, coordPartial_sum Finset.univ fun b _ => by fun_prop]
    simp only [coordPartial_const_mul, coordPartial_coord, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rw [movedHole, pullback, j]

/-- Its potentials, as those of a slow body: one over the distance, the drag, and the next term. -/
def holeU (m c : ℝ) (x : Fin 3 → ℝ) : ℝ := c + m * (√(dot3 x x))⁻¹
def holeψ (m c : ℝ) (v x : Fin 3 → ℝ) : ℝ := m * (2 * dot3 v v - (dot3 v x * (√(dot3 x x))⁻¹) ^ 2 / 2 - c) * (√(dot3 x x))⁻¹

section near
variable {m c : ℝ} {v x : Fin 3 → ℝ}

def aa (c ε : ℝ) : ℝ := 1 - 2 * ε ^ 2 * c + 2 * ε ^ 4 * c ^ 2
def bb (c ε : ℝ) : ℝ := 1 + 2 * ε ^ 2 * c
def pp (c : ℝ) (v : Fin 3 → ℝ) (ε : ℝ) : ℝ := aa c ε - ε ^ 2 * (bb c ε * dot3 v v)
def ee (c : ℝ) (v x : Fin 3 → ℝ) (ε : ℝ) : ℝ := dot3 x x + ε ^ 2 * (bb c ε * dot3 v x ^ 2 / pp c v ε)
def KK (c : ℝ) (v x : Fin 3 → ℝ) (ε : ℝ) : ℝ := (√(bb c ε * ee c v x ε))⁻¹
def uu' (m c : ℝ) (v x : Fin 3 → ℝ) (ε : ℝ) : ℝ := ε ^ 2 * m * KK c v x ε / 2

/-- The parts of the expansion. -/
def partQ (m c : ℝ) (v x : Fin 3 → ℝ) (ε : ℝ) : ℝ := let u := uu' m c v x ε; m * KK c v x ε / 2 * (8 + 14 * u + 20 * u ^ 2 + 15 * u ^ 3 + 6 * u ^ 4 + u ^ 5) / (1 + u) ^ 2
def partR (m c : ℝ) (v x : Fin 3 → ℝ) (ε : ℝ) : ℝ := let u := uu' m c v x ε; m * KK c v x ε / 2 * (4 + 6 * u + 4 * u ^ 2 + u ^ 3)
def partK (c : ℝ) (v x : Fin 3 → ℝ) (ε : ℝ) : ℝ := -(2 * c * dot3 x x + bb c ε ^ 2 * dot3 v x ^ 2 / pp c v ε) / (dot3 x x * (bb c ε * ee c v x ε)) / (KK c v x ε + (√(dot3 x x))⁻¹)
def partZ (m c : ℝ) (v x : Fin 3 → ℝ) (ε : ℝ) : ℝ := let u := uu' m c v x ε
  2 * m * partK c v x ε - m ^ 2 * KK c v x ε ^ 2 * (2 + u) / (1 + u) ^ 2 + partQ m c v x ε * (bb c ε * dot3 v v / pp c v ε)

theorem conts (hx : 0 < dot3 x x) : ContinuousAt (KK c v x) 0 ∧ ContinuousAt (uu' m c v x) 0 ∧ ContinuousAt (partQ m c v x) 0 ∧ ContinuousAt (partR m c v x) 0 ∧ ContinuousAt (partZ m c v x) 0 ∧ ContinuousAt (pp c v) 0 ∧ KK c v x 0 = (√(dot3 x x))⁻¹ := by
  have p0 : pp c v 0 = 1 := by simp [pp, aa]
  have b0 : bb c 0 = 1 := by simp [bb]
  have e0 : ee c v x 0 = dot3 x x := by simp [ee]
  have cp : ContinuousAt (pp c v) 0 := by unfold pp aa bb; fun_prop
  have cb : ContinuousAt (bb c) 0 := by unfold bb; fun_prop
  have cf : ContinuousAt (fun ε => bb c ε * dot3 v x ^ 2 / pp c v ε) 0 := ContinuousAt.div (by fun_prop) cp (by rw [p0]; exact one_ne_zero)
  have ce : ContinuousAt (ee c v x) 0 := by unfold ee; fun_prop
  have K0 : KK c v x 0 = (√(dot3 x x))⁻¹ := by rw [KK, b0, e0, one_mul]
  have r0 : 0 < √(dot3 x x) := Real.sqrt_pos.2 hx
  have cK : ContinuousAt (KK c v x) 0 := ((cb.mul ce).sqrt).inv₀ (by show √(bb c 0 * ee c v x 0) ≠ 0; rw [b0, e0, one_mul]; exact r0.ne')
  have cu : ContinuousAt (uu' m c v x) 0 := by unfold uu'; fun_prop
  have u0 : uu' m c v x 0 = 0 := by simp [uu']
  have n1 : (1 + uu' m c v x 0) ^ 2 ≠ 0 := by rw [u0]; norm_num
  have cQ : ContinuousAt (partQ m c v x) 0 := by unfold partQ; exact ContinuousAt.div (by fun_prop) (by fun_prop) n1
  have cR : ContinuousAt (partR m c v x) 0 := by unfold partR; fun_prop
  have cg : ContinuousAt (fun ε => bb c ε ^ 2 * dot3 v x ^ 2 / pp c v ε) 0 := ContinuousAt.div (by fun_prop) cp (by rw [p0]; exact one_ne_zero)
  have ck : ContinuousAt (partK c v x) 0 := by
    unfold partK
    refine ContinuousAt.div (ContinuousAt.div (by fun_prop) (by fun_prop) ?_) (by fun_prop) ?_
    · rw [b0, e0, one_mul]; positivity
    · rw [K0]; positivity
  have cv : ContinuousAt (fun ε => bb c ε * dot3 v v / pp c v ε) 0 := ContinuousAt.div (by fun_prop) cp (by rw [p0]; exact one_ne_zero)
  have cn : ContinuousAt (fun ε => m ^ 2 * KK c v x ε ^ 2 * (2 + uu' m c v x ε) / (1 + uu' m c v x ε) ^ 2) 0 := ContinuousAt.div (by fun_prop) (by fun_prop) n1
  exact ⟨cK, cu, cQ, cR, ((continuousAt_const.mul ck).sub cn).add (cQ.mul cv), cp, K0⟩

/-- What the numbers of the change of coordinates are. -/
theorem own_nums {ε : ℝ} (h : SmallO ε c v) (hx : 0 < dot3 x x) : lorentz (ε ^ 2) c v ^ 2 = aa c ε / pp c v ε ∧ 0 < pp c v ε ∧ 0 < ee c v x ε ∧
    (√((toOwn ε c v *ᵥ ![0, x 0, x 1, x 2]) 1 ^ 2 + (toOwn ε c v *ᵥ ![0, x 0, x 1, x 2]) 2 ^ 2 + (toOwn ε c v *ᵥ ![0, x 0, x 1, x 2]) 3 ^ 2))⁻¹ = KK c v x ε := by
  obtain ⟨a0, a2, b0, b2⟩ := rate_sq h
  obtain ⟨g0, g2⟩ := lorentz_sq h
  have P : 0 < pp c v ε := by have := h.v; unfold pp aa bb; linarith
  have A : rateA (ε ^ 2) c ^ 2 = aa c ε := a2
  have B : rateB (ε ^ 2) c ^ 2 = bb c ε := b2
  have hA : 0 < aa c ε := h.a
  have hB : 0 < bb c ε := h.b
  have e : dot3 (own (ε ^ 2) c v) (own (ε ^ 2) c v) = bb c ε * dot3 v v / aa c ε := by rw [← A, ← B]; unfold dot3 own; field_simp
  have e2 : dot3 (own (ε ^ 2) c v) x ^ 2 = bb c ε * dot3 v x ^ 2 / aa c ε := by rw [← A, ← B]; unfold dot3 own; field_simp
  have G : lorentz (ε ^ 2) c v ^ 2 = aa c ε / pp c v ε := by
    rw [e] at g2
    rw [eq_div_iff P.ne', pp]; field_simp at g2; linear_combination g2
  have E : 0 < ee c v x ε := by unfold ee; have := P; positivity
  refine ⟨G, P, E, ?_⟩
  rw [own_far h, KK, B, G, e2, ee]; congr 4; field_simp

/-- **Near the body the exact hole has the field of a slow body**: seen from the place, to the order that is asked, its metric is that of `slowMetric` for the potentials `c + m/r`, `m v/r` and `m (2v² − ½(n·v)² − c)/r`. -/
theorem hole_moved (hx : 0 < dot3 x x) :
    Tendsto (fun ε => (movedHole ε m c v ![0, x 0, x 1, x 2] 0 0 - (-1 + 2 * ε ^ 2 * holeU m c x + ε ^ 4 * (2 * holeψ m c v x - 2 * holeU m c x ^ 2))) / ε ^ 4) (𝓝[≠] 0) (𝓝 0) ∧
    (∀ j : Fin 3, Tendsto (fun ε => (movedHole ε m c v ![0, x 0, x 1, x 2] 0 j.succ - -4 * ε ^ 3 * (m * (v j * (√(dot3 x x))⁻¹))) / ε ^ 3) (𝓝[≠] 0) (𝓝 0)) ∧
    ∀ i j : Fin 3, Tendsto (fun ε => (movedHole ε m c v ![0, x 0, x 1, x 2] i.succ j.succ - if i = j then 1 + 2 * ε ^ 2 * holeU m c x else 0) / ε ^ 2) (𝓝[≠] 0) (𝓝 0) := by
  obtain ⟨cK, cu, cQ, cR, cZ, cp, K0⟩ := conts (m := m) (c := c) (v := v) hx
  obtain ⟨k, hk⟩ : ∃ k, k = (√(dot3 x x))⁻¹ := ⟨_, rfl⟩
  have k0 : 0 < k := by rw [hk]; exact inv_pos.2 (Real.sqrt_pos.2 hx)
  have k2 : k ^ 2 * dot3 x x = 1 := by rw [hk, inv_pow, Real.sq_sqrt hx.le, inv_mul_cancel₀ hx.ne']
  have u0 : uu' m c v x 0 = 0 := by simp [uu']
  have p0 : pp c v 0 = 1 := by simp [pp, aa]
  have b0 : bb c 0 = 1 := by simp [bb]
  have e0 : ee c v x 0 = dot3 x x := by simp [ee]
  have Q0 : partQ m c v x 0 = 4 * m * k := by simp only [partQ, u0, K0, ← hk]; norm_num; ring
  have R0 : partR m c v x 0 = 2 * m * k := by simp only [partR, u0, K0, ← hk]; norm_num; ring
  have Z0 : partZ m c v x 0 = 2 * m * (-(c * k) - k ^ 3 * dot3 v x ^ 2 / 2) - 2 * m ^ 2 * k ^ 2 + 4 * m * k * dot3 v v := by
    have d : dot3 x x = (k ^ 2)⁻¹ := eq_inv_of_mul_eq_one_right k2
    simp only [partZ, partK, u0, K0, ← hk, Q0, b0, p0, e0]; rw [d]; field_simp; ring
  have cb : ContinuousAt (bb c) 0 := by unfold bb; fun_prop
  have ca : ContinuousAt (aa c) 0 := by unfold aa; fun_prop
  have ev : ∀ᶠ ε in 𝓝[≠] (0 : ℝ), SmallO ε c v ∧ 1 + uu' m c v x ε ≠ 0 ∧ ε ≠ 0 := by
    have n : ∀ᶠ ε in 𝓝 (0 : ℝ), 1 + uu' m c v x ε ≠ 0 := (continuousAt_const.add cu).eventually_ne (by show 1 + uu' m c v x 0 ≠ 0; rw [u0]; norm_num)
    filter_upwards [nhdsWithin_le_nhds (small_ev c v), nhdsWithin_le_nhds n, self_mem_nhdsWithin] with ε a b d using ⟨a, b, d⟩
  -- the entries, by the parts
  have N : ∀ {ε : ℝ}, 1 + uu' m c v x ε ≠ 0 → holeN (ε ^ 2 * m) (KK c v x ε) = 1 - 2 * ε ^ 2 * m * KK c v x ε + ε ^ 4 * (m ^ 2 * KK c v x ε ^ 2 * (2 + uu' m c v x ε) / (1 + uu' m c v x ε) ^ 2) := fun {ε} h => by
    have e : ε ^ 2 * m * KK c v x ε / 2 = uu' m c v x ε := rfl
    have e' : ε ^ 2 * m * KK c v x ε = 2 * uu' m c v x ε := by rw [uu']; ring
    have e'' : ε ^ 4 * (m ^ 2 * KK c v x ε ^ 2 * (2 + uu' m c v x ε) / (1 + uu' m c v x ε) ^ 2) = (ε ^ 2 * m * KK c v x ε) ^ 2 * (2 + uu' m c v x ε) / (1 + uu' m c v x ε) ^ 2 := by ring
    have e3 : 2 * ε ^ 2 * m * KK c v x ε = 2 * (ε ^ 2 * m * KK c v x ε) := by ring
    rw [holeN, e, e'', e3, e']; field_simp; ring
  have RN : ∀ {ε : ℝ}, 1 + uu' m c v x ε ≠ 0 → holeR (ε ^ 2 * m) (KK c v x ε) - holeN (ε ^ 2 * m) (KK c v x ε) = ε ^ 2 * partQ m c v x ε := fun {ε} h => by
    have e : ε ^ 2 * m * KK c v x ε / 2 = uu' m c v x ε := rfl
    have e' : ε ^ 2 * partQ m c v x ε = uu' m c v x ε * (8 + 14 * uu' m c v x ε + 20 * uu' m c v x ε ^ 2 + 15 * uu' m c v x ε ^ 3 + 6 * uu' m c v x ε ^ 4 + uu' m c v x ε ^ 5) / (1 + uu' m c v x ε) ^ 2 := by
      simp only [partQ]; nth_rewrite 7 [uu']; ring
    rw [holeR, holeN, e, e']; field_simp; ring
  have R1 : ∀ ε : ℝ, holeR (ε ^ 2 * m) (KK c v x ε) = 1 + ε ^ 2 * partR m c v x ε := fun ε => by
    have e : ε ^ 2 * m * KK c v x ε / 2 = uu' m c v x ε := rfl
    have e' : ε ^ 2 * partR m c v x ε = uu' m c v x ε * (4 + 6 * uu' m c v x ε + 4 * uu' m c v x ε ^ 2 + uu' m c v x ε ^ 3) := by simp only [partR]; nth_rewrite 4 [uu']; ring
    rw [holeR, e, e']; ring
  have K1 : ∀ {ε : ℝ}, SmallO ε c v → KK c v x ε = k + ε ^ 2 * partK c v x ε := fun {ε} h => by
    obtain ⟨-, P, E, -⟩ := own_nums h hx
    have hB : 0 < bb c ε := h.b
    have Kp : 0 < KK c v x ε := by unfold KK; positivity
    have Ksq : KK c v x ε ^ 2 * (bb c ε * ee c v x ε) = 1 := by rw [KK, inv_pow, Real.sq_sqrt (by positivity)]; field_simp
    have s : 0 < KK c v x ε + k := by positivity
    have num : -(2 * c * dot3 x x + bb c ε ^ 2 * dot3 v x ^ 2 / pp c v ε) * ε ^ 2 = dot3 x x - bb c ε * ee c v x ε := by
      unfold ee; have : bb c ε = 1 + 2 * ε ^ 2 * c := rfl
      field_simp; rw [this]; ring
    have pk : ε ^ 2 * partK c v x ε = (dot3 x x - bb c ε * ee c v x ε) / (dot3 x x * (bb c ε * ee c v x ε)) / (KK c v x ε + k) := by rw [← num, partK, ← hk]; ring
    rw [pk]
    have D : 0 < bb c ε * ee c v x ε := by positivity
    generalize bb c ε * ee c v x ε = y at *
    generalize KK c v x ε = z at *
    have hy : y = (z ^ 2)⁻¹ := eq_inv_of_mul_eq_one_right Ksq
    have hr : dot3 x x = (k ^ 2)⁻¹ := eq_inv_of_mul_eq_one_right k2
    rw [hy, hr]; field_simp; ring
  have en : ∀ {ε : ℝ}, SmallO ε c v → ∀ a b, movedHole ε m c v ![0, x 0, x 1, x 2] a b = holeR (ε ^ 2 * m) (KK c v x ε) * (if a = b then (if a = 0 then -rateA (ε ^ 2) c ^ 2 else rateB (ε ^ 2) c ^ 2) else 0) +
      (holeR (ε ^ 2 * m) (KK c v x ε) - holeN (ε ^ 2 * m) (KK c v x ε)) * (lorentz (ε ^ 2) c v ^ 2 *
        ((![rateA (ε ^ 2) c, -(ε * rateB (ε ^ 2) c * own (ε ^ 2) c v 0), -(ε * rateB (ε ^ 2) c * own (ε ^ 2) c v 1), -(ε * rateB (ε ^ 2) c * own (ε ^ 2) c v 2)] : Fin 4 → ℝ) a *
          (![rateA (ε ^ 2) c, -(ε * rateB (ε ^ 2) c * own (ε ^ 2) c v 0), -(ε * rateB (ε ^ 2) c * own (ε ^ 2) c v 1), -(ε * rateB (ε ^ 2) c * own (ε ^ 2) c v 2)] : Fin 4 → ℝ) b)) := fun {ε} h a b => by
    rw [moved_eq, roundHole, (own_nums h hx).2.2.2, seen h]; rfl
  refine ⟨?_, fun j => ?_, fun i j => ?_⟩
  · have c1 : ContinuousAt (fun ε => partZ m c v x ε - 4 * c * m * k - 2 * c ^ 2 - 2 * ε ^ 2 * c * partZ m c v x ε + 4 * ε ^ 2 * m * k * c ^ 2 + 2 * ε ^ 4 * c ^ 2 * partZ m c v x ε - (2 * holeψ m c v x - 2 * holeU m c x ^ 2)) 0 := by fun_prop
    have t := c1.tendsto.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
    refine (t.congr' (ev.mono fun ε h => ?_)).trans (le_of_eq ?_)
    · obtain ⟨h1, h2, h3⟩ := h
      obtain ⟨G, P, -, -⟩ := own_nums h1 hx
      obtain ⟨-, a2, -, -⟩ := rate_sq h1
      have A : rateA (ε ^ 2) c ^ 2 = aa c ε := a2
      rw [en h1, if_pos rfl, if_pos rfl]
      simp only [Matrix.cons_val_zero]
      have sp : holeR (ε ^ 2 * m) (KK c v x ε) = holeN (ε ^ 2 * m) (KK c v x ε) + ε ^ 2 * partQ m c v x ε := by rw [← RN h2]; ring
      have g : aa c ε / pp c v ε = 1 + ε ^ 2 * (bb c ε * dot3 v v / pp c v ε) := by
        have a1 : aa c ε = pp c v ε + ε ^ 2 * (bb c ε * dot3 v v) := by rw [pp]; ring
        rw [a1]; field_simp
      have z : ε ^ 4 * partZ m c v x ε = 2 * m * ε ^ 2 * (KK c v x ε - k) - ε ^ 4 * (m ^ 2 * KK c v x ε ^ 2 * (2 + uu' m c v x ε) / (1 + uu' m c v x ε) ^ 2) + ε ^ 4 * (partQ m c v x ε * (bb c ε * dot3 v v / pp c v ε)) := by
        rw [K1 h1, partZ, K1 h1]; ring
      have hU : holeU m c x = c + m * k := by rw [holeU, ← hk]
      rw [RN h2, sp, N h2, ← sq, A, G, g, eq_div_iff (pow_ne_zero 4 h3), hU]
      have a' : aa c ε = 1 - 2 * ε ^ 2 * c + 2 * ε ^ 4 * c ^ 2 := rfl
      rw [a']
      generalize bb c ε * dot3 v v / pp c v ε = y at *
      generalize m ^ 2 * KK c v x ε ^ 2 * (2 + uu' m c v x ε) / (1 + uu' m c v x ε) ^ 2 = w at *
      linear_combination (1 - 2 * ε ^ 2 * c + 2 * ε ^ 4 * c ^ 2) * z
    · congr 1; rw [Z0, holeψ, holeU, ← hk]; ring
  · have c1 : ContinuousAt (fun ε => -(partQ m c v x ε * (aa c ε / pp c v ε) * bb c ε * v j) + 4 * (m * (v j * k))) 0 := by
      have : ContinuousAt (fun ε => aa c ε / pp c v ε) 0 := ContinuousAt.div ca cp (by rw [p0]; exact one_ne_zero)
      fun_prop
    have t := c1.tendsto.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
    refine (t.congr' (ev.mono fun ε h => ?_)).trans (le_of_eq ?_)
    · obtain ⟨h1, h2, h3⟩ := h
      obtain ⟨G, P, -, -⟩ := own_nums h1 hx
      obtain ⟨a0, a2, b0', b2⟩ := rate_sq h1
      have B : rateB (ε ^ 2) c ^ 2 = bb c ε := b2
      have w : (![rateA (ε ^ 2) c, -(ε * rateB (ε ^ 2) c * own (ε ^ 2) c v 0), -(ε * rateB (ε ^ 2) c * own (ε ^ 2) c v 1), -(ε * rateB (ε ^ 2) c * own (ε ^ 2) c v 2)] : Fin 4 → ℝ) j.succ = -(ε * rateB (ε ^ 2) c * own (ε ^ 2) c v j) := by fin_cases j <;> rfl
      have o1 : rateA (ε ^ 2) c * own (ε ^ 2) c v j = rateB (ε ^ 2) c * v j := by rw [own]; field_simp
      rw [en h1, if_neg (Fin.succ_ne_zero j).symm, w, RN h2, G, eq_div_iff (pow_ne_zero 3 h3), ← hk]
      simp only [Matrix.cons_val_zero]
      linear_combination (ε ^ 3 * partQ m c v x ε * (aa c ε / pp c v ε) * v j) * B + (ε ^ 3 * partQ m c v x ε * (aa c ε / pp c v ε) * rateB (ε ^ 2) c) * o1
    · congr 1; simp [Q0, aa, p0, b0]; ring
  · have c1 : ContinuousAt (fun ε => (if i = j then partR m c v x ε + 2 * c + 2 * c * ε ^ 2 * partR m c v x ε - 2 * holeU m c x else 0) + ε ^ 2 * (partQ m c v x ε * (bb c ε ^ 2 / pp c v ε) * (v i * v j))) 0 := by
      have : ContinuousAt (fun ε => bb c ε ^ 2 / pp c v ε) 0 := ContinuousAt.div (cb.pow 2) cp (by rw [p0]; exact one_ne_zero)
      split_ifs <;> fun_prop
    have t := c1.tendsto.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
    refine (t.congr' (ev.mono fun ε h => ?_)).trans (le_of_eq ?_)
    · obtain ⟨h1, h2, h3⟩ := h
      obtain ⟨G, P, -, -⟩ := own_nums h1 hx
      obtain ⟨a0, a2, b0', b2⟩ := rate_sq h1
      have A : rateA (ε ^ 2) c ^ 2 = aa c ε := a2
      have B : rateB (ε ^ 2) c ^ 2 = bb c ε := b2
      have w : ∀ j : Fin 3, (![rateA (ε ^ 2) c, -(ε * rateB (ε ^ 2) c * own (ε ^ 2) c v 0), -(ε * rateB (ε ^ 2) c * own (ε ^ 2) c v 1), -(ε * rateB (ε ^ 2) c * own (ε ^ 2) c v 2)] : Fin 4 → ℝ) j.succ = -(ε * rateB (ε ^ 2) c * own (ε ^ 2) c v j) := fun j => by fin_cases j <;> rfl
      rw [en h1, w, w, RN h2, G, R1, if_neg (Fin.succ_ne_zero i), eq_div_iff (pow_ne_zero 2 h3)]
      have oo : aa c ε / pp c v ε * (-(ε * rateB (ε ^ 2) c * own (ε ^ 2) c v i) * -(ε * rateB (ε ^ 2) c * own (ε ^ 2) c v j)) = ε ^ 2 * (bb c ε ^ 2 / pp c v ε) * (v i * v j) := by
        rw [← A, ← B, own, own]; field_simp
      rw [oo, B]
      have b' : bb c ε = 1 + 2 * ε ^ 2 * c := rfl
      by_cases e : i = j
      · subst e; simp only [if_true]; rw [b']; ring
      · simp only [if_neg e, Fin.succ_inj]; ring
    · congr 1
      by_cases e : i = j
      · simp only [if_pos e, R0, holeU, ← hk]; ring
      · simp only [if_neg e]; ring
end near

end RH.PairWaves

end

#print axioms RH.PairWaves.lorentz_sq
#print axioms RH.PairWaves.seen
#print axioms RH.PairWaves.own_far
#print axioms RH.PairWaves.moved_eq
#print axioms RH.PairWaves.own_nums
#print axioms RH.PairWaves.hole_moved
