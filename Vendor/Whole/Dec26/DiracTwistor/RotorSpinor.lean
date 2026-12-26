import Vendor.Whole.Dec26.DiracTwistor.KerrSpinor
import Vendor.Whole.Dec26.DiracTwistor.GammaMatrices
import Vendor.Whole.Dec23.RotorGap.Ward

/-!
# A rotor is the direction of a spinor, and a spinning hole is two rotors that are not quite opposite

Tom, 2026-12-26: "and our rotors seems like the same thing".

A rotor of `RH.RotorGap` with three components is a unit vector `s`, a point of the sky. A light direction `Y` of the twistor is a point of the sky as well, the direction of the
spinor `(1, Y)`: `rotorOf Y = (2 Re Y, 2 Im Y, 1 − |Y|²)/(1 + |Y|²)`.

* **`dotR_rotorOf`**: `1 − s · s' = 2 |Y' − Y|²/((1 + |Y|²)(1 + |Y'|²))`. The energy of two rotors is the square of the bracket of their spinors, the bracket that is zero when two
  twistors share a light ray (`RH.PositiveGeometry.bracket_eq_interval`). `dotR_eq_one_iff`.
* **`turn_A`, `turn_B`, `turn_C`**: the three turns of `RH.RotorGap.turn` by the angle `t` are the maps of the spinor by `SU(2)` matrices with `t/2`.
* **`gam_comm`**: the two rules of the rotor argument, `[A, B] = C` and `[A, C] = −B` (`RH.RotorGap.comm_AB`, `comm_AC`), hold for the halved products of Dirac's gamma matrices.
* **`kerr_rotor_out`, `kerr_rotor_in`**: the two light directions of Kerr's hole as rotors; `kerr_rotor_rel`: the first is the `K` of the tree's vacuum metric.
* **`kerr_two_rotors`**: `s₁ · s₂ = −1 + 2 a² sin²θ/(r² + a²)`. **`kerr_opposite_iff`**: off the axis they are opposite exactly when the hole does not spin.

**What it teaches.** The rotor and the spinor are one object read at the whole and at the half angle. For a hole, the two rotors are the light going out and the light coming in, and
the spin is what keeps them from being opposite.

**Triviality check.** `rotorOf` is the classical map from spinors to the sphere, and the turns are its equivariance. `kerr_two_rotors` is not put in: it is computed from the roots of
Kerr's quadric.

What is not here: the gap. `RH.RotorGap.smallBox` is about the mean of many coupled rotors in two dimensions; `SpinorSheet.lean` carries it to spinors glued on a sheet and doubled. The
rotors with four components (`RH.RotorLeeYang`, spins in `SU(2)`) are the turns themselves and not directions.
-/

set_option autoImplicit false

noncomputable section

namespace RH.DiracTwistor

open Complex RH.PenroseTwistor RH.RotorLeeYang RH.RotorGap Matrix

/-! ## The rotor of a spinor -/

/-- The three numbers of the spinor `(1, Y)`: `(2 Re Y, 2 Im Y, 1 − |Y|²)/(1 + |Y|²)`. -/
def dir (Y : ℂ) : Fin 3 → ℝ :=
  ![2 * Y.re / (1 + normSq Y), 2 * Y.im / (1 + normSq Y), (1 - normSq Y) / (1 + normSq Y)]

theorem one_add_pos (Y : ℂ) : 0 < 1 + normSq Y := by linarith [normSq_nonneg Y]

theorem dir_unit (Y : ℂ) : dir Y 0 ^ 2 + dir Y 1 ^ 2 + dir Y 2 ^ 2 = 1 := by
  have h := (one_add_pos Y).ne'
  have e := normSq_apply Y
  show (2 * Y.re / (1 + normSq Y)) ^ 2 + (2 * Y.im / (1 + normSq Y)) ^ 2 + ((1 - normSq Y) / (1 + normSq Y)) ^ 2 = 1
  field_simp
  rw [e]
  ring

/-- **The rotor of the spinor `(1, Y)`**, a spin of the three-component model of `RH.RotorGap`. -/
def rotorOf (Y : ℂ) : Rotor 1 := ⟨WithLp.toLp 2 (dir Y), by
  rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Real.sqrt_eq_one]
  simpa [Fin.sum_univ_three] using dir_unit Y⟩

theorem comp_rotorOf (i : Fin 3) (Y : ℂ) : comp i (rotorOf Y) = dir Y i := rfl

/-- **The energy of two rotors is the bracket of their spinors**: `1 − s · s' = 2 |⟨ψ ψ'⟩|²/(|ψ|² |ψ'|²)`, `⟨ψ ψ'⟩ = Y' − Y`. -/
theorem dotR_rotorOf (Y Y' : ℂ) :
    dotR (rotorOf Y) (rotorOf Y') = 1 - 2 * normSq (Y' - Y) / ((1 + normSq Y) * (1 + normSq Y')) := by
  have h := (one_add_pos Y).ne'
  have h' := (one_add_pos Y').ne'
  have e : dotR (rotorOf Y) (rotorOf Y') = dir Y 0 * dir Y' 0 + dir Y 1 * dir Y' 1 + dir Y 2 * dir Y' 2 := by
    simp [dotR, Fin.sum_univ_three, rotorOf]
  rw [e]
  show 2 * Y.re / (1 + normSq Y) * (2 * Y'.re / (1 + normSq Y')) + 2 * Y.im / (1 + normSq Y) * (2 * Y'.im / (1 + normSq Y')) +
    (1 - normSq Y) / (1 + normSq Y) * ((1 - normSq Y') / (1 + normSq Y')) = _
  field_simp
  simp only [normSq_apply, sub_re, sub_im]
  ring

/-- Two rotors point the same way exactly when the spinors do. -/
theorem dotR_eq_one_iff (Y Y' : ℂ) : dotR (rotorOf Y) (rotorOf Y') = 1 ↔ Y = Y' := by
  have h := mul_pos (one_add_pos Y) (one_add_pos Y')
  rw [dotR_rotorOf, sub_eq_self, div_eq_zero_iff, or_iff_left h.ne', mul_eq_zero, or_iff_right two_ne_zero, normSq_eq_zero, sub_eq_zero]
  exact eq_comm

/-! ## Turning the rotor is turning the spinor by half the angle -/

theorem dir_div {α β : ℂ} (h : α ≠ 0) : dir (β / α) =
    ![2 * (α.re * β.re + α.im * β.im) / (normSq α + normSq β), 2 * (α.re * β.im - α.im * β.re) / (normSq α + normSq β),
      (normSq α - normSq β) / (normSq α + normSq β)] := by
  have h0 : normSq α ≠ 0 := normSq_eq_zero.not.2 h
  have h1 : 0 < normSq α + normSq β := add_pos_of_pos_of_nonneg (normSq_pos.2 h) (normSq_nonneg β)
  have e : 1 + normSq (β / α) = (normSq α + normSq β) / normSq α := by rw [normSq_div]; field_simp
  funext i
  fin_cases i
  · show 2 * (β / α).re / (1 + normSq (β / α)) = 2 * (α.re * β.re + α.im * β.im) / (normSq α + normSq β)
    rw [e, div_re]; field_simp
  · show 2 * (β / α).im / (1 + normSq (β / α)) = 2 * (α.re * β.im - α.im * β.re) / (normSq α + normSq β)
    rw [e, div_im]; field_simp
  · show (1 - normSq (β / α)) / (1 + normSq (β / α)) = (normSq α - normSq β) / (normSq α + normSq β)
    rw [e, normSq_div]; field_simp

theorem ne01' : (0 : Fin 3) ≠ 1 := by decide
theorem ne12' : (1 : Fin 3) ≠ 2 := by decide
theorem ne20' : (2 : Fin 3) ≠ 0 := by decide

/-- The turn in the plane `0, 1`: the light direction `Y` takes the phase `e^{it}`. -/
theorem turn_C (t : ℝ) (Y : ℂ) : turn (m := 1) ne01' t (rotorOf Y) = rotorOf (cexp (t * I) * Y) := by
  have n : normSq (cexp (t * I) * Y) = normSq Y := by
    rw [normSq_mul, normSq_eq_norm_sq (cexp _), norm_exp_ofReal_mul_I]; ring
  have hp := (one_add_pos Y).ne'
  refine rotor_ext fun k => ?_
  rw [comp_turn, comp_rotorOf, comp_rotorOf, comp_rotorOf, comp_rotorOf]
  fin_cases k <;> simp [dir, n, exp_ofReal_mul_I_re, exp_ofReal_mul_I_im] <;> field_simp <;> ring

theorem half (t : ℝ) : Real.cos t = Real.cos (t / 2) ^ 2 - Real.sin (t / 2) ^ 2 ∧ Real.sin t = 2 * Real.sin (t / 2) * Real.cos (t / 2) := by
  constructor
  · rw [← Real.cos_two_mul']; ring_nf
  · rw [← Real.sin_two_mul]; ring_nf

/-- The turn in the plane `2, 0`: the spinor is turned by the matrix `(C −S; S C)`, `C + iS = e^{it/2}`. -/
theorem turn_B (t : ℝ) {Y : ℂ} (h : (Real.cos (t / 2) - Real.sin (t / 2) * Y : ℂ) ≠ 0) : turn (m := 1) ne20' t (rotorOf Y) =
    rotorOf ((Real.sin (t / 2) + Real.cos (t / 2) * Y) / (Real.cos (t / 2) - Real.sin (t / 2) * Y)) := by
  obtain ⟨hc, hs⟩ := half t
  have h1 := Real.sin_sq_add_cos_sq (t / 2)
  refine rotor_ext fun k => ?_
  rw [comp_turn, comp_rotorOf, comp_rotorOf, comp_rotorOf, comp_rotorOf, dir_div h, hc, hs]
  generalize Real.sin (t / 2) = S at *
  generalize Real.cos (t / 2) = C at *
  have n : normSq (C - S * Y : ℂ) + normSq (S + C * Y : ℂ) = 1 + normSq Y := by
    simp [normSq_apply]; linear_combination (1 + Y.re ^ 2 + Y.im ^ 2) * h1
  have hp := (one_add_pos Y).ne'
  rw [n]
  fin_cases k
  · simp [dir]; field_simp; rw [normSq_apply]; ring
  · simp [dir]; field_simp; linear_combination (-Y.im) * h1
  · simp [dir]; field_simp; simp [normSq_apply]; ring

/-- The turn in the plane `1, 2`: the spinor is turned by the matrix `(C −iS; −iS C)`. -/
theorem turn_A (t : ℝ) {Y : ℂ} (h : (Real.cos (t / 2) - I * Real.sin (t / 2) * Y : ℂ) ≠ 0) : turn (m := 1) ne12' t (rotorOf Y) =
    rotorOf ((-(I * Real.sin (t / 2)) + Real.cos (t / 2) * Y) / (Real.cos (t / 2) - I * Real.sin (t / 2) * Y)) := by
  obtain ⟨hc, hs⟩ := half t
  have h1 := Real.sin_sq_add_cos_sq (t / 2)
  refine rotor_ext fun k => ?_
  rw [comp_turn, comp_rotorOf, comp_rotorOf, comp_rotorOf, comp_rotorOf, dir_div h, hc, hs]
  generalize Real.sin (t / 2) = S at *
  generalize Real.cos (t / 2) = C at *
  have n : normSq (C - I * S * Y : ℂ) + normSq (-(I * S) + C * Y : ℂ) = 1 + normSq Y := by
    simp [normSq_apply]; linear_combination (1 + Y.re ^ 2 + Y.im ^ 2) * h1
  have hp := (one_add_pos Y).ne'
  rw [n]
  fin_cases k
  · simp [dir]; field_simp; linear_combination (-Y.re) * h1
  · simp [dir]; field_simp; rw [normSq_apply]; ring
  · simp [dir]; field_simp; simp [normSq_apply]; ring

/-- **The two rules the rotor argument runs on are obeyed by the gamma matrices**: `RH.RotorGap.comm_AB`, `comm_AC` with `½γ²γ³`, `½γ³γ¹`, `½γ¹γ²` in place of
`gA`, `gB`, `gC`. Two turns of different colour leave the third. -/
theorem gam_comm :
    ((1 / 2 : ℂ) • (gam 2 * gam 3)) * ((1 / 2 : ℂ) • (gam 3 * gam 1)) - ((1 / 2 : ℂ) • (gam 3 * gam 1)) * ((1 / 2 : ℂ) • (gam 2 * gam 3)) =
      (1 / 2 : ℂ) • (gam 1 * gam 2) ∧
    ((1 / 2 : ℂ) • (gam 2 * gam 3)) * ((1 / 2 : ℂ) • (gam 1 * gam 2)) - ((1 / 2 : ℂ) • (gam 1 * gam 2)) * ((1 / 2 : ℂ) • (gam 2 * gam 3)) =
      -((1 / 2 : ℂ) • (gam 3 * gam 1)) := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp [gam] <;> norm_num <;>
    first | ring1 | linear_combination (1 / 2) * I_sq | linear_combination (-1 / 2) * I_sq

/-! ## The two rotors of a hole -/

section Kerr

variable {a x y z r θ : ℝ} {Y₁ Y₂ : ℂ}

theorem axis_ne (hxy : x ^ 2 + y ^ 2 = (r ^ 2 + a ^ 2) * Real.sin θ ^ 2) (h0 : (x : ℂ) - I * y ≠ 0) :
    r ^ 2 + a ^ 2 ≠ 0 ∧ 1 - Real.cos θ ≠ 0 ∧ 1 + Real.cos θ ≠ 0 := by
  have hs : Real.sin θ ^ 2 = (1 - Real.cos θ) * (1 + Real.cos θ) := by linear_combination Real.sin_sq_add_cos_sq θ
  have hn : x ^ 2 + y ^ 2 ≠ 0 := by
    intro h
    apply h0
    have hx : x = 0 := by nlinarith [sq_nonneg x, sq_nonneg y]
    have hy : y = 0 := by nlinarith [sq_nonneg x, sq_nonneg y]
    simp [hx, hy]
  rw [hxy, hs] at hn
  exact ⟨left_ne_zero_of_mul hn, left_ne_zero_of_mul (right_ne_zero_of_mul hn), right_ne_zero_of_mul (right_ne_zero_of_mul hn)⟩

/-- **The outgoing light of the hole as a rotor**: `((r x − a y)/(r² + a²), (r y + a x)/(r² + a²), cos θ)`. -/
theorem kerr_rotor_out (hxy : x ^ 2 + y ^ 2 = (r ^ 2 + a ^ 2) * Real.sin θ ^ 2) (hz : z = r * Real.cos θ) (h0 : (x : ℂ) - I * y ≠ 0)
    (h1 : (x - I * y) * Y₁ + (z - I * a) = r - I * (a * Real.cos θ : ℝ)) :
    dir Y₁ = ![(r * x - a * y) / (r ^ 2 + a ^ 2), (r * y + a * x) / (r ^ 2 + a ^ 2), Real.cos θ] := by
  obtain ⟨hR, hm, -⟩ := axis_ne hxy h0
  have hs := Real.sin_sq_add_cos_sq θ
  have e : Y₁ = ((r : ℂ) + I * a) * ((1 - Real.cos θ : ℝ) : ℂ) / (x - I * y) := by
    rw [eq_div_iff h0]
    rw [hz] at h1
    push_cast at h1 ⊢
    linear_combination h1
  rw [e, dir_div h0]
  generalize Real.cos θ = c at *
  have n1 : normSq ((x : ℂ) - I * y) = (r ^ 2 + a ^ 2) * ((1 - c) * (1 + c)) := by
    simp [normSq_apply]; linear_combination hxy + (r ^ 2 + a ^ 2) * hs
  have n2 : normSq (((r : ℂ) + I * a) * ((1 - c : ℝ) : ℂ)) = (r ^ 2 + a ^ 2) * (1 - c) ^ 2 := by
    rw [normSq_mul, normSq_ofReal]; simp [normSq_apply]; ring
  rw [n1, n2]
  have hsum : (r ^ 2 + a ^ 2) * ((1 - c) * (1 + c)) + (r ^ 2 + a ^ 2) * (1 - c) ^ 2 = 2 * (r ^ 2 + a ^ 2) * (1 - c) := by ring
  rw [hsum]
  funext i
  fin_cases i <;> simp <;> field_simp <;> ring

/-- **The ingoing light**: `−((r x + a y)/(r² + a²), (r y − a x)/(r² + a²), cos θ)`. -/
theorem kerr_rotor_in (hxy : x ^ 2 + y ^ 2 = (r ^ 2 + a ^ 2) * Real.sin θ ^ 2) (hz : z = r * Real.cos θ) (h0 : (x : ℂ) - I * y ≠ 0)
    (h2 : (x - I * y) * Y₂ + (z - I * a) = -(r - I * (a * Real.cos θ : ℝ))) :
    dir Y₂ = ![-(r * x + a * y) / (r ^ 2 + a ^ 2), -(r * y - a * x) / (r ^ 2 + a ^ 2), -Real.cos θ] := by
  obtain ⟨hR, -, hm⟩ := axis_ne hxy h0
  have hs := Real.sin_sq_add_cos_sq θ
  have e : Y₂ = -((r : ℂ) - I * a) * ((1 + Real.cos θ : ℝ) : ℂ) / (x - I * y) := by
    rw [eq_div_iff h0]
    rw [hz] at h2
    push_cast at h2 ⊢
    linear_combination h2
  rw [e, dir_div h0]
  generalize Real.cos θ = c at *
  have n1 : normSq ((x : ℂ) - I * y) = (r ^ 2 + a ^ 2) * ((1 - c) * (1 + c)) := by
    simp [normSq_apply]; linear_combination hxy + (r ^ 2 + a ^ 2) * hs
  have n2 : normSq (-((r : ℂ) - I * a) * ((1 + c : ℝ) : ℂ)) = (r ^ 2 + a ^ 2) * (1 + c) ^ 2 := by
    rw [normSq_mul, normSq_ofReal]; simp [normSq_apply]; ring
  rw [n1, n2]
  have hsum : (r ^ 2 + a ^ 2) * ((1 - c) * (1 + c)) + (r ^ 2 + a ^ 2) * (1 + c) ^ 2 = 2 * (r ^ 2 + a ^ 2) * (1 + c) := by ring
  rw [hsum]
  funext i
  fin_cases i <;> simp <;> field_simp <;> ring

/-- **The rotor is the light vector the tree's vacuum hole is built from**: it obeys `x = (r − J) K` (`RH.GravityLaw.MyersPerryVacuum.RotData.rel`), `J` the
turn by `a` in the plane `x, y`. -/
theorem kerr_rotor_rel (hxy : x ^ 2 + y ^ 2 = (r ^ 2 + a ^ 2) * Real.sin θ ^ 2) (hz : z = r * Real.cos θ) (h0 : (x : ℂ) - I * y ≠ 0)
    (h1 : (x - I * y) * Y₁ + (z - I * a) = r - I * (a * Real.cos θ : ℝ)) :
    x = r * dir Y₁ 0 + a * dir Y₁ 1 ∧ y = r * dir Y₁ 1 - a * dir Y₁ 0 ∧ z = r * dir Y₁ 2 := by
  obtain ⟨hR, -, -⟩ := axis_ne hxy h0
  rw [kerr_rotor_out hxy hz h0 h1]
  simp only [Matrix.cons_val]
  refine ⟨?_, ?_, hz⟩ <;> field_simp <;> ring

/-- **The spin of a hole is the misfit of its two rotors**: `s₁ · s₂ = −1 + 2 a² sin²θ/(r² + a²)`. -/
theorem kerr_two_rotors (hxy : x ^ 2 + y ^ 2 = (r ^ 2 + a ^ 2) * Real.sin θ ^ 2) (hz : z = r * Real.cos θ) (h0 : (x : ℂ) - I * y ≠ 0)
    (h1 : (x - I * y) * Y₁ + (z - I * a) = r - I * (a * Real.cos θ : ℝ))
    (h2 : (x - I * y) * Y₂ + (z - I * a) = -(r - I * (a * Real.cos θ : ℝ))) :
    dotR (rotorOf Y₁) (rotorOf Y₂) = -1 + 2 * a ^ 2 * Real.sin θ ^ 2 / (r ^ 2 + a ^ 2) := by
  obtain ⟨hR, -, -⟩ := axis_ne hxy h0
  have hs := Real.sin_sq_add_cos_sq θ
  have e : dotR (rotorOf Y₁) (rotorOf Y₂) = dir Y₁ 0 * dir Y₂ 0 + dir Y₁ 1 * dir Y₂ 1 + dir Y₁ 2 * dir Y₂ 2 := by
    simp [dotR, Fin.sum_univ_three, rotorOf]
  rw [e, kerr_rotor_out hxy hz h0 h1, kerr_rotor_in hxy hz h0 h2]
  simp only [Matrix.cons_val]
  field_simp
  linear_combination (a ^ 2 - r ^ 2) * hxy - (r ^ 2 + a ^ 2) ^ 2 * hs

/-- **They are opposite exactly when the hole does not spin**, at every point off the axis. -/
theorem kerr_opposite_iff (hxy : x ^ 2 + y ^ 2 = (r ^ 2 + a ^ 2) * Real.sin θ ^ 2) (hz : z = r * Real.cos θ) (h0 : (x : ℂ) - I * y ≠ 0)
    (h1 : (x - I * y) * Y₁ + (z - I * a) = r - I * (a * Real.cos θ : ℝ))
    (h2 : (x - I * y) * Y₂ + (z - I * a) = -(r - I * (a * Real.cos θ : ℝ))) :
    dotR (rotorOf Y₁) (rotorOf Y₂) = -1 ↔ a = 0 := by
  obtain ⟨hR, hm, hp⟩ := axis_ne hxy h0
  have hs : Real.sin θ ^ 2 ≠ 0 := by
    rw [show Real.sin θ ^ 2 = (1 - Real.cos θ) * (1 + Real.cos θ) by linear_combination Real.sin_sq_add_cos_sq θ]
    exact mul_ne_zero hm hp
  rw [kerr_two_rotors hxy hz h0 h1 h2, add_eq_left, div_eq_zero_iff, or_iff_left hR, mul_eq_zero, or_iff_left hs, mul_eq_zero,
    or_iff_right two_ne_zero, sq_eq_zero_iff]

end Kerr

end RH.DiracTwistor
