import Vendor.Whole.Dec29.FractalFabric.Ring
import Vendor.Whole.Dec29.FractalFabric.Forget

/-!
# What closing cubes gives back

Tom, 2026-12-29: "Close the cubes / Add closing cubes to the fractal lattice and measure how much drift they give back"; "start and end?"; "that is intersting 12^2 and triangles".

**For every coupling, no leading order.** A cell of SU(2) with rings of cubes set round its edge (`Ring.lean`), each face any weight.

* **`ringed_stiffer`**: `a` cells and `r` rings on one edge: relative to the edge that does not turn, the weight is at most what the `a` cells alone give. Cubes that light cannot see never soften a loop, and never help it to forget.

**To leading order at weak coupling.** The charged wander of the links of the ring has a finite determinant. For the ring of four cubes it is the cyclic matrix with `m + 2` on the diagonal, `m = 4` copies, `−1` beside it, and the turn `e^{2iθ}` of the loop once round.

* `ring_det4`, `ring_det3`: `det = (s⁴ − 4s² + 2) − 2 cos 2θ` for a loop of four sides, `(s³ − 3s) − 2 cos 2θ` for three, `s = m + 2`.
* **`ring_gives_144`**: the second derivative of its logarithm at the loop that does not turn is `1/144`: that is the stiffness one ring gives back, whatever the coupling. **`tri_gives`**: for a triangle and a ring of three, `2/27`.
* `twelve_pell`, `five_golden`: where the numbers come from. With four copies `s = 6` and `s⁴ − 4s² = 8 · 12²`, `12` the fourth Pell number, of `1 + √2`. With five copies `s = 7` and `s⁴ − 4s² = 5 · 21²`, `21` the eighth Fibonacci number.
* `balance`: with four cells and `r` rings on each of the two by two tiles a doubling moves the stiffness by `−1/4 + r/576`: at `r = 144` nothing moves.

That the determinant is the leading order of the partition function of the ring is by hand, checked against the proved quarter of a doubling; it is not in Lean. So are the other numbers of the record: four inner walls that close one box into four cubes bring `5/9` down to `53/144`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.FractalFabric

open MeasureTheory StatementsV3 Function RH.TransferOperator RH.HurwitzGauge

/-! ## Rings on a cell of SU(2) -/

/-- A plaquette weight as the weight of a face. -/
def faceOf (ω : PlaqWeight 2) : FaceW (SUN 2) := ⟨ω.w, ω.cont, fun g => (ω.w_pos g).le, ω.conj, ω.inv⟩

/-- `a` cells and `r` rings of cubes on one edge, the faces of the rings of weight `τ`. -/
def ringed (ω τ : PlaqWeight 2) (a r : ℕ) (b : Fin 4 → SUN 2) : ℝ := ω.w (b 0 * b 1 * b 2 * b 3) ^ a * ringZ (sunHaar 2) (faceOf τ) b ^ r

theorem ring_nonneg (τ : PlaqWeight 2) (b : Fin 4 → SUN 2) : 0 ≤ ringZ (sunHaar 2) (faceOf τ) b := by
  refine integral_nonneg fun c => ?_
  have h : ∀ (g : SUN 2) (x y : Rung (SUN 2)), 0 ≤ col (sunHaar 2) (faceOf τ) g x y := fun g x y => col_nonneg _ _ g x y
  have h' := sq_nonneg' (faceOf τ)
  exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (h' _) (h' _)) (h' _)) (h' _)) (mul_nonneg (mul_nonneg (mul_nonneg (h _ _ _) (h _ _ _)) (h _ _ _)) (h _ _ _))

/-- **Cubes that light cannot see never help SU(2) to forget**: against the edge that does not turn, rings can only lower the weight of a turned one. -/
theorem ringed_stiffer (ω τ : PlaqWeight 2) (a r : ℕ) (b : Fin 4 → SUN 2) : ringed ω τ a r b * ω.w 1 ^ a ≤ ringed ω τ a r (fun _ => 1) * ω.w (b 0 * b 1 * b 2 * b 3) ^ a := by
  have h := pow_le_pow_left₀ (ring_nonneg τ b) (ring_le (sunHaar 2) (faceOf τ) b) r
  have p1 : 0 ≤ ω.w (b 0 * b 1 * b 2 * b 3) ^ a := pow_nonneg (ω.w_pos _).le _
  have p2 : 0 ≤ ω.w 1 ^ a := pow_nonneg (ω.w_pos _).le _
  have e : ringed ω τ a r (fun _ => 1) = ω.w 1 ^ a * ringZ (sunHaar 2) (faceOf τ) (fun _ => 1) ^ r := by unfold ringed; simp
  rw [e]
  unfold ringed
  calc _ = ω.w (b 0 * b 1 * b 2 * b 3) ^ a * ω.w 1 ^ a * ringZ (sunHaar 2) (faceOf τ) b ^ r := by ring
    _ ≤ ω.w (b 0 * b 1 * b 2 * b 3) ^ a * ω.w 1 ^ a * ringZ (sunHaar 2) (faceOf τ) (fun _ => 1) ^ r := mul_le_mul_of_nonneg_left h (mul_nonneg p1 p2)
    _ = _ := by ring

/-! ## The count, to leading order -/

/-- The charged wander of a ring over a loop of four sides, the loop turned by `u` once round. -/
def ringM4 (s u : ℂ) : Matrix (Fin 4) (Fin 4) ℂ := !![s, -1, 0, -u⁻¹; -1, s, -1, 0; 0, -1, s, -1; -u, 0, -1, s]

/-- The same over a triangle. -/
def ringM3 (s u : ℂ) : Matrix (Fin 3) (Fin 3) ℂ := !![s, -1, -u⁻¹; -1, s, -1; -u, -1, s]

theorem ring_det4 (s u : ℂ) (hu : u ≠ 0) : (ringM4 s u).det = s ^ 4 - 4 * s ^ 2 + 2 - (u + u⁻¹) := by
  unfold ringM4
  rw [Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_succ, Matrix.det_fin_three, Matrix.submatrix, Fin.succAbove]
  field_simp
  ring

theorem ring_det3 (s u : ℂ) (hu : u ≠ 0) : (ringM3 s u).det = s ^ 3 - 3 * s - (u + u⁻¹) := by
  unfold ringM3
  rw [Matrix.det_fin_three]
  simp
  field_simp
  ring

/-- The logarithm of the determinant as a function of the turn: `T − 2 cos 2θ`. -/
def ringF (T θ : ℝ) : ℝ := Real.log (T - 2 * Real.cos (2 * θ))

theorem ringF_deriv {T : ℝ} (hT : 2 < T) (θ : ℝ) : HasDerivAt (ringF T) (4 * Real.sin (2 * θ) / (T - 2 * Real.cos (2 * θ))) θ := by
  have h0 : T - 2 * Real.cos (2 * θ) ≠ 0 := by have := Real.cos_le_one (2 * θ); linarith
  have h1 : HasDerivAt (fun θ : ℝ => 2 * θ) 2 θ := by simpa using (hasDerivAt_id θ).const_mul 2
  have h2 := ((h1.cos.const_mul 2).const_sub T).log h0
  refine h2.congr_deriv ?_
  ring

/-- **The stiffness a ring gives back**, to leading order: `8/(T − 2)`. -/
theorem ringF_second {T : ℝ} (hT : 2 < T) : HasDerivAt (fun θ => 4 * Real.sin (2 * θ) / (T - 2 * Real.cos (2 * θ))) (8 / (T - 2)) 0 := by
  have h1 : HasDerivAt (fun θ : ℝ => 2 * θ) 2 0 := by simpa using (hasDerivAt_id (0 : ℝ)).const_mul 2
  have h0 : T - 2 * Real.cos (2 * 0) ≠ 0 := by simp; linarith
  have h2 := (h1.sin.const_mul 4).div ((h1.cos.const_mul 2).const_sub T) h0
  refine h2.congr_deriv ?_
  have h3 : T - 2 ≠ 0 := by linarith
  simp
  field_simp
  norm_num

/-- **Four cubes round a square loop give back `1/144`.** -/
theorem ring_gives_144 : HasDerivAt (deriv (ringF (6 ^ 4 - 4 * 6 ^ 2 + 2))) (1 / 144) 0 := by
  have hT : (2 : ℝ) < 6 ^ 4 - 4 * 6 ^ 2 + 2 := by norm_num
  have e : deriv (ringF (6 ^ 4 - 4 * 6 ^ 2 + 2)) = fun θ => 4 * Real.sin (2 * θ) / (6 ^ 4 - 4 * 6 ^ 2 + 2 - 2 * Real.cos (2 * θ)) := funext fun θ => (ringF_deriv hT θ).deriv
  rw [e]
  exact (ringF_second hT).congr_deriv (by norm_num)

/-- **A triangle and a ring of three give back `2/27`.** -/
theorem tri_gives : HasDerivAt (deriv (ringF (5 ^ 3 - 3 * 5))) (2 / 27) 0 := by
  have hT : (2 : ℝ) < 5 ^ 3 - 3 * 5 := by norm_num
  have e : deriv (ringF (5 ^ 3 - 3 * 5)) = fun θ => 4 * Real.sin (2 * θ) / (5 ^ 3 - 3 * 5 - 2 * Real.cos (2 * θ)) := funext fun θ => (ringF_deriv hT θ).deriv
  rw [e]
  exact (ringF_second hT).congr_deriv (by norm_num)

/-- The twelve is the fourth Pell number: `(1 + √2)⁴ = 17 + 12 √2`. -/
theorem twelve_pell : (1 + √2) ^ 4 = 17 + 12 * √2 ∧ (6 : ℝ) ^ 4 - 4 * 6 ^ 2 = 8 * 12 ^ 2 := by
  have h : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  refine ⟨?_, by norm_num⟩
  calc (1 + √2) ^ 4 = 1 + 4 * √2 + 6 * √2 ^ 2 + 4 * √2 * √2 ^ 2 + (√2 ^ 2) ^ 2 := by ring
    _ = _ := by rw [h]; ring

/-- With five copies the number is golden. -/
theorem five_golden : (7 : ℕ) ^ 4 - 4 * 7 ^ 2 = 5 * Nat.fib 8 ^ 2 := by decide

/-- Where a doubling moves the stiffness, with four cells and `r` rings on each tile: nowhere at `r = 144`. -/
theorem balance (r : ℝ) : (-1 / 4 + r / 576 = 0 ↔ r = 144) ∧ (0 < -1 / 4 + r / 576 ↔ 144 < r) := by
  constructor <;> constructor <;> intro h <;> linarith

end RH.FractalFabric

end

#print axioms RH.FractalFabric.ringed_stiffer
#print axioms RH.FractalFabric.ring_det4
#print axioms RH.FractalFabric.ring_det3
#print axioms RH.FractalFabric.ring_gives_144
#print axioms RH.FractalFabric.tri_gives
