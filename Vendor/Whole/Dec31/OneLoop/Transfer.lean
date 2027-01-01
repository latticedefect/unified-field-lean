import Vendor.Whole.Dec31.OneLoop.Purity
import Vendor.Whole.Dec25.PositiveGeometry.LensDet

/-!
# One transfer matrix: the circle, the handle, the lens row and the twisted box's modes

Tom, 2026-12-31: "that seems pretty impactful the determinant and tennis racket, defects on the amplitudehdron", then "Prove it".

`T a = [[a, −1], [1, 0]]` has determinant `1` and trace `a`. Its trace sorts it: a rotation when `|a| < 2`, the edge `a = 2`, a boost when `a > 2`.

* **`tm_det`**, **`tm_sq`** (`T² = aT − 1`), **`tm_trace_pow`**: the traces `Vₙ = tr Tⁿ` obey `V_{n+2} = a V_{n+1} − Vₙ`; **`trace_boost`**: with
  `a = y + 1/y`, `tr Tⁿ = yⁿ + y⁻ⁿ`; **`trace_rotation`**: with `a = 2 cos θ`, `tr Tⁿ = 2 cos nθ`; **`edge`**: at `a = 2`, `T ≠ 1` and `(T − 1)² = 0`.
* **`circ_det_trace`**: the twisted box's circle determinant (`RH.TwistedTorus.det_circ`) is `tr T(2 + α)ᵗ − 2`: a mode of the box is a boost.
* **`lens_chain`**: the lens row's continuant (`RH.LensDet.det_triMat`, the chain behind `RH.ArkaniHamedJoin.amplituhedron_index`) is the first entry of
  `T(a_{k−1}) ⋯ T(a₀) (1, 0)`: the row is a chain of these matrices.
* **`handle_boost`**: at a prime's scale `√ℓ` the racket's handle, trace `(ℓ + 1)/√ℓ = 2 cosh(½ log ℓ)`, is a boost, and a body with `|λ| ≤ 2√ℓ`
  (Ramanujan) is a rotation; their traces differ by at least `(√ℓ − 1)²/√ℓ` (`RH.SpinningTop.handle_gap` in these units).
* **`mode_rapidity`**: every mode of the twisted torus of side `l` is a boost of rapidity at least `log(1 + 2/l)` (`Am_eig`, `exists_root_y`): the one-loop
  mass on the torus is at least that, and the bound closes as `l` grows.

**What it teaches.** The racket's handle, the twisted box's modes and the lens row are one matrix at three traces. A determinant of a chain of these is a
trace or an entry of a product. At one loop every mode of the twisted box is a boost whose rapidity is bounded below by about `2/l`, a bound that
vanishes as the box grows: the one-loop theory on a large box is near the edge `a = 2`, where the Gaussian fails. The gap must come from what the
determinant does not see (the tunnelling of `Purity.lean`).

**Not here.** The gap: link 5 does not move. The upper bound `θ_min ≲ c/l` (the modes near the edge), which needs the spectrum of `Am`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.OneLoop

open Matrix Real Finset

/-- The transfer matrix `[[a, −1], [1, 0]]`. -/
def Tm {R : Type*} [CommRing R] (a : R) : Matrix (Fin 2) (Fin 2) R := !![a, -1; 1, 0]

theorem tm_det {R : Type*} [CommRing R] (a : R) : (Tm a).det = 1 := by
  unfold Tm; rw [Matrix.det_fin_two]; simp

theorem tm_trace {R : Type*} [CommRing R] (a : R) : (Tm a).trace = a := by
  simp [Tm, trace_fin_two]

/-- **Cayley–Hamilton**: `T² = aT − 1`. -/
theorem tm_sq {R : Type*} [CommRing R] (a : R) : Tm a * Tm a = a • Tm a - 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Tm, mul_apply, Fin.sum_univ_two] <;> ring

theorem tm_pow_succ_succ {R : Type*} [CommRing R] (a : R) (n : ℕ) :
    Tm a ^ (n + 2) = a • Tm a ^ (n + 1) - Tm a ^ n := by
  rw [pow_add, pow_two, tm_sq, mul_sub, mul_one, mul_smul_comm, pow_succ]

/-- **The traces obey the three-term recursion.** -/
theorem tm_trace_pow {R : Type*} [CommRing R] (a : R) (n : ℕ) :
    (Tm a ^ (n + 2)).trace = a * (Tm a ^ (n + 1)).trace - (Tm a ^ n).trace := by
  rw [tm_pow_succ_succ, trace_sub, trace_smul, smul_eq_mul]

/-- **A boost**: with `a = y + 1/y`, `tr Tⁿ = yⁿ + y⁻ⁿ`. -/
theorem trace_boost {y : ℝ} (hy : y ≠ 0) : ∀ n : ℕ, (Tm (y + y⁻¹) ^ n).trace = y ^ n + y⁻¹ ^ n
  | 0 => by simp [trace_one]; norm_num
  | 1 => by simp [tm_trace]
  | n + 2 => by
    rw [tm_trace_pow, trace_boost hy (n + 1), trace_boost hy n]
    have h : y * y⁻¹ = 1 := mul_inv_cancel₀ hy
    linear_combination (y ^ n + y⁻¹ ^ n) * h

/-- **A rotation**: with `a = 2 cos θ`, `tr Tⁿ = 2 cos nθ`. -/
theorem trace_rotation (θ : ℝ) : ∀ n : ℕ, (Tm (2 * cos θ) ^ n).trace = 2 * cos (n * θ)
  | 0 => by simp [trace_one]
  | 1 => by simp [tm_trace]
  | n + 2 => by
    rw [tm_trace_pow, trace_rotation θ (n + 1), trace_rotation θ n]
    push_cast
    rw [show ((n : ℝ) + 2) * θ = ((n : ℝ) + 1) * θ + θ by ring, show (n : ℝ) * θ = ((n : ℝ) + 1) * θ - θ by ring,
      cos_add, cos_sub]
    ring

/-- **The edge**: at `a = 2`, `T ≠ 1` and `(T − 1)² = 0`. -/
theorem edge : Tm (2 : ℝ) ≠ 1 ∧ (Tm (2 : ℝ) - 1) * (Tm (2 : ℝ) - 1) = 0 := by
  refine ⟨fun h => ?_, ?_⟩
  · have := congrFun (congrFun h 0) 1
    simp [Tm] at this
  · ext i j; fin_cases i <;> fin_cases j <;> simp [Tm, mul_apply, Fin.sum_univ_two] <;> norm_num

/-- **The box's circle determinant is a trace**: `det circ t α = tr T(2 + α)ᵗ − 2`. -/
theorem circ_det_trace {t : ℕ} (ht : 0 < t) {α : ℝ} (hα : 0 < α) :
    (RH.TwistedTorus.circ t α).det = (Tm (α + 2) ^ t).trace - 2 := by
  obtain ⟨h1, h2⟩ := yOf_spec hα
  set y := yOf α
  have hy0 : y ≠ 0 := by linarith
  have ha : α + 2 = y + y⁻¹ := by field_simp; linarith
  rw [RH.TwistedTorus.det_circ ht (by linarith) h2, ha, trace_boost hy0]
  have hp : y ^ t ≠ 0 := pow_ne_zero _ hy0
  rw [inv_pow]
  field_simp
  ring

/-- **The lens row is a chain of transfer matrices.** -/
def chain (a : ℕ → ℤ) : ℕ → Matrix (Fin 2) (Fin 2) ℤ
  | 0 => 1
  | k + 1 => Tm (a k) * chain a k

theorem chain_vec (a : ℕ → ℤ) : ∀ k, chain a k *ᵥ ![1, 0] = ![RH.LensDet.sol a (k + 1), RH.LensDet.sol a k]
  | 0 => by ext i; fin_cases i <;> simp [chain, RH.LensDet.sol]
  | k + 1 => by
    rw [chain, ← mulVec_mulVec, chain_vec a k]
    ext i; fin_cases i <;> simp [Tm, mulVec, dotProduct, Fin.sum_univ_two, RH.LensDet.sol_add_two, sub_eq_add_neg]

/-- **The continuant is the chain's first entry.** -/
theorem lens_chain (a : ℕ → ℤ) (k : ℕ) : (RH.LensDet.triMat a k).det = (chain a k *ᵥ ![1, 0]) 0 := by
  rw [RH.LensDet.det_triMat, chain_vec]; rfl

/-- **The handle is a boost, the body a rotation.** -/
theorem handle_boost {ℓ : ℝ} (hℓ : 1 < ℓ) {lam : ℝ} (hR : |lam| ≤ 2 * √ℓ) :
    (ℓ + 1) / √ℓ = 2 * cosh (log ℓ / 2) ∧ 2 < (ℓ + 1) / √ℓ ∧ |lam / √ℓ| ≤ 2 ∧
      (√ℓ - 1) ^ 2 / √ℓ ≤ (ℓ + 1) / √ℓ - lam / √ℓ := by
  have hs : 0 < √ℓ := sqrt_pos.2 (by linarith)
  have hss : √ℓ ^ 2 = ℓ := sq_sqrt (by linarith)
  have hs1 : 1 < √ℓ := by rw [show (1 : ℝ) = √1 by simp]; exact sqrt_lt_sqrt (by norm_num) hℓ
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [cosh_eq, show log ℓ / 2 = log √ℓ by rw [log_sqrt (by linarith)], exp_log hs, exp_neg, exp_log hs]
    field_simp
    nlinarith [hss]
  · rw [lt_div_iff₀ hs]; nlinarith [hss]
  · rw [abs_div, abs_of_pos hs, div_le_iff₀ hs]; exact hR
  · rw [← sub_div, div_le_div_iff_of_pos_right hs]
    have := (abs_le.1 hR).2
    nlinarith [hss]

/-- **Every mode of the twisted torus is a boost of rapidity at least `log(1 + 2/l)`.** -/
theorem mode_rapidity {a l : ℕ} [NeZero a] [NeZero l] (c : Fin 3) (i : Fin a × Fin l × Fin l) :
    log (1 + 2 / (l : ℝ)) ≤ log (yOf ((RH.TwistedTorus.Am_pos (a := a) (l := l) c).isHermitian.eigenvalues i)) := by
  set α := (RH.TwistedTorus.Am_pos (a := a) (l := l) c).isHermitian.eigenvalues i
  have hl : (0 : ℝ) < l := by exact_mod_cast NeZero.pos l
  have he : 4 / (l : ℝ) ^ 2 ≤ α := RH.TwistedTorus.Am_eig c i
  have hα : 0 < α := lt_of_lt_of_le (by positivity) he
  have hy : 1 + √α ≤ yOf α := by
    rw [yOf, dif_pos hα]; exact (Classical.choose_spec (RH.TwistedTorus.exists_root_y hα)).1
  have hsq : 2 / (l : ℝ) ≤ √α := by
    rw [show 2 / (l : ℝ) = √(4 / (l : ℝ) ^ 2) by
      rw [sqrt_div' _ (by positivity), sqrt_sq hl.le, show √(4 : ℝ) = 2 by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, sqrt_sq (by norm_num)]]]
    exact sqrt_le_sqrt he
  exact log_le_log (by positivity) (by linarith)

end RH.OneLoop
