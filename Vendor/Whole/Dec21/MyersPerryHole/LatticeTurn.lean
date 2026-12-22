import Vendor.Whole.Dec14.CodeLadder.CodeLadder

/-!
# The quarter turns of the code lattices

`Turn gen J`: an integer matrix `J` with `Jᵀ = −J`, `J² = −1` (a quarter turn in `n/2` planes at once) that maps the code of `gen`
to itself mod 2.

* `Turn.mem`: `J` maps the Construction A lattice of the code to itself.
* `Turn.step_mem`, `Turn.step_norm`: `a + bJ` maps the lattice into itself and multiplies the form by `a² + b²`;
  `Turn.step_angle`: it is `√N` times the turn by `θ` with `2 √N cos θ = 2a` and `(2a)² ≤ 4N`, `N = a² + b²`;
  `Turn.two_steps`: `(1 + J)² = 2J`.
* `Turn.keeps_iff`: **the turn by `θ` maps the lattice to itself exactly when `θ` is a multiple of `π/2`.**
* `ham_turn` (E8), `hamPow_turn` (`E8^k`), `d16_turn`, `golay_turn` (`x ↦ −1/x` on `ℙ¹(𝔽₂₃)`): each code of the ladder has one.

On the proof path: the lattice side of `RH.MPHole.loop_lattice`.
-/

set_option autoImplicit false

namespace RH.LatticeTurn

open Matrix RH.OpenAIERH.Tensor RH.CodeLadder

variable {k n : ℕ}

/-- A quarter turn `J` of `ℤⁿ` that keeps the code of `gen`. -/
structure Turn (gen : Matrix (Fin k) (Fin n) (ZMod 2)) (J : Matrix (Fin n) (Fin n) ℤ) : Prop where
  skew : Jᵀ = -J
  sq : J * J = -1
  keep : ∃ A : Matrix (Fin k) (Fin k) (ZMod 2), gen * (J.map (Int.cast : ℤ → ZMod 2))ᵀ = A * gen

variable {gen : Matrix (Fin k) (Fin n) (ZMod 2)} {J : Matrix (Fin n) (Fin n) ℤ}

namespace Turn

variable (h : Turn gen J)
include h

/-- **The quarter turn maps the lattice to itself.** -/
theorem mem {y : Fin n → ℤ} (hy : y ∈ constrA gen) : J *ᵥ y ∈ constrA gen := by
  obtain ⟨A, hA⟩ := h.keep
  obtain ⟨c, hc⟩ := LinearMap.mem_range.1 (show redN n y ∈ rowCode gen from hy)
  show redN n (J *ᵥ y) ∈ rowCode gen
  refine LinearMap.mem_range.2 ⟨c ᵥ* A, ?_⟩
  simp only [Matrix.vecMulLinear_apply] at hc ⊢
  rw [Matrix.vecMul_vecMul, ← hA, ← Matrix.vecMul_vecMul, hc, Matrix.vecMul_transpose]
  funext i
  simp [redN, Matrix.mulVec, dotProduct]

theorem sq_vec (y : Fin n → ℤ) : J *ᵥ (J *ᵥ y) = -y := by
  rw [Matrix.mulVec_mulVec, h.sq, Matrix.neg_mulVec, Matrix.one_mulVec]

theorem dot_J (y z : Fin n → ℤ) : y ⬝ᵥ (J *ᵥ z) = -((J *ᵥ y) ⬝ᵥ z) := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, h.skew, Matrix.neg_mulVec, neg_dotProduct]

theorem dot_self (y : Fin n → ℤ) : y ⬝ᵥ (J *ᵥ y) = 0 := by
  have := h.dot_J y y
  rw [dotProduct_comm (J *ᵥ y) y] at this
  linarith

theorem dot_JJ (y : Fin n → ℤ) : (J *ᵥ y) ⬝ᵥ (J *ᵥ y) = y ⬝ᵥ y := by
  rw [h.dot_J, h.sq_vec, neg_dotProduct, neg_neg]

/-- **The step `a + bJ` maps the lattice into itself.** -/
theorem step_mem (a b : ℤ) {y : Fin n → ℤ} (hy : y ∈ constrA gen) : a • y + b • (J *ᵥ y) ∈ constrA gen :=
  add_mem (zsmul_mem hy a) (zsmul_mem (h.mem hy) b)

/-- The step `a + bJ` multiplies the form by `a² + b²`. -/
theorem step_norm (a b : ℤ) (y : Fin n → ℤ) :
    (a • y + b • (J *ᵥ y)) ⬝ᵥ (a • y + b • (J *ᵥ y)) = (a ^ 2 + b ^ 2) * (y ⬝ᵥ y) := by
  simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  rw [h.dot_self, h.dot_JJ, dotProduct_comm (J *ᵥ y) y, h.dot_self]; ring

/-- Two steps `1 + J` are a quarter turn times `2`. -/
theorem two_steps (y : Fin n → ℤ) : (y + J *ᵥ y) + J *ᵥ (y + J *ᵥ y) = (2 : ℤ) • (J *ᵥ y) := by
  rw [Matrix.mulVec_add, h.sq_vec, two_smul]; abel

omit h in
/-- **The angle of a step.** `a + bJ = √N (cos θ + sin θ J)`, `N = a² + b²`, with `2 √N cos θ = 2a` and `(2a)² ≤ 4N`. -/
theorem step_angle (J : Matrix (Fin n) (Fin n) ℤ) (a b : ℤ) : ∃ θ : ℝ,
    2 * √((a : ℝ) ^ 2 + b ^ 2) * Real.cos θ = 2 * a ∧ (2 * (a : ℝ)) ^ 2 ≤ 4 * ((a : ℝ) ^ 2 + b ^ 2) ∧
    ∀ (y : Fin n → ℤ) (i : Fin n), (((a • y + b • (J *ᵥ y)) i : ℤ) : ℝ)
      = √((a : ℝ) ^ 2 + b ^ 2) * (Real.cos θ * y i + Real.sin θ * ((J *ᵥ y) i : ℤ)) := by
  set z : ℂ := ⟨a, b⟩ with hz
  have hn : ‖z‖ = √((a : ℝ) ^ 2 + b ^ 2) := by
    rw [Complex.norm_def, Complex.normSq_apply]; congr 1; simp [hz]; ring
  have hc : ‖z‖ * Real.cos (Complex.arg z) = a := Complex.norm_mul_cos_arg z
  have hs : ‖z‖ * Real.sin (Complex.arg z) = b := Complex.norm_mul_sin_arg z
  rw [hn] at hc hs
  refine ⟨Complex.arg z, by linarith, by nlinarith [sq_nonneg (b : ℝ)], fun y i => ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Int.cast_add, Int.cast_mul]
  linear_combination (-(y i : ℝ)) * hc - ((J *ᵥ y) i : ℝ) * hs

/-- **The turn by `θ` keeps the lattice exactly when `θ` is a multiple of a quarter turn.** -/
theorem keeps_iff (horth : gen * genᵀ = 0) (hn : 0 < n) (θ : ℝ) :
    (∀ y ∈ constrA gen, ∃ y' ∈ constrA gen, ∀ i, (y' i : ℝ) = Real.cos θ * y i + Real.sin θ * ((J *ᵥ y) i : ℤ)) ↔
      ∃ q : ℤ, θ = q * (Real.pi / 2) := by
  constructor
  · intro hk
    set y : Fin n → ℤ := Pi.single ⟨0, hn⟩ 2 with hy
    have hyL : y ∈ constrA gen := two_single_mem gen _
    have hyy : y ⬝ᵥ y = 4 := by rw [hy]; simp
    obtain ⟨y', hy', he⟩ := hk y hyL
    have hd : ∀ z : Fin n → ℤ, ((y' ⬝ᵥ z : ℤ) : ℝ) = Real.cos θ * (y ⬝ᵥ z : ℤ) + Real.sin θ * ((J *ᵥ y) ⬝ᵥ z : ℤ) := by
      intro z
      simp only [dotProduct, Int.cast_sum, Int.cast_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by rw [he]; ring
    obtain ⟨c, hc⟩ := constrA_even_dot gen horth hy' hyL
    obtain ⟨s, hs⟩ := constrA_even_dot gen horth hy' (h.mem hyL)
    have h1 := hd y
    have h2 := hd (J *ᵥ y)
    rw [hc, dotProduct_comm (J *ᵥ y) y, h.dot_self, hyy] at h1
    rw [hs, h.dot_self, h.dot_JJ, hyy] at h2
    push_cast at h1 h2
    have hc' : (c : ℝ) = 2 * Real.cos θ := by linarith
    have hs' : (s : ℝ) = 2 * Real.sin θ := by linarith
    have hcs : c ^ 2 + s ^ 2 = 4 := by
      have : (c : ℝ) ^ 2 + (s : ℝ) ^ 2 = 4 := by rw [hc', hs']; nlinarith [Real.sin_sq_add_cos_sq θ]
      exact_mod_cast this
    have hcase : c = 0 ∨ s = 0 := by
      have hc2 : c ≤ 2 := by nlinarith [sq_nonneg s]
      have hc3 : -2 ≤ c := by nlinarith [sq_nonneg s]
      have hs2 : s ≤ 2 := by nlinarith [sq_nonneg c]
      have hs3 : -2 ≤ s := by nlinarith [sq_nonneg c]
      interval_cases c <;> interval_cases s <;> simp_all
    rcases hcase with h0 | h0
    · have : Real.cos θ = 0 := by rw [h0] at hc'; push_cast at hc'; linarith
      obtain ⟨q, hq⟩ := Real.cos_eq_zero_iff.1 this
      exact ⟨2 * q + 1, by rw [hq]; push_cast; ring⟩
    · have : Real.sin θ = 0 := by rw [h0] at hs'; push_cast at hs'; linarith
      obtain ⟨q, hq⟩ := Real.sin_eq_zero_iff.1 this
      exact ⟨2 * q, by rw [← hq]; push_cast; ring⟩
  · rintro ⟨q, rfl⟩ y hy
    have hq : (q : ℝ) * (Real.pi / 2) = ((q % 4 : ℤ) : ℝ) * (Real.pi / 2) + ((q / 4 : ℤ) : ℝ) * (2 * Real.pi) := by
      have : ((4 * (q / 4) + q % 4 : ℤ) : ℝ) = q := by exact_mod_cast Int.mul_ediv_add_emod q 4
      push_cast at this; rw [← this]; ring
    rw [hq, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]
    have h1 := Int.emod_nonneg q (show (4 : ℤ) ≠ 0 by norm_num)
    have h2 := Int.emod_lt_of_pos q (show (0 : ℤ) < 4 by norm_num)
    have hπ : (3 : ℝ) * (Real.pi / 2) = Real.pi / 2 + Real.pi := by ring
    have hπ2 : (2 : ℝ) * (Real.pi / 2) = Real.pi := by ring
    generalize q % 4 = r at h1 h2 ⊢
    interval_cases r
    · exact ⟨y, hy, fun i => by simp⟩
    · exact ⟨J *ᵥ y, h.mem hy, fun i => by simp⟩
    · exact ⟨-y, neg_mem hy, fun i => by push_cast; rw [hπ2]; simp⟩
    · exact ⟨-(J *ᵥ y), neg_mem (h.mem hy), fun i => by push_cast; rw [hπ, Real.cos_add_pi, Real.sin_add_pi]; simp⟩

end Turn

/-! ## The turns of the ladder's codes -/

/-- The quarter turn in the planes of the coordinate pairs `(0,1), (2,3), …`. -/
def pairJ (n : ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j => if (i : ℕ) / 2 = (j : ℕ) / 2 then (if i < j then -1 else if j < i then 1 else 0) else 0

/-- **The Hamming code**: the quarter turn of the E8 lattice in the four coordinate-pair planes. -/
theorem ham_turn : Turn hamGen (pairJ 8) where
  skew := by decide +kernel
  sq := by decide +kernel
  keep := ⟨hamGen * ((pairJ 8).map (Int.cast : ℤ → ZMod 2))ᵀ * hamR, by decide +kernel⟩

/-- **The code `d₁₆⁺`**, in the eight coordinate-pair planes. -/
theorem d16_turn : Turn d16Gen (pairJ 16) where
  skew := by decide +kernel
  sq := by decide +kernel
  keep := ⟨d16Gen * ((pairJ 16).map (Int.cast : ℤ → ZMod 2))ᵀ * d16R, by decide +kernel⟩

/-- `x ↦ −1/x` on `ℙ¹(𝔽₂₃)`, the point `∞` being `23`. -/
def negInv : Fin 24 → Fin 24 := ![23, 22, 11, 15, 17, 9, 19, 13, 20, 5, 16, 2, 21, 7, 18, 3, 10, 4, 14, 6, 8, 12, 1, 0]

/-- The quarter turn in the twelve planes of the pairs `{x, −1/x}`. -/
def golayJ : Matrix (Fin 24) (Fin 24) ℤ := Matrix.of fun i j => if negInv i = j then (if i < j then -1 else 1) else 0

/-- **The Golay code**, in the twelve planes of the pairs `{x, −1/x}` of `ℙ¹(𝔽₂₃)`. -/
theorem golay_turn : Turn golayGen golayJ where
  skew := by decide +kernel
  sq := by decide +kernel
  keep := ⟨golayGen * (golayJ.map (Int.cast : ℤ → ZMod 2))ᵀ * golayR, by decide +kernel⟩

/-- **Every rung `8k`**: the quarter turn in each E8 block of `E8^k`. -/
theorem hamPow_turn (k : ℕ) : Turn (hamPow k) (blockGen fun _ : Fin k => pairJ 8) where
  skew := by
    rw [blockGen_transpose, ham_turn.skew, show (fun _ : Fin k => -pairJ 8) = fun _ => (-1 : ℤ) • pairJ 8 by
      funext _; simp, blockGen_smul]; simp
  sq := by
    rw [blockGen_mul, ham_turn.sq, show (fun _ : Fin k => (-1 : Matrix (Fin 8) (Fin 8) ℤ)) = fun _ => (-1 : ℤ) • 1 by
      funext _; simp, blockGen_smul, blockGen_one]; simp
  keep := by
    obtain ⟨A, hA⟩ := ham_turn.keep
    refine ⟨blockGen fun _ => A, ?_⟩
    rw [blockGen_map _ _ Int.cast_zero, blockGen_transpose, hamPow, blockGen_mul, blockGen_mul, hA]

end RH.LatticeTurn
