import Mathlib
import Vendor.Whole.Dec31.ComputableEq.ComputableEq

/-!
# Thesis chapter 12 (September text), §12.1.3b, §12.1.6a–b, §12.2.1a, §12.4.1b: the finite identities under the field equations

The algebra the chapter's candidate field equations rest on, each a theorem on its own:

* **Time reversal** (`conj_reverses_time`): for real `λ`, `s`, complex conjugation sends `e^{−isλ}` to `e^{isλ}`:
  `Θ U_s Θ⁻¹ = U_{−s}` on every real eigenmode.
* **Locking** (`lock_iff`): for a unit `n̂`, `(I − n̂n̂ᵀ)Ω = 0` iff `Ω` lies on the line of `n̂`.
* **The coframe condition** (`coframe_iff`): in three dimensions `(K − (tr K)I)μ̄ → 0` iff `Kμ̄ → 0`.
* **The weighted Laplacian** (`laplacian_const`): `(D(W) − W)·1 = 0` for any weights.
* **Phase relaxation** (`simplex_preserved`, `relax_work`, `var_nonneg`): `ṗ_r = −M p_r(ζ_r − ζ̄)` keeps `Σp = 1`, and its work is
  `Σ ζ_r ṗ_r = −M Var_p(ζ) ≤ 0`.
* **Vorticity source** (`misaligned_source`): `∇ζ × ∇Φ = 0` with `∇ζ ≠ 0` forces `∇Φ ∥ ∇ζ`.
* **The Killing current** (`sym_antisym`, `killing_combo`): a symmetric tensor contracts to zero against an antisymmetric one;
  `ξ + Ωψ` is again Killing for constant `Ω`.
* **Complex time** (`wick_exponent`, `wick_metric`): `t = −iβ` turns `e^{−itG}` into `e^{−βG}`; `W = diag(1, 1, 1, i)` has
  `WWᵀ = η`.
* **The perfect square** (`perfect_square`, `ward_locus`, `aux_field`): `−X²/2` with `X = x + λy` has `A = −1/2`, `B = −λ`,
  `C = −λ²/2` and `B² = 4AC`; `Z₃r = 1`, `Z₄r² = 1` give `Z₃² = Z₄`; `fX + f²/2` is stationary at `f = −X` with value `−X²/2`.
* **Dirac boundary** (`dirac_boundary`): if the boundary form `ψᵀMδ` vanishes for every variation `δ` and `M` is invertible,
  `ψ = 0`.
* **One bit** (`qubit_entropy`): the maximally mixed qubit has entropy `ln 2`.
-/

set_option autoImplicit false

namespace RH.ThesisCh12.FieldEq

open Matrix Filter Topology

/-- **Time reversal on an eigenmode**: `conj(e^{−isλ}) = e^{isλ}` for real `s`, `λ`. -/
theorem conj_reverses_time (s lam : ℝ) :
    (starRingEnd ℂ) (Complex.exp (-(Complex.I * s * lam))) = Complex.exp (Complex.I * s * lam) := by
  rw [← Complex.exp_conj]
  congr 1
  simp [Complex.conj_ofReal]

/-- **Locking**: for `n·n = 1`, `Ω − (Ω·n)n = 0` iff `Ω = c n` for some `c`. -/
theorem lock_iff {n Ω : Fin 3 → ℝ} (hn : n ⬝ᵥ n = 1) : Ω - (Ω ⬝ᵥ n) • n = 0 ↔ ∃ c : ℝ, Ω = c • n := by
  constructor
  · intro h; exact ⟨Ω ⬝ᵥ n, sub_eq_zero.mp h⟩
  · rintro ⟨c, rfl⟩
    rw [smul_dotProduct, hn, smul_eq_mul, mul_one, sub_self]

/-- **The coframe condition in three dimensions**: `(K − (tr K)I)μ̄ → 0` iff `Kμ̄ → 0` (the map `K ↦ K − (tr K)I` is inverted
by `K' ↦ K' − (tr K'/2)I`). -/
theorem coframe_iff {α : Type*} {l : Filter α} (X : α → Matrix (Fin 3) (Fin 3) ℝ) :
    Tendsto (fun t => X t - (X t).trace • (1 : Matrix (Fin 3) (Fin 3) ℝ)) l (𝓝 0) ↔ Tendsto X l (𝓝 0) := by
  have ht : Continuous fun M : Matrix (Fin 3) (Fin 3) ℝ => M.trace := continuous_id.matrix_trace
  constructor
  · intro h
    have htr : ∀ t, (X t - (X t).trace • (1 : Matrix (Fin 3) (Fin 3) ℝ)).trace = -2 * (X t).trace := by
      intro t; simp [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one]; ring
    have key : ∀ t, X t = (X t - (X t).trace • (1 : Matrix (Fin 3) (Fin 3) ℝ)) -
        ((X t - (X t).trace • (1 : Matrix (Fin 3) (Fin 3) ℝ)).trace / 2) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
      intro t; rw [htr]; ext i j; simp [Matrix.sub_apply, Matrix.smul_apply]; ring
    have h2 := (h.sub (((ht.tendsto 0).comp h).div_const 2 |>.smul_const (1 : Matrix (Fin 3) (Fin 3) ℝ)))
    simp only [Matrix.trace_zero, zero_div, zero_smul, sub_zero] at h2
    convert h2 using 1
    funext t; exact key t
  · intro h
    have h2 := h.sub (((ht.tendsto 0).comp h).smul_const (1 : Matrix (Fin 3) (Fin 3) ℝ))
    simpa using h2

/-- **The constant mode of a weighted Laplacian**: `(D(W) − W)·1 = 0`, `D(W)_ii = Σ_j W_ij`. -/
theorem laplacian_const {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) :
    (Matrix.diagonal (fun i => ∑ j, W i j) - W) *ᵥ (fun _ => 1) = 0 := by
  rw [Matrix.sub_mulVec]
  funext i
  simp only [Pi.sub_apply, Matrix.mulVec_diagonal, mul_one, Pi.zero_apply]
  simp [mulVec, dotProduct]

/-- **Relaxation keeps the simplex**: `Σ p_r(ζ_r − ζ̄) = 0` for `ζ̄ = Σ p_jζ_j`, `Σ p = 1`. -/
theorem simplex_preserved {ι : Type*} (s : Finset ι) (p ζ : ι → ℝ) (hp : ∑ r ∈ s, p r = 1) :
    ∑ r ∈ s, p r * (ζ r - ∑ j ∈ s, p j * ζ j) = 0 := by
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hp, one_mul, sub_self]

/-- **The work of relaxation**: `Σ ζ_r · (−M p_r(ζ_r − ζ̄)) = −M Σ p_r(ζ_r − ζ̄)²`. -/
theorem relax_work {ι : Type*} (s : Finset ι) (p ζ : ι → ℝ) (M : ℝ) (hp : ∑ r ∈ s, p r = 1) :
    ∑ r ∈ s, ζ r * (-M * p r * (ζ r - ∑ j ∈ s, p j * ζ j)) =
      -M * ∑ r ∈ s, p r * (ζ r - ∑ j ∈ s, p j * ζ j) ^ 2 := by
  have h0 := simplex_preserved s p ζ hp
  set zb := ∑ j ∈ s, p j * ζ j
  have : ∑ r ∈ s, p r * (ζ r - zb) ^ 2 = ∑ r ∈ s, ζ r * (p r * (ζ r - zb)) - zb * ∑ r ∈ s, p r * (ζ r - zb) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]; congr 1; funext r; ring
  rw [this, h0, mul_zero, sub_zero, Finset.mul_sum]
  congr 1; funext r; ring

/-- **The variance is nonnegative** for nonnegative weights. -/
theorem var_nonneg {ι : Type*} (s : Finset ι) (p ζ : ι → ℝ) (hp : ∀ r ∈ s, 0 ≤ p r) (c : ℝ) :
    0 ≤ ∑ r ∈ s, p r * (ζ r - c) ^ 2 :=
  Finset.sum_nonneg fun r hr => mul_nonneg (hp r hr) (sq_nonneg _)

/-- **A vorticity source needs misalignment**: `a × b = 0`, `a ≠ 0` give `b = ((a·b)/(a·a)) a`. -/
theorem misaligned_source {a b : Fin 3 → ℝ} (ha : a ≠ 0) (h : crossProduct a b = 0) :
    b = ((a ⬝ᵥ b) / (a ⬝ᵥ a)) • a := by
  have haa : a ⬝ᵥ a ≠ 0 := fun h0 => ha (dotProduct_self_eq_zero.mp h0)
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  simp [crossProduct] at h0 h1 h2
  have : (a ⬝ᵥ a) • b = (a ⬝ᵥ b) • a := by
    ext i; fin_cases i <;> simp [dotProduct, Fin.sum_univ_three]
    · linear_combination (-a 1) * h2 + a 2 * h1
    · linear_combination a 0 * h2 - a 2 * h0
    · linear_combination (-a 0) * h1 + a 1 * h0
  rw [div_eq_mul_inv, mul_comm, mul_smul, ← this, smul_smul, inv_mul_cancel₀ haa, one_smul]

/-- **Symmetric against antisymmetric is zero**: the Killing contraction `T^{μν}∇_μk_ν = 0`. -/
theorem sym_antisym {n : ℕ} (T A : Matrix (Fin n) (Fin n) ℝ) (hT : Tᵀ = T) (hA : Aᵀ = -A) :
    ∑ i, ∑ j, T i j * A i j = 0 := by
  have e : ∑ i, ∑ j, T i j * A i j = ∑ i, ∑ j, T j i * A j i := Finset.sum_comm
  have hT' : ∀ i j, T j i = T i j := fun i j => by rw [← transpose_apply T i j, hT]
  have hA' : ∀ i j, A j i = -A i j := fun i j => by rw [← transpose_apply A i j, hA, neg_apply]
  have e2 : ∑ i, ∑ j, T j i * A j i = -∑ i, ∑ j, T i j * A i j := by
    rw [← Finset.sum_neg_distrib]; congr 1; funext i
    rw [← Finset.sum_neg_distrib]; congr 1; funext j
    rw [hT' i j, hA' i j]; ring
  linarith

/-- **Killing vectors add**: antisymmetric parts of `∇ξ` and `Ω∇ψ` sum to an antisymmetric one, for constant `Ω`. -/
theorem killing_combo {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) (Ω : ℝ) (hA : Aᵀ = -A) (hB : Bᵀ = -B) :
    (A + Ω • B)ᵀ = -(A + Ω • B) := by
  rw [transpose_add, transpose_smul, hA, hB, smul_neg, neg_add]

/-- **Complex time**: at `t = −iβ`, `e^{−itG} = e^{−βG}`. -/
theorem wick_exponent (β G : ℂ) : Complex.exp (-(Complex.I * (-(Complex.I * β))) * G) = Complex.exp (-(β * G)) := by
  congr 1
  ring_nf
  rw [Complex.I_sq]; ring

/-- **The Wick matrix**: `W = diag(1, 1, 1, i)` has `WWᵀ = diag(1, 1, 1, −1) = η`. -/
theorem wick_metric :
    Matrix.diagonal ![(1 : ℂ), 1, 1, Complex.I] * (Matrix.diagonal ![(1 : ℂ), 1, 1, Complex.I])ᵀ =
      Matrix.diagonal ![1, 1, 1, -1] := by
  rw [diagonal_transpose, diagonal_mul_diagonal]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal_apply, Complex.I_mul_I]

/-- **The perfect square**: `−(x + λy)²/2 = Ax² + Bxy + Cy²` with `A = −1/2`, `B = −λ`, `C = −λ²/2`, and `B² = 4AC`. -/
theorem perfect_square (x y lam : ℝ) :
    -(x + lam * y) ^ 2 / 2 = (-1 / 2) * x ^ 2 + (-lam) * (x * y) + (-lam ^ 2 / 2) * y ^ 2 ∧
      (-lam) ^ 2 = 4 * (-1 / 2) * (-lam ^ 2 / 2) := by
  constructor <;> ring

/-- **The renormalisation locus**: `Z₃r = 1`, `Z₄r² = 1` give `Z₃² = Z₄`. -/
theorem ward_locus {Z3 Z4 r : ℝ} (h3 : Z3 * r = 1) (h4 : Z4 * r ^ 2 = 1) : Z3 ^ 2 = Z4 := by
  have hr : r ≠ 0 := by rintro rfl; simp at h3
  have : Z3 ^ 2 * r ^ 2 = Z4 * r ^ 2 := by rw [h4, ← mul_pow, h3, one_pow]
  exact mul_right_cancel₀ (pow_ne_zero 2 hr) this

/-- **The auxiliary field**: `f ↦ fX + f²/2` has derivative `X + f`, vanishing at `f = −X`, where its value is `−X²/2`. -/
theorem aux_field (X f : ℝ) :
    HasDerivAt (fun g => g * X + g ^ 2 / 2) (X + f) f ∧ (-X) * X + (-X) ^ 2 / 2 = -X ^ 2 / 2 := by
  constructor
  · have := ((hasDerivAt_id f).mul_const X).add ((hasDerivAt_pow 2 f).div_const 2)
    refine this.congr_deriv ?_
    first | (norm_num; ring) | norm_num | (simp; ring)
  · ring

/-- **The Dirac boundary**: if `ψᵀMδ = 0` for every variation `δ` and `M` is invertible, then `ψ = 0`. -/
theorem dirac_boundary {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (hM : IsUnit M.det) (ψ : Fin n → ℝ)
    (h : ∀ δ : Fin n → ℝ, (ψ ᵥ* M) ⬝ᵥ δ = 0) : ψ = 0 := by
  have h0 : ψ ᵥ* M = 0 := by
    funext j
    have := h (Pi.single j 1)
    simpa [dotProduct_single] using this
  have : ψ = (ψ ᵥ* M) ᵥ* M⁻¹ := by rw [vecMul_vecMul, mul_nonsing_inv _ hM, vecMul_one]
  rw [this, h0, zero_vecMul]

/-- **One bit**: the maximally mixed qubit has von Neumann entropy `−2·(1/2)ln(1/2) = ln 2`. -/
theorem qubit_entropy : -((1 / 2 : ℝ) * Real.log (1 / 2) + 1 / 2 * Real.log (1 / 2)) = Real.log 2 := by
  rw [one_div, Real.log_inv]; ring

end RH.ThesisCh12.FieldEq
