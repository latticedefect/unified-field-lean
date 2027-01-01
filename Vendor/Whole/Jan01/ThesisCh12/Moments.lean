import Mathlib
import Vendor.Whole.Dec31.ComputableEq.ComputableEq
import Vendor.Whole.Dec31.ThesisCh8.E8Moments
import Vendor.Whole.Dec31.ThesisCh4.FoldShells

/-!
# Thesis chapter 12 (September text), §12.2.1a: the projected, Wick-rotated and finite-spacing E₈ moments

Items 170, 171, 173 of the work list (receipts 195–196), on the tree's E₈ roots `RH.GluedGenus.e8Roots` and their design
moments `RH.ThesisCh8.Sept.design_moments` (over `ℚ`).

* **Moments over any field of characteristic 0** (`lift_moment`, `moments_field`): a polynomial identity in `u ∈ ℚ⁸` is one
  in `u ∈ 𝕜⁸` (`MvPolynomial.funext`), so `Σ(x·w)² = 60 w·w`, `Σ(x·w)⁴ = 36(w·w)²` and the odd moments vanish for real and
  complex `w`.
* **Every linear projection** (`proj_moments`): for `Q : 𝕜^{4×8}` and `y = Qx`, `Σ(y·u)² = 60 uᵀ(QQᵀ)u`,
  `Σ(y·u)⁴ = 36(uᵀ(QQᵀ)u)²`. So a map with `QQᵀ = cI` keeps both tensors up to `c` and `c²`: no anisotropy survives.
* **The two canonical maps** (`spar_gram`, `rpar_gram`, `spar_moments`): `S_∥ = [I | φI]` has `S_∥S_∥ᵀ = (1 + φ²)I`
  (`(1 + φ²) = (5 + √5)/2`), the tree's `R_∥` (`RH.ThesisCh4.FoldShells.Rpar`) has `R_∥R_∥ᵀ = (6 − 2φ)I`; after the forced
  normalisation both give `60` and `36 = 3·12`.
* **The Wick rotation** (`wick_moments`): with `W = diag(1, 1, 1, i)` and `z = W S_∥ x`, `Σ(z·u)² = 60c·uᵀηu` and
  `Σ(z·u)⁴ = 36c²(uᵀηu)²`, `η = diag(1, 1, 1, −1)`, `c = 1 + φ²`: the Euclidean moments become Lorentzian exactly.
* **The five radius classes of `S_∥`** (`radius_classes`, `radius_norm`, `central_equal`): in doubled coordinates
  `|S_∥x|² = (8 + φk)/4` with `k = 2a·b + b·b ∈ {−4, 0, 4, 8, 12}` taken by `24, 24, 144, 24, 24` roots; on the central
  144, parallel and perpendicular normalised norms are equal (`(2 + φ)/(1 + φ²) = 1 = (2 + ψ)/(1 + ψ²)`).
* **The exponential stencil's remainder** (`affine_remainder`): for the affine field `σ = g·x`, the normalised exponential
  response `E_a = (1/(30a²λ))Σ_r(1 − e^{λa r·g})` has `(E_a + λ|g|²)/a² → −λ³|g|⁴/20`: the chapter's control
  `R_a = −a²/20 + O(a⁴)` at unit coupling and gradient.
-/

set_option autoImplicit false

noncomputable section

namespace RH.ThesisCh12.Moments

open Finset Matrix RH.GluedGenus MvPolynomial

/-! ## 1. From `ℚ` to any field of characteristic zero -/

/-- **A moment identity on `ℚ⁸` holds on `𝕜⁸`.** -/
theorem lift_moment (k m : ℕ) (c : ℚ) (h : ∀ u : Fin 8 → ℚ, ∑ x ∈ e8Roots, (x ⬝ᵥ u) ^ k = c * (u ⬝ᵥ u) ^ m)
    {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜] (w : Fin 8 → 𝕜) :
    ∑ x ∈ e8Roots, (∑ i, (x i : 𝕜) * w i) ^ k = (c : 𝕜) * (∑ i, w i * w i) ^ m := by
  set P : MvPolynomial (Fin 8) ℚ :=
    ∑ x ∈ e8Roots, (∑ i, C (x i) * X i) ^ k - C c * (∑ i, X i * X i) ^ m with hP
  have h0 : P = 0 := by
    apply MvPolynomial.funext
    intro u
    simp only [hP, map_sub, map_sum, map_pow, map_mul, eval_C, eval_X, map_zero]
    have := h u
    simp only [dotProduct] at this
    rw [this, sub_self]
  have h1 := congrArg (MvPolynomial.aeval (R := ℚ) w) h0
  simp only [hP, map_sub, map_sum, map_pow, map_mul, aeval_C, aeval_X, map_zero, sub_eq_zero] at h1
  simpa [eq_ratCast] using h1

/-- **The design moments over `𝕜`**: `Σ(x·w)² = 60 w·w`, `Σ(x·w)⁴ = 36(w·w)²`, `Σ(x·w) = Σ(x·w)³ = 0`. -/
theorem moments_field {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜] (w : Fin 8 → 𝕜) :
    ∑ x ∈ e8Roots, (∑ i, (x i : 𝕜) * w i) ^ 2 = 60 * (∑ i, w i * w i) ∧
      ∑ x ∈ e8Roots, (∑ i, (x i : 𝕜) * w i) ^ 4 = 36 * (∑ i, w i * w i) ^ 2 ∧
      ∑ x ∈ e8Roots, (∑ i, (x i : 𝕜) * w i) ^ 1 = 0 ∧ ∑ x ∈ e8Roots, (∑ i, (x i : 𝕜) * w i) ^ 3 = 0 := by
  have d := RH.ThesisCh8.Sept.design_moments
  refine ⟨?_, ?_, ?_, ?_⟩
  · have := lift_moment 2 1 60 (fun u => by rw [(d u).1, pow_one]) w
    rw [this, pow_one]; push_cast; ring
  · have := lift_moment 4 2 36 (fun u => (d u).2.1) w
    rw [this]; push_cast; ring
  · have := lift_moment 1 0 0 (fun u => by rw [(d u).2.2.2.1]; simp) w
    rw [this]; simp
  · have := lift_moment 3 0 0 (fun u => by rw [(d u).2.2.2.2.1]; simp) w
    rw [this]; simp

/-! ## 2. Projections -/

/-- The root `x` in `𝕜⁸`. -/
def rt {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜] (x : Fin 8 → ℚ) : Fin 8 → 𝕜 := fun i => (x i : 𝕜)

theorem proj_dot {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜] (Q : Matrix (Fin 4) (Fin 8) 𝕜) (x : Fin 8 → ℚ) (u : Fin 4 → 𝕜) :
    (Q *ᵥ rt x) ⬝ᵥ u = ∑ i, (x i : 𝕜) * (Qᵀ *ᵥ u) i := by
  rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose]
  simp [dotProduct, rt, mul_comm]

theorem proj_norm {𝕜 : Type*} [Field 𝕜] (Q : Matrix (Fin 4) (Fin 8) 𝕜) (u : Fin 4 → 𝕜) :
    ∑ i, (Qᵀ *ᵥ u) i * (Qᵀ *ᵥ u) i = u ⬝ᵥ ((Q * Qᵀ) *ᵥ u) := by
  rw [← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose]
  rfl

/-- **The moments of every projection**: `Σ(y·u)² = 60 uᵀ(QQᵀ)u`, `Σ(y·u)⁴ = 36 (uᵀ(QQᵀ)u)²`. -/
theorem proj_moments {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜] (Q : Matrix (Fin 4) (Fin 8) 𝕜) (u : Fin 4 → 𝕜) :
    ∑ x ∈ e8Roots, ((Q *ᵥ rt x) ⬝ᵥ u) ^ 2 = 60 * (u ⬝ᵥ ((Q * Qᵀ) *ᵥ u)) ∧
      ∑ x ∈ e8Roots, ((Q *ᵥ rt x) ⬝ᵥ u) ^ 4 = 36 * (u ⬝ᵥ ((Q * Qᵀ) *ᵥ u)) ^ 2 := by
  obtain ⟨h2, h4, -, -⟩ := moments_field (Qᵀ *ᵥ u)
  simp only [proj_dot]
  rw [h2, h4, proj_norm]
  exact ⟨rfl, rfl⟩

/-- **A frame keeps the moments**: `QQᵀ = cI` gives `60c|u|²` and `36c²|u|⁴`. -/
theorem frame_moments {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜] (Q : Matrix (Fin 4) (Fin 8) 𝕜) (c : 𝕜) (hQ : Q * Qᵀ = c • 1)
    (u : Fin 4 → 𝕜) :
    ∑ x ∈ e8Roots, ((Q *ᵥ rt x) ⬝ᵥ u) ^ 2 = 60 * c * (u ⬝ᵥ u) ∧
      ∑ x ∈ e8Roots, ((Q *ᵥ rt x) ⬝ᵥ u) ^ 4 = 36 * c ^ 2 * (u ⬝ᵥ u) ^ 2 := by
  obtain ⟨h2, h4⟩ := proj_moments Q u
  rw [hQ, smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul] at h2 h4
  exact ⟨by rw [h2]; ring, by rw [h4]; ring⟩

open Real

/-- `S_∥ = [I | φI]`. -/
def Spar : Matrix (Fin 4) (Fin 8) ℝ :=
  !![1, 0, 0, 0, goldenRatio, 0, 0, 0; 0, 1, 0, 0, 0, goldenRatio, 0, 0; 0, 0, 1, 0, 0, 0, goldenRatio, 0;
    0, 0, 0, 1, 0, 0, 0, goldenRatio]

/-- **`S_∥S_∥ᵀ = (1 + φ²)I`, and `1 + φ² = (5 + √5)/2`.** -/
theorem spar_gram : Spar * Sparᵀ = (1 + goldenRatio ^ 2) • (1 : Matrix (Fin 4) (Fin 4) ℝ) ∧
    1 + goldenRatio ^ 2 = (5 + Real.sqrt 5) / 2 := by
  refine ⟨?_, by rw [goldenRatio_sq, goldenRatio]; ring⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Spar, Matrix.mul_apply, Fin.sum_univ_succ, goldenRatio] <;>
    linear_combination (1 / 4 : ℝ) * Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)

/-- **The tree's `R_∥` is a frame**: `R_∥R_∥ᵀ = (6 − 2φ)I` (`RH.ThesisCh4.FoldShells.rows_orthogonal`). -/
theorem rpar_gram :
    Matrix.of RH.ThesisCh4.FoldShells.Rpar * (Matrix.of RH.ThesisCh4.FoldShells.Rpar)ᵀ =
      (6 - 2 * goldenRatio) • (1 : Matrix (Fin 4) (Fin 4) ℝ) := by
  ext r s
  rw [Matrix.mul_apply]
  simp only [Matrix.of_apply, Matrix.transpose_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one,
    mul_zero]
  exact RH.ThesisCh4.FoldShells.rows_orthogonal r s

/-- **Both canonical maps, normalised, give the moments `60` and `36 = 3·12` in four dimensions.** -/
theorem spar_moments (u : Fin 4 → ℝ) :
    (∑ x ∈ e8Roots, ((Spar *ᵥ rt x) ⬝ᵥ u) ^ 2) / (1 + goldenRatio ^ 2) = 60 * (u ⬝ᵥ u) ∧
      (∑ x ∈ e8Roots, ((Spar *ᵥ rt x) ⬝ᵥ u) ^ 4) / (1 + goldenRatio ^ 2) ^ 2 = 3 * 12 * (u ⬝ᵥ u) ^ 2 ∧
      (∑ x ∈ e8Roots, ((Matrix.of RH.ThesisCh4.FoldShells.Rpar *ᵥ rt x) ⬝ᵥ u) ^ 2) / (6 - 2 * goldenRatio) =
        60 * (u ⬝ᵥ u) ∧
      (∑ x ∈ e8Roots, ((Matrix.of RH.ThesisCh4.FoldShells.Rpar *ᵥ rt x) ⬝ᵥ u) ^ 4) / (6 - 2 * goldenRatio) ^ 2 =
        3 * 12 * (u ⬝ᵥ u) ^ 2 := by
  have hc : 1 + goldenRatio ^ 2 ≠ 0 := by positivity
  have hd : 6 - 2 * goldenRatio ≠ 0 := by
    have := RH.ThesisCh4.FoldShells.six_sub_pos; linarith
  obtain ⟨a2, a4⟩ := frame_moments Spar _ spar_gram.1 u
  obtain ⟨b2, b4⟩ := frame_moments _ _ rpar_gram u
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [a2, show 60 * (1 + goldenRatio ^ 2) * (u ⬝ᵥ u) = (1 + goldenRatio ^ 2) * (60 * (u ⬝ᵥ u)) by ring,
      mul_div_cancel_left₀ _ hc]
  · rw [a4, show 36 * (1 + goldenRatio ^ 2) ^ 2 * (u ⬝ᵥ u) ^ 2 = (1 + goldenRatio ^ 2) ^ 2 * (3 * 12 * (u ⬝ᵥ u) ^ 2) by ring,
      mul_div_cancel_left₀ _ (pow_ne_zero 2 hc)]
  · rw [b2, show 60 * (6 - 2 * goldenRatio) * (u ⬝ᵥ u) = (6 - 2 * goldenRatio) * (60 * (u ⬝ᵥ u)) by ring,
      mul_div_cancel_left₀ _ hd]
  · rw [b4, show 36 * (6 - 2 * goldenRatio) ^ 2 * (u ⬝ᵥ u) ^ 2 = (6 - 2 * goldenRatio) ^ 2 * (3 * 12 * (u ⬝ᵥ u) ^ 2) by ring,
      mul_div_cancel_left₀ _ (pow_ne_zero 2 hd)]

/-- **The Wick rotation**: `z = W S_∥ x`, `W = diag(1, 1, 1, i)`: `Σ(z·u)² = 60c·uᵀηu`, `Σ(z·u)⁴ = 36c²(uᵀηu)²`. -/
theorem wick_moments (u : Fin 4 → ℂ) :
    let Q : Matrix (Fin 4) (Fin 8) ℂ := Matrix.diagonal ![1, 1, 1, Complex.I] * Spar.map (fun r : ℝ => (r : ℂ))
    let c : ℂ := 1 + (goldenRatio : ℂ) ^ 2
    let q : ℂ := u ⬝ᵥ (Matrix.diagonal ![1, 1, 1, -1] *ᵥ u)
    ∑ x ∈ e8Roots, ((Q *ᵥ rt x) ⬝ᵥ u) ^ 2 = 60 * c * q ∧ ∑ x ∈ e8Roots, ((Q *ᵥ rt x) ⬝ᵥ u) ^ 4 = 36 * c ^ 2 * q ^ 2 := by
  intro Q c q
  have hS : Spar.map (fun r : ℝ => (r : ℂ)) * (Spar.map (fun r : ℝ => (r : ℂ)))ᵀ = c • 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Spar, Matrix.mul_apply, Fin.sum_univ_succ, c] <;> ring
  have hQ : Q * Qᵀ = c • Matrix.diagonal ![1, 1, 1, -1] := by
    simp only [Q, Matrix.transpose_mul, Matrix.diagonal_transpose]
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (Spar.map _), hS, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul,
      Matrix.diagonal_mul_diagonal]
    congr 1; congr 1; funext i; fin_cases i <;> simp [Complex.I_mul_I]
  obtain ⟨h2, h4⟩ := proj_moments Q u
  rw [hQ, smul_mulVec, dotProduct_smul, smul_eq_mul] at h2 h4
  exact ⟨by rw [h2]; ring, by rw [h4]; ring⟩

/-! ## 3. The five radius classes -/

/-- `k = 2a·b + b·b` in doubled coordinates, `a = x₀…₃`, `b = x₄…₇`. -/
def kval (x : Fin 8 → ℤ) : ℤ :=
  2 * (x 0 * x 4 + x 1 * x 5 + x 2 * x 6 + x 3 * x 7) + (x 4 ^ 2 + x 5 ^ 2 + x 6 ^ 2 + x 7 ^ 2)

set_option maxHeartbeats 2000000 in
/-- **The populations**: `k = −4, 0, 4, 8, 12` on `24, 24, 144, 24, 24` roots. -/
theorem radius_classes :
    (RH.Thesis.PackingE8.e8RootsDbl.filter fun x => kval x = -4).card = 24 ∧
      (RH.Thesis.PackingE8.e8RootsDbl.filter fun x => kval x = 0).card = 24 ∧
      (RH.Thesis.PackingE8.e8RootsDbl.filter fun x => kval x = 4).card = 144 ∧
      (RH.Thesis.PackingE8.e8RootsDbl.filter fun x => kval x = 8).card = 24 ∧
      (RH.Thesis.PackingE8.e8RootsDbl.filter fun x => kval x = 12).card = 24 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- **The squared radius** `|S_∥(x/2)|² = (8 + φk)/4` for a doubled root (`Σx² = 8`). -/
theorem radius_norm (x : Fin 8 → ℤ) (hx : ∑ i, x i ^ 2 = 8) :
    (((x 0 : ℝ) + goldenRatio * x 4) / 2) ^ 2 + (((x 1 : ℝ) + goldenRatio * x 5) / 2) ^ 2 +
      (((x 2 : ℝ) + goldenRatio * x 6) / 2) ^ 2 + (((x 3 : ℝ) + goldenRatio * x 7) / 2) ^ 2 =
      (8 + goldenRatio * kval x) / 4 := by
  have h8 : ((∑ i, x i ^ 2 : ℤ) : ℝ) = 8 := by exact_mod_cast hx
  simp only [Fin.sum_univ_eight, Int.cast_add, Int.cast_pow] at h8
  simp only [kval, Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_ofNat]
  linear_combination (1 / 4 : ℝ) * h8 +
    ((x 4 : ℝ) ^ 2 + (x 5 : ℝ) ^ 2 + (x 6 : ℝ) ^ 2 + (x 7 : ℝ) ^ 2) / 4 * goldenRatio_sq

/-- **On the central class the normalised parallel and perpendicular norms are equal**: `(2 + φ)/(1 + φ²) = 1` and
`(2 + ψ)/(1 + ψ²) = 1`. -/
theorem central_equal : (2 + goldenRatio) / (1 + goldenRatio ^ 2) = 1 ∧ (2 + goldenConj) / (1 + goldenConj ^ 2) = 1 := by
  constructor
  · rw [goldenRatio_sq, show 1 + (goldenRatio + 1) = 2 + goldenRatio by ring, div_self (by positivity)]
  · have h := goldenConj_sq
    have hn : 2 + goldenConj ≠ 0 := by
      have := goldenConj_neg; have := neg_one_lt_goldenConj; linarith
    rw [h, show 1 + (goldenConj + 1) = 2 + goldenConj by ring, div_self hn]

/-! ## 4. The exponential stencil's remainder -/

/-- The normalised exponential response of the affine field `σ(x) = g·x`. -/
def resp (lam : ℝ) (g : Fin 8 → ℝ) (a : ℝ) : ℝ :=
  1 / (30 * a ^ 2 * lam) * ∑ x ∈ e8Roots, (1 - Real.exp (lam * a * ∑ i, (x i : ℝ) * g i))

/-- **`(E_a + λ|g|²)/a² → −λ³|g|⁴/20`**: the remainder `R_a = −a²λ³|g|⁴/20 + O(a³)` of the affine control. -/
theorem affine_remainder {lam : ℝ} (hl : lam ≠ 0) (g : Fin 8 → ℝ) :
    Filter.Tendsto (fun a => (resp lam g a + lam * ∑ i, g i * g i) / a ^ 2) (nhdsWithin 0 {0}ᶜ)
      (nhds (-(lam ^ 3 * (∑ i, g i * g i) ^ 2) / 20)) := by
  obtain ⟨G, hG⟩ : ∃ G : ℝ, G = ∑ i, g i * g i := ⟨_, rfl⟩
  rw [← hG]
  obtain ⟨t, ht⟩ : ∃ t : (Fin 8 → ℚ) → ℝ, ∀ x, t x = lam * ∑ i, (x i : ℝ) * g i := ⟨_, fun _ => rfl⟩
  have hw := moments_field (𝕜 := ℝ) (fun i => lam * g i)
  have et : ∀ x : Fin 8 → ℚ, (∑ i, (x i : ℝ) * (lam * g i)) = t x := fun x => by
    rw [ht, Finset.mul_sum]; congr 1; funext i; ring
  have eG : (∑ i, lam * g i * (lam * g i)) = lam ^ 2 * G := by
    rw [hG, Finset.mul_sum]; congr 1; funext i; ring
  simp only [et, eG] at hw
  obtain ⟨m2, m4, m1, m3⟩ := hw
  set B : ℝ := ∑ x ∈ e8Roots, |t x| ^ 5 with hB
  clear_value B
  set M : ℝ := ∑ x ∈ e8Roots, |t x| + 1 with hM
  clear_value M
  have hM0 : 0 ≤ ∑ x ∈ e8Roots, |t x| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hMp : 0 < M := by rw [hM]; linarith
  have tle : ∀ x ∈ e8Roots, |t x| ≤ M := fun x hx => by
    have := Finset.single_le_sum (f := fun x => |t x|) (fun _ _ => abs_nonneg _) hx
    rw [hM]; linarith
  have hB0 : 0 ≤ B := by rw [hB]; exact Finset.sum_nonneg fun _ _ => pow_nonneg (abs_nonneg _) 5
  set L : ℝ := -(lam ^ 3 * G ^ 2) / 20 with hL
  clear_value L
  have key : ∀ a : ℝ, a ≠ 0 → |a| ≤ 1 / M →
      |(resp lam g a + lam * G) / a ^ 2 - L| ≤ B / (30 * |lam|) * |a| := by
    intro a ha hsm
    have hsmall : ∀ x ∈ e8Roots, |a * t x| ≤ 1 := fun x hx => by
      rw [abs_mul]
      calc |a| * |t x| ≤ (1 / M) * M := mul_le_mul hsm (tle x hx) (abs_nonneg _) (one_div_pos.mpr hMp).le
        _ = 1 := one_div_mul_cancel hMp.ne'
    obtain ⟨R, hR⟩ : ∃ R : (Fin 8 → ℚ) → ℝ, ∀ x, R x = Real.exp (a * t x) -
        ∑ m ∈ Finset.range 5, (a * t x) ^ m / m.factorial := ⟨_, fun _ => rfl⟩
    have hRb : ∀ x ∈ e8Roots, |R x| ≤ |a * t x| ^ 5 := fun x hx => by
      rw [hR]
      refine (Real.exp_bound (hsmall x hx) (n := 5) (by norm_num)).trans ?_
      have h1 : ((Nat.succ 5 : ℕ) : ℝ) / ((Nat.factorial 5 : ℕ) * (5 : ℕ)) ≤ 1 := by
        norm_num [Nat.factorial]
      calc |a * t x| ^ 5 * (((Nat.succ 5 : ℕ) : ℝ) / ((Nat.factorial 5 : ℕ) * (5 : ℕ))) ≤ |a * t x| ^ 5 * 1 :=
            mul_le_mul_of_nonneg_left h1 (pow_nonneg (abs_nonneg _) 5)
        _ = _ := mul_one _
    have e3 : ∀ x : Fin 8 → ℚ, 1 - Real.exp (lam * a * ∑ i, (x i : ℝ) * g i) =
        -(a * t x ^ 1) - a ^ 2 / 2 * t x ^ 2 - a ^ 3 / 6 * t x ^ 3 - a ^ 4 / 24 * t x ^ 4 - R x := fun x => by
      have e1 : lam * a * ∑ i, (x i : ℝ) * g i = a * t x := by rw [ht]; ring
      rw [e1, hR]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
      push_cast; ring
    have hsum : ∑ x ∈ e8Roots, (1 - Real.exp (lam * a * ∑ i, (x i : ℝ) * g i)) =
        -(a ^ 2 / 2 * (60 * (lam ^ 2 * G))) - a ^ 4 / 24 * (36 * (lam ^ 2 * G) ^ 2) - ∑ x ∈ e8Roots, R x := by
      rw [Finset.sum_congr rfl (fun x _ => e3 x)]
      simp only [Finset.sum_sub_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum, m1, m2, m3, m4]
      ring
    have hres : (resp lam g a + lam * G) / a ^ 2 - L = -(∑ x ∈ e8Roots, R x) / (30 * a ^ 4 * lam) := by
      rw [resp, hsum, hL]
      field_simp
      ring
    rw [hres, abs_div, abs_neg]
    have hRs : |∑ x ∈ e8Roots, R x| ≤ |a| ^ 5 * B := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      rw [hB, Finset.mul_sum]
      refine Finset.sum_le_sum fun x hx => (hRb x hx).trans (le_of_eq ?_)
      rw [abs_mul, mul_pow]
    have hd : |30 * a ^ 4 * lam| = 30 * |a| ^ 4 * |lam| := by
      rw [abs_mul, abs_mul, abs_pow]; norm_num
    have ha0 : 0 < |a| := abs_pos.mpr ha
    have hl0 : 0 < |lam| := abs_pos.mpr hl
    rw [hd, div_le_iff₀ (mul_pos (mul_pos (by norm_num) (pow_pos ha0 4)) hl0)]
    calc |∑ x ∈ e8Roots, R x| ≤ |a| ^ 5 * B := hRs
      _ = B / (30 * |lam|) * |a| * (30 * |a| ^ 4 * |lam|) := by
        field_simp
  have hlim : Filter.Tendsto (fun a : ℝ => B / (30 * |lam|) * |a|) (nhdsWithin 0 {0}ᶜ) (nhds 0) := by
    have : Filter.Tendsto (fun a : ℝ => B / (30 * |lam|) * |a|) (nhds 0) (nhds (B / (30 * |lam|) * |0|)) :=
      (continuous_const.mul continuous_abs).tendsto 0
    rw [abs_zero, mul_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  rw [← tendsto_sub_nhds_zero_iff]
  refine squeeze_zero_norm' ?_ hlim
  have hev : ∀ᶠ a in nhdsWithin (0 : ℝ) {0}ᶜ, a ≠ 0 ∧ |a| ≤ 1 / M := by
    refine Filter.Eventually.and (eventually_mem_nhdsWithin.mono fun x hx => hx) ?_
    have : ∀ᶠ a in nhds (0 : ℝ), |a| ≤ 1 / M := by
      have h := (continuous_abs.tendsto (0 : ℝ))
      rw [abs_zero] at h
      exact h.eventually (ge_mem_nhds (one_div_pos.mpr hMp))
    exact nhdsWithin_le_nhds this
  filter_upwards [hev] with a ha
  rw [Real.norm_eq_abs]
  exact key a ha.1 ha.2

end RH.ThesisCh12.Moments
