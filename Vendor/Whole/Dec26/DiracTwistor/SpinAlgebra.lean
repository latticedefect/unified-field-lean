import Vendor.Whole.Dec26.DiracTwistor.AngularOne

/-!
# The algebra of the electron's angular equation

Tom, 2026-12-26: "work on how the values change with the spin".

Write `D` for the angular operator without spin (`Pair k u v g₁ g₂` says `D (u, v) = (g₁, g₂)`), `A` for the matrix of the rest mass, `cos θ (u, −v)`, and `Y` for the matrix of the energy, `sin θ (iv, −iu)`. The equation with
spin is `D S = ℓ S + aω Y S + aμ A S`.

* **`Pair.cos`**, **`Pair.sin`**: `D A + A D = Y` and `D Y + Y D = A + 2k`: the two matrices and the angular momentum `k` go round among themselves.
* `opA_opY`, `opA_sq`: `A Y + Y A = 0`, `A² + Y² = 1`.
* **`virial`**: so the means `X = ⟨A⟩`, `Z = ⟨A²⟩`, `Y = ⟨Y⟩` in any solution satisfy `2ℓX + 2aμ Z = Y` and `2ℓY + 2aω (1 − Z) = X + 2k`.
* **`line_law`**: for `aω = aμ = b` the equation is solved by a square: `(ℓ − ½)² + 2kb − b²` is one of the numbers `(ν − ½)²`, `ν = ±(n + |k| + ½)`, for every `b`, large or small. `line_law'`: for `aμ = −aω = −b`,
  `(ℓ + ½)² + 2kb − b²` is one of the `(ν + ½)²`.

**What it teaches.** On the line `aω = aμ` the disturbance `J = A + Y` has the square `1` and `(D − ½) J + J (D − ½) = 2k` is a number. So `(D − ½ − bJ)² = (D − ½)² − 2kb + b²`: the square of the disturbed operator is the
square of the undisturbed one and a number. There the electron at rest at infinity, `ω = ±μ`, feels the whole spin of the hole as a shift of a square.

**Triviality check.** `line_law` needs no smallness and no choice: any bounded solution has its value on the list. That the list comes from the values without spin is `constant_exact`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.DiracTwistor

open Set MeasureTheory Filter Topology Polynomial
open scoped InnerProductSpace ComplexConjugate

variable {k : ℝ} {u v g₁ g₂ u' v' g₁' g₂' : ℝ → ℂ}

/-! ## The operator on pairs -/

theorem Pair.add (h : Pair k u v g₁ g₂) (h' : Pair k u' v' g₁' g₂') : Pair k (fun θ => u θ + u' θ) (fun θ => v θ + v' θ) (fun θ => g₁ θ + g₁' θ) (fun θ => g₂ θ + g₂' θ) where
  du θ hθ := ((h.du θ hθ).fun_add (h'.du θ hθ)).congr_deriv (by ring)
  dv θ hθ := ((h.dv θ hθ).fun_add (h'.dv θ hθ)).congr_deriv (by ring)
  c₁ := h.c₁.add h'.c₁
  c₂ := h.c₂.add h'.c₂
  bdd := by
    obtain ⟨B, hB⟩ := h.bdd
    obtain ⟨B', hB'⟩ := h'.bdd
    refine ⟨B + B', fun θ hθ => ?_⟩
    obtain ⟨b1, b2, b3, b4⟩ := hB θ hθ
    obtain ⟨c1, c2, c3, c4⟩ := hB' θ hθ
    exact ⟨(norm_add_le _ _).trans (add_le_add b1 c1), (norm_add_le _ _).trans (add_le_add b2 c2), (norm_add_le _ _).trans (add_le_add b3 c3), (norm_add_le _ _).trans (add_le_add b4 c4)⟩

theorem Pair.smul (h : Pair k u v g₁ g₂) (z : ℂ) : Pair k (fun θ => z * u θ) (fun θ => z * v θ) (fun θ => z * g₁ θ) (fun θ => z * g₂ θ) where
  du θ hθ := ((h.du θ hθ).const_mul z).congr_deriv (by ring)
  dv θ hθ := ((h.dv θ hθ).const_mul z).congr_deriv (by ring)
  c₁ := continuousOn_const.mul h.c₁
  c₂ := continuousOn_const.mul h.c₂
  bdd := by
    obtain ⟨B, hB⟩ := h.bdd
    refine ⟨‖z‖ * B, fun θ hθ => ?_⟩
    obtain ⟨b1, b2, b3, b4⟩ := hB θ hθ
    simp only [norm_mul]
    exact ⟨mul_le_mul_of_nonneg_left b1 (norm_nonneg _), mul_le_mul_of_nonneg_left b2 (norm_nonneg _), mul_le_mul_of_nonneg_left b3 (norm_nonneg _), mul_le_mul_of_nonneg_left b4 (norm_nonneg _)⟩

theorem cC_deriv (θ : ℝ) : HasDerivAt (fun x : ℝ => ((Real.cos x : ℝ) : ℂ)) (-((Real.sin θ : ℝ) : ℂ)) θ := (Real.hasDerivAt_cos θ).ofReal_comp.congr_deriv (by push_cast; ring)
theorem sC_deriv (θ : ℝ) : HasDerivAt (fun x : ℝ => ((Real.sin x : ℝ) : ℂ)) ((Real.cos θ : ℝ) : ℂ) θ := (Real.hasDerivAt_sin θ).ofReal_comp

theorem cos_norm_le (θ : ℝ) (z : ℂ) : ‖((Real.cos θ : ℝ) : ℂ) * z‖ ≤ ‖z‖ := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]; exact mul_le_of_le_one_left (norm_nonneg _) (Real.abs_cos_le_one θ)
theorem sin_norm_le (θ : ℝ) (z : ℂ) : ‖Complex.I * ((Real.sin θ : ℝ) : ℂ) * z‖ ≤ ‖z‖ := by
  rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]; exact mul_le_of_le_one_left (norm_nonneg _) (Real.abs_sin_le_one θ)

/-- **`D A = −A D + Y`.** -/
theorem Pair.cos (h : Pair k u v g₁ g₂) : Pair k (fun θ => ((Real.cos θ : ℝ) : ℂ) * u θ) (fun θ => -(((Real.cos θ : ℝ) : ℂ) * v θ))
    (fun θ => -(((Real.cos θ : ℝ) : ℂ) * g₁ θ) + Complex.I * ((Real.sin θ : ℝ) : ℂ) * v θ) (fun θ => ((Real.cos θ : ℝ) : ℂ) * g₂ θ - Complex.I * ((Real.sin θ : ℝ) : ℂ) * u θ) where
  du θ hθ := by
    refine ((cC_deriv θ).fun_mul (h.du θ hθ)).congr_deriv ?_
    linear_combination (-((Real.sin θ : ℝ) : ℂ) * u θ) * Complex.I_mul_I
  dv θ hθ := by
    refine ((cC_deriv θ).fun_mul (h.dv θ hθ)).fun_neg.congr_deriv ?_
    linear_combination (((Real.sin θ : ℝ) : ℂ) * v θ) * Complex.I_mul_I
  c₁ := ((Complex.continuous_ofReal.comp Real.continuous_cos).continuousOn.mul h.c₁).neg.add ((continuous_const.mul (Complex.continuous_ofReal.comp Real.continuous_sin)).continuousOn.mul h.cv)
  c₂ := ((Complex.continuous_ofReal.comp Real.continuous_cos).continuousOn.mul h.c₂).sub ((continuous_const.mul (Complex.continuous_ofReal.comp Real.continuous_sin)).continuousOn.mul h.cu)
  bdd := by
    obtain ⟨B, hB⟩ := h.bdd
    refine ⟨2 * B, fun θ hθ => ?_⟩
    obtain ⟨b1, b2, b3, b4⟩ := hB θ hθ
    have hB0 := (norm_nonneg _).trans b1
    refine ⟨(cos_norm_le θ _).trans (by linarith), by rw [norm_neg]; exact (cos_norm_le θ _).trans (by linarith), ?_, ?_⟩
    · refine (norm_add_le _ _).trans ?_
      rw [norm_neg]
      linarith [cos_norm_le θ (g₁ θ), sin_norm_le θ (v θ)]
    · refine (norm_sub_le _ _).trans ?_
      linarith [cos_norm_le θ (g₂ θ), sin_norm_le θ (u θ)]

/-- **`D Y = −Y D + A + 2k`.** -/
theorem Pair.sin (h : Pair k u v g₁ g₂) : Pair k (fun θ => Complex.I * ((Real.sin θ : ℝ) : ℂ) * v θ) (fun θ => -(Complex.I * ((Real.sin θ : ℝ) : ℂ) * u θ))
    (fun θ => -(Complex.I * ((Real.sin θ : ℝ) : ℂ) * g₂ θ) + ((Real.cos θ : ℝ) : ℂ) * u θ + 2 * k * u θ) (fun θ => Complex.I * ((Real.sin θ : ℝ) : ℂ) * g₁ θ - ((Real.cos θ : ℝ) : ℂ) * v θ + 2 * k * v θ) where
  du θ hθ := by
    have hs : ((Real.sin θ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sin_pos_of_mem_Ioo hθ).ne'
    refine (((sC_deriv θ).const_mul Complex.I).fun_mul (h.dv θ hθ)).congr_deriv ?_
    push_cast at hs ⊢
    field_simp
    ring
  dv θ hθ := by
    have hs : ((Real.sin θ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sin_pos_of_mem_Ioo hθ).ne'
    refine (((sC_deriv θ).const_mul Complex.I).fun_mul (h.du θ hθ)).fun_neg.congr_deriv ?_
    push_cast at hs ⊢
    field_simp
    ring
  c₁ := (((continuous_const.mul (Complex.continuous_ofReal.comp Real.continuous_sin)).continuousOn.mul h.c₂).neg.add ((Complex.continuous_ofReal.comp Real.continuous_cos).continuousOn.mul h.cu)).add (continuousOn_const.mul h.cu)
  c₂ := (((continuous_const.mul (Complex.continuous_ofReal.comp Real.continuous_sin)).continuousOn.mul h.c₁).sub ((Complex.continuous_ofReal.comp Real.continuous_cos).continuousOn.mul h.cv)).add (continuousOn_const.mul h.cv)
  bdd := by
    obtain ⟨B, hB⟩ := h.bdd
    refine ⟨2 * B + ‖(2 * k : ℂ)‖ * B, fun θ hθ => ?_⟩
    obtain ⟨b1, b2, b3, b4⟩ := hB θ hθ
    have hB0 := (norm_nonneg _).trans b1
    have hk0 : 0 ≤ ‖(2 * k : ℂ)‖ * B := by positivity
    refine ⟨(sin_norm_le θ _).trans (by linarith), by rw [norm_neg]; exact (sin_norm_le θ _).trans (by linarith), ?_, ?_⟩
    · refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans ?_) ?_)
      · rw [norm_neg]; linarith [cos_norm_le θ (u θ), sin_norm_le θ (g₂ θ)]
      · rw [norm_mul]; exact mul_le_mul_of_nonneg_left b1 (norm_nonneg _)
    · refine (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans ?_) ?_)
      · linarith [cos_norm_le θ (v θ), sin_norm_le θ (g₁ θ)]
      · rw [norm_mul]; exact mul_le_mul_of_nonneg_left b2 (norm_nonneg _)

/-! ## The same as bounded operators -/

/-- The matrix of the energy, `sin θ (iv, −iu)`. -/
abbrev opY : Lp Two 2 angν →L[ℂ] Lp Two 2 angν := spinOp 1 1 0
/-- The matrix of the rest mass, `cos θ (u, −v)`. -/
abbrev opA : Lp Two 2 angν →L[ℂ] Lp Two 2 angν := spinOp 1 0 1

theorem spinOp_split (a w μ : ℝ) (h : Lp Two 2 angν) : spinOp a w μ h = ((a * w : ℝ) : ℂ) • opY h + ((a * μ : ℝ) : ℂ) • opA h := by
  refine Lp.ext ?_
  filter_upwards [spinOp_ae a w μ h, spinOp_ae 1 1 0 h, spinOp_ae 1 0 1 h, Lp.coeFn_add (((a * w : ℝ) : ℂ) • opY h) (((a * μ : ℝ) : ℂ) • opA h), Lp.coeFn_smul ((a * w : ℝ) : ℂ) (opY h), Lp.coeFn_smul ((a * μ : ℝ) : ℂ) (opA h)] with t e1 e2 e3 e4 e5 e6
  rw [e1, e4, Pi.add_apply, e5, e6, Pi.smul_apply, Pi.smul_apply, e2, e3]
  ext i; fin_cases i <;> simp [spinMat] <;> ring

theorem opA_opY (h : Lp Two 2 angν) : opA (opY h) + opY (opA h) = 0 := by
  refine Lp.ext ?_
  filter_upwards [spinOp_ae 1 0 1 (opY h), spinOp_ae 1 1 0 (opA h), spinOp_ae 1 1 0 h, spinOp_ae 1 0 1 h, Lp.coeFn_add (opA (opY h)) (opY (opA h)), Lp.coeFn_zero Two 2 angν] with t e1 e2 e3 e4 e5 e6
  rw [e5, e6, Pi.add_apply, e1, e2, e3, e4]
  ext i; fin_cases i <;> simp [spinMat] <;> ring

theorem opA_sq (h : Lp Two 2 angν) : opA (opA h) + opY (opY h) = h := by
  refine Lp.ext ?_
  filter_upwards [spinOp_ae 1 0 1 (opA h), spinOp_ae 1 1 0 (opY h), spinOp_ae 1 1 0 h, spinOp_ae 1 0 1 h, Lp.coeFn_add (opA (opA h)) (opY (opY h))] with t e1 e2 e3 e4 e5
  rw [e5, Pi.add_apply, e1, e2, e3, e4]
  have hc : Complex.cos t ^ 2 = 1 - Complex.sin t ^ 2 := by rw [← Complex.sin_sq_add_cos_sq (t : ℂ)]; ring
  ext i; fin_cases i
  · simp [spinMat]
    linear_combination (h t 0) * hc - ((Complex.sin t) ^ 2 * (h t 0)) * Complex.I_mul_I
  · simp [spinMat]
    linear_combination (h t 1) * hc - ((Complex.sin t) ^ 2 * (h t 1)) * Complex.I_mul_I

theorem Pair.cos_left (h : Pair k u v g₁ g₂) : h.cos.memL.toLp = opA h.memL.toLp := by
  refine Lp.ext ?_
  filter_upwards [h.cos.memL.coeFn_toLp, spinOp_ae 1 0 1 (h.memL.toLp (vec u v)), h.memL.coeFn_toLp] with t e1 e2 e3
  rw [e1, e2, e3]
  ext i; fin_cases i <;> simp [vec, spinMat] <;> ring

theorem Pair.cos_right (h : Pair k u v g₁ g₂) : h.cos.memR.toLp = -opA h.memR.toLp + opY h.memL.toLp := by
  refine Lp.ext ?_
  filter_upwards [h.cos.memR.coeFn_toLp, spinOp_ae 1 0 1 (h.memR.toLp (vec g₁ g₂)), spinOp_ae 1 1 0 (h.memL.toLp (vec u v)), h.memL.coeFn_toLp, h.memR.coeFn_toLp,
    Lp.coeFn_add (-opA (h.memR.toLp (vec g₁ g₂))) (opY (h.memL.toLp (vec u v))), Lp.coeFn_neg (opA (h.memR.toLp (vec g₁ g₂)))] with t e1 e2 e3 e4 e5 e6 e7
  rw [e1, e6, Pi.add_apply, e7, Pi.neg_apply, e2, e3, e4, e5]
  ext i; fin_cases i <;> simp [vec, spinMat] <;> ring

theorem Pair.sin_left (h : Pair k u v g₁ g₂) : h.sin.memL.toLp = opY h.memL.toLp := by
  refine Lp.ext ?_
  filter_upwards [h.sin.memL.coeFn_toLp, spinOp_ae 1 1 0 (h.memL.toLp (vec u v)), h.memL.coeFn_toLp] with t e1 e2 e3
  rw [e1, e2, e3]
  ext i; fin_cases i <;> simp [vec, spinMat] <;> ring

theorem Pair.sin_right (h : Pair k u v g₁ g₂) : h.sin.memR.toLp = -opY h.memR.toLp + opA h.memL.toLp + (2 * k : ℂ) • h.memL.toLp := by
  refine Lp.ext ?_
  filter_upwards [h.sin.memR.coeFn_toLp, spinOp_ae 1 1 0 (h.memR.toLp (vec g₁ g₂)), spinOp_ae 1 0 1 (h.memL.toLp (vec u v)), h.memL.coeFn_toLp, h.memR.coeFn_toLp,
    Lp.coeFn_add (-opY (h.memR.toLp (vec g₁ g₂)) + opA (h.memL.toLp (vec u v))) ((2 * k : ℂ) • h.memL.toLp (vec u v)), Lp.coeFn_add (-opY (h.memR.toLp (vec g₁ g₂))) (opA (h.memL.toLp (vec u v))),
    Lp.coeFn_neg (opY (h.memR.toLp (vec g₁ g₂))), Lp.coeFn_smul (2 * k : ℂ) (h.memL.toLp (vec u v))] with t e1 e2 e3 e4 e5 e6 e7 e8 e9
  rw [e1, e6, Pi.add_apply, e7, Pi.add_apply, e8, Pi.neg_apply, e9, Pi.smul_apply, e2, e3, e4, e5]
  ext i; fin_cases i <;> simp [vec, spinMat] <;> ring

/-- **The means in a solution.** `X = ⟨S, A S⟩`, `Y = ⟨S, Y S⟩`, `Z = ⟨S, A² S⟩`: `2ℓX + 2aμ Z = Y` and `2ℓY + 2aω (⟨S,S⟩ − Z) = X + 2k ⟨S,S⟩`. -/
theorem virial {a w μ : ℝ} {l : ℂ} {Sm Sp : ℝ → ℂ} (h : AngSol a w k μ l Sm Sp) :
    2 * l * ⟪h.pair.memL.toLp, opA h.pair.memL.toLp⟫_ℂ + 2 * ((a * μ : ℝ) : ℂ) * ⟪h.pair.memL.toLp, opA (opA h.pair.memL.toLp)⟫_ℂ = ⟪h.pair.memL.toLp, opY h.pair.memL.toLp⟫_ℂ ∧
    2 * l * ⟪h.pair.memL.toLp, opY h.pair.memL.toLp⟫_ℂ + 2 * ((a * w : ℝ) : ℂ) * (⟪h.pair.memL.toLp, h.pair.memL.toLp⟫_ℂ - ⟪h.pair.memL.toLp, opA (opA h.pair.memL.toLp)⟫_ℂ) =
      ⟪h.pair.memL.toLp, opA h.pair.memL.toLp⟫_ℂ + 2 * k * ⟪h.pair.memL.toLp, h.pair.memL.toLp⟫_ℂ := by
  have hl : (starRingEnd ℂ) l = l := Complex.conj_eq_iff_im.2 (constant_real h)
  have g1 := green_inner h.pair h.pair.cos
  have g2 := green_inner h.pair h.pair.sin
  rw [h.pair.cos_left, h.pair.cos_right, h.right, spinOp_split] at g1
  rw [h.pair.sin_left, h.pair.sin_right, h.right, spinOp_split] at g2
  set S := h.pair.memL.toLp
  have sA : ∀ x y : Lp Two 2 angν, ⟪opA x, y⟫_ℂ = ⟪x, opA y⟫_ℂ := spinOp_symm 1 0 1
  have sY : ∀ x y : Lp Two 2 angν, ⟪opY x, y⟫_ℂ = ⟪x, opY y⟫_ℂ := spinOp_symm 1 1 0
  have c1 : ⟪S, opA (opY S)⟫_ℂ + ⟪S, opY (opA S)⟫_ℂ = 0 := by rw [← inner_add_right, opA_opY, inner_zero_right]
  have c2 : ⟪S, opA (opA S)⟫_ℂ + ⟪S, opY (opY S)⟫_ℂ = ⟪S, S⟫_ℂ := by rw [← inner_add_right, opA_sq]
  simp only [map_add, map_smul, inner_add_left, inner_add_right, inner_neg_right, inner_smul_left, inner_smul_right, Complex.conj_ofReal, hl, sA, sY] at g1 g2
  constructor
  · linear_combination g1 - ((a * w : ℝ) : ℂ) * c1
  · linear_combination g2 - ((a * μ : ℝ) : ℂ) * c1 - 2 * ((a * w : ℝ) : ℂ) * c2

/-! ## The line `aω = aμ` -/

/-- A pair with a value of `D` is a solution without spin. -/
theorem Pair.toSol {r : ℂ} (w μ : ℂ) (h : Pair k u v (fun θ => r * u θ) (fun θ => r * v θ)) (hne : ∃ θ ∈ Ioo 0 Real.pi, u θ ≠ 0 ∨ v θ ≠ 0) : AngSol 0 w k μ r u v where
  diffm θ hθ := (h.du θ hθ).differentiableAt
  diffp θ hθ := (h.dv θ hθ).differentiableAt
  eqm θ hθ := by rw [angM, (h.dv θ hθ).deriv]; push_cast; ring
  eqp θ hθ := by rw [angP, (h.du θ hθ).deriv]; push_cast; ring
  bdd := by obtain ⟨B, hB⟩ := h.bdd; exact ⟨B, fun θ hθ => ⟨(hB θ hθ).1, (hB θ hθ).2.1⟩⟩
  ne := hne

theorem Pair.congr (h : Pair k u v g₁ g₂) (h1 : ∀ θ ∈ Ioo 0 Real.pi, g₁ θ = g₁' θ) (h2 : ∀ θ ∈ Ioo 0 Real.pi, g₂ θ = g₂' θ) : Pair k u v g₁' g₂' where
  du θ hθ := by rw [← h2 θ hθ]; exact h.du θ hθ
  dv θ hθ := by rw [← h1 θ hθ]; exact h.dv θ hθ
  c₁ := h.c₁.congr fun θ hθ => (h1 θ hθ).symm
  c₂ := h.c₂.congr fun θ hθ => (h2 θ hθ).symm
  bdd := by obtain ⟨B, hB⟩ := h.bdd; exact ⟨B, fun θ hθ => by rw [← h1 θ hθ, ← h2 θ hθ]; exact hB θ hθ⟩

/-- **On the line `aω = aμ = b` the values are exact**: `(ℓ − ½)² + 2kb − b² = (ν − ½)²` with `ν` one of the values without spin. No smallness is needed. -/
theorem line_law {a w μ b : ℝ} {l : ℂ} {Sm Sp : ℝ → ℂ} (m : ℕ) (hk : |k| = m + 1 / 2) (h : AngSol a w k μ l Sm Sp) (h1 : a * w = b) (h2 : a * μ = b) :
    ∃ n : ℕ, ∃ σ : ℝ, σ ^ 2 = 1 ∧ (l - 1 / 2) ^ 2 + 2 * k * b - b ^ 2 = (((σ * (n + |k| + 1 / 2) - 1 / 2) ^ 2 : ℝ) : ℂ) := by
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq ((l - 1 / 2) ^ 2 + 2 * k * b - b ^ 2 : ℂ) (n := 2) (by norm_num)
  -- `D S` as a pair, and `D D S`
  have p := h.pair
  have pg := ((p.smul l).add (p.cos.smul b)).add (p.sin.smul b)
  have h1c : ((a * w : ℝ) : ℂ) = b := by rw [h1]
  have h2c : ((μ * a : ℝ) : ℂ) = b := by rw [mul_comm, h2]
  have g1 : ∀ θ, l * Sm θ + spin₁ a w μ Sm Sp θ = l * Sm θ + b * (((Real.cos θ : ℝ) : ℂ) * Sm θ) + b * (Complex.I * ((Real.sin θ : ℝ) : ℂ) * Sp θ) := fun θ => by
    rw [spin₁, Complex.ofReal_mul (μ * a), Complex.ofReal_mul (a * w), h1c, h2c]; ring
  have g2 : ∀ θ, l * Sp θ + spin₂ a w μ Sm Sp θ = l * Sp θ + b * -(((Real.cos θ : ℝ) : ℂ) * Sp θ) + b * -(Complex.I * ((Real.sin θ : ℝ) : ℂ) * Sm θ) := fun θ => by
    rw [spin₂, Complex.ofReal_mul (μ * a), Complex.ofReal_mul (a * w), h1c, h2c]; ring
  have trig : ∀ θ : ℝ, ((Real.cos θ : ℝ) : ℂ) ^ 2 = 1 - ((Real.sin θ : ℝ) : ℂ) ^ 2 := fun θ => by exact_mod_cast congrArg Complex.ofReal (Real.cos_sq' θ)
  -- the vector `D S + (r − ½) S` has the value `½ + r`
  have pr := pg.add (p.smul (r - 1 / 2))
  have pr' := pr.congr (g₁' := fun θ => (1 / 2 + r) * (l * Sm θ + b * (((Real.cos θ : ℝ) : ℂ) * Sm θ) + b * (Complex.I * ((Real.sin θ : ℝ) : ℂ) * Sp θ) + (r - 1 / 2) * Sm θ))
    (g₂' := fun θ => (1 / 2 + r) * (l * Sp θ + b * -(((Real.cos θ : ℝ) : ℂ) * Sp θ) + b * -(Complex.I * ((Real.sin θ : ℝ) : ℂ) * Sm θ) + (r - 1 / 2) * Sp θ)) (fun θ _ => by
      simp only [g1, g2]
      linear_combination (-(Sm θ)) * hr - (b ^ 2 * Sm θ) * trig θ + (b ^ 2 * ((Real.sin θ : ℝ) : ℂ) ^ 2 * Sm θ) * Complex.I_sq) (fun θ _ => by
      simp only [g1, g2]
      linear_combination (-(Sp θ)) * hr - (b ^ 2 * Sp θ) * trig θ + (b ^ 2 * ((Real.sin θ : ℝ) : ℂ) ^ 2 * Sp θ) * Complex.I_sq)
  by_cases hz : ∃ θ ∈ Ioo 0 Real.pi, (l * Sm θ + b * (((Real.cos θ : ℝ) : ℂ) * Sm θ) + b * (Complex.I * ((Real.sin θ : ℝ) : ℂ) * Sp θ) + (r - 1 / 2) * Sm θ) ≠ 0 ∨
      (l * Sp θ + b * -(((Real.cos θ : ℝ) : ℂ) * Sp θ) + b * -(Complex.I * ((Real.sin θ : ℝ) : ℂ) * Sm θ) + (r - 1 / 2) * Sp θ) ≠ 0
  · obtain ⟨n, σ, hσ, hl⟩ := constant_exact (w := 0) (μ := 0) m hk (pr'.toSol ((0 : ℝ) : ℂ) ((0 : ℝ) : ℂ) hz)
    refine ⟨n, σ, hσ, ?_⟩
    rw [← hr, show r = ((σ * (n + |k| + 1 / 2) : ℝ) : ℂ) - 1 / 2 by rw [← hl]; ring]
    push_cast; ring
  · -- then `S` itself has the value `½ − r`
    push Not at hz
    have p0 : Pair k Sm Sp (fun θ => (1 / 2 - r) * Sm θ) (fun θ => (1 / 2 - r) * Sp θ) := p.congr (fun θ hθ => by rw [g1]; linear_combination (hz θ hθ).1) (fun θ hθ => by rw [g2]; linear_combination (hz θ hθ).2)
    obtain ⟨n, σ, hσ, hl⟩ := constant_exact (w := 0) (μ := 0) m hk (p0.toSol ((0 : ℝ) : ℂ) ((0 : ℝ) : ℂ) h.ne)
    refine ⟨n, σ, hσ, ?_⟩
    rw [← hr, show r = 1 / 2 - ((σ * (n + |k| + 1 / 2) : ℝ) : ℂ) by rw [← hl]; ring]
    push_cast; ring

/-- Changing the sign of the rest mass changes the sign of the value. -/
theorem AngSol.flip {a w μ : ℝ} {l : ℂ} {Sm Sp : ℝ → ℂ} (h : AngSol a w k μ l Sm Sp) : AngSol a w k ((-μ : ℝ) : ℂ) (-l) Sm (fun θ => -Sp θ) where
  diffm := h.diffm
  diffp θ hθ := (h.diffp θ hθ).fun_neg
  eqm θ hθ := by
    have e := h.eqm θ hθ
    rw [angM] at e ⊢
    rw [(h.diffp θ hθ).hasDerivAt.fun_neg.deriv]
    push_cast at e ⊢
    linear_combination -e
  eqp θ hθ := by
    have e := h.eqp θ hθ
    push_cast at e ⊢
    linear_combination e
  bdd := by obtain ⟨B, hB⟩ := h.bdd; exact ⟨B, fun θ hθ => ⟨(hB θ hθ).1, by rw [norm_neg]; exact (hB θ hθ).2⟩⟩
  ne := by
    obtain ⟨θ, hθ, hne⟩ := h.ne
    exact ⟨θ, hθ, hne.imp id fun h => neg_ne_zero.2 h⟩

/-- **And on the line `aω = −aμ = b`**: `(ℓ + ½)² + 2kb − b² = (ν + ½)²`. -/
theorem line_law' {a w μ b : ℝ} {l : ℂ} {Sm Sp : ℝ → ℂ} (m : ℕ) (hk : |k| = m + 1 / 2) (h : AngSol a w k μ l Sm Sp) (h1 : a * w = b) (h2 : a * μ = -b) :
    ∃ n : ℕ, ∃ σ : ℝ, σ ^ 2 = 1 ∧ (l + 1 / 2) ^ 2 + 2 * k * b - b ^ 2 = (((σ * (n + |k| + 1 / 2) + 1 / 2) ^ 2 : ℝ) : ℂ) := by
  obtain ⟨n, σ, hσ, e⟩ := line_law m hk h.flip h1 (by rw [mul_neg, h2, neg_neg])
  refine ⟨n, -σ, by rw [neg_sq, hσ], ?_⟩
  push_cast at e ⊢
  linear_combination e

end RH.DiracTwistor
