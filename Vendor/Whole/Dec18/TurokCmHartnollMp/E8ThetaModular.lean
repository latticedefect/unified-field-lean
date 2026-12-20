import Mathlib
import Vendor.Whole.Nov01.E8Theta

/-!
# The theta series of `E8` from Jacobi's thetas: a modular form of weight 4, equal to `E₄`

`E8 = D8 ∪ (D8 + ½·𝟙)` gives `θ_{E8} = ½(θ₂⁸ + θ₃⁸ + θ₄⁸)` (Jacobi's thetas from Mathlib's `jacobiTheta₂`, `q = e^{πiτ}`).

* `T` and `S`: `θ_{E8}(τ + 1) = θ_{E8}(τ)`, `θ_{E8}(−1/τ) = τ⁴ θ_{E8}(τ)` (`thE8_add_one`, `thE8_S`), from
  `jacobiTheta₂ z (τ + 1) = jacobiTheta₂ (z + ½) τ` and Mathlib's `jacobiTheta₂_functional_equation`; so `θ_{E8}` is
  slash-invariant of weight 4 under every `γ ∈ SL₂(ℤ)` (`thE8_slash`).
* The lattice sum: `½(θ₂⁸ + θ₃⁸ + θ₄⁸) = ∑_{v ∈ E8} e^{πiτ|v|²}` in doubled coordinates (`hasSum_e8Term`), the `D8`
  half from `(θ₃⁸ + θ₄⁸)/2` and the glue half from `θ₂⁸/2`, whose odd-sum part cancels because
  `θ(τ/2 + ½, τ) = 0` (`jacobiTheta₂_half_period`).
* The `q`-expansion `θ_{E8} = ∑ e8Count(n) qⁿ` (`hasSum_thE8_qExpansion`), the modular form `thetaE8MF`, its
  coefficients (`thetaE8MF_coeff`), and `θ_{E8} = E₄`, `e8Count n = 240 σ₃(n)` for `n ≥ 1` (`thetaE8_eq_E4`,
  `e8Count_eq`): the hypothesis `H` of `e8_theta_eq_E4_of_modular` discharged.

On the path: the rank-8 rung's theta series as a modular form on `ℍ`, through Jacobi's product, the second route to
`RH.DLadder.thetaE8MF = E₄` (the lattice sum in Gram coordinates); the same product with a variable `z` is the Jacobi
form that carries harmonic weights (Chenevier–Lannes §V.4, `Δ` as a harmonic theta series of `E8`).
-/

namespace RH.E8Modular

open Complex ModularForm
open scoped Real MatrixGroups

/-- `θ₃(τ) = ∑ e^{πin²τ}`. -/
noncomputable def th3 (τ : ℂ) : ℂ := jacobiTheta₂ 0 τ

/-- `θ₄(τ) = ∑ (−1)ⁿ e^{πin²τ}`. -/
noncomputable def th4 (τ : ℂ) : ℂ := jacobiTheta₂ (1 / 2) τ

/-- `θ₂(τ) = ∑ e^{πi(n + ½)²τ}`. -/
noncomputable def th2 (τ : ℂ) : ℂ := cexp (π * I * τ / 4) * jacobiTheta₂ (τ / 2) τ

/-- `θ_{E8} = ½(θ₂⁸ + θ₃⁸ + θ₄⁸)`. -/
noncomputable def thE8 (τ : ℂ) : ℂ := (th2 τ ^ 8 + th3 τ ^ 8 + th4 τ ^ 8) / 2

/-! ## The `T` law -/

/-- `jacobiTheta₂ z (τ + 1) = jacobiTheta₂ (z + ½) τ`: `e^{πin²} = e^{πin}` since `n² − n` is even. -/
theorem jacobiTheta₂_add_one_right (z τ : ℂ) : jacobiTheta₂ z (τ + 1) = jacobiTheta₂ (z + 1 / 2) τ := by
  unfold jacobiTheta₂
  congr 1
  funext n
  unfold jacobiTheta₂_term
  obtain ⟨m, hm⟩ := Int.even_mul_pred_self n
  have hm' : (n : ℂ) ^ 2 = n + 2 * m := by
    have : (n : ℤ) ^ 2 = n + (m + m) := by rw [← hm]; ring
    exact_mod_cast (by rw [this]; ring)
  rw [show 2 * π * I * n * z + π * I * n ^ 2 * (τ + 1) =
      (2 * π * I * n * (z + 1 / 2) + π * I * n ^ 2 * τ) + m * (2 * π * I) by rw [hm']; ring,
    Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

theorem th3_add_one (τ : ℂ) : th3 (τ + 1) = th4 τ := by
  rw [th3, jacobiTheta₂_add_one_right, zero_add, th4]

theorem th4_add_one (τ : ℂ) : th4 (τ + 1) = th3 τ := by
  rw [th4, jacobiTheta₂_add_one_right, show (1 / 2 : ℂ) + 1 / 2 = 0 + 1 by norm_num,
    jacobiTheta₂_add_left, th3]

theorem th2_add_one (τ : ℂ) : th2 (τ + 1) = cexp (π * I / 4) * th2 τ := by
  rw [th2, jacobiTheta₂_add_one_right, show (τ + 1) / 2 + 1 / 2 = τ / 2 + 1 by ring, jacobiTheta₂_add_left, th2,
    show π * I * (τ + 1) / 4 = π * I / 4 + π * I * τ / 4 by ring, Complex.exp_add]
  ring

theorem thE8_add_one (τ : ℂ) : thE8 (τ + 1) = thE8 τ := by
  have h8 : cexp (π * I / 4) ^ 8 = 1 := by
    rw [← Complex.exp_nat_mul, show ((8 : ℕ) : ℂ) * (π * I / 4) = (1 : ℤ) * (2 * π * I) by push_cast; ring,
      Complex.exp_int_mul_two_pi_mul_I]
  rw [thE8, th2_add_one, th3_add_one, th4_add_one, mul_pow, h8, one_mul, thE8]
  ring

/-! ## The `S` law -/

theorem cpow_half_ne_zero {τ : ℂ} (hτ : τ ≠ 0) : (-I * τ) ^ (1 / 2 : ℂ) ≠ 0 := by
  rw [Ne, cpow_eq_zero_iff, not_and_or]
  exact Or.inl (mul_ne_zero (neg_ne_zero.mpr I_ne_zero) hτ)

theorem th3_S {τ : ℂ} (hτ : τ ≠ 0) : th3 (-1 / τ) = (-I * τ) ^ (1 / 2 : ℂ) * th3 τ := by
  have h := jacobiTheta₂_functional_equation 0 τ
  rw [zero_pow two_ne_zero, mul_zero, zero_div, Complex.exp_zero, mul_one] at h
  rw [th3, th3, h, ← mul_assoc, mul_one_div, div_self (cpow_half_ne_zero hτ), one_mul]

theorem th4_S {τ : ℂ} (hτ : τ ≠ 0) : th4 (-1 / τ) = (-I * τ) ^ (1 / 2 : ℂ) * th2 τ := by
  have h := jacobiTheta₂_functional_equation (τ / 2) τ
  rw [show τ / 2 / τ = 1 / 2 by field_simp, show -↑π * I * (τ / 2) ^ 2 / τ = -(π * I * τ / 4) by
    field_simp; ring] at h
  rw [th4, th2, h, Complex.exp_neg]
  field_simp [cpow_half_ne_zero hτ, Complex.exp_ne_zero]

theorem th2_S {τ : ℂ} (hτ : τ ≠ 0) : th2 (-1 / τ) = (-I * τ) ^ (1 / 2 : ℂ) * th4 τ := by
  have h := jacobiTheta₂_functional_equation (1 / 2) τ
  rw [th2, th4, show -1 / τ / 2 = -(1 / 2 / τ) by ring, jacobiTheta₂_neg_left,
    show (π : ℂ) * I * (-1 / τ) / 4 = -↑π * I * (1 / 2) ^ 2 / τ by ring, h]
  field_simp [cpow_half_ne_zero hτ]

theorem cpow_half_pow_eight (w : ℂ) : (w ^ (1 / 2 : ℂ)) ^ 8 = w ^ 4 := by
  rw [← cpow_nat_mul, show ((8 : ℕ) : ℂ) * (1 / 2) = ((4 : ℕ) : ℂ) by push_cast; norm_num, cpow_natCast]

theorem thE8_S {τ : ℂ} (hτ : τ ≠ 0) : thE8 (-1 / τ) = τ ^ 4 * thE8 τ := by
  have hw : (-I * τ) ^ 4 = τ ^ 4 := by
    rw [mul_pow, neg_pow, I_pow_four]; ring
  rw [thE8, th2_S hτ, th3_S hτ, th4_S hτ, mul_pow, mul_pow, mul_pow, cpow_half_pow_eight, hw, thE8]
  ring

/-! ## Slash invariance on `ℍ` -/

/-- `θ_{E8}` on the upper half plane. -/
noncomputable def thetaE8 (τ : UpperHalfPlane) : ℂ := thE8 τ

theorem thetaE8_slash_T : thetaE8 ∣[(4 : ℤ)] ModularGroup.T = thetaE8 := by
  funext τ
  rw [slash_action_eq'_iff, thetaE8, thetaE8, UpperHalfPlane.modular_T_smul, UpperHalfPlane.coe_vadd]
  have h10 : ((ModularGroup.T 1 0 : ℤ) : ℂ) = 0 := by simp [ModularGroup.T]
  have h11 : ((ModularGroup.T 1 1 : ℤ) : ℂ) = 1 := by simp [ModularGroup.T]
  rw [h10, h11]
  push_cast
  rw [add_comm, thE8_add_one]
  simp

theorem thetaE8_slash_S : thetaE8 ∣[(4 : ℤ)] ModularGroup.S = thetaE8 := by
  funext τ
  have hτ : (τ : ℂ) ≠ 0 := UpperHalfPlane.ne_zero τ
  rw [slash_action_eq'_iff, thetaE8, thetaE8, UpperHalfPlane.modular_S_smul, UpperHalfPlane.coe_mk]
  have h10 : ((ModularGroup.S 1 0 : ℤ) : ℂ) = 1 := by simp [ModularGroup.S]
  have h11 : ((ModularGroup.S 1 1 : ℤ) : ℂ) = 0 := by simp [ModularGroup.S]
  rw [h10, h11, show (-(τ : ℂ))⁻¹ = -1 / τ by rw [inv_neg, neg_div, one_div], thE8_S hτ]
  simp

/-- **`θ_{E8}` is slash-invariant of weight 4 under all of `SL₂(ℤ)`.** -/
theorem thE8_slash (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) : thetaE8 ∣[(4 : ℤ)] γ = thetaE8 :=
  SlashInvariantForm.slash_action_generators_SL2Z thetaE8_slash_S thetaE8_slash_T γ

/-! ## `θ_{E8}` as the sum over the lattice -/

/-- `(∑ f)ⁿ = ∑_{y ∈ ℤⁿ} ∏ f(y_i)` for an absolutely summable `f`, with the product absolutely summable. -/
theorem hasSum_pow_pi (f : ℤ → ℂ) (hf : Summable fun k ↦ ‖f k‖) (n : ℕ) :
    Summable (fun y : Fin n → ℤ ↦ ‖∏ i, f (y i)‖) ∧
      HasSum (fun y : Fin n → ℤ ↦ ∏ i, f (y i)) ((∑' k, f k) ^ n) := by
  induction n with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.prod_empty, norm_one, pow_zero]
    exact ⟨Summable.of_finite, by simp⟩
  | succ n ih =>
    obtain ⟨hs, hh⟩ := ih
    let e := Fin.consEquiv (fun _ : Fin (n + 1) ↦ ℤ)
    have he : ∀ p : ℤ × (Fin n → ℤ), ∏ i, f (e p i) = f p.1 * ∏ i, f (p.2 i) := by
      intro p
      simp [e, Fin.consEquiv_apply, Fin.prod_univ_succ]
    refine ⟨(e.summable_iff (f := fun y : Fin (n + 1) → ℤ ↦ ‖∏ i, f (y i)‖)).mp ?_,
      (e.hasSum_iff (f := fun y : Fin (n + 1) → ℤ ↦ ∏ i, f (y i))).mp ?_⟩
    · have := summable_mul_of_summable_norm (f := fun k ↦ ‖f k‖) (g := fun y : Fin n → ℤ ↦ ‖∏ i, f (y i)‖)
        (by simpa using hf) (by simpa using hs)
      refine this.congr fun p ↦ ?_
      simp only [Function.comp_apply, he, norm_mul]
    · have h1 : HasSum f (∑' k, f k) := hf.of_norm.hasSum
      have h2 : Summable fun p : ℤ × (Fin n → ℤ) ↦ f p.1 * ∏ i, f (p.2 i) :=
        summable_mul_of_summable_norm (R := ℂ) (f := f) (g := fun y : Fin n → ℤ ↦ ∏ i, f (y i)) hf hs
      have h3 := HasSum.mul h1 hh h2
      have h4 : ((fun y : Fin (n + 1) → ℤ ↦ ∏ i, f (y i)) ∘ e) =
          fun p : ℤ × (Fin n → ℤ) ↦ f p.1 * ∏ i, f (p.2 i) := funext he
      rw [h4, pow_succ']
      exact h3

/-- `θ(z, τ)ⁿ = ∑_{y ∈ ℤⁿ} e^{2πi z Σyᵢ + πiτ Σyᵢ²}`. -/
theorem hasSum_jacobiTheta₂_pow (z : ℂ) {τ : ℂ} (hτ : 0 < τ.im) (n : ℕ) :
    HasSum (fun y : Fin n → ℤ ↦
        cexp (2 * π * I * z * ((∑ i, y i : ℤ) : ℂ) + π * I * τ * ((∑ i, y i ^ 2 : ℤ) : ℂ)))
      (jacobiTheta₂ z τ ^ n) := by
  have hs : Summable fun k : ℤ ↦ ‖jacobiTheta₂_term k z τ‖ :=
    summable_norm_iff.mpr ((summable_jacobiTheta₂_term_iff z τ).mpr hτ)
  have h := (hasSum_pow_pi _ hs n).2
  rw [(hasSum_jacobiTheta₂_term z hτ).tsum_eq] at h
  refine h.congr_fun fun y ↦ ?_
  simp only [jacobiTheta₂_term, ← Complex.exp_sum]
  congr 1
  push_cast
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- `θ` vanishes at the half period `(τ + 1)/2`: the terms at `n` and `−1 − n` cancel. -/
theorem jacobiTheta₂_half_period (τ : ℂ) : jacobiTheta₂ (τ / 2 + 1 / 2) τ = 0 := by
  have hterm : ∀ n : ℤ, jacobiTheta₂_term (-1 - n) (τ / 2 + 1 / 2) τ = -jacobiTheta₂_term n (τ / 2 + 1 / 2) τ := by
    intro n
    unfold jacobiTheta₂_term
    rw [show 2 * π * I * ((-1 - n : ℤ) : ℂ) * (τ / 2 + 1 / 2) + π * I * ((-1 - n : ℤ) : ℂ) ^ 2 * τ =
        (2 * π * I * n * (τ / 2 + 1 / 2) + π * I * n ^ 2 * τ) + ((-n : ℤ) * (2 * π * I) + -(π * I)) by
      push_cast; ring]
    simp only [Complex.exp_add]
    rw [Complex.exp_int_mul_two_pi_mul_I, Complex.exp_neg, Complex.exp_pi_mul_I]
    ring
  have h : jacobiTheta₂ (τ / 2 + 1 / 2) τ = -jacobiTheta₂ (τ / 2 + 1 / 2) τ := by
    have he := (Equiv.subLeft (-1 : ℤ)).tsum_eq (fun n ↦ jacobiTheta₂_term n (τ / 2 + 1 / 2) τ)
    calc jacobiTheta₂ (τ / 2 + 1 / 2) τ
        = ∑' n : ℤ, jacobiTheta₂_term (Equiv.subLeft (-1 : ℤ) n) (τ / 2 + 1 / 2) τ := he.symm
      _ = ∑' n : ℤ, -jacobiTheta₂_term n (τ / 2 + 1 / 2) τ := tsum_congr fun n ↦ hterm n
      _ = -jacobiTheta₂ (τ / 2 + 1 / 2) τ := tsum_neg
  exact self_eq_neg.mp h

/-- `e^{πiS} = ±1` by the parity of `S`. -/
theorem exp_pi_I_int (S : ℤ) : cexp (π * I * S) = if Even S then 1 else -1 := by
  rcases Int.even_or_odd' S with ⟨m, rfl | rfl⟩
  · rw [if_pos (even_two_mul m), show (π : ℂ) * I * ((2 * m : ℤ) : ℂ) = m * (2 * π * I) by push_cast; ring,
      Complex.exp_int_mul_two_pi_mul_I]
  · rw [if_neg (Int.not_even_iff_odd.mpr (odd_two_mul_add_one m)),
      show (π : ℂ) * I * ((2 * m + 1 : ℤ) : ℂ) = m * (2 * π * I) + π * I by push_cast; ring,
      Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, Complex.exp_pi_mul_I, one_mul]

/-- `(w + e^{πiS} w)/2` keeps `w` exactly when `S` is even. -/
theorem half_add_exp_pi_I_int (w : ℂ) (S : ℤ) :
    (w + cexp (π * I * S) * w) / 2 = if Even S then w else 0 := by
  rw [exp_pi_I_int]
  split_ifs <;> ring

open RH.Thesis.PackingE8 in
/-- The summand of the `E8` theta series in doubled coordinates `x = 2v`: `e^{πiτ|v|²}` on `E8`, `0` off it. -/
noncomputable def e8Term (τ : ℂ) (x : Fin 8 → ℤ) : ℂ :=
  if InE8 x then cexp (π * I * τ * ((∑ i, x i ^ 2 : ℤ) : ℂ) / 4) else 0

open RH.Thesis.PackingE8 in
theorem inE8_two_mul (y : Fin 8 → ℤ) : InE8 (fun i ↦ 2 * y i) ↔ Even (∑ i, y i) := by
  have hs : ∑ i, 2 * y i = 2 * ∑ i, y i := (Finset.mul_sum _ _ _).symm
  simp only [InE8, hs, Int.even_iff]
  constructor
  · rintro ⟨-, h⟩; omega
  · intro h; exact ⟨fun i ↦ by omega, by omega⟩

open RH.Thesis.PackingE8 in
theorem inE8_two_mul_add_one (y : Fin 8 → ℤ) : InE8 (fun i ↦ 2 * y i + 1) ↔ Even (∑ i, y i) := by
  have hs : ∑ i, (2 * y i + 1) = 2 * ∑ i, y i + 8 := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]; simp
  simp only [InE8, hs, Int.even_iff]
  constructor
  · rintro ⟨-, h⟩; omega
  · intro h; exact ⟨fun i ↦ by omega, by omega⟩

/-- The `D8` half: `(θ₃⁸ + θ₄⁸)/2 = ∑_{y ∈ ℤ⁸, Σy even} e^{πiτ|y|²}`. -/
theorem hasSum_e8Term_even {τ : ℂ} (hτ : 0 < τ.im) :
    HasSum (fun y : Fin 8 → ℤ ↦ e8Term τ (fun i ↦ 2 * y i)) ((th3 τ ^ 8 + th4 τ ^ 8) / 2) := by
  have h := ((hasSum_jacobiTheta₂_pow 0 hτ 8).add (hasSum_jacobiTheta₂_pow (1 / 2) hτ 8)).div_const 2
  refine h.congr_fun fun y ↦ ?_
  have hq : ((∑ i, (2 * y i) ^ 2 : ℤ) : ℂ) = 4 * ((∑ i, y i ^ 2 : ℤ) : ℂ) := by
    push_cast; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
  have h1 : cexp (2 * π * I * 0 * ((∑ i, y i : ℤ) : ℂ) + π * I * τ * ((∑ i, y i ^ 2 : ℤ) : ℂ)) =
      cexp (π * I * τ * ((∑ i, y i ^ 2 : ℤ) : ℂ)) := by congr 1; ring
  have h2 : cexp (2 * π * I * (1 / 2) * ((∑ i, y i : ℤ) : ℂ) + π * I * τ * ((∑ i, y i ^ 2 : ℤ) : ℂ)) =
      cexp (π * I * ((∑ i, y i : ℤ) : ℂ)) * cexp (π * I * τ * ((∑ i, y i ^ 2 : ℤ) : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; ring
  rw [h1, h2, half_add_exp_pi_I_int, e8Term, hq]
  simp only [inE8_two_mul]
  split_ifs <;> first | rfl | (congr 1; ring)

/-- The glue half: `θ₂⁸/2 = ∑_{y ∈ ℤ⁸, Σy even} e^{πiτ|y + ½|²}`, the odd-sum half cancelling against
`θ(τ/2 + ½, τ) = 0`. -/
theorem hasSum_e8Term_odd {τ : ℂ} (hτ : 0 < τ.im) :
    HasSum (fun y : Fin 8 → ℤ ↦ e8Term τ (fun i ↦ 2 * y i + 1)) (th2 τ ^ 8 / 2) := by
  have h := (((hasSum_jacobiTheta₂_pow (τ / 2) hτ 8).mul_left (cexp (2 * π * I * τ))).add
    ((hasSum_jacobiTheta₂_pow (τ / 2 + 1 / 2) hτ 8).mul_left (cexp (2 * π * I * τ)))).div_const 2
  have hθ : th2 τ ^ 8 = cexp (2 * π * I * τ) * jacobiTheta₂ (τ / 2) τ ^ 8 := by
    rw [th2, mul_pow, ← Complex.exp_nat_mul]; congr 2; push_cast; ring
  rw [jacobiTheta₂_half_period, zero_pow (by norm_num), mul_zero, add_zero, ← hθ] at h
  refine h.congr_fun fun y ↦ ?_
  have hq : ((∑ i, (2 * y i + 1) ^ 2 : ℤ) : ℂ) =
      4 * ((∑ i, y i ^ 2 : ℤ) : ℂ) + 4 * ((∑ i, y i : ℤ) : ℂ) + 8 := by
    push_cast
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    rw [show (8 : ℂ) = ∑ _i : Fin 8, (1 : ℂ) by simp, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  set w := cexp (π * I * τ * (((∑ i, y i ^ 2 : ℤ) : ℂ) + ((∑ i, y i : ℤ) : ℂ) + 2))
  have h1 : cexp (2 * π * I * τ) *
      cexp (2 * π * I * (τ / 2) * ((∑ i, y i : ℤ) : ℂ) + π * I * τ * ((∑ i, y i ^ 2 : ℤ) : ℂ)) = w := by
    rw [← Complex.exp_add]; congr 1; ring
  have h2 : cexp (2 * π * I * τ) *
      cexp (2 * π * I * (τ / 2 + 1 / 2) * ((∑ i, y i : ℤ) : ℂ) + π * I * τ * ((∑ i, y i ^ 2 : ℤ) : ℂ)) =
      cexp (π * I * ((∑ i, y i : ℤ) : ℂ)) * w := by
    rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; ring
  rw [h1, h2, half_add_exp_pi_I_int, e8Term, hq]
  simp only [inE8_two_mul_add_one]
  split_ifs <;> first | rfl | (congr 1; ring)

open RH.Thesis.PackingE8 in
/-- **`θ_{E8}` is the theta series of the lattice**: `½(θ₂⁸ + θ₃⁸ + θ₄⁸) = ∑_{v ∈ E8} e^{πiτ|v|²}`, the lattice in
doubled coordinates split as `x = 2y` (the `D8` half) and `x = 2y + 1` (the glue half). -/
theorem hasSum_e8Term {τ : ℂ} (hτ : 0 < τ.im) : HasSum (e8Term τ) (thE8 τ) := by
  let ψ : (Fin 8 → ℤ) ⊕ (Fin 8 → ℤ) → (Fin 8 → ℤ) :=
    Sum.elim (fun y i ↦ 2 * y i) (fun y i ↦ 2 * y i + 1)
  have hψ : Function.Injective ψ := by
    rintro (a | a) (b | b) h
    · congr 1; funext i; have := congrFun h i; simp only [ψ, Sum.elim_inl] at this; omega
    · have := congrFun h 0; simp only [ψ, Sum.elim_inl, Sum.elim_inr] at this; omega
    · have := congrFun h 0; simp only [ψ, Sum.elim_inl, Sum.elim_inr] at this; omega
    · congr 1; funext i; have := congrFun h i; simp only [ψ, Sum.elim_inr] at this; omega
  have hrange : ∀ x ∉ Set.range ψ, e8Term τ x = 0 := by
    intro x hx
    rw [e8Term, if_neg]
    rintro ⟨hpar, -⟩
    apply hx
    rcases Int.emod_two_eq_zero_or_one (x 0) with h0 | h0
    · exact ⟨Sum.inl fun i ↦ x i / 2, funext fun i ↦ by have := hpar i; simp only [ψ, Sum.elim_inl]; omega⟩
    · exact ⟨Sum.inr fun i ↦ x i / 2, funext fun i ↦ by have := hpar i; simp only [ψ, Sum.elim_inr]; omega⟩
  rw [← hψ.hasSum_iff hrange]
  have h := HasSum.sum (f := e8Term τ ∘ ψ) (hasSum_e8Term_even hτ) (hasSum_e8Term_odd hτ)
  rw [thE8]
  convert h using 1
  ring

theorem eight_dvd_sq_sub_two_mul {a : ℤ} (h : a % 2 = 0) : 8 ∣ a ^ 2 - 2 * a := by
  obtain ⟨y, rfl⟩ : ∃ y, a = 2 * y := ⟨a / 2, by omega⟩
  obtain ⟨k, hk⟩ := Int.even_mul_pred_self y
  exact ⟨k, by rw [show (2 * y) ^ 2 - 2 * (2 * y) = 4 * (y * (y - 1)) by ring, hk]; ring⟩

theorem eight_dvd_sq_sub_one {a : ℤ} (h : a % 2 = 1) : 8 ∣ a ^ 2 - 1 := by
  obtain ⟨y, rfl⟩ : ∃ y, a = 2 * y + 1 := ⟨a / 2, by omega⟩
  obtain ⟨k, hk⟩ := Int.even_mul_succ_self y
  exact ⟨k, by rw [show (2 * y + 1) ^ 2 - 1 = 4 * (y * (y + 1)) by ring, hk]; ring⟩

open RH.Thesis.PackingE8 in
/-- `E8` is even: `8 ∣ Σ xᵢ²` in doubled coordinates, i.e. `|v|² ∈ 2ℤ`. -/
theorem eight_dvd_of_inE8 {x : Fin 8 → ℤ} (hx : InE8 x) : 8 ∣ ∑ i, x i ^ 2 := by
  obtain ⟨hpar, hsum⟩ := hx
  simp only [Fin.sum_univ_eight] at hsum ⊢
  have p1 := hpar 1; have p2 := hpar 2; have p3 := hpar 3; have p4 := hpar 4
  have p5 := hpar 5; have p6 := hpar 6; have p7 := hpar 7
  rcases Int.emod_two_eq_zero_or_one (x 0) with h0 | h0
  · obtain ⟨c0, e0⟩ := eight_dvd_sq_sub_two_mul (a := x 0) h0
    obtain ⟨c1, e1⟩ := eight_dvd_sq_sub_two_mul (a := x 1) (by omega)
    obtain ⟨c2, e2⟩ := eight_dvd_sq_sub_two_mul (a := x 2) (by omega)
    obtain ⟨c3, e3⟩ := eight_dvd_sq_sub_two_mul (a := x 3) (by omega)
    obtain ⟨c4, e4⟩ := eight_dvd_sq_sub_two_mul (a := x 4) (by omega)
    obtain ⟨c5, e5⟩ := eight_dvd_sq_sub_two_mul (a := x 5) (by omega)
    obtain ⟨c6, e6⟩ := eight_dvd_sq_sub_two_mul (a := x 6) (by omega)
    obtain ⟨c7, e7⟩ := eight_dvd_sq_sub_two_mul (a := x 7) (by omega)
    omega
  · obtain ⟨c0, e0⟩ := eight_dvd_sq_sub_one (a := x 0) h0
    obtain ⟨c1, e1⟩ := eight_dvd_sq_sub_one (a := x 1) (by omega)
    obtain ⟨c2, e2⟩ := eight_dvd_sq_sub_one (a := x 2) (by omega)
    obtain ⟨c3, e3⟩ := eight_dvd_sq_sub_one (a := x 3) (by omega)
    obtain ⟨c4, e4⟩ := eight_dvd_sq_sub_one (a := x 4) (by omega)
    obtain ⟨c5, e5⟩ := eight_dvd_sq_sub_one (a := x 5) (by omega)
    obtain ⟨c6, e6⟩ := eight_dvd_sq_sub_one (a := x 6) (by omega)
    obtain ⟨c7, e7⟩ := eight_dvd_sq_sub_one (a := x 7) (by omega)
    omega

open RH.Thesis.PackingE8 in
/-- **The `q`-expansion of `θ_{E8}`**: `θ_{E8}(τ) = ∑ₙ #{v ∈ E8 : |v|² = 2n} qⁿ`, `q = e^{2πiτ}`, by grouping the
lattice sum by norm. -/
theorem hasSum_thE8_qExpansion {τ : ℂ} (hτ : 0 < τ.im) :
    HasSum (fun n : ℕ ↦ (e8Count n : ℂ) • Function.Periodic.qParam 1 τ ^ n) (thE8 τ) := by
  let N : (Fin 8 → ℤ) → ℕ := fun x ↦ ((∑ i, x i ^ 2) / 8).toNat
  have h := (hasSum_e8Term hτ).tsum_fiberwise N
  refine h.congr_fun fun n ↦ ?_
  set A : Set (Fin 8 → ℤ) := {x | InE8 x ∧ ∑ i, x i ^ 2 = 8 * n} with hAdef
  have hind : (N ⁻¹' {n}).indicator (e8Term τ) =
      A.indicator (fun _ ↦ Function.Periodic.qParam 1 τ ^ n) := by
    funext x
    by_cases hx : InE8 x
    · obtain ⟨k, hk⟩ := eight_dvd_of_inE8 hx
      have hk0 : 0 ≤ ∑ i, x i ^ 2 := Finset.sum_nonneg fun i _ ↦ sq_nonneg (x i)
      have hNx : N x = k.toNat := by simp [N, hk]
      have hmem : x ∈ A ↔ x ∈ N ⁻¹' {n} := by
        simp only [hAdef, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff, hNx, hk, hx, true_and]
        omega
      by_cases hA : x ∈ A
      · rw [Set.indicator_of_mem (hmem.mp hA), Set.indicator_of_mem hA, e8Term, if_pos hx, hA.2,
          Function.Periodic.qParam, ← Complex.exp_nat_mul]
        congr 1
        push_cast
        ring
      · rw [Set.indicator_of_notMem (fun h ↦ hA (hmem.mpr h)), Set.indicator_of_notMem hA]
    · have hA : x ∉ A := fun h ↦ hx h.1
      rw [Set.indicator_of_notMem hA]
      by_cases hN : x ∈ N ⁻¹' {n}
      · rw [Set.indicator_of_mem hN, e8Term, if_neg hx]
      · rw [Set.indicator_of_notMem hN]
  rw [tsum_subtype, hind, ← tsum_subtype, tsum_const, Nat.card_coe_set_eq, nsmul_eq_mul, smul_eq_mul, e8Count]

/-! ## The modular form -/

theorem differentiableAt_thE8 {τ : ℂ} (hτ : 0 < τ.im) : DifferentiableAt ℂ thE8 τ := by
  have h3 : DifferentiableAt ℂ th3 τ := differentiableAt_jacobiTheta₂_snd 0 hτ
  have h4 : DifferentiableAt ℂ th4 τ := differentiableAt_jacobiTheta₂_snd (1 / 2) hτ
  have hJ : DifferentiableAt ℂ (fun t : ℂ ↦ jacobiTheta₂ (t / 2) t) τ := by
    have hp : DifferentiableAt ℂ (fun t : ℂ ↦ (t / 2, t)) τ := by fun_prop
    exact DifferentiableAt.comp (g := fun p : ℂ × ℂ ↦ jacobiTheta₂ p.1 p.2) (f := fun t : ℂ ↦ (t / 2, t)) τ
      (hasFDerivAt_jacobiTheta₂ (τ / 2) hτ).differentiableAt hp
  have h2 : DifferentiableAt ℂ th2 τ := by
    show DifferentiableAt ℂ (fun t : ℂ ↦ cexp (π * I * t / 4) * jacobiTheta₂ (t / 2) t) τ
    exact (by fun_prop : DifferentiableAt ℂ (fun t : ℂ ↦ cexp (π * I * t / 4)) τ).mul hJ
  show DifferentiableAt ℂ (fun t ↦ (th2 t ^ 8 + th3 t ^ 8 + th4 t ^ 8) / 2) τ
  exact (((h2.pow 8).add (h3.pow 8)).add (h4.pow 8)).div_const 2

/-- `θ_{E8}` as a modular form of weight 4 for `SL₂(ℤ)`. -/
noncomputable def thetaE8MF : ModularForm 𝒮ℒ 4 where
  toFun := thetaE8
  slash_action_eq' A hA := by
    obtain ⟨A, rfl⟩ := hA
    exact thE8_slash A
  holo' := by
    rw [UpperHalfPlane.mdifferentiable_iff]
    refine DifferentiableOn.congr (f := thE8)
      (fun z hz ↦ (differentiableAt_thE8 hz).differentiableWithinAt) fun z hz ↦ ?_
    simp [thetaE8, UpperHalfPlane.ofComplex_apply_of_im_pos hz]
  bdd_at_cusps' hc := by
    rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc
    rw [OnePoint.isBoundedAt_iff_forall_SL2Z hc]
    intro γ _
    rw [thE8_slash γ]
    exact UpperHalfPlane.isBoundedAtImInfty_of_hasSum_qExpansion one_pos
      fun τ ↦ hasSum_thE8_qExpansion τ.im_pos

open RH.Thesis.PackingE8 in
/-- The `q`-expansion coefficients of the modular form `θ_{E8}` are the `E8` vector counts. -/
theorem thetaE8MF_coeff (n : ℕ) : PowerSeries.coeff n (UpperHalfPlane.qExpansion 1 ⇑thetaE8MF) = (e8Count n : ℂ) :=
  (ModularFormClass.qExpansion_coeff_unique one_pos one_mem_strictPeriods_SL (f := thetaE8MF)
    (fun τ ↦ hasSum_thE8_qExpansion τ.im_pos) n).symm

open RH.Thesis.PackingE8 in
/-- **`θ_{E8} = E₄`**, so `#{v ∈ E8 : |v|² = 2n} = 240 σ₃(n)` for every `n ≥ 1`: the hypothesis of
`e8_theta_eq_E4_of_modular`, discharged. -/
theorem thetaE8_eq_E4 :
    thetaE8MF = (ModularForm.E₄ : ModularForm 𝒮ℒ 4) ∧
      ∀ n, n ≠ 0 → (e8Count n : ℂ) = 240 * (ArithmeticFunction.sigma 3 n : ℂ) :=
  e8_theta_eq_E4_of_modular thetaE8MF thetaE8MF_coeff

open RH.Thesis.PackingE8 in
/-- **`#{v ∈ E8 : |v|² = 2n} = 240 σ₃(n)`** for every `n ≥ 1`. -/
theorem e8Count_eq (n : ℕ) (hn : n ≠ 0) : e8Count n = 240 * ArithmeticFunction.sigma 3 n := by
  have h := thetaE8_eq_E4.2 n hn
  exact_mod_cast h

end RH.E8Modular
