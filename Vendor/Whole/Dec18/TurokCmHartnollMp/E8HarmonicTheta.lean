import Mathlib
import Vendor.Whole.Dec18.TurokCmHartnollMp.E8ThetaModular
import Vendor.Nov02.DLadder

/-!
# `Δ` as a harmonic theta series of `E8`

The Jacobi form of `E8`, `J(τ, z) = ∑_{v ∈ E8} e^{πiτ|v|² + 2πi v·z}` for `z ∈ ℂ⁸`, is a product of Jacobi's
thetas (`E8 = D8 ∪ (D8 + ½·𝟙)`; `hasSum_e8TermZ`), so Mathlib's `jacobiTheta₂_functional_equation` gives
`J(−1/τ, z/τ) = τ⁴ e^{πi Σ zᵢ²/τ} J(τ, z)` (`jacobiE8_S`).

* Along the isotropic direction `u = (1, i, 0, …, 0)` (`Σ uᵢ² = 0`) the factor `e^{πi Σ zᵢ²/τ}` is `1`, and
  `J(τ, wu) = ∑ₖ (πi)ᵏ/k! · harmSum k τ · wᵏ` (`hasSum_jacobiE8_iso`), with
  `harmSum k τ = ∑_{x ∈ E8} (x·u)ᵏ e^{πiτ|x|²/4}` in doubled coordinates. Comparing coefficients
  (`coeff_eq_of_hasSum`): `harmSum k (−1/τ) = τ^{k+4} harmSum k τ` (`harmSum_S`), and `harmSum k (τ + 1) = harmSum k τ`
  (`harmSum_add_one`).
* `Θ_u = ∑_{v ∈ E8} (v₀ + iv₁)⁸ q^{|v|²/2}` is a modular form of weight 12 (`thetaUMF`) with constant term 0, so a
  multiple of `Δ` (Mathlib's `CuspForm.exists_smul_discriminant_of_weight_eq_twelve`); its first coefficient is
  `∑_{roots} (v₀ + iv₁)⁸ = 120` (`harmCoeff_one`, a kernel computation in `ℤ[i]`). Hence `Θ_u = 120 Δ`
  (`thetaU_eq_discriminant`) and `∑_{|v|² = 2n} (v₀ + iv₁)⁸ = 120 τ(n)` (`harmCoeff_eq`).
* On DLadder's lattice (Gram coordinates `vᵀE₈v`, the map `Φ` of `RH.E8Absorption`): DLadder's `ThetaE8c` is
  Jacobi's `½(θ₂⁸ + θ₃⁸ + θ₄⁸)` (`ThetaE8c_eq_thE8`), the weighted series is `120 Δ` (`thetaUDL_eq_discriminant`),
  and `∑_{vᵀE₈v = 2n} (((Φv)₀ + i(Φv)₁)/2)⁸ = 120 τ(n)` (`harmCoeffDL_eq`).

On the path: `Δ` as a harmonic theta series of `E8` is the input of Chenevier–Lannes §V.4 (Théorème C, `k = 12`), whose
Eichler relations and triality give the neighbour count `CountCL` of the rank-16 genus at every `p`.
-/

namespace RH.E8Harmonic

open Complex ModularForm RH.E8Modular
open scoped Real MatrixGroups

/-! ## Products of absolutely summable series over `ℤⁿ` -/

/-- `∏ᵢ ∑ₖ fᵢ(k) = ∑_{y ∈ ℤⁿ} ∏ᵢ fᵢ(yᵢ)` for absolutely summable `fᵢ`, with the product absolutely summable. -/
theorem hasSum_prod_pi {n : ℕ} (f : Fin n → ℤ → ℂ) (hf : ∀ i, Summable fun k ↦ ‖f i k‖) :
    Summable (fun y : Fin n → ℤ ↦ ‖∏ i, f i (y i)‖) ∧
      HasSum (fun y : Fin n → ℤ ↦ ∏ i, f i (y i)) (∏ i, ∑' k, f i k) := by
  induction n with
  | zero => exact ⟨Summable.of_finite, by simp⟩
  | succ n ih =>
    obtain ⟨hs0, hh0⟩ := ih (fun i : Fin n ↦ f i.succ) (fun i : Fin n ↦ hf i.succ)
    have hs : Summable fun y : Fin n → ℤ ↦ ‖∏ i, f i.succ (y i)‖ := hs0
    have hh : HasSum (fun y : Fin n → ℤ ↦ ∏ i, f i.succ (y i)) (∏ i : Fin n, ∑' k, f i.succ k) := hh0
    let e := Fin.consEquiv (fun _ : Fin (n + 1) ↦ ℤ)
    have he : ∀ p : ℤ × (Fin n → ℤ), ∏ i, f i (e p i) = f 0 p.1 * ∏ i, f i.succ (p.2 i) := by
      intro p
      simp [e, Fin.consEquiv_apply, Fin.prod_univ_succ]
    refine ⟨(e.summable_iff (f := fun y : Fin (n + 1) → ℤ ↦ ‖∏ i, f i (y i)‖)).mp ?_,
      (e.hasSum_iff (f := fun y : Fin (n + 1) → ℤ ↦ ∏ i, f i (y i))).mp ?_⟩
    · have := summable_mul_of_summable_norm (f := fun k ↦ ‖f 0 k‖)
        (g := fun y : Fin n → ℤ ↦ ‖∏ i, f i.succ (y i)‖) (by simpa using hf 0) (by simpa using hs)
      refine this.congr fun p ↦ ?_
      simp only [Function.comp_apply, he, norm_mul]
    · have h1 : HasSum (f 0) (∑' k, f 0 k) := (hf 0).of_norm.hasSum
      have hf0 : Summable fun k ↦ ‖f 0 k‖ := hf 0
      have h2 : Summable fun p : ℤ × (Fin n → ℤ) ↦ f 0 p.1 * ∏ i, f i.succ (p.2 i) :=
        (Summable.mul_norm hf0 hs).of_norm
      have h3 := HasSum.mul h1 hh h2
      have h4 : ((fun y : Fin (n + 1) → ℤ ↦ ∏ i, f i (y i)) ∘ e) =
          fun p : ℤ × (Fin n → ℤ) ↦ f 0 p.1 * ∏ i, f i.succ (p.2 i) := funext he
      rw [h4, Fin.prod_univ_succ]
      exact h3

/-- `∏ᵢ θ(zᵢ, τ) = ∑_{y ∈ ℤⁿ} e^{2πi Σ yᵢzᵢ + πiτ Σ yᵢ²}`. -/
theorem hasSum_prod_jacobiTheta₂ {n : ℕ} (z : Fin n → ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    HasSum (fun y : Fin n → ℤ ↦
        cexp (2 * π * I * ∑ i, (y i : ℂ) * z i + π * I * τ * ((∑ i, y i ^ 2 : ℤ) : ℂ)))
      (∏ i, jacobiTheta₂ (z i) τ) := by
  have hs : ∀ i, Summable fun k : ℤ ↦ ‖jacobiTheta₂_term k (z i) τ‖ := fun i ↦
    summable_norm_iff.mpr ((summable_jacobiTheta₂_term_iff (z i) τ).mpr hτ)
  have h := (hasSum_prod_pi (fun i k ↦ jacobiTheta₂_term k (z i) τ) hs).2
  simp only [fun i ↦ (hasSum_jacobiTheta₂_term (z i) hτ).tsum_eq] at h
  refine h.congr_fun fun y ↦ ?_
  simp only [jacobiTheta₂_term, ← Complex.exp_sum]
  congr 1
  push_cast
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-! ## The Jacobi form of `E8` -/

/-- `J(τ, z) = ½[∏θ(zᵢ) + ∏θ(zᵢ + ½) + e^{2πiτ + πiΣzᵢ}(∏θ(zᵢ + τ/2) + ∏θ(zᵢ + τ/2 + ½))]`: the `D8` half and the
glue half of `E8`. -/
noncomputable def jacobiE8 (τ : ℂ) (z : Fin 8 → ℂ) : ℂ :=
  (∏ i, jacobiTheta₂ (z i) τ + ∏ i, jacobiTheta₂ (z i + 1 / 2) τ +
    cexp (2 * π * I * τ + π * I * ∑ i, z i) *
      (∏ i, jacobiTheta₂ (z i + τ / 2) τ + ∏ i, jacobiTheta₂ (z i + τ / 2 + 1 / 2) τ)) / 2

/-- `∏ᵢ (c · e^{aᵢ} · fᵢ) = c⁸ e^{Σaᵢ} ∏ᵢ fᵢ`. -/
theorem prod_const_exp_mul (c : ℂ) (a f : Fin 8 → ℂ) :
    ∏ i, (c * cexp (a i) * f i) = c ^ 8 * cexp (∑ i, a i) * ∏ i, f i := by
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Complex.exp_sum]

/-- The functional equation of `θ` in the form used here: `θ(w/τ, −1/τ) = (−iτ)^{1/2} e^{πiw²/τ} θ(w, τ)`. -/
theorem jacobiTheta₂_S (w : ℂ) {τ : ℂ} (hτ : τ ≠ 0) :
    jacobiTheta₂ (w / τ) (-1 / τ) = (-I * τ) ^ (1 / 2 : ℂ) * cexp (π * I * w ^ 2 / τ) * jacobiTheta₂ w τ := by
  rw [jacobiTheta₂_functional_equation w τ]
  have he : cexp (π * I * w ^ 2 / τ) * cexp (-π * I * w ^ 2 / τ) = 1 := by
    rw [← Complex.exp_add, show (π : ℂ) * I * w ^ 2 / τ + -π * I * w ^ 2 / τ = 0 by ring, Complex.exp_zero]
  have key : (-I * τ) ^ (1 / 2 : ℂ) * cexp (π * I * w ^ 2 / τ) * (1 / (-I * τ) ^ (1 / 2 : ℂ)) *
      cexp (-π * I * w ^ 2 / τ) = 1 := by
    calc _ = ((-I * τ) ^ (1 / 2 : ℂ) * (1 / (-I * τ) ^ (1 / 2 : ℂ))) *
          (cexp (π * I * w ^ 2 / τ) * cexp (-π * I * w ^ 2 / τ)) := by ring
      _ = 1 := by rw [mul_one_div_cancel (cpow_half_ne_zero hτ), he, one_mul]
  linear_combination (-jacobiTheta₂ (w / τ) (-1 / τ)) * key

theorem cpow_half_pow_eight' {τ : ℂ} : ((-I * τ) ^ (1 / 2 : ℂ)) ^ 8 = τ ^ 4 := by
  rw [cpow_half_pow_eight, mul_pow, neg_pow, I_pow_four]; ring

/-- **The `S` law of the Jacobi form of `E8`**: `J(−1/τ, z/τ) = τ⁴ e^{πi Σzᵢ²/τ} J(τ, z)`. -/
theorem jacobiE8_S (z : Fin 8 → ℂ) {τ : ℂ} (hτ : τ ≠ 0) :
    jacobiE8 (-1 / τ) (fun i ↦ z i / τ) = τ ^ 4 * cexp (π * I * (∑ i, z i ^ 2) / τ) * jacobiE8 τ z := by
  set c := (-I * τ) ^ (1 / 2 : ℂ)
  have hc : c ^ 8 = τ ^ 4 := cpow_half_pow_eight'
  have ha : ∏ i, jacobiTheta₂ (z i / τ) (-1 / τ) =
      τ ^ 4 * cexp (∑ i, π * I * z i ^ 2 / τ) * ∏ i, jacobiTheta₂ (z i) τ := by
    rw [← hc, ← prod_const_exp_mul]
    exact Finset.prod_congr rfl fun i _ ↦ jacobiTheta₂_S (z i) hτ
  have hb : ∏ i, jacobiTheta₂ (z i / τ + 1 / 2) (-1 / τ) =
      τ ^ 4 * cexp (∑ i, π * I * (z i + τ / 2) ^ 2 / τ) * ∏ i, jacobiTheta₂ (z i + τ / 2) τ := by
    rw [← hc, ← prod_const_exp_mul]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [show z i / τ + 1 / 2 = (z i + τ / 2) / τ by field_simp, jacobiTheta₂_S _ hτ]
  have hc' : ∏ i, jacobiTheta₂ (z i / τ + -1 / τ / 2) (-1 / τ) =
      τ ^ 4 * cexp (∑ i, π * I * (z i - 1 / 2) ^ 2 / τ) * ∏ i, jacobiTheta₂ (z i + 1 / 2) τ := by
    rw [← hc, ← prod_const_exp_mul]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [show z i / τ + -1 / τ / 2 = (z i - 1 / 2) / τ by field_simp; ring, jacobiTheta₂_S _ hτ,
      show z i + 1 / 2 = (z i - 1 / 2) + 1 by ring, jacobiTheta₂_add_left]
  have hd : ∏ i, jacobiTheta₂ (z i / τ + -1 / τ / 2 + 1 / 2) (-1 / τ) =
      τ ^ 4 * cexp (∑ i, π * I * (z i - 1 / 2 + τ / 2) ^ 2 / τ) * ∏ i, jacobiTheta₂ (z i + τ / 2 + 1 / 2) τ := by
    rw [← hc, ← prod_const_exp_mul]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [show z i / τ + -1 / τ / 2 + 1 / 2 = (z i - 1 / 2 + τ / 2) / τ by field_simp; ring, jacobiTheta₂_S _ hτ,
      show z i + τ / 2 + 1 / 2 = (z i - 1 / 2 + τ / 2) + 1 by ring, jacobiTheta₂_add_left]
  have sa : ∑ i, π * I * z i ^ 2 / τ = π * I * (∑ i, z i ^ 2) / τ := by
    simp only [Fin.sum_univ_eight]; ring
  have sb : ∑ i, π * I * (z i + τ / 2) ^ 2 / τ =
      π * I * (∑ i, z i ^ 2) / τ + (2 * π * I * τ + π * I * ∑ i, z i) := by
    simp only [Fin.sum_univ_eight]; field_simp; ring
  have sc : (2 * π * I * (-1 / τ) + π * I * ∑ i, z i / τ) + ∑ i, π * I * (z i - 1 / 2) ^ 2 / τ =
      π * I * (∑ i, z i ^ 2) / τ := by
    simp only [Fin.sum_univ_eight]; field_simp; ring
  have sd : (2 * π * I * (-1 / τ) + π * I * ∑ i, z i / τ) + ∑ i, π * I * (z i - 1 / 2 + τ / 2) ^ 2 / τ =
      π * I * (∑ i, z i ^ 2) / τ + (2 * π * I * τ + π * I * ∑ i, z i) + ((-2 : ℤ) : ℂ) * (2 * π * I) := by
    simp only [Fin.sum_univ_eight]; push_cast; field_simp; ring
  have e0 : cexp (∑ i, π * I * z i ^ 2 / τ) = cexp (π * I * (∑ i, z i ^ 2) / τ) := by rw [sa]
  have e3 : cexp (∑ i, π * I * (z i + τ / 2) ^ 2 / τ) =
      cexp (π * I * (∑ i, z i ^ 2) / τ) * cexp (2 * π * I * τ + π * I * ∑ i, z i) := by
    rw [sb, Complex.exp_add]
  have e1 : cexp (2 * π * I * (-1 / τ) + π * I * ∑ i, z i / τ) * cexp (∑ i, π * I * (z i - 1 / 2) ^ 2 / τ) =
      cexp (π * I * (∑ i, z i ^ 2) / τ) := by
    rw [← Complex.exp_add, sc]
  have e2 : cexp (2 * π * I * (-1 / τ) + π * I * ∑ i, z i / τ) *
      cexp (∑ i, π * I * (z i - 1 / 2 + τ / 2) ^ 2 / τ) =
      cexp (π * I * (∑ i, z i ^ 2) / τ) * cexp (2 * π * I * τ + π * I * ∑ i, z i) := by
    rw [← Complex.exp_add, sd, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one, Complex.exp_add]
  simp only [jacobiE8]
  rw [ha, hb, hc', hd, e0, e3]
  linear_combination (τ ^ 4 * (∏ i, jacobiTheta₂ (z i + 1 / 2) τ) / 2) * e1 +
    (τ ^ 4 * (∏ i, jacobiTheta₂ (z i + τ / 2 + 1 / 2) τ) / 2) * e2

/-! ## The Jacobi form as the lattice sum -/

open RH.Thesis.PackingE8 in
/-- The summand of the Jacobi form in doubled coordinates `x = 2v`: `e^{πiτ|v|² + 2πi v·z}` on `E8`, `0` off it. -/
noncomputable def e8TermZ (τ : ℂ) (z : Fin 8 → ℂ) (x : Fin 8 → ℤ) : ℂ :=
  if InE8 x then cexp (π * I * τ * ((∑ i, x i ^ 2 : ℤ) : ℂ) / 4 + π * I * ∑ i, (x i : ℂ) * z i) else 0

open RH.Thesis.PackingE8 in
/-- A function supported on `E8` (doubled coordinates) is summed by its `D8` half `x = 2y` and its glue half
`x = 2y + 1`. -/
theorem hasSum_of_halves {F : (Fin 8 → ℤ) → ℂ} (hF : ∀ x, ¬ InE8 x → F x = 0) {a b : ℂ}
    (ha : HasSum (fun y : Fin 8 → ℤ ↦ F (fun i ↦ 2 * y i)) a)
    (hb : HasSum (fun y : Fin 8 → ℤ ↦ F (fun i ↦ 2 * y i + 1)) b) : HasSum F (a + b) := by
  let ψ : (Fin 8 → ℤ) ⊕ (Fin 8 → ℤ) → (Fin 8 → ℤ) :=
    Sum.elim (fun y i ↦ 2 * y i) (fun y i ↦ 2 * y i + 1)
  have hψ : Function.Injective ψ := by
    rintro (a | a) (b | b) h
    · congr 1; funext i; have := congrFun h i; simp only [ψ, Sum.elim_inl] at this; omega
    · have := congrFun h 0; simp only [ψ, Sum.elim_inl, Sum.elim_inr] at this; omega
    · have := congrFun h 0; simp only [ψ, Sum.elim_inl, Sum.elim_inr] at this; omega
    · congr 1; funext i; have := congrFun h i; simp only [ψ, Sum.elim_inr] at this; omega
  have hrange : ∀ x ∉ Set.range ψ, F x = 0 := by
    intro x hx
    refine hF x fun hE ↦ hx ?_
    obtain ⟨hpar, -⟩ := hE
    rcases Int.emod_two_eq_zero_or_one (x 0) with h0 | h0
    · exact ⟨Sum.inl fun i ↦ x i / 2, funext fun i ↦ by have := hpar i; simp only [ψ, Sum.elim_inl]; omega⟩
    · exact ⟨Sum.inr fun i ↦ x i / 2, funext fun i ↦ by have := hpar i; simp only [ψ, Sum.elim_inr]; omega⟩
  rw [← hψ.hasSum_iff hrange]
  exact HasSum.sum (f := F ∘ ψ) ha hb

/-- **The Jacobi form of `E8` is its lattice sum**: `J(τ, z) = ∑_{v ∈ E8} e^{πiτ|v|² + 2πi v·z}`. -/
theorem hasSum_e8TermZ (z : Fin 8 → ℂ) {τ : ℂ} (hτ : 0 < τ.im) : HasSum (e8TermZ τ z) (jacobiE8 τ z) := by
  have hF : ∀ x, ¬ RH.Thesis.PackingE8.InE8 x → e8TermZ τ z x = 0 := fun x hx ↦ by rw [e8TermZ, if_neg hx]
  have heven := ((hasSum_prod_jacobiTheta₂ z hτ).add
    (hasSum_prod_jacobiTheta₂ (fun i ↦ z i + 1 / 2) hτ)).div_const 2
  have hodd := (((hasSum_prod_jacobiTheta₂ (fun i ↦ z i + τ / 2) hτ).add
    (hasSum_prod_jacobiTheta₂ (fun i ↦ z i + τ / 2 + 1 / 2) hτ)).mul_left
      (cexp (2 * π * I * τ + π * I * ∑ i, z i))).div_const 2
  have h := hasSum_of_halves hF (heven.congr_fun fun y ↦ ?_) (hodd.congr_fun fun y ↦ ?_)
  · convert h using 1
    rw [jacobiE8]; ring
  · set S : ℤ := ∑ i, y i
    set w := cexp (2 * π * I * ∑ i, (y i : ℂ) * z i + π * I * τ * ((∑ i, y i ^ 2 : ℤ) : ℂ))
    have h2 : cexp (2 * π * I * ∑ i, (y i : ℂ) * (z i + 1 / 2) + π * I * τ * ((∑ i, y i ^ 2 : ℤ) : ℂ)) =
        cexp (π * I * (S : ℂ)) * w := by
      rw [← Complex.exp_add]; congr 1; simp only [S, Fin.sum_univ_eight]; push_cast; ring
    rw [h2, half_add_exp_pi_I_int, e8TermZ]
    simp only [inE8_two_mul]
    split_ifs
    · congr 1; simp only [Fin.sum_univ_eight]; push_cast; ring
    · rfl
  · set S : ℤ := ∑ i, y i
    set w := cexp (2 * π * I * τ + π * I * ∑ i, z i) *
      cexp (2 * π * I * ∑ i, (y i : ℂ) * (z i + τ / 2) + π * I * τ * ((∑ i, y i ^ 2 : ℤ) : ℂ))
    have h2 : cexp (2 * π * I * τ + π * I * ∑ i, z i) *
        cexp (2 * π * I * ∑ i, (y i : ℂ) * (z i + τ / 2 + 1 / 2) + π * I * τ * ((∑ i, y i ^ 2 : ℤ) : ℂ)) =
        cexp (π * I * (S : ℂ)) * w := by
      simp only [w, ← Complex.exp_add]; congr 1; simp only [S, Fin.sum_univ_eight]; push_cast; ring
    rw [mul_add, h2, half_add_exp_pi_I_int, e8TermZ]
    simp only [inE8_two_mul_add_one]
    split_ifs
    · simp only [← Complex.exp_add]; congr 1; simp only [Fin.sum_univ_eight]; push_cast; ring
    · rfl

/-! ## The isotropic direction and the weighted lattice sums -/

/-- The isotropic direction `u = (1, i, 0, …, 0)`: `Σ uᵢ² = 0`. -/
noncomputable def isoDir : Fin 8 → ℂ := ![1, I, 0, 0, 0, 0, 0, 0]

/-- `x·u = x₀ + i x₁`. -/
noncomputable def dotU (x : Fin 8 → ℤ) : ℂ := (x 0 : ℂ) + I * (x 1 : ℂ)

theorem sum_mul_isoDir (x : Fin 8 → ℤ) (w : ℂ) : ∑ i, (x i : ℂ) * (w * isoDir i) = w * dotU x := by
  simp [Fin.sum_univ_eight, isoDir, dotU]; ring

theorem isoDir_isotropic (w : ℂ) : ∑ i, (w * isoDir i) ^ 2 = 0 := by
  simp [Fin.sum_univ_eight, isoDir, mul_pow]

theorem norm_dotU_le (x : Fin 8 → ℤ) : ‖dotU x‖ ≤ |(x 0 : ℝ)| + |(x 1 : ℝ)| := by
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_intCast, Complex.norm_intCast]

open RH.Thesis.PackingE8 in
/-- The summand `(x·u)ᵏ e^{πiτ|x|²/4}` on `E8` (doubled coordinates). -/
noncomputable def harmTerm (k : ℕ) (τ : ℂ) (x : Fin 8 → ℤ) : ℂ :=
  if InE8 x then dotU x ^ k * cexp (π * I * τ * ((∑ i, x i ^ 2 : ℤ) : ℂ) / 4) else 0

/-- `∑_{x ∈ E8} (x·u)ᵏ e^{πiτ|x|²/4}`: the theta series of `E8` with the harmonic weight `(x·u)ᵏ`. -/
noncomputable def harmSum (k : ℕ) (τ : ℂ) : ℂ := ∑' x, harmTerm k τ x

/-- `e^{−πa m² + c|m|}` is summable over `ℤ` (bounded by two of Jacobi's theta terms). -/
theorem summable_gauss_exp_abs {a : ℝ} (ha : 0 < a) (c : ℝ) :
    Summable fun m : ℤ ↦ Real.exp (-π * a * m ^ 2 + c * |(m : ℝ)|) := by
  have hτ : 0 < ((a : ℂ) * I).im := by simpa using ha
  have h1 := summable_norm_iff.mpr ((summable_jacobiTheta₂_term_iff ((c / (2 * π) : ℝ) * I) (a * I)).mpr hτ)
  have h2 := summable_norm_iff.mpr ((summable_jacobiTheta₂_term_iff (-(((c / (2 * π) : ℝ) : ℂ) * I)) (a * I)).mpr hτ)
  refine Summable.of_nonneg_of_le (fun _ ↦ (Real.exp_pos _).le) (fun m ↦ ?_) (h1.add h2)
  simp only [norm_jacobiTheta₂_term]
  have e1 : -π * (m : ℝ) ^ 2 * ((a : ℂ) * I).im - 2 * π * m * (((c / (2 * π) : ℝ) : ℂ) * I).im =
      -π * a * m ^ 2 + -(c * m) := by
    simp only [Complex.mul_I_im, Complex.ofReal_re]; field_simp; ring
  have e2 : -π * (m : ℝ) ^ 2 * ((a : ℂ) * I).im - 2 * π * m * (-(((c / (2 * π) : ℝ) : ℂ) * I)).im =
      -π * a * m ^ 2 + c * m := by
    simp only [Complex.neg_im, Complex.mul_I_im, Complex.ofReal_re]; field_simp; ring
  rw [e1, e2]
  rcases abs_cases (m : ℝ) with ⟨h, -⟩ | ⟨h, -⟩
  · rw [h]; linarith [Real.exp_pos (-π * a * m ^ 2 + -(c * m))]
  · rw [h, show c * -(m : ℝ) = -(c * m) by ring]; linarith [Real.exp_pos (-π * a * m ^ 2 + c * m)]

/-- The bound `e^{−πt|x|²/4 + c(|x₀| + |x₁|)}` is summable over `ℤ⁸`. -/
theorem summable_lattice_bound {t : ℝ} (ht : 0 < t) (c : ℝ) :
    Summable fun x : Fin 8 → ℤ ↦
      Real.exp (-π * t * ((∑ i, x i ^ 2 : ℤ) : ℝ) / 4 + c * (|(x 0 : ℝ)| + |(x 1 : ℝ)|)) := by
  let cc : Fin 8 → ℝ := ![c, c, 0, 0, 0, 0, 0, 0]
  let b : Fin 8 → ℤ → ℂ := fun i m ↦ (Real.exp (-π * (t / 4) * m ^ 2 + cc i * |(m : ℝ)|) : ℂ)
  have hb : ∀ i, Summable fun m ↦ ‖b i m‖ := fun i ↦ by
    refine (summable_gauss_exp_abs (by positivity : 0 < t / 4) (cc i)).congr fun m ↦ ?_
    simp only [b, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  refine ((hasSum_prod_pi b hb).1).congr fun x ↦ ?_
  simp only [b, ← Complex.ofReal_prod, Complex.norm_real]
  rw [Real.norm_of_nonneg (Finset.prod_nonneg fun i _ ↦ (Real.exp_pos _).le), ← Real.exp_sum]
  congr 1
  simp only [Fin.sum_univ_eight, cc]
  push_cast
  simp
  ring

theorem norm_harmTerm_le (k : ℕ) (τ : ℂ) (x : Fin 8 → ℤ) :
    ‖harmTerm k τ x‖ ≤ ‖dotU x‖ ^ k * Real.exp (-π * τ.im * ((∑ i, x i ^ 2 : ℤ) : ℝ) / 4) := by
  unfold harmTerm
  split_ifs
  · have hre : (π * I * τ * ((∑ i, x i ^ 2 : ℤ) : ℂ) / 4).re = -π * τ.im * ((∑ i, x i ^ 2 : ℤ) : ℝ) / 4 := by
      rw [show (π : ℂ) * I * τ * ((∑ i, x i ^ 2 : ℤ) : ℂ) / 4 =
          ((π * ((∑ i, x i ^ 2 : ℤ) : ℝ) / 4 : ℝ) : ℂ) * (I * τ) by push_cast; ring,
        Complex.re_ofReal_mul, Complex.I_mul_re]
      ring
    rw [norm_mul, norm_pow, Complex.norm_exp, hre]
  · rw [norm_zero]; positivity

/-- The weighted lattice sum converges absolutely on `ℍ`. -/
theorem summable_harmTerm (k : ℕ) {τ : ℂ} (hτ : 0 < τ.im) : Summable (harmTerm k τ) := by
  refine Summable.of_norm_bounded ((summable_lattice_bound hτ 1).mul_left (k.factorial : ℝ)) fun x ↦ ?_
  refine (norm_harmTerm_le k τ x).trans ?_
  have hd := norm_dotU_le x
  have hpow : ‖dotU x‖ ^ k ≤ k.factorial * Real.exp (|(x 0 : ℝ)| + |(x 1 : ℝ)|) := by
    have := Real.pow_div_factorial_le_exp (‖dotU x‖) (norm_nonneg _) k
    rw [div_le_iff₀ (by positivity)] at this
    calc ‖dotU x‖ ^ k ≤ Real.exp ‖dotU x‖ * k.factorial := this
      _ ≤ Real.exp (|(x 0 : ℝ)| + |(x 1 : ℝ)|) * k.factorial := by gcongr
      _ = _ := mul_comm _ _
  calc ‖dotU x‖ ^ k * Real.exp (-π * τ.im * ((∑ i, x i ^ 2 : ℤ) : ℝ) / 4)
      ≤ (k.factorial * Real.exp (|(x 0 : ℝ)| + |(x 1 : ℝ)|)) *
          Real.exp (-π * τ.im * ((∑ i, x i ^ 2 : ℤ) : ℝ) / 4) := by gcongr
    _ = k.factorial * Real.exp (-π * τ.im * ((∑ i, x i ^ 2 : ℤ) : ℝ) / 4 + 1 * (|(x 0 : ℝ)| + |(x 1 : ℝ)|)) := by
      rw [one_mul, Real.exp_add (-π * τ.im * ((∑ i, x i ^ 2 : ℤ) : ℝ) / 4)]; ring

/-! ## The Jacobi form along `u` as a power series, and the transformation laws -/

/-- The double series `harmTerm k τ x · (πiw)ᵏ/k!` over `E8 × ℕ`. -/
noncomputable def isoG (τ w : ℂ) (p : (Fin 8 → ℤ) × ℕ) : ℂ :=
  harmTerm p.2 τ p.1 * ((π * I * w) ^ p.2 / p.2.factorial)

/-- **`J(τ, wu) = ∑ₖ (πi)ᵏ/k! · harmSum k τ · wᵏ`**: the Taylor coefficients of the Jacobi form along `u` are the
harmonic theta series. -/
theorem hasSum_jacobiE8_iso {τ : ℂ} (hτ : 0 < τ.im) (w : ℂ) :
    HasSum (fun k : ℕ ↦ (π * I) ^ k / k.factorial * harmSum k τ * w ^ k)
      (jacobiE8 τ fun i ↦ w * isoDir i) := by
  let B : (Fin 8 → ℤ) × ℕ → ℝ := fun p ↦ Real.exp (-π * τ.im * ((∑ i, p.1 i ^ 2 : ℤ) : ℝ) / 4) *
      ((π * ‖w‖ * (|(p.1 0 : ℝ)| + |(p.1 1 : ℝ)|)) ^ p.2 / p.2.factorial)
  have hB : Summable B := by
    refine (summable_prod_of_nonneg (fun p ↦ by positivity)).mpr ⟨fun x ↦ ?_, ?_⟩
    · simp only [B]; exact (Real.summable_pow_div_factorial _).mul_left _
    · refine (summable_lattice_bound hτ (π * ‖w‖)).congr fun x ↦ ?_
      have := ((NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) (π * ‖w‖ * (|(x 0 : ℝ)| + |(x 1 : ℝ)|))).mul_left
        (Real.exp (-π * τ.im * ((∑ i, x i ^ 2 : ℤ) : ℝ) / 4))).tsum_eq
      rw [this, ← Real.exp_eq_exp_ℝ, ← Real.exp_add]
  have hpiw : ‖(π : ℂ) * I * w‖ = π * ‖w‖ := by
    rw [norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
  have hGB : ∀ p, ‖isoG τ w p‖ ≤ B p := fun p ↦ by
    have h2 : ‖dotU p.1‖ * (π * ‖w‖) ≤ π * ‖w‖ * (|(p.1 0 : ℝ)| + |(p.1 1 : ℝ)|) := by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_left (norm_dotU_le _) (by positivity)
    calc ‖isoG τ w p‖ = ‖harmTerm p.2 τ p.1‖ * ((π * ‖w‖) ^ p.2 / p.2.factorial) := by
          simp only [isoG, norm_mul, norm_div, norm_pow, hpiw, Complex.norm_natCast]
      _ ≤ (‖dotU p.1‖ ^ p.2 * Real.exp (-π * τ.im * ((∑ i, p.1 i ^ 2 : ℤ) : ℝ) / 4)) *
          ((π * ‖w‖) ^ p.2 / p.2.factorial) := by gcongr; exact norm_harmTerm_le _ _ _
      _ = Real.exp (-π * τ.im * ((∑ i, p.1 i ^ 2 : ℤ) : ℝ) / 4) *
          ((‖dotU p.1‖ * (π * ‖w‖)) ^ p.2 / p.2.factorial) := by rw [mul_pow]; ring
      _ ≤ B p := by simp only [B]; gcongr
  have hG : Summable (isoG τ w) := Summable.of_norm_bounded hB hGB
  have hfx : ∀ x, HasSum (fun k ↦ isoG τ w (x, k)) (e8TermZ τ (fun i ↦ w * isoDir i) x) := by
    intro x
    simp only [isoG, harmTerm, e8TermZ, sum_mul_isoDir]
    split_ifs
    · have he := NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℂ) (π * I * (w * dotU x))
      rw [← Complex.exp_eq_exp_ℂ] at he
      rw [Complex.exp_add]
      refine (he.mul_left (cexp (π * I * τ * ((∑ i, x i ^ 2 : ℤ) : ℂ) / 4))).congr_fun fun k ↦ ?_
      rw [mul_pow, mul_pow, mul_pow]
      ring
    · simp
  have hfk : ∀ k, HasSum (fun x ↦ isoG τ w (x, k)) ((π * I) ^ k / k.factorial * harmSum k τ * w ^ k) := by
    intro k
    have h0 := (summable_harmTerm k hτ).hasSum.mul_right ((π * I * w) ^ k / k.factorial)
    have h : HasSum (fun x ↦ isoG τ w (x, k)) (harmSum k τ * ((π * I * w) ^ k / k.factorial)) :=
      h0.congr_fun fun x ↦ rfl
    rwa [show harmSum k τ * ((π * I * w) ^ k / k.factorial) = (π * I) ^ k / k.factorial * harmSum k τ * w ^ k by
      rw [mul_pow]; ring] at h
  have h1 : HasSum (fun x ↦ e8TermZ τ (fun i ↦ w * isoDir i) x) (∑' p, isoG τ w p) :=
    hG.hasSum.prod_fiberwise hfx
  have hval : ∑' p, isoG τ w p = jacobiE8 τ (fun i ↦ w * isoDir i) := h1.unique (hasSum_e8TermZ _ hτ)
  have hswap : HasSum (isoG τ w ∘ (Equiv.prodComm ℕ (Fin 8 → ℤ))) (∑' p, isoG τ w p) :=
    ((Equiv.prodComm ℕ (Fin 8 → ℤ)).hasSum_iff).mpr hG.hasSum
  rw [← hval]
  exact hswap.prod_fiberwise fun k ↦ (hfk k).congr_fun fun x ↦ rfl

/-- A power series summing to `0` at every `w` has zero coefficients. -/
theorem coeff_eq_zero_of_hasSum_zero {c : ℕ → ℂ} (hc : ∀ w : ℂ, HasSum (fun m ↦ c m * w ^ m) 0) (m : ℕ) :
    c m = 0 := by
  have hps : HasFPowerSeriesOnBall (fun _ : ℂ ↦ (0 : ℂ)) (FormalMultilinearSeries.ofScalars ℂ c) 0 1 := by
    refine ⟨?_, zero_lt_one, fun {y} _ ↦ ?_⟩
    · refine le_of_forall_lt_imp_le_of_dense fun r hr ↦ ?_
      rcases eq_or_ne r 0 with rfl | hr'
      · simp
      · lift r to NNReal using hr.ne_top
        apply FormalMultilinearSeries.le_radius_of_summable
        simpa [smul_eq_mul, norm_mul, mul_comm, mul_left_comm, mul_assoc] using
          (summable_norm_iff.mpr (hc (r : ℂ)).summable)
    · simpa [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, mul_comm] using hc y
  have h1 := congr_arg (FormalMultilinearSeries.coeff · m) hps.hasFPowerSeriesAt.eq_zero
  simp only [FormalMultilinearSeries.coeff_ofScalars] at h1
  exact h1.trans rfl

/-- Coefficients of a power series are determined by its sums. -/
theorem coeff_eq_of_hasSum {c d : ℕ → ℂ} {g : ℂ → ℂ} (hc : ∀ w, HasSum (fun m ↦ c m * w ^ m) (g w))
    (hd : ∀ w, HasSum (fun m ↦ d m * w ^ m) (g w)) (m : ℕ) : c m = d m := by
  have h := coeff_eq_zero_of_hasSum_zero (c := fun m ↦ c m - d m)
    (fun w ↦ by simpa [sub_mul] using (hc w).sub (hd w)) m
  exact sub_eq_zero.mp h

theorem im_neg_inv_pos {τ : ℂ} (hτ : 0 < τ.im) : 0 < (-1 / τ).im := by
  have hτ0 : τ ≠ 0 := fun h ↦ by simp [h] at hτ
  rw [show (-1 / τ).im = τ.im / Complex.normSq τ by simp [neg_div]]
  exact div_pos hτ (Complex.normSq_pos.mpr hτ0)

/-- **The `S` law of the harmonic theta series**: `harmSum k (−1/τ) = τ^{k+4} harmSum k τ`, from the Jacobi form's
`S` law along the isotropic direction, where `e^{πi Σ zᵢ²/τ} = 1`. -/
theorem harmSum_S (k : ℕ) {τ : ℂ} (hτ : 0 < τ.im) : harmSum k (-1 / τ) = τ ^ (k + 4) * harmSum k τ := by
  have hτ0 : τ ≠ 0 := fun h ↦ by simp [h] at hτ
  have key : ∀ w : ℂ, HasSum (fun k ↦ ((π * I) ^ k / k.factorial * harmSum k (-1 / τ) * τ⁻¹ ^ k) * w ^ k)
      (τ ^ 4 * jacobiE8 τ fun i ↦ w * isoDir i) := by
    intro w
    have h := hasSum_jacobiE8_iso (im_neg_inv_pos hτ) (w / τ)
    have hS := jacobiE8_S (fun i ↦ w * isoDir i) hτ0
    rw [isoDir_isotropic, mul_zero, zero_div, Complex.exp_zero, mul_one] at hS
    have hf : (fun i ↦ w / τ * isoDir i) = (fun i ↦ w * isoDir i / τ) := by funext i; ring
    rw [hf, hS] at h
    refine h.congr_fun fun k ↦ ?_
    rw [div_pow, inv_pow]
    ring
  have key2 : ∀ w : ℂ, HasSum (fun k ↦ (τ ^ 4 * ((π * I) ^ k / k.factorial * harmSum k τ)) * w ^ k)
      (τ ^ 4 * jacobiE8 τ fun i ↦ w * isoDir i) := fun w ↦ by
    refine ((hasSum_jacobiE8_iso hτ w).mul_left (τ ^ 4)).congr_fun fun k ↦ ?_
    ring
  have hc := coeff_eq_of_hasSum key key2 k
  have hA : (π * I) ^ k / (k.factorial : ℂ) ≠ 0 :=
    div_ne_zero (pow_ne_zero _ (mul_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) I_ne_zero))
      (Nat.cast_ne_zero.mpr k.factorial_ne_zero)
  set A := (π * I) ^ k / (k.factorial : ℂ)
  set H' := harmSum k (-1 / τ)
  have hτk : τ⁻¹ ^ k * τ ^ k = 1 := by rw [← mul_pow, inv_mul_cancel₀ hτ0, one_pow]
  calc H' = (A * H' * τ⁻¹ ^ k) * τ ^ k / A := by
        rw [show A * H' * τ⁻¹ ^ k * τ ^ k / A = H' * (τ⁻¹ ^ k * τ ^ k) * (A / A) by ring, hτk, div_self hA,
          mul_one, mul_one]
    _ = (τ ^ 4 * (A * harmSum k τ)) * τ ^ k / A := by rw [hc]
    _ = τ ^ (k + 4) * harmSum k τ := by
        rw [show τ ^ 4 * (A * harmSum k τ) * τ ^ k / A = τ ^ (k + 4) * harmSum k τ * (A / A) by ring, div_self hA,
          mul_one]

/-- **The `T` law**: `harmSum k (τ + 1) = harmSum k τ`, `E8` being even. -/
theorem harmSum_add_one (k : ℕ) (τ : ℂ) : harmSum k (τ + 1) = harmSum k τ := by
  unfold harmSum
  congr 1
  funext x
  unfold harmTerm
  split_ifs with hx
  · obtain ⟨m, hm⟩ := RH.E8Modular.eight_dvd_of_inE8 hx
    congr 1
    rw [hm]
    push_cast
    rw [show (π : ℂ) * I * (τ + 1) * (8 * (m : ℂ)) / 4 = π * I * τ * (8 * m) / 4 + (m : ℂ) * (2 * π * I) by ring,
      Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  · rfl

/-! ## `Θ_u = ∑_{v ∈ E8} (v₀ + iv₁)⁸ q^{|v|²/2}`, a cusp form of weight 12 -/

/-- `Θ_u(τ) = ∑_{v ∈ E8} (v₀ + iv₁)⁸ e^{πiτ|v|²}` (`v = x/2`). -/
noncomputable def thetaU (τ : ℂ) : ℂ := harmSum 8 τ / 256

theorem thetaU_S {τ : ℂ} (hτ : 0 < τ.im) : thetaU (-1 / τ) = τ ^ 12 * thetaU τ := by
  rw [thetaU, thetaU, harmSum_S 8 hτ]; ring

theorem thetaU_add_one (τ : ℂ) : thetaU (τ + 1) = thetaU τ := by
  rw [thetaU, thetaU, harmSum_add_one]

/-- `Θ_u` on the upper half plane. -/
noncomputable def thetaUH (τ : UpperHalfPlane) : ℂ := thetaU τ

theorem thetaUH_slash_T : thetaUH ∣[(12 : ℤ)] ModularGroup.T = thetaUH := by
  funext τ
  rw [slash_action_eq'_iff, thetaUH, thetaUH, UpperHalfPlane.modular_T_smul, UpperHalfPlane.coe_vadd]
  have h10 : ((ModularGroup.T 1 0 : ℤ) : ℂ) = 0 := by simp [ModularGroup.T]
  have h11 : ((ModularGroup.T 1 1 : ℤ) : ℂ) = 1 := by simp [ModularGroup.T]
  rw [h10, h11]
  push_cast
  rw [add_comm, thetaU_add_one]
  simp

theorem thetaUH_slash_S : thetaUH ∣[(12 : ℤ)] ModularGroup.S = thetaUH := by
  funext τ
  rw [slash_action_eq'_iff, thetaUH, thetaUH, UpperHalfPlane.modular_S_smul, UpperHalfPlane.coe_mk]
  have h10 : ((ModularGroup.S 1 0 : ℤ) : ℂ) = 1 := by simp [ModularGroup.S]
  have h11 : ((ModularGroup.S 1 1 : ℤ) : ℂ) = 0 := by simp [ModularGroup.S]
  rw [h10, h11, show (-(τ : ℂ))⁻¹ = -1 / τ by rw [inv_neg, neg_div, one_div], thetaU_S τ.im_pos]
  simp

theorem thetaUH_slash (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) : thetaUH ∣[(12 : ℤ)] γ = thetaUH :=
  SlashInvariantForm.slash_action_generators_SL2Z thetaUH_slash_S thetaUH_slash_T γ

theorem summable_harm_bound (k : ℕ) {t : ℝ} (ht : 0 < t) :
    Summable fun x : Fin 8 → ℤ ↦ ‖dotU x‖ ^ k * Real.exp (-π * t * ((∑ i, x i ^ 2 : ℤ) : ℝ) / 4) := by
  refine Summable.of_nonneg_of_le (fun x ↦ by positivity) (fun x ↦ ?_)
    ((summable_lattice_bound ht 1).mul_left (k.factorial : ℝ))
  have hpow : ‖dotU x‖ ^ k ≤ k.factorial * Real.exp (|(x 0 : ℝ)| + |(x 1 : ℝ)|) := by
    have := Real.pow_div_factorial_le_exp (‖dotU x‖) (norm_nonneg _) k
    rw [div_le_iff₀ (by positivity)] at this
    calc ‖dotU x‖ ^ k ≤ Real.exp ‖dotU x‖ * k.factorial := this
      _ ≤ Real.exp (|(x 0 : ℝ)| + |(x 1 : ℝ)|) * k.factorial := by gcongr; exact norm_dotU_le x
      _ = _ := mul_comm _ _
  calc ‖dotU x‖ ^ k * Real.exp (-π * t * ((∑ i, x i ^ 2 : ℤ) : ℝ) / 4)
      ≤ (k.factorial * Real.exp (|(x 0 : ℝ)| + |(x 1 : ℝ)|)) *
          Real.exp (-π * t * ((∑ i, x i ^ 2 : ℤ) : ℝ) / 4) := by gcongr
    _ = k.factorial * Real.exp (-π * t * ((∑ i, x i ^ 2 : ℤ) : ℝ) / 4 + 1 * (|(x 0 : ℝ)| + |(x 1 : ℝ)|)) := by
      rw [one_mul, Real.exp_add (-π * t * ((∑ i, x i ^ 2 : ℤ) : ℝ) / 4)]; ring

/-- `harmSum k` is holomorphic on the upper half plane. -/
theorem differentiableOn_harmSum (k : ℕ) : DifferentiableOn ℂ (harmSum k) {τ : ℂ | 0 < τ.im} := by
  intro τ hτ
  have hτ' : 0 < τ.im := hτ
  have hε : 0 < τ.im / 2 := by linarith
  have hU : IsOpen {w : ℂ | τ.im / 2 < w.im} := isOpen_lt continuous_const Complex.continuous_im
  have h := Complex.differentiableOn_tsum_of_summable_norm (summable_harm_bound k hε)
    (F := fun x w ↦ harmTerm k w x) (U := {w : ℂ | τ.im / 2 < w.im})
    (fun x ↦ by
      unfold harmTerm
      split_ifs
      · fun_prop
      · exact differentiableOn_const 0) hU
    (fun x w hw ↦ by
      have hQ : (0 : ℝ) ≤ ((∑ i, x i ^ 2 : ℤ) : ℝ) := by
        exact_mod_cast Finset.sum_nonneg fun i _ ↦ sq_nonneg (x i)
      have hw' : τ.im / 2 < w.im := hw
      refine (norm_harmTerm_le k w x).trans
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity))
      nlinarith [mul_nonneg (mul_nonneg Real.pi_pos.le hQ) (sub_nonneg.mpr hw'.le)])
  exact (h.differentiableAt (hU.mem_nhds (by show τ.im / 2 < τ.im; linarith))).differentiableWithinAt

open RH.Thesis.PackingE8 in
/-- The `q`-coefficients of `Θ_u`: `∑_{v ∈ E8, |v|² = 2n} (v₀ + iv₁)⁸`. -/
noncomputable def harmCoeff (n : ℕ) : ℂ :=
  ∑' x : {x : Fin 8 → ℤ | InE8 x ∧ ∑ i, x i ^ 2 = 8 * n}, (dotU x / 2) ^ 8

open RH.Thesis.PackingE8 in
/-- **The `q`-expansion of `Θ_u`**: `Θ_u(τ) = ∑ₙ harmCoeff n · qⁿ`. -/
theorem hasSum_thetaU_qExpansion {τ : ℂ} (hτ : 0 < τ.im) :
    HasSum (fun n : ℕ ↦ harmCoeff n • Function.Periodic.qParam 1 τ ^ n) (thetaU τ) := by
  let N : (Fin 8 → ℤ) → ℕ := fun x ↦ ((∑ i, x i ^ 2) / 8).toNat
  have h := ((summable_harmTerm 8 hτ).hasSum.div_const 256).tsum_fiberwise N
  refine h.congr_fun fun n ↦ ?_
  set A : Set (Fin 8 → ℤ) := {x | InE8 x ∧ ∑ i, x i ^ 2 = 8 * n} with hAdef
  have hind : (N ⁻¹' {n}).indicator (fun x ↦ harmTerm 8 τ x / 256) =
      A.indicator (fun x ↦ (dotU x / 2) ^ 8 * Function.Periodic.qParam 1 τ ^ n) := by
    funext x
    by_cases hx : InE8 x
    · obtain ⟨k, hk⟩ := RH.E8Modular.eight_dvd_of_inE8 hx
      have hk0 : 0 ≤ ∑ i, x i ^ 2 := Finset.sum_nonneg fun i _ ↦ sq_nonneg (x i)
      have hNx : N x = k.toNat := by simp [N, hk]
      have hmem : x ∈ A ↔ x ∈ N ⁻¹' {n} := by
        simp only [hAdef, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff, hNx, hk, hx, true_and]
        omega
      by_cases hA : x ∈ A
      · rw [Set.indicator_of_mem (hmem.mp hA), Set.indicator_of_mem hA, harmTerm, if_pos hx, hA.2,
          Function.Periodic.qParam, ← Complex.exp_nat_mul, div_pow]
        push_cast
        rw [show (π : ℂ) * I * τ * (8 * (n : ℂ)) / 4 = (n : ℂ) * (2 * π * I * τ / 1) by ring]
        ring
      · rw [Set.indicator_of_notMem (fun h ↦ hA (hmem.mpr h)), Set.indicator_of_notMem hA]
    · have hA : x ∉ A := fun h ↦ hx h.1
      rw [Set.indicator_of_notMem hA]
      by_cases hN : x ∈ N ⁻¹' {n}
      · rw [Set.indicator_of_mem hN, harmTerm, if_neg hx, zero_div]
      · rw [Set.indicator_of_notMem hN]
  rw [tsum_subtype (N ⁻¹' {n}) (fun x ↦ harmTerm 8 τ x / 256), hind,
    ← tsum_subtype A (fun x ↦ (dotU x / 2) ^ 8 * Function.Periodic.qParam 1 τ ^ n), tsum_mul_right, smul_eq_mul,
    harmCoeff]

/-- **`Θ_u` is a modular form of weight 12 for `SL₂(ℤ)`.** -/
noncomputable def thetaUMF : ModularForm 𝒮ℒ 12 where
  toFun := thetaUH
  slash_action_eq' A hA := by
    obtain ⟨A, rfl⟩ := hA
    exact thetaUH_slash A
  holo' := by
    rw [UpperHalfPlane.mdifferentiable_iff]
    refine DifferentiableOn.congr (f := thetaU)
      (fun z hz ↦ ((differentiableOn_harmSum 8 z hz).div_const 256)) fun z hz ↦ ?_
    simp [thetaUH, UpperHalfPlane.ofComplex_apply_of_im_pos hz]
  bdd_at_cusps' hc := by
    rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc
    rw [OnePoint.isBoundedAt_iff_forall_SL2Z hc]
    intro γ _
    rw [thetaUH_slash γ]
    exact UpperHalfPlane.isBoundedAtImInfty_of_hasSum_qExpansion one_pos
      fun τ ↦ hasSum_thetaU_qExpansion τ.im_pos

theorem thetaUMF_coeff (n : ℕ) : PowerSeries.coeff n (UpperHalfPlane.qExpansion 1 ⇑thetaUMF) = harmCoeff n :=
  (ModularFormClass.qExpansion_coeff_unique one_pos one_mem_strictPeriods_SL (f := thetaUMF)
    (fun τ ↦ hasSum_thetaU_qExpansion τ.im_pos) n).symm

/-! ## `Θ_u = 120 Δ` -/

theorem harmCoeff_zero : harmCoeff 0 = 0 := by
  unfold harmCoeff
  refine (tsum_congr fun x ↦ ?_).trans tsum_zero
  obtain ⟨-, h⟩ := x.2
  have h' : ∑ i, (x : Fin 8 → ℤ) i ^ 2 = 0 := by simpa using h
  have hx : ∀ i, (x : Fin 8 → ℤ) i = 0 := fun i ↦ by
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ sq_nonneg ((x : Fin 8 → ℤ) j))).mp h' i
      (Finset.mem_univ i)
    simpa using this
  simp [dotU, hx]

open RH.Thesis.PackingE8 in
/-- The vectors of norm 2 of `E8` are its 240 roots (doubled coordinates). -/
theorem set_norm_two_eq_roots :
    {x : Fin 8 → ℤ | InE8 x ∧ ∑ i, x i ^ 2 = 8 * ((1 : ℕ) : ℤ)} = ↑e8RootsDbl := by
  ext x
  simp only [Set.mem_ofPred_eq, e8RootsDbl, Finset.coe_union, Finset.coe_filter, Set.mem_union,
    Fintype.mem_piFinset, Finset.mem_insert, Finset.mem_singleton, Nat.cast_one, mul_one]
  constructor
  · rintro ⟨h1, h2⟩
    have hb : ∀ i, x i ^ 2 ≤ 8 := fun i ↦ by
      rw [← h2]
      exact Finset.single_le_sum (f := fun j ↦ x j ^ 2) (fun j _ ↦ sq_nonneg _) (Finset.mem_univ i)
    have hb2 : ∀ i, -2 ≤ x i ∧ x i ≤ 2 := fun i ↦ by constructor <;> nlinarith [hb i]
    have hpar := h1.1
    rcases Int.emod_two_eq_zero_or_one (x 0) with h0 | h0
    · left
      refine ⟨fun i ↦ ?_, h1, h2⟩
      have := hpar i; have := hb2 i; omega
    · right
      refine ⟨fun i ↦ ?_, h1, h2⟩
      have := hpar i; have := hb2 i; omega
  · rintro (⟨-, h1, h2⟩ | ⟨-, h1, h2⟩) <;> exact ⟨h1, h2⟩

open RH.Thesis.PackingE8 in
/-- `∑_{roots} (x₀ + ix₁)⁸ = 30720` in `ℤ[i]` (kernel computation over the 240 roots, doubled coordinates). -/
theorem sum_roots_gauss : ∑ x ∈ e8RootsDbl, (⟨x 0, x 1⟩ : GaussianInt) ^ 8 = ⟨30720, 0⟩ := by
  decide +kernel

/-- `∑_{v root of E8} (v₀ + iv₁)⁸ = 120`. -/
theorem harmCoeff_one : harmCoeff 1 = 120 := by
  unfold harmCoeff
  rw [set_norm_two_eq_roots, Finset.tsum_subtype' RH.Thesis.PackingE8.e8RootsDbl (fun x ↦ (dotU x / 2) ^ 8)]
  have hd : ∀ x : Fin 8 → ℤ, dotU x = GaussianInt.toComplex ⟨x 0, x 1⟩ := fun x ↦ by
    simp [dotU, GaussianInt.toComplex_def]; ring
  simp only [div_pow, ← Finset.sum_div, hd, ← map_pow, ← map_sum, sum_roots_gauss]
  simp [GaussianInt.toComplex_def]
  norm_num

/-- **`Θ_u = 120 Δ`**: `∑_{v ∈ E8} (v₀ + iv₁)⁸ q^{|v|²/2}` is `120` times the discriminant. -/
theorem thetaU_eq_discriminant (τ : UpperHalfPlane) : thetaU τ = 120 * ModularForm.discriminant τ := by
  have h0 : PowerSeries.coeff 0 (UpperHalfPlane.qExpansion 1 ⇑thetaUMF) = 0 := by
    rw [thetaUMF_coeff, harmCoeff_zero]
  obtain ⟨c, hc⟩ := CuspForm.exists_smul_discriminant_of_weight_eq_twelve (ModularForm.toCuspForm thetaUMF h0)
  have hfun : ⇑thetaUMF = c • ModularForm.discriminant := by
    have := congrArg (fun f : CuspForm 𝒮ℒ 12 ↦ (f : UpperHalfPlane → ℂ)) hc
    have hcoe : ⇑(ModularForm.toCuspForm thetaUMF h0) = ⇑thetaUMF := rfl
    simpa [hcoe] using this.symm
  have h1 := thetaUMF_coeff 1
  rw [hfun, harmCoeff_one] at h1
  have hsmul : UpperHalfPlane.qExpansion 1 (c • ModularForm.discriminant) =
      c • UpperHalfPlane.qExpansion 1 (ModularForm.discriminant) := by
    simpa using ModularForm.qExpansion_smul (Γ := 𝒮ℒ) (k := 12) one_pos one_mem_strictPeriods_SL c
      CuspForm.discriminant
  rw [hsmul, map_smul, ModularForm.discriminant_qExpansion_coeff_one, smul_eq_mul, mul_one] at h1
  have hτ := congrFun hfun τ
  simp only [Pi.smul_apply, smul_eq_mul] at hτ
  rw [← h1]
  exact hτ

/-- **`∑_{v ∈ E8, |v|² = 2n} (v₀ + iv₁)⁸ = 120 τ(n)`**, `τ(n)` the coefficients of `Δ`. -/
theorem harmCoeff_eq (n : ℕ) :
    harmCoeff n = 120 * PowerSeries.coeff n (UpperHalfPlane.qExpansion 1 ModularForm.discriminant) := by
  have hfun : ⇑thetaUMF = (120 : ℂ) • ModularForm.discriminant := by
    funext τ
    exact thetaU_eq_discriminant τ
  rw [← thetaUMF_coeff, hfun]
  have hsmul : UpperHalfPlane.qExpansion 1 ((120 : ℂ) • ModularForm.discriminant) =
      (120 : ℂ) • UpperHalfPlane.qExpansion 1 (ModularForm.discriminant) := by
    simpa using ModularForm.qExpansion_smul (Γ := 𝒮ℒ) (k := 12) one_pos one_mem_strictPeriods_SL (120 : ℂ)
      CuspForm.discriminant
  rw [hsmul, map_smul, smul_eq_mul]

/-! ## On DLadder's lattice (Gram coordinates) -/

open RH.E8Absorption RH.DLadder in
/-- `|Φ v|² = 4 vᵀE₈v` in the form used here. -/
theorem sum_sq_Φ (v : Fin 8 → ℤ) : ∑ i, Φ v i ^ 2 = 4 * Qi v := nrm_Φ v

open RH.E8Absorption in
/-- Summing a function supported on `E8` (doubled coordinates) over DLadder's `ℤ⁸` through `Φ`. -/
theorem tsum_Φ {f : (Fin 8 → ℤ) → ℂ} (hf : ∀ x, ¬ RH.Thesis.PackingE8.InE8 x → f x = 0) :
    ∑' v, f (Φ v) = ∑' x, f x := by
  refine (Function.LeftInverse.injective Ψ_Φ).tsum_eq fun x hx ↦ ?_
  have hE : RH.Thesis.PackingE8.InE8 x := by
    by_contra h
    exact hx (hf x h)
  exact ⟨Ψ x, Φ_Ψ hE⟩

open RH.E8Absorption RH.DLadder in
/-- **The two routes agree on the lattice**: DLadder's `Θ(τ) = ∑_{v ∈ ℤ⁸} e^{πiτ vᵀE₈v}` is Jacobi's
`½(θ₂⁸ + θ₃⁸ + θ₄⁸)`. -/
theorem ThetaE8c_eq_thE8 {τ : ℂ} (hτ : 0 < τ.im) : ThetaE8c τ = RH.E8Modular.thE8 τ := by
  rw [← (RH.E8Modular.hasSum_e8Term hτ).tsum_eq,
    ← tsum_Φ (f := RH.E8Modular.e8Term τ) fun x hx ↦ by rw [RH.E8Modular.e8Term, if_neg hx], ThetaE8c]
  refine tsum_congr fun v ↦ ?_
  rw [RH.E8Modular.e8Term, if_pos (show RH.Thesis.PackingE8.InE8 (Φ v) from Φ_isE8 v), sum_sq_Φ]
  push_cast
  ring_nf

open RH.E8Absorption RH.DLadder in
/-- On DLadder's lattice: `Θ_u(τ) = ∑_{v ∈ ℤ⁸} (((Φv)₀ + i(Φv)₁)/2)⁸ e^{πiτ vᵀE₈v}`, the weight `(Φv/2 · u)⁸` on
DLadder's `ThetaE8c`. -/
noncomputable def thetaUDL (τ : ℂ) : ℂ :=
  ∑' v : Fin 8 → ℤ, (dotU (Φ v) / 2) ^ 8 * cexp (π * I * (Qi v : ℂ) * τ)

open RH.E8Absorption RH.DLadder in
theorem thetaUDL_eq (τ : ℂ) : thetaUDL τ = thetaU τ := by
  rw [thetaU, harmSum, ← tsum_div_const,
    ← tsum_Φ (f := fun x ↦ harmTerm 8 τ x / 256) fun x hx ↦ by rw [harmTerm, if_neg hx, zero_div], thetaUDL]
  refine tsum_congr fun v ↦ ?_
  rw [harmTerm, if_pos (show RH.Thesis.PackingE8.InE8 (Φ v) from Φ_isE8 v), sum_sq_Φ, div_pow]
  push_cast
  ring_nf

open RH.E8Absorption RH.DLadder in
/-- **`Δ` as a harmonic theta series of DLadder's `E8`**:
`∑_{v ∈ ℤ⁸} (((Φv)₀ + i(Φv)₁)/2)⁸ e^{πiτ vᵀE₈v} = 120 Δ(τ)`. -/
theorem thetaUDL_eq_discriminant (τ : UpperHalfPlane) : thetaUDL τ = 120 * ModularForm.discriminant τ := by
  rw [thetaUDL_eq, thetaU_eq_discriminant]

open RH.E8Absorption RH.DLadder in
/-- The vectors of `vᵀE₈v = 2n` in Gram coordinates are the vectors of norm `2n` of `E8` in doubled coordinates. -/
def fibreEquiv (n : ℕ) :
    {v : Fin 8 → ℤ // Qi v = 2 * n} ≃ {x : Fin 8 → ℤ | RH.Thesis.PackingE8.InE8 x ∧ ∑ i, x i ^ 2 = 8 * n} where
  toFun v := ⟨Φ v.1, Φ_isE8 v.1, by rw [sum_sq_Φ, v.2]; ring⟩
  invFun x := ⟨Ψ x.1, by
    have h := sum_sq_Φ (Ψ x.1)
    rw [Φ_Ψ x.2.1, x.2.2] at h
    omega⟩
  left_inv v := Subtype.ext (Ψ_Φ v.1)
  right_inv x := Subtype.ext (Φ_Ψ x.2.1)

open RH.E8Absorption RH.DLadder in
/-- **`∑_{vᵀE₈v = 2n} (((Φv)₀ + i(Φv)₁)/2)⁸ = 120 τ(n)`** on DLadder's lattice. -/
theorem harmCoeffDL_eq (n : ℕ) :
    ∑' v : {v : Fin 8 → ℤ // Qi v = 2 * n}, (dotU (Φ v.1) / 2) ^ 8 =
      120 * PowerSeries.coeff n (UpperHalfPlane.qExpansion 1 ModularForm.discriminant) := by
  rw [← harmCoeff_eq, harmCoeff]
  exact (fibreEquiv n).tsum_eq (fun x ↦ (dotU x.1 / 2) ^ 8)

end RH.E8Harmonic
