import Mathlib

/-!
# The octic part of the degree-4 twin count: correlation sums over `𝔽_q`

Tom, 2026-12-30: "Derive and prove X. Reduce U₄ and R₁+R₂ to Jacobi sums by hand, then build the Lean".

For `q ≡ 1 mod 4` the χ₄-part of the degree-4 twin count is the sum
`U₄ᶜ = Σ_{z ∈ K, κ ≠ 0} χ₄(κ) χ̄₄(1 − 2 Im z) χ_K((1 − κz²)(1 − κ(z − ι)²))`. With `m² = κ` and `w = mz` it becomes a correlation of
`F(x, t) = χ_K(1 − (x + tι)²)` along vertical and horizontal lines, and `F(x, t) = 𝓛(x², νt²)` with
`𝓛(B, P) = χ(λ(B, P, 1))`, `λ(B, P, 1) = (1 − B − P)² − 4BP` the Källén form, symmetric in `(B, P, 1)`. Splitting by quadratic
character, `c U₄ᶜ = −2 S₀₁₀ + S₁₀₀ + S₁₁₁` with

  `S_{jkl} = Σ_{B, P, P'} χ(B)ʲ χ(P)ᵏ χ(P')ˡ χ̄₄(P' − P) 𝓛(B, P) 𝓛(B, P')`.

This file proves the pieces over `𝔽_q` alone, for every finite field of odd characteristic with a character `χ₄`,
`χ₄² = χ` (so `q ≡ 1 mod 4`); `J(φ, φ') = Σ_x φ(x) φ'(1 − x)` is Mathlib's `jacobiSum`.

* **The root parametrization** (`sum_L`): `1 + 𝓛(B, P)` is the number of roots on `ℙ¹` of the binary form
  `B X² + (1 − B − P) XY + P Y²`, which has `f(1, 1) = 1`. Its finite roots `r ≠ 1` satisfy `P = B r + r/(r − 1)`, so
  `Σ_P 𝓛(B, P) g(P) = Σ_{r ≠ 1} g(B r + r/(r − 1)) − [B ≠ 0] Σ_P g(P)`. After it every sum is linear and collapses to
  two-point Jacobi sums (`sum_two_point`: `Σ_x φ(x) φ'(a x + b) = φ(−b/a) φ'(b) J(φ, φ')`).
* **`S010`**: `S₀₁₀ = J(χ, χ̄₄) J(χ̄₄, χ̄₄) J(χ, χ₄)`. Root-parametrize `P'` by `B`, then `B` by `P`; the `P`-sum is one
  Jacobi sum (`sum_qc_psi_inv`), the remaining `(r', ρ)`-sum two more (`rho_sum`, `r_sum`).
* **`S100`**: `S₁₀₀ = 0`.
* **`S011`**: `S₀₁₁ = χ₄(−1) J(χ₄, χ₄) Ω`, `Ω = Σ_{ρ, s} χ(ρ) χ̄₄(ρ − 1) χ̄₄(s) χ₄(s − 1) χ₄(s − ρ)`. With `P' = ρP`, both
  conics are parametrized in the `B`-direction (`Z_eq_fst`), `P = (σ − τ)/((σ − ρτ)(σ − 1)(τ − 1))`, and `σ = τ s` makes the
  `τ`-sum a Jacobi sum (`Z_eq`).
* **`Omega_eq_Mp`**: `Ω = χ₄(4) M'`, `M' = Σ_{α, β} χ₄(αβ) χ̄₄((α + β)(1 + αβ))`. This is a finite-field Dixon sum
  `₃F₂(¼, ½, ½; ¾, ¾; 1)`: `ρ = s x` symmetrizes it (`Omega_sym`), the quadratic covers `s = σ²`, `x = ξ²` and the Cayley
  map `σ = (1 − α)/(1 + α)` (`Hf_cay`) give `M'`, and the boundary terms cancel by the duplication formula
  **`jacobi_dup`**: `J(φ, φ) = φ̄(4) J(φ, χ)`, with `χ₄(4) = χ̄₄(4) = χ(2)` (`psi_four`).
* **`Mp_eq`** (octic): for `χ₈` with `χ₈² = χ₄` (so `q ≡ 1 mod 8`), `M' = J(χ₈, χ̄₄)² + J(χ₈⁵, χ̄₄)²`, by `β = αγ` and the
  **octic lift** `Σ_α χ₄(α) f(α²) = Σ_t (χ₈(t) + χ₈⁵(t)) f(t)` (`octic_lift`). Hence **`S011_octic`**.

* **`U4c_eq`, `U4c_S`** (`U₄ᶜ` in coordinates, `K = 𝔽_q(√ν)`, `z = a + bι`): `Σ_κ = ½(Σ_m [κ = m²] + Σ_m [κ = νm²])`
  and `w = mz` give `2 U₄ᶜ = V − χ₄(ν) H`, the vertical and horizontal correlations of `𝓛(x², νt²) = χ_K(1 − (x + tι)²)`
  with kernel `χ̄₄(t'² − t²)`; then `V = χ₄(ν) C(+, −)`, `H = C(−, +)` (`Vs_C`, `Hs_C`), and
  `U₄ᶜ = χ₄(ν)(S₁₁₁ − (1 + χ₄(−1)) S₀₁₀ + S₁₀₀)`.
* **`D_eq`, `T_eq`, `R12_eq`** (the `R₁ + R₂` side): `D(χ₄) = Σ_{B, P} χ₄(B) χ(P) 𝓛(B, P) = J(χ₄, χ)²`;
  `T(μ) = Σ_{a, b} χ(b) 𝓛(μa², μνb²) = χ̄₄(μν)(χ(μ) J(χ₄, χ)² − J(χ̄₄, χ)²)`; and
  `R₁ + R₂ = −Σ_μ (χ(μ + ν) + χ(ν − μ)) T(μ) = (1 + χ₄(−1))(J(χ₄, χ)³ + J(χ̄₄, χ)³)`.

`J(χ₈, χ̄₄)² + J(χ₈⁵, χ̄₄)² = χ̄₄(4)(J(χ₈, χ₈³)² + J(χ₈⁵, χ₈⁷)²)` is the trace `A = a_q(8.3.d.a)` of the weight-3 CM form for
`ℚ(√−2)`; for prime `q = c² + 2d²`, `A = 2(c² − 2d²)`. The degree-4 twin count's χ₄-part is then
`X = 2(q + 1)π̄ − (2 + A)π` with `π = −J(χ₄, χ₄)`, checked numerically in 22 fields. `S₁₁₁ = AJ + 2J̄³` and `X` are proved in
`QuarticOctic.lean` (`S111_octic`, `chi4_part`), through the cubic Selberg sum.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

open Finset

namespace RH.TwinPrime.Octic

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

/-- The Källén form `λ(B, P, 1) = (1 − B − P)² − 4BP`. -/
def kal (B P : F) : F := (1 - B - P) ^ 2 - 4 * B * P

theorem kal_comm (B P : F) : kal B P = kal P B := by unfold kal; ring

/-- The quadratic character with values in `ℂ`. -/
abbrev qc (F : Type) [Field F] [Fintype F] [DecidableEq F] : MulChar F ℂ :=
  (quadraticChar F).ringHomComp (Int.castRingHom ℂ)

theorem qc_apply (a : F) : qc F a = (quadraticChar F a : ℂ) := rfl

/-- `𝓛(B, P) = χ(λ(B, P, 1))`. -/
def L (B P : F) : ℂ := qc F (kal B P)

theorem L_comm (B P : F) : L B P = L P B := by unfold L; rw [kal_comm]

variable (hF : ringChar F ≠ 2)
include hF

theorem two_ne_zero' : (2 : F) ≠ 0 := Ring.two_ne_zero hF

/-- `#{r : r² = a}`, from Mathlib's `quadraticChar_card_sqrts`. -/
theorem card_sqrt (a : F) : ((univ.filter fun y : F => y ^ 2 = a).card : ℤ) = 1 + quadraticChar F a := by
  have h := quadraticChar_card_sqrts hF a
  rw [Set.toFinset_ofPred] at h
  rw [h, add_comm]

/-- **The quadratic root count**: `#{r : a r² + b r + c = 0} = 1 + χ(b² − 4ac)` for `a ≠ 0`. -/
theorem card_quad_roots {a : F} (ha : a ≠ 0) (b c : F) :
    ((univ.filter fun r : F => a * r ^ 2 + b * r + c = 0).card : ℤ) = 1 + quadraticChar F (b ^ 2 - 4 * a * c) := by
  have h2 := two_ne_zero' hF
  have hb : Function.Bijective fun r : F => 2 * a * r + b :=
    Finite.injective_iff_bijective.1 fun r s h => by
      have : 2 * a * r = 2 * a * s := add_right_cancel h
      exact mul_left_cancel₀ (mul_ne_zero h2 ha) this
  rw [← card_sqrt hF]
  congr 1
  apply Finset.card_bij (fun r _ => 2 * a * r + b)
  · intro r hr
    simp only [mem_filter, mem_univ, true_and] at hr ⊢
    linear_combination (4 * a) * hr
  · intro r _ s _ h
    exact hb.1 h
  · intro y hy
    simp only [mem_filter, mem_univ, true_and] at hy
    obtain ⟨r, rfl⟩ := hb.2 y
    refine ⟨r, ?_, rfl⟩
    simp only [mem_filter, mem_univ, true_and]
    have h4a : (4 * a : F) ≠ 0 := mul_ne_zero (by
      have : (4 : F) = 2 * 2 := by norm_num
      rw [this]; exact mul_ne_zero h2 h2) ha
    apply mul_left_cancel₀ h4a
    linear_combination hy

/-- `B r + r/(r − 1) = P ↔ B r² + (1 − B − P) r + P = 0` for `r ≠ 1`. -/
theorem param_iff {B P r : F} (hr : r ≠ 1) :
    B * r + r / (r - 1) = P ↔ B * r ^ 2 + (1 - B - P) * r + P = 0 := by
  have hr' : r - 1 ≠ 0 := sub_ne_zero.2 hr
  rw [show B * r + r / (r - 1) = (B * r * (r - 1) + r) / (r - 1) by field_simp, div_eq_iff hr']
  constructor
  · intro h; linear_combination h
  · intro h; linear_combination h

/-- For `B ≠ 0`: `#{r ≠ 1 : B r + r/(r − 1) = P} = 1 + χ(λ(B, P, 1))`. -/
theorem card_param {B : F} (hB : B ≠ 0) (P : F) :
    (((univ.erase (1 : F)).filter fun r => B * r + r / (r - 1) = P).card : ℤ) = 1 + quadraticChar F (kal B P) := by
  have hset : ((univ.erase (1 : F)).filter fun r => B * r + r / (r - 1) = P) =
      univ.filter fun r : F => B * r ^ 2 + (1 - B - P) * r + P = 0 := by
    ext r
    simp only [mem_filter, mem_erase, mem_univ, and_true, true_and]
    constructor
    · rintro ⟨hr, h⟩
      exact (param_iff hF hr).1 h
    · intro h
      have hr : r ≠ 1 := by
        rintro rfl
        have : (1 : F) = 0 := by linear_combination h
        exact one_ne_zero this
      exact ⟨hr, (param_iff hF hr).2 h⟩
  rw [hset, card_quad_roots hF hB]
  unfold kal
  congr 2

/-- **The root parametrization**, `B ≠ 0`: `Σ_P 𝓛(B, P) g(P) = Σ_{r ≠ 1} g(B r + r/(r − 1)) − Σ_P g(P)`. -/
theorem sum_L_mul {B : F} (hB : B ≠ 0) (g : F → ℂ) :
    ∑ P, L B P * g P = ∑ r ∈ univ.erase (1 : F), g (B * r + r / (r - 1)) - ∑ P, g P := by
  have h := Finset.sum_fiberwise_of_maps_to (s := univ.erase (1 : F)) (t := univ)
    (g := fun r => B * r + r / (r - 1)) (fun _ _ => mem_univ _) (fun r => g (B * r + r / (r - 1)))
  rw [← h, eq_sub_iff_add_eq, ← sum_add_distrib]
  refine sum_congr rfl fun P _ => ?_
  rw [sum_congr rfl fun r hr => by rw [(mem_filter.1 hr).2], sum_const, nsmul_eq_mul]
  have hc := card_param hF hB P
  have hc' : ((((univ.erase (1 : F)).filter fun r => B * r + r / (r - 1) = P).card : ℕ) : ℂ) =
      1 + (quadraticChar F (kal B P) : ℂ) := by exact_mod_cast hc
  rw [hc', L, qc_apply]
  ring

omit hF in
theorem L_zero (P : F) : L 0 P = if P = 1 then 0 else 1 := by
  unfold L kal
  rw [qc_apply]
  split_ifs with h
  · subst h; simp
  · have : (1 - P : F) ≠ 0 := sub_ne_zero.2 (Ne.symm h)
    rw [show (1 - 0 - P) ^ 2 - 4 * 0 * P = (1 - P) ^ 2 by ring, quadraticChar_sq_one' this]
    simp

/-- `r ↦ r/(r − 1)` is an involution of `𝔽_q ∖ {1}`. -/
theorem div_sub_one_ne_one {r : F} (hr : r ≠ 1) : r / (r - 1) ≠ 1 := by
  have hr' : r - 1 ≠ 0 := sub_ne_zero.2 hr
  rw [Ne, div_eq_iff hr', one_mul]
  intro h
  have : (1 : F) = 0 := by linear_combination h
  exact one_ne_zero this

theorem div_sub_one_invol {r : F} (hr : r ≠ 1) : r / (r - 1) / (r / (r - 1) - 1) = r := by
  have hr' : r - 1 ≠ 0 := sub_ne_zero.2 hr
  have h1 : r / (r - 1) - 1 = 1 / (r - 1) := by field_simp; ring
  rw [h1]
  field_simp

/-- **The root parametrization**, `B = 0`: `Σ_P 𝓛(0, P) g(P) = Σ_{r ≠ 1} g(r/(r − 1))`. -/
theorem sum_L_zero (g : F → ℂ) :
    ∑ P, L 0 P * g P = ∑ r ∈ univ.erase (1 : F), g (r / (r - 1)) := by
  have h1 : ∑ P, L 0 P * g P = ∑ P ∈ univ.erase (1 : F), g P := by
    rw [← sum_erase_add _ _ (mem_univ (1 : F)), L_zero, if_pos rfl, zero_mul, add_zero]
    refine sum_congr rfl fun P hP => ?_
    rw [L_zero, if_neg (ne_of_mem_erase hP), one_mul]
  rw [h1]
  refine sum_nbij' (fun r => r / (r - 1)) (fun r => r / (r - 1)) ?_ ?_ ?_ ?_ ?_
  · intro r hr; exact mem_erase.2 ⟨div_sub_one_ne_one hF (ne_of_mem_erase hr), mem_univ _⟩
  · intro r hr; exact mem_erase.2 ⟨div_sub_one_ne_one hF (ne_of_mem_erase hr), mem_univ _⟩
  · intro r hr; exact div_sub_one_invol hF (ne_of_mem_erase hr)
  · intro r hr; exact div_sub_one_invol hF (ne_of_mem_erase hr)
  · intro r hr; rw [div_sub_one_invol hF (ne_of_mem_erase hr)]

/-- **The root parametrization**, both cases. -/
theorem sum_L (B : F) (g : F → ℂ) :
    ∑ P, L B P * g P = ∑ r ∈ univ.erase (1 : F), g (B * r + r / (r - 1)) - if B = 0 then 0 else ∑ P, g P := by
  by_cases hB : B = 0
  · subst hB
    rw [if_pos rfl, sub_zero, sum_L_zero hF]
    simp
  · rw [if_neg hB, sum_L_mul hF hB]

omit hF in
/-- **The two-point sum**: `Σ_x φ(x) φ'(a x + b) = φ(−b/a) φ'(b) J(φ, φ')` for `a, b ≠ 0`. -/
theorem sum_two_point (φ φ' : MulChar F ℂ) {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) :
    ∑ x, φ x * φ' (a * x + b) = φ (-b / a) * φ' b * jacobiSum φ φ' := by
  have hc : -b / a ≠ 0 := div_ne_zero (neg_ne_zero.2 hb) ha
  have he : Function.Bijective fun t : F => -b / a * t :=
    Finite.injective_iff_bijective.1 fun s t h => mul_left_cancel₀ hc h
  rw [← Fintype.sum_bijective _ he (fun t => φ (-b / a * t) * φ' (a * (-b / a * t) + b))
    (fun x => φ x * φ' (a * x + b)) fun _ => rfl, jacobiSum, mul_sum]
  refine sum_congr rfl fun t _ => ?_
  have : a * (-b / a * t) + b = b * (1 - t) := by field_simp; ring
  rw [this, map_mul, map_mul]
  ring

omit hF in
/-- `Σ_x φ(a x + b) = 0` for `φ ≠ 1`, `a ≠ 0`. -/
theorem sum_affine (φ : MulChar F ℂ) (hφ : φ ≠ 1) {a : F} (ha : a ≠ 0) (b : F) : ∑ x, φ (a * x + b) = 0 := by
  have he : Function.Bijective fun x : F => a * x + b :=
    Finite.injective_iff_bijective.1 fun s t h => mul_left_cancel₀ ha (add_right_cancel h)
  rw [Fintype.sum_bijective _ he (fun x => φ (a * x + b)) φ fun _ => rfl]
  exact MulChar.sum_eq_zero_of_ne_one hφ

omit hF in
@[simp] theorem mulChar_apply_zero (χ : MulChar F ℂ) : χ (0 : F) = 0 := MulChar.map_zero χ

/-! ## The quartic character -/

section Quartic

variable (ψ : MulChar F ℂ) (hψ : ψ ^ 2 = qc F)
include hψ

omit hF hψ in
theorem qc_sq_eq_one : qc F ^ 2 = 1 := by
  ext a
  rw [MulChar.pow_apply' _ two_ne_zero, MulChar.one_apply_coe, qc_apply]
  exact_mod_cast quadraticChar_sq_one (Units.ne_zero a)

omit hF in
theorem psi_pow_four : ψ ^ 4 = 1 := by
  rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, hψ, qc_sq_eq_one]

omit hF in
theorem qc_mul_psi_inv : qc F * ψ⁻¹ = ψ := by
  rw [← hψ, sq, mul_assoc, mul_inv_cancel, mul_one]

omit hF in
theorem qc_mul_psi : qc F * ψ = ψ⁻¹ := by
  rw [← hψ, eq_inv_iff_mul_eq_one, ← pow_succ, ← pow_succ]
  simpa using psi_pow_four ψ hψ

omit hF in
theorem qc_neg_one : qc F (-1) = 1 := by
  rw [← hψ, MulChar.pow_apply' _ two_ne_zero, sq, ← map_mul]
  simp

omit hψ in
theorem qc_ne_one : qc F ≠ 1 := by
  intro h
  obtain ⟨a, ha⟩ := quadraticChar_exists_neg_one hF
  have h1 : qc F a = 1 := by
    rw [h]
    exact MulChar.one_apply (Ne.isUnit (fun h0 => by rw [h0, MulChar.map_zero] at ha; exact absurd ha (by decide)))
  rw [qc_apply, ha] at h1
  norm_num at h1

theorem psi_ne_one : ψ ≠ 1 := by
  intro h
  apply qc_ne_one hF
  rw [← hψ, h, one_pow]

theorem psi_inv_ne_one : ψ⁻¹ ≠ 1 := by
  intro h
  exact psi_ne_one hF ψ hψ (inv_eq_one.1 h)

omit hF hψ in
theorem qc_inv_apply (a : F) : qc F a⁻¹ = qc F a := by
  by_cases ha : a = 0
  · rw [ha, inv_zero]
  rw [qc_apply, qc_apply, show a⁻¹ = a * (a⁻¹) ^ 2 by field_simp, map_mul,
    quadraticChar_sq_one' (inv_ne_zero ha), mul_one]

omit hF hψ in
theorem psi_div (a b : F) : ψ (a / b) = ψ a * ψ⁻¹ b := by
  rw [div_eq_mul_inv, map_mul, MulChar.inv_apply']

/-- **The single Jacobi sum in `P`**: `Σ_P χ(P) χ̄₄(α P + γ) = χ(α) χ₄(γ) J(χ, χ̄₄)` for all `α, γ`. -/
theorem sum_qc_psi_inv (α γ : F) :
    ∑ P, qc F P * ψ⁻¹ (α * P + γ) = qc F α * ψ γ * jacobiSum (qc F) ψ⁻¹ := by
  by_cases hα : α = 0
  · subst hα
    simp only [zero_mul, zero_add, MulChar.map_zero, zero_mul]
    rw [← sum_mul, MulChar.sum_eq_zero_of_ne_one (qc_ne_one hF), zero_mul]
  by_cases hγ : γ = 0
  · subst hγ
    simp only [add_zero, MulChar.map_zero, mul_zero, zero_mul]
    have : ∀ P, qc F P * ψ⁻¹ (α * P) = ψ⁻¹ α * (qc F * ψ⁻¹) P := by
      intro P; rw [MulChar.mul_apply, map_mul]; ring
    rw [sum_congr rfl fun P _ => this P, ← mul_sum, qc_mul_psi_inv ψ hψ,
      MulChar.sum_eq_zero_of_ne_one (psi_ne_one hF ψ hψ), mul_zero]
  rw [sum_two_point (qc F) ψ⁻¹ hα hγ]
  rw [show -γ / α = (-1) * γ * α⁻¹ by ring, map_mul, map_mul, qc_neg_one ψ hψ, qc_inv_apply, one_mul]
  have : qc F γ * ψ⁻¹ γ = ψ γ := by rw [← MulChar.mul_apply, qc_mul_psi_inv ψ hψ]
  linear_combination (qc F α * jacobiSum (qc F) ψ⁻¹) * this

omit hF hψ in
theorem qc_inv_eq : (qc F)⁻¹ = qc F := inv_eq_of_mul_eq_one_right (by rw [← sq, qc_sq_eq_one])

omit hF in
theorem psi_inv_sq : ψ⁻¹ * ψ⁻¹ = qc F := by
  rw [← mul_inv, ← sq, hψ, qc_inv_eq]

omit hF in
theorem psi_inv_mul_psi_apply (a : F) (ha : a ≠ 0) : ψ⁻¹ a * ψ a = 1 := by
  rw [← MulChar.mul_apply, inv_mul_cancel, MulChar.one_apply (Ne.isUnit ha)]

/-- **The `ρ`-sum**: `Σ_ρ χ̄₄(r'ρ − 1) χ̄₄(ρ − 1) = χ̄₄(−1) χ(r' − 1) χ₄(r') J(χ̄₄, χ̄₄)`, for every `r'`. -/
theorem rho_sum (r' : F) :
    ∑ ρ, ψ⁻¹ (r' * ρ - 1) * ψ⁻¹ (ρ - 1) = ψ⁻¹ (-1) * qc F (r' - 1) * ψ r' * jacobiSum ψ⁻¹ ψ⁻¹ := by
  by_cases h0 : r' = 0
  · subst h0
    simp only [zero_mul, zero_sub, MulChar.map_zero, mul_zero, zero_mul]
    rw [← mul_sum]
    have := sum_affine ψ⁻¹ (psi_inv_ne_one hF ψ hψ) one_ne_zero (-1)
    simp only [one_mul, ← sub_eq_add_neg] at this
    rw [this, mul_zero]
  by_cases h1 : r' = 1
  · subst h1
    simp only [one_mul, sub_self, MulChar.map_zero, mul_zero, zero_mul]
    have : ∀ ρ : F, ψ⁻¹ (ρ - 1) * ψ⁻¹ (ρ - 1) = qc F (1 * ρ + -1) := by
      intro ρ; rw [← MulChar.mul_apply, psi_inv_sq ψ hψ]; ring_nf
    rw [sum_congr rfl fun ρ _ => this ρ, sum_affine (qc F) (qc_ne_one hF) one_ne_zero]
  have hb : r' - 1 ≠ 0 := sub_ne_zero.2 h1
  have he : Function.Bijective fun u : F => u + 1 :=
    Finite.injective_iff_bijective.1 fun s t h => add_right_cancel h
  rw [← Fintype.sum_bijective _ he (fun u => ψ⁻¹ (r' * (u + 1) - 1) * ψ⁻¹ (u + 1 - 1))
    (fun ρ => ψ⁻¹ (r' * ρ - 1) * ψ⁻¹ (ρ - 1)) fun _ => rfl]
  have : ∀ u : F, ψ⁻¹ (r' * (u + 1) - 1) * ψ⁻¹ (u + 1 - 1) = ψ⁻¹ u * ψ⁻¹ (r' * u + (r' - 1)) := by
    intro u; ring_nf
  rw [sum_congr rfl fun u _ => this u, sum_two_point ψ⁻¹ ψ⁻¹ h0 hb]
  rw [show -(r' - 1) / r' = (-1) * (r' - 1) * r'⁻¹ by ring, map_mul, map_mul, MulChar.inv_apply' ψ r'⁻¹, inv_inv]
  have hsq : ψ⁻¹ (r' - 1) * ψ⁻¹ (r' - 1) = qc F (r' - 1) := by rw [← MulChar.mul_apply, psi_inv_sq ψ hψ]
  linear_combination (ψ⁻¹ (-1) * ψ r' * jacobiSum ψ⁻¹ ψ⁻¹) * hsq

/-- **The `r'`-sum**: `Σ_{r'} χ₄(r') χ̄₄(r' − 1) · χ̄₄(−1) χ(r' − 1) χ₄(r') J(χ̄₄, χ̄₄) = J(χ̄₄, χ̄₄) J(χ, χ₄)`. -/
theorem r_sum :
    ∑ r', ψ r' * ψ⁻¹ (r' - 1) * (ψ⁻¹ (-1) * qc F (r' - 1) * ψ r' * jacobiSum ψ⁻¹ ψ⁻¹) =
      jacobiSum ψ⁻¹ ψ⁻¹ * jacobiSum (qc F) ψ := by
  have h1 : ∀ r' : F, ψ r' * ψ⁻¹ (r' - 1) * (ψ⁻¹ (-1) * qc F (r' - 1) * ψ r' * jacobiSum ψ⁻¹ ψ⁻¹) =
      ψ⁻¹ (-1) * jacobiSum ψ⁻¹ ψ⁻¹ * (ψ (-1) * (qc F r' * ψ (1 - r'))) := by
    intro r'
    have e1 : ψ r' * ψ r' = qc F r' := by rw [← MulChar.mul_apply, ← sq, hψ]
    have e2 : ψ⁻¹ (r' - 1) * qc F (r' - 1) = ψ (r' - 1) := by
      rw [mul_comm, ← MulChar.mul_apply, qc_mul_psi_inv ψ hψ]
    have e3 : ψ (r' - 1) = ψ (-1) * ψ (1 - r') := by rw [← map_mul]; ring_nf
    linear_combination (ψ⁻¹ (-1) * jacobiSum ψ⁻¹ ψ⁻¹) *
      (ψ⁻¹ (r' - 1) * qc F (r' - 1) * e1 + qc F r' * e2 + qc F r' * e3)
  rw [sum_congr rfl fun r' _ => h1 r', ← mul_sum, ← mul_sum, ← jacobiSum]
  have : ψ⁻¹ (-1) * ψ (-1) = 1 := psi_inv_mul_psi_apply ψ hψ (-1) (neg_ne_zero.2 one_ne_zero)
  linear_combination (jacobiSum ψ⁻¹ ψ⁻¹ * jacobiSum (qc F) ψ) * this

/-! ## `S₀₁₀` -/

/-- Step A: `Σ_{P'} 𝓛(B, P') χ̄₄(P' − P) = Σ_{r ≠ 1} χ̄₄(B r + r/(r − 1) − P)`. -/
theorem inner_P' (B P : F) :
    ∑ P', L B P' * ψ⁻¹ (P' - P) = ∑ r ∈ univ.erase (1 : F), ψ⁻¹ (B * r + r / (r - 1) - P) := by
  rw [sum_L hF B (fun P' => ψ⁻¹ (P' - P))]
  have h0 : ∑ P', ψ⁻¹ (P' - P) = 0 := by
    have := sum_affine ψ⁻¹ (psi_inv_ne_one hF ψ hψ) one_ne_zero (-P)
    simpa [sub_eq_add_neg] using this
  split_ifs <;> simp [h0]

/-- Step C: `Σ_B 𝓛(B, P) χ̄₄(r' B + c) = Σ_{ρ ≠ 1} χ̄₄(r'(Pρ + ρ/(ρ − 1)) + c) − [r' = 0] q χ̄₄(c)` for `P ≠ 0`. -/
theorem inner_B {P : F} (hP : P ≠ 0) (r' c : F) :
    ∑ B, L B P * ψ⁻¹ (r' * B + c) =
      ∑ ρ ∈ univ.erase (1 : F), ψ⁻¹ (r' * (P * ρ + ρ / (ρ - 1)) + c) -
        if r' = 0 then (Fintype.card F : ℂ) * ψ⁻¹ c else 0 := by
  rw [sum_congr rfl fun B _ => by rw [L_comm], sum_L hF P (fun B => ψ⁻¹ (r' * B + c)), if_neg hP]
  congr 1
  by_cases hr : r' = 0
  · subst hr; simp [sum_const, card_univ]
  · rw [if_neg hr]; exact sum_affine ψ⁻¹ (psi_inv_ne_one hF ψ hψ) hr c

/-- The summand after the three parametrizations. -/
def G (r' ρ : F) : ℂ := ψ r' * ψ⁻¹ (r' * ρ - 1) * ψ⁻¹ (ρ - 1) * ψ⁻¹ (r' - 1)

/-- Step D: the `P`-sum is one Jacobi sum. -/
theorem P_sum_eq {r' ρ : F} (hr : r' ≠ 1) (hρ : ρ ≠ 1) :
    ∑ P, qc F P * ψ⁻¹ (r' * (P * ρ + ρ / (ρ - 1)) + (r' / (r' - 1) - P)) =
      jacobiSum (qc F) ψ⁻¹ * G ψ r' ρ := by
  have hr' : r' - 1 ≠ 0 := sub_ne_zero.2 hr
  have hρ' : ρ - 1 ≠ 0 := sub_ne_zero.2 hρ
  have harg : ∀ P : F, r' * (P * ρ + ρ / (ρ - 1)) + (r' / (r' - 1) - P) =
      (r' * ρ - 1) * P + r' * (r' * ρ - 1) / ((ρ - 1) * (r' - 1)) := by
    intro P; field_simp; ring
  rw [sum_congr rfl fun P _ => by rw [harg P], sum_qc_psi_inv hF ψ hψ]
  rw [psi_div, map_mul, map_mul]
  have e : qc F (r' * ρ - 1) * ψ (r' * ρ - 1) = ψ⁻¹ (r' * ρ - 1) := by
    rw [← MulChar.mul_apply, qc_mul_psi ψ hψ]
  unfold G
  linear_combination (ψ r' * ψ⁻¹ (ρ - 1) * ψ⁻¹ (r' - 1) * jacobiSum (qc F) ψ⁻¹) * e

/-- The `r', ρ`-sum of `G`. -/
theorem G_sum : ∑ r' ∈ univ.erase (1 : F), ∑ ρ ∈ univ.erase (1 : F), G ψ r' ρ =
    jacobiSum ψ⁻¹ ψ⁻¹ * jacobiSum (qc F) ψ := by
  have hG1 : ∀ r' : F, G ψ r' 1 = 0 := by intro r'; unfold G; rw [sub_self, MulChar.map_zero]; ring
  have hG2 : ∀ ρ : F, G ψ 1 ρ = 0 := by intro ρ; unfold G; rw [sub_self, MulChar.map_zero]; ring
  have e1 : ∀ r' : F, ∑ ρ ∈ univ.erase (1 : F), G ψ r' ρ = ∑ ρ, G ψ r' ρ := by
    intro r'; rw [← sum_erase_add _ _ (mem_univ (1 : F)), hG1, add_zero]
  rw [sum_congr rfl fun r' _ => e1 r']
  rw [show ∑ r' ∈ univ.erase (1 : F), ∑ ρ, G ψ r' ρ = ∑ r', ∑ ρ, G ψ r' ρ by
    rw [← sum_erase_add _ _ (mem_univ (1 : F))]; simp [hG2]]
  rw [← r_sum hF ψ hψ]
  refine sum_congr rfl fun r' _ => ?_
  rw [← rho_sum hF ψ hψ r', mul_sum]
  refine sum_congr rfl fun ρ _ => ?_
  unfold G; ring

/-- `Σ_{r' ≠ 1} Σ_B 𝓛(B, P) χ̄₄(r' B + r'/(r' − 1) − P) = Σ_{r', ρ ≠ 1} (…) − q χ̄₄(−P)` for `P ≠ 0`. -/
theorem inner_r {P : F} (hP : P ≠ 0) :
    ∑ r' ∈ univ.erase (1 : F), ∑ B, L B P * ψ⁻¹ (r' * B + (r' / (r' - 1) - P)) =
      ∑ r' ∈ univ.erase (1 : F), ∑ ρ ∈ univ.erase (1 : F),
        ψ⁻¹ (r' * (P * ρ + ρ / (ρ - 1)) + (r' / (r' - 1) - P)) - (Fintype.card F : ℂ) * ψ⁻¹ (-P) := by
  rw [sum_congr rfl fun r' _ => inner_B hF ψ hψ hP r' _, sum_sub_distrib]
  congr 1
  rw [sum_ite_eq' (univ.erase (1 : F)) (0 : F), if_pos (mem_erase.2 ⟨zero_ne_one, mem_univ _⟩)]
  simp

/-- **`S₀₁₀ = J(χ, χ̄₄) J(χ̄₄, χ̄₄) J(χ, χ₄)`**, for every `𝔽_q` with a quartic character `χ₄`, `χ₄² = χ`. -/
theorem S010 : ∑ B, ∑ P, ∑ P', qc F P * ψ⁻¹ (P' - P) * L B P * L B P' =
    jacobiSum (qc F) ψ⁻¹ * jacobiSum ψ⁻¹ ψ⁻¹ * jacobiSum (qc F) ψ := by
  have s1 : ∀ B P, ∑ P', qc F P * ψ⁻¹ (P' - P) * L B P * L B P' =
      qc F P * ∑ r' ∈ univ.erase (1 : F), L B P * ψ⁻¹ (r' * B + (r' / (r' - 1) - P)) := by
    intro B P
    have : ∑ P', qc F P * ψ⁻¹ (P' - P) * L B P * L B P' = qc F P * L B P * ∑ P', L B P' * ψ⁻¹ (P' - P) := by
      rw [mul_sum]; refine sum_congr rfl fun P' _ => ?_; ring
    rw [this, inner_P' hF ψ hψ, mul_assoc, mul_sum]
    congr 1
    refine sum_congr rfl fun r' _ => ?_
    congr 2; ring
  simp_rw [s1]
  rw [sum_comm]
  have s2 : ∀ P, ∑ B, qc F P * ∑ r' ∈ univ.erase (1 : F), L B P * ψ⁻¹ (r' * B + (r' / (r' - 1) - P)) =
      qc F P * (∑ r' ∈ univ.erase (1 : F), ∑ ρ ∈ univ.erase (1 : F),
        ψ⁻¹ (r' * (P * ρ + ρ / (ρ - 1)) + (r' / (r' - 1) - P)) - (Fintype.card F : ℂ) * ψ⁻¹ (-P)) := by
    intro P
    by_cases hP : P = 0
    · subst hP; simp
    rw [← mul_sum, sum_comm, inner_r hF ψ hψ hP]
  rw [sum_congr rfl fun P _ => s2 P]
  simp_rw [mul_sub, mul_sum]
  rw [sum_sub_distrib]
  have hcorr : ∑ P, qc F P * ((Fintype.card F : ℂ) * ψ⁻¹ (-P)) = 0 := by
    have := sum_qc_psi_inv hF ψ hψ (-1) 0
    simp only [neg_one_mul, add_zero, MulChar.map_zero, mul_zero, zero_mul] at this
    rw [show ∑ P, qc F P * ((Fintype.card F : ℂ) * ψ⁻¹ (-P)) = (Fintype.card F : ℂ) * ∑ P, qc F P * ψ⁻¹ (-P) by
      rw [mul_sum]; refine sum_congr rfl fun P _ => ?_; ring, this, mul_zero]
  rw [hcorr, sub_zero, sum_comm]
  rw [show (∑ r' ∈ univ.erase (1 : F), ∑ P, ∑ ρ ∈ univ.erase (1 : F),
      qc F P * ψ⁻¹ (r' * (P * ρ + ρ / (ρ - 1)) + (r' / (r' - 1) - P))) =
      ∑ r' ∈ univ.erase (1 : F), ∑ ρ ∈ univ.erase (1 : F), jacobiSum (qc F) ψ⁻¹ * G ψ r' ρ by
    refine sum_congr rfl fun r' hr => ?_
    rw [sum_comm]
    refine sum_congr rfl fun ρ hρ => ?_
    exact P_sum_eq hF ψ hψ (ne_of_mem_erase hr) (ne_of_mem_erase hρ)]
  simp_rw [← mul_sum]
  rw [G_sum hF ψ hψ]
  ring

/-! ## `S₁₀₀` -/

/-- `Σ_u χ̄₄(u) χ̄₄(u + c) = χ̄₄(−1) χ(c) J(χ̄₄, χ̄₄)`, for every `c`. -/
theorem sum_inv_shift (c : F) :
    ∑ u, ψ⁻¹ u * ψ⁻¹ (u + c) = ψ⁻¹ (-1) * qc F c * jacobiSum ψ⁻¹ ψ⁻¹ := by
  by_cases hc : c = 0
  · subst hc
    simp only [add_zero, MulChar.map_zero, mul_zero, zero_mul]
    rw [sum_congr rfl fun u _ => by rw [← MulChar.mul_apply, psi_inv_sq ψ hψ]]
    exact MulChar.sum_eq_zero_of_ne_one (qc_ne_one hF)
  have := sum_two_point ψ⁻¹ ψ⁻¹ one_ne_zero hc
  simp only [one_mul, div_one] at this
  rw [this, show -c = (-1) * c by ring, map_mul]
  have hsq : ψ⁻¹ c * ψ⁻¹ c = qc F c := by rw [← MulChar.mul_apply, psi_inv_sq ψ hψ]
  linear_combination (ψ⁻¹ (-1) * jacobiSum ψ⁻¹ ψ⁻¹) * hsq

omit hF hψ in
/-- `P_B(r') − P_B(r) = (r' − r) B + (r'/(r' − 1) − r/(r − 1))`. -/
theorem diff_param (B r r' : F) :
    B * r' + r' / (r' - 1) - (B * r + r / (r - 1)) = (r' - r) * B + (r' / (r' - 1) - r / (r - 1)) := by ring

/-- **`S₁₀₀ = 0`**. -/
theorem S100 : ∑ B, ∑ P, ∑ P', qc F B * ψ⁻¹ (P' - P) * L B P * L B P' = 0 := by
  have hB : ∀ B, ∑ P, ∑ P', qc F B * ψ⁻¹ (P' - P) * L B P * L B P' =
      qc F B * ∑ r' ∈ univ.erase (1 : F), ∑ r ∈ univ.erase (1 : F),
        ψ⁻¹ ((r' - r) * B + (r' / (r' - 1) - r / (r - 1))) := by
    intro B
    have e1 : ∀ P, ∑ P', qc F B * ψ⁻¹ (P' - P) * L B P * L B P' =
        qc F B * (L B P * ∑ r' ∈ univ.erase (1 : F), ψ⁻¹ (B * r' + r' / (r' - 1) - P)) := by
      intro P
      rw [← inner_P' hF ψ hψ B P, mul_sum, mul_sum]
      refine sum_congr rfl fun P' _ => ?_; ring
    rw [sum_congr rfl fun P _ => e1 P, ← mul_sum]
    congr 1
    simp_rw [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun r' _ => ?_
    have := sum_L hF B (fun P => ψ⁻¹ (B * r' + r' / (r' - 1) - P))
    have h0 : ∑ P, ψ⁻¹ (B * r' + r' / (r' - 1) - P) = 0 := by
      have := sum_affine ψ⁻¹ (psi_inv_ne_one hF ψ hψ) (neg_ne_zero.2 one_ne_zero) (B * r' + r' / (r' - 1))
      simpa [sub_eq_add_neg, add_comm] using this
    rw [h0, ite_self, sub_zero] at this
    rw [this]
    refine sum_congr rfl fun r _ => ?_
    rw [diff_param]
  rw [sum_congr rfl fun B _ => hB B]
  simp_rw [mul_sum]
  rw [sum_comm]
  rw [sum_congr rfl fun r' _ => sum_comm]
  have e2 : ∀ r' ∈ univ.erase (1 : F), ∀ r ∈ univ.erase (1 : F),
      ∑ B, qc F B * ψ⁻¹ ((r' - r) * B + (r' / (r' - 1) - r / (r - 1))) =
      jacobiSum (qc F) ψ⁻¹ * (ψ (-1) * (ψ⁻¹ (r' - r) * ψ⁻¹ (r - 1) * ψ⁻¹ (r' - 1))) := by
    intro r' hr' r hr
    rw [sum_qc_psi_inv hF ψ hψ]
    have hr1 : r - 1 ≠ 0 := sub_ne_zero.2 (ne_of_mem_erase hr)
    have hr1' : r' - 1 ≠ 0 := sub_ne_zero.2 (ne_of_mem_erase hr')
    rw [show r' / (r' - 1) - r / (r - 1) = (-1) * (r' - r) / ((r - 1) * (r' - 1)) by field_simp; ring,
      psi_div]
    simp only [map_mul]
    have e : qc F (r' - r) * ψ (r' - r) = ψ⁻¹ (r' - r) := by rw [← MulChar.mul_apply, qc_mul_psi ψ hψ]
    linear_combination (ψ (-1) * ψ⁻¹ (r - 1) * ψ⁻¹ (r' - 1) * jacobiSum (qc F) ψ⁻¹) * e
  rw [sum_congr rfl fun r' hr' => sum_congr rfl fun r hr => e2 r' hr' r hr]
  simp_rw [← mul_sum]
  -- extend the `r`- and `r'`-sums to all of `𝔽_q`
  have ext1 : ∀ r' : F, ∑ r ∈ univ.erase (1 : F), ψ⁻¹ (r' - r) * ψ⁻¹ (r - 1) * ψ⁻¹ (r' - 1) =
      ∑ r, ψ⁻¹ (r' - r) * ψ⁻¹ (r - 1) * ψ⁻¹ (r' - 1) := by
    intro r'; rw [← sum_erase_add _ _ (mem_univ (1 : F)), sub_self, MulChar.map_zero]; ring
  simp_rw [ext1]
  rw [show ∑ r' ∈ univ.erase (1 : F), ∑ r, ψ⁻¹ (r' - r) * ψ⁻¹ (r - 1) * ψ⁻¹ (r' - 1) =
      ∑ r', ∑ r, ψ⁻¹ (r' - r) * ψ⁻¹ (r - 1) * ψ⁻¹ (r' - 1) by
    rw [← sum_erase_add _ _ (mem_univ (1 : F)), sub_self, MulChar.map_zero]; simp]
  rw [sum_comm]
  have e3 : ∀ r : F, ∑ r', ψ⁻¹ (r' - r) * ψ⁻¹ (r - 1) * ψ⁻¹ (r' - 1) =
      ψ⁻¹ (-1) * jacobiSum ψ⁻¹ ψ⁻¹ * ψ (1 * r + -1) := by
    intro r
    have he : Function.Bijective fun u : F => u + 1 :=
      Finite.injective_iff_bijective.1 fun s t h => add_right_cancel h
    rw [← Fintype.sum_bijective _ he (fun u => ψ⁻¹ (u + 1 - r) * ψ⁻¹ (r - 1) * ψ⁻¹ (u + 1 - 1))
      (fun r' => ψ⁻¹ (r' - r) * ψ⁻¹ (r - 1) * ψ⁻¹ (r' - 1)) fun _ => rfl]
    have : ∀ u : F, ψ⁻¹ (u + 1 - r) * ψ⁻¹ (r - 1) * ψ⁻¹ (u + 1 - 1) = ψ⁻¹ (r - 1) * (ψ⁻¹ u * ψ⁻¹ (u + (1 - r))) := by
      intro u; ring_nf
    rw [sum_congr rfl fun u _ => this u, ← mul_sum, sum_inv_shift hF ψ hψ]
    have e4 : qc F (1 - r) = qc F (r - 1) := by
      rw [show 1 - r = (-1) * (r - 1) by ring, map_mul, qc_neg_one ψ hψ, one_mul]
    have e5 : ψ⁻¹ (r - 1) * qc F (r - 1) = ψ (r - 1) := by
      rw [mul_comm, ← MulChar.mul_apply, qc_mul_psi_inv ψ hψ]
    rw [e4, show (1 : F) * r + -1 = r - 1 by ring]
    linear_combination (ψ⁻¹ (-1) * jacobiSum ψ⁻¹ ψ⁻¹) * e5
  rw [sum_congr rfl fun r _ => e3 r, ← mul_sum, sum_affine ψ (psi_ne_one hF ψ hψ) one_ne_zero]
  ring

/-! ## `S₀₁₁ = χ₄(−1) J(χ₄, χ₄) Ω` -/

omit hψ in
/-- `Σ_B 𝓛(B, c) = −1` for `c ≠ 0`. -/
theorem sum_L_const {c : F} (hc : c ≠ 0) : ∑ B, L B c = -1 := by
  have := sum_L hF c (fun _ => (1 : ℂ))
  simp only [mul_one, sum_const, card_erase_of_mem (mem_univ _), card_univ, if_neg hc, nsmul_eq_mul,
    mul_one] at this
  rw [sum_congr rfl fun B _ => L_comm B c, this]
  have h1 : 1 ≤ Fintype.card F := Fintype.card_pos
  push_cast [Nat.cast_sub h1]
  ring

omit hψ in
/-- `𝓛(B', c) = #{τ ≠ 1 : c τ + τ/(τ − 1) = B'} − 1` for `c ≠ 0`. -/
theorem L_eq_count {c : F} (hc : c ≠ 0) (B' : F) :
    L B' c = (∑ τ ∈ univ.erase (1 : F), if c * τ + τ / (τ - 1) = B' then (1 : ℂ) else 0) - 1 := by
  rw [L_comm, sum_boole]
  have := card_param hF hc B'
  have h' : ((((univ.erase (1 : F)).filter fun r => c * r + r / (r - 1) = B').card : ℕ) : ℂ) =
      1 + (quadraticChar F (kal c B') : ℂ) := by exact_mod_cast this
  rw [h', L, qc_apply]
  ring

omit hF hψ in
/-- `χ̄₄(x / y) = χ̄₄(x) χ₄(y)` for all `x, y` (both sides vanish when `y = 0`). -/
theorem psi_inv_div (x y : F) : ψ⁻¹ (x / y) = ψ⁻¹ x * ψ y := by
  rw [div_eq_mul_inv, map_mul, MulChar.inv_apply' ψ y⁻¹, inv_inv]

/-- `Σ_P χ̄₄(P) [P a = b] = χ̄₄(b / a)` for all `a, b`. -/
theorem sum_psi_inv_ind (a b : F) :
    ∑ P, ψ⁻¹ P * (if P * a = b then (1 : ℂ) else 0) = ψ⁻¹ (b / a) := by
  by_cases ha : a = 0
  · subst ha
    rw [div_zero, MulChar.map_zero]
    by_cases hb : b = 0
    · subst hb
      simp only [mul_zero, if_true, mul_one]
      exact MulChar.sum_eq_zero_of_ne_one (psi_inv_ne_one hF ψ hψ)
    · simp [Ne.symm hb]
  · rw [sum_eq_single (b / a)]
    · rw [if_pos (div_mul_cancel₀ b ha), mul_one]
    · intro P _ hP
      rw [if_neg, mul_zero]
      intro h; exact hP (by rw [← h, mul_div_cancel_right₀ P ha])
    · intro h; exact absurd (mem_univ _) h

/-- `Z(ρ) = Σ_P χ̄₄(P) Σ_B 𝓛(B, P) 𝓛(B, ρP)`. -/
def Z (ρ : F) : ℂ := ∑ P, ψ⁻¹ P * ∑ B, L B P * L B (ρ * P)

/-- `f(σ, τ) = χ̄₄((σ − τ)/((σ − 1)(τ − 1)) / (σ − ρτ))`, the value of `P` on the two parametrized conics. -/
def fst (ρ σ τ : F) : ℂ := ψ⁻¹ ((σ - τ) / ((σ - 1) * (τ - 1)) / (σ - ρ * τ))

/-- **Both conics parametrized**: `Z(ρ) = Σ_{σ, τ} f(σ, τ)` for `ρ ≠ 0`. -/
theorem Z_eq_fst {ρ : F} (hρ : ρ ≠ 0) : Z ψ ρ = ∑ σ ∈ univ.erase (1 : F), ∑ τ ∈ univ.erase (1 : F), fst ψ ρ σ τ := by
  have hP : ∀ P : F, ψ⁻¹ P * ∑ B, L B P * L B (ρ * P) =
      ψ⁻¹ P * (∑ σ ∈ univ.erase (1 : F), ∑ τ ∈ univ.erase (1 : F),
        (if ρ * P * τ + τ / (τ - 1) = P * σ + σ / (σ - 1) then (1 : ℂ) else 0)) +
        ψ⁻¹ P * (2 - (Fintype.card F : ℂ)) := by
    intro P
    by_cases h0 : P = 0
    · subst h0; simp
    have hρP : ρ * P ≠ 0 := mul_ne_zero hρ h0
    rw [sum_congr rfl fun B _ => by rw [L_comm B P], sum_L hF P (fun B => L B (ρ * P)), if_neg h0,
      sum_L_const hF hρP, sum_congr rfl fun σ _ => L_eq_count hF hρP _, sum_sub_distrib, sum_const,
      card_erase_of_mem (mem_univ _), card_univ, nsmul_eq_mul]
    have h1 : 1 ≤ Fintype.card F := Fintype.card_pos
    push_cast [Nat.cast_sub h1]
    ring
  rw [Z, sum_congr rfl fun P _ => hP P, sum_add_distrib, ← sum_mul,
    MulChar.sum_eq_zero_of_ne_one (psi_inv_ne_one hF ψ hψ), zero_mul, add_zero]
  simp_rw [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun σ hσ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun τ hτ => ?_
  have hσ1 : σ - 1 ≠ 0 := sub_ne_zero.2 (ne_of_mem_erase hσ)
  have hτ1 : τ - 1 ≠ 0 := sub_ne_zero.2 (ne_of_mem_erase hτ)
  have hc : ∀ P : F, (ρ * P * τ + τ / (τ - 1) = P * σ + σ / (σ - 1)) ↔
      P * (σ - ρ * τ) = (σ - τ) / ((σ - 1) * (τ - 1)) := by
    intro P
    have hD : (σ - 1) * (τ - 1) ≠ 0 := mul_ne_zero hσ1 hτ1
    have key : P * σ + σ / (σ - 1) - (ρ * P * τ + τ / (τ - 1)) =
        (P * (σ - ρ * τ) * ((σ - 1) * (τ - 1)) - (σ - τ)) / ((σ - 1) * (τ - 1)) := by
      field_simp; ring
    rw [eq_div_iff hD, eq_comm, ← sub_eq_zero, key, div_eq_zero_iff, or_iff_left hD, sub_eq_zero]
  simp_rw [hc]
  rw [sum_psi_inv_ind hF ψ hψ, fst]

omit hF hψ in
theorem fst_one_left (ρ τ : F) : fst ψ ρ 1 τ = 0 := by simp [fst]

omit hF hψ in
theorem fst_one_right (ρ σ : F) : fst ψ ρ σ 1 = 0 := by simp [fst]

/-- `Σ_s χ̄₄(s − 1) χ₄(s − ρ) = −1` for `ρ ≠ 1`. -/
theorem sum_inv_psi {ρ : F} (hρ : ρ ≠ 1) : ∑ s, ψ⁻¹ (s - 1) * ψ (s - ρ) = -1 := by
  have hb : 1 - ρ ≠ 0 := sub_ne_zero.2 (Ne.symm hρ)
  have he : Function.Bijective fun u : F => u + 1 :=
    Finite.injective_iff_bijective.1 fun s t h => add_right_cancel h
  rw [← Fintype.sum_bijective _ he (fun u => ψ⁻¹ (u + 1 - 1) * ψ (u + 1 - ρ))
    (fun s => ψ⁻¹ (s - 1) * ψ (s - ρ)) fun _ => rfl]
  have : ∀ u : F, ψ⁻¹ (u + 1 - 1) * ψ (u + 1 - ρ) = ψ⁻¹ u * ψ (1 * u + (1 - ρ)) := by intro u; ring_nf
  rw [sum_congr rfl fun u _ => this u, sum_two_point ψ⁻¹ ψ one_ne_zero hb]
  have hJ : jacobiSum ψ⁻¹ ψ = -ψ⁻¹ (-1) := by
    have := jacobiSum_nontrivial_inv (psi_inv_ne_one hF ψ hψ)
    rwa [inv_inv] at this
  rw [hJ, show -(1 - ρ) / 1 = (-1) * (1 - ρ) by ring, map_mul]
  have e1 : ψ⁻¹ (1 - ρ) * ψ (1 - ρ) = 1 := psi_inv_mul_psi_apply ψ hψ _ hb
  have e2 : ψ⁻¹ (-1) * ψ⁻¹ (-1) = 1 := by rw [← map_mul]; simp
  linear_combination (-ψ⁻¹ (-1) * ψ⁻¹ (-1)) * e1 - e2

/-- The `σ`-sum with `σ = τ s`: `Σ_σ f(σ, τ) = Σ_s χ̄₄(s − 1) χ₄(τs − 1) χ₄(τ − 1) χ₄(s − ρ)`, for every `τ` (`ρ ≠ 1`). -/
theorem sigma_sum {ρ : F} (hρ1 : ρ ≠ 1) (τ : F) :
    ∑ σ, fst ψ ρ σ τ = ∑ s, ψ⁻¹ (s - 1) * ψ (τ * s - 1) * ψ (τ - 1) * ψ (s - ρ) := by
  by_cases hτ : τ = 0
  · subst hτ
    have hr : ∀ s : F, ψ⁻¹ (s - 1) * ψ (0 * s - 1) * ψ (0 - 1) * ψ (s - ρ) = ψ⁻¹ (s - 1) * ψ (s - ρ) := by
      intro s
      have : ψ (-1) * ψ (-1) = 1 := by rw [← map_mul]; simp
      simp only [zero_mul, zero_sub]
      linear_combination (ψ⁻¹ (s - 1) * ψ (s - ρ)) * this
    rw [sum_congr rfl fun s _ => hr s, sum_inv_psi hF ψ hψ hρ1]
    have hf : ∀ σ : F, fst ψ ρ σ 0 = if σ = 0 then 0 else ψ⁻¹ (-1) * ψ (σ - 1) := by
      intro σ
      unfold fst
      split_ifs with h
      · subst h; simp
      · by_cases h1 : σ = 1
        · subst h1; simp
        have h1' : σ - 1 ≠ 0 := sub_ne_zero.2 h1
        have hσ0 : σ ≠ 0 := h
        rw [show (σ - 0) / ((σ - 1) * (0 - 1)) / (σ - ρ * 0) = (-1) / (σ - 1) by
          rw [sub_zero, mul_zero, sub_zero, zero_sub]; field_simp, psi_inv_div]
    rw [sum_congr rfl fun σ _ => hf σ, sum_ite, sum_const_zero, zero_add, ← mul_sum]
    have hs : ∑ σ ∈ univ.filter (fun σ : F => ¬σ = 0), ψ (σ - 1) = -ψ (-1) := by
      have h := sum_affine ψ (psi_ne_one hF ψ hψ) one_ne_zero (-1)
      rw [← sum_filter_add_sum_filter_not univ (fun σ : F => σ = 0)] at h
      rw [filter_eq' univ (0 : F), if_pos (mem_univ _), sum_singleton] at h
      simp only [mul_zero, zero_add, one_mul] at h
      rw [show ∑ σ ∈ univ.filter (fun σ : F => ¬σ = 0), ψ (σ - 1) =
          ∑ σ ∈ univ.filter (fun σ : F => ¬σ = 0), ψ (σ + -1) by simp [sub_eq_add_neg]]
      linear_combination h
    rw [hs]
    have : ψ⁻¹ (-1) * ψ (-1) = 1 := psi_inv_mul_psi_apply ψ hψ (-1) (neg_ne_zero.2 one_ne_zero)
    linear_combination -this
  · have he : Function.Bijective fun s : F => τ * s :=
      Finite.injective_iff_bijective.1 fun s t h => mul_left_cancel₀ hτ h
    rw [← Fintype.sum_bijective _ he (fun s => fst ψ ρ (τ * s) τ) (fun σ => fst ψ ρ σ τ) fun _ => rfl]
    refine sum_congr rfl fun s _ => ?_
    unfold fst
    rw [show τ * s - τ = τ * (s - 1) by ring, show τ * s - ρ * τ = τ * (s - ρ) by ring, div_div,
      show (τ * s - 1) * (τ - 1) * (τ * (s - ρ)) = τ * ((τ * s - 1) * (τ - 1) * (s - ρ)) by ring,
      mul_div_mul_left _ _ hτ, psi_inv_div, map_mul, map_mul]
    ring

/-- **`Z(ρ) = χ₄(−1) J(χ₄, χ₄) Σ_s χ̄₄(s) χ₄(s − 1) χ₄(s − ρ)`** for `ρ ≠ 0, 1`. -/
theorem Z_eq {ρ : F} (hρ0 : ρ ≠ 0) (hρ1 : ρ ≠ 1) :
    Z ψ ρ = ψ (-1) * jacobiSum ψ ψ * ∑ s, ψ⁻¹ s * ψ (s - 1) * ψ (s - ρ) := by
  rw [Z_eq_fst hF ψ hψ hρ0]
  have e1 : ∀ σ : F, ∑ τ ∈ univ.erase (1 : F), fst ψ ρ σ τ = ∑ τ, fst ψ ρ σ τ := by
    intro σ; rw [← sum_erase_add _ _ (mem_univ (1 : F)), fst_one_right, add_zero]
  rw [sum_congr rfl fun σ _ => e1 σ]
  rw [show ∑ σ ∈ univ.erase (1 : F), ∑ τ, fst ψ ρ σ τ = ∑ σ, ∑ τ, fst ψ ρ σ τ by
    rw [← sum_erase_add _ _ (mem_univ (1 : F))]; simp [fst_one_left]]
  rw [sum_comm, sum_congr rfl fun τ _ => sigma_sum hF ψ hψ hρ1 τ, sum_comm]
  have hψ' : ψ⁻¹ ^ 2 = qc F := by rw [sq, psi_inv_sq ψ hψ]
  have e2 : ∀ s : F, ∑ τ, ψ⁻¹ (s - 1) * ψ (τ * s - 1) * ψ (τ - 1) * ψ (s - ρ) =
      ψ (-1) * jacobiSum ψ ψ * (ψ⁻¹ s * ψ (s - 1) * ψ (s - ρ)) := by
    intro s
    have h := rho_sum hF ψ⁻¹ hψ' s
    simp only [inv_inv] at h
    have h' : ∑ τ, ψ⁻¹ (s - 1) * ψ (τ * s - 1) * ψ (τ - 1) * ψ (s - ρ) =
        ψ⁻¹ (s - 1) * ψ (s - ρ) * ∑ τ, ψ (s * τ - 1) * ψ (τ - 1) := by
      rw [mul_sum]; refine sum_congr rfl fun τ _ => ?_; ring_nf
    rw [h', h]
    have e : ψ⁻¹ (s - 1) * qc F (s - 1) = ψ (s - 1) := by
      rw [mul_comm, ← MulChar.mul_apply, qc_mul_psi_inv ψ hψ]
    linear_combination (ψ (s - ρ) * ψ (-1) * ψ⁻¹ s * jacobiSum ψ ψ) * e
  rw [sum_congr rfl fun s _ => e2 s, ← mul_sum]

/-- `Ω = Σ_{ρ, s} χ(ρ) χ̄₄(ρ − 1) χ̄₄(s) χ₄(s − 1) χ₄(s − ρ)`, the finite-field Dixon sum. -/
def Omega : ℂ := ∑ ρ, ∑ s, qc F ρ * ψ⁻¹ (ρ - 1) * (ψ⁻¹ s * ψ (s - 1) * ψ (s - ρ))

/-- **`S₀₁₁ = χ₄(−1) J(χ₄, χ₄) Ω`**. -/
theorem S011 : ∑ B, ∑ P, ∑ P', qc F P * qc F P' * ψ⁻¹ (P' - P) * L B P * L B P' =
    ψ (-1) * jacobiSum ψ ψ * Omega ψ := by
  have s1 : ∑ B, ∑ P, ∑ P', qc F P * qc F P' * ψ⁻¹ (P' - P) * L B P * L B P' =
      ∑ P, ∑ P', qc F P * qc F P' * ψ⁻¹ (P' - P) * ∑ B, L B P * L B P' := by
    rw [sum_comm]
    refine sum_congr rfl fun P _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun P' _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun B _ => ?_
    ring
  rw [s1]
  have s2 : ∀ P : F, ∑ P', qc F P * qc F P' * ψ⁻¹ (P' - P) * ∑ B, L B P * L B P' =
      ∑ ρ, qc F ρ * ψ⁻¹ (ρ - 1) * (ψ⁻¹ P * ∑ B, L B P * L B (ρ * P)) := by
    intro P
    by_cases h0 : P = 0
    · subst h0; simp
    have he : Function.Bijective fun ρ : F => ρ * P :=
      Finite.injective_iff_bijective.1 fun s t h => mul_right_cancel₀ h0 h
    rw [← Fintype.sum_bijective _ he (fun ρ => qc F P * qc F (ρ * P) * ψ⁻¹ (ρ * P - P) * ∑ B, L B P * L B (ρ * P))
      (fun P' => qc F P * qc F P' * ψ⁻¹ (P' - P) * ∑ B, L B P * L B P') fun _ => rfl]
    refine sum_congr rfl fun ρ _ => ?_
    have hq : qc F P * qc F P = 1 := by
      rw [← map_mul, ← sq, qc_apply, quadraticChar_sq_one' h0]; simp
    rw [map_mul, show ρ * P - P = P * (ρ - 1) by ring, map_mul]
    linear_combination (qc F ρ * ψ⁻¹ P * ψ⁻¹ (ρ - 1) * ∑ B, L B P * L B (ρ * P)) * hq
  rw [sum_congr rfl fun P _ => s2 P, sum_comm]
  simp_rw [← mul_sum]
  rw [show (∑ ρ, qc F ρ * ψ⁻¹ (ρ - 1) * ∑ P, ψ⁻¹ P * ∑ B, L B P * L B (ρ * P)) =
      ∑ ρ, qc F ρ * ψ⁻¹ (ρ - 1) * Z ψ ρ from rfl]
  rw [Omega, mul_sum]
  refine sum_congr rfl fun ρ _ => ?_
  by_cases h0 : ρ = 0
  · subst h0; simp
  by_cases h1 : ρ = 1
  · subst h1; simp
  rw [Z_eq hF ψ hψ h0 h1, mul_sum, mul_sum, mul_sum]
  refine sum_congr rfl fun s _ => ?_
  ring

/-! ## `Ω = χ₄(4) M'`: the Dixon sum through the Cayley transform -/

omit hψ in
/-- `Σ_σ f(σ²) = Σ_t (1 + χ(t)) f(t)`. -/
theorem sum_sq_C (f : F → ℂ) : ∑ σ, f (σ ^ 2) = ∑ t, (1 + qc F t) * f t := by
  have h := Finset.sum_fiberwise_of_maps_to (s := (univ : Finset F)) (t := univ) (g := fun σ => σ ^ 2)
    (fun _ _ => mem_univ _) (fun σ => f (σ ^ 2))
  rw [← h]
  refine sum_congr rfl fun t _ => ?_
  rw [sum_congr rfl fun σ hσ => by rw [(mem_filter.1 hσ).2], sum_const, nsmul_eq_mul]
  have hc : (((univ.filter fun σ : F => σ ^ 2 = t).card : ℕ) : ℂ) = 1 + (quadraticChar F t : ℂ) := by
    exact_mod_cast card_sqrt hF t
  rw [hc, qc_apply]

/-- `Σ_σ χ(σ) f(σ²) = Σ_t (χ₄(t) + χ̄₄(t)) f(t)`. -/
theorem sum_sq_qc (f : F → ℂ) : ∑ σ, qc F σ * f (σ ^ 2) = ∑ t, (ψ t + ψ⁻¹ t) * f t := by
  have e : ∀ σ : F, qc F σ * f (σ ^ 2) = (fun t => ψ t * f t) (σ ^ 2) := by
    intro σ; simp only; rw [map_pow, ← MulChar.pow_apply' _ two_ne_zero, hψ]
  rw [sum_congr rfl fun σ _ => e σ, sum_sq_C hF (fun t => ψ t * f t)]
  refine sum_congr rfl fun t _ => ?_
  have : qc F t * ψ t = ψ⁻¹ t := by rw [← MulChar.mul_apply, qc_mul_psi ψ hψ]
  linear_combination f t * this

omit hF hψ in
theorem psi_neg_one_sq : ψ (-1) * ψ (-1) = 1 := by rw [← map_mul]; simp

/-- Step 1: `Ω = Σ_{s, x} χ(s) χ(x) χ₄(1 − s) χ₄(1 − x) χ̄₄(1 − sx)`. -/
theorem Omega_sym : Omega ψ = ∑ s, ∑ x, qc F s * qc F x * (ψ (1 - s) * ψ (1 - x) * ψ⁻¹ (1 - s * x)) := by
  rw [Omega, sum_comm]
  refine sum_congr rfl fun s _ => ?_
  by_cases hs : s = 0
  · subst hs; simp
  have he : Function.Bijective fun x : F => s * x :=
    Finite.injective_iff_bijective.1 fun a b h => mul_left_cancel₀ hs h
  rw [← Fintype.sum_bijective _ he (fun x => qc F (s * x) * ψ⁻¹ (s * x - 1) * (ψ⁻¹ s * ψ (s - 1) * ψ (s - s * x)))
    (fun ρ => qc F ρ * ψ⁻¹ (ρ - 1) * (ψ⁻¹ s * ψ (s - 1) * ψ (s - ρ))) fun _ => rfl]
  refine sum_congr rfl fun x _ => ?_
  have e1 : ψ⁻¹ (s * x - 1) = ψ⁻¹ (-1) * ψ⁻¹ (1 - s * x) := by rw [← map_mul]; ring_nf
  have e2 : ψ (s - 1) = ψ (-1) * ψ (1 - s) := by rw [← map_mul]; ring_nf
  have e3 : ψ (s - s * x) = ψ s * ψ (1 - x) := by rw [← map_mul]; ring_nf
  have e4 : ψ⁻¹ s * ψ s = 1 := psi_inv_mul_psi_apply ψ hψ s hs
  have e5 : ψ⁻¹ (-1) * ψ (-1) = 1 := psi_inv_mul_psi_apply ψ hψ (-1) (neg_ne_zero.2 one_ne_zero)
  rw [e1, e2, e3, map_mul]
  linear_combination (qc F s * qc F x * ψ (1 - s) * ψ (1 - x) * ψ⁻¹ (1 - s * x)) *
    (ψ⁻¹ (-1) * ψ (-1) * e4 + e5)

/-- `χ₄(1 − s) Σ_x χ₄(1 − x) χ̄₄(1 − s x) = −χ₄(1 − s) χ̄₄(s)`, for every `s`. -/
theorem inner_x (s : F) :
    ψ (1 - s) * ∑ x, ψ (1 - x) * ψ⁻¹ (1 - s * x) = -(ψ (1 - s) * ψ⁻¹ s) := by
  by_cases h1 : s = 1
  · subst h1; simp
  by_cases h0 : s = 0
  · subst h0
    simp only [zero_mul, sub_zero, MulChar.map_one, mul_one, mulChar_apply_zero, mul_zero, neg_zero]
    have := sum_affine ψ (psi_ne_one hF ψ hψ) (neg_ne_zero.2 one_ne_zero) 1
    rw [show ∑ x, ψ (1 - x) = ∑ x, ψ (-1 * x + 1) by simp [sub_eq_add_neg, add_comm], this, mul_zero]
  have hb : 1 - s ≠ 0 := sub_ne_zero.2 (Ne.symm h1)
  have he : Function.Bijective fun y : F => 1 - y :=
    Finite.injective_iff_bijective.1 fun a b h => by simpa using h
  rw [← Fintype.sum_bijective _ he (fun y => ψ (1 - (1 - y)) * ψ⁻¹ (1 - s * (1 - y)))
    (fun x => ψ (1 - x) * ψ⁻¹ (1 - s * x)) fun _ => rfl]
  have : ∀ y : F, ψ (1 - (1 - y)) * ψ⁻¹ (1 - s * (1 - y)) = ψ y * ψ⁻¹ (s * y + (1 - s)) := by
    intro y; ring_nf
  rw [sum_congr rfl fun y _ => this y, sum_two_point ψ ψ⁻¹ h0 hb, jacobiSum_nontrivial_inv (psi_ne_one hF ψ hψ),
    show -(1 - s) / s = (-1) * (1 - s) * s⁻¹ by ring, map_mul, map_mul, ← MulChar.inv_apply' ψ s]
  have e1 : ψ (1 - s) * ψ⁻¹ (1 - s) = 1 := by
    rw [mul_comm]; exact psi_inv_mul_psi_apply ψ hψ _ hb
  have e2 := psi_neg_one_sq ψ
  linear_combination (-(ψ (1 - s) * ψ⁻¹ s) * ψ (-1) * ψ (-1)) * e1 - ψ (1 - s) * ψ⁻¹ s * e2

omit hψ in
/-- **The duplication formula**: `J(φ, φ) = φ̄(4) J(φ, χ)` for `φ ≠ 1`. -/
theorem jacobi_dup (φ : MulChar F ℂ) (hφ : φ ≠ 1) :
    jacobiSum φ φ = φ⁻¹ 4 * jacobiSum φ (qc F) := by
  have h2 := two_ne_zero' hF
  have h4 : (4 : F) ≠ 0 := by rw [show (4 : F) = 2 * 2 by norm_num]; exact mul_ne_zero h2 h2
  -- fibres of `x ↦ 4 x (1 − x)`
  have hcard : ∀ y : F, (((univ.filter fun x : F => 4 * x * (1 - x) = y).card : ℕ) : ℂ) = 1 + qc F (1 - y) := by
    intro y
    have hset : (univ.filter fun x : F => 4 * x * (1 - x) = y) =
        univ.filter fun x : F => (-4) * x ^ 2 + 4 * x + (-y) = 0 := by
      ext x; simp only [mem_filter, mem_univ, true_and]
      constructor <;> intro h <;> linear_combination h
    rw [hset]
    have := card_quad_roots hF (neg_ne_zero.2 h4) 4 (-y)
    have hq : quadraticChar F (4 ^ 2 - 4 * -4 * -y) = quadraticChar F (1 - y) := by
      rw [show (4 : F) ^ 2 - 4 * -4 * -y = 4 ^ 2 * (1 - y) by ring, map_mul, quadraticChar_sq_one' h4, one_mul]
    rw [hq] at this
    rw [qc_apply]; exact_mod_cast this
  have hJ : jacobiSum φ φ = ∑ x, φ (4 * x * (1 - x)) * φ⁻¹ 4 := by
    rw [jacobiSum]
    refine sum_congr rfl fun x _ => ?_
    rw [show 4 * x * (1 - x) = 4 * (x * (1 - x)) by ring, map_mul, map_mul]
    have : φ 4 * φ⁻¹ 4 = 1 := by
      rw [MulChar.inv_apply' φ, ← map_mul, mul_inv_cancel₀ h4, map_one]
    linear_combination (φ x * φ (1 - x)) * this.symm
  rw [hJ]
  have h := Finset.sum_fiberwise_of_maps_to (s := (univ : Finset F)) (t := univ)
    (g := fun x => 4 * x * (1 - x)) (fun _ _ => mem_univ _) (fun x => φ (4 * x * (1 - x)) * φ⁻¹ 4)
  rw [← h]
  have e : ∀ y : F, ∑ x ∈ univ.filter (fun x : F => 4 * x * (1 - x) = y), φ (4 * x * (1 - x)) * φ⁻¹ 4 =
      φ⁻¹ 4 * (φ y + φ y * qc F (1 - y)) := by
    intro y
    rw [sum_congr rfl fun x hx => by rw [(mem_filter.1 hx).2], sum_const, nsmul_eq_mul, hcard]
    ring
  rw [sum_congr rfl fun y _ => e y, ← mul_sum, sum_add_distrib, MulChar.sum_eq_zero_of_ne_one hφ, zero_add,
    jacobiSum]

/-- `H(s, x) = χ₄(1 − s) χ₄(1 − x) χ̄₄(1 − s x)`. -/
def Hf (s x : F) : ℂ := ψ (1 - s) * ψ (1 - x) * ψ⁻¹ (1 - s * x)

omit hF hψ in
theorem Hf_comm (s x : F) : Hf ψ s x = Hf ψ x s := by unfold Hf; ring_nf

omit hψ in
/-- `Σ_x χ(x) g(x) = Σ_ξ g(ξ²) − Σ_x g(x)`. -/
theorem sum_qc_mul (g : F → ℂ) : ∑ x, qc F x * g x = ∑ ξ, g (ξ ^ 2) - ∑ x, g x := by
  rw [sum_sq_C hF, eq_sub_iff_add_eq, ← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_; ring

/-- `Σ_s Σ_x H(s, x) = χ̄₄(−1)`. -/
theorem sum_Hf : ∑ s, ∑ x, Hf ψ s x = ψ⁻¹ (-1) := by
  have e : ∀ s, ∑ x, Hf ψ s x = -(ψ (1 - s) * ψ⁻¹ s) := by
    intro s; rw [← inner_x hF ψ hψ s, mul_sum]; refine sum_congr rfl fun x _ => ?_; unfold Hf; ring
  rw [sum_congr rfl fun s _ => e s, sum_neg_distrib]
  have hJ := jacobiSum_nontrivial_inv (psi_inv_ne_one hF ψ hψ)
  rw [inv_inv, jacobiSum] at hJ
  rw [show ∑ s, ψ (1 - s) * ψ⁻¹ s = ∑ s, ψ⁻¹ s * ψ (1 - s) by
    refine sum_congr rfl fun s _ => ?_; ring, hJ, neg_neg]

/-- `Σ_σ Σ_x H(σ², x) = −J(χ₄, χ₄) + χ̄₄(−1)`. -/
theorem sum_Hf_sq : ∑ σ, ∑ x, Hf ψ (σ ^ 2) x = -jacobiSum ψ ψ + ψ⁻¹ (-1) := by
  have e : ∀ σ : F, ∑ x, Hf ψ (σ ^ 2) x = -(qc F σ * ψ (1 - σ ^ 2)) := by
    intro σ
    have h := inner_x hF ψ hψ (σ ^ 2)
    have hq : ψ⁻¹ (σ ^ 2) = qc F σ := by
      rw [map_pow, sq, ← MulChar.mul_apply, psi_inv_sq ψ hψ]
    rw [hq] at h
    rw [← mul_comm (ψ (1 - σ ^ 2)), ← h, mul_sum]
    refine sum_congr rfl fun x _ => ?_; unfold Hf; ring
  rw [sum_congr rfl fun σ _ => e σ, sum_neg_distrib, sum_sq_qc hF ψ hψ (fun t => ψ (1 - t))]
  have hJ := jacobiSum_nontrivial_inv (psi_inv_ne_one hF ψ hψ)
  rw [inv_inv] at hJ
  rw [show ∑ t, (ψ t + ψ⁻¹ t) * ψ (1 - t) = jacobiSum ψ ψ + jacobiSum ψ⁻¹ ψ by
    rw [jacobiSum, jacobiSum, ← sum_add_distrib]; refine sum_congr rfl fun t _ => ?_; ring, hJ]
  ring

/-- `Ω = Σ_{σ, ξ} H(σ², ξ²) + 2 J(χ₄, χ₄) − χ̄₄(−1)`. -/
theorem Omega_main : Omega ψ = ∑ σ, ∑ ξ, Hf ψ (σ ^ 2) (ξ ^ 2) + 2 * jacobiSum ψ ψ - ψ⁻¹ (-1) := by
  rw [Omega_sym hF ψ hψ]
  have e1 : ∀ s : F, ∑ x, qc F s * qc F x * (ψ (1 - s) * ψ (1 - x) * ψ⁻¹ (1 - s * x)) =
      qc F s * (∑ ξ, Hf ψ s (ξ ^ 2) - ∑ x, Hf ψ s x) := by
    intro s
    rw [← sum_qc_mul hF, mul_sum]; refine sum_congr rfl fun x _ => ?_; unfold Hf; ring
  rw [sum_congr rfl fun s _ => e1 s]
  simp_rw [mul_sub]
  rw [sum_sub_distrib, sum_qc_mul hF (fun s => ∑ ξ, Hf ψ s (ξ ^ 2)),
    sum_qc_mul hF (fun s => ∑ x, Hf ψ s x), sum_Hf hF ψ hψ, sum_Hf_sq hF ψ hψ]
  have hc : ∑ s, ∑ ξ, Hf ψ s (ξ ^ 2) = -jacobiSum ψ ψ + ψ⁻¹ (-1) := by
    rw [sum_comm, ← sum_Hf_sq hF ψ hψ]
    refine sum_congr rfl fun σ _ => sum_congr rfl fun x _ => Hf_comm ψ _ _
  rw [hc]
  ring

/-- The Cayley map `α ↦ (1 − α)/(1 + α)`. -/
def cay (α : F) : F := (1 - α) / (1 + α)

omit hψ in
theorem cay_ne {α : F} (hα : α ≠ -1) : cay α ≠ -1 := by
  have h1 : 1 + α ≠ 0 := by intro h; apply hα; linear_combination h
  unfold cay
  rw [Ne, div_eq_iff h1]
  intro h
  exact two_ne_zero' hF (by linear_combination h)

omit hψ in
theorem cay_cay {α : F} (hα : α ≠ -1) : cay (cay α) = α := by
  have h1 : 1 + α ≠ 0 := by intro h; apply hα; linear_combination h
  have h2 : 1 + cay α ≠ 0 := by intro h; apply cay_ne hF hα; linear_combination h
  have h2' : (1 + α) + (1 - α) ≠ 0 := by
    rw [show (1 + α) + (1 - α) = 2 by ring]; exact two_ne_zero' hF
  unfold cay at h2 ⊢
  field_simp
  ring

omit hψ in
/-- `Σ_σ g(σ) = Σ_{α ≠ −1} g(cay α)` when `g(−1) = 0`. -/
theorem sum_cay (g : F → ℂ) (hg : g (-1) = 0) : ∑ σ, g σ = ∑ α ∈ univ.erase (-1 : F), g (cay α) := by
  rw [← sum_erase_add _ _ (mem_univ (-1 : F)), hg, add_zero]
  refine sum_nbij' cay cay ?_ ?_ ?_ ?_ ?_
  · intro α hα; exact mem_erase.2 ⟨cay_ne hF (ne_of_mem_erase hα), mem_univ _⟩
  · intro α hα; exact mem_erase.2 ⟨cay_ne hF (ne_of_mem_erase hα), mem_univ _⟩
  · intro α hα; exact cay_cay hF (ne_of_mem_erase hα)
  · intro α hα; exact cay_cay hF (ne_of_mem_erase hα)
  · intro α hα; rw [cay_cay hF (ne_of_mem_erase hα)]

/-- `T(α, β) = χ₄(αβ) χ̄₄((α + β)(1 + αβ))`. -/
def Tf (α β : F) : ℂ := ψ (α * β) * ψ⁻¹ ((α + β) * (1 + α * β))

/-- `H(cay(α)², cay(β)²) = χ₄(4) T(α, β)` for `α, β ≠ −1`. -/
theorem Hf_cay {α β : F} (hα : α ≠ -1) (hβ : β ≠ -1) :
    Hf ψ (cay α ^ 2) (cay β ^ 2) = ψ 4 * Tf ψ α β := by
  have h1 : 1 + α ≠ 0 := by intro h; apply hα; linear_combination h
  have h1' : 1 + β ≠ 0 := by intro h; apply hβ; linear_combination h
  have ea : 1 - cay α ^ 2 = 4 * α / (1 + α) ^ 2 := by unfold cay; field_simp; ring
  have eb : 1 - cay β ^ 2 = 4 * β / (1 + β) ^ 2 := by unfold cay; field_simp; ring
  have eab : 1 - cay α ^ 2 * cay β ^ 2 = 4 * ((α + β) * (1 + α * β)) / ((1 + α) ^ 2 * (1 + β) ^ 2) := by
    unfold cay; field_simp; ring
  unfold Hf Tf
  rw [ea, eb, eab]
  have a1 : ψ (4 * α / (1 + α) ^ 2) = ψ 4 * ψ α * ψ⁻¹ ((1 + α) ^ 2) := by rw [psi_div, map_mul]
  have a2 : ψ (4 * β / (1 + β) ^ 2) = ψ 4 * ψ β * ψ⁻¹ ((1 + β) ^ 2) := by rw [psi_div, map_mul]
  have a3 : ψ⁻¹ (4 * ((α + β) * (1 + α * β)) / ((1 + α) ^ 2 * (1 + β) ^ 2)) =
      ψ⁻¹ 4 * ψ⁻¹ ((α + β) * (1 + α * β)) * (ψ ((1 + α) ^ 2) * ψ ((1 + β) ^ 2)) := by
    rw [psi_inv_div, map_mul ψ⁻¹ 4, map_mul ψ ((1 + α) ^ 2) ((1 + β) ^ 2)]
  rw [a1, a2, a3, map_mul ψ α β]
  have u1 : ψ⁻¹ ((1 + α) ^ 2) * ψ ((1 + α) ^ 2) = 1 := psi_inv_mul_psi_apply ψ hψ _ (pow_ne_zero 2 h1)
  have u2 : ψ⁻¹ ((1 + β) ^ 2) * ψ ((1 + β) ^ 2) = 1 := psi_inv_mul_psi_apply ψ hψ _ (pow_ne_zero 2 h1')
  have h4 : (4 : F) ≠ 0 := by
    rw [show (4 : F) = 2 * 2 by norm_num]; exact mul_ne_zero (two_ne_zero' hF) (two_ne_zero' hF)
  have u3 : ψ⁻¹ 4 * ψ 4 = 1 := psi_inv_mul_psi_apply ψ hψ _ h4
  linear_combination (ψ 4 * ψ α * ψ β * ψ⁻¹ ((α + β) * (1 + α * β))) *
    (ψ⁻¹ ((1 + α) ^ 2) * ψ ((1 + α) ^ 2) * (ψ⁻¹ ((1 + β) ^ 2) * ψ ((1 + β) ^ 2)) * u3 +
      ψ⁻¹ ((1 + β) ^ 2) * ψ ((1 + β) ^ 2) * u1 + u2)

/-- `M' = Σ_{α, β} χ₄(αβ) χ̄₄((α + β)(1 + αβ))`. -/
def Mp : ℂ := ∑ α, ∑ β, Tf ψ α β

omit hF hψ in
theorem Tf_comm (α β : F) : Tf ψ α β = Tf ψ β α := by unfold Tf; ring_nf

/-- The row `α = −1`: `Σ_β T(−1, β) = J(χ₄, χ)`. -/
theorem Tf_row : ∑ β, Tf ψ (-1) β = jacobiSum ψ (qc F) := by
  rw [jacobiSum]
  refine sum_congr rfl fun β _ => ?_
  unfold Tf
  rw [show (-1 + β) * (1 + -1 * β) = (-1) * (1 - β) ^ 2 by ring, map_mul, map_mul, map_pow]
  have e1 : ψ⁻¹ (1 - β) ^ 2 = qc F (1 - β) := by rw [sq, ← MulChar.mul_apply, psi_inv_sq ψ hψ]
  have e2 : ψ (-1) * ψ⁻¹ (-1) = 1 := by
    rw [mul_comm]; exact psi_inv_mul_psi_apply ψ hψ (-1) (neg_ne_zero.2 one_ne_zero)
  rw [e1]
  linear_combination (ψ β * qc F (1 - β)) * e2

/-- **The main term**: `Σ_{σ, ξ} H(σ², ξ²) = χ₄(4) (M' − 2 J(χ₄, χ) + χ̄₄(−4))`. -/
theorem main_cay : ∑ σ, ∑ ξ, Hf ψ (σ ^ 2) (ξ ^ 2) =
    ψ 4 * (Mp ψ - 2 * jacobiSum ψ (qc F) + ψ⁻¹ (-4)) := by
  have g1 : ∀ s : F, Hf ψ s 1 = 0 := by intro s; simp [Hf]
  have g2 : ∀ x : F, Hf ψ 1 x = 0 := by intro x; simp [Hf]
  rw [sum_cay hF (fun σ => ∑ ξ, Hf ψ (σ ^ 2) (ξ ^ 2)) (by simp [g2])]
  have e1 : ∀ α ∈ univ.erase (-1 : F), ∑ ξ, Hf ψ (cay α ^ 2) (ξ ^ 2) =
      ∑ β ∈ univ.erase (-1 : F), ψ 4 * Tf ψ α β := by
    intro α hα
    rw [sum_cay hF (fun ξ => Hf ψ (cay α ^ 2) (ξ ^ 2)) (by simp [g1])]
    exact sum_congr rfl fun β hβ => Hf_cay hF ψ hψ (ne_of_mem_erase hα) (ne_of_mem_erase hβ)
  rw [sum_congr rfl e1]
  simp_rw [← mul_sum]
  congr 1
  have e2 : ∀ α : F, ∑ β ∈ univ.erase (-1 : F), Tf ψ α β = ∑ β, Tf ψ α β - Tf ψ α (-1) := by
    intro α; rw [← sum_erase_add _ _ (mem_univ (-1 : F))]; ring
  simp_rw [e2]
  rw [sum_sub_distrib]
  have r1 : ∑ α ∈ univ.erase (-1 : F), ∑ β, Tf ψ α β = Mp ψ - ∑ β, Tf ψ (-1) β := by
    rw [Mp, ← sum_erase_add _ _ (mem_univ (-1 : F))]; ring
  have r2 : ∑ α ∈ univ.erase (-1 : F), Tf ψ α (-1) = ∑ α, Tf ψ α (-1) - Tf ψ (-1) (-1) := by
    rw [← sum_erase_add _ _ (mem_univ (-1 : F))]; ring
  have r3 : ∑ α, Tf ψ α (-1) = ∑ α, Tf ψ (-1) α := sum_congr rfl fun α _ => Tf_comm ψ α (-1)
  have hc : Tf ψ (-1) (-1) = ψ⁻¹ (-4) := by unfold Tf; norm_num
  rw [r1, r2, r3, Tf_row hF ψ hψ, hc]
  ring

omit hF in
/-- `χ₄(4) = χ(2) = χ̄₄(4)`. -/
theorem psi_four : ψ 4 = qc F 2 ∧ ψ⁻¹ 4 = qc F 2 := by
  constructor
  · rw [show (4 : F) = 2 ^ 2 by norm_num, map_pow, ← MulChar.pow_apply' _ two_ne_zero, hψ]
  · rw [show (4 : F) = 2 ^ 2 by norm_num, map_pow, sq, ← MulChar.mul_apply, psi_inv_sq ψ hψ]

/-- **`Ω = χ₄(4) M'`**, for every `𝔽_q` with a quartic character. -/
theorem Omega_eq_Mp : Omega ψ = ψ 4 * Mp ψ := by
  rw [Omega_main hF ψ hψ, main_cay hF ψ hψ, jacobi_dup hF ψ (psi_ne_one hF ψ hψ)]
  have h2 := two_ne_zero' hF
  have h4 : (4 : F) ≠ 0 := by rw [show (4 : F) = 2 * 2 by norm_num]; exact mul_ne_zero h2 h2
  have e1 : ψ 4 * ψ⁻¹ (-4) = ψ⁻¹ (-1) := by
    rw [show (-4 : F) = (-1) * 4 by ring, map_mul]
    have := psi_inv_mul_psi_apply ψ hψ 4 h4
    linear_combination ψ⁻¹ (-1) * this
  obtain ⟨p4, q4⟩ := psi_four ψ hψ
  rw [q4]; rw [p4] at e1 ⊢
  linear_combination e1

/-! ## The `R₁ + R₂` side: `T(μ)` and `D(φ)` -/

/-- **`D(φ) = Σ_{B, P} φ(B) χ(P) 𝓛(B, P) = J(φ, χ)²`** for `φ² = χ` (here `φ = χ₄`). -/
theorem D_eq : ∑ B, ∑ P, ψ B * qc F P * L B P = jacobiSum ψ (qc F) ^ 2 := by
  have e1 : ∀ B : F, ∑ P, ψ B * qc F P * L B P =
      ψ B * ∑ r ∈ univ.erase (1 : F), qc F (B * r + r / (r - 1)) := by
    intro B
    have := sum_L hF B (fun P => qc F P)
    rw [MulChar.sum_eq_zero_of_ne_one (qc_ne_one hF), ite_self, sub_zero] at this
    rw [← this, mul_sum]; refine sum_congr rfl fun P _ => ?_; ring
  rw [sum_congr rfl fun B _ => e1 B]
  simp_rw [mul_sum]
  rw [sum_comm]
  have e2 : ∀ r ∈ univ.erase (1 : F), ∑ B, ψ B * qc F (B * r + r / (r - 1)) =
      ψ (-1) * jacobiSum ψ (qc F) * (qc F r * ψ (r - 1)) := by
    intro r hr
    have hr1 : r - 1 ≠ 0 := sub_ne_zero.2 (ne_of_mem_erase hr)
    have ex : ∀ B : F, B * r + r / (r - 1) = (r / (r - 1)) * ((r - 1) * B + 1) := by
      intro B; field_simp
    simp_rw [ex, map_mul]
    have : ∑ B, ψ B * (qc F (r / (r - 1)) * qc F ((r - 1) * B + 1)) =
        qc F (r / (r - 1)) * ∑ B, ψ B * qc F ((r - 1) * B + 1) := by
      rw [mul_sum]; refine sum_congr rfl fun B _ => ?_; ring
    rw [this, sum_two_point ψ (qc F) hr1 one_ne_zero, MulChar.map_one, mul_one,
      show -1 / (r - 1) = (-1) * (r - 1)⁻¹ by ring, map_mul, ← MulChar.inv_apply' ψ,
      div_eq_mul_inv, map_mul, qc_inv_apply]
    have e : qc F (r - 1) * ψ⁻¹ (r - 1) = ψ (r - 1) := by rw [← MulChar.mul_apply, qc_mul_psi_inv ψ hψ]
    linear_combination (qc F r * ψ (-1) * jacobiSum ψ (qc F)) * e
  rw [sum_congr rfl e2, ← mul_sum]
  have e3 : ∑ r ∈ univ.erase (1 : F), qc F r * ψ (r - 1) = ψ (-1) * jacobiSum ψ (qc F) := by
    have ext : ∑ r ∈ univ.erase (1 : F), qc F r * ψ (r - 1) = ∑ r, qc F r * ψ (r - 1) := by
      rw [← sum_erase_add _ _ (mem_univ (1 : F)), sub_self, MulChar.map_zero, mul_zero, add_zero]
    rw [ext, jacobiSum_comm, jacobiSum, mul_sum]
    refine sum_congr rfl fun r _ => ?_
    rw [show r - 1 = (-1) * (1 - r) by ring, map_mul]; ring
  rw [e3]
  have := psi_neg_one_sq ψ
  linear_combination jacobiSum ψ (qc F) ^ 2 * this

omit hF hψ in
theorem qc_nu (ν : F) (hν : ¬ IsSquare ν) : qc F ν = -1 := by
  rw [qc_apply, quadraticChar_neg_one_iff_not_isSquare.2 hν]; simp

omit hψ in
/-- `Σ_a g(c a²) = Σ_B (1 + χ(c) χ(B)) g(B)` for `c ≠ 0`. -/
theorem sum_sq_scaled {c : F} (hc : c ≠ 0) (g : F → ℂ) :
    ∑ a, g (c * a ^ 2) = ∑ B, (1 + qc F c * qc F B) * g B := by
  rw [sum_sq_C hF (fun t => g (c * t))]
  have he : Function.Bijective fun t : F => c * t :=
    Finite.injective_iff_bijective.1 fun s t h => mul_left_cancel₀ hc h
  rw [← Fintype.sum_bijective _ he (fun t => (1 + qc F c * qc F (c * t)) * g (c * t))
    (fun B => (1 + qc F c * qc F B) * g B) fun _ => rfl]
  refine sum_congr rfl fun t _ => ?_
  have hq : qc F c * qc F c = 1 := by rw [← map_mul, ← sq, qc_apply, quadraticChar_sq_one' hc]; simp
  rw [map_mul]
  linear_combination (qc F t * g (c * t)) * hq.symm

/-- `Σ_b χ(b) g(c b²) = χ̄₄(c) Σ_P (1 + χ(c) χ(P)) χ₄(P) g(P)` for `c ≠ 0`. -/
theorem sum_sq_scaled_qc {c : F} (hc : c ≠ 0) (g : F → ℂ) :
    ∑ b, qc F b * g (c * b ^ 2) = ψ⁻¹ c * ∑ P, (1 + qc F c * qc F P) * (ψ P * g P) := by
  have e : ∀ b : F, qc F b * g (c * b ^ 2) = ψ⁻¹ c * (fun t => ψ t * g t) (c * b ^ 2) := by
    intro b; simp only
    rw [map_mul ψ, map_pow, ← MulChar.pow_apply' _ two_ne_zero, hψ]
    have := psi_inv_mul_psi_apply ψ hψ c hc
    linear_combination (qc F b * g (c * b ^ 2)) * this.symm
  rw [sum_congr rfl fun b _ => e b, ← mul_sum, sum_sq_scaled hF hc (fun t => ψ t * g t)]

/-- **`T(μ) = Σ_{a, b} χ(b) 𝓛(μa², μνb²) = χ̄₄(μν) (χ(μ) J(χ₄, χ)² − J(χ̄₄, χ)²)`**, for every `μ`.
`𝓛(μa², μνb²) = χ_K(1 − μ(a + bι)²)` in `K = 𝔽_q(√ν)`. -/
theorem T_eq {ν : F} (hν : ¬ IsSquare ν) (μ : F) : ∑ a, ∑ b, qc F b * L (μ * a ^ 2) (μ * ν * b ^ 2) =
    ψ⁻¹ (μ * ν) * (qc F μ * jacobiSum ψ (qc F) ^ 2 - jacobiSum ψ⁻¹ (qc F) ^ 2) := by
  have hν0 : ν ≠ 0 := by rintro rfl; exact hν ⟨0, by ring⟩
  by_cases hμ : μ = 0
  · subst hμ
    simp only [zero_mul, mulChar_apply_zero, zero_mul]
    rw [sum_eq_zero fun a _ => by rw [← sum_mul, MulChar.sum_eq_zero_of_ne_one (qc_ne_one hF), zero_mul]]
  have hμν : μ * ν ≠ 0 := mul_ne_zero hμ hν0
  have hψ' : ψ⁻¹ ^ 2 = qc F := by rw [sq, psi_inv_sq ψ hψ]
  rw [sum_sq_scaled hF hμ (fun B => ∑ b, qc F b * L B (μ * ν * b ^ 2))]
  have e1 : ∀ B : F, ∑ b, qc F b * L B (μ * ν * b ^ 2) =
      ψ⁻¹ (μ * ν) * ∑ P, (1 - qc F μ * qc F P) * (ψ P * L B P) := by
    intro B
    rw [sum_sq_scaled_qc hF ψ hψ hμν (fun P => L B P), map_mul (qc F) μ ν, qc_nu ν hν]
    congr 1; refine sum_congr rfl fun P _ => ?_; ring
  rw [sum_congr rfl fun B _ => by rw [e1 B]]
  have hq : qc F μ * qc F μ = 1 := by rw [← map_mul, ← sq, qc_apply, quadraticChar_sq_one' hμ]; simp
  have t0 : ∀ φ : MulChar F ℂ, φ ≠ 1 → ∑ B, ∑ P, φ P * L B P = 0 := by
    intro φ hφ
    rw [sum_comm]
    have : ∀ P : F, ∑ B, φ P * L B P = -φ P := by
      intro P
      by_cases hP : P = 0
      · subst hP; simp
      · rw [← mul_sum, sum_L_const hF hP]; ring
    rw [sum_congr rfl fun P _ => this P, sum_neg_distrib, MulChar.sum_eq_zero_of_ne_one hφ, neg_zero]
  have dsw : ∀ φ : MulChar F ℂ, ∑ B, ∑ P, qc F B * φ P * L B P = ∑ B, ∑ P, φ B * qc F P * L B P := by
    intro φ
    rw [sum_comm]
    exact sum_congr rfl fun P _ => sum_congr rfl fun B _ => by rw [L_comm]; ring
  have D1 := D_eq hF ψ hψ
  have D2 := D_eq hF ψ⁻¹ hψ'
  have expand : ∑ B, (1 + qc F μ * qc F B) * (ψ⁻¹ (μ * ν) * ∑ P, (1 - qc F μ * qc F P) * (ψ P * L B P)) =
      ψ⁻¹ (μ * ν) * (∑ B, ∑ P, ψ P * L B P - qc F μ * ∑ B, ∑ P, ψ⁻¹ P * L B P +
        qc F μ * ∑ B, ∑ P, qc F B * ψ P * L B P - (qc F μ * qc F μ) * ∑ B, ∑ P, qc F B * ψ⁻¹ P * L B P) := by
    have pt : ∀ B P : F, (1 + qc F μ * qc F B) * (ψ⁻¹ (μ * ν) * ((1 - qc F μ * qc F P) * (ψ P * L B P))) =
        ψ⁻¹ (μ * ν) * (ψ P * L B P - qc F μ * (ψ⁻¹ P * L B P) + qc F μ * (qc F B * ψ P * L B P) -
          (qc F μ * qc F μ) * (qc F B * ψ⁻¹ P * L B P)) := by
      intro B P
      have e : qc F P * ψ P = ψ⁻¹ P := by rw [← MulChar.mul_apply, qc_mul_psi ψ hψ]
      linear_combination (-(qc F μ) * ψ⁻¹ (μ * ν) * L B P * (1 + qc F μ * qc F B)) * e
    rw [sum_congr rfl fun B _ => by rw [mul_sum, mul_sum]]
    rw [sum_congr rfl fun B _ => sum_congr rfl fun P _ => pt B P]
    simp only [← mul_sum, sum_add_distrib, sum_sub_distrib]
  rw [expand, t0 ψ (psi_ne_one hF ψ hψ), t0 ψ⁻¹ (psi_inv_ne_one hF ψ hψ), dsw ψ, dsw ψ⁻¹, D1, D2, hq]
  ring

/-- **`R₁ + R₂ = −Σ_μ (χ(μ + ν) + χ(ν − μ)) T(μ) = (1 + χ₄(−1)) (J(χ₄, χ)³ + J(χ̄₄, χ)³)`**. -/
theorem R12_eq {ν : F} (hν : ¬ IsSquare ν) : -∑ μ, (qc F (μ + ν) + qc F (ν - μ)) *
      (ψ⁻¹ (μ * ν) * (qc F μ * jacobiSum ψ (qc F) ^ 2 - jacobiSum ψ⁻¹ (qc F) ^ 2)) =
    (1 + ψ (-1)) * (jacobiSum ψ (qc F) ^ 3 + jacobiSum ψ⁻¹ (qc F) ^ 3) := by
  have hν0 : ν ≠ 0 := by rintro rfl; exact hν ⟨0, by ring⟩
  have hqν := qc_nu ν hν
  -- the two line sums
  have l1 : ∀ φ : MulChar F ℂ, ∑ μ, φ μ * qc F (μ + ν) = φ (-ν) * qc F ν * jacobiSum φ (qc F) := by
    intro φ
    have := sum_two_point φ (qc F) one_ne_zero hν0
    rw [show -ν / 1 = -ν by ring] at this
    rw [show ∑ μ, φ μ * qc F (μ + ν) = ∑ μ, φ μ * qc F (1 * μ + ν) by
      refine sum_congr rfl fun μ _ => ?_; ring_nf, this]
  have l2 : ∀ φ : MulChar F ℂ, ∑ μ, φ μ * qc F (ν - μ) = φ ν * qc F ν * jacobiSum φ (qc F) := by
    intro φ
    have := sum_two_point φ (qc F) (neg_ne_zero.2 one_ne_zero) hν0
    rw [show -ν / -1 = ν by ring] at this
    rw [show ∑ μ, φ μ * qc F (ν - μ) = ∑ μ, φ μ * qc F (-1 * μ + ν) by
      refine sum_congr rfl fun μ _ => ?_; ring_nf, this]
  have e : ∀ μ : F, (qc F (μ + ν) + qc F (ν - μ)) *
      (ψ⁻¹ (μ * ν) * (qc F μ * jacobiSum ψ (qc F) ^ 2 - jacobiSum ψ⁻¹ (qc F) ^ 2)) =
      ψ⁻¹ ν * jacobiSum ψ (qc F) ^ 2 * (ψ μ * qc F (μ + ν) + ψ μ * qc F (ν - μ)) -
        ψ⁻¹ ν * jacobiSum ψ⁻¹ (qc F) ^ 2 * (ψ⁻¹ μ * qc F (μ + ν) + ψ⁻¹ μ * qc F (ν - μ)) := by
    intro μ
    have a : ψ⁻¹ μ * qc F μ = ψ μ := by rw [mul_comm, ← MulChar.mul_apply, qc_mul_psi_inv ψ hψ]
    rw [map_mul]
    linear_combination (ψ⁻¹ ν * jacobiSum ψ (qc F) ^ 2 * (qc F (μ + ν) + qc F (ν - μ))) * a
  rw [sum_congr rfl fun μ _ => e μ, sum_sub_distrib, ← mul_sum, ← mul_sum, sum_add_distrib, sum_add_distrib,
    l1, l2, l1, l2, hqν]
  have m1 : ψ (-ν) = ψ (-1) * ψ ν := by rw [← map_mul]; ring_nf
  have m2 : ψ⁻¹ (-ν) = ψ⁻¹ (-1) * ψ⁻¹ ν := by rw [← map_mul]; ring_nf
  have n1 : ψ⁻¹ ν * ψ ν = 1 := psi_inv_mul_psi_apply ψ hψ ν hν0
  have n2 : ψ⁻¹ ν * ψ⁻¹ ν = -1 := by rw [← MulChar.mul_apply, psi_inv_sq ψ hψ, hqν]
  have n3 : ψ⁻¹ (-1) = ψ (-1) := by
    have h1 := psi_inv_mul_psi_apply ψ hψ (-1) (neg_ne_zero.2 one_ne_zero)
    have h2 := psi_neg_one_sq ψ
    linear_combination ψ (-1) * h1 - ψ⁻¹ (-1) * h2
  rw [m1, m2, n3]
  linear_combination (jacobiSum ψ (qc F) ^ 3 * (ψ (-1) + 1)) * n1 -
    (jacobiSum ψ⁻¹ (qc F) ^ 3 * (ψ (-1) + 1)) * n2

/-! ## `U₄ᶜ` in coordinates: `2 U₄ᶜ = V − χ₄(ν) H` -/

/-- `U₄ᶜ = Σ_{a, b, κ} χ₄(κ) χ̄₄(1 − 2b) 𝓛(κa², κνb²) 𝓛(κa², κν(b − 1)²)`: in `K = 𝔽_q(√ν)`, `z = a + bι`,
`𝓛(κa², κνb²) = χ_K(1 − κz²)` and `𝓛(κa², κν(b − 1)²) = χ_K(1 − κ(z − ι)²)`. -/
def U4c (ν : F) : ℂ :=
  ∑ a, ∑ b, ∑ κ, ψ κ * ψ⁻¹ (1 - 2 * b) * (L (κ * a ^ 2) (κ * ν * b ^ 2) * L (κ * a ^ 2) (κ * ν * (b - 1) ^ 2))

/-- The vertical correlation `V = Σ_x Σ_{t, t'} χ̄₄(t'² − t²) 𝓛(x², νt²) 𝓛(x², νt'²)`. -/
def Vs (ν : F) : ℂ := ∑ x, ∑ t, ∑ t', ψ⁻¹ (t' ^ 2 - t ^ 2) * L (x ^ 2) (ν * t ^ 2) * L (x ^ 2) (ν * t' ^ 2)

/-- The horizontal correlation `H = Σ_t Σ_{x, x'} χ̄₄(x'² − x²) 𝓛(x², νt²) 𝓛(x'², νt²)`. -/
def Hs (ν : F) : ℂ := ∑ t, ∑ x, ∑ x', ψ⁻¹ (x' ^ 2 - x ^ 2) * L (x ^ 2) (ν * t ^ 2) * L (x' ^ 2) (ν * t ^ 2)

omit hψ in
/-- `Σ_m f(m²) + Σ_m f(νm²) = 2 Σ_κ f(κ)` for `ν` a non-square. -/
theorem sum_sq_add_nu {ν : F} (hν : ¬ IsSquare ν) (f : F → ℂ) :
    ∑ m, f (m ^ 2) + ∑ m, f (ν * m ^ 2) = 2 * ∑ κ, f κ := by
  have hν0 : ν ≠ 0 := by rintro rfl; exact hν ⟨0, by ring⟩
  rw [sum_sq_C hF, sum_sq_scaled hF hν0, qc_nu ν hν, ← sum_add_distrib, mul_sum]
  refine sum_congr rfl fun κ _ => ?_; ring

omit hF in
theorem psi_cube : ψ * ψ * ψ = ψ⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, ← psi_pow_four ψ hψ]; simp [pow_succ]

/-- The square part: `Σ_m G(m²) = V`. -/
theorem sq_part (ν : F) :
    ∑ m, ∑ a, ∑ b, ψ (m ^ 2) * ψ⁻¹ (1 - 2 * b) *
      (L (m ^ 2 * a ^ 2) (m ^ 2 * ν * b ^ 2) * L (m ^ 2 * a ^ 2) (m ^ 2 * ν * (b - 1) ^ 2)) = Vs ψ ν := by
  have e1 : ∀ m : F, ∑ a, ∑ b, ψ (m ^ 2) * ψ⁻¹ (1 - 2 * b) *
      (L (m ^ 2 * a ^ 2) (m ^ 2 * ν * b ^ 2) * L (m ^ 2 * a ^ 2) (m ^ 2 * ν * (b - 1) ^ 2)) =
      ∑ x, ∑ t, ψ⁻¹ (m * (m - 2 * t)) * L (x ^ 2) (ν * t ^ 2) * L (x ^ 2) (ν * (t - m) ^ 2) := by
    intro m
    by_cases hm : m = 0
    · subst hm; simp
    have he : Function.Bijective fun a : F => a / m :=
      Finite.injective_iff_bijective.1 fun a b h => by simpa [div_left_inj' hm] using h
    rw [← Fintype.sum_bijective _ he (fun x => ∑ b, ψ (m ^ 2) * ψ⁻¹ (1 - 2 * b) *
      (L (m ^ 2 * (x / m) ^ 2) (m ^ 2 * ν * b ^ 2) * L (m ^ 2 * (x / m) ^ 2) (m ^ 2 * ν * (b - 1) ^ 2)))
      (fun a => ∑ b, ψ (m ^ 2) * ψ⁻¹ (1 - 2 * b) *
      (L (m ^ 2 * a ^ 2) (m ^ 2 * ν * b ^ 2) * L (m ^ 2 * a ^ 2) (m ^ 2 * ν * (b - 1) ^ 2))) fun _ => rfl]
    refine sum_congr rfl fun x _ => ?_
    rw [← Fintype.sum_bijective _ he (fun t => ψ (m ^ 2) * ψ⁻¹ (1 - 2 * (t / m)) *
      (L (m ^ 2 * (x / m) ^ 2) (m ^ 2 * ν * (t / m) ^ 2) * L (m ^ 2 * (x / m) ^ 2) (m ^ 2 * ν * (t / m - 1) ^ 2)))
      (fun b => ψ (m ^ 2) * ψ⁻¹ (1 - 2 * b) *
      (L (m ^ 2 * (x / m) ^ 2) (m ^ 2 * ν * b ^ 2) * L (m ^ 2 * (x / m) ^ 2) (m ^ 2 * ν * (b - 1) ^ 2))) fun _ => rfl]
    refine sum_congr rfl fun t _ => ?_
    have c1 : m ^ 2 * (x / m) ^ 2 = x ^ 2 := by field_simp
    have c2 : m ^ 2 * ν * (t / m) ^ 2 = ν * t ^ 2 := by field_simp
    have c3 : m ^ 2 * ν * (t / m - 1) ^ 2 = ν * (t - m) ^ 2 := by field_simp
    have c4 : 1 - 2 * (t / m) = (m - 2 * t) / m := by field_simp
    rw [c1, c2, c3, c4, psi_inv_div, map_mul ψ⁻¹ m (m - 2 * t)]
    have hc : ψ (m ^ 2) * ψ m = ψ⁻¹ m := by
      rw [map_pow, ← psi_cube ψ hψ, MulChar.mul_apply, MulChar.mul_apply]; ring
    linear_combination (ψ⁻¹ (m - 2 * t) * (L (x ^ 2) (ν * t ^ 2) * L (x ^ 2) (ν * (t - m) ^ 2))) * hc
  rw [sum_congr rfl fun m _ => e1 m, Vs, sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun t _ => ?_
  have he : Function.Bijective fun m : F => t - m :=
    Finite.injective_iff_bijective.1 fun a b h => by simpa using h
  rw [← Fintype.sum_bijective _ he (fun m => ψ⁻¹ ((t - m) ^ 2 - t ^ 2) * L (x ^ 2) (ν * t ^ 2) *
    L (x ^ 2) (ν * (t - m) ^ 2)) (fun t' => ψ⁻¹ (t' ^ 2 - t ^ 2) * L (x ^ 2) (ν * t ^ 2) * L (x ^ 2) (ν * t' ^ 2))
    fun _ => rfl]
  refine sum_congr rfl fun m _ => ?_
  congr 3; ring

/-- The non-square part: `Σ_m G(νm²) = −χ₄(ν) H`. -/
theorem nsq_part {ν : F} (hν : ¬ IsSquare ν) :
    ∑ m, ∑ a, ∑ b, ψ (ν * m ^ 2) * ψ⁻¹ (1 - 2 * b) *
      (L (ν * m ^ 2 * a ^ 2) (ν * m ^ 2 * ν * b ^ 2) * L (ν * m ^ 2 * a ^ 2) (ν * m ^ 2 * ν * (b - 1) ^ 2)) =
      -(ψ ν * Hs ψ ν) := by
  have hν0 : ν ≠ 0 := by rintro rfl; exact hν ⟨0, by ring⟩
  have e1 : ∀ m : F, ∑ a, ∑ b, ψ (ν * m ^ 2) * ψ⁻¹ (1 - 2 * b) *
      (L (ν * m ^ 2 * a ^ 2) (ν * m ^ 2 * ν * b ^ 2) * L (ν * m ^ 2 * a ^ 2) (ν * m ^ 2 * ν * (b - 1) ^ 2)) =
      -(ψ ν * ∑ t, ∑ x, ψ⁻¹ ((m * ν) * (m * ν - 2 * x)) * L (x ^ 2) (ν * t ^ 2) * L ((x - m * ν) ^ 2) (ν * t ^ 2)) := by
    intro m
    by_cases hm : m = 0
    · subst hm; simp
    have hM : m * ν ≠ 0 := mul_ne_zero hm hν0
    have he : Function.Bijective fun a : F => a / m :=
      Finite.injective_iff_bijective.1 fun a b h => by simpa [div_left_inj' hm] using h
    have he' : Function.Bijective fun b : F => b / (m * ν) :=
      Finite.injective_iff_bijective.1 fun a b h => by simpa [div_left_inj' hM] using h
    rw [mul_sum]
    rw [← Fintype.sum_bijective _ he (fun t => ∑ b, ψ (ν * m ^ 2) * ψ⁻¹ (1 - 2 * b) *
      (L (ν * m ^ 2 * (t / m) ^ 2) (ν * m ^ 2 * ν * b ^ 2) * L (ν * m ^ 2 * (t / m) ^ 2) (ν * m ^ 2 * ν * (b - 1) ^ 2)))
      (fun a => ∑ b, ψ (ν * m ^ 2) * ψ⁻¹ (1 - 2 * b) *
      (L (ν * m ^ 2 * a ^ 2) (ν * m ^ 2 * ν * b ^ 2) * L (ν * m ^ 2 * a ^ 2) (ν * m ^ 2 * ν * (b - 1) ^ 2))) fun _ => rfl]
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun t _ => ?_
    rw [← Fintype.sum_bijective _ he' (fun x => ψ (ν * m ^ 2) * ψ⁻¹ (1 - 2 * (x / (m * ν))) *
      (L (ν * m ^ 2 * (t / m) ^ 2) (ν * m ^ 2 * ν * (x / (m * ν)) ^ 2) *
        L (ν * m ^ 2 * (t / m) ^ 2) (ν * m ^ 2 * ν * (x / (m * ν) - 1) ^ 2)))
      (fun b => ψ (ν * m ^ 2) * ψ⁻¹ (1 - 2 * b) *
      (L (ν * m ^ 2 * (t / m) ^ 2) (ν * m ^ 2 * ν * b ^ 2) * L (ν * m ^ 2 * (t / m) ^ 2) (ν * m ^ 2 * ν * (b - 1) ^ 2)))
      fun _ => rfl]
    rw [mul_sum, ← sum_neg_distrib]
    refine sum_congr rfl fun x _ => ?_
    have c1 : ν * m ^ 2 * (t / m) ^ 2 = ν * t ^ 2 := by field_simp
    have c2 : ν * m ^ 2 * ν * (x / (m * ν)) ^ 2 = x ^ 2 := by field_simp
    have c3 : ν * m ^ 2 * ν * (x / (m * ν) - 1) ^ 2 = (x - m * ν) ^ 2 := by field_simp
    have c4 : 1 - 2 * (x / (m * ν)) = (m * ν - 2 * x) / (m * ν) := by field_simp
    rw [c1, c2, c3, c4, psi_inv_div, L_comm (ν * t ^ 2) (x ^ 2), L_comm (ν * t ^ 2) ((x - m * ν) ^ 2),
      map_mul ψ⁻¹ (m * ν) (m * ν - 2 * x)]
    have hqν := qc_nu ν hν
    have k1 : ψ (ν * m ^ 2) * ψ (m * ν) = -(ψ ν * ψ⁻¹ (m * ν)) := by
      have a1 : ψ ν * ψ ν = -1 := by rw [← MulChar.mul_apply, ← sq, hψ, hqν]
      have a2 : ψ m * ψ m * ψ m = ψ⁻¹ m := by rw [← MulChar.mul_apply, ← MulChar.mul_apply, psi_cube ψ hψ]
      have a3 : ψ⁻¹ ν * ψ ν = 1 := psi_inv_mul_psi_apply ψ hψ ν hν0
      rw [map_mul, map_pow, map_mul, map_mul ψ⁻¹]
      linear_combination (ψ m * ψ m * ψ m) * a1 - a2 + ψ⁻¹ m * a3
    linear_combination (ψ⁻¹ (m * ν - 2 * x) * (L (x ^ 2) (ν * t ^ 2) * L ((x - m * ν) ^ 2) (ν * t ^ 2))) * k1
  rw [sum_congr rfl fun m _ => e1 m, sum_neg_distrib, ← mul_sum, Hs]
  congr 2
  rw [sum_comm]
  refine sum_congr rfl fun t _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  have he : Function.Bijective fun m : F => x - m * ν :=
    Finite.injective_iff_bijective.1 fun a b h => mul_right_cancel₀ hν0 (by simpa using h)
  rw [← Fintype.sum_bijective _ he (fun m => ψ⁻¹ ((x - m * ν) ^ 2 - x ^ 2) * L (x ^ 2) (ν * t ^ 2) *
    L ((x - m * ν) ^ 2) (ν * t ^ 2)) (fun x' => ψ⁻¹ (x' ^ 2 - x ^ 2) * L (x ^ 2) (ν * t ^ 2) * L (x' ^ 2) (ν * t ^ 2))
    fun _ => rfl]
  refine sum_congr rfl fun m _ => ?_
  congr 3; ring

/-- **`2 U₄ᶜ = V − χ₄(ν) H`**. -/
theorem U4c_eq {ν : F} (hν : ¬ IsSquare ν) : 2 * U4c ψ ν = Vs ψ ν - ψ ν * Hs ψ ν := by
  have hG : U4c ψ ν = ∑ κ, ∑ a, ∑ b, ψ κ * ψ⁻¹ (1 - 2 * b) *
      (L (κ * a ^ 2) (κ * ν * b ^ 2) * L (κ * a ^ 2) (κ * ν * (b - 1) ^ 2)) := by
    rw [U4c, show (∑ a, ∑ b, ∑ κ, ψ κ * ψ⁻¹ (1 - 2 * b) *
        (L (κ * a ^ 2) (κ * ν * b ^ 2) * L (κ * a ^ 2) (κ * ν * (b - 1) ^ 2))) =
        ∑ a, ∑ κ, ∑ b, ψ κ * ψ⁻¹ (1 - 2 * b) *
        (L (κ * a ^ 2) (κ * ν * b ^ 2) * L (κ * a ^ 2) (κ * ν * (b - 1) ^ 2)) from
      sum_congr rfl fun a _ => sum_comm, sum_comm]
  rw [hG, ← sum_sq_add_nu hF hν (fun κ => ∑ a, ∑ b, ψ κ * ψ⁻¹ (1 - 2 * b) *
      (L (κ * a ^ 2) (κ * ν * b ^ 2) * L (κ * a ^ 2) (κ * ν * (b - 1) ^ 2))), sq_part hF ψ hψ ν, nsq_part hF ψ hψ hν]
  ring

/-- `S₁₁₁ = Σ_{B, P, P'} χ(B) χ(P) χ(P') χ̄₄(P' − P) 𝓛(B, P) 𝓛(B, P')`, the piece still to evaluate. -/
def S111 : ℂ := ∑ B, ∑ P, ∑ P', qc F B * qc F P * qc F P' * ψ⁻¹ (P' - P) * L B P * L B P'

/-- The kernel `k(B, P, P') = χ̄₄(P' − P) 𝓛(B, P) 𝓛(B, P')`. -/
def kk (B P P' : F) : ℂ := ψ⁻¹ (P' - P) * L B P * L B P'

/-- `V = χ₄(ν) Σ (1 + χ(B))(1 − χ(P))(1 − χ(P')) k(B, P, P')`. -/
theorem Vs_C {ν : F} (hν : ¬ IsSquare ν) :
    Vs ψ ν = ψ ν * ∑ B, ∑ P, ∑ P', (1 + qc F B) * (1 - qc F P) * (1 - qc F P') * kk ψ B P P' := by
  have hν0 : ν ≠ 0 := by rintro rfl; exact hν ⟨0, by ring⟩
  have hqν := qc_nu ν hν
  have hk : ∀ x t t' : F, ψ⁻¹ (t' ^ 2 - t ^ 2) * L (x ^ 2) (ν * t ^ 2) * L (x ^ 2) (ν * t' ^ 2) =
      ψ ν * kk ψ (x ^ 2) (ν * t ^ 2) (ν * t' ^ 2) := by
    intro x t t'
    unfold kk
    rw [show ν * t' ^ 2 - ν * t ^ 2 = ν * (t' ^ 2 - t ^ 2) by ring, map_mul]
    have := psi_inv_mul_psi_apply ψ hψ ν hν0
    linear_combination (ψ⁻¹ (t' ^ 2 - t ^ 2) * L (x ^ 2) (ν * t ^ 2) * L (x ^ 2) (ν * t' ^ 2)) * this.symm
  rw [Vs]
  simp_rw [hk, ← mul_sum]
  congr 1
  rw [sum_sq_C hF (fun B => ∑ t, ∑ t', kk ψ B (ν * t ^ 2) (ν * t' ^ 2))]
  refine sum_congr rfl fun B _ => ?_
  have e1 : ∀ t : F, ∑ t', kk ψ B (ν * t ^ 2) (ν * t' ^ 2) = ∑ P', (1 - qc F P') * kk ψ B (ν * t ^ 2) P' := by
    intro t
    rw [sum_sq_scaled hF hν0 (fun P' => kk ψ B (ν * t ^ 2) P'), hqν]
    refine sum_congr rfl fun P' _ => ?_; ring
  rw [sum_congr rfl fun t _ => e1 t, sum_comm]
  have e2 : ∀ P' : F, ∑ t, (1 - qc F P') * kk ψ B (ν * t ^ 2) P' = ∑ P, (1 - qc F P) * ((1 - qc F P') * kk ψ B P P') := by
    intro P'
    rw [sum_sq_scaled hF hν0 (fun P => (1 - qc F P') * kk ψ B P P'), hqν]
    refine sum_congr rfl fun P _ => ?_; ring
  rw [sum_congr rfl fun P' _ => e2 P', sum_comm, mul_sum]
  refine sum_congr rfl fun P _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun P' _ => ?_
  ring

/-- `H = Σ (1 − χ(B))(1 + χ(P))(1 + χ(P')) k(B, P, P')`. -/
theorem Hs_C {ν : F} (hν : ¬ IsSquare ν) :
    Hs ψ ν = ∑ B, ∑ P, ∑ P', (1 - qc F B) * (1 + qc F P) * (1 + qc F P') * kk ψ B P P' := by
  have hν0 : ν ≠ 0 := by rintro rfl; exact hν ⟨0, by ring⟩
  have hqν := qc_nu ν hν
  rw [Hs]
  have e0 : ∀ t : F, ∑ x, ∑ x', ψ⁻¹ (x' ^ 2 - x ^ 2) * L (x ^ 2) (ν * t ^ 2) * L (x' ^ 2) (ν * t ^ 2) =
      ∑ P, ∑ P', (1 + qc F P) * (1 + qc F P') * kk ψ (ν * t ^ 2) P P' := by
    intro t
    have e1 : ∀ x : F, ∑ x', ψ⁻¹ (x' ^ 2 - x ^ 2) * L (x ^ 2) (ν * t ^ 2) * L (x' ^ 2) (ν * t ^ 2) =
        ∑ P', (1 + qc F P') * kk ψ (ν * t ^ 2) (x ^ 2) P' := by
      intro x
      rw [sum_sq_C hF (fun P' => ψ⁻¹ (P' - x ^ 2) * L (x ^ 2) (ν * t ^ 2) * L P' (ν * t ^ 2))]
      refine sum_congr rfl fun P' _ => ?_
      unfold kk; rw [L_comm (x ^ 2), L_comm P']
    rw [sum_congr rfl fun x _ => e1 x, sum_sq_C hF (fun P => ∑ P', (1 + qc F P') * kk ψ (ν * t ^ 2) P P')]
    refine sum_congr rfl fun P _ => ?_
    rw [mul_sum]; refine sum_congr rfl fun P' _ => ?_; ring
  rw [sum_congr rfl fun t _ => e0 t, sum_sq_scaled hF hν0 (fun B => ∑ P, ∑ P', (1 + qc F P) * (1 + qc F P') * kk ψ B P P'),
    hqν]
  refine sum_congr rfl fun B _ => ?_
  rw [mul_sum]; refine sum_congr rfl fun P _ => ?_
  rw [mul_sum]; refine sum_congr rfl fun P' _ => ?_
  ring

/-- **`U₄ᶜ = χ₄(ν) (S₁₁₁ − (1 + χ₄(−1)) S₀₁₀ + S₁₀₀)`**: the χ₄-part of the count reduced to the correlation sums. -/
theorem U4c_S {ν : F} (hν : ¬ IsSquare ν) :
    U4c ψ ν = ψ ν * (S111 ψ - (1 + ψ (-1)) * ∑ B, ∑ P, ∑ P', qc F P * ψ⁻¹ (P' - P) * L B P * L B P' +
      ∑ B, ∑ P, ∑ P', qc F B * ψ⁻¹ (P' - P) * L B P * L B P') := by
  have h2 := U4c_eq hF ψ hψ hν
  rw [Vs_C hF ψ hψ hν, Hs_C hF ψ hψ hν] at h2
  -- `S₀₀₁ = χ₄(−1) S₀₁₀` by `P ↔ P'`
  have s001 : ∑ B, ∑ P, ∑ P', qc F P' * kk ψ B P P' =
      ψ (-1) * ∑ B, ∑ P, ∑ P', qc F P * ψ⁻¹ (P' - P) * L B P * L B P' := by
    rw [mul_sum]; refine sum_congr rfl fun B _ => ?_
    rw [sum_comm, mul_sum]; refine sum_congr rfl fun P _ => ?_
    rw [mul_sum]; refine sum_congr rfl fun P' _ => ?_
    unfold kk
    rw [show P - P' = (-1) * (P' - P) by ring, map_mul]
    have n3 : ψ⁻¹ (-1) = ψ (-1) := by
      have h1 := psi_inv_mul_psi_apply ψ hψ (-1) (neg_ne_zero.2 one_ne_zero)
      have h2 := psi_neg_one_sq ψ
      linear_combination ψ (-1) * h1 - ψ⁻¹ (-1) * h2
    rw [n3]; ring
  have expand : ∀ B P P' : F, (1 + qc F B) * (1 - qc F P) * (1 - qc F P') * kk ψ B P P' -
      (1 - qc F B) * (1 + qc F P) * (1 + qc F P') * kk ψ B P P' =
      2 * (qc F B * qc F P * qc F P' * ψ⁻¹ (P' - P) * L B P * L B P') -
        2 * (qc F P * ψ⁻¹ (P' - P) * L B P * L B P') - 2 * (qc F P' * kk ψ B P P') +
          2 * (qc F B * ψ⁻¹ (P' - P) * L B P * L B P') := by
    intro B P P'; unfold kk; ring
  have hdiff : ∑ B, ∑ P, ∑ P', (1 + qc F B) * (1 - qc F P) * (1 - qc F P') * kk ψ B P P' -
      ∑ B, ∑ P, ∑ P', (1 - qc F B) * (1 + qc F P) * (1 + qc F P') * kk ψ B P P' =
      2 * S111 ψ - 2 * (∑ B, ∑ P, ∑ P', qc F P * ψ⁻¹ (P' - P) * L B P * L B P') -
        2 * (∑ B, ∑ P, ∑ P', qc F P' * kk ψ B P P') + 2 * ∑ B, ∑ P, ∑ P', qc F B * ψ⁻¹ (P' - P) * L B P * L B P' := by
    have hd1 : ∑ B, ∑ P, ∑ P', (1 + qc F B) * (1 - qc F P) * (1 - qc F P') * kk ψ B P P' -
        ∑ B, ∑ P, ∑ P', (1 - qc F B) * (1 + qc F P) * (1 + qc F P') * kk ψ B P P' =
        ∑ B, ∑ P, ∑ P', ((1 + qc F B) * (1 - qc F P) * (1 - qc F P') * kk ψ B P P' -
          (1 - qc F B) * (1 + qc F P) * (1 + qc F P') * kk ψ B P P') := by
      simp only [sum_sub_distrib]
    rw [hd1]
    simp only [expand, sum_add_distrib, sum_sub_distrib, ← mul_sum, S111]
  rw [s001] at hdiff
  have hν0 : ν ≠ 0 := by rintro rfl; exact hν ⟨0, by ring⟩
  have : 2 * U4c ψ ν = ψ ν * (2 * S111 ψ - 2 * (∑ B, ∑ P, ∑ P', qc F P * ψ⁻¹ (P' - P) * L B P * L B P') -
      2 * (ψ (-1) * ∑ B, ∑ P, ∑ P', qc F P * ψ⁻¹ (P' - P) * L B P * L B P') +
      2 * ∑ B, ∑ P, ∑ P', qc F B * ψ⁻¹ (P' - P) * L B P * L B P') := by
    rw [h2, ← hdiff]; ring
  linear_combination this / 2

/-! ## The octic character: `M' = J(χ₈, χ̄₄)² + J(χ₈⁵, χ̄₄)²` -/

section Octic

variable (ψ₈ : MulChar F ℂ) (h8 : ψ₈ ^ 2 = ψ)
include h8

/-- **The octic lift**: `Σ_α χ₄(α) f(α²) = Σ_t (χ₈(t) + χ₈⁵(t)) f(t)`. -/
theorem octic_lift (f : F → ℂ) : ∑ α, ψ α * f (α ^ 2) = ∑ t, (ψ₈ t + (ψ₈ ^ 5) t) * f t := by
  have e : ∀ α : F, ψ α * f (α ^ 2) = (fun t => ψ₈ t * f t) (α ^ 2) := by
    intro α; simp only; rw [map_pow, ← MulChar.pow_apply' _ two_ne_zero, h8]
  rw [sum_congr rfl fun α _ => e α, sum_sq_C hF (fun t => ψ₈ t * f t)]
  refine sum_congr rfl fun t _ => ?_
  have hq : qc F = ψ₈ ^ 4 := by rw [← hψ, ← h8, ← pow_mul]
  have : qc F t * ψ₈ t = (ψ₈ ^ 5) t := by rw [← MulChar.mul_apply, hq, ← pow_succ]
  linear_combination f t * this

omit hF hψ h8 in
/-- `Σ_t φ(t) χ̄₄(1 + γ t) = φ(−1) φ̄(γ) J(φ, χ̄₄)` for `γ ≠ 0`. -/
theorem sum_phi_line (φ : MulChar F ℂ) {γ : F} (hγ : γ ≠ 0) :
    ∑ t, φ t * ψ⁻¹ (1 + γ * t) = φ (-1) * φ⁻¹ γ * jacobiSum φ ψ⁻¹ := by
  rw [sum_congr rfl fun t _ => by rw [add_comm], sum_two_point φ ψ⁻¹ hγ one_ne_zero]
  rw [show -1 / γ = (-1) * γ⁻¹ by ring, map_mul, ← MulChar.inv_apply' φ, MulChar.map_one]
  ring

omit hF hψ h8 in
/-- `Σ_γ φ(γ) χ̄₄(1 + γ) = φ(−1) J(φ, χ̄₄)`. -/
theorem sum_phi_one (φ : MulChar F ℂ) : ∑ γ, φ γ * ψ⁻¹ (1 + γ) = φ (-1) * jacobiSum φ ψ⁻¹ := by
  have := sum_phi_line ψ φ (γ := -1) (neg_ne_zero.2 one_ne_zero)
  have h1 : φ⁻¹ (-1) * φ (-1) = 1 := by
    rw [← MulChar.mul_apply, inv_mul_cancel, MulChar.one_apply (Ne.isUnit (neg_ne_zero.2 one_ne_zero))]
  rw [← Fintype.sum_bijective _ (Equiv.neg F).bijective (fun γ => φ (-γ) * ψ⁻¹ (1 + -γ))
    (fun γ => φ γ * ψ⁻¹ (1 + γ)) fun _ => rfl]
  have e : ∀ γ : F, φ (-γ) * ψ⁻¹ (1 + -γ) = φ (-1) * (φ γ * ψ⁻¹ (1 + -1 * γ)) := by
    intro γ; rw [show -γ = (-1) * γ by ring, map_mul]; ring_nf
  rw [sum_congr rfl fun γ _ => e γ, ← mul_sum, this]
  linear_combination (φ (-1) * jacobiSum φ ψ⁻¹) * h1

omit h8 in
/-- `M' = Σ_γ χ₄(γ) χ̄₄(1 + γ) Σ_α χ₄(α) χ̄₄(1 + γα²)`, by `β = αγ`. -/
theorem Mp_factor : Mp ψ = ∑ γ, ψ γ * ψ⁻¹ (1 + γ) * ∑ α, ψ α * ψ⁻¹ (1 + γ * α ^ 2) := by
  rw [Mp]
  have e : ∀ α : F, ∑ β, Tf ψ α β = ∑ γ, ψ α * (ψ γ * ψ⁻¹ (1 + γ) * ψ⁻¹ (1 + γ * α ^ 2)) := by
    intro α
    by_cases h0 : α = 0
    · subst h0; simp [Tf]
    have he : Function.Bijective fun γ : F => α * γ :=
      Finite.injective_iff_bijective.1 fun a b h => mul_left_cancel₀ h0 h
    rw [← Fintype.sum_bijective _ he (fun γ => Tf ψ α (α * γ)) (fun β => Tf ψ α β) fun _ => rfl]
    refine sum_congr rfl fun γ _ => ?_
    unfold Tf
    rw [show α * (α * γ) = α ^ 2 * γ by ring,
      show (α + α * γ) * (1 + α ^ 2 * γ) = α * ((1 + γ) * (1 + γ * α ^ 2)) by ring,
      map_mul, map_mul, map_mul, map_pow]
    have := psi_inv_mul_psi_apply ψ hψ α h0
    linear_combination (ψ α * ψ γ * ψ⁻¹ (1 + γ) * ψ⁻¹ (1 + γ * α ^ 2)) * this
  rw [sum_congr rfl fun α _ => e α, sum_comm]
  refine sum_congr rfl fun γ _ => ?_
  rw [mul_sum]; refine sum_congr rfl fun α _ => ?_; ring

/-- **`M' = J(χ₈, χ̄₄)² + J(χ₈⁵, χ̄₄)²`**, for a character `χ₈` with `χ₈² = χ₄`. -/
theorem Mp_eq : Mp ψ = jacobiSum ψ₈ ψ⁻¹ ^ 2 + jacobiSum (ψ₈ ^ 5) ψ⁻¹ ^ 2 := by
  rw [Mp_factor hF ψ hψ]
  have h88 : ψ₈ ^ 8 = 1 := by rw [show 8 = 2 * 4 by norm_num, pow_mul, h8, psi_pow_four ψ hψ]
  have a1 : ψ * ψ₈⁻¹ = ψ₈ := by rw [← h8, sq, mul_assoc, mul_inv_cancel, mul_one]
  have a2 : ψ * (ψ₈ ^ 5)⁻¹ = ψ₈ ^ 5 := by
    rw [← h8, mul_inv_eq_iff_eq_mul, ← pow_add, show 5 + 5 = 8 + 2 by norm_num, pow_add, h88, one_mul]
  have e : ∀ γ : F, ψ γ * ψ⁻¹ (1 + γ) * ∑ α, ψ α * ψ⁻¹ (1 + γ * α ^ 2) =
      ψ₈ (-1) * jacobiSum ψ₈ ψ⁻¹ * (ψ₈ γ * ψ⁻¹ (1 + γ)) +
        (ψ₈ ^ 5) (-1) * jacobiSum (ψ₈ ^ 5) ψ⁻¹ * ((ψ₈ ^ 5) γ * ψ⁻¹ (1 + γ)) := by
    intro γ
    by_cases h0 : γ = 0
    · subst h0; simp
    rw [octic_lift hF ψ hψ ψ₈ h8 (fun t => ψ⁻¹ (1 + γ * t))]
    simp_rw [add_mul]
    rw [sum_add_distrib, sum_phi_line ψ ψ₈ h0, sum_phi_line ψ (ψ₈ ^ 5) h0]
    have b1 : ψ γ * ψ₈⁻¹ γ = ψ₈ γ := by rw [← MulChar.mul_apply, a1]
    have b2 : ψ γ * (ψ₈ ^ 5)⁻¹ γ = (ψ₈ ^ 5) γ := by rw [← MulChar.mul_apply, a2]
    linear_combination (ψ⁻¹ (1 + γ) * ψ₈ (-1) * jacobiSum ψ₈ ψ⁻¹) * b1 +
      (ψ⁻¹ (1 + γ) * (ψ₈ ^ 5) (-1) * jacobiSum (ψ₈ ^ 5) ψ⁻¹) * b2
  rw [sum_congr rfl fun γ _ => e γ, sum_add_distrib, ← mul_sum, ← mul_sum, sum_phi_one ψ ψ₈,
    sum_phi_one ψ (ψ₈ ^ 5)]
  have s1 : ψ₈ (-1) * ψ₈ (-1) = 1 := by rw [← map_mul]; simp
  have s5 : (ψ₈ ^ 5) (-1) * (ψ₈ ^ 5) (-1) = 1 := by rw [← map_mul]; simp
  linear_combination jacobiSum ψ₈ ψ⁻¹ ^ 2 * s1 + jacobiSum (ψ₈ ^ 5) ψ⁻¹ ^ 2 * s5

/-- **`Ω = χ₄(4) (J(χ₈, χ̄₄)² + J(χ₈⁵, χ̄₄)²)`**: the finite-field Dixon sum is the octic Jacobi pair. -/
theorem Omega_eq : Omega ψ = ψ 4 * (jacobiSum ψ₈ ψ⁻¹ ^ 2 + jacobiSum (ψ₈ ^ 5) ψ⁻¹ ^ 2) := by
  rw [Omega_eq_Mp hF ψ hψ, Mp_eq hF ψ hψ ψ₈ h8]

/-- **`S₀₁₁ = χ₄(−1) χ₄(4) J(χ₄, χ₄) (J(χ₈, χ̄₄)² + J(χ₈⁵, χ̄₄)²)`**. -/
theorem S011_octic : ∑ B, ∑ P, ∑ P', qc F P * qc F P' * ψ⁻¹ (P' - P) * L B P * L B P' =
    ψ (-1) * jacobiSum ψ ψ * (ψ 4 * (jacobiSum ψ₈ ψ⁻¹ ^ 2 + jacobiSum (ψ₈ ^ 5) ψ⁻¹ ^ 2)) := by
  rw [S011 hF ψ hψ, Omega_eq hF ψ hψ ψ₈ h8]

end Octic

end Quartic

end RH.TwinPrime.Octic
