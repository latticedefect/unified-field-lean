import Mathlib
import Vendor.Whole.Dec30.TwinPrime.QuarticOctic

/-!
# The degree-4 twin count on the twin Frey family

Tom, 2026-12-30: "Prove the CM-fibre traces and U₂ as the twin Frey moment, removing 8.4.a.a from the count".

`E_n : y² = x(x − n)(x + 2)` are the twin Frey curves of `RH.FreyChain` (join 542). Over `𝔽_q` write
`tf(n) = Σ_x χ(x(x − n)(x + 2))`, minus the trace of Frobenius of `E_n`, and `Mall = Σ_n χ(2n) tf(n)²`, the χ(2n)-twisted second
moment of the family.

## Used by name

`RH.TwinPrime.Octic` (`OcticSums.lean`): `L`, `sum_L`, `sum_L_const`, `L_eq_count`, `sum_sq_C`, `sum_sq_qc` (the quartic lift),
`octic_lift`, `sum_qc_mul`, `cay`, `sum_cay`, `jacobi_dup`, `sum_two_point`, `sum_sq_add_nu`, `sum_sq_scaled`, `qc_nu`.
`RH.TwinPrime.QuarticOctic` (`QuarticOctic.lean`): `sum_N`, `U2`, `U4`, `R12`, `Xoct`, `Aoct`, **`chi4_part`**, `chi4_part_five`,
`DegreeFourCount`, `psiC_sq`, `psiC_inv`, `psiCinv`, `Cinv_sq`, `Cinv_four`. `RH.TwinPrime.Selberg.octicFacts`. Mathlib's
`jacobiSum_mul_nontrivial`, `jacobiSum_mul_jacobiSum_inv`, `jacobiSum_nontrivial_inv`, `gaussSum_sq`.

## Here

* **`tf_two`**: `tf(2) = J(χ₄, χ₄) + J(χ̄₄, χ̄₄)`, i.e. `a(E₂) = π + π̄`. The fibre `n = 2` (`2 + 2 = 4`, `j = 1728`) carries the
  Gaussian Frobenius: `Σ_x χ(x)χ(x² − 4) = Σ_t (χ₄ + χ̄₄)(t) χ(t − 4)`, then duplication.
* **`U2_split`**: `U₂ = T₀₀₀ + T₀₁₁ − T₁₁₀ − T₁₀₁`, `T_{jkl} = Σ χ(B)ʲ χ(P)ᵏ χ(P')ˡ χ(P' − P) 𝓛(B, P) 𝓛(B, P')`: the κ-split of
  `U4c_eq` with the quadratic character in place of `χ₄`. **`T000_eq`**: `T₀₀₀ = 0`.
* **`T110_eq`**: `T₁₁₀ = Mall + q`. With `N = 1 + 𝓛` (the cross terms give `−q`), `B = αα't` (**`sum_NN`**, both conics
  parametrized for any weight), and the map `(n, x, y) = (−2/α', −2t, −2/α)` (**`param_Mall`**), the correlation is the twisted
  second moment of the twin Frey traces: the two six-point configurations (`{0, 1, ∞}` against `t, 1/α, 1/α'`, and `{0, −2, ∞}`
  against `x, y, n`) have the same incidence graph.
* **`T011_eq`**: `T₀₁₁ = −(J(χ₄, χ₄)² + J(χ̄₄, χ̄₄)²)`, the finite-field `₃F₂(1)`: `T₀₁₁ = −Σ_ρ χ(ρ(ρ − 1)) Σ_s χ(s(s − 1)(s − ρ))`
  (`Zq_eq`, the χ-kernel form of `Z_eq`), symmetrized, through the quadratic covers and the Cayley map to
  `Σ_{α, β} χ(αβ(α + β)(1 + αβ))` (`main_cayq`), and by `β = αγ` and the quartic lift to `J(χ₄, χ)² + J(χ̄₄, χ)²` (`Mq2_eq`).
* **`U2_moment`**: `U₂ = −2 Mall − 2q − J(χ₄, χ₄)² − J(χ̄₄, χ̄₄)²`. The χ₂-part of the count no longer names a modular form.
* **`tf_theta_sq`**: for `r² = 2`, `tf(−1 − r)² = 2q + A`, `A = J(C, χ)² + J(Cχ, χ)²`: the fibre `n = −1 − √2` (`−(1 + √2) + 2 = 1 − √2`,
  units of `ℤ[√2]`, `j = 8000`) carries the CM form of `ℚ(√−2)`. **`jac_pair`**: `J(C, χ) J(Cχ, χ) = q` (Gauss sums);
  **`jac_inv_rel`**, **`Aoct_inv`**: `A(C⁻¹) = A(C)`; **`sum_genus2`**: `Σ_σ χ(σ − σ⁵) = 2(J(C, χ) + J(Cχ, χ))` (octic lift for
  `C`, `C⁻¹`, quartic lift); **`genus2_elliptic`**: `(Σ_σ χ(σ − σ⁵))² = 4 tf(−1 − r)²`. In the Möbius chart
  `x = (c₊ − c₋z)/(1 − z)`, `c± = −1 ± r` (**`sum_mobius`**, **`mobius_point`**), the involution `x ↦ (1 − x)/(1 + x)` of
  `y² = x − x⁵` is `z ↦ −z`; its two elliptic quotients are `y² = G_r(w)` and `y² = wG_r(w)`, and `w = (−8 + 6r)x + 1`
  (**`sum_Gr`**) and `w = W⁻¹` (**`inv_Gr`**, **`sum_inv_Gr`**) carry them onto `E_{−1−r}` and `E_{−1+r}`, which have the same
  trace by `n ↦ −2 − n` (**`tf_symm`**).
* **`X_twinFrey`**: `X + X̄ = (tf(θ)² − 4q) tf(2)`, i.e. `(4q − a(E_θ)²) a(E₂)`.
* **`degreeFour_twinFrey`**: given `DegreeFourCount`, for `q ≡ 1 mod 8`
  `16 N₂(q, 4) = q[(q + 1)²(q − 3) + 2 − 2 Mall + (tf(−1 − r)² − 4q) tf(2)]`, and for `q ≡ 5 mod 8`
  `16 N₂(q, 4) = q[(q + 1)²(q − 3) + 2 − 2 Mall]`: every error term is a trace of `y² = x(x − n)(x + 2)`.

## What it teaches

The twin prime problem over `ℤ` and over `𝔽_q[t]` lands on the same family of elliptic curves. Over `ℤ` the twin parity is the
product of the node signs of `E_n` (`RH.FreyChain.twin_parity_nodes`); over `𝔽_q` the degree-4 twin count is a polynomial in `q`
plus the twisted second moment of the traces of `E_n` and the traces of its two CM fibres, which sit at the `{2}`-unit solutions of
`n + 2 = m` (`2 + 2 = 4` over `ℚ`, `−(1 + √2) + 2 = 1 − √2` over `ℚ(√2)`). The Gaussian prime, the CM form of `ℚ(√−2)` and the
octic part are those two fibres; the weight-4 form `8.4.a.a` (computed, not Lean) is the name of the moment `Mall`.

**Triviality check.** `T110_eq` equates a three-variable correlation of Källén conics with the second moment of a different
family; `T011_eq` evaluates a ₃F₂; `genus2_elliptic` equates a genus-2 sum with an elliptic one; `tf_theta_sq` evaluates a CM trace
by octic Jacobi sums. Each was checked numerically (`q = 5 … 97`) before the Lean.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

open Finset

namespace RH.TwinPrime.TwinFrey

open RH.TwinPrime.Octic

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

/-- `tf(n) = Σ_x χ(x(x − n)(x + 2))`, minus the trace of Frobenius of the twin Frey curve `y² = x(x − n)(x + 2)`. -/
def tf (n : F) : ℂ := ∑ x, qc F (x * (x - n) * (x + 2))

/-- The χ(2n)-twisted second moment of the twin Frey family, `Mall = Σ_n χ(2n) tf(n)²`. -/
def Mall : ℂ := ∑ n, qc F (2 * n) * tf n ^ 2

/-- The kernel `χ(P' − P) 𝓛(B, P) 𝓛(B, P')`. -/
def kq (B P P' : F) : ℂ := qc F (P' - P) * L B P * L B P'

def T000 : ℂ := ∑ B, ∑ P, ∑ P', qc F (P' - P) * L B P * L B P'
def T011 : ℂ := ∑ B, ∑ P, ∑ P', qc F P * qc F P' * qc F (P' - P) * L B P * L B P'
def T110 : ℂ := ∑ B, ∑ P, ∑ P', qc F B * qc F P * qc F (P' - P) * L B P * L B P'
def T101 : ℂ := ∑ B, ∑ P, ∑ P', qc F B * qc F P' * qc F (P' - P) * L B P * L B P'

/-! ## `tf(2) = J(χ₄, χ₄) + J(χ̄₄, χ̄₄)` -/

section Two

variable (hF : ringChar F ≠ 2)
include hF

theorem four_ne_zero' : (4 : F) ≠ 0 := by
  have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hF
  rw [show (4 : F) = 2 * 2 by norm_num]; exact mul_ne_zero h2 h2

/-- `Σ_t φ(t) χ(t − 4) = J(φ, φ)` for `φ² = χ`, `χ(−1) = 1`. -/
theorem sum_shift_four (φ : MulChar F ℂ) (hφ : φ ^ 2 = qc F) (hm : qc F (-1) = 1) :
    ∑ t, φ t * qc F (t - 4) = jacobiSum φ φ := by
  have h4 := four_ne_zero' hF
  have hφ1 : φ ≠ 1 := fun h => qc_ne_one hF (by rw [← hφ, h, one_pow])
  have hs := sum_two_point φ (qc F) one_ne_zero (neg_ne_zero.2 h4)
  rw [show ∑ x, φ x * qc F (1 * x + -4) = ∑ t, φ t * qc F (t - 4) from
    sum_congr rfl fun t _ => by ring_nf] at hs
  rw [hs, jacobi_dup hF φ hφ1, show -(-4 : F) / 1 = 4 by ring, show (-4 : F) = -1 * 2 ^ 2 by norm_num,
    map_mul, hm, one_mul, QuarticOctic.qc_sq_one (Ring.two_ne_zero hF), mul_one]
  have e1 : φ 4 * φ⁻¹ 4 = 1 := by rw [MulChar.inv_apply', ← map_mul, mul_inv_cancel₀ h4, map_one]
  have e2 : φ 4 * φ 4 = 1 := by
    rw [← sq, ← MulChar.pow_apply' φ two_ne_zero, hφ, show (4 : F) = 2 ^ 2 by norm_num,
      QuarticOctic.qc_sq_one (Ring.two_ne_zero hF)]
  linear_combination (jacobiSum φ (qc F)) * (φ⁻¹ 4 * e2 - φ 4 * e1)

omit hF in
/-- `tf(−2 − n) = tf(n)` (`x ↦ −x − 2`), `χ(−1) = 1`. -/
theorem tf_symm (hm : qc F (-1) = 1) (n : F) : tf (-2 - n) = tf n := by
  unfold tf
  refine Fintype.sum_equiv ((Equiv.neg F).trans (Equiv.subRight 2)) _ _ fun x => ?_
  simp only [Equiv.trans_apply, Equiv.neg_apply, Equiv.subRight_apply]
  rw [show (-x - 2) * (-x - 2 - n) * (-x - 2 + 2) = -1 * (x * (x - (-2 - n)) * (x + 2)) by ring,
    map_mul (qc F) (-1), hm, one_mul]

/-- **The fibre `n = 2`**: `tf(2) = J(χ₄, χ₄) + J(χ̄₄, χ̄₄)`, i.e. `a(E₂) = π + π̄`. -/
theorem tf_two (ψ : MulChar F ℂ) (hψ : ψ ^ 2 = qc F) : tf (2 : F) = jacobiSum ψ ψ + jacobiSum ψ⁻¹ ψ⁻¹ := by
  have hm := qc_neg_one ψ hψ
  have h1 : tf (2 : F) = ∑ x, qc F x * (fun t => qc F (t - 4)) (x ^ 2) := by
    unfold tf; refine sum_congr rfl fun x _ => ?_
    simp only; rw [← map_mul]; congr 1; ring
  have hψ' : ψ⁻¹ ^ 2 = qc F := by rw [inv_pow, hψ, qc_inv_eq]
  rw [h1, sum_sq_qc hF ψ hψ (fun t => qc F (t - 4))]
  simp_rw [add_mul]
  rw [sum_add_distrib, sum_shift_four hF ψ hψ hm, sum_shift_four hF ψ⁻¹ hψ' hm]

end Two

/-! ## The κ-split: `U₂ = T₀₀₀ + T₀₁₁ − T₁₁₀ − T₁₀₁` -/

section Split

variable (hF : ringChar F ≠ 2)
include hF

/-- `U₂ = −U₂ᶜ`. -/
def U2c (ν : F) : ℂ :=
  ∑ a, ∑ b, ∑ κ, qc F κ * qc F (1 - 2 * b) * (L (κ * a ^ 2) (κ * ν * b ^ 2) * L (κ * a ^ 2) (κ * ν * (b - 1) ^ 2))

/-- The vertical correlation with the quadratic kernel. -/
def V2 (ν : F) : ℂ := ∑ x, ∑ t, ∑ t', qc F (t' ^ 2 - t ^ 2) * L (x ^ 2) (ν * t ^ 2) * L (x ^ 2) (ν * t' ^ 2)

/-- The horizontal correlation with the quadratic kernel. -/
def H2 (ν : F) : ℂ := ∑ t, ∑ x, ∑ x', qc F (x' ^ 2 - x ^ 2) * L (x ^ 2) (ν * t ^ 2) * L (x' ^ 2) (ν * t ^ 2)

omit hF in
theorem qc_div (a b : F) : qc F (a / b) = qc F a * qc F b := by
  rw [div_eq_mul_inv, map_mul, qc_inv_apply]

theorem sq_part2 (ν : F) :
    ∑ m, ∑ a, ∑ b, qc F (m ^ 2) * qc F (1 - 2 * b) *
      (L (m ^ 2 * a ^ 2) (m ^ 2 * ν * b ^ 2) * L (m ^ 2 * a ^ 2) (m ^ 2 * ν * (b - 1) ^ 2)) = V2 ν := by
  have e1 : ∀ m : F, ∑ a, ∑ b, qc F (m ^ 2) * qc F (1 - 2 * b) *
      (L (m ^ 2 * a ^ 2) (m ^ 2 * ν * b ^ 2) * L (m ^ 2 * a ^ 2) (m ^ 2 * ν * (b - 1) ^ 2)) =
      ∑ x, ∑ t, qc F (m * (m - 2 * t)) * L (x ^ 2) (ν * t ^ 2) * L (x ^ 2) (ν * (t - m) ^ 2) := by
    intro m
    by_cases hm : m = 0
    · subst hm; simp
    have he : Function.Bijective fun a : F => a / m :=
      Finite.injective_iff_bijective.1 fun a b h => by simpa [div_left_inj' hm] using h
    rw [← Fintype.sum_bijective _ he (fun x => ∑ b, qc F (m ^ 2) * qc F (1 - 2 * b) *
      (L (m ^ 2 * (x / m) ^ 2) (m ^ 2 * ν * b ^ 2) * L (m ^ 2 * (x / m) ^ 2) (m ^ 2 * ν * (b - 1) ^ 2)))
      (fun a => ∑ b, qc F (m ^ 2) * qc F (1 - 2 * b) *
      (L (m ^ 2 * a ^ 2) (m ^ 2 * ν * b ^ 2) * L (m ^ 2 * a ^ 2) (m ^ 2 * ν * (b - 1) ^ 2))) fun _ => rfl]
    refine sum_congr rfl fun x _ => ?_
    rw [← Fintype.sum_bijective _ he (fun t => qc F (m ^ 2) * qc F (1 - 2 * (t / m)) *
      (L (m ^ 2 * (x / m) ^ 2) (m ^ 2 * ν * (t / m) ^ 2) * L (m ^ 2 * (x / m) ^ 2) (m ^ 2 * ν * (t / m - 1) ^ 2)))
      (fun b => qc F (m ^ 2) * qc F (1 - 2 * b) *
      (L (m ^ 2 * (x / m) ^ 2) (m ^ 2 * ν * b ^ 2) * L (m ^ 2 * (x / m) ^ 2) (m ^ 2 * ν * (b - 1) ^ 2))) fun _ => rfl]
    refine sum_congr rfl fun t _ => ?_
    have c1 : m ^ 2 * (x / m) ^ 2 = x ^ 2 := by field_simp
    have c2 : m ^ 2 * ν * (t / m) ^ 2 = ν * t ^ 2 := by field_simp
    have c3 : m ^ 2 * ν * (t / m - 1) ^ 2 = ν * (t - m) ^ 2 := by field_simp
    have c4 : 1 - 2 * (t / m) = (m - 2 * t) / m := by field_simp
    rw [c1, c2, c3, c4, qc_div, QuarticOctic.qc_sq_one hm, map_mul (qc F) m (m - 2 * t)]
    ring
  rw [sum_congr rfl fun m _ => e1 m, V2, sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun t _ => ?_
  have he : Function.Bijective fun m : F => t - m :=
    Finite.injective_iff_bijective.1 fun a b h => by simpa using h
  rw [← Fintype.sum_bijective _ he (fun m => qc F ((t - m) ^ 2 - t ^ 2) * L (x ^ 2) (ν * t ^ 2) *
    L (x ^ 2) (ν * (t - m) ^ 2)) (fun t' => qc F (t' ^ 2 - t ^ 2) * L (x ^ 2) (ν * t ^ 2) * L (x ^ 2) (ν * t' ^ 2))
    fun _ => rfl]
  refine sum_congr rfl fun m _ => ?_
  congr 3; ring

theorem nsq_part2 {ν : F} (hν : ¬ IsSquare ν) :
    ∑ m, ∑ a, ∑ b, qc F (ν * m ^ 2) * qc F (1 - 2 * b) *
      (L (ν * m ^ 2 * a ^ 2) (ν * m ^ 2 * ν * b ^ 2) * L (ν * m ^ 2 * a ^ 2) (ν * m ^ 2 * ν * (b - 1) ^ 2)) =
      -H2 ν := by
  have hν0 : ν ≠ 0 := by rintro rfl; exact hν ⟨0, by ring⟩
  have e1 : ∀ m : F, ∑ a, ∑ b, qc F (ν * m ^ 2) * qc F (1 - 2 * b) *
      (L (ν * m ^ 2 * a ^ 2) (ν * m ^ 2 * ν * b ^ 2) * L (ν * m ^ 2 * a ^ 2) (ν * m ^ 2 * ν * (b - 1) ^ 2)) =
      -(∑ t, ∑ x, qc F ((m * ν) * (m * ν - 2 * x)) * L (x ^ 2) (ν * t ^ 2) * L ((x - m * ν) ^ 2) (ν * t ^ 2)) := by
    intro m
    by_cases hm : m = 0
    · subst hm; simp
    have hM : m * ν ≠ 0 := mul_ne_zero hm hν0
    have he : Function.Bijective fun a : F => a / m :=
      Finite.injective_iff_bijective.1 fun a b h => by simpa [div_left_inj' hm] using h
    have he' : Function.Bijective fun b : F => b / (m * ν) :=
      Finite.injective_iff_bijective.1 fun a b h => by simpa [div_left_inj' hM] using h
    rw [← Fintype.sum_bijective _ he (fun t => ∑ b, qc F (ν * m ^ 2) * qc F (1 - 2 * b) *
      (L (ν * m ^ 2 * (t / m) ^ 2) (ν * m ^ 2 * ν * b ^ 2) * L (ν * m ^ 2 * (t / m) ^ 2) (ν * m ^ 2 * ν * (b - 1) ^ 2)))
      (fun a => ∑ b, qc F (ν * m ^ 2) * qc F (1 - 2 * b) *
      (L (ν * m ^ 2 * a ^ 2) (ν * m ^ 2 * ν * b ^ 2) * L (ν * m ^ 2 * a ^ 2) (ν * m ^ 2 * ν * (b - 1) ^ 2))) fun _ => rfl]
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun t _ => ?_
    rw [← Fintype.sum_bijective _ he' (fun x => qc F (ν * m ^ 2) * qc F (1 - 2 * (x / (m * ν))) *
      (L (ν * m ^ 2 * (t / m) ^ 2) (ν * m ^ 2 * ν * (x / (m * ν)) ^ 2) *
        L (ν * m ^ 2 * (t / m) ^ 2) (ν * m ^ 2 * ν * (x / (m * ν) - 1) ^ 2)))
      (fun b => qc F (ν * m ^ 2) * qc F (1 - 2 * b) *
      (L (ν * m ^ 2 * (t / m) ^ 2) (ν * m ^ 2 * ν * b ^ 2) * L (ν * m ^ 2 * (t / m) ^ 2) (ν * m ^ 2 * ν * (b - 1) ^ 2)))
      fun _ => rfl]
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun x _ => ?_
    have c1 : ν * m ^ 2 * (t / m) ^ 2 = ν * t ^ 2 := by field_simp
    have c2 : ν * m ^ 2 * ν * (x / (m * ν)) ^ 2 = x ^ 2 := by field_simp
    have c3 : ν * m ^ 2 * ν * (x / (m * ν) - 1) ^ 2 = (x - m * ν) ^ 2 := by field_simp
    have c4 : 1 - 2 * (x / (m * ν)) = (m * ν - 2 * x) / (m * ν) := by field_simp
    rw [c1, c2, c3, c4, qc_div, L_comm (ν * t ^ 2) (x ^ 2), L_comm (ν * t ^ 2) ((x - m * ν) ^ 2),
      map_mul (qc F) (m * ν) (m * ν - 2 * x)]
    have k1 : qc F (ν * m ^ 2) = -1 := by rw [map_mul, qc_nu ν hν, QuarticOctic.qc_sq_one hm]; ring
    rw [k1]
    ring
  rw [sum_congr rfl fun m _ => e1 m, sum_neg_distrib, H2]
  congr 1
  rw [sum_comm]
  refine sum_congr rfl fun t _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  have he : Function.Bijective fun m : F => x - m * ν :=
    Finite.injective_iff_bijective.1 fun a b h => mul_right_cancel₀ hν0 (by simpa using h)
  rw [← Fintype.sum_bijective _ he (fun m => qc F ((x - m * ν) ^ 2 - x ^ 2) * L (x ^ 2) (ν * t ^ 2) *
    L ((x - m * ν) ^ 2) (ν * t ^ 2)) (fun x' => qc F (x' ^ 2 - x ^ 2) * L (x ^ 2) (ν * t ^ 2) * L (x' ^ 2) (ν * t ^ 2))
    fun _ => rfl]
  refine sum_congr rfl fun m _ => ?_
  congr 3; ring

theorem U2c_eq {ν : F} (hν : ¬ IsSquare ν) : 2 * U2c ν = V2 ν - H2 ν := by
  have hG : U2c ν = ∑ κ, ∑ a, ∑ b, qc F κ * qc F (1 - 2 * b) *
      (L (κ * a ^ 2) (κ * ν * b ^ 2) * L (κ * a ^ 2) (κ * ν * (b - 1) ^ 2)) := by
    rw [U2c, show (∑ a, ∑ b, ∑ κ, qc F κ * qc F (1 - 2 * b) *
        (L (κ * a ^ 2) (κ * ν * b ^ 2) * L (κ * a ^ 2) (κ * ν * (b - 1) ^ 2))) =
        ∑ a, ∑ κ, ∑ b, qc F κ * qc F (1 - 2 * b) *
        (L (κ * a ^ 2) (κ * ν * b ^ 2) * L (κ * a ^ 2) (κ * ν * (b - 1) ^ 2)) from
      sum_congr rfl fun a _ => sum_comm, sum_comm]
  rw [hG, ← sum_sq_add_nu hF hν (fun κ => ∑ a, ∑ b, qc F κ * qc F (1 - 2 * b) *
      (L (κ * a ^ 2) (κ * ν * b ^ 2) * L (κ * a ^ 2) (κ * ν * (b - 1) ^ 2))), sq_part2 hF ν, nsq_part2 hF hν]
  ring

theorem V2_C {ν : F} (hν : ¬ IsSquare ν) :
    V2 ν = -∑ B, ∑ P, ∑ P', (1 + qc F B) * (1 - qc F P) * (1 - qc F P') * kq B P P' := by
  have hν0 : ν ≠ 0 := by rintro rfl; exact hν ⟨0, by ring⟩
  have hqν := qc_nu ν hν
  have hk : ∀ x t t' : F, qc F (t' ^ 2 - t ^ 2) * L (x ^ 2) (ν * t ^ 2) * L (x ^ 2) (ν * t' ^ 2) =
      -kq (x ^ 2) (ν * t ^ 2) (ν * t' ^ 2) := by
    intro x t t'
    unfold kq
    rw [show ν * t' ^ 2 - ν * t ^ 2 = ν * (t' ^ 2 - t ^ 2) by ring, map_mul, hqν]
    ring
  rw [V2]
  simp_rw [hk, sum_neg_distrib]
  congr 1
  rw [sum_sq_C hF (fun B => ∑ t, ∑ t', kq B (ν * t ^ 2) (ν * t' ^ 2))]
  refine sum_congr rfl fun B _ => ?_
  have e1 : ∀ t : F, ∑ t', kq B (ν * t ^ 2) (ν * t' ^ 2) = ∑ P', (1 - qc F P') * kq B (ν * t ^ 2) P' := by
    intro t
    rw [sum_sq_scaled hF hν0 (fun P' => kq B (ν * t ^ 2) P'), hqν]
    refine sum_congr rfl fun P' _ => ?_; ring
  rw [sum_congr rfl fun t _ => e1 t, sum_comm]
  have e2 : ∀ P' : F, ∑ t, (1 - qc F P') * kq B (ν * t ^ 2) P' =
      ∑ P, (1 - qc F P) * ((1 - qc F P') * kq B P P') := by
    intro P'
    rw [sum_sq_scaled hF hν0 (fun P => (1 - qc F P') * kq B P P'), hqν]
    refine sum_congr rfl fun P _ => ?_; ring
  rw [sum_congr rfl fun P' _ => e2 P', sum_comm, mul_sum]
  refine sum_congr rfl fun P _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun P' _ => ?_
  ring

theorem H2_C {ν : F} (hν : ¬ IsSquare ν) :
    H2 ν = ∑ B, ∑ P, ∑ P', (1 - qc F B) * (1 + qc F P) * (1 + qc F P') * kq B P P' := by
  have hν0 : ν ≠ 0 := by rintro rfl; exact hν ⟨0, by ring⟩
  have hqν := qc_nu ν hν
  rw [H2]
  have e0 : ∀ t : F, ∑ x, ∑ x', qc F (x' ^ 2 - x ^ 2) * L (x ^ 2) (ν * t ^ 2) * L (x' ^ 2) (ν * t ^ 2) =
      ∑ P, ∑ P', (1 + qc F P) * (1 + qc F P') * kq (ν * t ^ 2) P P' := by
    intro t
    have e1 : ∀ x : F, ∑ x', qc F (x' ^ 2 - x ^ 2) * L (x ^ 2) (ν * t ^ 2) * L (x' ^ 2) (ν * t ^ 2) =
        ∑ P', (1 + qc F P') * kq (ν * t ^ 2) (x ^ 2) P' := by
      intro x
      rw [sum_sq_C hF (fun P' => qc F (P' - x ^ 2) * L (x ^ 2) (ν * t ^ 2) * L P' (ν * t ^ 2))]
      refine sum_congr rfl fun P' _ => ?_
      unfold kq; rw [L_comm (x ^ 2), L_comm P']
    rw [sum_congr rfl fun x _ => e1 x, sum_sq_C hF (fun P => ∑ P', (1 + qc F P') * kq (ν * t ^ 2) P P')]
    refine sum_congr rfl fun P _ => ?_
    rw [mul_sum]; refine sum_congr rfl fun P' _ => ?_; ring
  rw [sum_congr rfl fun t _ => e0 t,
    sum_sq_scaled hF hν0 (fun B => ∑ P, ∑ P', (1 + qc F P) * (1 + qc F P') * kq B P P'), hqν]
  refine sum_congr rfl fun B _ => ?_
  rw [mul_sum]; refine sum_congr rfl fun P _ => ?_
  rw [mul_sum]; refine sum_congr rfl fun P' _ => ?_
  ring

/-- **The κ-split**: `U₂ = T₀₀₀ + T₀₁₁ − T₁₁₀ − T₁₀₁`. -/
theorem U2_split {ν : F} (hν : ¬ IsSquare ν) :
    QuarticOctic.U2 ν = T000 (F := F) + T011 (F := F) - T110 (F := F) - T101 (F := F) := by
  have h2 := U2c_eq hF hν
  rw [V2_C hF hν, H2_C hF hν] at h2
  have hU : QuarticOctic.U2 ν = -U2c ν := rfl
  have expand : ∀ B P P' : F, -((1 + qc F B) * (1 - qc F P) * (1 - qc F P') * kq B P P') -
      (1 - qc F B) * (1 + qc F P) * (1 + qc F P') * kq B P P' =
      -2 * (qc F (P' - P) * L B P * L B P') - 2 * (qc F P * qc F P' * qc F (P' - P) * L B P * L B P') +
        2 * (qc F B * qc F P * qc F (P' - P) * L B P * L B P') +
          2 * (qc F B * qc F P' * qc F (P' - P) * L B P * L B P') := by
    intro B P P'; unfold kq; ring
  have hsum : -(∑ B, ∑ P, ∑ P', (1 + qc F B) * (1 - qc F P) * (1 - qc F P') * kq B P P') -
      ∑ B, ∑ P, ∑ P', (1 - qc F B) * (1 + qc F P) * (1 + qc F P') * kq B P P' =
      -2 * T000 (F := F) - 2 * T011 (F := F) + 2 * T110 (F := F) + 2 * T101 (F := F) := by
    rw [← sum_neg_distrib, ← sum_sub_distrib]
    simp only [← sum_neg_distrib, ← sum_sub_distrib]
    simp only [expand, sum_add_distrib, sum_sub_distrib, ← mul_sum, T000, T011, T110, T101]
  rw [hsum] at h2
  rw [hU]
  linear_combination -h2 / 2

/-- `T₁₀₁ = T₁₁₀` by `P ↔ P'`, `χ(−1) = 1`. -/
theorem T101_eq (hm : qc F (-1) = 1) : T101 (F := F) = T110 (F := F) := by
  unfold T101 T110
  refine sum_congr rfl fun B _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun P _ => sum_congr rfl fun P' _ => ?_
  rw [show P - P' = (-1) * (P' - P) by ring, map_mul, hm]
  ring

end Split

/-! ## `T₀₀₀ = 0` -/

section T000

variable (hF : ringChar F ≠ 2)
include hF

/-- For `B ≠ 0`: `Σ_{P, P'} χ(P' − P) 𝓛(B, P) 𝓛(B, P') = Σ_{α, α' ≠ 0} χ(P(α') − P(α))`, `P(α) = (α − 1)(Bα⁻¹ − 1)`. -/
theorem inner000 {B : F} (hB : B ≠ 0) :
    ∑ P, ∑ P', qc F (P' - P) * L B P * L B P' =
      ∑ α ∈ univ.erase (0 : F), ∑ α' ∈ univ.erase (0 : F),
        qc F ((α' - 1) * (B * α'⁻¹ - 1) - (α - 1) * (B * α⁻¹ - 1)) := by
  have hz : ∀ c : F, ∑ P', qc F (P' - c) = 0 := fun c => by
    have := sum_affine (qc F) (qc_ne_one hF) one_ne_zero (-c)
    rw [← this]; exact sum_congr rfl fun P' _ => by ring_nf
  have hz' : ∀ c : F, ∑ P, qc F (c - P) = 0 := fun c => by
    have := sum_affine (qc F) (qc_ne_one hF) (neg_ne_zero.2 one_ne_zero) c
    rw [← this]; exact sum_congr rfl fun P _ => by ring_nf
  -- replace `𝓛` by `N − 1`: the cross terms vanish
  have hN : ∑ P, ∑ P', qc F (P' - P) * L B P * L B P' =
      ∑ P, (1 + L B P) * ∑ P', (1 + L B P') * qc F (P' - P) := by
    have e : ∀ P, ∑ P', (1 + L B P') * qc F (P' - P) = ∑ P', L B P' * qc F (P' - P) := by
      intro P
      simp_rw [add_mul, one_mul]
      rw [sum_add_distrib, hz, zero_add]
    simp_rw [e]
    have e2 : ∑ P, (1 + L B P) * ∑ P', L B P' * qc F (P' - P) =
        ∑ P, ∑ P', L B P' * qc F (P' - P) + ∑ P, L B P * ∑ P', L B P' * qc F (P' - P) := by
      rw [← sum_add_distrib]; exact sum_congr rfl fun P _ => by ring
    have e3 : ∑ P, ∑ P', L B P' * qc F (P' - P) = 0 := by
      rw [sum_comm]
      refine sum_eq_zero fun P' _ => ?_
      rw [← mul_sum, hz', mul_zero]
    rw [e2, e3, zero_add]
    refine sum_congr rfl fun P _ => ?_
    rw [mul_sum]; refine sum_congr rfl fun P' _ => ?_; ring
  rw [hN]
  have h1 : ∀ P, ∑ P', (1 + L B P') * qc F (P' - P) =
      ∑ α' ∈ univ.erase (0 : F), qc F ((α' - 1) * (B * α'⁻¹ - 1) - P) := fun P =>
    QuarticOctic.sum_N hF hB (fun P' => qc F (P' - P))
  simp_rw [h1]
  exact QuarticOctic.sum_N hF hB (fun P => ∑ α' ∈ univ.erase (0 : F), qc F ((α' - 1) * (B * α'⁻¹ - 1) - P))

omit hF in
theorem sum_qc_sub_left (hF : ringChar F ≠ 2) (c : F) : ∑ P, qc F (c - P) = 0 := by
  have := sum_affine (qc F) (qc_ne_one hF) (neg_ne_zero.2 one_ne_zero) c
  rw [← this]; exact sum_congr rfl fun P _ => by ring_nf

omit hF in
theorem sum_qc_sub_right (hF : ringChar F ≠ 2) (c : F) : ∑ P, qc F (P - c) = 0 := by
  have := sum_affine (qc F) (qc_ne_one hF) one_ne_zero (-c)
  rw [← this]; exact sum_congr rfl fun P _ => by ring_nf

/-- **`T₀₀₀ = 0`**. -/
theorem T000_eq : T000 (F := F) = 0 := by
  rw [T000, ← sum_erase_add _ _ (mem_univ (0 : F))]
  -- `B = 0`
  have h0 : ∑ P, ∑ P', qc F (P' - P) * L 0 P * L 0 P' = 0 := by
    have inner0 : ∀ P, ∑ P', qc F (P' - P) * L 0 P * L 0 P' = L 0 P * (-qc F (1 - P)) := by
      intro P
      have e : ∀ P', qc F (P' - P) * L 0 P * L 0 P' =
          L 0 P * (qc F (P' - P) - if P' = 1 then qc F (P' - P) else 0) := by
        intro P'; rw [L_zero P']; split_ifs <;> ring
      rw [sum_congr rfl fun P' _ => e P', ← mul_sum, sum_sub_distrib, sum_qc_sub_right hF, sum_ite_eq']
      simp
    rw [sum_congr rfl fun P _ => inner0 P]
    have e : ∀ P, L 0 P * (-qc F (1 - P)) = -(qc F (1 - P) - if P = 1 then qc F (1 - P) else 0) := by
      intro P; rw [L_zero]; split_ifs <;> ring
    rw [sum_congr rfl fun P _ => e P, sum_neg_distrib, sum_sub_distrib, sum_qc_sub_left hF, sum_ite_eq']
    simp
  rw [h0, add_zero, sum_congr rfl fun B hB => inner000 hF (ne_of_mem_erase hB)]
  have hswap : ∑ B ∈ univ.erase (0 : F), ∑ α ∈ univ.erase (0 : F), ∑ α' ∈ univ.erase (0 : F),
      qc F ((α' - 1) * (B * α'⁻¹ - 1) - (α - 1) * (B * α⁻¹ - 1)) =
      ∑ α ∈ univ.erase (0 : F), ∑ α' ∈ univ.erase (0 : F), ∑ B ∈ univ.erase (0 : F),
        qc F ((α' - 1) * (B * α'⁻¹ - 1) - (α - 1) * (B * α⁻¹ - 1)) := by
    rw [sum_comm]; exact sum_congr rfl fun _ _ => sum_comm
  rw [hswap]
  have hin : ∀ α ∈ univ.erase (0 : F), ∀ α' ∈ univ.erase (0 : F), ∑ B ∈ univ.erase (0 : F),
      qc F ((α' - 1) * (B * α'⁻¹ - 1) - (α - 1) * (B * α⁻¹ - 1)) = -qc F (α - α') := by
    intro α hα α' hα'
    have ha := ne_of_mem_erase hα
    have ha' := ne_of_mem_erase hα'
    have hc : -(α * α')⁻¹ ≠ 0 := neg_ne_zero.2 (inv_ne_zero (mul_ne_zero ha ha'))
    have e : ∀ B, (α' - 1) * (B * α'⁻¹ - 1) - (α - 1) * (B * α⁻¹ - 1) =
        (α - α') * (-(α * α')⁻¹ * B + 1) := by intro B; field_simp; ring
    simp_rw [e, map_mul]
    rw [← mul_sum, Finset.sum_erase_eq_sub (mem_univ _), sum_affine (qc F) (qc_ne_one hF) hc 1]
    simp
  rw [sum_congr rfl fun α hα => sum_congr rfl fun α' hα' => hin α hα α' hα']
  have hin2 : ∀ α ∈ univ.erase (0 : F), ∑ α' ∈ univ.erase (0 : F), -qc F (α - α') = qc F α := by
    intro α _
    rw [sum_neg_distrib, Finset.sum_erase_eq_sub (mem_univ _), sum_qc_sub_left hF α]
    simp
  rw [sum_congr rfl hin2, Finset.sum_erase_eq_sub (mem_univ _), MulChar.sum_eq_zero_of_ne_one (qc_ne_one hF)]
  simp

end T000

/-! ## `T₁₁₀ = Mall + q` -/

section T110

variable (hF : ringChar F ≠ 2)
include hF

/-- **Both conics parametrized, any weight**: `Σ_B χ(B) Σ_{P, P'} N(B, P) N(B, P') G = Σ_{α, α', t} χ(αα't) G(αα't, P, P')` with
`P = (α − 1)(α't − 1)`, `P' = (α' − 1)(αt − 1)`. -/
theorem sum_NN (G : F → F → F → ℂ) :
    ∑ B, qc F B * ∑ P, ∑ P', (1 + L B P) * (1 + L B P') * G B P P' =
      ∑ α, ∑ α', ∑ t, qc F (α * α' * t) * G (α * α' * t) ((α - 1) * (α' * t - 1)) ((α' - 1) * (α * t - 1)) := by
  have hB : ∀ B : F, B ≠ 0 → ∑ P, ∑ P', (1 + L B P) * (1 + L B P') * G B P P' =
      ∑ α ∈ univ.erase (0 : F), ∑ α' ∈ univ.erase (0 : F),
        G B ((α - 1) * (B * α⁻¹ - 1)) ((α' - 1) * (B * α'⁻¹ - 1)) := by
    intro B hB0
    have e1 : ∀ P, ∑ P', (1 + L B P) * (1 + L B P') * G B P P' =
        (1 + L B P) * ∑ α' ∈ univ.erase (0 : F), G B P ((α' - 1) * (B * α'⁻¹ - 1)) := by
      intro P
      rw [← QuarticOctic.sum_N hF hB0 (fun P' => G B P P'), mul_sum]
      refine sum_congr rfl fun P' _ => ?_
      ring
    rw [sum_congr rfl fun P _ => e1 P,
      QuarticOctic.sum_N hF hB0 (fun P => ∑ α' ∈ univ.erase (0 : F), G B P ((α' - 1) * (B * α'⁻¹ - 1)))]
  have h1 : ∑ B, qc F B * ∑ P, ∑ P', (1 + L B P) * (1 + L B P') * G B P P' =
      ∑ B, qc F B * ∑ α ∈ univ.erase (0 : F), ∑ α' ∈ univ.erase (0 : F),
        G B ((α - 1) * (B * α⁻¹ - 1)) ((α' - 1) * (B * α'⁻¹ - 1)) := by
    refine sum_congr rfl fun B _ => ?_
    by_cases hB0 : B = 0
    · subst hB0; simp
    · rw [hB B hB0]
  have h2 : ∀ α ∈ univ.erase (0 : F), ∀ α' ∈ univ.erase (0 : F),
      ∑ B, qc F B * G B ((α - 1) * (B * α⁻¹ - 1)) ((α' - 1) * (B * α'⁻¹ - 1)) =
        ∑ t, qc F (α * α' * t) * G (α * α' * t) ((α - 1) * (α' * t - 1)) ((α' - 1) * (α * t - 1)) := by
    intro α hα α' hα'
    have ha := ne_of_mem_erase hα
    have ha' := ne_of_mem_erase hα'
    have hs := Anderson.sum_scale (fun B => qc F B * G B ((α - 1) * (B * α⁻¹ - 1)) ((α' - 1) * (B * α'⁻¹ - 1)))
      (mul_ne_zero ha ha')
    rw [hs]
    refine sum_congr rfl fun t _ => ?_
    have e1 : α * α' * t * α⁻¹ = α' * t := by field_simp
    have e2 : α * α' * t * α'⁻¹ = α * t := by field_simp
    rw [e1, e2]
  rw [h1]
  have h3 : ∑ B, qc F B * ∑ α ∈ univ.erase (0 : F), ∑ α' ∈ univ.erase (0 : F),
      G B ((α - 1) * (B * α⁻¹ - 1)) ((α' - 1) * (B * α'⁻¹ - 1)) =
      ∑ α ∈ univ.erase (0 : F), ∑ α' ∈ univ.erase (0 : F), ∑ B,
        qc F B * G B ((α - 1) * (B * α⁻¹ - 1)) ((α' - 1) * (B * α'⁻¹ - 1)) := by
    simp_rw [mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun α _ => sum_comm
  rw [h3, sum_congr rfl fun α hα => sum_congr rfl fun α' hα' => h2 α hα α' hα']
  have z1 : ∀ α, ∑ α' ∈ univ.erase (0 : F), ∑ t, qc F (α * α' * t) *
      G (α * α' * t) ((α - 1) * (α' * t - 1)) ((α' - 1) * (α * t - 1)) =
      ∑ α', ∑ t, qc F (α * α' * t) * G (α * α' * t) ((α - 1) * (α' * t - 1)) ((α' - 1) * (α * t - 1)) := by
    intro α
    rw [sum_erase]
    simp
  have z2 : ∑ α ∈ univ.erase (0 : F), ∑ α', ∑ t, qc F (α * α' * t) *
      G (α * α' * t) ((α - 1) * (α' * t - 1)) ((α' - 1) * (α * t - 1)) =
      ∑ α, ∑ α', ∑ t, qc F (α * α' * t) * G (α * α' * t) ((α - 1) * (α' * t - 1)) ((α' - 1) * (α * t - 1)) := by
    rw [sum_erase]
    simp
  rw [sum_congr rfl fun α _ => z1 α, z2]

omit hF in
/-- `Σ_P χ(P) χ(c − P) = q − 1` at `c = 0` and `−1` otherwise, `χ(−1) = 1`. -/
theorem jac_qc (hF : ringChar F ≠ 2) (hm : qc F (-1) = 1) (c : F) :
    ∑ P, qc F P * qc F (c - P) = if c = 0 then (Fintype.card F : ℂ) - 1 else -1 := by
  split_ifs with hc
  · subst hc
    have e : ∀ P : F, qc F P * qc F (0 - P) = if P = 0 then 0 else 1 := by
      intro P
      split_ifs with h
      · subst h; simp
      · rw [zero_sub, show -P = -1 * P by ring, map_mul, hm, one_mul, QuarticOctic.qc_mul_self_apply h]
    have e' : ∀ P : F, (if P = 0 then (0 : ℂ) else 1) = 1 - if P = 0 then 1 else 0 := by
      intro P; split_ifs <;> ring
    rw [sum_congr rfl fun P _ => e P, sum_congr rfl fun P _ => e' P, sum_sub_distrib, sum_ite_eq']
    simp
  · have hs := Anderson.sum_scale (fun P => qc F P * qc F (c - P)) hc
    rw [hs]
    have e : ∀ s : F, qc F (c * s) * qc F (c - c * s) = qc F s * qc F (1 - s) := by
      intro s
      rw [show c - c * s = c * (1 - s) by ring, map_mul, map_mul]
      have := QuarticOctic.qc_mul_self_apply hc
      linear_combination (qc F s * qc F (1 - s)) * this
    rw [sum_congr rfl fun s _ => e s, ← jacobiSum]
    have hJ := jacobiSum_nontrivial_inv (qc_ne_one hF)
    rw [qc_inv_eq, hm] at hJ
    exact hJ

/-- `T₁₁₀ = T₁₁₀ᴺ + q`, where `T₁₁₀ᴺ` uses `N = 1 + 𝓛`. -/
theorem T110_N (hm : qc F (-1) = 1) :
    T110 (F := F) = ∑ B, qc F B * ∑ P, ∑ P', (1 + L B P) * (1 + L B P') * (qc F P * qc F (P' - P)) +
      Fintype.card F := by
  have hexp : ∑ B, qc F B * ∑ P, ∑ P', (1 + L B P) * (1 + L B P') * (qc F P * qc F (P' - P)) =
      T110 (F := F) + (∑ B, ∑ P, ∑ P', qc F B * qc F P * qc F (P' - P)) +
        (∑ B, ∑ P, ∑ P', qc F B * qc F P * qc F (P' - P) * L B P) +
          (∑ B, ∑ P, ∑ P', qc F B * qc F P * qc F (P' - P) * L B P') := by
    unfold T110
    simp only [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun B _ => sum_congr rfl fun P _ => sum_congr rfl fun P' _ => ?_
    ring
  have hSa : ∑ B, ∑ P, ∑ P', qc F B * qc F P * qc F (P' - P) = 0 := by
    have e : ∀ B, ∑ P, ∑ P', qc F B * qc F P * qc F (P' - P) =
        qc F B * ∑ P, ∑ P', qc F P * qc F (P' - P) := by
      intro B; rw [mul_sum]; refine sum_congr rfl fun P _ => ?_
      rw [mul_sum]; refine sum_congr rfl fun P' _ => ?_; ring
    rw [sum_congr rfl fun B _ => e B, ← sum_mul, MulChar.sum_eq_zero_of_ne_one (qc_ne_one hF), zero_mul]
  have hSb : ∑ B, ∑ P, ∑ P', qc F B * qc F P * qc F (P' - P) * L B P = 0 := by
    refine sum_eq_zero fun B _ => sum_eq_zero fun P _ => ?_
    have e : ∑ P', qc F B * qc F P * qc F (P' - P) * L B P = qc F B * qc F P * L B P * ∑ P', qc F (P' - P) := by
      rw [mul_sum]; refine sum_congr rfl fun P' _ => ?_; ring
    rw [e, sum_qc_sub_right hF, mul_zero]
  have hSc : ∑ B, ∑ P, ∑ P', qc F B * qc F P * qc F (P' - P) * L B P' = -(Fintype.card F : ℂ) := by
    have e : ∀ B, ∑ P, ∑ P', qc F B * qc F P * qc F (P' - P) * L B P' =
        (Fintype.card F : ℂ) * (qc F B * L B 0) - qc F B * ∑ P', L B P' := by
      intro B
      rw [sum_comm]
      have e1 : ∀ P', ∑ P, qc F B * qc F P * qc F (P' - P) * L B P' =
          qc F B * L B P' * (if P' = 0 then (Fintype.card F : ℂ) - 1 else -1) := by
        intro P'
        rw [← jac_qc hF hm P', mul_sum]; refine sum_congr rfl fun P _ => ?_; ring
      rw [sum_congr rfl fun P' _ => e1 P']
      have e2 : ∀ P', qc F B * L B P' * (if P' = 0 then (Fintype.card F : ℂ) - 1 else -1) =
          (Fintype.card F : ℂ) * (if P' = 0 then qc F B * L B P' else 0) - qc F B * L B P' := by
        intro P'; split_ifs <;> ring
      rw [sum_congr rfl fun P' _ => e2 P', sum_sub_distrib, ← mul_sum, ← mul_sum, sum_ite_eq']
      simp
    rw [sum_congr rfl fun B _ => e B, sum_sub_distrib, ← mul_sum]
    have k1 : ∑ B, qc F B * L B 0 = -1 := by
      have : ∀ B : F, qc F B * L B 0 = qc F B - if B = 1 then qc F B else 0 := by
        intro B; rw [L_comm, L_zero]; split_ifs <;> ring
      rw [sum_congr rfl fun B _ => this B, sum_sub_distrib, MulChar.sum_eq_zero_of_ne_one (qc_ne_one hF),
        sum_ite_eq']
      simp
    have k2 : ∑ B, qc F B * ∑ P', L B P' = 0 := by
      have : ∀ B : F, qc F B * ∑ P', L B P' = -qc F B := by
        intro B
        by_cases hB : B = 0
        · subst hB; simp
        · rw [show ∑ P', L B P' = ∑ P', L P' B from sum_congr rfl fun P' _ => L_comm B P',
            sum_L_const hF hB]; ring
      rw [sum_congr rfl fun B _ => this B, sum_neg_distrib, MulChar.sum_eq_zero_of_ne_one (qc_ne_one hF), neg_zero]
    rw [k1, k2]; ring
  rw [hexp, hSa, hSb, hSc]
  ring

/-- **The twin Frey moment**: `Σ_{α, α', t} χ(αα't) χ((α − 1)(α't − 1)) χ((α − α')(1 − t)) = Mall`. -/
theorem param_Mall :
    ∑ α, ∑ α', ∑ t, qc F (α * α' * t) * (qc F ((α - 1) * (α' * t - 1)) *
      qc F ((α' - 1) * (α * t - 1) - (α - 1) * (α' * t - 1))) = Mall (F := F) := by
  have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hF
  have hM : Mall (F := F) = ∑ n, ∑ x, ∑ y,
      qc F (2 * n) * (qc F (x * (x - n) * (x + 2)) * qc F (y * (y - n) * (y + 2))) := by
    unfold Mall tf
    refine sum_congr rfl fun n _ => ?_
    rw [sq, sum_mul, mul_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [mul_sum, mul_sum]
  let eI : F ≃ F :=
    { toFun := fun a => -2 * a⁻¹, invFun := fun a => -2 * a⁻¹,
      left_inv := fun a => by
        by_cases ha : a = 0
        · simp [ha]
        · field_simp
      right_inv := fun a => by
        by_cases ha : a = 0
        · simp [ha]
        · field_simp }
  let eM : F ≃ F := Equiv.mulLeft₀ (-2 : F) (neg_ne_zero.2 h2)
  have hpt : ∀ α α' t : F, qc F (2 * (-2 * α'⁻¹)) * (qc F (-2 * t * (-2 * t - -2 * α'⁻¹) * (-2 * t + 2)) *
      qc F (-2 * α⁻¹ * (-2 * α⁻¹ - -2 * α'⁻¹) * (-2 * α⁻¹ + 2))) =
      qc F (α * α' * t) * (qc F ((α - 1) * (α' * t - 1)) *
        qc F ((α' - 1) * (α * t - 1) - (α - 1) * (α' * t - 1))) := by
    intro α α' t
    by_cases ha : α = 0
    · subst ha; simp
    by_cases ha' : α' = 0
    · subst ha'; simp
    have key : 2 * (-2 * α'⁻¹) * (-2 * t * (-2 * t - -2 * α'⁻¹) * (-2 * t + 2)) *
        (-2 * α⁻¹ * (-2 * α⁻¹ - -2 * α'⁻¹) * (-2 * α⁻¹ + 2)) =
        α * α' * t * ((α - 1) * (α' * t - 1)) * ((α' - 1) * (α * t - 1) - (α - 1) * (α' * t - 1)) *
          (16 * (α * α')⁻¹ ^ 2) ^ 2 := by
      field_simp; ring
    have hw : 16 * (α * α')⁻¹ ^ 2 ≠ 0 := by
      have h16 : (16 : F) ≠ 0 := by
        rw [show (16 : F) = 2 ^ 4 by norm_num]; exact pow_ne_zero 4 h2
      exact mul_ne_zero h16 (pow_ne_zero 2 (inv_ne_zero (mul_ne_zero ha ha')))
    calc qc F (2 * (-2 * α'⁻¹)) * (qc F (-2 * t * (-2 * t - -2 * α'⁻¹) * (-2 * t + 2)) *
          qc F (-2 * α⁻¹ * (-2 * α⁻¹ - -2 * α'⁻¹) * (-2 * α⁻¹ + 2)))
        = qc F (2 * (-2 * α'⁻¹) * (-2 * t * (-2 * t - -2 * α'⁻¹) * (-2 * t + 2)) *
            (-2 * α⁻¹ * (-2 * α⁻¹ - -2 * α'⁻¹) * (-2 * α⁻¹ + 2))) := by
          rw [← map_mul, ← map_mul]; congr 1; ring
      _ = qc F (α * α' * t * ((α - 1) * (α' * t - 1)) * ((α' - 1) * (α * t - 1) - (α - 1) * (α' * t - 1))) := by
          rw [key, map_mul, QuarticOctic.qc_sq_one hw, mul_one]
      _ = _ := by rw [← map_mul, ← map_mul]; congr 1; ring
  rw [hM]
  have hre : ∑ n, ∑ x, ∑ y, qc F (2 * n) * (qc F (x * (x - n) * (x + 2)) * qc F (y * (y - n) * (y + 2))) =
      ∑ α', ∑ t, ∑ α, qc F (α * α' * t) * (qc F ((α - 1) * (α' * t - 1)) *
        qc F ((α' - 1) * (α * t - 1) - (α - 1) * (α' * t - 1))) := by
    rw [← Equiv.sum_comp eI]
    refine sum_congr rfl fun α' _ => ?_
    rw [← Equiv.sum_comp eM]
    refine sum_congr rfl fun t _ => ?_
    rw [← Equiv.sum_comp eI]
    refine sum_congr rfl fun α _ => ?_
    exact hpt α α' t
  rw [hre, Finset.sum_comm]
  exact sum_congr rfl fun α' _ => Finset.sum_comm

/-- **`T₁₁₀ = Mall + q`**. -/
theorem T110_eq (hm : qc F (-1) = 1) : T110 (F := F) = Mall (F := F) + Fintype.card F := by
  rw [T110_N hF hm, sum_NN hF, param_Mall hF]

end T110

/-- **`U₂` as the twin Frey moment**: `U₂ = T₀₁₁ − 2 Mall − 2q`. -/
theorem U2_twinFrey (hF : ringChar F ≠ 2) (hm : qc F (-1) = 1) {ν : F} (hν : ¬ IsSquare ν) :
    QuarticOctic.U2 ν = T011 (F := F) - 2 * Mall (F := F) - 2 * Fintype.card F := by
  rw [U2_split hF hν, T101_eq hF hm, T000_eq hF, T110_eq hF hm]
  ring

/-! ## `T₀₁₁ = −(J(χ₄, χ₄)² + J(χ̄₄, χ̄₄)²)`: the ₃F₂(1) sum -/

section T011

variable (hF : ringChar F ≠ 2)
include hF

/-- `Z_χ(ρ) = Σ_P χ(P) Σ_B 𝓛(B, P) 𝓛(B, ρP)`. -/
def Zq (ρ : F) : ℂ := ∑ P, qc F P * ∑ B, L B P * L B (ρ * P)

omit hF in
theorem T011_Z : T011 (F := F) = ∑ ρ, qc F ρ * qc F (ρ - 1) * Zq ρ := by
  have s1 : T011 (F := F) = ∑ P, ∑ P', qc F P * qc F P' * qc F (P' - P) * ∑ B, L B P * L B P' := by
    unfold T011
    rw [sum_comm]
    refine sum_congr rfl fun P _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun P' _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun B _ => ?_
    ring
  rw [s1]
  have s2 : ∀ P : F, ∑ P', qc F P * qc F P' * qc F (P' - P) * ∑ B, L B P * L B P' =
      ∑ ρ, qc F ρ * qc F (ρ - 1) * (qc F P * ∑ B, L B P * L B (ρ * P)) := by
    intro P
    by_cases h0 : P = 0
    · subst h0; simp
    have he : Function.Bijective fun ρ : F => ρ * P :=
      Finite.injective_iff_bijective.1 fun s t h => mul_right_cancel₀ h0 h
    rw [← Fintype.sum_bijective _ he (fun ρ => qc F P * qc F (ρ * P) * qc F (ρ * P - P) * ∑ B, L B P * L B (ρ * P))
      (fun P' => qc F P * qc F P' * qc F (P' - P) * ∑ B, L B P * L B P') fun _ => rfl]
    refine sum_congr rfl fun ρ _ => ?_
    have hq : qc F P * qc F P = 1 := QuarticOctic.qc_mul_self_apply h0
    rw [map_mul, show ρ * P - P = P * (ρ - 1) by ring, map_mul]
    linear_combination (qc F ρ * qc F P * qc F (ρ - 1) * ∑ B, L B P * L B (ρ * P)) * hq
  rw [sum_congr rfl fun P _ => s2 P, sum_comm]
  refine sum_congr rfl fun ρ _ => ?_
  rw [Zq, mul_sum]

/-- `Σ_P χ(P) [P a = b] = χ(b / a)`. -/
theorem sum_qc_ind (a b : F) :
    ∑ P, qc F P * (if P * a = b then (1 : ℂ) else 0) = qc F (b / a) := by
  by_cases ha : a = 0
  · subst ha
    rw [div_zero, MulChar.map_zero]
    by_cases hb : b = 0
    · subst hb
      simp only [mul_zero, if_true, mul_one]
      exact MulChar.sum_eq_zero_of_ne_one (qc_ne_one hF)
    · simp [Ne.symm hb]
  · rw [sum_eq_single (b / a)]
    · rw [if_pos (div_mul_cancel₀ b ha), mul_one]
    · intro P _ hP
      rw [if_neg, mul_zero]
      intro h; exact hP (by rw [← h, mul_div_cancel_right₀ P ha])
    · intro h; exact absurd (mem_univ _) h

/-- `f_χ(σ, τ) = χ((σ − τ)/((σ − 1)(τ − 1)) / (σ − ρτ))`. -/
def fq (ρ σ τ : F) : ℂ := qc F ((σ - τ) / ((σ - 1) * (τ - 1)) / (σ - ρ * τ))

/-- **Both conics parametrized**: `Z_χ(ρ) = Σ_{σ, τ ≠ 1} f_χ(σ, τ)` for `ρ ≠ 0`. -/
theorem Zq_eq_fst {ρ : F} (hρ : ρ ≠ 0) :
    Zq ρ = ∑ σ ∈ univ.erase (1 : F), ∑ τ ∈ univ.erase (1 : F), fq ρ σ τ := by
  have hP : ∀ P : F, qc F P * ∑ B, L B P * L B (ρ * P) =
      qc F P * (∑ σ ∈ univ.erase (1 : F), ∑ τ ∈ univ.erase (1 : F),
        (if ρ * P * τ + τ / (τ - 1) = P * σ + σ / (σ - 1) then (1 : ℂ) else 0)) +
        qc F P * (2 - (Fintype.card F : ℂ)) := by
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
  rw [Zq, sum_congr rfl fun P _ => hP P, sum_add_distrib, ← sum_mul,
    MulChar.sum_eq_zero_of_ne_one (qc_ne_one hF), zero_mul, add_zero]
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
  rw [sum_qc_ind hF, fq]

omit hF in
theorem fq_one_left (ρ τ : F) : fq ρ 1 τ = 0 := by simp [fq]

omit hF in
theorem fq_one_right (ρ σ : F) : fq ρ σ 1 = 0 := by simp [fq]

/-- `Σ_u χ(u) χ(u + d) = −1` for `d ≠ 0`. -/
theorem sum_qc_shift {d : F} (hd : d ≠ 0) (hm : qc F (-1) = 1) : ∑ u, qc F u * qc F (u + d) = -1 := by
  have h := sum_two_point (qc F) (qc F) one_ne_zero hd
  rw [show ∑ x, qc F x * qc F (1 * x + d) = ∑ u, qc F u * qc F (u + d) from
    sum_congr rfl fun u _ => by ring_nf] at h
  rw [h]
  have hJ := jacobiSum_nontrivial_inv (qc_ne_one hF)
  rw [qc_inv_eq, hm] at hJ
  rw [hJ, show -d / 1 = -1 * d by ring, map_mul, hm, one_mul, QuarticOctic.qc_mul_self_apply hd]
  ring

/-- `Σ_s χ(s − 1) χ(s − ρ) = −1` for `ρ ≠ 1`. -/
theorem sum_inv_q {ρ : F} (hρ : ρ ≠ 1) (hm : qc F (-1) = 1) : ∑ s, qc F (s - 1) * qc F (s - ρ) = -1 := by
  have hb : 1 - ρ ≠ 0 := sub_ne_zero.2 (Ne.symm hρ)
  rw [← Equiv.sum_comp (Equiv.addRight (1 : F))]
  have e : ∀ u : F, qc F ((Equiv.addRight (1 : F)) u - 1) * qc F ((Equiv.addRight (1 : F)) u - ρ) =
      qc F u * qc F (u + (1 - ρ)) := by intro u; simp only [Equiv.coe_addRight]; ring_nf
  rw [sum_congr rfl fun u _ => e u, sum_qc_shift hF hb hm]

/-- The `σ`-sum with `σ = τ s`. -/
theorem sigma_sum_q {ρ : F} (hρ1 : ρ ≠ 1) (hm : qc F (-1) = 1) (τ : F) :
    ∑ σ, fq ρ σ τ = ∑ s, qc F (s - 1) * qc F (τ * s - 1) * qc F (τ - 1) * qc F (s - ρ) := by
  by_cases hτ : τ = 0
  · subst hτ
    have hr : ∀ s : F, qc F (s - 1) * qc F (0 * s - 1) * qc F (0 - 1) * qc F (s - ρ) =
        qc F (s - 1) * qc F (s - ρ) := by
      intro s; simp only [zero_mul, zero_sub, hm]; ring
    rw [sum_congr rfl fun s _ => hr s, sum_inv_q hF hρ1 hm]
    have hf : ∀ σ : F, fq ρ σ 0 = if σ = 0 then 0 else qc F (σ - 1) := by
      intro σ
      unfold fq
      split_ifs with h
      · subst h; simp
      · by_cases h1 : σ = 1
        · subst h1; simp
        have h1' : σ - 1 ≠ 0 := sub_ne_zero.2 h1
        rw [show (σ - 0) / ((σ - 1) * (0 - 1)) / (σ - ρ * 0) = (-1) / (σ - 1) by
          rw [sub_zero, mul_zero, sub_zero, zero_sub]; field_simp, qc_div, hm, one_mul]
    rw [sum_congr rfl fun σ _ => hf σ, sum_ite, sum_const_zero, zero_add]
    have h := sum_qc_sub_right hF (1 : F)
    rw [← sum_filter_add_sum_filter_not univ (fun σ : F => σ = 0)] at h
    rw [filter_eq' univ (0 : F), if_pos (mem_univ _), sum_singleton, zero_sub, hm] at h
    linear_combination h
  · have he : Function.Bijective fun s : F => τ * s :=
      Finite.injective_iff_bijective.1 fun s t h => mul_left_cancel₀ hτ h
    rw [← Fintype.sum_bijective _ he (fun s => fq ρ (τ * s) τ) (fun σ => fq ρ σ τ) fun _ => rfl]
    refine sum_congr rfl fun s _ => ?_
    unfold fq
    rw [show τ * s - τ = τ * (s - 1) by ring, show τ * s - ρ * τ = τ * (s - ρ) by ring, div_div,
      show (τ * s - 1) * (τ - 1) * (τ * (s - ρ)) = τ * ((τ * s - 1) * (τ - 1) * (s - ρ)) by ring,
      mul_div_mul_left _ _ hτ, qc_div, map_mul, map_mul]
    ring

/-- `Σ_τ χ(sτ − 1) χ(τ − 1) = −χ(s)` for `s ≠ 1`. -/
theorem inner_tau {s : F} (hs : s ≠ 1) (hm : qc F (-1) = 1) :
    ∑ τ, qc F (s * τ - 1) * qc F (τ - 1) = -qc F s := by
  by_cases h0 : s = 0
  · subst h0
    simp only [zero_mul, zero_sub, hm, one_mul, MulChar.map_zero, neg_zero]
    exact sum_qc_sub_right hF 1
  have hb : s - 1 ≠ 0 := sub_ne_zero.2 hs
  rw [← Equiv.sum_comp (Equiv.addRight (1 : F))]
  have e : ∀ u : F, qc F (s * (Equiv.addRight (1 : F)) u - 1) * qc F ((Equiv.addRight (1 : F)) u - 1) =
      qc F u * qc F (s * u + (s - 1)) := by intro u; simp only [Equiv.coe_addRight]; ring_nf
  rw [sum_congr rfl fun u _ => e u, sum_two_point (qc F) (qc F) h0 hb]
  have hJ := jacobiSum_nontrivial_inv (qc_ne_one hF)
  rw [qc_inv_eq, hm] at hJ
  rw [hJ, show -(s - 1) / s = -1 * (s - 1) / s by ring, qc_div, map_mul, hm, one_mul]
  have := QuarticOctic.qc_mul_self_apply hb
  linear_combination (-(qc F s)) * this

/-- **`Z_χ(ρ) = −Σ_s χ(s) χ(s − 1) χ(s − ρ)`** for `ρ ≠ 0, 1`. -/
theorem Zq_eq {ρ : F} (hρ0 : ρ ≠ 0) (hρ1 : ρ ≠ 1) (hm : qc F (-1) = 1) :
    Zq ρ = -∑ s, qc F s * qc F (s - 1) * qc F (s - ρ) := by
  rw [Zq_eq_fst hF hρ0]
  have e1 : ∀ σ : F, ∑ τ ∈ univ.erase (1 : F), fq ρ σ τ = ∑ τ, fq ρ σ τ := by
    intro σ; rw [← sum_erase_add _ _ (mem_univ (1 : F)), fq_one_right, add_zero]
  rw [sum_congr rfl fun σ _ => e1 σ]
  rw [show ∑ σ ∈ univ.erase (1 : F), ∑ τ, fq ρ σ τ = ∑ σ, ∑ τ, fq ρ σ τ by
    rw [← sum_erase_add _ _ (mem_univ (1 : F))]; simp [fq_one_left]]
  rw [sum_comm, sum_congr rfl fun τ _ => sigma_sum_q hF hρ1 hm τ, sum_comm, ← sum_neg_distrib]
  refine sum_congr rfl fun s _ => ?_
  by_cases hs : s = 1
  · subst hs; simp
  have h' : ∑ τ, qc F (s - 1) * qc F (τ * s - 1) * qc F (τ - 1) * qc F (s - ρ) =
      qc F (s - 1) * qc F (s - ρ) * ∑ τ, qc F (s * τ - 1) * qc F (τ - 1) := by
    rw [mul_sum]; refine sum_congr rfl fun τ _ => ?_; ring_nf
  rw [h', inner_tau hF hs hm]
  ring

/-- `Ω_χ = Σ_{ρ, s} χ(ρ) χ(ρ − 1) χ(s) χ(s − 1) χ(s − ρ)`, the finite-field `₃F₂(1)`. -/
def Omegaq : ℂ := ∑ ρ, ∑ s, qc F ρ * qc F (ρ - 1) * (qc F s * qc F (s - 1) * qc F (s - ρ))

theorem T011_Omega (hm : qc F (-1) = 1) : T011 (F := F) = -Omegaq (F := F) := by
  rw [T011_Z, Omegaq, ← sum_neg_distrib]
  refine sum_congr rfl fun ρ _ => ?_
  by_cases h0 : ρ = 0
  · subst h0; simp
  by_cases h1 : ρ = 1
  · subst h1; simp
  rw [Zq_eq hF h0 h1 hm, mul_neg, mul_sum]

/-- Symmetrized: `Ω_χ = Σ_{s, x} χ(s) χ(x) χ(1 − s) χ(1 − x) χ(1 − sx)`. -/
theorem Omegaq_sym (hm : qc F (-1) = 1) :
    Omegaq (F := F) = ∑ s, ∑ x, qc F s * qc F x * (qc F (1 - s) * qc F (1 - x) * qc F (1 - s * x)) := by
  rw [Omegaq, sum_comm]
  refine sum_congr rfl fun s _ => ?_
  by_cases hs : s = 0
  · subst hs; simp
  have he : Function.Bijective fun x : F => s * x :=
    Finite.injective_iff_bijective.1 fun a b h => mul_left_cancel₀ hs h
  rw [← Fintype.sum_bijective _ he (fun x => qc F (s * x) * qc F (s * x - 1) * (qc F s * qc F (s - 1) * qc F (s - s * x)))
    (fun ρ => qc F ρ * qc F (ρ - 1) * (qc F s * qc F (s - 1) * qc F (s - ρ))) fun _ => rfl]
  refine sum_congr rfl fun x _ => ?_
  have e1 : qc F (s * x - 1) = qc F (1 - s * x) := by
    rw [show s * x - 1 = -1 * (1 - s * x) by ring, map_mul, hm, one_mul]
  have e2 : qc F (s - 1) = qc F (1 - s) := by rw [show s - 1 = -1 * (1 - s) by ring, map_mul, hm, one_mul]
  have e3 : qc F (s - s * x) = qc F s * qc F (1 - x) := by rw [← map_mul]; ring_nf
  have e4 : qc F s * qc F s = 1 := QuarticOctic.qc_mul_self_apply hs
  rw [e1, e2, e3, map_mul]
  linear_combination (qc F s * qc F x * qc F (1 - s) * qc F (1 - x) * qc F (1 - s * x)) * e4

/-- `H_χ(s, x) = χ(1 − s) χ(1 − x) χ(1 − sx)`. -/
def Hq (s x : F) : ℂ := qc F (1 - s) * qc F (1 - x) * qc F (1 - s * x)

omit hF in
theorem Hq_comm (s x : F) : Hq s x = Hq x s := by unfold Hq; ring_nf

theorem inner_xq (s : F) (hm : qc F (-1) = 1) :
    qc F (1 - s) * ∑ x, qc F (1 - x) * qc F (1 - s * x) = -(qc F (1 - s) * qc F s) := by
  by_cases h1 : s = 1
  · subst h1; simp
  by_cases h0 : s = 0
  · subst h0
    simp only [zero_mul, sub_zero, MulChar.map_one, mul_one, MulChar.map_zero, mul_zero, neg_zero]
    rw [sum_qc_sub_left hF, mul_zero]
  have hb : 1 - s ≠ 0 := sub_ne_zero.2 (Ne.symm h1)
  have he : Function.Bijective fun y : F => 1 - y :=
    Finite.injective_iff_bijective.1 fun a b h => by simpa using h
  rw [← Fintype.sum_bijective _ he (fun y => qc F (1 - (1 - y)) * qc F (1 - s * (1 - y)))
    (fun x => qc F (1 - x) * qc F (1 - s * x)) fun _ => rfl]
  have : ∀ y : F, qc F (1 - (1 - y)) * qc F (1 - s * (1 - y)) = qc F y * qc F (s * y + (1 - s)) := by
    intro y; ring_nf
  rw [sum_congr rfl fun y _ => this y, sum_two_point (qc F) (qc F) h0 hb]
  have hJ := jacobiSum_nontrivial_inv (qc_ne_one hF)
  rw [qc_inv_eq, hm] at hJ
  rw [hJ, show -(1 - s) / s = -1 * (1 - s) / s by ring, qc_div, map_mul, hm, one_mul]
  have e1 := QuarticOctic.qc_mul_self_apply hb
  linear_combination (-(qc F (1 - s) * qc F s)) * e1

theorem sum_Hq (hm : qc F (-1) = 1) : ∑ s, ∑ x, Hq (F := F) s x = 1 := by
  have e : ∀ s, ∑ x, Hq (F := F) s x = -(qc F (1 - s) * qc F s) := by
    intro s; rw [← inner_xq hF s hm, mul_sum]; refine sum_congr rfl fun x _ => ?_; unfold Hq; ring
  rw [sum_congr rfl fun s _ => e s, sum_neg_distrib]
  have hJ := jacobiSum_nontrivial_inv (qc_ne_one hF)
  rw [qc_inv_eq, hm, jacobiSum] at hJ
  rw [show ∑ s, qc F (1 - s) * qc F s = ∑ s, qc F s * qc F (1 - s) by
    refine sum_congr rfl fun s _ => ?_; ring, hJ, neg_neg]

theorem sum_Hq_sq (hm : qc F (-1) = 1) : ∑ σ, ∑ x, Hq (F := F) (σ ^ 2) x = 2 := by
  have e : ∀ σ : F, ∑ x, Hq (F := F) (σ ^ 2) x = -(qc F (1 - σ ^ 2) * qc F (σ ^ 2)) := by
    intro σ
    rw [← inner_xq hF (σ ^ 2) hm, mul_sum]
    refine sum_congr rfl fun x _ => ?_; unfold Hq; ring
  rw [sum_congr rfl fun σ _ => e σ, sum_neg_distrib,
    sum_sq_C hF (fun t => qc F (1 - t) * qc F t)]
  have hJ := jacobiSum_nontrivial_inv (qc_ne_one hF)
  rw [qc_inv_eq, hm, jacobiSum] at hJ
  have e2 : ∀ t : F, (1 + qc F t) * (qc F (1 - t) * qc F t) =
      qc F t * qc F (1 - t) + (qc F (1 - t) - if t = 0 then qc F (1 - t) else 0) := by
    intro t
    by_cases ht : t = 0
    · subst ht; simp
    · rw [if_neg ht]
      have := QuarticOctic.qc_mul_self_apply ht
      linear_combination (qc F (1 - t)) * this
  rw [sum_congr rfl fun t _ => e2 t, sum_add_distrib, hJ, sum_sub_distrib, sum_qc_sub_left hF, sum_ite_eq']
  simp only [mem_univ, if_true, sub_zero, MulChar.map_one]
  norm_num

/-- `Ω_χ = Σ_{σ, ξ} H_χ(σ², ξ²) − 3`. -/
theorem Omegaq_main (hm : qc F (-1) = 1) :
    Omegaq (F := F) = ∑ σ, ∑ ξ, Hq (F := F) (σ ^ 2) (ξ ^ 2) - 3 := by
  rw [Omegaq_sym hF hm]
  have e1 : ∀ s : F, ∑ x, qc F s * qc F x * (qc F (1 - s) * qc F (1 - x) * qc F (1 - s * x)) =
      qc F s * (∑ ξ, Hq s (ξ ^ 2) - ∑ x, Hq s x) := by
    intro s
    rw [← sum_qc_mul hF, mul_sum]; refine sum_congr rfl fun x _ => ?_; unfold Hq; ring
  rw [sum_congr rfl fun s _ => e1 s]
  simp_rw [mul_sub]
  rw [sum_sub_distrib, sum_qc_mul hF (fun s => ∑ ξ, Hq s (ξ ^ 2)),
    sum_qc_mul hF (fun s => ∑ x, Hq s x), sum_Hq hF hm, sum_Hq_sq hF hm]
  have hc : ∑ s, ∑ ξ, Hq (F := F) s (ξ ^ 2) = 2 := by
    rw [sum_comm, ← sum_Hq_sq hF hm]
    refine sum_congr rfl fun σ _ => sum_congr rfl fun x _ => Hq_comm _ _
  rw [hc]
  ring

/-- `T_χ(α, β) = χ(αβ) χ((α + β)(1 + αβ))`. -/
def Tq (α β : F) : ℂ := qc F (α * β) * qc F ((α + β) * (1 + α * β))

theorem Hq_cay {α β : F} (hα : α ≠ -1) (hβ : β ≠ -1) :
    Hq (cay α ^ 2) (cay β ^ 2) = Tq α β := by
  have h1 : 1 + α ≠ 0 := by intro h; apply hα; linear_combination h
  have h1' : 1 + β ≠ 0 := by intro h; apply hβ; linear_combination h
  have h4 := four_ne_zero' hF
  have ea : 1 - cay α ^ 2 = 4 * α / (1 + α) ^ 2 := by unfold cay; field_simp; ring
  have eb : 1 - cay β ^ 2 = 4 * β / (1 + β) ^ 2 := by unfold cay; field_simp; ring
  have eab : 1 - cay α ^ 2 * cay β ^ 2 = 4 * ((α + β) * (1 + α * β)) / ((1 + α) ^ 2 * (1 + β) ^ 2) := by
    unfold cay; field_simp; ring
  have q4 : qc F 4 = 1 := by
    rw [show (4 : F) = 2 ^ 2 by norm_num, QuarticOctic.qc_sq_one (Ring.two_ne_zero hF)]
  unfold Hq Tq
  rw [ea, eb, eab, qc_div, qc_div, qc_div, map_mul (qc F) 4 α, map_mul (qc F) 4 β, map_mul (qc F) 4,
    map_mul (qc F) ((1 + α) ^ 2), QuarticOctic.qc_sq_one h1, QuarticOctic.qc_sq_one h1', q4, map_mul (qc F) α β]
  ring

/-- `M_χ = Σ_{α, β} χ(αβ) χ((α + β)(1 + αβ))`. -/
def Mq2 : ℂ := ∑ α, ∑ β, Tq (F := F) α β

omit hF in
theorem Tq_comm (α β : F) : Tq α β = Tq β α := by unfold Tq; ring_nf

theorem Tq_row (hm : qc F (-1) = 1) : ∑ β, Tq (F := F) (-1) β = -1 := by
  have e : ∀ β : F, Tq (F := F) (-1) β = qc F β - if β = 1 then qc F β else 0 := by
    intro β
    unfold Tq
    by_cases h : β = 1
    · subst h; simp
    · rw [if_neg h, show (-1 + β) * (1 + -1 * β) = (-1) * (1 - β) ^ 2 by ring, map_mul, map_mul, hm,
        QuarticOctic.qc_sq_one (sub_ne_zero.2 (Ne.symm h))]
      ring
  rw [sum_congr rfl fun β _ => e β, sum_sub_distrib, MulChar.sum_eq_zero_of_ne_one (qc_ne_one hF), sum_ite_eq']
  simp

/-- **The main term**: `Σ_{σ, ξ} H_χ(σ², ξ²) = M_χ + 3`. -/
theorem main_cayq (hm : qc F (-1) = 1) : ∑ σ, ∑ ξ, Hq (F := F) (σ ^ 2) (ξ ^ 2) = Mq2 (F := F) + 3 := by
  have g1 : ∀ s : F, Hq s 1 = 0 := by intro s; simp [Hq]
  have g2 : ∀ x : F, Hq 1 x = 0 := by intro x; simp [Hq]
  rw [sum_cay hF (fun σ => ∑ ξ, Hq (σ ^ 2) (ξ ^ 2)) (by simp [g2])]
  have e1 : ∀ α ∈ univ.erase (-1 : F), ∑ ξ, Hq (cay α ^ 2) (ξ ^ 2) = ∑ β ∈ univ.erase (-1 : F), Tq α β := by
    intro α hα
    rw [sum_cay hF (fun ξ => Hq (cay α ^ 2) (ξ ^ 2)) (by simp [g1])]
    exact sum_congr rfl fun β hβ => Hq_cay hF (ne_of_mem_erase hα) (ne_of_mem_erase hβ)
  rw [sum_congr rfl e1]
  have e2 : ∀ α : F, ∑ β ∈ univ.erase (-1 : F), Tq α β = ∑ β, Tq α β - Tq α (-1) := by
    intro α; rw [← sum_erase_add _ _ (mem_univ (-1 : F))]; ring
  simp_rw [e2]
  rw [sum_sub_distrib]
  have r1 : ∑ α ∈ univ.erase (-1 : F), ∑ β, Tq α β = Mq2 (F := F) - ∑ β, Tq (F := F) (-1) β := by
    rw [Mq2, ← sum_erase_add _ _ (mem_univ (-1 : F))]; ring
  have r2 : ∑ α ∈ univ.erase (-1 : F), Tq α (-1) = ∑ α : F, Tq α (-1) - Tq (F := F) (-1) (-1) := by
    rw [← sum_erase_add _ _ (mem_univ (-1 : F))]; ring
  have r3 : ∑ α : F, Tq α (-1) = ∑ α : F, Tq (F := F) (-1) α := sum_congr rfl fun α _ => Tq_comm α (-1)
  have hc : Tq (F := F) (-1) (-1) = 1 := by
    unfold Tq
    rw [show (-1 : F) * -1 = 1 by ring, show ((-1 : F) + -1) * (1 + 1) = -1 * 2 ^ 2 by ring, map_mul, hm,
      QuarticOctic.qc_sq_one (Ring.two_ne_zero hF)]
    simp
  rw [r1, r2, r3, Tq_row hF hm, hc]
  ring

/-- `M_χ = Σ_γ χ(γ) χ(1 + γ) Σ_α χ(α) χ(1 + γα²)`, by `β = αγ`. -/
theorem Mq2_factor : Mq2 (F := F) = ∑ γ, qc F γ * qc F (1 + γ) * ∑ α, qc F α * qc F (1 + γ * α ^ 2) := by
  rw [Mq2]
  have e : ∀ α : F, ∑ β, Tq α β = ∑ γ, qc F α * (qc F γ * qc F (1 + γ) * qc F (1 + γ * α ^ 2)) := by
    intro α
    by_cases h0 : α = 0
    · subst h0; simp [Tq]
    have he : Function.Bijective fun γ : F => α * γ :=
      Finite.injective_iff_bijective.1 fun a b h => mul_left_cancel₀ h0 h
    rw [← Fintype.sum_bijective _ he (fun γ => Tq α (α * γ)) (fun β => Tq α β) fun _ => rfl]
    refine sum_congr rfl fun γ _ => ?_
    unfold Tq
    rw [show α * (α * γ) = α ^ 2 * γ by ring,
      show (α + α * γ) * (1 + α ^ 2 * γ) = α * ((1 + γ) * (1 + γ * α ^ 2)) by ring,
      map_mul, map_mul, map_mul, QuarticOctic.qc_sq_one h0]
    ring
  rw [sum_congr rfl fun α _ => e α, sum_comm]
  refine sum_congr rfl fun γ _ => ?_
  rw [mul_sum]; refine sum_congr rfl fun α _ => ?_; ring

omit hF in
theorem sum_phi_line_q (φ : MulChar F ℂ) {γ : F} (hγ : γ ≠ 0) :
    ∑ t, φ t * qc F (1 + γ * t) = φ (-1) * φ⁻¹ γ * jacobiSum φ (qc F) := by
  rw [sum_congr rfl fun t _ => by rw [add_comm], sum_two_point φ (qc F) hγ one_ne_zero]
  rw [show -1 / γ = (-1) * γ⁻¹ by ring, map_mul, ← MulChar.inv_apply' φ, MulChar.map_one]
  ring

omit hF in
theorem sum_phi_one_q (φ : MulChar F ℂ) : ∑ γ, φ γ * qc F (1 + γ) = φ (-1) * jacobiSum φ (qc F) := by
  have := sum_phi_line_q φ (γ := -1) (neg_ne_zero.2 one_ne_zero)
  have h1 : φ⁻¹ (-1) * φ (-1) = 1 := by
    rw [← MulChar.mul_apply, inv_mul_cancel, MulChar.one_apply (Ne.isUnit (neg_ne_zero.2 one_ne_zero))]
  rw [← Fintype.sum_bijective _ (Equiv.neg F).bijective (fun γ => φ (-γ) * qc F (1 + -γ))
    (fun γ => φ γ * qc F (1 + γ)) fun _ => rfl]
  have e : ∀ γ : F, φ (-γ) * qc F (1 + -γ) = φ (-1) * (φ γ * qc F (1 + -1 * γ)) := by
    intro γ; rw [show -γ = (-1) * γ by ring, map_mul]; ring_nf
  rw [sum_congr rfl fun γ _ => e γ, ← mul_sum, this]
  linear_combination (φ (-1) * jacobiSum φ (qc F)) * h1

/-- **`M_χ = J(χ₄, χ)² + J(χ̄₄, χ)²`** via the quartic lift `Σ_α χ(α) f(α²) = Σ_t (χ₄ + χ̄₄)(t) f(t)`. -/
theorem Mq2_eq (ψ : MulChar F ℂ) (hψ : ψ ^ 2 = qc F) :
    Mq2 (F := F) = jacobiSum ψ (qc F) ^ 2 + jacobiSum ψ⁻¹ (qc F) ^ 2 := by
  rw [Mq2_factor hF]
  have e : ∀ γ : F, qc F γ * qc F (1 + γ) * ∑ α, qc F α * qc F (1 + γ * α ^ 2) =
      ψ (-1) * jacobiSum ψ (qc F) * (ψ γ * qc F (1 + γ)) +
        ψ⁻¹ (-1) * jacobiSum ψ⁻¹ (qc F) * (ψ⁻¹ γ * qc F (1 + γ)) := by
    intro γ
    by_cases h0 : γ = 0
    · subst h0; simp
    have hl := sum_sq_qc hF ψ hψ (fun t => qc F (1 + γ * t))
    rw [hl]
    simp_rw [add_mul]
    rw [sum_add_distrib, sum_phi_line_q ψ h0, sum_phi_line_q ψ⁻¹ h0, inv_inv]
    have b1 : qc F γ * ψ⁻¹ γ = ψ γ := by rw [← MulChar.mul_apply, qc_mul_psi_inv ψ hψ]
    have b2 : qc F γ * ψ γ = ψ⁻¹ γ := by rw [← MulChar.mul_apply, qc_mul_psi ψ hψ]
    linear_combination (qc F (1 + γ) * ψ (-1) * jacobiSum ψ (qc F)) * b1 +
      (qc F (1 + γ) * ψ⁻¹ (-1) * jacobiSum ψ⁻¹ (qc F)) * b2
  rw [sum_congr rfl fun γ _ => e γ, sum_add_distrib, ← mul_sum, ← mul_sum, sum_phi_one_q ψ, sum_phi_one_q ψ⁻¹]
  have s1 := psi_neg_one_sq ψ
  have s2 : ψ⁻¹ (-1) * ψ⁻¹ (-1) = 1 := by rw [← map_mul]; simp
  linear_combination jacobiSum ψ (qc F) ^ 2 * s1 + jacobiSum ψ⁻¹ (qc F) ^ 2 * s2

/-- **`T₀₁₁ = −(J(χ₄, χ₄)² + J(χ̄₄, χ̄₄)²)`**: the finite-field `₃F₂(1)` evaluation. -/
theorem T011_eq (ψ : MulChar F ℂ) (hψ : ψ ^ 2 = qc F) :
    T011 (F := F) = -(jacobiSum ψ ψ ^ 2 + jacobiSum ψ⁻¹ ψ⁻¹ ^ 2) := by
  have hm := qc_neg_one ψ hψ
  have h4 := four_ne_zero' hF
  have hψ1 : ψ ≠ 1 := psi_ne_one hF ψ hψ
  have hψi1 : ψ⁻¹ ≠ 1 := psi_inv_ne_one hF ψ hψ
  have hψ' : ψ⁻¹ ^ 2 = qc F := by rw [inv_pow, hψ, qc_inv_eq]
  have q4 : qc F 4 = 1 := by
    rw [show (4 : F) = 2 ^ 2 by norm_num, QuarticOctic.qc_sq_one (Ring.two_ne_zero hF)]
  have u1 : ψ⁻¹ 4 * ψ⁻¹ 4 = 1 := by rw [← MulChar.mul_apply, psi_inv_sq ψ hψ, q4]
  have u2 : ψ 4 * ψ 4 = 1 := by rw [← MulChar.mul_apply, ← sq, hψ, q4]
  have d1 : jacobiSum ψ ψ = ψ⁻¹ 4 * jacobiSum ψ (qc F) := jacobi_dup hF ψ hψ1
  have d2 : jacobiSum ψ⁻¹ ψ⁻¹ = ψ 4 * jacobiSum ψ⁻¹ (qc F) := by rw [jacobi_dup hF ψ⁻¹ hψi1, inv_inv]
  rw [T011_Omega hF hm, Omegaq_main hF hm, main_cayq hF hm, Mq2_eq hF ψ hψ, d1, d2]
  linear_combination (jacobiSum ψ (qc F) ^ 2) * u1 + (jacobiSum ψ⁻¹ (qc F) ^ 2) * u2

end T011

/-- **`U₂` in twin Frey terms**: `U₂ = −2 Mall − 2q − J(χ₄, χ₄)² − J(χ̄₄, χ̄₄)²`. The χ₂-part of the degree-4 count no longer names
a modular form: its only non-elementary piece is the twisted second moment of the twin Frey traces. -/
theorem U2_moment (hF : ringChar F ≠ 2) (ψ : MulChar F ℂ) (hψ : ψ ^ 2 = qc F) {ν : F} (hν : ¬ IsSquare ν) :
    QuarticOctic.U2 ν = -2 * Mall (F := F) - 2 * Fintype.card F - (jacobiSum ψ ψ ^ 2 + jacobiSum ψ⁻¹ ψ⁻¹ ^ 2) := by
  rw [U2_twinFrey hF (qc_neg_one ψ hψ) hν, T011_eq hF ψ hψ]
  ring

/-! ## The fibre `n = −1 − √2`: `tf(θ)² = 2q + A` -/

section Theta

variable (hF : ringChar F ≠ 2)
include hF

omit hF in
theorem qc_isQuadratic : MulChar.IsQuadratic (qc F) := by
  intro a
  by_cases ha : a = 0
  · left; simp [ha]
  · right
    rcases quadraticChar_dichotomy ha with h | h
    · left; rw [qc_apply, h]; simp
    · right; rw [qc_apply, h]; simp

/-- **`J(C, χ) J(Cχ, χ) = q`**, by Gauss sums: `g(Cχ) J(C, χ) = g(C) g(χ)`, `g(C) J(Cχ, χ) = g(Cχ) g(χ)`, `g(χ)² = q`. -/
theorem jac_pair (C : MulChar F ℂ) (hC4 : C ^ 4 = qc F) :
    jacobiSum C (qc F) * jacobiSum (C * qc F) (qc F) = Fintype.card F := by
  have hO := Selberg.octicFacts hF C hC4
  have hm : qc F (-1) = 1 := qc_neg_one _ (QuarticOctic.psiC_sq hF C hC4)
  obtain ⟨ψa, hψ1⟩ : ∃ ψa : AddChar F ℂ, ψa 1 ≠ 1 := AddChar.exists_apply_ne_zero.2 one_ne_zero
  have hψa : ψa ≠ 1 := fun h => hψ1 (by rw [h, AddChar.one_apply])
  have hprim := AddChar.IsPrimitive.of_ne_one hψa
  have hcard : (Fintype.card F : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have ng : ∀ φ : MulChar F ℂ, φ ≠ 1 → gaussSum φ ψa ≠ 0 := fun φ hφ =>
    gaussSum_ne_zero_of_nontrivial hcard hφ hprim
  have hCχ : C * qc F ≠ 1 := by rw [mul_comm]; exact hO.hχC
  have eCχ : C * qc F * qc F = C := by rw [mul_assoc, hO.hχχ, mul_one]
  have R1 : gaussSum (C * qc F) ψa * jacobiSum C (qc F) = gaussSum C ψa * gaussSum (qc F) ψa :=
    jacobiSum_mul_nontrivial hCχ ψa
  have R2 : gaussSum C ψa * jacobiSum (C * qc F) (qc F) = gaussSum (C * qc F) ψa * gaussSum (qc F) ψa := by
    have := jacobiSum_mul_nontrivial (χ := C * qc F) (φ := qc F) (by rw [eCχ]; exact hO.hC1) ψa
    rwa [eCχ] at this
  have Rq : gaussSum (qc F) ψa ^ 2 = Fintype.card F := by
    rw [gaussSum_sq (qc_ne_one hF) qc_isQuadratic hprim, hm, one_mul]
  have key : gaussSum C ψa * gaussSum (C * qc F) ψa *
      (jacobiSum C (qc F) * jacobiSum (C * qc F) (qc F) - Fintype.card F) = 0 := by
    linear_combination (jacobiSum (C * qc F) (qc F) * gaussSum C ψa) * R1 +
      (gaussSum C ψa * gaussSum (qc F) ψa) * R2 + (gaussSum C ψa * gaussSum (C * qc F) ψa) * Rq
  have hne : gaussSum C ψa * gaussSum (C * qc F) ψa ≠ 0 := mul_ne_zero (ng C hO.hC1) (ng _ hCχ)
  exact sub_eq_zero.1 ((mul_eq_zero.1 key).resolve_left hne)

/-- `J(C⁻¹, χ) = J(Cχ, χ)` and `J(C⁻¹χ, χ) = J(C, χ)`. -/
theorem jac_inv_rel (C : MulChar F ℂ) (hC4 : C ^ 4 = qc F) :
    jacobiSum C⁻¹ (qc F) = jacobiSum (C * qc F) (qc F) ∧
      jacobiSum (C⁻¹ * qc F) (qc F) = jacobiSum C (qc F) := by
  have hO := Selberg.octicFacts hF C hC4
  have hch : ringChar ℂ ≠ ringChar F := by
    rw [ringChar.eq_zero]; exact (CharP.char_ne_zero_of_finite F (ringChar F)).symm
  have hcard : (Fintype.card F : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have hp := jac_pair hF C hC4
  have hCχ : C * qc F ≠ 1 := by rw [mul_comm]; exact hO.hχC
  have hCχχ : C * qc F * qc F ≠ 1 := by rw [mul_assoc, hO.hχχ, mul_one]; exact hO.hC1
  have h1 := jacobiSum_mul_jacobiSum_inv hch hO.hC1 (qc_ne_one hF) hCχ
  rw [qc_inv_eq] at h1
  have h2 := jacobiSum_mul_jacobiSum_inv hch hCχ (qc_ne_one hF) hCχχ
  rw [qc_inv_eq, mul_inv, qc_inv_eq] at h2
  have hJ0 : jacobiSum C (qc F) ≠ 0 := fun h => by rw [h, zero_mul] at hp; exact hcard hp.symm
  have hJ0' : jacobiSum (C * qc F) (qc F) ≠ 0 := fun h => by rw [h, mul_zero] at hp; exact hcard hp.symm
  refine ⟨mul_left_cancel₀ hJ0 (h1.trans hp.symm), mul_left_cancel₀ hJ0' (h2.trans ?_)⟩
  rw [mul_comm]; exact hp.symm

/-- `A(C⁻¹) = A(C)`. -/
theorem Aoct_inv (C : MulChar F ℂ) (hC4 : C ^ 4 = qc F) : QuarticOctic.Aoct C⁻¹ = QuarticOctic.Aoct C := by
  obtain ⟨h1, h2⟩ := jac_inv_rel hF C hC4
  unfold QuarticOctic.Aoct
  rw [h1, h2]; ring

/-- **The genus-2 sum**: `Σ_σ χ(σ − σ⁵) = 2 (J(C, χ) + J(Cχ, χ))`, by the octic lift for `C` and `C⁻¹` and the quartic lift. -/
theorem sum_genus2 (C : MulChar F ℂ) (hC4 : C ^ 4 = qc F) :
    ∑ σ, qc F (σ - σ ^ 5) = 2 * (jacobiSum C (qc F) + jacobiSum (C * qc F) (qc F)) := by
  have hO := Selberg.octicFacts hF C hC4
  have hψ : (C * C) ^ 2 = qc F := by rw [sq]; exact hO.hC4'
  have hC5 : C ^ 5 = C * qc F := by rw [pow_succ, hC4, mul_comm]
  have hC4' := QuarticOctic.Cinv_four hF C hC4
  have hψ' : (C⁻¹ * C⁻¹) ^ 2 = qc F := by rw [← mul_inv, inv_pow, hψ, qc_inv_eq]
  have hC5' : C⁻¹ ^ 5 = C⁻¹ * qc F := by rw [pow_succ, hC4', mul_comm]
  have L1 := octic_lift hF (C * C) hψ C (sq C) (fun t => qc F (1 - t))
  have L2 := octic_lift hF (C⁻¹ * C⁻¹) hψ' C⁻¹ (sq C⁻¹) (fun t => qc F (1 - t))
  have Q := sum_sq_qc hF (C * C) hψ (fun t => qc F (1 - t ^ 2))
  rw [hC5] at L1
  rw [hC5'] at L2
  have hS : ∑ σ, qc F (σ - σ ^ 5) = ∑ σ, qc F σ * qc F (1 - (σ ^ 2) ^ 2) := by
    refine sum_congr rfl fun σ _ => ?_
    rw [← map_mul]; congr 1; ring
  rw [hS, Q]
  simp_rw [add_mul]
  rw [sum_add_distrib, mul_inv, show ∑ t, (C * C) t * qc F (1 - t ^ 2) = ∑ t, (C * C) t * qc F (1 - t ^ 2) from rfl]
  have e1 : ∑ t, (C * C) t * qc F (1 - t ^ 2) = jacobiSum C (qc F) + jacobiSum (C * qc F) (qc F) := by
    rw [L1, jacobiSum, jacobiSum, ← sum_add_distrib]
    exact sum_congr rfl fun t _ => by ring
  have e2 : ∑ t, (C⁻¹ * C⁻¹) t * qc F (1 - t ^ 2) = jacobiSum C⁻¹ (qc F) + jacobiSum (C⁻¹ * qc F) (qc F) := by
    rw [L2, jacobiSum, jacobiSum, ← sum_add_distrib]
    exact sum_congr rfl fun t _ => by ring
  obtain ⟨j1, j2⟩ := jac_inv_rel hF C hC4
  rw [e1, e2, j1, j2]
  ring

/-- `G_r(w) = (w − k²)(w − 1)(w + k)`, `k = 3 − 2r`: the branch cubic of the quotient of `y² = x − x⁵` by `x ↦ (1 − x)/(1 + x)`. -/
def Gr (r w : F) : F := (w - (3 - 2 * r) ^ 2) * (w - 1) * (w + (3 - 2 * r))

/-- **The quotient is the twin Frey fibre**: `Σ_w χ(G_r(w)) = χ(−8 + 6r) tf(−1 − r)` for `r² = 2`, by `w = (−8 + 6r) x + 1`. -/
theorem sum_Gr {r : F} (hr : r * r = 2) : ∑ w, qc F (Gr r w) = qc F (-8 + 6 * r) * tf (-1 - r) := by
  have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hF
  have hα : -8 + 6 * r ≠ 0 := by
    intro h
    have h8 : (2 : F) ^ 3 = 0 := by linear_combination (6 * r + 8) * h - 36 * hr
    exact h2 (pow_eq_zero_iff (n := 3) (by norm_num) |>.1 h8)
  rw [← Equiv.sum_comp (Equiv.addRight (1 : F))]
  have hs := Anderson.sum_scale (fun u => qc F (Gr r ((Equiv.addRight (1 : F)) u))) hα
  rw [hs, tf, mul_sum]
  refine sum_congr rfl fun x _ => ?_
  simp only [Equiv.coe_addRight]
  have key : Gr r ((-8 + 6 * r) * x + 1) = (-8 + 6 * r) * ((-8 + 6 * r) ^ 2 * (x * (x - (-1 - r)) * (x + 2))) := by
    unfold Gr
    linear_combination (-640 * x + -640 * x ^ 2 + 992 * r * x + 960 * r * x ^ 2 + -384 * r ^ 2 * x +
      -360 * r ^ 2 * x ^ 2) * hr
  rw [key, map_mul, map_mul, QuarticOctic.qc_sq_one hα, one_mul]

/-- **The inversion `w = W⁻¹`**: `χ(W⁻¹) χ(G_r(W⁻¹)) = χ(G_{−r}(W))` for `W ≠ 0`, `r² = 2`. -/
theorem inv_Gr {r : F} (hr : r * r = 2) {W : F} (hW : W ≠ 0) :
    qc F W⁻¹ * qc F (Gr r W⁻¹) = qc F (Gr (-r) W) := by
  have hr1 : r - 1 ≠ 0 := by
    intro h
    have : r = 1 := sub_eq_zero.1 h
    rw [this] at hr; exact one_ne_zero (by linear_combination -hr)
  have hC : (1 - (3 - 2 * r) ^ 2 * W) * (1 - W) * (1 + (3 - 2 * r) * W) = (3 - 2 * r) ^ 3 * Gr (-r) W := by
    unfold Gr
    linear_combination (364 + -280 * W + -84 * W ^ 2 + -32 * r * W + 32 * r * W ^ 2 + -304 * r ^ 2 +
      240 * r ^ 2 * W + 64 * r ^ 2 * W ^ 2 + 32 * r ^ 3 * W + -32 * r ^ 3 * W ^ 2 + 64 * r ^ 4 + -64 * r ^ 4 * W) * hr
  have hD : (W ^ 2) ^ 2 * (W⁻¹ * Gr r W⁻¹) = (1 - (3 - 2 * r) ^ 2 * W) * (1 - W) * (1 + (3 - 2 * r) * W) := by
    unfold Gr; field_simp; try ring
  have hk : 3 - 2 * r = (r - 1) ^ 2 := by linear_combination -hr
  have e1 := congrArg (fun z => qc F z) hD
  rw [map_mul, QuarticOctic.qc_sq_one (pow_ne_zero 2 hW), one_mul, hC, map_mul (qc F) ((3 - 2 * r) ^ 3), hk,
    ← pow_mul, show (r - 1) ^ (2 * 3) = ((r - 1) ^ 3) ^ 2 by ring, QuarticOctic.qc_sq_one (pow_ne_zero 3 hr1),
    one_mul] at e1
  rw [← map_mul]; exact e1

/-- `Σ_w χ(w) χ(G_r(w)) = Σ_W χ(G_{−r}(W)) − 1`. -/
theorem sum_inv_Gr {r : F} (hr : r * r = 2) :
    ∑ w, qc F w * qc F (Gr r w) = ∑ W, qc F (Gr (-r) W) - 1 := by
  have hr1 : 1 + r ≠ 0 := by
    intro h
    have : r = -1 := by linear_combination h
    rw [this] at hr; exact one_ne_zero (by linear_combination -hr)
  rw [← Equiv.sum_comp (Equiv.inv F)]
  have e : ∀ W : F, qc F ((Equiv.inv F) W) * qc F (Gr r ((Equiv.inv F) W)) =
      qc F (Gr (-r) W) - if W = 0 then qc F (Gr (-r) W) else 0 := by
    intro W
    simp only [Equiv.inv_apply]
    by_cases hW : W = 0
    · subst hW; simp
    · rw [if_neg hW, sub_zero, inv_Gr hF hr hW]
  rw [sum_congr rfl fun W _ => e W, sum_sub_distrib, sum_ite_eq', if_pos (mem_univ _)]
  have h0 : Gr (-r) 0 = ((1 + r) ^ 3) ^ 2 := by
    unfold Gr
    rw [show (3 : F) - 2 * -r = (1 + r) ^ 2 by linear_combination -hr]
    ring
  rw [h0, QuarticOctic.qc_sq_one (pow_ne_zero 3 hr1)]

/-- **The Möbius chart** `x = (c₊ − c₋ z)/(1 − z)`, `c± = −1 ± r`, in which `x ↦ (1 − x)/(1 + x)` is `z ↦ −z`:
`χ(x − x⁵) = χ(c₀) χ(G_r(z²))`, `c₀ = c₋ − c₋⁵`. -/
theorem mobius_point {r : F} (hr : r * r = 2) {z : F} (hz : z ≠ 1) :
    qc F (((-1 + r) - (-1 - r) * z) / (1 - z) - (((-1 + r) - (-1 - r) * z) / (1 - z)) ^ 5) =
      qc F ((-1 - r) - (-1 - r) ^ 5) * qc F (Gr r (z ^ 2)) := by
  have hD : (1 : F) - z ≠ 0 := sub_ne_zero.2 (Ne.symm hz)
  have hB : ((-1 + r) - (-1 - r) * z) * ((1 - z) ^ 4 - ((-1 + r) - (-1 - r) * z) ^ 4) * (1 - z) =
      ((-1 - r) - (-1 - r) ^ 5) * Gr r (z ^ 2) := by
    unfold Gr
    linear_combination (56 * r + -8 * r * z + -32 * r * z ^ 2 + -24 * r * z ^ 4 + 8 * r * z ^ 5 + 22 * r ^ 2 +
      10 * r ^ 2 * z + -12 * r ^ 2 * z ^ 2 + -20 * r ^ 2 * z ^ 3 + -10 * r ^ 2 * z ^ 4 + 10 * r ^ 2 * z ^ 5 +
      -30 * r ^ 3 + -4 * r ^ 3 * z + 20 * r ^ 3 * z ^ 2 + 10 * r ^ 3 * z ^ 4 + 4 * r ^ 3 * z ^ 5 + -30 * r ^ 4 +
      20 * r ^ 4 * z ^ 2 + 10 * r ^ 4 * z ^ 4 + 4 * r ^ 5 + -8 * r ^ 5 * z ^ 2 + 4 * r ^ 5 * z ^ 4 + 8 * r ^ 6 +
      -8 * r ^ 6 * z ^ 2) * hr
  have hx : ((-1 + r) - (-1 - r) * z) / (1 - z) - (((-1 + r) - (-1 - r) * z) / (1 - z)) ^ 5 =
      ((-1 - r) - (-1 - r) ^ 5) * Gr r (z ^ 2) / ((1 - z) ^ 3) ^ 2 := by
    rw [← hB]; field_simp; try ring
  rw [hx, qc_div, QuarticOctic.qc_sq_one (pow_ne_zero 3 hD), mul_one, map_mul]

/-- `Σ_x f(x) = f(c₋) + Σ_{z ≠ 1} f((c₊ − c₋ z)/(1 − z))`. -/
theorem sum_mobius {r : F} (hr : r * r = 2) (f : F → ℂ) :
    ∑ x, f x = f (-1 - r) + ∑ z ∈ univ.erase (1 : F), f (((-1 + r) - (-1 - r) * z) / (1 - z)) := by
  have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hF
  have hr0 : r ≠ 0 := fun h => by rw [h] at hr; exact h2 (by linear_combination -hr)
  have hc : (-1 + r) - (-1 - r) ≠ 0 := by rw [show (-1 + r) - (-1 - r) = 2 * r by ring]; exact mul_ne_zero h2 hr0
  rw [← sum_erase_add _ _ (mem_univ (-1 - r)), add_comm]
  congr 1
  symm
  refine Finset.sum_nbij' (fun z => ((-1 + r) - (-1 - r) * z) / (1 - z))
    (fun x => (x - (-1 + r)) / (x - (-1 - r))) ?_ ?_ ?_ ?_ ?_
  · intro z hz
    have hD : (1 : F) - z ≠ 0 := sub_ne_zero.2 (Ne.symm (ne_of_mem_erase hz))
    refine mem_erase.2 ⟨fun h => ?_, mem_univ _⟩
    rw [div_eq_iff hD] at h
    exact hc (by linear_combination h)
  · intro x hx
    have hxc : x - (-1 - r) ≠ 0 := sub_ne_zero.2 (ne_of_mem_erase hx)
    refine mem_erase.2 ⟨fun h => ?_, mem_univ _⟩
    rw [div_eq_one_iff_eq hxc] at h
    exact hc (by linear_combination -h)
  · intro z hz
    have hD : (1 : F) - z ≠ 0 := sub_ne_zero.2 (Ne.symm (ne_of_mem_erase hz))
    have hden : ((-1 + r) - (-1 - r) * z) / (1 - z) - (-1 - r) ≠ 0 := by
      rw [show ((-1 + r) - (-1 - r) * z) / (1 - z) - (-1 - r) = ((-1 + r) - (-1 - r)) / (1 - z) by
        field_simp; ring]
      exact div_ne_zero hc hD
    rw [div_eq_iff hden]
    field_simp
    ring
  · intro x hx
    have hxc : x - (-1 - r) ≠ 0 := sub_ne_zero.2 (ne_of_mem_erase hx)
    have h1z : 1 - (x - (-1 + r)) / (x - (-1 - r)) ≠ 0 := by
      rw [show 1 - (x - (-1 + r)) / (x - (-1 - r)) = ((-1 + r) - (-1 - r)) / (x - (-1 - r)) by
        field_simp; ring]
      exact div_ne_zero hc hxc
    rw [div_eq_iff h1z]
    field_simp
    ring
  · intro z _; rfl

/-- **Genus 2 to genus 1**: `(Σ_x χ(x − x⁵))² = 4 tf(−1 − r)²` for `r² = 2`. -/
theorem genus2_elliptic {r : F} (hr : r * r = 2) (hm : qc F (-1) = 1) :
    (∑ x, qc F (x - x ^ 5)) ^ 2 = 4 * tf (-1 - r) ^ 2 := by
  have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hF
  have hr' : -r * -r = 2 := by linear_combination hr
  have hα : -8 + 6 * r ≠ 0 := by
    intro h
    have h8 : (2 : F) ^ 3 = 0 := by linear_combination (6 * r + 8) * h - 36 * hr
    exact h2 (pow_eq_zero_iff (n := 3) (by norm_num) |>.1 h8)
  have hc0 : (-1 - r) - (-1 - r) ^ 5 ≠ 0 := by
    intro h
    have h32 : (2 : F) ^ 5 = 0 := by
      linear_combination (40 - 28 * r) * h - (16 + -80 * r + -136 * r ^ 2 + -100 * r ^ 3 + -28 * r ^ 4) * hr
    exact h2 (pow_eq_zero_iff (n := 5) (by norm_num) |>.1 h32)
  have hG1 : Gr r ((1 : F) ^ 2) = 0 := by unfold Gr; ring
  have hS : ∑ x, qc F (x - x ^ 5) = qc F ((-1 - r) - (-1 - r) ^ 5) *
      ((∑ w, qc F (Gr r w)) + (∑ W, qc F (Gr (-r) W) - 1) + 1) := by
    rw [sum_mobius hF hr]
    rw [sum_congr rfl fun z hz => mobius_point hF hr (ne_of_mem_erase hz), ← mul_sum,
      Finset.sum_erase_eq_sub (mem_univ _), hG1, MulChar.map_zero, sub_zero,
      sum_sq_C hF (fun w => qc F (Gr r w))]
    simp_rw [add_mul, one_mul]
    rw [sum_add_distrib, sum_inv_Gr hF hr]
    ring
  rw [hS, sum_Gr hF hr, sum_Gr hF hr', show -1 - -r = -2 - (-1 - r) by ring, tf_symm hm]
  have hαα : qc F (-8 + 6 * r) * qc F (-8 + 6 * -r) = 1 := by
    rw [← map_mul, show (-8 + 6 * r) * (-8 + 6 * -r) = -1 * (r ^ 2 * 2 ^ 2) by linear_combination -32 * hr,
      map_mul, hm, one_mul, map_mul, QuarticOctic.qc_sq_one (fun h => h2 (by rw [h] at hr; linear_combination -hr)),
      QuarticOctic.qc_sq_one h2, one_mul]
  have ha := QuarticOctic.qc_mul_self_apply hα
  have hc := QuarticOctic.qc_mul_self_apply hc0
  have hα' : qc F (-8 + 6 * -r) = qc F (-8 + 6 * r) := by
    linear_combination qc F (-8 + 6 * r) * hαα - qc F (-8 + 6 * -r) * ha
  rw [hα']
  linear_combination (4 * tf (-1 - r) ^ 2 * (qc F (-8 + 6 * r) * qc F (-8 + 6 * r))) * hc +
    4 * tf (-1 - r) ^ 2 * ha

/-- **The fibre `n = −1 − √2`**: `tf(θ)² = 2q + A`, i.e. `a(E_θ)² − 2q = J(C, χ)² + J(Cχ, χ)² = a_q(8.3.d.a)`. -/
theorem tf_theta_sq (C : MulChar F ℂ) (hC4 : C ^ 4 = qc F) {r : F} (hr : r * r = 2) :
    tf (-1 - r) ^ 2 = 2 * Fintype.card F + QuarticOctic.Aoct C := by
  have hm := qc_neg_one _ (QuarticOctic.psiC_sq hF C hC4)
  have h1 := genus2_elliptic hF hr hm
  rw [sum_genus2 hF C hC4] at h1
  have hp := jac_pair hF C hC4
  unfold QuarticOctic.Aoct
  linear_combination (-1 / 4 : ℂ) * h1 + 2 * hp

end Theta

/-! ## The count on the twin Frey family -/

/-- **The χ₄-part on the twin Frey family**: `X + X̄ = (tf(θ)² − 4q) tf(2)`, i.e. `(4q − a(E_θ)²) a(E₂)`. -/
theorem X_twinFrey (hF : ringChar F ≠ 2) (C : MulChar F ℂ) (hC4 : C ^ 4 = qc F) {r : F} (hr : r * r = 2) :
    QuarticOctic.Xoct C + QuarticOctic.Xoct C⁻¹ = (tf (-1 - r) ^ 2 - 4 * Fintype.card F) * tf (2 : F) := by
  have hψ := QuarticOctic.psiC_sq hF C hC4
  rw [tf_two hF _ hψ, tf_theta_sq hF C hC4 hr]
  unfold QuarticOctic.Xoct
  rw [Aoct_inv hF C hC4, QuarticOctic.psiCinv hF C hC4, QuarticOctic.Cinv_sq hF C hC4, QuarticOctic.psiC_inv hF C hC4]
  ring

open Classical in
/-- **The degree-4 twin count on the twin Frey family**: given `DegreeFourCount`, for `q ≡ 1 mod 8` (`C⁴ = χ`, `r² = 2`)
`16 N₂(q, 4) = q[(q + 1)²(q − 3) + 2 − 2 Mall + (tf(−1 − r)² − 4q) tf(2)]`, and for `q ≡ 5 mod 8`
`16 N₂(q, 4) = q[(q + 1)²(q − 3) + 2 − 2 Mall]`. No modular form is named: every error term is a trace of
`y² = x(x − n)(x + 2)`. -/
theorem degreeFour_twinFrey (h : QuarticOctic.DegreeFourCount) :
    (∀ (F : Type) [Field F] [Fintype F] [DecidableEq F], ringChar F ≠ 2 →
      ∀ C : MulChar F ℂ, C ^ 4 = qc F → ∀ r : F, r * r = 2 →
        16 * (((univ.filter fun t : F × F × F × F => IsTwinPairFq (Quartic.quarticPoly t)).card : ℕ) : ℂ) =
          Fintype.card F * (((Fintype.card F : ℂ) + 1) ^ 2 * ((Fintype.card F : ℂ) - 3) + 2 - 2 * Mall (F := F) +
            (tf (-1 - r) ^ 2 - 4 * Fintype.card F) * tf (2 : F))) ∧
    (∀ (F : Type) [Field F] [Fintype F] [DecidableEq F], ringChar F ≠ 2 →
      ∀ ψ : MulChar F ℂ, ψ ^ 2 = qc F → ψ (-1) = -1 →
        16 * (((univ.filter fun t : F × F × F × F => IsTwinPairFq (Quartic.quarticPoly t)).card : ℕ) : ℂ) =
          Fintype.card F * (((Fintype.card F : ℂ) + 1) ^ 2 * ((Fintype.card F : ℂ) - 3) + 2 - 2 * Mall (F := F))) := by
  constructor
  · intro F _ _ _ hF C hC4 r hr
    obtain ⟨ν, hν⟩ := FiniteField.exists_nonsquare hF
    have hψ := QuarticOctic.psiC_sq hF C hC4
    have h2 : IsSquare (2 : F) := ⟨r, hr.symm⟩
    have := h F hF (qc F * (C * C)) hψ ν hν
    rw [U2_moment hF _ hψ hν, QuarticOctic.chi4_part hF C hC4 h2 hν, X_twinFrey hF C hC4 hr] at this
    rw [this]; ring
  · intro F _ _ _ hF ψ hψ hm
    obtain ⟨ν, hν⟩ := FiniteField.exists_nonsquare hF
    have := h F hF ψ hψ ν hν
    rw [U2_moment hF ψ hψ hν, QuarticOctic.chi4_part_five hF ψ hψ hm hν] at this
    rw [this]; ring

end RH.TwinPrime.TwinFrey
