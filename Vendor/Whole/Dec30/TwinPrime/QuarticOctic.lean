import Mathlib
import Vendor.Whole.Dec30.TwinPrime.SelbergNodes
import Vendor.Whole.Dec30.TwinPrime.QuarticReduction

/-!
# Degree 4, `q ≡ 1 mod 4`: `S₁₁₁`, `Sel₂ = A`, `Irr₃`, and the χ₄-part `X` of the twin count

Tom, 2026-12-30: "Close degree 4. Prove Sel₂ = A, S₁₁₁, Irr₃ and X in Lean, then state the exact count";
"we should have almost all of this already built".

## Used by name

* `RH.TwinPrime.Octic` (`OcticSums.lean`): the Källén character `L`, the root parametrization `sum_L`, `S111`, `U4c`,
  **`U4c_S`** (`U₄ᶜ = χ₄(ν)(S₁₁₁ − (1 + χ₄(−1)) S₀₁₀ + S₁₀₀)`), **`S010`**, **`S100`**, **`T_eq`**, **`R12_eq`**, `jacobi_dup`.
* `RH.TwinPrime.Selberg` (`SelbergCubic.lean`, `SelbergNodes.lean`): `Sel3`, `Sel2`, **`selberg_cubic`**
  (`Sel₃ = J · Sel₂ + 4 J̄³`), `Sel2_eq` (`Sel₂ = P₂(C) + P₂(Cχ)`), `sum_pairs`, `disc3_mixed`, `disc_sq_of_no_root`, `octicFacts`.
* `RH.TwinPrime.Anderson` (`Anderson.lean`): `P2`, `P3`, **`anderson_P3`** (`P₃ = J · P₂`), **`S2_eq`** (Anderson's `S₂`),
  `gauss_jac3`, `disc3_vieta`, `sum_scale`.

## Here

* **`S111_Sel3`**: `S₁₁₁ = Sel₃(χ̄₄) − (1 + χ₄(−1)) J̄³` for every `q ≡ 1 mod 4`. Write `𝓛 = N − 1` with `N(B, P) = 1 + 𝓛(B, P)`
  the number of `α ≠ 0` with `(α − 1)(B/α − 1) = P` (`sum_N`, from `sum_L` by `α = (1 − r)⁻¹`). The two cross terms are
  `K³` and `χ₄(−1) K³`, `K = Σ χ(x) χ̄₄(x − 1) = χ₄(−1) J̄` (`sum_N_kernel`). In the main term `B = α α' t` turns the two
  conics into `(α − 1)(α't − 1)` and `(α' − 1)(αt − 1)`, whose difference is `(α − α')(1 − t)` (`M_eq`), and the Möbius map
  `(t, α, α') ↦ (x₁, x₁(1 − α⁻¹), x₁(1 − α'⁻¹))`, `x₁ = (1 − t)⁻¹`, carries it onto the cubic Selberg sum (`M_Sel3`).
* **`P2_eq`**, **`Sel2_A`**: `P₂(D) = J(D, χ)²` for `D⁴ = χ`, by Anderson's `S₂` and three Gauss-sum relations; so
  `Sel₂ = A := J(C, χ)² + J(Cχ, χ)²`. With `J(χ₈, χ₈³) = χ₈(−1) J(χ₈, χ)` this is `J(χ₈, χ₈³)² + J(χ₈⁵, χ₈⁷)² = a_q(8.3.d.a)`.
* **`S111_octic`**: `S₁₁₁ = A J + 2 J̄³` (`q ≡ 1 mod 8`).
* **`Irr3_eq`**: `3 Irr₃ = J · Sel₂ − 2 J̄³`, `Irr₃` the sum over the irreducible monic cubics. The weight
  `w(f) = #{roots of f in F}` gives `Σ_f w(f)(1 + χ(disc f)) H(f) = Sel₃` (`sum_root_weight`) and
  `(1 + χ(disc f))(3 − w(f)) = 6·[f has no root]` wherever `disc f ≠ 0` (`weight_pointwise`), so
  `3(P₃(C) + P₃(Cχ)) − Sel₃ = 6 Irr₃`, and `anderson_P3` with `selberg_cubic` finish it.
* **`chi4_part`**: the χ₄-part of the degree-4 twin count at `h = 1`, `U₄ − (R₁ + R₂)`, with
  `U₄ = χ₄(ν)⁻¹ U₄ᶜ(χ₄) + χ̄₄(ν)⁻¹ U₄ᶜ(χ̄₄)`, equals `X + X̄`, `X = 2(q + 1) π̄ − (2 + A) π`, `π = −J(χ₄, χ₄)`, for
  `q ≡ 1 mod 8` (the two octic characters `C`, `C⁻¹` give `X`, `X̄`); **`chi4_part_five`**: it is `0` when `χ₄(−1) = −1`.
* **`DegreeFourCount`** (stated): the exact count for every `q ≡ 1 mod 4`,
  `16 N₂(q, 4) = q[(q + 1)²(q − 3) + 2q + 2 + J(χ₄, χ₄)² + J(χ̄₄, χ̄₄)² + U₂ + U₄ − (R₁ + R₂)]`, `U₂` the explicit χ₂-sum.
  It is the general-`ν` form of the proved `q ≡ 3 mod 4` count (`Quartic.sixteen_card_twin_quartic`, written for `ν = −1`);
  checked against direct counts at `q = 5, 13, 17, 29`. **`degreeFour_exact`**: with it, `chi4_part` gives the closed form.

## What it teaches

The octic part of the twin count is a cubic Selberg integral. The correlation `S₁₁₁` of two Källén conics over one base point
is, after `B = αα't`, a configuration of six points on `ℙ¹` in two triangles, `{0, 1/α, 1/α'}` and `{1, t, ∞}`, and the Möbius
map sending the second triangle to `{0, 1, ∞}` is the Selberg sum with exponents `χ, χ, χ̄₄`. So degree-4 twin primes for
`q ≡ 1 mod 8` are counted by Anderson's evaluation of the finite-field Selberg integral, plus the boundary `J̄³`; the CM form of
`ℚ(√−2)` enters through `Sel₂ = J(C, χ)² + J(Cχ, χ)²`, the square of the Jacobi sum that cuts out `ℚ(ζ₈)`. The twin parity
over `ℤ` sits on the same characters: `RH.FreyChain.twin_parity_nodes` puts `μ(n)μ(n + 2)` on the node signs `−(2/p)` and
`−(−2/p)` of `y² = x(x − n)(x + 2)`, and here the octic part is present exactly when `2` and `−2` are squares (`q ≡ 1 mod 8`).

**Triviality check.** None of the main statements is an identity of the same expression twice: `S111_Sel3` equates a
three-variable correlation of conics with a sum over `ℙ¹`-configurations; `P2_eq` equates a sum over quadratics with a squared
Jacobi sum; `Irr3_eq` evaluates a sum over irreducible cubics; `chi4_part` equates the coordinate sums `U₄ᶜ`, `R₁ + R₂` with
Jacobi sums. All were checked numerically (`q = 13, 17, 29, 41`) before the Lean.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

open Finset

namespace RH.TwinPrime.QuarticOctic

open RH.TwinPrime.Octic

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

/-! ## 1. `S₁₁₁ = Sel₃(χ̄₄) − (1 + χ₄(−1)) J̄³` -/

section S111

variable (hF : ringChar F ≠ 2) (ψ : MulChar F ℂ) (hψ : ψ ^ 2 = qc F)

include hF in
/-- **`1 + 𝓛(B, P)` points**: for `B ≠ 0`, `Σ_P (1 + 𝓛(B, P)) g(P) = Σ_{α ≠ 0} g((α − 1)(B α⁻¹ − 1))`. -/
theorem sum_N {B : F} (hB : B ≠ 0) (g : F → ℂ) :
    ∑ P, (1 + L B P) * g P = ∑ α ∈ univ.erase (0 : F), g ((α - 1) * (B * α⁻¹ - 1)) := by
  have h := sum_L hF B g
  rw [if_neg hB] at h
  have e1 : ∑ P, (1 + L B P) * g P = ∑ P, g P + ∑ P, L B P * g P := by
    rw [← sum_add_distrib]; exact sum_congr rfl fun P _ => by ring
  rw [e1, h, add_sub_cancel]
  refine Finset.sum_nbij' (fun r => (1 - r)⁻¹) (fun α => 1 - α⁻¹) ?_ ?_ ?_ ?_ ?_
  · intro r hr
    simp only [mem_erase, mem_univ, and_true, ne_eq] at hr ⊢
    exact inv_ne_zero (sub_ne_zero.2 (Ne.symm hr))
  · intro α hα
    simp only [mem_erase, mem_univ, and_true, ne_eq] at hα ⊢
    intro h
    exact hα (inv_eq_zero.1 (by linear_combination -h))
  · intro r _
    simp
  · intro α _
    simp
  · intro r hr
    simp only [mem_erase, mem_univ, and_true, ne_eq] at hr
    have h1 : (1 : F) - r ≠ 0 := sub_ne_zero.2 (Ne.symm hr)
    have h2 : r - 1 ≠ 0 := sub_ne_zero.2 hr
    congr 1
    rw [inv_inv]
    field_simp
    ring

include hF hψ in
/-- `Σ_{P'} χ(P') χ̄₄(P' − P) = χ₄(P) K`, `K = Σ_x χ(x) χ̄₄(x − 1)`. -/
theorem sum_kernel (P : F) :
    ∑ P', qc F P' * ψ⁻¹ (P' - P) = ψ P * ∑ x, qc F x * ψ⁻¹ (x - 1) := by
  by_cases hP : P = 0
  · subst hP
    have e : ∀ P' : F, qc F P' * ψ⁻¹ (P' - 0) = ψ P' := fun P' => by
      rw [sub_zero, ← MulChar.mul_apply, qc_mul_psi_inv ψ hψ]
    rw [sum_congr rfl fun P' _ => e P', MulChar.sum_eq_zero_of_ne_one (psi_ne_one hF ψ hψ),
      MulChar.map_zero, zero_mul]
  · have hs := Anderson.sum_scale (fun P' => qc F P' * ψ⁻¹ (P' - P)) hP
    rw [hs, mul_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [show P * x - P = P * (x - 1) by ring, map_mul, map_mul]
    have : qc F P * ψ⁻¹ P = ψ P := by rw [← MulChar.mul_apply, qc_mul_psi_inv ψ hψ]
    linear_combination (qc F x * ψ⁻¹ (x - 1)) * this

include hψ in
/-- For `α ≠ 0`: `Σ_B χ(B) χ̄₄((α − 1)(B α⁻¹ − 1)) = χ(α) χ̄₄(α − 1) K`. -/
theorem inner_alpha {α : F} (hα : α ≠ 0) :
    ∑ B, qc F B * ψ⁻¹ ((α - 1) * (B * α⁻¹ - 1)) =
      qc F α * ψ⁻¹ (α - 1) * ∑ x, qc F x * ψ⁻¹ (x - 1) := by
  have hs := Anderson.sum_scale (fun B => qc F B * ψ⁻¹ ((α - 1) * (B * α⁻¹ - 1))) hα
  rw [hs, mul_sum]
  refine sum_congr rfl fun γ _ => ?_
  rw [show α * γ * α⁻¹ = γ by field_simp, map_mul, map_mul]
  ring

include hF hψ in
/-- **The cross term**: `Σ χ(B) χ(P) χ(P') χ̄₄(P' − P) (1 + 𝓛(B, P)) = K³`. -/
theorem sum_N_kernel :
    ∑ B, ∑ P, ∑ P', qc F B * qc F P * qc F P' * ψ⁻¹ (P' - P) * (1 + L B P) =
      (∑ x, qc F x * ψ⁻¹ (x - 1)) ^ 3 := by
  set K := ∑ x, qc F x * ψ⁻¹ (x - 1) with hK
  have h1 : ∀ B P, ∑ P', qc F B * qc F P * qc F P' * ψ⁻¹ (P' - P) * (1 + L B P) =
      K * (qc F B * ((1 + L B P) * ψ⁻¹ P)) := by
    intro B P
    have hk := sum_kernel hF ψ hψ P
    have hc : qc F P * ψ P = ψ⁻¹ P := by rw [← MulChar.mul_apply, qc_mul_psi ψ hψ]
    calc ∑ P', qc F B * qc F P * qc F P' * ψ⁻¹ (P' - P) * (1 + L B P)
        = qc F B * qc F P * (1 + L B P) * ∑ P', qc F P' * ψ⁻¹ (P' - P) := by
          rw [mul_sum]; exact sum_congr rfl fun P' _ => by ring
      _ = K * (qc F B * ((1 + L B P) * ψ⁻¹ P)) := by
          rw [hk, ← hK]; linear_combination (K * qc F B * (1 + L B P)) * hc
  have h2 : ∀ B, ∑ P, K * (qc F B * ((1 + L B P) * ψ⁻¹ P)) =
      K * ∑ α ∈ univ.erase (0 : F), qc F B * ψ⁻¹ ((α - 1) * (B * α⁻¹ - 1)) := by
    intro B
    rw [← mul_sum, ← mul_sum, ← mul_sum]
    by_cases hB : B = 0
    · subst hB; simp
    · rw [sum_N hF hB]
  simp_rw [h1]
  simp_rw [h2]
  rw [← mul_sum, sum_comm]
  have h3 : ∀ α ∈ univ.erase (0 : F), ∑ B, qc F B * ψ⁻¹ ((α - 1) * (B * α⁻¹ - 1)) =
      qc F α * ψ⁻¹ (α - 1) * K := fun α hα => inner_alpha ψ hψ (ne_of_mem_erase hα)
  rw [sum_congr rfl h3, ← sum_mul]
  have h4 : ∑ α ∈ univ.erase (0 : F), qc F α * ψ⁻¹ (α - 1) = K := by
    rw [hK, sum_erase]; simp
  rw [h4]; ring

include hψ in
theorem psi_inv_neg_one : ψ⁻¹ (-1) = ψ (-1) := by
  have h1 := psi_inv_mul_psi_apply ψ hψ (-1) (neg_ne_zero.2 one_ne_zero)
  have h2 := psi_neg_one_sq ψ
  linear_combination ψ (-1) * h1 - ψ⁻¹ (-1) * h2

include hψ in
/-- `K = χ₄(−1) J(χ̄₄, χ)`. -/
theorem K_eq : ∑ x, qc F x * ψ⁻¹ (x - 1) = ψ (-1) * jacobiSum ψ⁻¹ (qc F) := by
  rw [jacobiSum_comm, jacobiSum, mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [show x - 1 = -1 * (1 - x) by ring, map_mul, psi_inv_neg_one ψ hψ]
  ring

/-- The main term `M = Σ χ(B) χ(P) χ(P') χ̄₄(P' − P) (1 + 𝓛(B, P))(1 + 𝓛(B, P'))`. -/
def Mq : ℂ :=
  ∑ B, ∑ P, ∑ P', qc F B * qc F P * qc F P' * ψ⁻¹ (P' - P) * (1 + L B P) * (1 + L B P')

include hF hψ in
/-- **`S₁₁₁ = M − (1 + χ₄(−1)) J̄³`**. -/
theorem S111_M : S111 ψ = Mq ψ - (1 + ψ (-1)) * jacobiSum ψ⁻¹ (qc F) ^ 3 := by
  have hT1 := sum_N_kernel hF ψ hψ
  -- the second cross term, by `P ↔ P'`
  have hT2 : ∑ B, ∑ P, ∑ P', qc F B * qc F P * qc F P' * ψ⁻¹ (P' - P) * (1 + L B P') =
      ψ (-1) * (∑ x, qc F x * ψ⁻¹ (x - 1)) ^ 3 := by
    rw [← hT1, mul_sum]
    refine sum_congr rfl fun B _ => ?_
    rw [sum_comm, mul_sum]
    refine sum_congr rfl fun P _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun P' _ => ?_
    rw [show P - P' = (-1) * (P' - P) by ring, map_mul, psi_inv_neg_one ψ hψ]
    ring
  -- the constant term
  have hT0 : ∑ B, ∑ P, ∑ P', qc F B * qc F P * qc F P' * ψ⁻¹ (P' - P) = 0 := by
    have e : ∀ B, ∑ P, ∑ P', qc F B * qc F P * qc F P' * ψ⁻¹ (P' - P) =
        qc F B * ∑ P, ∑ P', qc F P * qc F P' * ψ⁻¹ (P' - P) := by
      intro B; rw [mul_sum]; refine sum_congr rfl fun P _ => ?_
      rw [mul_sum]; refine sum_congr rfl fun P' _ => ?_; ring
    rw [sum_congr rfl fun B _ => e B, ← sum_mul, MulChar.sum_eq_zero_of_ne_one (qc_ne_one hF), zero_mul]
  have hsplit : S111 ψ = Mq ψ -
      ∑ B, ∑ P, ∑ P', qc F B * qc F P * qc F P' * ψ⁻¹ (P' - P) * (1 + L B P) -
      ∑ B, ∑ P, ∑ P', qc F B * qc F P * qc F P' * ψ⁻¹ (P' - P) * (1 + L B P') +
      ∑ B, ∑ P, ∑ P', qc F B * qc F P * qc F P' * ψ⁻¹ (P' - P) := by
    unfold S111 Mq
    simp only [← sum_add_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun B _ => sum_congr rfl fun P _ => sum_congr rfl fun P' _ => ?_
    ring
  rw [hsplit, hT1, hT2, hT0, K_eq ψ hψ]
  have hs := psi_neg_one_sq ψ
  linear_combination (-(jacobiSum ψ⁻¹ (qc F) ^ 3) * (ψ (-1) ^ 2 + ψ (-1) + 1)) * hs

/-- The main term in the coordinates `B = α α' t`. -/
def mq (α α' t : F) : ℂ :=
  qc F (α * α' * t) * qc F ((α - 1) * (α' * t - 1)) * qc F ((α' - 1) * (α * t - 1)) *
    ψ⁻¹ ((α - α') * (1 - t))

include hF in
/-- **`M = Σ_{α, α', t} m(α, α', t)`**. -/
theorem M_eq : Mq ψ = ∑ α, ∑ α', ∑ t, mq ψ α α' t := by
  -- the two root parametrizations, for `B ≠ 0`
  have hB : ∀ B : F, B ≠ 0 → ∑ P, ∑ P', qc F B * qc F P * qc F P' * ψ⁻¹ (P' - P) * (1 + L B P) * (1 + L B P') =
      qc F B * ∑ α ∈ univ.erase (0 : F), ∑ α' ∈ univ.erase (0 : F),
        qc F ((α - 1) * (B * α⁻¹ - 1)) * qc F ((α' - 1) * (B * α'⁻¹ - 1)) *
          ψ⁻¹ ((α' - 1) * (B * α'⁻¹ - 1) - (α - 1) * (B * α⁻¹ - 1)) := by
    intro B hB0
    have e1 : ∀ P, ∑ P', qc F B * qc F P * qc F P' * ψ⁻¹ (P' - P) * (1 + L B P) * (1 + L B P') =
        qc F B * ((1 + L B P) * (qc F P * ∑ α' ∈ univ.erase (0 : F),
          qc F ((α' - 1) * (B * α'⁻¹ - 1)) * ψ⁻¹ ((α' - 1) * (B * α'⁻¹ - 1) - P))) := by
      intro P
      have hN := sum_N hF hB0 (fun P' => qc F P' * ψ⁻¹ (P' - P))
      rw [← hN, mul_sum, mul_sum, mul_sum]
      refine sum_congr rfl fun P' _ => ?_
      ring
    have hN := sum_N hF hB0 (fun P => qc F P * ∑ α' ∈ univ.erase (0 : F),
      qc F ((α' - 1) * (B * α'⁻¹ - 1)) * ψ⁻¹ ((α' - 1) * (B * α'⁻¹ - 1) - P))
    rw [sum_congr rfl fun P _ => e1 P, ← mul_sum, hN]
    congr 1
    refine sum_congr rfl fun α _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun α' _ => ?_
    ring
  have h1 : Mq ψ = ∑ B, qc F B * ∑ α ∈ univ.erase (0 : F), ∑ α' ∈ univ.erase (0 : F),
      qc F ((α - 1) * (B * α⁻¹ - 1)) * qc F ((α' - 1) * (B * α'⁻¹ - 1)) *
        ψ⁻¹ ((α' - 1) * (B * α'⁻¹ - 1) - (α - 1) * (B * α⁻¹ - 1)) := by
    unfold Mq
    refine sum_congr rfl fun B _ => ?_
    by_cases hB0 : B = 0
    · subst hB0; simp
    · exact hB B hB0
  -- move `B` inside and scale `B = α α' t`
  have h2 : ∀ α ∈ univ.erase (0 : F), ∀ α' ∈ univ.erase (0 : F),
      ∑ B, qc F B * (qc F ((α - 1) * (B * α⁻¹ - 1)) * qc F ((α' - 1) * (B * α'⁻¹ - 1)) *
        ψ⁻¹ ((α' - 1) * (B * α'⁻¹ - 1) - (α - 1) * (B * α⁻¹ - 1))) = ∑ t, mq ψ α α' t := by
    intro α hα α' hα'
    have ha := ne_of_mem_erase hα
    have ha' := ne_of_mem_erase hα'
    have hs := Anderson.sum_scale (fun B => qc F B * (qc F ((α - 1) * (B * α⁻¹ - 1)) *
      qc F ((α' - 1) * (B * α'⁻¹ - 1)) * ψ⁻¹ ((α' - 1) * (B * α'⁻¹ - 1) - (α - 1) * (B * α⁻¹ - 1))))
      (mul_ne_zero ha ha')
    rw [hs]
    refine sum_congr rfl fun t _ => ?_
    have e1 : α * α' * t * α⁻¹ = α' * t := by field_simp
    have e2 : α * α' * t * α'⁻¹ = α * t := by field_simp
    rw [e1, e2, mq, show (α' - 1) * (α * t - 1) - (α - 1) * (α' * t - 1) = (α - α') * (1 - t) by ring]
    ring
  rw [h1]
  have h3 : ∑ B, qc F B * ∑ α ∈ univ.erase (0 : F), ∑ α' ∈ univ.erase (0 : F),
      qc F ((α - 1) * (B * α⁻¹ - 1)) * qc F ((α' - 1) * (B * α'⁻¹ - 1)) *
        ψ⁻¹ ((α' - 1) * (B * α'⁻¹ - 1) - (α - 1) * (B * α⁻¹ - 1)) =
      ∑ α ∈ univ.erase (0 : F), ∑ α' ∈ univ.erase (0 : F), ∑ B, qc F B *
        (qc F ((α - 1) * (B * α⁻¹ - 1)) * qc F ((α' - 1) * (B * α'⁻¹ - 1)) *
          ψ⁻¹ ((α' - 1) * (B * α'⁻¹ - 1) - (α - 1) * (B * α⁻¹ - 1))) := by
    simp_rw [mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun α _ => sum_comm
  rw [h3, sum_congr rfl fun α hα => sum_congr rfl fun α' hα' => h2 α hα α' hα']
  -- the terms `α = 0`, `α' = 0` vanish
  have z1 : ∀ α, ∑ α' ∈ univ.erase (0 : F), ∑ t, mq ψ α α' t = ∑ α', ∑ t, mq ψ α α' t := by
    intro α
    rw [sum_erase]
    simp [mq]
  have z2 : ∑ α ∈ univ.erase (0 : F), ∑ α', ∑ t, mq ψ α α' t = ∑ α, ∑ α', ∑ t, mq ψ α α' t := by
    rw [sum_erase]
    simp [mq]
  rw [sum_congr rfl fun α _ => z1 α, z2]

theorem qc_sq_one {x : F} (hx : x ≠ 0) : qc F (x ^ 2) = 1 := by
  rw [map_pow, qc_apply, ← Int.cast_pow, quadraticChar_sq_one hx, Int.cast_one]

theorem qc_mul_self_apply {x : F} (hx : x ≠ 0) : qc F x * qc F x = 1 := by
  rw [← sq, ← map_pow, qc_sq_one hx]

include hψ in
theorem psi_inv_sq_apply (y : F) : ψ⁻¹ (y ^ 2) = qc F y := by
  rw [map_pow, sq, ← MulChar.mul_apply, psi_inv_sq ψ hψ]

/-- The Selberg summand `χ(a(1 − a) b(1 − b) c(1 − c)) χ̄₄((a − b)(b − c)(a − c))`. -/
def selF (a b c : F) : ℂ :=
  qc F (a * (1 - a) * (b * (1 - b)) * (c * (1 - c))) * ψ⁻¹ ((a - b) * (b - c) * (a - c))

include hψ in
/-- **The Möbius map, pointwise**: with `x₁ = (1 − t)⁻¹`, the Selberg summand at
`(x₁, x₁(1 − α⁻¹), x₁(1 − α'⁻¹))` is `χ(−1) m(α, α', t)`. -/
theorem selberg_point {t : F} (ht : t ≠ 1) (α α' : F) :
    selF ψ ((1 - t)⁻¹) ((1 - t)⁻¹ * (1 - α⁻¹)) ((1 - t)⁻¹ * (1 - α'⁻¹)) = qc F (-1) * mq ψ α α' t := by
  have hD : (1 : F) - t ≠ 0 := sub_ne_zero.2 (Ne.symm ht)
  by_cases hα : α = 0
  · subst hα; simp [selF, mq]
  by_cases hα' : α' = 0
  · subst hα'; simp [selF, mq]
  by_cases ht0 : t = 0
  · subst ht0; simp [selF, mq]
  unfold selF
  have hP : ((1 - t)⁻¹ * (1 - (1 - t)⁻¹) * ((1 - t)⁻¹ * (1 - α⁻¹) * (1 - (1 - t)⁻¹ * (1 - α⁻¹))) *
      ((1 - t)⁻¹ * (1 - α'⁻¹) * (1 - (1 - t)⁻¹ * (1 - α'⁻¹)))) * (α * α' * (1 - t) ^ 3) ^ 2 =
      -1 * (t * (α - 1) * (α * t - 1) * (α' - 1) * (α' * t - 1)) := by
    field_simp; ring
  have hV : (((1 - t)⁻¹ - (1 - t)⁻¹ * (1 - α⁻¹)) * ((1 - t)⁻¹ * (1 - α⁻¹) - (1 - t)⁻¹ * (1 - α'⁻¹)) *
      ((1 - t)⁻¹ - (1 - t)⁻¹ * (1 - α'⁻¹))) * (α * α' * (1 - t) ^ 2) ^ 2 = (α - α') * (1 - t) := by
    field_simp; ring
  have hw3 : α * α' * (1 - t) ^ 3 ≠ 0 := mul_ne_zero (mul_ne_zero hα hα') (pow_ne_zero 3 hD)
  have cP := congrArg (fun z => qc F z) hP
  rw [map_mul, qc_sq_one hw3, mul_one] at cP
  have cV := congrArg (fun z => ψ⁻¹ z) hV
  rw [map_mul, psi_inv_sq_apply ψ hψ] at cV
  have hq2 : qc F (α * α' * (1 - t) ^ 2) = qc F α * qc F α' := by
    rw [map_mul, map_mul, qc_sq_one hD, mul_one]
  rw [hq2] at cV
  rw [cP]
  set W := ψ⁻¹ (((1 - t)⁻¹ - (1 - t)⁻¹ * (1 - α⁻¹)) * ((1 - t)⁻¹ * (1 - α⁻¹) - (1 - t)⁻¹ * (1 - α'⁻¹)) *
      ((1 - t)⁻¹ - (1 - t)⁻¹ * (1 - α'⁻¹))) with hWdef
  have hαα := qc_mul_self_apply hα
  have hαα' := qc_mul_self_apply hα'
  have hW : W = qc F α * qc F α' * ψ⁻¹ ((α - α') * (1 - t)) := by
    rw [← cV]
    linear_combination (-W * (qc F α' * qc F α')) * hαα - W * hαα'
  have em : qc F (α * α' * t) * qc F ((α - 1) * (α' * t - 1)) * qc F ((α' - 1) * (α * t - 1)) =
      qc F α * qc F α' * qc F (t * (α - 1) * (α * t - 1) * (α' - 1) * (α' * t - 1)) := by
    rw [← map_mul, ← map_mul, ← map_mul, ← map_mul]; congr 1; ring
  unfold mq
  rw [em, map_mul (qc F) (-1), hW]
  ring

include hF hψ in
/-- **`M = Sel₃(χ̄₄)`**: the Möbius map onto the cubic Selberg sum. -/
theorem M_Sel3 : Mq ψ = Selberg.Sel3 ψ⁻¹ := by
  have hneg : qc F (-1) = 1 := qc_neg_one ψ hψ
  -- `x₁ = (1 − t)⁻¹` and `u = 1 − α⁻¹` are bijections of `F`
  let e1 : F ≃ F :=
    { toFun := fun t => (1 - t)⁻¹, invFun := fun a => 1 - a⁻¹,
      left_inv := fun t => by simp, right_inv := fun a => by simp }
  let e2 : F ≃ F :=
    { toFun := fun α => 1 - α⁻¹, invFun := fun u => (1 - u)⁻¹,
      left_inv := fun α => by simp, right_inv := fun u => by simp }
  have hS : Selberg.Sel3 ψ⁻¹ = ∑ a, ∑ b, ∑ c, selF ψ a b c := rfl
  have step1 : ∑ a, ∑ b, ∑ c, selF ψ a b c = ∑ t, ∑ b, ∑ c, selF ψ ((1 - t)⁻¹) b c :=
    (Equiv.sum_comp e1 (fun a => ∑ b, ∑ c, selF ψ a b c)).symm
  have step2 : ∀ t : F, ∑ b, ∑ c, selF ψ ((1 - t)⁻¹) b c = ∑ α, ∑ α', mq ψ α α' t := by
    intro t
    by_cases ht : t = 1
    · subst ht
      simp [selF, mq]
    · have ha : (1 - t)⁻¹ ≠ 0 := inv_ne_zero (sub_ne_zero.2 (Ne.symm ht))
      have hb : ∀ g : F → ℂ, ∑ b, g b = ∑ α, g ((1 - t)⁻¹ * (1 - α⁻¹)) := by
        intro g
        rw [Anderson.sum_scale g ha]
        exact (Equiv.sum_comp e2 (fun u => g ((1 - t)⁻¹ * u))).symm
      rw [hb]
      refine sum_congr rfl fun α _ => ?_
      rw [hb]
      refine sum_congr rfl fun α' _ => ?_
      rw [selberg_point ψ hψ ht α α', hneg, one_mul]
  rw [hS, step1, sum_congr rfl fun t _ => step2 t, M_eq hF ψ]
  symm
  rw [Finset.sum_comm]
  exact sum_congr rfl fun α _ => Finset.sum_comm

include hF hψ in
/-- **`S₁₁₁ = Sel₃(χ̄₄) − (1 + χ₄(−1)) J̄³`**, every `q ≡ 1 mod 4`, `J̄ = J(χ̄₄, χ)`. -/
theorem S111_Sel3 : S111 ψ = Selberg.Sel3 ψ⁻¹ - (1 + ψ (-1)) * jacobiSum ψ⁻¹ (qc F) ^ 3 := by
  rw [S111_M hF ψ hψ, M_Sel3 hF ψ hψ]

include hψ in
/-- `S₁₁₁ = χ₄(−1) S₁₁₁`, by `P ↔ P'`. -/
theorem S111_swap : S111 ψ = ψ (-1) * S111 ψ := by
  unfold S111
  rw [mul_sum]
  refine sum_congr rfl fun B _ => ?_
  conv_lhs => rw [sum_comm]
  rw [mul_sum]
  refine sum_congr rfl fun P _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun P' _ => ?_
  rw [show P - P' = (-1) * (P' - P) by ring, map_mul, psi_inv_neg_one ψ hψ]
  ring

end S111

/-! ## 2. `P₂(D) = J(D, χ)²` and `Sel₂ = A` -/

section Sel2

/-- **`P₂(Cχ) = J(Cχ, χ)²`** for `C⁴ = χ`: Anderson's `S₂` with `α = α' = χ` and three Gauss-sum relations. -/
theorem P2_eq (hF : ringChar F ≠ 2) (C : MulChar F ℂ) (hC4 : C ^ 4 = qc F) :
    Anderson.P2 (C * qc F) = jacobiSum (C * qc F) (qc F) ^ 2 := by
  have hO := Selberg.octicFacts hF C hC4
  have hχ1 : qc F ≠ 1 := qc_ne_one hF
  have hC2 : C ^ 2 ≠ 1 := by rw [sq]; exact hO.hCC
  have e3 := Anderson.S2_eq hF (qc F) (qc F) C hχ1 hχ1 hC2
  have hS2 : Anderson.S2 (qc F) (qc F) (C * qc F) = Anderson.P2 (C * qc F) := rfl
  rw [hS2] at e3
  obtain ⟨ψa, hψ1⟩ : ∃ ψa : AddChar F ℂ, ψa 1 ≠ 1 := AddChar.exists_apply_ne_zero.2 one_ne_zero
  have hψa : ψa ≠ 1 := fun h => hψ1 (by rw [h, AddChar.one_apply])
  have hcard : (Fintype.card F : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have ng : ∀ φ : MulChar F ℂ, φ ≠ 1 → gaussSum φ ψa ≠ 0 := fun φ hφ =>
    gaussSum_ne_zero_of_nontrivial hcard hφ (AddChar.IsPrimitive.of_ne_one hψa)
  have Rχ : Anderson.jac3 (qc F) (qc F) C = gaussSum (qc F) ψa * gaussSum (qc F) ψa := by
    have := Anderson.gauss_jac3 ψa (qc F) (qc F) C (by rw [hO.hχχ, mul_one]; exact hO.hC1)
    rw [hO.hχχ, mul_one] at this
    apply mul_left_cancel₀ (ng C hO.hC1)
    linear_combination -this
  have RCC : gaussSum (C * C) ψa * jacobiSum C C = gaussSum C ψa * gaussSum C ψa :=
    jacobiSum_mul_nontrivial hO.hCC ψa
  have eχC : C * qc F * (C * qc F) = C * C := by
    calc C * qc F * (C * qc F) = qc F * qc F * (C * C) := by ac_rfl
      _ = C * C := by rw [hO.hχχ, one_mul]
  have R55 : gaussSum (C * C) ψa * jacobiSum (C * qc F) (C * qc F) =
      gaussSum (C * qc F) ψa * gaussSum (C * qc F) ψa := by
    have := jacobiSum_mul_nontrivial (χ := C * qc F) (φ := C * qc F) (by rw [eχC]; exact hO.hCC) ψa
    rwa [eχC] at this
  have eCχ : C * qc F * qc F = C := by rw [mul_assoc, hO.hχχ, mul_one]
  have RJ : gaussSum C ψa * jacobiSum (C * qc F) (qc F) = gaussSum (C * qc F) ψa * gaussSum (qc F) ψa := by
    have := jacobiSum_mul_nontrivial (χ := C * qc F) (φ := qc F) (by rw [eCχ]; exact hO.hC1) ψa
    rwa [eCχ] at this
  rw [mul_comm (qc F) C, Rχ] at e3
  have hCm : C (-1) * C (-1) = 1 := by rw [← map_mul]; simp
  have hg : gaussSum C ψa ≠ 0 := ng C hO.hC1
  have key : gaussSum C ψa ^ 2 * C (-1) *
      (Anderson.P2 (C * qc F) - jacobiSum (C * qc F) (qc F) ^ 2) = 0 := by
    linear_combination (-(C (-1)) * Anderson.P2 (C * qc F)) * RCC + gaussSum (C * C) ψa * e3 +
      (C (-1) * gaussSum (qc F) ψa ^ 2) * R55 -
        C (-1) * (gaussSum C ψa * jacobiSum (C * qc F) (qc F) + gaussSum (C * qc F) ψa * gaussSum (qc F) ψa) * RJ
  have hne : gaussSum C ψa ^ 2 * C (-1) ≠ 0 := by
    refine mul_ne_zero (pow_ne_zero 2 hg) fun h => ?_
    rw [h, zero_mul] at hCm; exact zero_ne_one hCm
  exact sub_eq_zero.1 ((mul_eq_zero.1 key).resolve_left hne)

theorem qc_pow_four : (qc F) ^ 4 = 1 := by
  rw [show 4 = 2 * 2 from rfl, pow_mul, qc_sq_eq_one, one_pow]

/-- **`Sel₂ = A`**: `Sel₂(C²) = J(C, χ)² + J(Cχ, χ)²` for `C⁴ = χ`. -/
theorem Sel2_A (hF : ringChar F ≠ 2) (C : MulChar F ℂ) (hC4 : C ^ 4 = qc F) :
    Selberg.Sel2 (C * C) = jacobiSum C (qc F) ^ 2 + jacobiSum (C * qc F) (qc F) ^ 2 := by
  rw [Selberg.Sel2_eq hF C, P2_eq hF C hC4]
  have h4 : (C * qc F) ^ 4 = qc F := by rw [mul_pow, hC4, qc_pow_four, mul_one]
  have := P2_eq hF (C * qc F) h4
  rw [mul_assoc, Selberg.qc_mul_self, mul_one] at this
  rw [this]

end Sel2

/-! ## 3. The octic characters -/

section OcticChar

variable (hF : ringChar F ≠ 2) (C : MulChar F ℂ) (hC4 : C ^ 4 = qc F)
include hF hC4

/-- `χ₄ = χ C²` squares to `χ`. -/
theorem psiC_sq : (qc F * (C * C)) ^ 2 = qc F := by
  have hO := Selberg.octicFacts hF C hC4
  calc (qc F * (C * C)) ^ 2 = qc F * qc F * (C * C * (C * C)) := by rw [sq]; ac_rfl
    _ = qc F := by rw [hO.hχχ, one_mul, hO.hC4']

/-- `χ̄₄ = C²`. -/
theorem psiC_inv : (qc F * (C * C))⁻¹ = C * C := by
  have hO := Selberg.octicFacts hF C hC4
  refine inv_eq_of_mul_eq_one_right ?_
  calc qc F * (C * C) * (C * C) = qc F * (C * C * (C * C)) := by ac_rfl
    _ = 1 := by rw [hO.hC4', hO.hχχ]

theorem C_neg_one_sq : C (-1) * C (-1) = 1 := by rw [← map_mul]; simp

/-- `χ₄(−1) = 1` for `q ≡ 1 mod 8`. -/
theorem psiC_neg_one : (qc F * (C * C)) (-1) = 1 := by
  have h1 : qc F (-1) = 1 := by
    rw [← hC4, MulChar.pow_apply' C (by norm_num : (4 : ℕ) ≠ 0),
      show C (-1) ^ 4 = (C (-1) * C (-1)) * (C (-1) * C (-1)) by ring, C_neg_one_sq hF C hC4, one_mul]
  rw [MulChar.mul_apply, MulChar.mul_apply, h1, C_neg_one_sq hF C hC4, one_mul]

/-- The inverse octic character: `(C⁻¹)⁴ = χ`. -/
theorem Cinv_four : C⁻¹ ^ 4 = qc F := by rw [inv_pow, hC4, qc_inv_eq]

/-- `χ (C⁻¹)² = χ̄₄`. -/
theorem psiCinv : qc F * (C⁻¹ * C⁻¹) = (qc F * (C * C))⁻¹ := by
  rw [mul_inv, qc_inv_eq, mul_inv]

/-- `(C⁻¹)² = χ₄`. -/
theorem Cinv_sq : C⁻¹ * C⁻¹ = qc F * (C * C) := by
  have h := congrArg (fun φ : MulChar F ℂ => φ⁻¹) (psiC_inv hF C hC4)
  simp only [inv_inv, mul_inv] at h
  exact h.symm

end OcticChar

/-! ## 4. `S₁₁₁ = A J + 2 J̄³` -/

/-- **`S₁₁₁ = A J + 2 J̄³`** (`q ≡ 1 mod 8`), `J = J(χ₄, χ)`, `J̄ = J(χ̄₄, χ)`, `χ₄ = χ C²`. -/
theorem S111_octic (hF : ringChar F ≠ 2) (C : MulChar F ℂ) (hC4 : C ^ 4 = qc F) (h2 : IsSquare (2 : F)) :
    S111 (qc F * (C * C)) = jacobiSum (qc F * (C * C)) (qc F) *
        (jacobiSum C (qc F) ^ 2 + jacobiSum (C * qc F) (qc F) ^ 2) +
      2 * jacobiSum (C * C) (qc F) ^ 3 := by
  rw [S111_Sel3 hF _ (psiC_sq hF C hC4), psiC_inv hF C hC4, psiC_neg_one hF C hC4,
    Selberg.selberg_cubic hF C hC4 h2, Sel2_A hF C hC4]
  ring

/-! ## 5. `Irr₃` -/

section Irr

/-- The irreducible-cubic part `Irr₃(D) = Σ_{f monic cubic with no root in F} χ(−f(0) f(1)) D(disc f)`. -/
def Irr3 (D : MulChar F ℂ) : ℂ :=
  ∑ b, ∑ c, ∑ d, (if ∀ x : F, Anderson.cv b c d x ≠ 0 then (1 : ℂ) else 0) *
    (qc F (-d) * qc F (1 + b + c + d) * D (Anderson.disc3 b c d))

/-- The number of roots of `X³ + bX² + cX + d` in `F`. -/
def wroot (b c d : F) : ℂ := ∑ x, if Anderson.cv b c d x = 0 then (1 : ℂ) else 0

/-- **The fibre over a root**: the cubics vanishing at `x` are `(X − x)(X² + sX + t)`. -/
theorem sum_fibre (x : F) (G : F → F → F → ℂ) :
    ∑ b, ∑ c, ∑ d, (if Anderson.cv b c d x = 0 then (1 : ℂ) else 0) * G b c d =
      ∑ s, ∑ t, G (s - x) (t - x * s) (-(x * t)) := by
  have hd : ∀ b c, ∑ d, (if Anderson.cv b c d x = 0 then (1 : ℂ) else 0) * G b c d =
      G b c (-(x ^ 3 + b * x ^ 2 + c * x)) := by
    intro b c
    have e : ∀ d, (if Anderson.cv b c d x = 0 then (1 : ℂ) else 0) * G b c d =
        if d = -(x ^ 3 + b * x ^ 2 + c * x) then G b c d else 0 := by
      intro d
      have : Anderson.cv b c d x = 0 ↔ d = -(x ^ 3 + b * x ^ 2 + c * x) := by
        unfold Anderson.cv; constructor <;> intro h <;> linear_combination h
      by_cases h : d = -(x ^ 3 + b * x ^ 2 + c * x)
      · rw [if_pos (this.2 h), if_pos h, one_mul]
      · rw [if_neg (fun h' => h (this.1 h')), if_neg h, zero_mul]
    rw [sum_congr rfl fun d _ => e d, sum_ite_eq']
    simp
  simp_rw [hd]
  symm
  refine Fintype.sum_equiv (Equiv.subRight x) _ _ fun s => ?_
  simp only [Equiv.subRight_apply]
  refine Fintype.sum_equiv (Equiv.subRight (x * s)) _ _ fun t => ?_
  simp only [Equiv.subRight_apply]
  congr 1; ring

theorem sum_four_comm (f : F → F → F → F → ℂ) :
    ∑ b, ∑ c, ∑ d, ∑ x, f b c d x = ∑ x, ∑ b, ∑ c, ∑ d, f b c d x :=
  calc ∑ b, ∑ c, ∑ d, ∑ x, f b c d x = ∑ b, ∑ c, ∑ x, ∑ d, f b c d x :=
        sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ b, ∑ x, ∑ c, ∑ d, f b c d x := sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ x, ∑ b, ∑ c, ∑ d, f b c d x := Finset.sum_comm

/-- **The root weight against `1 + χ(disc)`**: for `H` vanishing where `disc f = 0`,
`Σ_f w(f)(1 + χ(disc f)) H(f) = Σ_{x, v, u} H((X − x)(X − v)(X − u))`. -/
theorem sum_root_weight (hF : ringChar F ≠ 2) (H : F → F → F → ℂ)
    (hH : ∀ b c d, Anderson.disc3 b c d = 0 → H b c d = 0) :
    ∑ b, ∑ c, ∑ d, wroot b c d * ((1 + qc F (Anderson.disc3 b c d)) * H b c d) =
      ∑ x, ∑ v, ∑ u, H (-(x + v + u)) (x * v + x * u + v * u) (-(x * v * u)) := by
  have h1 : ∑ b, ∑ c, ∑ d, wroot b c d * ((1 + qc F (Anderson.disc3 b c d)) * H b c d) =
      ∑ x, ∑ b, ∑ c, ∑ d, (if Anderson.cv b c d x = 0 then (1 : ℂ) else 0) *
        ((1 + qc F (Anderson.disc3 b c d)) * H b c d) := by
    unfold wroot
    simp_rw [sum_mul]
    exact sum_four_comm _
  rw [h1]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_fibre x]
  -- `χ(disc) = χ(s² − 4t)` wherever `H ≠ 0`
  have h2 : ∀ s t : F, (1 + qc F (Anderson.disc3 (s - x) (t - x * s) (-(x * t)))) *
      H (s - x) (t - x * s) (-(x * t)) =
      (1 + qc F (s ^ 2 - 4 * t)) * H (s - x) (t - x * s) (-(x * t)) := by
    intro s t
    rw [Selberg.disc3_mixed]
    by_cases hq : x ^ 2 + s * x + t = 0
    · rw [hH _ _ _ (by rw [Selberg.disc3_mixed, hq]; ring)]; ring
    · rw [map_mul, qc_sq_one hq, one_mul]
  simp_rw [h2]
  -- the quadratic factor's roots `v, u`: `s = −(v + u)`, `t = v u`
  have h3 := Selberg.sum_pairs hF (fun σ₁ σ₂ => H (-σ₁ - x) (σ₂ - x * -σ₁) (-(x * σ₂)))
  have h4 : ∑ s, ∑ t, (1 + qc F (s ^ 2 - 4 * t)) * H (s - x) (t - x * s) (-(x * t)) =
      ∑ σ₁, ∑ σ₂, (1 + qc F (σ₁ ^ 2 - 4 * σ₂)) * H (-σ₁ - x) (σ₂ - x * -σ₁) (-(x * σ₂)) := by
    rw [← Equiv.sum_comp (Equiv.neg F)]
    refine sum_congr rfl fun σ₁ _ => sum_congr rfl fun σ₂ _ => ?_
    simp only [Equiv.neg_apply, neg_sq]
  rw [h4, ← h3]
  refine sum_congr rfl fun v _ => sum_congr rfl fun u _ => ?_
  congr 1 <;> ring

/-- **The weight, pointwise**: where `disc f ≠ 0`, `(1 + χ(disc f))(3 − w(f)) = 6·[f has no root]`. -/
theorem weight_pointwise (hF : ringChar F ≠ 2) (b c d : F) (hdisc : Anderson.disc3 b c d ≠ 0) :
    (1 + qc F (Anderson.disc3 b c d)) * (3 - wroot b c d) =
      6 * (if ∀ x : F, Anderson.cv b c d x ≠ 0 then (1 : ℂ) else 0) := by
  have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hF
  by_cases hr : ∀ x : F, Anderson.cv b c d x ≠ 0
  · rw [if_pos hr]
    have hw : wroot b c d = 0 := by
      unfold wroot; exact sum_eq_zero fun x _ => if_neg (hr x)
    obtain ⟨δ, hδ, hd⟩ := Selberg.disc_sq_of_no_root b c d (fun a => hr a)
    rw [hw, hd, qc_sq_one hδ]; ring
  · rw [if_neg hr]
    simp only [not_forall, not_not] at hr
    obtain ⟨x₀, hx₀⟩ := hr
    set s := b + x₀ with hs
    set t := c + x₀ * s with ht
    have hb : b = s - x₀ := by rw [hs]; ring
    have hc : c = t - x₀ * s := by rw [ht]; ring
    have hd : d = -(x₀ * t) := by
      rw [ht, hs]; unfold Anderson.cv at hx₀; linear_combination hx₀
    have hD := Selberg.disc3_mixed x₀ s t
    rw [← hb, ← hc, ← hd] at hD
    rw [hD] at hdisc ⊢
    have hq : x₀ ^ 2 + s * x₀ + t ≠ 0 := fun h => hdisc (by rw [h]; ring)
    have hΔ : s ^ 2 - 4 * t ≠ 0 := fun h => hdisc (by rw [h]; ring)
    rw [map_mul, qc_sq_one hq, one_mul]
    by_cases hsq : IsSquare (s ^ 2 - 4 * t)
    · -- the quadratic factor splits: three distinct roots
      obtain ⟨δ, hδ⟩ := hsq
      have hδ0 : δ ≠ 0 := fun h => hΔ (by rw [hδ, h, mul_zero])
      set v := (-s + δ) / 2 with hv
      set u := (-s - δ) / 2 with hu
      have hsum : v + u = -s := by rw [hv, hu]; field_simp; ring
      have hprod : v * u = t := by rw [hv, hu]; field_simp; linear_combination hδ
      have hdiff : v - u = δ := by rw [hv, hu]; field_simp; ring
      have hvu : v ≠ u := fun h => hδ0 (by rw [← hdiff, h, sub_self])
      have hqv : ∀ y, y ^ 2 + s * y + t = (y - v) * (y - u) := by
        intro y
        rw [show (y - v) * (y - u) = y ^ 2 - (v + u) * y + v * u by ring, hsum, hprod]; ring
      have hcv : ∀ y, Anderson.cv b c d y = (y - x₀) * (y - v) * (y - u) := by
        intro y; unfold Anderson.cv; rw [hb, hc, hd, mul_assoc, ← hqv]; ring
      have hxv : x₀ ≠ v := fun h => hq (by rw [hqv, h]; ring)
      have hxu : x₀ ≠ u := fun h => hq (by rw [hqv, h]; ring)
      have hw : wroot b c d = 3 := by
        unfold wroot
        have e : ∀ y : F, (if Anderson.cv b c d y = 0 then (1 : ℂ) else 0) =
            (if y = x₀ then 1 else 0) + (if y = v then 1 else 0) + (if y = u then 1 else 0) := by
          intro y
          rw [hcv]
          by_cases h1 : y = x₀
          · subst h1; simp [hxv, hxu]
          by_cases h2 : y = v
          · subst h2; simp [h1, hvu]
          by_cases h3 : y = u
          · subst h3; simp [h1, h2]
          have : (y - x₀) * (y - v) * (y - u) ≠ 0 :=
            mul_ne_zero (mul_ne_zero (sub_ne_zero.2 h1) (sub_ne_zero.2 h2)) (sub_ne_zero.2 h3)
          simp [this, h1, h2, h3]
        rw [sum_congr rfl fun y _ => e y, sum_add_distrib, sum_add_distrib, sum_ite_eq', sum_ite_eq',
          sum_ite_eq']
        simp only [mem_univ, if_true]; norm_num
      rw [hw]; ring
    · rw [qc_apply, quadraticChar_neg_one_iff_not_isSquare.2 hsq]; push_cast; ring

/-- **`3 Irr₃ = J · Sel₂ − 2 J̄³`** (`q ≡ 1 mod 8`): with `Sel₂ = A`, `Irr₃ = (A J − 2 J̄³)/3`. -/
theorem Irr3_eq (hF : ringChar F ≠ 2) (C : MulChar F ℂ) (hC4 : C ^ 4 = qc F) (h2 : IsSquare (2 : F)) :
    3 * Irr3 C = jacobiSum (qc F * (C * C)) (qc F) * Selberg.Sel2 (C * C) -
      2 * jacobiSum (C * C) (qc F) ^ 3 := by
  have hO := Selberg.octicFacts hF C hC4
  let H : F → F → F → ℂ := fun b c d => qc F (-d) * qc F (1 + b + c + d) * C (Anderson.disc3 b c d)
  have hH : ∀ b c d, Anderson.disc3 b c d = 0 → H b c d = 0 := fun b c d h => by
    simp only [H, h, MulChar.map_zero, mul_zero]
  -- `P₃(C) + P₃(Cχ) = Σ (1 + χ(disc)) H`
  have hP : Anderson.P3 C + Anderson.P3 (C * qc F) =
      ∑ b, ∑ c, ∑ d, (1 + qc F (Anderson.disc3 b c d)) * H b c d := by
    unfold Anderson.P3
    rw [← sum_add_distrib]
    refine sum_congr rfl fun b _ => ?_
    rw [← sum_add_distrib]
    refine sum_congr rfl fun c _ => ?_
    rw [← sum_add_distrib]
    refine sum_congr rfl fun d _ => ?_
    simp only [H, MulChar.mul_apply]
    ring
  -- `Σ w (1 + χ(disc)) H = Sel₃`
  have hW : ∑ b, ∑ c, ∑ d, wroot b c d * ((1 + qc F (Anderson.disc3 b c d)) * H b c d) =
      Selberg.Sel3 (C * C) := by
    rw [sum_root_weight hF H hH]
    unfold Selberg.Sel3
    refine sum_congr rfl fun x _ => sum_congr rfl fun v _ => sum_congr rfl fun u _ => ?_
    simp only [H]
    rw [Anderson.disc3_vieta, show (x - v) * (x - u) * (v - u) = (x - v) * (v - u) * (x - u) by ring,
      map_pow, sq, ← MulChar.mul_apply,
      show -(-(x * v * u)) = x * v * u by ring,
      show 1 + -(x + v + u) + (x * v + x * u + v * u) + -(x * v * u) = (1 - x) * (1 - v) * (1 - u) by ring,
      ← map_mul]
    congr 2; ring
  -- `6 Irr₃ = Σ (1 + χ(disc))(3 − w) H`
  have hI : 6 * Irr3 C =
      ∑ b, ∑ c, ∑ d, (1 + qc F (Anderson.disc3 b c d)) * (3 - wroot b c d) * H b c d := by
    unfold Irr3
    rw [mul_sum]
    refine sum_congr rfl fun b _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun c _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun d _ => ?_
    by_cases hd : Anderson.disc3 b c d = 0
    · rw [hH b c d hd]; simp [hd]
    · rw [weight_pointwise hF b c d hd]; simp only [H]; ring
  have hsplit : ∑ b, ∑ c, ∑ d, (1 + qc F (Anderson.disc3 b c d)) * (3 - wroot b c d) * H b c d =
      3 * ∑ b, ∑ c, ∑ d, (1 + qc F (Anderson.disc3 b c d)) * H b c d -
        ∑ b, ∑ c, ∑ d, wroot b c d * ((1 + qc F (Anderson.disc3 b c d)) * H b c d) := by
    simp only [mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun b _ => sum_congr rfl fun c _ => sum_congr rfl fun d _ => ?_
    ring
  rw [hsplit, ← hP, hW] at hI
  -- Anderson for `C` and `Cχ`, and Selberg
  have hA1 := Anderson.anderson_P3 hF C hC4
  have h4 : (C * qc F) ^ 4 = qc F := by rw [mul_pow, hC4, qc_pow_four, mul_one]
  have hA2 := Anderson.anderson_P3 hF (C * qc F) h4
  have eCC : C * qc F * (C * qc F) = C * C := by
    calc C * qc F * (C * qc F) = qc F * qc F * (C * C) := by ac_rfl
      _ = C * C := by rw [hO.hχχ, one_mul]
  rw [eCC] at hA2
  have hS2 := Selberg.Sel2_eq hF C
  have hS3 := Selberg.selberg_cubic hF C hC4 h2
  rw [hA1, hA2] at hI
  have : 6 * Irr3 C = 2 * (jacobiSum (qc F * (C * C)) (qc F) * Selberg.Sel2 (C * C) -
      2 * jacobiSum (C * C) (qc F) ^ 3) := by
    rw [hI, hS3, hS2]; ring
  linear_combination this / 2

end Irr

/-! ## 6. The χ₄-part of the twin count: `U₄ − (R₁ + R₂) = X + X̄` -/

section X

/-- `R₁ + R₂ = −Σ_μ (χ(μ + ν) + χ(ν − μ)) T(μ)`, `T(μ) = Σ_{a, b} χ(b) 𝓛(μa², μνb²)`. -/
def R12 (ν : F) : ℂ :=
  -∑ μ, (qc F (μ + ν) + qc F (ν - μ)) * ∑ a, ∑ b, qc F b * L (μ * a ^ 2) (μ * ν * b ^ 2)

/-- `U₄ = χ₄(ν)⁻¹ U₄ᶜ(χ₄) + χ̄₄(ν)⁻¹ U₄ᶜ(χ̄₄)`, the χ₄-twisted sum of the count at `h = 1`. -/
def U4 (ψ : MulChar F ℂ) (ν : F) : ℂ := (ψ ν)⁻¹ * U4c ψ ν + (ψ⁻¹ ν)⁻¹ * U4c ψ⁻¹ ν

/-- `A(C) = J(C, χ)² + J(Cχ, χ)² = a_q(8.3.d.a)`. -/
def Aoct (C : MulChar F ℂ) : ℂ := jacobiSum C (qc F) ^ 2 + jacobiSum (C * qc F) (qc F) ^ 2

/-- **`X = 2(q + 1) π̄ − (2 + A) π`**, `π = −J(χ₄, χ₄)`, `π̄ = −J(χ̄₄, χ̄₄)`, `χ₄ = χ C²`, `χ̄₄ = C²`. -/
def Xoct (C : MulChar F ℂ) : ℂ :=
  2 * ((Fintype.card F : ℂ) + 1) * (-jacobiSum (C * C) (C * C)) -
    (2 + Aoct C) * (-jacobiSum (qc F * (C * C)) (qc F * (C * C)))

theorem R12_jac (hF : ringChar F ≠ 2) (ψ : MulChar F ℂ) (hψ : ψ ^ 2 = qc F) {ν : F} (hν : ¬ IsSquare ν) :
    R12 ν = (1 + ψ (-1)) * (jacobiSum ψ (qc F) ^ 3 + jacobiSum ψ⁻¹ (qc F) ^ 3) := by
  rw [← R12_eq hF ψ hψ hν, R12]
  simp_rw [T_eq hF ψ hψ hν]

theorem nu_ne_zero {ν : F} (hν : ¬ IsSquare ν) : ν ≠ 0 := by rintro rfl; exact hν ⟨0, by ring⟩

/-- **One octic character**: `χ₄(ν)⁻¹ U₄ᶜ = J A + 2 J̄³ − 2 J(χ, χ̄₄) J(χ̄₄, χ̄₄) J(χ, χ₄)`. -/
theorem U4c_half (hF : ringChar F ≠ 2) (C : MulChar F ℂ) (hC4 : C ^ 4 = qc F) (h2 : IsSquare (2 : F))
    {ν : F} (hν : ¬ IsSquare ν) :
    ((qc F * (C * C)) ν)⁻¹ * U4c (qc F * (C * C)) ν =
      jacobiSum (qc F * (C * C)) (qc F) * Aoct C + 2 * jacobiSum (C * C) (qc F) ^ 3 -
        2 * (jacobiSum (qc F) (C * C) * jacobiSum (C * C) (C * C) * jacobiSum (qc F) (qc F * (C * C))) := by
  have hψ := psiC_sq hF C hC4
  have hν0 := nu_ne_zero hν
  have hψν : (qc F * (C * C)) ν ≠ 0 := by
    intro h
    have := psi_inv_mul_psi_apply _ hψ ν hν0
    rw [h, mul_zero] at this; exact zero_ne_one this
  rw [U4c_S hF _ hψ hν, S010 hF _ hψ, S100 hF _ hψ, S111_octic hF C hC4 h2, psiC_inv hF C hC4,
    psiC_neg_one hF C hC4, inv_mul_cancel_left₀ hψν, Aoct]
  ring

/-- The assembly: two halves, `R₁ + R₂`, duplication and `J J̄ = q`. -/
theorem chi4_algebra (hF : ringChar F ≠ 2) (ψ : MulChar F ℂ) (hψ : ψ ^ 2 = qc F) (hm : ψ (-1) = 1)
    (hψ4 : ψ 4 = 1) (hψi4 : ψ⁻¹ 4 = 1) {ν : F} (hν : ¬ IsSquare ν) (A A' : ℂ)
    (h1 : (ψ ν)⁻¹ * U4c ψ ν = jacobiSum ψ (qc F) * A + 2 * jacobiSum ψ⁻¹ (qc F) ^ 3 -
      2 * (jacobiSum (qc F) ψ⁻¹ * jacobiSum ψ⁻¹ ψ⁻¹ * jacobiSum (qc F) ψ))
    (h2 : (ψ⁻¹ ν)⁻¹ * U4c ψ⁻¹ ν = jacobiSum ψ⁻¹ (qc F) * A' + 2 * jacobiSum ψ (qc F) ^ 3 -
      2 * (jacobiSum (qc F) ψ * jacobiSum ψ ψ * jacobiSum (qc F) ψ⁻¹)) :
    U4 ψ ν - R12 ν =
      (2 * ((Fintype.card F : ℂ) + 1) * (-jacobiSum ψ⁻¹ ψ⁻¹) - (2 + A) * (-jacobiSum ψ ψ)) +
        (2 * ((Fintype.card F : ℂ) + 1) * (-jacobiSum ψ ψ) - (2 + A') * (-jacobiSum ψ⁻¹ ψ⁻¹)) := by
  have hψ1 := psi_ne_one hF ψ hψ
  have hψi1 := psi_inv_ne_one hF ψ hψ
  have d1 : jacobiSum ψ ψ = jacobiSum ψ (qc F) := by rw [jacobi_dup hF ψ hψ1, hψi4, one_mul]
  have d2 : jacobiSum ψ⁻¹ ψ⁻¹ = jacobiSum ψ⁻¹ (qc F) := by
    rw [jacobi_dup hF ψ⁻¹ hψi1, inv_inv, hψ4, one_mul]
  have hq : jacobiSum ψ (qc F) * jacobiSum ψ⁻¹ (qc F) = Fintype.card F := by
    have hch : ringChar ℂ ≠ ringChar F := by
      rw [ringChar.eq_zero]; exact (CharP.char_ne_zero_of_finite F (ringChar F)).symm
    have hψχ : ψ * qc F ≠ 1 := by rw [mul_comm, qc_mul_psi ψ hψ]; exact hψi1
    have := jacobiSum_mul_jacobiSum_inv hch hψ1 (qc_ne_one hF) hψχ
    rwa [qc_inv_eq] at this
  have hR := R12_jac hF ψ hψ hν
  rw [hm] at hR
  rw [U4, h1, h2, hR, jacobiSum_comm (qc F) ψ⁻¹, jacobiSum_comm (qc F) ψ, d1, d2]
  linear_combination (-2 * (jacobiSum ψ⁻¹ (qc F) + jacobiSum ψ (qc F))) * hq

/-- **The χ₄-part of the degree-4 twin count, `q ≡ 1 mod 8`**: `U₄ − (R₁ + R₂) = X + X̄`, the two octic characters `C` and
`C⁻¹` giving `X` and `X̄`. -/
theorem chi4_part (hF : ringChar F ≠ 2) (C : MulChar F ℂ) (hC4 : C ^ 4 = qc F) (h2 : IsSquare (2 : F))
    {ν : F} (hν : ¬ IsSquare ν) :
    U4 (qc F * (C * C)) ν - R12 ν = Xoct C + Xoct C⁻¹ := by
  have hψ := psiC_sq hF C hC4
  have hinv := psiC_inv hF C hC4
  have hm := psiC_neg_one hF C hC4
  have hC4' := Cinv_four hF C hC4
  have hpsi' := psiCinv hF C hC4
  have hsq' := Cinv_sq hF C hC4
  obtain ⟨r, hr⟩ := h2
  have hr0 : r ≠ 0 := fun h => Ring.two_ne_zero hF (by rw [hr, h, mul_zero])
  have h4 : (4 : F) = r ^ 4 := by rw [show (4 : F) = 2 * 2 by norm_num, hr]; ring
  have hC4r : C r ^ 4 = qc F r := by rw [← MulChar.pow_apply' C (by norm_num : (4 : ℕ) ≠ 0), hC4]
  have hCC4 : (C * C) 4 = 1 := by
    rw [MulChar.mul_apply, h4, map_pow, hC4r, qc_mul_self_apply hr0]
  have hψ4 : (qc F * (C * C)) 4 = 1 := by
    rw [MulChar.mul_apply, hCC4, mul_one, show (4 : F) = 2 ^ 2 by norm_num, qc_sq_one (Ring.two_ne_zero hF)]
  have hψi4 : (qc F * (C * C))⁻¹ 4 = 1 := by rw [hinv, hCC4]
  have h1 : ((qc F * (C * C)) ν)⁻¹ * U4c (qc F * (C * C)) ν =
      jacobiSum (qc F * (C * C)) (qc F) * Aoct C + 2 * jacobiSum (qc F * (C * C))⁻¹ (qc F) ^ 3 -
        2 * (jacobiSum (qc F) (qc F * (C * C))⁻¹ * jacobiSum (qc F * (C * C))⁻¹ (qc F * (C * C))⁻¹ *
          jacobiSum (qc F) (qc F * (C * C))) := by
    rw [hinv]; exact U4c_half hF C hC4 ⟨r, hr⟩ hν
  have h2' : ((qc F * (C * C))⁻¹ ν)⁻¹ * U4c (qc F * (C * C))⁻¹ ν =
      jacobiSum (qc F * (C * C))⁻¹ (qc F) * Aoct C⁻¹ + 2 * jacobiSum (qc F * (C * C)) (qc F) ^ 3 -
        2 * (jacobiSum (qc F) (qc F * (C * C)) * jacobiSum (qc F * (C * C)) (qc F * (C * C)) *
          jacobiSum (qc F) (qc F * (C * C))⁻¹) := by
    rw [← hpsi', ← hsq']; exact U4c_half hF C⁻¹ hC4' ⟨r, hr⟩ hν
  rw [chi4_algebra hF _ hψ hm hψ4 hψi4 hν (Aoct C) (Aoct C⁻¹) h1 h2', Xoct, Xoct, hpsi', hsq', hinv]

/-- **`q ≡ 5 mod 8`: no χ₄-part**: if `χ₄(−1) = −1` then `U₄ᶜ(χ₄) = U₄ᶜ(χ̄₄) = 0` and `R₁ + R₂ = 0`. -/
theorem chi4_part_five (hF : ringChar F ≠ 2) (ψ : MulChar F ℂ) (hψ : ψ ^ 2 = qc F) (hm : ψ (-1) = -1)
    {ν : F} (hν : ¬ IsSquare ν) : U4 ψ ν - R12 ν = 0 := by
  have hψ' : ψ⁻¹ ^ 2 = qc F := by rw [inv_pow, hψ, qc_inv_eq]
  have hm' : ψ⁻¹ (-1) = -1 := by rw [psi_inv_neg_one ψ hψ, hm]
  have z : ∀ φ : MulChar F ℂ, φ ^ 2 = qc F → φ (-1) = -1 → S111 φ = 0 := by
    intro φ hφ hφm
    have := S111_swap φ hφ
    rw [hφm] at this
    linear_combination this / 2
  have u1 : U4c ψ ν = 0 := by
    rw [U4c_S hF ψ hψ hν, z ψ hψ hm, S100 hF ψ hψ, hm]; ring
  have u2 : U4c ψ⁻¹ ν = 0 := by
    rw [U4c_S hF ψ⁻¹ hψ' hν, z ψ⁻¹ hψ' hm', S100 hF ψ⁻¹ hψ', hm']; ring
  rw [U4, u1, u2, R12_jac hF ψ hψ hν, hm]; ring

end X

/-! ## 7. The exact count -/

/-- `U₂ = −Σ_{a, b, κ} χ(κ) χ(1 − 2b) 𝓛(κa², κνb²) 𝓛(κa², κν(b − 1)²)`, the χ₂-part's correlation sum: in `K = 𝔽_q(√ν)`,
`z = a + b√ν`, it is `−Σ_{z, κ} χ(κ) χ(1 − 2 Im z) χ_K((1 − κz²)(1 − κ(z − √ν)²))`. Checked numerically, not in Lean:
`U₂ = −2 Re π² + 2 a_q(8.4.a.a)`, the weight-4 newform `η(2τ)⁴ η(4τ)⁴`. -/
def U2 (ν : F) : ℂ :=
  -∑ a, ∑ b, ∑ κ, qc F κ * qc F (1 - 2 * b) * (L (κ * a ^ 2) (κ * ν * b ^ 2) * L (κ * a ^ 2) (κ * ν * (b - 1) ^ 2))

open Classical in
/-- **The degree-4 twin count for `q ≡ 1 mod 4`** (stated, not proved here):
`16 N₂(q, 4) = q[(q + 1)²(q − 3) + 2q + 2 + J(χ₄, χ₄)² + J(χ̄₄, χ̄₄)² + U₂ + U₄ − (R₁ + R₂)]`.
This is what rerunning `Quartic.sixteen_card_twin_quartic` with `K = 𝔽_q(√ν)` for a general non-square `ν` gives: the
`ν = −1` proof uses `χ(−1) = −1` to cancel the single sums (here `R₁ + R₂`), the `χ₂`- and `χ₄`-parts of the fourth-power
count (`U₂`, `U₄`) and the `A₀` branch (`2 − 2 Re π²`). Checked against direct counts at `q = 5, 13, 17, 29`. -/
def DegreeFourCount : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F], ringChar F ≠ 2 →
    ∀ (ψ : MulChar F ℂ), ψ ^ 2 = qc F → ∀ ν : F, ¬ IsSquare ν →
      16 * (((univ.filter fun t : F × F × F × F => IsTwinPairFq (Quartic.quarticPoly t)).card : ℕ) : ℂ) =
        Fintype.card F * (((Fintype.card F : ℂ) + 1) ^ 2 * ((Fintype.card F : ℂ) - 3) +
          2 * Fintype.card F + 2 + jacobiSum ψ ψ ^ 2 + jacobiSum ψ⁻¹ ψ⁻¹ ^ 2 + U2 ν + (U4 ψ ν - R12 ν))

open Classical in
/-- **The exact count, closed in its χ₄-part**: given `DegreeFourCount`, for `q ≡ 1 mod 8` (an octic `C`, `C⁴ = χ`)
`16 N₂(q, 4) = q[(q + 1)²(q − 3) + 2q + 2 + π² + π̄² + U₂ + X + X̄]`, and for `q ≡ 5 mod 8` the same without `X`. -/
theorem degreeFour_exact (h : DegreeFourCount) :
    (∀ (F : Type) [Field F] [Fintype F] [DecidableEq F], ringChar F ≠ 2 → IsSquare (2 : F) →
      ∀ C : MulChar F ℂ, C ^ 4 = qc F → ∀ ν : F, ¬ IsSquare ν →
        16 * (((univ.filter fun t : F × F × F × F => IsTwinPairFq (Quartic.quarticPoly t)).card : ℕ) : ℂ) =
          Fintype.card F * (((Fintype.card F : ℂ) + 1) ^ 2 * ((Fintype.card F : ℂ) - 3) +
            2 * Fintype.card F + 2 + jacobiSum (qc F * (C * C)) (qc F * (C * C)) ^ 2 +
              jacobiSum (C * C) (C * C) ^ 2 + U2 ν + (Xoct C + Xoct C⁻¹))) ∧
    (∀ (F : Type) [Field F] [Fintype F] [DecidableEq F], ringChar F ≠ 2 →
      ∀ ψ : MulChar F ℂ, ψ ^ 2 = qc F → ψ (-1) = -1 → ∀ ν : F, ¬ IsSquare ν →
        16 * (((univ.filter fun t : F × F × F × F => IsTwinPairFq (Quartic.quarticPoly t)).card : ℕ) : ℂ) =
          Fintype.card F * (((Fintype.card F : ℂ) + 1) ^ 2 * ((Fintype.card F : ℂ) - 3) +
            2 * Fintype.card F + 2 + jacobiSum ψ ψ ^ 2 + jacobiSum ψ⁻¹ ψ⁻¹ ^ 2 + U2 ν)) := by
  constructor
  · intro F _ _ _ hF h2 C hC4 ν hν
    have := h F hF (qc F * (C * C)) (psiC_sq hF C hC4) ν hν
    rw [chi4_part hF C hC4 h2 hν, psiC_inv hF C hC4] at this
    exact this
  · intro F _ _ _ hF ψ hψ hm ν hν
    have := h F hF ψ hψ ν hν
    rw [chi4_part_five hF ψ hψ hm hν, add_zero] at this
    exact this

end RH.TwinPrime.QuarticOctic
