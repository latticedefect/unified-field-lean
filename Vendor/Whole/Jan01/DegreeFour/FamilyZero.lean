import Mathlib
import Vendor.Whole.Jan01.DegreeFour.Basics

/-! # The degree-4 twin count for `q ≡ 1 mod 4`: the sums of the family `s = s' = 0`

With `ν` a non-square of `𝔽_q`, `q ≡ 1 mod 4`, and `B_g = w² − ν(c + 1/(νc))²`, `B_h = w² − ν(c − 1/(νc))²`
(`Bg`, `Bh` of `Basics.lean`), over `c ≠ 0` and all `w`:

* **`sumA₁`**, **`sumA₂`**: `Σ χ(B_g) = Σ χ(B_h) = 1 − q`;
* **`sumA₃`**: `Σ χ(B_g B_h) = J(χ₄, χ₄)² + J(χ̄₄, χ̄₄)² − 1 − q`.

Ported from `Dec30/TwinPrime/QuarticSums.lean` (`sumA₁`, `sumA₂`, `sumA₃`, the case `ν = −1`, `q ≡ 3 mod 4`). For `A₃` the route
is new: `quartic_sum`, the substitution `u = ν t₁ t₂ v` which turns the cubic into `−(α²/(νc²)) v((v + 1)² − D(v − 1)²)`,
`D = ν²c⁴`, the fourth powers `four_pow_psi`, and the four sums `T₁ = T_χ = q + 1`, `T_φ = J(φ, χ) E₀` (`φ = χ₄, χ̄₄`),
`E₀ = Σ_v χ(v(v² − 1)) = J(χ₄, χ) + J(χ̄₄, χ)`, with `J(χ₄, χ) J(χ̄₄, χ) = q` and duplication `J(φ, φ) = φ̄(4) J(φ, χ)`.

Used by name: `quartic_sum`, `jac_quad` (`QuarticSums`, `QuarticChar`); `Octic.sum_two_point`, `Octic.sum_affine`, `Octic.sum_sq_qc`,
`Octic.jacobi_dup`, `Octic.psi_four`, `Octic.qc_ne_one`, `Octic.psi_ne_one`, `Octic.psi_inv_ne_one`, `Octic.qc_mul_psi`,
`Octic.qc_mul_psi_inv`, `Octic.qc_neg_one`, `Octic.qc_inv_eq`; `QuarticOctic.qc_sq_one`, `QuarticOctic.qc_mul_self_apply`,
`QuarticOctic.psi_inv_sq_apply`; from `Basics`: `sum_D0`, `card_erase_zero`, `four_pow_psi`, `chi_neg_one`, `psi_sq_apply`,
`ν_ne_zero`, `χ_ν`, `ν_mul_sq_ne`, `psi_ν_sq`, `four_ne_zero_F`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

open Polynomial Finset

namespace RH.TwinPrime.QuarticNu

open RH.TwinPrime.Quartic (sqPoly ι hι σ σ_ι σ_alg σ_σ alg_inj e e_injective e_surjective card_K σ_e isSquare_alg
  not_isSquare_ν gq gq_eval nmQ Rootless normPairs bump χ_mem jac_mul jac_quad jac_two lin_sum quartic_sum
  tsum_sub_two tsum_add_two tsum_jac T_eq_two_iff PP D1)
open RH.TwinPrime.Octic (qc qc_apply kal L)

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]
variable {ν : F} [hirr : Fact (Irreducible (sqPoly ν))]

local notation "𝕂" => AdjoinRoot (sqPoly ν)
local notation "χ" => quadraticChar F
local notation "χK" => quadraticChar 𝕂

namespace FamilyZero

/-! ## `A₁`, `A₂` -/

theorem t1_ne (hm : χ (-1) = 1) {c : F} (hc : c ≠ 0) : c + 1 / (ν * c) ≠ 0 := by
  intro h
  have hνc : ν * c ≠ 0 := mul_ne_zero (ν_ne_zero (ν := ν)) hc
  have e : ν * c ^ 2 + 1 = (ν * c) * (c + 1 / (ν * c)) := by
    rw [mul_add, mul_one_div_cancel hνc]; ring
  rw [h, mul_zero] at e
  exact (ν_mul_sq_ne (ν := ν) hm c).2 (by linear_combination e)

theorem t2_ne (hm : χ (-1) = 1) {c : F} (hc : c ≠ 0) : c - 1 / (ν * c) ≠ 0 := by
  intro h
  have hνc : ν * c ≠ 0 := mul_ne_zero (ν_ne_zero (ν := ν)) hc
  have e : ν * c ^ 2 - 1 = (ν * c) * (c - 1 / (ν * c)) := by
    rw [mul_sub, mul_one_div_cancel hνc]; ring
  rw [h, mul_zero] at e
  exact (ν_mul_sq_ne (ν := ν) hm c).1 (by linear_combination e)

/-- `Σ_w χ(w² − νt²) = −1` for `t ≠ 0`. -/
theorem sum_w (hF : ringChar F ≠ 2) {t : F} (ht : t ≠ 0) : ∑ w : F, χ (w ^ 2 - ν * t ^ 2) = -1 := by
  have h := jac_quad hF (a := (1 : F)) (b := -(ν * t ^ 2)) one_ne_zero
    (neg_ne_zero.2 (mul_ne_zero (ν_ne_zero (ν := ν)) (pow_ne_zero 2 ht)))
  rw [MulChar.map_one] at h
  rw [← h]; refine sum_congr rfl fun w _ => ?_; congr 1; ring

/-! ## `A₃`: the reduction to `G(ν²c⁴)` -/

/-- `G(D) = Σ_v χ(v((v + 1)² − D(v − 1)²))`. -/
def G (D : F) : ℤ := ∑ v : F, χ (v * ((v + 1) ^ 2 - D * (v - 1) ^ 2))

/-- `G` with values in `ℂ`. -/
def Gc (D : F) : ℂ := ∑ v : F, qc F (v * ((v + 1) ^ 2 - D * (v - 1) ^ 2))

theorem G_cast (D : F) : ((G D : ℤ) : ℂ) = Gc D := by
  rw [G, Int.cast_sum]; rfl

/-- The substitution `u = α v`. -/
theorem lin_change (hm : χ (-1) = 1) {c : F} (hc : c ≠ 0) (A B α : F) (hα : α ≠ 0)
    (hkey : ∀ v : F, α * v * ((α * v - A) * (α * v - B)) =
      (-1) * ν * (α / (ν * c)) ^ 2 * (v * ((v + 1) ^ 2 - ν ^ 2 * c ^ 4 * (v - 1) ^ 2))) :
    ∑ u : F, χ (u * ((u - A) * (u - B))) = -G (ν ^ 2 * c ^ 4) := by
  have hν : ν ≠ 0 := ν_ne_zero (ν := ν)
  have hX : α / (ν * c) ≠ 0 := div_ne_zero hα (mul_ne_zero hν hc)
  have hb : Function.Bijective fun v : F => α * v :=
    ⟨fun x y h => mul_left_cancel₀ hα h, fun y => ⟨y / α, by show α * (y / α) = y; field_simp⟩⟩
  rw [← Fintype.sum_bijective _ hb (fun v => χ (α * v * ((α * v - A) * (α * v - B))))
    (fun u => χ (u * ((u - A) * (u - B)))) (fun _ => rfl), G, ← sum_neg_distrib]
  refine sum_congr rfl fun v _ => ?_
  rw [hkey v, map_mul, map_mul, map_mul, hm, χ_ν, quadraticChar_sq_one' hX]; ring

/-- **For `c ≠ 0`**: `Σ_w χ(B_g B_h) = −1 − G(ν²c⁴)`. -/
theorem per_c (hF : ringChar F ≠ 2) (hm : χ (-1) = 1) {c : F} (hc : c ≠ 0) :
    ∑ w : F, χ (Bg ν (c, w) * Bh ν (c, w)) = -1 - G (ν ^ 2 * c ^ 4) := by
  have hν : ν ≠ 0 := ν_ne_zero (ν := ν)
  have h1 : c + 1 / (ν * c) ≠ 0 := t1_ne hm hc
  have h2 : c - 1 / (ν * c) ≠ 0 := t2_ne hm hc
  have hAB : ν * (c + 1 / (ν * c)) ^ 2 ≠ ν * (c - 1 / (ν * c)) ^ 2 := by
    intro h
    have e : ν * (c + 1 / (ν * c)) ^ 2 - ν * (c - 1 / (ν * c)) ^ 2 = 4 := by field_simp; ring
    rw [h, sub_self] at e
    exact four_ne_zero_F hF e.symm
  have hq := quartic_sum hF (ν * (c + 1 / (ν * c)) ^ 2) (ν * (c - 1 / (ν * c)) ^ 2)
  rw [if_neg hAB] at hq
  rw [show ∑ w : F, χ (Bg ν (c, w) * Bh ν (c, w)) = ∑ x : F,
      χ ((x ^ 2 - ν * (c + 1 / (ν * c)) ^ 2) * (x ^ 2 - ν * (c - 1 / (ν * c)) ^ 2)) from rfl, hq]
  have hα : ν * (c + 1 / (ν * c)) * (c - 1 / (ν * c)) ≠ 0 := mul_ne_zero (mul_ne_zero hν h1) h2
  rw [lin_change hm hc (ν * (c + 1 / (ν * c)) ^ 2) (ν * (c - 1 / (ν * c)) ^ 2)
    (ν * (c + 1 / (ν * c)) * (c - 1 / (ν * c))) hα (fun v => by field_simp; ring)]
  ring

/-! ## `A₃`: the four sums over `D` -/

theorem card_erase_C : ((univ.erase (0 : F)).card : ℂ) = (Fintype.card F : ℂ) - 1 := by
  have := card_erase_zero (F := F); exact_mod_cast this

theorem erase_zero_eq (f : F → ℂ) (h : f 0 = 0) : ∑ D ∈ univ.erase (0 : F), f D = ∑ D, f D := by
  rw [← sum_erase_add _ _ (mem_univ (0 : F)), h, add_zero]

/-- Exchanging the sums: `Σ_D w(D) G(D) = Σ_v χ(v) Σ_D w(D) χ(−(v − 1)² D + (v + 1)²)`. -/
theorem swap_G (s : Finset F) (w : F → ℂ) :
    ∑ D ∈ s, w D * Gc D = ∑ v : F, qc F v * ∑ D ∈ s, w D * qc F (-(v - 1) ^ 2 * D + (v + 1) ^ 2) := by
  simp only [Gc, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun v _ => sum_congr rfl fun D _ => ?_
  rw [map_mul, show (v + 1) ^ 2 - D * (v - 1) ^ 2 = -(v - 1) ^ 2 * D + (v + 1) ^ 2 by ring]; ring

/-- **`T₁ = Σ_{D ≠ 0} G(D) = q + 1`.** -/
theorem T_one (hF : ringChar F ≠ 2) (ψ : MulChar F ℂ) (hψ : ψ ^ 2 = qc F) :
    ∑ D ∈ univ.erase (0 : F), Gc D = (Fintype.card F : ℂ) + 1 := by
  have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hF
  have hne : (1 : F) ≠ -1 := fun h => h2 (by linear_combination h)
  have hs := swap_G (univ.erase (0 : F)) (fun _ => (1 : ℂ))
  simp only [one_mul] at hs
  rw [hs]
  have per : ∀ v : F, qc F v * ∑ D ∈ univ.erase (0 : F), qc F (-(v - 1) ^ 2 * D + (v + 1) ^ 2) =
      (if v = 1 then (Fintype.card F : ℂ) else 0) - qc F v + (if v = -1 then qc F v else 0) := by
    intro v
    by_cases h1 : v = 1
    · subst h1
      have e : ∀ D : F, qc F (-((1 : F) - 1) ^ 2 * D + (1 + 1) ^ 2) = 1 := fun D => by
        rw [show -((1 : F) - 1) ^ 2 * D + (1 + 1) ^ 2 = 2 ^ 2 by ring]; exact QuarticOctic.qc_sq_one h2
      rw [sum_congr rfl fun D _ => e D, sum_const, nsmul_eq_mul, mul_one, card_erase_C, MulChar.map_one,
        if_pos rfl, if_neg hne]; ring
    · have ha : -(v - 1) ^ 2 ≠ 0 := neg_ne_zero.2 (pow_ne_zero 2 (sub_ne_zero.2 h1))
      have hall := Octic.sum_affine (qc F) (Octic.qc_ne_one hF) ha ((v + 1) ^ 2)
      rw [← sum_erase_add _ _ (mem_univ (0 : F)), mul_zero, zero_add] at hall
      have hE : ∑ D ∈ univ.erase (0 : F), qc F (-(v - 1) ^ 2 * D + (v + 1) ^ 2) = -qc F ((v + 1) ^ 2) := by
        linear_combination hall
      rw [hE, if_neg h1]
      by_cases hm1 : v = -1
      · rw [if_pos hm1, hm1, neg_add_cancel, show ((0 : F)) ^ 2 = 0 by ring, MulChar.map_zero]; ring
      · rw [if_neg hm1, QuarticOctic.qc_sq_one (fun h => hm1 (eq_neg_of_add_eq_zero_left h))]; ring
  rw [sum_congr rfl fun v _ => per v, sum_add_distrib, sum_sub_distrib,
    MulChar.sum_eq_zero_of_ne_one (Octic.qc_ne_one hF)]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [Octic.qc_neg_one ψ hψ]; ring

/-- **`T_χ = Σ_{D ≠ 0} χ(D) G(D) = q + 1`.** -/
theorem T_chi (hF : ringChar F ≠ 2) (ψ : MulChar F ℂ) (hψ : ψ ^ 2 = qc F) :
    ∑ D ∈ univ.erase (0 : F), qc F D * Gc D = (Fintype.card F : ℂ) + 1 := by
  have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hF
  have hne : (1 : F) ≠ -1 := fun h => h2 (by linear_combination h)
  have hm1 := Octic.qc_neg_one ψ hψ
  have hJ : jacobiSum (qc F) (qc F) = -1 := by
    have := jacobiSum_nontrivial_inv (Octic.qc_ne_one hF)
    rwa [Octic.qc_inv_eq, hm1] at this
  rw [erase_zero_eq (fun D => qc F D * Gc D) (by simp), swap_G]
  have per : ∀ v : F, qc F v * ∑ D : F, qc F D * qc F (-(v - 1) ^ 2 * D + (v + 1) ^ 2) =
      (if v = -1 then (Fintype.card F : ℂ) else 0) - qc F v + (if v = 1 then qc F v else 0) := by
    intro v
    by_cases h1 : v = 1
    · subst h1
      have e : ∀ D : F, qc F D * qc F (-((1 : F) - 1) ^ 2 * D + (1 + 1) ^ 2) = qc F D := fun D => by
        rw [show -((1 : F) - 1) ^ 2 * D + (1 + 1) ^ 2 = 2 ^ 2 by ring, QuarticOctic.qc_sq_one h2, mul_one]
      rw [sum_congr rfl fun D _ => e D, MulChar.sum_eq_zero_of_ne_one (Octic.qc_ne_one hF), if_neg hne,
        if_pos rfl]; ring
    by_cases hm : v = -1
    · subst hm
      have e : ∀ D : F, qc F D * qc F (-((-1 : F) - 1) ^ 2 * D + (-1 + 1) ^ 2) = qc F (D ^ 2) := fun D => by
        rw [← map_mul, show D * (-((-1 : F) - 1) ^ 2 * D + (-1 + 1) ^ 2) = (-1) * (2 ^ 2 * D ^ 2) by ring,
          map_mul, hm1, one_mul, map_mul, QuarticOctic.qc_sq_one h2, one_mul]
      rw [sum_congr rfl fun D _ => e D, ← sum_erase_add _ _ (mem_univ (0 : F)),
        sum_congr rfl fun D hD => QuarticOctic.qc_sq_one (ne_of_mem_erase hD), sum_const, nsmul_eq_mul, mul_one,
        card_erase_C, if_pos rfl, if_neg hne.symm, hm1, show ((0 : F)) ^ 2 = 0 by ring, MulChar.map_zero]; ring
    · have hv1 : v - 1 ≠ 0 := sub_ne_zero.2 h1
      have hv1' : v + 1 ≠ 0 := fun h => hm (eq_neg_of_add_eq_zero_left h)
      have ha : -(v - 1) ^ 2 ≠ 0 := neg_ne_zero.2 (pow_ne_zero 2 hv1)
      have hb : (v + 1) ^ 2 ≠ 0 := pow_ne_zero 2 hv1'
      rw [Octic.sum_two_point (qc F) (qc F) ha hb, hJ, if_neg hm, if_neg h1, neg_div_neg_eq, ← div_pow,
        QuarticOctic.qc_sq_one (div_ne_zero hv1' hv1), QuarticOctic.qc_sq_one hv1']; ring
  rw [sum_congr rfl fun v _ => per v, sum_add_distrib, sum_sub_distrib,
    MulChar.sum_eq_zero_of_ne_one (Octic.qc_ne_one hF)]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [MulChar.map_one]; ring

variable (F) in
/-- `E₀ = Σ_v χ(v(v² − 1))`. -/
def E0 : ℂ := ∑ v : F, qc F (v * (v ^ 2 - 1))

/-- **`T_φ = Σ_{D ≠ 0} φ(D) G(D) = J(φ, χ) E₀`** for `φ = χ₄` or `χ̄₄`. -/
theorem T_phi (hF : ringChar F ≠ 2) (φ : MulChar F ℂ) (hφ : φ ≠ 1) (hφq : qc F * φ ≠ 1)
    (hsq : ∀ y : F, φ (y ^ 2) = qc F y) :
    ∑ D ∈ univ.erase (0 : F), φ D * Gc D = E0 F * jacobiSum φ (qc F) := by
  have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hF
  rw [erase_zero_eq (fun D => φ D * Gc D) (by simp), swap_G, E0, sum_mul]
  refine sum_congr rfl fun v _ => ?_
  by_cases h1 : v = 1
  · subst h1
    have e : ∀ D : F, φ D * qc F (-((1 : F) - 1) ^ 2 * D + (1 + 1) ^ 2) = φ D := fun D => by
      rw [show -((1 : F) - 1) ^ 2 * D + (1 + 1) ^ 2 = 2 ^ 2 by ring, QuarticOctic.qc_sq_one h2, mul_one]
    rw [sum_congr rfl fun D _ => e D, MulChar.sum_eq_zero_of_ne_one hφ,
      show (1 : F) * (1 ^ 2 - 1) = 0 by ring, MulChar.map_zero]; ring
  by_cases hm : v = -1
  · subst hm
    have e : ∀ D : F, φ D * qc F (-((-1 : F) - 1) ^ 2 * D + (-1 + 1) ^ 2) = qc F (-4) * (qc F * φ) D := fun D => by
      rw [MulChar.mul_apply, show -((-1 : F) - 1) ^ 2 * D + (-1 + 1) ^ 2 = (-4) * D by ring, map_mul]; ring
    rw [sum_congr rfl fun D _ => e D, ← mul_sum, MulChar.sum_eq_zero_of_ne_one hφq,
      show (-1 : F) * ((-1) ^ 2 - 1) = 0 by ring, MulChar.map_zero]; ring
  · have hv1 : v - 1 ≠ 0 := sub_ne_zero.2 h1
    have hv1' : v + 1 ≠ 0 := fun h => hm (eq_neg_of_add_eq_zero_left h)
    have ha : -(v - 1) ^ 2 ≠ 0 := neg_ne_zero.2 (pow_ne_zero 2 hv1)
    have hb : (v + 1) ^ 2 ≠ 0 := pow_ne_zero 2 hv1'
    rw [Octic.sum_two_point φ (qc F) ha hb, neg_div_neg_eq, ← div_pow, hsq, QuarticOctic.qc_sq_one hv1']
    have hq : qc F v * qc F ((v + 1) / (v - 1)) = qc F (v * (v ^ 2 - 1)) := by
      rw [show (v + 1) / (v - 1) = ((v + 1) * (v - 1)) * ((v - 1)⁻¹) ^ 2 by field_simp,
        map_mul (qc F) ((v + 1) * (v - 1)), QuarticOctic.qc_sq_one (inv_ne_zero hv1), mul_one, ← map_mul,
        show v * ((v + 1) * (v - 1)) = v * (v ^ 2 - 1) by ring]
    linear_combination jacobiSum φ (qc F) * hq

/-- **`E₀ = J(χ₄, χ) + J(χ̄₄, χ)`.** -/
theorem E0_eq (hF : ringChar F ≠ 2) (ψ : MulChar F ℂ) (hψ : ψ ^ 2 = qc F) :
    E0 F = jacobiSum ψ (qc F) + jacobiSum ψ⁻¹ (qc F) := by
  have h := Octic.sum_sq_qc hF ψ hψ (fun t => qc F (t - 1))
  rw [E0, jacobiSum, jacobiSum, ← sum_add_distrib,
    show ∑ v : F, qc F (v * (v ^ 2 - 1)) = ∑ σ : F, qc F σ * qc F (σ ^ 2 - 1) from
      sum_congr rfl fun v _ => map_mul _ _ _, h]
  refine sum_congr rfl fun t _ => ?_
  rw [show t - 1 = (-1) * (1 - t) by ring, map_mul, Octic.qc_neg_one ψ hψ, one_mul]; ring

/-- The reindexing `D = ν² u` of the fourth-power sum. -/
theorem reindex (ψ : MulChar F ℂ) (hψ : ψ ^ 2 = qc F) :
    ∑ u ∈ univ.erase (0 : F), (1 + qc F u + ψ u + ψ⁻¹ u) * Gc (ν ^ 2 * u) =
      ∑ D ∈ univ.erase (0 : F), (1 + qc F D - ψ D - ψ⁻¹ D) * Gc D := by
  have hν : ν ≠ 0 := ν_ne_zero (ν := ν)
  have hν2 : ν ^ 2 ≠ 0 := pow_ne_zero 2 hν
  refine sum_nbij' (fun u => ν ^ 2 * u) (fun D => D / ν ^ 2) ?_ ?_ ?_ ?_ ?_
  · intro u hu; exact mem_erase.2 ⟨mul_ne_zero hν2 (ne_of_mem_erase hu), mem_univ _⟩
  · intro D hD; exact mem_erase.2 ⟨div_ne_zero (ne_of_mem_erase hD) hν2, mem_univ _⟩
  · intro u _; field_simp
  · intro D _; field_simp
  · intro u _
    rw [map_mul (qc F), map_mul ψ, map_mul ψ⁻¹, QuarticOctic.qc_sq_one hν, (psi_ν_sq (ν := ν) ψ hψ).1,
      (psi_ν_sq (ν := ν) ψ hψ).2]
    ring

/-- **`Σ_{c ≠ 0} G(ν²c⁴) = 2q + 2 − E₀²`.** -/
theorem sum_G (hF : ringChar F ≠ 2) (ψ : MulChar F ℂ) (hψ : ψ ^ 2 = qc F) :
    ∑ c ∈ univ.erase (0 : F), Gc (ν ^ 2 * c ^ 4) =
      2 * (Fintype.card F : ℂ) + 2 - (jacobiSum ψ (qc F) + jacobiSum ψ⁻¹ (qc F)) ^ 2 := by
  have hsplit : ∀ D : F, (1 + qc F D - ψ D - ψ⁻¹ D) * Gc D =
      ((Gc D + qc F D * Gc D) - ψ D * Gc D) - ψ⁻¹ D * Gc D := fun D => by ring
  have hq1 : qc F * ψ ≠ 1 := by rw [Octic.qc_mul_psi ψ hψ]; exact Octic.psi_inv_ne_one hF ψ hψ
  have hq2 : qc F * ψ⁻¹ ≠ 1 := by rw [Octic.qc_mul_psi_inv ψ hψ]; exact Octic.psi_ne_one hF ψ hψ
  rw [four_pow_psi hF ψ hψ (fun x => Gc (ν ^ 2 * x)), reindex (ν := ν) ψ hψ,
    sum_congr rfl fun D _ => hsplit D, sum_sub_distrib, sum_sub_distrib, sum_add_distrib,
    T_one hF ψ hψ, T_chi hF ψ hψ,
    T_phi hF ψ (Octic.psi_ne_one hF ψ hψ) hq1 (psi_sq_apply ψ hψ),
    T_phi hF ψ⁻¹ (Octic.psi_inv_ne_one hF ψ hψ) hq2 (QuarticOctic.psi_inv_sq_apply ψ hψ), E0_eq hF ψ hψ]
  ring

end FamilyZero

/-- **`A₁ = 1 − q`.** -/
theorem sumA₁ (hF : ringChar F ≠ 2) (hm : χ (-1) = 1) :
    ∑ u ∈ univ.filter (fun u : F × F => u.1 ≠ 0), χ (Bg ν u) = 1 - (Fintype.card F : ℤ) := by
  rw [sum_D0]
  calc ∑ c ∈ univ.erase (0 : F), ∑ w : F, χ (Bg ν (c, w)) = ∑ c ∈ univ.erase (0 : F), (-1 : ℤ) := by
        refine sum_congr rfl fun c hc => ?_
        exact FamilyZero.sum_w (ν := ν) hF (FamilyZero.t1_ne hm (ne_of_mem_erase hc))
    _ = _ := by rw [sum_const, nsmul_eq_mul, card_erase_zero]; ring

/-- **`A₂ = 1 − q`.** -/
theorem sumA₂ (hF : ringChar F ≠ 2) (hm : χ (-1) = 1) :
    ∑ u ∈ univ.filter (fun u : F × F => u.1 ≠ 0), χ (Bh ν u) = 1 - (Fintype.card F : ℤ) := by
  rw [sum_D0]
  calc ∑ c ∈ univ.erase (0 : F), ∑ w : F, χ (Bh ν (c, w)) = ∑ c ∈ univ.erase (0 : F), (-1 : ℤ) := by
        refine sum_congr rfl fun c hc => ?_
        exact FamilyZero.sum_w (ν := ν) hF (FamilyZero.t2_ne hm (ne_of_mem_erase hc))
    _ = _ := by rw [sum_const, nsmul_eq_mul, card_erase_zero]; ring

/-- **`A₃ = J(χ₄, χ₄)² + J(χ̄₄, χ̄₄)² − 1 − q`.** -/
theorem sumA₃ (hF : ringChar F ≠ 2) (ψ : MulChar F ℂ) (hψ : ψ ^ 2 = qc F) :
    ((∑ u ∈ univ.filter (fun u : F × F => u.1 ≠ 0), χ (Bg ν u * Bh ν u) : ℤ) : ℂ) =
      jacobiSum ψ ψ ^ 2 + jacobiSum ψ⁻¹ ψ⁻¹ ^ 2 - 1 - (Fintype.card F : ℂ) := by
  have hm := chi_neg_one ψ hψ
  have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hF
  rw [sum_D0]
  have step : ∀ c ∈ univ.erase (0 : F), ∑ w : F, χ (Bg ν (c, w) * Bh ν (c, w)) =
      -1 - FamilyZero.G (ν ^ 2 * c ^ 4) :=
    fun c hc => FamilyZero.per_c hF hm (ne_of_mem_erase hc)
  rw [sum_congr rfl step]
  have hZ : ((∑ c ∈ univ.erase (0 : F), (-1 - FamilyZero.G (ν ^ 2 * c ^ 4)) : ℤ) : ℂ) =
      -((Fintype.card F : ℂ) - 1) - ∑ c ∈ univ.erase (0 : F), FamilyZero.Gc (ν ^ 2 * c ^ 4) := by
    simp only [Int.cast_sum, Int.cast_sub, Int.cast_neg, Int.cast_one, FamilyZero.G_cast]
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul, FamilyZero.card_erase_C]; ring
  have hψ1 := Octic.psi_ne_one hF ψ hψ
  have hψi1 := Octic.psi_inv_ne_one hF ψ hψ
  have d1 : jacobiSum ψ ψ = qc F 2 * jacobiSum ψ (qc F) := by
    rw [Octic.jacobi_dup hF ψ hψ1, (Octic.psi_four ψ hψ).2]
  have d2 : jacobiSum ψ⁻¹ ψ⁻¹ = qc F 2 * jacobiSum ψ⁻¹ (qc F) := by
    rw [Octic.jacobi_dup hF ψ⁻¹ hψi1, inv_inv, (Octic.psi_four ψ hψ).1]
  have h22 : qc F 2 * qc F 2 = 1 := QuarticOctic.qc_mul_self_apply h2
  have hq : jacobiSum ψ (qc F) * jacobiSum ψ⁻¹ (qc F) = Fintype.card F := by
    have hch : ringChar ℂ ≠ ringChar F := by
      rw [ringChar.eq_zero]; exact (CharP.char_ne_zero_of_finite F (ringChar F)).symm
    have hψχ : ψ * qc F ≠ 1 := by rw [mul_comm, Octic.qc_mul_psi ψ hψ]; exact hψi1
    have := jacobiSum_mul_jacobiSum_inv hch hψ1 (Octic.qc_ne_one hF) hψχ
    rwa [Octic.qc_inv_eq] at this
  rw [hZ, FamilyZero.sum_G (ν := ν) hF ψ hψ, d1, d2]
  linear_combination 2 * hq - (jacobiSum ψ (qc F) ^ 2 + jacobiSum ψ⁻¹ (qc F) ^ 2) * h22

end RH.TwinPrime.QuarticNu

#print axioms RH.TwinPrime.QuarticNu.sumA₁
#print axioms RH.TwinPrime.QuarticNu.sumA₂
#print axioms RH.TwinPrime.QuarticNu.sumA₃
