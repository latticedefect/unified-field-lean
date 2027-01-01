import Mathlib
import Vendor.Whole.Jan01.DegreeFour.Basics

/-! # The product sum, plane minus line: `Σ_{η ≠ 1/2} Σ_{κ ≠ 0} Σ_ξ Φ(ξ + ηι, κ) = 4 − 2q`

`K = 𝔽_q(ι)`, `ι² = ν`, `ν` any non-square; `Φ(ζ, κ) = χ_K((1 − κζ²)(1 − κ(ζ − ι)²))` (`Φc`, in `Basics`).

* **`Plane.line_sum`**: on the line `Im ζ = 1/2`, `ζ − ι = σζ`, so `Φ = χ_K(N(1 − κζ²)) = [1 − κζ² ≠ 0]`, and
  `1 − κζ² = 0` only at `ξ = 0`, `κ = 4/ν`: `Σ_{κ ≠ 0, ξ} Φ(ξ + ι/2, κ) = q(q − 1) − 1`.
* **`Plane.plane_sum`**: `Σ_{κ ≠ 0} Σ_{ζ ∈ K} Φ(ζ, κ) = q² − 3q + 3`. With `m² = κ`, `c = mι`, `c² = κν`, a shift by `c/2`,
  the Legendre form `u(u − a²)(u − b²)`, `a² + b² = 2 + κν/2`, `ab = 1 − κν/4`, and linearization, each `κ ≠ 4/ν` gives
  `−1 + S(t_κ)`, `S(t) = Σ_{v ≠ 0} χ_K(v + v⁻¹ − t)`, `t_κ = (2 + κν/2)/(1 − κν/4)`; `Σ_t S(t) = (q − 1)²` uses
  `#{a² − νb² = 1} = q + 1`.
* **`M3_plane_line`**: the difference, `4 − 2q`.

Ported from `Dec30/TwinPrime/QuarticM3.lean` (`line_sum`, `plane_u`, `plane_lin`, `plane_m4`, `inv_e`, `Ssum`, `sum_t_line`,
`sum_Ssum`, `plane_sum`, `M3_plane_line`, there for `ν = −1`), with `ν` inserted; the reindexing `κ ↦ −κν` carries the
general case to the template's variable.

Used by name: `Basics` (`Φc`, `χK_e`, `χK_norm`, `χK_alg`, `sum_K`, `e_sq`, `e_mul_e`, `alg_mul_e`, `ν_ne_zero`, `χ_ν`,
`norm_ne_zero`, `ringChar_K`); `RH.TwinPrime.Quartic` (`isSquare_alg`, `lin_sum`, `quartic_sum`, `tsum_sub_two`, `tsum_add_two`,
`jac_quad`, `jac_two`); `RH.PlaneJoins` (`binCount`, `nuQ`, `card_sq_eq`, `sum_char_affine`).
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

namespace Plane

/-! ## The line `Im ζ = 1/2` -/

/-- **The line `Im ζ = 1/2`**: `Σ_{κ ≠ 0} Σ_ξ Φ(ξ + ι/2, κ) = q(q − 1) − 1`. -/
theorem line_sum (hF : ringChar F ≠ 2) : ∑ κ ∈ univ.erase (0 : F), ∑ ξ : F, Φc (e (ξ, 1 / 2) : 𝕂) κ =
    (Fintype.card F : ℤ) * (Fintype.card F - 1) - 1 := by
  have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hF
  have hν : ν ≠ 0 := ν_ne_zero (ν := ν)
  have hh : (2 : F) * (1 / 2) = 1 := mul_one_div_cancel h2
  have hval : ∀ κ ξ : F, κ ≠ 0 → Φc (e (ξ, 1 / 2) : 𝕂) κ = if ξ = 0 ∧ κ = 4 / ν then 0 else 1 := by
    intro κ ξ hκ
    have hx : (1 : 𝕂) - algebraMap F 𝕂 κ * e (ξ, 1 / 2) ^ 2 =
        e (1 - κ * (ξ ^ 2 + ν * (1 / 2) ^ 2), -(κ * (2 * ξ * (1 / 2)))) := by
      rw [e_sq, alg_mul_e, one_eq_e, e_sub_e]; congr 1
      exact Prod.ext rfl (zero_sub _)
    have hσ : (e (ξ, 1 / 2) : 𝕂) - ι = σ (e (ξ, 1 / 2)) := by
      rw [σ_e, ι_eq_e, e_sub_e, sub_zero]
      congr 1
      exact Prod.ext rfl (show (1 : F) / 2 - 1 = -(1 / 2) by linear_combination hh)
    have hσx : (1 : 𝕂) - algebraMap F 𝕂 κ * (e (ξ, 1 / 2) - ι) ^ 2 =
        σ (e (1 - κ * (ξ ^ 2 + ν * (1 / 2) ^ 2), -(κ * (2 * ξ * (1 / 2))))) := by
      rw [hσ, ← hx, map_sub, map_one, map_mul, map_pow, σ_alg]
    rw [Φc, hx, hσx]
    split_ifs with h
    · obtain ⟨rfl, rfl⟩ := h
      have hk : 4 / ν * ν = 4 := div_mul_cancel₀ 4 hν
      rw [show (e (1 - 4 / ν * ((0 : F) ^ 2 + ν * (1 / 2) ^ 2), -(4 / ν * (2 * 0 * (1 / 2)))) : 𝕂) = 0 by
          rw [e_eq_zero_iff]; constructor
          · linear_combination (-(1 / 2 : F) ^ 2) * hk - (1 + 2 * (1 / 2 : F)) * hh
          · ring,
        zero_mul, MulChar.map_zero]
    · apply χK_norm hF
      rw [Ne, e_eq_zero_iff]
      rintro ⟨h1, h0⟩
      have hκξ : κ * ξ = 0 := by linear_combination (-1 : F) * h0 - κ * ξ * hh
      have hξ : ξ = 0 := (mul_eq_zero.1 hκξ).resolve_left hκ
      apply h; refine ⟨hξ, ?_⟩
      rw [hξ] at h1
      rw [eq_div_iff hν]
      linear_combination (-4 : F) * h1 - κ * ν * (1 + 2 * (1 / 2 : F)) * hh
  rw [sum_congr rfl fun κ hκ => sum_congr rfl fun ξ _ => hval κ ξ (ne_of_mem_erase hκ)]
  have hk0 : (4 / ν : F) ≠ 0 := div_ne_zero (four_ne_zero_F hF) hν
  have e1 : ∀ κ ξ : F, (if ξ = 0 ∧ κ = 4 / ν then (0 : ℤ) else 1) = 1 - (if ξ = 0 ∧ κ = 4 / ν then 1 else 0) := by
    intro κ ξ; split_ifs <;> ring
  simp only [e1, sum_sub_distrib]
  have hin : ∀ κ : F, ∑ ξ : F, (if ξ = 0 ∧ κ = 4 / ν then (1 : ℤ) else 0) = if κ = 4 / ν then 1 else 0 := by
    intro κ; by_cases hk : κ = 4 / ν <;> simp [hk]
  simp only [hin]
  rw [sum_ite_eq' (univ.erase (0 : F)) (4 / ν), if_pos (mem_erase.2 ⟨hk0, mem_univ _⟩)]
  simp only [sum_const, card_univ, nsmul_eq_mul, mul_one]
  rw [card_erase_zero]
  ring

/-! ## The plane -/

theorem ι_ne_zero : (ι : 𝕂) ≠ 0 := by
  intro h
  have := hι (ν := ν)
  rw [h, zero_pow two_ne_zero] at this
  exact ν_ne_zero (ν := ν) (alg_inj (ν := ν) (by rw [← this, map_zero]))

/-- (7a) `Σ_ζ Φ(ζ, κ) = −1 + Σ_u χ_K(u(u² − (2 − x/2)u + (1 + x/4)²))`, `x = −κν`. -/
theorem plane_u (hF : ringChar F ≠ 2) {κ : F} (hκ : κ ≠ 0) :
    ∑ z : 𝕂, Φc z κ = -1 + ∑ u : 𝕂, χK (u * (u ^ 2 + algebraMap F 𝕂 (-(2 - (-(κ * ν)) / 2)) * u +
      algebraMap F 𝕂 (1 + (-(κ * ν)) / 4) ^ 2)) := by
  have h2 := two_ne_zero_K (ν := ν) hF
  obtain ⟨m, hm⟩ := isSquare_alg (ν := ν) hF κ
  have hm0 : m ≠ 0 := by
    rintro rfl; apply hκ; apply alg_inj (ν := ν); rw [hm, map_zero]; ring
  set c : 𝕂 := m * ι with hc
  have hc0 : c ≠ 0 := mul_ne_zero hm0 (ι_ne_zero (ν := ν))
  have hc2 : c ^ 2 = algebraMap F 𝕂 (κ * ν) := by rw [hc, mul_pow, hι, map_mul, hm]; ring
  have hb : Function.Bijective fun z : 𝕂 => m * z :=
    ⟨fun x y h => mul_left_cancel₀ hm0 h, fun y => ⟨y / m, by field_simp⟩⟩
  have step1 : ∑ z : 𝕂, Φc z κ = ∑ y : 𝕂, χK ((1 - y ^ 2) * (1 - (y - c) ^ 2)) := by
    rw [← Fintype.sum_bijective _ hb (fun z => χK ((1 - (m * z) ^ 2) * (1 - (m * z - c) ^ 2)))
      (fun y => χK ((1 - y ^ 2) * (1 - (y - c) ^ 2))) (fun _ => rfl)]
    refine sum_congr rfl fun z _ => ?_
    simp only [Φc]; congr 1; rw [hm, hc]; ring
  have step2 : ∑ y : 𝕂, χK ((1 - y ^ 2) * (1 - (y - c) ^ 2)) =
      ∑ x : 𝕂, χK ((x ^ 2 - (1 - c / 2) ^ 2) * (x ^ 2 - (1 + c / 2) ^ 2)) := by
    rw [← Fintype.sum_equiv (Equiv.addRight (c / 2)) (fun x => χK ((x ^ 2 - (1 - c / 2) ^ 2) * (x ^ 2 - (1 + c / 2) ^ 2)))
      (fun y => χK ((1 - y ^ 2) * (1 - (y - c) ^ 2))) (fun x => ?_)]
    simp only [Equiv.coe_addRight]
    have : x + c / 2 - c = x - c / 2 := by field_simp; ring
    rw [this]; congr 1; ring
  have hab : (1 - c / 2) ^ 2 ≠ (1 + c / 2) ^ 2 := by
    intro h
    have : (2 * 2 * 2 : 𝕂) * c = 0 := by field_simp at h; linear_combination -h
    exact hc0 ((mul_eq_zero.1 this).resolve_left (mul_ne_zero (mul_ne_zero h2 h2) h2))
  rw [step1, step2, quartic_sum (ringChar_K (ν := ν) hF), if_neg hab]
  congr 1
  refine sum_congr rfl fun u _ => ?_
  congr 1
  have h4K : (4 : 𝕂) ≠ 0 := by rw [show (4 : 𝕂) = 2 * 2 by norm_num]; exact mul_ne_zero h2 h2
  have hsum : (1 - c / 2) ^ 2 + (1 + c / 2) ^ 2 = algebraMap F 𝕂 (2 - (-(κ * ν)) / 2) := by
    rw [map_sub, map_div₀, map_ofNat, map_neg]
    have e : (1 - c / 2) ^ 2 + (1 + c / 2) ^ 2 = 2 + c ^ 2 / 2 := by field_simp; ring
    rw [e, hc2]; ring
  have hprod : (1 - c / 2) * (1 + c / 2) = algebraMap F 𝕂 (1 + (-(κ * ν)) / 4) := by
    rw [map_add, map_div₀, map_one, map_ofNat, map_neg]
    have e : (1 - c / 2) * (1 + c / 2) = 1 - c ^ 2 / 4 := by field_simp; ring
    rw [e, hc2]; ring
  rw [map_neg, ← hsum, ← hprod]; ring

/-- (7b) `1 + x/4 ≠ 0`: the Legendre sum is `Σ_{v ≠ 0} χ_K(v + v⁻¹ − t_x)`. -/
theorem plane_lin (hF : ringChar F ≠ 2) {x : F} (hx4 : 1 + x / 4 ≠ 0) :
    ∑ u : 𝕂, χK (u * (u ^ 2 + algebraMap F 𝕂 (-(2 - x / 2)) * u + algebraMap F 𝕂 (1 + x / 4) ^ 2)) =
      ∑ v ∈ (univ : Finset 𝕂).erase 0, χK (v + v⁻¹ + algebraMap F 𝕂 (-((2 - x / 2) / (1 + x / 4)))) := by
  rw [lin_sum ((map_ne_zero_iff _ (alg_inj (ν := ν))).2 hx4), χK_alg hF hx4, one_mul]
  refine sum_congr rfl fun v _ => ?_
  rw [← map_div₀, neg_div]

/-- (7c) `x = −4`: the Legendre sum is `−1`. -/
theorem plane_m4 (hF : ringChar F ≠ 2) :
    ∑ u : 𝕂, χK (u * (u ^ 2 + algebraMap F 𝕂 (-(2 - (-4 : F) / 2)) * u + algebraMap F 𝕂 (1 + (-4 : F) / 4) ^ 2)) =
      -1 := by
  have h4 := four_ne_zero_F hF
  have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hF
  have hK := ringChar_K (ν := ν) hF
  have e0 : (1 : F) + (-4 : F) / 4 = 0 := by field_simp; ring
  have e1 : -(2 - (-4 : F) / 2) = -4 := by field_simp; ring
  rw [e0, e1, map_zero]
  have e : ∀ u : 𝕂, χK (u * (u ^ 2 + algebraMap F 𝕂 (-4) * u + 0 ^ 2)) =
      if u = 0 then 0 else χK (u + algebraMap F 𝕂 (-4)) := by
    intro u; split_ifs with hu
    · simp [hu]
    · rw [show u * (u ^ 2 + algebraMap F 𝕂 (-4) * u + 0 ^ 2) = u ^ 2 * (u + algebraMap F 𝕂 (-4)) by ring,
        map_mul, quadraticChar_sq_one' hu, one_mul]
  rw [sum_congr rfl fun u _ => e u]
  have hall := RH.PlaneJoins.sum_char_affine hK (one_ne_zero (α := 𝕂)) (algebraMap F 𝕂 (-4))
  simp only [one_mul] at hall
  rw [← sum_erase_add _ _ (mem_univ (0 : 𝕂)), zero_add, χK_alg hF (neg_ne_zero.2 h4)] at hall
  rw [← sum_erase_add _ _ (mem_univ (0 : 𝕂)), if_pos rfl, add_zero,
    sum_congr rfl fun u hu => if_neg (ne_of_mem_erase hu)]
  linarith

/-! ## The sum over `t` -/

/-- `(a + bι)⁻¹ = (a − bι)/(a² − νb²)`. -/
theorem inv_e {a b : F} (h : (a, b) ≠ (0, 0)) :
    (e (a, b) : 𝕂)⁻¹ = e (a / (a ^ 2 - ν * b ^ 2), -b / (a ^ 2 - ν * b ^ 2)) := by
  have hN := norm_ne_zero (ν := ν) h
  apply inv_eq_of_mul_eq_one_right
  rw [e_mul_e, one_eq_e]; congr 1
  refine Prod.ext ?_ ?_
  · show a * (a / (a ^ 2 - ν * b ^ 2)) + ν * b * (-b / (a ^ 2 - ν * b ^ 2)) = 1
    rw [show a * (a / (a ^ 2 - ν * b ^ 2)) + ν * b * (-b / (a ^ 2 - ν * b ^ 2)) =
      (a ^ 2 - ν * b ^ 2) / (a ^ 2 - ν * b ^ 2) by ring, div_self hN]
  · show a * (-b / (a ^ 2 - ν * b ^ 2)) + b * (a / (a ^ 2 - ν * b ^ 2)) = 0
    ring

variable (ν) in
/-- `S(t) = Σ_{v ≠ 0} χ_K(v + v⁻¹ − t)`. -/
def Ssum (t : F) : ℤ := ∑ v ∈ (univ : Finset 𝕂).erase 0, χK (v + v⁻¹ + algebraMap F 𝕂 (-t))

/-- `Σ_w χ(w² − νr²) = q − 1` or `−1`. -/
theorem sum_w (hF : ringChar F ≠ 2) (r : F) :
    ∑ w : F, χ (w ^ 2 - ν * r ^ 2) = if r = 0 then (Fintype.card F : ℤ) - 1 else -1 := by
  split_ifs with hr
  · subst hr
    have := jac_two hF (0 : F) 0
    rw [if_pos rfl] at this
    rw [← this]; refine sum_congr rfl fun w _ => ?_; congr 1; ring
  · have hb : -(ν * r ^ 2) ≠ 0 := neg_ne_zero.2 (mul_ne_zero (ν_ne_zero (ν := ν)) (pow_ne_zero 2 hr))
    have := jac_quad hF (a := 1) (b := -(ν * r ^ 2)) one_ne_zero hb
    rw [MulChar.map_one] at this
    rw [← this]; refine sum_congr rfl fun w _ => ?_; congr 1; ring

theorem sum_t_line (hF : ringChar F ≠ 2) (p r : F) : ∑ t : F, χK (e (p, r) + algebraMap F 𝕂 (-t)) =
    if r = 0 then (Fintype.card F : ℤ) - 1 else -1 := by
  have e1 : ∀ t : F, χK (e (p, r) + algebraMap F 𝕂 (-t)) = χ ((p - t) ^ 2 - ν * r ^ 2) := by
    intro t
    rw [alg_eq_e, e_add_e, add_zero, ← sub_eq_add_neg, χK_e hF]
  rw [sum_congr rfl fun t _ => e1 t, ← sum_w (ν := ν) hF r]
  exact Fintype.sum_equiv (Equiv.subLeft p) _ _ (fun t => by simp)

/-- **`Σ_t S(t) = (q − 1)²`.** -/
theorem sum_Ssum (hF : ringChar F ≠ 2) : ∑ t : F, Ssum ν t = ((Fintype.card F : ℤ) - 1) ^ 2 := by
  simp only [Ssum]
  rw [sum_comm]
  have hval : ∀ a b : F, (a, b) ≠ (0, 0) → ∑ t : F, χK (e (a, b) + (e (a, b))⁻¹ + algebraMap F 𝕂 (-t)) =
      (Fintype.card F : ℤ) * (if b = 0 ∨ a ^ 2 - ν * b ^ 2 = 1 then 1 else 0) - 1 := by
    intro a b hab
    have hN := norm_ne_zero (ν := ν) hab
    rw [inv_e hab, e_add_e, sum_t_line hF]
    have key : b * ((a ^ 2 - ν * b ^ 2) - 1) = (b + -b / (a ^ 2 - ν * b ^ 2)) * (a ^ 2 - ν * b ^ 2) := by
      rw [add_mul, neg_div, neg_mul, div_mul_cancel₀ b hN]; ring
    have hiff : b + -b / (a ^ 2 - ν * b ^ 2) = 0 ↔ b = 0 ∨ a ^ 2 - ν * b ^ 2 = 1 := by
      constructor
      · intro h
        rw [h, zero_mul] at key
        rcases mul_eq_zero.1 key with h' | h'
        · left; exact h'
        · right; linear_combination h'
      · rintro (h | h)
        · rw [h]; ring
        · rw [h]; ring
    by_cases hc : b = 0 ∨ a ^ 2 - ν * b ^ 2 = 1
    · rw [if_pos (hiff.2 hc), if_pos hc]; ring
    · rw [if_neg (mt hiff.1 hc), if_neg hc]; ring
  have hK : ∑ v ∈ (univ : Finset 𝕂).erase 0, ∑ t : F, χK (v + v⁻¹ + algebraMap F 𝕂 (-t)) =
      ∑ a : F, ∑ b : F, (if (a, b) = (0, 0) then 0 else
        (Fintype.card F : ℤ) * (if b = 0 ∨ a ^ 2 - ν * b ^ 2 = 1 then 1 else 0) - 1) := by
    calc ∑ v ∈ (univ : Finset 𝕂).erase 0, ∑ t : F, χK (v + v⁻¹ + algebraMap F 𝕂 (-t))
        = ∑ z : 𝕂, (if z = 0 then 0 else ∑ t : F, χK (z + z⁻¹ + algebraMap F 𝕂 (-t))) := by
          rw [← sum_erase_add _ _ (mem_univ (0 : 𝕂)), if_pos rfl, add_zero]
          exact sum_congr rfl fun v hv => (if_neg (ne_of_mem_erase hv)).symm
      _ = ∑ a : F, ∑ b : F, (if (e (a, b) : 𝕂) = 0 then 0 else
            ∑ t : F, χK (e (a, b) + (e (a, b))⁻¹ + algebraMap F 𝕂 (-t))) := sum_K _
      _ = _ := by
          refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
          by_cases hab : (a, b) = (0, 0)
          · rw [if_pos hab, if_pos (by rw [e_eq_zero_iff]; simpa using hab)]
          · rw [if_neg hab, if_neg (by rw [e_eq_zero_iff]; simpa using hab), hval a b hab]
  rw [hK]
  have hsplit : ∀ a b : F, (if (a, b) = (0, 0) then (0 : ℤ) else
      (Fintype.card F : ℤ) * (if b = 0 ∨ a ^ 2 - ν * b ^ 2 = 1 then 1 else 0) - 1) =
      (Fintype.card F : ℤ) * ((if b = 0 then 1 else 0) + (if a ^ 2 - ν * b ^ 2 = 1 then 1 else 0) -
        (if a ^ 2 = 1 ∧ b = 0 then 1 else 0)) - 1 - (if (a, b) = (0, 0) then (Fintype.card F : ℤ) - 1 else 0) := by
    intro a b
    by_cases hab : (a, b) = (0, 0)
    · simp only [Prod.mk.injEq] at hab; obtain ⟨rfl, rfl⟩ := hab; simp
    · rw [if_neg hab, if_neg hab, sub_zero]
      by_cases hb : b = 0
      · subst hb; by_cases ha : a ^ 2 = 1 <;> simp [ha]
      · simp [hb]
  simp only [hsplit, sum_sub_distrib, sum_add_distrib, ← mul_sum]
  have c1 : ∑ a : F, ∑ b : F, (if b = 0 then (1 : ℤ) else 0) = Fintype.card F := by simp
  have c2 : ∑ a : F, ∑ b : F, (if a ^ 2 - ν * b ^ 2 = 1 then (1 : ℤ) else 0) = Fintype.card F + 1 := by
    have := RH.PlaneJoins.binCount hF (one_ne_zero (α := F)) (neg_ne_zero.2 (ν_ne_zero (ν := ν))) 1
    simp only [one_mul, neg_mul, ← sub_eq_add_neg, neg_neg] at this
    rw [this, RH.PlaneJoins.nuQ, if_neg one_ne_zero, χ_ν]; ring
  have c3 : ∑ a : F, ∑ b : F, (if a ^ 2 = 1 ∧ b = 0 then (1 : ℤ) else 0) = 2 := by
    have h := RH.PlaneJoins.card_sq_eq hF (one_ne_zero (α := F)) 1
    simp only [one_mul, mul_one, MulChar.map_one] at h
    have h' : ∑ a : F, (if a ^ 2 = 1 then (1 : ℤ) else 0) = 2 := by rw [h]; norm_num
    rw [← h']
    refine sum_congr rfl fun a _ => ?_
    by_cases ha : a ^ 2 = 1 <;> simp [ha]
  have c4 : ∑ a : F, ∑ b : F, (if (a, b) = ((0 : F), (0 : F)) then (Fintype.card F : ℤ) - 1 else 0) =
      Fintype.card F - 1 := by
    rw [← Fintype.sum_prod_type' (fun a b => if (a, b) = ((0 : F), (0 : F)) then (Fintype.card F : ℤ) - 1 else 0)]
    simp
  rw [c1, c2, c3, c4]
  simp [card_univ]; ring

/-! ## The plane, summed -/

/-- **`Σ_{κ ≠ 0} Σ_{ζ ∈ K} Φ(ζ, κ) = q² − 3q + 3`.** -/
theorem plane_sum (hF : ringChar F ≠ 2) : ∑ κ ∈ univ.erase (0 : F), ∑ z : 𝕂, Φc z κ =
    (Fintype.card F : ℤ) ^ 2 - 3 * Fintype.card F + 3 := by
  have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hF
  have h4 := four_ne_zero_F hF
  have hK := ringChar_K (ν := ν) hF
  have hν : ν ≠ 0 := ν_ne_zero (ν := ν)
  rw [sum_congr rfl fun κ hκ => plane_u hF (ne_of_mem_erase hκ), sum_add_distrib, sum_const,
    card_erase_of_mem (mem_univ _), card_univ]
  -- `κ ↦ x = −κν`
  have hx : ∑ κ ∈ univ.erase (0 : F), ∑ u : 𝕂, χK (u * (u ^ 2 + algebraMap F 𝕂 (-(2 - (-(κ * ν)) / 2)) * u +
        algebraMap F 𝕂 (1 + (-(κ * ν)) / 4) ^ 2)) =
      ∑ x ∈ univ.erase (0 : F), ∑ u : 𝕂, χK (u * (u ^ 2 + algebraMap F 𝕂 (-(2 - x / 2)) * u +
        algebraMap F 𝕂 (1 + x / 4) ^ 2)) := by
    apply Finset.sum_nbij' (fun κ => -(κ * ν)) (fun x => -(x / ν))
    · intro κ hκ; simp only [mem_erase, mem_univ, and_true] at hκ ⊢
      exact neg_ne_zero.2 (mul_ne_zero hκ hν)
    · intro x hx; simp only [mem_erase, mem_univ, and_true] at hx ⊢
      exact neg_ne_zero.2 (div_ne_zero hx hν)
    · intro κ _; rw [neg_div, neg_neg, mul_div_cancel_right₀ κ hν]
    · intro x _; rw [neg_mul, neg_neg, div_mul_cancel₀ x hν]
    · intro κ _; rfl
  rw [hx]
  have hm4 : (-4 : F) ∈ univ.erase (0 : F) := mem_erase.2 ⟨neg_ne_zero.2 h4, mem_univ _⟩
  rw [← sum_erase_add _ _ hm4, plane_m4 hF]
  have hlin : ∀ κ ∈ (univ.erase (0 : F)).erase (-4),
      ∑ u : 𝕂, χK (u * (u ^ 2 + algebraMap F 𝕂 (-(2 - κ / 2)) * u + algebraMap F 𝕂 (1 + κ / 4) ^ 2)) =
        Ssum ν ((2 - κ / 2) / (1 + κ / 4)) := by
    intro κ hκ
    have hκ4 : 1 + κ / 4 ≠ 0 := by
      intro h; apply ne_of_mem_erase hκ; field_simp at h; linear_combination h
    rw [plane_lin hF hκ4, Ssum]
  rw [sum_congr rfl hlin]
  have hreidx : ∑ κ ∈ (univ.erase (0 : F)).erase (-4), Ssum ν ((2 - κ / 2) / (1 + κ / 4)) =
      ∑ t ∈ (univ.erase (2 : F)).erase (-2), Ssum ν t := by
    apply Finset.sum_nbij' (fun κ => (2 - κ / 2) / (1 + κ / 4)) (fun t => 4 * (2 - t) / (t + 2))
    · intro κ hκ
      simp only [mem_erase, mem_univ, and_true] at hκ ⊢
      have hκ4 : 1 + κ / 4 ≠ 0 := by intro h; apply hκ.1; field_simp at h; linear_combination h
      refine ⟨fun h => ?_, fun h => ?_⟩
      · rw [div_eq_iff hκ4] at h; field_simp at h
        have h32 : (2 : F) ^ 5 = 0 := by linear_combination h
        exact h2 (pow_eq_zero_iff (by norm_num) |>.1 h32)
      · rw [div_eq_iff hκ4] at h; field_simp at h
        have h8 : (2 : F) ^ 3 * κ = 0 := by linear_combination -h
        exact hκ.2 ((mul_eq_zero.1 h8).resolve_left (pow_ne_zero 3 h2))
    · intro t ht
      simp only [mem_erase, mem_univ, and_true] at ht ⊢
      have ht2 : t + 2 ≠ 0 := fun h => ht.1 (by linear_combination h)
      refine ⟨fun h => ?_, fun h => ?_⟩
      · rw [div_eq_iff ht2] at h; field_simp at h
        have h4' : (2 : F) ^ 2 = 0 := by linear_combination h
        exact h2 (pow_eq_zero_iff (by norm_num) |>.1 h4')
      · rw [div_eq_zero_iff] at h; rcases h with h | h
        · rcases mul_eq_zero.1 h with h' | h'
          · exact h4 h'
          · exact ht.2 (by linear_combination -h')
        · exact ht2 h
    · intro κ hκ
      simp only [mem_erase, mem_univ, and_true] at hκ
      have hκ4 : 1 + κ / 4 ≠ 0 := by intro h; apply hκ.1; field_simp at h; linear_combination h
      have h4k : 4 + κ ≠ 0 := fun h => hκ.1 (by linear_combination h)
      have hden : (2 - κ / 2) / (1 + κ / 4) + 2 ≠ 0 := by
        rw [show (2 - κ / 2) / (1 + κ / 4) + 2 = 16 / (4 + κ) by field_simp; ring]
        refine div_ne_zero (by rw [show (16 : F) = 4 * 4 by norm_num]; exact mul_ne_zero h4 h4) ?_
        intro h; apply hκ.1; linear_combination h
      rw [div_eq_iff hden]; field_simp; ring
    · intro t ht
      simp only [mem_erase, mem_univ, and_true] at ht
      have ht2 : t + 2 ≠ 0 := fun h => ht.1 (by linear_combination h)
      have hd : 1 + 4 * (2 - t) / (t + 2) / 4 ≠ 0 := by
        rw [show 1 + 4 * (2 - t) / (t + 2) / 4 = 4 / (t + 2) by field_simp; ring]
        exact div_ne_zero h4 ht2
      rw [div_eq_iff hd]; field_simp; ring
    · intro κ _; rfl
  rw [hreidx]
  have h2mem : (2 : F) ∈ univ.erase (-2 : F) := mem_erase.2 ⟨fun h => h4 (by linear_combination h), mem_univ _⟩
  have hfull := sum_Ssum (ν := ν) hF
  rw [← sum_erase_add _ _ (mem_univ (-2 : F)), ← sum_erase_add _ _ h2mem] at hfull
  have hS2 : Ssum ν (2 : F) = -1 := by
    rw [Ssum]
    have := tsum_sub_two hK
    rw [← this]; refine sum_congr rfl fun v _ => ?_; rw [map_neg, map_ofNat, ← sub_eq_add_neg]
  have hSm2 : Ssum ν (-2 : F) = -1 := by
    rw [Ssum]
    have := tsum_add_two hK
    rw [show χK (-1) = 1 by
        rw [show (-1 : 𝕂) = algebraMap F 𝕂 (-1) by simp]; exact χK_alg hF (neg_ne_zero.2 one_ne_zero)] at this
    rw [show ∑ v ∈ (univ : Finset 𝕂).erase 0, χK (v + v⁻¹ + algebraMap F 𝕂 (-(-2))) =
      ∑ v ∈ (univ : Finset 𝕂).erase 0, χK (v + v⁻¹ + 2) by
        refine sum_congr rfl fun v _ => ?_; rw [neg_neg, map_ofNat], this]
  have hset : (univ.erase (-2 : F)).erase 2 = (univ.erase (2 : F)).erase (-2) := by
    ext x; simp only [mem_erase, mem_univ, and_true]; tauto
  rw [hset, hS2, hSm2] at hfull
  rw [nsmul_eq_mul, Nat.cast_sub Fintype.card_pos]
  push_cast
  linarith

end Plane

/-- **The product sum, plane minus line**: `Σ_{η ≠ 1/2} Σ_{κ ≠ 0} Σ_ξ Φ(ξ + ηι, κ) = (q² − 3q + 3) − (q(q − 1) − 1) = 4 − 2q`. -/
theorem M3_plane_line (hF : ringChar F ≠ 2) :
    ∑ η ∈ univ.erase (1 / 2 : F), ∑ κ ∈ univ.erase (0 : F), ∑ ξ : F, Φc (e (ξ, η) : 𝕂) κ =
      4 - 2 * (Fintype.card F : ℤ) := by
  have hκ : ∀ κ : F, ∑ η ∈ univ.erase (1 / 2 : F), ∑ ξ : F, Φc (e (ξ, η) : 𝕂) κ =
      ∑ z : 𝕂, Φc z κ - ∑ ξ : F, Φc (e (ξ, 1 / 2) : 𝕂) κ := by
    intro κ
    rw [sum_K (fun z => Φc z κ)]
    have hc : ∑ a : F, ∑ b : F, Φc (e (a, b) : 𝕂) κ = ∑ b : F, ∑ a : F, Φc (e (a, b) : 𝕂) κ := Finset.sum_comm
    rw [hc, ← sum_erase_add _ _ (mem_univ (1 / 2 : F))]; ring
  rw [Finset.sum_comm, sum_congr rfl fun κ _ => hκ κ, sum_sub_distrib, Plane.plane_sum hF, Plane.line_sum hF]
  ring

end RH.TwinPrime.QuarticNu

#print axioms RH.TwinPrime.QuarticNu.M3_plane_line
