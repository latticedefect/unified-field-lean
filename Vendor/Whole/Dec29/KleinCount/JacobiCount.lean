import Vendor.Whole.Dec29.KleinCount.Count

/-!
# The Klein quartic's count from a character of order 7

Tom, 2026-12-29: "Build A, B, C", "Klein Jacobi side, E mod 7, uniqueness; Deuring for E stays named".

Let `p ≡ 1 (mod 7)` and let `χ` be a character of `𝔽_p^×` of order 7 with complex values. The torus points `[1 : y : z]`, `yz ≠ 0`, of
Klein's quartic map by `(y, z) ↦ x = −y z⁻³` onto the `x ∉ {0, 1}` with `χ(x)⁴ χ(1 − x) = 1`, and every fibre has exactly 7 points.
* `torus_card_eq`: `#torus = 7 · #{x ∉ {0, 1} : χ(x)⁴ χ(1 − x) = 1}`.
* `kleinCount_eq_good`: so `#X(𝔽_p) = 3 + 7 · #{x ∉ {0, 1} : χ(x)⁴ χ(1 − x) = 1}`.

Each fibre is a coset of the kernel `{(b³, b) : b⁷ = 1}` of the determinant-7 torus map (`fiber_card`). A fibre is non-empty because
`χ(a) = 1` makes `a` a 7th power (`exists_pow_seven_eq`, through a generator of `𝔽_p^×`).
-/

set_option autoImplicit false

noncomputable section

namespace RH.KleinCount

open Finset RH.RHCurves

variable {p : ℕ} [hp : Fact p.Prime]

section Char

variable (χ : MulChar (ZMod p) ℂ)

theorem chi_pow_seven (hχ : orderOf χ = 7) {a : ZMod p} (ha : a ≠ 0) : χ a ^ 7 = 1 := by
  rw [← MulChar.pow_apply' χ (by norm_num : (7 : ℕ) ≠ 0), ← hχ, pow_orderOf_eq_one,
    MulChar.one_apply (Ne.isUnit ha)]

theorem chi_ne_zero (hχ : orderOf χ = 7) {a : ZMod p} (ha : a ≠ 0) : χ a ≠ 0 := by
  intro h0
  have := chi_pow_seven χ hχ ha
  rw [h0] at this
  norm_num at this

theorem chi_neg_one (hχ : orderOf χ = 7) : χ (-1) = 1 := by
  have h7 := chi_pow_seven χ hχ (neg_ne_zero.2 (one_ne_zero (α := ZMod p)))
  have h2 : χ (-1) ^ 2 = 1 := by rw [← map_pow, neg_one_sq, map_one]
  calc χ (-1) = χ (-1) * (χ (-1) ^ 2) ^ 3 := by rw [h2]; ring
    _ = χ (-1) ^ 7 := by ring
    _ = 1 := h7

theorem chi_neg (hχ : orderOf χ = 7) (a : ZMod p) : χ (-a) = χ a := by
  rw [show -a = -1 * a by ring, map_mul, chi_neg_one χ hχ, one_mul]

theorem chi_inv {a : ZMod p} (ha : a ≠ 0) : χ a⁻¹ = (χ a)⁻¹ := by
  have : χ a * χ a⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ ha, map_one]
  exact eq_inv_of_mul_eq_one_right this

/-- **`χ(a) = 1` makes `a` a 7th power.** -/
theorem exists_pow_seven_eq (hχ : orderOf χ = 7) {a : ZMod p} (ha : a ≠ 0) (h1 : χ a = 1) :
    ∃ z : ZMod p, z ^ 7 = a := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  have hpow : ∀ u : (ZMod p)ˣ, ∃ m : ℕ, g ^ m = u := fun u =>
    (Submonoid.mem_powers_iff _ _).1 (mem_powers_iff_mem_zpowers.2 (hg u))
  obtain ⟨m, hm⟩ := hpow (Units.mk0 a ha)
  have hgm : χ (g : ZMod p) ^ m = 1 := by
    rw [← map_pow, ← Units.val_pow_eq_pow_val, hm, Units.val_mk0, h1]
  have key : ∀ n : ℕ, χ (g : ZMod p) ^ n = 1 → 7 ∣ n := by
    intro n hn
    rw [← hχ, orderOf_dvd_iff_pow_eq_one]
    refine MulChar.ext fun u => ?_
    obtain ⟨k, hk⟩ := hpow u
    rw [MulChar.pow_apply_coe, MulChar.one_apply_coe, ← hk, Units.val_pow_eq_pow_val, map_pow, ← pow_mul,
      mul_comm, pow_mul, hn, one_pow]
  obtain ⟨q, rfl⟩ := key m hgm
  refine ⟨((g ^ q : (ZMod p)ˣ) : ZMod p), ?_⟩
  rw [← Units.val_pow_eq_pow_val, ← pow_mul, mul_comm, hm, Units.val_mk0]

end Char

/-- A primitive 7th root of unity in `𝔽_p` when `p ≡ 1 (mod 7)`. -/
theorem exists_primitive_seven (h7 : p % 7 = 1) : ∃ ζ : ZMod p, IsPrimitiveRoot ζ 7 := by
  have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  have h2 := hp.out.two_le
  obtain ⟨ζ, hζ⟩ := exists_prime_orderOf_dvd_card 7 (G := (ZMod p)ˣ) (by rw [ZMod.card_units]; omega)
  exact ⟨ζ, IsPrimitiveRoot.coe_units_iff.2 (hζ ▸ IsPrimitiveRoot.orderOf ζ)⟩

theorem card_seventh_roots (h7 : p % 7 = 1) : (Polynomial.nthRootsFinset 7 (1 : ZMod p)).card = 7 := by
  obtain ⟨ζ, hζ⟩ := exists_primitive_seven (p := p) h7
  exact hζ.card_nthRootsFinset

section Fibres

variable (χ : MulChar (ZMod p) ℂ)

/-- **Each fibre has 7 points.** Over `x ∉ {0, 1}` with `χ(x)⁴ χ(1 − x) = 1`, the torus points with `−y z⁻³ = x` are
`(y₀ b³, z₀ b)`, `b⁷ = 1`. -/
theorem fiber_card (hχ : orderOf χ = 7) (h7 : p % 7 = 1) {x : ZMod p} (hx0 : x ≠ 0) (hx1 : x ≠ 1)
    (hgood : χ x ^ 4 * χ (1 - x) = 1) :
    ((torus p).filter (fun v => -(v.1 * (v.2 ^ 3)⁻¹) = x)).card = 7 := by
  classical
  have hu : -x ≠ 0 := neg_ne_zero.2 hx0
  have hw : x - 1 ≠ 0 := sub_ne_zero.2 hx1
  have hcx : χ x ^ 7 = 1 := chi_pow_seven χ hχ hx0
  have h1x : χ (1 - x) = χ x ^ 3 := by linear_combination (χ x ^ 3) * hgood - χ (1 - x) * hcx
  have ha : ((-x) ^ 3)⁻¹ * (x - 1) ≠ 0 := mul_ne_zero (inv_ne_zero (pow_ne_zero _ hu)) hw
  have hχa : χ (((-x) ^ 3)⁻¹ * (x - 1)) = 1 := by
    rw [map_mul, chi_inv χ (pow_ne_zero _ hu), map_pow, chi_neg χ hχ,
      show x - 1 = -(1 - x) by ring, chi_neg χ hχ, h1x]
    exact inv_mul_cancel₀ (pow_ne_zero _ (chi_ne_zero χ hχ hx0))
  obtain ⟨z0, hz0⟩ := exists_pow_seven_eq χ hχ ha hχa
  have hz0ne : z0 ≠ 0 := by
    rintro rfl
    rw [zero_pow (by norm_num)] at hz0
    exact ha hz0.symm
  have hw' : (-x) ^ 3 * z0 ^ 7 = x - 1 := by
    rw [hz0]
    field_simp
  have hset : (torus p).filter (fun v => -(v.1 * (v.2 ^ 3)⁻¹) = x) =
      (Polynomial.nthRootsFinset 7 (1 : ZMod p)).image (fun b => ((-x) * z0 ^ 3 * b ^ 3, z0 * b)) := by
    ext ⟨y, z⟩
    simp only [mem_filter, mem_image, torus, chart, mem_univ, true_and,
      Polynomial.mem_nthRootsFinset (by norm_num : 0 < 7), Prod.mk.injEq]
    constructor
    · rintro ⟨⟨heq, hy, hz⟩, hf⟩
      have hu' : y * (z ^ 3)⁻¹ = -x := neg_eq_iff_eq_neg.1 hf
      have hyz : y = -x * z ^ 3 := by
        rw [← hu']
        field_simp
      have hz7 : (-x) ^ 3 * z ^ 7 = x - 1 := by
        rw [hyz] at heq
        have h3 : z ^ 3 * (-x + (-x) ^ 3 * z ^ 7 + 1) = 0 := by linear_combination heq
        have := (mul_eq_zero.1 h3).resolve_left (pow_ne_zero _ hz)
        linear_combination this
      refine ⟨z / z0, ?_, ?_, ?_⟩
      · rw [div_pow]
        have hxne : ((-x) ^ 3) ≠ 0 := pow_ne_zero _ hu
        have e : z ^ 7 = z0 ^ 7 := mul_left_cancel₀ hxne (hz7.trans hw'.symm)
        rw [e, div_self (pow_ne_zero _ hz0ne)]
      · rw [hyz]
        field_simp
      · field_simp
    · rintro ⟨b, hb, rfl, rfl⟩
      have hb0 : b ≠ 0 := by
        rintro rfl
        norm_num at hb
      refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
      · linear_combination (z0 ^ 3 * b ^ 3 * (-x) ^ 3 * z0 ^ 7) * hb + (z0 ^ 3 * b ^ 3) * hw'
      · exact mul_ne_zero (mul_ne_zero hu (pow_ne_zero _ hz0ne)) (pow_ne_zero _ hb0)
      · exact mul_ne_zero hz0ne hb0
      · field_simp
  rw [hset, card_image_of_injOn, card_seventh_roots h7]
  intro b _ b' _ hbb
  exact mul_left_cancel₀ hz0ne (Prod.mk.inj hbb).2

/-- **`#torus = 7 · #{x ∉ {0, 1} : χ(x)⁴ χ(1 − x) = 1}`.** -/
theorem torus_card_eq (hχ : orderOf χ = 7) (h7 : p % 7 = 1) :
    (torus p).card = 7 * ((univ \ {0, 1}).filter (fun x : ZMod p => χ x ^ 4 * χ (1 - x) = 1)).card := by
  classical
  rw [card_eq_sum_card_fiberwise (f := fun v : ZMod p × ZMod p => -(v.1 * (v.2 ^ 3)⁻¹))
    (t := (univ \ {0, 1}).filter (fun x : ZMod p => χ x ^ 4 * χ (1 - x) = 1))]
  · rw [sum_congr rfl (fun x hx => by
      simp only [mem_filter, mem_sdiff, mem_univ, true_and, mem_insert, mem_singleton, not_or] at hx
      exact fiber_card χ hχ h7 hx.1.1 hx.1.2 hx.2), sum_const, smul_eq_mul, mul_comm]
  · rintro ⟨y, z⟩ hv
    rw [mem_coe] at hv
    simp only [torus, chart, mem_filter, mem_univ, true_and] at hv
    obtain ⟨heq, hy, hz⟩ := hv
    rw [mem_coe]
    have hline := curve_eq_line (y := y) hz
    rw [heq] at hline
    have hl : y * (z ^ 3)⁻¹ + y ^ 3 * (z ^ 2)⁻¹ + 1 = 0 :=
      (mul_eq_zero.1 hline.symm).resolve_left (pow_ne_zero _ hz)
    have hcy := chi_pow_seven χ hχ hy
    have hcz := chi_pow_seven χ hχ hz
    have hcz0 := chi_ne_zero χ hχ hz
    have i3 : (χ z ^ 3)⁻¹ = χ z ^ 4 := by
      symm; apply eq_inv_of_mul_eq_one_left; rw [← pow_add]; exact hcz
    have i2 : (χ z ^ 2)⁻¹ = χ z ^ 5 := by
      symm; apply eq_inv_of_mul_eq_one_left; rw [← pow_add]; exact hcz
    simp only [mem_filter, mem_sdiff, mem_univ, true_and, mem_insert, mem_singleton, not_or]
    refine ⟨⟨neg_ne_zero.2 (mul_ne_zero hy (inv_ne_zero (pow_ne_zero _ hz))), ?_⟩, ?_⟩
    · intro h1
      have hw0 : y ^ 3 * (z ^ 2)⁻¹ = 0 := by linear_combination hl + h1
      exact mul_ne_zero (pow_ne_zero _ hy) (inv_ne_zero (pow_ne_zero _ hz)) hw0
    · have e1 : 1 - -(y * (z ^ 3)⁻¹) = -(y ^ 3 * (z ^ 2)⁻¹) := by linear_combination hl
      rw [e1, chi_neg χ hχ, chi_neg χ hχ, map_mul, map_mul, chi_inv χ (pow_ne_zero _ hz),
        chi_inv χ (pow_ne_zero _ hz), map_pow, map_pow, map_pow, i3, i2]
      linear_combination (χ z ^ 21) * hcy + (χ z ^ 14 + χ z ^ 7 + 1) * hcz

/-- **`#X(𝔽_p) = 3 + 7 · #{x ∉ {0, 1} : χ(x)⁴ χ(1 − x) = 1}`.** -/
theorem kleinCount_eq_good (hχ : orderOf χ = 7) (h7 : p % 7 = 1) :
    kleinCount p = 3 + 7 * ((univ \ {0, 1}).filter (fun x : ZMod p => χ x ^ 4 * χ (1 - x) = 1)).card := by
  rw [kleinCount_eq, chart_card, torus_card_eq χ hχ h7]
  ring

end Fibres

end RH.KleinCount
