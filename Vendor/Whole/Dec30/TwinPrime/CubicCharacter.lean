import Mathlib
import Vendor.Whole.Dec30.TwinPrime.CubicTorus

/-!
# The surface `W` when `q ≡ 1 mod 3`: the cubic Jacobi sum, and the degree-3 twin count

When `𝔽_q` contains `ω₀` with `ω₀² + ω₀ + 1 = 0` (`q ≡ 1 mod 3`), the coordinates of `CubicTorus` live over `𝔽_q`:
`x ↦ (u, v) = ((1 − ω₀)x₁ + (−1 − 2ω₀)x₂, (2 + ω₀)x₁ + (1 + 2ω₀)x₂)` has `uv = 3Q(x)`, `u³ + v³ = −27P(x)`.

* **`card_surfW_eq`** (counting only): `|W*| = Σ_{A,B} n((A³ − 1)(1 − B³)) − 3 + 2 F*`, with `n(z) = #{w ≠ 0 : w³ = z}`
  and `F* = #{(s, t) : s, t ≠ 0, s³ + t³ = 1}`. On `a' ≠ 0` put `a = A a'`, `b = B a'`, `b' = ab/a'`, `w = 1/a'`.
* With a cubic character `χ` (`χ³ = 1`, `χ ≠ 1`): `n(z) = Σ_{j<3} χʲ(z)` (`card_cube_eq_sum_char`), and Mathlib's Jacobi sums
  evaluate both sums: `Σ_A χʲ(A³ − 1) = J(χʲ, χʲ) − 1` off `j = 0`, `F* = q − 8 + J(χ, χ) + J(χ⁻¹, χ⁻¹)`.
* **`card_surfW_one`**: `|W*| = (q − 2)² − 12 + J(χ, χ)² + J(χ⁻¹, χ⁻¹)²`.
* **`nine_card_twin_cubic_one`**: `9 · N₂(q, 3) = q (q² − q − 2 + J(χ, χ)² + J(χ⁻¹, χ⁻¹)²)` when `q ≡ 1 mod 3`.
* **`nine_card_twin_cubic_one_exists`**: the same with `χ` supplied (`exists_cubic_char`, from Mathlib's
  `MulChar.exists_mulChar_orderOf`), so the only hypothesis is a primitive cube root of unity in `𝔽_q`.
-/

set_option autoImplicit false

noncomputable section

open Polynomial Finset

namespace RH.TwinPrime.CubicChar

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

/-! ## Coordinates over `𝔽_q` -/

section Coord

variable {ω₀ : F}

/-- `x ↦ (u, v)`. -/
def uv (ω₀ : F) (x : F × F) : F × F :=
  ((1 - ω₀) * x.1 + (-1 - 2 * ω₀) * x.2, (2 + ω₀) * x.1 + (1 + 2 * ω₀) * x.2)

theorem uv_mul (hω : ω₀ ^ 2 + ω₀ + 1 = 0) (x : F × F) : (uv ω₀ x).1 * (uv ω₀ x).2 = 3 * cQ x := by
  simp only [uv, cQ]; linear_combination (-(x.1 + 2 * x.2) ^ 2) * hω

theorem uv_cube (hω : ω₀ ^ 2 + ω₀ + 1 = 0) (x : F × F) :
    (uv ω₀ x).1 ^ 3 + (uv ω₀ x).2 ^ 3 = -27 * cP x := by
  simp only [uv, cP]; linear_combination (9 * x.1 * (x.1 + 2 * x.2) ^ 2) * hω

theorem one_add_two_ω (hω : ω₀ ^ 2 + ω₀ + 1 = 0) (h3 : (3 : F) ≠ 0) : 1 + 2 * ω₀ ≠ 0 := by
  intro h; apply h3; linear_combination 4 * hω - (1 + 2 * ω₀) * h

theorem uv_injective (hω : ω₀ ^ 2 + ω₀ + 1 = 0) (h3 : (3 : F) ≠ 0) : Function.Injective (uv ω₀) := by
  intro x y h
  simp only [uv, Prod.mk.injEq] at h
  have h1 : (3 : F) * (x.1 - y.1) = 0 := by linear_combination h.1 + h.2
  have hx1 : x.1 = y.1 := sub_eq_zero.1 ((mul_eq_zero.1 h1).resolve_left h3)
  have h2 : (1 + 2 * ω₀) * (x.2 - y.2) = 0 := by rw [hx1] at h; linear_combination h.2
  have hx2 : x.2 = y.2 := sub_eq_zero.1 ((mul_eq_zero.1 h2).resolve_left (one_add_two_ω hω h3))
  exact Prod.ext hx1 hx2

theorem uv_bijective (hω : ω₀ ^ 2 + ω₀ + 1 = 0) (h3 : (3 : F) ≠ 0) : Function.Bijective (uv ω₀) :=
  Finite.injective_iff_bijective.1 (uv_injective hω h3)

theorem uv_zero : uv ω₀ (0 : F × F) = 0 := by simp [uv]

end Coord

/-! ## Counting -/

/-- `n(z) = #{w ≠ 0 : w³ = z}`. -/
def ncube (z : F) : ℕ := (univ.filter fun w : F => w ≠ 0 ∧ w ^ 3 = z).card

/-- `F* = #{(s, t) : s, t ≠ 0, s³ + t³ = 1}`. -/
def fermatStar : ℕ := (univ.filter fun p : F × F => p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ p.1 ^ 3 + p.2 ^ 3 = 1).card

/-- The surface in `(u, v)`-coordinates, scaled by `1/3`. -/
def surfV : Finset ((F × F) × (F × F)) :=
  univ.filter fun w => w.1 ≠ 0 ∧ w.2 ≠ 0 ∧ w.1.1 * w.1.2 = w.2.1 * w.2.2 ∧
    w.1.1 ^ 3 + w.1.2 ^ 3 - w.2.1 ^ 3 - w.2.2 ^ 3 = 1

theorem card_surfW_eq_surfV {ω₀ : F} (hω : ω₀ ^ 2 + ω₀ + 1 = 0) (h3 : (3 : F) ≠ 0) :
    (surfW : Finset ((F × F) × (F × F))).card = (surfV : Finset ((F × F) × (F × F))).card := by
  have hb := uv_bijective hω h3
  let φ : F × F → F × F := fun x => (3⁻¹ * (uv ω₀ x).1, 3⁻¹ * (uv ω₀ x).2)
  have hφ : Function.Bijective φ := by
    have hs : Function.Bijective (fun p : F × F => (3⁻¹ * p.1, 3⁻¹ * p.2)) := by
      refine ⟨fun p q h => ?_, fun p => ⟨(3 * p.1, 3 * p.2), ?_⟩⟩
      · simp only [Prod.mk.injEq] at h
        exact Prod.ext (mul_left_cancel₀ (inv_ne_zero h3) h.1) (mul_left_cancel₀ (inv_ne_zero h3) h.2)
      · ext <;> field_simp
    exact hs.comp hb
  have hφ0 : ∀ x, φ x = 0 ↔ x = 0 := by
    intro x
    constructor
    · intro h
      apply (uv_bijective hω h3).1
      rw [uv_zero]
      simp only [φ, Prod.ext_iff, Prod.fst_zero, Prod.snd_zero, mul_eq_zero, inv_eq_zero, h3, false_or] at h
      exact Prod.ext h.1 h.2
    · rintro rfl; simp [φ, uv_zero]
  refine card_bij (fun w _ => (φ w.1, φ w.2)) (fun w hw => ?_) (fun w _ w' _ h => ?_) (fun w hw => ?_)
  · simp only [surfW, surfV, mem_filter, mem_univ, true_and] at hw ⊢
    obtain ⟨hx, hy, hQ, hP⟩ := hw
    refine ⟨fun h => hx ((hφ0 _).1 h), fun h => hy ((hφ0 _).1 h), ?_, ?_⟩
    · simp only [φ]
      have e1 := uv_mul hω w.1; have e2 := uv_mul hω w.2
      field_simp
      linear_combination e1 - e2 + 3 * hQ
    · simp only [φ]
      have e1 := uv_cube hω w.1; have e2 := uv_cube hω w.2
      have h27 : (27 : F) ≠ 0 := by
        rw [show (27 : F) = 3 * 3 * 3 by norm_num]; exact mul_ne_zero (mul_ne_zero h3 h3) h3
      field_simp
      linear_combination e1 - e2 + 27 * hP
  · simp only [Prod.mk.injEq] at h
    exact Prod.ext (hφ.1 h.1) (hφ.1 h.2)
  · obtain ⟨w1, w2⟩ := w
    obtain ⟨x, rfl⟩ := hφ.2 w1
    obtain ⟨y, rfl⟩ := hφ.2 w2
    refine ⟨(x, y), ?_, rfl⟩
    simp only [surfW, surfV, mem_filter, mem_univ, true_and] at hw ⊢
    obtain ⟨h1, h2, hQ, hP⟩ := hw
    have e1 := uv_mul hω x; have e2 := uv_mul hω y
    have c1 := uv_cube hω x; have c2 := uv_cube hω y
    refine ⟨fun h => h1 ((hφ0 _).2 h), fun h => h2 ((hφ0 _).2 h), ?_, ?_⟩
    · simp only [φ] at hQ
      apply mul_left_cancel₀ h3
      field_simp at hQ
      linear_combination -e1 + e2 + hQ
    · simp only [φ] at hP
      have h27 : (27 : F) ≠ 0 := by
        rw [show (27 : F) = 3 * 3 * 3 by norm_num]; exact mul_ne_zero (mul_ne_zero h3 h3) h3
      apply mul_left_cancel₀ h27
      field_simp at hP
      linear_combination -c1 + c2 + hP

/-- The branch `a' ≠ 0` in `(A, B, w)`: `a = A/w`, `b = B/w`, `a' = 1/w`, `b' = AB/w`. -/
def branchOne : Finset ((F × F) × F) :=
  univ.filter fun z => z.1 ≠ 0 ∧ z.2 ≠ 0 ∧ z.2 ^ 3 = (z.1.1 ^ 3 - 1) * (1 - z.1.2 ^ 3)

theorem card_branchOne :
    ((branchOne : Finset ((F × F) × F)).card : ℤ) =
      ∑ A : F, ∑ B : F, (ncube ((A ^ 3 - 1) * (1 - B ^ 3)) : ℤ) - ncube (-1 : F) := by
  have h : ∀ p : F × F, ∑ w : F, (((if p ≠ 0 ∧ w ≠ 0 ∧ w ^ 3 = (p.1 ^ 3 - 1) * (1 - p.2 ^ 3) then 1 else 0 : ℕ)) : ℤ) =
      if p ≠ 0 then (ncube ((p.1 ^ 3 - 1) * (1 - p.2 ^ 3)) : ℤ) else 0 := by
    intro p
    by_cases hp : p = 0
    · simp [hp]
    · simp only [hp, ne_eq, not_false_eq_true, true_and, if_true]
      rw [ncube, card_filter, Nat.cast_sum]
  rw [branchOne, card_filter, Nat.cast_sum, Fintype.sum_prod_type]
  simp_rw [h]
  rw [← sum_erase_add _ _ (mem_univ (0 : F × F)), if_neg (not_not.2 rfl), add_zero]
  rw [show (∑ A : F, ∑ B : F, (ncube ((A ^ 3 - 1) * (1 - B ^ 3)) : ℤ)) =
      ∑ p : F × F, (ncube ((p.1 ^ 3 - 1) * (1 - p.2 ^ 3)) : ℤ) from
    (Fintype.sum_prod_type (fun p : F × F => (ncube ((p.1 ^ 3 - 1) * (1 - p.2 ^ 3)) : ℤ))).symm]
  rw [← sum_erase_add _ _ (mem_univ (0 : F × F))]
  have h0 : ((0 : F × F).1 ^ 3 - 1) * (1 - (0 : F × F).2 ^ 3) = -1 := by simp
  rw [h0, add_sub_cancel_right]
  exact sum_congr rfl fun p hp => if_pos (ne_of_mem_erase hp)

theorem card_surfV_branchOne :
    ((surfV : Finset ((F × F) × (F × F))).filter fun w => w.2.1 ≠ 0).card =
      (branchOne : Finset ((F × F) × F)).card := by
  refine card_nbij' (fun w => ((w.1.1 / w.2.1, w.1.2 / w.2.1), 1 / w.2.1))
    (fun z => ((z.1.1 / z.2, z.1.2 / z.2), (1 / z.2, z.1.1 * z.1.2 / z.2))) (fun w hw => ?_) (fun z hz => ?_)
    (fun w hw => ?_) (fun z hz => ?_)
  · simp only [surfV, branchOne, coe_filter, mem_filter, mem_univ, true_and, Set.mem_setOf_eq] at hw ⊢
    obtain ⟨⟨hx, hy, hQ, hP⟩, ha⟩ := hw
    refine ⟨?_, one_div_ne_zero ha, ?_⟩
    · intro h
      apply hx
      simp only [Prod.ext_iff, Prod.fst_zero, Prod.snd_zero, div_eq_zero_iff, ha, or_false] at h ⊢
      exact h
    · have hb' : w.2.2 = w.1.1 * w.1.2 / w.2.1 := by field_simp; linear_combination -hQ
      rw [hb'] at hP
      field_simp
      field_simp at hP
      linear_combination -hP
  · simp only [surfV, branchOne, coe_filter, mem_filter, mem_univ, true_and, Set.mem_setOf_eq] at hz ⊢
    obtain ⟨hp, hw, hc⟩ := hz
    refine ⟨⟨?_, ?_, ?_, ?_⟩, one_div_ne_zero hw⟩
    · intro h
      apply hp
      simp only [Prod.ext_iff, Prod.fst_zero, Prod.snd_zero, div_eq_zero_iff, hw, or_false] at h ⊢
      exact h
    · intro h; simp only [Prod.ext_iff, Prod.fst_zero, one_div, inv_eq_zero] at h; exact hw h.1
    · field_simp
    · field_simp
      linear_combination -hc
  · simp only [surfV, coe_filter, mem_filter, mem_univ, true_and, Set.mem_setOf_eq] at hw
    obtain ⟨⟨-, -, hQ, -⟩, ha⟩ := hw
    ext
    · simp only; field_simp
    · simp only; field_simp
    · simp only; field_simp
    · simp only; field_simp; linear_combination hQ
  · simp only [branchOne, coe_filter, mem_filter, mem_univ, true_and, Set.mem_setOf_eq] at hz
    obtain ⟨-, hw, -⟩ := hz
    ext
    · simp only; field_simp
    · simp only; field_simp
    · simp only; field_simp

theorem card_surfV_branchZero :
    ((surfV : Finset ((F × F) × (F × F))).filter fun w => ¬ w.2.1 ≠ 0).card = 2 * (fermatStar (F := F) : ℕ) := by
  set S := (surfV : Finset ((F × F) × (F × F))).filter fun w => ¬ w.2.1 ≠ 0 with hS
  set E := (univ.filter fun p : F × F => p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ p.1 ^ 3 + p.2 ^ 3 = 1) with hE
  have hsplit : S = S.filter (fun w : (F × F) × (F × F) => w.1.1 = 0) ∪
      S.filter (fun w : (F × F) × (F × F) => ¬ w.1.1 = 0) :=
    (filter_union_filter_not_eq (p := fun w : (F × F) × (F × F) => w.1.1 = 0) S).symm
  have hdisj : Disjoint (S.filter fun w : (F × F) × (F × F) => w.1.1 = 0)
      (S.filter fun w : (F × F) × (F × F) => ¬ w.1.1 = 0) :=
    disjoint_filter_filter_not S S (fun w : (F × F) × (F × F) => w.1.1 = 0)
  have hA : (S.filter fun w : (F × F) × (F × F) => w.1.1 = 0).card = E.card := by
    refine card_nbij' (fun w : (F × F) × (F × F) => (w.1.2, -w.2.2))
      (fun p : F × F => (((0 : F), p.1), ((0 : F), -p.2))) (fun w hw => ?_)
      (fun p hp => ?_) (fun w hw => ?_) (fun p hp => ?_)
    · simp only [hS, hE, surfV, coe_filter, mem_filter, mem_univ, true_and, Set.mem_setOf_eq, not_not] at hw ⊢
      obtain ⟨⟨⟨hx, hy, -, hP⟩, ha'⟩, ha⟩ := hw
      refine ⟨fun h => hx (Prod.ext ha h), fun h => hy (Prod.ext ha' (neg_eq_zero.1 h)), ?_⟩
      rw [ha, ha'] at hP; linear_combination hP
    · simp only [hS, hE, surfV, coe_filter, mem_filter, mem_univ, true_and, Set.mem_setOf_eq, not_not] at hp ⊢
      obtain ⟨h1, h2, h3⟩ := hp
      refine ⟨⟨⟨fun h => h1 (congrArg Prod.snd h), fun h => h2 (neg_eq_zero.1 (congrArg Prod.snd h)),
        by ring, by linear_combination h3⟩, trivial⟩, trivial⟩
    · simp only [hS, surfV, coe_filter, mem_filter, mem_univ, true_and, Set.mem_setOf_eq, not_not] at hw
      obtain ⟨⟨-, ha'⟩, ha⟩ := hw
      ext <;> simp [ha, ha']
    · ext <;> simp
  have hB : (S.filter fun w : (F × F) × (F × F) => ¬ w.1.1 = 0).card = E.card := by
    refine card_nbij' (fun w : (F × F) × (F × F) => (w.1.1, -w.2.2))
      (fun p : F × F => ((p.1, (0 : F)), ((0 : F), -p.2))) (fun w hw => ?_)
      (fun p hp => ?_) (fun w hw => ?_) (fun p hp => ?_)
    · simp only [hS, hE, surfV, coe_filter, mem_filter, mem_univ, true_and, Set.mem_setOf_eq, not_not] at hw ⊢
      obtain ⟨⟨⟨hx, hy, hQ, hP⟩, ha'⟩, ha⟩ := hw
      rw [ha', zero_mul] at hQ
      have hb : w.1.2 = 0 := (mul_eq_zero.1 hQ).resolve_left ha
      refine ⟨ha, fun h => hy (Prod.ext ha' (neg_eq_zero.1 h)), ?_⟩
      rw [hb, ha'] at hP; linear_combination hP
    · simp only [hS, hE, surfV, coe_filter, mem_filter, mem_univ, true_and, Set.mem_setOf_eq, not_not] at hp ⊢
      obtain ⟨h1, h2, h3⟩ := hp
      refine ⟨⟨⟨fun h => h1 (congrArg Prod.fst h), fun h => h2 (neg_eq_zero.1 (congrArg Prod.snd h)),
        by ring, by linear_combination h3⟩, trivial⟩, h1⟩
    · simp only [hS, surfV, coe_filter, mem_filter, mem_univ, true_and, Set.mem_setOf_eq, not_not] at hw
      obtain ⟨⟨⟨-, -, hQ, -⟩, ha'⟩, ha⟩ := hw
      rw [ha', zero_mul] at hQ
      have hb : w.1.2 = 0 := (mul_eq_zero.1 hQ).resolve_left ha
      ext <;> simp [hb, ha']
    · ext <;> simp
  rw [hsplit, card_union_of_disjoint hdisj, hA, hB, fermatStar, ← hE]; ring

/-- **`|W*| = Σ_{A,B} n((A³ − 1)(1 − B³)) − n(−1) + 2 F*`** (counting only, `q ≡ 1 mod 3`). -/
theorem card_surfW_eq {ω₀ : F} (hω : ω₀ ^ 2 + ω₀ + 1 = 0) (h3 : (3 : F) ≠ 0) :
    ((surfW : Finset ((F × F) × (F × F))).card : ℤ) =
      ∑ A : F, ∑ B : F, (ncube ((A ^ 3 - 1) * (1 - B ^ 3)) : ℤ) - ncube (-1 : F) + 2 * (fermatStar (F := F) : ℤ) := by
  rw [card_surfW_eq_surfV hω h3, ← card_filter_add_card_filter_not (s := surfV) (fun w => w.2.1 ≠ 0),
    card_surfV_branchOne, card_surfV_branchZero]
  push_cast
  rw [card_branchOne]

theorem ncube_sum_eq : ∑ y : F, (ncube y : ℂ) = Fintype.card F - 1 := by
  simp only [ncube, card_filter, Nat.cast_sum]
  rw [sum_comm]
  have : ∀ w : F, ∑ y : F, (((if w ≠ 0 ∧ w ^ 3 = y then 1 else 0 : ℕ)) : ℂ) = if w ≠ 0 then 1 else 0 := by
    intro w
    by_cases hw : w = 0
    · simp [hw]
    · simp [hw]
  rw [sum_congr rfl fun w _ => this w, sum_boole, filter_ne' univ (0 : F), card_erase_of_mem (mem_univ _),
    card_univ, Nat.cast_sub Fintype.card_pos, Nat.cast_one]

/-! ## The cubic character -/

section Char

variable {ω₀ : F} (χ : MulChar F ℂ)

theorem ncube_zero : ncube (0 : F) = 0 := by
  rw [ncube, card_eq_zero, filter_eq_empty_iff]
  rintro w - ⟨hw, h⟩; exact hw (pow_eq_zero_iff (by norm_num) |>.1 h)

theorem omega_facts (hω : ω₀ ^ 2 + ω₀ + 1 = 0) (h3 : (3 : F) ≠ 0) :
    ω₀ ≠ 1 ∧ ω₀ ^ 2 ≠ 1 ∧ ω₀ ≠ ω₀ ^ 2 ∧ ω₀ ^ 3 = 1 := by
  have h3' : ω₀ ^ 3 = 1 := by linear_combination (ω₀ - 1) * hω
  refine ⟨fun h => h3 (by rw [h] at hω; linear_combination hω), fun h => ?_, fun h => ?_, h3'⟩
  · have : ω₀ = 1 := by linear_combination h3' - ω₀ * h
    exact h3 (by rw [this] at hω; linear_combination hω)
  · have h0 : ω₀ ≠ 0 := by rintro rfl; simp at hω
    have : ω₀ = 1 := by
      have := mul_left_cancel₀ h0 (show ω₀ * 1 = ω₀ * ω₀ by rw [mul_one]; linear_combination h)
      exact this.symm
    exact h3 (by rw [this] at hω; linear_combination hω)

theorem ncube_cube (hω : ω₀ ^ 2 + ω₀ + 1 = 0) (h3 : (3 : F) ≠ 0) {c : F} (hc : c ≠ 0) : ncube (c ^ 3) = 3 := by
  obtain ⟨h1, h2, h12, -⟩ := omega_facts hω h3
  have hset : (univ.filter fun w : F => w ≠ 0 ∧ w ^ 3 = c ^ 3) = {c, c * ω₀, c * ω₀ ^ 2} := by
    ext w
    simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
    have key : (w - c) * (w - c * ω₀) * (w - c * ω₀ ^ 2) = w ^ 3 - c ^ 3 := by
      linear_combination (-c * w ^ 2 + c ^ 2 * w * ω₀ - c ^ 3 * (ω₀ - 1)) * hω
    constructor
    · rintro ⟨-, h⟩
      have h0 : (w - c) * (w - c * ω₀) * (w - c * ω₀ ^ 2) = 0 := by rw [key, h, sub_self]
      rcases mul_eq_zero.1 h0 with h0 | h0
      · rcases mul_eq_zero.1 h0 with h0 | h0
        · exact Or.inl (sub_eq_zero.1 h0)
        · exact Or.inr (Or.inl (sub_eq_zero.1 h0))
      · exact Or.inr (Or.inr (sub_eq_zero.1 h0))
    · intro h
      have hne : w ≠ 0 := by
        rcases h with rfl | rfl | rfl
        · exact hc
        · exact mul_ne_zero hc (fun h => h1 (by rw [h] at hω; simpa using hω.symm))
        · exact mul_ne_zero hc (pow_ne_zero 2 (fun h => h1 (by rw [h] at hω; simpa using hω.symm)))
      refine ⟨hne, ?_⟩
      have h0 : (w - c) * (w - c * ω₀) * (w - c * ω₀ ^ 2) = 0 := by rcases h with rfl | rfl | rfl <;> ring
      rw [key] at h0; exact sub_eq_zero.1 h0
  rw [ncube, hset]
  have d1 : c ≠ c * ω₀ := fun h => h1 (mul_left_cancel₀ hc (by rw [mul_one]; exact h.symm))
  have d2 : c ≠ c * ω₀ ^ 2 := fun h => h2 (mul_left_cancel₀ hc (by rw [mul_one]; exact h.symm))
  have d3 : c * ω₀ ≠ c * ω₀ ^ 2 := fun h => h12 (mul_left_cancel₀ hc h)
  rw [card_insert_of_notMem (by simp [d1, d2]), card_insert_of_notMem (by simp [d3]), card_singleton]

variable (hχ3 : χ ^ 3 = 1) (hχ1 : χ ≠ 1)
include hχ3

theorem char_cube (a : F) : χ (a ^ 3) = (1 : MulChar F ℂ) (a ^ 3) := by
  by_cases ha : a = 0
  · subst ha; simp [MulChar.map_zero]
  · have hu : IsUnit a := isUnit_iff_ne_zero.2 ha
    rw [map_pow, map_pow, ← MulChar.pow_apply' χ (by norm_num : 3 ≠ 0), hχ3, MulChar.one_apply hu, one_pow]

theorem char_neg_one : χ (-1) = 1 := by
  have e : (-1 : F) = (-1) ^ 3 := by ring
  rw [e, char_cube χ hχ3, ← e]
  exact MulChar.one_apply (IsUnit.neg isUnit_one)

theorem sq_char_ne_one (hχ1 : χ ≠ 1) : χ ^ 2 ≠ 1 := by
  intro h; apply hχ1
  calc χ = χ ^ 2 * χ := by rw [h, one_mul]
    _ = χ ^ 3 := (pow_succ χ 2).symm
    _ = 1 := hχ3

theorem char_inv : χ⁻¹ = χ ^ 2 := by
  rw [inv_eq_iff_mul_eq_one, ← pow_succ', hχ3]

theorem sq_char_cube : (χ ^ 2) ^ 3 = 1 := by rw [← pow_mul, mul_comm, pow_mul, hχ3, one_pow]

/-- **`n(z) = 1(z) + χ(z) + χ²(z)`**: the kernel of `χ` is the cubes, by counting. -/
theorem card_cube_eq_sum_char (hω : ω₀ ^ 2 + ω₀ + 1 = 0) (h3 : (3 : F) ≠ 0) (hχ1 : χ ≠ 1) (z : F) :
    (ncube z : ℂ) = (1 : MulChar F ℂ) z + χ z + (χ ^ 2) z := by
  by_cases hz : z = 0
  · subst hz
    simp [ncube_zero, MulChar.map_zero]
  -- the values of a character of order dividing 3 on a unit
  have hval : ∀ y : F, y ≠ 0 → (1 : MulChar F ℂ) y + χ y + (χ ^ 2) y = if χ y = 1 then 3 else 0 := by
    intro y hy
    have hu : IsUnit y := isUnit_iff_ne_zero.2 hy
    rw [MulChar.one_apply hu, MulChar.pow_apply' χ (by norm_num : 2 ≠ 0)]
    have h3y : χ y ^ 3 = 1 := by rw [← MulChar.pow_apply' χ (by norm_num : 3 ≠ 0), hχ3, MulChar.one_apply hu]
    split_ifs with h
    · rw [h]; norm_num
    · have : (χ y - 1) * (1 + χ y + χ y ^ 2) = 0 := by linear_combination h3y
      exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 h)
  -- the cubes and the kernel have the same size
  set C := univ.filter fun y : F => y ≠ 0 ∧ ∃ c, c ^ 3 = y with hC
  set Kr := univ.filter fun y : F => y ≠ 0 ∧ χ y = 1 with hKr
  have hCK : C ⊆ Kr := by
    intro y hy
    simp only [hC, hKr, mem_filter, mem_univ, true_and] at hy ⊢
    obtain ⟨hy0, c, rfl⟩ := hy
    have hc : c ≠ 0 := by rintro rfl; simp at hy0
    refine ⟨hy0, ?_⟩
    rw [char_cube χ hχ3, MulChar.one_apply (isUnit_iff_ne_zero.2 hy0)]
  have hnc : ∀ y : F, y ≠ 0 → (ncube y : ℂ) = if y ∈ C then 3 else 0 := by
    intro y hy
    split_ifs with h
    · simp only [hC, mem_filter, mem_univ, true_and] at h
      obtain ⟨-, c, rfl⟩ := h
      have hc : c ≠ 0 := by rintro rfl; simp at hy
      rw [ncube_cube hω h3 hc]; norm_num
    · rw [ncube, card_eq_zero.2]
      · simp
      rw [filter_eq_empty_iff]
      rintro w - ⟨hw, hw3⟩
      exact h (by simp only [hC, mem_filter, mem_univ, true_and]; exact ⟨hy, w, hw3⟩)
  have hsumK : (3 : ℂ) * Kr.card = Fintype.card F - 1 := by
    have e1 : ∑ y : F, ((1 : MulChar F ℂ) y + χ y + (χ ^ 2) y) = Fintype.card F - 1 := by
      rw [sum_add_distrib, sum_add_distrib, MulChar.sum_eq_zero_of_ne_one hχ1,
        MulChar.sum_eq_zero_of_ne_one (sq_char_ne_one χ hχ3 hχ1), add_zero, add_zero]
      rw [← sum_erase_add _ _ (mem_univ (0 : F)), MulChar.map_zero, add_zero,
        sum_congr rfl fun y hy => MulChar.one_apply (isUnit_iff_ne_zero.2 (ne_of_mem_erase hy)),
        sum_const, card_erase_of_mem (mem_univ _), card_univ, nsmul_eq_mul, mul_one,
        Nat.cast_sub Fintype.card_pos, Nat.cast_one]
    rw [← e1, ← sum_erase_add _ _ (mem_univ (0 : F))]
    simp only [MulChar.map_zero, add_zero]
    rw [sum_congr rfl fun y hy => hval y (ne_of_mem_erase hy), sum_ite, sum_const_zero, add_zero,
      sum_const, nsmul_eq_mul]
    have hf : ((univ.erase (0 : F)).filter fun y => χ y = 1) = Kr := by
      ext y; simp [hKr, and_comm]
    rw [hf, mul_comm]
  have hsumC : (3 : ℂ) * C.card = Fintype.card F - 1 := by
    have e1 : ∑ y : F, (ncube y : ℂ) = Fintype.card F - 1 := by
      rw [ncube_sum_eq]
    rw [← e1, ← sum_erase_add _ _ (mem_univ (0 : F)), ncube_zero, Nat.cast_zero, add_zero,
      sum_congr rfl fun y hy => hnc y (ne_of_mem_erase hy), sum_ite, sum_const_zero, add_zero,
      sum_const, nsmul_eq_mul]
    have hf : ((univ.erase (0 : F)).filter fun y => y ∈ C) = C := by
      ext y
      simp only [hC, mem_filter, mem_erase, mem_univ, true_and, and_true]
      constructor
      · rintro ⟨-, h⟩; exact h
      · intro h; exact ⟨h.1, h⟩
    rw [hf, mul_comm]
  have hcard : C.card = Kr.card := by
    have : (3 : ℂ) * C.card = 3 * Kr.card := by rw [hsumC, hsumK]
    exact_mod_cast mul_left_cancel₀ (by norm_num : (3 : ℂ) ≠ 0) this
  have heq : C = Kr := eq_of_subset_of_card_le hCK hcard.ge
  rw [hval z hz, hnc z hz]
  by_cases hzC : z ∈ C
  · rw [if_pos hzC, if_pos]
    have := heq ▸ hzC; simp only [hKr, mem_filter, mem_univ, true_and] at this; exact this.2
  · rw [if_neg hzC, if_neg]
    intro h; apply hzC; rw [heq]; simp only [hKr, mem_filter, mem_univ, true_and]; exact ⟨hz, h⟩

end Char


/-! ## The Jacobi sums -/

/-- `Σ_{A ≠ 0} g(A³) = Σ_z n(z) g(z)`. -/
theorem sum_erase_cube (g : F → ℂ) : ∑ A ∈ univ.erase (0 : F), g (A ^ 3) = ∑ z : F, (ncube z : ℂ) * g z := by
  have : ∀ A ∈ univ.erase (0 : F), g (A ^ 3) = ∑ z : F, if A ^ 3 = z then g z else 0 := by
    intro A _; rw [sum_ite_eq]; simp
  rw [sum_congr rfl this, sum_comm]
  refine sum_congr rfl fun z _ => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul, ncube]
  congr 3; ext A; simp [and_comm]

section Jacobi

variable {ω₀ : F} (χ : MulChar F ℂ) (hχ3 : χ ^ 3 = 1) (hχ1 : χ ≠ 1) (hω : ω₀ ^ 2 + ω₀ + 1 = 0) (h3 : (3 : F) ≠ 0)
include hχ3 hχ1 hω h3

/-- `Σ_A ψ(A³ − 1) = J(1, ψ) + J(χ, ψ) + J(χ², ψ) + 1` for `ψ(−1) = 1`. -/
theorem sum_char_cube_sub_one (ψ : MulChar F ℂ) (hψ : ψ (-1) = 1) :
    ∑ A : F, ψ (A ^ 3 - 1) = jacobiSum 1 ψ + jacobiSum χ ψ + jacobiSum (χ ^ 2) ψ + 1 := by
  rw [← sum_erase_add _ _ (mem_univ (0 : F)), sum_erase_cube (fun z => ψ (z - 1))]
  simp only [zero_pow (by norm_num : 3 ≠ 0), zero_sub, hψ]
  have e : ∀ z : F, ψ (z - 1) = ψ (1 - z) := by
    intro z; rw [show z - 1 = -1 * (1 - z) by ring, map_mul, hψ, one_mul]
  simp_rw [card_cube_eq_sum_char χ hχ3 hω h3 hχ1, e, add_mul, sum_add_distrib, jacobiSum]

theorem sum_ncube_mul :
    ∑ A : F, ∑ C : F, (ncube ((A ^ 3 - 1) * (1 - C ^ 3)) : ℂ) =
      (∑ A : F, (1 : MulChar F ℂ) (A ^ 3 - 1)) ^ 2 + (∑ A : F, χ (A ^ 3 - 1)) ^ 2 +
        (∑ A : F, (χ ^ 2) (A ^ 3 - 1)) ^ 2 := by
  have hneg : ∀ ψ : MulChar F ℂ, ψ (-1) = 1 → ∀ C : F, ψ (1 - C ^ 3) = ψ (C ^ 3 - 1) := by
    intro ψ hψ C; rw [show 1 - C ^ 3 = -1 * (C ^ 3 - 1) by ring, map_mul, hψ, one_mul]
  have h1 : (1 : MulChar F ℂ) (-1) = 1 := MulChar.one_apply (IsUnit.neg isUnit_one)
  have hχm := char_neg_one χ hχ3
  have hχ2m : (χ ^ 2) (-1) = 1 := char_neg_one (χ ^ 2) (sq_char_cube χ hχ3)
  simp_rw [card_cube_eq_sum_char χ hχ3 hω h3 hχ1, map_mul, hneg 1 h1, hneg χ hχm, hneg (χ ^ 2) hχ2m,
    sum_add_distrib, ← mul_sum, ← sum_mul, sq]

omit hχ3 hχ1 hω h3 in
/-- `F* = Σ_z n(z) n(1 − z)`. -/
theorem fermatStar_eq_sum : (fermatStar (F := F) : ℂ) = ∑ z : F, (ncube z : ℂ) * ncube (1 - z) := by
  rw [← sum_erase_cube (fun z => (ncube (1 - z) : ℂ)), fermatStar, card_filter, Fintype.sum_prod_type]
  push_cast
  rw [← sum_erase_add _ _ (mem_univ (0 : F))]
  simp only [ne_eq, not_true_eq_false, false_and, if_false, sum_const_zero, add_zero]
  refine sum_congr rfl fun s hs => ?_
  have hs0 : s ≠ 0 := ne_of_mem_erase hs
  rw [ncube, card_filter]; push_cast
  refine sum_congr rfl fun t _ => ?_
  have e : (t ^ 3 = 1 - s ^ 3) ↔ (s ^ 3 + t ^ 3 = 1) := by
    constructor <;> intro h <;> linear_combination h
  simp only [hs0, not_false_eq_true, true_and, e]

/-- `F* = Σ_{φ, ψ ∈ {1, χ, χ²}} J(φ, ψ)`. -/
theorem fermatStar_eq_jacobi :
    (fermatStar (F := F) : ℂ) =
      jacobiSum (1 : MulChar F ℂ) 1 + jacobiSum 1 χ + jacobiSum 1 (χ ^ 2) + jacobiSum χ 1 + jacobiSum χ χ + jacobiSum χ (χ ^ 2) +
        jacobiSum (χ ^ 2) 1 + jacobiSum (χ ^ 2) χ + jacobiSum (χ ^ 2) (χ ^ 2) := by
  rw [fermatStar_eq_sum]
  simp only [card_cube_eq_sum_char χ hχ3 hω h3 hχ1, jacobiSum, add_mul, mul_add, sum_add_distrib]
  ring

omit hω h3 in
/-- The off-diagonal Jacobi sums of `{1, χ, χ²}`. -/
theorem jacobi_values :
    jacobiSum (1 : MulChar F ℂ) 1 = Fintype.card F - 2 ∧ jacobiSum 1 χ = -1 ∧ jacobiSum 1 (χ ^ 2) = -1 ∧
      jacobiSum χ 1 = -1 ∧ jacobiSum (χ ^ 2) 1 = -1 ∧ jacobiSum χ (χ ^ 2) = -1 ∧ jacobiSum (χ ^ 2) χ = -1 := by
  have hχ2 := sq_char_ne_one χ hχ3 hχ1
  have hinv : jacobiSum χ (χ ^ 2) = -1 := by
    rw [← char_inv χ hχ3, jacobiSum_nontrivial_inv hχ1, char_neg_one χ hχ3]
  refine ⟨jacobiSum_one_one, jacobiSum_one_nontrivial hχ1, jacobiSum_one_nontrivial hχ2, ?_, ?_, hinv, ?_⟩
  · rw [jacobiSum_comm]; exact jacobiSum_one_nontrivial hχ1
  · rw [jacobiSum_comm]; exact jacobiSum_one_nontrivial hχ2
  · rw [jacobiSum_comm]; exact hinv

/-- **`F* = q − 8 + J(χ, χ) + J(χ², χ²)`**. -/
theorem fermatStar_value :
    (fermatStar (F := F) : ℂ) = Fintype.card F - 8 + jacobiSum χ χ + jacobiSum (χ ^ 2) (χ ^ 2) := by
  obtain ⟨e11, e1a, e1b, ea1, eb1, eab, eba⟩ := jacobi_values χ hχ3 hχ1
  rw [fermatStar_eq_jacobi χ hχ3 hχ1 hω h3, e11, e1a, e1b, ea1, eb1, eab, eba]; ring

/-- `Σ_A 1(A³ − 1) = q − 3`, `Σ_A χ(A³ − 1) = J(χ, χ) − 1`, `Σ_A χ²(A³ − 1) = J(χ², χ²) − 1`. -/
theorem sum_cube_values :
    ∑ A : F, (1 : MulChar F ℂ) (A ^ 3 - 1) = Fintype.card F - 3 ∧
      ∑ A : F, χ (A ^ 3 - 1) = jacobiSum χ χ - 1 ∧
        ∑ A : F, (χ ^ 2) (A ^ 3 - 1) = jacobiSum (χ ^ 2) (χ ^ 2) - 1 := by
  obtain ⟨e11, e1a, e1b, ea1, eb1, eab, eba⟩ := jacobi_values χ hχ3 hχ1
  have h1 : (1 : MulChar F ℂ) (-1) = 1 := MulChar.one_apply (IsUnit.neg isUnit_one)
  refine ⟨?_, ?_, ?_⟩
  · rw [sum_char_cube_sub_one χ hχ3 hχ1 hω h3 1 h1, e11, ea1, eb1]; ring
  · rw [sum_char_cube_sub_one χ hχ3 hχ1 hω h3 χ (char_neg_one χ hχ3), e1a, eba]; ring
  · rw [sum_char_cube_sub_one χ hχ3 hχ1 hω h3 (χ ^ 2) (char_neg_one (χ ^ 2) (sq_char_cube χ hχ3)), e1b, eab]
    ring

/-- **`|W*| = q² − 4q − 8 + J(χ, χ)² + J(χ², χ²)²`** when `q ≡ 1 mod 3`. -/
theorem card_surfW_one :
    ((surfW : Finset ((F × F) × (F × F))).card : ℂ) =
      (Fintype.card F : ℂ) ^ 2 - 4 * Fintype.card F - 8 + jacobiSum χ χ ^ 2 + jacobiSum (χ ^ 2) (χ ^ 2) ^ 2 := by
  have h := congrArg (Int.cast : ℤ → ℂ) (card_surfW_eq hω h3)
  push_cast at h
  have hm : (-1 : F) = (-1) ^ 3 := by ring
  have hn : ncube (-1 : F) = 3 := by rw [hm, ncube_cube hω h3 (neg_ne_zero.2 one_ne_zero)]
  obtain ⟨s1, s2, s3⟩ := sum_cube_values χ hχ3 hχ1 hω h3
  rw [h, sum_ncube_mul χ hχ3 hχ1 hω h3, s1, s2, s3, hn, fermatStar_value χ hχ3 hχ1 hω h3]
  push_cast; ring

omit hχ3 hχ1 in
/-- `κ = #{a : a³ = 1} = 3` when `𝔽_q` has a primitive cube root of unity. -/
theorem cubeRoots_one_three : cubeRoots (1 : F) = 3 := by
  have e : cubeRoots (1 : F) = ncube ((1 : F) ^ 3) := by
    rw [cubeRoots, ncube, one_pow]
    congr 1; ext a
    simp only [mem_filter, mem_univ, true_and]
    constructor
    · intro h; exact ⟨fun h0 => by rw [h0] at h; simp at h, h⟩
    · exact fun h => h.2
  rw [e, ncube_cube hω h3 one_ne_zero]

end Jacobi

open Classical in
/-- **The twin count of `𝔽_q[t]` in degree 3, `q ≡ 1 mod 3`**: with `χ` a cubic character of `𝔽_q`,
`9 · N₂(q, 3) = q (q² − q − 2 + J(χ, χ)² + J(χ⁻¹, χ⁻¹)²)`. -/
theorem nine_card_twin_cubic_one {ω₀ : F} (hω : ω₀ ^ 2 + ω₀ + 1 = 0) (h3 : (3 : F) ≠ 0)
    (χ : MulChar F ℂ) (hχ3 : χ ^ 3 = 1) (hχ1 : χ ≠ 1) :
    9 * ((univ.filter fun t : F × F × F => IsTwinPairFq (cubicPoly t)).card : ℂ) =
      Fintype.card F * ((Fintype.card F : ℂ) ^ 2 - Fintype.card F - 2 + jacobiSum χ χ ^ 2 +
        jacobiSum χ⁻¹ χ⁻¹ ^ 2) := by
  have h := congrArg (Int.cast : ℤ → ℂ) (nine_card_twin_cubic h3)
  push_cast at h
  rw [h, card_surfW_one χ hχ3 hχ1 hω h3, cubeRoots_one_three hω h3, char_inv χ hχ3]
  push_cast; ring

/-- **A cubic character exists** when `𝔽_q` has a primitive cube root of unity: `3 ∣ q − 1`, and Mathlib's
`MulChar.exists_mulChar_orderOf` gives `χ` of order 3. -/
theorem exists_cubic_char {ω₀ : F} (hω : ω₀ ^ 2 + ω₀ + 1 = 0) (h3 : (3 : F) ≠ 0) :
    ∃ χ : MulChar F ℂ, χ ^ 3 = 1 ∧ χ ≠ 1 := by
  obtain ⟨h1, -, -, hc⟩ := omega_facts hω h3
  have h0 : ω₀ ≠ 0 := by rintro rfl; simp at hω
  have hu : orderOf (Units.mk0 ω₀ h0) = 3 :=
    orderOf_eq_prime (by ext; simp [hc]) (fun h => h1 (by simpa [Units.ext_iff] using h))
  have hdvd : 3 ∣ Fintype.card F - 1 := by
    rw [← Fintype.card_units, ← hu]; exact orderOf_dvd_card
  obtain ⟨χ, hχ⟩ := MulChar.exists_mulChar_orderOf F hdvd (Complex.isPrimitiveRoot_exp 3 (by norm_num))
  refine ⟨χ, hχ ▸ pow_orderOf_eq_one χ, fun h => ?_⟩
  rw [h, orderOf_one] at hχ; norm_num at hχ

open Classical in
/-- **The degree-3 twin count for every `q ≡ 1 mod 3`**, with the character supplied:
`9 · N₂(q, 3) = q (q² − q − 2 + J(χ, χ)² + J(χ⁻¹, χ⁻¹)²)` for a cubic character `χ` of `𝔽_q`. -/
theorem nine_card_twin_cubic_one_exists {ω₀ : F} (hω : ω₀ ^ 2 + ω₀ + 1 = 0) (h3 : (3 : F) ≠ 0) :
    ∃ χ : MulChar F ℂ, χ ^ 3 = 1 ∧ χ ≠ 1 ∧
      9 * ((univ.filter fun t : F × F × F => IsTwinPairFq (cubicPoly t)).card : ℂ) =
        Fintype.card F * ((Fintype.card F : ℂ) ^ 2 - Fintype.card F - 2 + jacobiSum χ χ ^ 2 +
          jacobiSum χ⁻¹ χ⁻¹ ^ 2) := by
  obtain ⟨χ, hχ3, hχ1⟩ := exists_cubic_char hω h3
  exact ⟨χ, hχ3, hχ1, nine_card_twin_cubic_one hω h3 χ hχ3 hχ1⟩

end RH.TwinPrime.CubicChar
