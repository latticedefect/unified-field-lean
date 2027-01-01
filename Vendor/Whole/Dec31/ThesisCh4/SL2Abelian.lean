import Vendor.Whole.Dec31.ThesisCh4.ArkaniHamed
import Mathlib.LinearAlgebra.Matrix.FixedDetMatrices
import Mathlib.GroupTheory.Abelianization.Defs

/-!
# `SL₂(ℤ)^ab ≅ ℤ/4 × ℤ/3`, order `12`: the `4S` of chapter 4's finite spin

Tom, 2026-12-31: "prove the SL2 abelianization order 12".

Chapter 4 seam item (xix): at the framework's spin `S = 3` the finite-spin amplitude has exponentiation base `2S = 6 = |⟨ST⟩|`
(`ArkaniHamed.corner_rotation_order`) and Gaussian scale `4S = 12 = |SL₂(ℤ)^ab|`, the group whose characters are the α digit rows.
Here is the third order.

**Upper bound.** `S` and `T` generate (Mathlib's `SpecialLinearGroup.SL2Z_generators`). In the abelianization, with `s, t` their
images, `(ST)³ = S²` gives `s t³ = 1`, so everything is a power of `t`, and `S⁴ = 1` (FLT's `orderOf_S`) gives `t¹² = 1`.

**Lower bound.** A character `χ : SL₂(ℤ) → ℤ/4 × ℤ/3` with `χ(T) = (1, 1)`, of order `12`: reduce mod 4 and mod 3 and read the
character of `SL₂(ℤ/4)` (48 elements) and `SL₂(𝔽₃)` (24 elements) off a table; that the tables are characters is checked by the
kernel on all pairs of the finite groups (`chi4_mul_els`, `chi3_mul_els`), and that the lists are the whole groups by
`sl4_complete`, `sl3_complete`.

* `abelianization_equiv : Abelianization SL(2, ℤ) ≃* Multiplicative (ZMod 4 × ZMod 3)`;
* `abelianization_card : Nat.card (Abelianization SL(2, ℤ)) = 12`;
* `four_spin`: `12 = 4 · 3`, with `orderOf (ST) = 2 · 3` and `orderOf ((ST)²) = 3`.
-/

set_option autoImplicit false

namespace RH.ThesisCh4.SL2Abelian

open Matrix MatrixGroups ModularGroup

/-- A `2 × 2` matrix over `ZMod n` as its four entries `(a, b, c, d)`. -/
abbrev Q (n : ℕ) := ZMod n × ZMod n × ZMod n × ZMod n

def qmul {n : ℕ} (x y : Q n) : Q n :=
  (x.1 * y.1 + x.2.1 * y.2.2.1, x.1 * y.2.1 + x.2.1 * y.2.2.2,
    x.2.2.1 * y.1 + x.2.2.2 * y.2.2.1, x.2.2.1 * y.2.1 + x.2.2.2 * y.2.2.2)

def qdet {n : ℕ} (x : Q n) : ZMod n := x.1 * x.2.2.2 - x.2.1 * x.2.2.1

/-! ## The character of `SL₂(ℤ/4)` -/

def els4 : List (Q 4) :=
  [(0, 1, 3, 0), (0, 1, 3, 1), (0, 1, 3, 2), (0, 1, 3, 3), (0, 3, 1, 0), (0, 3, 1, 1), (0, 3, 1, 2), (0, 3, 1, 3),
   (1, 0, 0, 1), (1, 0, 1, 1), (1, 0, 2, 1), (1, 0, 3, 1), (1, 1, 0, 1), (1, 1, 1, 2), (1, 1, 2, 3), (1, 1, 3, 0),
   (1, 2, 0, 1), (1, 2, 1, 3), (1, 2, 2, 1), (1, 2, 3, 3), (1, 3, 0, 1), (1, 3, 1, 0), (1, 3, 2, 3), (1, 3, 3, 2),
   (2, 1, 1, 1), (2, 1, 1, 3), (2, 1, 3, 0), (2, 1, 3, 2), (2, 3, 1, 0), (2, 3, 1, 2), (2, 3, 3, 1), (2, 3, 3, 3),
   (3, 0, 0, 3), (3, 0, 1, 3), (3, 0, 2, 3), (3, 0, 3, 3), (3, 1, 0, 3), (3, 1, 1, 2), (3, 1, 2, 1), (3, 1, 3, 0),
   (3, 2, 0, 3), (3, 2, 1, 1), (3, 2, 2, 3), (3, 2, 3, 1), (3, 3, 0, 3), (3, 3, 1, 0), (3, 3, 2, 1), (3, 3, 3, 2)]

def tab4 : List ℕ :=
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
   0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 2, 0, 0, 0, 1, 0, 0,
   0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 2, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 3, 0, 3, 0, 0, 2, 0, 0, 0,
   0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 1, 0, 3, 0,
   0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 2, 0, 0, 0, 3,
   0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 2, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 2, 0, 3, 0, 0,
   0, 0, 0, 3, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 2, 0]

def chi4 (x : Q 4) : ZMod 4 :=
  ((tab4.getD (x.1.val * 64 + x.2.1.val * 16 + x.2.2.1.val * 4 + x.2.2.2.val) 0 : ℕ) : ZMod 4)

theorem sl4_complete : ∀ x : Q 4, qdet x = 1 → x ∈ els4 := by decide +kernel

theorem chi4_mul_els : ∀ x ∈ els4, ∀ y ∈ els4, chi4 (qmul x y) = chi4 x + chi4 y := by decide +kernel

/-! ## The character of `SL₂(𝔽₃)` -/

def els3 : List (Q 3) :=
  [(0, 1, 2, 0), (0, 1, 2, 1), (0, 1, 2, 2), (0, 2, 1, 0), (0, 2, 1, 1), (0, 2, 1, 2), (1, 0, 0, 1), (1, 0, 1, 1),
   (1, 0, 2, 1), (1, 1, 0, 1), (1, 1, 1, 2), (1, 1, 2, 0), (1, 2, 0, 1), (1, 2, 1, 0), (1, 2, 2, 2), (2, 0, 0, 2),
   (2, 0, 1, 2), (2, 0, 2, 2), (2, 1, 0, 2), (2, 1, 1, 1), (2, 1, 2, 0), (2, 2, 0, 2), (2, 2, 1, 0), (2, 2, 2, 1)]

def tab3 : List ℕ :=
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 1, 0, 0, 0, 0, 1, 2, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 1, 0, 0, 1, 0, 0,
   0, 0, 2, 0, 0, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 2, 0, 0, 2, 0, 0, 0, 1, 0, 0, 0, 0, 1, 2, 0, 0, 0, 0,
   0]

def chi3 (x : Q 3) : ZMod 3 :=
  ((tab3.getD (x.1.val * 27 + x.2.1.val * 9 + x.2.2.1.val * 3 + x.2.2.2.val) 0 : ℕ) : ZMod 3)

theorem sl3_complete : ∀ x : Q 3, qdet x = 1 → x ∈ els3 := by decide +kernel

theorem chi3_mul_els : ∀ x ∈ els3, ∀ y ∈ els3, chi3 (qmul x y) = chi3 x + chi3 y := by decide +kernel

/-! ## Reduction and the character of `SL₂(ℤ)` -/

/-- The entries of `A` mod `n`. -/
def red (n : ℕ) (A : SL(2, ℤ)) : Q n :=
  ((A.1 0 0 : ZMod n), (A.1 0 1 : ZMod n), (A.1 1 0 : ZMod n), (A.1 1 1 : ZMod n))

theorem red_mul (n : ℕ) (A B : SL(2, ℤ)) : red n (A * B) = qmul (red n A) (red n B) := by
  simp [red, qmul, SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]

theorem red_det (n : ℕ) (A : SL(2, ℤ)) : qdet (red n A) = 1 := by
  have h := congrArg (Int.cast : ℤ → ZMod n) A.2
  rw [Matrix.det_fin_two] at h
  simpa [qdet, red] using h

theorem red_one (n : ℕ) : red n 1 = (1, 0, 0, 1) := by simp [red]

/-- **The character `SL₂(ℤ) → ℤ/4 × ℤ/3`.** -/
noncomputable def chi : SL(2, ℤ) →* Multiplicative (ZMod 4 × ZMod 3) where
  toFun A := Multiplicative.ofAdd (chi4 (red 4 A), chi3 (red 3 A))
  map_one' := by rw [red_one, red_one]; decide
  map_mul' A B := by
    rw [red_mul, red_mul, ← ofAdd_add, Prod.mk_add_mk,
      chi4_mul_els _ (sl4_complete _ (red_det 4 A)) _ (sl4_complete _ (red_det 4 B)),
      chi3_mul_els _ (sl3_complete _ (red_det 3 A)) _ (sl3_complete _ (red_det 3 B))]

theorem red_T (n : ℕ) : red n T = (1, 1, 0, 1) := by simp [red, ModularGroup.T]

theorem chi_T : chi T = Multiplicative.ofAdd ((1, 1) : ZMod 4 × ZMod 3) := by
  show Multiplicative.ofAdd (chi4 (red 4 T), chi3 (red 3 T)) = _
  rw [red_T, red_T]; decide

/-! ## The abelianization -/

/-- `(ST)³ = S²` in `SL₂(ℤ)`. -/
theorem ST_cube : (S * T) ^ 3 = S ^ 2 := by decide

theorem S_four : S ^ 4 = 1 := by
  rw [← P2MW.S_ModularCurve_two_mul_card_orbitRelQuotient_zpowers_S_gamma0_eq.EllipticCount.orderOf_S]
  exact pow_orderOf_eq_one S

local notation "G" => Abelianization SL(2, ℤ)

/-- In the abelianization `s = t⁻³`. -/
theorem of_S : Abelianization.of S = (Abelianization.of T) ^ (-3 : ℤ) := by
  have h := congrArg Abelianization.of ST_cube
  simp only [map_pow, map_mul] at h
  rw [mul_pow] at h
  have h1 : Abelianization.of S * Abelianization.of T ^ 3 = 1 := by
    have e : Abelianization.of S ^ 2 * (Abelianization.of S * Abelianization.of T ^ 3) =
        Abelianization.of S ^ 2 * 1 := by
      rw [mul_one, ← mul_assoc, show Abelianization.of S ^ 2 * Abelianization.of S = Abelianization.of S ^ 3 by group, h]
    exact mul_left_cancel e
  rw [_root_.zpow_neg, zpow_ofNat]
  exact eq_inv_of_mul_eq_one_left h1

theorem of_T_pow_twelve : (Abelianization.of T) ^ (12 : ℤ) = 1 := by
  have h := congrArg Abelianization.of S_four
  rw [map_pow, of_S, map_one] at h
  have h2 : (Abelianization.of T) ^ (-12 : ℤ) = 1 := by
    rw [show (-12 : ℤ) = -3 * ((4 : ℕ) : ℤ) by norm_num, _root_.zpow_mul, zpow_natCast]; exact h
  rw [show (12 : ℤ) = -(-12) by norm_num, _root_.zpow_neg, h2, inv_one]

/-- Every element of the abelianization is a power of `t`. -/
theorem mem_zpowers (x : G) : x ∈ Subgroup.zpowers (Abelianization.of T) := by
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
  have hg : g ∈ Subgroup.closure {S, T} := by rw [SpecialLinearGroup.SL2Z_generators]; trivial
  have hle : Subgroup.closure ({S, T} : Set SL(2, ℤ)) ≤
      (Subgroup.zpowers (Abelianization.of T)).comap Abelianization.of := by
    rw [Subgroup.closure_le]
    rintro y (rfl | rfl)
    · exact ⟨-3, (of_S).symm⟩
    · exact Subgroup.mem_zpowers _
  exact hle hg

/-- The character on the abelianization. -/
noncomputable def chiAb : G →* Multiplicative (ZMod 4 × ZMod 3) := Abelianization.lift chi

theorem chiAb_t_zpow (k : ℤ) :
    chiAb (Abelianization.of T ^ k) = Multiplicative.ofAdd (((k : ZMod 4), (k : ZMod 3))) := by
  rw [map_zpow, chiAb, Abelianization.lift_apply_of, chi_T, ← ofAdd_zsmul]
  congr 1
  ext <;> simp

theorem chiAb_bijective : Function.Bijective chiAb := by
  refine ⟨fun x y hxy => ?_, fun z => ?_⟩
  · obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp (mem_zpowers x)
    obtain ⟨l, rfl⟩ := Subgroup.mem_zpowers_iff.mp (mem_zpowers y)
    rw [chiAb_t_zpow, chiAb_t_zpow] at hxy
    have h := Multiplicative.ofAdd.injective hxy
    simp only [Prod.mk.injEq] at h
    obtain ⟨h4, h3⟩ := h
    rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at h4 h3
    obtain ⟨m, hm⟩ : (12 : ℤ) ∣ l - k := by omega
    have : k = l - 12 * m := by omega
    rw [this, _root_.zpow_sub, _root_.zpow_mul, of_T_pow_twelve, _root_.one_zpow, inv_one, mul_one]
  · refine ⟨Abelianization.of T ^ ((9 * (Multiplicative.toAdd z).1.val + 4 * (Multiplicative.toAdd z).2.val : ℕ) : ℤ), ?_⟩
    rw [chiAb_t_zpow]
    change _ = Multiplicative.ofAdd (Multiplicative.toAdd z)
    congr 1
    generalize Multiplicative.toAdd z = w
    revert w
    decide

/-- **`SL₂(ℤ)^ab ≅ ℤ/4 × ℤ/3`.** -/
noncomputable def abelianization_equiv : G ≃* Multiplicative (ZMod 4 × ZMod 3) :=
  MulEquiv.ofBijective chiAb chiAb_bijective

/-- **`|SL₂(ℤ)^ab| = 12`**, the `4S` of the finite-spin amplitude at `S = 3`. -/
theorem abelianization_card : Nat.card G = 12 := by
  rw [Nat.card_congr abelianization_equiv.toEquiv, Nat.card_eq_fintype_card]
  rfl

/-- The three orders at the corner: `S = 3`, `2S = 6`, `4S = 12`. -/
theorem four_spin : orderOf ((S * T) ^ 2) = 3 ∧ orderOf (S * T) = 2 * 3 ∧ Nat.card G = 4 * 3 :=
  ⟨RH.ThesisCh4.ArkaniHamed.corner_rotation_sq_order, RH.ThesisCh4.ArkaniHamed.corner_rotation_order,
    abelianization_card⟩

end RH.ThesisCh4.SL2Abelian
