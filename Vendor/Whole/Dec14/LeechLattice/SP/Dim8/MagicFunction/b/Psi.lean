-- PORT: from the math.inc Sphere-Packing-Lean corpus, as ported to this pin on 2026-11-02, `intake/raw/plans_2026-11-02/sphere_packing_mathinc/port/SpherePacking/Dim8/MagicFunction/b/Psi.lean`
-- (Lean v4.33.1 / Mathlib 0df444a there and here). Tom, 2026-12-24: "Viazovska packing", "Move it in".
-- PORT: every `-- PORT:` line below marks a change from that file; nothing else differs.
/-
Copyright (c) 2025 Sidharth Hariharan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sidharth Hariharan, Raphael Appenzeller
-/

-- PORT: `module` dropped (the tree's Vendor files are not on the module system)
import Vendor.Whole.Dec14.LeechLattice.SP.ModularForms.JacobiTheta  -- PORT: was `public import SpherePacking.ModularForms.JacobiTheta`
import Vendor.Whole.Dec14.LeechLattice.SP.MagicFunction.IntegralParametrisations  -- PORT: was `public import SpherePacking.MagicFunction.IntegralParametrisations`
import Vendor.Whole.Dec14.LeechLattice.SP.ForMathlib.UpperHalfPlane  -- PORT: was `import SpherePacking.ForMathlib.UpperHalfPlane`

namespace SPPort  -- PORT: every name of this file is under `SPPort` (no clash with OpenAI's sphere-packing file or the tree)

/-!
# The `ψ` functions

This file defines the modular functions `ψI`, `ψT`, and `ψS` built from Jacobi theta functions,
together with their primed extensions to `ℂ` (defined by zero outside the upper half-plane).

## Main definitions
* `h`, `ψI`, `ψT`, `ψS`
* `ψI'`, `ψT'`, `ψS'`
-/

open _root_.UpperHalfPlane hiding I  -- PORT: was `open UpperHalfPlane hiding I`; Mathlib's `UpperHalfPlane` is `_root_.UpperHalfPlane` inside `SPPort`
open UpperHalfPlane  -- PORT: and the port's own `UpperHalfPlane`
open Complex Real Asymptotics Filter Topology Manifold SlashInvariantForm Matrix ModularGroup _root_.Complex _root_.Filter _root_.Matrix _root_.ModularGroup  -- PORT: also opens the root namespace (inside `SPPort` a bare name opens only `SPPort.<name>`)
  ModularForm SlashAction MatrixGroups

local notation "GL(" n ", " R ")" "⁺" => Matrix.GLPos (Fin n) R

noncomputable section matrices

/- The matrices `S` and `T` are given by `ModularGroup.S` and `ModularGroup.T`. -/

open _root_.ModularGroup in  -- PORT: the body sees Mathlib's namespace, as it did outside `SPPort`
private def ModularGroup.I : SL(2, ℤ) := ⟨!![1, 0; 0, 1], by decide⟩

end matrices

noncomputable section defs

/- We begin by defining the `h` function. The `ψ` functions are defined in terms of `h`
via slash actions. -/

/-- Auxiliary function used to define the `ψ`-functions. -/
def h : ℍ → ℂ := 128 • (H₃_MF + H₄_MF) / (H₂_MF ^ 2)  -- PORT: dropped `@[expose]`, dropped `public`

/-- The function `ψI`, defined from `h` and its slash transform by `S * T` (weight `-2`). -/
def ψI : ℍ → ℂ := h - h ∣[-2] (S * T)  -- PORT: dropped `@[expose]`, dropped `public`

/-- The function `ψT`, obtained from `ψI` by the slash action of `T` (weight `-2`). -/
def ψT : ℍ → ℂ := ψI ∣[-2] T  -- PORT: dropped `@[expose]`, dropped `public`

/-- The function `ψS`, obtained from `ψI` by the slash action of `S` (weight `-2`). -/
def ψS : ℍ → ℂ := ψI ∣[-2] S  -- PORT: dropped `@[expose]`, dropped `public`

/-- Extend `ψI` to a function on `ℂ`, defined as `0` outside the upper half-plane.

The prime in `ψI'` indicates this extension-to-`ℂ` convention. -/
def ψI' (z : ℂ) : ℂ := if hz : 0 < z.im then ψI ⟨z, hz⟩ else 0  -- PORT: dropped `@[expose]`, dropped `public`

/-- Extend `ψS` to a function on `ℂ`, defined as `0` outside the upper half-plane.

The prime in `ψS'` indicates this extension-to-`ℂ` convention. -/
def ψS' (z : ℂ) : ℂ := if hz : 0 < z.im then ψS ⟨z, hz⟩ else 0  -- PORT: dropped `@[expose]`, dropped `public`

/-- Extend `ψT` to a function on `ℂ`, defined as `0` outside the upper half-plane.

The prime in `ψT'` indicates this extension-to-`ℂ` convention. -/
def ψT' (z : ℂ) : ℂ := if hz : 0 < z.im then ψT ⟨z, hz⟩ else 0  -- PORT: dropped `@[expose]`, dropped `public`

end defs

section eq

/- It is possible to express ψI, ψT, ψS in terms of `H`-functions directly. -/

/- We first prove some auxiliary results. -/

section aux

lemma z_plus_one_nonzero (z : ℍ) : (z + 1 : ℂ) ≠ 0 := by
  intro hz
  exact (lt_irrefl (0 : ℝ)) (by simpa [hz] using (by simpa using z.2 : 0 < (z + 1 : ℂ).im))

lemma slashS (z : ℍ) (F : ℍ → ℂ) : (F ∣[(2 : ℤ)] (S)) (z) =
    F (S • z) * (z : ℂ) ^ (-2 : ℤ) := by
  rw [SL_slash_apply, ModularGroup.denom_S]

/-- Slash-action formula for `S` in weight `-2`.

The prime in `slashS'` indicates the `k = -2` specialization (compare `slashS`). -/
lemma slashS' (z : ℍ) (F : ℍ → ℂ) : (F ∣[(-2 : ℤ)] (S)) (z) =  -- PORT: dropped `public`
    F (S • z) * (z : ℂ) ^ (2 : ℕ) := by
  rw [SL_slash_apply, ModularGroup.denom_S]; simp [zpow_two, pow_two]

lemma slashS'' (z : ℍ) (F : ℍ → ℂ) : F (S • z) =
    (F ∣[(2 : ℤ)] (S)) (z) * (z : ℂ) ^ (2 : ℕ) := by
  simpa [mul_assoc, _root_.zpow_neg, zpow_two, pow_two, UpperHalfPlane.ne_zero z] using
    congrArg (fun w => w * (z : ℂ) ^ (2 : ℕ)) (slashS z F).symm

lemma slashT (z : ℍ) (F : ℍ → ℂ) : ((F) ∣[(2 : ℤ)] (T)) (z) = (F) (T • z) := by
  rw [SL_slash_apply]; simp [ModularGroup.denom_apply, ModularGroup.coe_T]

lemma slashT' (z : ℍ) (F : ℍ → ℂ) : ((F) ∣[(-2 : ℤ)] (T)) (z) =  (F) (T • z) := by
  rw [SL_slash_apply]; simp [ModularGroup.denom_apply, ModularGroup.coe_T]
 -- no need for slashT'', as ← slashT already fulfils that role

-- the following statements will be applied of F = H₂, H₃, H₄ or (H₃+H₄)/H₂^2
lemma slashST (z : ℍ) (F : ℍ → ℂ) : ((F) ∣[(2 : ℤ)] (S * T)) (z) =
    F ((S * T) • z ) * (z + 1 : ℂ) ^ (-2 : ℤ) := by
  rw [SL_slash_apply, ModularGroup.denom_apply]
  simp [ModularGroup.S_mul_T]

/-- Slash-action formula for `S * T` in weight `-2`.

The prime in `slashST'` indicates the `k = -2` specialization (compare `slashST`). -/
lemma slashST' (z : ℍ) (F : ℍ → ℂ) : ((F) ∣[(-2 : ℤ)] (S * T)) (z) =  -- PORT: dropped `public`
    F ((S * T) • z ) * (z + 1 : ℂ) ^ (2 : ℕ) := by
  rw [SL_slash_apply, ModularGroup.denom_apply]
  simp [ModularGroup.S_mul_T, zpow_two, pow_two]

lemma slashST'' (z : ℍ) (F : ℍ → ℂ) : F ((S * T) • z) =
    (F ∣[(2 : ℤ)] (S * T)) (z) * (z + 1 : ℂ) ^ 2 := by
  simpa [mul_assoc, _root_.zpow_neg, zpow_two, pow_two, z_plus_one_nonzero z] using
    congrArg (fun w => w * (z + 1 : ℂ) ^ (2 : ℕ)) (slashST z F).symm

end aux

/- We can now prove the main results of this section. Namely Lemma 7.16 in the blueprint -/

/-- Explicit formula for `ψI` in terms of the Jacobi theta functions `H₂`, `H₃`, and `H₄`. -/
lemma ψI_eq :  -- PORT: dropped `public`
    ψI = 128 • ((H₃_MF + H₄_MF) / (H₂_MF ^ 2) + (H₄_MF - H₂_MF) / H₃_MF ^ 2) := by
  rw [ψI, h]
  conv_rhs => rw [smul_add]
  conv_lhs => rw [sub_eq_add_neg, smul_div_assoc 128 (⇑H₃_MF + ⇑H₄_MF) (⇑H₂_MF ^ 2)]
  simp only [Int.reduceNeg, add_right_inj]
  ext z
  rw [Pi.neg_apply, slashST']
  have rewriting (z : ℍ) (F2 F3 F4 : ℍ → ℂ) : (128 • ((F3 + F4) / (F2 ^ 2))) ((S * T) • z) =
      128 • ((F3 ((S * T) • z) + F4 ((S * T) • z)) / ((F2 ((S * T) • z)) ^ 2)) := by
    simp only [nsmul_eq_mul, Nat.cast_ofNat, sl_moeb, map_mul, Pi.div_apply, Pi.add_apply,
      Pi.mul_apply, Pi.ofNat_apply, Pi.pow_apply]
  rw [rewriting, slashST'' z ⇑H₂_MF, slashST'' z ⇑H₃_MF, slashST'' z ⇑H₄_MF]
  have hh2 : (H₂_MF : ℍ → ℂ) = H₂ := rfl
  have hh3 : (H₃_MF : ℍ → ℂ) = H₃ := rfl
  have hh4 : (H₄_MF : ℍ → ℂ) = H₄ := rfl
  rw [hh2 , hh3, hh4]
  rw [slash_mul, slash_mul, slash_mul, H₂_S_action, H₃_S_action, H₄_S_action,
    SlashAction.neg_slash, SlashAction.neg_slash, SlashAction.neg_slash, H₂_T_action,
    H₃_T_action, H₄_T_action, neg_neg, ← add_mul]
  nth_rw 2 [pow_two]
  have z_plus_one_squared_nonzero (z : ℍ) : (z + 1 : ℂ) ^ 2 ≠ 0 := by
    rw [pow_two, mul_self_ne_zero]
    exact z_plus_one_nonzero (z : ℍ)
  rw [← mul_assoc, mul_div_mul_comm, div_self (z_plus_one_squared_nonzero z), mul_one]
  nth_rw 2 [mul_comm]
  rw [← mul_assoc, ← pow_two, ← div_div, smul_mul_assoc, div_mul_comm,
    div_self (z_plus_one_squared_nonzero z), one_mul, ← neg_nsmul, neg_div', add_comm ]
  simp only [Pi.neg_apply, neg_add_rev, neg_neg, even_two, Even.neg_pow, nsmul_eq_mul,
    Nat.cast_ofNat, Pi.smul_apply, Pi.div_apply, Pi.sub_apply, Pi.pow_apply, mul_eq_mul_left_iff,
    OfNat.ofNat_ne_zero, or_false]
  rw [sub_eq_add_neg]
-- this completes the proof of ψI_eq

/-- Explicit formula for `ψT` in terms of the Jacobi theta functions `H₂`, `H₃`, and `H₄`. -/
lemma ψT_eq :  -- PORT: dropped `public`
    ψT = 128 * ((H₃_MF + H₄_MF) / (H₂_MF ^ 2) + (H₂_MF + H₃_MF) / H₄_MF ^ 2) := by
  rw [ψT, ψI_eq]
  ext z
  rw [slashT']
  simp only [Pi.smul_apply, Pi.add_apply, Pi.div_apply, Pi.pow_apply, Pi.sub_apply, smul_add,
    nsmul_eq_mul, Nat.cast_ofNat, Pi.mul_apply, Pi.ofNat_apply]
  rw [← slashT z ⇑H₂_MF, ← slashT z ⇑H₃_MF, ← slashT z ⇑H₄_MF]
  rw [show (H₂_MF : ℍ → ℂ) = H₂ from rfl, show (H₃_MF : ℍ → ℂ) = H₃ from rfl,
    show (H₄_MF : ℍ → ℂ) = H₄ from rfl, H₂_T_action, H₃_T_action, H₄_T_action]
  simp [← mul_add, add_comm (H₄ z) (H₃ z), add_comm (H₃ z) (H₂ z)]
-- proof of ψT_eq complete.

-- there was a typo in the blueprint, thats why we first formalized the following version of ψS_eq
-- here is the description that can be found in Maryna's paper.
/-- A first explicit formula for `ψS` in terms of `H₂`, `H₃`, and `H₄`.

The prime in `ψS_eq'` indicates that this is a variant expression for `ψS` (used for comparison
with external references). -/
lemma ψS_eq' :  -- PORT: dropped `public`
    ψS = 128 * ((H₄_MF - H₂_MF) / (H₃_MF ^ 2) - (H₂_MF + H₃_MF) / H₄_MF ^ 2) := by
  rw [ψS, ψI_eq]
  ext z
  rw [slashS']
  simp only [Pi.smul_apply, Pi.add_apply, Pi.div_apply, Pi.pow_apply,
    Pi.sub_apply, smul_add, nsmul_eq_mul, Nat.cast_ofNat, Pi.mul_apply, Pi.ofNat_apply]
  rw [slashS'' z ⇑H₂_MF, slashS'' z ⇑H₃_MF, slashS'' z ⇑H₄_MF]
  have hh2 : (H₂_MF : ℍ → ℂ) = H₂ := rfl
  have hh3 : (H₃_MF : ℍ → ℂ) = H₃ := rfl
  have hh4 : (H₄_MF : ℍ → ℂ) = H₄ := rfl
  rw [hh2 , hh3, hh4, H₂_S_action, H₃_S_action, H₄_S_action]
  have z_square_nonzero : (z : ℂ) ^ 2 ≠ 0 := by
    rw [pow_two, mul_self_ne_zero]
    exact ne_zero z
  rw [← add_mul, ← sub_mul, ← mul_add, mul_assoc, add_mul]
  nth_rw 2 [pow_two]
  rw [mul_assoc]
  nth_rw 5 [mul_comm]
  rw [← mul_assoc, ← mul_assoc, div_mul, ← mul_div_assoc',  ← mul_div_assoc',
    div_self z_square_nonzero, mul_one]
  nth_rw 3 [mul_comm]
  rw [← div_div, mul_div, div_self z_square_nonzero, mul_one, add_comm]
  nth_rw 2 [pow_two]
  rw [mul_assoc]
  nth_rw 5 [mul_comm]
  rw [← mul_assoc, ← mul_assoc, div_mul, ← mul_div_assoc',  ← mul_div_assoc',
    div_self z_square_nonzero, mul_one]
  nth_rw 3 [mul_comm]
  rw [← div_div, mul_div, div_self z_square_nonzero, mul_one]
  simp only [Pi.neg_apply, sub_neg_eq_add, mul_neg, neg_mul, neg_neg, mul_eq_mul_left_iff,
    OfNat.ofNat_ne_zero, or_false]
  ring
-- proof of ψS_eq' complete.

/-- A rearranged explicit formula for `ψS`, derived from `ψS_eq'`. -/
lemma ψS_eq :  -- PORT: dropped `public`
    ψS = 128 * (- ((H₂_MF + H₃_MF) / H₄_MF ^ 2) - (H₂_MF - H₄_MF) / (H₃_MF ^ 2)) := by
  rw [ψS_eq', sub_eq_add_neg (H₄_MF : ℍ → ℂ), add_comm (H₄_MF : ℍ → ℂ) _,
    ← sub_neg_eq_add, ← neg_sub', neg_div, ← neg_add', add_comm, neg_add']

/-- Decomposition of `ψI` as the sum `ψT + ψS`. -/
lemma ψI_eq_add_ψT_ψS : ψI = ψT + ψS := by  -- PORT: dropped `public`
  ext z
  simp [ψI_eq, ψT_eq, ψS_eq, sub_eq_add_neg]
  ring

end eq

section rels

/-- Modular relation: `ψT ∣[-2] T = ψI`. -/
lemma ψT_slash_T : ψT ∣[-2] T = ψI := by  -- PORT: dropped `public`
  ext z
  rw [ψT_eq, ψI_eq, slashT']
  simp only [Pi.mul_apply, Pi.ofNat_apply, Pi.add_apply, Pi.div_apply, Pi.pow_apply, Pi.smul_apply,
    Pi.sub_apply, smul_add, nsmul_eq_mul, Nat.cast_ofNat]
  rw [← slashT z ⇑H₂_MF, ← slashT z ⇑H₃_MF, ← slashT z ⇑H₄_MF]
  rw [show (H₂_MF : ℍ → ℂ) = H₂ from rfl, show (H₃_MF : ℍ → ℂ) = H₃ from rfl,
    show (H₄_MF : ℍ → ℂ) = H₄ from rfl, H₂_T_action, H₃_T_action, H₄_T_action]
  simp [← mul_add, add_comm (H₄ z) (H₃ z), add_comm  (- (H₂ z)) (H₄ z), sub_eq_add_neg]
-- proof of ψT_slash_T complete.

/-- Modular relation: `ψS ∣[-2] S = ψI`. -/
lemma ψS_slash_S : ψS ∣[-2] S = ψI := by  -- PORT: dropped `public`
  have hk : Even (-2 : ℤ) := ⟨-1, by ring⟩
  rw [ψS, ← slash_mul, ModularGroup.modular_S_sq]
  norm_num
-- proof of ψS_slash_S complete

/-- Modular relation: `ψS ∣[-2] (S * T) = ψT`. -/
lemma ψS_slash_ST : ψS ∣[-2] (S * T) = ψT := by  -- PORT: dropped `public`
  have hk : Even (-2 : ℤ) := ⟨-1, by ring⟩
  rw [ψS, ψT, ← slash_mul, ← mul_assoc, ModularGroup.modular_S_sq]
  simp [hk]

/-- Modular relation: `ψS ∣[-2] T = -ψS`. -/
lemma ψS_slash_T : ψS ∣[-2] T = -ψS := by  -- PORT: dropped `public`
  ext z
  rw [ψS_eq', slashT']
  simp only [Pi.mul_apply, Pi.add_apply, Pi.div_apply, Pi.pow_apply, Pi.sub_apply]
  rw [← slashT z ⇑H₂_MF, ← slashT z ⇑H₃_MF, ← slashT z ⇑H₄_MF]
  rw [show (H₂_MF : ℍ → ℂ) = H₂ from rfl, show (H₃_MF : ℍ → ℂ) = H₃ from rfl,
    show (H₄_MF : ℍ → ℂ) = H₄ from rfl, H₂_T_action, H₃_T_action, H₄_T_action]
  simp [sub_eq_add_neg, add_comm]
  ring
-- proof of ψS_slash_T complete

/-- Modular relation: `ψT ∣[-2] S = -ψT`. -/
lemma ψT_slash_S : ψT ∣[-2] S = -ψT := by  -- PORT: dropped `public`
  ext z
  rw [ψT_eq, slashS']
  simp only [Pi.mul_apply, Pi.ofNat_apply, Pi.add_apply, Pi.div_apply,
    Pi.pow_apply, Pi.neg_apply]
  rw [slashS'' z ⇑H₂_MF, slashS'' z ⇑H₃_MF, slashS'' z ⇑H₄_MF]
  rw [show (H₂_MF : ℍ → ℂ) = H₂ from rfl, show (H₃_MF : ℍ → ℂ) = H₃ from rfl,
    show (H₄_MF : ℍ → ℂ) = H₄ from rfl, H₂_S_action, H₃_S_action, H₄_S_action]
  simp only [Pi.neg_apply, neg_mul, even_two, Even.neg_pow]
  have z_square_nonzero : (z : ℂ) ^ 2 ≠ 0 := by
    rw [pow_two, mul_self_ne_zero]
    exact ne_zero z
  rw [mul_assoc, ← neg_add, ← add_mul, add_mul]
  nth_rw 2 [pow_two]
  rw [mul_assoc]
  nth_rw 5 [mul_comm]
  rw [← mul_assoc, ← mul_assoc, neg_div, ← mul_div, ← div_div, div_right_comm, mul_div,
    div_self z_square_nonzero, mul_one, neg_mul,  ← div_div, div_mul, ← pow_two,
    div_self z_square_nonzero, div_one]
  rw[← neg_add, ← neg_div', neg_mul, add_comm, ← add_mul]
  nth_rw 2 [pow_two]
  rw [← mul_assoc]
  nth_rw 6 [mul_comm]
  rw [div_mul]
  nth_rw 2 [← mul_div]
  rw [div_self z_square_nonzero, mul_one, mul_assoc, ← pow_two, ← mul_div, ← div_div,
    mul_div, div_self z_square_nonzero, mul_one, ← sub_eq_add_neg, ← neg_add', mul_neg]
  nth_rw 2 [add_comm]
  nth_rw 3 [add_comm]
-- proof of ψT_slash_S complete

/-- Modular relation: `ψI ∣[-2] (T * S) = -ψT`. -/
lemma ψI_slash_TS : ψI ∣[-2] (T * S) = -ψT := by  -- PORT: dropped `public`
  ext z
  simpa [ψT, ← slash_mul] using congrArg (fun f => f z) (ψT_slash_S : ψT ∣[-2] S = -ψT)

/-- Modular relation: `ψS ∣[-2] (S * T * S) = -ψT`. -/
lemma ψS_slash_STS : ψS ∣[-2] (S * T * S) = -ψT := by  -- PORT: dropped `public`
  ext z
  rw [slash_mul, slash_mul, ψS_slash_S]
  simpa [ψT] using congrArg (fun f => f z) (ψT_slash_S : ψT ∣[-2] S = -ψT)

/-- Modular relation: `ψS ∣[-2] (T * S * T * S) = ψT`. -/
lemma ψS_slash_TSTS : ψS ∣[-2] (T * S * T * S) = ψT := by  -- PORT: dropped `public`
  ext z
  rw [slash_mul, slash_mul, slash_mul, ψS_slash_T, neg_slash, ψS_slash_S, neg_slash, ← ψT,
    neg_slash, ψT_slash_S]
  simp

end rels

end SPPort  -- PORT: see the namespace line
