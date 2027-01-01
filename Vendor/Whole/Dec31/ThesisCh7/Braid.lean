import Mathlib
import Vendor.Whole.Dec31.ComputableEq.ComputableEq

/-!
# Chapter 7 §7.2.9: the braid group `B₃` and the modular group

Thesis chapter 7 (September text); work list `dag/plans/2026-12-31_thesis_ch7_lean_todo.md`, item 57.

The chapter cites `B₃/Z(B₃) ≅ PSL(2, ℤ)` (Bilson-Thompson's helons; "colour is the order-3 generator"). Here:

* **In any group with the braid relation** `aba = bab`, `(aba)² = (ab)³`, and `(ab)³` commutes with `a` and `b`
  (`braid_square`, `braid_central`): the chapter's Sage check `(σ₁σ₂σ₁)² = (σ₁σ₂)³`, and the centre's generator.
* **`B₃` is the group on two generators with the braid relation** (`B3`, a `PresentedGroup`), and `σ₁ ↦ T = [[1, 1], [0, 1]]`,
  `σ₂ ↦ [[1, 0], [−1, 1]]` is a **surjective** homomorphism `B₃ → SL(2, ℤ)` (`toSL2`, `toSL2_surjective`, from Mathlib's
  `SL2Z_generators`), sending `σ₁σ₂σ₁` to `S` (up to sign) and the central `(σ₁σ₂)³` to `−1`. So `B₃` maps onto `PSL(2, ℤ)`
  with the centre's generator going to the identity.

**Not here.** That the kernel of `B₃ → PSL(2, ℤ)` is exactly the centre (this needs the presentation
`PSL(2, ℤ) = ℤ/2 ∗ ℤ/3`, which Mathlib does not have).
-/

namespace RH.ThesisCh7.Braid

open Matrix

/-- **`(aba)² = (ab)³`** from the braid relation. -/
theorem braid_square {G : Type*} [Group G] {a b : G} (h : a * b * a = b * a * b) :
    (a * b * a) ^ 2 = (a * b) ^ 3 := by
  calc (a * b * a) ^ 2 = (a * b * a) * (a * b * a) := sq _
    _ = (a * b * a) * (b * a * b) := by rw [← h]
    _ = (a * b) ^ 3 := by simp only [pow_succ, pow_zero, one_mul, mul_assoc]

/-- **`(ab)³` is central**: it commutes with `a` and with `b`. -/
theorem braid_central {G : Type*} [Group G] {a b : G} (h : a * b * a = b * a * b) :
    (a * b) ^ 3 * a = a * (a * b) ^ 3 ∧ (a * b) ^ 3 * b = b * (a * b) ^ 3 := by
  -- `Δ = aba` swaps `a` and `b` by conjugation.
  have hΔa : (a * b * a) * a = b * (a * b * a) := by
    calc (a * b * a) * a = a * b * (a * a) := by group
      _ = b * (a * b * a) := by
        have : a * b * a * a = b * a * b * a := by rw [h]
        calc a * b * (a * a) = a * b * a * a := by group
          _ = b * a * b * a := this
          _ = b * (a * b * a) := by group
  have hΔb : (a * b * a) * b = a * (a * b * a) := by
    calc (a * b * a) * b = a * (b * a * b) := by group
      _ = a * (a * b * a) := by rw [h]
  have hsq := braid_square h
  constructor
  · rw [← hsq, sq, mul_assoc, hΔa, ← mul_assoc, hΔb, mul_assoc]
  · rw [← hsq, sq, mul_assoc, hΔb, ← mul_assoc, hΔa, mul_assoc]

/-- The braid relation `σ₁σ₂σ₁ = σ₂σ₁σ₂` as a relator of the free group on `σ₁ = of 0`, `σ₂ = of 1`. -/
def braidRel : FreeGroup (Fin 2) :=
  FreeGroup.of 0 * FreeGroup.of 1 * FreeGroup.of 0 * (FreeGroup.of 1 * FreeGroup.of 0 * FreeGroup.of 1)⁻¹

/-- **The braid group `B₃`.** -/
abbrev B3 := PresentedGroup ({braidRel} : Set (FreeGroup (Fin 2)))

/-- `T = [[1, 1], [0, 1]]`. -/
def tA : SpecialLinearGroup (Fin 2) ℤ := ⟨!![1, 1; 0, 1], by rw [det_fin_two_of]; norm_num⟩
/-- `[[1, 0], [−1, 1]]`. -/
def tB : SpecialLinearGroup (Fin 2) ℤ := ⟨!![1, 0; -1, 1], by rw [det_fin_two_of]; norm_num⟩

/-- The images satisfy the braid relation. -/
theorem images_braid : tA * tB * tA = tB * tA * tB := by decide

/-- **`B₃ → SL(2, ℤ)`**, `σ₁ ↦ T`, `σ₂ ↦ [[1, 0], [−1, 1]]`. -/
def toSL2 : B3 →* SpecialLinearGroup (Fin 2) ℤ :=
  PresentedGroup.toGroup (f := ![tA, tB]) (by
    intro r hr
    rw [Set.mem_singleton_iff] at hr
    subst hr
    simp [braidRel, images_braid])

/-- `σ₁σ₂σ₁ ↦ [[0, 1], [−1, 0]] = S⁻¹ = −S`, and `(σ₁σ₂)³ ↦ −1`. -/
theorem images_S : ((tA * tB * tA : SpecialLinearGroup (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) = !![0, 1; -1, 0] ∧
    (tA * tB) ^ 3 = -1 := by
  constructor <;> decide

/-- **`B₃ → SL(2, ℤ)` is surjective** (Mathlib: `S` and `T` generate `SL(2, ℤ)`). -/
theorem toSL2_surjective : Function.Surjective toSL2 := by
  rw [← MonoidHom.range_eq_top, eq_top_iff, ← SpecialLinearGroup.SL2Z_generators, Subgroup.closure_le]
  have hA : toSL2 (PresentedGroup.of 0) = tA := by simp [toSL2]
  have hB : toSL2 (PresentedGroup.of 1) = tB := by simp [toSL2]
  have hT : ModularGroup.T = tA := by ext i j; fin_cases i <;> fin_cases j <;> simp [ModularGroup.T, tA]
  have hS : ModularGroup.S = (tA * tB * tA)⁻¹ := by
    refine eq_inv_of_mul_eq_one_left ?_
    decide
  intro g hg
  rcases hg with rfl | rfl
  · rw [hS]
    exact ⟨(PresentedGroup.of 0 * PresentedGroup.of 1 * PresentedGroup.of 0)⁻¹, by simp [hA, hB]⟩
  · rw [hT]; exact ⟨PresentedGroup.of 0, hA⟩

/-- **The centre's generator goes to `−1`**: `(σ₁σ₂)³ ↦ −1`, central in `SL(2, ℤ)`; so `B₃ → PSL(2, ℤ)` kills it. -/
theorem centre_image :
    toSL2 ((PresentedGroup.of 0 * PresentedGroup.of 1) ^ 3 : B3) = -1 := by
  have hA : toSL2 (PresentedGroup.of 0) = tA := by simp [toSL2]
  have hB : toSL2 (PresentedGroup.of 1) = tB := by simp [toSL2]
  rw [map_pow, map_mul, hA, hB, images_S.2]

/-- The relation holds in `B₃`, so `(σ₁σ₂)³` is central there (`braid_central`). -/
theorem B3_braid : (PresentedGroup.of 0 * PresentedGroup.of 1 * PresentedGroup.of 0 : B3) =
    PresentedGroup.of 1 * PresentedGroup.of 0 * PresentedGroup.of 1 := by
  have h := PresentedGroup.mk_eq_mk_of_mul_inv_mem (rels := ({braidRel} : Set (FreeGroup (Fin 2))))
    (x := FreeGroup.of 0 * FreeGroup.of 1 * FreeGroup.of 0) (y := FreeGroup.of 1 * FreeGroup.of 0 * FreeGroup.of 1) rfl
  rw [map_mul, map_mul, map_mul, map_mul] at h
  exact h

end RH.ThesisCh7.Braid
