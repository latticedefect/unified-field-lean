import Vendor.Whole.Dec31.ThesisCh5.GoldenSurface
import Vendor.Whole.Dec30.OpenEnd.Rounds
import Vendor.Whole.Dec30.OneRule.GoldenPlane
import Vendor.Whole.Dec30.GoldenTwists.NoPoints

/-!
# The step that does not turn back is the Frobenius of the golden curve

Frobenius adds and multiplies: `α + β = a`, `αβ = q`. On the golden plane of the network at 167 a Hecke operator `T_q` is a number `z` of `ℤ[φ]` (`RH.ThesisCh5.GoldenSurface.golden_of_commute`), and that number is only the sum. The product comes from the walk:
`RH.OpenEnd.transfer q T` is the step that remembers where it came from and never turns straight back, and `q` is the number of ways it has left.

**What the tree had**, used by name: `goldenRep : ℤ[φ] → M₂(ℤ)`, `det_goldenRep` (its determinant is the norm), `OnGoldenZ`, `onGoldenZ_iff`, `onGoldenZ_unique`, `hecke_elements`, `index_one` (`GoldenSurface`); `transfer`, `det_one_sub_transfer` (`RH.OpenEnd`); `RH.OneRule.golden_commutant`;
the golden curve `y² + (x³ + x + 1) y = x⁵ − x² − x − 1` (`RH.GoldenTwists.fC`, `hC`). Its point counts at 2 to 13 are in `.lake/ym_gap/YMGap/GoldenCurve.lean`, `GoldenJacobian.lean`, which is no library of this build; the two smallest are counted again here. The Frobenius polynomial
at 2, `X⁴ + X³ + 3X² + 2X + 4`, was a Sage output (`136_icosian_basechange_167.txt`).

* **`frobenius_norm`**: for every `z ∈ ℤ[φ]`, every `q` and `u`, `det(1 − u · transfer q z)` is the norm of `1 + q u² − u z`. `frobenius_quartic`: written out, `1 − t u + (2q + N) u² − q t u³ + q² u⁴`, with the trace `t` and the norm `N` of `z`.
* **`carries`**: if `T` acts on the golden plane as `z`, the walk of `T` on two copies of the plane is the walk of `z`. So this is a part of the walk on the network itself.
* **`count_is_norm`**: if a curve of genus two has over the fields of `q` and `q²` elements the numbers of points `N₁`, `N₂` that go with `z`, then `N₁² + N₂ = 2 (norm(q + 1 − z) + q)`. The classical number of points of its Jacobian is `(N₁² + N₂)/2 − q`: it is the norm of `q + 1 − z`, that is `det(1 − transfer q z)`.
* **`curve_at_two`**, **`curve_at_three`**: the golden curve has 4 and 10 points over `𝔽₂` and `𝔽₄`, 5 and 19 over `𝔽₃` and `𝔽₉`, and these go with the network's `T₂ = −φ` and `T₃ = φ − 1`.
* **`numbers`**: the norm of `q + 1 − T_q` is `11, 19, 49, 109, 144, 271` at `2, 3, 5, 7, 11, 13`. **The 144 at 11 is the norm of 12**, because `T₁₁` is zero on the plane. Nothing joins it to the 144 of `144 − 7`.
* **`only_the_step`**: a whole matrix that commutes with the step at 2 acts on the golden plane as exactly one `z ∈ ℤ[φ]`. This is `GoldenSurface.golden_commutant` without its condition that the matrix also commutes with Frobenius, by `RH.OneRule.golden_commutant`.

**What it teaches.** What the network lacks beside the curve is not data: the sum is the operator, and the product is the rule not to go straight back.

**What it is not.** The Jacobian, or its number of points as a theorem about a group: that is the classical formula from `N₁` and `N₂`, used as it stands. That the curve belongs to the newform at every prime (Eichler and Shimura) is not in the tree.

**Triviality check.** `frobenius_norm` is the Schur complement and `det_goldenRep`; `count_is_norm` is Newton's identity; the counts are finite.
-/

set_option autoImplicit false

namespace RH.NightMatter.GoldenFrobenius

open Matrix RH.OpenEnd RH.Connect.BrandtGolden RH.ThesisCh5.GoldenSurface
open RH.ThesisCh7.GoldenPID (Zφ norm_apply)

/-! ## The walk of a golden number -/

/-- **The walk that does not turn back has the norm for its determinant.** -/
theorem frobenius_norm (q u : ℤ) (z : Zφ) : (1 - u • transfer q (goldenRep z)).det = ((1 + q * u ^ 2) • (1 : Zφ) - u • z).norm := by
  rw [det_one_sub_transfer, ← det_goldenRep, map_sub, map_zsmul, map_zsmul, map_one]

/-- The trace of a golden number, the sum of it and its conjugate. -/
def tr (z : Zφ) : ℤ := 2 * z.re + z.im

theorem parts (c u : ℤ) (z : Zφ) : (c • (1 : Zφ) - u • z).re = c - u * z.re ∧ (c • (1 : Zφ) - u • z).im = -(u * z.im) := by
  constructor
  · rw [QuadraticAlgebra.re_sub, QuadraticAlgebra.re_smul, QuadraticAlgebra.re_smul, QuadraticAlgebra.re_one, smul_eq_mul, smul_eq_mul, mul_one]
  · rw [QuadraticAlgebra.im_sub, QuadraticAlgebra.im_smul, QuadraticAlgebra.im_smul, QuadraticAlgebra.im_one, smul_eq_mul, smul_eq_mul, mul_zero, zero_sub]

/-- The norm of `c − u z`. -/
theorem norm_line (c u : ℤ) (z : Zφ) : (c • (1 : Zφ) - u • z).norm = c ^ 2 - c * u * tr z + u ^ 2 * z.norm := by
  rw [norm_apply, norm_apply, (parts c u z).1, (parts c u z).2, tr]; ring

theorem norm_line_one (c : ℤ) (z : Zφ) : (c • (1 : Zφ) - z).norm = c ^ 2 - c * tr z + z.norm := by
  have h := norm_line c 1 z
  rw [one_smul] at h
  rw [h]; ring

/-- Written out. -/
theorem frobenius_quartic (q u : ℤ) (z : Zφ) :
    (1 - u • transfer q (goldenRep z)).det = 1 - tr z * u + (2 * q + z.norm) * u ^ 2 - q * tr z * u ^ 3 + q ^ 2 * u ^ 4 := by
  rw [frobenius_norm, norm_line]; ring

/-- **The number at `u = 1`** is the norm of `q + 1 − z`. -/
theorem at_one (q : ℤ) (z : Zφ) : (1 - transfer q (goldenRep z)).det = ((q + 1) • (1 : Zφ) - z).norm := by
  have h := frobenius_norm q 1 z
  rw [one_smul, one_smul, one_pow, mul_one, add_comm] at h
  exact h

/-- The step at 2 is `−φ`. -/
theorem step_two : goldenRep (-QuadraticAlgebra.omega) = goldBlock := by
  rw [goldenRep_entries]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [goldBlock]

/-- The Frobenius polynomial at 2, read backwards. -/
theorem quartic_two (u : ℤ) : (1 - u • transfer 2 goldBlock).det = 1 + u + 3 * u ^ 2 + 2 * u ^ 3 + 4 * u ^ 4 := by
  have t : tr (-QuadraticAlgebra.omega) = -1 := by simp [tr]
  have n : (-QuadraticAlgebra.omega : Zφ).norm = -1 := by rw [norm_apply]; simp
  rw [← step_two, frobenius_quartic, t, n]; ring

/-! ## It is a part of the walk on the network -/

/-- The golden plane, as columns. -/
def plane : Matrix (Fin 15) (Fin 2) ℤ := Matrix.of fun i j => if j = 0 then gold1 i else gold2 i

theorem plane_acts {T : Matrix (Fin 15) (Fin 15) ℤ} {z : Zφ} (h : OnGoldenZ T z) : T * plane = plane * goldenRep z := by
  obtain ⟨h1, h2⟩ := (onGoldenZ_iff T z).1 h
  ext i j
  have c : (T * plane) i j = (T *ᵥ fun k => plane k j) i := rfl
  rw [c, goldenRep_entries, Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases j
  · have e : (fun k => plane k ((fun i => i) ⟨0, by norm_num⟩)) = gold1 := by funext k; simp [plane]
    rw [e, h1]; simp [plane]; ring
  · have e : (fun k => plane k ((fun i => i) ⟨1, by norm_num⟩)) = gold2 := by funext k; simp [plane]
    rw [e, h2]; simp [plane]; ring

/-- **The walk of an operator of the network, on two copies of the golden plane, is the walk of its golden number.** -/
theorem carries {T : Matrix (Fin 15) (Fin 15) ℤ} {z : Zφ} (h : OnGoldenZ T z) (q : ℤ) :
    transfer q T * fromBlocks plane 0 0 plane = fromBlocks plane 0 0 plane * transfer q (goldenRep z) := by
  rw [transfer, transfer, fromBlocks_multiply, fromBlocks_multiply, plane_acts h]
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.neg_mul, Matrix.mul_neg, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, smul_zero, neg_zero]

/-- **What commutes with the step at 2 is one golden number on the plane**, with no condition on Frobenius. -/
theorem only_the_step (T : Matrix (Fin 15) (Fin 15) ℤ) (hT : T * brandt167 = brandt167 * T) : ∃! z : Zφ, OnGoldenZ T z := by
  obtain ⟨m, n, h1, h2⟩ := RH.OneRule.golden_commutant T hT
  have h : OnGoldenZ T ⟨m, -n⟩ := by
    unfold OnGoldenZ RH.ThesisCh4.HeckeLadder.OnGolden
    simp only [neg_neg]
    exact ⟨h1, h2⟩
  exact ⟨_, h, fun _ hw => onGoldenZ_unique hw h⟩

/-! ## The curve -/

/-- **The two counts of a curve of genus two give the norm**: with `N₁ = q + 1 − tr z` and `N₂ = q² + 1 − (tr z² − 4q)`. -/
theorem count_is_norm {q N₁ N₂ : ℤ} {z : Zφ} (h1 : N₁ = q + 1 - tr z) (h2 : N₂ = q ^ 2 + 1 - (tr (z * z) - 4 * q)) :
    N₁ ^ 2 + N₂ = 2 * (((q + 1) • (1 : Zφ) - z).norm + q) := by
  rw [h1, h2, norm_line_one, norm_apply, tr, tr, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul]; ring

/-- The golden curve over any commutative ring. -/
def onCurve {F : Type*} [CommRing F] (x y : F) : Prop := y ^ 2 + (x ^ 3 + x + 1) * y = x ^ 5 - x ^ 2 - x - 1

/-- It is the curve of `RH.GoldenTwists`. -/
theorem onCurve_int (x y : ℤ) : onCurve x y ↔ y ^ 2 + RH.GoldenTwists.hC x * y = RH.GoldenTwists.fC x := Iff.rfl

instance {F : Type*} [CommRing F] [DecidableEq F] (x y : F) : Decidable (onCurve x y) := inferInstanceAs (Decidable (_ = _))

/-- Its number of points over a field whose elements are `e k`, with the two at infinity. -/
def points {F ι : Type*} [CommRing F] [DecidableEq F] [Fintype ι] (e : ι → F) : ℤ :=
  ((Finset.univ : Finset (ι × ι)).filter fun p => onCurve (e p.1) (e p.2)).card + 2

/-- The field of four elements, `ω² = 1 + ω`. -/
abbrev F4 := QuadraticAlgebra (ZMod 2) 1 1

/-- The field of nine elements, `i² = −1`. -/
abbrev F9 := QuadraticAlgebra (ZMod 3) (-1) 0

/-- They are fields: the two polynomials have no root. -/
theorem fields : (∀ r : ZMod 2, r ^ 2 ≠ 1 + 1 * r) ∧ ∀ r : ZMod 3, r ^ 2 ≠ -1 + 0 * r := by decide

theorem points_two : points (id : ZMod 2 → ZMod 2) = 4 := by decide +kernel
theorem points_four : points (fun p : ZMod 2 × ZMod 2 => (⟨p.1, p.2⟩ : F4)) = 10 := by decide +kernel
theorem points_three : points (id : ZMod 3 → ZMod 3) = 5 := by decide +kernel
theorem points_nine : points (fun p : ZMod 3 × ZMod 3 => (⟨p.1, p.2⟩ : F9)) = 19 := by decide +kernel

/-- **At 2 the curve's points are the network's step**: `T₂ = −φ` on the plane, the counts 4 and 10 are those that go with it, and the walk has determinant `11 = (4² + 10)/2 − 2`. -/
theorem curve_at_two :
    let z : Zφ := -QuadraticAlgebra.omega
    OnGoldenZ brandt167 z ∧ points (id : ZMod 2 → ZMod 2) = 2 + 1 - tr z ∧ points (fun p : ZMod 2 × ZMod 2 => (⟨p.1, p.2⟩ : F4)) = 2 ^ 2 + 1 - (tr (z * z) - 4 * 2) ∧
      (1 - transfer 2 (goldenRep z)).det = 11 := by
  refine ⟨index_one.1, ?_, ?_, ?_⟩
  · rw [points_two]; simp [tr]
  · rw [points_four]; simp [tr]
  · rw [at_one, norm_line_one, norm_apply]; simp [tr]

/-- **At 3 as well**: `T₃ = φ − 1`, the counts 5 and 19, and `19 = (5² + 19)/2 − 3`. -/
theorem curve_at_three :
    let z : Zφ := ⟨-1, 1⟩
    OnGoldenZ RH.ThesisCh4.HeckeLadder.B3 z ∧ points (id : ZMod 3 → ZMod 3) = 3 + 1 - tr z ∧ points (fun p : ZMod 3 × ZMod 3 => (⟨p.1, p.2⟩ : F9)) = 3 ^ 2 + 1 - (tr (z * z) - 4 * 3) ∧
      (1 - transfer 3 (goldenRep z)).det = 19 := by
  refine ⟨hecke_elements.1, ?_, ?_, ?_⟩
  · rw [points_three]; simp [tr]
  · rw [points_nine]; simp [tr]
  · rw [at_one, norm_line_one, norm_apply]; simp [tr]

/-- **The norms of `q + 1 − T_q`** on the golden plane, at `5, 7, 11, 13`. At 11 the operator is zero there, and the number is the norm of 12. -/
theorem numbers :
    (OnGoldenZ RH.ThesisCh4.HeckeLadder.B5 ⟨-1, 0⟩ ∧ (1 - transfer 5 (goldenRep ⟨-1, 0⟩)).det = 49) ∧
      (OnGoldenZ RH.ThesisCh4.HeckeLadder.B7 ⟨-2, -1⟩ ∧ (1 - transfer 7 (goldenRep ⟨-2, -1⟩)).det = 109) ∧
      (OnGoldenZ RH.ThesisCh4.HeckeLadder.B11 0 ∧ (1 - transfer 11 (goldenRep 0)).det = (12 : Zφ).norm ∧ (12 : Zφ).norm = 144) ∧
      (OnGoldenZ RH.ThesisCh4.HeckeLadder.B13 ⟨-3, 1⟩ ∧ (1 - transfer 13 (goldenRep ⟨-3, 1⟩)).det = 271) := by
  obtain ⟨-, h5, h7, h11, h13⟩ := hecke_elements
  have n12 : (12 : Zφ).norm = 144 := by
    have e : (12 : Zφ) = (12 : ℤ) • (1 : Zφ) - 0 := by rw [sub_zero, zsmul_one, Int.cast_ofNat]
    rw [e, norm_line_one, norm_apply]; simp [tr]
  refine ⟨⟨h5, ?_⟩, ⟨h7, ?_⟩, ⟨h11, ?_, n12⟩, ⟨h13, ?_⟩⟩
  · rw [at_one, norm_line_one, norm_apply]; simp [tr]
  · rw [at_one, norm_line_one, norm_apply]; simp [tr]
  · rw [at_one, n12, norm_line_one, norm_apply]; simp [tr]
  · rw [at_one, norm_line_one, norm_apply]; simp [tr]

end RH.NightMatter.GoldenFrobenius

#print axioms RH.NightMatter.GoldenFrobenius.frobenius_norm
#print axioms RH.NightMatter.GoldenFrobenius.frobenius_quartic
#print axioms RH.NightMatter.GoldenFrobenius.quartic_two
#print axioms RH.NightMatter.GoldenFrobenius.carries
#print axioms RH.NightMatter.GoldenFrobenius.only_the_step
#print axioms RH.NightMatter.GoldenFrobenius.count_is_norm
#print axioms RH.NightMatter.GoldenFrobenius.curve_at_two
#print axioms RH.NightMatter.GoldenFrobenius.curve_at_three
#print axioms RH.NightMatter.GoldenFrobenius.numbers
