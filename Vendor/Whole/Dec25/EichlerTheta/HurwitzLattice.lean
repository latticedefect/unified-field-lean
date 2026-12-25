import Mathlib
import Vendor.Nov02.DLadderFour
import Vendor.Whole.Dec24.ThetaEveryRank.Weighted

/-!
# The Hurwitz order as an even lattice of `ℝ⁴`, its shells, and the integral norms of its dual

Part B2 of Eichler's link at level 2 (the lattice). `L = √2 · ℌ ⊂ ℝ⁴` for the tree's Hurwitz order.

**Used by name.** The tree's Hurwitz order `RH.DLadder.Four.ℌ` (`Vendor/Nov02/DLadderFour.lean`) with `hq`, `hq_re`,
`hq_imI`, `hq_imJ`, `hq_imK`, `ofC`, `eq_ofC`, `nrm`, `nrm_cast`, `S`, `mem_S`; the corpus' `DualLattice`, `EvenNormSq`
(`WittSixteen/RankEight/SPn/`), `RH.ThetaEveryRank.shell`, `mem_shell` (`ThetaEveryRank/Weighted.lean`); Mathlib's `ℤ`-span
of a basis (`DiscreteTopology` and `IsZLattice` instances of `Submodule.span ℤ (Set.range b)`).

**Here.**
* `coords x = (re, imI, imJ, imK) ∈ ℝ⁴`, `hurVec x = √2 · coords x`; `norm_hurVec_sq`: `‖hurVec x‖² = 2 N(x)`;
  `hurVec_injective`.
* `hurBasis` (the images of `1, i, j, ω`), **`hurL`** `= span_ℤ hurBasis`, a full lattice; **`mem_hurL`**:
  `v ∈ hurL ↔ v = hurVec x` for a Hurwitz quaternion `x`. **`evenNormSq_hurL`**.
* **`dual_hurL_integral`**: every `m ∈ hurL*` has `‖m‖² ∈ ℤ` (`√2 m ∈ D₄`).
* **`sum_shell_hurL`**: `Σ_{v ∈ hurL, ‖v‖² = 2m} c(v) = Σ_{x ∈ S m} c(hurVec x)`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.EichlerTheta

open SPPort.SpherePacking.RankN SPPort.SpherePacking.RankN.Uniqueness.RigidityClassify RH.ThetaEveryRank
open RH.DLadder.Four
open scoped RealInnerProductSpace

local notation "ℝ⁴" => EuclideanSpace ℝ (Fin 4)

/-- The four real coordinates `(re, imI, imJ, imK)` of a rational quaternion. -/
def coords (x : Quaternion ℚ) : ℝ⁴ :=
  WithLp.toLp 2 ![((x.re : ℚ) : ℝ), ((x.imI : ℚ) : ℝ), ((x.imJ : ℚ) : ℝ), ((x.imK : ℚ) : ℝ)]

/-- `√2 · coords x`: the Hurwitz order scaled to an even lattice. -/
def hurVec (x : Quaternion ℚ) : ℝ⁴ := Real.sqrt 2 • coords x

@[simp] lemma coords_apply_zero (x : Quaternion ℚ) : coords x 0 = ((x.re : ℚ) : ℝ) := rfl
@[simp] lemma coords_apply_one (x : Quaternion ℚ) : coords x 1 = ((x.imI : ℚ) : ℝ) := rfl
@[simp] lemma coords_apply_two (x : Quaternion ℚ) : coords x 2 = ((x.imJ : ℚ) : ℝ) := rfl
@[simp] lemma coords_apply_three (x : Quaternion ℚ) : coords x 3 = ((x.imK : ℚ) : ℝ) := rfl

theorem norm_coords_sq (x : Quaternion ℚ) : ‖coords x‖ ^ 2 = ((Quaternion.normSq x : ℚ) : ℝ) := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Quaternion.normSq_def']
  simp only [coords_apply_zero, coords_apply_one, coords_apply_two, coords_apply_three, Real.norm_eq_abs, sq_abs]
  push_cast
  ring

/-- **`‖√2 x‖² = 2 N(x)`.** -/
theorem norm_hurVec_sq (x : ℌ) : ‖hurVec x‖ ^ 2 = 2 * (nrm x : ℝ) := by
  rw [hurVec, norm_smul, mul_pow, norm_coords_sq, ← nrm_cast]
  have h2 : ‖Real.sqrt 2‖ ^ 2 = 2 := by
    rw [Real.norm_eq_abs, sq_abs, Real.sq_sqrt (by norm_num)]
  rw [h2]
  push_cast
  ring

theorem hurVec_injective : Function.Injective fun x : ℌ => hurVec x := by
  intro x y h
  have h' : coords x = coords y := by
    have hs : Real.sqrt 2 ≠ 0 := by positivity
    exact smul_right_injective _ hs h
  apply Subtype.ext
  have h0 := congrArg (fun v : ℝ⁴ => v 0) h'
  have h1 := congrArg (fun v : ℝ⁴ => v 1) h'
  have h2 := congrArg (fun v : ℝ⁴ => v 2) h'
  have h3 := congrArg (fun v : ℝ⁴ => v 3) h'
  simp only [coords_apply_zero, coords_apply_one, coords_apply_two, coords_apply_three, Rat.cast_inj] at h0 h1 h2 h3
  apply Quaternion.ext <;> assumption

/-- The images of `1, i, j, ω`. -/
def hurGen : Fin 4 → ℝ⁴ := ![hurVec (hq 1 0 0 0), hurVec (hq 0 1 0 0), hurVec (hq 0 0 1 0), hurVec (hq 0 0 0 1)]

theorem hurVec_hq (m n r s : ℤ) :
    hurVec (hq m n r s) = m • hurGen 0 + n • hurGen 1 + r • hurGen 2 + s • hurGen 3 := by
  ext k
  fin_cases k <;>
    simp [hurGen, hurVec, coords, hq_re, hq_imI, hq_imJ, hq_imK, zsmul_eq_mul] <;> ring

theorem linearIndependent_hurGen : LinearIndependent ℝ hurGen := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hs : Real.sqrt 2 ≠ 0 := by positivity
  have e : ∀ k : Fin 4, (∑ i, g i • hurGen i) k = 0 := fun k => by rw [hg]; rfl
  have e0 := e 0
  have e1 := e 1
  have e2 := e 2
  have e3 := e 3
  simp [Fin.sum_univ_four, hurGen, hurVec, coords, hq_re, hq_imI, hq_imJ, hq_imK] at e0 e1 e2 e3
  have g3 : g 3 = 0 := e3
  rw [g3] at e0 e1 e2
  intro i
  fin_cases i
  · simpa [hs] using e0
  · simpa [hs] using e1
  · simpa [hs] using e2
  · exact g3

/-- The basis `√2·1, √2·i, √2·j, √2·ω` of `ℝ⁴`. -/
def hurBasis : Module.Basis (Fin 4) ℝ ℝ⁴ :=
  basisOfLinearIndependentOfCardEqFinrank linearIndependent_hurGen (by simp)

theorem coe_hurBasis : ⇑hurBasis = hurGen := coe_basisOfLinearIndependentOfCardEqFinrank _ _

/-- **The Hurwitz lattice** `√2 · ℌ ⊂ ℝ⁴`. -/
def hurL : Submodule ℤ ℝ⁴ := Submodule.span ℤ (Set.range hurBasis)

instance : DiscreteTopology hurL := inferInstanceAs (DiscreteTopology (Submodule.span ℤ (Set.range hurBasis)))

instance : IsZLattice ℝ hurL := inferInstanceAs (IsZLattice ℝ (Submodule.span ℤ (Set.range hurBasis)))

/-- **The points of `hurL` are the `√2 x`, `x` a Hurwitz quaternion.** -/
theorem mem_hurL {v : ℝ⁴} : v ∈ hurL ↔ ∃ x : ℌ, hurVec x = v := by
  rw [hurL, coe_hurBasis, Submodule.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨c, rfl⟩
    refine ⟨ofC (c 0) (c 1) (c 2) (c 3), ?_⟩
    rw [ofC_val, hurVec_hq, Fin.sum_univ_four]
  · rintro ⟨x, rfl⟩
    refine ⟨![(crd x).1, (crd x).2.1, (crd x).2.2.1, (crd x).2.2.2], ?_⟩
    rw [Fin.sum_univ_four, crd_spec x, hurVec_hq]
    rfl

theorem hurVec_mem (x : ℌ) : hurVec x ∈ hurL := mem_hurL.2 ⟨x, rfl⟩

/-- **`hurL` is even.** -/
theorem evenNormSq_hurL : EvenNormSq hurL := by
  intro v hv
  obtain ⟨x, rfl⟩ := mem_hurL.1 hv
  exact ⟨nrm x, norm_hurVec_sq x⟩

theorem inner_hurGen (m : ℝ⁴) :
    ⟪m, hurGen 0⟫ = Real.sqrt 2 * m 0 ∧ ⟪m, hurGen 1⟫ = Real.sqrt 2 * m 1 ∧ ⟪m, hurGen 2⟫ = Real.sqrt 2 * m 2 ∧
      ⟪m, hurGen 3⟫ = Real.sqrt 2 * (m 0 + m 1 + m 2 + m 3) / 2 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [hurGen, hurVec, coords, PiLp.inner_apply, Fin.sum_univ_four, hq_re, hq_imI, hq_imJ, hq_imK] <;> ring

/-- **The dual of the Hurwitz lattice has integral norms**: `√2 m ∈ D₄`, so `‖m‖² ∈ ℤ`. -/
theorem dual_hurL_integral : ∀ m ∈ DualLattice hurL, ∃ k : ℤ, ‖m‖ ^ 2 = k := by
  intro m hm
  have hint : ∀ i : Fin 4, ∃ z : ℤ, ⟪m, hurGen i⟫ = z := by
    intro i
    have hi : hurGen i ∈ hurL := by
      rw [hurL, coe_hurBasis]
      exact Submodule.subset_span ⟨i, rfl⟩
    have h := (LinearMap.BilinForm.mem_dualSubmodule (B := (innerₗ ℝ⁴ : LinearMap.BilinForm ℝ ℝ⁴))
      (N := hurL) (x := m)).1 hm _ hi
    obtain ⟨z, hz⟩ := (Submodule.mem_one).1 h
    exact ⟨z, by simpa [innerₗ_apply_apply] using hz.symm⟩
  obtain ⟨z0, h0⟩ := hint 0
  obtain ⟨z1, h1⟩ := hint 1
  obtain ⟨z2, h2⟩ := hint 2
  obtain ⟨z3, h3⟩ := hint 3
  obtain ⟨i0, i1, i2, i3⟩ := inner_hurGen m
  rw [i0] at h0
  rw [i1] at h1
  rw [i2] at h2
  rw [i3] at h3
  set s := Real.sqrt 2
  have hs : s ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h3' : s * m 3 = 2 * z3 - z0 - z1 - z2 := by linear_combination 2 * h3 - h0 - h1 - h2
  refine ⟨z0 ^ 2 + z1 ^ 2 + z2 ^ 2 + 2 * z3 ^ 2 + z0 * z1 + z0 * z2 + z1 * z2 - 2 * z3 * (z0 + z1 + z2), ?_⟩
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
  simp only [Real.norm_eq_abs, sq_abs]
  push_cast
  linear_combination (-(m 0 ^ 2 + m 1 ^ 2 + m 2 ^ 2 + m 3 ^ 2) / 2) * hs + ((s * m 0 + z0) / 2) * h0 +
    ((s * m 1 + z1) / 2) * h1 + ((s * m 2 + z2) / 2) * h2 + ((s * m 3 + (2 * z3 - z0 - z1 - z2)) / 2) * h3'

/-- **The shells of `hurL` are the Hurwitz quaternions of norm `m`**: `Σ_{v ∈ hurL, ‖v‖² = 2m} c(v) = Σ_{x ∈ S m} c(√2 x)`. -/
theorem sum_shell_hurL {M : Type*} [AddCommMonoid M] (m : ℕ) (c : ℝ⁴ → M) :
    ∑ v ∈ shell hurL m, c v = ∑ x ∈ S m, c (hurVec x) := by
  classical
  have himg : shell hurL m = (S m).image fun x : ℌ => hurVec x := by
    ext v
    rw [mem_shell, Finset.mem_image]
    constructor
    · rintro ⟨hv, hn⟩
      obtain ⟨x, rfl⟩ := mem_hurL.1 hv
      refine ⟨x, mem_S.2 ?_, rfl⟩
      rw [norm_hurVec_sq] at hn
      exact_mod_cast (by linarith : (nrm x : ℝ) = m)
    · rintro ⟨x, hx, rfl⟩
      exact ⟨hurVec_mem x, by rw [norm_hurVec_sq, mem_S.1 hx]⟩
  rw [himg, Finset.sum_image fun x _ y _ h => hurVec_injective h]

end RH.EichlerTheta

#print axioms RH.EichlerTheta.norm_hurVec_sq
#print axioms RH.EichlerTheta.hurVec_injective
#print axioms RH.EichlerTheta.mem_hurL
#print axioms RH.EichlerTheta.evenNormSq_hurL
#print axioms RH.EichlerTheta.dual_hurL_integral
#print axioms RH.EichlerTheta.sum_shell_hurL
