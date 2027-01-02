import Vendor.Whole.Jan02.DiracBelt.Rotations
import Mathlib.Topology.Covering.Quotient
import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# The turns of space and what covers them: `SU(2) → SO(3)` is a covering of two sheets

Tom, 2027-01-02: "its seems like we have feilds spinning in each other all the time, is this just the dirac belt trick", "Write the belt".

`SU2` and `SO3` are Mathlib's groups of matrices. **`cover`** takes a spin matrix to what it does to space.

* **`cover_surjective`**, **`cover_eq_one_iff`**: every turn comes from a spin matrix, and from exactly two, `A` and `−A`.
* **`cover_is_covering`**: it is a covering in Mathlib's sense, so a path of turns can be followed by one path of spin matrices.

**What the tree had.** `SO3Lift.lean` of ym_gap: the same map onto a block of `7 × 7` matrices of a lattice theory, its surjectivity and its kernel. `Rotations.lean` is its first part. New here: the map on Mathlib's groups and the covering. That `cover A` is the turn which `A` gives the events
of space-time is `cover_moves` in `Joins.lean`.

**Triviality check.** All classical. Mathlib has neither the map nor the covering.
-/

set_option autoImplicit false

noncomputable section

namespace RH.DiracBelt

open Matrix

/-! ## 1. The two groups -/

/-- The spin matrices. -/
abbrev SU2 := Matrix.specialUnitaryGroup (Fin 2) ℂ

/-- The turns of space. -/
abbrev SO3 := Matrix.specialOrthogonalGroup (Fin 3) ℝ

instance : IsTopologicalGroup SU2 where
  continuous_inv := (continuous_subtype_val.star).subtype_mk _

instance : IsTopologicalGroup SO3 where
  continuous_inv := (continuous_subtype_val.star).subtype_mk _

instance : CompactSpace SU2 := by
  refine isCompact_iff_compactSpace.1 ?_
  have hc : IsCompact (Set.pi Set.univ fun _ : Fin 2 => Set.pi Set.univ fun _ : Fin 2 => Metric.closedBall (0 : ℂ) 1) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall _ _
  refine hc.of_isClosed_subset ?_ ?_
  · have e : (Matrix.specialUnitaryGroup (Fin 2) ℂ : Set (Matrix (Fin 2) (Fin 2) ℂ)) = {A | A * star A = 1} ∩ {A | A.det = 1} := by
      ext A; simp [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]
    rw [e]
    exact (isClosed_eq (continuous_id.mul continuous_star) continuous_const).inter (isClosed_eq continuous_id.matrix_det continuous_const)
  · intro A hA i _ j _
    rw [mem_closedBall_zero_iff]
    exact entry_norm_bound_of_unitary (Matrix.mem_specialUnitaryGroup_iff.1 hA).1 i j

theorem su2_ext {A B : SU2} (h0 : A.1 0 0 = B.1 0 0) (h1 : A.1 0 1 = B.1 0 1) (h2 : A.1 1 0 = B.1 1 0) (h3 : A.1 1 1 = B.1 1 1) : A = B := by
  apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;> assumption

/-- The second row of a spin matrix is told by the first. -/
theorem su2_row (A : SU2) : A.1 1 1 = star (A.1 0 0) ∧ A.1 1 0 = -star (A.1 0 1) := by
  obtain ⟨hu, hd⟩ := Matrix.mem_specialUnitaryGroup_iff.1 A.2
  have hs : star A.1 * A.1 = 1 := Matrix.mem_unitaryGroup_iff'.1 hu
  have e : star A.1 = A.1.adjugate := by
    have h := congrArg (star A.1 * ·) (Matrix.mul_adjugate A.1)
    simpa [← Matrix.mul_assoc, hs, hd] using h.symm
  rw [Matrix.adjugate_fin_two] at e
  have e0 := congrFun (congrFun e 0) 0
  have e1 := congrFun (congrFun e 1) 0
  simp [Matrix.star_apply] at e0 e1
  exact ⟨by simpa using e0.symm, by simp [e1]⟩

/-- The four real coordinates have the length one. -/
theorem su2_unit (A : SU2) : (A.1 0 0).re ^ 2 + (A.1 0 0).im ^ 2 + (A.1 0 1).re ^ 2 + (A.1 0 1).im ^ 2 = 1 := by
  have hd := (Matrix.mem_specialUnitaryGroup_iff.1 A.2).2
  rw [Matrix.det_fin_two, (su2_row A).1, (su2_row A).2] at hd
  have := congrArg Complex.re hd
  simp at this; linarith

/-- The spin matrix with given coordinates of length one. -/
def suOf (a1 a2 b1 b2 : ℝ) (h : a1 ^ 2 + a2 ^ 2 + b1 ^ 2 + b2 ^ 2 = 1) : SU2 :=
  ⟨!![⟨a1, a2⟩, ⟨b1, b2⟩; ⟨-b1, b2⟩, ⟨a1, -a2⟩], Matrix.mem_specialUnitaryGroup_iff.2 ⟨Matrix.mem_unitaryGroup_iff.2 (by
    ext i j; fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply] <;> nlinarith), by
    rw [Matrix.det_fin_two]; apply Complex.ext <;> simp <;> nlinarith⟩⟩

theorem suOf_eq (A : SU2) : suOf _ _ _ _ (su2_unit A) = A := by
  obtain ⟨h1, h2⟩ := su2_row A
  refine su2_ext rfl rfl ?_ ?_
  · rw [h2]; apply Complex.ext <;> simp [suOf]
  · rw [h1]; apply Complex.ext <;> simp [suOf]

/-! ## 2. The covering -/

/-- What a spin matrix does to space. -/
def turnOf (A : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 3) (Fin 3) ℝ := rot (A 0 0).re (-(A 0 0).im) (A 0 1).re (-(A 0 1).im)

theorem turnOf_mul (A B : SU2) : turnOf (A * B).1 = turnOf A.1 * turnOf B.1 := by
  rw [turnOf, turnOf, turnOf, ← rot_mul]
  have e0 : (A * B).1 0 0 = A.1 0 0 * B.1 0 0 - A.1 0 1 * star (B.1 0 1) := by
    show (A.1 * B.1) 0 0 = _
    rw [Matrix.mul_apply, Fin.sum_univ_two, (su2_row B).2]; ring
  have e1 : (A * B).1 0 1 = A.1 0 0 * B.1 0 1 + A.1 0 1 * star (B.1 0 0) := by
    show (A.1 * B.1) 0 1 = _
    rw [Matrix.mul_apply, Fin.sum_univ_two, (su2_row B).1]
  rw [e0, e1]
  congr 1 <;> simp <;> ring

theorem neg_unit (A : SU2) : (A.1 0 0).re ^ 2 + (-(A.1 0 0).im) ^ 2 + (A.1 0 1).re ^ 2 + (-(A.1 0 1).im) ^ 2 = 1 := by
  rw [neg_sq, neg_sq]; exact su2_unit A

/-- **What a spin matrix does to space**, as a map of groups. -/
def cover : SU2 →* SO3 where
  toFun A := ⟨turnOf A.1, Matrix.mem_specialOrthogonalGroup_iff.2 ⟨(Matrix.mem_orthogonalGroup_iff _ _).2 (rot_orth (neg_unit A)), rot_det (neg_unit A)⟩⟩
  map_one' := by apply Subtype.ext; show turnOf 1 = 1; ext i j; fin_cases i <;> fin_cases j <;> simp [turnOf, rot]
  map_mul' A B := Subtype.ext (turnOf_mul A B)

theorem cover_val (A : SU2) : (cover A).1 = turnOf A.1 := rfl

theorem continuous_cover : Continuous cover := by
  refine Continuous.subtype_mk (continuous_matrix fun i j => ?_) _
  have h0 : Continuous fun A : SU2 => A.1 0 0 := (continuous_apply_apply 0 0).comp continuous_subtype_val
  have h1 : Continuous fun A : SU2 => A.1 0 1 := (continuous_apply_apply 0 1).comp continuous_subtype_val
  have a := Complex.continuous_re.comp h0
  have b := Complex.continuous_im.comp h0
  have c := Complex.continuous_re.comp h1
  have d := Complex.continuous_im.comp h1
  simp only [Function.comp_def] at a b c d
  fin_cases i <;> fin_cases j <;> simp [turnOf, rot] <;> fun_prop

/-- **Every turn of space comes from a spin matrix.** -/
theorem cover_surjective : Function.Surjective cover := fun R => by
  obtain ⟨ho, hd⟩ := Matrix.mem_specialOrthogonalGroup_iff.1 R.2
  obtain ⟨a1, a2, b1, b2, h, e⟩ := exists_rot R.1 ((Matrix.mem_orthogonalGroup_iff _ _).1 ho) hd
  refine ⟨suOf a1 (-a2) b1 (-b2) (by linarith), Subtype.ext ?_⟩
  rw [cover_val, ← e]; simp [turnOf, suOf]

/-- The spin matrix `−1`. -/
def minus : SU2 := suOf (-1) 0 0 0 (by norm_num)

theorem minus_val : minus.1 = -1 := by
  ext i j; fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp [minus, suOf]

theorem minus_ne_one : minus ≠ 1 := fun h => by
  have := congrArg (fun A : SU2 => (A.1 0 0).re) h
  simp [minus_val] at this; norm_num at this

theorem minus_mul (A : SU2) : (minus * A).1 = -A.1 := by show minus.1 * A.1 = _; rw [minus_val, neg_one_mul]

/-- **Space forgets the sign and nothing else.** -/
theorem cover_eq_one_iff (A : SU2) : cover A = 1 ↔ A = 1 ∨ A = minus := by
  constructor
  · intro h
    have h' : turnOf A.1 = 1 := congrArg Subtype.val h
    obtain ⟨h2, h3, h4, h5⟩ := (rot_eq_one_iff (neg_unit A)).1 h'
    have e1 : A.1 0 1 = 0 := Complex.ext h3 (by simpa using h4)
    obtain ⟨r1, r2⟩ := su2_row A
    rcases h5 with h5 | h5
    · left
      have e0 : A.1 0 0 = 1 := Complex.ext h5 (by simpa using h2)
      exact su2_ext (by simp [e0]) (by simp [e1]) (by simp [r2, e1]) (by simp [r1, e0])
    · right
      have e0 : A.1 0 0 = -1 := Complex.ext (by simpa using h5) (by simpa using h2)
      exact su2_ext (by simp [e0, minus_val]) (by simp [e1, minus_val]) (by simp [r2, e1, minus_val]) (by simp [r1, e0, minus_val])
  · rintro (rfl | rfl)
    · exact map_one _
    · apply Subtype.ext; rw [cover_val, minus_val]; ext i j; fin_cases i <;> fin_cases j <;> simp [turnOf, rot]

theorem mem_ker (A : SU2) : A ∈ cover.ker ↔ A = 1 ∨ A = minus := cover_eq_one_iff A

/-- **It is a covering**, and the group of its sheets is `{1, −1}`. -/
theorem cover_is_covering : IsQuotientCoveringMap cover cover.ker := by
  refine Topology.IsQuotientMap.isQuotientCoveringMap_of_isDiscrete_ker_monoidHom (.of_surjective_continuous cover_surjective continuous_cover) (Set.Finite.isDiscrete ?_)
  exact (Set.toFinite {1, minus}).subset fun A hA => by simpa using (mem_ker A).1 hA

end RH.DiracBelt

#print axioms RH.DiracBelt.cover_surjective
#print axioms RH.DiracBelt.cover_eq_one_iff
#print axioms RH.DiracBelt.cover_is_covering
