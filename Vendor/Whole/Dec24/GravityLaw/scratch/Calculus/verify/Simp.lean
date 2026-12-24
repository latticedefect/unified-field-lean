import Vendor.Whole.Dec24.GravityLaw.Calculus
import Mathlib.Tactic

/-! Verification only: which forms of the target-7 simp lemmas `simp` applies. -/
open RH.GravityLaw RH.GravityLaw.Calculus
noncomputable section
section
variable {a b : ℕ} (A : Coord (a + b) → Matrix (Fin a) (Fin a) ℝ) (B : Coord (a + b) → Matrix (Fin b) (Fin b) ℝ)
    (p : Coord (a + b)) (i i' : Fin a) (j j' : Fin b)
-- A hypotheses as IsUnit in simp set
theorem t1 (hA : IsUnit (A p).det) (hB : IsUnit (B p).det) :
    inverseMetric (blockMetric A B) p (Fin.castAdd b i) (Fin.castAdd b i') = (A p)⁻¹ i i' := by simp [hA, hB]
-- B hypotheses as det ≠ 0
theorem t2 (hA : (A p).det ≠ 0) (hB : (B p).det ≠ 0) :
    inverseMetric (blockMetric A B) p (Fin.castAdd b i) (Fin.castAdd b i') = (A p)⁻¹ i i' := by simp [hA, hB]
-- C lemma applied, plain simp
theorem t3 (hA : IsUnit (A p).det) (hB : IsUnit (B p).det) :
    inverseMetric (blockMetric A B) p (Fin.castAdd b i) (Fin.castAdd b i') = (A p)⁻¹ i i' := by
  simp [inverseMetric_blockMetric_castAdd_castAdd hA hB]
-- D lemma named, hypotheses in simp set, simp only
theorem t4 (hA : IsUnit (A p).det) (hB : IsUnit (B p).det) :
    inverseMetric (blockMetric A B) p (Fin.castAdd b i) (Fin.castAdd b i') = (A p)⁻¹ i i' := by
  simp only [inverseMetric_blockMetric_castAdd_castAdd, hA, hB]
-- E off-diagonal
theorem t5 (hA : IsUnit (A p).det) (hB : IsUnit (B p).det) :
    inverseMetric (blockMetric A B) p (Fin.castAdd b i) (Fin.natAdd a j) = 0 := by simp [hA, hB]
theorem t6 (hA : IsUnit (A p).det) (hB : IsUnit (B p).det) :
    inverseMetric (blockMetric A B) p (Fin.natAdd a j) (Fin.natAdd a j') = (B p)⁻¹ j j' := by simp [hA, hB]
theorem t7 (hA : IsUnit (A p).det) (hB : IsUnit (B p).det) :
    inverseMetric (blockMetric A B) p (Fin.natAdd a j) (Fin.natAdd a j') = (B p)⁻¹ j j' := by
  rw [inverseMetric_blockMetric_natAdd_natAdd hA hB]
end
-- concrete diagonal metric
theorem t8 (u : Coord 2 → ℝ) (p : Coord 2) (hu : u p ≠ 0) :
    inverseMetric (fun q => Matrix.diagonal ![-u q, (u q) ^ 2]) p 0 0 = (-u p)⁻¹ := by
  have : ∀ i, (![-u p, (u p) ^ 2] : Fin 2 → ℝ) i ≠ 0 := by intro i; fin_cases i <;> simp [hu]
  rw [inverseMetric_diagonal_apply (d := fun q => ![-u q, (u q) ^ 2]) this]; simp
