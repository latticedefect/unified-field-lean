import Vendor.Whole.Dec24.GravityLaw.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

/-! Verification only: the targets restated, instances of the hypotheses, and the simp lemmas at work. -/
open RH.GravityLaw RH.GravityLaw.Calculus Filter Topology
noncomputable section

-- 1
example {n : ℕ} (f : ℝ → ℝ) (i j : Fin n) (p : Coord n) :
    coordPartial i (fun q => f (q j)) p = if i = j then deriv f (p j) else 0 := coordPartial_coord_fun f i j p
example {n : ℕ} {f : Coord n → ℝ} (hf : ContDiff ℝ 2 f) (i j : Fin n) (p : Coord n) :
    coordPartial i (coordPartial j f) p = coordPartial j (coordPartial i f) p := coordPartial_comm hf.contDiffAt i j
-- 5
example (p : Coord 4) : IsLorentzianAt (minkowski 4) p := minkowski_isLorentzianAt 4 p
example (p : Coord 1) : IsLorentzianAt (minkowski 1) p := minkowski_isLorentzianAt 1 p
example (n : ℕ) (hn : 1 ≤ n) : ∃ g : MetricField n, (∀ p, IsLorentzianAt g p) ∧ IsVacuum g Set.univ := by
  have : NeZero n := ⟨by omega⟩
  exact ⟨minkowski n, minkowski_isLorentzianAt n, minkowski_isVacuum n⟩
-- 7, by simp
example (d : Coord 3 → Fin 3 → ℝ) (p : Coord 3) (hd : ∀ i, d p i ≠ 0) :
    inverseMetric (fun q => Matrix.diagonal (d q)) p 1 1 = (d p 1)⁻¹ := by simp [hd]
-- general block sizes, simp only
example {a b : ℕ} (A : Coord (a + b) → Matrix (Fin a) (Fin a) ℝ) (B : Coord (a + b) → Matrix (Fin b) (Fin b) ℝ)
    (p : Coord (a + b)) (hA : IsUnit (A p).det) (hB : IsUnit (B p).det) (i j : Fin a) :
    inverseMetric (blockMetric A B) p (Fin.castAdd b i) (Fin.castAdd b j) = (A p)⁻¹ i j := by
  simp only [inverseMetric_blockMetric_castAdd_castAdd hA hB]
-- 2 + 2: rw, simp only; the forms plain simp does not close are in Simp.lean
example (A B : Coord (2 + 2) → Matrix (Fin 2) (Fin 2) ℝ) (p : Coord (2 + 2)) (hA : IsUnit (A p).det)
    (hB : IsUnit (B p).det) (i j : Fin 2) :
    inverseMetric (blockMetric A B) p (Fin.castAdd 2 i) (Fin.castAdd 2 j) = (A p)⁻¹ i j := by
  rw [inverseMetric_blockMetric_castAdd_castAdd hA hB]
example (A B : Coord (2 + 2) → Matrix (Fin 2) (Fin 2) ℝ) (p : Coord (2 + 2)) (hA : IsUnit (A p).det)
    (hB : IsUnit (B p).det) (i j : Fin 2) :
    inverseMetric (blockMetric A B) p (Fin.castAdd 2 i) (Fin.castAdd 2 j) = (A p)⁻¹ i j := by
  simp only [inverseMetric_blockMetric_castAdd_castAdd hA hB]
example (A B : Coord (2 + 2) → Matrix (Fin 2) (Fin 2) ℝ) (p : Coord (2 + 2)) (i j : Fin 2) :
    blockMetric A B p (Fin.castAdd 2 i) (Fin.castAdd 2 j) = A p i j := by
  simp
-- 8: nonconstant instance; Kasner (-1/3, 2/3, 2/3) at x0 > 0 through the iff
def ks : Fin 4 → ℝ := ![-1, 1, 1, 1]
def kp : Fin 4 → ℝ := ![0, -1 / 3, 2 / 3, 2 / 3]
theorem ks_sign : ∀ i, ks i = 1 ∨ ks i = -1 := by intro i; fin_cases i <;> simp [ks]
theorem kasner_test (p : Coord 4) (hp : 0 < p 0) (k j : Fin 4) :
    ricci (diagTime ks fun i t => kp i * Real.log t) k j p = 0 := by
  have h0 : p 0 ≠ 0 := hp.ne'
  have hc : ∀ i, ContDiffAt ℝ 2 (fun t => kp i * Real.log t) (p 0) := fun i =>
    contDiffAt_const.mul (Real.contDiffAt_log.mpr h0)
  have d1 : ∀ i, deriv (fun t => kp i * Real.log t) = fun t => kp i * t⁻¹ := by
    intro i; funext t; rw [deriv_const_mul_field, Real.deriv_log]
  have d2 : ∀ i, deriv (fun t : ℝ => kp i * t⁻¹) (p 0) = kp i * (-(p 0 ^ 2)⁻¹) := by
    intro i; rw [deriv_const_mul_field, deriv_inv]
  refine (ricci_diagTime_eq_zero_iff ks_sign hc).mpr ⟨?_, ?_⟩ k j
  · have he : (Finset.univ.erase (0 : Fin 4)) = {1, 2, 3} := by decide
    rw [he]
    simp only [d1, d2]
    simp [kp]
    field_simp
    norm_num
  · intro j _
    simp only [d1, d2, Fin.sum_univ_four]
    fin_cases j <;> simp [kp] <;> field_simp <;> norm_num
#print axioms kasner_test
