import Vendor.Whole.Dec24.MetricCodes.Part07
-- PORT: lines 76558 to 92976 of the source file (MetricCodes.lean); the file is split at top-level boundaries,
-- and the top-level options set before line 76558 are set again here.
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unnecessarySimpa false
set_option maxHeartbeats 1800000

namespace MetricCodes

namespace Spherical

noncomputable section

set_option autoImplicit false

namespace HigherYoungIsotropicAdjoinRange

open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherHarmonicYoung.DeterminantVectors

theorem adjoin_isotropicVariable_eq_nullSubstitution_range
    {r n : ℕ} (h : 2 * (r + 1) ≤ n) :
    Algebra.adjoin ℂ
      (Set.range (fun ap : Fin (r + 1) × Fin (r + 1) =>
        isotropicVariable h ap.1 ap.2)) =
      (nullSubstitution h).range := by
  rw [Algebra.adjoin_range_eq_range_aeval]
  congr 1
  ext ap
  rcases ap with ⟨a, p⟩
  simp [nullSubstitution_X, isotropicVariable_eq_nullRowLinearForm]

theorem exists_nullSubstitution_of_mem_adjoin_isotropicVariable
    {r n : ℕ} (h : 2 * (r + 1) ≤ n)
    (f : MvPolynomial (Fin ((r + 1) * n)) ℂ)
    (hf : f ∈ Algebra.adjoin ℂ
      (Set.range (fun ap : Fin (r + 1) × Fin (r + 1) =>
        isotropicVariable h ap.1 ap.2))) :
    ∃ q : MvPolynomial (Fin (r + 1) × Fin (r + 1)) ℂ,
      nullSubstitution h q = f := by
  rw [adjoin_isotropicVariable_eq_nullSubstitution_range h,
    AlgHom.mem_range] at hf
  exact hf

end HigherYoungIsotropicAdjoinRange

namespace HigherYoungEvenCoordinateHolomorphicAdjoin

open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherHarmonicYoung.DeterminantVectors
open MetricCodes.Spherical.HigherYoungAmbientRootNilpotence

theorem isotropicCoordinateEquiv_mem_adjoin_of_even_vars
    {r n : ℕ} (h : 2 * (r + 1) ≤ n)
    (g : MvPolynomial (Fin ((r + 1) * n)) ℂ)
    (heven : ∀ v ∈ g.vars, ∃ (a p : Fin (r + 1)),
      v = variableIndex a (evenCoordinate h p)) :
    isotropicCoordinateEquiv h g ∈ Algebra.adjoin ℂ
      (Set.range (fun ap : Fin (r + 1) × Fin (r + 1) =>
        isotropicVariable h ap.1 ap.2)) := by
  classical
  let s : Set (Fin ((r + 1) * n)) :=
    Set.range (fun ap : Fin (r + 1) × Fin (r + 1) =>
      variableIndex ap.1 (evenCoordinate h ap.2))
  have hg : g ∈ MvPolynomial.supported ℂ s := by
    rw [MvPolynomial.mem_supported]
    intro v hv
    obtain ⟨a, p, hvariable⟩ := heven v hv
    exact ⟨(a, p), hvariable.symm⟩
  have hle : MvPolynomial.supported ℂ s ≤
      (Algebra.adjoin ℂ
        (Set.range (fun ap : Fin (r + 1) × Fin (r + 1) =>
          isotropicVariable h ap.1 ap.2))).comap
        (isotropicCoordinateEquiv h).toAlgHom := by
    rw [MvPolynomial.supported_eq_adjoin_X]
    refine Algebra.adjoin_le ?_
    rintro _ ⟨v, hv, rfl⟩
    change isotropicCoordinateEquiv h (MvPolynomial.X v) ∈
      Algebra.adjoin ℂ
        (Set.range (fun ap : Fin (r + 1) × Fin (r + 1) =>
          isotropicVariable h ap.1 ap.2))
    obtain ⟨⟨a, p⟩, hvariable⟩ := hv
    subst v
    rw [isotropicCoordinateEquiv_X_even]
    apply Algebra.subset_adjoin
    exact ⟨(a, p), rfl⟩
  exact hle hg

end HigherYoungEvenCoordinateHolomorphicAdjoin

end

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1800000

open scoped BigOperators

namespace HigherYoungMaximalCartanNullSubstitutionRange

open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherHarmonicYoung.DeterminantVectors
open MetricCodes.Spherical.HigherYoungAmbientRootNilpotence
open MetricCodes.Spherical.HigherYoungAmbientCartanIsotropicEigenvalues
open MetricCodes.Spherical.HigherYoungArbitraryRankOrthogonalRootHighestKernel
open MetricCodes.Spherical.HigherYoungIsotropicAdjoinRange
open MetricCodes.Spherical.HigherYoungIsotropicCoordinateHomogeneity
open MetricCodes.Spherical.HigherYoungEvenCoordinateHolomorphicAdjoin

def isotropicCoordinateDefect {r n : ℕ} (h : 2 * (r + 1) ≤ n)
    (v : Fin ((r + 1) * n)) : ℕ :=
  let t := ((finProdFinEquiv (m := r + 1) (n := n)).symm v).2
  if t.val < 2 * (r + 1) then
    if t.val % 2 = 0 then 0 else 2
  else 1

@[simp] theorem isotropicCoordinateDefect_even {r n : ℕ}
    (h : 2 * (r + 1) ≤ n) (a p : Fin (r + 1)) :
    isotropicCoordinateDefect h
      (variableIndex a (evenCoordinate h p)) = 0 := by
  have hcut : (evenCoordinate h p).val < 2 * (r + 1) := by
    simp [evenCoordinate]
    have := p.isLt
    omega
  have hp := p.isLt
  simp [isotropicCoordinateDefect, variableIndex,
    evenCoordinate_val] <;> omega

@[simp] theorem isotropicCoordinateDefect_odd {r n : ℕ}
    (h : 2 * (r + 1) ≤ n) (a p : Fin (r + 1)) :
    isotropicCoordinateDefect h
      (variableIndex a (oddCoordinate h p)) = 2 := by
  have hcut : (oddCoordinate h p).val < 2 * (r + 1) := by
    simp [oddCoordinate]
    have := p.isLt
    omega
  have hp := p.isLt
  simp [isotropicCoordinateDefect, variableIndex,
    oddCoordinate_val] <;> omega

@[simp] theorem isotropicCoordinateDefect_unused {r n : ℕ}
    (h : 2 * (r + 1) ≤ n) (a : Fin (r + 1)) (t : Fin n)
    (ht : 2 * (r + 1) ≤ t.val) :
    isotropicCoordinateDefect h (variableIndex a t) = 1 := by
  simp [isotropicCoordinateDefect, variableIndex, not_lt_of_ge ht]

def naturalDiagonalDerivation {ι : Type*} (w : ι → ℕ) :
    Derivation ℂ (MvPolynomial ι ℂ) (MvPolynomial ι ℂ) :=
  MvPolynomial.mkDerivation ℂ
    (fun i => (w i : ℂ) • MvPolynomial.X i)

@[simp] theorem naturalDiagonalDerivation_X {ι : Type*}
    (w : ι → ℕ) (i : ι) :
    naturalDiagonalDerivation w (MvPolynomial.X i) =
      (w i : ℂ) • MvPolynomial.X i := by
  simp [naturalDiagonalDerivation]

theorem coeff_X_mul_pderiv {ι : Type*} (p : MvPolynomial ι ℂ)
    (i : ι) (d : ι →₀ ℕ) :
    (MvPolynomial.X i * MvPolynomial.pderiv i p).coeff d =
      (d i : ℂ) * p.coeff d := by
  classical
  induction p using MvPolynomial.induction_on' with
  | add p q hp hq =>
      simp [map_add, mul_add, hp, hq, mul_add]
  | monomial m c =>
      rw [MvPolynomial.X_mul_pderiv_monomial]
      rw [← Nat.cast_smul_eq_nsmul ℂ]
      rw [MvPolynomial.coeff_smul, MvPolynomial.coeff_monomial]
      split_ifs with heq
      · subst d
        simp [smul_eq_mul]
      · simp

theorem naturalDiagonalDerivation_eq_sum {ι : Type*} [Fintype ι]
    (w : ι → ℕ) :
    naturalDiagonalDerivation w =
      ∑ i : ι, (w i : ℂ) •
        ((MvPolynomial.X i : MvPolynomial ι ℂ) •
          (MvPolynomial.pderiv i :
            Derivation ℂ (MvPolynomial ι ℂ) (MvPolynomial ι ℂ))) := by
  classical
  apply MvPolynomial.derivation_ext
  intro j
  rw [naturalDiagonalDerivation_X]
  change _ = (Derivation.coeFnAddMonoidHom
    (∑ i : ι, (w i : ℂ) •
      ((MvPolynomial.X i : MvPolynomial ι ℂ) •
        (MvPolynomial.pderiv i :
          Derivation ℂ (MvPolynomial ι ℂ) (MvPolynomial ι ℂ)))))
      (MvPolynomial.X j)
  rw [map_sum, Finset.sum_apply]
  simp [Derivation.smul_apply, MvPolynomial.pderiv_X,
    Pi.single_apply, smul_eq_mul]

theorem naturalDiagonalDerivation_apply {ι : Type*} [Fintype ι]
    (w : ι → ℕ) (p : MvPolynomial ι ℂ) :
    naturalDiagonalDerivation w p =
      ∑ i : ι, (w i : ℂ) •
        (MvPolynomial.X i * MvPolynomial.pderiv i p) := by
  rw [naturalDiagonalDerivation_eq_sum]
  change (Derivation.coeFnAddMonoidHom
    (∑ i : ι, (w i : ℂ) •
      ((MvPolynomial.X i : MvPolynomial ι ℂ) •
        (MvPolynomial.pderiv i :
          Derivation ℂ (MvPolynomial ι ℂ) (MvPolynomial ι ℂ))))) p = _
  rw [map_sum, Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  simp [Derivation.smul_apply, smul_eq_mul]

theorem naturalDiagonalDerivation_coeff {ι : Type*} [Fintype ι]
    (w : ι → ℕ) (p : MvPolynomial ι ℂ) (d : ι →₀ ℕ) :
    (naturalDiagonalDerivation w p).coeff d =
      ((∑ i : ι, w i * d i : ℕ) : ℂ) * p.coeff d := by
  rw [naturalDiagonalDerivation_apply]
  simp_rw [MvPolynomial.coeff_sum, MvPolynomial.coeff_smul,
    coeff_X_mul_pderiv, smul_eq_mul]
  push_cast
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem conjugatedTotalAmbientCartan_X {r n : ℕ}
    (h : 2 * (r + 1) ≤ n)
    (v : Fin ((r + 1) * n)) :
    conjugatedPolynomialDerivation (isotropicCoordinateEquiv h)
      (totalAmbientCartan h) (MvPolynomial.X v) =
      (2 : ℂ) • MvPolynomial.X v -
        ((2 * isotropicCoordinateDefect h v : ℕ) : ℂ) •
          MvPolynomial.X v := by
  classical
  obtain ⟨⟨a, t⟩, rfl⟩ :=
    (finProdFinEquiv (m := r + 1) (n := n)).surjective v
  change
    conjugatedPolynomialDerivation (isotropicCoordinateEquiv h)
      (totalAmbientCartan h) (MvPolynomial.X (variableIndex a t)) =
      (2 : ℂ) • MvPolynomial.X (variableIndex a t) -
        ((2 * isotropicCoordinateDefect h (variableIndex a t) : ℕ) : ℂ) •
          MvPolynomial.X (variableIndex a t)
  by_cases ht : t.val < 2 * (r + 1)
  · let p := ambientPairIndex h t ht
    by_cases he : t.val % 2 = 0
    · have hpair : evenCoordinate h p = t := by
        apply Fin.ext
        change 2 * (t.val / 2) = t.val
        omega
      rw [← hpair, conjugatedPolynomialDerivation_X,
        isotropicCoordinateEquiv_X_even,
        totalAmbientCartan_isotropicVariable,
        isotropicCoordinateDefect_even]
      have hinverse : (isotropicCoordinateEquiv h).symm
          (isotropicVariable h a p) =
          MvPolynomial.X (variableIndex a (evenCoordinate h p)) := by
        apply (isotropicCoordinateEquiv h).symm_apply_eq.mpr
        exact (isotropicCoordinateEquiv_X_even h a p).symm
      simp [hinverse]
    · have hpair : oddCoordinate h p = t := by
        apply Fin.ext
        change 2 * (t.val / 2) + 1 = t.val
        have hrem : t.val % 2 = 1 := by omega
        omega
      rw [← hpair, conjugatedPolynomialDerivation_X,
        isotropicCoordinateEquiv_X_odd,
        totalAmbientCartan_conjugateIsotropicVariable,
        isotropicCoordinateDefect_odd]
      have hinverse : (isotropicCoordinateEquiv h).symm
          (conjugateIsotropicVariable h a p) =
          MvPolynomial.X (variableIndex a (oddCoordinate h p)) := by
        apply (isotropicCoordinateEquiv h).symm_apply_eq.mpr
        exact (isotropicCoordinateEquiv_X_odd h a p).symm
      simp [hinverse]
      module
  · have htge : 2 * (r + 1) ≤ t.val := Nat.le_of_not_gt ht
    rw [conjugatedPolynomialDerivation_X,
      isotropicCoordinateEquiv_X_unused h a t htge,
      totalAmbientCartan_X_unused h a t htge,
      isotropicCoordinateDefect_unused h a t htge]
    simp

theorem conjugatedTotalAmbientCartan_eq_euler_sub_defect {r n : ℕ}
    (h : 2 * (r + 1) ≤ n) :
    conjugatedPolynomialDerivation (isotropicCoordinateEquiv h)
      (totalAmbientCartan h) =
      (2 : ℂ) • naturalDiagonalDerivation
        (fun _ : Fin ((r + 1) * n) => 1) -
      naturalDiagonalDerivation
        (fun i => 2 * isotropicCoordinateDefect h i) := by
  apply MvPolynomial.derivation_ext
  intro i
  rw [conjugatedTotalAmbientCartan_X]
  simp [naturalDiagonalDerivation_X, Derivation.smul_apply]

theorem naturalDiagonalDerivation_one_of_homogeneous
    {ι : Type*} [Fintype ι] {d : ℕ}
    (p : MvPolynomial ι ℂ) (hp : p.IsHomogeneous d) :
    naturalDiagonalDerivation (fun _ : ι => 1) p = (d : ℂ) • p := by
  rw [naturalDiagonalDerivation_apply]
  simp only [Nat.cast_one, one_smul]
  simpa [Nat.cast_smul_eq_nsmul ℂ] using hp.sum_X_mul_pderiv

theorem exists_evenCoordinate_of_defect_eq_zero {r n : ℕ}
    (h : 2 * (r + 1) ≤ n)
    (v : Fin ((r + 1) * n))
    (hv : isotropicCoordinateDefect h v = 0) :
    ∃ a p : Fin (r + 1),
      v = variableIndex a (evenCoordinate h p) := by
  classical
  obtain ⟨⟨a, t⟩, rfl⟩ :=
    (finProdFinEquiv (m := r + 1) (n := n)).surjective v
  change isotropicCoordinateDefect h (variableIndex a t) = 0 at hv
  by_cases ht : t.val < 2 * (r + 1)
  · by_cases he : t.val % 2 = 0
    · refine ⟨a, ambientPairIndex h t ht, ?_⟩
      congr 1
      congr 1
      apply Fin.ext
      change t.val = 2 * (t.val / 2)
      omega
    · simp [isotropicCoordinateDefect, variableIndex, ht, he] at hv
  · simp [isotropicCoordinateDefect, variableIndex, ht] at hv

theorem isotropicCoordinateDefectDerivation_eq_zero_of_maximalCartan
    {r n : ℕ} (h : 2 * (r + 1) ≤ n)
    (f : MvPolynomial (Fin ((r + 1) * n)) ℂ) (d : ℕ)
    (hfhom : f.IsHomogeneous d)
    (hcartan : totalAmbientCartan h f = ((2 * d : ℕ) : ℂ) • f) :
    naturalDiagonalDerivation
      (fun i => 2 * isotropicCoordinateDefect h i)
      ((isotropicCoordinateEquiv h).symm f) = 0 := by
  let g := (isotropicCoordinateEquiv h).symm f
  have hg : g.IsHomogeneous d :=
    isotropicCoordinateEquiv_symm_isHomogeneous h f hfhom
  have hconj : conjugatedPolynomialDerivation (isotropicCoordinateEquiv h)
      (totalAmbientCartan h) g = ((2 * d : ℕ) : ℂ) • g := by
    apply (isotropicCoordinateEquiv h).injective
    rw [conjugatedPolynomialDerivation_intertwine]
    simp [g, hcartan]
  rw [conjugatedTotalAmbientCartan_eq_euler_sub_defect] at hconj
  change
    (2 : ℂ) • naturalDiagonalDerivation
      (fun _ : Fin ((r + 1) * n) => 1) g -
      naturalDiagonalDerivation
        (fun i => 2 * isotropicCoordinateDefect h i) g =
      ((2 * d : ℕ) : ℂ) • g at hconj
  rw [naturalDiagonalDerivation_one_of_homogeneous g hg,
    smul_smul] at hconj
  norm_num at hconj ⊢
  simpa [g] using hconj

theorem isotropicCoordinateDefect_eq_zero_of_mem_vars_of_maximalCartan
    {r n : ℕ} (h : 2 * (r + 1) ≤ n)
    (f : MvPolynomial (Fin ((r + 1) * n)) ℂ) (d : ℕ)
    (hfhom : f.IsHomogeneous d)
    (hcartan : totalAmbientCartan h f = ((2 * d : ℕ) : ℂ) • f)
    (v : Fin ((r + 1) * n))
    (hv : v ∈ ((isotropicCoordinateEquiv h).symm f).vars) :
    isotropicCoordinateDefect h v = 0 := by
  classical
  let g := (isotropicCoordinateEquiv h).symm f
  obtain ⟨m, hm, hvm⟩ :=
    (MvPolynomial.mem_vars_iff_mem_support v).mp hv
  have hzero := isotropicCoordinateDefectDerivation_eq_zero_of_maximalCartan
    h f d hfhom hcartan
  have hcoeff := congrArg (MvPolynomial.coeff m) hzero
  rw [naturalDiagonalDerivation_coeff] at hcoeff
  simp only [MvPolynomial.coeff_zero] at hcoeff
  have hmcoeff : g.coeff m ≠ 0 :=
    MvPolynomial.mem_support_iff.mp hm
  have hcast :
      ((∑ i : Fin ((r + 1) * n),
        (2 * isotropicCoordinateDefect h i) * m i : ℕ) : ℂ) = 0 :=
    (mul_eq_zero.mp hcoeff).resolve_right hmcoeff
  have hsum :
      (∑ i : Fin ((r + 1) * n),
        (2 * isotropicCoordinateDefect h i) * m i : ℕ) = 0 := by
    exact_mod_cast hcast
  have hterm : (2 * isotropicCoordinateDefect h v) * m v = 0 :=
    (Finset.sum_eq_zero_iff.mp hsum) v (Finset.mem_univ v)
  have hmv : m v ≠ 0 := Finsupp.mem_support_iff.mp hvm
  have hdef : 2 * isotropicCoordinateDefect h v = 0 :=
    (mul_eq_zero.mp hterm).resolve_right hmv
  omega

theorem maximalTotalAmbientCartan_mem_nullSubstitution_range
    {r n : ℕ} (h : 2 * (r + 1) ≤ n)
    (f : MvPolynomial (Fin ((r + 1) * n)) ℂ) (d : ℕ)
    (hfhom : f.IsHomogeneous d)
    (hcartan : totalAmbientCartan h f = ((2 * d : ℕ) : ℂ) • f) :
    ∃ q : MvPolynomial (Fin (r + 1) × Fin (r + 1)) ℂ,
      nullSubstitution h q = f := by
  let g := (isotropicCoordinateEquiv h).symm f
  have hvars : ∀ v ∈ g.vars, ∃ a p : Fin (r + 1),
      v = variableIndex a (evenCoordinate h p) := by
    intro v hv
    apply exists_evenCoordinate_of_defect_eq_zero h v
    exact isotropicCoordinateDefect_eq_zero_of_mem_vars_of_maximalCartan
      h f d hfhom hcartan v hv
  have hadjoin := isotropicCoordinateEquiv_mem_adjoin_of_even_vars h g hvars
  have hfadjoin : f ∈ Algebra.adjoin ℂ
      (Set.range (fun ap : Fin (r + 1) × Fin (r + 1) =>
        isotropicVariable h ap.1 ap.2)) := by
    simpa [g] using hadjoin
  exact exists_nullSubstitution_of_mem_adjoin_isotropicVariable h f hfadjoin

end HigherYoungMaximalCartanNullSubstitutionRange

end

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1600000

open scoped BigOperators InnerProductSpace

namespace HigherYoungArbitraryRankDominantHighestLinePreservation

open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherHarmonicYoung.DeterminantVectors
open MetricCodes.Spherical.HigherHarmonicYoung.BideterminantHighestLine
open MetricCodes.Spherical.HigherHarmonicYoung.IsotropicAmbientHighestLine
open MetricCodes.Spherical.HigherHarmonicYoung.MixedSignature
open MetricCodes.Spherical.HigherRepresentationGraph
open MetricCodes.Spherical.HigherYoungAllRankGelfandTsetlinGramRotationCommutation
open MetricCodes.Spherical.HigherYoungAmbientRootRotationDecomposition
open MetricCodes.Spherical.HigherYoungAmbientCartanIsotropicEigenvalues
open MetricCodes.Spherical.HigherYoungArbitraryRankGelfandTsetlinHighestEigenpair
open MetricCodes.Spherical.HigherYoungCyclicHighestSchur
open MetricCodes.Spherical.HigherYoungMaximalCartanNullSubstitutionRange
open MetricCodes.Spherical.HigherYoungTwoRowLieIrreducibility

def youngComplexPair {r n : ℕ} (lam : Fin (r + 1) → ℕ)
    (p q : HarmonicYoungSpace (n := n) lam) :
    MvPolynomial (Fin ((r + 1) * n)) ℂ :=
  polynomialComplexification (p : PolynomialSpace r n) +
    Complex.I • polynomialComplexification (q : PolynomialSpace r n)

@[simp] theorem polynomialRealPart_youngComplexPair
    {r n : ℕ} (lam : Fin (r + 1) → ℕ)
    (p q : HarmonicYoungSpace (n := n) lam) :
    polynomialRealPart (youngComplexPair lam p q) =
      (p : PolynomialSpace r n) := by
  unfold youngComplexPair
  rw [map_add, polynomialRealPart_complex_smul,
    polynomialRealPart_complexification,
    polynomialRealPart_complexification,
    polynomialImaginaryPart_complexification]
  simp

@[simp] theorem polynomialImaginaryPart_youngComplexPair
    {r n : ℕ} (lam : Fin (r + 1) → ℕ)
    (p q : HarmonicYoungSpace (n := n) lam) :
    polynomialImaginaryPart (youngComplexPair lam p q) =
      (q : PolynomialSpace r n) := by
  unfold youngComplexPair
  rw [map_add, polynomialImaginaryPart_complex_smul,
    polynomialImaginaryPart_complexification,
    polynomialImaginaryPart_complexification,
    polynomialRealPart_complexification]
  simp

theorem complexPolynomial_eq_of_real_imaginary
    {r n : ℕ}
    (p q : MvPolynomial (Fin ((r + 1) * n)) ℂ)
    (hreal : polynomialRealPart p = polynomialRealPart q)
    (himag : polynomialImaginaryPart p = polynomialImaginaryPart q) :
    p = q := by
  apply MvPolynomial.ext
  intro d
  apply Complex.ext
  · simpa [coeff_polynomialRealPart] using
      congrArg (fun f : PolynomialSpace r n => f.coeff d) hreal
  · simpa [coeff_polynomialImaginaryPart] using
      congrArg (fun f : PolynomialSpace r n => f.coeff d) himag

theorem youngComplexPair_eq_zero_iff
    {r n : ℕ} (lam : Fin (r + 1) → ℕ)
    (p q : HarmonicYoungSpace (n := n) lam) :
    youngComplexPair lam p q = 0 ↔ p = 0 ∧ q = 0 := by
  constructor
  · intro h
    constructor
    · apply Subtype.ext
      simpa using congrArg polynomialRealPart h
    · apply Subtype.ext
      simpa using congrArg polynomialImaginaryPart h
  · rintro ⟨rfl, rfl⟩
    simp [youngComplexPair]

theorem complexAmbientRotation_youngComplexPair
    {r n : ℕ} (lam : Fin (r + 1) → ℕ)
    (a b : Fin n)
    (p q : HarmonicYoungSpace (n := n) lam) :
    complexAmbientRotation (r := r) a b (youngComplexPair lam p q) =
      youngComplexPair lam
        (youngAmbientRotation lam a b p)
        (youngAmbientRotation lam a b q) := by
  unfold youngComplexPair
  rw [map_add, Derivation.map_smul,
    complexAmbientRotation_complexification,
    complexAmbientRotation_complexification]
  rfl

theorem complex_smul_youngComplexPair
    {r n : ℕ} (lam : Fin (r + 1) → ℕ)
    (c : ℂ) (p q : HarmonicYoungSpace (n := n) lam) :
    c • youngComplexPair lam p q =
      youngComplexPair lam
        (c.re • p - c.im • q)
        (c.im • p + c.re • q) := by
  apply complexPolynomial_eq_of_real_imaginary
  · rw [polynomialRealPart_complex_smul,
      polynomialRealPart_youngComplexPair,
      polynomialImaginaryPart_youngComplexPair,
      polynomialRealPart_youngComplexPair]
    rfl
  · rw [polynomialImaginaryPart_complex_smul,
      polynomialRealPart_youngComplexPair,
      polynomialImaginaryPart_youngComplexPair,
      polynomialImaginaryPart_youngComplexPair]
    change c.re • (q : PolynomialSpace r n) +
      c.im • (p : PolynomialSpace r n) = _
    rw [add_comm]
    rfl

@[simp] theorem youngComplexPair_add
    {r n : ℕ} (lam : Fin (r + 1) → ℕ)
    (p q p' q' : HarmonicYoungSpace (n := n) lam) :
    youngComplexPair lam (p + p') (q + q') =
      youngComplexPair lam p q + youngComplexPair lam p' q' := by
  unfold youngComplexPair
  change polynomialComplexification
      ((p : PolynomialSpace r n) + (p' : PolynomialSpace r n)) +
    Complex.I • polynomialComplexification
      ((q : PolynomialSpace r n) + (q' : PolynomialSpace r n)) = _
  rw [map_add, map_add, smul_add]
  module

theorem complexRotationCombination_youngComplexPair
    {r n k : ℕ} (lam : Fin (r + 1) → ℕ)
    (a b : Fin k → Fin n) (c : Fin k → ℂ)
    (p q : HarmonicYoungSpace (n := n) lam) :
    (∑ i : Fin k,
      c i • complexAmbientRotation (r := r) (a i) (b i)
        (youngComplexPair lam p q)) =
      youngComplexPair lam
        (∑ i : Fin k,
          ((c i).re • youngAmbientRotation lam (a i) (b i) p -
            (c i).im • youngAmbientRotation lam (a i) (b i) q))
        (∑ i : Fin k,
          ((c i).im • youngAmbientRotation lam (a i) (b i) p +
            (c i).re • youngAmbientRotation lam (a i) (b i) q)) := by
  simp_rw [complexAmbientRotation_youngComplexPair,
    complex_smul_youngComplexPair]
  classical
  induction (Finset.univ : Finset (Fin k)) using Finset.induction_on with
  | empty => simp [youngComplexPair]
  | @insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      rw [youngComplexPair_add]
      exact congrArg (fun z => youngComplexPair lam
        ((c i).re • youngAmbientRotation lam (a i) (b i) p -
          (c i).im • youngAmbientRotation lam (a i) (b i) q)
        ((c i).im • youngAmbientRotation lam (a i) (b i) p +
          (c i).re • youngAmbientRotation lam (a i) (b i) q) + z) ih

theorem rowDerivation_self_youngComplexPair
    {r n : ℕ} (lam : Fin (r + 1) → ℕ)
    (p q : HarmonicYoungSpace (n := n) lam)
    (i : Fin (r + 1)) :
    rowDerivation i i (youngComplexPair lam p q) =
      (lam i : ℂ) • youngComplexPair lam p q := by
  rw [← complexRowEuler_eq_rowDerivation]
  apply complexPolynomial_eq_of_real_imaginary
  · rw [polynomialRealPart_complexRowEuler,
      polynomialRealPart_complex_smul,
      polynomialRealPart_youngComplexPair,
      polynomialImaginaryPart_youngComplexPair]
    simpa using
      ((mem_harmonicYoungSubmodule lam
        (p : PolynomialSpace r n)).mp p.property).2.1 i
  · rw [polynomialImaginaryPart_complexRowEuler,
      polynomialImaginaryPart_complex_smul,
      polynomialRealPart_youngComplexPair,
      polynomialImaginaryPart_youngComplexPair]
    simpa using
      ((mem_harmonicYoungSubmodule lam
        (q : PolynomialSpace r n)).mp q.property).2.1 i

theorem rowDerivation_upper_youngComplexPair
    {r n : ℕ} (lam : Fin (r + 1) → ℕ)
    (p q : HarmonicYoungSpace (n := n) lam)
    (i j : Fin (r + 1)) (hij : i < j) :
    rowDerivation i j (youngComplexPair lam p q) = 0 := by
  rw [← complexPolarization_eq_rowDerivation]
  apply complexPolynomial_eq_of_real_imaginary
  · rw [polynomialRealPart_complexPolarization,
      polynomialRealPart_youngComplexPair]
    simpa using
      ((mem_harmonicYoungSubmodule lam
        (p : PolynomialSpace r n)).mp p.property).2.2.2 i j hij
  · rw [polynomialImaginaryPart_complexPolarization,
      polynomialImaginaryPart_youngComplexPair]
    simpa using
      ((mem_harmonicYoungSubmodule lam
        (q : PolynomialSpace r n)).mp q.property).2.2.2 i j hij

theorem youngComplexPair_dominantHighest
    {r n : ℕ} (hn : 2 * (r + 1) ≤ n)
    (lam : Fin (r + 1) → ℕ) (hdom : Antitone lam) :
    youngComplexPair lam
      (dominantHighestRealVector hn lam hdom)
      (dominantHighestImaginaryVector hn lam hdom) =
      (dominantHighestWeightWitness hn lam hdom).polynomial := by
  apply complexPolynomial_eq_of_real_imaginary
  · exact polynomialRealPart_youngComplexPair lam _ _
  · exact polynomialImaginaryPart_youngComplexPair lam _ _

theorem youngComplexPair_endomorphism_dominantHighest
    {r n : ℕ} (hn : 2 * (r + 1) ≤ n)
    (lam : Fin (r + 1) → ℕ) (hdom : Antitone lam)
    (A : HarmonicYoungSpace (n := n) lam →ₗ[ℝ]
      HarmonicYoungSpace (n := n) lam) :
    youngComplexPair lam
      (A (dominantHighestRealVector hn lam hdom))
      (A (dominantHighestImaginaryVector hn lam hdom)) =
      youngEndomorphismHighestPolynomial hn lam hdom A := rfl

theorem youngComplexPair_isHomogeneous
    {r n : ℕ} (lam : Fin (r + 1) → ℕ)
    (p q : HarmonicYoungSpace (n := n) lam) :
    (youngComplexPair lam p q).IsHomogeneous (∑ i, lam i) := by
  unfold youngComplexPair
  apply MvPolynomial.IsHomogeneous.add
  · exact ((mem_harmonicYoungSubmodule lam
      (p : PolynomialSpace r n)).mp p.property).1.map Complex.ofRealHom
  · rw [MvPolynomial.smul_eq_C_mul]
    exact (((mem_harmonicYoungSubmodule lam
      (q : PolynomialSpace r n)).mp q.property).1.map
        Complex.ofRealHom).C_mul Complex.I

theorem youngEndomorphismHighestPolynomial_isHomogeneous
    {r n : ℕ} (hn : 2 * (r + 1) ≤ n)
    (lam : Fin (r + 1) → ℕ) (hdom : Antitone lam)
    (A : HarmonicYoungSpace (n := n) lam →ₗ[ℝ]
      HarmonicYoungSpace (n := n) lam) :
    (youngEndomorphismHighestPolynomial hn lam hdom A).IsHomogeneous
      (∑ i, lam i) :=
  youngComplexPair_isHomogeneous lam
    (A (dominantHighestRealVector hn lam hdom))
    (A (dominantHighestImaginaryVector hn lam hdom))

theorem rotationIntertwiner_complexCombination_eigen
    {r n k : ℕ} (lam : Fin (r + 1) → ℕ)
    (A : HarmonicYoungSpace (n := n) lam →ₗ[ℝ]
      HarmonicYoungSpace (n := n) lam)
    (hcomm : ∀ a b : Fin n,
      A.comp (youngAmbientRotation lam a b) =
        (youngAmbientRotation lam a b).comp A)
    (a b : Fin k → Fin n) (c : Fin k → ℂ) (z : ℂ)
    (p q : HarmonicYoungSpace (n := n) lam)
    (heigen :
      (∑ i : Fin k,
        c i • complexAmbientRotation (r := r) (a i) (b i)
          (youngComplexPair lam p q)) =
        z • youngComplexPair lam p q) :
    (∑ i : Fin k,
      c i • complexAmbientRotation (r := r) (a i) (b i)
        (youngComplexPair lam (A p) (A q))) =
      z • youngComplexPair lam (A p) (A q) := by
  rw [complexRotationCombination_youngComplexPair,
    complex_smul_youngComplexPair] at heigen ⊢
  have hreal :
      (∑ i : Fin k,
        ((c i).re • youngAmbientRotation lam (a i) (b i) p -
          (c i).im • youngAmbientRotation lam (a i) (b i) q)) =
        z.re • p - z.im • q := by
    apply Subtype.ext
    simpa using congrArg polynomialRealPart heigen
  have himag :
      (∑ i : Fin k,
        ((c i).im • youngAmbientRotation lam (a i) (b i) p +
          (c i).re • youngAmbientRotation lam (a i) (b i) q)) =
        z.im • p + z.re • q := by
    apply Subtype.ext
    simpa using congrArg polynomialImaginaryPart heigen
  have hArot (i : Fin k) (v : HarmonicYoungSpace (n := n) lam) :
      A (youngAmbientRotation lam (a i) (b i) v) =
        youngAmbientRotation lam (a i) (b i) (A v) :=
    LinearMap.congr_fun (hcomm (a i) (b i)) v
  have hrealA := congrArg A hreal
  have himagA := congrArg A himag
  simp only [map_sum, map_sub, map_add, map_smul, hArot]
    at hrealA himagA
  exact congrArg₂ (youngComplexPair lam) hrealA himagA

@[simp] theorem complexAmbientRotation_self
    {r n : ℕ} (a : Fin n) :
    complexAmbientRotation (r := r) a a = 0 := by
  simp [complexAmbientRotation]

theorem ambientCartan_eq_twice_I_complexRotation
    {r n : ℕ} (hn : 2 * (r + 1) ≤ n)
    (i : Fin (r + 1)) :
    ambientCartan hn i =
      ((2 : ℂ) * Complex.I) •
        complexAmbientRotation (r := r)
          (oddCoordinate hn i) (evenCoordinate hn i) := by
  rw [ambientCartan, ambientPositiveRoot_eq_complexRotations]
  simp only [complexAmbientRotation_self, zero_add]
  rw [← add_smul]
  congr 1
  ring

theorem rotationIntertwiner_complexRotation_eigen
    {r n : ℕ} (lam : Fin (r + 1) → ℕ)
    (A : HarmonicYoungSpace (n := n) lam →ₗ[ℝ]
      HarmonicYoungSpace (n := n) lam)
    (hcomm : ∀ a b : Fin n,
      A.comp (youngAmbientRotation lam a b) =
        (youngAmbientRotation lam a b).comp A)
    (a b : Fin n) (c z : ℂ)
    (p q : HarmonicYoungSpace (n := n) lam)
    (heigen :
      c • complexAmbientRotation (r := r) a b
          (youngComplexPair lam p q) =
        z • youngComplexPair lam p q) :
    c • complexAmbientRotation (r := r) a b
        (youngComplexPair lam (A p) (A q)) =
      z • youngComplexPair lam (A p) (A q) := by
  have h := rotationIntertwiner_complexCombination_eigen
    lam A hcomm (fun _ : Fin 1 => a) (fun _ : Fin 1 => b)
    (fun _ : Fin 1 => c) z p q (by
      simpa [Fin.sum_univ_succ] using heigen)
  simpa [Fin.sum_univ_succ] using h

theorem rotationIntertwiner_ambientCartan_dominantHighest
    {r n : ℕ} (hn : 2 * (r + 1) ≤ n)
    (lam : Fin (r + 1) → ℕ) (hdom : Antitone lam)
    (A : HarmonicYoungSpace (n := n) lam →ₗ[ℝ]
      HarmonicYoungSpace (n := n) lam)
    (hcomm : ∀ a b : Fin n,
      A.comp (youngAmbientRotation lam a b) =
        (youngAmbientRotation lam a b).comp A)
    (i : Fin (r + 1)) :
    ambientCartan hn i (youngEndomorphismHighestPolynomial hn lam hdom A) =
      ((2 * lam i : ℕ) : ℂ) •
        youngEndomorphismHighestPolynomial hn lam hdom A := by
  rw [← youngComplexPair_endomorphism_dominantHighest]
  rw [ambientCartan_eq_twice_I_complexRotation]
  change
    ((2 : ℂ) * Complex.I) •
      complexAmbientRotation (r := r)
        (oddCoordinate hn i) (evenCoordinate hn i)
        (youngComplexPair lam
          (A (dominantHighestRealVector hn lam hdom))
          (A (dominantHighestImaginaryVector hn lam hdom))) = _
  apply rotationIntertwiner_complexRotation_eigen lam A hcomm
    (oddCoordinate hn i) (evenCoordinate hn i)
    ((2 : ℂ) * Complex.I) ((2 * lam i : ℕ) : ℂ)
    (dominantHighestRealVector hn lam hdom)
    (dominantHighestImaginaryVector hn lam hdom)
  rw [youngComplexPair_dominantHighest]
  change
    (((2 : ℂ) * Complex.I) •
      complexAmbientRotation (r := r)
        (oddCoordinate hn i) (evenCoordinate hn i))
        (dominantHighestWeightWitness hn lam hdom).polynomial = _
  rw [← ambientCartan_eq_twice_I_complexRotation]
  exact ambientCartan_dominantHighestWeightWitness hn lam hdom i

theorem rotationIntertwiner_totalAmbientCartan_dominantHighest
    {r n : ℕ} (hn : 2 * (r + 1) ≤ n)
    (lam : Fin (r + 1) → ℕ) (hdom : Antitone lam)
    (A : HarmonicYoungSpace (n := n) lam →ₗ[ℝ]
      HarmonicYoungSpace (n := n) lam)
    (hcomm : ∀ a b : Fin n,
      A.comp (youngAmbientRotation lam a b) =
        (youngAmbientRotation lam a b).comp A) :
    totalAmbientCartan hn
        (youngEndomorphismHighestPolynomial hn lam hdom A) =
      ((2 * (∑ i, lam i) : ℕ) : ℂ) •
        youngEndomorphismHighestPolynomial hn lam hdom A := by
  rw [totalAmbientCartan_apply]
  simp_rw [rotationIntertwiner_ambientCartan_dominantHighest
    hn lam hdom A hcomm]
  rw [← Finset.sum_smul]
  congr 1
  simp [Finset.mul_sum]

theorem rotationIntertwiner_dominantHighest_mem_ambientIsotropic_of_maximalCartan_range
    {r n : ℕ} (hn : 2 * (r + 1) ≤ n)
    (lam : Fin (r + 1) → ℕ) (hdom : Antitone lam)
    (A : HarmonicYoungSpace (n := n) lam →ₗ[ℝ]
      HarmonicYoungSpace (n := n) lam)
    (hcomm : ∀ a b : Fin n,
      A.comp (youngAmbientRotation lam a b) =
        (youngAmbientRotation lam a b).comp A)
    (hrange : ∀ (f : MvPolynomial (Fin ((r + 1) * n)) ℂ) (d : ℕ),
      f.IsHomogeneous d →
      totalAmbientCartan hn f = ((2 * d : ℕ) : ℂ) • f →
      ∃ q : SourceMatrix (r + 1), nullSubstitution hn q = f) :
    youngEndomorphismHighestPolynomial hn lam hdom A ∈
      ambientIsotropicHighestSubmodule hn lam := by
  apply (mem_ambientIsotropicHighestSubmodule hn lam _).mpr
  refine ⟨hrange _ (∑ i, lam i)
      (youngEndomorphismHighestPolynomial_isHomogeneous hn lam hdom A)
      (rotationIntertwiner_totalAmbientCartan_dominantHighest
        hn lam hdom A hcomm), ?_, ?_, ?_⟩
  · intro i
    exact rowDerivation_self_youngComplexPair lam
      (A (dominantHighestRealVector hn lam hdom))
      (A (dominantHighestImaginaryVector hn lam hdom)) i
  · exact rotationIntertwiner_ambientCartan_dominantHighest
      hn lam hdom A hcomm
  · intro i j hij
    exact rowDerivation_upper_youngComplexPair lam
      (A (dominantHighestRealVector hn lam hdom))
      (A (dominantHighestImaginaryVector hn lam hdom)) i j hij

theorem rotationIntertwiner_dominantHighest_mem_ambientIsotropic
    {r n : ℕ} (hn : 2 * (r + 1) ≤ n)
    (lam : Fin (r + 1) → ℕ) (hdom : Antitone lam)
    (A : HarmonicYoungSpace (n := n) lam →ₗ[ℝ]
      HarmonicYoungSpace (n := n) lam)
    (hcomm : ∀ a b : Fin n,
      A.comp (youngAmbientRotation lam a b) =
        (youngAmbientRotation lam a b).comp A) :
    youngEndomorphismHighestPolynomial hn lam hdom A ∈
      ambientIsotropicHighestSubmodule hn lam :=
  rotationIntertwiner_dominantHighest_mem_ambientIsotropic_of_maximalCartan_range
    hn lam hdom A hcomm
    (fun f d hfhom hcartan =>
      maximalTotalAmbientCartan_mem_nullSubstitution_range
        hn f d hfhom hcartan)

end HigherYoungArbitraryRankDominantHighestLinePreservation

end

namespace HigherHarmonicYoung

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1600000

open scoped BigOperators InnerProductSpace TensorProduct

namespace ArbitraryRowRaiseTensorGram

open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRankInternalRowLowerGram
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRowDownstreamActualChannels
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRowRaiseLowerTensorTrace
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRowRaisingSchurTraceGram
open MetricCodes.Spherical.HigherHarmonicYoung.IsotropicAmbientHighestLine
open MetricCodes.Spherical.HigherYoungArbitraryRankGelfandTsetlinHighestEigenpair
open MetricCodes.Spherical.HigherYoungArbitraryRankDominantHighestLinePreservation
open MetricCodes.Spherical.HigherYoungCyclicHighestSchur
open MetricCodes.Spherical.HigherYoungPenultimateRowProjectedLower

@[simp] theorem arbitraryRowRaisingGramScalar_eq_tensorGramScalar
    {r n : ℕ} (high : Fin (r + 1) → ℕ) (row : Fin (r + 1)) :
    arbitraryRowRaisingGramScalar (n := n) high row =
      arbitraryRowRaiseTensorGramScalar (n := n) high row := rfl

theorem youngClebschRaise_arbitrary_inner_of_highestLine_and_cyclic
    {r n : ℕ} (high : Fin (r + 1) → ℕ) (row : Fin (r + 1))
    (ha : 0 < high row)
    (hn : 2 * (r + 1) ≤ n)
    (hdomhigh : Antitone high)
    (hdomlow : Antitone (loweredInternalYoungWeight high row))
    (hhighest :
      youngEndomorphismHighestPolynomial hn
          (loweredInternalYoungWeight high row) hdomlow
          ((youngClebschRaise (n := n) high
            (loweredInternalYoungWeight high row)
            (loweredInternalYoungWeight_sum_add_one high row ha)
            row).adjoint.comp
            (youngClebschRaise (n := n) high
              (loweredInternalYoungWeight high row)
              (loweredInternalYoungWeight_sum_add_one high row ha)
              row)) ∈
        ambientIsotropicHighestSubmodule hn
          (loweredInternalYoungWeight high row))
    (hcyclic : dominantHighestRotationWordSpan hn
      (loweredInternalYoungWeight high row) hdomlow = ⊤)
    (p q : HarmonicYoungSpace (n := n)
      (loweredInternalYoungWeight high row)) :
    ⟪youngClebschRaise high (loweredInternalYoungWeight high row)
        (loweredInternalYoungWeight_sum_add_one high row ha) row p,
      youngClebschRaise high (loweredInternalYoungWeight high row)
        (loweredInternalYoungWeight_sum_add_one high row ha) row q⟫_ℝ =
      arbitraryRowRaiseTensorGramScalar (n := n) high row * ⟪p, q⟫_ℝ := by
  obtain ⟨c, hreal, himaginary⟩ :=
    youngEndomorphism_dominantHighest_eigenpair hn
      (loweredInternalYoungWeight high row) hdomlow
      ((youngClebschRaise (n := n) high
        (loweredInternalYoungWeight high row)
        (loweredInternalYoungWeight_sum_add_one high row ha) row).adjoint.comp
        (youngClebschRaise (n := n) high
          (loweredInternalYoungWeight high row)
          (loweredInternalYoungWeight_sum_add_one high row ha) row)) hhighest
  simpa only [arbitraryRowRaisingGramScalar_eq_tensorGramScalar] using
    youngClebschRaise_arbitrary_inner_of_dominantCyclicHighest high row
      ha hn hdomhigh hdomlow c hreal himaginary hcyclic p q

theorem arbitraryRowRaiseTensorGram_pos
    {r n : ℕ} (high : Fin (r + 1) → ℕ)
    (row : Fin (r + 1))
    (hn : 2 * (r + 1) ≤ n)
    (ha : 0 < high row)
    (hdomhigh : Antitone high)
    (hdomlow : Antitone (loweredInternalYoungWeight high row))
    (hstrict : ∀ j : Fin (r + 1),
      j.val = row.val + 1 → high j < high row) :
    0 < arbitraryRowRaiseTensorGramScalar (n := n) high row :=
  arbitraryRowRaiseTensorGramScalar_pos high row hn ha
    hdomhigh hdomlow hstrict

theorem youngClebschRaise_arbitrary_inner_of_cyclic
    {r n : ℕ} (high : Fin (r + 1) → ℕ) (row : Fin (r + 1))
    (ha : 0 < high row)
    (hn : 2 * (r + 1) ≤ n)
    (hdomhigh : Antitone high)
    (hdomlow : Antitone (loweredInternalYoungWeight high row))
    (hcyclic : dominantHighestRotationWordSpan hn
      (loweredInternalYoungWeight high row) hdomlow = ⊤)
    (p q : HarmonicYoungSpace (n := n)
      (loweredInternalYoungWeight high row)) :
    ⟪youngClebschRaise high (loweredInternalYoungWeight high row)
        (loweredInternalYoungWeight_sum_add_one high row ha) row p,
      youngClebschRaise high (loweredInternalYoungWeight high row)
        (loweredInternalYoungWeight_sum_add_one high row ha) row q⟫_ℝ =
      arbitraryRowRaiseTensorGramScalar (n := n) high row * ⟪p, q⟫_ℝ := by
  apply youngClebschRaise_arbitrary_inner_of_highestLine_and_cyclic
    high row ha hn hdomhigh hdomlow
  · apply rotationIntertwiner_dominantHighest_mem_ambientIsotropic
      hn (loweredInternalYoungWeight high row) hdomlow
      ((youngClebschRaise (n := n) high
        (loweredInternalYoungWeight high row)
        (loweredInternalYoungWeight_sum_add_one high row ha)
        row).adjoint.comp
        (youngClebschRaise (n := n) high
          (loweredInternalYoungWeight high row)
          (loweredInternalYoungWeight_sum_add_one high row ha)
          row))
    exact youngClebschRaise_gram_rotation_intertwine
      high (loweredInternalYoungWeight high row)
      (loweredInternalYoungWeight_sum_add_one high row ha) row
  · exact hcyclic

end ArbitraryRowRaiseTensorGram

end

namespace UniversalBGGRootComplex

noncomputable section

set_option autoImplicit false

open MetricCodes.Spherical.HigherHarmonicYoung

abbrev PositiveRoot (r : ℕ) :=
  {z : Fin (r + 1) × Fin (r + 1) // z.1 < z.2}

def positiveRootOperator {r : ℕ} (n : ℕ) (α : PositiveRoot r) :
    PolynomialSpace r n →ₗ[ℝ] PolynomialSpace r n :=
  polarization r n α.val.2 α.val.1

@[simp] theorem positiveRootOperator_apply {r n : ℕ}
    (α : PositiveRoot r) (p : PolynomialSpace r n) :
    positiveRootOperator n α p =
      polarization r n α.val.2 α.val.1 p := rfl

end

noncomputable section

set_option autoImplicit false

variable {α : Type*} [LinearOrder α]

def exteriorRootSign (s : Finset α) (a : α) : ℤ :=
  (-1 : ℤ) ^ (s.filter fun x => x < a).card

theorem exteriorRoot_predecessorCard_erase_lt (s : Finset α) {a b : α}
    (ha : a ∈ s) (hab : a < b) :
    (s.filter fun x => x < b).card =
      ((s.erase a).filter fun x => x < b).card + 1 := by
  have hamem : a ∈ s.filter fun x => x < b := by
    simp [ha, hab]
  rw [Finset.filter_erase]
  exact (Finset.card_erase_add_one hamem).symm

theorem exteriorRoot_predecessors_erase_not_lt (s : Finset α) {a b : α}
    (hab : ¬ a < b) :
    (s.erase a).filter (fun x => x < b) =
      s.filter (fun x => x < b) := by
  ext x
  simp only [Finset.mem_filter, Finset.mem_erase]
  constructor
  · rintro ⟨⟨_, hx⟩, hxb⟩
    exact ⟨hx, hxb⟩
  · rintro ⟨hx, hxb⟩
    refine ⟨⟨?_, hx⟩, hxb⟩
    intro hxa
    exact hab (hxa ▸ hxb)

theorem exteriorRootSign_erase_of_lt (s : Finset α) {a b : α}
    (ha : a ∈ s) (hab : a < b) :
    exteriorRootSign s b = - exteriorRootSign (s.erase a) b := by
  unfold exteriorRootSign
  rw [exteriorRoot_predecessorCard_erase_lt s ha hab, pow_succ]
  ring

theorem exteriorRootSign_erase_of_not_lt (s : Finset α) {a b : α}
    (hab : ¬ a < b) :
    exteriorRootSign (s.erase a) b = exteriorRootSign s b := by
  unfold exteriorRootSign
  rw [exteriorRoot_predecessors_erase_not_lt s hab]

theorem exteriorRootSign_erase_anticommute (s : Finset α) {a b : α}
    (ha : a ∈ s) (hb : b ∈ s) (hab : a ≠ b) :
    exteriorRootSign s a * exteriorRootSign (s.erase a) b =
      -(exteriorRootSign s b * exteriorRootSign (s.erase b) a) := by
  rcases lt_or_gt_of_ne hab with hab | hba
  · rw [exteriorRootSign_erase_of_lt s ha hab]
    rw [exteriorRootSign_erase_of_not_lt s (not_lt_of_gt hab)]
    ring
  · rw [exteriorRootSign_erase_of_lt s hb hba]
    rw [exteriorRootSign_erase_of_not_lt s (not_lt_of_gt hba)]
    ring

end

noncomputable section

set_option autoImplicit false

open scoped BigOperators
open MetricCodes.Spherical.HigherHarmonicYoung

abbrev RootWedge (r k : ℕ) :=
  {S : Finset (PositiveRoot r) // S.card = k}

def positiveRootFirst {r : ℕ} (α : PositiveRoot r) : Fin (r + 1) :=
  α.val.1

def positiveRootSecond {r : ℕ} (α : PositiveRoot r) : Fin (r + 1) :=
  α.val.2

@[simp] theorem positiveRootFirst_lt_second {r : ℕ}
    (α : PositiveRoot r) : positiveRootFirst α < positiveRootSecond α :=
  α.property

theorem positiveRootFirst_ne_second {r : ℕ} (α : PositiveRoot r) :
    positiveRootFirst α ≠ positiveRootSecond α :=
  ne_of_lt (positiveRootFirst_lt_second α)

def rootCharge {r : ℕ} (α : PositiveRoot r)
    (i : Fin (r + 1)) : ℤ :=
  if i = positiveRootFirst α then 1
  else if i = positiveRootSecond α then -1
  else 0

@[simp] theorem rootCharge_first {r : ℕ} (α : PositiveRoot r) :
    rootCharge α (positiveRootFirst α) = 1 := by
  simp [rootCharge]

@[simp] theorem rootCharge_second {r : ℕ} (α : PositiveRoot r) :
    rootCharge α (positiveRootSecond α) = -1 := by
  simp [rootCharge, (positiveRootFirst_ne_second α).symm]

theorem rootCharge_eq_zero_of_ne {r : ℕ}
    (α : PositiveRoot r) (i : Fin (r + 1))
    (hfirst : i ≠ positiveRootFirst α)
    (hsecond : i ≠ positiveRootSecond α) :
    rootCharge α i = 0 := by
  simp [rootCharge, hfirst, hsecond]

def rootFamilyCharge {r : ℕ} (S : Finset (PositiveRoot r))
    (i : Fin (r + 1)) : ℤ :=
  ∑ α ∈ S, rootCharge α i

@[simp] theorem rootFamilyCharge_empty {r : ℕ}
    (i : Fin (r + 1)) :
    rootFamilyCharge (∅ : Finset (PositiveRoot r)) i = 0 := by
  simp [rootFamilyCharge]

@[simp] theorem rootFamilyCharge_singleton {r : ℕ}
    (α : PositiveRoot r) (i : Fin (r + 1)) :
    rootFamilyCharge ({α} : Finset (PositiveRoot r)) i =
      rootCharge α i := by
  simp [rootFamilyCharge]

theorem rootFamilyCharge_insert {r : ℕ}
    (S : Finset (PositiveRoot r)) (α : PositiveRoot r)
    (hα : α ∉ S) (i : Fin (r + 1)) :
    rootFamilyCharge (insert α S) i =
      rootCharge α i + rootFamilyCharge S i := by
  simp [rootFamilyCharge, hα]

theorem rootFamilyCharge_erase {r : ℕ}
    (S : Finset (PositiveRoot r)) (α : PositiveRoot r)
    (hα : α ∈ S) (i : Fin (r + 1)) :
    rootFamilyCharge (S.erase α) i =
      rootFamilyCharge S i - rootCharge α i := by
  have h := rootFamilyCharge_insert (S.erase α) α
    (by simp) i
  rw [Finset.insert_erase hα] at h
  omega

def signedRootWeight {r : ℕ}
    (lam : Fin (r + 1) → ℕ)
    (S : Finset (PositiveRoot r))
    (i : Fin (r + 1)) : ℤ :=
  (lam i : ℤ) + rootFamilyCharge S i

theorem signedRootWeight_insert {r : ℕ}
    (lam : Fin (r + 1) → ℕ)
    (S : Finset (PositiveRoot r)) (α : PositiveRoot r)
    (hα : α ∉ S) (i : Fin (r + 1)) :
    signedRootWeight lam (insert α S) i =
      signedRootWeight lam S i + rootCharge α i := by
  rw [signedRootWeight, signedRootWeight,
    rootFamilyCharge_insert S α hα]
  omega

theorem signedRootWeight_erase {r : ℕ}
    (lam : Fin (r + 1) → ℕ)
    (S : Finset (PositiveRoot r)) (α : PositiveRoot r)
    (hα : α ∈ S) (i : Fin (r + 1)) :
    signedRootWeight lam (S.erase α) i =
      signedRootWeight lam S i - rootCharge α i := by
  rw [signedRootWeight, signedRootWeight,
    rootFamilyCharge_erase S α hα]
  omega

abbrev AdmissibleRootWedge {r : ℕ}
    (lam : Fin (r + 1) → ℕ) (k : ℕ) :=
  {S : RootWedge r k // ∀ i, 0 ≤ signedRootWeight lam S.val i}

def rootWedgeWeight {r k : ℕ}
    (lam : Fin (r + 1) → ℕ)
    (S : AdmissibleRootWedge lam k)
    (i : Fin (r + 1)) : ℕ :=
  (signedRootWeight lam S.val.val i).toNat

@[simp] theorem rootWedgeWeight_cast {r k : ℕ}
    (lam : Fin (r + 1) → ℕ)
    (S : AdmissibleRootWedge lam k)
    (i : Fin (r + 1)) :
    (rootWedgeWeight lam S i : ℤ) =
      signedRootWeight lam S.val.val i := by
  simp [rootWedgeWeight, Int.toNat_of_nonneg (S.property i)]

abbrev RootJointHarmonicChain {r : ℕ}
    (n : ℕ) (lam : Fin (r + 1) → ℕ) (k : ℕ) :=
  ∀ S : AdmissibleRootWedge lam k,
    JointHarmonicWeightSpace n (rootWedgeWeight lam S)

abbrev RootPolynomialChain (r n k : ℕ) :=
  RootWedge r k → PolynomialSpace r n

end

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 800000

open scoped BigOperators
open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherHarmonicYoung.BGGRootComplex

abbrev RootVector (r : ℕ) := PositiveRoot r →₀ ℝ

def rootStructureConstant {r : ℕ} (α β γ : PositiveRoot r) : ℝ :=
  (if α.val.1 = β.val.2 ∧ γ.val = (β.val.1, α.val.2) then 1 else 0) -
    (if β.val.1 = α.val.2 ∧ γ.val = (α.val.1, β.val.2) then 1 else 0)

def rootBracket {r : ℕ} (α β : PositiveRoot r) : RootVector r :=
  ∑ γ : PositiveRoot r,
    rootStructureConstant α β γ • Finsupp.single γ (1 : ℝ)

@[simp] theorem rootBracket_apply {r : ℕ} (α β γ : PositiveRoot r) :
    rootBracket α β γ = rootStructureConstant α β γ := by
  classical
  simp [rootBracket, Finsupp.single_apply, apply_ite]

def rootAction {r : ℕ} (n : ℕ) :
    RootVector r →ₗ[ℝ]
      (PolynomialSpace r n →ₗ[ℝ] PolynomialSpace r n) :=
  Finsupp.linearCombination ℝ (positiveRootOperator n)

@[simp] theorem rootAction_single {r n : ℕ} (α : PositiveRoot r) (c : ℝ) :
    rootAction n (Finsupp.single α c) = c • positiveRootOperator n α := by
  simp [rootAction]

theorem positiveRootOperator_commutator {r n : ℕ}
    (α β : PositiveRoot r) :
    (positiveRootOperator n α).comp (positiveRootOperator n β) -
        (positiveRootOperator n β).comp (positiveRootOperator n α) =
      ∑ γ : PositiveRoot r,
        rootStructureConstant α β γ • positiveRootOperator n γ := by
  classical
  apply LinearMap.ext
  intro p
  have hcomm := polarization_polarization_commutator
    (r := r) (n := n) α.val.2 α.val.1 β.val.2 β.val.1 p
  simp only [LinearMap.sub_apply, LinearMap.comp_apply,
    LinearMap.sum_apply, LinearMap.smul_apply,
    positiveRootOperator_apply]
  change
    polarization r n α.val.2 α.val.1
        (polarization r n β.val.2 β.val.1 p) -
      polarization r n β.val.2 β.val.1
        (polarization r n α.val.2 α.val.1 p) =
      ∑ γ : PositiveRoot r,
        rootStructureConstant α β γ •
          polarization r n γ.val.2 γ.val.1 p
  rw [hcomm]
  have hcancel : ∀ x y z : PolynomialSpace r n,
      (x + y - z) - x = y - z := by
    intro x y z
    abel
  rw [hcancel]
  unfold rootStructureConstant
  simp_rw [sub_smul, Finset.sum_sub_distrib]
  by_cases hfirst : α.val.1 = β.val.2
  · have hγfirst : β.val.1 < α.val.2 :=
      lt_trans β.property (hfirst ▸ α.property)
    let γfirst : PositiveRoot r := ⟨(β.val.1, α.val.2), hγfirst⟩
    have hfirstsum :
        (∑ γ : PositiveRoot r,
          (if α.val.1 = β.val.2 ∧
              γ.val = (β.val.1, α.val.2)
            then (1 : ℝ) else 0) •
              polarization r n γ.val.2 γ.val.1 p) =
          polarization r n α.val.2 β.val.1 p := by
      simp only [hfirst, true_and]
      have heq : ∀ γ : PositiveRoot r,
          γ.val = (β.val.1, α.val.2) ↔ γ = γfirst := by
        intro γ
        constructor
        · intro h
          apply Subtype.ext
          exact h
        · intro h
          subst γ
          rfl
      simp_rw [heq]
      simp [γfirst]
    rw [hfirstsum]
    by_cases hsecond : β.val.1 = α.val.2
    · have hcontra : False := by
        have := α.property
        have := β.property
        omega
      exact hcontra.elim
    · have hsecondsum :
          (∑ γ : PositiveRoot r,
            (if β.val.1 = α.val.2 ∧
                γ.val = (α.val.1, β.val.2)
              then (1 : ℝ) else 0) •
                polarization r n γ.val.2 γ.val.1 p) = 0 := by
          simp [hsecond]
      rw [hsecondsum]
      simp [hfirst, hsecond]
  · have hfirstsum :
        (∑ γ : PositiveRoot r,
          (if α.val.1 = β.val.2 ∧
              γ.val = (β.val.1, α.val.2)
            then (1 : ℝ) else 0) •
              polarization r n γ.val.2 γ.val.1 p) = 0 := by
        simp [hfirst]
    rw [hfirstsum]
    by_cases hsecond : β.val.1 = α.val.2
    · have hγsecond : α.val.1 < β.val.2 :=
        lt_trans α.property (hsecond ▸ β.property)
      let γsecond : PositiveRoot r := ⟨(α.val.1, β.val.2), hγsecond⟩
      have hsecondsum :
          (∑ γ : PositiveRoot r,
            (if β.val.1 = α.val.2 ∧
                γ.val = (α.val.1, β.val.2)
              then (1 : ℝ) else 0) •
                polarization r n γ.val.2 γ.val.1 p) =
            polarization r n β.val.2 α.val.1 p := by
        simp only [hsecond, true_and]
        have heq : ∀ γ : PositiveRoot r,
            γ.val = (α.val.1, β.val.2) ↔ γ = γsecond := by
          intro γ
          constructor
          · intro h
            apply Subtype.ext
            exact h
          · intro h
            subst γ
            rfl
        simp_rw [heq]
        simp [γsecond]
      rw [hsecondsum]
      simp [hfirst, hsecond]
    · simp [hfirst, hsecond]

theorem rootAction_rootBracket {r n : ℕ} (α β : PositiveRoot r) :
    rootAction n (rootBracket α β) =
      (positiveRootOperator n α).comp (positiveRootOperator n β) -
        (positiveRootOperator n β).comp (positiveRootOperator n α) := by
  rw [positiveRootOperator_commutator]
  simp [rootBracket, map_sum, map_smul]

end

noncomputable section

set_option autoImplicit false

open scoped BigOperators
open MetricCodes.Spherical.HigherHarmonicYoung

instance positiveRootLinearOrder (r : ℕ) : LinearOrder (PositiveRoot r) :=
  LinearOrder.lift'
    (fun α : PositiveRoot r =>
      (finProdFinEquiv (m := r + 1) (n := r + 1)) α.val)
    (fun α β h =>
      Subtype.ext ((finProdFinEquiv (m := r + 1) (n := r + 1)).injective h))

def rootWedgeInsert {r k : ℕ} (T : RootWedge r k)
    (α : PositiveRoot r) (hα : α ∉ T.val) : RootWedge r (k + 1) :=
  ⟨insert α T.val, by simp [hα, T.property]⟩

@[simp] theorem rootWedgeInsert_val {r k : ℕ} (T : RootWedge r k)
    (α : PositiveRoot r) (hα : α ∉ T.val) :
    (rootWedgeInsert T α hα).val = insert α T.val := rfl

def realExteriorRootSign {α : Type*} [LinearOrder α]
    (S : Finset α) (a : α) : ℝ :=
  (exteriorRootSign S a : ℝ)

def rootActionBoundary (r n k : ℕ) :
    RootPolynomialChain r n (k + 1) →ₗ[ℝ]
      RootPolynomialChain r n k where
  toFun f T :=
    ∑ α : PositiveRoot r,
      if hα : α ∈ T.val then 0
      else realExteriorRootSign (insert α T.val) α •
        positiveRootOperator n α (f (rootWedgeInsert T α hα))
  map_add' f g := by
    funext T
    classical
    simp only [Pi.add_apply]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro α _
    split_ifs with hα
    · simp
    · simp only [Pi.add_apply, map_add, smul_add]
  map_smul' c f := by
    funext T
    classical
    simp only [Pi.smul_apply, RingHom.id_apply]
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro α _
    split_ifs with hα
    · simp
    · simp only [Pi.smul_apply, map_smul, smul_smul, mul_comm]

@[simp] theorem rootActionBoundary_apply (r n k : ℕ)
    (f : RootPolynomialChain r n (k + 1)) (T : RootWedge r k) :
    rootActionBoundary r n k f T =
      ∑ α : PositiveRoot r,
        if hα : α ∈ T.val then 0
        else realExteriorRootSign (insert α T.val) α •
          positiveRootOperator n α (f (rootWedgeInsert T α hα)) := rfl

theorem realExteriorRootSign_erase_anticommute
    {α : Type*} [LinearOrder α] (S : Finset α) {a b : α}
    (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b) :
    realExteriorRootSign S a * realExteriorRootSign (S.erase a) b =
      -(realExteriorRootSign S b *
          realExteriorRootSign (S.erase b) a) := by
  unfold realExteriorRootSign
  exact_mod_cast exteriorRootSign_erase_anticommute S ha hb hab

end

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 400000

open scoped BigOperators
open MetricCodes.Spherical.HigherHarmonicYoung

def lowerRootWeight {r : ℕ} (μ : Fin (r + 1) → ℕ)
    (α : PositiveRoot r) (i : Fin (r + 1)) : ℕ :=
  if i = positiveRootFirst α then μ i - 1
  else if i = positiveRootSecond α then μ i + 1
  else μ i

@[simp] theorem lowerRootWeight_first {r : ℕ}
    (μ : Fin (r + 1) → ℕ) (α : PositiveRoot r) :
    lowerRootWeight μ α (positiveRootFirst α) =
      μ (positiveRootFirst α) - 1 := by
  simp [lowerRootWeight]

@[simp] theorem lowerRootWeight_second {r : ℕ}
    (μ : Fin (r + 1) → ℕ) (α : PositiveRoot r) :
    lowerRootWeight μ α (positiveRootSecond α) =
      μ (positiveRootSecond α) + 1 := by
  simp [lowerRootWeight, (positiveRootFirst_ne_second α).symm]

theorem lowerRootWeight_other {r : ℕ}
    (μ : Fin (r + 1) → ℕ) (α : PositiveRoot r)
    (i : Fin (r + 1))
    (hfirst : i ≠ positiveRootFirst α)
    (hsecond : i ≠ positiveRootSecond α) :
    lowerRootWeight μ α i = μ i := by
  simp [lowerRootWeight, hfirst, hsecond]

def rootTransferBase {r : ℕ} (μ : Fin (r + 1) → ℕ)
    (α : PositiveRoot r) : Fin (r + 1) → ℕ :=
  Function.update μ (positiveRootFirst α)
    (μ (positiveRootFirst α) - 1)

theorem rootTransferSource_eq {r : ℕ}
    (μ : Fin (r + 1) → ℕ) (α : PositiveRoot r)
    (hμ : 0 < μ (positiveRootFirst α)) :
    μ = Function.update (rootTransferBase μ α)
      (positiveRootFirst α)
      (rootTransferBase μ α (positiveRootFirst α) + 1) := by
  funext i
  by_cases hi : i = positiveRootFirst α
  · subst i
    simp [rootTransferBase]
    omega
  · simp [rootTransferBase, hi]

theorem rootTransferTarget_eq {r : ℕ}
    (μ : Fin (r + 1) → ℕ) (α : PositiveRoot r) :
    lowerRootWeight μ α =
      Function.update (rootTransferBase μ α)
        (positiveRootSecond α)
        (rootTransferBase μ α (positiveRootSecond α) + 1) := by
  funext i
  by_cases hfirst : i = positiveRootFirst α
  · subst i
    have hne := positiveRootFirst_ne_second α
    simp [lowerRootWeight, rootTransferBase, hne]
  · by_cases hsecond : i = positiveRootSecond α
    · subst i
      have hne := (positiveRootFirst_ne_second α).symm
      simp [lowerRootWeight, rootTransferBase, hne]
    · simp [lowerRootWeight, rootTransferBase, hfirst, hsecond]

def weightedPositiveRootOperator {r : ℕ} (n : ℕ)
    (μ : Fin (r + 1) → ℕ) (α : PositiveRoot r)
    (hμ : 0 < μ (positiveRootFirst α)) :
    JointHarmonicWeightSpace n μ →ₗ[ℝ]
      JointHarmonicWeightSpace n (lowerRootWeight μ α) where
  toFun p := by
    refine ⟨⟨polarization r n (positiveRootSecond α)
      (positiveRootFirst α) (p.val : PolynomialSpace r n), ?_⟩, ?_⟩
    · rw [rootTransferTarget_eq μ α]
      apply polarization_mem_youngMultihomogeneous_transfer
        (rootTransferBase μ α) (positiveRootSecond α)
        (positiveRootFirst α)
        (Ne.symm (positiveRootFirst_ne_second α))
      rw [← rootTransferSource_eq μ α hμ]
      exact p.val.property
    · exact polarization_mem_traceFreeSubmodule
        (positiveRootSecond α) (positiveRootFirst α)
        (p.val : PolynomialSpace r n) p.property
  map_add' p q := by
    apply Subtype.ext
    apply Subtype.ext
    exact map_add (polarization r n
      (positiveRootSecond α) (positiveRootFirst α))
      (p.val : PolynomialSpace r n) (q.val : PolynomialSpace r n)
  map_smul' c p := by
    apply Subtype.ext
    apply Subtype.ext
    exact map_smul (polarization r n
      (positiveRootSecond α) (positiveRootFirst α)) c
      (p.val : PolynomialSpace r n)

def weightedPositiveRootOperatorStar {r : ℕ} (n : ℕ)
    (μ : Fin (r + 1) → ℕ) (α : PositiveRoot r)
    (hμ : 0 < μ (positiveRootFirst α)) :
    JointHarmonicWeightSpace n (lowerRootWeight μ α) →ₗ[ℝ]
      JointHarmonicWeightSpace n μ where
  toFun p := by
    refine ⟨⟨polarization r n (positiveRootFirst α)
      (positiveRootSecond α) (p.val : PolynomialSpace r n), ?_⟩, ?_⟩
    · have hweight :=
        (mem_youngMultihomogeneousSubmodule_iff_rowEuler
          (lowerRootWeight μ α) (p.val : PolynomialSpace r n)).mp
            p.val.property
      apply (mem_youngMultihomogeneousSubmodule_iff_rowEuler μ _).mpr
      intro k
      rw [rowEuler_polarization_commutator, hweight k, map_smul]
      by_cases hfirst : k = positiveRootFirst α
      · subst k
        have hne := positiveRootFirst_ne_second α
        have hcast :
            ((μ (positiveRootFirst α) - 1 : ℕ) : ℝ) + 1 =
              (μ (positiveRootFirst α) : ℝ) := by
          exact_mod_cast Nat.sub_add_cancel hμ
        simp only [ite_true, hne, ite_false,
          lowerRootWeight_first, sub_zero]
        rw [← hcast]
        module
      · by_cases hsecond : k = positiveRootSecond α
        · subst k
          have hne := (positiveRootFirst_ne_second α).symm
          simp [hne, lowerRootWeight_second,
            Nat.cast_add, add_smul]
        · simp [hfirst, hsecond, lowerRootWeight_other μ α k
            hfirst hsecond]
    · exact polarization_mem_traceFreeSubmodule
        (positiveRootFirst α) (positiveRootSecond α)
        (p.val : PolynomialSpace r n) p.property
  map_add' p q := by
    apply Subtype.ext
    apply Subtype.ext
    exact map_add (polarization r n
      (positiveRootFirst α) (positiveRootSecond α))
      (p.val : PolynomialSpace r n) (q.val : PolynomialSpace r n)
  map_smul' c p := by
    apply Subtype.ext
    apply Subtype.ext
    exact map_smul (polarization r n
      (positiveRootFirst α) (positiveRootSecond α)) c
      (p.val : PolynomialSpace r n)

@[simp] theorem weightedPositiveRootOperator_coe
    {r n : ℕ} (μ : Fin (r + 1) → ℕ) (α : PositiveRoot r)
    (hμ : 0 < μ (positiveRootFirst α))
    (p : JointHarmonicWeightSpace n μ) :
    (((weightedPositiveRootOperator n μ α hμ p).val :
      youngMultihomogeneousSubmodule n (lowerRootWeight μ α)) :
        PolynomialSpace r n) =
      positiveRootOperator n α (p.val : PolynomialSpace r n) := rfl

@[simp] theorem weightedPositiveRootOperatorStar_coe
    {r n : ℕ} (μ : Fin (r + 1) → ℕ) (α : PositiveRoot r)
    (hμ : 0 < μ (positiveRootFirst α))
    (q : JointHarmonicWeightSpace n (lowerRootWeight μ α)) :
    (((weightedPositiveRootOperatorStar n μ α hμ q).val :
      youngMultihomogeneousSubmodule n μ) : PolynomialSpace r n) =
      polarization r n (positiveRootFirst α) (positiveRootSecond α)
        (q.val : PolynomialSpace r n) := rfl

theorem lowerRootWeight_cast {r : ℕ}
    (μ : Fin (r + 1) → ℕ) (α : PositiveRoot r)
    (hμ : 0 < μ (positiveRootFirst α))
    (i : Fin (r + 1)) :
    ((lowerRootWeight μ α i : ℕ) : ℤ) =
      (μ i : ℤ) - rootCharge α i := by
  by_cases hfirst : i = positiveRootFirst α
  · subst i
    rw [lowerRootWeight_first, rootCharge_first]
    exact Int.ofNat_sub (show 1 ≤ μ (positiveRootFirst α) by omega)
  · by_cases hsecond : i = positiveRootSecond α
    · subst i
      rw [lowerRootWeight_second, rootCharge_second]
      simp
    · rw [lowerRootWeight_other μ α i hfirst hsecond,
        rootCharge_eq_zero_of_ne α i hfirst hsecond]
      simp

end

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 400000

open scoped BigOperators
open MetricCodes.Spherical.HigherHarmonicYoung

def rootAdmissibleInsert {r k : ℕ}
    (lam : Fin (r + 1) → ℕ)
    (T : AdmissibleRootWedge lam k)
    (α : PositiveRoot r) (hα : α ∉ T.val.val)
    (hadm : ∀ i, 0 ≤ signedRootWeight lam (insert α T.val.val) i) :
    AdmissibleRootWedge lam (k + 1) :=
  ⟨rootWedgeInsert T.val α hα, hadm⟩

@[simp] theorem rootAdmissibleInsert_val {r k : ℕ}
    (lam : Fin (r + 1) → ℕ)
    (T : AdmissibleRootWedge lam k)
    (α : PositiveRoot r) (hα : α ∉ T.val.val)
    (hadm : ∀ i, 0 ≤ signedRootWeight lam (insert α T.val.val) i) :
    (rootAdmissibleInsert lam T α hα hadm).val.val =
      insert α T.val.val := rfl

theorem rootAdmissibleInsert_weight_charge {r k : ℕ}
    (lam : Fin (r + 1) → ℕ)
    (T : AdmissibleRootWedge lam k)
    (α : PositiveRoot r) (hα : α ∉ T.val.val)
    (hadm : ∀ i, 0 ≤ signedRootWeight lam (insert α T.val.val) i)
    (i : Fin (r + 1)) :
    ((rootWedgeWeight lam (rootAdmissibleInsert lam T α hα hadm) i : ℕ) : ℤ) =
      (rootWedgeWeight lam T i : ℤ) + rootCharge α i := by
  rw [rootWedgeWeight_cast, rootWedgeWeight_cast]
  exact signedRootWeight_insert lam T.val.val α hα i

theorem rootAdmissibleInsert_first_pos {r k : ℕ}
    (lam : Fin (r + 1) → ℕ)
    (T : AdmissibleRootWedge lam k)
    (α : PositiveRoot r) (hα : α ∉ T.val.val)
    (hadm : ∀ i, 0 ≤ signedRootWeight lam (insert α T.val.val) i) :
    0 < rootWedgeWeight lam
      (rootAdmissibleInsert lam T α hα hadm) (positiveRootFirst α) := by
  have h := rootAdmissibleInsert_weight_charge lam T α hα hadm
    (positiveRootFirst α)
  rw [rootCharge_first] at h
  omega

theorem rootAdmissibleInsert_lowerRootWeight {r k : ℕ}
    (lam : Fin (r + 1) → ℕ)
    (T : AdmissibleRootWedge lam k)
    (α : PositiveRoot r) (hα : α ∉ T.val.val)
    (hadm : ∀ i, 0 ≤ signedRootWeight lam (insert α T.val.val) i) :
    lowerRootWeight
        (rootWedgeWeight lam (rootAdmissibleInsert lam T α hα hadm)) α =
      rootWedgeWeight lam T := by
  funext i
  have hlower := lowerRootWeight_cast
    (rootWedgeWeight lam (rootAdmissibleInsert lam T α hα hadm)) α
    (rootAdmissibleInsert_first_pos lam T α hα hadm) i
  have hinsert := rootAdmissibleInsert_weight_charge
    lam T α hα hadm i
  exact_mod_cast (by omega :
    ((lowerRootWeight
        (rootWedgeWeight lam (rootAdmissibleInsert lam T α hα hadm)) α i : ℕ) : ℤ) =
      (rootWedgeWeight lam T i : ℤ))

def jointHarmonicWeightCast {r : ℕ} (n : ℕ)
    (μ ν : Fin (r + 1) → ℕ) (h : μ = ν) :
    JointHarmonicWeightSpace n μ ≃ₗ[ℝ]
      JointHarmonicWeightSpace n ν := by
  subst ν
  exact LinearEquiv.refl ℝ _

@[simp] theorem jointHarmonicWeightCast_coe {r n : ℕ}
    (μ ν : Fin (r + 1) → ℕ) (h : μ = ν)
    (p : JointHarmonicWeightSpace n μ) :
    (((jointHarmonicWeightCast n μ ν h p).val :
      youngMultihomogeneousSubmodule n ν) : PolynomialSpace r n) =
      (p.val : PolynomialSpace r n) := by
  subst ν
  rfl

def weightedExteriorRootEdge {r k : ℕ}
    (n : ℕ) (lam : Fin (r + 1) → ℕ)
    (T : AdmissibleRootWedge lam k)
    (α : PositiveRoot r) (hα : α ∉ T.val.val)
    (hadm : ∀ i, 0 ≤ signedRootWeight lam (insert α T.val.val) i) :
    JointHarmonicWeightSpace n
        (rootWedgeWeight lam (rootAdmissibleInsert lam T α hα hadm)) →ₗ[ℝ]
      JointHarmonicWeightSpace n (rootWedgeWeight lam T) :=
  (jointHarmonicWeightCast n
    (lowerRootWeight
      (rootWedgeWeight lam (rootAdmissibleInsert lam T α hα hadm)) α)
    (rootWedgeWeight lam T)
    (rootAdmissibleInsert_lowerRootWeight lam T α hα hadm)).toLinearMap.comp
      (weightedPositiveRootOperator n
        (rootWedgeWeight lam (rootAdmissibleInsert lam T α hα hadm)) α
        (rootAdmissibleInsert_first_pos lam T α hα hadm))

def weightedExteriorActionDifferential {r : ℕ}
    (n : ℕ) (lam : Fin (r + 1) → ℕ) (k : ℕ) :
    RootJointHarmonicChain n lam (k + 1) →ₗ[ℝ]
      RootJointHarmonicChain n lam k where
  toFun f T :=
    ∑ α : PositiveRoot r,
      if hα : α ∈ T.val.val then 0
      else if hadm : ∀ i, 0 ≤ signedRootWeight lam
          (insert α T.val.val) i then
        realExteriorRootSign (insert α T.val.val) α •
          weightedExteriorRootEdge n lam T α hα hadm
            (f (rootAdmissibleInsert lam T α hα hadm))
      else 0
  map_add' f g := by
    funext T
    classical
    simp only [Pi.add_apply]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro α _
    split_ifs with hα hadm
    · simp
    · simp only [Pi.add_apply, map_add, smul_add]
    · simp
  map_smul' c f := by
    funext T
    classical
    simp only [Pi.smul_apply, RingHom.id_apply]
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro α _
    split_ifs with hα hadm
    · simp
    · simp only [Pi.smul_apply, map_smul, smul_smul, mul_comm]
    · simp

@[simp] theorem weightedExteriorActionDifferential_apply {r n k : ℕ}
    (lam : Fin (r + 1) → ℕ)
    (f : RootJointHarmonicChain n lam (k + 1))
    (T : AdmissibleRootWedge lam k) :
    weightedExteriorActionDifferential n lam k f T =
      ∑ α : PositiveRoot r,
        if hα : α ∈ T.val.val then 0
        else if hadm : ∀ i, 0 ≤ signedRootWeight lam
            (insert α T.val.val) i then
          realExteriorRootSign (insert α T.val.val) α •
            weightedExteriorRootEdge n lam T α hα hadm
              (f (rootAdmissibleInsert lam T α hα hadm))
        else 0 := rfl

end

end UniversalBGGRootComplex

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 800000

open scoped BigOperators
open ArbitraryRankMixedTraceRegularity

attribute [local instance] MvPolynomial.weightedGradedAlgebra

def youngGramPrefixIdeal (r n k : ℕ) : Ideal (PolynomialSpace r n) :=
  Ideal.ofList ((gramQuadraticList r n).take k)

def youngGramPrefixWeightSubmodule {r : ℕ}
    (n : ℕ) (lam : Fin (r + 1) → ℕ) (k : ℕ) :
    Submodule ℝ (youngMultihomogeneousSubmodule n lam) :=
  ((youngGramPrefixIdeal r n k).restrictScalars ℝ).comap
    (youngMultihomogeneousSubmodule n lam).subtype

abbrev YoungGramPrefixWeightQuotient {r : ℕ}
    (n : ℕ) (lam : Fin (r + 1) → ℕ) (k : ℕ) :=
  (youngMultihomogeneousSubmodule n lam) ⧸
    youngGramPrefixWeightSubmodule n lam k

@[simp] theorem mem_youngGramPrefixWeightSubmodule
    {r n : ℕ} (lam : Fin (r + 1) → ℕ) (k : ℕ)
    (p : youngMultihomogeneousSubmodule n lam) :
    p ∈ youngGramPrefixWeightSubmodule n lam k ↔
      (p : PolynomialSpace r n) ∈ youngGramPrefixIdeal r n k := Iff.rfl

@[simp] theorem youngGramPrefixIdeal_zero (r n : ℕ) :
    youngGramPrefixIdeal r n 0 = ⊥ := by
  simp [youngGramPrefixIdeal]

@[simp] theorem youngGramPrefixWeightSubmodule_zero {r n : ℕ}
    (lam : Fin (r + 1) → ℕ) :
    youngGramPrefixWeightSubmodule n lam 0 = ⊥ := by
  ext p
  simp [mem_youngGramPrefixWeightSubmodule,
    youngGramPrefixIdeal_zero]

def youngVariableRowWeight (r n : ℕ) :
    Fin ((r + 1) * n) → (Fin (r + 1) → ℕ) :=
  fun x => Pi.single
    ((finProdFinEquiv (m := r + 1) (n := n)).symm x).1 1

def youngGramPairDegree {r : ℕ}
    (i j : Fin (r + 1)) : Fin (r + 1) → ℕ :=
  Pi.single i 1 + Pi.single j 1

@[simp] theorem youngVariableRowWeight_variableIndex {r n : ℕ}
    (i : Fin (r + 1)) (k : Fin n) :
    youngVariableRowWeight r n (variableIndex i k) =
      Pi.single i 1 := by
  simp [youngVariableRowWeight, variableIndex]

theorem youngVariableRowWeight_weight
    {r n : ℕ} (d : Fin ((r + 1) * n) →₀ ℕ) :
    Finsupp.weight (youngVariableRowWeight r n) d =
      fun i : Fin (r + 1) => (rowExponent d i).degree := by
  classical
  ext i
  rw [Finsupp.weight_apply,
    Finsupp.sum_fintype d
      (fun x a => a • youngVariableRowWeight r n x)
      (by intro x; simp), rowExponent_degree]
  simp only [Finset.sum_apply]
  have h := Equiv.sum_comp
    (finProdFinEquiv (m := r + 1) (n := n))
    (fun x : Fin ((r + 1) * n) =>
      (d x • youngVariableRowWeight r n x) i)
  rw [← h]
  simp [Fintype.sum_prod_type, youngVariableRowWeight,
    variableIndex, Pi.single_apply]
  rw [Finset.sum_comm]
  simp

theorem youngMultihomogeneousSubmodule_eq_weightedHomogeneousSubmodule
    {r n : ℕ} (lam : Fin (r + 1) → ℕ) :
    youngMultihomogeneousSubmodule n lam =
      MvPolynomial.weightedHomogeneousSubmodule
        ℝ (youngVariableRowWeight r n) lam := by
  ext p
  rw [MvPolynomial.mem_weightedHomogeneousSubmodule]
  constructor
  · intro hp d hd
    rw [youngVariableRowWeight_weight]
    funext i
    exact youngMultihomogeneous_rowExponent_degree
      lam hp hd i
  · intro hp
    change p.support ⊆ youngMultihomogeneousExponents n lam
    intro d hd
    have hcoeff := MvPolynomial.mem_support_iff.mp hd
    have hweight := hp hcoeff
    rw [youngVariableRowWeight_weight] at hweight
    unfold youngMultihomogeneousExponents
    rw [Finset.mem_image]
    refine ⟨fun i => rowExponent d i, ?_,
      flattenRowExponents_rowExponent d⟩
    rw [mem_rowDegreeFamilies]
    intro i
    exact congrFun hweight i

theorem youngWeightedComponent_mem_youngMultihomogeneousSubmodule
    {r n : ℕ} (lam : Fin (r + 1) → ℕ)
    (p : PolynomialSpace r n) :
    MvPolynomial.weightedHomogeneousComponent
        (youngVariableRowWeight r n) lam p ∈
      youngMultihomogeneousSubmodule n lam := by
  rw [youngMultihomogeneousSubmodule_eq_weightedHomogeneousSubmodule]
  exact MvPolynomial.weightedHomogeneousComponent_mem
    (youngVariableRowWeight r n) p lam

theorem rowPairingPolynomial_isWeightedHomogeneous {r n : ℕ}
    (i j : Fin (r + 1)) :
    (rowPairingPolynomial (n := n) i j).IsWeightedHomogeneous
      (youngVariableRowWeight r n) (youngGramPairDegree i j) := by
  unfold rowPairingPolynomial
  apply MvPolynomial.IsWeightedHomogeneous.sum
  intro k _
  simpa [youngGramPairDegree] using
    (MvPolynomial.isWeightedHomogeneous_X ℝ
      (youngVariableRowWeight r n) (variableIndex i k)).mul
      (MvPolynomial.isWeightedHomogeneous_X ℝ
        (youngVariableRowWeight r n) (variableIndex j k))

theorem rowPairingPolynomial_isHomogeneousElem {r n : ℕ}
    (i j : Fin (r + 1)) :
    SetLike.IsHomogeneousElem
      (MvPolynomial.weightedHomogeneousSubmodule
        ℝ (youngVariableRowWeight r n))
      (rowPairingPolynomial (n := n) i j) :=
  ⟨youngGramPairDegree i j,
    rowPairingPolynomial_isWeightedHomogeneous i j⟩

theorem youngGramPrefixIdeal_isHomogeneous
    (r n k : ℕ) :
    (youngGramPrefixIdeal r n k).IsHomogeneous
      (MvPolynomial.weightedHomogeneousSubmodule
        ℝ (youngVariableRowWeight r n)) := by
  classical
  apply Ideal.homogeneous_span
  intro p hp
  change p ∈ (gramQuadraticList r n).take k at hp
  have hp' : p ∈ gramQuadraticList r n := List.mem_of_mem_take hp
  obtain ⟨z, _, rfl⟩ := List.mem_map.mp hp'
  exact rowPairingPolynomial_isHomogeneousElem z.val.1 z.val.2

theorem youngGramPrefixIdeal_weightedHomogeneousComponent_mem
    {r n k : ℕ} {p : PolynomialSpace r n}
    (hp : p ∈ youngGramPrefixIdeal r n k)
    (lam : Fin (r + 1) → ℕ) :
    MvPolynomial.weightedHomogeneousComponent
        (youngVariableRowWeight r n) lam p ∈
      youngGramPrefixIdeal r n k := by
  exact MvPolynomial.weightedHomogeneousComponent_mem_of_mem ℝ
    (youngVariableRowWeight r n)
    (youngGramPrefixIdeal_isHomogeneous r n k) hp lam

theorem finrank_youngGramPrefixWeightQuotient_add_finrank
    {r n : ℕ} (lam : Fin (r + 1) → ℕ) (k : ℕ) :
    Module.finrank ℝ (YoungGramPrefixWeightQuotient n lam k) +
        Module.finrank ℝ (youngGramPrefixWeightSubmodule n lam k) =
      ∏ i : Fin (r + 1),
        (n + lam i - 1).choose (lam i) := by
  rw [← finrank_youngMultihomogeneousSubmodule]
  exact Submodule.finrank_quotient_add_finrank _

theorem youngWeightedComponent_gram_mul
    {r n : ℕ} (i j : Fin (r + 1))
    (mu : Fin (r + 1) → ℕ) (p : PolynomialSpace r n) :
    MvPolynomial.weightedHomogeneousComponent
        (youngVariableRowWeight r n)
        (youngGramPairDegree i j + mu)
        (rowPairingPolynomial (n := n) i j * p) =
      rowPairingPolynomial (n := n) i j *
        MvPolynomial.weightedHomogeneousComponent
          (youngVariableRowWeight r n) mu p := by
  classical
  ext d
  rw [MvPolynomial.coeff_weightedHomogeneousComponent,
    MvPolynomial.coeff_mul, MvPolynomial.coeff_mul]
  by_cases hd :
      Finsupp.weight (youngVariableRowWeight r n) d =
        youngGramPairDegree i j + mu
  · rw [if_pos hd]
    apply Finset.sum_congr rfl
    intro ab hab
    by_cases hg :
        MvPolynomial.coeff ab.1
          (rowPairingPolynomial (n := n) i j) = 0
    · simp [hg]
    · have hga := rowPairingPolynomial_isWeightedHomogeneous i j hg
      have hab' := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
      have hb :
          Finsupp.weight (youngVariableRowWeight r n) ab.2 = mu := by
        apply add_left_cancel
        calc
          youngGramPairDegree i j +
              Finsupp.weight (youngVariableRowWeight r n) ab.2 =
            Finsupp.weight (youngVariableRowWeight r n) (ab.1 + ab.2) := by
              rw [map_add, hga]
          _ = Finsupp.weight (youngVariableRowWeight r n) d := by
            rw [hab']
          _ = youngGramPairDegree i j + mu := hd
      rw [MvPolynomial.coeff_weightedHomogeneousComponent, if_pos hb]
  · rw [if_neg hd]
    symm
    apply Finset.sum_eq_zero
    intro ab hab
    by_cases hg :
        MvPolynomial.coeff ab.1
          (rowPairingPolynomial (n := n) i j) = 0
    · simp [hg]
    · have hga := rowPairingPolynomial_isWeightedHomogeneous i j hg
      have hab' := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
      have hb :
          Finsupp.weight (youngVariableRowWeight r n) ab.2 ≠ mu := by
        intro h
        apply hd
        calc
          Finsupp.weight (youngVariableRowWeight r n) d =
              Finsupp.weight (youngVariableRowWeight r n)
                (ab.1 + ab.2) := by rw [hab']
          _ = Finsupp.weight (youngVariableRowWeight r n) ab.1 +
                Finsupp.weight (youngVariableRowWeight r n) ab.2 := by
              rw [map_add]
          _ = youngGramPairDegree i j + mu := by rw [hga, h]
      rw [MvPolynomial.coeff_weightedHomogeneousComponent, if_neg hb,
        mul_zero]

def youngGramPairWeightMultiplication
    {r : ℕ} (n : ℕ) (i j : Fin (r + 1))
    (mu : Fin (r + 1) → ℕ) :
    youngMultihomogeneousSubmodule n mu →ₗ[ℝ]
      youngMultihomogeneousSubmodule n (youngGramPairDegree i j + mu) where
  toFun p := ⟨rowPairingPolynomial (n := n) i j *
    (p : PolynomialSpace r n), by
      rw [youngMultihomogeneousSubmodule_eq_weightedHomogeneousSubmodule,
        MvPolynomial.mem_weightedHomogeneousSubmodule]
      apply (rowPairingPolynomial_isWeightedHomogeneous i j).mul
      rw [← MvPolynomial.mem_weightedHomogeneousSubmodule,
        ← youngMultihomogeneousSubmodule_eq_weightedHomogeneousSubmodule]
      exact p.property⟩
  map_add' p q := by
    apply Subtype.ext
    simp [mul_add]
  map_smul' c p := by
    apply Subtype.ext
    simp

theorem youngGramPrefixIdeal_succ
    {r n k : ℕ} (hk : k < (ArbitraryRankMixedTraceRegularity.gramQuadraticList r n).length) :
    youngGramPrefixIdeal r n (k + 1) =
      youngGramPrefixIdeal r n k ⊔
        Ideal.span
          ({(ArbitraryRankMixedTraceRegularity.gramQuadraticList r n)[k]} :
            Set (PolynomialSpace r n)) := by
  unfold youngGramPrefixIdeal
  rw [← List.take_concat_get'
    (ArbitraryRankMixedTraceRegularity.gramQuadraticList r n) k hk,
    Ideal.ofList_append]
  simp

theorem youngGramPrefixIdeal_le_succ
    {r n k : ℕ}
    (hk : k < (ArbitraryRankMixedTraceRegularity.gramQuadraticList r n).length) :
    youngGramPrefixIdeal r n k ≤ youngGramPrefixIdeal r n (k + 1) := by
  rw [youngGramPrefixIdeal_succ hk]
  exact le_sup_left

theorem youngGramPrefixWeightSubmodule_le_succ
    {r n k : ℕ} (lam : Fin (r + 1) → ℕ)
    (hk : k < (ArbitraryRankMixedTraceRegularity.gramQuadraticList r n).length) :
    youngGramPrefixWeightSubmodule n lam k ≤
      youngGramPrefixWeightSubmodule n lam (k + 1) := by
  intro p hp
  exact youngGramPrefixIdeal_le_succ hk hp

def youngGramPrefixQuotientNext
    {r : ℕ} (n : ℕ) (lam : Fin (r + 1) → ℕ) (k : ℕ)
    (hk : k < (ArbitraryRankMixedTraceRegularity.gramQuadraticList r n).length) :
    YoungGramPrefixWeightQuotient n lam k →ₗ[ℝ]
      YoungGramPrefixWeightQuotient n lam (k + 1) :=
  (youngGramPrefixWeightSubmodule n lam k).mapQ
    (youngGramPrefixWeightSubmodule n lam (k + 1))
    LinearMap.id (by
      simpa using youngGramPrefixWeightSubmodule_le_succ lam hk)

theorem youngGramPrefixQuotientNext_surjective
    {r : ℕ} (n : ℕ) (lam : Fin (r + 1) → ℕ) (k : ℕ)
    (hk : k < (ArbitraryRankMixedTraceRegularity.gramQuadraticList r n).length) :
    Function.Surjective (youngGramPrefixQuotientNext n lam k hk) := by
  intro q
  obtain ⟨p, rfl⟩ :=
    (youngGramPrefixWeightSubmodule n lam (k + 1)).mkQ_surjective q
  refine ⟨(youngGramPrefixWeightSubmodule n lam k).mkQ p, ?_⟩
  rfl

def youngGramPairPrefixQuotientMultiplication
    {r : ℕ} (n : ℕ) (i j : Fin (r + 1))
    (mu : Fin (r + 1) → ℕ) (k : ℕ) :
    YoungGramPrefixWeightQuotient n mu k →ₗ[ℝ]
      YoungGramPrefixWeightQuotient n
        (youngGramPairDegree i j + mu) k :=
  (youngGramPrefixWeightSubmodule n mu k).mapQ
    (youngGramPrefixWeightSubmodule n
      (youngGramPairDegree i j + mu) k)
    (youngGramPairWeightMultiplication n i j mu) (by
      intro p hp
      exact (youngGramPrefixIdeal r n k).mul_mem_left
        (rowPairingPolynomial (n := n) i j) hp)

theorem youngGramPairPrefixQuotientMultiplication_injective
    {r : ℕ} (n : ℕ) (i j : Fin (r + 1))
    (mu : Fin (r + 1) → ℕ) (k : ℕ)
    (hreg : ∀ p : PolynomialSpace r n,
      rowPairingPolynomial (n := n) i j * p ∈
        youngGramPrefixIdeal r n k →
      p ∈ youngGramPrefixIdeal r n k) :
    Function.Injective
      (youngGramPairPrefixQuotientMultiplication n i j mu k) := by
  apply LinearMap.ker_eq_bot.mp
  apply (Submodule.eq_bot_iff _).mpr
  intro p hp
  induction p using Quotient.inductionOn with
  | _ p =>
      have hp' :
          rowPairingPolynomial (n := n) i j *
            (p : PolynomialSpace r n) ∈ youngGramPrefixIdeal r n k := by
        change
          Submodule.Quotient.mk
            (youngGramPairWeightMultiplication n i j mu p) = 0 at hp
        exact (Submodule.Quotient.mk_eq_zero
          (youngGramPrefixWeightSubmodule n
            (youngGramPairDegree i j + mu) k)).mp hp
      exact (Submodule.Quotient.mk_eq_zero
        (youngGramPrefixWeightSubmodule n mu k)).mpr (hreg _ hp')

theorem youngGramPairPrefixQuotient_exact
    {r : ℕ} (n : ℕ) (i j : Fin (r + 1))
    (mu : Fin (r + 1) → ℕ) (k : ℕ)
    (hk : k < (ArbitraryRankMixedTraceRegularity.gramQuadraticList r n).length)
    (hgen : (ArbitraryRankMixedTraceRegularity.gramQuadraticList r n)[k] =
      rowPairingPolynomial (n := n) i j) :
    LinearMap.range
        (youngGramPairPrefixQuotientMultiplication n i j mu k) =
      LinearMap.ker (youngGramPrefixQuotientNext n
        (youngGramPairDegree i j + mu) k hk) := by
  apply le_antisymm
  · rintro q ⟨v, rfl⟩
    induction v using Quotient.inductionOn with
    | _ v =>
        change Submodule.Quotient.mk
          (youngGramPairWeightMultiplication n i j mu v) = 0
        apply (Submodule.Quotient.mk_eq_zero
          (youngGramPrefixWeightSubmodule n
            (youngGramPairDegree i j + mu) (k + 1))).mpr
        have hg : rowPairingPolynomial (n := n) i j ∈
            youngGramPrefixIdeal r n (k + 1) := by
          rw [youngGramPrefixIdeal_succ hk, hgen]
          exact (show
            Ideal.span ({rowPairingPolynomial (n := n) i j} :
                Set (PolynomialSpace r n)) ≤
              youngGramPrefixIdeal r n k ⊔
                Ideal.span ({rowPairingPolynomial (n := n) i j} :
                  Set (PolynomialSpace r n)) from le_sup_right)
            (Ideal.subset_span (by simp))
        exact (youngGramPrefixIdeal r n (k + 1)).mul_mem_right
          (v : PolynomialSpace r n) hg
  · intro q hq
    induction q using Quotient.inductionOn with
    | _ p =>
        have hpnext : (p : PolynomialSpace r n) ∈
            youngGramPrefixIdeal r n (k + 1) := by
          change Submodule.Quotient.mk p = 0 at hq
          exact (Submodule.Quotient.mk_eq_zero
            (youngGramPrefixWeightSubmodule n
              (youngGramPairDegree i j + mu) (k + 1))).mp hq
        rw [youngGramPrefixIdeal_succ hk,
          hgen, sup_comm] at hpnext
        obtain ⟨b, u, hu, hdecomp⟩ :=
          Ideal.mem_span_singleton_sup.mp hpnext
        let v : youngMultihomogeneousSubmodule n mu :=
          ⟨MvPolynomial.weightedHomogeneousComponent
            (youngVariableRowWeight r n) mu b,
            youngWeightedComponent_mem_youngMultihomogeneousSubmodule mu b⟩
        refine ⟨(youngGramPrefixWeightSubmodule n mu k).mkQ v, ?_⟩
        change
          Submodule.Quotient.mk
              (youngGramPairWeightMultiplication n i j mu v) =
            Submodule.Quotient.mk p
        apply (Submodule.Quotient.eq
          (youngGramPrefixWeightSubmodule n
            (youngGramPairDegree i j + mu) k)).mpr
        have hhom :
            (p : PolynomialSpace r n).IsWeightedHomogeneous
              (youngVariableRowWeight r n)
              (youngGramPairDegree i j + mu) := by
          rw [← MvPolynomial.mem_weightedHomogeneousSubmodule,
            ← youngMultihomogeneousSubmodule_eq_weightedHomogeneousSubmodule]
          exact p.property
        have hpdecomp :
            (p : PolynomialSpace r n) =
              rowPairingPolynomial (n := n) i j *
                  MvPolynomial.weightedHomogeneousComponent
                    (youngVariableRowWeight r n) mu b +
                MvPolynomial.weightedHomogeneousComponent
                  (youngVariableRowWeight r n)
                  (youngGramPairDegree i j + mu) u := by
          calc
            (p : PolynomialSpace r n) =
                MvPolynomial.weightedHomogeneousComponent
                  (youngVariableRowWeight r n)
                  (youngGramPairDegree i j + mu)
                  (p : PolynomialSpace r n) :=
              (MvPolynomial.IsWeightedHomogeneous.weightedHomogeneousComponent_same
                hhom).symm
            _ = MvPolynomial.weightedHomogeneousComponent
                  (youngVariableRowWeight r n)
                  (youngGramPairDegree i j + mu)
                  (b * rowPairingPolynomial (n := n) i j + u) := by
              rw [hdecomp]
            _ = _ := by
              rw [map_add, mul_comm b,
                youngWeightedComponent_gram_mul]
        change
          rowPairingPolynomial (n := n) i j *
                MvPolynomial.weightedHomogeneousComponent
                  (youngVariableRowWeight r n) mu b -
              (p : PolynomialSpace r n) ∈ youngGramPrefixIdeal r n k
        rw [hpdecomp]
        simpa using
          (youngGramPrefixIdeal r n k).neg_mem
          (youngGramPrefixIdeal_weightedHomogeneousComponent_mem
              hu (youngGramPairDegree i j + mu))

theorem finrank_youngGramPrefixWeightQuotient_succ_of_fits
    {r : ℕ} (n : ℕ) (i j : Fin (r + 1))
    (mu : Fin (r + 1) → ℕ) (k : ℕ)
    (hk : k < (ArbitraryRankMixedTraceRegularity.gramQuadraticList r n).length)
    (hgen : (ArbitraryRankMixedTraceRegularity.gramQuadraticList r n)[k] =
      rowPairingPolynomial (n := n) i j)
    (hreg : ∀ p : PolynomialSpace r n,
      rowPairingPolynomial (n := n) i j * p ∈
        youngGramPrefixIdeal r n k →
      p ∈ youngGramPrefixIdeal r n k) :
    Module.finrank ℝ
          (YoungGramPrefixWeightQuotient n
            (youngGramPairDegree i j + mu) (k + 1)) +
        Module.finrank ℝ (YoungGramPrefixWeightQuotient n mu k) =
      Module.finrank ℝ
        (YoungGramPrefixWeightQuotient n
          (youngGramPairDegree i j + mu) k) := by
  have h :=
    (youngGramPrefixQuotientNext n
      (youngGramPairDegree i j + mu) k hk).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr
    (youngGramPrefixQuotientNext_surjective n
      (youngGramPairDegree i j + mu) k hk), finrank_top,
    ← youngGramPairPrefixQuotient_exact n i j mu k hk hgen,
    LinearMap.finrank_range_of_inj
      (youngGramPairPrefixQuotientMultiplication_injective
        n i j mu k hreg)] at h
  exact h

theorem youngWeightedComponent_gram_mul_eq_zero_of_overweight
    {r n : ℕ} (i j : Fin (r + 1))
    (lam : Fin (r + 1) → ℕ) (a : Fin (r + 1))
    (hover : lam a < youngGramPairDegree i j a)
    (p : PolynomialSpace r n) :
    MvPolynomial.weightedHomogeneousComponent
        (youngVariableRowWeight r n) lam
        (rowPairingPolynomial (n := n) i j * p) = 0 := by
  classical
  ext d
  rw [MvPolynomial.coeff_weightedHomogeneousComponent,
    MvPolynomial.coeff_zero]
  by_cases hd : Finsupp.weight (youngVariableRowWeight r n) d = lam
  · rw [if_pos hd, MvPolynomial.coeff_mul]
    apply Finset.sum_eq_zero
    intro bc hbc
    by_cases hg :
        MvPolynomial.coeff bc.1
          (rowPairingPolynomial (n := n) i j) = 0
    · simp [hg]
    · have hga := rowPairingPolynomial_isWeightedHomogeneous i j hg
      have hbc' := Finset.HasAntidiagonal.mem_antidiagonal.mp hbc
      have hdegree :
          lam a = youngGramPairDegree i j a +
            Finsupp.weight (youngVariableRowWeight r n) bc.2 a := by
        calc
          lam a = Finsupp.weight (youngVariableRowWeight r n) d a :=
            congrFun hd.symm a
          _ = Finsupp.weight (youngVariableRowWeight r n)
                (bc.1 + bc.2) a := by rw [hbc']
          _ = youngGramPairDegree i j a +
              Finsupp.weight (youngVariableRowWeight r n) bc.2 a := by
                rw [map_add, hga]
                rfl
      omega
  · simp [hd]

theorem youngGramPrefixWeightSubmodule_succ_eq_of_overweight
    {r : ℕ} (n : ℕ) (i j : Fin (r + 1))
    (lam : Fin (r + 1) → ℕ) (a : Fin (r + 1)) (k : ℕ)
    (hk : k < (ArbitraryRankMixedTraceRegularity.gramQuadraticList r n).length)
    (hgen : (ArbitraryRankMixedTraceRegularity.gramQuadraticList r n)[k] =
      rowPairingPolynomial (n := n) i j)
    (hover : lam a < youngGramPairDegree i j a) :
    youngGramPrefixWeightSubmodule n lam (k + 1) =
      youngGramPrefixWeightSubmodule n lam k := by
  apply le_antisymm
  · intro p hp
    change (p : PolynomialSpace r n) ∈
      youngGramPrefixIdeal r n (k + 1) at hp
    rw [youngGramPrefixIdeal_succ hk,
      hgen, sup_comm] at hp
    obtain ⟨b, u, hu, hdecomp⟩ :=
      Ideal.mem_span_singleton_sup.mp hp
    have hhom : (p : PolynomialSpace r n).IsWeightedHomogeneous
        (youngVariableRowWeight r n) lam := by
      rw [← MvPolynomial.mem_weightedHomogeneousSubmodule,
        ← youngMultihomogeneousSubmodule_eq_weightedHomogeneousSubmodule]
      exact p.property
    have heq :
        (p : PolynomialSpace r n) =
          MvPolynomial.weightedHomogeneousComponent
            (youngVariableRowWeight r n) lam u := by
      calc
        (p : PolynomialSpace r n) =
            MvPolynomial.weightedHomogeneousComponent
              (youngVariableRowWeight r n) lam
              (p : PolynomialSpace r n) :=
          (MvPolynomial.IsWeightedHomogeneous.weightedHomogeneousComponent_same
            hhom).symm
        _ = MvPolynomial.weightedHomogeneousComponent
              (youngVariableRowWeight r n) lam
              (b * rowPairingPolynomial (n := n) i j + u) := by
          rw [hdecomp]
        _ = _ := by
          rw [map_add, mul_comm b,
            youngWeightedComponent_gram_mul_eq_zero_of_overweight
              i j lam a hover, zero_add]
    change (p : PolynomialSpace r n) ∈ youngGramPrefixIdeal r n k
    rw [heq]
    exact youngGramPrefixIdeal_weightedHomogeneousComponent_mem hu lam
  · exact youngGramPrefixWeightSubmodule_le_succ lam hk

theorem finrank_youngGramPrefixWeightQuotient_succ_of_overweight
    {r : ℕ} (n : ℕ) (i j : Fin (r + 1))
    (lam : Fin (r + 1) → ℕ) (a : Fin (r + 1)) (k : ℕ)
    (hk : k < (ArbitraryRankMixedTraceRegularity.gramQuadraticList r n).length)
    (hgen : (ArbitraryRankMixedTraceRegularity.gramQuadraticList r n)[k] =
      rowPairingPolynomial (n := n) i j)
    (hover : lam a < youngGramPairDegree i j a) :
    Module.finrank ℝ (YoungGramPrefixWeightQuotient n lam (k + 1)) =
      Module.finrank ℝ (YoungGramPrefixWeightQuotient n lam k) := by
  change
    Module.finrank ℝ
        ((youngMultihomogeneousSubmodule n lam) ⧸
          youngGramPrefixWeightSubmodule n lam (k + 1)) =
      Module.finrank ℝ
        ((youngMultihomogeneousSubmodule n lam) ⧸
          youngGramPrefixWeightSubmodule n lam k)
  rw [youngGramPrefixWeightSubmodule_succ_eq_of_overweight
    n i j lam a k hk hgen hover]

end

noncomputable section

set_option autoImplicit false

open scoped BigOperators
open ArbitraryRankMixedTraceRegularity

def gramPairRowDegree {r : ℕ}
    (z : UpperGramPair r) (i : Fin (r + 1)) : ℕ :=
  (if z.val.1 = i then 1 else 0) +
    (if z.val.2 = i then 1 else 0)

theorem gramPairRowDegree_eq_youngGramPairDegree {r : ℕ}
    (z : UpperGramPair r) :
    gramPairRowDegree z = youngGramPairDegree z.val.1 z.val.2 := by
  funext i
  simp [gramPairRowDegree, youngGramPairDegree, Pi.single_apply,
    eq_comm]

def gramFamilyRowDegree {r : ℕ}
    (s : Finset (UpperGramPair r)) (i : Fin (r + 1)) : ℕ :=
  ∑ z ∈ s, gramPairRowDegree z i

@[simp] theorem gramFamilyRowDegree_insert {r : ℕ}
    (s : Finset (UpperGramPair r)) (z : UpperGramPair r)
    (hz : z ∉ s) (i : Fin (r + 1)) :
    gramFamilyRowDegree (insert z s) i =
      gramPairRowDegree z i + gramFamilyRowDegree s i := by
  simp [gramFamilyRowDegree, hz]

def shiftedYoungAmbientCoefficient {r : ℕ}
    (n : ℕ) (lam delta : Fin (r + 1) → ℕ) : ℕ :=
  ∏ i : Fin (r + 1),
    if delta i ≤ lam i then
      (n + (lam i - delta i) - 1).choose (lam i - delta i)
    else 0

theorem shiftedYoungAmbientCoefficient_eq_zero_of_not_le
    {r n : ℕ} (lam delta : Fin (r + 1) → ℕ)
    (i : Fin (r + 1)) (hi : lam i < delta i) :
    shiftedYoungAmbientCoefficient n lam delta = 0 := by
  unfold shiftedYoungAmbientCoefficient
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  simp [Nat.not_le.mpr hi]

theorem shiftedYoungAmbientCoefficient_add {r n : ℕ}
    (lam delta epsilon : Fin (r + 1) → ℕ)
    (hdelta : ∀ i, delta i ≤ lam i) :
    shiftedYoungAmbientCoefficient n lam
        (fun i => delta i + epsilon i) =
      shiftedYoungAmbientCoefficient n
        (fun i => lam i - delta i) epsilon := by
  unfold shiftedYoungAmbientCoefficient
  apply Finset.prod_congr rfl
  intro i _
  have hd : delta i ≤ lam i := hdelta i
  have hiff : delta i + epsilon i ≤ lam i ↔
      epsilon i ≤ lam i - delta i := by
    omega
  by_cases h : epsilon i ≤ lam i - delta i
  · rw [if_pos (hiff.mpr h), if_pos h]
    have hres : lam i - (delta i + epsilon i) =
        (lam i - delta i) - epsilon i := by
      omega
    simpa only using congrArg
      (fun d : ℕ => (n + d - 1).choose d) hres
  · rw [if_neg (mt hiff.mp h), if_neg h]

def gramKoszulCoefficient {r : ℕ}
    (n : ℕ) (lam : Fin (r + 1) → ℕ)
    (s : Finset (UpperGramPair r)) : ℤ :=
  ∑ t ∈ s.powerset,
    (-1 : ℤ) ^ t.card *
      (shiftedYoungAmbientCoefficient n lam
        (gramFamilyRowDegree t) : ℤ)

@[simp] theorem gramKoszulCoefficient_empty {r n : ℕ}
    (lam : Fin (r + 1) → ℕ) :
    gramKoszulCoefficient n lam (∅ : Finset (UpperGramPair r)) =
      (∏ i : Fin (r + 1),
        (n + lam i - 1).choose (lam i) : ℕ) := by
  simp [gramKoszulCoefficient, gramFamilyRowDegree,
    shiftedYoungAmbientCoefficient]

theorem gramKoszulCoefficient_insert {r n : ℕ}
    (lam : Fin (r + 1) → ℕ)
    (s : Finset (UpperGramPair r)) (z : UpperGramPair r)
    (hz : z ∉ s) :
    gramKoszulCoefficient n lam (insert z s) =
      gramKoszulCoefficient n lam s -
        if ∀ i, gramPairRowDegree z i ≤ lam i then
          gramKoszulCoefficient n
            (fun i => lam i - gramPairRowDegree z i) s
        else 0 := by
  classical
  unfold gramKoszulCoefficient
  rw [Finset.sum_powerset_insert hz]
  by_cases hdeg : ∀ i, gramPairRowDegree z i ≤ lam i
  · rw [if_pos hdeg]
    have hsum :
        (∑ t ∈ s.powerset,
          (-1 : ℤ) ^ (insert z t).card *
            (shiftedYoungAmbientCoefficient n lam
              (gramFamilyRowDegree (insert z t)) : ℤ)) =
          -(∑ t ∈ s.powerset,
            (-1 : ℤ) ^ t.card *
              (shiftedYoungAmbientCoefficient n
                (fun i => lam i - gramPairRowDegree z i)
                (gramFamilyRowDegree t) : ℤ)) := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro t ht
      have hzt : z ∉ t :=
        Finset.notMem_mono (Finset.mem_powerset.mp ht) hz
      have hdegrees : gramFamilyRowDegree (insert z t) =
          (fun i => gramPairRowDegree z i + gramFamilyRowDegree t i) := by
        funext i
        exact gramFamilyRowDegree_insert t z hzt i
      rw [Finset.card_insert_of_notMem hzt, pow_succ, hdegrees,
        shiftedYoungAmbientCoefficient_add lam _ _ hdeg]
      ring
    rw [hsum]
    ring
  · rw [if_neg hdeg, sub_zero]
    have hsum :
        (∑ t ∈ s.powerset,
          (-1 : ℤ) ^ (insert z t).card *
            (shiftedYoungAmbientCoefficient n lam
              (gramFamilyRowDegree (insert z t)) : ℤ)) = 0 := by
      apply Finset.sum_eq_zero
      intro t ht
      obtain ⟨i, hi⟩ := not_forall.mp hdeg
      have hzt : z ∉ t :=
        Finset.notMem_mono (Finset.mem_powerset.mp ht) hz
      have hbad : lam i < gramFamilyRowDegree (insert z t) i := by
        rw [gramFamilyRowDegree_insert t z hzt i]
        exact lt_of_lt_of_le (Nat.lt_of_not_ge hi) (Nat.le_add_right _ _)
      rw [shiftedYoungAmbientCoefficient_eq_zero_of_not_le lam _ i hbad,
        Nat.cast_zero, mul_zero]
    rw [hsum, add_zero]

def fullGramKoszulCoefficient {r : ℕ}
    (n : ℕ) (lam : Fin (r + 1) → ℕ) : ℤ :=
  gramKoszulCoefficient n lam (Finset.univ : Finset (UpperGramPair r))

def gramPrefixPairFinset (r k : ℕ) : Finset (UpperGramPair r) :=
  ((Finset.univ : Finset (UpperGramPair r)).toList.take k).toFinset

@[simp] theorem gramPrefixPairFinset_zero (r : ℕ) :
    gramPrefixPairFinset r 0 = ∅ := by
  simp [gramPrefixPairFinset]

@[simp] theorem gramPrefixPairFinset_length (r n : ℕ) :
    gramPrefixPairFinset r (gramQuadraticList r n).length =
      (Finset.univ : Finset (UpperGramPair r)) := by
  have hlen : (gramQuadraticList r n).length =
      (Finset.univ : Finset (UpperGramPair r)).toList.length := by
    simp [gramQuadraticList]
  unfold gramPrefixPairFinset
  rw [hlen, List.take_length, Finset.toList_toFinset]

def gramPairAt {r : ℕ} (k : Fin (Fintype.card (UpperGramPair r))) :
    UpperGramPair r :=
  ((Finset.univ : Finset (UpperGramPair r)).toList).get
    ⟨k, by simpa using k.isLt⟩

theorem gramPrefixPairFinset_succ {r : ℕ}
    (k : Fin (Fintype.card (UpperGramPair r))) :
    gramPrefixPairFinset r (k.val + 1) =
      insert (gramPairAt k) (gramPrefixPairFinset r k.val) := by
  classical
  unfold gramPrefixPairFinset
  rw [List.take_succ_eq_append_getElem (by simpa using k.isLt)]
  rw [List.toFinset_append]
  simp [gramPairAt, Finset.union_comm]

theorem gramPairAt_not_mem_gramPrefixPairFinset {r : ℕ}
    (k : Fin (Fintype.card (UpperGramPair r))) :
    gramPairAt k ∉ gramPrefixPairFinset r k.val := by
  classical
  intro hmem
  have hlist : gramPairAt k ∈
      (Finset.univ : Finset (UpperGramPair r)).toList.take k.val :=
    List.mem_toFinset.mp hmem
  have hall : gramPairAt k ∈
      (Finset.univ : Finset (UpperGramPair r)).toList := by
    simp
  have hidx :=
    (List.mem_take_iff_idxOf_lt hall).mp hlist
  have hnodup := Finset.nodup_toList
    (Finset.univ : Finset (UpperGramPair r))
  have heq :
      ((Finset.univ : Finset (UpperGramPair r)).toList).idxOf
        (gramPairAt k) = k.val := by
    unfold gramPairAt
    simpa using hnodup.idxOf_getElem k.val
      (by simpa using k.isLt)
  omega

theorem gramKoszulCoefficient_prefix_succ {r n : ℕ}
    (lam : Fin (r + 1) → ℕ)
    (k : Fin (Fintype.card (UpperGramPair r))) :
    gramKoszulCoefficient n lam (gramPrefixPairFinset r (k.val + 1)) =
      gramKoszulCoefficient n lam (gramPrefixPairFinset r k.val) -
        if ∀ i, gramPairRowDegree (gramPairAt k) i ≤ lam i then
          gramKoszulCoefficient n
            (fun i => lam i - gramPairRowDegree (gramPairAt k) i)
            (gramPrefixPairFinset r k.val)
        else 0 := by
  rw [gramPrefixPairFinset_succ]
  exact gramKoszulCoefficient_insert lam _ _
    (gramPairAt_not_mem_gramPrefixPairFinset k)

theorem finrank_youngGramPrefixWeightQuotient_zero
    {r n : ℕ} (lam : Fin (r + 1) → ℕ) :
    Module.finrank ℝ (YoungGramPrefixWeightQuotient n lam 0) =
      ∏ i : Fin (r + 1),
        (n + lam i - 1).choose (lam i) := by
  have h :=
    finrank_youngGramPrefixWeightQuotient_add_finrank (n := n) lam 0
  have hz : Module.finrank ℝ
      (youngGramPrefixWeightSubmodule n lam 0) = 0 := by
    simp [youngGramPrefixWeightSubmodule_zero]
  omega

theorem finrank_youngGramPrefixWeightQuotient_eq_gramKoszulCoefficient_of_recurrence
    {r n : ℕ}
    (hstep : ∀ (lam : Fin (r + 1) → ℕ)
      (k : Fin (Fintype.card (UpperGramPair r))),
      (Module.finrank ℝ
          (YoungGramPrefixWeightQuotient n lam (k.val + 1)) : ℤ) =
        (Module.finrank ℝ
          (YoungGramPrefixWeightQuotient n lam k.val) : ℤ) -
          if ∀ i, gramPairRowDegree (gramPairAt k) i ≤ lam i then
            (Module.finrank ℝ
              (YoungGramPrefixWeightQuotient n
                (fun i => lam i - gramPairRowDegree (gramPairAt k) i)
                k.val) : ℤ)
          else 0)
    (k : ℕ) (hk : k ≤ Fintype.card (UpperGramPair r))
    (lam : Fin (r + 1) → ℕ) :
    (Module.finrank ℝ
        (YoungGramPrefixWeightQuotient n lam k) : ℤ) =
      gramKoszulCoefficient n lam (gramPrefixPairFinset r k) := by
  induction k generalizing lam with
  | zero =>
      simpa [finrank_youngGramPrefixWeightQuotient_zero] using
        congrArg (fun d : ℕ => (d : ℤ))
          (finrank_youngGramPrefixWeightQuotient_zero lam)
  | succ k ih =>
      have hklt : k < Fintype.card (UpperGramPair r) := by omega
      have hkle : k ≤ Fintype.card (UpperGramPair r) := by omega
      let j : Fin (Fintype.card (UpperGramPair r)) := ⟨k, hklt⟩
      calc
        (Module.finrank ℝ
            (YoungGramPrefixWeightQuotient n lam (k + 1)) : ℤ) =
          (Module.finrank ℝ
            (YoungGramPrefixWeightQuotient n lam k) : ℤ) -
            if ∀ i, gramPairRowDegree (gramPairAt j) i ≤ lam i then
              (Module.finrank ℝ
                (YoungGramPrefixWeightQuotient n
                  (fun i => lam i - gramPairRowDegree (gramPairAt j) i)
                  k) : ℤ)
            else 0 := hstep lam j
        _ = gramKoszulCoefficient n lam
            (gramPrefixPairFinset r (k + 1)) := by
          rw [gramKoszulCoefficient_prefix_succ lam j,
            ih hkle lam]
          split_ifs with h
          · rw [ih hkle
              (fun i => lam i - gramPairRowDegree (gramPairAt j) i)]
          · rfl

def weylShift {r : ℕ} (lam : Fin (r + 1) → ℕ)
    (σ : Equiv.Perm (Fin (r + 1))) (i : Fin (r + 1)) : ℤ :=
  (lam i : ℤ) - (i.val : ℤ) + ((σ i).val : ℤ)

def signedFullGramKoszulCoefficient {r : ℕ}
    (n : ℕ) (mu : Fin (r + 1) → ℤ) : ℤ :=
  if ∀ i, 0 ≤ mu i then
    fullGramKoszulCoefficient n (fun i => (mu i).toNat)
  else 0

def alternatingGramKoszulCoefficient {r : ℕ}
    (n : ℕ) (lam : Fin (r + 1) → ℕ) : ℤ :=
  ∑ σ : Equiv.Perm (Fin (r + 1)),
    (Equiv.Perm.sign σ : ℤ) *
      signedFullGramKoszulCoefficient n (weylShift lam σ)

theorem youngGramPrefixIdeal_length (r n : ℕ) :
    youngGramPrefixIdeal r n (gramQuadraticList r n).length =
      youngGramRadialIdeal r n := by
  simp [youngGramPrefixIdeal,
    gramQuadraticList_ideal_eq_youngGramRadialIdeal]

theorem youngGramPrefixWeightSubmodule_length {r n : ℕ}
    (lam : Fin (r + 1) → ℕ) :
    youngGramPrefixWeightSubmodule n lam
        (gramQuadraticList r n).length =
      youngGramRadialWeightSubmodule n lam := by
  simp [youngGramPrefixWeightSubmodule,
    youngGramRadialWeightSubmodule,
    youngGramPrefixIdeal_length]

theorem gramQuadraticList_length_eq_upperGramPair_card (r n : ℕ) :
    (gramQuadraticList r n).length =
      Fintype.card (UpperGramPair r) := by
  simp [gramQuadraticList]

theorem gramQuadraticList_getElem_gramPairAt {r n : ℕ}
    (k : Fin (Fintype.card (UpperGramPair r))) :
    (gramQuadraticList r n).get
        ⟨k.val, by simpa [gramQuadraticList] using k.isLt⟩ =
      gramPairPolynomial n (gramPairAt k) := by
  simp [gramQuadraticList, gramPairAt, List.getElem_map]

theorem gramPairAt_mul_mem_prefix_of_weaklyRegular
    {r n : ℕ}
    (hregular : RingTheory.Sequence.IsWeaklyRegular
      (PolynomialSpace r n) (gramQuadraticList r n))
    (k : Fin (Fintype.card (UpperGramPair r)))
    (p : PolynomialSpace r n)
    (hp : gramPairPolynomial n (gramPairAt k) * p ∈
      youngGramPrefixIdeal r n k.val) :
    p ∈ youngGramPrefixIdeal r n k.val := by
  have hsat :=
    (gramQuadraticList_weaklyRegular_iff_saturation r n).mp hregular
  let j : Fin (gramQuadraticList r n).length :=
    ⟨k.val, by simpa [gramQuadraticList] using k.isLt⟩
  apply hsat j p
  change (gramQuadraticList r n).get j * p ∈
    youngGramPrefixIdeal r n k.val
  rw [show (gramQuadraticList r n).get j =
    gramPairPolynomial n (gramPairAt k) from
      gramQuadraticList_getElem_gramPairAt k]
  exact hp

theorem youngGramPrefixWeightQuotient_signed_recurrence_of_fits_and_overweight
    {r n : ℕ}
    (hfits : ∀ (k : Fin (Fintype.card (UpperGramPair r)))
      (mu : Fin (r + 1) → ℕ),
      Module.finrank ℝ
          (YoungGramPrefixWeightQuotient n
            (youngGramPairDegree (gramPairAt k).val.1
              (gramPairAt k).val.2 + mu) (k.val + 1)) +
        Module.finrank ℝ
          (YoungGramPrefixWeightQuotient n mu k.val) =
        Module.finrank ℝ
          (YoungGramPrefixWeightQuotient n
            (youngGramPairDegree (gramPairAt k).val.1
              (gramPairAt k).val.2 + mu) k.val))
    (hoverweight : ∀ (k : Fin (Fintype.card (UpperGramPair r)))
      (lam : Fin (r + 1) → ℕ)
      (i : Fin (r + 1)),
      lam i < youngGramPairDegree
        (gramPairAt k).val.1 (gramPairAt k).val.2 i →
        Module.finrank ℝ
          (YoungGramPrefixWeightQuotient n lam (k.val + 1)) =
        Module.finrank ℝ
          (YoungGramPrefixWeightQuotient n lam k.val))
    (lam : Fin (r + 1) → ℕ)
    (k : Fin (Fintype.card (UpperGramPair r))) :
    (Module.finrank ℝ
        (YoungGramPrefixWeightQuotient n lam (k.val + 1)) : ℤ) =
      (Module.finrank ℝ
        (YoungGramPrefixWeightQuotient n lam k.val) : ℤ) -
        if ∀ i, gramPairRowDegree (gramPairAt k) i ≤ lam i then
          (Module.finrank ℝ
            (YoungGramPrefixWeightQuotient n
              (fun i => lam i - gramPairRowDegree (gramPairAt k) i)
              k.val) : ℤ)
        else 0 := by
  classical
  by_cases hdeg : ∀ i, gramPairRowDegree (gramPairAt k) i ≤ lam i
  · rw [if_pos hdeg]
    let mu : Fin (r + 1) → ℕ :=
      fun i => lam i - gramPairRowDegree (gramPairAt k) i
    have hweight : youngGramPairDegree
        (gramPairAt k).val.1 (gramPairAt k).val.2 + mu = lam := by
      funext i
      change youngGramPairDegree
        (gramPairAt k).val.1 (gramPairAt k).val.2 i + mu i = lam i
      rw [← congrFun (gramPairRowDegree_eq_youngGramPairDegree
        (gramPairAt k)) i]
      exact Nat.add_sub_of_le (hdeg i)
    have h := hfits k mu
    rw [hweight] at h
    change (Module.finrank ℝ
        (YoungGramPrefixWeightQuotient n lam (k.val + 1)) : ℤ) =
      (Module.finrank ℝ
        (YoungGramPrefixWeightQuotient n lam k.val) : ℤ) -
        (Module.finrank ℝ
          (YoungGramPrefixWeightQuotient n mu k.val) : ℤ)
    omega
  · rw [if_neg hdeg, sub_zero]
    obtain ⟨i, hi⟩ := not_forall.mp hdeg
    have hover := hoverweight k lam i
      (by rw [← congrFun
        (gramPairRowDegree_eq_youngGramPairDegree (gramPairAt k)) i]
          exact Nat.lt_of_not_ge hi)
    exact_mod_cast hover

theorem youngGramPrefixWeightQuotient_signed_recurrence_of_weaklyRegular
    {r n : ℕ}
    (hregular : RingTheory.Sequence.IsWeaklyRegular
      (PolynomialSpace r n) (gramQuadraticList r n))
    (lam : Fin (r + 1) → ℕ)
    (k : Fin (Fintype.card (UpperGramPair r))) :
    (Module.finrank ℝ
        (YoungGramPrefixWeightQuotient n lam (k.val + 1)) : ℤ) =
      (Module.finrank ℝ
        (YoungGramPrefixWeightQuotient n lam k.val) : ℤ) -
        if ∀ i, gramPairRowDegree (gramPairAt k) i ≤ lam i then
          (Module.finrank ℝ
            (YoungGramPrefixWeightQuotient n
              (fun i => lam i - gramPairRowDegree (gramPairAt k) i)
              k.val) : ℤ)
        else 0 := by
  apply youngGramPrefixWeightQuotient_signed_recurrence_of_fits_and_overweight
  · intro j mu
    have hj : j.val < (gramQuadraticList r n).length := by
      simpa [gramQuadraticList] using j.isLt
    have hgen : (gramQuadraticList r n)[j.val] =
        rowPairingPolynomial (n := n)
          (gramPairAt j).val.1 (gramPairAt j).val.2 := by
      simpa [gramPairPolynomial] using
        (gramQuadraticList_getElem_gramPairAt (n := n) j)
    apply finrank_youngGramPrefixWeightQuotient_succ_of_fits n
      (gramPairAt j).val.1 (gramPairAt j).val.2 mu j.val hj hgen
    intro p hp
    apply gramPairAt_mul_mem_prefix_of_weaklyRegular hregular j p
    simpa [gramPairPolynomial] using hp
  · intro j weight i hover
    have hj : j.val < (gramQuadraticList r n).length := by
      simpa [gramQuadraticList] using j.isLt
    have hgen : (gramQuadraticList r n)[j.val] =
        rowPairingPolynomial (n := n)
          (gramPairAt j).val.1 (gramPairAt j).val.2 := by
      simpa [gramPairPolynomial] using
        (gramQuadraticList_getElem_gramPairAt (n := n) j)
    exact finrank_youngGramPrefixWeightQuotient_succ_of_overweight n
      (gramPairAt j).val.1 (gramPairAt j).val.2 weight i j.val
      hj hgen hover

theorem finrank_youngGramRadialWeightQuotient_eq_fullGramKoszulCoefficient_of_recurrence
    {r n : ℕ}
    (hstep : ∀ (lam : Fin (r + 1) → ℕ)
      (k : Fin (Fintype.card (UpperGramPair r))),
      (Module.finrank ℝ
          (YoungGramPrefixWeightQuotient n lam (k.val + 1)) : ℤ) =
        (Module.finrank ℝ
          (YoungGramPrefixWeightQuotient n lam k.val) : ℤ) -
          if ∀ i, gramPairRowDegree (gramPairAt k) i ≤ lam i then
            (Module.finrank ℝ
              (YoungGramPrefixWeightQuotient n
                (fun i => lam i - gramPairRowDegree (gramPairAt k) i)
                k.val) : ℤ)
          else 0)
    (lam : Fin (r + 1) → ℕ) :
    (Module.finrank ℝ (YoungGramRadialWeightQuotient n lam) : ℤ) =
      fullGramKoszulCoefficient n lam := by
  let len := (gramQuadraticList r n).length
  have hlen : len = Fintype.card (UpperGramPair r) :=
    gramQuadraticList_length_eq_upperGramPair_card r n
  have hprefix :=
    finrank_youngGramPrefixWeightQuotient_eq_gramKoszulCoefficient_of_recurrence
      hstep len (by omega) lam
  have hsub :
      Module.finrank ℝ (youngGramPrefixWeightSubmodule n lam len) =
        Module.finrank ℝ (youngGramRadialWeightSubmodule n lam) := by
    rw [show youngGramPrefixWeightSubmodule n lam len =
      youngGramRadialWeightSubmodule n lam from
        youngGramPrefixWeightSubmodule_length lam]
  have hprefdim :=
    finrank_youngGramPrefixWeightQuotient_add_finrank
      (n := n) lam len
  have hradialdim :
      Module.finrank ℝ (YoungGramRadialWeightQuotient n lam) +
        Module.finrank ℝ (youngGramRadialWeightSubmodule n lam) =
          Module.finrank ℝ (youngMultihomogeneousSubmodule n lam) :=
    Submodule.finrank_quotient_add_finrank
      (youngGramRadialWeightSubmodule n lam)
  have hdim :
      Module.finrank ℝ (YoungGramRadialWeightQuotient n lam) =
        Module.finrank ℝ
          (YoungGramPrefixWeightQuotient n lam len) := by
    rw [← finrank_youngMultihomogeneousSubmodule] at hprefdim
    omega
  rw [hdim]
  simpa [fullGramKoszulCoefficient, len] using hprefix

theorem finrank_jointHarmonicWeight_eq_fullGramKoszulCoefficient_of_recurrence
    {r n : ℕ}
    (hstep : ∀ (lam : Fin (r + 1) → ℕ)
      (k : Fin (Fintype.card (UpperGramPair r))),
      (Module.finrank ℝ
          (YoungGramPrefixWeightQuotient n lam (k.val + 1)) : ℤ) =
        (Module.finrank ℝ
          (YoungGramPrefixWeightQuotient n lam k.val) : ℤ) -
          if ∀ i, gramPairRowDegree (gramPairAt k) i ≤ lam i then
            (Module.finrank ℝ
              (YoungGramPrefixWeightQuotient n
                (fun i => lam i - gramPairRowDegree (gramPairAt k) i)
                k.val) : ℤ)
          else 0)
    (lam : Fin (r + 1) → ℕ) :
    (Module.finrank ℝ (JointHarmonicWeightSpace n lam) : ℤ) =
      fullGramKoszulCoefficient n lam := by
  rw [finrank_jointHarmonicWeight_eq_finrank_youngGramRadialWeightQuotient]
  exact
    finrank_youngGramRadialWeightQuotient_eq_fullGramKoszulCoefficient_of_recurrence
      hstep lam

theorem finrank_jointHarmonicWeight_eq_fullGramKoszulCoefficient
    {r n : ℕ}
    (hregular : RingTheory.Sequence.IsWeaklyRegular
      (PolynomialSpace r n) (gramQuadraticList r n))
    (lam : Fin (r + 1) → ℕ) :
    (Module.finrank ℝ (JointHarmonicWeightSpace n lam) : ℤ) =
      fullGramKoszulCoefficient n lam := by
  exact finrank_jointHarmonicWeight_eq_fullGramKoszulCoefficient_of_recurrence
    (youngGramPrefixWeightQuotient_signed_recurrence_of_weaklyRegular
      hregular) lam

theorem finrank_jointHarmonicWeight_eq_fullGramKoszulCoefficient_of_stable
    {r n : ℕ} (hn : 2 * r < n)
    (lam : Fin (r + 1) → ℕ) :
    (Module.finrank ℝ (JointHarmonicWeightSpace n lam) : ℤ) =
      fullGramKoszulCoefficient n lam := by
  exact finrank_jointHarmonicWeight_eq_fullGramKoszulCoefficient
    (gramQuadraticList_isWeaklyRegular hn) lam

end

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 200000

open scoped BigOperators
open scoped InnerProductSpace

theorem bgg_range_eq_ker_of_hodgeLaplacian_injective
    {E F G : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    [FiniteDimensional ℝ G]
    (d : F →ₗ[ℝ] E) (e : G →ₗ[ℝ] F)
    (hchain : d.comp e = 0)
    (hinj : Function.Injective
      (d.adjoint.comp d + e.comp e.adjoint)) :
    LinearMap.range e = LinearMap.ker d := by
  have hle : LinearMap.range e ≤ LinearMap.ker d := by
    rintro x ⟨y, rfl⟩
    rw [LinearMap.mem_ker]
    have h := LinearMap.congr_fun hchain y
    simpa using h
  have hbottom :
      ((LinearMap.range e)ᗮ ⊓ LinearMap.ker d :
        Submodule ℝ F) = ⊥ := by
    apply le_antisymm ?_ bot_le
    intro x hx
    have hxorth : x ∈ (LinearMap.range e)ᗮ := hx.1
    rw [e.orthogonal_range] at hxorth
    have hezero : e.adjoint x = 0 := LinearMap.mem_ker.mp hxorth
    have hdzero : d x = 0 := LinearMap.mem_ker.mp hx.2
    change x = 0
    apply hinj
    simp [hdzero, hezero]
  have hdim := Submodule.finrank_add_inf_finrank_orthogonal hle
  have hdimension :
      Module.finrank ℝ (LinearMap.range e) =
        Module.finrank ℝ (LinearMap.ker d) := by
    rw [hbottom] at hdim
    simpa using hdim
  exact Submodule.eq_of_le_of_finrank_eq hle hdimension

theorem bgg_range_eq_ker_of_fischerCore_hodgeLaplacian_injective
    {E F G : Type*}
    [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F]
    [AddCommGroup G] [Module ℝ G]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    [FiniteDimensional ℝ G]
    (cE : InnerProductSpace.Core ℝ E)
    (cF : InnerProductSpace.Core ℝ F)
    (cG : InnerProductSpace.Core ℝ G)
    (d : F →ₗ[ℝ] E) (dStar : E →ₗ[ℝ] F)
    (e : G →ₗ[ℝ] F) (eStar : F →ₗ[ℝ] G)
    (hdStar : ∀ x : E, ∀ y : F,
      cF.inner (dStar x) y = cE.inner x (d y))
    (heStar : ∀ x : F, ∀ y : G,
      cG.inner (eStar x) y = cF.inner x (e y))
    (hchain : d.comp e = 0)
    (hinj : Function.Injective (dStar.comp d + e.comp eStar)) :
    LinearMap.range e = LinearMap.ker d := by
  letI : InnerProductSpace.Core ℝ E := cE
  letI : NormedAddCommGroup E :=
    InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℝ)
  letI : InnerProductSpace ℝ E :=
    InnerProductSpace.ofCore
      (inferInstance : PreInnerProductSpace.Core ℝ E)
  letI : InnerProductSpace.Core ℝ F := cF
  letI : NormedAddCommGroup F :=
    InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℝ)
  letI : InnerProductSpace ℝ F :=
    InnerProductSpace.ofCore
      (inferInstance : PreInnerProductSpace.Core ℝ F)
  letI : InnerProductSpace.Core ℝ G := cG
  letI : NormedAddCommGroup G :=
    InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℝ)
  letI : InnerProductSpace ℝ G :=
    InnerProductSpace.ofCore
      (inferInstance : PreInnerProductSpace.Core ℝ G)
  have hd : dStar = d.adjoint := by
    apply (LinearMap.eq_adjoint_iff dStar d).mpr
    intro x y
    change cF.inner (dStar x) y = cE.inner x (d y)
    exact hdStar x y
  have he : eStar = e.adjoint := by
    apply (LinearMap.eq_adjoint_iff eStar e).mpr
    intro x y
    change cG.inner (eStar x) y = cF.inner x (e y)
    exact heStar x y
  apply bgg_range_eq_ker_of_hodgeLaplacian_injective d e hchain
  simpa [← hd, ← he] using hinj

def signedJointHarmonicWeightDimension {r : ℕ}
    (n : ℕ) (mu : Fin (r + 1) → ℤ) : ℤ :=
  if h : ∀ i, 0 ≤ mu i then
    (Module.finrank ℝ
      (JointHarmonicWeightSpace n (fun i => (mu i).toNat)) : ℤ)
  else 0

def alternatingJointHarmonicWeightDimension {r : ℕ}
    (n : ℕ) (lam : Fin (r + 1) → ℕ) : ℤ :=
  ∑ σ : Equiv.Perm (Fin (r + 1)),
    (Equiv.Perm.sign σ : ℤ) *
      signedJointHarmonicWeightDimension n (weylShift lam σ)

theorem alternatingJointHarmonicWeightDimension_eq_alternatingGramKoszul
    {r n : ℕ} (lam : Fin (r + 1) → ℕ)
    (hgram : ∀ mu : Fin (r + 1) → ℕ,
      (Module.finrank ℝ (JointHarmonicWeightSpace n mu) : ℤ) =
        fullGramKoszulCoefficient n mu) :
    alternatingJointHarmonicWeightDimension n lam =
      alternatingGramKoszulCoefficient n lam := by
  classical
  unfold alternatingJointHarmonicWeightDimension
    alternatingGramKoszulCoefficient
  apply Finset.sum_congr rfl
  intro σ _
  congr 1
  unfold signedJointHarmonicWeightDimension signedFullGramKoszulCoefficient
  split_ifs with h
  · exact hgram (fun i => (weylShift lam σ i).toNat)
  · rfl

theorem alternatingJointHarmonicWeightDimension_eq_alternatingGramKoszul_of_stable
    {r n : ℕ} (hn : 2 * r < n) (lam : Fin (r + 1) → ℕ) :
    alternatingJointHarmonicWeightDimension n lam =
      alternatingGramKoszulCoefficient n lam := by
  apply alternatingJointHarmonicWeightDimension_eq_alternatingGramKoszul lam
  intro mu
  exact finrank_jointHarmonicWeight_eq_fullGramKoszulCoefficient_of_stable
    hn mu

end

noncomputable section

set_option autoImplicit false

open scoped BigOperators
open scoped InnerProductSpace

@[implicit_reducible]
def finitePiFischerCore {ι : Type*} [Fintype ι]
    (V : ι → Type*)
    [∀ i, AddCommGroup (V i)] [∀ i, Module ℝ (V i)]
    (c : ∀ i, InnerProductSpace.Core ℝ (V i)) :
    InnerProductSpace.Core ℝ (∀ i, V i) where
  inner x y := ∑ i, (c i).inner (x i) (y i)
  conj_inner_symm x y := by
    simp only [map_sum]
    apply Finset.sum_congr rfl
    intro i _
    exact (c i).conj_inner_symm (x i) (y i)
  re_inner_nonneg x := by
    change 0 ≤ ∑ i, (c i).inner (x i) (x i)
    exact Finset.sum_nonneg fun i _ => by
      simpa using (c i).re_inner_nonneg (x i)
  add_left x y z := by
    change
      (∑ i, (c i).inner (x i + y i) (z i)) =
        (∑ i, (c i).inner (x i) (z i)) +
          ∑ i, (c i).inner (y i) (z i)
    simp_rw [(c _).add_left]
    exact Finset.sum_add_distrib
  smul_left x y a := by
    change
      (∑ i, (c i).inner (a • x i) (y i)) =
        a * ∑ i, (c i).inner (x i) (y i)
    simp_rw [(c _).smul_left]
    simp [Finset.mul_sum]
  definite x hx := by
    have hsum : (∑ i, (c i).inner (x i) (x i)) = 0 := hx
    funext i
    apply (c i).definite
    exact (Finset.sum_eq_zero_iff_of_nonneg
      (fun j _ => by simpa using (c j).re_inner_nonneg (x j))).mp
      hsum i (Finset.mem_univ i)

def finiteFischerRootLaplacian {ι V : Type*}
    [Fintype ι]
    [AddCommGroup V] [Module ℝ V]
    (W : ι → Type*)
    [∀ i, AddCommGroup (W i)] [∀ i, Module ℝ (W i)]
    (A : ∀ i, V →ₗ[ℝ] W i)
    (Astar : ∀ i, W i →ₗ[ℝ] V) : V →ₗ[ℝ] V :=
  ∑ i, (Astar i).comp (A i)

theorem finiteFischerRootLaplacian_energy
    {ι V : Type*} [Fintype ι]
    [AddCommGroup V] [Module ℝ V]
    (cV : InnerProductSpace.Core ℝ V)
    (W : ι → Type*)
    [∀ i, AddCommGroup (W i)] [∀ i, Module ℝ (W i)]
    (cW : ∀ i, InnerProductSpace.Core ℝ (W i))
    (A : ∀ i, V →ₗ[ℝ] W i)
    (Astar : ∀ i, W i →ₗ[ℝ] V)
    (hadjoint : ∀ i (x : W i) (y : V),
      cV.inner (Astar i x) y = (cW i).inner x (A i y))
    (x : V) :
    cV.inner x (finiteFischerRootLaplacian W A Astar x) =
      ∑ i, (cW i).inner (A i x) (A i x) := by
  classical
  letI : InnerProductSpace.Core ℝ V := cV
  letI : NormedAddCommGroup V :=
    InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℝ)
  letI : InnerProductSpace ℝ V :=
    InnerProductSpace.ofCore
      (inferInstance : PreInnerProductSpace.Core ℝ V)
  unfold finiteFischerRootLaplacian
  rw [LinearMap.sum_apply]
  change ⟪x, ∑ i, (Astar i).comp (A i) x⟫_ℝ = _
  rw [inner_sum]
  apply Finset.sum_congr rfl
  intro i _
  change cV.inner x (Astar i (A i x)) = _
  rw [real_inner_comm]
  exact hadjoint i (A i x) x

theorem finiteFischerRootLaplacian_eq_zero_iff
    {ι V : Type*} [Fintype ι]
    [AddCommGroup V] [Module ℝ V]
    (cV : InnerProductSpace.Core ℝ V)
    (W : ι → Type*)
    [∀ i, AddCommGroup (W i)] [∀ i, Module ℝ (W i)]
    (cW : ∀ i, InnerProductSpace.Core ℝ (W i))
    (A : ∀ i, V →ₗ[ℝ] W i)
    (Astar : ∀ i, W i →ₗ[ℝ] V)
    (hadjoint : ∀ i (x : W i) (y : V),
      cV.inner (Astar i x) y = (cW i).inner x (A i y))
    (x : V) :
    finiteFischerRootLaplacian W A Astar x = 0 ↔
      ∀ i, A i x = 0 := by
  letI : InnerProductSpace.Core ℝ V := cV
  letI : NormedAddCommGroup V :=
    InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℝ)
  letI : InnerProductSpace ℝ V :=
    InnerProductSpace.ofCore
      (inferInstance : PreInnerProductSpace.Core ℝ V)
  constructor
  · intro hx
    have hsum : (∑ i, (cW i).inner (A i x) (A i x)) = 0 := by
      rw [← finiteFischerRootLaplacian_energy cV W cW A Astar
        hadjoint x, hx]
      exact @inner_zero_right ℝ V _ _ _ x
    intro i
    apply (cW i).definite
    exact (Finset.sum_eq_zero_iff_of_nonneg
      (fun j _ => by simpa using (cW j).re_inner_nonneg (A j x))).mp
      hsum i (Finset.mem_univ i)
  · intro h
    simp [finiteFischerRootLaplacian, h]

end

namespace UniversalBGGRootComplex

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 300000

open scoped BigOperators
open MetricCodes.Spherical.HigherHarmonicYoung

abbrev ActivePositiveRoot {r : ℕ} (lam : Fin (r + 1) → ℕ) :=
  {α : PositiveRoot r // 0 < lam (positiveRootSecond α)}

def activeRootBaseWeight {r : ℕ}
    (lam : Fin (r + 1) → ℕ) (α : ActivePositiveRoot lam) :
    Fin (r + 1) → ℕ :=
  Function.update lam (positiveRootSecond α.val)
    (lam (positiveRootSecond α.val) - 1)

@[simp] theorem activeRootBaseWeight_update_second {r : ℕ}
    (lam : Fin (r + 1) → ℕ) (α : ActivePositiveRoot lam) :
    Function.update (activeRootBaseWeight lam α)
      (positiveRootSecond α.val)
      (activeRootBaseWeight lam α (positiveRootSecond α.val) + 1) = lam := by
  funext i
  by_cases hi : i = positiveRootSecond α.val
  · subst i
    simp [activeRootBaseWeight]
    omega
  · simp [activeRootBaseWeight, hi]

def activeRootRaisedWeight {r : ℕ}
    (lam : Fin (r + 1) → ℕ) (α : ActivePositiveRoot lam) :
    Fin (r + 1) → ℕ :=
  Function.update (activeRootBaseWeight lam α)
    (positiveRootFirst α.val)
    (activeRootBaseWeight lam α (positiveRootFirst α.val) + 1)

def activePositiveRootRaise {r : ℕ}
    (n : ℕ) (lam : Fin (r + 1) → ℕ)
    (α : ActivePositiveRoot lam) :
    JointHarmonicWeightSpace n lam →ₗ[ℝ]
      JointHarmonicWeightSpace n (activeRootRaisedWeight lam α) where
  toFun p := by
    refine ⟨⟨polarization r n (positiveRootFirst α.val)
      (positiveRootSecond α.val) (p.val : PolynomialSpace r n), ?_⟩, ?_⟩
    · exact polarization_mem_youngMultihomogeneous_transfer
        (activeRootBaseWeight lam α)
        (positiveRootFirst α.val) (positiveRootSecond α.val)
        (positiveRootFirst_ne_second α.val)
        (by rw [activeRootBaseWeight_update_second]; exact p.val.property)
    · exact polarization_mem_traceFreeSubmodule
        (positiveRootFirst α.val) (positiveRootSecond α.val)
        (p.val : PolynomialSpace r n) p.property
  map_add' p q := by
    apply Subtype.ext
    apply Subtype.ext
    exact map_add (polarization r n (positiveRootFirst α.val)
      (positiveRootSecond α.val))
      (p.val : PolynomialSpace r n) (q.val : PolynomialSpace r n)
  map_smul' c p := by
    apply Subtype.ext
    apply Subtype.ext
    exact map_smul (polarization r n (positiveRootFirst α.val)
      (positiveRootSecond α.val)) c (p.val : PolynomialSpace r n)

def activePositiveRootLower {r : ℕ}
    (n : ℕ) (lam : Fin (r + 1) → ℕ)
    (α : ActivePositiveRoot lam) :
    JointHarmonicWeightSpace n (activeRootRaisedWeight lam α) →ₗ[ℝ]
      JointHarmonicWeightSpace n lam where
  toFun p := by
    refine ⟨⟨polarization r n (positiveRootSecond α.val)
      (positiveRootFirst α.val) (p.val : PolynomialSpace r n), ?_⟩, ?_⟩
    · have hmem := polarization_mem_youngMultihomogeneous_transfer
        (activeRootBaseWeight lam α)
        (positiveRootSecond α.val) (positiveRootFirst α.val)
        (positiveRootFirst_ne_second α.val).symm p.val.property
      exact (congrArg (fun mu : Fin (r + 1) → ℕ =>
        polarization r n (positiveRootSecond α.val)
          (positiveRootFirst α.val) (p.val : PolynomialSpace r n) ∈
            youngMultihomogeneousSubmodule n mu)
              (activeRootBaseWeight_update_second lam α)).mp hmem
    · exact polarization_mem_traceFreeSubmodule
        (positiveRootSecond α.val) (positiveRootFirst α.val)
        (p.val : PolynomialSpace r n) p.property
  map_add' p q := by
    apply Subtype.ext
    apply Subtype.ext
    exact map_add (polarization r n (positiveRootSecond α.val)
      (positiveRootFirst α.val))
      (p.val : PolynomialSpace r n) (q.val : PolynomialSpace r n)
  map_smul' c p := by
    apply Subtype.ext
    apply Subtype.ext
    exact map_smul (polarization r n (positiveRootSecond α.val)
      (positiveRootFirst α.val)) c (p.val : PolynomialSpace r n)

@[simp] theorem activePositiveRootRaise_coe {r n : ℕ}
    (lam : Fin (r + 1) → ℕ) (α : ActivePositiveRoot lam)
    (p : JointHarmonicWeightSpace n lam) :
    (((activePositiveRootRaise n lam α p).val :
      youngMultihomogeneousSubmodule n (activeRootRaisedWeight lam α)) :
        PolynomialSpace r n) =
      polarization r n (positiveRootFirst α.val)
        (positiveRootSecond α.val) (p.val : PolynomialSpace r n) := rfl

theorem activePositiveRoot_fischer_adjoint {r n : ℕ}
    (lam : Fin (r + 1) → ℕ) (α : ActivePositiveRoot lam)
    (p : JointHarmonicWeightSpace n (activeRootRaisedWeight lam α))
    (q : JointHarmonicWeightSpace n lam) :
    (jointHarmonicWeightFischerCore n lam).inner
      (activePositiveRootLower n lam α p) q =
        (jointHarmonicWeightFischerCore n
          (activeRootRaisedWeight lam α)).inner
            p (activePositiveRootRaise n lam α q) := by
  rw [jointHarmonicWeightFischerCore_inner,
    jointHarmonicWeightFischerCore_inner]
  exact polynomialInner_polarization_harmonicLift
    (positiveRootSecond α.val) (positiveRootFirst α.val)
    (p.val : PolynomialSpace r n) (q.val : PolynomialSpace r n)

def positiveRootFischerLaplacian {r : ℕ}
    (n : ℕ) (lam : Fin (r + 1) → ℕ) :
    JointHarmonicWeightSpace n lam →ₗ[ℝ]
      JointHarmonicWeightSpace n lam :=
  finiteFischerRootLaplacian
    (ι := ActivePositiveRoot lam)
    (V := JointHarmonicWeightSpace n lam)
    (fun α : ActivePositiveRoot lam =>
      JointHarmonicWeightSpace n (activeRootRaisedWeight lam α))
    (activePositiveRootRaise n lam)
    (activePositiveRootLower n lam)

theorem positiveRootFischerLaplacian_eq_zero_iff {r n : ℕ}
    (lam : Fin (r + 1) → ℕ)
    (p : JointHarmonicWeightSpace n lam) :
    positiveRootFischerLaplacian n lam p = 0 ↔
      ∀ α : ActivePositiveRoot lam,
        activePositiveRootRaise n lam α p = 0 := by
  exact finiteFischerRootLaplacian_eq_zero_iff
    (jointHarmonicWeightFischerCore n lam)
    (fun α : ActivePositiveRoot lam =>
      JointHarmonicWeightSpace n (activeRootRaisedWeight lam α))
    (fun α => jointHarmonicWeightFischerCore n
      (activeRootRaisedWeight lam α))
    (activePositiveRootRaise n lam)
    (activePositiveRootLower n lam)
    (activePositiveRoot_fischer_adjoint lam) p

theorem positiveRootFischerLaplacian_eq_zero_iff_harmonicYoung
    {r n : ℕ} (lam : Fin (r + 1) → ℕ)
    (p : JointHarmonicWeightSpace n lam) :
    positiveRootFischerLaplacian n lam p = 0 ↔
      (p.val : PolynomialSpace r n) ∈ harmonicYoungSubmodule lam := by
  rw [positiveRootFischerLaplacian_eq_zero_iff,
    mem_harmonicYoungSubmodule]
  constructor
  · intro hp
    refine ⟨youngMultihomogeneous_isHomogeneous lam p.val,
      youngMultihomogeneous_rowEuler lam p.val,
      (mem_traceFreeSubmodule _).mp p.property, ?_⟩
    intro i j hij
    by_cases hj : lam j = 0
    · exact youngMultihomogeneous_polarization_eq_zero_of_rowDegree_zero
        lam p.val i j hj
    · have hjpos : 0 < lam j := Nat.pos_of_ne_zero hj
      let α : PositiveRoot r := ⟨(i, j), hij⟩
      let β : ActivePositiveRoot lam := ⟨α, hjpos⟩
      have h := congrArg
        (fun q : JointHarmonicWeightSpace n
          (activeRootRaisedWeight lam β) =>
            (q.val : PolynomialSpace r n)) (hp β)
      exact h
  · rintro ⟨_, _, _, hp⟩ α
    apply Subtype.ext
    apply Subtype.ext
    exact hp (positiveRootFirst α.val) (positiveRootSecond α.val)
      (positiveRootFirst_lt_second α.val)

def harmonicYoungPositiveRootHodgeKernelEquiv {r : ℕ}
    (n : ℕ) (lam : Fin (r + 1) → ℕ) :
    HarmonicYoungSpace (n := n) lam ≃ₗ[ℝ]
      LinearMap.ker (positiveRootFischerLaplacian n lam) where
  toFun p := by
    have hweight := harmonicYoung_mem_youngMultihomogeneousSubmodule lam p
    have htrace : (p : PolynomialSpace r n) ∈ traceFreeSubmodule r n :=
      (mem_traceFreeSubmodule _).mpr
        ((mem_harmonicYoungSubmodule lam
          (p : PolynomialSpace r n)).mp p.property).2.2.1
    let q : JointHarmonicWeightSpace n lam := ⟨⟨p, hweight⟩, htrace⟩
    exact ⟨q, (positiveRootFischerLaplacian_eq_zero_iff_harmonicYoung
      lam q).mpr p.property⟩
  invFun p := ⟨(p.val.val : PolynomialSpace r n),
    (positiveRootFischerLaplacian_eq_zero_iff_harmonicYoung
      lam p.val).mp p.property⟩
  left_inv p := by
    apply Subtype.ext
    rfl
  right_inv p := by
    apply Subtype.ext
    apply Subtype.ext
    apply Subtype.ext
    rfl
  map_add' p q := by
    apply Subtype.ext
    apply Subtype.ext
    apply Subtype.ext
    rfl
  map_smul' c p := by
    apply Subtype.ext
    apply Subtype.ext
    apply Subtype.ext
    rfl

end

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 500000

open scoped BigOperators
open MetricCodes.Spherical.HigherHarmonicYoung

@[implicit_reducible]
def rootJointHarmonicChainFischerCore {r : ℕ}
    (n : ℕ) (lam : Fin (r + 1) → ℕ) (k : ℕ) :
    InnerProductSpace.Core ℝ (RootJointHarmonicChain n lam k) :=
  finitePiFischerCore
    (fun S : AdmissibleRootWedge lam k =>
      JointHarmonicWeightSpace n (rootWedgeWeight lam S))
    (fun S => jointHarmonicWeightFischerCore n (rootWedgeWeight lam S))

@[simp] theorem rootJointHarmonicChainFischerCore_inner {r n k : ℕ}
    (lam : Fin (r + 1) → ℕ)
    (p q : RootJointHarmonicChain n lam k) :
    (rootJointHarmonicChainFischerCore n lam k).inner p q =
      ∑ S : AdmissibleRootWedge lam k,
        (jointHarmonicWeightFischerCore n
          (rootWedgeWeight lam S)).inner (p S) (q S) := rfl

def emptyAdmissibleRootWedge {r : ℕ}
    (lam : Fin (r + 1) → ℕ) : AdmissibleRootWedge lam 0 :=
  ⟨⟨∅, by simp⟩, by
    intro i
    simp [signedRootWeight]⟩

theorem admissibleRootWedge_zero_eq_empty {r : ℕ}
    (lam : Fin (r + 1) → ℕ)
    (S : AdmissibleRootWedge lam 0) :
    S = emptyAdmissibleRootWedge lam := by
  apply Subtype.ext
  apply Subtype.ext
  exact Finset.card_eq_zero.mp S.val.property

noncomputable instance admissibleRootWedgeZeroUnique {r : ℕ}
    (lam : Fin (r + 1) → ℕ) : Unique (AdmissibleRootWedge lam 0) where
  default := emptyAdmissibleRootWedge lam
  uniq := admissibleRootWedge_zero_eq_empty lam

theorem rootWedgeWeight_degree_zero {r : ℕ}
    (lam : Fin (r + 1) → ℕ)
    (S : AdmissibleRootWedge lam 0) :
    rootWedgeWeight lam S = lam := by
  have hzero : S.val.val = ∅ := Finset.card_eq_zero.mp S.val.property
  funext i
  simp [rootWedgeWeight, signedRootWeight, hzero]

def rootJointHarmonicDegreeZeroEquiv {r : ℕ}
    (n : ℕ) (lam : Fin (r + 1) → ℕ) :
    RootJointHarmonicChain n lam 0 ≃ₗ[ℝ]
      JointHarmonicWeightSpace n lam :=
  (LinearEquiv.piCongrRight fun S : AdmissibleRootWedge lam 0 =>
    jointHarmonicWeightCast n (rootWedgeWeight lam S) lam
      (rootWedgeWeight_degree_zero lam S)).trans
        (LinearEquiv.funUnique
          (AdmissibleRootWedge lam 0) ℝ
          (JointHarmonicWeightSpace n lam))

def rootDegreeZeroPositiveCochain {r : ℕ}
    (n : ℕ) (lam : Fin (r + 1) → ℕ) :
    RootJointHarmonicChain n lam 0 →ₗ[ℝ]
      (∀ α : ActivePositiveRoot lam,
        JointHarmonicWeightSpace n (activeRootRaisedWeight lam α)) :=
  LinearMap.pi fun α =>
    (activePositiveRootRaise n lam α).comp
      (rootJointHarmonicDegreeZeroEquiv n lam).toLinearMap

@[simp] theorem rootDegreeZeroPositiveCochain_apply {r n : ℕ}
    (lam : Fin (r + 1) → ℕ)
    (p : RootJointHarmonicChain n lam 0)
    (α : ActivePositiveRoot lam) :
    rootDegreeZeroPositiveCochain n lam p α =
      activePositiveRootRaise n lam α
        (rootJointHarmonicDegreeZeroEquiv n lam p) := rfl

def rootDegreeZeroFischerLaplacian {r : ℕ}
    (n : ℕ) (lam : Fin (r + 1) → ℕ) :
    RootJointHarmonicChain n lam 0 →ₗ[ℝ]
      RootJointHarmonicChain n lam 0 :=
  (rootJointHarmonicDegreeZeroEquiv n lam).symm.toLinearMap.comp
    ((positiveRootFischerLaplacian n lam).comp
      (rootJointHarmonicDegreeZeroEquiv n lam).toLinearMap)

theorem rootDegreeZeroPositiveCochain_eq_zero_iff_harmonicYoung
    {r n : ℕ} (lam : Fin (r + 1) → ℕ)
    (p : RootJointHarmonicChain n lam 0) :
    rootDegreeZeroPositiveCochain n lam p = 0 ↔
      (((rootJointHarmonicDegreeZeroEquiv n lam p).val :
        youngMultihomogeneousSubmodule n lam) : PolynomialSpace r n) ∈
          harmonicYoungSubmodule lam := by
  rw [← positiveRootFischerLaplacian_eq_zero_iff_harmonicYoung,
    positiveRootFischerLaplacian_eq_zero_iff]
  constructor
  · intro hp α
    have h := congrFun hp α
    simpa using h
  · intro hp
    funext α
    exact hp α

theorem rootDegreeZeroFischerLaplacian_eq_zero_iff_harmonicYoung
    {r n : ℕ} (lam : Fin (r + 1) → ℕ)
    (p : RootJointHarmonicChain n lam 0) :
    rootDegreeZeroFischerLaplacian n lam p = 0 ↔
      (((rootJointHarmonicDegreeZeroEquiv n lam p).val :
        youngMultihomogeneousSubmodule n lam) : PolynomialSpace r n) ∈
          harmonicYoungSubmodule lam := by
  change
    (rootJointHarmonicDegreeZeroEquiv n lam).symm
      (positiveRootFischerLaplacian n lam
        (rootJointHarmonicDegreeZeroEquiv n lam p)) = 0 ↔ _
  rw [LinearEquiv.map_eq_zero_iff]
  exact positiveRootFischerLaplacian_eq_zero_iff_harmonicYoung lam _

theorem rootDegreeZeroPositiveCochain_eq_zero_iff_hodge
    {r n : ℕ} (lam : Fin (r + 1) → ℕ)
    (p : RootJointHarmonicChain n lam 0) :
    rootDegreeZeroPositiveCochain n lam p = 0 ↔
      rootDegreeZeroFischerLaplacian n lam p = 0 := by
  rw [rootDegreeZeroPositiveCochain_eq_zero_iff_harmonicYoung,
    rootDegreeZeroFischerLaplacian_eq_zero_iff_harmonicYoung]

def rootDegreeZeroLaplacianKernelTransport {r : ℕ}
    (n : ℕ) (lam : Fin (r + 1) → ℕ) :
    LinearMap.ker (rootDegreeZeroFischerLaplacian n lam) ≃ₗ[ℝ]
      LinearMap.ker (positiveRootFischerLaplacian n lam) where
  toFun p := by
    refine ⟨rootJointHarmonicDegreeZeroEquiv n lam p.val, ?_⟩
    have hp := p.property
    change
      (rootJointHarmonicDegreeZeroEquiv n lam).symm
        (positiveRootFischerLaplacian n lam
          (rootJointHarmonicDegreeZeroEquiv n lam p.val)) = 0 at hp
    exact (LinearEquiv.map_eq_zero_iff _).mp hp
  invFun p := by
    refine ⟨(rootJointHarmonicDegreeZeroEquiv n lam).symm p.val, ?_⟩
    change
      (rootJointHarmonicDegreeZeroEquiv n lam).symm
        (positiveRootFischerLaplacian n lam
          (rootJointHarmonicDegreeZeroEquiv n lam
            ((rootJointHarmonicDegreeZeroEquiv n lam).symm p.val))) = 0
    simp [p.property]
  left_inv p := by
    apply Subtype.ext
    exact (rootJointHarmonicDegreeZeroEquiv n lam).left_inv p.val
  right_inv p := by
    apply Subtype.ext
    exact (rootJointHarmonicDegreeZeroEquiv n lam).right_inv p.val
  map_add' p q := by
    apply Subtype.ext
    exact (rootJointHarmonicDegreeZeroEquiv n lam).map_add p.val q.val
  map_smul' c p := by
    apply Subtype.ext
    exact (rootJointHarmonicDegreeZeroEquiv n lam).map_smul c p.val

def harmonicYoungRootDegreeZeroHodgeKernelEquiv {r : ℕ}
    (n : ℕ) (lam : Fin (r + 1) → ℕ) :
    HarmonicYoungSpace (n := n) lam ≃ₗ[ℝ]
      LinearMap.ker (rootDegreeZeroFischerLaplacian n lam) :=
  (harmonicYoungPositiveRootHodgeKernelEquiv n lam).trans
    (rootDegreeZeroLaplacianKernelTransport n lam).symm

def rootDegreeZeroCochainHodgeKernelEquiv {r : ℕ}
    (n : ℕ) (lam : Fin (r + 1) → ℕ) :
    LinearMap.ker (rootDegreeZeroPositiveCochain n lam) ≃ₗ[ℝ]
      LinearMap.ker (rootDegreeZeroFischerLaplacian n lam) where
  toFun p := ⟨p.val,
    (rootDegreeZeroPositiveCochain_eq_zero_iff_hodge lam p.val).mp
      p.property⟩
  invFun p := ⟨p.val,
    (rootDegreeZeroPositiveCochain_eq_zero_iff_hodge lam p.val).mpr
      p.property⟩
  left_inv p := by
    apply Subtype.ext
    rfl
  right_inv p := by
    apply Subtype.ext
    rfl
  map_add' p q := by
    apply Subtype.ext
    rfl
  map_smul' c p := by
    apply Subtype.ext
    rfl

def harmonicYoungRootDegreeZeroCochainKernelEquiv {r : ℕ}
    (n : ℕ) (lam : Fin (r + 1) → ℕ) :
    HarmonicYoungSpace (n := n) lam ≃ₗ[ℝ]
      LinearMap.ker (rootDegreeZeroPositiveCochain n lam) :=
  (harmonicYoungRootDegreeZeroHodgeKernelEquiv n lam).trans
    (rootDegreeZeroCochainHodgeKernelEquiv n lam).symm

theorem finrank_rootDegreeZeroPositiveCochain_kernel
    {r n : ℕ} (lam : Fin (r + 1) → ℕ) :
    Module.finrank ℝ
        (LinearMap.ker (rootDegreeZeroPositiveCochain n lam)) =
      Module.finrank ℝ (HarmonicYoungSpace (n := n) lam) :=
  (harmonicYoungRootDegreeZeroCochainKernelEquiv n lam).finrank_eq.symm

end

end UniversalBGGRootComplex

noncomputable section

set_option autoImplicit false

open scoped BigOperators

theorem finiteChain_eulerCharacteristic_eq_degreeZero_sub_boundary_add_top
    (V : ℕ → Type*)
    [∀ k, AddCommGroup (V k)] [∀ k, Module ℝ (V k)]
    [∀ k, FiniteDimensional ℝ (V k)]
    (d : ∀ k, V (k + 1) →ₗ[ℝ] V k)
    (N : ℕ)
    (hexact : ∀ k, k < N →
      LinearMap.range (d (k + 1)) = LinearMap.ker (d k)) :
    (∑ k ∈ Finset.range (N + 1),
      (-1 : ℤ) ^ k * (Module.finrank ℝ (V k) : ℤ)) =
      (Module.finrank ℝ (V 0) : ℤ) -
        (Module.finrank ℝ (LinearMap.range (d 0)) : ℤ) +
        (-1 : ℤ) ^ N *
          (Module.finrank ℝ (LinearMap.range (d N)) : ℤ) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have ih' := ih (fun k hk => hexact k (Nat.lt_trans hk (Nat.lt_succ_self N)))
    have hdimNat :
        Module.finrank ℝ (LinearMap.range (d (N + 1))) +
          Module.finrank ℝ (LinearMap.range (d N)) =
          Module.finrank ℝ (V (N + 1)) := by
      rw [hexact N (Nat.lt_succ_self N)]
      simpa [Nat.add_comm] using (d N).finrank_range_add_finrank_ker
    have hdim :
        (Module.finrank ℝ (V (N + 1)) : ℤ) =
          (Module.finrank ℝ (LinearMap.range (d (N + 1))) : ℤ) +
            (Module.finrank ℝ (LinearMap.range (d N)) : ℤ) := by
      exact_mod_cast hdimNat.symm
    rw [Finset.sum_range_succ, ih', hdim, pow_succ]
    ring

namespace OrthogonalDenominator

theorem det_reversed_vandermonde
    {R : Type*} [CommRing R] {r : ℕ}
    (x : Fin (r + 1) → R) :
    Matrix.det (fun i j : Fin (r + 1) => x i ^ (r - j.val)) =
      ∏ i : Fin (r + 1), ∏ j ∈ Finset.Ioi i, (x i - x j) := by
  have hmatrix :
      (fun i j : Fin (r + 1) => x i ^ (r - j.val)) =
        Matrix.projVandermonde (fun _ : Fin (r + 1) => (1 : R)) x := by
    ext i j
    simp [Matrix.projVandermonde_apply, Fin.rev]
  rw [hmatrix, Matrix.det_projVandermonde]
  simp

theorem det_quadratic_projective_vandermonde
    {R : Type*} [CommRing R] {r : ℕ}
    (x : Fin (r + 1) → R) :
    (Matrix.projVandermonde (fun i => 1 + (x i) ^ 2) x).det =
      Matrix.det (fun i j : Fin (r + 1) => x i ^ (r - j.val)) *
        ∏ i : Fin (r + 1), ∏ j ∈ Finset.Ioi i,
          (1 - x i * x j) := by
  rw [Matrix.det_projVandermonde, det_reversed_vandermonde]
  classical
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro j _
  ring

theorem upper_gram_pair_product
    {R : Type*} [CommRing R] {r : ℕ}
    (x : Fin (r + 1) → R) :
    (∏ i : Fin (r + 1), (1 - x i ^ 2)) *
        (∏ i : Fin (r + 1), ∏ j ∈ Finset.Ioi i,
          (1 - x i * x j)) =
      ∏ i : Fin (r + 1), ∏ j ∈ Finset.Ici i,
        (1 - x i * x j) := by
  classical
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  have hinterval : Finset.Ici i = insert i (Finset.Ioi i) := by
    ext j
    simp only [Finset.mem_Ici, Finset.mem_insert,
      Finset.mem_Ioi]
    omega
  rw [hinterval, Finset.prod_insert]
  · simp [pow_two]
  · simp

theorem orthogonal_denominator_entry
    {R : Type*} [CommRing R]
    (x : R) (r j : ℕ) (hj : j ≤ r) :
    x ^ (r - j) - x ^ (r + j + 2) =
      (1 - x ^ 2) * x ^ (r - j) *
        ∑ k ∈ Finset.range (j + 1), x ^ (2 * k) := by
  have hgeom := geom_sum_mul (x ^ 2) (j + 1)
  have hsum :
      (∑ k ∈ Finset.range (j + 1), x ^ (2 * k)) *
          (x ^ 2 - 1) = (x ^ 2) ^ (j + 1) - 1 := by
    simpa only [pow_mul] using hgeom
  have hpow : x ^ (r - j) * (x ^ 2) ^ (j + 1) =
      x ^ (r + j + 2) := by
    rw [← pow_mul, ← pow_add]
    congr 1
    omega
  calc
    x ^ (r - j) - x ^ (r + j + 2) =
        x ^ (r - j) * (1 - (x ^ 2) ^ (j + 1)) := by
          rw [mul_sub, mul_one, hpow]
    _ = (1 - x ^ 2) * x ^ (r - j) *
        ∑ k ∈ Finset.range (j + 1), x ^ (2 * k) := by
          linear_combination x ^ (r - j) * hsum

theorem chebyshevS_isMonicOfDegree
    (R : Type*) [CommRing R] [Nontrivial R] (j : ℕ) :
    (Polynomial.Chebyshev.S R (j : ℤ)).IsMonicOfDegree j := by
  induction j using Nat.twoStepInduction with
  | zero => simp
  | one => simpa using Polynomial.isMonicOfDegree_X R
  | more n ih0 ih1 =>
      push_cast
      rw [Polynomial.Chebyshev.S_add_two]
      have ih1' :
          (Polynomial.Chebyshev.S R ((n : ℤ) + 1)).IsMonicOfDegree
            (n + 1) := by
        simpa using ih1
      have hmul :
          ((Polynomial.X : Polynomial R) *
            Polynomial.Chebyshev.S R ((n : ℤ) + 1)).IsMonicOfDegree
              (n + 2) := by
        simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
          (Polynomial.isMonicOfDegree_X R).mul ih1'
      apply hmul.sub
      rw [ih0.natDegree_eq]
      omega

theorem chebyshevS_monic
    (R : Type*) [CommRing R] [Nontrivial R] (j : ℕ) :
    (Polynomial.Chebyshev.S R (j : ℤ)).Monic :=
  (chebyshevS_isMonicOfDegree R j).monic

theorem chebyshevS_natDegree
    (R : Type*) [CommRing R] [Nontrivial R] (j : ℕ) :
    (Polynomial.Chebyshev.S R (j : ℤ)).natDegree = j :=
  (chebyshevS_isMonicOfDegree R j).natDegree_eq

theorem homogenize_shift {R : Type*} [CommSemiring R]
    (p : Polynomial R) (n k : ℕ) (hp : p.natDegree ≤ n) :
    p.homogenize (n + k) =
      p.homogenize n * (MvPolynomial.X 1) ^ k := by
  calc
    p.homogenize (n + k) = (p * 1).homogenize (n + k) := by simp
    _ = p.homogenize n * (1 : Polynomial R).homogenize k :=
      Polynomial.homogenize_mul p 1 hp (by simp)
    _ = _ := by simp

theorem chebyshevS_homogenize_add_two
    (R : Type*) [CommRing R] [Nontrivial R] (n : ℕ) :
    (Polynomial.Chebyshev.S R ((n + 2 : ℕ) : ℤ)).homogenize (n + 2) =
      MvPolynomial.X 0 *
          (Polynomial.Chebyshev.S R ((n + 1 : ℕ) : ℤ)).homogenize (n + 1) -
        (MvPolynomial.X 1) ^ 2 *
          (Polynomial.Chebyshev.S R (n : ℤ)).homogenize n := by
  have hrec :
      Polynomial.Chebyshev.S R ((n + 2 : ℕ) : ℤ) =
        Polynomial.X * Polynomial.Chebyshev.S R ((n + 1 : ℕ) : ℤ) -
          Polynomial.Chebyshev.S R (n : ℤ) := by
    push_cast
    rw [Polynomial.Chebyshev.S_add_two]
  rw [hrec, Polynomial.homogenize_sub]
  have hmul :
      (Polynomial.X *
        Polynomial.Chebyshev.S R ((n + 1 : ℕ) : ℤ)).homogenize (n + 2) =
          MvPolynomial.X 0 *
            (Polynomial.Chebyshev.S R ((n + 1 : ℕ) : ℤ)).homogenize (n + 1) := by
    convert Polynomial.homogenize_mul (Polynomial.X : Polynomial R)
      (Polynomial.Chebyshev.S R ((n + 1 : ℕ) : ℤ))
      (m := 1) (n := n + 1) (by simp)
      (by rw [chebyshevS_natDegree]) using 1 <;>
      simp [Nat.add_left_comm]
  rw [hmul]
  have hshift := homogenize_shift
    (Polynomial.Chebyshev.S R (n : ℤ)) n 2
    (by rw [chebyshevS_natDegree])
  rw [hshift]
  ring

theorem even_geometric_sum_add_two
    {R : Type*} [CommRing R] (x : R) (n : ℕ) :
    (∑ k ∈ Finset.range (n + 3), x ^ (2 * k)) =
      (1 + x ^ 2) * (∑ k ∈ Finset.range (n + 2), x ^ (2 * k)) -
        x ^ 2 * (∑ k ∈ Finset.range (n + 1), x ^ (2 * k)) := by
  have hpow : x ^ (2 * (n + 2)) = x ^ 2 * x ^ (2 * (n + 1)) := by
    rw [show 2 * (n + 2) = 2 + 2 * (n + 1) by omega, pow_add]
  rw [show n + 3 = (n + 2) + 1 by omega,
    Finset.sum_range_succ, hpow]
  rw [show n + 2 = (n + 1) + 1 by omega,
    Finset.sum_range_succ]
  ring

theorem chebyshevS_homogenize_eval_one_add_sq
    (R : Type*) [CommRing R] [Nontrivial R]
    (j : ℕ) (x : R) :
    MvPolynomial.eval ![1 + x ^ 2, x]
        ((Polynomial.Chebyshev.S R (j : ℤ)).homogenize j) =
      ∑ k ∈ Finset.range (j + 1), x ^ (2 * k) := by
  induction j using Nat.twoStepInduction with
  | zero => simp
  | one =>
      simp [Finset.sum_range_succ]
  | more n ih0 ih1 =>
      rw [chebyshevS_homogenize_add_two]
      simp only [map_sub, map_mul, map_pow, MvPolynomial.eval_X,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [ih1, ih0]
      simpa [Nat.add_assoc] using (even_geometric_sum_add_two x n).symm

theorem det_homogenized_monic_evaluation
    {R : Type*} [CommRing R] [Nontrivial R] {r : ℕ}
    (p : Fin (r + 1) → Polynomial R)
    (hdegree : ∀ j, (p j).natDegree = j.val)
    (hmonic : ∀ j, (p j).Monic)
    (v w : Fin (r + 1) → R) :
    Matrix.det
        (fun i j : Fin (r + 1) =>
          ∑ k ∈ Finset.range (j.val + 1),
            (p j).coeff k * (v i) ^ k * (w i) ^ (r - k)) =
      (Matrix.projVandermonde v w).det := by
  let C : Matrix (Fin (r + 1)) (Fin (r + 1)) R :=
    Matrix.of fun k j => (p j).coeff k.val
  have hmatrix :
      (fun i j : Fin (r + 1) =>
        ∑ k ∈ Finset.range (j.val + 1),
          (p j).coeff k * (v i) ^ k * (w i) ^ (r - k)) =
        Matrix.projVandermonde v w * C := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.projVandermonde_apply,
      C, Matrix.of_apply]
    simp only [Fin.rev, Nat.add_sub_add_right]
    change
      (∑ k ∈ Finset.range (j.val + 1),
        (p j).coeff k * v i ^ k * w i ^ (r - k)) =
        ∑ k : Fin (r + 1),
          v i ^ (k : ℕ) * w i ^ (r - (k : ℕ)) *
            (p j).coeff (k : ℕ)
    rw [Fin.sum_univ_eq_sum_range (fun k : ℕ =>
      v i ^ k * w i ^ (r - k) * (p j).coeff k)]
    have hsubset : Finset.range (j.val + 1) ⊆
        Finset.range (r + 1) :=
      Finset.range_mono j.isLt
    calc
      (∑ k ∈ Finset.range (j.val + 1),
        (p j).coeff k * v i ^ k * w i ^ (r - k)) =
          ∑ k ∈ Finset.range (r + 1),
            (p j).coeff k * v i ^ k * w i ^ (r - k) := by
        apply Finset.sum_subset hsubset
        intro k hk hnot
        have hk' : j.val < k := by
          have hle : j.val + 1 ≤ k :=
            Nat.le_of_not_gt (by simpa using hnot)
          omega
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt
          (hdegree j ▸ hk')]
        simp
      _ = _ := by
        apply Finset.sum_congr rfl
        intro k hk
        ring
  rw [hmatrix, Matrix.det_mul]
  have hC : C.det = 1 := by
    exact Matrix.det_matrixOfPolynomials p
      (fun i => by simpa using hdegree i) hmonic
  rw [hC, mul_one]

theorem homogenize_eval_eq_sum_coeff
    {R : Type*} [CommSemiring R]
    (p : Polynomial R) (j : ℕ) (v w : R) :
    MvPolynomial.eval ![v, w] (p.homogenize j) =
      ∑ k ∈ Finset.range (j + 1),
        p.coeff k * v ^ k * w ^ (j - k) := by
  simp only [Polynomial.homogenize, MvPolynomial.eval_sum,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  apply Finset.sum_congr rfl
  intro k hk
  rw [MvPolynomial.eval_monomial,
    Finsupp.update_eq_add_single (by simp),
    Finsupp.prod_add_index', Finsupp.prod_single_index,
    Finsupp.prod_single_index] <;>
    simp [mul_assoc, pow_add]

theorem det_orthogonal_denominator_row_factor
    {R : Type*} [CommRing R] {r : ℕ}
    (x : Fin (r + 1) → R) :
    Matrix.det
        (fun i j : Fin (r + 1) =>
          x i ^ (r - j.val) - x i ^ (r + j.val + 2)) =
      (∏ i : Fin (r + 1), (1 - x i ^ 2)) *
        Matrix.det
          (fun i j : Fin (r + 1) =>
            x i ^ (r - j.val) *
              ∑ k ∈ Finset.range (j.val + 1), x i ^ (2 * k)) := by
  classical
  let A : Matrix (Fin (r + 1)) (Fin (r + 1)) R :=
    fun i j => x i ^ (r - j.val) *
      ∑ k ∈ Finset.range (j.val + 1), x i ^ (2 * k)
  have hmatrix :
      (fun i j : Fin (r + 1) =>
        x i ^ (r - j.val) - x i ^ (r + j.val + 2)) =
        Matrix.of (fun i j => (1 - x i ^ 2) * A i j) := by
    ext i j
    change
      x i ^ (r - j.val) - x i ^ (r + j.val + 2) =
        (1 - x i ^ 2) *
          (x i ^ (r - j.val) *
            ∑ k ∈ Finset.range (j.val + 1), x i ^ (2 * k))
    rw [orthogonal_denominator_entry (x i) r j.val (by omega)]
    ring
  rw [hmatrix, Matrix.det_mul_column]

theorem det_chebyshev_geometric_sum
    {R : Type*} [CommRing R] [Nontrivial R] {r : ℕ}
    (x : Fin (r + 1) → R) :
    Matrix.det (fun i j : Fin (r + 1) =>
      x i ^ (r - j.val) *
        (∑ k ∈ Finset.range (j.val + 1), x i ^ (2 * k))) =
      (Matrix.projVandermonde (fun i => 1 + (x i) ^ 2) x).det := by
  have hdet := det_homogenized_monic_evaluation
    (r := r) (fun j : Fin (r + 1) =>
      Polynomial.Chebyshev.S R (j.val : ℤ))
    (fun j => chebyshevS_natDegree R j.val)
    (fun j => chebyshevS_monic R j.val)
    (fun i => 1 + (x i) ^ 2) x
  rw [← hdet]
  congr 1
  funext i j
  have heval := chebyshevS_homogenize_eval_one_add_sq R j.val (x i)
  rw [← heval, homogenize_eval_eq_sum_coeff, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  have hkj : k ≤ j.val := by
    have hlt : k < j.val + 1 := Finset.mem_range.mp hk
    omega
  have hjr : j.val ≤ r := by
    have hlt := j.isLt
    omega
  calc
    x i ^ (r - j.val) *
        ((Polynomial.Chebyshev.S R (j.val : ℤ)).coeff k *
          (1 + x i ^ 2) ^ k * x i ^ (j.val - k)) =
      (Polynomial.Chebyshev.S R (j.val : ℤ)).coeff k *
        (1 + x i ^ 2) ^ k *
          (x i ^ (r - j.val) * x i ^ (j.val - k)) := by ring
    _ = _ := by
      rw [← pow_add]
      congr 1
      congr 1
      omega

theorem det_orthogonal_denominator
    {R : Type*} [CommRing R] {r : ℕ}
    (x : Fin (r + 1) → R) :
    Matrix.det
        (fun i j : Fin (r + 1) =>
          x i ^ (r - j.val) - x i ^ (r + j.val + 2)) =
      Matrix.det (fun i j : Fin (r + 1) => x i ^ (r - j.val)) *
        ∏ i : Fin (r + 1), ∏ j ∈ Finset.Ici i,
          (1 - x i * x j) := by
  classical
  rcases subsingleton_or_nontrivial R with h | h
  · exact h.elim _ _
  · letI := h
    rw [det_orthogonal_denominator_row_factor,
      det_chebyshev_geometric_sum,
      det_quadratic_projective_vandermonde,
      ← upper_gram_pair_product]
    ring

end OrthogonalDenominator

end

namespace UniversalBGGRootComplex

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1200000

open scoped BigOperators
open MetricCodes.Spherical.HigherHarmonicYoung

theorem positiveRoot_prod_eq {R : Type*} [CommMonoid R] {r : ℕ}
    (f : Fin (r + 1) → Fin (r + 1) → R) :
    (∏ α : PositiveRoot r,
      f (positiveRootFirst α) (positiveRootSecond α)) =
      ∏ i : Fin (r + 1), ∏ j ∈ Finset.Ioi i, f i j := by
  classical
  let e : PositiveRoot r ≃
      (Σ i : Fin (r + 1), {j : Fin (r + 1) // i < j}) :=
    Equiv.subtypeProdEquivSigmaSubtype (fun i j : Fin (r + 1) => i < j)
  calc
    (∏ α : PositiveRoot r,
      f (positiveRootFirst α) (positiveRootSecond α)) =
        ∏ t : (Σ i : Fin (r + 1), {j : Fin (r + 1) // i < j}),
          f t.1 t.2 := by
            exact e.prod_comp (fun t => f t.1 t.2)
    _ = _ := by
      rw [Fintype.prod_sigma]
      apply Finset.prod_congr rfl
      intro i _
      change (∏ y : {j : Fin (r + 1) // i < j}, f i y) = _
      exact (Finset.prod_subtype (Finset.Ioi i)
        (fun j => Finset.mem_Ioi) (f i)).symm

theorem positiveRoot_vandermonde {r : ℕ} :
    (∏ α : PositiveRoot r,
      (MvPolynomial.X (positiveRootSecond α) -
        MvPolynomial.X (positiveRootFirst α) :
          MvPolynomial (Fin (r + 1)) ℤ)) =
      ∑ σ : Equiv.Perm (Fin (r + 1)),
        (Equiv.Perm.sign σ : ℤ) •
          ∏ i : Fin (r + 1),
            MvPolynomial.X i ^ (σ i).val := by
  rw [positiveRoot_prod_eq (fun i j =>
    MvPolynomial.X j - MvPolynomial.X i)]
  rw [← Matrix.det_vandermonde
    (fun i : Fin (r + 1) =>
      (MvPolynomial.X i : MvPolynomial (Fin (r + 1)) ℤ))]
  rw [← Matrix.det_transpose, Matrix.det_apply]
  simp [Matrix.vandermonde_apply, Units.smul_def]

def shiftedPolynomialWeightFunctional {r : ℕ}
    (lam : Fin (r + 1) → ℕ)
    (F : (Fin (r + 1) → ℤ) → ℤ) :
    MvPolynomial (Fin (r + 1)) ℤ →ₗ[ℤ] ℤ :=
  ((Finsupp.lsum ℤ)
    (fun m : Fin (r + 1) →₀ ℕ =>
      LinearMap.mulLeft ℤ
        (F (fun i => (lam i : ℤ) + (m i : ℤ) - i.val)))).comp
      (AddMonoidAlgebra.coeffLinearEquiv ℤ).toLinearMap

@[simp] theorem shiftedPolynomialWeightFunctional_monomial
    {r : ℕ} (lam : Fin (r + 1) → ℕ)
    (F : (Fin (r + 1) → ℤ) → ℤ)
    (m : Fin (r + 1) →₀ ℕ) (c : ℤ) :
    shiftedPolynomialWeightFunctional lam F
        (MvPolynomial.monomial m c) =
      F (fun i => (lam i : ℤ) + (m i : ℤ) - i.val) * c := by
  change ((Finsupp.lsum ℤ)
    (fun m : Fin (r + 1) →₀ ℕ =>
      LinearMap.mulLeft ℤ
        (F (fun i => (lam i : ℤ) + (m i : ℤ) - i.val))))
      (Finsupp.single m c) = _
  exact Finsupp.lsum_single ℤ _ m c

def rootSelectedExponent {r : ℕ}
    (S : Finset (PositiveRoot r)) : Fin (r + 1) →₀ ℕ :=
  (∑ α ∈ (Finset.univ \ S),
    Finsupp.single (positiveRootSecond α) 1) +
  ∑ α ∈ S, Finsupp.single (positiveRootFirst α) 1

@[simp] theorem rootSelectedExponent_apply {r : ℕ}
    (S : Finset (PositiveRoot r)) (i : Fin (r + 1)) :
    rootSelectedExponent S i =
      (∑ α ∈ (Finset.univ \ S),
        if positiveRootSecond α = i then 1 else 0) +
        ∑ α ∈ S, if positiveRootFirst α = i then 1 else 0 := by
  simp [rootSelectedExponent, Finsupp.single_apply]

theorem positiveRootSecond_card {r : ℕ} (i : Fin (r + 1)) :
    (Finset.univ.filter
      (fun α : PositiveRoot r => positiveRootSecond α = i)).card =
        i.val := by
  classical
  let e : {α : PositiveRoot r // positiveRootSecond α = i} ≃
      Fin i.val :=
    { toFun := fun α => ⟨(positiveRootFirst α.val).val,
        by
          have h := positiveRootFirst_lt_second α.val
          rw [α.property] at h
          exact h⟩
      invFun := fun j =>
        ⟨⟨(⟨j.val, by omega⟩, i), by
          change j.val < i.val
          exact j.isLt⟩, rfl⟩
      left_inv := by
        rintro ⟨⟨⟨a, b⟩, hab⟩, hb⟩
        change b = i at hb
        subst b
        rfl
      right_inv := by
        intro j
        apply Fin.ext
        rfl }
  have h := Fintype.card_congr e
  simpa [Fintype.card_subtype] using h

theorem rootSelectedExponent_sub_baseline {r : ℕ}
    (S : Finset (PositiveRoot r)) (i : Fin (r + 1)) :
    (rootSelectedExponent S i : ℤ) - i.val =
      rootFamilyCharge S i := by
  classical
  let second : PositiveRoot r → ℕ :=
    fun α => if positiveRootSecond α = i then 1 else 0
  let first : PositiveRoot r → ℕ :=
    fun α => if positiveRootFirst α = i then 1 else 0
  have hsplit :
      (∑ α ∈ (Finset.univ \ S), second α) +
        (∑ α ∈ S, second α) =
          ∑ α : PositiveRoot r, second α := by
    simpa [add_comm] using
      (Finset.sum_sdiff (Finset.subset_univ S)
        (f := second))
  have hsecond : (∑ α : PositiveRoot r, second α) = i.val := by
    simpa [second, Finset.sum_boole] using positiveRootSecond_card i
  have hcharge : rootFamilyCharge S i =
      (∑ α ∈ S, (first α : ℤ)) -
        ∑ α ∈ S, (second α : ℤ) := by
    unfold rootFamilyCharge
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro α _
    by_cases hfirst : positiveRootFirst α = i
    · subst i
      have hne := positiveRootFirst_ne_second α
      simp [first, second, rootCharge, hne, hne.symm]
    · by_cases hsecond : positiveRootSecond α = i
      · subst i
        have hne := positiveRootFirst_ne_second α
        simp [first, second, rootCharge, hne, hne.symm]
      · simp [first, second, rootCharge, hfirst, hsecond,
          Ne.symm hfirst, Ne.symm hsecond]
  rw [hcharge, rootSelectedExponent_apply]
  change
    ↑((∑ α ∈ Finset.univ \ S, second α) +
      ∑ α ∈ S, first α) - (i.val : ℤ) =
      (∑ α ∈ S, (first α : ℤ)) - ∑ α ∈ S, (second α : ℤ)
  have hnat :
    (∑ α ∈ (Finset.univ \ S), second α) +
      (∑ α ∈ S, first α) +
        (∑ α ∈ S, second α) =
          i.val + (∑ α ∈ S, first α) := by omega
  have hfirstCast : (∑ α ∈ S, (first α : ℤ)) =
      ((∑ α ∈ S, first α : ℕ) : ℤ) := by norm_cast
  have hsecondCast : (∑ α ∈ S, (second α : ℤ)) =
      ((∑ α ∈ S, second α : ℕ) : ℤ) := by norm_cast
  rw [hfirstCast, hsecondCast]
  omega

theorem rootFamily_selectedMonomial {r : ℕ}
    (S : Finset (PositiveRoot r)) :
    (∏ α ∈ Finset.univ \ S,
      (MvPolynomial.X (positiveRootSecond α) :
        MvPolynomial (Fin (r + 1)) ℤ)) *
      (∏ α ∈ S,
        (MvPolynomial.X (positiveRootFirst α) :
          MvPolynomial (Fin (r + 1)) ℤ)) =
      MvPolynomial.monomial (rootSelectedExponent S) 1 := by
  classical
  have hsecond := MvPolynomial.monomial_sum_prod
    (Finset.univ \ S)
    (fun α : PositiveRoot r =>
      Finsupp.single (positiveRootSecond α) 1)
    (fun _ : PositiveRoot r => (1 : ℤ))
  have hfirst := MvPolynomial.monomial_sum_prod
    S (fun α : PositiveRoot r =>
      Finsupp.single (positiveRootFirst α) 1)
    (fun _ : PositiveRoot r => (1 : ℤ))
  simp only [Finset.prod_const_one] at hsecond hfirst
  have hsecond' :
      (∏ α ∈ Finset.univ \ S,
        (MvPolynomial.X (positiveRootSecond α) :
          MvPolynomial (Fin (r + 1)) ℤ)) =
        MvPolynomial.monomial
          (∑ α ∈ Finset.univ \ S,
            Finsupp.single (positiveRootSecond α) 1) 1 := by
    simpa [MvPolynomial.X] using hsecond.symm
  have hfirst' :
      (∏ α ∈ S,
        (MvPolynomial.X (positiveRootFirst α) :
          MvPolynomial (Fin (r + 1)) ℤ)) =
        MvPolynomial.monomial
          (∑ α ∈ S,
            Finsupp.single (positiveRootFirst α) 1) 1 := by
    simpa [MvPolynomial.X] using hfirst.symm
  rw [hsecond', hfirst']
  simpa [rootSelectedExponent] using
    (MvPolynomial.monomial_mul
      (s := ∑ α ∈ Finset.univ \ S,
        Finsupp.single (positiveRootSecond α) 1)
      (s' := ∑ α ∈ S,
        Finsupp.single (positiveRootFirst α) 1)
      (a := (1 : ℤ)) (b := (1 : ℤ)))

def rootPermutationExponent {r : ℕ}
    (σ : Equiv.Perm (Fin (r + 1))) : Fin (r + 1) →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun i => (σ i).val)

@[simp] theorem rootPermutationExponent_apply {r : ℕ}
    (σ : Equiv.Perm (Fin (r + 1))) (i : Fin (r + 1)) :
    rootPermutationExponent σ i = (σ i).val := by
  simp [rootPermutationExponent]

theorem rootPermutationMonomial {r : ℕ}
    (σ : Equiv.Perm (Fin (r + 1))) :
    (∏ i : Fin (r + 1),
      (MvPolynomial.X i : MvPolynomial (Fin (r + 1)) ℤ) ^
        (σ i).val) =
      MvPolynomial.monomial (rootPermutationExponent σ) 1 := by
  classical
  rw [MvPolynomial.prod_X_pow]
  have h : Finsupp.indicator (Finset.univ : Finset (Fin (r + 1)))
      (fun i _ => (σ i).val) = rootPermutationExponent σ := by
    ext i
    simp
  rw [h]

theorem signedRootFamily_vandermonde_expansion {r : ℕ} :
    (∏ α : PositiveRoot r,
      (MvPolynomial.X (positiveRootSecond α) -
        MvPolynomial.X (positiveRootFirst α) :
          MvPolynomial (Fin (r + 1)) ℤ)) =
      ∑ S : Finset (PositiveRoot r),
        MvPolynomial.monomial (rootSelectedExponent S)
          ((-1 : ℤ) ^ S.card) := by
  classical
  rw [Finset.prod_sub]
  have hpowerset :
      (Finset.univ : Finset (PositiveRoot r)).powerset =
        (Finset.univ : Finset (Finset (PositiveRoot r))) := by
    ext S
    simp
  rw [hpowerset]
  apply Finset.sum_congr rfl
  intro S _
  rw [mul_assoc, rootFamily_selectedMonomial]
  have hpow :
      ((-1 : MvPolynomial (Fin (r + 1)) ℤ) ^ S.card) =
        MvPolynomial.C ((-1 : ℤ) ^ S.card) := by
    simp
  rw [hpow, MvPolynomial.C_mul_monomial]
  simp

theorem rootFamilyCharge_alternating_eq_weylShift
    {r : ℕ} (lam : Fin (r + 1) → ℕ)
    (F : (Fin (r + 1) → ℤ) → ℤ) :
    (∑ S : Finset (PositiveRoot r),
      (-1 : ℤ) ^ S.card * F (signedRootWeight lam S)) =
        ∑ σ : Equiv.Perm (Fin (r + 1)),
          (Equiv.Perm.sign σ : ℤ) * F (weylShift lam σ) := by
  classical
  have hfamily : ∀ S : Finset (PositiveRoot r),
      (fun i : Fin (r + 1) =>
        (lam i : ℤ) + (rootSelectedExponent S i : ℤ) - i.val) =
          signedRootWeight lam S := by
    intro S
    funext i
    have h := rootSelectedExponent_sub_baseline S i
    change (lam i : ℤ) + (rootSelectedExponent S i : ℤ) - i.val =
      (lam i : ℤ) + rootFamilyCharge S i
    omega
  have hperm : ∀ σ : Equiv.Perm (Fin (r + 1)),
      (fun i : Fin (r + 1) =>
        (lam i : ℤ) + (rootPermutationExponent σ i : ℤ) - i.val) =
          weylShift lam σ := by
    intro σ
    funext i
    simp [rootPermutationExponent_apply, weylShift]
    omega
  have hpoly :=
    (signedRootFamily_vandermonde_expansion (r := r)).symm.trans
      (positiveRoot_vandermonde (r := r))
  have h := congrArg (shiftedPolynomialWeightFunctional lam F) hpoly
  simp only [map_sum, map_zsmul] at h
  simp_rw [rootPermutationMonomial,
    shiftedPolynomialWeightFunctional_monomial] at h
  simp_rw [hfamily, hperm] at h
  simpa [mul_comm] using h

theorem finrank_rootJointHarmonicChain {r n k : ℕ}
    (lam : Fin (r + 1) → ℕ) :
    Module.finrank ℝ (RootJointHarmonicChain n lam k) =
      ∑ S : AdmissibleRootWedge lam k,
        Module.finrank ℝ
          (JointHarmonicWeightSpace n (rootWedgeWeight lam S)) := by
  classical
  letI : ∀ S : AdmissibleRootWedge lam k,
      Module.Free ℝ
        (JointHarmonicWeightSpace n (rootWedgeWeight lam S)) :=
    fun S => Module.Free.of_basis
      (Module.Basis.ofVectorSpace ℝ
        (JointHarmonicWeightSpace n (rootWedgeWeight lam S)))
  letI : ∀ S : AdmissibleRootWedge lam k,
      Module.Finite ℝ
        (JointHarmonicWeightSpace n (rootWedgeWeight lam S)) :=
    fun _ => inferInstance
  exact Module.finrank_pi_fintype ℝ

theorem signedJointHarmonicWeightDimension_signedRootWeight
    {r n k : ℕ} (lam : Fin (r + 1) → ℕ)
    (S : AdmissibleRootWedge lam k) :
    signedJointHarmonicWeightDimension n
        (signedRootWeight lam S.val.val) =
      (Module.finrank ℝ
        (JointHarmonicWeightSpace n (rootWedgeWeight lam S)) : ℤ) := by
  unfold signedJointHarmonicWeightDimension
  rw [dif_pos S.property]
  rfl

def rootExteriorEulerCharacteristic {r : ℕ}
    (n : ℕ) (lam : Fin (r + 1) → ℕ) : ℤ :=
  ∑ k ∈ Finset.range (Fintype.card (PositiveRoot r) + 1),
    (-1 : ℤ) ^ k *
      (Module.finrank ℝ (RootJointHarmonicChain n lam k) : ℤ)

def rootFamilyEulerCharacteristic {r : ℕ}
    (n : ℕ) (lam : Fin (r + 1) → ℕ) : ℤ :=
  ∑ S : Finset (PositiveRoot r),
    (-1 : ℤ) ^ S.card *
      signedJointHarmonicWeightDimension n
        (signedRootWeight lam S)

theorem rootFamilyEulerCharacteristic_eq_alternatingJointHarmonicWeightDimension
    {r n : ℕ} (lam : Fin (r + 1) → ℕ) :
    rootFamilyEulerCharacteristic n lam =
      alternatingJointHarmonicWeightDimension n lam := by
  exact rootFamilyCharge_alternating_eq_weylShift lam
    (signedJointHarmonicWeightDimension n)

end

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1600000

open scoped BigOperators
open MetricCodes.Spherical.HigherHarmonicYoung

theorem rootStructureConstant_swap {r : ℕ}
    (α β γ : PositiveRoot r) :
    rootStructureConstant β α γ =
      -rootStructureConstant α β γ := by
  unfold rootStructureConstant
  ring

theorem rootAction_apply_X {r n : ℕ}
    (x : RootVector r) (j : Fin (r + 1)) (k : Fin n) :
    rootAction n x (MvPolynomial.X (variableIndex j k)) =
      ∑ α ∈ x.support,
        x α •
          (if α.val.1 = j then
            MvPolynomial.X (variableIndex α.val.2 k) else 0) := by
  classical
  rw [rootAction, Finsupp.linearCombination_apply, Finsupp.sum]
  simp only [LinearMap.sum_apply, LinearMap.smul_apply,
    positiveRootOperator_apply, polarization_X_euler]

theorem rootAction_X_coefficient {r n : ℕ}
    (x : RootVector r) (α : PositiveRoot r) (k : Fin n) :
    MvPolynomial.coeff
      (Finsupp.single (variableIndex α.val.2 k) 1)
      (rootAction n x
        (MvPolynomial.X (variableIndex α.val.1 k))) = x α := by
  classical
  rw [rootAction_apply_X]
  simp_rw [MvPolynomial.coeff_sum, MvPolynomial.coeff_smul]
  by_cases hα : α ∈ x.support
  · rw [Finset.sum_eq_single α]
    · simp [MvPolynomial.coeff_X]
    · intro β hβ hne
      by_cases hsource : β.val.1 = α.val.1
      · have htarget : β.val.2 ≠ α.val.2 := by
          intro htarget'
          apply hne
          apply Subtype.ext
          apply Prod.ext
          · exact hsource
          · exact htarget'
        have hvar : variableIndex β.val.2 k ≠
            variableIndex α.val.2 k := by
          simpa [variableIndex_eq_iff_harmonicLift] using htarget
        have hsingle :
            Finsupp.single (variableIndex β.val.2 k) 1 ≠
              Finsupp.single (variableIndex α.val.2 k) 1 := by
          intro h
          exact hvar (Finsupp.single_left_injective (by norm_num : (1 : ℕ) ≠ 0) h)
        simp [hsource, MvPolynomial.coeff_X, hsingle]
      · simp [hsource]
    · exact fun h => (h hα).elim
  · have hx : x α = 0 := Finsupp.notMem_support_iff.mp hα
    rw [hx]
    apply Finset.sum_eq_zero
    intro β hβ
    by_cases hsource : β.val.1 = α.val.1
    · have htarget : β.val.2 ≠ α.val.2 := by
        intro htarget'
        have heq : β = α := by
          apply Subtype.ext
          apply Prod.ext
          · exact hsource
          · exact htarget'
        subst β
        exact hα hβ
      have hvar : variableIndex β.val.2 k ≠
          variableIndex α.val.2 k := by
        simpa [variableIndex_eq_iff_harmonicLift] using htarget
      have hsingle :
          Finsupp.single (variableIndex β.val.2 k) 1 ≠
            Finsupp.single (variableIndex α.val.2 k) 1 := by
        intro h
        exact hvar (Finsupp.single_left_injective (by norm_num : (1 : ℕ) ≠ 0) h)
      simp [hsource, MvPolynomial.coeff_X, hsingle]
    · simp [hsource]

theorem rootAction_injective {r n : ℕ}
    (hn : 0 < n) : Function.Injective (rootAction (r := r) n) := by
  intro x y hxy
  ext α
  let k : Fin n := ⟨0, hn⟩
  have hcoord := LinearMap.congr_fun hxy
    (MvPolynomial.X (variableIndex α.val.1 k))
  have hcoeff := congrArg
    (MvPolynomial.coeff
      (Finsupp.single (variableIndex α.val.2 k) 1)) hcoord
  simpa [rootAction_X_coefficient] using hcoeff

def rootVectorBracket {r : ℕ} (x y : RootVector r) : RootVector r :=
  Finsupp.linearCombination ℝ
    (fun α : PositiveRoot r =>
      Finsupp.linearCombination ℝ (rootBracket α) y) x

@[simp] theorem rootVectorBracket_zero_left {r : ℕ} (y : RootVector r) :
    rootVectorBracket 0 y = 0 := by
  simp [rootVectorBracket]

@[simp] theorem rootVectorBracket_zero_right {r : ℕ} (x : RootVector r) :
    rootVectorBracket x 0 = 0 := by
  rw [rootVectorBracket]
  change Finsupp.linearCombination ℝ (fun _ : PositiveRoot r => 0) x = 0
  exact Finsupp.linearCombination_zero_apply ℝ x

@[simp] theorem rootVectorBracket_single_single {r : ℕ}
    (α β : PositiveRoot r) (a b : ℝ) :
    rootVectorBracket (Finsupp.single α a) (Finsupp.single β b) =
      (a * b) • rootBracket α β := by
  simp [rootVectorBracket, smul_smul]

theorem rootVectorBracket_add_left {r : ℕ} (x y z : RootVector r) :
    rootVectorBracket (x + y) z =
      rootVectorBracket x z + rootVectorBracket y z := by
  exact map_add (Finsupp.linearCombination ℝ
    (fun α : PositiveRoot r =>
      Finsupp.linearCombination ℝ (rootBracket α) z)) x y

theorem rootVectorBracket_add_right {r : ℕ} (x y z : RootVector r) :
    rootVectorBracket x (y + z) =
      rootVectorBracket x y + rootVectorBracket x z := by
  classical
  unfold rootVectorBracket
  simp_rw [map_add]
  rw [Finsupp.linearCombination_apply,
    Finsupp.linearCombination_apply,
    Finsupp.linearCombination_apply,
    Finsupp.sum, Finsupp.sum, Finsupp.sum]
  simp_rw [smul_add]
  rw [Finset.sum_add_distrib]

theorem rootAction_rootVectorBracket {r n : ℕ}
    (x y : RootVector r) :
    rootAction n (rootVectorBracket x y) =
      (rootAction n x).comp (rootAction n y) -
        (rootAction n y).comp (rootAction n x) := by
  classical
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x₁ x₂ hx₁ hx₂ =>
      rw [rootVectorBracket_add_left, map_add, hx₁, hx₂, map_add]
      apply LinearMap.ext
      intro p
      simp only [LinearMap.sub_apply, LinearMap.comp_apply,
        LinearMap.add_apply, map_add]
      abel
  | single α a =>
      induction y using Finsupp.induction_linear with
      | zero => simp
      | add y₁ y₂ hy₁ hy₂ =>
          rw [rootVectorBracket_add_right, map_add, hy₁, hy₂, map_add]
          apply LinearMap.ext
          intro p
          simp only [LinearMap.sub_apply, LinearMap.comp_apply,
            LinearMap.add_apply, map_add]
          abel
      | single β b =>
          rw [rootVectorBracket_single_single, map_smul,
            rootAction_rootBracket, rootAction_single,
            rootAction_single]
          apply LinearMap.ext
          intro p
          simp only [LinearMap.smul_apply, LinearMap.sub_apply,
            LinearMap.comp_apply, map_smul, smul_sub, smul_smul]
          module

theorem rootVectorBracket_jacobi {r : ℕ} (x y z : RootVector r) :
    rootVectorBracket x (rootVectorBracket y z) +
      rootVectorBracket y (rootVectorBracket z x) +
      rootVectorBracket z (rootVectorBracket x y) = 0 := by
  apply rootAction_injective (r := r) (n := 1) (by decide)
  simp only [map_add, map_zero, rootAction_rootVectorBracket]
  apply LinearMap.ext
  intro p
  simp only [LinearMap.add_apply, LinearMap.sub_apply,
    LinearMap.comp_apply, map_sub]
  change _ = (0 : PolynomialSpace r 1)
  abel

end

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1600000

open MetricCodes.Spherical.HigherHarmonicYoung

attribute [local instance 100] LieRing.ofAssociativeRing

instance rootVectorLieRing (r : ℕ) : LieRing (RootVector r) where
  bracket := rootVectorBracket
  add_lie := rootVectorBracket_add_left
  lie_add := rootVectorBracket_add_right
  lie_self x := by
    apply rootAction_injective (r := r) (n := 1) (by decide)
    rw [rootAction_rootVectorBracket, map_zero]
    module
  leibniz_lie x y z := by
    apply rootAction_injective (r := r) (n := 1) (by decide)
    simp only [rootAction_rootVectorBracket, map_add]
    apply LinearMap.ext
    intro p
    simp only [LinearMap.sub_apply, LinearMap.comp_apply,
      LinearMap.add_apply, map_sub]
    abel

instance rootVectorLieAlgebra (r : ℕ) : LieAlgebra ℝ (RootVector r) where
  lie_smul t x y := by
    apply rootAction_injective (r := r) (n := 1) (by decide)
    change rootAction 1 (rootVectorBracket x (t • y)) =
      rootAction 1 (t • rootVectorBracket x y)
    rw [rootAction_rootVectorBracket, map_smul, map_smul,
      rootAction_rootVectorBracket]
    apply LinearMap.ext
    intro p
    simp only [LinearMap.sub_apply, LinearMap.comp_apply,
      LinearMap.smul_apply, map_smul, smul_sub]

instance rootVectorPolynomialLieRingModule (r n : ℕ) :
    LieRingModule (RootVector r) (PolynomialSpace r n) where
  bracket x p := rootAction n x p
  add_lie x y p := by
    change rootAction n (x + y) p =
      rootAction n x p + rootAction n y p
    simp
  lie_add x p q := by
    change rootAction n x (p + q) =
      rootAction n x p + rootAction n x q
    simp
  leibniz_lie x y p := by
    change rootAction n x (rootAction n y p) =
      rootAction n (rootVectorBracket x y) p +
        rootAction n y (rootAction n x p)
    rw [rootAction_rootVectorBracket]
    simp

instance rootVectorPolynomialLieModule (r n : ℕ) :
    LieModule ℝ (RootVector r) (PolynomialSpace r n) where
  smul_lie t x p := by
    change rootAction n (t • x) p = t • rootAction n x p
    simp
  lie_smul t x p := by
    change rootAction n x (t • p) = t • rootAction n x p
    simp

end

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1600000

open scoped BigOperators
open MetricCodes.Spherical.HigherHarmonicYoung

def rootBracketBoundaryCoefficient {r k : ℕ}
    (S : RootWedge r (k + 1)) (T : RootWedge r k) : ℝ := by
  classical
  exact ∑ α ∈ S.val, ∑ β ∈ S.val.erase α,
    if α < β then
      ∑ γ : PositiveRoot r,
        if γ ∉ (S.val.erase α).erase β ∧
            T.val = insert γ ((S.val.erase α).erase β) then
          realExteriorRootSign S.val α *
            realExteriorRootSign (S.val.erase α) β *
            realExteriorRootSign T.val γ *
            rootStructureConstant α β γ
        else 0
    else 0

def rootWedgeSingleton {r : ℕ} (α : PositiveRoot r) : RootWedge r 1 :=
  ⟨{α}, by simp⟩

def rootBracketBoundary (r n k : ℕ) :
    RootPolynomialChain r n (k + 1) →ₗ[ℝ]
      RootPolynomialChain r n k :=
  LinearMap.pi fun T =>
    ∑ S : RootWedge r (k + 1),
      rootBracketBoundaryCoefficient S T •
        (LinearMap.proj S :
          RootPolynomialChain r n (k + 1) →ₗ[ℝ]
            PolynomialSpace r n)

@[simp] theorem rootBracketBoundary_apply {r n k : ℕ}
    (f : RootPolynomialChain r n (k + 1)) (T : RootWedge r k) :
    rootBracketBoundary r n k f T =
      ∑ S : RootWedge r (k + 1),
        rootBracketBoundaryCoefficient S T • f S := by
  classical
  simp [rootBracketBoundary]

@[simp] theorem rootBracketBoundaryCoefficient_degree_zero {r : ℕ}
    (S : RootWedge r 1) (T : RootWedge r 0) :
    rootBracketBoundaryCoefficient S T = 0 := by
  classical
  unfold rootBracketBoundaryCoefficient
  apply Finset.sum_eq_zero
  intro α hα
  have herase : S.val.erase α = ∅ := by
    apply Finset.card_eq_zero.mp
    rw [Finset.card_erase_of_mem hα, S.property]
  simp [herase]

def rootChevalleyEilenbergBoundary (r n k : ℕ) :
    RootPolynomialChain r n (k + 1) →ₗ[ℝ]
      RootPolynomialChain r n k :=
  rootActionBoundary r n k + rootBracketBoundary r n k

end

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1200000

open scoped BigOperators
open MetricCodes.Spherical.HigherHarmonicYoung

theorem rootStructureConstant_cases_disjoint {r : ℕ}
    (α β γ : PositiveRoot r)
    (hfirst : α.val.1 = β.val.2 ∧
      γ.val = (β.val.1, α.val.2))
    (hsecond : β.val.1 = α.val.2 ∧
      γ.val = (α.val.1, β.val.2)) : False := by
  have hα := α.property
  have hβ := β.property
  omega

theorem rootStructureConstant_ne_zero_iff {r : ℕ}
    (α β γ : PositiveRoot r) :
    rootStructureConstant α β γ ≠ 0 ↔
      (α.val.1 = β.val.2 ∧ γ.val = (β.val.1, α.val.2)) ∨
        (β.val.1 = α.val.2 ∧ γ.val = (α.val.1, β.val.2)) := by
  classical
  let A : Prop := α.val.1 = β.val.2 ∧
    γ.val = (β.val.1, α.val.2)
  let B : Prop := β.val.1 = α.val.2 ∧
    γ.val = (α.val.1, β.val.2)
  have hdisjoint : ¬ (A ∧ B) := by
    rintro ⟨hA, hB⟩
    exact rootStructureConstant_cases_disjoint α β γ hA hB
  change ((if A then (1 : ℝ) else 0) -
    (if B then (1 : ℝ) else 0) ≠ 0) ↔ A ∨ B
  by_cases hA : A <;> by_cases hB : B
  · exact (hdisjoint ⟨hA, hB⟩).elim
  all_goals simp [hA, hB]

theorem rootCharge_eq_add_of_structureConstant_ne_zero {r : ℕ}
    (α β γ : PositiveRoot r)
    (h : rootStructureConstant α β γ ≠ 0)
    (i : Fin (r + 1)) :
    rootCharge γ i = rootCharge α i + rootCharge β i := by
  rcases (rootStructureConstant_ne_zero_iff α β γ).mp h with
    ⟨hjoin, hγ⟩ | ⟨hjoin, hγ⟩
  · have hγfirst : γ.val.1 = β.val.1 := by
      simpa using
        congrArg (fun z : Fin (r + 1) × Fin (r + 1) => z.1) hγ
    have hγsecond : γ.val.2 = α.val.2 := by
      simpa using
        congrArg (fun z : Fin (r + 1) × Fin (r + 1) => z.2) hγ
    have hα := α.property
    have hβ := β.property
    unfold rootCharge positiveRootFirst positiveRootSecond
    split_ifs <;> omega
  · have hγfirst : γ.val.1 = α.val.1 := by
      simpa using
        congrArg (fun z : Fin (r + 1) × Fin (r + 1) => z.1) hγ
    have hγsecond : γ.val.2 = β.val.2 := by
      simpa using
        congrArg (fun z : Fin (r + 1) × Fin (r + 1) => z.2) hγ
    have hα := α.property
    have hβ := β.property
    unfold rootCharge positiveRootFirst positiveRootSecond
    split_ifs <;> omega

theorem exists_rootBracketWitness_of_coefficient_ne_zero {r k : ℕ}
    (S : RootWedge r (k + 1)) (T : RootWedge r k)
    (h : rootBracketBoundaryCoefficient S T ≠ 0) :
    ∃ (α β γ : PositiveRoot r),
      α ∈ S.val ∧ β ∈ S.val.erase α ∧ α < β ∧
      γ ∉ (S.val.erase α).erase β ∧
      T.val = insert γ ((S.val.erase α).erase β) ∧
      rootStructureConstant α β γ ≠ 0 := by
  classical
  unfold rootBracketBoundaryCoefficient at h
  obtain ⟨α, hα, hαsum⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  obtain ⟨β, hβ, hβsum⟩ := Finset.exists_ne_zero_of_sum_ne_zero hαsum
  by_cases horder : α < β
  · simp only [horder, ↓reduceIte] at hβsum
    obtain ⟨γ, _, hγ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hβsum
    by_cases htarget : γ ∉ (S.val.erase α).erase β ∧
        T.val = insert γ ((S.val.erase α).erase β)
    · simp only [if_pos htarget] at hγ
      have hconstant : rootStructureConstant α β γ ≠ 0 := by
        intro hzero
        simp [hzero] at hγ
      exact ⟨α, β, γ, hα, hβ, horder,
        htarget.1, htarget.2, hconstant⟩
    · exact (hγ (by rw [if_neg htarget])).elim
  · simp [horder] at hβsum

theorem signedRootWeight_eq_of_bracketWitness {r : ℕ}
    (lam : Fin (r + 1) → ℕ)
    (S T : Finset (PositiveRoot r))
    (α β γ : PositiveRoot r)
    (hα : α ∈ S) (hβ : β ∈ S.erase α)
    (hγ : γ ∉ (S.erase α).erase β)
    (hT : T = insert γ ((S.erase α).erase β))
    (hconstant : rootStructureConstant α β γ ≠ 0)
    (i : Fin (r + 1)) :
    signedRootWeight lam S i = signedRootWeight lam T i := by
  have hfirst := signedRootWeight_erase lam S α hα i
  have hsecond := signedRootWeight_erase lam (S.erase α) β hβ i
  have htarget :=
    signedRootWeight_insert lam ((S.erase α).erase β) γ hγ i
  rw [← hT] at htarget
  have hcharge :=
    rootCharge_eq_add_of_structureConstant_ne_zero α β γ hconstant i
  omega

theorem signedRootWeight_eq_of_bracketBoundaryCoefficient_ne_zero
    {r k : ℕ} (lam : Fin (r + 1) → ℕ)
    (S : RootWedge r (k + 1)) (T : RootWedge r k)
    (h : rootBracketBoundaryCoefficient S T ≠ 0)
    (i : Fin (r + 1)) :
    signedRootWeight lam S.val i = signedRootWeight lam T.val i := by
  obtain ⟨α, β, γ, hα, hβ, _, hγ, htarget, hconstant⟩ :=
    exists_rootBracketWitness_of_coefficient_ne_zero S T h
  exact signedRootWeight_eq_of_bracketWitness lam S.val T.val
    α β γ hα hβ hγ htarget hconstant i

theorem rootWedgeWeight_eq_of_bracketBoundaryCoefficient_ne_zero
    {r k : ℕ} (lam : Fin (r + 1) → ℕ)
    (S : AdmissibleRootWedge lam (k + 1))
    (T : AdmissibleRootWedge lam k)
    (h : rootBracketBoundaryCoefficient S.val T.val ≠ 0) :
    rootWedgeWeight lam S = rootWedgeWeight lam T := by
  funext i
  exact_mod_cast
    (show (rootWedgeWeight lam S i : ℤ) =
      (rootWedgeWeight lam T i : ℤ) by
      rw [rootWedgeWeight_cast, rootWedgeWeight_cast]
      exact signedRootWeight_eq_of_bracketBoundaryCoefficient_ne_zero
        lam S.val T.val h i)

def weightedRootBracketEdge {r k : ℕ}
    (n : ℕ) (lam : Fin (r + 1) → ℕ)
    (S : AdmissibleRootWedge lam (k + 1))
    (T : AdmissibleRootWedge lam k)
    (h : rootBracketBoundaryCoefficient S.val T.val ≠ 0) :
    JointHarmonicWeightSpace n (rootWedgeWeight lam S) →ₗ[ℝ]
      JointHarmonicWeightSpace n (rootWedgeWeight lam T) :=
  (jointHarmonicWeightCast n (rootWedgeWeight lam S)
    (rootWedgeWeight lam T)
    (rootWedgeWeight_eq_of_bracketBoundaryCoefficient_ne_zero
      lam S T h)).toLinearMap

@[simp] theorem weightedRootBracketEdge_coe {r n k : ℕ}
    (lam : Fin (r + 1) → ℕ)
    (S : AdmissibleRootWedge lam (k + 1))
    (T : AdmissibleRootWedge lam k)
    (h : rootBracketBoundaryCoefficient S.val T.val ≠ 0)
    (p : JointHarmonicWeightSpace n (rootWedgeWeight lam S)) :
    (((weightedRootBracketEdge n lam S T h p).val :
      youngMultihomogeneousSubmodule n (rootWedgeWeight lam T)) :
      PolynomialSpace r n) =
      (p.val : PolynomialSpace r n) :=
  jointHarmonicWeightCast_coe
    (rootWedgeWeight lam S) (rootWedgeWeight lam T)
    (rootWedgeWeight_eq_of_bracketBoundaryCoefficient_ne_zero
      lam S T h) p

def weightedRootBracketBoundary {r : ℕ}
    (n : ℕ) (lam : Fin (r + 1) → ℕ) (k : ℕ) :
    RootJointHarmonicChain n lam (k + 1) →ₗ[ℝ]
      RootJointHarmonicChain n lam k := by
  classical
  refine
    { toFun := fun f T =>
        ∑ S : AdmissibleRootWedge lam (k + 1),
          if h : rootBracketBoundaryCoefficient S.val T.val = 0 then 0
          else rootBracketBoundaryCoefficient S.val T.val •
            weightedRootBracketEdge n lam S T h (f S)
      map_add' := ?_
      map_smul' := ?_ }
  · intro f g
    funext T
    simp only [Pi.add_apply]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro S _
    split_ifs with h
    · simp
    · simp [map_add, smul_add]
  · intro c f
    funext T
    simp only [Pi.smul_apply, RingHom.id_apply]
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro S _
    split_ifs with h
    · simp
    · simp [map_smul, smul_smul, mul_comm]

@[simp] theorem weightedRootBracketBoundary_apply {r n k : ℕ}
    (lam : Fin (r + 1) → ℕ)
    (f : RootJointHarmonicChain n lam (k + 1))
    (T : AdmissibleRootWedge lam k) :
    weightedRootBracketBoundary n lam k f T =
      ∑ S : AdmissibleRootWedge lam (k + 1),
        if h : rootBracketBoundaryCoefficient S.val T.val = 0 then 0
        else rootBracketBoundaryCoefficient S.val T.val •
          weightedRootBracketEdge n lam S T h (f S) := by
  classical
  rfl

end

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1800000

open scoped BigOperators
open MetricCodes.Spherical.HigherHarmonicYoung

def weightedChevalleyEilenbergDifferential {r : ℕ}
    (n : ℕ) (lam : Fin (r + 1) → ℕ) (k : ℕ) :
    RootJointHarmonicChain n lam (k + 1) →ₗ[ℝ]
      RootJointHarmonicChain n lam k :=
  weightedExteriorActionDifferential n lam k +
    weightedRootBracketBoundary n lam k

end

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false

open scoped BigOperators
open MetricCodes.Spherical.HigherHarmonicYoung

instance rootJointHarmonicChain_finiteDimensional {r n k : ℕ}
    (lam : Fin (r + 1) → ℕ) :
    FiniteDimensional ℝ (RootJointHarmonicChain n lam k) := by
  classical
  letI : ∀ S : AdmissibleRootWedge lam k,
      FiniteDimensional ℝ
        (JointHarmonicWeightSpace n (rootWedgeWeight lam S)) :=
    fun S => jointHarmonicWeightSpace_finiteDimensional n
      (rootWedgeWeight lam S)
  exact Module.Finite.pi

theorem admissibleRootWedge_above_card_isEmpty {r k : ℕ}
    (lam : Fin (r + 1) → ℕ)
    (hk : Fintype.card (PositiveRoot r) < k) :
    IsEmpty (AdmissibleRootWedge lam k) := by
  constructor
  intro S
  have hle : S.val.val.card ≤ Fintype.card (PositiveRoot r) := by
    simpa using
      (Finset.card_le_card (Finset.subset_univ S.val.val))
  have hcard : S.val.val.card = k := S.val.property
  omega

theorem admissibleRootWedge_one_exists_active {r : ℕ}
    (lam : Fin (r + 1) → ℕ)
    (S : AdmissibleRootWedge lam 1) :
    ∃ α : PositiveRoot r,
      S.val.val = {α} ∧ 0 < lam (positiveRootSecond α) := by
  obtain ⟨α, hα⟩ := Finset.card_eq_one.mp S.val.property
  refine ⟨α, hα, ?_⟩
  have hnonneg := S.property (positiveRootSecond α)
  rw [signedRootWeight, hα, rootFamilyCharge_singleton,
    rootCharge_second] at hnonneg
  omega

theorem rootJointHarmonicChainDifferential_top_eq_zero
    {r n : ℕ} (lam : Fin (r + 1) → ℕ)
    (d : ∀ k,
      RootJointHarmonicChain n lam (k + 1) →ₗ[ℝ]
        RootJointHarmonicChain n lam k) :
    d (Fintype.card (PositiveRoot r)) = 0 := by
  apply LinearMap.ext
  intro p
  have hp : p = 0 := by
    funext S
    exact False.elim
      ((admissibleRootWedge_above_card_isEmpty lam
        (by omega)).false S)
  simp [hp]

@[simp] theorem weightedRootBracketBoundary_degree_zero
    {r n : ℕ} (lam : Fin (r + 1) → ℕ) :
    weightedRootBracketBoundary n lam 0 = 0 := by
  apply LinearMap.ext
  intro p
  funext T
  change weightedRootBracketBoundary n lam 0 p T = 0
  rw [weightedRootBracketBoundary_apply]
  apply Finset.sum_eq_zero
  intro S _
  have hzero : rootBracketBoundaryCoefficient S.val T.val = 0 :=
    rootBracketBoundaryCoefficient_degree_zero S.val T.val
  simp [hzero]

@[simp] theorem weightedChevalleyEilenbergDifferential_degree_zero
    {r n : ℕ} (lam : Fin (r + 1) → ℕ) :
    weightedChevalleyEilenbergDifferential n lam 0 =
      weightedExteriorActionDifferential n lam 0 := by
  unfold weightedChevalleyEilenbergDifferential
  rw [weightedRootBracketBoundary_degree_zero]
  exact add_zero _

theorem finrank_harmonicYoung_eq_rootExteriorEulerCharacteristic_of_rootExact
    {r n : ℕ} (lam : Fin (r + 1) → ℕ)
    (d : ∀ k,
      RootJointHarmonicChain n lam (k + 1) →ₗ[ℝ]
        RootJointHarmonicChain n lam k)
    (hexact : ∀ k, k < Fintype.card (PositiveRoot r) →
      LinearMap.range (d (k + 1)) = LinearMap.ker (d k))
    (hzero :
      Module.finrank ℝ
          (LinearMap.ker (rootDegreeZeroPositiveCochain n lam)) +
        Module.finrank ℝ (LinearMap.range (d 0)) =
          Module.finrank ℝ (RootJointHarmonicChain n lam 0)) :
    (Module.finrank ℝ (HarmonicYoungSpace (n := n) lam) : ℤ) =
      rootExteriorEulerCharacteristic n lam := by
  classical
  letI : ∀ k : ℕ,
      FiniteDimensional ℝ (RootJointHarmonicChain n lam k) :=
    fun k => rootJointHarmonicChain_finiteDimensional lam
  have htop :
      Module.finrank ℝ
        (LinearMap.range (d (Fintype.card (PositiveRoot r)))) = 0 := by
    have hrange :
        LinearMap.range (d (Fintype.card (PositiveRoot r))) = ⊥ := by
      rw [rootJointHarmonicChainDifferential_top_eq_zero lam d]
      exact LinearMap.range_zero
    rw [hrange, finrank_bot]
  have h := finiteChain_eulerCharacteristic_eq_degreeZero_sub_boundary_add_top
    (fun k => RootJointHarmonicChain n lam k)
    d (Fintype.card (PositiveRoot r)) hexact
  rw [htop, Nat.cast_zero, mul_zero, add_zero] at h
  change rootExteriorEulerCharacteristic n lam =
    (Module.finrank ℝ (RootJointHarmonicChain n lam 0) : ℤ) -
      (Module.finrank ℝ (LinearMap.range (d 0)) : ℤ) at h
  have hzero' :
      (Module.finrank ℝ
          (LinearMap.ker (rootDegreeZeroPositiveCochain n lam)) : ℤ) +
        (Module.finrank ℝ (LinearMap.range (d 0)) : ℤ) =
          (Module.finrank ℝ (RootJointHarmonicChain n lam 0) : ℤ) := by
    exact_mod_cast hzero
  have hker := finrank_rootDegreeZeroPositiveCochain_kernel
    (n := n) lam
  omega

end

end UniversalBGGRootComplex

end HigherHarmonicYoung

noncomputable section

set_option autoImplicit false

open scoped BigOperators

namespace HigherYoungRootFamilyEulerGrouping

theorem sum_card_grade_eq_signed_subtype_sum
    {α : Type*} [Fintype α] [DecidableEq α]
    (P : Finset α → Prop) [DecidablePred P]
    (F : Finset α → ℤ) :
    (∑ k ∈ Finset.range (Fintype.card α + 1),
      (-1 : ℤ) ^ k *
        ∑ S : {S : Finset α // S.card = k ∧ P S}, F S.val) =
      ∑ S : Finset α,
        (-1 : ℤ) ^ S.card * if P S then F S else 0 := by
  classical
  have hsubtype (k : ℕ) :
      (∑ S : {S : Finset α // S.card = k ∧ P S}, F S.val) =
        ∑ S : Finset α, if S.card = k ∧ P S then F S else 0 := by
    calc
      (∑ S : {S : Finset α // S.card = k ∧ P S}, F S.val) =
          ∑ S ∈ Finset.univ.filter (fun S : Finset α => S.card = k ∧ P S),
            F S :=
        (Finset.sum_subtype
          (Finset.univ.filter (fun S : Finset α => S.card = k ∧ P S))
          (by simp) F).symm
      _ = _ := Finset.sum_filter _ _
  simp_rw [hsubtype, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro S _
  by_cases hP : P S
  · simp [hP, Finset.mem_range, Finset.card_le_univ]
  · simp [hP]

end HigherYoungRootFamilyEulerGrouping

end

namespace HigherHarmonicYoung

namespace UniversalBGGRootComplex

noncomputable section

set_option autoImplicit false

open scoped BigOperators
open MetricCodes.Spherical.HigherYoungRootFamilyEulerGrouping

theorem rootExteriorEulerCharacteristic_eq_rootFamilyEulerCharacteristic
    {r n : ℕ} (lam : Fin (r + 1) → ℕ) :
    rootExteriorEulerCharacteristic n lam =
      rootFamilyEulerCharacteristic n lam := by
  classical
  let P : Finset (PositiveRoot r) → Prop :=
    fun S => ∀ i, 0 ≤ signedRootWeight lam S i
  let F : Finset (PositiveRoot r) → ℤ :=
    fun S => signedJointHarmonicWeightDimension n (signedRootWeight lam S)
  let e (k : ℕ) : AdmissibleRootWedge lam k ≃
      {S : Finset (PositiveRoot r) // S.card = k ∧ P S} :=
    { toFun := fun S => ⟨S.val.val, S.val.property, S.property⟩
      invFun := fun S => ⟨⟨S.val, S.property.1⟩, S.property.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hgrade (k : ℕ) :
      (Module.finrank ℝ (RootJointHarmonicChain n lam k) : ℤ) =
        ∑ S : {S : Finset (PositiveRoot r) // S.card = k ∧ P S}, F S.val := by
    rw [finrank_rootJointHarmonicChain]
    push_cast
    calc
      (∑ S : AdmissibleRootWedge lam k,
        (Module.finrank ℝ
          (JointHarmonicWeightSpace n (rootWedgeWeight lam S)) : ℤ)) =
        ∑ S : AdmissibleRootWedge lam k,
          signedJointHarmonicWeightDimension n
            (signedRootWeight lam S.val.val) := by
          apply Finset.sum_congr rfl
          intro S _
          exact (signedJointHarmonicWeightDimension_signedRootWeight lam S).symm
      _ = _ := (e k).sum_comp (fun S => F S.val)
  unfold rootExteriorEulerCharacteristic rootFamilyEulerCharacteristic
  simp_rw [hgrade]
  rw [sum_card_grade_eq_signed_subtype_sum P F]
  apply Finset.sum_congr rfl
  intro S _
  by_cases hP : P S
  · simp [hP, F]
  · simp [hP, F, signedJointHarmonicWeightDimension, P]

end

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 400000

open scoped BigOperators
open MetricCodes.Spherical.HigherHarmonicYoung

def weightedExteriorRootEdgeAdjoint {r k : ℕ}
    (n : ℕ) (lam : Fin (r + 1) → ℕ)
    (T : AdmissibleRootWedge lam k)
    (α : PositiveRoot r) (hα : α ∉ T.val.val)
    (hadm : ∀ i, 0 ≤ signedRootWeight lam (insert α T.val.val) i) :
    JointHarmonicWeightSpace n (rootWedgeWeight lam T) →ₗ[ℝ]
      JointHarmonicWeightSpace n
        (rootWedgeWeight lam (rootAdmissibleInsert lam T α hα hadm)) :=
  (weightedPositiveRootOperatorStar n
    (rootWedgeWeight lam (rootAdmissibleInsert lam T α hα hadm)) α
    (rootAdmissibleInsert_first_pos lam T α hα hadm)).comp
      (jointHarmonicWeightCast n (rootWedgeWeight lam T)
        (lowerRootWeight
          (rootWedgeWeight lam (rootAdmissibleInsert lam T α hα hadm)) α)
        (rootAdmissibleInsert_lowerRootWeight
          lam T α hα hadm).symm).toLinearMap

@[simp] theorem weightedExteriorRootEdgeAdjoint_coe {r n k : ℕ}
    (lam : Fin (r + 1) → ℕ)
    (T : AdmissibleRootWedge lam k)
    (α : PositiveRoot r) (hα : α ∉ T.val.val)
    (hadm : ∀ i, 0 ≤ signedRootWeight lam (insert α T.val.val) i)
    (q : JointHarmonicWeightSpace n (rootWedgeWeight lam T)) :
    (((weightedExteriorRootEdgeAdjoint n lam T α hα hadm q).val :
      youngMultihomogeneousSubmodule n
        (rootWedgeWeight lam (rootAdmissibleInsert lam T α hα hadm))) :
      PolynomialSpace r n) =
        polarization r n (positiveRootFirst α) (positiveRootSecond α)
          (q.val : PolynomialSpace r n) := by
  change
    (((weightedPositiveRootOperatorStar n
      (rootWedgeWeight lam (rootAdmissibleInsert lam T α hα hadm)) α
      (rootAdmissibleInsert_first_pos lam T α hα hadm)
      (jointHarmonicWeightCast n (rootWedgeWeight lam T)
        (lowerRootWeight
          (rootWedgeWeight lam
            (rootAdmissibleInsert lam T α hα hadm)) α)
        (rootAdmissibleInsert_lowerRootWeight
          lam T α hα hadm).symm q)).val :
      youngMultihomogeneousSubmodule n
        (rootWedgeWeight lam (rootAdmissibleInsert lam T α hα hadm))) :
      PolynomialSpace r n) = _
  rw [weightedPositiveRootOperatorStar_coe,
    jointHarmonicWeightCast_coe]

@[simp] theorem weightedExteriorRootEdge_coe {r n k : ℕ}
    (lam : Fin (r + 1) → ℕ)
    (T : AdmissibleRootWedge lam k)
    (α : PositiveRoot r) (hα : α ∉ T.val.val)
    (hadm : ∀ i, 0 ≤ signedRootWeight lam (insert α T.val.val) i)
    (p : JointHarmonicWeightSpace n
      (rootWedgeWeight lam (rootAdmissibleInsert lam T α hα hadm))) :
    (((weightedExteriorRootEdge n lam T α hα hadm p).val :
      youngMultihomogeneousSubmodule n (rootWedgeWeight lam T)) :
      PolynomialSpace r n) =
        polarization r n (positiveRootSecond α) (positiveRootFirst α)
          (p.val : PolynomialSpace r n) := by
  change
    (((jointHarmonicWeightCast n
      (lowerRootWeight
        (rootWedgeWeight lam (rootAdmissibleInsert lam T α hα hadm)) α)
      (rootWedgeWeight lam T)
      (rootAdmissibleInsert_lowerRootWeight lam T α hα hadm)
      (weightedPositiveRootOperator n
        (rootWedgeWeight lam (rootAdmissibleInsert lam T α hα hadm)) α
        (rootAdmissibleInsert_first_pos lam T α hα hadm) p)).val :
      youngMultihomogeneousSubmodule n (rootWedgeWeight lam T)) :
      PolynomialSpace r n) = _
  rw [jointHarmonicWeightCast_coe]
  rfl

theorem weightedExteriorRootEdge_fischer_adjoint {r n k : ℕ}
    (lam : Fin (r + 1) → ℕ)
    (T : AdmissibleRootWedge lam k)
    (α : PositiveRoot r) (hα : α ∉ T.val.val)
    (hadm : ∀ i, 0 ≤ signedRootWeight lam (insert α T.val.val) i)
    (p : JointHarmonicWeightSpace n
      (rootWedgeWeight lam (rootAdmissibleInsert lam T α hα hadm)))
    (q : JointHarmonicWeightSpace n (rootWedgeWeight lam T)) :
    (jointHarmonicWeightFischerCore n (rootWedgeWeight lam T)).inner
        (weightedExteriorRootEdge n lam T α hα hadm p) q =
      (jointHarmonicWeightFischerCore n
        (rootWedgeWeight lam
          (rootAdmissibleInsert lam T α hα hadm))).inner
        p (weightedExteriorRootEdgeAdjoint n lam T α hα hadm q) := by
  rw [jointHarmonicWeightFischerCore_inner,
    jointHarmonicWeightFischerCore_inner,
    weightedExteriorRootEdge_coe,
    weightedExteriorRootEdgeAdjoint_coe]
  exact polynomialInner_polarization_harmonicLift
    (positiveRootSecond α) (positiveRootFirst α)
    (p.val : PolynomialSpace r n)
    (q.val : PolynomialSpace r n)

def weightedExteriorRootEdgeAdjointAt {r k : ℕ}
    (n : ℕ) (lam : Fin (r + 1) → ℕ)
    (T : AdmissibleRootWedge lam k)
    (α : PositiveRoot r) (hα : α ∉ T.val.val)
    (hadm : ∀ i, 0 ≤ signedRootWeight lam (insert α T.val.val) i)
    (S : AdmissibleRootWedge lam (k + 1))
    (hS : rootAdmissibleInsert lam T α hα hadm = S) :
    JointHarmonicWeightSpace n (rootWedgeWeight lam T) →ₗ[ℝ]
      JointHarmonicWeightSpace n (rootWedgeWeight lam S) :=
  (jointHarmonicWeightCast n
    (rootWedgeWeight lam (rootAdmissibleInsert lam T α hα hadm))
    (rootWedgeWeight lam S)
    (congrArg (rootWedgeWeight lam) hS)).toLinearMap.comp
      (weightedExteriorRootEdgeAdjoint n lam T α hα hadm)

def weightedExteriorActionCoboundary {r : ℕ}
    (n : ℕ) (lam : Fin (r + 1) → ℕ) (k : ℕ) :
    RootJointHarmonicChain n lam k →ₗ[ℝ]
      RootJointHarmonicChain n lam (k + 1) := by
  classical
  refine
    { toFun := fun f S =>
        ∑ T : AdmissibleRootWedge lam k,
          ∑ α : PositiveRoot r,
            if hα : α ∈ T.val.val then 0
            else if hadm : ∀ i, 0 ≤ signedRootWeight lam
                (insert α T.val.val) i then
              if hS : rootAdmissibleInsert lam T α hα hadm = S then
                realExteriorRootSign (insert α T.val.val) α •
                  weightedExteriorRootEdgeAdjointAt n lam T α hα hadm
                    S hS (f T)
              else 0
            else 0
      map_add' := ?_
      map_smul' := ?_ }
  · intro f g
    funext S
    simp only [Pi.add_apply]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro T _
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro α _
    split_ifs with hα hadm hS
    · simp
    · simp [map_add, smul_add]
    · simp
    · simp
  · intro c f
    funext S
    simp only [Pi.smul_apply, RingHom.id_apply]
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro T _
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro α _
    split_ifs with hα hadm hS
    · simp
    · simp [map_smul, smul_smul, mul_comm]
    · simp
    · simp

@[simp] theorem weightedExteriorActionCoboundary_apply {r n k : ℕ}
    (lam : Fin (r + 1) → ℕ)
    (q : RootJointHarmonicChain n lam k)
    (S : AdmissibleRootWedge lam (k + 1)) :
    weightedExteriorActionCoboundary n lam k q S =
      ∑ T : AdmissibleRootWedge lam k,
        ∑ α : PositiveRoot r,
          if hα : α ∈ T.val.val then 0
          else if hadm : ∀ i, 0 ≤ signedRootWeight lam
              (insert α T.val.val) i then
            if hS : rootAdmissibleInsert lam T α hα hadm = S then
              realExteriorRootSign (insert α T.val.val) α •
                weightedExteriorRootEdgeAdjointAt n lam T α hα hadm
                  S hS (q T)
            else 0
          else 0 := rfl

end

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 400000

open scoped BigOperators
open MetricCodes.Spherical.HigherHarmonicYoung

def rootAdmissibleErase {r k : ℕ}
    (lam : Fin (r + 1) → ℕ)
    (S : AdmissibleRootWedge lam (k + 1))
    (α : PositiveRoot r) (hα : α ∈ S.val.val)
    (hadm : ∀ i, 0 ≤ signedRootWeight lam (S.val.val.erase α) i) :
    AdmissibleRootWedge lam k := by
  refine ⟨⟨S.val.val.erase α, ?_⟩, hadm⟩
  have hcard := S.val.property
  rw [Finset.card_erase_of_mem hα]
  omega

@[simp] theorem rootAdmissibleErase_val {r k : ℕ}
    (lam : Fin (r + 1) → ℕ)
    (S : AdmissibleRootWedge lam (k + 1))
    (α : PositiveRoot r) (hα : α ∈ S.val.val)
    (hadm : ∀ i, 0 ≤ signedRootWeight lam (S.val.val.erase α) i) :
    (rootAdmissibleErase lam S α hα hadm).val.val =
      S.val.val.erase α := rfl

theorem rootAdmissibleInsert_mem_of_eq {r k : ℕ}
    (lam : Fin (r + 1) → ℕ)
    (T : AdmissibleRootWedge lam k)
    (α : PositiveRoot r) (hα : α ∉ T.val.val)
    (hadm : ∀ i, 0 ≤ signedRootWeight lam (insert α T.val.val) i)
    (S : AdmissibleRootWedge lam (k + 1))
    (hS : rootAdmissibleInsert lam T α hα hadm = S) :
    α ∈ S.val.val := by
  have hset : insert α T.val.val = S.val.val :=
    congrArg (fun U : AdmissibleRootWedge lam (k + 1) => U.val.val) hS
  rw [← hset]
  exact Finset.mem_insert_self α T.val.val

theorem rootAdmissibleInsert_erase_nonneg_of_eq {r k : ℕ}
    (lam : Fin (r + 1) → ℕ)
    (T : AdmissibleRootWedge lam k)
    (α : PositiveRoot r) (hα : α ∉ T.val.val)
    (hadm : ∀ i, 0 ≤ signedRootWeight lam (insert α T.val.val) i)
    (S : AdmissibleRootWedge lam (k + 1))
    (hS : rootAdmissibleInsert lam T α hα hadm = S) :
    ∀ i, 0 ≤ signedRootWeight lam (S.val.val.erase α) i := by
  have hset : insert α T.val.val = S.val.val :=
    congrArg (fun U : AdmissibleRootWedge lam (k + 1) => U.val.val) hS
  have herase : S.val.val.erase α = T.val.val := by
    rw [← hset, Finset.erase_insert hα]
  simpa [herase] using T.property

theorem rootAdmissibleInsert_eq_iff_erase {r k : ℕ}
    (lam : Fin (r + 1) → ℕ)
    (T : AdmissibleRootWedge lam k)
    (α : PositiveRoot r) (hα : α ∉ T.val.val)
    (hadm : ∀ i, 0 ≤ signedRootWeight lam (insert α T.val.val) i)
    (S : AdmissibleRootWedge lam (k + 1))
    (hαS : α ∈ S.val.val)
    (herase : ∀ i, 0 ≤ signedRootWeight lam (S.val.val.erase α) i) :
    rootAdmissibleInsert lam T α hα hadm = S ↔
      T = rootAdmissibleErase lam S α hαS herase := by
  constructor
  · intro hS
    have hset : insert α T.val.val = S.val.val :=
      congrArg (fun U : AdmissibleRootWedge lam (k + 1) => U.val.val) hS
    apply Subtype.ext
    apply Subtype.ext
    change T.val.val = S.val.val.erase α
    rw [← hset, Finset.erase_insert hα]
  · intro hT
    apply Subtype.ext
    apply Subtype.ext
    change insert α T.val.val = S.val.val
    rw [hT, rootAdmissibleErase_val, Finset.insert_erase hαS]

@[simp] theorem weightedExteriorRootEdgeAdjointAt_coe {r n k : ℕ}
    (lam : Fin (r + 1) → ℕ)
    (T : AdmissibleRootWedge lam k)
    (α : PositiveRoot r) (hα : α ∉ T.val.val)
    (hadm : ∀ i, 0 ≤ signedRootWeight lam (insert α T.val.val) i)
    (S : AdmissibleRootWedge lam (k + 1))
    (hS : rootAdmissibleInsert lam T α hα hadm = S)
    (q : JointHarmonicWeightSpace n (rootWedgeWeight lam T)) :
    (((weightedExteriorRootEdgeAdjointAt n lam T α hα hadm S hS q).val :
      youngMultihomogeneousSubmodule n (rootWedgeWeight lam S)) :
      PolynomialSpace r n) =
        polarization r n (positiveRootFirst α) (positiveRootSecond α)
          (q.val : PolynomialSpace r n) := by
  unfold weightedExteriorRootEdgeAdjointAt
  rw [LinearMap.comp_apply, LinearEquiv.coe_coe,
    jointHarmonicWeightCast_coe, weightedExteriorRootEdgeAdjoint_coe]

def weightedExteriorRootEdgeAdjointErase {r k : ℕ}
    (n : ℕ) (lam : Fin (r + 1) → ℕ)
    (S : AdmissibleRootWedge lam (k + 1))
    (α : PositiveRoot r) (hα : α ∈ S.val.val)
    (hadm : ∀ i, 0 ≤ signedRootWeight lam (S.val.val.erase α) i) :
    JointHarmonicWeightSpace n
        (rootWedgeWeight lam (rootAdmissibleErase lam S α hα hadm)) →ₗ[ℝ]
      JointHarmonicWeightSpace n (rootWedgeWeight lam S) := by
  let T := rootAdmissibleErase lam S α hα hadm
  have hnot : α ∉ T.val.val := by
    change α ∉ S.val.val.erase α
    simp
  have hins : ∀ i, 0 ≤ signedRootWeight lam (insert α T.val.val) i := by
    simpa [T, Finset.insert_erase hα] using S.property
  have heq : rootAdmissibleInsert lam T α hnot hins = S := by
    apply Subtype.ext
    apply Subtype.ext
    change insert α (S.val.val.erase α) = S.val.val
    exact Finset.insert_erase hα
  exact weightedExteriorRootEdgeAdjointAt n lam T α hnot hins S heq

@[simp] theorem weightedExteriorRootEdgeAdjointErase_coe {r n k : ℕ}
    (lam : Fin (r + 1) → ℕ)
    (S : AdmissibleRootWedge lam (k + 1))
    (α : PositiveRoot r) (hα : α ∈ S.val.val)
    (hadm : ∀ i, 0 ≤ signedRootWeight lam (S.val.val.erase α) i)
    (q : JointHarmonicWeightSpace n
      (rootWedgeWeight lam (rootAdmissibleErase lam S α hα hadm))) :
    (((weightedExteriorRootEdgeAdjointErase n lam S α hα hadm q).val :
      youngMultihomogeneousSubmodule n (rootWedgeWeight lam S)) :
      PolynomialSpace r n) =
        polarization r n (positiveRootFirst α) (positiveRootSecond α)
          (q.val : PolynomialSpace r n) := by
  unfold weightedExteriorRootEdgeAdjointErase
  exact weightedExteriorRootEdgeAdjointAt_coe lam _ _ _ _ _ _ q

theorem weightedExteriorActionCoboundary_apply_erase {r n k : ℕ}
    (lam : Fin (r + 1) → ℕ)
    (q : RootJointHarmonicChain n lam k)
    (S : AdmissibleRootWedge lam (k + 1)) :
    weightedExteriorActionCoboundary n lam k q S =
      ∑ α : PositiveRoot r,
        if hα : α ∈ S.val.val then
          if hadm : ∀ i, 0 ≤ signedRootWeight lam (S.val.val.erase α) i then
            realExteriorRootSign S.val.val α •
              weightedExteriorRootEdgeAdjointErase n lam S α hα hadm
                (q (rootAdmissibleErase lam S α hα hadm))
          else 0
        else 0 := by
  classical
  rw [weightedExteriorActionCoboundary_apply, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro α _
  by_cases hαS : α ∈ S.val.val
  · simp only [dif_pos hαS]
    by_cases herase : ∀ i, 0 ≤ signedRootWeight lam (S.val.val.erase α) i
    · simp only [dif_pos herase]
      let T₀ : AdmissibleRootWedge lam k :=
        rootAdmissibleErase lam S α hαS herase
      rw [Finset.sum_eq_single T₀]
      · have hnot : α ∉ T₀.val.val := by
          change α ∉ S.val.val.erase α
          simp
        have hins : ∀ i, 0 ≤ signedRootWeight lam
            (insert α T₀.val.val) i := by
          simpa [T₀, Finset.insert_erase hαS] using S.property
        have heq : rootAdmissibleInsert lam T₀ α hnot hins = S :=
          (rootAdmissibleInsert_eq_iff_erase lam T₀ α hnot hins S
            hαS herase).2 rfl
        simp only [dif_neg hnot, dif_pos hins, dif_pos heq]
        have hsign : realExteriorRootSign (insert α T₀.val.val) α =
            realExteriorRootSign S.val.val α := by
          congr 1
          change insert α (S.val.val.erase α) = S.val.val
          exact Finset.insert_erase hαS
        rw [hsign]
        congr 1
      · intro T _ hT
        split_ifs with hmem hadm hins
        · rfl
        · exact False.elim
            (hT ((rootAdmissibleInsert_eq_iff_erase lam T α hmem hadm S
              hαS herase).1 hins))
        · rfl
        · rfl
      · simp
    · simp only [dif_neg herase]
      apply Finset.sum_eq_zero
      intro T _
      split_ifs with hmem hadm hins
      · rfl
      · exact False.elim
          (herase (rootAdmissibleInsert_erase_nonneg_of_eq lam T α
            hmem hadm S hins))
      · rfl
      · rfl
  · simp only [dif_neg hαS]
    apply Finset.sum_eq_zero
    intro T _
    split_ifs with hmem hadm hins
    · rfl
    · exact False.elim
        (hαS (rootAdmissibleInsert_mem_of_eq lam T α hmem hadm S hins))
    · rfl
    · rfl

end

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 400000

open scoped BigOperators
open MetricCodes.Spherical.HigherHarmonicYoung

private theorem actionFischerCore_inner_comm_metriccodes2_209634ef
    {V : Type*} [AddCommGroup V] [Module ℝ V]
    (c : InnerProductSpace.Core ℝ V) (p q : V) :
    c.inner p q = c.inner q p := by
  simpa using c.conj_inner_symm q p

private theorem actionFischerCore_zero_left_metriccodes2_209634ef
    {V : Type*} [AddCommGroup V] [Module ℝ V]
    (c : InnerProductSpace.Core ℝ V) (p : V) :
    c.inner 0 p = 0 := by
  have h := c.add_left (0 : V) 0 p
  simp only [zero_add] at h
  linarith

private theorem actionFischerCore_zero_right_metriccodes2_209634ef
    {V : Type*} [AddCommGroup V] [Module ℝ V]
    (c : InnerProductSpace.Core ℝ V) (p : V) :
    c.inner p 0 = 0 := by
  rw [actionFischerCore_inner_comm_metriccodes2_209634ef, actionFischerCore_zero_left_metriccodes2_209634ef]

private theorem actionFischerCore_sum_left_metriccodes2_209634ef
    {ι V : Type*} [Fintype ι]
    [AddCommGroup V] [Module ℝ V]
    (c : InnerProductSpace.Core ℝ V)
    (p : ι → V) (q : V) :
    c.inner (∑ i, p i) q = ∑ i, c.inner (p i) q := by
  classical
  have h (s : Finset ι) :
      c.inner (∑ i ∈ s, p i) q = ∑ i ∈ s, c.inner (p i) q := by
    induction s using Finset.induction_on with
    | empty => simp [actionFischerCore_zero_left_metriccodes2_209634ef]
    | @insert i s hi ih =>
      simp only [Finset.sum_insert hi, c.add_left, ih]
  simpa using h Finset.univ

private theorem actionFischerCore_sum_right_metriccodes2_209634ef
    {ι V : Type*} [Fintype ι]
    [AddCommGroup V] [Module ℝ V]
    (c : InnerProductSpace.Core ℝ V)
    (p : V) (q : ι → V) :
    c.inner p (∑ i, q i) = ∑ i, c.inner p (q i) := by
  rw [actionFischerCore_inner_comm_metriccodes2_209634ef,
    actionFischerCore_sum_left_metriccodes2_209634ef]
  apply Finset.sum_congr rfl
  intro i _
  exact actionFischerCore_inner_comm_metriccodes2_209634ef c (q i) p

private theorem actionFischerCore_smul_left_metriccodes2_209634ef
    {V : Type*} [AddCommGroup V] [Module ℝ V]
    (c : InnerProductSpace.Core ℝ V)
    (a : ℝ) (p q : V) :
    c.inner (a • p) q = a * c.inner p q := by
  simpa using c.smul_left p q a

private theorem actionFischerCore_smul_right_metriccodes2_209634ef
    {V : Type*} [AddCommGroup V] [Module ℝ V]
    (c : InnerProductSpace.Core ℝ V)
    (a : ℝ) (p q : V) :
    c.inner p (a • q) = a * c.inner p q := by
  rw [actionFischerCore_inner_comm_metriccodes2_209634ef,
    actionFischerCore_smul_left_metriccodes2_209634ef,
    actionFischerCore_inner_comm_metriccodes2_209634ef c q p]

private theorem weightedExteriorActionRoot_transpose_sum_metriccodes2_209634ef
    {r n k : ℕ} (lam : Fin (r + 1) → ℕ)
    (p : RootJointHarmonicChain n lam (k + 1))
    (q : RootJointHarmonicChain n lam k)
    (T : AdmissibleRootWedge lam k) (α : PositiveRoot r) :
    (jointHarmonicWeightFischerCore n (rootWedgeWeight lam T)).inner
      (if hα : α ∈ T.val.val then 0
        else if hadm : ∀ i, 0 ≤ signedRootWeight lam
            (insert α T.val.val) i then
          realExteriorRootSign (insert α T.val.val) α •
            weightedExteriorRootEdge n lam T α hα hadm
              (p (rootAdmissibleInsert lam T α hα hadm))
        else 0) (q T) =
      ∑ S : AdmissibleRootWedge lam (k + 1),
        (jointHarmonicWeightFischerCore n
          (rootWedgeWeight lam S)).inner (p S)
          (if hα : α ∈ T.val.val then 0
            else if hadm : ∀ i, 0 ≤ signedRootWeight lam
                (insert α T.val.val) i then
              if hS : rootAdmissibleInsert lam T α hα hadm = S then
                realExteriorRootSign (insert α T.val.val) α •
                  weightedExteriorRootEdgeAdjointAt n lam T α hα hadm
                    S hS (q T)
              else 0
            else 0) := by
  classical
  by_cases hα : α ∈ T.val.val
  · simp only [dif_pos hα]
    calc
      _ = 0 := actionFischerCore_zero_left_metriccodes2_209634ef
        (jointHarmonicWeightFischerCore n (rootWedgeWeight lam T)) (q T)
      _ = _ := by
        symm
        apply Finset.sum_eq_zero
        intro S _
        exact actionFischerCore_zero_right_metriccodes2_209634ef
          (jointHarmonicWeightFischerCore n (rootWedgeWeight lam S)) (p S)
  · by_cases hadm :
      ∀ i, 0 ≤ signedRootWeight lam (insert α T.val.val) i
    · simp only [dif_neg hα, dif_pos hadm]
      rw [Finset.sum_eq_single
        (rootAdmissibleInsert lam T α hα hadm)]
      · simp only [dif_pos rfl, dite_true]
        have hstar :
            weightedExteriorRootEdgeAdjointAt n lam T α hα hadm
                (rootAdmissibleInsert lam T α hα hadm) rfl =
              weightedExteriorRootEdgeAdjoint n lam T α hα hadm := by
          apply LinearMap.ext
          intro q
          apply Subtype.ext
          apply Subtype.ext
          exact (weightedExteriorRootEdgeAdjointAt_coe
            lam T α hα hadm
            (rootAdmissibleInsert lam T α hα hadm) rfl q).trans
              (weightedExteriorRootEdgeAdjoint_coe
                lam T α hα hadm q).symm
        rw [hstar]
        calc
          _ = realExteriorRootSign (insert α T.val.val) α *
              (jointHarmonicWeightFischerCore n
                (rootWedgeWeight lam T)).inner
                  (weightedExteriorRootEdge n lam T α hα hadm
                    (p (rootAdmissibleInsert lam T α hα hadm))) (q T) :=
            actionFischerCore_smul_left_metriccodes2_209634ef
              (jointHarmonicWeightFischerCore n
                (rootWedgeWeight lam T))
              (realExteriorRootSign (insert α T.val.val) α)
              (weightedExteriorRootEdge n lam T α hα hadm
                (p (rootAdmissibleInsert lam T α hα hadm))) (q T)
          _ = realExteriorRootSign (insert α T.val.val) α *
              (jointHarmonicWeightFischerCore n
                (rootWedgeWeight lam
                  (rootAdmissibleInsert lam T α hα hadm))).inner
                  (p (rootAdmissibleInsert lam T α hα hadm))
                  (weightedExteriorRootEdgeAdjoint n lam T α hα hadm
                    (q T)) :=
            congrArg (fun z : ℝ =>
              realExteriorRootSign (insert α T.val.val) α * z)
              (weightedExteriorRootEdge_fischer_adjoint
                lam T α hα hadm
                  (p (rootAdmissibleInsert lam T α hα hadm)) (q T))
          _ = _ :=
            (actionFischerCore_smul_right_metriccodes2_209634ef
              (jointHarmonicWeightFischerCore n
                (rootWedgeWeight lam
                  (rootAdmissibleInsert lam T α hα hadm)))
              (realExteriorRootSign (insert α T.val.val) α)
              (p (rootAdmissibleInsert lam T α hα hadm))
              (weightedExteriorRootEdgeAdjoint n lam T α hα hadm
                (q T))).symm
      · intro S _ hS
        have hne : rootAdmissibleInsert lam T α hα hadm ≠ S :=
          Ne.symm hS
        rw [dif_neg hne]
        exact actionFischerCore_zero_right_metriccodes2_209634ef
          (jointHarmonicWeightFischerCore n (rootWedgeWeight lam S)) (p S)
      · simp
    · simp only [dif_neg hα, dif_neg hadm]
      calc
        _ = 0 := actionFischerCore_zero_left_metriccodes2_209634ef
          (jointHarmonicWeightFischerCore n (rootWedgeWeight lam T)) (q T)
        _ = _ := by
          symm
          apply Finset.sum_eq_zero
          intro S _
          exact actionFischerCore_zero_right_metriccodes2_209634ef
            (jointHarmonicWeightFischerCore n (rootWedgeWeight lam S)) (p S)

theorem weightedExteriorActionDifferential_fischer_adjoint
    {r n k : ℕ} (lam : Fin (r + 1) → ℕ)
    (p : RootJointHarmonicChain n lam (k + 1))
    (q : RootJointHarmonicChain n lam k) :
    (rootJointHarmonicChainFischerCore n lam k).inner
        (weightedExteriorActionDifferential n lam k p) q =
      (rootJointHarmonicChainFischerCore n lam (k + 1)).inner
        p (weightedExteriorActionCoboundary n lam k q) := by
  classical
  rw [rootJointHarmonicChainFischerCore_inner,
    rootJointHarmonicChainFischerCore_inner]
  simp_rw [weightedExteriorActionDifferential_apply,
    weightedExteriorActionCoboundary_apply]
  calc
    _ = ∑ T : AdmissibleRootWedge lam k,
        ∑ α : PositiveRoot r,
          (jointHarmonicWeightFischerCore n
            (rootWedgeWeight lam T)).inner
              (if hα : α ∈ T.val.val then 0
                else if hadm : ∀ i, 0 ≤ signedRootWeight lam
                    (insert α T.val.val) i then
                  realExteriorRootSign (insert α T.val.val) α •
                    weightedExteriorRootEdge n lam T α hα hadm
                      (p (rootAdmissibleInsert lam T α hα hadm))
                else 0) (q T) := by
      apply Finset.sum_congr rfl
      intro T _
      exact actionFischerCore_sum_left_metriccodes2_209634ef
        (jointHarmonicWeightFischerCore n
          (rootWedgeWeight lam T)) _ (q T)
    _ = ∑ T : AdmissibleRootWedge lam k,
        ∑ α : PositiveRoot r,
        ∑ S : AdmissibleRootWedge lam (k + 1),
          (jointHarmonicWeightFischerCore n
            (rootWedgeWeight lam S)).inner (p S)
            (if hα : α ∈ T.val.val then 0
              else if hadm : ∀ i, 0 ≤ signedRootWeight lam
                  (insert α T.val.val) i then
                if hS : rootAdmissibleInsert lam T α hα hadm = S then
                  realExteriorRootSign (insert α T.val.val) α •
                    weightedExteriorRootEdgeAdjointAt n lam T α hα hadm
                      S hS (q T)
                else 0
              else 0) := by
      apply Finset.sum_congr rfl
      intro T _
      apply Finset.sum_congr rfl
      intro α _
      exact weightedExteriorActionRoot_transpose_sum_metriccodes2_209634ef lam p q T α
    _ = ∑ S : AdmissibleRootWedge lam (k + 1),
        ∑ T : AdmissibleRootWedge lam k,
        ∑ α : PositiveRoot r,
          (jointHarmonicWeightFischerCore n
            (rootWedgeWeight lam S)).inner (p S)
            (if hα : α ∈ T.val.val then 0
              else if hadm : ∀ i, 0 ≤ signedRootWeight lam
                  (insert α T.val.val) i then
                if hS : rootAdmissibleInsert lam T α hα hadm = S then
                  realExteriorRootSign (insert α T.val.val) α •
                    weightedExteriorRootEdgeAdjointAt n lam T α hα hadm
                      S hS (q T)
                else 0
              else 0) := by
      calc
        _ = ∑ T : AdmissibleRootWedge lam k,
            ∑ S : AdmissibleRootWedge lam (k + 1),
            ∑ α : PositiveRoot r,
              (jointHarmonicWeightFischerCore n
                (rootWedgeWeight lam S)).inner (p S)
                (if hα : α ∈ T.val.val then 0
                  else if hadm : ∀ i, 0 ≤ signedRootWeight lam
                      (insert α T.val.val) i then
                    if hS : rootAdmissibleInsert lam T α hα hadm = S then
                      realExteriorRootSign (insert α T.val.val) α •
                        weightedExteriorRootEdgeAdjointAt n lam T α hα hadm
                          S hS (q T)
                    else 0
                  else 0) := by
          apply Finset.sum_congr rfl
          intro T _
          rw [Finset.sum_comm]
        _ = _ := by rw [Finset.sum_comm]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro S _
      calc
        _ = ∑ T : AdmissibleRootWedge lam k,
            (jointHarmonicWeightFischerCore n
              (rootWedgeWeight lam S)).inner (p S)
              (∑ α : PositiveRoot r,
                if hα : α ∈ T.val.val then 0
                else if hadm : ∀ i, 0 ≤ signedRootWeight lam
                    (insert α T.val.val) i then
                  if hS : rootAdmissibleInsert lam T α hα hadm = S then
                    realExteriorRootSign (insert α T.val.val) α •
                      weightedExteriorRootEdgeAdjointAt n lam T α hα hadm
                        S hS (q T)
                  else 0
                else 0) := by
          apply Finset.sum_congr rfl
          intro T _
          exact (actionFischerCore_sum_right_metriccodes2_209634ef
            (jointHarmonicWeightFischerCore n
              (rootWedgeWeight lam S)) (p S) _).symm
        _ = _ :=
          (actionFischerCore_sum_right_metriccodes2_209634ef
            (jointHarmonicWeightFischerCore n
              (rootWedgeWeight lam S)) (p S) _).symm

end

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 3000000

open scoped BigOperators
open MetricCodes.Spherical.HigherHarmonicYoung

theorem weightedExteriorActionCoboundary_apply_erase_coe {r n k : ℕ}
    (lam : Fin (r + 1) → ℕ)
    (q : RootJointHarmonicChain n lam k)
    (S : AdmissibleRootWedge lam (k + 1)) :
    (((weightedExteriorActionCoboundary n lam k q S).val :
      youngMultihomogeneousSubmodule n (rootWedgeWeight lam S)) :
      PolynomialSpace r n) =
        ∑ α : PositiveRoot r,
          if hα : α ∈ S.val.val then
            if hadm : ∀ i,
                0 ≤ signedRootWeight lam (S.val.val.erase α) i then
              realExteriorRootSign S.val.val α •
                polarization r n (positiveRootFirst α) (positiveRootSecond α)
                  (((q (rootAdmissibleErase lam S α hα hadm)).val :
                    youngMultihomogeneousSubmodule n
                      (rootWedgeWeight lam
                        (rootAdmissibleErase lam S α hα hadm))) :
                    PolynomialSpace r n)
            else 0
          else 0 := by
  classical
  rw [weightedExteriorActionCoboundary_apply_erase]
  simp only [Submodule.coe_sum]
  apply Finset.sum_congr rfl
  intro α _
  split_ifs with hα hadm
  · simp only [Submodule.coe_smul]
    rw [weightedExteriorRootEdgeAdjointErase_coe]
  · simp
  · simp

end

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 600000

open scoped BigOperators
open MetricCodes.Spherical.HigherHarmonicYoung

private theorem degreeZeroFischerCore_inner_comm_metriccodes2_89cbd172
    {V : Type*} [AddCommGroup V] [Module ℝ V]
    (c : InnerProductSpace.Core ℝ V) (p q : V) :
    c.inner p q = c.inner q p := by
  simpa using c.conj_inner_symm q p

private theorem degreeZero_realExteriorRootSign_singleton_metriccodes2_89cbd172
    {ι : Type*} [LinearOrder ι] (a : ι) :
    realExteriorRootSign ({a} : Finset ι) a = 1 := by
  simp [realExteriorRootSign, exteriorRootSign, Finset.filter_singleton]

def activeAdmissibleRootWedge {r : ℕ}
    (lam : Fin (r + 1) → ℕ) (α : ActivePositiveRoot lam) :
    AdmissibleRootWedge lam 1 := by
  refine ⟨rootWedgeSingleton α.val, ?_⟩
  intro i
  simp only [rootWedgeSingleton, signedRootWeight,
    rootFamilyCharge_singleton]
  by_cases hsecond : i = positiveRootSecond α.val
  · subst i
    rw [rootCharge_second]
    have hpos := α.property
    omega
  · unfold rootCharge
    split_ifs <;> omega

@[simp] theorem activeAdmissibleRootWedge_val {r : ℕ}
    (lam : Fin (r + 1) → ℕ) (α : ActivePositiveRoot lam) :
    (activeAdmissibleRootWedge lam α).val.val = {α.val} := rfl

theorem rootJointHarmonicDegreeZeroEquiv_coe {r n : ℕ}
    (lam : Fin (r + 1) → ℕ)
    (p : RootJointHarmonicChain n lam 0) :
    (((rootJointHarmonicDegreeZeroEquiv n lam p).val :
      youngMultihomogeneousSubmodule n lam) : PolynomialSpace r n) =
      (((p (emptyAdmissibleRootWedge lam)).val :
        youngMultihomogeneousSubmodule n
          (rootWedgeWeight lam (emptyAdmissibleRootWedge lam))) :
        PolynomialSpace r n) := by
  change
    (((jointHarmonicWeightCast n
      (rootWedgeWeight lam (emptyAdmissibleRootWedge lam)) lam
      (rootWedgeWeight_degree_zero lam (emptyAdmissibleRootWedge lam))
      (p (emptyAdmissibleRootWedge lam))).val :
      youngMultihomogeneousSubmodule n lam) : PolynomialSpace r n) = _
  exact jointHarmonicWeightCast_coe
    (rootWedgeWeight lam (emptyAdmissibleRootWedge lam)) lam
    (rootWedgeWeight_degree_zero lam (emptyAdmissibleRootWedge lam))
    (p (emptyAdmissibleRootWedge lam))

theorem weightedExteriorActionCoboundary_degreeZero_active_coe
    {r n : ℕ} (lam : Fin (r + 1) → ℕ)
    (p : RootJointHarmonicChain n lam 0)
    (α : ActivePositiveRoot lam) :
    (((weightedExteriorActionCoboundary n lam 0 p
      (activeAdmissibleRootWedge lam α)).val :
      youngMultihomogeneousSubmodule n
        (rootWedgeWeight lam (activeAdmissibleRootWedge lam α))) :
      PolynomialSpace r n) =
        polarization r n (positiveRootFirst α.val)
          (positiveRootSecond α.val)
            (((rootJointHarmonicDegreeZeroEquiv n lam p).val :
              youngMultihomogeneousSubmodule n lam) :
              PolynomialSpace r n) := by
  classical
  rw [weightedExteriorActionCoboundary_apply_erase_coe]
  -- PORT: at this pin the source's two steps `simp only [activeAdmissibleRootWedge_val, Finset.mem_singleton]`,
  -- `simp only [Finset.sum_dite_eq', Finset.mem_univ, if_true]` leave the membership as `α_1 ∈ {↑α}` and then make no
  -- progress; the sum is reduced to its one term by `Finset.sum_eq_single` and `dif_pos` instead.
  rw [Finset.sum_eq_single (α.val)
    (fun b _ hb => dif_neg (by simpa [activeAdmissibleRootWedge_val] using hb))
    (fun h => absurd (Finset.mem_univ _) h)]
  rw [dif_pos (show α.val ∈ (activeAdmissibleRootWedge lam α).val.val from Finset.mem_singleton_self _)]
  have hadm : ∀ i, 0 ≤ signedRootWeight lam
      (({α.val} : Finset (PositiveRoot r)).erase α.val) i := by
    intro i
    simp [signedRootWeight]
  -- PORT: `simp only [dif_pos hadm]` of the source, with the condition written as the goal has it at this pin.
  rw [dif_pos (show ∀ i, 0 ≤ signedRootWeight lam
      (((activeAdmissibleRootWedge lam α).val.val).erase α.val) i from hadm)]
  simp only [activeAdmissibleRootWedge_val]
  have hsign : realExteriorRootSign ({α.val} : Finset (PositiveRoot r))
      α.val = 1 := degreeZero_realExteriorRootSign_singleton_metriccodes2_89cbd172 α.val
  rw [hsign, one_smul]
  have hempty := admissibleRootWedge_zero_eq_empty lam
    (rootAdmissibleErase lam (activeAdmissibleRootWedge lam α)
      α.val (by simp) hadm)
  rw [hempty]
  rw [rootJointHarmonicDegreeZeroEquiv_coe]

theorem weightedExteriorActionCoboundary_degreeZero_eq_zero_iff
    {r n : ℕ} (lam : Fin (r + 1) → ℕ)
    (p : RootJointHarmonicChain n lam 0) :
    weightedExteriorActionCoboundary n lam 0 p = 0 ↔
      rootDegreeZeroPositiveCochain n lam p = 0 := by
  constructor
  · intro hp
    funext α
    apply Subtype.ext
    apply Subtype.ext
    change
      polarization r n (positiveRootFirst α.val)
        (positiveRootSecond α.val)
          (((rootJointHarmonicDegreeZeroEquiv n lam p).val :
            youngMultihomogeneousSubmodule n lam) : PolynomialSpace r n) = 0
    rw [← weightedExteriorActionCoboundary_degreeZero_active_coe]
    have hcoord := congrFun hp (activeAdmissibleRootWedge lam α)
    exact congrArg (fun q : JointHarmonicWeightSpace n
      (rootWedgeWeight lam (activeAdmissibleRootWedge lam α)) =>
        (((q.val : youngMultihomogeneousSubmodule n
          (rootWedgeWeight lam (activeAdmissibleRootWedge lam α))) :
            PolynomialSpace r n))) hcoord
  · intro hp
    funext S
    obtain ⟨α, hsingleton, hactive⟩ :=
      admissibleRootWedge_one_exists_active lam S
    let β : ActivePositiveRoot lam := ⟨α, hactive⟩
    have hS : S = activeAdmissibleRootWedge lam β := by
      apply Subtype.ext
      apply Subtype.ext
      exact hsingleton
    subst S
    apply Subtype.ext
    apply Subtype.ext
    rw [weightedExteriorActionCoboundary_degreeZero_active_coe]
    have hcoord := congrFun hp β
    exact congrArg (fun q : JointHarmonicWeightSpace n
      (activeRootRaisedWeight lam β) =>
        (((q.val : youngMultihomogeneousSubmodule n
          (activeRootRaisedWeight lam β)) : PolynomialSpace r n))) hcoord

theorem ker_weightedExteriorActionCoboundary_degreeZero
    {r n : ℕ} (lam : Fin (r + 1) → ℕ) :
    LinearMap.ker (weightedExteriorActionCoboundary n lam 0) =
      LinearMap.ker (rootDegreeZeroPositiveCochain n lam) := by
  ext p
  exact weightedExteriorActionCoboundary_degreeZero_eq_zero_iff lam p

theorem rootDegreeZeroPositiveCochain_finrank_ker_add_finrank_ce_range
    {r n : ℕ} (lam : Fin (r + 1) → ℕ) :
    Module.finrank ℝ (LinearMap.ker (rootDegreeZeroPositiveCochain n lam)) +
      Module.finrank ℝ
        (LinearMap.range (weightedChevalleyEilenbergDifferential n lam 0)) =
      Module.finrank ℝ (RootJointHarmonicChain n lam 0) := by
  letI : InnerProductSpace.Core ℝ (RootJointHarmonicChain n lam 0) :=
    rootJointHarmonicChainFischerCore n lam 0
  letI : NormedAddCommGroup (RootJointHarmonicChain n lam 0) :=
    InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℝ)
  letI : InnerProductSpace ℝ (RootJointHarmonicChain n lam 0) :=
    InnerProductSpace.ofCore
      (inferInstance : PreInnerProductSpace.Core ℝ
        (RootJointHarmonicChain n lam 0))
  letI : InnerProductSpace.Core ℝ (RootJointHarmonicChain n lam 1) :=
    rootJointHarmonicChainFischerCore n lam 1
  letI : NormedAddCommGroup (RootJointHarmonicChain n lam 1) :=
    InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℝ)
  letI : InnerProductSpace ℝ (RootJointHarmonicChain n lam 1) :=
    InnerProductSpace.ofCore
      (inferInstance : PreInnerProductSpace.Core ℝ
        (RootJointHarmonicChain n lam 1))
  have hadjoint :
      weightedExteriorActionCoboundary n lam 0 =
        (weightedExteriorActionDifferential n lam 0).adjoint := by
    apply (LinearMap.eq_adjoint_iff
      (weightedExteriorActionCoboundary n lam 0)
      (weightedExteriorActionDifferential n lam 0)).mpr
    intro x y
    change
      (rootJointHarmonicChainFischerCore n lam 1).inner
        (weightedExteriorActionCoboundary n lam 0 x) y =
      (rootJointHarmonicChainFischerCore n lam 0).inner x
        (weightedExteriorActionDifferential n lam 0 y)
    rw [degreeZeroFischerCore_inner_comm_metriccodes2_89cbd172
      (rootJointHarmonicChainFischerCore n lam 1),
      degreeZeroFischerCore_inner_comm_metriccodes2_89cbd172
        (rootJointHarmonicChainFischerCore n lam 0)]
    exact (weightedExteriorActionDifferential_fischer_adjoint lam y x).symm
  have hrank :
      Module.finrank ℝ
        (LinearMap.range (weightedExteriorActionCoboundary n lam 0)) =
      Module.finrank ℝ
        (LinearMap.range (weightedExteriorActionDifferential n lam 0)) := by
    rw [hadjoint]
    exact LinearMap.finrank_range_adjoint
      (weightedExteriorActionDifferential n lam 0)
  have h := LinearMap.finrank_range_add_finrank_ker
    (K := ℝ) (V := RootJointHarmonicChain n lam 0)
    (V₂ := RootJointHarmonicChain n lam 1)
      (weightedExteriorActionCoboundary n lam 0)
  rw [hrank, ker_weightedExteriorActionCoboundary_degreeZero lam] at h
  rw [weightedChevalleyEilenbergDifferential_degree_zero]
  omega

end

end UniversalBGGRootComplex

end HigherHarmonicYoung

noncomputable section

set_option autoImplicit false

open scoped BigOperators

namespace HigherWeylBinomialDeterminant

def orthogonalCompleteSymmetricCoefficient (n : ℕ) (k : ℤ) : ℤ :=
  if 0 ≤ k then
    (((n + k.toNat - 1).choose k.toNat : ℕ) : ℤ)
  else 0

def orthogonalJacobiTrudiMatrix {r : ℕ} (n : ℕ)
    (lam : Fin (r + 1) → ℕ) :
    Matrix (Fin (r + 1)) (Fin (r + 1)) ℤ :=
  fun i j =>
    orthogonalCompleteSymmetricCoefficient n
        ((lam i : ℤ) - (i.val : ℤ) + (j.val : ℤ)) -
      orthogonalCompleteSymmetricCoefficient n
        ((lam i : ℤ) - (i.val : ℤ) - (j.val : ℤ) - 2)

def orthogonalJacobiTrudiDimension {r : ℕ} (n : ℕ)
    (lam : Fin (r + 1) → ℕ) : ℤ :=
  (orthogonalJacobiTrudiMatrix n lam).det

@[simp] theorem orthogonalCompleteSymmetricCoefficient_nat
    (n k : ℕ) :
    orthogonalCompleteSymmetricCoefficient n (k : ℤ) =
      (((n + k - 1).choose k : ℕ) : ℤ) := by
  simp [orthogonalCompleteSymmetricCoefficient]

@[simp] theorem orthogonalCompleteSymmetricCoefficient_of_neg
    (n : ℕ) {k : ℤ} (hk : k < 0) :
    orthogonalCompleteSymmetricCoefficient n k = 0 := by
  simp [orthogonalCompleteSymmetricCoefficient, not_le.mpr hk]

end HigherWeylBinomialDeterminant

namespace HigherWeylGramAlternantCoefficient

open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRankMixedTraceRegularity

def weylTargetExponent {r : ℕ}
    (lam : Fin (r + 1) → ℕ) : Fin (r + 1) →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i => lam i + r - i.val

@[simp] theorem weylTargetExponent_apply {r : ℕ}
    (lam : Fin (r + 1) → ℕ) (i : Fin (r + 1)) :
    weylTargetExponent lam i = lam i + r - i.val := by
  simp [weylTargetExponent]

def reversePermutationExponent {r : ℕ}
    (σ : Equiv.Perm (Fin (r + 1))) : Fin (r + 1) →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i => r - (σ i).val

@[simp] theorem reversePermutationExponent_apply {r : ℕ}
    (σ : Equiv.Perm (Fin (r + 1))) (i : Fin (r + 1)) :
    reversePermutationExponent σ i = r - (σ i).val := by
  simp [reversePermutationExponent]

def boundedExponent {r B : ℕ}
    (d : Fin (r + 1) → Fin (B + 1)) : Fin (r + 1) →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i => (d i).val

@[simp] theorem boundedExponent_apply {r B : ℕ}
    (d : Fin (r + 1) → Fin (B + 1))
    (i : Fin (r + 1)) :
    boundedExponent d i = (d i).val := by
  simp [boundedExponent]

theorem boundedExponent_injective {r B : ℕ} :
    Function.Injective
      (boundedExponent (r := r) (B := B)) := by
  intro d e h
  funext i
  apply Fin.ext
  exact congrFun (congrArg DFunLike.coe h) i

def ambientBinomialPolynomial {r : ℕ}
    (n B : ℕ) : MvPolynomial (Fin (r + 1)) ℤ :=
  ∑ d : Fin (r + 1) → Fin (B + 1),
    MvPolynomial.monomial (boundedExponent d)
      (∏ i : Fin (r + 1),
        (((n + (d i).val - 1).choose (d i).val : ℕ) : ℤ))

theorem coeff_ambientBinomialPolynomial_of_le {r n B : ℕ}
    (m : Fin (r + 1) →₀ ℕ)
    (hm : ∀ i, m i ≤ B) :
    MvPolynomial.coeff m (ambientBinomialPolynomial (r := r) n B) =
      ∏ i : Fin (r + 1),
        (((n + m i - 1).choose (m i) : ℕ) : ℤ) := by
  classical
  let d : Fin (r + 1) → Fin (B + 1) :=
    fun i => ⟨m i, by have := hm i; omega⟩
  have hd : boundedExponent d = m := by
    ext i
    simp [d]
  unfold ambientBinomialPolynomial
  rw [MvPolynomial.coeff_sum, Finset.sum_eq_single d]
  · simp [hd, d]
  · intro e _ he
    rw [MvPolynomial.coeff_monomial, if_neg]
    intro h
    exact he (boundedExponent_injective (h.trans hd.symm))
  · simp

def gramPairExponent {r : ℕ}
    (z : UpperGramPair r) : Fin (r + 1) →₀ ℕ :=
  Finsupp.single z.val.1 1 + Finsupp.single z.val.2 1

@[simp] theorem gramPairExponent_apply {r : ℕ}
    (z : UpperGramPair r) (i : Fin (r + 1)) :
    gramPairExponent z i = gramPairRowDegree z i := by
  classical
  simp [gramPairExponent, gramPairRowDegree,
    Finsupp.single_apply, eq_comm]

def gramFamilyExponent {r : ℕ}
    (s : Finset (UpperGramPair r)) : Fin (r + 1) →₀ ℕ :=
  ∑ z ∈ s, gramPairExponent z

@[simp] theorem gramFamilyExponent_apply {r : ℕ}
    (s : Finset (UpperGramPair r)) (i : Fin (r + 1)) :
    gramFamilyExponent s i = gramFamilyRowDegree s i := by
  simp [gramFamilyExponent, gramFamilyRowDegree]

def gramEquationPolynomial (r : ℕ) :
    MvPolynomial (Fin (r + 1)) ℤ :=
  ∏ z : UpperGramPair r,
    (1 - MvPolynomial.X z.val.1 * MvPolynomial.X z.val.2)

theorem gramPairMonomial {r : ℕ} (z : UpperGramPair r) :
    (MvPolynomial.X z.val.1 * MvPolynomial.X z.val.2 :
      MvPolynomial (Fin (r + 1)) ℤ) =
        MvPolynomial.monomial (gramPairExponent z) 1 := by
  simp [MvPolynomial.X, gramPairExponent, MvPolynomial.monomial_mul]

theorem gramFamilyMonomial {r : ℕ}
    (s : Finset (UpperGramPair r)) :
    (∏ z ∈ s,
      (MvPolynomial.X z.val.1 * MvPolynomial.X z.val.2 :
        MvPolynomial (Fin (r + 1)) ℤ)) =
      MvPolynomial.monomial (gramFamilyExponent s) 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [gramFamilyExponent]
  | @insert z s hz ih =>
      rw [Finset.prod_insert hz, gramPairMonomial, ih]
      simp [gramFamilyExponent, hz, MvPolynomial.monomial_mul]

theorem gramEquationPolynomial_eq_sum (r : ℕ) :
    gramEquationPolynomial r =
      ∑ s ∈ (Finset.univ : Finset (UpperGramPair r)).powerset,
        MvPolynomial.monomial (gramFamilyExponent s)
          ((-1 : ℤ) ^ s.card) := by
  classical
  unfold gramEquationPolynomial
  rw [Finset.prod_sub]
  apply Finset.sum_congr rfl
  intro s _
  simp only [Finset.prod_const_one, mul_one]
  rw [gramFamilyMonomial]
  have hneg : (-1 : MvPolynomial (Fin (r + 1)) ℤ) =
      MvPolynomial.C (-1 : ℤ) := by simp
  rw [hneg]
  rw [← map_pow, MvPolynomial.C_mul_monomial, mul_one]

theorem coeff_ambientBinomialPolynomial_mul_gramEquationPolynomial
    {r n B : ℕ} (m : Fin (r + 1) →₀ ℕ)
    (hm : ∀ i, m i ≤ B) :
    MvPolynomial.coeff m
        (ambientBinomialPolynomial (r := r) n B *
          gramEquationPolynomial r) =
      fullGramKoszulCoefficient n (fun i => m i) := by
  classical
  rw [gramEquationPolynomial_eq_sum, Finset.mul_sum,
    MvPolynomial.coeff_sum]
  unfold fullGramKoszulCoefficient gramKoszulCoefficient
  apply Finset.sum_congr rfl
  intro s _
  rw [MvPolynomial.coeff_mul_monomial']
  by_cases hs : gramFamilyExponent s ≤ m
  · rw [if_pos hs,
      coeff_ambientBinomialPolynomial_of_le]
    · have hsrow : ∀ i, gramFamilyRowDegree s i ≤ m i := by
        intro i
        simpa using hs i
      unfold shiftedYoungAmbientCoefficient
      simp only [if_pos (hsrow _)]
      push_cast
      rw [mul_comm]
      congr 1
      apply Finset.prod_congr rfl
      intro i _
      simp
    · intro i
      have hbound := hm i
      have hsub : (m - gramFamilyExponent s) i ≤ m i := by
        simp
      omega
  · rw [if_neg hs]
    have hnot : ¬ ∀ i, gramFamilyRowDegree s i ≤ m i := by
      intro h
      apply hs
      intro i
      simpa using h i
    obtain ⟨i, hi⟩ := not_forall.mp hnot
    rw [shiftedYoungAmbientCoefficient_eq_zero_of_not_le
      (fun i => m i) _ i (Nat.lt_of_not_ge hi)]
    simp

end HigherWeylGramAlternantCoefficient

namespace HigherWeylReversedAlternantCoefficient

open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRankMixedTraceRegularity
open MetricCodes.Spherical.HigherWeylGramAlternantCoefficient

def reversedWeylPolynomial (r : ℕ) :
    MvPolynomial (Fin (r + 1)) ℤ :=
  Matrix.det fun i j : Fin (r + 1) =>
    (MvPolynomial.X i : MvPolynomial (Fin (r + 1)) ℤ) ^ (r - j.val)

theorem reversePermutationMonomial {r : ℕ}
    (σ : Equiv.Perm (Fin (r + 1))) :
    (∏ i : Fin (r + 1),
      (MvPolynomial.X i : MvPolynomial (Fin (r + 1)) ℤ) ^
        (r - (σ i).val)) =
      MvPolynomial.monomial (reversePermutationExponent σ) 1 := by
  classical
  rw [MvPolynomial.prod_X_pow]
  have h : Finsupp.indicator (Finset.univ : Finset (Fin (r + 1)))
      (fun i _ => r - (σ i).val) =
      reversePermutationExponent σ := by
    ext i
    simp
  rw [h]

theorem reversedWeylPolynomial_eq_sum (r : ℕ) :
    reversedWeylPolynomial r =
      ∑ σ : Equiv.Perm (Fin (r + 1)),
        MvPolynomial.monomial (reversePermutationExponent σ)
          (Equiv.Perm.sign σ : ℤ) := by
  classical
  unfold reversedWeylPolynomial
  -- PORT: at this pin `rw` does not see a function as a matrix; the next line names it with `Matrix.of`.
  change Matrix.det (Matrix.of fun i j : Fin (r + 1) =>
    (MvPolynomial.X i : MvPolynomial (Fin (r + 1)) ℤ) ^ (r - (j : ℕ))) = _
  rw [← Matrix.det_transpose, Matrix.det_apply']
  apply Finset.sum_congr rfl
  intro σ _
  change MvPolynomial.C (Equiv.Perm.sign σ : ℤ) *
    (∏ i : Fin (r + 1),
      (MvPolynomial.X i : MvPolynomial (Fin (r + 1)) ℤ) ^
        (r - (σ i).val)) = _
  rw [reversePermutationMonomial]
  rw [MvPolynomial.C_mul_monomial, mul_one]

theorem reversePermutationExponent_le_weylTargetExponent_iff
    {r : ℕ} (lam : Fin (r + 1) → ℕ)
    (σ : Equiv.Perm (Fin (r + 1))) :
    reversePermutationExponent σ ≤ weylTargetExponent lam ↔
      ∀ i, 0 ≤ weylShift lam σ i := by
  constructor
  · intro h i
    have hi := h i
    have hi' := i.isLt
    have hσ := (σ i).isLt
    simp [weylTargetExponent_apply,
      reversePermutationExponent_apply, weylShift] at hi ⊢
    omega
  · intro h i
    have hi := h i
    have hi' := i.isLt
    have hσ := (σ i).isLt
    simp [weylTargetExponent_apply,
      reversePermutationExponent_apply, weylShift] at hi ⊢
    omega

theorem weylTargetExponent_sub_reversePermutationExponent_apply
    {r : ℕ} (lam : Fin (r + 1) → ℕ)
    (σ : Equiv.Perm (Fin (r + 1)))
    (hσ : reversePermutationExponent σ ≤ weylTargetExponent lam)
    (i : Fin (r + 1)) :
    (weylTargetExponent lam - reversePermutationExponent σ) i =
      (weylShift lam σ i).toNat := by
  have h := hσ i
  have hi := i.isLt
  have hσi := (σ i).isLt
  simp [weylTargetExponent_apply,
    reversePermutationExponent_apply, weylShift] at h ⊢
  omega

theorem coeff_ambient_mul_gram_mul_reversedWeylPolynomial
    {r n B : ℕ} (lam : Fin (r + 1) → ℕ)
    (hB : ∀ i, weylTargetExponent lam i ≤ B) :
    MvPolynomial.coeff (weylTargetExponent lam)
        ((ambientBinomialPolynomial (r := r) n B *
          gramEquationPolynomial r) * reversedWeylPolynomial r) =
      alternatingGramKoszulCoefficient n lam := by
  classical
  rw [reversedWeylPolynomial_eq_sum, Finset.mul_sum,
    MvPolynomial.coeff_sum]
  unfold alternatingGramKoszulCoefficient
  apply Finset.sum_congr rfl
  intro σ _
  rw [MvPolynomial.coeff_mul_monomial']
  by_cases hσ : reversePermutationExponent σ ≤ weylTargetExponent lam
  · rw [if_pos hσ,
      coeff_ambientBinomialPolynomial_mul_gramEquationPolynomial]
    · have hnonneg : ∀ i, 0 ≤ weylShift lam σ i :=
        (reversePermutationExponent_le_weylTargetExponent_iff
          lam σ).mp hσ
      rw [signedFullGramKoszulCoefficient, if_pos hnonneg]
      have hweights :
          (fun i => (weylTargetExponent lam -
            reversePermutationExponent σ) i) =
            (fun i => (weylShift lam σ i).toNat) := by
        funext i
        exact weylTargetExponent_sub_reversePermutationExponent_apply
          lam σ hσ i
      rw [hweights]
      ring
    · intro i
      have hb := hB i
      have hle : (weylTargetExponent lam -
          reversePermutationExponent σ) i ≤
            weylTargetExponent lam i := by simp
      omega
  · rw [if_neg hσ]
    have hnegative : ¬ ∀ i, 0 ≤ weylShift lam σ i :=
      mt (reversePermutationExponent_le_weylTargetExponent_iff
        lam σ).mpr hσ
    simp [signedFullGramKoszulCoefficient, hnegative]

end HigherWeylReversedAlternantCoefficient

namespace HigherWeylQuadraticDeterminantCoefficient

open MetricCodes.Spherical.HigherWeylGramAlternantCoefficient
open MetricCodes.Spherical.HigherWeylBinomialDeterminant
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRankMixedTraceRegularity

theorem coeff_ambientBinomialPolynomial_mul_monomial
    {r n B : ℕ} (m s : Fin (r + 1) →₀ ℕ)
    (hm : ∀ i, m i ≤ B) :
    MvPolynomial.coeff m
        (ambientBinomialPolynomial (r := r) n B *
          MvPolynomial.monomial s (1 : ℤ)) =
      ∏ i : Fin (r + 1),
        orthogonalCompleteSymmetricCoefficient n
          ((m i : ℤ) - (s i : ℤ)) := by
  classical
  rw [MvPolynomial.coeff_mul_monomial']
  by_cases hs : s ≤ m
  · rw [if_pos hs, mul_one,
      coeff_ambientBinomialPolynomial_of_le]
    · apply Finset.prod_congr rfl
      intro i _
      have hsi : s i ≤ m i := hs i
      have hcast : ((m i : ℤ) - (s i : ℤ)) = ((m i - s i : ℕ) : ℤ) := by
        omega
      rw [hcast, orthogonalCompleteSymmetricCoefficient_nat]
      simp
    · intro i
      have hbound := hm i
      simp
      omega
  · rw [if_neg hs]
    have hnot : ¬ ∀ i, s i ≤ m i := by
      intro h
      exact hs h
    obtain ⟨i, hi⟩ := not_forall.mp hnot
    symm
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    apply orthogonalCompleteSymmetricCoefficient_of_neg
    omega

theorem weylTargetExponent_sub_lowPower
    {r : ℕ} (lam : Fin (r + 1) → ℕ)
    (i j : Fin (r + 1)) :
    ((weylTargetExponent lam i : ℤ) - (r - j.val : ℕ)) =
      (lam i : ℤ) - (i.val : ℤ) + (j.val : ℤ) := by
  have hi := i.isLt
  have hj := j.isLt
  simp only [weylTargetExponent_apply]
  omega

theorem weylTargetExponent_sub_highPower
    {r : ℕ} (lam : Fin (r + 1) → ℕ)
    (i j : Fin (r + 1)) :
    ((weylTargetExponent lam i : ℤ) - (r + j.val + 2 : ℕ)) =
      (lam i : ℤ) - (i.val : ℤ) - (j.val : ℤ) - 2 := by
  have hi := i.isLt
  simp only [weylTargetExponent_apply]
  omega

theorem coeff_ambientBinomialPolynomial_mul_axisDifferenceProduct
    {r n B : ℕ} (m : Fin (r + 1) →₀ ℕ)
    (hm : ∀ i, m i ≤ B)
    (a b : Fin (r + 1) → ℕ) :
    MvPolynomial.coeff m
        (ambientBinomialPolynomial (r := r) n B *
          ∏ i : Fin (r + 1),
            ((MvPolynomial.X i : MvPolynomial (Fin (r + 1)) ℤ) ^ a i -
              (MvPolynomial.X i : MvPolynomial (Fin (r + 1)) ℤ) ^ b i)) =
      ∏ i : Fin (r + 1),
        (orthogonalCompleteSymmetricCoefficient n
          ((m i : ℤ) - (a i : ℤ)) -
         orthogonalCompleteSymmetricCoefficient n
          ((m i : ℤ) - (b i : ℤ))) := by
  classical
  rw [Finset.prod_sub, Finset.mul_sum, MvPolynomial.coeff_sum,
    Finset.prod_sub]
  apply Finset.sum_congr rfl
  intro t ht
  have ht' : t ⊆ (Finset.univ : Finset (Fin (r + 1))) :=
    Finset.mem_powerset.mp ht
  have hpoly :
      (∏ i ∈ Finset.univ \ t,
        (MvPolynomial.X i : MvPolynomial (Fin (r + 1)) ℤ) ^ a i) *
        (∏ i ∈ t,
          (MvPolynomial.X i : MvPolynomial (Fin (r + 1)) ℤ) ^ b i) =
        MvPolynomial.monomial
          (Finsupp.indicator (Finset.univ \ t) (fun i _ => a i) +
            Finsupp.indicator t (fun i _ => b i)) (1 : ℤ) := by
    rw [MvPolynomial.prod_X_pow, MvPolynomial.prod_X_pow,
      MvPolynomial.monomial_mul, mul_one]
  have hsign :
      (-1 : MvPolynomial (Fin (r + 1)) ℤ) ^ t.card =
        MvPolynomial.C ((-1 : ℤ) ^ t.card) := by simp
  rw [hsign]
  rw [mul_assoc (MvPolynomial.C _) _ _, hpoly]
  rw [mul_left_comm (ambientBinomialPolynomial (r := r) n B),
    MvPolynomial.coeff_C_mul,
    coeff_ambientBinomialPolynomial_mul_monomial m _ hm]
  rw [mul_assoc]
  congr 1
  rw [← Finset.prod_sdiff ht']
  apply congrArg₂ (· * ·)
  · apply Finset.prod_congr rfl
    intro i hi
    have hnot : i ∉ t := (Finset.mem_sdiff.mp hi).2
    simp [Finsupp.indicator_apply, hi, hnot]
  · apply Finset.prod_congr rfl
    intro i hi
    simp [Finsupp.indicator_apply, hi]

theorem coeff_ambientBinomialPolynomial_mul_det_separable
    {r n B : ℕ} (m : Fin (r + 1) →₀ ℕ)
    (a b : Fin (r + 1) → Fin (r + 1) → ℕ)
    (hm : ∀ i, m i ≤ B) :
    MvPolynomial.coeff m
        (ambientBinomialPolynomial (r := r) n B *
          Matrix.det (fun i j : Fin (r + 1) =>
            (MvPolynomial.X i : MvPolynomial (Fin (r + 1)) ℤ) ^ a i j -
              (MvPolynomial.X i : MvPolynomial (Fin (r + 1)) ℤ) ^ b i j)) =
      Matrix.det (fun i j : Fin (r + 1) =>
        orthogonalCompleteSymmetricCoefficient n
          ((m i : ℤ) - (a i j : ℤ)) -
        orthogonalCompleteSymmetricCoefficient n
          ((m i : ℤ) - (b i j : ℤ))) := by
  classical
  -- PORT: at this pin `rw` does not see a function as a matrix; the next lines name the two with `Matrix.of`.
  change MvPolynomial.coeff m
      (ambientBinomialPolynomial (r := r) n B *
        Matrix.det (Matrix.of fun i j : Fin (r + 1) =>
          (MvPolynomial.X i : MvPolynomial (Fin (r + 1)) ℤ) ^ a i j -
            (MvPolynomial.X i : MvPolynomial (Fin (r + 1)) ℤ) ^ b i j)) =
    Matrix.det (Matrix.of fun i j : Fin (r + 1) =>
      orthogonalCompleteSymmetricCoefficient n
        ((m i : ℤ) - (a i j : ℤ)) -
      orthogonalCompleteSymmetricCoefficient n
        ((m i : ℤ) - (b i j : ℤ)))
  rw [← Matrix.det_transpose, Matrix.det_apply',
    Finset.mul_sum, MvPolynomial.coeff_sum,
    ← Matrix.det_transpose, Matrix.det_apply']
  apply Finset.sum_congr rfl
  intro σ _
  change
    MvPolynomial.coeff m
      (ambientBinomialPolynomial (r := r) n B *
        (MvPolynomial.C (Equiv.Perm.sign σ : ℤ) *
          ∏ i : Fin (r + 1),
            ((MvPolynomial.X i : MvPolynomial (Fin (r + 1)) ℤ) ^
                a i (σ i) -
              (MvPolynomial.X i : MvPolynomial (Fin (r + 1)) ℤ) ^
                b i (σ i)))) =
      (Equiv.Perm.sign σ : ℤ) *
        ∏ i : Fin (r + 1),
          (orthogonalCompleteSymmetricCoefficient n
              ((m i : ℤ) - (a i (σ i) : ℤ)) -
            orthogonalCompleteSymmetricCoefficient n
              ((m i : ℤ) - (b i (σ i) : ℤ)))
  rw [mul_left_comm (ambientBinomialPolynomial (r := r) n B),
    MvPolynomial.coeff_C_mul,
    coeff_ambientBinomialPolynomial_mul_axisDifferenceProduct m hm
      (fun i => a i (σ i)) (fun i => b i (σ i))]

theorem coeff_ambientBinomialPolynomial_mul_orthogonalDenominator
    {r n B : ℕ} (lam : Fin (r + 1) → ℕ)
    (hB : ∀ i, weylTargetExponent lam i ≤ B) :
    MvPolynomial.coeff (weylTargetExponent lam)
        (ambientBinomialPolynomial (r := r) n B *
          Matrix.det (fun i j : Fin (r + 1) =>
            (MvPolynomial.X i : MvPolynomial (Fin (r + 1)) ℤ) ^
                (r - j.val) -
              (MvPolynomial.X i : MvPolynomial (Fin (r + 1)) ℤ) ^
                (r + j.val + 2))) =
      orthogonalJacobiTrudiDimension n lam := by
  rw [coeff_ambientBinomialPolynomial_mul_det_separable
    (weylTargetExponent lam)
    (fun _ j => r - j.val)
    (fun _ j => r + j.val + 2) hB]
  unfold orthogonalJacobiTrudiDimension orthogonalJacobiTrudiMatrix
  congr 1
  funext i j
  rw [weylTargetExponent_sub_lowPower,
    weylTargetExponent_sub_highPower]

theorem gramEquationPolynomial_eq_upperPairProduct (r : ℕ) :
    gramEquationPolynomial r =
      ∏ i : Fin (r + 1), ∏ j ∈ Finset.Ici i,
        (1 - MvPolynomial.X i * MvPolynomial.X j :
          MvPolynomial (Fin (r + 1)) ℤ) := by
  classical
  let pairs : Finset (Fin (r + 1) × Fin (r + 1)) :=
    (Finset.univ.product Finset.univ).filter (fun z => z.1 ≤ z.2)
  unfold gramEquationPolynomial
  calc
    _ = ∏ z ∈ pairs,
          (1 - MvPolynomial.X z.1 * MvPolynomial.X z.2 :
            MvPolynomial (Fin (r + 1)) ℤ) := by
          symm
          apply Finset.prod_subtype pairs
          intro z
          simp [pairs]
    _ = ∏ i ∈ (Finset.univ : Finset (Fin (r + 1))),
          ∏ j ∈ Finset.Ici i,
            (1 - MvPolynomial.X i * MvPolynomial.X j :
              MvPolynomial (Fin (r + 1)) ℤ) := by
          apply Finset.prod_finset_product pairs Finset.univ
            (fun i : Fin (r + 1) => Finset.Ici i)
          intro z
          simp [pairs]
    _ = _ := by simp

end HigherWeylQuadraticDeterminantCoefficient

namespace HigherWeylGramOrthogonalJacobiTrudi

open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherHarmonicYoung.OrthogonalDenominator
open MetricCodes.Spherical.HigherWeylBinomialDeterminant
open MetricCodes.Spherical.HigherWeylGramAlternantCoefficient
open MetricCodes.Spherical.HigherWeylReversedAlternantCoefficient
open MetricCodes.Spherical.HigherWeylQuadraticDeterminantCoefficient

theorem alternatingGramKoszulCoefficient_eq_orthogonalJacobiTrudiDimension
    {r n : ℕ} (lam : Fin (r + 1) → ℕ) :
    alternatingGramKoszulCoefficient n lam =
      orthogonalJacobiTrudiDimension n lam := by
  classical
  let B : ℕ := ∑ i : Fin (r + 1), weylTargetExponent lam i
  have hB : ∀ i, weylTargetExponent lam i ≤ B := by
    intro i
    exact Finset.single_le_sum (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ i)
  have hdenominator :
      Matrix.det (fun i j : Fin (r + 1) =>
        (MvPolynomial.X i : MvPolynomial (Fin (r + 1)) ℤ) ^
            (r - j.val) -
          (MvPolynomial.X i : MvPolynomial (Fin (r + 1)) ℤ) ^
            (r + j.val + 2)) =
        reversedWeylPolynomial r * gramEquationPolynomial r := by
    rw [gramEquationPolynomial_eq_upperPairProduct]
    exact det_orthogonal_denominator
      (fun i : Fin (r + 1) =>
        (MvPolynomial.X i : MvPolynomial (Fin (r + 1)) ℤ))
  calc
    alternatingGramKoszulCoefficient n lam =
        MvPolynomial.coeff (weylTargetExponent lam)
          ((ambientBinomialPolynomial (r := r) n B *
            gramEquationPolynomial r) * reversedWeylPolynomial r) :=
      (coeff_ambient_mul_gram_mul_reversedWeylPolynomial lam hB).symm
    _ = MvPolynomial.coeff (weylTargetExponent lam)
          (ambientBinomialPolynomial (r := r) n B *
            Matrix.det (fun i j : Fin (r + 1) =>
              (MvPolynomial.X i : MvPolynomial (Fin (r + 1)) ℤ) ^
                  (r - j.val) -
                (MvPolynomial.X i : MvPolynomial (Fin (r + 1)) ℤ) ^
                  (r + j.val + 2))) := by
      rw [hdenominator]
      congr 1
      ring
    _ = orthogonalJacobiTrudiDimension n lam :=
      coeff_ambientBinomialPolynomial_mul_orthogonalDenominator lam hB

end HigherWeylGramOrthogonalJacobiTrudi

namespace HigherWeylGeneralRowNormalization

def risingFactorProduct (M q : ℕ) : ℝ :=
  ∏ a ∈ Finset.range q, (((M + a + 1 : ℕ) : ℝ))

theorem risingFactorProduct_eq_ascFactorial (M q : ℕ) :
    risingFactorProduct M q =
      (((M + 1).ascFactorial q : ℕ) : ℝ) := by
  rw [Nat.ascFactorial_eq_prod_range]
  push_cast
  unfold risingFactorProduct
  apply Finset.prod_congr rfl
  intro a _
  simp only [Nat.cast_add, Nat.cast_one]
  ring

theorem risingFactorProduct_pos (M q : ℕ) :
    0 < risingFactorProduct M q := by
  unfold risingFactorProduct
  exact Finset.prod_pos fun a _ => by positivity

theorem factorial_mul_risingFactorProduct (M q : ℕ) :
    (M.factorial : ℝ) * risingFactorProduct M q =
      ((M + q).factorial : ℝ) := by
  rw [risingFactorProduct_eq_ascFactorial]
  exact_mod_cast Nat.factorial_mul_ascFactorial M q

theorem normalized_choose_rising
    (M k t q : ℕ) (ht : t ≤ q) :
    ((((M + k + q).choose (k + t) : ℕ) : ℝ) /
        risingFactorProduct (M + k) q) /
      ((((M + q).choose t : ℕ) : ℝ) /
        risingFactorProduct M q) =
      (((M + k).choose k : ℝ) /
        ((k + t).choose k : ℝ)) := by
  have hlarge : k + t ≤ M + k + q := by omega
  have hbase : t ≤ M + q := by omega
  have hsmall : k ≤ M + k := by omega
  have ht' : k ≤ k + t := by omega
  rw [Nat.cast_choose ℝ hlarge,
    Nat.cast_choose ℝ hbase,
    Nat.cast_choose ℝ hsmall,
    Nat.cast_choose ℝ ht']
  have hlargeSub : M + k + q - (k + t) = M + q - t := by omega
  have hsmallSub : M + k - k = M := by omega
  have htSub : k + t - k = t := by omega
  rw [hlargeSub, hsmallSub, htSub]
  have htop := factorial_mul_risingFactorProduct (M + k) q
  have hbottom := factorial_mul_risingFactorProduct M q
  have hfactorial (a : ℕ) : (a.factorial : ℝ) ≠ 0 := by positivity
  have htopDen : risingFactorProduct (M + k) q ≠ 0 :=
    (risingFactorProduct_pos (M + k) q).ne'
  have hbottomDen : risingFactorProduct M q ≠ 0 :=
    (risingFactorProduct_pos M q).ne'
  rw [← htop, ← hbottom]
  field_simp [hfactorial, htopDen, hbottomDen]

theorem normalized_choose_rising_with_linear
    (M k t q : ℕ) (ht : t ≤ q)
    (a b : ℝ) (hb : b ≠ 0) :
    (((((M + k + q).choose (k + t) : ℕ) : ℝ) * a /
        risingFactorProduct (M + k) q) /
      ((((M + q).choose t : ℕ) : ℝ) * b /
        risingFactorProduct M q)) =
      (a / b) * (((M + k).choose k : ℝ) /
        ((k + t).choose k : ℝ)) := by
  have hB : ((((M + q).choose t : ℕ) : ℝ)) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (show t ≤ M + q by omega)).ne'
  have hD : risingFactorProduct (M + k) q ≠ 0 :=
    (risingFactorProduct_pos (M + k) q).ne'
  have hD₀ : risingFactorProduct M q ≠ 0 :=
    (risingFactorProduct_pos M q).ne'
  calc
    _ = (a / b) *
        (((((M + k + q).choose (k + t) : ℕ) : ℝ) /
          risingFactorProduct (M + k) q) /
        ((((M + q).choose t : ℕ) : ℝ) /
          risingFactorProduct M q)) := by
      field_simp [hB, hD, hD₀, hb]
    _ = _ := by rw [normalized_choose_rising M k t q ht]

end HigherWeylGeneralRowNormalization

end

noncomputable section

set_option autoImplicit false

namespace HigherWeylGeneralRowFactor

open MetricCodes.Spherical.HigherHierarchy
open MetricCodes.Spherical.HigherWeylBinomialDeterminant
open MetricCodes.Spherical.HigherWeylGeneralRowNormalization

def orthogonalRowScale {r : ℕ} (n : ℕ)
    (lam : Fin (r + 1) → ℕ) (i : Fin (r + 1)) : ℝ :=
  (orthogonalCompleteSymmetricCoefficient n
      ((lam i + Weyl.rowTail i : ℕ) : ℤ) : ℝ) *
    (2 * (lam i : ℝ) + (n : ℝ) -
      2 * ((i.val + 1 : ℕ) : ℝ)) /
    risingFactorProduct (Weyl.tailLength n r i + lam i) (2 * r + 2)

theorem baselineLinear_ne_zero {r n : ℕ}
    (hn : 2 * r + 4 ≤ n) (i : Fin (r + 1)) :
    (n : ℝ) - 2 * ((i.val + 1 : ℕ) : ℝ) ≠ 0 :=
  (Weyl.linearDenominator_pos hn i).ne'

theorem orthogonalRowScale_div_zero_eq_rowFactor
    {r n : ℕ} (hn : 2 * r + 4 ≤ n)
    (lam : Fin (r + 1) → ℕ) (i : Fin (r + 1)) :
    orthogonalRowScale n lam i /
        orthogonalRowScale n (fun _ : Fin (r + 1) => 0) i =
      Weyl.rowFactor n lam i := by
  let M := Weyl.tailLength n r i
  let k := lam i
  let t := Weyl.rowTail i
  let q := 2 * r + 2
  let a : ℝ := 2 * (lam i : ℝ) + (n : ℝ) -
    2 * ((i.val + 1 : ℕ) : ℝ)
  let b : ℝ := (n : ℝ) - 2 * ((i.val + 1 : ℕ) : ℝ)
  have ht : t ≤ q := by
    dsimp [t, q]
    unfold Weyl.rowTail
    omega
  have hb : b ≠ 0 := baselineLinear_ne_zero hn i
  have hupper : M + k + q = n + (k + t) - 1 := by
    dsimp [M, k, q, t]
    unfold Weyl.tailLength Weyl.rowTail
    have hi := i.isLt
    omega
  have hbase : M + q = n + t - 1 := by
    dsimp [M, q, t]
    unfold Weyl.tailLength Weyl.rowTail
    have hi := i.isLt
    omega
  have h := normalized_choose_rising_with_linear
    M k t q ht a b hb
  rw [hupper, hbase] at h
  rw [Weyl.rowFactor_eq_binomial]
  unfold orthogonalRowScale
  simp only [orthogonalCompleteSymmetricCoefficient_nat,
    Nat.cast_zero, zero_add, mul_zero]
  simpa [M, k, t, q, a, b, Nat.add_comm, Nat.add_left_comm,
    Nat.add_assoc] using h

end HigherWeylGeneralRowFactor

end

noncomputable section

set_option autoImplicit false

open scoped BigOperators

namespace HigherWeylDescendingRowFactors

open MetricCodes.Spherical.HigherHierarchy
open MetricCodes.Spherical.HigherWeylGeneralRowNormalization

theorem descendingFactorProduct_eq_risingFactorProduct
    (M q : ℕ) :
    (∏ a ∈ Finset.range q,
      (((M + q : ℕ) : ℝ) - (a : ℝ))) =
        risingFactorProduct M q := by
  calc
    _ = ∏ a ∈ Finset.range q,
          (((M + (q - 1 - a) + 1 : ℕ) : ℝ)) := by
      apply Finset.prod_congr rfl
      intro a ha
      have ha' : a < q := Finset.mem_range.mp ha
      have hle : a ≤ M + q := by omega
      rw [← Nat.cast_sub hle]
      congr 1
      omega
    _ = ∏ a ∈ Finset.range q,
          (((M + a + 1 : ℕ) : ℝ)) :=
      Finset.prod_range_reflect
        (fun a : ℕ => (((M + a + 1 : ℕ) : ℝ))) q
    _ = _ := rfl

theorem descendingRowFactors_eq_risingFactorProduct
    {r n : ℕ} (hn : 2 * r + 4 ≤ n)
    (lam : Fin (r + 1) → ℕ) (i : Fin (r + 1)) :
    (∏ a ∈ Finset.range (2 * r + 2),
      ((n : ℝ) + (lam i : ℝ) - (i.val : ℝ) + (r : ℝ) - 1 -
        (a : ℝ))) =
      risingFactorProduct (Weyl.tailLength n r i + lam i)
        (2 * r + 2) := by
  let M := Weyl.tailLength n r i + lam i
  let q := 2 * r + 2
  have hi := i.isLt
  have htail : i.val + r + 3 ≤ n := by omega
  have htop : M + q = n + lam i + r - i.val - 1 := by
    dsimp [M, q]
    unfold Weyl.tailLength
    omega
  calc
    _ = ∏ a ∈ Finset.range q,
          (((M + q : ℕ) : ℝ) - (a : ℝ)) := by
      apply Finset.prod_congr rfl
      intro a _
      rw [htop]
      rw [Nat.cast_sub (show 1 ≤ n + lam i + r - i.val by omega),
        Nat.cast_sub (show i.val ≤ n + lam i + r by omega)]
      push_cast
      ring
    _ = risingFactorProduct M q :=
      descendingFactorProduct_eq_risingFactorProduct M q
    _ = _ := rfl

end HigherWeylDescendingRowFactors

end

section

set_option autoImplicit false

namespace HigherWeylShiftedSquarePairNormalization

open MetricCodes.Spherical.HigherHierarchy

theorem shifted_square_pair_ratio_eq_pairFactor
    {r n : ℕ} (hn : 2 * r + 4 ≤ n)
    (lam : Fin (r + 1) → ℕ)
    {i j : Fin (r + 1)} (hij : i < j) :
    ((((lam i : ℝ) - (i.val : ℝ)) *
          (((lam i : ℝ) - (i.val : ℝ)) + (n : ℝ) - 2) -
        ((lam j : ℝ) - (j.val : ℝ)) *
          (((lam j : ℝ) - (j.val : ℝ)) + (n : ℝ) - 2)) /
      (((-(i.val : ℝ)) * ((-(i.val : ℝ)) + (n : ℝ) - 2)) -
        ((-(j.val : ℝ)) * ((-(j.val : ℝ)) + (n : ℝ) - 2)))) =
      Weyl.pairFactor n lam i j := by
  have hindex : (j.val : ℝ) - (i.val : ℝ) ≠ 0 := by
    have hlt : (i.val : ℝ) < (j.val : ℝ) := by
      exact_mod_cast hij
    linarith
  have hsum : (n : ℝ) - (i.val : ℝ) - (j.val : ℝ) - 2 ≠ 0 :=
    (Weyl.sumDenominator_pos hn i j).ne'
  have hbase :
      ((-(i.val : ℝ)) * ((-(i.val : ℝ)) + (n : ℝ) - 2)) -
        ((-(j.val : ℝ)) * ((-(j.val : ℝ)) + (n : ℝ) - 2)) =
      ((j.val : ℝ) - (i.val : ℝ)) *
        ((n : ℝ) - (i.val : ℝ) - (j.val : ℝ) - 2) := by
    ring
  rw [hbase]
  unfold Weyl.pairFactor
  field_simp [hindex, hsum]
  <;> ring

end HigherWeylShiftedSquarePairNormalization

end

noncomputable section

set_option autoImplicit false

open scoped BigOperators

namespace HigherWeylAllRankCommonInvariantPolynomial

open Polynomial

def commonInvariantPolynomial (n : ℝ) (r k : ℕ) : Polynomial ℝ :=
  ∏ q ∈ Finset.range k,
    (X + C (((r : ℝ) - (q : ℝ)) * (n - (r : ℝ) - 2 + (q : ℝ))))

theorem commonInvariantPolynomial_natDegree (n : ℝ) (r k : ℕ) :
    (commonInvariantPolynomial n r k).natDegree = k := by
  classical
  unfold commonInvariantPolynomial
  rw [Polynomial.natDegree_prod_of_monic]
  · calc
      _ = ∑ _q ∈ Finset.range k, 1 := by
        apply Finset.sum_congr rfl
        intro q hq
        exact Polynomial.natDegree_X_add_C _
      _ = k := by simp
  · intro q hq
    exact Polynomial.monic_X_add_C _

theorem commonInvariantPolynomial_eval (n z : ℝ) (r k : ℕ) :
    (commonInvariantPolynomial n r k).eval (z * (z + n - 2)) =
      (∏ q ∈ Finset.range k, (z + (r : ℝ) - (q : ℝ))) *
        (∏ q ∈ Finset.range k,
          (n + z - (r : ℝ) - 2 + (q : ℝ))) := by
  classical
  unfold commonInvariantPolynomial
  simp_rw [Polynomial.eval_prod, Polynomial.eval_add,
    Polynomial.eval_X, Polynomial.eval_C]
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro q hq
  ring

theorem commonInvariantPolynomial_mul_natDegree_le
    (n : ℝ) (r j : ℕ) (hj : j ≤ r)
    (p : Polynomial ℝ) (hp : p.natDegree ≤ j) :
    (commonInvariantPolynomial n r (r - j) * p).natDegree ≤ r := by
  calc
    _ ≤ (commonInvariantPolynomial n r (r - j)).natDegree +
        p.natDegree := Polynomial.natDegree_mul_le
    _ ≤ (r - j) + j := by
      rw [commonInvariantPolynomial_natDegree]
      omega
    _ = r := Nat.sub_add_cancel hj

end HigherWeylAllRankCommonInvariantPolynomial

namespace HigherWeylMiddleProductClosedForm

def middleProducts (n z : ℝ) : ℕ → (ℝ × ℝ)
  | 0 => ((n + z - 2) * (n + z - 1), (z - 1) * z)
  | j + 1 =>
      ((middleProducts n z j).1 *
          ((n + z - (j : ℝ) - 3) * (n + z + (j : ℝ))),
       (middleProducts n z j).2 *
          ((z - (j : ℝ) - 2) * (z + (j : ℝ) + 1)))

def centeredProduct (x : ℝ) (j : ℕ) : ℝ :=
  ∏ s ∈ Finset.range (2 * j + 2),
    (x + (j : ℝ) - (s : ℝ))

@[simp] theorem centeredProduct_zero (x : ℝ) :
    centeredProduct x 0 = (x - 1) * x := by
  norm_num [centeredProduct, Finset.prod_range_succ]
  ring

theorem centeredProduct_succ (x : ℝ) (j : ℕ) :
    centeredProduct x (j + 1) =
      centeredProduct x j *
        ((x - (j : ℝ) - 2) * (x + (j : ℝ) + 1)) := by
  let f : ℕ → ℝ := fun s => x + (j : ℝ) + 1 - (s : ℝ)
  have hshift :
      (∏ s ∈ Finset.range (2 * j + 2), f (s + 1)) =
        centeredProduct x j := by
    unfold centeredProduct
    apply Finset.prod_congr rfl
    intro s _
    simp [f, Nat.cast_add]
  change
    (∏ s ∈ Finset.range (2 * (j + 1) + 2),
      (x + ((j + 1 : ℕ) : ℝ) - (s : ℝ))) =
      centeredProduct x j *
        ((x - (j : ℝ) - 2) * (x + (j : ℝ) + 1))
  have hlen : 2 * (j + 1) + 2 = (2 * j + 3) + 1 := by omega
  rw [hlen]
  have hfactor :
      (fun s : ℕ => x + ((j + 1 : ℕ) : ℝ) - (s : ℝ)) = f := by
    funext s
    simp [f, Nat.cast_add]
    ring
  rw [hfactor, Finset.prod_range_succ' f (2 * j + 3)]
  have hmid : 2 * j + 3 = (2 * j + 2) + 1 := by omega
  rw [hmid, Finset.prod_range_succ
    (fun s : ℕ => f (s + 1)) (2 * j + 2), hshift]
  simp [f, Nat.cast_add, Nat.cast_mul]
  ring

theorem middleProducts_fst_eq_centeredProduct
    (n z : ℝ) (j : ℕ) :
    (middleProducts n z j).1 =
      centeredProduct (n + z - 1) j := by
  induction j with
  | zero =>
      rw [middleProducts, centeredProduct_zero]
      ring
  | succ j ih =>
      rw [middleProducts, ih, centeredProduct_succ]
      ring

theorem middleProducts_snd_eq_centeredProduct
    (n z : ℝ) (j : ℕ) :
    (middleProducts n z j).2 = centeredProduct z j := by
  induction j with
  | zero => simp [middleProducts]
  | succ j ih =>
      rw [middleProducts, ih, centeredProduct_succ]

theorem middleProducts_fst_eq_prod
    (n z : ℝ) (j : ℕ) :
    (middleProducts n z j).1 =
      ∏ s ∈ Finset.range (2 * j + 2),
        (n + z + (j : ℝ) - 1 - (s : ℝ)) := by
  rw [middleProducts_fst_eq_centeredProduct]
  unfold centeredProduct
  apply Finset.prod_congr rfl
  intro s _
  ring

theorem middleProducts_snd_eq_prod
    (n z : ℝ) (j : ℕ) :
    (middleProducts n z j).2 =
      ∏ s ∈ Finset.range (2 * j + 2),
        (z + (j : ℝ) - (s : ℝ)) := by
  rw [middleProducts_snd_eq_centeredProduct]
  rfl

end HigherWeylMiddleProductClosedForm

namespace HigherWeylAllRankReflectedPrefixSuffixFactor

open MetricCodes.Spherical.HigherWeylAllRankCommonInvariantPolynomial
open MetricCodes.Spherical.HigherWeylMiddleProductClosedForm

theorem prod_prefix_suffix_sub_factor
    {R : Type*} [CommRing R] (f d : ℕ → R) (k m : ℕ) :
    (∏ q ∈ Finset.range k, f q) *
        (∏ q ∈ Finset.range (m + k), d (k + q)) -
      (∏ q ∈ Finset.range (k + m), f q) *
        (∏ q ∈ Finset.range k, d (k + m + q)) =
      (∏ q ∈ Finset.range k, f q) *
        (∏ q ∈ Finset.range k, d (k + m + q)) *
        ((∏ q ∈ Finset.range m, d (k + q)) -
          (∏ q ∈ Finset.range m, f (k + q))) := by
  rw [Finset.prod_range_add (fun q => d (k + q)) m k,
    Finset.prod_range_add f k m]
  simp only [add_assoc]
  ring

theorem orthogonal_reflected_prefix_suffix_factor
    (n z : ℝ) (r j : ℕ) (hj : j ≤ r) :
    ((∏ q ∈ Finset.range (r - j),
        (z + (r : ℝ) - (q : ℝ))) *
      (∏ q ∈ Finset.range (2 * r + 2 - (r - j)),
        (n + z + (r : ℝ) - 1 - ((r - j + q : ℕ) : ℝ))) -
     (∏ q ∈ Finset.range (r + j + 2),
        (z + (r : ℝ) - (q : ℝ))) *
      (∏ q ∈ Finset.range (2 * r + 2 - (r + j + 2)),
        (n + z + (r : ℝ) - 1 - ((r + j + 2 + q : ℕ) : ℝ)))) =
      ((∏ q ∈ Finset.range (r - j),
          (z + (r : ℝ) - (q : ℝ))) *
        (∏ q ∈ Finset.range (r - j),
          (n + z - (r : ℝ) - 2 + (q : ℝ)))) *
      ((∏ q ∈ Finset.range (2 * j + 2),
          (n + z + (j : ℝ) - 1 - (q : ℝ))) -
        (∏ q ∈ Finset.range (2 * j + 2),
          (z + (j : ℝ) - (q : ℝ)))) := by
  let k := r - j
  let m := 2 * j + 2
  have hcast : (k : ℝ) = (r : ℝ) - (j : ℝ) := by
    dsimp [k]
    rw [Nat.cast_sub hj]
  have hlen₁ : 2 * r + 2 - (r - j) = m + k := by
    dsimp [m, k]
    omega
  have hlen₂ : r + j + 2 = k + m := by
    dsimp [m, k]
    omega
  have hlen₃ : 2 * r + 2 - (r + j + 2) = k := by
    dsimp [k]
    omega
  have houter :
      (∏ q ∈ Finset.range k,
        (n + z + (r : ℝ) - 1 - ((k + m + q : ℕ) : ℝ))) =
      (∏ q ∈ Finset.range k,
        (n + z - (r : ℝ) - 2 + (q : ℝ))) := by
    calc
      _ = ∏ q ∈ Finset.range k,
          (n + z - (r : ℝ) - 2 + ((k - 1 - q : ℕ) : ℝ)) := by
        apply Finset.prod_congr rfl
        intro q hq
        have hqk : q < k := Finset.mem_range.mp hq
        have hsub : ((k - 1 - q : ℕ) : ℝ) =
            (k : ℝ) - 1 - q := by
          rw [Nat.cast_sub (show q ≤ k - 1 by omega),
            Nat.cast_sub (show 1 ≤ k by omega)]
          norm_num
        rw [hsub]
        dsimp [m]
        push_cast
        rw [hcast]
        ring
      _ = _ := Finset.prod_range_reflect
        (fun q : ℕ => n + z - (r : ℝ) - 2 + (q : ℝ)) k
  have hmiddleD :
      (∏ q ∈ Finset.range m,
        (n + z + (r : ℝ) - 1 - ((k + q : ℕ) : ℝ))) =
      (∏ q ∈ Finset.range m,
        (n + z + (j : ℝ) - 1 - (q : ℝ))) := by
    apply Finset.prod_congr rfl
    intro q hq
    push_cast
    rw [hcast]
    ring
  have hmiddleF :
      (∏ q ∈ Finset.range m,
        (z + (r : ℝ) - ((k + q : ℕ) : ℝ))) =
      (∏ q ∈ Finset.range m,
        (z + (j : ℝ) - (q : ℝ))) := by
    apply Finset.prod_congr rfl
    intro q hq
    push_cast
    rw [hcast]
    ring
  rw [hlen₃, hlen₁, hlen₂]
  change
    (∏ q ∈ Finset.range k, (z + (r : ℝ) - (q : ℝ))) *
        (∏ q ∈ Finset.range (m + k),
          (n + z + (r : ℝ) - 1 - ((k + q : ℕ) : ℝ))) -
      (∏ q ∈ Finset.range (k + m),
        (z + (r : ℝ) - (q : ℝ))) *
        (∏ q ∈ Finset.range k,
          (n + z + (r : ℝ) - 1 - ((k + m + q : ℕ) : ℝ))) = _
  rw [prod_prefix_suffix_sub_factor
    (fun q => z + (r : ℝ) - (q : ℝ))
    (fun q => n + z + (r : ℝ) - 1 - (q : ℝ)) k m,
    houter, hmiddleD, hmiddleF]

theorem orthogonal_reflected_prefix_suffix_eq_invariant_middle
    (n z : ℝ) (r j : ℕ) (hj : j ≤ r) :
    ((∏ q ∈ Finset.range (r - j),
        (z + (r : ℝ) - (q : ℝ))) *
      (∏ q ∈ Finset.range (2 * r + 2 - (r - j)),
        (n + z + (r : ℝ) - 1 - ((r - j + q : ℕ) : ℝ))) -
     (∏ q ∈ Finset.range (r + j + 2),
        (z + (r : ℝ) - (q : ℝ))) *
      (∏ q ∈ Finset.range (2 * r + 2 - (r + j + 2)),
        (n + z + (r : ℝ) - 1 - ((r + j + 2 + q : ℕ) : ℝ)))) =
      (commonInvariantPolynomial n r (r - j)).eval
          (z * (z + n - 2)) *
        ((middleProducts n z j).1 -
          (middleProducts n z j).2) := by
  rw [orthogonal_reflected_prefix_suffix_factor n z r j hj,
    commonInvariantPolynomial_eval,
    middleProducts_fst_eq_prod,
    middleProducts_snd_eq_prod]

end HigherWeylAllRankReflectedPrefixSuffixFactor

namespace HigherWeylAllRankJacobiTrudiWeylEvaluation

open MetricCodes.Spherical.HigherWeylBinomialDeterminant
open MetricCodes.Spherical.HigherWeylShiftedSquarePairNormalization
open MetricCodes.Spherical.HigherWeylGeneralRowFactor
open MetricCodes.Spherical.HigherWeylGeneralRowNormalization
open MetricCodes.Spherical.HigherWeylDescendingRowFactors
open MetricCodes.Spherical.HigherWeylAllRankCommonInvariantPolynomial
open MetricCodes.Spherical.HigherWeylAllRankReflectedPrefixSuffixFactor
open MetricCodes.Spherical.HigherWeylMiddleProductClosedForm
open MetricCodes.Spherical.HigherHierarchy

theorem orthogonalCompleteSymmetricCoefficient_succ
    {n : ℕ} (hn : 0 < n) (k : ℤ) :
    (k + 1) * orthogonalCompleteSymmetricCoefficient n (k + 1) =
      ((n : ℤ) + k) * orthogonalCompleteSymmetricCoefficient n k := by
  by_cases hk : 0 ≤ k
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hk
    rw [show (m : ℤ) + 1 = ((m + 1 : ℕ) : ℤ) by omega,
      orthogonalCompleteSymmetricCoefficient_nat,
      orthogonalCompleteSymmetricCoefficient_nat]
    have h := Nat.add_one_mul_choose_eq (n + m - 1) m
    have hfirst : n + m - 1 + 1 = n + m := by omega
    have hsecond : n + (m + 1) - 1 = n + m := by omega
    rw [hfirst] at h
    rw [hsecond]
    have h' := h.symm
    rw [Nat.mul_comm] at h'
    exact_mod_cast h'
  · have hkneg : k < 0 := lt_of_not_ge hk
    by_cases hnext : k + 1 = 0
    · rw [hnext]
      simp [orthogonalCompleteSymmetricCoefficient,
        not_le.mpr hkneg]
    · have hnextneg : k + 1 < 0 := by omega
      rw [orthogonalCompleteSymmetricCoefficient_of_neg n hkneg,
        orthogonalCompleteSymmetricCoefficient_of_neg n hnextneg]
      ring

theorem orthogonalCompleteSymmetricCoefficient_descend
    {n : ℕ} (hn : 0 < n) (z : ℤ) (r k : ℕ) :
    (∏ q ∈ Finset.range k,
      ((n : ℤ) + z + (r : ℤ) - 1 - (q : ℤ))) *
        orthogonalCompleteSymmetricCoefficient n
          (z + (r : ℤ) - (k : ℤ)) =
      (∏ q ∈ Finset.range k,
        (z + (r : ℤ) - (q : ℤ))) *
          orthogonalCompleteSymmetricCoefficient n
            (z + (r : ℤ)) := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Finset.prod_range_succ, Finset.prod_range_succ]
      have hstep :
          ((n : ℤ) + z + (r : ℤ) - 1 - (k : ℤ)) *
              orthogonalCompleteSymmetricCoefficient n
                (z + (r : ℤ) - ((k + 1 : ℕ) : ℤ)) =
            (z + (r : ℤ) - (k : ℤ)) *
              orthogonalCompleteSymmetricCoefficient n
                (z + (r : ℤ) - (k : ℤ)) := by
        convert (orthogonalCompleteSymmetricCoefficient_succ hn
          (z + (r : ℤ) - (k : ℤ) - 1)).symm using 1 <;>
          push_cast <;> ring_nf
      calc
        _ = (∏ q ∈ Finset.range k,
            ((n : ℤ) + z + (r : ℤ) - 1 - (q : ℤ))) *
              (((n : ℤ) + z + (r : ℤ) - 1 - (k : ℤ)) *
                orthogonalCompleteSymmetricCoefficient n
                  (z + (r : ℤ) - ((k + 1 : ℕ) : ℤ))) := by ring
        _ = (∏ q ∈ Finset.range k,
            ((n : ℤ) + z + (r : ℤ) - 1 - (q : ℤ))) *
              ((z + (r : ℤ) - (k : ℤ)) *
                orthogonalCompleteSymmetricCoefficient n
                  (z + (r : ℤ) - (k : ℤ))) := by rw [hstep]
        _ = (z + (r : ℤ) - (k : ℤ)) *
              ((∏ q ∈ Finset.range k,
                ((n : ℤ) + z + (r : ℤ) - 1 - (q : ℤ))) *
                orthogonalCompleteSymmetricCoefficient n
                  (z + (r : ℤ) - (k : ℤ))) := by ring
        _ = (z + (r : ℤ) - (k : ℤ)) *
              ((∏ q ∈ Finset.range k,
                (z + (r : ℤ) - (q : ℤ))) *
                orthogonalCompleteSymmetricCoefficient n
                  (z + (r : ℤ))) := by rw [ih]
        _ = _ := by ring

theorem orthogonalCompleteSymmetricCoefficient_descend_commonDenominator
    {n : ℕ} (hn : 0 < n) (z : ℤ) (r L k : ℕ) (hk : k ≤ L) :
    (∏ q ∈ Finset.range L,
      ((n : ℤ) + z + (r : ℤ) - 1 - (q : ℤ))) *
        orthogonalCompleteSymmetricCoefficient n
          (z + (r : ℤ) - (k : ℤ)) =
      orthogonalCompleteSymmetricCoefficient n (z + (r : ℤ)) *
        (∏ q ∈ Finset.range k,
          (z + (r : ℤ) - (q : ℤ))) *
        (∏ q ∈ Finset.range (L - k),
          ((n : ℤ) + z + (r : ℤ) - 1 - ((k + q : ℕ) : ℤ))) := by
  have hsplit :
      (∏ q ∈ Finset.range L,
        ((n : ℤ) + z + (r : ℤ) - 1 - (q : ℤ))) =
        (∏ q ∈ Finset.range k,
          ((n : ℤ) + z + (r : ℤ) - 1 - (q : ℤ))) *
        (∏ q ∈ Finset.range (L - k),
          ((n : ℤ) + z + (r : ℤ) - 1 - ((k + q : ℕ) : ℤ))) := by
    convert Finset.prod_range_add
      (fun q : ℕ => ((n : ℤ) + z + (r : ℤ) - 1 - (q : ℤ)))
      k (L - k) using 1 <;>
      simp [Nat.add_sub_of_le hk]
  rw [hsplit]
  have hdesc := orthogonalCompleteSymmetricCoefficient_descend
    hn z r k
  linear_combination
    (∏ q ∈ Finset.range (L - k),
      ((n : ℤ) + z + (r : ℤ) - 1 - ((k + q : ℕ) : ℤ))) * hdesc

theorem orthogonalCompleteSymmetricCoefficient_descend_commonDenominator_sub
    {n : ℕ} (hn : 0 < n) (z : ℤ) (r L k₁ k₂ : ℕ)
    (hk₁ : k₁ ≤ L) (hk₂ : k₂ ≤ L) :
    (∏ q ∈ Finset.range L,
      ((n : ℤ) + z + (r : ℤ) - 1 - (q : ℤ))) *
        (orthogonalCompleteSymmetricCoefficient n
          (z + (r : ℤ) - (k₁ : ℤ)) -
         orthogonalCompleteSymmetricCoefficient n
          (z + (r : ℤ) - (k₂ : ℤ))) =
      orthogonalCompleteSymmetricCoefficient n (z + (r : ℤ)) *
        ((∏ q ∈ Finset.range k₁,
            (z + (r : ℤ) - (q : ℤ))) *
          (∏ q ∈ Finset.range (L - k₁),
            ((n : ℤ) + z + (r : ℤ) - 1 - ((k₁ + q : ℕ) : ℤ))) -
         (∏ q ∈ Finset.range k₂,
            (z + (r : ℤ) - (q : ℤ))) *
          (∏ q ∈ Finset.range (L - k₂),
            ((n : ℤ) + z + (r : ℤ) - 1 - ((k₂ + q : ℕ) : ℤ)))) := by
  have h₁ := orthogonalCompleteSymmetricCoefficient_descend_commonDenominator
    hn z r L k₁ hk₁
  have h₂ := orthogonalCompleteSymmetricCoefficient_descend_commonDenominator
    hn z r L k₂ hk₂
  linear_combination h₁ - h₂

theorem orthogonalCompleteSymmetricCoefficient_reflected_commonDenominator
    {n : ℕ} (hn : 0 < n) (z : ℤ) (r j : ℕ) (hj : j ≤ r) :
    (∏ q ∈ Finset.range (2 * r + 2),
      ((n : ℤ) + z + (r : ℤ) - 1 - (q : ℤ))) *
        (orthogonalCompleteSymmetricCoefficient n (z + (j : ℤ)) -
         orthogonalCompleteSymmetricCoefficient n (z - (j : ℤ) - 2)) =
      orthogonalCompleteSymmetricCoefficient n (z + (r : ℤ)) *
        ((∏ q ∈ Finset.range (r - j),
            (z + (r : ℤ) - (q : ℤ))) *
          (∏ q ∈ Finset.range (2 * r + 2 - (r - j)),
            ((n : ℤ) + z + (r : ℤ) - 1 -
              ((r - j + q : ℕ) : ℤ))) -
         (∏ q ∈ Finset.range (r + j + 2),
            (z + (r : ℤ) - (q : ℤ))) *
          (∏ q ∈ Finset.range (2 * r + 2 - (r + j + 2)),
            ((n : ℤ) + z + (r : ℤ) - 1 -
              ((r + j + 2 + q : ℕ) : ℤ)))) := by
  have hfirst : r - j ≤ 2 * r + 2 := by omega
  have hsecond : r + j + 2 ≤ 2 * r + 2 := by omega
  have hindex₁ : z + (r : ℤ) - ((r - j : ℕ) : ℤ) =
      z + (j : ℤ) := by
    rw [Nat.cast_sub hj]
    ring
  have hindex₂ : z + (r : ℤ) - ((r + j + 2 : ℕ) : ℤ) =
      z - (j : ℤ) - 2 := by
    push_cast
    ring
  have h := orthogonalCompleteSymmetricCoefficient_descend_commonDenominator_sub
    hn z r (2 * r + 2) (r - j) (r + j + 2) hfirst hsecond
  rw [hindex₁, hindex₂] at h
  exact h

theorem orthogonalJacobiTrudiDimension_zero
    {r n : ℕ} :
    orthogonalJacobiTrudiDimension n
      (fun _ : Fin (r + 1) => 0) = 1 := by
  classical
  have hupper :
      (orthogonalJacobiTrudiMatrix n
        (fun _ : Fin (r + 1) => 0)).BlockTriangular id := by
    intro i j hij
    change
      orthogonalCompleteSymmetricCoefficient n
          ((0 : ℤ) - (i.val : ℤ) + (j.val : ℤ)) -
        orthogonalCompleteSymmetricCoefficient n
          ((0 : ℤ) - (i.val : ℤ) - (j.val : ℤ) - 2) = 0
    have hji : j.val < i.val := hij
    have hfirst : (0 : ℤ) - (i.val : ℤ) + (j.val : ℤ) < 0 := by
      omega
    have hsecond :
        (0 : ℤ) - (i.val : ℤ) - (j.val : ℤ) - 2 < 0 := by
      omega
    rw [orthogonalCompleteSymmetricCoefficient_of_neg n hfirst,
      orthogonalCompleteSymmetricCoefficient_of_neg n hsecond]
    ring
  unfold orthogonalJacobiTrudiDimension
  rw [Matrix.det_of_upperTriangular hupper]
  apply Finset.prod_eq_one
  intro i _
  change
    orthogonalCompleteSymmetricCoefficient n
        ((0 : ℤ) - (i.val : ℤ) + (i.val : ℤ)) -
      orthogonalCompleteSymmetricCoefficient n
        ((0 : ℤ) - (i.val : ℤ) - (i.val : ℤ) - 2) = 1
  have hneg : (0 : ℤ) - (i.val : ℤ) - (i.val : ℤ) - 2 < 0 := by
    omega
  rw [orthogonalCompleteSymmetricCoefficient_of_neg n hneg]
  norm_num [orthogonalCompleteSymmetricCoefficient]

def middlePolynomials (n : ℝ) : ℕ → (Polynomial ℝ × Polynomial ℝ)
  | 0 =>
      (Polynomial.C (n - 1),
        Polynomial.C 2 * Polynomial.X +
          Polynomial.C ((n - 2) * (n - 1)))
  | j + 1 =>
      let q := (middlePolynomials n j).1
      let s := (middlePolynomials n j).2
      let a := Polynomial.X + Polynomial.C ((n ^ 2 - 3 * n -
        2 * (j : ℝ) ^ 2 - 6 * (j : ℝ) - 2) / 2)
      (a * q + Polynomial.C ((n - 1) / 2) * s,
        Polynomial.C ((n - 1) / 2) *
          (Polynomial.C 4 * Polynomial.X +
            Polynomial.C ((n - 2) ^ 2)) * q + a * s)

theorem middleProducts_sub_add (n z : ℝ) (j : ℕ) :
    (middleProducts n z j).1 - (middleProducts n z j).2 =
        (2 * z + n - 2) *
          (middlePolynomials n j).1.eval (z * (z + n - 2)) ∧
      (middleProducts n z j).1 + (middleProducts n z j).2 =
        (middlePolynomials n j).2.eval (z * (z + n - 2)) := by
  induction j with
  | zero =>
      simp [middleProducts, middlePolynomials]
      constructor <;> ring
  | succ j ih =>
      simp only [middleProducts, middlePolynomials,
        Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_X]
      constructor
      · linear_combination
          (((n + z - (j : ℝ) - 3) * (n + z + (j : ℝ)) +
              ((z - (j : ℝ) - 2) * (z + (j : ℝ) + 1))) / 2) * ih.1 +
            (((n + z - (j : ℝ) - 3) * (n + z + (j : ℝ)) -
              ((z - (j : ℝ) - 2) * (z + (j : ℝ) + 1))) / 2) * ih.2
      · linear_combination
          (((n + z - (j : ℝ) - 3) * (n + z + (j : ℝ)) -
              ((z - (j : ℝ) - 2) * (z + (j : ℝ) + 1))) / 2) * ih.1 +
            (((n + z - (j : ℝ) - 3) * (n + z + (j : ℝ)) +
              ((z - (j : ℝ) - 2) * (z + (j : ℝ) + 1))) / 2) * ih.2

theorem middlePolynomials_natDegree (n : ℝ) (j : ℕ) :
    (middlePolynomials n j).1.natDegree ≤ j ∧
      (middlePolynomials n j).2.natDegree ≤ j + 1 := by
  induction j with
  | zero =>
      change (Polynomial.C (n - 1)).natDegree ≤ 0 ∧
        (Polynomial.C 2 * Polynomial.X +
          Polynomial.C ((n - 2) * (n - 1))).natDegree ≤ 1
      constructor
      · exact (Polynomial.natDegree_C (n - 1)).le
      · apply (Polynomial.natDegree_add_le _ _).trans
        apply max_le
        · exact (Polynomial.natDegree_C_mul_le 2 Polynomial.X).trans
            (by rw [Polynomial.natDegree_X])
        · rw [Polynomial.natDegree_C]
          omega
  | succ j ih =>
      simp only [middlePolynomials]
      constructor
      · calc
          _ ≤ max
              ((Polynomial.X + Polynomial.C ((n ^ 2 - 3 * n -
                2 * (j : ℝ) ^ 2 - 6 * (j : ℝ) - 2) / 2)) *
                  (middlePolynomials n j).1).natDegree
              (Polynomial.C ((n - 1) / 2) *
                (middlePolynomials n j).2).natDegree :=
            Polynomial.natDegree_add_le _ _
          _ ≤ j + 1 := by
            apply max_le
            · calc
                _ ≤ (Polynomial.X + Polynomial.C ((n ^ 2 - 3 * n -
                  2 * (j : ℝ) ^ 2 - 6 * (j : ℝ) - 2) / 2)).natDegree +
                    (middlePolynomials n j).1.natDegree :=
                  Polynomial.natDegree_mul_le
                _ ≤ 1 + j := by
                  have ha : (Polynomial.X + Polynomial.C ((n ^ 2 - 3 * n -
                      2 * (j : ℝ) ^ 2 - 6 * (j : ℝ) - 2) / 2)).natDegree ≤ 1 := by
                    exact (Polynomial.natDegree_add_le _ _).trans
                      (by simp)
                  omega
                _ = j + 1 := by omega
            · exact (Polynomial.natDegree_C_mul_le _ _).trans ih.2
      · calc
          _ ≤ max
              (Polynomial.C ((n - 1) / 2) *
                (Polynomial.C 4 * Polynomial.X +
                  Polynomial.C ((n - 2) ^ 2)) *
                (middlePolynomials n j).1).natDegree
              ((Polynomial.X + Polynomial.C ((n ^ 2 - 3 * n -
                2 * (j : ℝ) ^ 2 - 6 * (j : ℝ) - 2) / 2)) *
                (middlePolynomials n j).2).natDegree :=
            Polynomial.natDegree_add_le _ _
          _ ≤ j + 1 + 1 := by
            apply max_le
            · calc
                _ ≤ (Polynomial.C ((n - 1) / 2) *
                  (Polynomial.C 4 * Polynomial.X +
                    Polynomial.C ((n - 2) ^ 2))).natDegree +
                    (middlePolynomials n j).1.natDegree :=
                  Polynomial.natDegree_mul_le
                _ ≤ 1 + j := by
                  have ha : (Polynomial.C ((n - 1) / 2) *
                      (Polynomial.C 4 * Polynomial.X +
                        Polynomial.C ((n - 2) ^ 2))).natDegree ≤ 1 := by
                    apply (Polynomial.natDegree_C_mul_le _ _).trans
                    exact (Polynomial.natDegree_add_le _ _).trans
                      (by simp)
                  omega
                _ ≤ j + 1 + 1 := by omega
            · calc
                _ ≤ (Polynomial.X + Polynomial.C ((n ^ 2 - 3 * n -
                  2 * (j : ℝ) ^ 2 - 6 * (j : ℝ) - 2) / 2)).natDegree +
                    (middlePolynomials n j).2.natDegree :=
                  Polynomial.natDegree_mul_le
                _ ≤ 1 + (j + 1) := by
                  have ha : (Polynomial.X + Polynomial.C ((n ^ 2 - 3 * n -
                      2 * (j : ℝ) ^ 2 - 6 * (j : ℝ) - 2) / 2)).natDegree ≤ 1 := by
                    exact (Polynomial.natDegree_add_le _ _).trans
                      (by simp)
                  omega
                _ = j + 1 + 1 := by omega

def orthogonalColumnPolynomial (n : ℝ) (r : ℕ)
    (j : Fin (r + 1)) : Polynomial ℝ :=
  commonInvariantPolynomial n r (r - j.val) *
    (middlePolynomials n j.val).1

theorem orthogonalColumnPolynomial_natDegree_le
    (n : ℝ) (r : ℕ) (j : Fin (r + 1)) :
    (orthogonalColumnPolynomial n r j).natDegree ≤ r := by
  unfold orthogonalColumnPolynomial
  apply commonInvariantPolynomial_mul_natDegree_le
  · omega
  · exact (middlePolynomials_natDegree n j.val).1

def shiftedSquare {r : ℕ} (n : ℕ)
    (lam : Fin (r + 1) → ℕ) (i : Fin (r + 1)) : ℝ :=
  ((lam i : ℝ) - (i.val : ℝ)) *
    (((lam i : ℝ) - (i.val : ℝ)) + (n : ℝ) - 2)

theorem eval_matrixOfPolynomials_fixedRank
    {r : ℕ} (v : Fin (r + 1) → ℝ)
    (p : Fin (r + 1) → Polynomial ℝ)
    (hdegree : ∀ j, (p j).natDegree ≤ r) :
    Matrix.of (fun i j : Fin (r + 1) => (p j).eval (v i)) =
      Matrix.vandermonde v *
        Matrix.of (fun i j : Fin (r + 1) => (p j).coeff i.val) := by
  classical
  ext i j
  simp_rw [Matrix.mul_apply, Polynomial.eval, Matrix.of_apply,
    Polynomial.eval₂_eq_sum]
  simp only [Matrix.vandermonde]
  have hsupp : (p j).support ⊆ Finset.range (r + 1) :=
    Polynomial.supp_subset_range
      (Nat.lt_of_le_of_lt (hdegree j) (Nat.lt_succ_self r))
  rw [Polynomial.sum_eq_of_subset _ (fun k => zero_mul ((v i) ^ k)) hsupp,
    ← Fin.sum_univ_eq_sum_range]
  congr
  ext k
  rw [mul_comm, Matrix.of_apply, RingHom.id_apply]

theorem det_shiftedSquare_evaluation_div_zero_of_degree_le
    {r n : ℕ} (hn : 2 * r + 4 ≤ n)
    (lam : Fin (r + 1) → ℕ)
    (p : Fin (r + 1) → Polynomial ℝ)
    (hdegree : ∀ j, (p j).natDegree ≤ r)
    (hzero : Matrix.det (fun i j : Fin (r + 1) =>
      (p j).eval
        (shiftedSquare n (fun _ : Fin (r + 1) => 0) i)) ≠ 0) :
    Matrix.det (fun i j : Fin (r + 1) =>
        (p j).eval (shiftedSquare n lam i)) /
      Matrix.det (fun i j : Fin (r + 1) =>
        (p j).eval
          (shiftedSquare n (fun _ : Fin (r + 1) => 0) i)) =
      ∏ i : Fin (r + 1), ∏ j ∈ Finset.Ioi i,
        Weyl.pairFactor n lam i j := by
  classical
  let C : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ :=
    Matrix.of (fun i j : Fin (r + 1) => (p j).coeff i.val)
  have heval (v : Fin (r + 1) → ℝ) :
      Matrix.det (fun i j : Fin (r + 1) => (p j).eval (v i)) =
        (Matrix.vandermonde v).det * C.det := by
    change
      (Matrix.of (fun i j : Fin (r + 1) => (p j).eval (v i))).det = _
    rw [eval_matrixOfPolynomials_fixedRank v p hdegree,
      Matrix.det_mul]
  have hC : C.det ≠ 0 := by
    intro h
    apply hzero
    rw [heval, h, mul_zero]
  rw [heval, heval, mul_div_mul_right _ _ hC,
    Matrix.det_vandermonde, Matrix.det_vandermonde,
    ← Finset.prod_div_distrib]
  apply Finset.prod_congr rfl
  intro i _
  rw [← Finset.prod_div_distrib]
  apply Finset.prod_congr rfl
  intro j hj
  have hij : i < j := Finset.mem_Ioi.mp hj
  have hpair := shifted_square_pair_ratio_eq_pairFactor hn lam hij
  change
    (shiftedSquare n lam j - shiftedSquare n lam i) /
      (shiftedSquare n (fun _ : Fin (r + 1) => 0) j -
        shiftedSquare n (fun _ : Fin (r + 1) => 0) i) = _
  have hflip :
      (shiftedSquare n lam j - shiftedSquare n lam i) /
          (shiftedSquare n (fun _ : Fin (r + 1) => 0) j -
            shiftedSquare n (fun _ : Fin (r + 1) => 0) i) =
        (shiftedSquare n lam i - shiftedSquare n lam j) /
          (shiftedSquare n (fun _ : Fin (r + 1) => 0) i -
            shiftedSquare n (fun _ : Fin (r + 1) => 0) j) := by
    rw [show shiftedSquare n lam j - shiftedSquare n lam i =
      -(shiftedSquare n lam i - shiftedSquare n lam j) by ring]
    rw [show shiftedSquare n (fun _ : Fin (r + 1) => 0) j -
        shiftedSquare n (fun _ : Fin (r + 1) => 0) i =
      -(shiftedSquare n (fun _ : Fin (r + 1) => 0) i -
        shiftedSquare n (fun _ : Fin (r + 1) => 0) j) by ring]
    exact neg_div_neg_eq _ _
  rw [hflip]
  simpa [shiftedSquare] using hpair

theorem det_rowScaled_polynomial_evaluation
    {r : ℕ} (scale T : Fin (r + 1) → ℝ)
    (p : Fin (r + 1) → Polynomial ℝ) :
    Matrix.det (fun i j : Fin (r + 1) =>
        scale i * (p j).eval (T i)) =
      (∏ i : Fin (r + 1), scale i) *
        Matrix.det (fun i j : Fin (r + 1) => (p j).eval (T i)) := by
  change
    (Matrix.of (fun i j : Fin (r + 1) =>
      scale i * (p j).eval (T i))).det = _
  exact Matrix.det_mul_column scale
    (Matrix.of (fun i j : Fin (r + 1) => (p j).eval (T i)))

theorem polynomial_evaluation_det_ne_zero_of_rowScaled
    {r : ℕ} (scale T : Fin (r + 1) → ℝ)
    (p : Fin (r + 1) → Polynomial ℝ)
    (hdet : Matrix.det (fun i j : Fin (r + 1) =>
      scale i * (p j).eval (T i)) ≠ 0) :
    Matrix.det (fun i j : Fin (r + 1) => (p j).eval (T i)) ≠ 0 := by
  intro hzero
  apply hdet
  rw [det_rowScaled_polynomial_evaluation, hzero, mul_zero]

theorem det_rowScaled_shiftedSquare_evaluation_eq
    {r n : ℕ} (hn : 2 * r + 4 ≤ n)
    (lam : Fin (r + 1) → ℕ)
    (p : Fin (r + 1) → Polynomial ℝ)
    (hdegree : ∀ j, (p j).natDegree ≤ r)
    (scale scaleZero : Fin (r + 1) → ℝ)
    (hscaleZero : ∀ i, scaleZero i ≠ 0)
    (hzero : Matrix.det (fun i j : Fin (r + 1) =>
      scaleZero i *
        (p j).eval
          (shiftedSquare n (fun _ : Fin (r + 1) => 0) i)) = 1) :
    Matrix.det (fun i j : Fin (r + 1) =>
        scale i * (p j).eval (shiftedSquare n lam i)) =
      ((∏ i : Fin (r + 1), scale i) /
        (∏ i : Fin (r + 1), scaleZero i)) *
        ∏ i : Fin (r + 1), ∏ j ∈ Finset.Ioi i,
          Weyl.pairFactor n lam i j := by
  classical
  let T : Fin (r + 1) → ℝ := shiftedSquare n lam
  let U : Fin (r + 1) → ℝ :=
    shiftedSquare n (fun _ : Fin (r + 1) => 0)
  let D : ℝ := Matrix.det (fun i j : Fin (r + 1) => (p j).eval (T i))
  let E : ℝ := Matrix.det (fun i j : Fin (r + 1) => (p j).eval (U i))
  let P : ℝ := ∏ i : Fin (r + 1), scale i
  let Q : ℝ := ∏ i : Fin (r + 1), scaleZero i
  let R : ℝ :=
    ∏ i : Fin (r + 1), ∏ j ∈ Finset.Ioi i,
      Weyl.pairFactor n lam i j
  have hscaled :
      Matrix.det (fun i j : Fin (r + 1) =>
        scaleZero i * (p j).eval (U i)) ≠ 0 := by
    have hscaled_eq :
        Matrix.det (fun i j : Fin (r + 1) =>
          scaleZero i * (p j).eval (U i)) = 1 := by
      simpa [U] using hzero
    rw [hscaled_eq]
    norm_num
  have hE : E ≠ 0 :=
    polynomial_evaluation_det_ne_zero_of_rowScaled
      scaleZero U p hscaled
  have hQ : Q ≠ 0 := by
    exact Finset.prod_ne_zero_iff.mpr fun i _ => hscaleZero i
  have hQE : Q * E = 1 := by
    simpa [Q, E, U] using
      (det_rowScaled_polynomial_evaluation scaleZero U p).symm.trans
        hzero
  have hDE : D / E = R := by
    exact det_shiftedSquare_evaluation_div_zero_of_degree_le
      hn lam p hdegree hE
  have hD : D = R * E := (div_eq_iff hE).mp hDE
  rw [det_rowScaled_polynomial_evaluation]
  change P * D = (P / Q) * R
  rw [hD]
  calc
    P * (R * E) = (P * R) / Q := by
      apply (eq_div_iff hQ).2
      calc
        P * (R * E) * Q = P * R * (Q * E) := by ring
        _ = P * R := by rw [hQE, mul_one]
    _ = (P / Q) * R := by ring

theorem pairProduct_Ioi_eq_conditional
    {r n : ℕ} (lam : Fin (r + 1) → ℕ) :
    (∏ i : Fin (r + 1), ∏ j ∈ Finset.Ioi i,
      Weyl.pairFactor n lam i j) =
      ∏ i : Fin (r + 1), ∏ j : Fin (r + 1),
        if i < j then Weyl.pairFactor n lam i j else 1 := by
  classical
  apply Finset.prod_congr rfl
  intro i _
  have hfilter :
      (Finset.univ : Finset (Fin (r + 1))).filter (fun j => i < j) =
        Finset.Ioi i := by
    ext j
    simp
  rw [← hfilter, Finset.prod_filter]

theorem rowRatio_mul_pairProduct_eq_weyl_dimension
    {r n : ℕ} (lam : Fin (r + 1) → ℕ)
    (scale scaleZero : Fin (r + 1) → ℝ)
    (hrow : ∀ i, scale i / scaleZero i = Weyl.rowFactor n lam i) :
    ((∏ i : Fin (r + 1), scale i) /
      (∏ i : Fin (r + 1), scaleZero i)) *
      (∏ i : Fin (r + 1), ∏ j ∈ Finset.Ioi i,
        Weyl.pairFactor n lam i j) =
      Weyl.dimension n lam := by
  classical
  rw [← Finset.prod_div_distrib]
  simp_rw [hrow]
  rw [pairProduct_Ioi_eq_conditional]
  rfl

theorem orthogonalRowScale_zero_ne_zero
    {r n : ℕ} (hn : 2 * r + 4 ≤ n)
    (i : Fin (r + 1)) :
    orthogonalRowScale n (fun _ : Fin (r + 1) => 0) i ≠ 0 := by
  have hnpos : 0 < n := by omega
  have hbin :
      0 < (((n + Weyl.rowTail i - 1).choose
        (Weyl.rowTail i) : ℕ) : ℝ) := by
    exact_mod_cast Nat.choose_pos
      (show Weyl.rowTail i ≤ n + Weyl.rowTail i - 1 by omega)
  have hlinear :
      0 < (n : ℝ) - 2 * ((i.val + 1 : ℕ) : ℝ) :=
    Weyl.linearDenominator_pos hn i
  have hrising :
      0 < risingFactorProduct (Weyl.tailLength n r i)
        (2 * r + 2) :=
    risingFactorProduct_pos _ _
  unfold orthogonalRowScale
  simp only [orthogonalCompleteSymmetricCoefficient_nat,
    Nat.cast_zero, zero_add, add_zero, mul_zero]
  exact (div_pos (mul_pos hbin hlinear) hrising).ne'

theorem orthogonalJacobiTrudiDimension_eq_weyl_of_row_evaluation
    {r n : ℕ} (hn : 2 * r + 4 ≤ n)
    (lam : Fin (r + 1) → ℕ)
    (p : Fin (r + 1) → Polynomial ℝ)
    (hdegree : ∀ j, (p j).natDegree ≤ r)
    (hentry : ∀ i j : Fin (r + 1),
      ((orthogonalJacobiTrudiMatrix n lam i j : ℤ) : ℝ) =
        orthogonalRowScale n lam i *
          (p j).eval (shiftedSquare n lam i))
    (hentryZero : ∀ i j : Fin (r + 1),
      ((orthogonalJacobiTrudiMatrix n
        (fun _ : Fin (r + 1) => 0) i j : ℤ) : ℝ) =
        orthogonalRowScale n (fun _ : Fin (r + 1) => 0) i *
          (p j).eval
            (shiftedSquare n (fun _ : Fin (r + 1) => 0) i)) :
    (orthogonalJacobiTrudiDimension n lam : ℝ) =
      Weyl.dimension n lam := by
  classical
  let zeroWeight : Fin (r + 1) → ℕ := fun _ => 0
  have hdet (mu : Fin (r + 1) → ℕ)
      (hmu : ∀ i j : Fin (r + 1),
        ((orthogonalJacobiTrudiMatrix n mu i j : ℤ) : ℝ) =
          orthogonalRowScale n mu i *
            (p j).eval (shiftedSquare n mu i)) :
      (orthogonalJacobiTrudiDimension n mu : ℝ) =
        Matrix.det (fun i j : Fin (r + 1) =>
          orthogonalRowScale n mu i *
            (p j).eval (shiftedSquare n mu i)) := by
    unfold orthogonalJacobiTrudiDimension
    rw [Int.cast_det]
    congr 1
    funext i j
    exact hmu i j
  have hzero : Matrix.det (fun i j : Fin (r + 1) =>
      orthogonalRowScale n zeroWeight i *
        (p j).eval (shiftedSquare n zeroWeight i)) = 1 := by
    calc
      _ = (orthogonalJacobiTrudiDimension n zeroWeight : ℝ) :=
        (hdet zeroWeight (by simpa [zeroWeight] using hentryZero)).symm
      _ = 1 := by rw [orthogonalJacobiTrudiDimension_zero]; norm_num
  calc
    (orthogonalJacobiTrudiDimension n lam : ℝ) =
        Matrix.det (fun i j : Fin (r + 1) =>
          orthogonalRowScale n lam i *
            (p j).eval (shiftedSquare n lam i)) :=
      hdet lam hentry
    _ = ((∏ i : Fin (r + 1), orthogonalRowScale n lam i) /
          (∏ i : Fin (r + 1), orthogonalRowScale n zeroWeight i)) *
          ∏ i : Fin (r + 1), ∏ j ∈ Finset.Ioi i,
            Weyl.pairFactor n lam i j :=
      det_rowScaled_shiftedSquare_evaluation_eq hn lam p hdegree
        (orthogonalRowScale n lam) (orthogonalRowScale n zeroWeight)
        (by intro i; exact orthogonalRowScale_zero_ne_zero hn i)
        (by simpa [zeroWeight] using hzero)
    _ = Weyl.dimension n lam :=
      rowRatio_mul_pairProduct_eq_weyl_dimension lam
        (orthogonalRowScale n lam)
        (orthogonalRowScale n zeroWeight)
        (fun i => by
          simpa [zeroWeight] using
            orthogonalRowScale_div_zero_eq_rowFactor hn lam i)

theorem orthogonalJacobiTrudiMatrix_reflected_commonDenominator_real
    {r n : ℕ} (hn : 2 * r + 4 ≤ n)
    (lam : Fin (r + 1) → ℕ) (i j : Fin (r + 1)) :
    (∏ q ∈ Finset.range (2 * r + 2),
        ((n : ℝ) + (lam i : ℝ) - (i.val : ℝ) + (r : ℝ) - 1 -
          (q : ℝ))) *
        (orthogonalJacobiTrudiMatrix n lam i j : ℝ) =
      (orthogonalCompleteSymmetricCoefficient n
          ((lam i + Weyl.rowTail i : ℕ) : ℤ) : ℝ) *
        ((∏ q ∈ Finset.range (r - j.val),
            ((lam i : ℝ) - (i.val : ℝ) + (r : ℝ) - (q : ℝ))) *
          (∏ q ∈ Finset.range (2 * r + 2 - (r - j.val)),
            ((n : ℝ) + (lam i : ℝ) - (i.val : ℝ) +
              (r : ℝ) - 1 - ((r - j.val + q : ℕ) : ℝ))) -
         (∏ q ∈ Finset.range (r + j.val + 2),
            ((lam i : ℝ) - (i.val : ℝ) + (r : ℝ) - (q : ℝ))) *
          (∏ q ∈ Finset.range (2 * r + 2 - (r + j.val + 2)),
            ((n : ℝ) + (lam i : ℝ) - (i.val : ℝ) +
              (r : ℝ) - 1 - ((r + j.val + 2 + q : ℕ) : ℝ)))) := by
  let z : ℤ := (lam i : ℤ) - (i.val : ℤ)
  have hj : j.val ≤ r := by have := j.isLt; omega
  have hanchor :
      z + (r : ℤ) = ((lam i + Weyl.rowTail i : ℕ) : ℤ) := by
    dsimp [z]
    unfold Weyl.rowTail
    have hi := i.isLt
    omega
  have hentry :
      orthogonalCompleteSymmetricCoefficient n (z + (j.val : ℤ)) -
          orthogonalCompleteSymmetricCoefficient n
            (z - (j.val : ℤ) - 2) =
        orthogonalJacobiTrudiMatrix n lam i j := by
    simp [orthogonalJacobiTrudiMatrix, z]
  have h := orthogonalCompleteSymmetricCoefficient_reflected_commonDenominator
    (show 0 < n by omega) z r j.val hj
  have hreal :
      (∏ q ∈ Finset.range (2 * r + 2),
        ((n : ℝ) + (z : ℝ) + (r : ℝ) - 1 - (q : ℝ))) *
          ((orthogonalCompleteSymmetricCoefficient n (z + (j.val : ℤ)) -
            orthogonalCompleteSymmetricCoefficient n
              (z - (j.val : ℤ) - 2) : ℤ) : ℝ) =
        (orthogonalCompleteSymmetricCoefficient n (z + (r : ℤ)) : ℝ) *
          ((∏ q ∈ Finset.range (r - j.val),
              ((z : ℝ) + (r : ℝ) - (q : ℝ))) *
            (∏ q ∈ Finset.range (2 * r + 2 - (r - j.val)),
              ((n : ℝ) + (z : ℝ) + (r : ℝ) - 1 -
                ((r - j.val + q : ℕ) : ℝ))) -
           (∏ q ∈ Finset.range (r + j.val + 2),
              ((z : ℝ) + (r : ℝ) - (q : ℝ))) *
            (∏ q ∈ Finset.range (2 * r + 2 - (r + j.val + 2)),
              ((n : ℝ) + (z : ℝ) + (r : ℝ) - 1 -
                ((r + j.val + 2 + q : ℕ) : ℝ)))) := by
    exact_mod_cast h
  rw [hanchor, hentry] at hreal
  have hz : (z : ℝ) = (lam i : ℝ) - (i.val : ℝ) := by
    dsimp [z]
    push_cast
    rfl
  rw [hz] at hreal
  simpa only [sub_eq_add_neg, add_assoc] using hreal

theorem orthogonalJacobiTrudiMatrix_entry_of_factored_transport
    {r n : ℕ} (hn : 2 * r + 4 ≤ n)
    (lam : Fin (r + 1) → ℕ) (i j : Fin (r + 1))
    (hfact :
      (∏ a ∈ Finset.range (2 * r + 2),
        ((n : ℝ) + (lam i : ℝ) - (i.val : ℝ) + (r : ℝ) - 1 -
          (a : ℝ))) *
        (orthogonalJacobiTrudiMatrix n lam i j : ℝ) =
      (orthogonalCompleteSymmetricCoefficient n
          ((lam i + Weyl.rowTail i : ℕ) : ℤ) : ℝ) *
        (2 * (lam i : ℝ) + (n : ℝ) -
          2 * ((i.val + 1 : ℕ) : ℝ)) *
        (commonInvariantPolynomial (n : ℝ) r (r - j.val) *
          (middlePolynomials (n : ℝ) j.val).1).eval
            (shiftedSquare n lam i)) :
    (orthogonalJacobiTrudiMatrix n lam i j : ℝ) =
      orthogonalRowScale n lam i *
        (commonInvariantPolynomial (n : ℝ) r (r - j.val) *
          (middlePolynomials (n : ℝ) j.val).1).eval
            (shiftedSquare n lam i) := by
  rw [descendingRowFactors_eq_risingFactorProduct hn lam i] at hfact
  have hD :
      risingFactorProduct (Weyl.tailLength n r i + lam i)
        (2 * r + 2) ≠ 0 :=
    (risingFactorProduct_pos _ _).ne'
  unfold orthogonalRowScale
  field_simp [hD]
  nlinarith [hfact]

def orthogonalReflectedBracket (n z : ℝ) (r j : ℕ) : ℝ :=
  ((∏ q ∈ Finset.range (r - j),
      (z + (r : ℝ) - (q : ℝ))) *
    (∏ q ∈ Finset.range (2 * r + 2 - (r - j)),
      (n + z + (r : ℝ) - 1 - ((r - j + q : ℕ) : ℝ))) -
   (∏ q ∈ Finset.range (r + j + 2),
      (z + (r : ℝ) - (q : ℝ))) *
    (∏ q ∈ Finset.range (2 * r + 2 - (r + j + 2)),
      (n + z + (r : ℝ) - 1 - ((r + j + 2 + q : ℕ) : ℝ))))

theorem orthogonalReflectedBracket_eq_commonPolynomial
    (n z : ℝ) (r j : ℕ) (hj : j ≤ r) :
    orthogonalReflectedBracket n z r j =
      (commonInvariantPolynomial n r (r - j)).eval
        (z * (z + n - 2)) *
      ((middleProducts n z j).1 - (middleProducts n z j).2) := by
  exact orthogonal_reflected_prefix_suffix_eq_invariant_middle n z r j hj

theorem orthogonalJacobiTrudiMatrix_entry_of_real_transport
    {r n : ℕ} (hn : 2 * r + 4 ≤ n)
    (lam : Fin (r + 1) → ℕ) (i j : Fin (r + 1))
    (htransport :
      (∏ a ∈ Finset.range (2 * r + 2),
        ((n : ℝ) + (lam i : ℝ) - (i.val : ℝ) + (r : ℝ) - 1 -
          (a : ℝ))) *
        (orthogonalJacobiTrudiMatrix n lam i j : ℝ) =
      (orthogonalCompleteSymmetricCoefficient n
          ((lam i + Weyl.rowTail i : ℕ) : ℤ) : ℝ) *
        orthogonalReflectedBracket (n : ℝ)
          ((lam i : ℝ) - (i.val : ℝ)) r j.val) :
    (orthogonalJacobiTrudiMatrix n lam i j : ℝ) =
      orthogonalRowScale n lam i *
        (commonInvariantPolynomial (n : ℝ) r (r - j.val) *
          (middlePolynomials (n : ℝ) j.val).1).eval
            (shiftedSquare n lam i) := by
  apply orthogonalJacobiTrudiMatrix_entry_of_factored_transport hn lam i j
  rw [orthogonalReflectedBracket_eq_commonPolynomial
    (n : ℝ) ((lam i : ℝ) - (i.val : ℝ)) r j.val
    (show j.val ≤ r by omega)] at htransport
  rw [(middleProducts_sub_add
    (n : ℝ) ((lam i : ℝ) - (i.val : ℝ)) j.val).1] at htransport
  have hz :
      ((lam i : ℝ) - (i.val : ℝ)) *
        (((lam i : ℝ) - (i.val : ℝ)) + (n : ℝ) - 2) =
      shiftedSquare n lam i := rfl
  rw [hz] at htransport
  rw [Polynomial.eval_mul]
  convert htransport using 1 <;> push_cast <;> ring

theorem orthogonalJacobiTrudiMatrix_entry_eq_rowScale_columnPolynomial
    {r n : ℕ} (hn : 2 * r + 4 ≤ n)
    (lam : Fin (r + 1) → ℕ) (i j : Fin (r + 1)) :
    (orthogonalJacobiTrudiMatrix n lam i j : ℝ) =
      orthogonalRowScale n lam i *
        (orthogonalColumnPolynomial (n : ℝ) r j).eval
          (shiftedSquare n lam i) := by
  unfold orthogonalColumnPolynomial
  apply orthogonalJacobiTrudiMatrix_entry_of_real_transport hn lam i j
  have h := orthogonalJacobiTrudiMatrix_reflected_commonDenominator_real
    hn lam i j
  simpa only [orthogonalReflectedBracket, sub_eq_add_neg, add_assoc] using h

theorem orthogonalJacobiTrudiDimension_eq_weyl
    {r n : ℕ} (hn : 2 * r + 4 ≤ n)
    (lam : Fin (r + 1) → ℕ) :
    (orthogonalJacobiTrudiDimension n lam : ℝ) =
      Weyl.dimension n lam := by
  apply orthogonalJacobiTrudiDimension_eq_weyl_of_row_evaluation
    hn lam (orthogonalColumnPolynomial (n : ℝ) r)
  · intro j
    exact orthogonalColumnPolynomial_natDegree_le (n : ℝ) r j
  · intro i j
    exact orthogonalJacobiTrudiMatrix_entry_eq_rowScale_columnPolynomial
      hn lam i j
  · intro i j
    exact orthogonalJacobiTrudiMatrix_entry_eq_rowScale_columnPolynomial
      hn (fun _ : Fin (r + 1) => 0) i j

end HigherWeylAllRankJacobiTrudiWeylEvaluation

end

noncomputable section

set_option autoImplicit false

namespace HigherWeylAllRankAlternatingCharacter

open MetricCodes.Spherical.HigherHierarchy
open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherWeylBinomialDeterminant
open MetricCodes.Spherical.HigherWeylGramOrthogonalJacobiTrudi
open MetricCodes.Spherical.HigherWeylAllRankJacobiTrudiWeylEvaluation

theorem weyl_dimension_eq_alternatingGramKoszulCoefficient
    {r n : ℕ} (hn : 2 * r + 4 ≤ n)
    (lam : Fin (r + 1) → ℕ) :
    Weyl.dimension n lam =
      (alternatingGramKoszulCoefficient n lam : ℝ) := by
  calc
    Weyl.dimension n lam =
        (orthogonalJacobiTrudiDimension n lam : ℝ) :=
      (orthogonalJacobiTrudiDimension_eq_weyl hn lam).symm
    _ = (alternatingGramKoszulCoefficient n lam : ℝ) := by
      rw [alternatingGramKoszulCoefficient_eq_orthogonalJacobiTrudiDimension]

end HigherWeylAllRankAlternatingCharacter

end

namespace HigherHarmonicYoung

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1600000

open MetricCodes.Spherical.HigherHierarchy
open MetricCodes.Spherical.HigherWeylAllRankAlternatingCharacter
open MetricCodes.Spherical.HigherHarmonicYoung.UniversalBGGRootComplex

theorem weyl_dimension_eq_finrank_harmonicYoung_of_rootExact
    {r n : ℕ} (hn : 2 * r + 4 ≤ n)
    (lam : Fin (r + 1) → ℕ)
    (d : ∀ k,
      RootJointHarmonicChain n lam (k + 1) →ₗ[ℝ]
        RootJointHarmonicChain n lam k)
    (hexact : ∀ k, k < Fintype.card (PositiveRoot r) →
      LinearMap.range (d (k + 1)) = LinearMap.ker (d k))
    (hzero :
      Module.finrank ℝ
          (LinearMap.ker (rootDegreeZeroPositiveCochain n lam)) +
        Module.finrank ℝ (LinearMap.range (d 0)) =
          Module.finrank ℝ (RootJointHarmonicChain n lam 0)) :
    Weyl.dimension n lam =
      (Module.finrank ℝ (HarmonicYoungSpace (n := n) lam) : ℝ) := by
  have hbgg :
      (Module.finrank ℝ (HarmonicYoungSpace (n := n) lam) : ℤ) =
        alternatingJointHarmonicWeightDimension n lam := by
    calc
      (Module.finrank ℝ (HarmonicYoungSpace (n := n) lam) : ℤ) =
          rootExteriorEulerCharacteristic n lam :=
        finrank_harmonicYoung_eq_rootExteriorEulerCharacteristic_of_rootExact
          lam d hexact hzero
      _ = rootFamilyEulerCharacteristic n lam :=
        rootExteriorEulerCharacteristic_eq_rootFamilyEulerCharacteristic lam
      _ = alternatingJointHarmonicWeightDimension n lam :=
        rootFamilyEulerCharacteristic_eq_alternatingJointHarmonicWeightDimension lam
  have hgram : alternatingJointHarmonicWeightDimension n lam =
      alternatingGramKoszulCoefficient n lam :=
    alternatingJointHarmonicWeightDimension_eq_alternatingGramKoszul_of_stable
      (by omega) lam
  calc
    Weyl.dimension n lam =
        (alternatingGramKoszulCoefficient n lam : ℝ) :=
      weyl_dimension_eq_alternatingGramKoszulCoefficient hn lam
    _ = (alternatingJointHarmonicWeightDimension n lam : ℝ) := by
      rw [hgram]
    _ = (Module.finrank ℝ (HarmonicYoungSpace (n := n) lam) : ℝ) := by
      exact_mod_cast hbgg.symm

theorem weyl_dimension_eq_finrank_harmonicYoung_of_chevalleyExact
    {r n : ℕ} (hn : 2 * r + 4 ≤ n)
    (lam : Fin (r + 1) → ℕ)
    (hexact : ∀ k, k < Fintype.card (PositiveRoot r) →
      LinearMap.range
          (weightedChevalleyEilenbergDifferential n lam (k + 1)) =
        LinearMap.ker
          (weightedChevalleyEilenbergDifferential n lam k))
    (hzero :
      Module.finrank ℝ
          (LinearMap.ker (rootDegreeZeroPositiveCochain n lam)) +
        Module.finrank ℝ
          (LinearMap.range
            (weightedChevalleyEilenbergDifferential n lam 0)) =
          Module.finrank ℝ (RootJointHarmonicChain n lam 0)) :
    Weyl.dimension n lam =
      (Module.finrank ℝ (HarmonicYoungSpace (n := n) lam) : ℝ) :=
  weyl_dimension_eq_finrank_harmonicYoung_of_rootExact hn lam
    (weightedChevalleyEilenbergDifferential n lam) hexact hzero

theorem weyl_dimension_eq_finrank_harmonicYoung_of_chevalleyExactness
    {r n : ℕ} (hn : 2 * r + 4 ≤ n)
    (lam : Fin (r + 1) → ℕ)
    (hexact : ∀ k, k < Fintype.card (PositiveRoot r) →
      LinearMap.range
          (weightedChevalleyEilenbergDifferential n lam (k + 1)) =
        LinearMap.ker
          (weightedChevalleyEilenbergDifferential n lam k)) :
    Weyl.dimension n lam =
      (Module.finrank ℝ (HarmonicYoungSpace (n := n) lam) : ℝ) :=
  weyl_dimension_eq_finrank_harmonicYoung_of_chevalleyExact hn lam hexact
    (rootDegreeZeroPositiveCochain_finrank_ker_add_finrank_ce_range lam)

end

namespace UniversalBGGRootComplex

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 3000000

open scoped BigOperators
open MetricCodes.Spherical.HigherHarmonicYoung

theorem weightedExteriorActionDifferential_apply_coe {r n k : ℕ}
    (lam : Fin (r + 1) → ℕ)
    (p : RootJointHarmonicChain n lam (k + 1))
    (T : AdmissibleRootWedge lam k) :
    (((weightedExteriorActionDifferential n lam k p T).val :
      youngMultihomogeneousSubmodule n (rootWedgeWeight lam T)) :
      PolynomialSpace r n) =
        ∑ α : PositiveRoot r,
          if hα : α ∈ T.val.val then 0
          else if hadm : ∀ i,
              0 ≤ signedRootWeight lam (insert α T.val.val) i then
            realExteriorRootSign (insert α T.val.val) α •
              polarization r n (positiveRootSecond α) (positiveRootFirst α)
                (((p (rootAdmissibleInsert lam T α hα hadm)).val :
                  youngMultihomogeneousSubmodule n
                    (rootWedgeWeight lam
                      (rootAdmissibleInsert lam T α hα hadm))) :
                  PolynomialSpace r n)
          else 0 := by
  classical
  rw [weightedExteriorActionDifferential_apply]
  simp only [Submodule.coe_sum]
  apply Finset.sum_congr rfl
  intro α _
  split_ifs with hα hadm
  · simp
  · simp only [Submodule.coe_smul]
    rw [weightedExteriorRootEdge_coe]
  · simp

end

noncomputable section

set_option autoImplicit false

open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherHarmonicYoung.BGGRootComplex

def positiveRootUpperOperator {r : ℕ} (n : ℕ) (α : PositiveRoot r) :
    PolynomialSpace r n →ₗ[ℝ] PolynomialSpace r n :=
  polarization r n (positiveRootFirst α) (positiveRootSecond α)

@[simp] theorem positiveRootUpperOperator_apply {r n : ℕ}
    (α : PositiveRoot r) (p : PolynomialSpace r n) :
    positiveRootUpperOperator n α p =
      polarization r n (positiveRootFirst α) (positiveRootSecond α) p := rfl

theorem positiveRootUpper_lower_commutator_apply {r n : ℕ}
    (α β : PositiveRoot r) (p : PolynomialSpace r n) :
    positiveRootUpperOperator n α (positiveRootOperator n β p) -
        positiveRootOperator n β (positiveRootUpperOperator n α p) =
      (if positiveRootSecond α = positiveRootSecond β then
        polarization r n (positiveRootFirst α) (positiveRootFirst β) p
      else 0) -
        (if positiveRootFirst β = positiveRootFirst α then
          polarization r n (positiveRootSecond β) (positiveRootSecond α) p
        else 0) := by
  have h := polarization_polarization_commutator
    (positiveRootFirst α) (positiveRootSecond α)
    (positiveRootSecond β) (positiveRootFirst β) p
  change
    polarization r n (positiveRootFirst α) (positiveRootSecond α)
        (polarization r n (positiveRootSecond β) (positiveRootFirst β) p) -
      polarization r n (positiveRootSecond β) (positiveRootFirst β)
        (polarization r n (positiveRootFirst α) (positiveRootSecond α) p) = _
  rw [h]
  abel

theorem positiveRootUpper_lower_commutator {r n : ℕ}
    (α β : PositiveRoot r) :
    (positiveRootUpperOperator n α).comp (positiveRootOperator n β) -
        (positiveRootOperator n β).comp (positiveRootUpperOperator n α) =
      (if positiveRootSecond α = positiveRootSecond β then
        polarization r n (positiveRootFirst α) (positiveRootFirst β)
      else 0) -
        (if positiveRootFirst β = positiveRootFirst α then
          polarization r n (positiveRootSecond β) (positiveRootSecond α)
      else 0) := by
  classical
  apply LinearMap.ext
  intro p
  by_cases hsecond : positiveRootSecond α = positiveRootSecond β
  · by_cases hfirst : positiveRootFirst β = positiveRootFirst α
    · simpa [hsecond, hfirst] using
        positiveRootUpper_lower_commutator_apply α β p
    · simpa [hsecond, hfirst] using
        positiveRootUpper_lower_commutator_apply α β p
  · by_cases hfirst : positiveRootFirst β = positiveRootFirst α
    · simpa [hsecond, hfirst] using
        positiveRootUpper_lower_commutator_apply α β p
    · simpa [hsecond, hfirst] using
        positiveRootUpper_lower_commutator_apply α β p

end

noncomputable section

set_option autoImplicit false

open scoped BigOperators
open MetricCodes.Spherical.HigherHarmonicYoung

theorem positiveRoot_sum_sub_smul {r : ℕ} {V : Type*}
    [AddCommGroup V] [Module ℝ V]
    (f g : PositiveRoot r → ℝ) (v : PositiveRoot r → V) :
    (∑ γ : PositiveRoot r, (f γ - g γ) • v γ) =
      (∑ γ : PositiveRoot r, f γ • v γ) -
        (∑ γ : PositiveRoot r, g γ • v γ) := by
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro γ _
  exact sub_smul (f γ) (g γ) (v γ)

theorem rootStructureConstant_upper_cross {r : ℕ}
    (α β γ : PositiveRoot r) :
    rootStructureConstant β γ α =
      (if positiveRootSecond α = positiveRootSecond β ∧
          γ.val = (positiveRootFirst α, positiveRootFirst β)
        then (1 : ℝ) else 0) -
      (if positiveRootFirst α = positiveRootFirst β ∧
          γ.val = (positiveRootSecond β, positiveRootSecond α)
        then (1 : ℝ) else 0) := by
  unfold rootStructureConstant positiveRootFirst positiveRootSecond
  have hfirst :
      (β.val.1 = γ.val.2 ∧ α.val = (γ.val.1, β.val.2)) ↔
        (α.val.2 = β.val.2 ∧ γ.val = (α.val.1, β.val.1)) := by
    simp only [Prod.ext_iff]
    aesop
  have hsecond :
      (γ.val.1 = β.val.2 ∧ α.val = (β.val.1, γ.val.2)) ↔
        (α.val.1 = β.val.1 ∧ γ.val = (β.val.2, α.val.2)) := by
    simp only [Prod.ext_iff]
    aesop
  simp only [hfirst, hsecond]

theorem rootStructureConstant_lower_cross {r : ℕ}
    (α β γ : PositiveRoot r) :
    rootStructureConstant α γ β =
      (if positiveRootSecond α = positiveRootSecond β ∧
          γ.val = (positiveRootFirst β, positiveRootFirst α)
        then (1 : ℝ) else 0) -
      (if positiveRootFirst α = positiveRootFirst β ∧
          γ.val = (positiveRootSecond α, positiveRootSecond β)
        then (1 : ℝ) else 0) := by
  unfold rootStructureConstant positiveRootFirst positiveRootSecond
  have hfirst :
      (α.val.1 = γ.val.2 ∧ β.val = (γ.val.1, α.val.2)) ↔
        (α.val.2 = β.val.2 ∧ γ.val = (β.val.1, α.val.1)) := by
    simp only [Prod.ext_iff]
    aesop
  have hsecond :
      (γ.val.1 = α.val.2 ∧ β.val = (α.val.1, γ.val.2)) ↔
        (α.val.1 = β.val.1 ∧ γ.val = (α.val.2, β.val.2)) := by
    simp only [Prod.ext_iff]
    aesop
  simp only [hfirst, hsecond]

theorem sum_positiveRootUpperOperator_eq_polarization_of_pair
    {r n : ℕ} (i j : Fin (r + 1)) :
    (∑ γ : PositiveRoot r,
      (if γ.val = (i, j) then (1 : ℝ) else 0) •
        positiveRootUpperOperator n γ) =
      if i < j then polarization r n i j else 0 := by
  classical
  by_cases hij : i < j
  · let γ₀ : PositiveRoot r := ⟨(i, j), hij⟩
    have hγ : ∀ γ : PositiveRoot r,
        γ.val = (i, j) ↔ γ = γ₀ := by
      intro γ
      constructor
      · intro h
        apply Subtype.ext
        exact h
      · intro h
        subst γ
        rfl
    simp_rw [hγ]
    simp [hij, γ₀, positiveRootUpperOperator,
      positiveRootFirst, positiveRootSecond]
  · have hγ : ∀ γ : PositiveRoot r, γ.val ≠ (i, j) := by
      intro γ heq
      apply hij
      simpa [heq] using γ.property
    simp [hij, hγ]

theorem sum_positiveRootOperator_eq_polarization_of_pair
    {r n : ℕ} (i j : Fin (r + 1)) :
    (∑ γ : PositiveRoot r,
      (if γ.val = (i, j) then (1 : ℝ) else 0) •
        positiveRootOperator n γ) =
      if i < j then polarization r n j i else 0 := by
  classical
  by_cases hij : i < j
  · let γ₀ : PositiveRoot r := ⟨(i, j), hij⟩
    have hγ : ∀ γ : PositiveRoot r,
        γ.val = (i, j) ↔ γ = γ₀ := by
      intro γ
      constructor
      · intro h
        apply Subtype.ext
        exact h
      · intro h
        subst γ
        rfl
    simp_rw [hγ]
    simp [hij, γ₀, positiveRootOperator]
  · have hγ : ∀ γ : PositiveRoot r, γ.val ≠ (i, j) := by
      intro γ heq
      apply hij
      simpa [heq] using γ.property
    simp [hij, hγ]

theorem rootStructureConstant_upper_cross_sum {r n : ℕ}
    (α β : PositiveRoot r) :
    (∑ γ : PositiveRoot r,
      rootStructureConstant β γ α • positiveRootUpperOperator n γ) =
      (if positiveRootSecond α = positiveRootSecond β ∧
          positiveRootFirst α < positiveRootFirst β then
        polarization r n (positiveRootFirst α) (positiveRootFirst β)
      else 0) -
      (if positiveRootFirst α = positiveRootFirst β ∧
          positiveRootSecond β < positiveRootSecond α then
        polarization r n (positiveRootSecond β) (positiveRootSecond α)
      else 0) := by
  classical
  simp_rw [rootStructureConstant_upper_cross]
  rw [positiveRoot_sum_sub_smul
    (fun γ : PositiveRoot r =>
      if positiveRootSecond α = positiveRootSecond β ∧
        γ.val = (positiveRootFirst α, positiveRootFirst β)
      then (1 : ℝ) else 0)
    (fun γ : PositiveRoot r =>
      if positiveRootFirst α = positiveRootFirst β ∧
        γ.val = (positiveRootSecond β, positiveRootSecond α)
      then (1 : ℝ) else 0)
    (fun γ : PositiveRoot r => positiveRootUpperOperator n γ)]
  congr 1
  · by_cases h : positiveRootSecond α = positiveRootSecond β
    · simp only [h, true_and]
      rw [sum_positiveRootUpperOperator_eq_polarization_of_pair]
    · simp [h]
  · by_cases h : positiveRootFirst α = positiveRootFirst β
    · simp only [h, true_and]
      rw [sum_positiveRootUpperOperator_eq_polarization_of_pair]
    · simp [h]

theorem rootStructureConstant_lower_cross_sum {r n : ℕ}
    (α β : PositiveRoot r) :
    (∑ γ : PositiveRoot r,
      rootStructureConstant α γ β • positiveRootOperator n γ) =
      (if positiveRootSecond α = positiveRootSecond β ∧
          positiveRootFirst β < positiveRootFirst α then
        polarization r n (positiveRootFirst α) (positiveRootFirst β)
      else 0) -
      (if positiveRootFirst α = positiveRootFirst β ∧
          positiveRootSecond α < positiveRootSecond β then
        polarization r n (positiveRootSecond β) (positiveRootSecond α)
      else 0) := by
  classical
  simp_rw [rootStructureConstant_lower_cross]
  rw [positiveRoot_sum_sub_smul
    (fun γ : PositiveRoot r =>
      if positiveRootSecond α = positiveRootSecond β ∧
        γ.val = (positiveRootFirst β, positiveRootFirst α)
      then (1 : ℝ) else 0)
    (fun γ : PositiveRoot r =>
      if positiveRootFirst α = positiveRootFirst β ∧
        γ.val = (positiveRootSecond α, positiveRootSecond β)
      then (1 : ℝ) else 0)
    (fun γ : PositiveRoot r => positiveRootOperator n γ)]
  congr 1
  · by_cases h : positiveRootSecond α = positiveRootSecond β
    · simp only [h, true_and]
      rw [sum_positiveRootOperator_eq_polarization_of_pair]
    · simp [h]
  · by_cases h : positiveRootFirst α = positiveRootFirst β
    · simp only [h, true_and]
      rw [sum_positiveRootOperator_eq_polarization_of_pair]
    · simp [h]

def positiveRootCartanOperator {r : ℕ} (n : ℕ) (α : PositiveRoot r) :
    PolynomialSpace r n →ₗ[ℝ] PolynomialSpace r n :=
  polarization r n (positiveRootFirst α) (positiveRootFirst α) -
    polarization r n (positiveRootSecond α) (positiveRootSecond α)

theorem positiveRootUpper_lower_commutator_eq_cartan_add_bracket
    {r n : ℕ} (α β : PositiveRoot r) :
    (positiveRootUpperOperator n α).comp (positiveRootOperator n β) -
        (positiveRootOperator n β).comp (positiveRootUpperOperator n α) =
      (if α = β then positiveRootCartanOperator n α else 0) +
        (∑ γ : PositiveRoot r,
          rootStructureConstant β γ α • positiveRootUpperOperator n γ) +
        (∑ γ : PositiveRoot r,
          rootStructureConstant α γ β • positiveRootOperator n γ) := by
  rw [positiveRootUpper_lower_commutator,
    rootStructureConstant_upper_cross_sum,
    rootStructureConstant_lower_cross_sum]
  by_cases hsecond : positiveRootSecond α = positiveRootSecond β
  · by_cases hfirst : positiveRootFirst α = positiveRootFirst β
    · have heq : α = β := by
        apply Subtype.ext
        apply Prod.ext
        · exact hfirst
        · exact hsecond
      subst β
      simp [positiveRootCartanOperator]
    · have hne : α ≠ β := by
        intro h
        exact hfirst (congrArg positiveRootFirst h)
      rcases lt_or_gt_of_ne hfirst with hlt | hgt
      · simp [hsecond, hfirst, hne, hlt, hlt.not_gt,
          (ne_of_lt hlt).symm]
      · simp [hsecond, hfirst, hne, hgt, hgt.not_gt,
          ne_of_lt hgt]
  · by_cases hfirst : positiveRootFirst α = positiveRootFirst β
    · have hne : α ≠ β := by
        intro h
        exact hsecond (congrArg positiveRootSecond h)
      rcases lt_or_gt_of_ne hsecond with hlt | hgt
      · simp [hsecond, hfirst, hne, hlt, hlt.not_gt,
          (ne_of_lt hlt).symm]
      · simp [hsecond, hfirst, hne, hgt, hgt.not_gt,
          ne_of_lt hgt]
    · have hne : α ≠ β := by
        intro h
        exact hfirst (congrArg positiveRootFirst h)
      simp [hsecond, hfirst, Ne.symm hfirst, hne]

end

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 400000

open scoped BigOperators
open MetricCodes.Spherical.HigherHarmonicYoung

def rootAdmissibleSwap {r k : ℕ}
    (lam : Fin (r + 1) → ℕ)
    (S : AdmissibleRootWedge lam k)
    (α β : PositiveRoot r)
    (hα : α ∈ S.val.val) (hβ : β ∉ S.val.val)
    (hadm : ∀ i,
      0 ≤ signedRootWeight lam (insert β (S.val.val.erase α)) i) :
    AdmissibleRootWedge lam k := by
  refine ⟨⟨insert β (S.val.val.erase α), ?_⟩, hadm⟩
  have hβ' : β ∉ S.val.val.erase α := by
    intro h
    exact hβ (Finset.mem_of_mem_erase h)
  have hk : 0 < k := by
    rw [← S.val.property]
    exact Finset.card_pos.mpr ⟨α, hα⟩
  simp [hβ', Finset.card_erase_of_mem hα, S.val.property,
    Nat.sub_add_cancel hk]

theorem signedRootWeight_admissibleSwap {r k : ℕ}
    (lam : Fin (r + 1) → ℕ)
    (S : AdmissibleRootWedge lam k)
    (α β : PositiveRoot r)
    (hα : α ∈ S.val.val) (hβ : β ∉ S.val.val)
    (hadm : ∀ i,
      0 ≤ signedRootWeight lam (insert β (S.val.val.erase α)) i)
    (i : Fin (r + 1)) :
    signedRootWeight lam
        (rootAdmissibleSwap lam S α β hα hβ hadm).val.val i =
      signedRootWeight lam S.val.val i - rootCharge α i +
        rootCharge β i := by
  change signedRootWeight lam (insert β (S.val.val.erase α)) i = _
  rw [signedRootWeight_insert lam (S.val.val.erase α) β
    (fun h => hβ (Finset.mem_of_mem_erase h)) i,
    signedRootWeight_erase lam S.val.val α hα i]

theorem rootAdmissibleSwap_upper_charge {r k : ℕ}
    (lam : Fin (r + 1) → ℕ)
    (S : AdmissibleRootWedge lam k)
    (α β γ : PositiveRoot r)
    (hα : α ∈ S.val.val) (hβ : β ∉ S.val.val)
    (hadm : ∀ i,
      0 ≤ signedRootWeight lam (insert β (S.val.val.erase α)) i)
    (hstructure : rootStructureConstant β γ α ≠ 0)
    (i : Fin (r + 1)) :
    (rootWedgeWeight lam
      (rootAdmissibleSwap lam S α β hα hβ hadm) i : ℤ) +
      rootCharge γ i =
      (rootWedgeWeight lam S i : ℤ) := by
  rw [rootWedgeWeight_cast, rootWedgeWeight_cast,
    signedRootWeight_admissibleSwap]
  have hcharge :=
    rootCharge_eq_add_of_structureConstant_ne_zero β γ α hstructure i
  omega

theorem rootAdmissibleSwap_lower_charge {r k : ℕ}
    (lam : Fin (r + 1) → ℕ)
    (S : AdmissibleRootWedge lam k)
    (α β γ : PositiveRoot r)
    (hα : α ∈ S.val.val) (hβ : β ∉ S.val.val)
    (hadm : ∀ i,
      0 ≤ signedRootWeight lam (insert β (S.val.val.erase α)) i)
    (hstructure : rootStructureConstant α γ β ≠ 0)
    (i : Fin (r + 1)) :
    (rootWedgeWeight lam
      (rootAdmissibleSwap lam S α β hα hβ hadm) i : ℤ) -
      rootCharge γ i =
      (rootWedgeWeight lam S i : ℤ) := by
  rw [rootWedgeWeight_cast, rootWedgeWeight_cast,
    signedRootWeight_admissibleSwap]
  have hcharge :=
    rootCharge_eq_add_of_structureConstant_ne_zero α γ β hstructure i
  omega

theorem rootAdmissibleSwap_upper_second_pos {r k : ℕ}
    (lam : Fin (r + 1) → ℕ)
    (S : AdmissibleRootWedge lam k)
    (α β γ : PositiveRoot r)
    (hα : α ∈ S.val.val) (hβ : β ∉ S.val.val)
    (hadm : ∀ i,
      0 ≤ signedRootWeight lam (insert β (S.val.val.erase α)) i)
    (hstructure : rootStructureConstant β γ α ≠ 0) :
    0 < rootWedgeWeight lam
      (rootAdmissibleSwap lam S α β hα hβ hadm)
        (positiveRootSecond γ) := by
  have hcharge := rootAdmissibleSwap_upper_charge lam S α β γ hα hβ
    hadm hstructure (positiveRootSecond γ)
  rw [rootCharge_second] at hcharge
  omega

theorem rootAdmissibleSwap_lower_first_pos {r k : ℕ}
    (lam : Fin (r + 1) → ℕ)
    (S : AdmissibleRootWedge lam k)
    (α β γ : PositiveRoot r)
    (hα : α ∈ S.val.val) (hβ : β ∉ S.val.val)
    (hadm : ∀ i,
      0 ≤ signedRootWeight lam (insert β (S.val.val.erase α)) i)
    (hstructure : rootStructureConstant α γ β ≠ 0) :
    0 < rootWedgeWeight lam
      (rootAdmissibleSwap lam S α β hα hβ hadm)
        (positiveRootFirst γ) := by
  have hcharge := rootAdmissibleSwap_lower_charge lam S α β γ hα hβ
    hadm hstructure (positiveRootFirst γ)
  rw [rootCharge_first] at hcharge
  omega

end

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000

open scoped BigOperators
open MetricCodes.Spherical.HigherHarmonicYoung

theorem weightedExteriorActionCoboundary_differential_apply_coe
    {r n k : ℕ} (lam : Fin (r + 1) → ℕ)
    (f : RootJointHarmonicChain n lam (k + 1))
    (S : AdmissibleRootWedge lam (k + 1)) :
    (((weightedExteriorActionCoboundary n lam k
      (weightedExteriorActionDifferential n lam k f) S).val :
      youngMultihomogeneousSubmodule n (rootWedgeWeight lam S)) :
      PolynomialSpace r n) =
        ∑ α : PositiveRoot r,
          if hα : α ∈ S.val.val then
            if herase : ∀ i,
                0 ≤ signedRootWeight lam (S.val.val.erase α) i then
              ∑ β : PositiveRoot r,
                if hβ : β ∈
                    (rootAdmissibleErase lam S α hα herase).val.val then 0
                else if hins : ∀ i,
                    0 ≤ signedRootWeight lam
                      (insert β
                        (rootAdmissibleErase lam S α hα herase).val.val) i
                  then
                    (realExteriorRootSign S.val.val α *
                      realExteriorRootSign
                        (insert β
                          (rootAdmissibleErase lam S α hα herase).val.val)
                        β) •
                      polarization r n
                        (positiveRootFirst α) (positiveRootSecond α)
                          (polarization r n
                            (positiveRootSecond β) (positiveRootFirst β)
                              (((f (rootAdmissibleInsert lam
                                (rootAdmissibleErase lam S α hα herase)
                                β hβ hins)).val :
                                youngMultihomogeneousSubmodule n
                                  (rootWedgeWeight lam
                                    (rootAdmissibleInsert lam
                                      (rootAdmissibleErase lam S α hα herase)
                                      β hβ hins))) :
                                PolynomialSpace r n))
                else 0
            else 0
          else 0 := by
  classical
  rw [weightedExteriorActionCoboundary_apply_erase_coe]
  apply Finset.sum_congr rfl
  intro α _
  split_ifs with hα herase
  · rw [weightedExteriorActionDifferential_apply_coe]
    rw [map_sum, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro β _
    split_ifs with hβ hins
    · simp
    · rw [map_smul, smul_smul]
    · simp
  · rfl
  · rfl

theorem weightedExteriorActionDifferential_coboundary_apply_coe
    {r n k : ℕ} (lam : Fin (r + 1) → ℕ)
    (f : RootJointHarmonicChain n lam (k + 1))
    (S : AdmissibleRootWedge lam (k + 1)) :
    (((weightedExteriorActionDifferential n lam (k + 1)
      (weightedExteriorActionCoboundary n lam (k + 1) f) S).val :
      youngMultihomogeneousSubmodule n (rootWedgeWeight lam S)) :
      PolynomialSpace r n) =
        ∑ β : PositiveRoot r,
          if hβ : β ∈ S.val.val then 0
          else if hins : ∀ i,
              0 ≤ signedRootWeight lam (insert β S.val.val) i then
            ∑ α : PositiveRoot r,
              if hα : α ∈
                  (rootAdmissibleInsert lam S β hβ hins).val.val then
                if herase : ∀ i,
                    0 ≤ signedRootWeight lam
                      (((rootAdmissibleInsert lam S β hβ hins).val.val).erase α) i
                  then
                    (realExteriorRootSign (insert β S.val.val) β *
                      realExteriorRootSign
                        (rootAdmissibleInsert lam S β hβ hins).val.val α) •
                      polarization r n
                        (positiveRootSecond β) (positiveRootFirst β)
                          (polarization r n
                            (positiveRootFirst α) (positiveRootSecond α)
                              (((f (rootAdmissibleErase lam
                                (rootAdmissibleInsert lam S β hβ hins)
                                α hα herase)).val :
                                youngMultihomogeneousSubmodule n
                                  (rootWedgeWeight lam
                                    (rootAdmissibleErase lam
                                      (rootAdmissibleInsert lam S β hβ hins)
                                      α hα herase))) :
                                PolynomialSpace r n))
                else 0
              else 0
          else 0 := by
  classical
  rw [weightedExteriorActionDifferential_apply_coe]
  apply Finset.sum_congr rfl
  intro β _
  split_ifs with hβ hins
  · rfl
  · rw [weightedExteriorActionCoboundary_apply_erase_coe]
    rw [map_sum, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro α _
    split_ifs with hα herase
    · rw [map_smul, smul_smul]
    · simp
    · simp
  · rfl

def rootPolynomialActionCoboundaryDifferentialIncidence
    {r n k : ℕ} (lam : Fin (r + 1) → ℕ)
    (f : RootJointHarmonicChain n lam (k + 1))
    (S : AdmissibleRootWedge lam (k + 1))
    (α β : PositiveRoot r) : PolynomialSpace r n :=
  if hα : α ∈ S.val.val then
    if herase : ∀ i,
        0 ≤ signedRootWeight lam (S.val.val.erase α) i then
      if hβ : β ∈
          (rootAdmissibleErase lam S α hα herase).val.val then 0
      else if hins : ∀ i,
          0 ≤ signedRootWeight lam
            (insert β
              (rootAdmissibleErase lam S α hα herase).val.val) i
        then
          (realExteriorRootSign S.val.val α *
            realExteriorRootSign
              (insert β
                (rootAdmissibleErase lam S α hα herase).val.val)
              β) •
            polarization r n
              (positiveRootFirst α) (positiveRootSecond α)
                (polarization r n
                  (positiveRootSecond β) (positiveRootFirst β)
                    (((f (rootAdmissibleInsert lam
                      (rootAdmissibleErase lam S α hα herase)
                      β hβ hins)).val :
                      youngMultihomogeneousSubmodule n
                        (rootWedgeWeight lam
                          (rootAdmissibleInsert lam
                            (rootAdmissibleErase lam S α hα herase)
                            β hβ hins))) :
                      PolynomialSpace r n))
      else 0
    else 0
  else 0

def rootPolynomialActionDifferentialCoboundaryIncidence
    {r n k : ℕ} (lam : Fin (r + 1) → ℕ)
    (f : RootJointHarmonicChain n lam (k + 1))
    (S : AdmissibleRootWedge lam (k + 1))
    (β α : PositiveRoot r) : PolynomialSpace r n :=
  if hβ : β ∈ S.val.val then 0
  else if hins : ∀ i,
      0 ≤ signedRootWeight lam (insert β S.val.val) i then
    if hα : α ∈
        (rootAdmissibleInsert lam S β hβ hins).val.val then
      if herase : ∀ i,
          0 ≤ signedRootWeight lam
            (((rootAdmissibleInsert lam S β hβ hins).val.val).erase α) i
        then
          (realExteriorRootSign (insert β S.val.val) β *
            realExteriorRootSign
              (rootAdmissibleInsert lam S β hβ hins).val.val α) •
            polarization r n
              (positiveRootSecond β) (positiveRootFirst β)
                (polarization r n
                  (positiveRootFirst α) (positiveRootSecond α)
                    (((f (rootAdmissibleErase lam
                      (rootAdmissibleInsert lam S β hβ hins)
                      α hα herase)).val :
                      youngMultihomogeneousSubmodule n
                        (rootWedgeWeight lam
                          (rootAdmissibleErase lam
                            (rootAdmissibleInsert lam S β hβ hins)
                            α hα herase))) :
                      PolynomialSpace r n))
      else 0
    else 0
  else 0

theorem weightedExteriorActionCoboundary_differential_apply_coe_eq_incidence_sum
    {r n k : ℕ} (lam : Fin (r + 1) → ℕ)
    (f : RootJointHarmonicChain n lam (k + 1))
    (S : AdmissibleRootWedge lam (k + 1)) :
    (((weightedExteriorActionCoboundary n lam k
      (weightedExteriorActionDifferential n lam k f) S).val :
      youngMultihomogeneousSubmodule n (rootWedgeWeight lam S)) :
      PolynomialSpace r n) =
        ∑ α : PositiveRoot r, ∑ β : PositiveRoot r,
          rootPolynomialActionCoboundaryDifferentialIncidence lam f S α β := by
  classical
  rw [weightedExteriorActionCoboundary_differential_apply_coe]
  apply Finset.sum_congr rfl
  intro α _
  split_ifs with hα herase
  · apply Finset.sum_congr rfl
    intro β _
    simp only [rootPolynomialActionCoboundaryDifferentialIncidence,
      dif_pos hα, dif_pos herase]
  · simp [rootPolynomialActionCoboundaryDifferentialIncidence, hα, herase]
  · simp [rootPolynomialActionCoboundaryDifferentialIncidence, hα]

theorem weightedExteriorActionDifferential_coboundary_apply_coe_eq_incidence_sum
    {r n k : ℕ} (lam : Fin (r + 1) → ℕ)
    (f : RootJointHarmonicChain n lam (k + 1))
    (S : AdmissibleRootWedge lam (k + 1)) :
    (((weightedExteriorActionDifferential n lam (k + 1)
      (weightedExteriorActionCoboundary n lam (k + 1) f) S).val :
      youngMultihomogeneousSubmodule n (rootWedgeWeight lam S)) :
      PolynomialSpace r n) =
        ∑ β : PositiveRoot r, ∑ α : PositiveRoot r,
          rootPolynomialActionDifferentialCoboundaryIncidence lam f S β α := by
  classical
  rw [weightedExteriorActionDifferential_coboundary_apply_coe]
  apply Finset.sum_congr rfl
  intro β _
  split_ifs with hβ hins
  · simp [rootPolynomialActionDifferentialCoboundaryIncidence, hβ]
  · apply Finset.sum_congr rfl
    intro α _
    simp only [rootPolynomialActionDifferentialCoboundaryIncidence,
      dif_neg hβ, dif_pos hins]
  · simp [rootPolynomialActionDifferentialCoboundaryIncidence, hβ, hins]

theorem sum_rootIncidence_eq_diagonal_add_offDiagonal
    {ι M : Type*} [Fintype ι] [DecidableEq ι] [AddCommMonoid M]
    (F : ι → ι → M) :
    (∑ a : ι, ∑ b : ι, F a b) =
      (∑ a : ι, F a a) +
        ∑ a : ι, ∑ b : ι, if a = b then 0 else F a b := by
  classical
  calc
    (∑ a : ι, ∑ b : ι, F a b) =
        ∑ a : ι, ∑ b : ι,
          ((if a = b then F a b else 0) +
            (if a = b then 0 else F a b)) := by
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro b _
      split_ifs <;> simp
    _ = (∑ a : ι, ∑ b : ι, if a = b then F a b else 0) +
        (∑ a : ι, ∑ b : ι, if a = b then 0 else F a b) := by
      simp_rw [Finset.sum_add_distrib]
    _ = _ := by simp

theorem sum_rootIncidence_pair_eq_diagonal_add_offDiagonal
    {ι M : Type*} [Fintype ι] [DecidableEq ι] [AddCommMonoid M]
    (F G : ι → ι → M) :
    (∑ a : ι, ∑ b : ι, F a b) +
        (∑ b : ι, ∑ a : ι, G b a) =
      (∑ a : ι, (F a a + G a a)) +
        ∑ a : ι, ∑ b : ι,
          if a = b then 0 else (F a b + G b a) := by
  classical
  rw [Finset.sum_comm (f := fun b a => G b a)]
  calc
    (∑ a : ι, ∑ b : ι, F a b) +
        (∑ a : ι, ∑ b : ι, G b a) =
      ∑ a : ι, ∑ b : ι, (F a b + G b a) := by
        simp_rw [Finset.sum_add_distrib]
    _ = _ := sum_rootIncidence_eq_diagonal_add_offDiagonal
      (fun a b => F a b + G b a)

def rootPolynomialActionHodgeDiagonalIncidence
    {r n k : ℕ} (lam : Fin (r + 1) → ℕ)
    (f : RootJointHarmonicChain n lam (k + 1))
    (S : AdmissibleRootWedge lam (k + 1)) : PolynomialSpace r n :=
  ∑ α : PositiveRoot r,
    (rootPolynomialActionCoboundaryDifferentialIncidence lam f S α α +
      rootPolynomialActionDifferentialCoboundaryIncidence lam f S α α)

def rootPolynomialActionHodgeOffDiagonalIncidence
    {r n k : ℕ} (lam : Fin (r + 1) → ℕ)
    (f : RootJointHarmonicChain n lam (k + 1))
    (S : AdmissibleRootWedge lam (k + 1)) : PolynomialSpace r n :=
  ∑ α : PositiveRoot r, ∑ β : PositiveRoot r,
    if α = β then 0
    else
      (rootPolynomialActionCoboundaryDifferentialIncidence lam f S α β +
        rootPolynomialActionDifferentialCoboundaryIncidence lam f S β α)

theorem weightedExteriorActionHodge_apply_coe_eq_diagonal_add_offDiagonal
    {r n k : ℕ} (lam : Fin (r + 1) → ℕ)
    (f : RootJointHarmonicChain n lam (k + 1))
    (S : AdmissibleRootWedge lam (k + 1)) :
    (((((weightedExteriorActionCoboundary n lam k).comp
          (weightedExteriorActionDifferential n lam k) +
        (weightedExteriorActionDifferential n lam (k + 1)).comp
          (weightedExteriorActionCoboundary n lam (k + 1))) f S).val :
      youngMultihomogeneousSubmodule n (rootWedgeWeight lam S)) :
      PolynomialSpace r n) =
      rootPolynomialActionHodgeDiagonalIncidence lam f S +
        rootPolynomialActionHodgeOffDiagonalIncidence lam f S := by
  change
    (((weightedExteriorActionCoboundary n lam k
      (weightedExteriorActionDifferential n lam k f) S).val :
      youngMultihomogeneousSubmodule n (rootWedgeWeight lam S)) :
      PolynomialSpace r n) +
      (((weightedExteriorActionDifferential n lam (k + 1)
        (weightedExteriorActionCoboundary n lam (k + 1) f) S).val :
        youngMultihomogeneousSubmodule n (rootWedgeWeight lam S)) :
        PolynomialSpace r n) = _
  rw [weightedExteriorActionCoboundary_differential_apply_coe_eq_incidence_sum,
    weightedExteriorActionDifferential_coboundary_apply_coe_eq_incidence_sum]
  exact sum_rootIncidence_pair_eq_diagonal_add_offDiagonal
    (rootPolynomialActionCoboundaryDifferentialIncidence lam f S)
    (rootPolynomialActionDifferentialCoboundaryIncidence lam f S)

end

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 400000

open MetricCodes.Spherical.HigherHarmonicYoung

theorem activeRootRaisedWeight_cast {r : ℕ}
    (μ : Fin (r + 1) → ℕ)
    (γ : ActivePositiveRoot μ)
    (i : Fin (r + 1)) :
    ((activeRootRaisedWeight μ γ i : ℕ) : ℤ) =
      (μ i : ℤ) + rootCharge γ.val i := by
  by_cases hfirst : i = positiveRootFirst γ.val
  · subst i
    have hne := positiveRootFirst_ne_second γ.val
    simp [activeRootRaisedWeight, activeRootBaseWeight,
      rootCharge, hne]
  · by_cases hsecond : i = positiveRootSecond γ.val
    · subst i
      have hne := (positiveRootFirst_ne_second γ.val).symm
      simp [activeRootRaisedWeight, activeRootBaseWeight,
        rootCharge, hne]
      exact Int.ofNat_sub (show 1 ≤ μ (positiveRootSecond γ.val) by
        exact γ.property)
    · simp [activeRootRaisedWeight, activeRootBaseWeight,
        rootCharge, hfirst, hsecond]

theorem rootSwapUpperStructureEdge_weight {r k : ℕ}
    (lam : Fin (r + 1) → ℕ)
    (S : AdmissibleRootWedge lam k)
    (α β γ : PositiveRoot r)
    (hα : α ∈ S.val.val) (hβ : β ∉ S.val.val)
    (hadm : ∀ i,
      0 ≤ signedRootWeight lam (insert β (S.val.val.erase α)) i)
    (hstructure : rootStructureConstant β γ α ≠ 0) :
    activeRootRaisedWeight
        (rootWedgeWeight lam (rootAdmissibleSwap lam S α β hα hβ hadm))
        ⟨γ, rootAdmissibleSwap_upper_second_pos lam S α β γ hα hβ
          hadm hstructure⟩ =
      rootWedgeWeight lam S := by
  funext i
  have hupper := rootAdmissibleSwap_upper_charge lam S α β γ
    hα hβ hadm hstructure i
  have hcast := activeRootRaisedWeight_cast
    (rootWedgeWeight lam (rootAdmissibleSwap lam S α β hα hβ hadm))
    (⟨γ, rootAdmissibleSwap_upper_second_pos lam S α β γ hα hβ
      hadm hstructure⟩ :
        ActivePositiveRoot
          (rootWedgeWeight lam
            (rootAdmissibleSwap lam S α β hα hβ hadm))) i
  exact_mod_cast hcast.trans hupper

theorem rootSwapLowerStructureEdge_weight {r k : ℕ}
    (lam : Fin (r + 1) → ℕ)
    (S : AdmissibleRootWedge lam k)
    (α β γ : PositiveRoot r)
    (hα : α ∈ S.val.val) (hβ : β ∉ S.val.val)
    (hadm : ∀ i,
      0 ≤ signedRootWeight lam (insert β (S.val.val.erase α)) i)
    (hstructure : rootStructureConstant α γ β ≠ 0) :
    lowerRootWeight
        (rootWedgeWeight lam
          (rootAdmissibleSwap lam S α β hα hβ hadm)) γ =
      rootWedgeWeight lam S := by
  funext i
  have hlower := rootAdmissibleSwap_lower_charge lam S α β γ
    hα hβ hadm hstructure i
  have hcast := lowerRootWeight_cast
    (rootWedgeWeight lam (rootAdmissibleSwap lam S α β hα hβ hadm)) γ
    (rootAdmissibleSwap_lower_first_pos lam S α β γ hα hβ hadm
      hstructure) i
  exact_mod_cast hcast.trans hlower

def rootSwapUpperStructureEdge {r k : ℕ}
    (n : ℕ) (lam : Fin (r + 1) → ℕ)
    (S : AdmissibleRootWedge lam k)
    (α β γ : PositiveRoot r)
    (hα : α ∈ S.val.val) (hβ : β ∉ S.val.val)
    (hadm : ∀ i,
      0 ≤ signedRootWeight lam (insert β (S.val.val.erase α)) i)
    (hstructure : rootStructureConstant β γ α ≠ 0) :
    JointHarmonicWeightSpace n
        (rootWedgeWeight lam
          (rootAdmissibleSwap lam S α β hα hβ hadm)) →ₗ[ℝ]
      JointHarmonicWeightSpace n (rootWedgeWeight lam S) :=
  (jointHarmonicWeightCast n
    (activeRootRaisedWeight
      (rootWedgeWeight lam (rootAdmissibleSwap lam S α β hα hβ hadm))
      ⟨γ, rootAdmissibleSwap_upper_second_pos lam S α β γ hα hβ
        hadm hstructure⟩)
    (rootWedgeWeight lam S)
    (rootSwapUpperStructureEdge_weight lam S α β γ hα hβ hadm
      hstructure)).toLinearMap.comp
    (activePositiveRootRaise n
      (rootWedgeWeight lam (rootAdmissibleSwap lam S α β hα hβ hadm))
      ⟨γ, rootAdmissibleSwap_upper_second_pos lam S α β γ hα hβ
        hadm hstructure⟩)

def rootSwapLowerStructureEdge {r k : ℕ}
    (n : ℕ) (lam : Fin (r + 1) → ℕ)
    (S : AdmissibleRootWedge lam k)
    (α β γ : PositiveRoot r)
    (hα : α ∈ S.val.val) (hβ : β ∉ S.val.val)
    (hadm : ∀ i,
      0 ≤ signedRootWeight lam (insert β (S.val.val.erase α)) i)
    (hstructure : rootStructureConstant α γ β ≠ 0) :
    JointHarmonicWeightSpace n
        (rootWedgeWeight lam
          (rootAdmissibleSwap lam S α β hα hβ hadm)) →ₗ[ℝ]
      JointHarmonicWeightSpace n (rootWedgeWeight lam S) :=
  (jointHarmonicWeightCast n
    (lowerRootWeight
      (rootWedgeWeight lam (rootAdmissibleSwap lam S α β hα hβ hadm)) γ)
    (rootWedgeWeight lam S)
    (rootSwapLowerStructureEdge_weight lam S α β γ hα hβ hadm
      hstructure)).toLinearMap.comp
    (weightedPositiveRootOperator n
      (rootWedgeWeight lam (rootAdmissibleSwap lam S α β hα hβ hadm)) γ
      (rootAdmissibleSwap_lower_first_pos lam S α β γ hα hβ hadm
        hstructure))

@[simp] theorem rootSwapUpperStructureEdge_coe {r n k : ℕ}
    (lam : Fin (r + 1) → ℕ)
    (S : AdmissibleRootWedge lam k)
    (α β γ : PositiveRoot r)
    (hα : α ∈ S.val.val) (hβ : β ∉ S.val.val)
    (hadm : ∀ i,
      0 ≤ signedRootWeight lam (insert β (S.val.val.erase α)) i)
    (hstructure : rootStructureConstant β γ α ≠ 0)
    (p : JointHarmonicWeightSpace n
      (rootWedgeWeight lam
        (rootAdmissibleSwap lam S α β hα hβ hadm))) :
    (((rootSwapUpperStructureEdge n lam S α β γ hα hβ hadm hstructure p).val :
      youngMultihomogeneousSubmodule n (rootWedgeWeight lam S)) :
        PolynomialSpace r n) =
      polarization r n (positiveRootFirst γ) (positiveRootSecond γ)
    (p.val : PolynomialSpace r n) := by
  unfold rootSwapUpperStructureEdge
  rw [LinearMap.comp_apply, LinearEquiv.coe_coe,
    jointHarmonicWeightCast_coe, activePositiveRootRaise_coe]

@[simp] theorem rootSwapLowerStructureEdge_coe {r n k : ℕ}
    (lam : Fin (r + 1) → ℕ)
    (S : AdmissibleRootWedge lam k)
    (α β γ : PositiveRoot r)
    (hα : α ∈ S.val.val) (hβ : β ∉ S.val.val)
    (hadm : ∀ i,
      0 ≤ signedRootWeight lam (insert β (S.val.val.erase α)) i)
    (hstructure : rootStructureConstant α γ β ≠ 0)
    (p : JointHarmonicWeightSpace n
      (rootWedgeWeight lam
        (rootAdmissibleSwap lam S α β hα hβ hadm))) :
    (((rootSwapLowerStructureEdge n lam S α β γ hα hβ hadm hstructure p).val :
      youngMultihomogeneousSubmodule n (rootWedgeWeight lam S)) :
        PolynomialSpace r n) =
      polarization r n (positiveRootSecond γ) (positiveRootFirst γ)
    (p.val : PolynomialSpace r n) := by
  unfold rootSwapLowerStructureEdge
  rw [LinearMap.comp_apply, LinearEquiv.coe_coe,
    jointHarmonicWeightCast_coe, weightedPositiveRootOperator_coe]
  rfl

end

noncomputable section

set_option autoImplicit false

open scoped BigOperators

theorem sum_mul_rootCharge {r : ℕ}
    (u : Fin (r + 1) → ℤ) (α : PositiveRoot r) :
    (∑ i, u i * rootCharge α i) =
      u (positiveRootFirst α) - u (positiveRootSecond α) := by
  classical
  simp only [rootCharge, mul_ite, mul_one, mul_neg, mul_zero]
  have hsplit (i : Fin (r + 1)) :
      (if i = positiveRootFirst α then u i
        else if i = positiveRootSecond α then -u i else 0) =
        (if i = positiveRootFirst α then u i else 0) +
          (if i = positiveRootSecond α then -u i else 0) := by
    by_cases hi : i = positiveRootFirst α
    · subst i
      simp [positiveRootFirst_ne_second α]
    · simp [hi]
  simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]
  exact (sub_eq_add_neg _ _).symm

theorem sum_mul_rootFamilyCharge {r : ℕ}
    (u : Fin (r + 1) → ℤ) (S : Finset (PositiveRoot r)) :
    (∑ i, u i * rootFamilyCharge S i) =
      ∑ α ∈ S,
        (u (positiveRootFirst α) - u (positiveRootSecond α)) := by
  classical
  simp_rw [rootFamilyCharge, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [sum_mul_rootCharge]

theorem exists_rootFamilyCharge_ne_zero_of_nonempty {r : ℕ}
    (S : Finset (PositiveRoot r)) (hS : S.Nonempty) :
    ∃ i : Fin (r + 1), rootFamilyCharge S i ≠ 0 := by
  classical
  by_contra h
  push Not at h
  have hpair := sum_mul_rootFamilyCharge
    (fun i : Fin (r + 1) => (i.val : ℤ)) S
  have hzero :
      (∑ α ∈ S,
        (((positiveRootFirst α).val : ℤ) -
          ((positiveRootSecond α).val : ℤ))) = 0 := by
    simpa [h] using hpair.symm
  have hpositive :
      0 < ∑ α ∈ S,
        (((positiveRootSecond α).val : ℤ) -
          ((positiveRootFirst α).val : ℤ)) := by
    apply Finset.sum_pos
    · intro α _
      exact sub_pos.mpr (by
        exact_mod_cast positiveRootFirst_lt_second α)
    · exact hS
  have hcancel :
      (∑ α ∈ S,
        (((positiveRootFirst α).val : ℤ) -
          ((positiveRootSecond α).val : ℤ))) +
      (∑ α ∈ S,
        (((positiveRootSecond α).val : ℤ) -
          ((positiveRootFirst α).val : ℤ))) = 0 := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_eq_zero
    intro α _
    omega
  omega

theorem sum_signedRootWeight_root_difference {r : ℕ}
    (lam : Fin (r + 1) → ℕ) (S : Finset (PositiveRoot r)) :
    (∑ α ∈ S,
      (signedRootWeight lam S (positiveRootFirst α) -
        signedRootWeight lam S (positiveRootSecond α))) =
      (∑ α ∈ S,
        ((lam (positiveRootFirst α) : ℤ) -
          (lam (positiveRootSecond α) : ℤ))) +
        ∑ i : Fin (r + 1),
          rootFamilyCharge S i * rootFamilyCharge S i := by
  classical
  calc
    (∑ α ∈ S,
      (signedRootWeight lam S (positiveRootFirst α) -
        signedRootWeight lam S (positiveRootSecond α))) =
        ∑ i : Fin (r + 1),
          signedRootWeight lam S i * rootFamilyCharge S i :=
      (sum_mul_rootFamilyCharge (signedRootWeight lam S) S).symm
    _ = (∑ i : Fin (r + 1),
          (lam i : ℤ) * rootFamilyCharge S i) +
        ∑ i : Fin (r + 1),
          rootFamilyCharge S i * rootFamilyCharge S i := by
      simp_rw [signedRootWeight, add_mul, Finset.sum_add_distrib]
    _ = _ := by
      rw [sum_mul_rootFamilyCharge (fun i => (lam i : ℤ)) S]

theorem exists_signedRootWeight_descending_of_antitone {r : ℕ}
    (lam : Fin (r + 1) → ℕ) (hdom : Antitone lam)
    (S : Finset (PositiveRoot r)) (hS : S.Nonempty) :
    ∃ α ∈ S,
      signedRootWeight lam S (positiveRootSecond α) <
        signedRootWeight lam S (positiveRootFirst α) := by
  classical
  obtain ⟨i, hi⟩ := exists_rootFamilyCharge_ne_zero_of_nonempty S hS
  have hdominant :
      0 ≤ ∑ α ∈ S,
        ((lam (positiveRootFirst α) : ℤ) -
          (lam (positiveRootSecond α) : ℤ)) := by
    apply Finset.sum_nonneg
    intro α _
    exact sub_nonneg.mpr (by
      exact_mod_cast hdom (positiveRootFirst_lt_second α).le)
  have hsquares :
      0 < ∑ j : Fin (r + 1),
        rootFamilyCharge S j * rootFamilyCharge S j := by
    apply (Finset.sum_pos_iff_of_nonneg
      (fun j _ => mul_self_nonneg (rootFamilyCharge S j))).mpr
    exact ⟨i, Finset.mem_univ i, mul_self_pos.mpr hi⟩
  have hpositive :
      0 < ∑ α ∈ S,
        (signedRootWeight lam S (positiveRootFirst α) -
          signedRootWeight lam S (positiveRootSecond α)) := by
    rw [sum_signedRootWeight_root_difference lam S]
    omega
  by_contra h
  push Not at h
  have hnonpositive :
      (∑ α ∈ S,
        (signedRootWeight lam S (positiveRootFirst α) -
          signedRootWeight lam S (positiveRootSecond α))) ≤ 0 := by
    apply Finset.sum_nonpos
    intro α hα
    exact sub_nonpos.mpr (h α hα)
  omega

theorem exists_rootWedgeWeight_descending_of_antitone {r k : ℕ}
    (lam : Fin (r + 1) → ℕ) (hdom : Antitone lam)
    (hk : 0 < k) (S : AdmissibleRootWedge lam k) :
    ∃ α ∈ S.val.val,
      rootWedgeWeight lam S (positiveRootSecond α) <
        rootWedgeWeight lam S (positiveRootFirst α) := by
  have hnonempty : S.val.val.Nonempty :=
    Finset.card_pos.mp (by simpa [S.val.property] using hk)
  obtain ⟨α, hα, hstrict⟩ :=
    exists_signedRootWeight_descending_of_antitone
      lam hdom S.val.val hnonempty
  refine ⟨α, hα, ?_⟩
  exact_mod_cast (show
    (rootWedgeWeight lam S (positiveRootSecond α) : ℤ) <
      (rootWedgeWeight lam S (positiveRootFirst α) : ℤ) by
      simpa only [rootWedgeWeight_cast] using hstrict)

end

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 400000

open scoped BigOperators InnerProductSpace
open MetricCodes.Spherical.HigherHarmonicYoung

theorem weightedPositiveRootOperator_fischer_energy_gap
    {r n : ℕ} (μ : Fin (r + 1) → ℕ) (α : PositiveRoot r)
    (hμ : 0 < μ (positiveRootFirst α))
    (p : JointHarmonicWeightSpace n μ) :
    (jointHarmonicWeightFischerCore n (lowerRootWeight μ α)).inner
        (weightedPositiveRootOperator n μ α hμ p)
        (weightedPositiveRootOperator n μ α hμ p) =
      SpherePacking.Fischer.polynomialInner ((r + 1) * n)
        (polarization r n (positiveRootFirst α) (positiveRootSecond α)
          (p.val : PolynomialSpace r n))
        (polarization r n (positiveRootFirst α) (positiveRootSecond α)
          (p.val : PolynomialSpace r n)) +
      ((μ (positiveRootFirst α) : ℝ) -
        (μ (positiveRootSecond α) : ℝ)) *
          (jointHarmonicWeightFischerCore n μ).inner p p := by
  have hfirst := youngMultihomogeneous_rowEuler μ p.val
    (positiveRootFirst α)
  have hsecond := youngMultihomogeneous_rowEuler μ p.val
    (positiveRootSecond α)
  have hcomm := FullRankClebsch.oppositePolarization_commutator
    (positiveRootFirst α) (positiveRootSecond α)
    (p.val : PolynomialSpace r n)
  rw [hfirst, hsecond] at hcomm
  have hpair := congrArg
    (fun q : PolynomialSpace r n =>
      SpherePacking.Fischer.polynomialInner ((r + 1) * n)
        q (p.val : PolynomialSpace r n)) hcomm
  have hlower :
      SpherePacking.Fischer.polynomialInner ((r + 1) * n)
        (polarization r n (positiveRootFirst α) (positiveRootSecond α)
          (polarization r n (positiveRootSecond α) (positiveRootFirst α)
            (p.val : PolynomialSpace r n)))
        (p.val : PolynomialSpace r n) =
      SpherePacking.Fischer.polynomialInner ((r + 1) * n)
        (polarization r n (positiveRootSecond α) (positiveRootFirst α)
          (p.val : PolynomialSpace r n))
        (polarization r n (positiveRootSecond α) (positiveRootFirst α)
          (p.val : PolynomialSpace r n)) :=
    polynomialInner_polarization_harmonicLift
      (positiveRootFirst α) (positiveRootSecond α)
      (polarization r n (positiveRootSecond α) (positiveRootFirst α)
        (p.val : PolynomialSpace r n))
      (p.val : PolynomialSpace r n)
  have hupper :
      SpherePacking.Fischer.polynomialInner ((r + 1) * n)
        (polarization r n (positiveRootSecond α) (positiveRootFirst α)
          (polarization r n (positiveRootFirst α) (positiveRootSecond α)
            (p.val : PolynomialSpace r n)))
        (p.val : PolynomialSpace r n) =
      SpherePacking.Fischer.polynomialInner ((r + 1) * n)
        (polarization r n (positiveRootFirst α) (positiveRootSecond α)
          (p.val : PolynomialSpace r n))
        (polarization r n (positiveRootFirst α) (positiveRootSecond α)
          (p.val : PolynomialSpace r n)) :=
    polynomialInner_polarization_harmonicLift
      (positiveRootSecond α) (positiveRootFirst α)
      (polarization r n (positiveRootFirst α) (positiveRootSecond α)
        (p.val : PolynomialSpace r n))
      (p.val : PolynomialSpace r n)
  rw [SpherePacking.Fischer.polynomialInner_add_left,
    SpherePacking.Fischer.polynomialInner_add_left,
    SpherePacking.Fischer.polynomialInner_smul_left,
    SpherePacking.Fischer.polynomialInner_smul_left,
    hlower, hupper] at hpair
  rw [jointHarmonicWeightFischerCore_inner,
    jointHarmonicWeightFischerCore_inner]
  change
    SpherePacking.Fischer.polynomialInner ((r + 1) * n)
        (polarization r n (positiveRootSecond α) (positiveRootFirst α)
          (p.val : PolynomialSpace r n))
        (polarization r n (positiveRootSecond α) (positiveRootFirst α)
          (p.val : PolynomialSpace r n)) = _
  linear_combination hpair

theorem weightedPositiveRootOperator_fischer_energy_ge_gap
    {r n : ℕ} (μ : Fin (r + 1) → ℕ) (α : PositiveRoot r)
    (hμ : 0 < μ (positiveRootFirst α))
    (p : JointHarmonicWeightSpace n μ) :
    ((μ (positiveRootFirst α) : ℝ) -
      (μ (positiveRootSecond α) : ℝ)) *
        (jointHarmonicWeightFischerCore n μ).inner p p ≤
      (jointHarmonicWeightFischerCore n (lowerRootWeight μ α)).inner
        (weightedPositiveRootOperator n μ α hμ p)
        (weightedPositiveRootOperator n μ α hμ p) := by
  rw [weightedPositiveRootOperator_fischer_energy_gap μ α hμ p]
  have hnonneg := SpherePacking.Fischer.polynomialInner_self_nonneg
    ((r + 1) * n)
    (polarization r n (positiveRootFirst α) (positiveRootSecond α)
      (p.val : PolynomialSpace r n))
  linarith

abbrev IncludedDescendingPositiveRoot {r k : ℕ}
    (lam : Fin (r + 1) → ℕ)
    (S : AdmissibleRootWedge lam k) :=
  {α : PositiveRoot r //
    α ∈ S.val.val ∧
      rootWedgeWeight lam S (positiveRootSecond α) <
        rootWedgeWeight lam S (positiveRootFirst α)}

theorem includedDescendingPositiveRoot_nonempty_of_antitone
    {r k : ℕ} (lam : Fin (r + 1) → ℕ)
    (hdom : Antitone lam) (hk : 0 < k)
    (S : AdmissibleRootWedge lam k) :
    Nonempty (IncludedDescendingPositiveRoot lam S) := by
  obtain ⟨α, hα, hstrict⟩ :=
    exists_rootWedgeWeight_descending_of_antitone lam hdom hk S
  exact ⟨⟨α, hα, hstrict⟩⟩

theorem includedDescendingPositiveRoot_first_pos
    {r k : ℕ} (lam : Fin (r + 1) → ℕ)
    (S : AdmissibleRootWedge lam k)
    (α : IncludedDescendingPositiveRoot lam S) :
    0 < rootWedgeWeight lam S (positiveRootFirst α.val) := by
  omega

def includedDescendingPositiveRootOperator
    {r k : ℕ} (n : ℕ) (lam : Fin (r + 1) → ℕ)
    (S : AdmissibleRootWedge lam k)
    (α : IncludedDescendingPositiveRoot lam S) :
    JointHarmonicWeightSpace n (rootWedgeWeight lam S) →ₗ[ℝ]
      JointHarmonicWeightSpace n
        (lowerRootWeight (rootWedgeWeight lam S) α.val) :=
  weightedPositiveRootOperator n (rootWedgeWeight lam S) α.val
    (includedDescendingPositiveRoot_first_pos lam S α)

def includedDescendingPositiveRootOperatorStar
    {r k : ℕ} (n : ℕ) (lam : Fin (r + 1) → ℕ)
    (S : AdmissibleRootWedge lam k)
    (α : IncludedDescendingPositiveRoot lam S) :
    JointHarmonicWeightSpace n
        (lowerRootWeight (rootWedgeWeight lam S) α.val) →ₗ[ℝ]
      JointHarmonicWeightSpace n (rootWedgeWeight lam S) :=
  weightedPositiveRootOperatorStar n (rootWedgeWeight lam S) α.val
    (includedDescendingPositiveRoot_first_pos lam S α)

theorem includedDescendingPositiveRoot_fischer_adjoint
    {r n k : ℕ} (lam : Fin (r + 1) → ℕ)
    (S : AdmissibleRootWedge lam k)
    (α : IncludedDescendingPositiveRoot lam S)
    (p : JointHarmonicWeightSpace n
      (lowerRootWeight (rootWedgeWeight lam S) α.val))
    (q : JointHarmonicWeightSpace n (rootWedgeWeight lam S)) :
    (jointHarmonicWeightFischerCore n (rootWedgeWeight lam S)).inner
      (includedDescendingPositiveRootOperatorStar n lam S α p) q =
        (jointHarmonicWeightFischerCore n
          (lowerRootWeight (rootWedgeWeight lam S) α.val)).inner p
            (includedDescendingPositiveRootOperator n lam S α q) := by
  rw [jointHarmonicWeightFischerCore_inner,
    jointHarmonicWeightFischerCore_inner]
  exact polynomialInner_polarization_harmonicLift
    (positiveRootFirst α.val) (positiveRootSecond α.val)
    (p.val : PolynomialSpace r n) (q.val : PolynomialSpace r n)

def includedDescendingPositiveRootFischerLaplacian
    {r k : ℕ} (n : ℕ) (lam : Fin (r + 1) → ℕ)
    (S : AdmissibleRootWedge lam k) :
    JointHarmonicWeightSpace n (rootWedgeWeight lam S) →ₗ[ℝ]
      JointHarmonicWeightSpace n (rootWedgeWeight lam S) :=
  finiteFischerRootLaplacian
    (ι := IncludedDescendingPositiveRoot lam S)
    (V := JointHarmonicWeightSpace n (rootWedgeWeight lam S))
    (fun α : IncludedDescendingPositiveRoot lam S =>
      JointHarmonicWeightSpace n
        (lowerRootWeight (rootWedgeWeight lam S) α.val))
    (includedDescendingPositiveRootOperator n lam S)
    (includedDescendingPositiveRootOperatorStar n lam S)

theorem includedDescendingPositiveRootFischerLaplacian_energy
    {r n k : ℕ} (lam : Fin (r + 1) → ℕ)
    (S : AdmissibleRootWedge lam k)
    (p : JointHarmonicWeightSpace n (rootWedgeWeight lam S)) :
    (jointHarmonicWeightFischerCore n (rootWedgeWeight lam S)).inner p
      (includedDescendingPositiveRootFischerLaplacian n lam S p) =
        ∑ α : IncludedDescendingPositiveRoot lam S,
          (jointHarmonicWeightFischerCore n
            (lowerRootWeight (rootWedgeWeight lam S) α.val)).inner
              (includedDescendingPositiveRootOperator n lam S α p)
              (includedDescendingPositiveRootOperator n lam S α p) := by
  exact finiteFischerRootLaplacian_energy
    (jointHarmonicWeightFischerCore n (rootWedgeWeight lam S))
    (fun α : IncludedDescendingPositiveRoot lam S =>
      JointHarmonicWeightSpace n
        (lowerRootWeight (rootWedgeWeight lam S) α.val))
    (fun α => jointHarmonicWeightFischerCore n
      (lowerRootWeight (rootWedgeWeight lam S) α.val))
    (includedDescendingPositiveRootOperator n lam S)
    (includedDescendingPositiveRootOperatorStar n lam S)
    (includedDescendingPositiveRoot_fischer_adjoint lam S) p

theorem includedDescendingPositiveRootFischerLaplacian_energy_ge_self
    {r n k : ℕ} (lam : Fin (r + 1) → ℕ)
    (S : AdmissibleRootWedge lam k)
    (α : IncludedDescendingPositiveRoot lam S)
    (p : JointHarmonicWeightSpace n (rootWedgeWeight lam S)) :
    (jointHarmonicWeightFischerCore n (rootWedgeWeight lam S)).inner p p ≤
      (jointHarmonicWeightFischerCore n (rootWedgeWeight lam S)).inner p
        (includedDescendingPositiveRootFischerLaplacian n lam S p) := by
  rw [includedDescendingPositiveRootFischerLaplacian_energy lam S p]
  have hterm :
      (jointHarmonicWeightFischerCore n
        (lowerRootWeight (rootWedgeWeight lam S) α.val)).inner
          (includedDescendingPositiveRootOperator n lam S α p)
          (includedDescendingPositiveRootOperator n lam S α p) ≤
        ∑ β : IncludedDescendingPositiveRoot lam S,
          (jointHarmonicWeightFischerCore n
            (lowerRootWeight (rootWedgeWeight lam S) β.val)).inner
              (includedDescendingPositiveRootOperator n lam S β p)
              (includedDescendingPositiveRootOperator n lam S β p) := by
    exact Finset.single_le_sum
      (fun β _ => by
        simpa using (jointHarmonicWeightFischerCore n
          (lowerRootWeight (rootWedgeWeight lam S) β.val)).re_inner_nonneg
            (includedDescendingPositiveRootOperator n lam S β p))
      (Finset.mem_univ α)
  have hnat :
      rootWedgeWeight lam S (positiveRootSecond α.val) + 1 ≤
        rootWedgeWeight lam S (positiveRootFirst α.val) := by
    omega
  have hreal :
      ((rootWedgeWeight lam S (positiveRootSecond α.val) + 1 : ℕ) : ℝ) ≤
        (rootWedgeWeight lam S (positiveRootFirst α.val) : ℝ) := by
    exact_mod_cast hnat
  push_cast at hreal
  have hgap :
      (1 : ℝ) ≤ (rootWedgeWeight lam S (positiveRootFirst α.val) : ℝ) -
        (rootWedgeWeight lam S (positiveRootSecond α.val) : ℝ) := by
    linarith
  have hself :
      0 ≤ (jointHarmonicWeightFischerCore n
        (rootWedgeWeight lam S)).inner p p := by
    simpa using (jointHarmonicWeightFischerCore n
      (rootWedgeWeight lam S)).re_inner_nonneg p
  have hone := mul_le_mul_of_nonneg_right hgap hself
  have hroot := weightedPositiveRootOperator_fischer_energy_ge_gap
    (rootWedgeWeight lam S) α.val
    (includedDescendingPositiveRoot_first_pos lam S α) p
  exact le_trans (by simpa using hone) (le_trans hroot hterm)

def rootJointHarmonicIncludedDescendingFischerLaplacian {r : ℕ}
    (n : ℕ) (lam : Fin (r + 1) → ℕ) (k : ℕ) :
    RootJointHarmonicChain n lam k →ₗ[ℝ]
      RootJointHarmonicChain n lam k :=
  LinearMap.pi fun S : AdmissibleRootWedge lam k =>
    (includedDescendingPositiveRootFischerLaplacian n lam S).comp
      (LinearMap.proj S :
        RootJointHarmonicChain n lam k →ₗ[ℝ]
          JointHarmonicWeightSpace n (rootWedgeWeight lam S))

@[simp] theorem rootJointHarmonicIncludedDescendingFischerLaplacian_apply
    {r n k : ℕ} (lam : Fin (r + 1) → ℕ)
    (f : RootJointHarmonicChain n lam k)
    (S : AdmissibleRootWedge lam k) :
    rootJointHarmonicIncludedDescendingFischerLaplacian n lam k f S =
      includedDescendingPositiveRootFischerLaplacian n lam S (f S) := rfl

theorem rootJointHarmonicIncludedDescendingFischerLaplacian_energy_ge_self
    {r n k : ℕ} (lam : Fin (r + 1) → ℕ)
    (hdom : Antitone lam) (hk : 0 < k)
    (f : RootJointHarmonicChain n lam k) :
    (rootJointHarmonicChainFischerCore n lam k).inner f f ≤
      (rootJointHarmonicChainFischerCore n lam k).inner f
        (rootJointHarmonicIncludedDescendingFischerLaplacian n lam k f) := by
  rw [rootJointHarmonicChainFischerCore_inner,
    rootJointHarmonicChainFischerCore_inner]
  apply Finset.sum_le_sum
  intro S _
  exact includedDescendingPositiveRootFischerLaplacian_energy_ge_self
    lam S
      (Classical.choice
        (includedDescendingPositiveRoot_nonempty_of_antitone
          lam hdom hk S)) (f S)

theorem rootJointHarmonicIncludedDescendingFischerLaplacian_energy_pos
    {r n k : ℕ} (lam : Fin (r + 1) → ℕ)
    (hdom : Antitone lam) (hk : 0 < k)
    (f : RootJointHarmonicChain n lam k) (hf : f ≠ 0) :
    0 < (rootJointHarmonicChainFischerCore n lam k).inner f
      (rootJointHarmonicIncludedDescendingFischerLaplacian n lam k f) := by
  have hnonneg := (rootJointHarmonicChainFischerCore n lam k).re_inner_nonneg f
  have hnonzero :
      (rootJointHarmonicChainFischerCore n lam k).inner f f ≠ 0 := by
    intro h
    exact hf ((rootJointHarmonicChainFischerCore n lam k).definite f h)
  have hpositive :
      0 < (rootJointHarmonicChainFischerCore n lam k).inner f f :=
    lt_of_le_of_ne (by simpa using hnonneg) (Ne.symm hnonzero)
  exact lt_of_lt_of_le hpositive
    (rootJointHarmonicIncludedDescendingFischerLaplacian_energy_ge_self
      lam hdom hk f)

end

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 400000

open scoped BigOperators InnerProductSpace
open MetricCodes.Spherical.HigherHarmonicYoung

abbrev IncludedNondescendingPositiveRoot {r k : ℕ}
    (lam : Fin (r + 1) → ℕ)
    (S : AdmissibleRootWedge lam k) :=
  {α : PositiveRoot r //
    α ∈ S.val.val ∧
      0 < rootWedgeWeight lam S (positiveRootFirst α) ∧
        rootWedgeWeight lam S (positiveRootFirst α) ≤
          rootWedgeWeight lam S (positiveRootSecond α)}

abbrev ExcludedActivePositiveRoot {r k : ℕ}
    (lam : Fin (r + 1) → ℕ)
    (S : AdmissibleRootWedge lam k) :=
  {α : PositiveRoot r //
    α ∉ S.val.val ∧
      0 < rootWedgeWeight lam S (positiveRootSecond α)}

def includedNondescendingPositiveRootOperator
    {r k : ℕ} (n : ℕ) (lam : Fin (r + 1) → ℕ)
    (S : AdmissibleRootWedge lam k)
    (α : IncludedNondescendingPositiveRoot lam S) :
    JointHarmonicWeightSpace n (rootWedgeWeight lam S) →ₗ[ℝ]
      JointHarmonicWeightSpace n
        (lowerRootWeight (rootWedgeWeight lam S) α.val) :=
  weightedPositiveRootOperator n (rootWedgeWeight lam S) α.val
    α.property.2.1

def includedNondescendingPositiveRootOperatorStar
    {r k : ℕ} (n : ℕ) (lam : Fin (r + 1) → ℕ)
    (S : AdmissibleRootWedge lam k)
    (α : IncludedNondescendingPositiveRoot lam S) :
    JointHarmonicWeightSpace n
        (lowerRootWeight (rootWedgeWeight lam S) α.val) →ₗ[ℝ]
      JointHarmonicWeightSpace n (rootWedgeWeight lam S) :=
  weightedPositiveRootOperatorStar n (rootWedgeWeight lam S) α.val
    α.property.2.1

theorem includedNondescendingPositiveRoot_fischer_adjoint
    {r n k : ℕ} (lam : Fin (r + 1) → ℕ)
    (S : AdmissibleRootWedge lam k)
    (α : IncludedNondescendingPositiveRoot lam S)
    (p : JointHarmonicWeightSpace n
      (lowerRootWeight (rootWedgeWeight lam S) α.val))
    (q : JointHarmonicWeightSpace n (rootWedgeWeight lam S)) :
    (jointHarmonicWeightFischerCore n (rootWedgeWeight lam S)).inner
        (includedNondescendingPositiveRootOperatorStar n lam S α p) q =
      (jointHarmonicWeightFischerCore n
        (lowerRootWeight (rootWedgeWeight lam S) α.val)).inner
          p (includedNondescendingPositiveRootOperator n lam S α q) := by
  rw [jointHarmonicWeightFischerCore_inner,
    jointHarmonicWeightFischerCore_inner]
  exact polynomialInner_polarization_harmonicLift
    (positiveRootFirst α.val) (positiveRootSecond α.val)
    (p.val : PolynomialSpace r n) (q.val : PolynomialSpace r n)

def includedNondescendingPositiveRootFischerLaplacian
    {r k : ℕ} (n : ℕ) (lam : Fin (r + 1) → ℕ)
    (S : AdmissibleRootWedge lam k) :
    JointHarmonicWeightSpace n (rootWedgeWeight lam S) →ₗ[ℝ]
      JointHarmonicWeightSpace n (rootWedgeWeight lam S) :=
  finiteFischerRootLaplacian
    (ι := IncludedNondescendingPositiveRoot lam S)
    (V := JointHarmonicWeightSpace n (rootWedgeWeight lam S))
    (fun α : IncludedNondescendingPositiveRoot lam S =>
      JointHarmonicWeightSpace n
        (lowerRootWeight (rootWedgeWeight lam S) α.val))
    (includedNondescendingPositiveRootOperator n lam S)
    (includedNondescendingPositiveRootOperatorStar n lam S)

def excludedActivePositiveRootOperator
    {r k : ℕ} (n : ℕ) (lam : Fin (r + 1) → ℕ)
    (S : AdmissibleRootWedge lam k)
    (α : ExcludedActivePositiveRoot lam S) :
    JointHarmonicWeightSpace n (rootWedgeWeight lam S) →ₗ[ℝ]
      JointHarmonicWeightSpace n
        (activeRootRaisedWeight (rootWedgeWeight lam S)
          ⟨α.val, α.property.2⟩) :=
  activePositiveRootRaise n (rootWedgeWeight lam S)
    ⟨α.val, α.property.2⟩

def excludedActivePositiveRootOperatorStar
    {r k : ℕ} (n : ℕ) (lam : Fin (r + 1) → ℕ)
    (S : AdmissibleRootWedge lam k)
    (α : ExcludedActivePositiveRoot lam S) :
    JointHarmonicWeightSpace n
        (activeRootRaisedWeight (rootWedgeWeight lam S)
          ⟨α.val, α.property.2⟩) →ₗ[ℝ]
      JointHarmonicWeightSpace n (rootWedgeWeight lam S) :=
  activePositiveRootLower n (rootWedgeWeight lam S)
    ⟨α.val, α.property.2⟩

theorem excludedActivePositiveRoot_fischer_adjoint
    {r n k : ℕ} (lam : Fin (r + 1) → ℕ)
    (S : AdmissibleRootWedge lam k)
    (α : ExcludedActivePositiveRoot lam S)
    (p : JointHarmonicWeightSpace n
      (activeRootRaisedWeight (rootWedgeWeight lam S)
        ⟨α.val, α.property.2⟩))
    (q : JointHarmonicWeightSpace n (rootWedgeWeight lam S)) :
    (jointHarmonicWeightFischerCore n (rootWedgeWeight lam S)).inner
      (excludedActivePositiveRootOperatorStar n lam S α p) q =
      (jointHarmonicWeightFischerCore n
        (activeRootRaisedWeight (rootWedgeWeight lam S)
          ⟨α.val, α.property.2⟩)).inner
        p (excludedActivePositiveRootOperator n lam S α q) :=
  activePositiveRoot_fischer_adjoint
    (rootWedgeWeight lam S) ⟨α.val, α.property.2⟩ p q

def excludedActivePositiveRootFischerLaplacian
    {r k : ℕ} (n : ℕ) (lam : Fin (r + 1) → ℕ)
    (S : AdmissibleRootWedge lam k) :
    JointHarmonicWeightSpace n (rootWedgeWeight lam S) →ₗ[ℝ]
      JointHarmonicWeightSpace n (rootWedgeWeight lam S) :=
  finiteFischerRootLaplacian
    (ι := ExcludedActivePositiveRoot lam S)
    (V := JointHarmonicWeightSpace n (rootWedgeWeight lam S))
    (fun α : ExcludedActivePositiveRoot lam S =>
      JointHarmonicWeightSpace n
        (activeRootRaisedWeight (rootWedgeWeight lam S)
          ⟨α.val, α.property.2⟩))
    (excludedActivePositiveRootOperator n lam S)
    (excludedActivePositiveRootOperatorStar n lam S)

def rootJointHarmonicHodgeDiagonal {r : ℕ}
    (n : ℕ) (lam : Fin (r + 1) → ℕ) (k : ℕ) :
    RootJointHarmonicChain n lam k →ₗ[ℝ]
      RootJointHarmonicChain n lam k :=
  LinearMap.pi fun S : AdmissibleRootWedge lam k =>
    (includedDescendingPositiveRootFischerLaplacian n lam S +
      includedNondescendingPositiveRootFischerLaplacian n lam S +
      excludedActivePositiveRootFischerLaplacian n lam S).comp
        (LinearMap.proj S)

@[simp] theorem rootJointHarmonicHodgeDiagonal_apply {r n k : ℕ}
    (lam : Fin (r + 1) → ℕ)
    (f : RootJointHarmonicChain n lam k)
    (S : AdmissibleRootWedge lam k) :
    rootJointHarmonicHodgeDiagonal n lam k f S =
      includedDescendingPositiveRootFischerLaplacian n lam S (f S) +
        includedNondescendingPositiveRootFischerLaplacian n lam S (f S) +
        excludedActivePositiveRootFischerLaplacian n lam S (f S) := rfl

theorem includedNondescendingPositiveRootFischerLaplacian_energy
    {r n k : ℕ} (lam : Fin (r + 1) → ℕ)
    (S : AdmissibleRootWedge lam k)
    (p : JointHarmonicWeightSpace n (rootWedgeWeight lam S)) :
    (jointHarmonicWeightFischerCore n (rootWedgeWeight lam S)).inner p
      (includedNondescendingPositiveRootFischerLaplacian n lam S p) =
        ∑ α : IncludedNondescendingPositiveRoot lam S,
          (jointHarmonicWeightFischerCore n
            (lowerRootWeight (rootWedgeWeight lam S) α.val)).inner
              (includedNondescendingPositiveRootOperator n lam S α p)
              (includedNondescendingPositiveRootOperator n lam S α p) := by
  exact finiteFischerRootLaplacian_energy
    (jointHarmonicWeightFischerCore n (rootWedgeWeight lam S))
    (fun α : IncludedNondescendingPositiveRoot lam S =>
      JointHarmonicWeightSpace n
        (lowerRootWeight (rootWedgeWeight lam S) α.val))
    (fun α => jointHarmonicWeightFischerCore n
      (lowerRootWeight (rootWedgeWeight lam S) α.val))
    (includedNondescendingPositiveRootOperator n lam S)
    (includedNondescendingPositiveRootOperatorStar n lam S)
    (includedNondescendingPositiveRoot_fischer_adjoint lam S) p

theorem includedNondescendingPositiveRootFischerLaplacian_energy_nonneg
    {r n k : ℕ} (lam : Fin (r + 1) → ℕ)
    (S : AdmissibleRootWedge lam k)
    (p : JointHarmonicWeightSpace n (rootWedgeWeight lam S)) :
    0 ≤ (jointHarmonicWeightFischerCore n (rootWedgeWeight lam S)).inner p
      (includedNondescendingPositiveRootFischerLaplacian n lam S p) := by
  rw [includedNondescendingPositiveRootFischerLaplacian_energy]
  apply Finset.sum_nonneg
  intro α _
  exact (jointHarmonicWeightFischerCore n
    (lowerRootWeight (rootWedgeWeight lam S) α.val)).re_inner_nonneg
      (includedNondescendingPositiveRootOperator n lam S α p)

theorem excludedActivePositiveRootFischerLaplacian_energy
    {r n k : ℕ} (lam : Fin (r + 1) → ℕ)
    (S : AdmissibleRootWedge lam k)
    (p : JointHarmonicWeightSpace n (rootWedgeWeight lam S)) :
    (jointHarmonicWeightFischerCore n (rootWedgeWeight lam S)).inner p
      (excludedActivePositiveRootFischerLaplacian n lam S p) =
        ∑ α : ExcludedActivePositiveRoot lam S,
          (jointHarmonicWeightFischerCore n
            (activeRootRaisedWeight (rootWedgeWeight lam S)
              ⟨α.val, α.property.2⟩)).inner
                (excludedActivePositiveRootOperator n lam S α p)
                (excludedActivePositiveRootOperator n lam S α p) := by
  exact finiteFischerRootLaplacian_energy
    (jointHarmonicWeightFischerCore n (rootWedgeWeight lam S))
    (fun α : ExcludedActivePositiveRoot lam S =>
      JointHarmonicWeightSpace n
        (activeRootRaisedWeight (rootWedgeWeight lam S)
          ⟨α.val, α.property.2⟩))
    (fun α => jointHarmonicWeightFischerCore n
      (activeRootRaisedWeight (rootWedgeWeight lam S)
        ⟨α.val, α.property.2⟩))
    (excludedActivePositiveRootOperator n lam S)
    (excludedActivePositiveRootOperatorStar n lam S)
    (excludedActivePositiveRoot_fischer_adjoint lam S) p

theorem excludedActivePositiveRootFischerLaplacian_energy_nonneg
    {r n k : ℕ} (lam : Fin (r + 1) → ℕ)
    (S : AdmissibleRootWedge lam k)
    (p : JointHarmonicWeightSpace n (rootWedgeWeight lam S)) :
    0 ≤ (jointHarmonicWeightFischerCore n (rootWedgeWeight lam S)).inner p
      (excludedActivePositiveRootFischerLaplacian n lam S p) := by
  rw [excludedActivePositiveRootFischerLaplacian_energy]
  apply Finset.sum_nonneg
  intro α _
  exact (jointHarmonicWeightFischerCore n
    (activeRootRaisedWeight (rootWedgeWeight lam S)
      ⟨α.val, α.property.2⟩)).re_inner_nonneg
        (excludedActivePositiveRootOperator n lam S α p)

theorem rootJointHarmonicHodgeDiagonal_energy_ge_included
    {r n k : ℕ} (lam : Fin (r + 1) → ℕ)
    (f : RootJointHarmonicChain n lam k) :
    (rootJointHarmonicChainFischerCore n lam k).inner f
      (rootJointHarmonicIncludedDescendingFischerLaplacian n lam k f) ≤
      (rootJointHarmonicChainFischerCore n lam k).inner f
        (rootJointHarmonicHodgeDiagonal n lam k f) := by
  rw [rootJointHarmonicChainFischerCore_inner,
    rootJointHarmonicChainFischerCore_inner]
  apply Finset.sum_le_sum
  intro S _
  rw [rootJointHarmonicIncludedDescendingFischerLaplacian_apply,
    rootJointHarmonicHodgeDiagonal_apply,
    jointHarmonicWeightFischerCore_inner,
    jointHarmonicWeightFischerCore_inner]
  change
    SpherePacking.Fischer.polynomialInner ((r + 1) * n)
        ((f S).val : PolynomialSpace r n)
        (((includedDescendingPositiveRootFischerLaplacian n lam S
          (f S)).val : youngMultihomogeneousSubmodule n
            (rootWedgeWeight lam S)) : PolynomialSpace r n) ≤
      SpherePacking.Fischer.polynomialInner ((r + 1) * n)
        ((f S).val : PolynomialSpace r n)
        ((((includedDescendingPositiveRootFischerLaplacian n lam S (f S)).val :
            youngMultihomogeneousSubmodule n (rootWedgeWeight lam S)) :
              PolynomialSpace r n) +
          (((includedNondescendingPositiveRootFischerLaplacian n lam S
              (f S)).val : youngMultihomogeneousSubmodule n
                (rootWedgeWeight lam S)) : PolynomialSpace r n) +
          (((excludedActivePositiveRootFischerLaplacian n lam S
              (f S)).val : youngMultihomogeneousSubmodule n
                (rootWedgeWeight lam S)) : PolynomialSpace r n))
  rw [SpherePacking.Fischer.polynomialInner_add_right,
    SpherePacking.Fischer.polynomialInner_add_right]
  have hnonneg :=
    includedNondescendingPositiveRootFischerLaplacian_energy_nonneg
      lam S (f S)
  have hexcluded :=
    excludedActivePositiveRootFischerLaplacian_energy_nonneg
      lam S (f S)
  rw [jointHarmonicWeightFischerCore_inner] at hnonneg hexcluded
  linarith

end

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 400000

open scoped BigOperators
open MetricCodes.Spherical.HigherHarmonicYoung

def rootSwapExteriorHodgeSign {r k : ℕ}
    {lam : Fin (r + 1) → ℕ}
    (S : AdmissibleRootWedge lam k)
    (α β : PositiveRoot r) : ℝ :=
  realExteriorRootSign S.val.val α *
    realExteriorRootSign (insert β (S.val.val.erase α)) β

def rootJointHarmonicActionUpperRootStructureCross {r : ℕ}
    (n : ℕ) (lam : Fin (r + 1) → ℕ) (k : ℕ) :
    RootJointHarmonicChain n lam k →ₗ[ℝ]
      RootJointHarmonicChain n lam k := by
  classical
  refine LinearMap.pi fun S : AdmissibleRootWedge lam k => ?_
  exact ∑ α : PositiveRoot r,
    if hα : α ∈ S.val.val then
      ∑ β : PositiveRoot r,
        if hβ : β ∈ S.val.val then 0
        else if hadm : ∀ i,
            0 ≤ signedRootWeight lam (insert β (S.val.val.erase α)) i then
          ∑ γ : PositiveRoot r,
            if hγ : rootStructureConstant β γ α = 0 then 0
            else (rootSwapExteriorHodgeSign S α β *
                rootStructureConstant β γ α) •
              (rootSwapUpperStructureEdge n lam S α β γ hα hβ hadm hγ).comp
                (LinearMap.proj
                  (rootAdmissibleSwap lam S α β hα hβ hadm))
        else 0
    else 0

def rootJointHarmonicActionLowerRootStructureCross {r : ℕ}
    (n : ℕ) (lam : Fin (r + 1) → ℕ) (k : ℕ) :
    RootJointHarmonicChain n lam k →ₗ[ℝ]
      RootJointHarmonicChain n lam k := by
  classical
  refine LinearMap.pi fun S : AdmissibleRootWedge lam k => ?_
  exact ∑ α : PositiveRoot r,
    if hα : α ∈ S.val.val then
      ∑ β : PositiveRoot r,
        if hβ : β ∈ S.val.val then 0
        else if hadm : ∀ i,
            0 ≤ signedRootWeight lam (insert β (S.val.val.erase α)) i then
          ∑ γ : PositiveRoot r,
            if hγ : rootStructureConstant α γ β = 0 then 0
            else (rootSwapExteriorHodgeSign S α β *
                rootStructureConstant α γ β) •
              (rootSwapLowerStructureEdge n lam S α β γ hα hβ hadm hγ).comp
                (LinearMap.proj
                  (rootAdmissibleSwap lam S α β hα hβ hadm))
        else 0
    else 0

def rootJointHarmonicActionHodgeOffDiagonal {r : ℕ}
    (n : ℕ) (lam : Fin (r + 1) → ℕ) (k : ℕ) :
    RootJointHarmonicChain n lam k →ₗ[ℝ]
      RootJointHarmonicChain n lam k :=
  rootJointHarmonicActionUpperRootStructureCross n lam k +
    rootJointHarmonicActionLowerRootStructureCross n lam k

end

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 400000

open scoped BigOperators
open MetricCodes.Spherical.HigherHarmonicYoung

theorem rootJointHarmonicActionUpperRootStructureCross_apply
    {r n k : ℕ} (lam : Fin (r + 1) → ℕ)
    (f : RootJointHarmonicChain n lam k)
    (S : AdmissibleRootWedge lam k) :
    rootJointHarmonicActionUpperRootStructureCross n lam k f S =
      ∑ α : PositiveRoot r,
        if hα : α ∈ S.val.val then
          ∑ β : PositiveRoot r,
            if hβ : β ∈ S.val.val then 0
            else if hadm : ∀ i,
                0 ≤ signedRootWeight lam (insert β (S.val.val.erase α)) i then
              ∑ γ : PositiveRoot r,
                if hγ : rootStructureConstant β γ α = 0 then 0
                else (rootSwapExteriorHodgeSign S α β *
                    rootStructureConstant β γ α) •
                  rootSwapUpperStructureEdge n lam S α β γ hα hβ hadm hγ
                    (f (rootAdmissibleSwap lam S α β hα hβ hadm))
            else 0
        else 0 := by
  classical
  unfold rootJointHarmonicActionUpperRootStructureCross
  change
    (∑ α : PositiveRoot r,
      if hα : α ∈ S.val.val then
        ∑ β : PositiveRoot r,
          if hβ : β ∈ S.val.val then 0
          else if hadm : ∀ i,
              0 ≤ signedRootWeight lam (insert β (S.val.val.erase α)) i then
            ∑ γ : PositiveRoot r,
              if hγ : rootStructureConstant β γ α = 0 then 0
              else (rootSwapExteriorHodgeSign S α β *
                  rootStructureConstant β γ α) •
                (rootSwapUpperStructureEdge n lam S α β γ hα hβ hadm hγ).comp
                  (LinearMap.proj
                    (rootAdmissibleSwap lam S α β hα hβ hadm))
          else 0
      else 0) f = _
  rw [LinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro α _
  split_ifs with hα
  · rw [LinearMap.sum_apply]
    apply Finset.sum_congr rfl
    intro β _
    split_ifs with hβ hadm
    · rfl
    · rw [LinearMap.sum_apply]
      apply Finset.sum_congr rfl
      intro γ _
      split_ifs with hγ
      · rfl
      · rfl
    · rfl
  · rfl

theorem rootJointHarmonicActionLowerRootStructureCross_apply
    {r n k : ℕ} (lam : Fin (r + 1) → ℕ)
    (f : RootJointHarmonicChain n lam k)
    (S : AdmissibleRootWedge lam k) :
    rootJointHarmonicActionLowerRootStructureCross n lam k f S =
      ∑ α : PositiveRoot r,
        if hα : α ∈ S.val.val then
          ∑ β : PositiveRoot r,
            if hβ : β ∈ S.val.val then 0
            else if hadm : ∀ i,
                0 ≤ signedRootWeight lam (insert β (S.val.val.erase α)) i then
              ∑ γ : PositiveRoot r,
                if hγ : rootStructureConstant α γ β = 0 then 0
                else (rootSwapExteriorHodgeSign S α β *
                    rootStructureConstant α γ β) •
                  rootSwapLowerStructureEdge n lam S α β γ hα hβ hadm hγ
                    (f (rootAdmissibleSwap lam S α β hα hβ hadm))
            else 0
        else 0 := by
  classical
  unfold rootJointHarmonicActionLowerRootStructureCross
  change
    (∑ α : PositiveRoot r,
      if hα : α ∈ S.val.val then
        ∑ β : PositiveRoot r,
          if hβ : β ∈ S.val.val then 0
          else if hadm : ∀ i,
              0 ≤ signedRootWeight lam (insert β (S.val.val.erase α)) i then
            ∑ γ : PositiveRoot r,
              if hγ : rootStructureConstant α γ β = 0 then 0
              else (rootSwapExteriorHodgeSign S α β *
                  rootStructureConstant α γ β) •
                (rootSwapLowerStructureEdge n lam S α β γ hα hβ hadm hγ).comp
                  (LinearMap.proj
                    (rootAdmissibleSwap lam S α β hα hβ hadm))
          else 0
      else 0) f = _
  rw [LinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro α _
  split_ifs with hα
  · rw [LinearMap.sum_apply]
    apply Finset.sum_congr rfl
    intro β _
    split_ifs with hβ hadm
    · rfl
    · rw [LinearMap.sum_apply]
      apply Finset.sum_congr rfl
      intro γ _
      split_ifs with hγ
      · rfl
      · rfl
    · rfl
  · rfl

theorem includedDescendingPositiveRootFischerLaplacian_apply_coe
    {r n k : ℕ} (lam : Fin (r + 1) → ℕ)
    (S : AdmissibleRootWedge lam k)
    (p : JointHarmonicWeightSpace n (rootWedgeWeight lam S)) :
    (((includedDescendingPositiveRootFischerLaplacian n lam S p).val :
      youngMultihomogeneousSubmodule n (rootWedgeWeight lam S)) :
        PolynomialSpace r n) =
      ∑ α : IncludedDescendingPositiveRoot lam S,
        polarization r n (positiveRootFirst α.val)
          (positiveRootSecond α.val)
          (polarization r n (positiveRootSecond α.val)
            (positiveRootFirst α.val) (p.val : PolynomialSpace r n)) := by
  classical
  unfold includedDescendingPositiveRootFischerLaplacian
    finiteFischerRootLaplacian
  rw [LinearMap.sum_apply]
  change
    (↑((∑ α : IncludedDescendingPositiveRoot lam S,
      includedDescendingPositiveRootOperatorStar n lam S α
        (includedDescendingPositiveRootOperator n lam S α p)).val) :
      PolynomialSpace r n) = _
  change
    ((youngMultihomogeneousSubmodule n (rootWedgeWeight lam S)).subtype
      ((jointHarmonicWeightSubmodule n (rootWedgeWeight lam S)).subtype
        (∑ α : IncludedDescendingPositiveRoot lam S,
          includedDescendingPositiveRootOperatorStar n lam S α
            (includedDescendingPositiveRootOperator n lam S α p)))) = _
  rw [map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro α _
  rfl

theorem includedNondescendingPositiveRootFischerLaplacian_apply_coe
    {r n k : ℕ} (lam : Fin (r + 1) → ℕ)
    (S : AdmissibleRootWedge lam k)
    (p : JointHarmonicWeightSpace n (rootWedgeWeight lam S)) :
    (((includedNondescendingPositiveRootFischerLaplacian n lam S p).val :
      youngMultihomogeneousSubmodule n (rootWedgeWeight lam S)) :
        PolynomialSpace r n) =
      ∑ α : IncludedNondescendingPositiveRoot lam S,
        polarization r n (positiveRootFirst α.val)
          (positiveRootSecond α.val)
          (polarization r n (positiveRootSecond α.val)
            (positiveRootFirst α.val) (p.val : PolynomialSpace r n)) := by
  classical
  unfold includedNondescendingPositiveRootFischerLaplacian
    finiteFischerRootLaplacian
  rw [LinearMap.sum_apply]
  change
    ((youngMultihomogeneousSubmodule n (rootWedgeWeight lam S)).subtype
      ((jointHarmonicWeightSubmodule n (rootWedgeWeight lam S)).subtype
        (∑ α : IncludedNondescendingPositiveRoot lam S,
          includedNondescendingPositiveRootOperatorStar n lam S α
            (includedNondescendingPositiveRootOperator n lam S α p)))) = _
  rw [map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro α _
  rfl

theorem excludedActivePositiveRootFischerLaplacian_apply_coe
    {r n k : ℕ} (lam : Fin (r + 1) → ℕ)
    (S : AdmissibleRootWedge lam k)
    (p : JointHarmonicWeightSpace n (rootWedgeWeight lam S)) :
    (((excludedActivePositiveRootFischerLaplacian n lam S p).val :
      youngMultihomogeneousSubmodule n (rootWedgeWeight lam S)) :
        PolynomialSpace r n) =
      ∑ α : ExcludedActivePositiveRoot lam S,
        polarization r n (positiveRootSecond α.val)
          (positiveRootFirst α.val)
          (polarization r n (positiveRootFirst α.val)
            (positiveRootSecond α.val) (p.val : PolynomialSpace r n)) := by
  classical
  unfold excludedActivePositiveRootFischerLaplacian
    finiteFischerRootLaplacian
  rw [LinearMap.sum_apply]
  change
    ((youngMultihomogeneousSubmodule n (rootWedgeWeight lam S)).subtype
      ((jointHarmonicWeightSubmodule n (rootWedgeWeight lam S)).subtype
        (∑ α : ExcludedActivePositiveRoot lam S,
          excludedActivePositiveRootOperatorStar n lam S α
            (excludedActivePositiveRootOperator n lam S α p)))) = _
  rw [map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro α _
  rfl

theorem rootJointHarmonicHodgeDiagonal_apply_coe
    {r n k : ℕ} (lam : Fin (r + 1) → ℕ)
    (f : RootJointHarmonicChain n lam k)
    (S : AdmissibleRootWedge lam k) :
    (((rootJointHarmonicHodgeDiagonal n lam k f S).val :
      youngMultihomogeneousSubmodule n (rootWedgeWeight lam S)) :
        PolynomialSpace r n) =
      (∑ α : IncludedDescendingPositiveRoot lam S,
        polarization r n (positiveRootFirst α.val)
          (positiveRootSecond α.val)
          (polarization r n (positiveRootSecond α.val)
            (positiveRootFirst α.val) ((f S).val : PolynomialSpace r n))) +
      (∑ α : IncludedNondescendingPositiveRoot lam S,
        polarization r n (positiveRootFirst α.val)
          (positiveRootSecond α.val)
          (polarization r n (positiveRootSecond α.val)
            (positiveRootFirst α.val) ((f S).val : PolynomialSpace r n))) +
      (∑ α : ExcludedActivePositiveRoot lam S,
        polarization r n (positiveRootSecond α.val)
          (positiveRootFirst α.val)
          (polarization r n (positiveRootFirst α.val)
            (positiveRootSecond α.val) ((f S).val : PolynomialSpace r n))) := by
  rw [rootJointHarmonicHodgeDiagonal_apply]
  change
    (((includedDescendingPositiveRootFischerLaplacian n lam S (f S)).val :
      youngMultihomogeneousSubmodule n (rootWedgeWeight lam S)) :
        PolynomialSpace r n) +
      (((includedNondescendingPositiveRootFischerLaplacian n lam S (f S)).val :
        youngMultihomogeneousSubmodule n (rootWedgeWeight lam S)) :
          PolynomialSpace r n) +
      (((excludedActivePositiveRootFischerLaplacian n lam S (f S)).val :
        youngMultihomogeneousSubmodule n (rootWedgeWeight lam S)) :
          PolynomialSpace r n) = _
  rw [includedDescendingPositiveRootFischerLaplacian_apply_coe,
    includedNondescendingPositiveRootFischerLaplacian_apply_coe,
    excludedActivePositiveRootFischerLaplacian_apply_coe]

end

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000

open scoped BigOperators
open MetricCodes.Spherical.HigherHarmonicYoung

theorem sum_rootSubtype_eq_indicator
    {ι M : Type*} [Fintype ι] [DecidableEq ι] [AddCommMonoid M]
    (P : ι → Prop) [DecidablePred P] (F : ι → M) :
    (∑ a : {a : ι // P a}, F a.val) =
      ∑ a : ι, if P a then F a else 0 := by
  classical
  calc
    (∑ a : {a : ι // P a}, F a.val) =
        ∑ a ∈ Finset.univ.filter P, F a :=
      (Finset.sum_subtype (Finset.univ.filter P) (by simp) F).symm
    _ = _ := Finset.sum_filter _ _

theorem rootPolynomialIncludedActionHodgeDiagonal_eq_subtype_sums
    {r n k : ℕ} (lam : Fin (r + 1) → ℕ)
    (S : AdmissibleRootWedge lam k)
    (p : JointHarmonicWeightSpace n (rootWedgeWeight lam S)) :
    (∑ α : PositiveRoot r,
      if α ∈ S.val.val then
        if 0 < rootWedgeWeight lam S (positiveRootFirst α) then
          polarization r n (positiveRootFirst α) (positiveRootSecond α)
            (polarization r n (positiveRootSecond α) (positiveRootFirst α)
              (p.val : PolynomialSpace r n))
        else 0
      else 0) =
      (∑ α : IncludedDescendingPositiveRoot lam S,
        polarization r n (positiveRootFirst α.val)
          (positiveRootSecond α.val)
          (polarization r n (positiveRootSecond α.val)
            (positiveRootFirst α.val) (p.val : PolynomialSpace r n))) +
      (∑ α : IncludedNondescendingPositiveRoot lam S,
        polarization r n (positiveRootFirst α.val)
          (positiveRootSecond α.val)
          (polarization r n (positiveRootSecond α.val)
            (positiveRootFirst α.val) (p.val : PolynomialSpace r n))) := by
  classical
  let F : PositiveRoot r → PolynomialSpace r n := fun α =>
    polarization r n (positiveRootFirst α) (positiveRootSecond α)
      (polarization r n (positiveRootSecond α) (positiveRootFirst α)
        (p.val : PolynomialSpace r n))
  let P : PositiveRoot r → Prop := fun α =>
    α ∈ S.val.val ∧
      rootWedgeWeight lam S (positiveRootSecond α) <
        rootWedgeWeight lam S (positiveRootFirst α)
  let Q : PositiveRoot r → Prop := fun α =>
    α ∈ S.val.val ∧
      0 < rootWedgeWeight lam S (positiveRootFirst α) ∧
        rootWedgeWeight lam S (positiveRootFirst α) ≤
          rootWedgeWeight lam S (positiveRootSecond α)
  change
    (∑ α : PositiveRoot r,
      if α ∈ S.val.val then
        if 0 < rootWedgeWeight lam S (positiveRootFirst α) then F α
        else 0
      else 0) =
      (∑ α : {α : PositiveRoot r // P α}, F α.val) +
        (∑ α : {α : PositiveRoot r // Q α}, F α.val)
  rw [sum_rootSubtype_eq_indicator P F,
    sum_rootSubtype_eq_indicator Q F, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro α _
  by_cases hmem : α ∈ S.val.val
  · by_cases hpos : 0 < rootWedgeWeight lam S (positiveRootFirst α)
    · by_cases hdesc :
        rootWedgeWeight lam S (positiveRootSecond α) <
          rootWedgeWeight lam S (positiveRootFirst α)
      · have hnon : ¬ rootWedgeWeight lam S (positiveRootFirst α) ≤
            rootWedgeWeight lam S (positiveRootSecond α) := by omega
        simp [P, Q, hmem, hpos, hdesc, hnon]
      · have hnon : rootWedgeWeight lam S (positiveRootFirst α) ≤
            rootWedgeWeight lam S (positiveRootSecond α) := by omega
        simp [P, Q, hmem, hpos, hdesc, hnon]
    · have hdesc : ¬ rootWedgeWeight lam S (positiveRootSecond α) <
          rootWedgeWeight lam S (positiveRootFirst α) := by omega
      simp [P, Q, hmem, hpos, hdesc]
  · simp [P, Q, hmem]

theorem rootPolynomialExcludedActionHodgeDiagonal_eq_subtype_sum
    {r n k : ℕ} (lam : Fin (r + 1) → ℕ)
    (S : AdmissibleRootWedge lam k)
    (p : JointHarmonicWeightSpace n (rootWedgeWeight lam S)) :
    (∑ α : PositiveRoot r,
      if α ∈ S.val.val then 0
      else if 0 < rootWedgeWeight lam S (positiveRootSecond α) then
        polarization r n (positiveRootSecond α) (positiveRootFirst α)
          (polarization r n (positiveRootFirst α) (positiveRootSecond α)
            (p.val : PolynomialSpace r n))
      else 0) =
      ∑ α : ExcludedActivePositiveRoot lam S,
        polarization r n (positiveRootSecond α.val)
          (positiveRootFirst α.val)
          (polarization r n (positiveRootFirst α.val)
            (positiveRootSecond α.val) (p.val : PolynomialSpace r n)) := by
  classical
  let F : PositiveRoot r → PolynomialSpace r n := fun α =>
    polarization r n (positiveRootSecond α) (positiveRootFirst α)
      (polarization r n (positiveRootFirst α) (positiveRootSecond α)
        (p.val : PolynomialSpace r n))
  let P : PositiveRoot r → Prop := fun α =>
    α ∉ S.val.val ∧
      0 < rootWedgeWeight lam S (positiveRootSecond α)
  change
    (∑ α : PositiveRoot r,
      if α ∈ S.val.val then 0
      else if 0 < rootWedgeWeight lam S (positiveRootSecond α) then F α
      else 0) =
      ∑ α : {α : PositiveRoot r // P α}, F α.val
  rw [sum_rootSubtype_eq_indicator P F]
  apply Finset.sum_congr rfl
  intro α _
  by_cases hmem : α ∈ S.val.val
  · simp [P, hmem]
  · by_cases hpos : 0 < rootWedgeWeight lam S (positiveRootSecond α)
    · simp [P, hmem, hpos]
    · simp [P, hmem, hpos]

end

noncomputable section

set_option autoImplicit false

open MetricCodes.Spherical.HigherHarmonicYoung

def rootJointHarmonicPolynomialInclusion {r : ℕ}
    (n : ℕ) (lam : Fin (r + 1) → ℕ) (k : ℕ) :
    RootJointHarmonicChain n lam k →ₗ[ℝ]
      RootPolynomialChain r n k where
  toFun f S :=
    if h : ∀ i, 0 ≤ signedRootWeight lam S.val i then
      ((f ⟨S, h⟩).val : PolynomialSpace r n)
    else 0
  map_add' f g := by
    funext S
    dsimp
    split_ifs <;> simp
  map_smul' c f := by
    funext S
    dsimp
    split_ifs <;> simp

@[simp] theorem rootJointHarmonicPolynomialInclusion_apply_admissible
    {r n k : ℕ} (lam : Fin (r + 1) → ℕ)
    (f : RootJointHarmonicChain n lam k)
    (S : AdmissibleRootWedge lam k) :
    rootJointHarmonicPolynomialInclusion n lam k f S.val =
      ((f S).val : PolynomialSpace r n) := by
  simp [rootJointHarmonicPolynomialInclusion, S.property]

theorem rootJointHarmonicPolynomialInclusion_injective
    {r n k : ℕ} (lam : Fin (r + 1) → ℕ) :
    Function.Injective (rootJointHarmonicPolynomialInclusion n lam k) := by
  intro f g hfg
  funext S
  apply Subtype.ext
  apply Subtype.ext
  have h := congrFun hfg S.val
  simpa only [rootJointHarmonicPolynomialInclusion_apply_admissible]
    using h

theorem positiveRootOperator_eq_zero_of_inadmissible_target
    {r n k : ℕ} (lam : Fin (r + 1) → ℕ)
    (T : RootWedge r k)
    (hT : ¬∀ i, 0 ≤ signedRootWeight lam T.val i)
    (α : PositiveRoot r) (hα : α ∉ T.val)
    (hadm : ∀ i, 0 ≤ signedRootWeight lam (insert α T.val) i)
    (p : JointHarmonicWeightSpace n
      (rootWedgeWeight lam
        ⟨rootWedgeInsert T α hα, hadm⟩)) :
    positiveRootOperator n α (p.val : PolynomialSpace r n) = 0 := by
  classical
  push Not at hT
  obtain ⟨i, hi⟩ := hT
  have hins := signedRootWeight_insert lam T.val α hα i
  have hsource := hadm i
  have hfirst : i = positiveRootFirst α := by
    by_contra hne
    have hcharge : rootCharge α i ≤ 0 := by
      unfold rootCharge
      rw [if_neg hne]
      split_ifs <;> omega
    omega
  subst i
  rw [rootCharge_first] at hins
  have hdegree :
      rootWedgeWeight lam
        ⟨rootWedgeInsert T α hα, hadm⟩
          (positiveRootFirst α) = 0 := by
    have hcast := rootWedgeWeight_cast lam
      (⟨rootWedgeInsert T α hα, hadm⟩ :
        AdmissibleRootWedge lam (k + 1))
      (positiveRootFirst α)
    change
      (rootWedgeWeight lam
        (⟨rootWedgeInsert T α hα, hadm⟩ :
          AdmissibleRootWedge lam (k + 1))
        (positiveRootFirst α) : ℤ) =
        signedRootWeight lam (insert α T.val)
          (positiveRootFirst α) at hcast
    omega
  exact youngMultihomogeneous_polarization_eq_zero_of_rowDegree_zero
    (rootWedgeWeight lam ⟨rootWedgeInsert T α hα, hadm⟩)
    p.val (positiveRootSecond α) (positiveRootFirst α) hdegree

private theorem weightedExteriorRootEdge_polynomial_metriccodes2_04385d3c {r n k : ℕ}
    (lam : Fin (r + 1) → ℕ)
    (T : AdmissibleRootWedge lam k)
    (α : PositiveRoot r) (hα : α ∉ T.val.val)
    (hadm : ∀ i, 0 ≤ signedRootWeight lam (insert α T.val.val) i)
    (p : JointHarmonicWeightSpace n
      (rootWedgeWeight lam (rootAdmissibleInsert lam T α hα hadm))) :
    (((weightedExteriorRootEdge n lam T α hα hadm p).val :
      youngMultihomogeneousSubmodule n (rootWedgeWeight lam T)) :
      PolynomialSpace r n) =
        positiveRootOperator n α (p.val : PolynomialSpace r n) := by
  change
    (((jointHarmonicWeightCast n
      (lowerRootWeight
        (rootWedgeWeight lam (rootAdmissibleInsert lam T α hα hadm)) α)
      (rootWedgeWeight lam T)
      (rootAdmissibleInsert_lowerRootWeight lam T α hα hadm)
      (weightedPositiveRootOperator n
        (rootWedgeWeight lam (rootAdmissibleInsert lam T α hα hadm)) α
        (rootAdmissibleInsert_first_pos lam T α hα hadm) p)).val :
      youngMultihomogeneousSubmodule n (rootWedgeWeight lam T)) :
      PolynomialSpace r n) = _
  rw [jointHarmonicWeightCast_coe]
  rfl

theorem rootJointHarmonicPolynomialInclusion_action_intertwines
    {r n k : ℕ} (lam : Fin (r + 1) → ℕ) :
    (rootJointHarmonicPolynomialInclusion n lam k).comp
        (weightedExteriorActionDifferential n lam k) =
      (rootActionBoundary r n k).comp
        (rootJointHarmonicPolynomialInclusion n lam (k + 1)) := by
  classical
  apply LinearMap.ext
  intro f
  funext T
  simp only [LinearMap.comp_apply]
  by_cases hT : ∀ i, 0 ≤ signedRootWeight lam T.val i
  · let U : AdmissibleRootWedge lam k := ⟨T, hT⟩
    change
      (if h : ∀ i, 0 ≤ signedRootWeight lam T.val i then
        (((weightedExteriorActionDifferential n lam k f
            (⟨T, h⟩ : AdmissibleRootWedge lam k)).val :
          youngMultihomogeneousSubmodule n
            (rootWedgeWeight lam (⟨T, h⟩ : AdmissibleRootWedge lam k))) :
          PolynomialSpace r n)
      else 0) = _
    rw [dif_pos hT]
    change
      (((weightedExteriorActionDifferential n lam k f U).val :
        youngMultihomogeneousSubmodule n (rootWedgeWeight lam U)) :
          PolynomialSpace r n) =
        rootActionBoundary r n k
          (rootJointHarmonicPolynomialInclusion n lam (k + 1) f) T
    rw [weightedExteriorActionDifferential_apply,
      rootActionBoundary_apply]
    simp only [Submodule.coe_sum]
    apply Finset.sum_congr rfl
    intro α _
    split_ifs with hα hadm
    · simp
    · simp only [Submodule.coe_smul,
        weightedExteriorRootEdge_polynomial_metriccodes2_04385d3c]
      change _ =
        realExteriorRootSign (insert α T.val) α •
          positiveRootOperator n α
            (if h : ∀ i, 0 ≤ signedRootWeight lam
              (insert α T.val) i then
              ((f ⟨rootWedgeInsert T α hα, h⟩).val :
                PolynomialSpace r n)
            else 0)
      rw [dif_pos hadm]
      rfl
    · change (0 : PolynomialSpace r n) =
        realExteriorRootSign (insert α T.val) α •
          positiveRootOperator n α
            (if h : ∀ i, 0 ≤ signedRootWeight lam
              (insert α T.val) i then
              ((f ⟨rootWedgeInsert T α hα, h⟩).val :
                PolynomialSpace r n)
            else 0)
      rw [dif_neg hadm, map_zero, smul_zero]
  · change
      (if h : ∀ i, 0 ≤ signedRootWeight lam T.val i then
        (((weightedExteriorActionDifferential n lam k f
            (⟨T, h⟩ : AdmissibleRootWedge lam k)).val :
          youngMultihomogeneousSubmodule n
            (rootWedgeWeight lam (⟨T, h⟩ : AdmissibleRootWedge lam k))) :
          PolynomialSpace r n)
      else 0) =
        rootActionBoundary r n k
          (rootJointHarmonicPolynomialInclusion n lam (k + 1) f) T
    rw [dif_neg hT]
    rw [rootActionBoundary_apply]
    apply Eq.symm
    apply Finset.sum_eq_zero
    intro α _
    split_ifs with hα
    · rfl
    · by_cases hadm : ∀ i, 0 ≤ signedRootWeight lam
          (insert α T.val) i
      · have hzero := positiveRootOperator_eq_zero_of_inadmissible_target
          lam T hT α hα hadm
          (f ⟨rootWedgeInsert T α hα, hadm⟩)
        simp [rootJointHarmonicPolynomialInclusion, hadm, hzero]
      · simp [rootJointHarmonicPolynomialInclusion, hadm]

theorem rootJointHarmonicPolynomialInclusion_bracket_intertwines
    {r n k : ℕ} (lam : Fin (r + 1) → ℕ) :
    (rootJointHarmonicPolynomialInclusion n lam k).comp
        (weightedRootBracketBoundary n lam k) =
      (rootBracketBoundary r n k).comp
        (rootJointHarmonicPolynomialInclusion n lam (k + 1)) := by
  classical
  apply LinearMap.ext
  intro f
  funext T
  simp only [LinearMap.comp_apply]
  let P : RootWedge r (k + 1) → Prop :=
    fun S => ∀ i, 0 ≤ signedRootWeight lam S.val i
  let F : RootWedge r (k + 1) → PolynomialSpace r n :=
    fun S =>
      if h : P S then
        rootBracketBoundaryCoefficient S T •
          ((f (⟨S, h⟩ : AdmissibleRootWedge lam (k + 1))).val :
            PolynomialSpace r n)
      else 0
  by_cases hT : ∀ i, 0 ≤ signedRootWeight lam T.val i
  · let U : AdmissibleRootWedge lam k := ⟨T, hT⟩
    change
      (if h : ∀ i, 0 ≤ signedRootWeight lam T.val i then
        (((weightedRootBracketBoundary n lam k f
            (⟨T, h⟩ : AdmissibleRootWedge lam k)).val :
          youngMultihomogeneousSubmodule n
            (rootWedgeWeight lam (⟨T, h⟩ :
              AdmissibleRootWedge lam k))) : PolynomialSpace r n)
      else 0) = _
    rw [dif_pos hT, weightedRootBracketBoundary_apply,
      rootBracketBoundary_apply]
    simp only [Submodule.coe_sum]
    have hleft :
        (∑ S : AdmissibleRootWedge lam (k + 1),
          (((if h : rootBracketBoundaryCoefficient S.val U.val = 0 then 0
              else rootBracketBoundaryCoefficient S.val U.val •
                weightedRootBracketEdge n lam S U h (f S)).val :
            youngMultihomogeneousSubmodule n (rootWedgeWeight lam U)) :
            PolynomialSpace r n)) =
          ∑ S : AdmissibleRootWedge lam (k + 1), F S.val := by
      apply Finset.sum_congr rfl
      intro S _
      by_cases hcoeff : rootBracketBoundaryCoefficient S.val U.val = 0
      · have hcoeff' : rootBracketBoundaryCoefficient S.val T = 0 := by
          simpa [U] using hcoeff
        simp [hcoeff, hcoeff', F, P, S.property]
      · simp [hcoeff, F, P, S.property,
          weightedRootBracketEdge_coe, U]
    rw [hleft]
    change
      (∑ S : {S : RootWedge r (k + 1) // P S}, F S.val) =
        ∑ S : RootWedge r (k + 1),
          rootBracketBoundaryCoefficient S T •
            (rootJointHarmonicPolynomialInclusion n lam (k + 1) f S)
    calc
      (∑ S : {S : RootWedge r (k + 1) // P S}, F S.val) =
          ∑ S ∈ Finset.univ.filter P, F S :=
        (Finset.sum_subtype (Finset.univ.filter P) (by simp) F).symm
      _ = ∑ S : RootWedge r (k + 1), F S := by
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro S _
        by_cases hS : P S
        · rw [if_pos hS]
        · rw [if_neg hS]
          simp [F, hS]
      _ = _ := by
        apply Finset.sum_congr rfl
        intro S _
        by_cases hS : P S
        · change
            (if h : P S then
              rootBracketBoundaryCoefficient S T •
                ((f (⟨S, h⟩ : AdmissibleRootWedge lam (k + 1))).val :
                  PolynomialSpace r n)
            else 0) =
              rootBracketBoundaryCoefficient S T •
                (if h : P S then
                  ((f (⟨S, h⟩ : AdmissibleRootWedge lam (k + 1))).val :
                    PolynomialSpace r n)
                else 0)
          simp only [dif_pos hS]
        · simp [F, rootJointHarmonicPolynomialInclusion, P, hS]
  · change
      (if h : ∀ i, 0 ≤ signedRootWeight lam T.val i then
        (((weightedRootBracketBoundary n lam k f
            (⟨T, h⟩ : AdmissibleRootWedge lam k)).val :
          youngMultihomogeneousSubmodule n
            (rootWedgeWeight lam (⟨T, h⟩ :
              AdmissibleRootWedge lam k))) : PolynomialSpace r n)
      else 0) = _
    rw [dif_neg hT, rootBracketBoundary_apply]
    apply Eq.symm
    apply Finset.sum_eq_zero
    intro S _
    by_cases hS : ∀ i, 0 ≤ signedRootWeight lam S.val i
    · have hcoeff : rootBracketBoundaryCoefficient S T = 0 := by
        by_contra hnonzero
        apply hT
        intro i
        rw [← signedRootWeight_eq_of_bracketBoundaryCoefficient_ne_zero
          lam S T hnonzero i]
        exact hS i
      simp [hcoeff]
    · simp [rootJointHarmonicPolynomialInclusion, hS]

theorem rootJointHarmonicPolynomialInclusion_chevalley_intertwines
    {r n k : ℕ} (lam : Fin (r + 1) → ℕ) :
    (rootJointHarmonicPolynomialInclusion n lam k).comp
        (weightedChevalleyEilenbergDifferential n lam k) =
      (rootChevalleyEilenbergBoundary r n k).comp
        (rootJointHarmonicPolynomialInclusion n lam (k + 1)) := by
  rw [weightedChevalleyEilenbergDifferential,
    rootChevalleyEilenbergBoundary,
    LinearMap.comp_add, LinearMap.add_comp,
    rootJointHarmonicPolynomialInclusion_action_intertwines,
    rootJointHarmonicPolynomialInclusion_bracket_intertwines]

end

noncomputable section

set_option autoImplicit false

open scoped BigOperators
open MetricCodes.Spherical.HigherHarmonicYoung

def positiveRootOrderCode {r : ℕ} (α : PositiveRoot r) :
    Fin ((r + 1) * (r + 1)) :=
  (finProdFinEquiv (m := r + 1) (n := r + 1)) α.val

theorem sum_offDiagonal_eq_sum_orderedPairs
    {ι κ M : Type*} [Fintype ι] [DecidableEq ι] [LinearOrder κ]
    [AddCommMonoid M] (key : ι → κ) (hkey : Function.Injective key)
    (F : ι → ι → M) :
    (∑ a : ι, ∑ b : ι, if a = b then 0 else F a b) =
      ∑ a : ι, ∑ b : ι,
        if key a < key b then F a b + F b a else 0 := by
  classical
  have hsplit : ∀ a b : ι,
      (if a = b then 0 else F a b) =
        (if key a < key b then F a b else 0) +
          (if key b < key a then F a b else 0) := by
    intro a b
    rcases lt_trichotomy (key a) (key b) with hab | hab | hab
    · have hne : a ≠ b := by
        intro hab'
        exact (lt_irrefl _ (hab' ▸ hab))
      simp [hab, hne, not_lt_of_gt hab]
    · have hab' : a = b := hkey hab
      subst b
      simp
    · have hne : a ≠ b := by
        intro hab'
        exact (lt_irrefl _ (hab' ▸ hab))
      simp [hab, hne, not_lt_of_gt hab]
  have hswap :
      (∑ a : ι, ∑ b : ι, if key b < key a then F a b else 0) =
        ∑ a : ι, ∑ b : ι, if key a < key b then F b a else 0 := by
    rw [Finset.sum_comm]
  calc
    (∑ a : ι, ∑ b : ι, if a = b then 0 else F a b) =
        ∑ a : ι, ∑ b : ι,
          ((if key a < key b then F a b else 0) +
            (if key b < key a then F a b else 0)) := by
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro b _
      exact hsplit a b
    _ = (∑ a : ι, ∑ b : ι, if key a < key b then F a b else 0) +
        (∑ a : ι, ∑ b : ι, if key b < key a then F a b else 0) := by
      simp_rw [Finset.sum_add_distrib]
    _ = (∑ a : ι, ∑ b : ι, if key a < key b then F a b else 0) +
        (∑ a : ι, ∑ b : ι, if key a < key b then F b a else 0) := by
      rw [hswap]
    _ = ∑ a : ι, ∑ b : ι,
        if key a < key b then F a b + F b a else 0 := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro a _
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro b _
      split_ifs <;> simp

end

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1600000

open scoped BigOperators
open MetricCodes.Spherical.HigherHarmonicYoung

variable {ι M : Type*} [LinearOrder ι]
variable [AddCommGroup M] [Module ℝ M]

theorem realExteriorRootSign_mul_self (S : Finset ι) (a : ι) :
    realExteriorRootSign S a * realExteriorRootSign S a = 1 := by
  unfold realExteriorRootSign exteriorRootSign
  push_cast
  rw [← pow_add, ← two_mul, pow_mul]
  norm_num

def actualExteriorRootContraction (M : Type*)
    [AddCommGroup M] [Module ℝ M] (a : ι) :
    Module.End ℝ (Finset ι → M) where
  toFun f S :=
    if a ∈ S then 0
    else realExteriorRootSign (insert a S) a • f (insert a S)
  map_add' f g := by
    funext S
    by_cases h : a ∈ S <;> simp [h, smul_add]
  map_smul' c f := by
    funext S
    by_cases h : a ∈ S <;> simp [h, smul_smul, mul_comm]

def actualExteriorRootCreation (M : Type*)
    [AddCommGroup M] [Module ℝ M] (a : ι) :
    Module.End ℝ (Finset ι → M) where
  toFun f S :=
    if a ∈ S then realExteriorRootSign S a • f (S.erase a)
    else 0
  map_add' f g := by
    funext S
    by_cases h : a ∈ S <;> simp [h, smul_add]
  map_smul' c f := by
    funext S
    by_cases h : a ∈ S <;> simp [h, smul_smul, mul_comm]

@[simp] theorem actualExteriorRootContraction_apply (a : ι)
    (f : Finset ι → M) (S : Finset ι) :
    actualExteriorRootContraction M a f S =
      if a ∈ S then 0
      else realExteriorRootSign (insert a S) a • f (insert a S) := rfl

@[simp] theorem actualExteriorRootCreation_apply (a : ι)
    (f : Finset ι → M) (S : Finset ι) :
    actualExteriorRootCreation M a f S =
      if a ∈ S then realExteriorRootSign S a • f (S.erase a)
      else 0 := rfl

theorem realExteriorRootSign_insert_insert_anticommute
    (S : Finset ι) (a b : ι)
    (ha : a ∉ S) (hb : b ∉ S) (hab : a ≠ b) :
    realExteriorRootSign (insert a S) a *
        realExteriorRootSign (insert b (insert a S)) b =
      -(realExteriorRootSign (insert b S) b *
        realExteriorRootSign (insert a (insert b S)) a) := by
  let U : Finset ι := insert b (insert a S)
  have hUa : a ∈ U := by simp [U]
  have hUb : b ∈ U := by simp [U]
  have heraseb : U.erase b = insert a S := by
    ext z
    simp only [U, Finset.mem_erase, Finset.mem_insert]
    aesop
  have herasea : U.erase a = insert b S := by
    ext z
    simp only [U, Finset.mem_erase, Finset.mem_insert]
    aesop
  have hanti := realExteriorRootSign_erase_anticommute
    U hUb hUa hab.symm
  rw [heraseb, herasea] at hanti
  have hUa' : realExteriorRootSign U a =
      realExteriorRootSign (insert a (insert b S)) a := by
    congr 1
    exact Finset.insert_comm b a S
  rw [hUa'] at hanti
  linarith

theorem realExteriorRootSign_insert_erase_anticommute
    (S : Finset ι) (a b : ι)
    (ha : a ∉ S) (hb : b ∈ S) (hab : a ≠ b) :
    realExteriorRootSign (insert a S) a *
        realExteriorRootSign (insert a S) b =
      -(realExteriorRootSign S b *
        realExteriorRootSign (insert a (S.erase b)) a) := by
  let U : Finset ι := insert a S
  have hUa : a ∈ U := by simp [U]
  have hUb : b ∈ U := by simp [U, hb]
  have herasea : U.erase a = S := by
    simpa [U] using ha
  have heraseb : U.erase b = insert a (S.erase b) := by
    ext z
    simp only [U, Finset.mem_erase, Finset.mem_insert]
    aesop
  have hanti := realExteriorRootSign_erase_anticommute
    U hUa hUb hab
  rw [herasea, heraseb] at hanti
  have hsquareS := realExteriorRootSign_mul_self S b
  have hsquareU := realExteriorRootSign_mul_self U b
  dsimp [U] at hanti hsquareU
  calc
    realExteriorRootSign (insert a S) a *
        realExteriorRootSign (insert a S) b =
        (realExteriorRootSign (insert a S) a *
          realExteriorRootSign S b) *
            (realExteriorRootSign S b *
              realExteriorRootSign (insert a S) b) := by
      calc
        _ = realExteriorRootSign (insert a S) a *
              (realExteriorRootSign S b * realExteriorRootSign S b) *
                realExteriorRootSign (insert a S) b := by
          rw [hsquareS]
          ring
        _ = _ := by ring
    _ = -(realExteriorRootSign (insert a S) b *
          realExteriorRootSign (insert a (S.erase b)) a) *
            (realExteriorRootSign S b *
              realExteriorRootSign (insert a S) b) := by
      rw [hanti]
    _ = -(realExteriorRootSign S b *
          realExteriorRootSign (insert a (S.erase b)) a) *
            (realExteriorRootSign (insert a S) b *
              realExteriorRootSign (insert a S) b) := by ring
    _ = -(realExteriorRootSign S b *
        realExteriorRootSign (insert a (S.erase b)) a) := by
      rw [hsquareU]
      ring

theorem actualExteriorRootContraction_anticommute (a b : ι) :
    actualExteriorRootContraction M a *
        actualExteriorRootContraction M b +
      actualExteriorRootContraction M b *
        actualExteriorRootContraction M a = 0 := by
  classical
  ext f S
  change
    actualExteriorRootContraction M a
        (actualExteriorRootContraction M b f) S +
      actualExteriorRootContraction M b
        (actualExteriorRootContraction M a f) S = 0
  by_cases hab : a = b
  · subst b
    by_cases ha : a ∈ S <;>
      simp [actualExteriorRootContraction_apply, ha]
  · have hba : b ≠ a := Ne.symm hab
    by_cases ha : a ∈ S
    · simp [actualExteriorRootContraction_apply, ha,
        Finset.mem_insert, hab, hba]
    · by_cases hb : b ∈ S
      · simp [actualExteriorRootContraction_apply, ha, hb,
          Finset.mem_insert, hab, hba]
      · have hsign :=
          realExteriorRootSign_insert_insert_anticommute
            S a b ha hb hab
        have hset : insert b (insert a S) = insert a (insert b S) :=
          Finset.insert_comm b a S
        simp only [actualExteriorRootContraction_apply,
          Finset.mem_insert, ha, hb, hab, hba,
          false_or, ↓reduceIte, smul_smul]
        rw [hset]
        rw [hset] at hsign
        rw [hsign, neg_smul]
        exact neg_add_cancel _

theorem actualExteriorRootContraction_creation_anticommute
    (a b : ι) :
    actualExteriorRootContraction M a *
        actualExteriorRootCreation M b +
      actualExteriorRootCreation M b *
        actualExteriorRootContraction M a =
      if a = b then 1 else 0 := by
  classical
  ext f S
  by_cases hab : a = b
  · subst b
    simp only [if_pos rfl, Module.End.one_apply]
    change
      actualExteriorRootContraction M a
          (actualExteriorRootCreation M a f) S +
        actualExteriorRootCreation M a
          (actualExteriorRootContraction M a f) S = f S
    by_cases ha : a ∈ S
    · simp [actualExteriorRootContraction_apply,
        actualExteriorRootCreation_apply, ha,
        Finset.insert_erase ha, smul_smul,
        realExteriorRootSign_mul_self, Module.End.one_apply]
    · simp [actualExteriorRootContraction_apply,
        actualExteriorRootCreation_apply, ha,
        Finset.erase_insert ha, smul_smul,
        realExteriorRootSign_mul_self, Module.End.one_apply]
  · have hba : b ≠ a := Ne.symm hab
    simp only [if_neg hab, LinearMap.zero_apply]
    change
      actualExteriorRootContraction M a
          (actualExteriorRootCreation M b f) S +
        actualExteriorRootCreation M b
          (actualExteriorRootContraction M a f) S = 0
    by_cases ha : a ∈ S
    · by_cases hb : b ∈ S <;>
        simp [actualExteriorRootContraction_apply,
          actualExteriorRootCreation_apply, ha, hb,
          Finset.mem_erase, hab, hba]
    · by_cases hb : b ∈ S
      · have hsign := realExteriorRootSign_insert_erase_anticommute
          S a b ha hb hab
        have herase : (insert a S).erase b = insert a (S.erase b) :=
          Finset.erase_insert_of_ne hab
        simp only [actualExteriorRootContraction_apply,
          actualExteriorRootCreation_apply, Finset.mem_insert,
          Finset.mem_erase, ha, hb, hab, hba,
          false_or, true_and, ↓reduceIte, smul_smul]
        rw [herase, hsign, neg_smul]
        simp only [and_false, ↓reduceIte, smul_smul]
        exact neg_add_cancel
          ((realExteriorRootSign S b *
            realExteriorRootSign (insert a (S.erase b)) a) •
              f (insert a (S.erase b)))
      · simp [actualExteriorRootContraction_apply,
          actualExteriorRootCreation_apply, ha, hb,
          Finset.mem_insert, hab, hba]

end

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000

open scoped BigOperators
open MetricCodes.Spherical.HigherHarmonicYoung

theorem rootAdmissibleErase_nonnegative_iff_first_pos
    {r k : ℕ} (lam : Fin (r + 1) → ℕ)
    (S : AdmissibleRootWedge lam (k + 1))
    (α : PositiveRoot r) (hα : α ∈ S.val.val) :
    (∀ i, 0 ≤ signedRootWeight lam (S.val.val.erase α) i) ↔
      0 < rootWedgeWeight lam S (positiveRootFirst α) := by
  constructor
  · intro h
    have hfirst := h (positiveRootFirst α)
    rw [signedRootWeight_erase lam S.val.val α hα,
      rootCharge_first] at hfirst
    have hcast := rootWedgeWeight_cast lam S (positiveRootFirst α)
    omega
  · intro hpos i
    rw [signedRootWeight_erase lam S.val.val α hα]
    by_cases hfirst : i = positiveRootFirst α
    · subst i
      rw [rootCharge_first]
      have hcast := rootWedgeWeight_cast lam S (positiveRootFirst α)
      omega
    · unfold rootCharge
      rw [if_neg hfirst]
      split_ifs <;> have hnonneg := S.property i <;> omega

theorem rootAdmissibleInsert_nonnegative_iff_second_pos
    {r k : ℕ} (lam : Fin (r + 1) → ℕ)
    (S : AdmissibleRootWedge lam k)
    (β : PositiveRoot r) (hβ : β ∉ S.val.val) :
    (∀ i, 0 ≤ signedRootWeight lam (insert β S.val.val) i) ↔
      0 < rootWedgeWeight lam S (positiveRootSecond β) := by
  constructor
  · intro h
    have hsecond := h (positiveRootSecond β)
    rw [signedRootWeight_insert lam S.val.val β hβ,
      rootCharge_second] at hsecond
    have hcast := rootWedgeWeight_cast lam S (positiveRootSecond β)
    omega
  · intro hpos i
    rw [signedRootWeight_insert lam S.val.val β hβ]
    by_cases hsecond : i = positiveRootSecond β
    · subst i
      rw [rootCharge_second]
      have hcast := rootWedgeWeight_cast lam S (positiveRootSecond β)
      omega
    · unfold rootCharge
      split_ifs with hfirst <;>
        have hnonneg := S.property i <;> omega

theorem rootSwapExteriorActionPathSigns_anticommute
    {r : ℕ} (S : Finset (PositiveRoot r))
    (α β : PositiveRoot r) (hα : α ∈ S) (hβ : β ∉ S) :
    realExteriorRootSign (insert β S) β *
        realExteriorRootSign (insert β S) α =
      -(realExteriorRootSign S α *
        realExteriorRootSign (insert β (S.erase α)) β) := by
  have hne : β ≠ α := by
    intro h
    subst β
    exact hβ hα
  classical
  convert realExteriorRootSign_insert_erase_anticommute S β α hβ hα hne using 1
  · congr 1
    · apply congrArg (fun U : Finset (PositiveRoot r) =>
        realExteriorRootSign U β)
      ext z
      simp
    · apply congrArg (fun U : Finset (PositiveRoot r) =>
        realExteriorRootSign U α)
      ext z
      simp
  · congr 1
    congr 1
    apply congrArg (fun U : Finset (PositiveRoot r) =>
      realExteriorRootSign U β)
    ext z
    simp

theorem rootSwap_twoActionPaths_eq_signed_commutator
    {r n : ℕ} (S : Finset (PositiveRoot r))
    (α β : PositiveRoot r) (hα : α ∈ S) (hβ : β ∉ S)
    (p : PolynomialSpace r n) :
    (realExteriorRootSign S α *
        realExteriorRootSign (insert β (S.erase α)) β) •
          positiveRootUpperOperator n α (positiveRootOperator n β p) +
      (realExteriorRootSign (insert β S) β *
        realExteriorRootSign (insert β S) α) •
          positiveRootOperator n β (positiveRootUpperOperator n α p) =
      (realExteriorRootSign S α *
        realExteriorRootSign (insert β (S.erase α)) β) •
          (((positiveRootUpperOperator n α).comp
            (positiveRootOperator n β) -
          (positiveRootOperator n β).comp
            (positiveRootUpperOperator n α)) p) := by
  rw [rootSwapExteriorActionPathSigns_anticommute S α β hα hβ]
  change
    (realExteriorRootSign S α *
        realExteriorRootSign (insert β (S.erase α)) β) •
          positiveRootUpperOperator n α (positiveRootOperator n β p) +
      (-(realExteriorRootSign S α *
        realExteriorRootSign (insert β (S.erase α)) β)) •
          positiveRootOperator n β (positiveRootUpperOperator n α p) =
      (realExteriorRootSign S α *
        realExteriorRootSign (insert β (S.erase α)) β) •
        (positiveRootUpperOperator n α (positiveRootOperator n β p) -
          positiveRootOperator n β (positiveRootUpperOperator n α p))
  rw [neg_smul, smul_sub, sub_eq_add_neg]

theorem rootSwap_twoActionPaths_eq_signed_structureRoots
    {r n : ℕ} (S : Finset (PositiveRoot r))
    (α β : PositiveRoot r) (hα : α ∈ S) (hβ : β ∉ S)
    (p : PolynomialSpace r n) :
    (realExteriorRootSign S α *
        realExteriorRootSign (insert β (S.erase α)) β) •
          positiveRootUpperOperator n α (positiveRootOperator n β p) +
      (realExteriorRootSign (insert β S) β *
        realExteriorRootSign (insert β S) α) •
          positiveRootOperator n β (positiveRootUpperOperator n α p) =
      (realExteriorRootSign S α *
        realExteriorRootSign (insert β (S.erase α)) β) •
        ((∑ γ : PositiveRoot r,
          rootStructureConstant β γ α • positiveRootUpperOperator n γ) p +
        (∑ γ : PositiveRoot r,
          rootStructureConstant α γ β • positiveRootOperator n γ) p) := by
  rw [rootSwap_twoActionPaths_eq_signed_commutator S α β hα hβ]
  rw [positiveRootUpper_lower_commutator_eq_cartan_add_bracket]
  have hne : α ≠ β := by
    intro h
    subst β
    exact hβ hα
  simp [hne]

theorem rootPolynomialActionCoboundaryDifferentialIncidence_diag
    {r n k : ℕ} (lam : Fin (r + 1) → ℕ)
    (f : RootJointHarmonicChain n lam (k + 1))
    (S : AdmissibleRootWedge lam (k + 1))
    (α : PositiveRoot r) :
    rootPolynomialActionCoboundaryDifferentialIncidence lam f S α α =
      if α ∈ S.val.val then
        if 0 < rootWedgeWeight lam S (positiveRootFirst α) then
          polarization r n (positiveRootFirst α) (positiveRootSecond α)
            (polarization r n (positiveRootSecond α) (positiveRootFirst α)
              ((f S).val : PolynomialSpace r n))
        else 0
      else 0 := by
  classical
  by_cases hα : α ∈ S.val.val
  · by_cases hpos : 0 < rootWedgeWeight lam S (positiveRootFirst α)
    · have herase : ∀ i,
          0 ≤ signedRootWeight lam (S.val.val.erase α) i :=
        (rootAdmissibleErase_nonnegative_iff_first_pos lam S α hα).2 hpos
      have hnot : α ∉ (rootAdmissibleErase lam S α hα herase).val.val := by
        simp
      have hins : ∀ i,
          0 ≤ signedRootWeight lam
            (insert α (rootAdmissibleErase lam S α hα herase).val.val) i := by
        simpa [Finset.insert_erase hα] using S.property
      have hround :
          rootAdmissibleInsert lam
            (rootAdmissibleErase lam S α hα herase) α hnot hins = S := by
        apply Subtype.ext
        apply Subtype.ext
        exact Finset.insert_erase hα
      have hsign :
          realExteriorRootSign S.val.val α *
              realExteriorRootSign
                (insert α
                  (rootAdmissibleErase lam S α hα herase).val.val) α = 1 := by
        simpa [Finset.insert_erase hα] using
          realExteriorRootSign_mul_self S.val.val α
      simp only [rootPolynomialActionCoboundaryDifferentialIncidence,
        dif_pos hα, dif_pos herase, dif_neg hnot, dif_pos hins,
        hsign, one_smul, if_pos hα, if_pos hpos]
      rw [hround]
    · have herase : ¬∀ i,
          0 ≤ signedRootWeight lam (S.val.val.erase α) i := by
        simpa [rootAdmissibleErase_nonnegative_iff_first_pos lam S α hα]
          using hpos
      simp [rootPolynomialActionCoboundaryDifferentialIncidence,
        hα, herase, hpos]
  · simp [rootPolynomialActionCoboundaryDifferentialIncidence, hα]

theorem rootPolynomialActionDifferentialCoboundaryIncidence_diag
    {r n k : ℕ} (lam : Fin (r + 1) → ℕ)
    (f : RootJointHarmonicChain n lam (k + 1))
    (S : AdmissibleRootWedge lam (k + 1))
    (α : PositiveRoot r) :
    rootPolynomialActionDifferentialCoboundaryIncidence lam f S α α =
      if α ∈ S.val.val then 0
      else if 0 < rootWedgeWeight lam S (positiveRootSecond α) then
        polarization r n (positiveRootSecond α) (positiveRootFirst α)
          (polarization r n (positiveRootFirst α) (positiveRootSecond α)
            ((f S).val : PolynomialSpace r n))
      else 0 := by
  classical
  by_cases hα : α ∈ S.val.val
  · simp [rootPolynomialActionDifferentialCoboundaryIncidence, hα]
  · by_cases hpos : 0 < rootWedgeWeight lam S (positiveRootSecond α)
    · have hins : ∀ i,
          0 ≤ signedRootWeight lam (insert α S.val.val) i :=
        (rootAdmissibleInsert_nonnegative_iff_second_pos lam S α hα).2 hpos
      have hmem : α ∈ (rootAdmissibleInsert lam S α hα hins).val.val := by
        simp
      have herase : ∀ i,
          0 ≤ signedRootWeight lam
            (((rootAdmissibleInsert lam S α hα hins).val.val).erase α) i := by
        simpa [Finset.erase_insert hα] using S.property
      have hround :
          rootAdmissibleErase lam
            (rootAdmissibleInsert lam S α hα hins) α hmem herase = S := by
        apply Subtype.ext
        apply Subtype.ext
        exact Finset.erase_insert hα
      have hsign :
          realExteriorRootSign (insert α S.val.val) α *
              realExteriorRootSign
                (rootAdmissibleInsert lam S α hα hins).val.val α = 1 := by
        exact realExteriorRootSign_mul_self (insert α S.val.val) α
      simp only [rootPolynomialActionDifferentialCoboundaryIncidence,
        dif_neg hα, dif_pos hins, dif_pos hmem, dif_pos herase,
        hsign, one_smul, if_neg hα, if_pos hpos]
      rw [hround]
    · have hins : ¬∀ i,
          0 ≤ signedRootWeight lam (insert α S.val.val) i := by
        simpa [rootAdmissibleInsert_nonnegative_iff_second_pos lam S α hα]
          using hpos
      simp [rootPolynomialActionDifferentialCoboundaryIncidence,
        hα, hins, hpos]

theorem rootPolynomialActionHodgeDiagonalIncidence_eq_positive_root_sums
    {r n k : ℕ} (lam : Fin (r + 1) → ℕ)
    (f : RootJointHarmonicChain n lam (k + 1))
    (S : AdmissibleRootWedge lam (k + 1)) :
    rootPolynomialActionHodgeDiagonalIncidence lam f S =
      (∑ α : PositiveRoot r,
        if α ∈ S.val.val then
          if 0 < rootWedgeWeight lam S (positiveRootFirst α) then
            polarization r n (positiveRootFirst α) (positiveRootSecond α)
              (polarization r n (positiveRootSecond α) (positiveRootFirst α)
                ((f S).val : PolynomialSpace r n))
          else 0
        else 0) +
      (∑ α : PositiveRoot r,
        if α ∈ S.val.val then 0
        else if 0 < rootWedgeWeight lam S (positiveRootSecond α) then
          polarization r n (positiveRootSecond α) (positiveRootFirst α)
            (polarization r n (positiveRootFirst α) (positiveRootSecond α)
              ((f S).val : PolynomialSpace r n))
        else 0) := by
  classical
  unfold rootPolynomialActionHodgeDiagonalIncidence
  simp_rw [rootPolynomialActionCoboundaryDifferentialIncidence_diag,
    rootPolynomialActionDifferentialCoboundaryIncidence_diag]
  rw [Finset.sum_add_distrib]

theorem rootPolynomialActionHodgeDiagonalIncidence_eq_hodgeDiagonal_apply_coe
    {r n k : ℕ} (lam : Fin (r + 1) → ℕ)
    (f : RootJointHarmonicChain n lam (k + 1))
    (S : AdmissibleRootWedge lam (k + 1)) :
    rootPolynomialActionHodgeDiagonalIncidence lam f S =
      (((rootJointHarmonicHodgeDiagonal n lam (k + 1) f S).val :
        youngMultihomogeneousSubmodule n (rootWedgeWeight lam S)) :
        PolynomialSpace r n) := by
  rw [rootPolynomialActionHodgeDiagonalIncidence_eq_positive_root_sums,
    rootPolynomialIncludedActionHodgeDiagonal_eq_subtype_sums lam S (f S),
    rootPolynomialExcludedActionHodgeDiagonal_eq_subtype_sum lam S (f S),
    rootJointHarmonicHodgeDiagonal_apply_coe]

theorem weightedExteriorActionHodge_apply_coe_eq_hodgeDiagonal_add_offDiagonal
    {r n k : ℕ} (lam : Fin (r + 1) → ℕ)
    (f : RootJointHarmonicChain n lam (k + 1))
    (S : AdmissibleRootWedge lam (k + 1)) :
    (((((weightedExteriorActionCoboundary n lam k).comp
          (weightedExteriorActionDifferential n lam k) +
        (weightedExteriorActionDifferential n lam (k + 1)).comp
          (weightedExteriorActionCoboundary n lam (k + 1))) f S).val :
      youngMultihomogeneousSubmodule n (rootWedgeWeight lam S)) :
      PolynomialSpace r n) =
      (((rootJointHarmonicHodgeDiagonal n lam (k + 1) f S).val :
        youngMultihomogeneousSubmodule n (rootWedgeWeight lam S)) :
        PolynomialSpace r n) +
      rootPolynomialActionHodgeOffDiagonalIncidence lam f S := by
  rw [weightedExteriorActionHodge_apply_coe_eq_diagonal_add_offDiagonal,
    rootPolynomialActionHodgeDiagonalIncidence_eq_hodgeDiagonal_apply_coe]

end

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000

open MetricCodes.Spherical.HigherHarmonicYoung

theorem rootAdmissibleSwap_first_eq_and_source_first_zero_of_inadmissible_erase
    {r k : ℕ} (lam : Fin (r + 1) → ℕ)
    (S : AdmissibleRootWedge lam (k + 1))
    (α β : PositiveRoot r)
    (hα : α ∈ S.val.val) (hβ : β ∉ S.val.val)
    (hadm : ∀ i,
      0 ≤ signedRootWeight lam (insert β (S.val.val.erase α)) i)
    (hbad : ¬∀ i, 0 ≤ signedRootWeight lam (S.val.val.erase α) i) :
    positiveRootFirst α = positiveRootFirst β ∧
      rootWedgeWeight lam
        (rootAdmissibleSwap lam S α β hα hβ hadm)
        (positiveRootFirst β) = 0 := by
  have hnotpos : ¬0 < rootWedgeWeight lam S (positiveRootFirst α) := by
    intro hpos
    exact hbad
      ((rootAdmissibleErase_nonnegative_iff_first_pos lam S α hα).2 hpos)
  have hsource : rootWedgeWeight lam S (positiveRootFirst α) = 0 := by
    omega
  have hcastS := rootWedgeWeight_cast lam S (positiveRootFirst α)
  have hcastU := rootWedgeWeight_cast lam
    (rootAdmissibleSwap lam S α β hα hβ hadm)
    (positiveRootFirst α)
  have hswap := signedRootWeight_admissibleSwap
    lam S α β hα hβ hadm (positiveRootFirst α)
  rw [rootCharge_first] at hswap
  have hfirst : positiveRootFirst α = positiveRootFirst β := by
    by_contra hne
    have hcharge : rootCharge β (positiveRootFirst α) ≤ 0 := by
      unfold rootCharge
      rw [if_neg hne]
      split_ifs <;> omega
    omega
  refine ⟨hfirst, ?_⟩
  have hcharge : rootCharge β (positiveRootFirst α) = 1 := by
    rw [hfirst, rootCharge_first]
  have hzero : rootWedgeWeight lam
      (rootAdmissibleSwap lam S α β hα hβ hadm)
      (positiveRootFirst α) = 0 := by
    omega
  simpa [hfirst] using hzero

theorem rootAdmissibleSwap_upper_lower_eq_zero_of_inadmissible_erase
    {r n k : ℕ} (lam : Fin (r + 1) → ℕ)
    (S : AdmissibleRootWedge lam (k + 1))
    (α β : PositiveRoot r)
    (hα : α ∈ S.val.val) (hβ : β ∉ S.val.val)
    (hadm : ∀ i,
      0 ≤ signedRootWeight lam (insert β (S.val.val.erase α)) i)
    (hbad : ¬∀ i, 0 ≤ signedRootWeight lam (S.val.val.erase α) i)
    (p : JointHarmonicWeightSpace n
      (rootWedgeWeight lam
        (rootAdmissibleSwap lam S α β hα hβ hadm))) :
    positiveRootUpperOperator n α
      (positiveRootOperator n β (p.val : PolynomialSpace r n)) = 0 := by
  obtain ⟨_, hzero⟩ :=
    rootAdmissibleSwap_first_eq_and_source_first_zero_of_inadmissible_erase
      lam S α β hα hβ hadm hbad
  have hpolarization :=
    youngMultihomogeneous_polarization_eq_zero_of_rowDegree_zero
      (rootWedgeWeight lam
        (rootAdmissibleSwap lam S α β hα hβ hadm))
      p.val (positiveRootSecond β) (positiveRootFirst β) hzero
  change positiveRootUpperOperator n α
    (polarization r n (positiveRootSecond β)
      (positiveRootFirst β) (p.val : PolynomialSpace r n)) = 0
  rw [hpolarization, map_zero]

theorem rootAdmissibleSwap_second_eq_and_source_second_zero_of_inadmissible_insert
    {r k : ℕ} (lam : Fin (r + 1) → ℕ)
    (S : AdmissibleRootWedge lam (k + 1))
    (α β : PositiveRoot r)
    (hα : α ∈ S.val.val) (hβ : β ∉ S.val.val)
    (hadm : ∀ i,
      0 ≤ signedRootWeight lam (insert β (S.val.val.erase α)) i)
    (hbad : ¬∀ i, 0 ≤ signedRootWeight lam (insert β S.val.val) i) :
    positiveRootSecond α = positiveRootSecond β ∧
      rootWedgeWeight lam
        (rootAdmissibleSwap lam S α β hα hβ hadm)
        (positiveRootSecond α) = 0 := by
  have hnotpos : ¬0 < rootWedgeWeight lam S (positiveRootSecond β) := by
    intro hpos
    exact hbad
      ((rootAdmissibleInsert_nonnegative_iff_second_pos lam S β hβ).2 hpos)
  have hsource : rootWedgeWeight lam S (positiveRootSecond β) = 0 := by
    omega
  have hcastS := rootWedgeWeight_cast lam S (positiveRootSecond β)
  have hcastU := rootWedgeWeight_cast lam
    (rootAdmissibleSwap lam S α β hα hβ hadm)
    (positiveRootSecond β)
  have hswap := signedRootWeight_admissibleSwap
    lam S α β hα hβ hadm (positiveRootSecond β)
  rw [rootCharge_second] at hswap
  have hsecond : positiveRootSecond α = positiveRootSecond β := by
    by_contra hne
    have hcharge : 0 ≤ rootCharge α (positiveRootSecond β) := by
      unfold rootCharge
      split_ifs with hfirst hsecond
      · omega
      · exact False.elim (hne hsecond.symm)
      · omega
    omega
  refine ⟨hsecond, ?_⟩
  have hcharge : rootCharge α (positiveRootSecond β) = -1 := by
    rw [← hsecond, rootCharge_second]
  rw [hsecond]
  omega

theorem rootAdmissibleSwap_lower_upper_eq_zero_of_inadmissible_insert
    {r n k : ℕ} (lam : Fin (r + 1) → ℕ)
    (S : AdmissibleRootWedge lam (k + 1))
    (α β : PositiveRoot r)
    (hα : α ∈ S.val.val) (hβ : β ∉ S.val.val)
    (hadm : ∀ i,
      0 ≤ signedRootWeight lam (insert β (S.val.val.erase α)) i)
    (hbad : ¬∀ i, 0 ≤ signedRootWeight lam (insert β S.val.val) i)
    (p : JointHarmonicWeightSpace n
      (rootWedgeWeight lam
        (rootAdmissibleSwap lam S α β hα hβ hadm))) :
    positiveRootOperator n β
      (positiveRootUpperOperator n α (p.val : PolynomialSpace r n)) = 0 := by
  obtain ⟨_, hzero⟩ :=
    rootAdmissibleSwap_second_eq_and_source_second_zero_of_inadmissible_insert
      lam S α β hα hβ hadm hbad
  have hpolarization :=
    youngMultihomogeneous_polarization_eq_zero_of_rowDegree_zero
      (rootWedgeWeight lam
        (rootAdmissibleSwap lam S α β hα hβ hadm))
      p.val (positiveRootFirst α) (positiveRootSecond α) hzero
  change positiveRootOperator n β
    (polarization r n (positiveRootFirst α)
      (positiveRootSecond α) (p.val : PolynomialSpace r n)) = 0
  rw [hpolarization, map_zero]

end

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000

open scoped BigOperators
open MetricCodes.Spherical.HigherHarmonicYoung

theorem rootPolynomialActionCoboundaryDifferentialIncidence_swap
    {r n k : ℕ} (lam : Fin (r + 1) → ℕ)
    (f : RootJointHarmonicChain n lam (k + 1))
    (S : AdmissibleRootWedge lam (k + 1))
    (α β : PositiveRoot r) (hα : α ∈ S.val.val) (hβ : β ∉ S.val.val)
    (hadm : ∀ i, 0 ≤ signedRootWeight lam (insert β (S.val.val.erase α)) i) :
    rootPolynomialActionCoboundaryDifferentialIncidence lam f S α β =
      (realExteriorRootSign S.val.val α *
        realExteriorRootSign (insert β (S.val.val.erase α)) β) •
        positiveRootUpperOperator n α
          (positiveRootOperator n β
            (((f (rootAdmissibleSwap lam S α β hα hβ hadm)).val :
              youngMultihomogeneousSubmodule n
                (rootWedgeWeight lam
                  (rootAdmissibleSwap lam S α β hα hβ hadm))) :
              PolynomialSpace r n)) := by
  classical
  by_cases herase : ∀ i, 0 ≤ signedRootWeight lam (S.val.val.erase α) i
  · have hβ' : β ∉ (rootAdmissibleErase lam S α hα herase).val.val := by
      intro h
      exact hβ (Finset.mem_of_mem_erase h)
    have hins : ∀ i,
        0 ≤ signedRootWeight lam
          (insert β (rootAdmissibleErase lam S α hα herase).val.val) i := by
      simpa using hadm
    have hswap :
        rootAdmissibleInsert lam
          (rootAdmissibleErase lam S α hα herase) β hβ' hins =
        rootAdmissibleSwap lam S α β hα hβ hadm := by
      apply Subtype.ext
      apply Subtype.ext
      rfl
    unfold rootPolynomialActionCoboundaryDifferentialIncidence
    rw [dif_pos hα, dif_pos herase, dif_neg hβ', dif_pos hins, hswap]
    rfl
  · have hzero :=
      rootAdmissibleSwap_upper_lower_eq_zero_of_inadmissible_erase
        lam S α β hα hβ hadm herase
        (f (rootAdmissibleSwap lam S α β hα hβ hadm))
    unfold rootPolynomialActionCoboundaryDifferentialIncidence
    rw [dif_pos hα, dif_neg herase, hzero, smul_zero]

theorem rootPolynomialActionDifferentialCoboundaryIncidence_swap
    {r n k : ℕ} (lam : Fin (r + 1) → ℕ)
    (f : RootJointHarmonicChain n lam (k + 1))
    (S : AdmissibleRootWedge lam (k + 1))
    (α β : PositiveRoot r) (hα : α ∈ S.val.val) (hβ : β ∉ S.val.val)
    (hadm : ∀ i, 0 ≤ signedRootWeight lam (insert β (S.val.val.erase α)) i) :
    rootPolynomialActionDifferentialCoboundaryIncidence lam f S β α =
      (realExteriorRootSign (insert β S.val.val) β *
        realExteriorRootSign (insert β S.val.val) α) •
        positiveRootOperator n β
          (positiveRootUpperOperator n α
            (((f (rootAdmissibleSwap lam S α β hα hβ hadm)).val :
              youngMultihomogeneousSubmodule n
                (rootWedgeWeight lam
                  (rootAdmissibleSwap lam S α β hα hβ hadm))) :
              PolynomialSpace r n)) := by
  classical
  have hne : β ≠ α := by
    intro heq
    subst β
    exact hβ hα
  by_cases hins : ∀ i, 0 ≤ signedRootWeight lam (insert β S.val.val) i
  · have hα' : α ∈ (rootAdmissibleInsert lam S β hβ hins).val.val := by
      simp [hα]
    have hset :
        (insert β S.val.val).erase α = insert β (S.val.val.erase α) := by
      ext γ
      simp only [Finset.mem_erase, Finset.mem_insert]
      aesop
    have herase : ∀ i,
        0 ≤ signedRootWeight lam
          (((rootAdmissibleInsert lam S β hβ hins).val.val).erase α) i := by
      simpa [hset] using hadm
    have hswap :
        rootAdmissibleErase lam
          (rootAdmissibleInsert lam S β hβ hins) α hα' herase =
        rootAdmissibleSwap lam S α β hα hβ hadm := by
      apply Subtype.ext
      apply Subtype.ext
      exact hset
    unfold rootPolynomialActionDifferentialCoboundaryIncidence
    rw [dif_neg hβ, dif_pos hins, dif_pos hα', dif_pos herase, hswap]
    rfl
  · have hzero :=
      rootAdmissibleSwap_lower_upper_eq_zero_of_inadmissible_insert
        lam S α β hα hβ hadm hins
        (f (rootAdmissibleSwap lam S α β hα hβ hadm))
    unfold rootPolynomialActionDifferentialCoboundaryIncidence
    rw [dif_neg hβ, dif_neg hins, hzero, smul_zero]

theorem rootPolynomialActionIncidence_pair_eq_structureRoots
    {r n k : ℕ} (lam : Fin (r + 1) → ℕ)
    (f : RootJointHarmonicChain n lam (k + 1))
    (S : AdmissibleRootWedge lam (k + 1))
    (α β : PositiveRoot r) (hα : α ∈ S.val.val) (hβ : β ∉ S.val.val)
    (hadm : ∀ i, 0 ≤ signedRootWeight lam (insert β (S.val.val.erase α)) i) :
    rootPolynomialActionCoboundaryDifferentialIncidence lam f S α β +
        rootPolynomialActionDifferentialCoboundaryIncidence lam f S β α =
      (∑ γ : PositiveRoot r,
        if hγ : rootStructureConstant β γ α = 0 then 0
        else (rootSwapExteriorHodgeSign S α β *
            rootStructureConstant β γ α) •
          polarization r n (positiveRootFirst γ) (positiveRootSecond γ)
            (((f (rootAdmissibleSwap lam S α β hα hβ hadm)).val :
              youngMultihomogeneousSubmodule n
                (rootWedgeWeight lam
                  (rootAdmissibleSwap lam S α β hα hβ hadm))) :
              PolynomialSpace r n)) +
      (∑ γ : PositiveRoot r,
        if hγ : rootStructureConstant α γ β = 0 then 0
        else (rootSwapExteriorHodgeSign S α β *
            rootStructureConstant α γ β) •
          polarization r n (positiveRootSecond γ) (positiveRootFirst γ)
            (((f (rootAdmissibleSwap lam S α β hα hβ hadm)).val :
              youngMultihomogeneousSubmodule n
                (rootWedgeWeight lam
                  (rootAdmissibleSwap lam S α β hα hβ hadm))) :
              PolynomialSpace r n)) := by
  classical
  rw [rootPolynomialActionCoboundaryDifferentialIncidence_swap
      lam f S α β hα hβ hadm,
    rootPolynomialActionDifferentialCoboundaryIncidence_swap
      lam f S α β hα hβ hadm,
    rootSwap_twoActionPaths_eq_signed_structureRoots S.val.val α β hα hβ]
  simp only [LinearMap.sum_apply, Finset.sum_apply,
    LinearMap.smul_apply, Pi.smul_apply, smul_add, Finset.smul_sum]
  congr 1
  · apply Finset.sum_congr rfl
    intro γ _
    by_cases hγ : rootStructureConstant β γ α = 0
    · simp [hγ]
    · rw [dif_neg hγ, smul_smul]
      change
        (realExteriorRootSign S.val.val α *
          realExteriorRootSign (insert β (S.val.val.erase α)) β *
          rootStructureConstant β γ α) •
            positiveRootUpperOperator n γ _ = _
      rfl
  · apply Finset.sum_congr rfl
    intro γ _
    by_cases hγ : rootStructureConstant α γ β = 0
    · simp [hγ]
    · rw [dif_neg hγ, smul_smul]
      change
        (realExteriorRootSign S.val.val α *
          realExteriorRootSign (insert β (S.val.val.erase α)) β *
          rootStructureConstant α γ β) •
            positiveRootOperator n γ _ = _
      rfl

end

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 500000

open scoped BigOperators
open MetricCodes.Spherical.HigherHarmonicYoung

theorem rootJointHarmonicActionUpperRootStructureCross_polynomial_apply
    {r n k : ℕ} (lam : Fin (r + 1) → ℕ)
    (f : RootJointHarmonicChain n lam k)
    (S : AdmissibleRootWedge lam k) :
    (((rootJointHarmonicActionUpperRootStructureCross n lam k f S).val :
      youngMultihomogeneousSubmodule n (rootWedgeWeight lam S)) :
      PolynomialSpace r n) =
      ∑ α : PositiveRoot r,
        if hα : α ∈ S.val.val then
          ∑ β : PositiveRoot r,
            if hβ : β ∈ S.val.val then 0
            else if hadm : ∀ i,
                0 ≤ signedRootWeight lam (insert β (S.val.val.erase α)) i then
              ∑ γ : PositiveRoot r,
                if hγ : rootStructureConstant β γ α = 0 then 0
                else (rootSwapExteriorHodgeSign S α β *
                    rootStructureConstant β γ α) •
                  polarization r n (positiveRootFirst γ) (positiveRootSecond γ)
                    ((f (rootAdmissibleSwap lam S α β hα hβ hadm)).val :
                      PolynomialSpace r n)
            else 0
        else 0 := by
  classical
  rw [rootJointHarmonicActionUpperRootStructureCross_apply]
  simp only [Submodule.coe_sum]
  apply Finset.sum_congr rfl
  intro α _
  split_ifs with hα
  · simp only [Submodule.coe_sum]
    apply Finset.sum_congr rfl
    intro β _
    split_ifs with hβ hadm
    · simp
    · simp only [Submodule.coe_sum]
      apply Finset.sum_congr rfl
      intro γ _
      split_ifs with hγ
      · simp
      · simp only [Submodule.coe_smul]
        rw [rootSwapUpperStructureEdge_coe]
    · simp
  · simp

theorem rootJointHarmonicActionLowerRootStructureCross_polynomial_apply
    {r n k : ℕ} (lam : Fin (r + 1) → ℕ)
    (f : RootJointHarmonicChain n lam k)
    (S : AdmissibleRootWedge lam k) :
    (((rootJointHarmonicActionLowerRootStructureCross n lam k f S).val :
      youngMultihomogeneousSubmodule n (rootWedgeWeight lam S)) :
      PolynomialSpace r n) =
      ∑ α : PositiveRoot r,
        if hα : α ∈ S.val.val then
          ∑ β : PositiveRoot r,
            if hβ : β ∈ S.val.val then 0
            else if hadm : ∀ i,
                0 ≤ signedRootWeight lam (insert β (S.val.val.erase α)) i then
              ∑ γ : PositiveRoot r,
                if hγ : rootStructureConstant α γ β = 0 then 0
                else (rootSwapExteriorHodgeSign S α β *
                    rootStructureConstant α γ β) •
                  polarization r n (positiveRootSecond γ) (positiveRootFirst γ)
                    ((f (rootAdmissibleSwap lam S α β hα hβ hadm)).val :
                      PolynomialSpace r n)
            else 0
        else 0 := by
  classical
  rw [rootJointHarmonicActionLowerRootStructureCross_apply]
  simp only [Submodule.coe_sum]
  apply Finset.sum_congr rfl
  intro α _
  split_ifs with hα
  · simp only [Submodule.coe_sum]
    apply Finset.sum_congr rfl
    intro β _
    split_ifs with hβ hadm
    · simp
    · simp only [Submodule.coe_sum]
      apply Finset.sum_congr rfl
      intro γ _
      split_ifs with hγ
      · simp
      · simp only [Submodule.coe_smul]
        rw [rootSwapLowerStructureEdge_coe]
    · simp
  · simp

end

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 500000

open scoped BigOperators
open MetricCodes.Spherical.HigherHarmonicYoung

theorem rootPolynomialActionHodgeOffDiagonalIncidence_eq_offDiagonal_apply_coe_aux
    {r n k : ℕ} (lam : Fin (r + 1) → ℕ)
    (f : RootJointHarmonicChain n lam (k + 1))
    (S : AdmissibleRootWedge lam (k + 1)) :
    rootPolynomialActionHodgeOffDiagonalIncidence lam f S =
      (((rootJointHarmonicActionHodgeOffDiagonal n lam (k + 1) f S).val :
        youngMultihomogeneousSubmodule n (rootWedgeWeight lam S)) :
        PolynomialSpace r n) := by
  classical
  change rootPolynomialActionHodgeOffDiagonalIncidence lam f S =
    (((rootJointHarmonicActionUpperRootStructureCross n lam (k + 1) f S).val :
      youngMultihomogeneousSubmodule n (rootWedgeWeight lam S)) :
      PolynomialSpace r n) +
    (((rootJointHarmonicActionLowerRootStructureCross n lam (k + 1) f S).val :
      youngMultihomogeneousSubmodule n (rootWedgeWeight lam S)) :
      PolynomialSpace r n)
  rw [rootJointHarmonicActionUpperRootStructureCross_polynomial_apply,
    rootJointHarmonicActionLowerRootStructureCross_polynomial_apply,
    ← Finset.sum_add_distrib]
  unfold rootPolynomialActionHodgeOffDiagonalIncidence
  apply Finset.sum_congr rfl
  intro α _
  by_cases hα : α ∈ S.val.val
  · simp only [dif_pos hα]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro β _
    by_cases heq : α = β
    · subst β
      simp [hα]
    · simp only [heq, ↓reduceIte]
      by_cases hβ : β ∈ S.val.val
      · simp only [dif_pos hβ, zero_add]
        simp [rootPolynomialActionCoboundaryDifferentialIncidence,
          rootPolynomialActionDifferentialCoboundaryIncidence,
          hα, hβ, Ne.symm heq]
      · simp only [dif_neg hβ]
        by_cases hadm : ∀ i,
            0 ≤ signedRootWeight lam (insert β (S.val.val.erase α)) i
        · simp only [dif_pos hadm]
          exact rootPolynomialActionIncidence_pair_eq_structureRoots
            lam f S α β hα hβ hadm
        · simp only [dif_neg hadm, add_zero]
          simp [rootPolynomialActionCoboundaryDifferentialIncidence,
            rootPolynomialActionDifferentialCoboundaryIncidence,
            hα, hβ, heq, hadm,
            Finset.erase_insert_of_ne (Ne.symm heq)]
  · simp only [dif_neg hα, zero_add]
    apply Finset.sum_eq_zero
    intro β _
    by_cases heq : α = β
    · simp [heq]
    · simp [rootPolynomialActionCoboundaryDifferentialIncidence,
        rootPolynomialActionDifferentialCoboundaryIncidence,
        hα, heq, Finset.mem_insert]

end

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 9000000
set_option synthInstance.maxHeartbeats 600000

open scoped BigOperators
open MetricCodes.Spherical.HigherHarmonicYoung

theorem rootPolynomialActionHodgeOffDiagonalIncidence_eq_offDiagonal_apply_coe
    {r n k : ℕ} (lam : Fin (r + 1) → ℕ)
    (f : RootJointHarmonicChain n lam (k + 1))
    (S : AdmissibleRootWedge lam (k + 1)) :
    rootPolynomialActionHodgeOffDiagonalIncidence lam f S =
      (((rootJointHarmonicActionHodgeOffDiagonal n lam (k + 1) f S).val :
        youngMultihomogeneousSubmodule n (rootWedgeWeight lam S)) :
        PolynomialSpace r n) :=
  rootPolynomialActionHodgeOffDiagonalIncidence_eq_offDiagonal_apply_coe_aux
    lam f S

end

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1200000

open scoped BigOperators
open MetricCodes.Spherical.HigherHarmonicYoung

def weightedRootBracketEdgeAdjoint {r k : ℕ}
    (n : ℕ) (lam : Fin (r + 1) → ℕ)
    (S : AdmissibleRootWedge lam (k + 1))
    (T : AdmissibleRootWedge lam k)
    (h : rootBracketBoundaryCoefficient S.val T.val ≠ 0) :
    JointHarmonicWeightSpace n (rootWedgeWeight lam T) →ₗ[ℝ]
      JointHarmonicWeightSpace n (rootWedgeWeight lam S) :=
  (jointHarmonicWeightCast n (rootWedgeWeight lam T)
    (rootWedgeWeight lam S)
    (rootWedgeWeight_eq_of_bracketBoundaryCoefficient_ne_zero
      lam S T h).symm).toLinearMap

@[simp] theorem weightedRootBracketEdgeAdjoint_coe {r n k : ℕ}
    (lam : Fin (r + 1) → ℕ)
    (S : AdmissibleRootWedge lam (k + 1))
    (T : AdmissibleRootWedge lam k)
    (h : rootBracketBoundaryCoefficient S.val T.val ≠ 0)
    (p : JointHarmonicWeightSpace n (rootWedgeWeight lam T)) :
    (((weightedRootBracketEdgeAdjoint n lam S T h p).val :
      youngMultihomogeneousSubmodule n (rootWedgeWeight lam S)) :
      PolynomialSpace r n) =
      (p.val : PolynomialSpace r n) :=
  jointHarmonicWeightCast_coe
    (rootWedgeWeight lam T) (rootWedgeWeight lam S)
    (rootWedgeWeight_eq_of_bracketBoundaryCoefficient_ne_zero
      lam S T h).symm p

theorem weightedRootBracketEdge_fischer_adjoint {r n k : ℕ}
    (lam : Fin (r + 1) → ℕ)
    (S : AdmissibleRootWedge lam (k + 1))
    (T : AdmissibleRootWedge lam k)
    (h : rootBracketBoundaryCoefficient S.val T.val ≠ 0)
    (p : JointHarmonicWeightSpace n (rootWedgeWeight lam S))
    (q : JointHarmonicWeightSpace n (rootWedgeWeight lam T)) :
    (jointHarmonicWeightFischerCore n (rootWedgeWeight lam T)).inner
        (weightedRootBracketEdge n lam S T h p) q =
      (jointHarmonicWeightFischerCore n (rootWedgeWeight lam S)).inner
        p (weightedRootBracketEdgeAdjoint n lam S T h q) := by
  rw [jointHarmonicWeightFischerCore_inner,
    jointHarmonicWeightFischerCore_inner,
    weightedRootBracketEdge_coe,
    weightedRootBracketEdgeAdjoint_coe]

def weightedRootBracketCoboundary {r : ℕ}
    (n : ℕ) (lam : Fin (r + 1) → ℕ) (k : ℕ) :
    RootJointHarmonicChain n lam k →ₗ[ℝ]
      RootJointHarmonicChain n lam (k + 1) := by
  classical
  refine
    { toFun := fun f S =>
        ∑ T : AdmissibleRootWedge lam k,
          if h : rootBracketBoundaryCoefficient S.val T.val = 0 then 0
          else rootBracketBoundaryCoefficient S.val T.val •
            weightedRootBracketEdgeAdjoint n lam S T h (f T)
      map_add' := ?_
      map_smul' := ?_ }
  · intro f g
    funext S
    simp only [Pi.add_apply]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro T _
    split_ifs with h
    · simp
    · simp [map_add, smul_add]
  · intro c f
    funext S
    simp only [Pi.smul_apply, RingHom.id_apply]
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro T _
    split_ifs with h
    · simp
    · simp [map_smul, smul_smul, mul_comm]

@[simp] theorem weightedRootBracketCoboundary_apply {r n k : ℕ}
    (lam : Fin (r + 1) → ℕ)
    (f : RootJointHarmonicChain n lam k)
    (S : AdmissibleRootWedge lam (k + 1)) :
    weightedRootBracketCoboundary n lam k f S =
      ∑ T : AdmissibleRootWedge lam k,
        if h : rootBracketBoundaryCoefficient S.val T.val = 0 then 0
        else rootBracketBoundaryCoefficient S.val T.val •
          weightedRootBracketEdgeAdjoint n lam S T h (f T) := by
  classical
  rfl

private theorem bracketFischerCore_inner_comm_metriccodes2_9c41043c
    {V : Type*} [AddCommGroup V] [Module ℝ V]
    (c : InnerProductSpace.Core ℝ V) (p q : V) :
    c.inner p q = c.inner q p := by
  simpa using c.conj_inner_symm q p

private theorem bracketFischerCore_zero_left_metriccodes2_9c41043c
    {V : Type*} [AddCommGroup V] [Module ℝ V]
    (c : InnerProductSpace.Core ℝ V) (p : V) :
    c.inner 0 p = 0 := by
  have h := c.add_left (0 : V) 0 p
  simp only [zero_add] at h
  linarith

private theorem bracketFischerCore_zero_right_metriccodes2_9c41043c
    {V : Type*} [AddCommGroup V] [Module ℝ V]
    (c : InnerProductSpace.Core ℝ V) (p : V) :
    c.inner p 0 = 0 := by
  rw [bracketFischerCore_inner_comm_metriccodes2_9c41043c, bracketFischerCore_zero_left_metriccodes2_9c41043c]

private theorem bracketFischerCore_sum_left_metriccodes2_9c41043c
    {ι V : Type*} [Fintype ι]
    [AddCommGroup V] [Module ℝ V]
    (c : InnerProductSpace.Core ℝ V)
    (p : ι → V) (q : V) :
    c.inner (∑ i, p i) q = ∑ i, c.inner (p i) q := by
  classical
  have h (s : Finset ι) :
      c.inner (∑ i ∈ s, p i) q = ∑ i ∈ s, c.inner (p i) q := by
    induction s using Finset.induction_on with
    | empty => simp [bracketFischerCore_zero_left_metriccodes2_9c41043c]
    | @insert i s hi ih =>
      simp only [Finset.sum_insert hi, c.add_left, ih]
  simpa using h Finset.univ

private theorem bracketFischerCore_sum_right_metriccodes2_9c41043c
    {ι V : Type*} [Fintype ι]
    [AddCommGroup V] [Module ℝ V]
    (c : InnerProductSpace.Core ℝ V)
    (p : V) (q : ι → V) :
    c.inner p (∑ i, q i) = ∑ i, c.inner p (q i) := by
  rw [bracketFischerCore_inner_comm_metriccodes2_9c41043c,
    bracketFischerCore_sum_left_metriccodes2_9c41043c]
  apply Finset.sum_congr rfl
  intro i _
  exact bracketFischerCore_inner_comm_metriccodes2_9c41043c c (q i) p

private theorem bracketFischerCore_smul_left_metriccodes2_9c41043c
    {V : Type*} [AddCommGroup V] [Module ℝ V]
    (c : InnerProductSpace.Core ℝ V)
    (a : ℝ) (p q : V) :
    c.inner (a • p) q = a * c.inner p q := by
  simpa using c.smul_left p q a

private theorem bracketFischerCore_smul_right_metriccodes2_9c41043c
    {V : Type*} [AddCommGroup V] [Module ℝ V]
    (c : InnerProductSpace.Core ℝ V)
    (a : ℝ) (p q : V) :
    c.inner p (a • q) = a * c.inner p q := by
  rw [bracketFischerCore_inner_comm_metriccodes2_9c41043c,
    bracketFischerCore_smul_left_metriccodes2_9c41043c,
    bracketFischerCore_inner_comm_metriccodes2_9c41043c c q p]

theorem weightedRootBracketBoundary_fischer_adjoint
    {r n k : ℕ} (lam : Fin (r + 1) → ℕ)
    (p : RootJointHarmonicChain n lam (k + 1))
    (q : RootJointHarmonicChain n lam k) :
    (rootJointHarmonicChainFischerCore n lam k).inner
        (weightedRootBracketBoundary n lam k p) q =
      (rootJointHarmonicChainFischerCore n lam (k + 1)).inner
        p (weightedRootBracketCoboundary n lam k q) := by
  classical
  rw [rootJointHarmonicChainFischerCore_inner,
    rootJointHarmonicChainFischerCore_inner]
  simp_rw [weightedRootBracketBoundary_apply,
    weightedRootBracketCoboundary_apply]
  calc
    _ = ∑ T : AdmissibleRootWedge lam k,
        ∑ S : AdmissibleRootWedge lam (k + 1),
          (jointHarmonicWeightFischerCore n (rootWedgeWeight lam T)).inner
            (if h : rootBracketBoundaryCoefficient S.val T.val = 0 then 0
             else rootBracketBoundaryCoefficient S.val T.val •
               weightedRootBracketEdge n lam S T h (p S)) (q T) := by
          apply Finset.sum_congr rfl
          intro T _
          exact bracketFischerCore_sum_left_metriccodes2_9c41043c
            (jointHarmonicWeightFischerCore n (rootWedgeWeight lam T))
            (fun S : AdmissibleRootWedge lam (k + 1) =>
              if h : rootBracketBoundaryCoefficient S.val T.val = 0 then 0
              else rootBracketBoundaryCoefficient S.val T.val •
                weightedRootBracketEdge n lam S T h (p S)) (q T)
    _ = ∑ S : AdmissibleRootWedge lam (k + 1),
        ∑ T : AdmissibleRootWedge lam k,
          (jointHarmonicWeightFischerCore n (rootWedgeWeight lam T)).inner
            (if h : rootBracketBoundaryCoefficient S.val T.val = 0 then 0
             else rootBracketBoundaryCoefficient S.val T.val •
               weightedRootBracketEdge n lam S T h (p S)) (q T) := by
          rw [Finset.sum_comm]
    _ = ∑ S : AdmissibleRootWedge lam (k + 1),
        ∑ T : AdmissibleRootWedge lam k,
          (jointHarmonicWeightFischerCore n (rootWedgeWeight lam S)).inner
            (p S)
            (if h : rootBracketBoundaryCoefficient S.val T.val = 0 then 0
             else rootBracketBoundaryCoefficient S.val T.val •
               weightedRootBracketEdgeAdjoint n lam S T h (q T)) := by
          apply Finset.sum_congr rfl
          intro S _
          apply Finset.sum_congr rfl
          intro T _
          split_ifs with h
          · exact
              (bracketFischerCore_zero_left_metriccodes2_9c41043c
                (jointHarmonicWeightFischerCore n
                  (rootWedgeWeight lam T)) (q T)).trans
                (bracketFischerCore_zero_right_metriccodes2_9c41043c
                  (jointHarmonicWeightFischerCore n
                    (rootWedgeWeight lam S)) (p S)).symm
          · calc
              _ = rootBracketBoundaryCoefficient S.val T.val *
                    (jointHarmonicWeightFischerCore n
                      (rootWedgeWeight lam T)).inner
                        (weightedRootBracketEdge n lam S T h (p S))
                        (q T) :=
                  bracketFischerCore_smul_left_metriccodes2_9c41043c
                    (jointHarmonicWeightFischerCore n
                      (rootWedgeWeight lam T))
                    (rootBracketBoundaryCoefficient S.val T.val)
                    (weightedRootBracketEdge n lam S T h (p S)) (q T)
              _ = rootBracketBoundaryCoefficient S.val T.val *
                    (jointHarmonicWeightFischerCore n
                      (rootWedgeWeight lam S)).inner
                        (p S)
                        (weightedRootBracketEdgeAdjoint n lam S T h
                          (q T)) :=
                  congrArg
                    (fun x : ℝ =>
                      rootBracketBoundaryCoefficient S.val T.val * x)
                    (weightedRootBracketEdge_fischer_adjoint
                      lam S T h (p S) (q T))
              _ = _ :=
                  (bracketFischerCore_smul_right_metriccodes2_9c41043c
                    (jointHarmonicWeightFischerCore n
                      (rootWedgeWeight lam S))
                    (rootBracketBoundaryCoefficient S.val T.val)
                    (p S)
                    (weightedRootBracketEdgeAdjoint n lam S T h
                      (q T))).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro S _
      exact (bracketFischerCore_sum_right_metriccodes2_9c41043c
        (jointHarmonicWeightFischerCore n (rootWedgeWeight lam S))
        (p S)
        (fun T : AdmissibleRootWedge lam k =>
          if h : rootBracketBoundaryCoefficient S.val T.val = 0 then 0
          else rootBracketBoundaryCoefficient S.val T.val •
            weightedRootBracketEdgeAdjoint n lam S T h (q T))).symm

end

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000

open scoped BigOperators
open MetricCodes.Spherical.HigherHarmonicYoung

theorem weightedRootBracketCoboundary_apply_coe {r n k : ℕ}
    (lam : Fin (r + 1) → ℕ)
    (f : RootJointHarmonicChain n lam k)
    (S : AdmissibleRootWedge lam (k + 1)) :
    (((weightedRootBracketCoboundary n lam k f S).val :
      youngMultihomogeneousSubmodule n (rootWedgeWeight lam S)) :
      PolynomialSpace r n) =
        ∑ T : AdmissibleRootWedge lam k,
          rootBracketBoundaryCoefficient S.val T.val •
            ((f T).val : PolynomialSpace r n) := by
  classical
  rw [weightedRootBracketCoboundary_apply]
  change
    (↑(∑ T : AdmissibleRootWedge lam k,
      if h : rootBracketBoundaryCoefficient S.val T.val = 0 then 0
      else rootBracketBoundaryCoefficient S.val T.val •
        weightedRootBracketEdgeAdjoint n lam S T h (f T)) :
      PolynomialSpace r n) = _
  change
    ((youngMultihomogeneousSubmodule n (rootWedgeWeight lam S)).subtype
      ((jointHarmonicWeightSubmodule n (rootWedgeWeight lam S)).subtype
        (∑ T : AdmissibleRootWedge lam k,
          if h : rootBracketBoundaryCoefficient S.val T.val = 0 then 0
          else rootBracketBoundaryCoefficient S.val T.val •
            weightedRootBracketEdgeAdjoint n lam S T h (f T)))) = _
  rw [map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro T _
  split_ifs with h
  · simp [h]
  · change
      rootBracketBoundaryCoefficient S.val T.val •
        (((weightedRootBracketEdgeAdjoint n lam S T h (f T)).val :
          youngMultihomogeneousSubmodule n (rootWedgeWeight lam S)) :
          PolynomialSpace r n) = _
    rw [weightedRootBracketEdgeAdjoint_coe]

end

noncomputable section

set_option autoImplicit false

variable {ι M : Type*} [LinearOrder ι]
variable [AddCommGroup M] [Module ℝ M]

theorem actualExteriorRootContraction_creation_creation_contraction_anticommute
    (a b c d : ι) :
    actualExteriorRootContraction M a *
          (actualExteriorRootCreation M b *
            (actualExteriorRootCreation M c *
              actualExteriorRootContraction M d)) +
        (actualExteriorRootCreation M b *
          (actualExteriorRootCreation M c *
            actualExteriorRootContraction M d)) *
          actualExteriorRootContraction M a =
      (if a = b then
        actualExteriorRootCreation M c *
          actualExteriorRootContraction M d else 0) -
      (if a = c then
        actualExteriorRootCreation M b *
          actualExteriorRootContraction M d else 0) := by
  have hab := actualExteriorRootContraction_creation_anticommute
    (M := M) a b
  have hac := actualExteriorRootContraction_creation_anticommute
    (M := M) a c
  have had := actualExteriorRootContraction_anticommute
    (M := M) a d
  calc
    _ =
        (actualExteriorRootContraction M a *
          actualExteriorRootCreation M b +
          actualExteriorRootCreation M b *
            actualExteriorRootContraction M a) *
            actualExteriorRootCreation M c *
              actualExteriorRootContraction M d -
        actualExteriorRootCreation M b *
          (actualExteriorRootContraction M a *
            actualExteriorRootCreation M c +
            actualExteriorRootCreation M c *
              actualExteriorRootContraction M a) *
              actualExteriorRootContraction M d +
        actualExteriorRootCreation M b *
          actualExteriorRootCreation M c *
          (actualExteriorRootContraction M a *
            actualExteriorRootContraction M d +
            actualExteriorRootContraction M d *
              actualExteriorRootContraction M a) := by
          noncomm_ring
    _ = _ := by
      rw [hab, hac, had]
      split_ifs <;> simp

theorem actualExteriorRootContraction_creation_contraction_contraction_anticommute
    (a b c d : ι) :
    actualExteriorRootContraction M a *
          (actualExteriorRootCreation M b *
            (actualExteriorRootContraction M c *
              actualExteriorRootContraction M d)) +
        (actualExteriorRootCreation M b *
          (actualExteriorRootContraction M c *
            actualExteriorRootContraction M d)) *
          actualExteriorRootContraction M a =
      if a = b then
        actualExteriorRootContraction M c *
          actualExteriorRootContraction M d else 0 := by
  have hab := actualExteriorRootContraction_creation_anticommute
    (M := M) a b
  have hac := actualExteriorRootContraction_anticommute
    (M := M) a c
  have had := actualExteriorRootContraction_anticommute
    (M := M) a d
  calc
    _ =
        (actualExteriorRootContraction M a *
          actualExteriorRootCreation M b +
          actualExteriorRootCreation M b *
            actualExteriorRootContraction M a) *
            actualExteriorRootContraction M c *
              actualExteriorRootContraction M d -
        actualExteriorRootCreation M b *
          (actualExteriorRootContraction M a *
            actualExteriorRootContraction M c +
            actualExteriorRootContraction M c *
              actualExteriorRootContraction M a) *
              actualExteriorRootContraction M d +
        actualExteriorRootCreation M b *
          actualExteriorRootContraction M c *
          (actualExteriorRootContraction M a *
            actualExteriorRootContraction M d +
            actualExteriorRootContraction M d *
              actualExteriorRootContraction M a) := by
          noncomm_ring
    _ = _ := by
      rw [hab, hac, had]
      split_ifs <;> simp

def actualExteriorRootBracketCoboundary [Fintype ι]
    (structureConstant : ι → ι → ι → ℝ) :
    Module.End ℝ (Finset ι → M) :=
  ∑ b : ι, ∑ c : ι, ∑ d : ι,
    structureConstant b c d •
      (actualExteriorRootCreation M b *
        (actualExteriorRootCreation M c *
          actualExteriorRootContraction M d))

theorem actualExteriorRootContraction_bracketCoboundary_anticommute
    [Fintype ι]
    (structureConstant : ι → ι → ι → ℝ) (a : ι) :
    actualExteriorRootContraction M a *
          actualExteriorRootBracketCoboundary
            (M := M) structureConstant +
        actualExteriorRootBracketCoboundary
          (M := M) structureConstant *
            actualExteriorRootContraction M a =
      (∑ c : ι, ∑ d : ι,
        structureConstant a c d •
          (actualExteriorRootCreation M c *
            actualExteriorRootContraction M d)) -
        (∑ b : ι, ∑ d : ι,
          structureConstant b a d •
            (actualExteriorRootCreation M b *
              actualExteriorRootContraction M d)) := by
  classical
  unfold actualExteriorRootBracketCoboundary
  simp_rw [Finset.mul_sum, Finset.sum_mul, mul_smul_comm,
    smul_mul_assoc]
  simp_rw [← Finset.sum_add_distrib, ← smul_add,
    actualExteriorRootContraction_creation_creation_contraction_anticommute,
    smul_sub, Finset.sum_sub_distrib]
  simp

end

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 6000000

open scoped BigOperators
open MetricCodes.Spherical.HigherHarmonicYoung

abbrev FullRootExteriorPolynomialChain (r n : ℕ) :=
  Finset (PositiveRoot r) → PolynomialSpace r n

def fullRootExteriorPolynomialAction (r n : ℕ) (α : PositiveRoot r) :
    Module.End ℝ (FullRootExteriorPolynomialChain r n) where
  toFun f S := positiveRootOperator n α (f S)
  map_add' f g := by
    funext S
    exact (positiveRootOperator n α).map_add (f S) (g S)
  map_smul' c f := by
    funext S
    exact (positiveRootOperator n α).map_smul c (f S)

@[simp] theorem fullRootExteriorPolynomialAction_apply
    {r n : ℕ} (α : PositiveRoot r)
    (f : FullRootExteriorPolynomialChain r n)
    (S : Finset (PositiveRoot r)) :
    fullRootExteriorPolynomialAction r n α f S =
      positiveRootOperator n α (f S) := rfl

theorem fullRootExteriorPolynomialAction_contraction_commute
    {r n : ℕ} (α β : PositiveRoot r) :
    fullRootExteriorPolynomialAction r n α *
        actualExteriorRootContraction (PolynomialSpace r n) β =
      actualExteriorRootContraction (PolynomialSpace r n) β *
        fullRootExteriorPolynomialAction r n α := by
  apply LinearMap.ext
  intro f
  funext S
  simp only [Module.End.mul_apply,
    fullRootExteriorPolynomialAction_apply,
    actualExteriorRootContraction_apply]
  split_ifs <;> simp

theorem fullRootExteriorPolynomialAction_creation_commute
    {r n : ℕ} (α β : PositiveRoot r) :
    fullRootExteriorPolynomialAction r n α *
        actualExteriorRootCreation (PolynomialSpace r n) β =
      actualExteriorRootCreation (PolynomialSpace r n) β *
        fullRootExteriorPolynomialAction r n α := by
  apply LinearMap.ext
  intro f
  funext S
  simp only [Module.End.mul_apply,
    fullRootExteriorPolynomialAction_apply,
    actualExteriorRootCreation_apply]
  split_ifs <;> simp

theorem fullRootExteriorPolynomialAction_commutator
    {r n : ℕ} (α β : PositiveRoot r) :
    fullRootExteriorPolynomialAction r n α *
        fullRootExteriorPolynomialAction r n β -
      fullRootExteriorPolynomialAction r n β *
        fullRootExteriorPolynomialAction r n α =
      ∑ γ : PositiveRoot r,
        rootStructureConstant α β γ •
          fullRootExteriorPolynomialAction r n γ := by
  classical
  apply LinearMap.ext
  intro f
  funext S
  simp only [LinearMap.sub_apply, Module.End.mul_apply,
    fullRootExteriorPolynomialAction_apply]
  change
    positiveRootOperator n α (positiveRootOperator n β (f S)) -
      positiveRootOperator n β (positiveRootOperator n α (f S)) =
      (∑ γ : PositiveRoot r,
        rootStructureConstant α β γ •
          fullRootExteriorPolynomialAction r n γ) f S
  rw [LinearMap.sum_apply]
  simp only [LinearMap.smul_apply,
    fullRootExteriorPolynomialAction_apply, Pi.smul_apply]
  simpa [LinearMap.sub_apply, LinearMap.comp_apply] using
    LinearMap.congr_fun (positiveRootOperator_commutator α β) (f S)

theorem actualExteriorRootContraction_mul_self_zero
    {r n : ℕ} (α : PositiveRoot r) :
    actualExteriorRootContraction (PolynomialSpace r n) α *
        actualExteriorRootContraction (PolynomialSpace r n) α = 0 := by
  classical
  apply LinearMap.ext
  intro f
  funext S
  simp only [Module.End.mul_apply]
  by_cases h : α ∈ S <;>
    simp [actualExteriorRootContraction_apply, h]

def fullRootExteriorActionAtom (r n : ℕ) (α : PositiveRoot r) :
    Module.End ℝ (FullRootExteriorPolynomialChain r n) :=
  fullRootExteriorPolynomialAction r n α *
    actualExteriorRootContraction (PolynomialSpace r n) α

def fullRootExteriorAction (r n : ℕ) :
    Module.End ℝ (FullRootExteriorPolynomialChain r n) :=
  ∑ α : PositiveRoot r, fullRootExteriorActionAtom r n α

def fullRootExteriorBracketAtom (r n : ℕ)
    (α β γ : PositiveRoot r) :
    Module.End ℝ (FullRootExteriorPolynomialChain r n) :=
  actualExteriorRootCreation (PolynomialSpace r n) γ *
    (actualExteriorRootContraction (PolynomialSpace r n) β *
      actualExteriorRootContraction (PolynomialSpace r n) α)

def fullRootExteriorBracket (r n : ℕ) :
    Module.End ℝ (FullRootExteriorPolynomialChain r n) := by
  classical
  exact ∑ α : PositiveRoot r, ∑ β : PositiveRoot r,
    if α < β then
      ∑ γ : PositiveRoot r,
        rootStructureConstant α β γ •
          fullRootExteriorBracketAtom r n α β γ
    else 0

end

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1800000

open scoped BigOperators
open MetricCodes.Spherical.HigherHarmonicYoung

def rootPolynomialChainZeroExtension (r n k : ℕ) :
    RootPolynomialChain r n k →ₗ[ℝ]
      (Finset (PositiveRoot r) → PolynomialSpace r n) := by
  classical
  refine
    { toFun := fun f S =>
        if h : S.card = k then f ⟨S, h⟩ else 0
      map_add' := ?_
      map_smul' := ?_ }
  · intro f g
    funext S
    by_cases h : S.card = k <;> simp [h]
  · intro c f
    funext S
    by_cases h : S.card = k <;> simp [h]

@[simp] theorem rootPolynomialChainZeroExtension_apply {r n k : ℕ}
    (f : RootPolynomialChain r n k)
    (S : Finset (PositiveRoot r)) :
    rootPolynomialChainZeroExtension r n k f S =
      if h : S.card = k then f ⟨S, h⟩ else 0 := by
  classical
  rfl

@[simp] theorem rootPolynomialChainZeroExtension_wedge {r n k : ℕ}
    (f : RootPolynomialChain r n k)
    (S : RootWedge r k) :
    rootPolynomialChainZeroExtension r n k f S.val = f S := by
  classical
  simp [rootPolynomialChainZeroExtension_apply, S.property]

theorem rootPolynomialChainZeroExtension_of_card_ne {r n k : ℕ}
    (f : RootPolynomialChain r n k)
    (S : Finset (PositiveRoot r)) (h : S.card ≠ k) :
    rootPolynomialChainZeroExtension r n k f S = 0 := by
  simp [rootPolynomialChainZeroExtension_apply, h]

theorem rootActionBoundary_eq_exteriorContraction_zeroExtension
    {r n k : ℕ}
    (f : RootPolynomialChain r n (k + 1))
    (T : RootWedge r k) :
    rootActionBoundary r n k f T =
      ∑ α : PositiveRoot r,
        positiveRootOperator n α
          (actualExteriorRootContraction (PolynomialSpace r n) α
            (rootPolynomialChainZeroExtension r n (k + 1) f) T.val) := by
  classical
  rw [rootActionBoundary_apply]
  apply Finset.sum_congr rfl
  intro α _
  by_cases hα : α ∈ T.val
  · simp [actualExteriorRootContraction_apply, hα]
  · have hcard : (insert α T.val).card = k + 1 := by
      simp [hα, T.property]
    have hwedge : rootWedgeInsert T α hα =
        (⟨insert α T.val, hcard⟩ : RootWedge r (k + 1)) := by
      apply Subtype.ext
      rfl
    simp only [hα, ↓reduceDIte, actualExteriorRootContraction_apply,
      ↓reduceIte, rootPolynomialChainZeroExtension_apply,
      map_smul]
    split_ifs with hcard'
    · convert congrArg
        (fun p : PolynomialSpace r n =>
          realExteriorRootSign (insert α T.val) α •
            positiveRootOperator n α p)
        (congrArg f hwedge) using 1
      congr 2
      · ext x
        simp
      · congr 1
        apply Subtype.ext
        ext x
        simp
    · exfalso
      apply hcard'
      simp [hα, T.property]

end

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 3200000

open scoped BigOperators
open MetricCodes.Spherical.HigherHarmonicYoung

def rootWedgeErase {r k : ℕ}
    (S : RootWedge r (k + 1)) (α : PositiveRoot r)
    (hα : α ∈ S.val) : RootWedge r k := by
  refine ⟨S.val.erase α, ?_⟩
  rw [Finset.card_erase_of_mem hα, S.property]
  omega

@[simp] theorem rootWedgeErase_val {r k : ℕ}
    (S : RootWedge r (k + 1)) (α : PositiveRoot r)
    (hα : α ∈ S.val) :
    (rootWedgeErase S α hα).val = S.val.erase α := rfl

def rootActionCoboundary (r n k : ℕ) :
    RootPolynomialChain r n k →ₗ[ℝ]
      RootPolynomialChain r n (k + 1) := by
  classical
  exact LinearMap.pi fun S =>
    ∑ α : PositiveRoot r,
      if hα : α ∈ S.val then
        realExteriorRootSign S.val α •
          (positiveRootUpperOperator n α).comp
            (LinearMap.proj (rootWedgeErase S α hα))
      else 0

@[simp] theorem rootActionCoboundary_apply {r n k : ℕ}
    (f : RootPolynomialChain r n k)
    (S : RootWedge r (k + 1)) :
    rootActionCoboundary r n k f S =
      ∑ α : PositiveRoot r,
        if hα : α ∈ S.val then
          realExteriorRootSign S.val α •
            positiveRootUpperOperator n α
              (f (rootWedgeErase S α hα))
        else 0 := by
  classical
  change
    (∑ α : PositiveRoot r,
      if hα : α ∈ S.val then
        realExteriorRootSign S.val α •
          (positiveRootUpperOperator n α).comp
            (LinearMap.proj (rootWedgeErase S α hα))
      else 0) f = _
  rw [LinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro α _
  split_ifs with hα <;> simp

def rootBracketCoboundary (r n k : ℕ) :
    RootPolynomialChain r n k →ₗ[ℝ]
      RootPolynomialChain r n (k + 1) :=
  LinearMap.pi fun S =>
    ∑ T : RootWedge r k,
      rootBracketBoundaryCoefficient S T •
        (LinearMap.proj T :
          RootPolynomialChain r n k →ₗ[ℝ] PolynomialSpace r n)

@[simp] theorem rootBracketCoboundary_apply {r n k : ℕ}
    (f : RootPolynomialChain r n k)
    (S : RootWedge r (k + 1)) :
    rootBracketCoboundary r n k f S =
      ∑ T : RootWedge r k,
        rootBracketBoundaryCoefficient S T • f T := by
  classical
  simp [rootBracketCoboundary]

theorem rootJointHarmonicPolynomialInclusion_bracketCoboundary_intertwines
    {r n k : ℕ} (lam : Fin (r + 1) → ℕ) :
    (rootJointHarmonicPolynomialInclusion n lam (k + 1)).comp
        (weightedRootBracketCoboundary n lam k) =
      (rootBracketCoboundary r n k).comp
        (rootJointHarmonicPolynomialInclusion n lam k) := by
  classical
  apply LinearMap.ext
  intro f
  funext S
  simp only [LinearMap.comp_apply]
  let P : RootWedge r k → Prop :=
    fun T => ∀ i, 0 ≤ signedRootWeight lam T.val i
  let F : RootWedge r k → PolynomialSpace r n :=
    fun T =>
      if h : P T then
        rootBracketBoundaryCoefficient S T •
          ((f (⟨T, h⟩ : AdmissibleRootWedge lam k)).val :
            PolynomialSpace r n)
      else 0
  by_cases hS : ∀ i, 0 ≤ signedRootWeight lam S.val i
  · let U : AdmissibleRootWedge lam (k + 1) := ⟨S, hS⟩
    change
      (if h : ∀ i, 0 ≤ signedRootWeight lam S.val i then
        (((weightedRootBracketCoboundary n lam k f
            (⟨S, h⟩ : AdmissibleRootWedge lam (k + 1))).val :
          youngMultihomogeneousSubmodule n
            (rootWedgeWeight lam
              (⟨S, h⟩ : AdmissibleRootWedge lam (k + 1)))) :
          PolynomialSpace r n)
      else 0) = _
    rw [dif_pos hS, weightedRootBracketCoboundary_apply_coe,
      rootBracketCoboundary_apply]
    have hleft :
        (∑ T : AdmissibleRootWedge lam k,
          rootBracketBoundaryCoefficient
            (⟨S, hS⟩ : AdmissibleRootWedge lam (k + 1)).val T.val •
              ((f T).val : PolynomialSpace r n)) =
          ∑ T : {T : RootWedge r k // P T}, F T.val := by
      apply Finset.sum_congr rfl
      intro T _
      simp [F, P, T.property]
    rw [hleft]
    change
      (∑ T : {T : RootWedge r k // P T}, F T.val) =
        ∑ T : RootWedge r k,
          rootBracketBoundaryCoefficient S T •
            rootJointHarmonicPolynomialInclusion n lam k f T
    calc
      (∑ T : {T : RootWedge r k // P T}, F T.val) =
          ∑ T ∈ Finset.univ.filter P, F T :=
        (Finset.sum_subtype (Finset.univ.filter P) (by simp) F).symm
      _ = ∑ T : RootWedge r k, F T := by
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro T _
        by_cases hT : P T
        · rw [if_pos hT]
        · rw [if_neg hT]
          simp [F, hT]
      _ = _ := by
        apply Finset.sum_congr rfl
        intro T _
        by_cases hT : P T
        · change
            (if h : P T then
              rootBracketBoundaryCoefficient S T •
                ((f (⟨T, h⟩ : AdmissibleRootWedge lam k)).val :
                  PolynomialSpace r n)
            else 0) =
              rootBracketBoundaryCoefficient S T •
                (if h : P T then
                  ((f (⟨T, h⟩ : AdmissibleRootWedge lam k)).val :
                    PolynomialSpace r n)
                else 0)
          simp only [dif_pos hT]
        · simp [F, rootJointHarmonicPolynomialInclusion, P, hT]
  · change
      (if h : ∀ i, 0 ≤ signedRootWeight lam S.val i then
        (((weightedRootBracketCoboundary n lam k f
            (⟨S, h⟩ : AdmissibleRootWedge lam (k + 1))).val :
          youngMultihomogeneousSubmodule n
            (rootWedgeWeight lam
              (⟨S, h⟩ : AdmissibleRootWedge lam (k + 1)))) :
          PolynomialSpace r n)
      else 0) = _
    rw [dif_neg hS, rootBracketCoboundary_apply]
    symm
    apply Finset.sum_eq_zero
    intro T _
    by_cases hT : ∀ i, 0 ≤ signedRootWeight lam T.val i
    · have hcoeff : rootBracketBoundaryCoefficient S T = 0 := by
        by_contra hnonzero
        apply hS
        intro i
        rw [signedRootWeight_eq_of_bracketBoundaryCoefficient_ne_zero
          lam S T hnonzero i]
        exact hT i
      simp [hcoeff]
    · simp [rootJointHarmonicPolynomialInclusion, hT]

theorem upperRootOperator_eq_zero_of_inadmissible_insert
    {r n k : ℕ} (lam : Fin (r + 1) → ℕ)
    (T : AdmissibleRootWedge lam k)
    (α : PositiveRoot r) (hα : α ∉ T.val.val)
    (hbad : ¬ ∀ i, 0 ≤ signedRootWeight lam (insert α T.val.val) i)
    (p : JointHarmonicWeightSpace n (rootWedgeWeight lam T)) :
    polarization r n (positiveRootFirst α) (positiveRootSecond α)
      (p.val : PolynomialSpace r n) = 0 := by
  classical
  push Not at hbad
  obtain ⟨i, hi⟩ := hbad
  have hins := signedRootWeight_insert lam T.val.val α hα i
  have hsource := T.property i
  have hsecond : i = positiveRootSecond α := by
    by_contra hne
    have hcharge : 0 ≤ rootCharge α i := by
      by_cases hfirst : i = positiveRootFirst α
      · simp [rootCharge, hfirst]
      · simp [rootCharge, hfirst, hne]
    omega
  subst i
  rw [rootCharge_second] at hins
  have hdegree :
      rootWedgeWeight lam T (positiveRootSecond α) = 0 := by
    have hcast := rootWedgeWeight_cast lam T (positiveRootSecond α)
    omega
  exact youngMultihomogeneous_polarization_eq_zero_of_rowDegree_zero
    (rootWedgeWeight lam T) p.val
    (positiveRootFirst α) (positiveRootSecond α) hdegree

theorem positiveRootUpperOperator_eq_zero_of_inadmissible_target
    {r n k : ℕ} (lam : Fin (r + 1) → ℕ)
    (S : RootWedge r (k + 1))
    (hS : ¬ ∀ i, 0 ≤ signedRootWeight lam S.val i)
    (α : PositiveRoot r) (hα : α ∈ S.val)
    (hadm : ∀ i,
      0 ≤ signedRootWeight lam (rootWedgeErase S α hα).val i)
    (p : JointHarmonicWeightSpace n
      (rootWedgeWeight lam
        (⟨rootWedgeErase S α hα, hadm⟩ :
          AdmissibleRootWedge lam k))) :
    positiveRootUpperOperator n α
      (p.val : PolynomialSpace r n) = 0 := by
  let T : AdmissibleRootWedge lam k :=
    ⟨rootWedgeErase S α hα, hadm⟩
  have hnot : α ∉ T.val.val := by
    change α ∉ S.val.erase α
    simp
  have hbad : ¬ ∀ i,
      0 ≤ signedRootWeight lam (insert α T.val.val) i := by
    intro hgood
    apply hS
    simpa [T, Finset.insert_erase hα] using hgood
  exact upperRootOperator_eq_zero_of_inadmissible_insert
    lam T α hnot hbad p

theorem rootActionCoboundary_eq_exteriorCreation_zeroExtension
    {r n k : ℕ} (f : RootPolynomialChain r n k)
    (S : RootWedge r (k + 1)) :
    rootActionCoboundary r n k f S =
      ∑ α : PositiveRoot r,
        positiveRootUpperOperator n α
          (actualExteriorRootCreation (PolynomialSpace r n) α
            (rootPolynomialChainZeroExtension r n k f) S.val) := by
  classical
  rw [rootActionCoboundary_apply]
  apply Finset.sum_congr rfl
  intro α _
  by_cases hα : α ∈ S.val
  · have hcard : (S.val.erase α).card = k := by
      rw [Finset.card_erase_of_mem hα, S.property]
      omega
    have hwedge : rootWedgeErase S α hα =
        (⟨S.val.erase α, hcard⟩ : RootWedge r k) := by
      apply Subtype.ext
      rfl
    simp only [hα, ↓reduceDIte, actualExteriorRootCreation_apply,
      ↓reduceIte, rootPolynomialChainZeroExtension_apply,
      map_smul]
    split_ifs with hcard'
    · congr 2
      apply congrArg f
      apply Subtype.ext
      ext x
      simp
    · exfalso
      apply hcard'
      convert hcard using 1
      congr 1
      ext x
      simp
  · simp [actualExteriorRootCreation_apply, hα]

def fullRootExteriorUpperPolynomialAction (r n : ℕ) (α : PositiveRoot r) :
    Module.End ℝ (Finset (PositiveRoot r) → PolynomialSpace r n) where
  toFun f S := positiveRootUpperOperator n α (f S)
  map_add' f g := by
    funext S
    exact (positiveRootUpperOperator n α).map_add (f S) (g S)
  map_smul' c f := by
    funext S
    exact (positiveRootUpperOperator n α).map_smul c (f S)

@[simp] theorem fullRootExteriorUpperPolynomialAction_apply
    {r n : ℕ} (α : PositiveRoot r)
    (f : Finset (PositiveRoot r) → PolynomialSpace r n)
    (S : Finset (PositiveRoot r)) :
    fullRootExteriorUpperPolynomialAction r n α f S =
      positiveRootUpperOperator n α (f S) := rfl

def fullRootExteriorActionCoboundary (r n : ℕ) :
    Module.End ℝ (Finset (PositiveRoot r) → PolynomialSpace r n) :=
  ∑ α : PositiveRoot r,
    fullRootExteriorUpperPolynomialAction r n α *
      actualExteriorRootCreation (PolynomialSpace r n) α

theorem rootActionCoboundary_zeroExtension
    {r n k : ℕ} (f : RootPolynomialChain r n k) :
    rootPolynomialChainZeroExtension r n (k + 1)
        (rootActionCoboundary r n k f) =
      fullRootExteriorActionCoboundary r n
        (rootPolynomialChainZeroExtension r n k f) := by
  classical
  funext S
  by_cases hcard : S.card = k + 1
  · let W : RootWedge r (k + 1) := ⟨S, hcard⟩
    change
      rootPolynomialChainZeroExtension r n (k + 1)
          (rootActionCoboundary r n k f) W.val =
        fullRootExteriorActionCoboundary r n
          (rootPolynomialChainZeroExtension r n k f) W.val
    rw [rootPolynomialChainZeroExtension_wedge,
      rootActionCoboundary_eq_exteriorCreation_zeroExtension]
    simp only [fullRootExteriorActionCoboundary,
      LinearMap.sum_apply, Finset.sum_apply,
      fullRootExteriorUpperPolynomialAction_apply,
      Module.End.mul_apply]
  · rw [rootPolynomialChainZeroExtension_of_card_ne _ S hcard]
    unfold fullRootExteriorActionCoboundary
    rw [LinearMap.sum_apply, Finset.sum_apply]
    apply Eq.symm
    apply Finset.sum_eq_zero
    intro α _
    simp only [Module.End.mul_apply,
      fullRootExteriorUpperPolynomialAction_apply,
      actualExteriorRootCreation_apply]
    by_cases hα : α ∈ S
    · rw [if_pos hα, map_smul]
      simp only [rootPolynomialChainZeroExtension_apply]
      split_ifs with he
      · exfalso
        apply hcard
        have hc : (S.erase α).card + 1 = S.card :=
          Finset.card_erase_add_one hα
        have he' : (S.erase α).card = k := by
          convert he using 1
          congr 1
          ext x
          simp
        omega
      · simp
    · simp [hα]

end

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 6000000

open scoped BigOperators
open MetricCodes.Spherical.HigherHarmonicYoung

theorem rootJointHarmonicPolynomialInclusion_actionCoboundary_intertwines
    {r n k : ℕ} (lam : Fin (r + 1) → ℕ) :
    (rootJointHarmonicPolynomialInclusion n lam (k + 1)).comp
        (weightedExteriorActionCoboundary n lam k) =
      (rootActionCoboundary r n k).comp
        (rootJointHarmonicPolynomialInclusion n lam k) := by
  classical
  apply LinearMap.ext
  intro q
  funext S
  simp only [LinearMap.comp_apply]
  by_cases hS : ∀ i, 0 ≤ signedRootWeight lam S.val i
  · let U : AdmissibleRootWedge lam (k + 1) := ⟨S, hS⟩
    change
      (if h : ∀ i, 0 ≤ signedRootWeight lam S.val i then
        (((weightedExteriorActionCoboundary n lam k q
            (⟨S, h⟩ : AdmissibleRootWedge lam (k + 1))).val :
          youngMultihomogeneousSubmodule n
            (rootWedgeWeight lam
              (⟨S, h⟩ : AdmissibleRootWedge lam (k + 1)))) :
          PolynomialSpace r n)
      else 0) = _
    rw [dif_pos hS, weightedExteriorActionCoboundary_apply_erase_coe,
      rootActionCoboundary_apply]
    apply Finset.sum_congr rfl
    intro α _
    by_cases hα : α ∈ S.val
    · simp only [hα, ↓reduceDIte]
      split_ifs with hadm
      · have hadm' : ∀ i,
            0 ≤ signedRootWeight lam (rootWedgeErase S α hα).val i := by
          simpa [rootWedgeErase] using hadm
        let T : AdmissibleRootWedge lam k :=
          ⟨rootWedgeErase S α hα, hadm'⟩
        have hT : rootAdmissibleErase lam
              (⟨S, hS⟩ : AdmissibleRootWedge lam (k + 1))
              α hα hadm = T := by
          apply Subtype.ext
          apply Subtype.ext
          ext x
          simp [T, rootWedgeErase]
        have hcoeff := congrArg
          (fun V : AdmissibleRootWedge lam k =>
            ((q V).val : PolynomialSpace r n)) hT
        have hincl := rootJointHarmonicPolynomialInclusion_apply_admissible
          lam q T
        change
          realExteriorRootSign S.val α •
            polarization r n (positiveRootFirst α) (positiveRootSecond α)
              (((q (rootAdmissibleErase lam
                (⟨S, hS⟩ : AdmissibleRootWedge lam (k + 1))
                α hα hadm)).val :
                youngMultihomogeneousSubmodule n
                  (rootWedgeWeight lam
                    (rootAdmissibleErase lam
                      (⟨S, hS⟩ : AdmissibleRootWedge lam (k + 1))
                      α hα hadm))) : PolynomialSpace r n) =
            realExteriorRootSign S.val α •
              positiveRootUpperOperator n α
                (rootJointHarmonicPolynomialInclusion n lam k q T.val)
        rw [hincl, positiveRootUpperOperator_apply, hcoeff]
      · have hadm' : ¬ ∀ i,
            0 ≤ signedRootWeight lam (rootWedgeErase S α hα).val i := by
          simpa [rootWedgeErase] using hadm
        have hincl : rootJointHarmonicPolynomialInclusion n lam k q
            (rootWedgeErase S α hα) = 0 := by
          change
            (if h : ∀ i,
                0 ≤ signedRootWeight lam
                  (rootWedgeErase S α hα).val i then
              ((q (⟨rootWedgeErase S α hα, h⟩ :
                AdmissibleRootWedge lam k)).val : PolynomialSpace r n)
            else 0) = 0
          rw [dif_neg hadm']
        rw [hincl, map_zero, smul_zero]
    · simp [hα]
  · change
      (if h : ∀ i, 0 ≤ signedRootWeight lam S.val i then
        (((weightedExteriorActionCoboundary n lam k q
            (⟨S, h⟩ : AdmissibleRootWedge lam (k + 1))).val :
          youngMultihomogeneousSubmodule n
            (rootWedgeWeight lam
              (⟨S, h⟩ : AdmissibleRootWedge lam (k + 1)))) :
          PolynomialSpace r n)
      else 0) = _
    rw [dif_neg hS, rootActionCoboundary_apply]
    symm
    apply Finset.sum_eq_zero
    intro α _
    by_cases hα : α ∈ S.val
    · simp only [hα, ↓reduceDIte]
      by_cases hadm : ∀ i,
          0 ≤ signedRootWeight lam (rootWedgeErase S α hα).val i
      · have hzero := positiveRootUpperOperator_eq_zero_of_inadmissible_target
          lam S hS α hα hadm
          (q (⟨rootWedgeErase S α hα, hadm⟩ :
            AdmissibleRootWedge lam k))
        let T : AdmissibleRootWedge lam k :=
          ⟨rootWedgeErase S α hα, hadm⟩
        have hincl := rootJointHarmonicPolynomialInclusion_apply_admissible
          lam q T
        change
          realExteriorRootSign S.val α •
            positiveRootUpperOperator n α
              (rootJointHarmonicPolynomialInclusion n lam k q T.val) = 0
        rw [hincl, hzero, smul_zero]
      · have hincl : rootJointHarmonicPolynomialInclusion n lam k q
            (rootWedgeErase S α hα) = 0 := by
          change
            (if h : ∀ i,
                0 ≤ signedRootWeight lam
                  (rootWedgeErase S α hα).val i then
              ((q (⟨rootWedgeErase S α hα, h⟩ :
                AdmissibleRootWedge lam k)).val : PolynomialSpace r n)
            else 0) = 0
          rw [dif_neg hadm]
        rw [hincl, map_zero, smul_zero]
    · simp [hα]

end

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 500000

open scoped BigOperators
open MetricCodes.Spherical.HigherHarmonicYoung

theorem weightedExteriorActionHodge_eq_diagonal_add_offDiagonal
    {r n k : ℕ} (lam : Fin (r + 1) → ℕ) :
    (weightedExteriorActionCoboundary n lam k).comp
        (weightedExteriorActionDifferential n lam k) +
      (weightedExteriorActionDifferential n lam (k + 1)).comp
        (weightedExteriorActionCoboundary n lam (k + 1)) =
      rootJointHarmonicHodgeDiagonal n lam (k + 1) +
        rootJointHarmonicActionHodgeOffDiagonal n lam (k + 1) := by
  apply LinearMap.ext
  intro f
  funext S
  apply Subtype.ext
  apply Subtype.ext
  change
    (((((weightedExteriorActionCoboundary n lam k).comp
          (weightedExteriorActionDifferential n lam k) +
        (weightedExteriorActionDifferential n lam (k + 1)).comp
          (weightedExteriorActionCoboundary n lam (k + 1))) f S).val :
      youngMultihomogeneousSubmodule n (rootWedgeWeight lam S)) :
      PolynomialSpace r n) =
      (((rootJointHarmonicHodgeDiagonal n lam (k + 1) f S).val :
        youngMultihomogeneousSubmodule n (rootWedgeWeight lam S)) :
        PolynomialSpace r n) +
      (((rootJointHarmonicActionHodgeOffDiagonal n lam (k + 1) f S).val :
        youngMultihomogeneousSubmodule n (rootWedgeWeight lam S)) :
        PolynomialSpace r n)
  rw [weightedExteriorActionHodge_apply_coe_eq_hodgeDiagonal_add_offDiagonal,
    rootPolynomialActionHodgeOffDiagonalIncidence_eq_offDiagonal_apply_coe]

end

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 6000000

open scoped BigOperators
open MetricCodes.Spherical.HigherHarmonicYoung

theorem rootPolynomialChainZeroExtension_eq_sum_single
    {r n k : ℕ} (f : RootPolynomialChain r n k) :
    rootPolynomialChainZeroExtension r n k f =
      ∑ S : RootWedge r k,
        (Pi.single S.val (f S) :
          Finset (PositiveRoot r) → PolynomialSpace r n) := by
  classical
  funext U
  by_cases hU : U.card = k
  · let W : RootWedge r k := ⟨U, hU⟩
    have hmem (S : RootWedge r k) : U = S.val ↔ S = W := by
      constructor
      · intro h
        apply Subtype.ext
        exact h.symm
      · intro h
        cases h
        rfl
    simp [rootPolynomialChainZeroExtension_apply, hU,
      Pi.single_apply, hmem, W]
  · have hne (S : RootWedge r k) : S.val ≠ U := by
      intro h
      apply hU
      rw [← h]
      exact S.property
    simp [rootPolynomialChainZeroExtension_apply, hU,
      Pi.single_apply, hne]

theorem rootExteriorBracketAtom_support_iff
    {ι : Type*} [LinearOrder ι]
    (S T : Finset ι) (α β γ : ι) :
    (γ ∈ T ∧ β ∉ T.erase γ ∧
      α ∉ insert β (T.erase γ) ∧
      insert α (insert β (T.erase γ)) = S) ↔
      (α ∈ S ∧ β ∈ S.erase α ∧
        γ ∉ (S.erase α).erase β ∧
        T = insert γ ((S.erase α).erase β)) := by
  classical
  constructor
  · rintro ⟨hγ, hβ, hα, hS⟩
    have hSα : S.erase α = insert β (T.erase γ) := by
      rw [← hS, Finset.erase_insert hα]
    have hSαβ : (S.erase α).erase β = T.erase γ := by
      rw [hSα, Finset.erase_insert hβ]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [← hS]
      simp
    · rw [hSα]
      simp
    · rw [hSαβ]
      simp
    · rw [hSαβ, Finset.insert_erase hγ]
  · rintro ⟨hα, hβ, hγ, hT⟩
    have hTγ : T.erase γ = (S.erase α).erase β := by
      rw [hT, Finset.erase_insert hγ]
    have hTγβ : insert β (T.erase γ) = S.erase α := by
      rw [hTγ, Finset.insert_erase hβ]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hT]
      simp
    · rw [hTγ]
      simp
    · rw [hTγβ]
      simp
    · rw [hTγβ, Finset.insert_erase hα]

theorem fullRootExteriorAction_zeroExtension_apply
    {r n k : ℕ}
    (f : RootPolynomialChain r n (k + 1))
    (T : RootWedge r k) :
    fullRootExteriorAction r n
        (rootPolynomialChainZeroExtension r n (k + 1) f) T.val =
      rootActionBoundary r n k f T := by
  classical
  rw [rootActionBoundary_eq_exteriorContraction_zeroExtension]
  simp [fullRootExteriorAction, fullRootExteriorActionAtom,
    fullRootExteriorPolynomialAction_apply, Module.End.mul_apply]

end

noncomputable section

set_option autoImplicit false

open scoped BigOperators

variable {M : Type*} [AddCommGroup M] [Module ℝ M]

theorem rootStructureConstant_coboundaryIncidence_swap
    {r : ℕ} (a : PositiveRoot r) :
    (∑ b : PositiveRoot r, ∑ d : PositiveRoot r,
      rootStructureConstant b a d •
        (actualExteriorRootCreation M b *
          actualExteriorRootContraction M d)) =
      -(∑ c : PositiveRoot r, ∑ d : PositiveRoot r,
        rootStructureConstant a c d •
          (actualExteriorRootCreation M c *
            actualExteriorRootContraction M d)) := by
  classical
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro b _
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro d _
  rw [rootStructureConstant_swap a b d]
  exact neg_smul (rootStructureConstant a b d)
    (actualExteriorRootCreation M b * actualExteriorRootContraction M d)

def actualOrderedRootBracketCoboundary {r : ℕ} :
    Module.End ℝ (Finset (PositiveRoot r) → M) :=
  ((2 : ℝ)⁻¹) •
    actualExteriorRootBracketCoboundary (M := M)
      (rootStructureConstant (r := r))

theorem actualExteriorRootContraction_orderedBracketCoboundary_anticommute
    {r : ℕ} (a : PositiveRoot r) :
    actualExteriorRootContraction M a *
          (actualOrderedRootBracketCoboundary (M := M) (r := r)) +
        (actualOrderedRootBracketCoboundary (M := M) (r := r)) *
          actualExteriorRootContraction M a =
      ∑ c : PositiveRoot r, ∑ d : PositiveRoot r,
        rootStructureConstant a c d •
          (actualExteriorRootCreation M c *
            actualExteriorRootContraction M d) := by
  classical
  let Z : Module.End ℝ (Finset (PositiveRoot r) → M) :=
    ∑ c : PositiveRoot r, ∑ d : PositiveRoot r,
      rootStructureConstant a c d •
        (actualExteriorRootCreation M c *
          actualExteriorRootContraction M d)
  calc
    _ = ((2 : ℝ)⁻¹) •
          (actualExteriorRootContraction M a *
              actualExteriorRootBracketCoboundary (M := M)
                (rootStructureConstant (r := r)) +
            actualExteriorRootBracketCoboundary (M := M)
                (rootStructureConstant (r := r)) *
              actualExteriorRootContraction M a) := by
          unfold actualOrderedRootBracketCoboundary
          rw [mul_smul_comm, smul_mul_assoc, smul_add]
    _ = ((2 : ℝ)⁻¹) • (Z - -Z) := by
          rw [actualExteriorRootContraction_bracketCoboundary_anticommute,
            rootStructureConstant_coboundaryIncidence_swap]
    _ = Z := by
          rw [sub_neg_eq_add, ← two_smul ℝ Z, smul_smul]
          norm_num
    _ = _ := rfl

end

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 400000

open scoped BigOperators
open MetricCodes.Spherical.HigherHarmonicYoung

def rootJointHarmonicBracketActionMixed {r : ℕ}
    (n : ℕ) (lam : Fin (r + 1) → ℕ) (k : ℕ) :
    RootJointHarmonicChain n lam (k + 1) →ₗ[ℝ]
      RootJointHarmonicChain n lam (k + 1) :=
  (weightedRootBracketCoboundary n lam k).comp
      (weightedExteriorActionDifferential n lam k) +
    (weightedExteriorActionDifferential n lam (k + 1)).comp
      (weightedRootBracketCoboundary n lam (k + 1))

end

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 400000

open MetricCodes.Spherical.HigherHarmonicYoung

def rootPolynomialBracketActionMixed (r n k : ℕ) :
    RootPolynomialChain r n (k + 1) →ₗ[ℝ]
      RootPolynomialChain r n (k + 1) :=
  (rootBracketCoboundary r n k).comp (rootActionBoundary r n k) +
    (rootActionBoundary r n (k + 1)).comp
      (rootBracketCoboundary r n (k + 1))

theorem rootJointHarmonicPolynomialInclusion_bracketActionMixed_intertwines
    {r n k : ℕ} (lam : Fin (r + 1) → ℕ) :
    (rootJointHarmonicPolynomialInclusion n lam (k + 1)).comp
        (rootJointHarmonicBracketActionMixed n lam k) =
      (rootPolynomialBracketActionMixed r n k).comp
        (rootJointHarmonicPolynomialInclusion n lam (k + 1)) := by
  apply LinearMap.ext
  intro f
  have hfirst := LinearMap.congr_fun
    (rootJointHarmonicPolynomialInclusion_bracketCoboundary_intertwines
      (n := n) (k := k) lam)
    (weightedExteriorActionDifferential n lam k f)
  have hsecond := congrArg (rootBracketCoboundary r n k)
    (LinearMap.congr_fun
      (rootJointHarmonicPolynomialInclusion_action_intertwines
        (n := n) (k := k) lam) f)
  have hthird := LinearMap.congr_fun
    (rootJointHarmonicPolynomialInclusion_action_intertwines
      (n := n) (k := k + 1) lam)
    (weightedRootBracketCoboundary n lam (k + 1) f)
  have hfourth := congrArg (rootActionBoundary r n (k + 1))
    (LinearMap.congr_fun
      (rootJointHarmonicPolynomialInclusion_bracketCoboundary_intertwines
        (n := n) (k := k + 1) lam) f)
  change
    rootJointHarmonicPolynomialInclusion n lam (k + 1)
        (weightedRootBracketCoboundary n lam k
          (weightedExteriorActionDifferential n lam k f) +
          weightedExteriorActionDifferential n lam (k + 1)
            (weightedRootBracketCoboundary n lam (k + 1) f)) =
      rootBracketCoboundary r n k
          (rootActionBoundary r n k
            (rootJointHarmonicPolynomialInclusion n lam (k + 1) f)) +
        rootActionBoundary r n (k + 1)
          (rootBracketCoboundary r n (k + 1)
            (rootJointHarmonicPolynomialInclusion n lam (k + 1) f))
  rw [map_add]
  exact congrArg₂ (· + ·) (hfirst.trans hsecond) (hthird.trans hfourth)

end

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 500000

open scoped BigOperators
open MetricCodes.Spherical.HigherHarmonicYoung

theorem rootStructureConstant_output_eq_right_zero {r : ℕ}
    (γ α : PositiveRoot r) : rootStructureConstant γ α α = 0 := by
  by_contra h
  rcases (rootStructureConstant_ne_zero_iff γ α α).mp h with
    ⟨hjoin, hout⟩ | ⟨hjoin, hout⟩
  · have hsecond : α.val.2 = γ.val.2 := by
      simpa using congrArg
        (fun z : Fin (r + 1) × Fin (r + 1) => z.2) hout
    have hγ := γ.property
    omega
  · have hfirst : α.val.1 = γ.val.1 := by
      simpa using congrArg
        (fun z : Fin (r + 1) × Fin (r + 1) => z.1) hout
    have hγ := γ.property
    omega

theorem fullRootExteriorPolynomialAction_orderedBracketCoboundary_commute
    {r n : ℕ} (γ : PositiveRoot r) :
    fullRootExteriorPolynomialAction r n γ *
        actualOrderedRootBracketCoboundary
          (M := PolynomialSpace r n) (r := r) =
      actualOrderedRootBracketCoboundary
          (M := PolynomialSpace r n) (r := r) *
        fullRootExteriorPolynomialAction r n γ := by
  classical
  unfold actualOrderedRootBracketCoboundary
    actualExteriorRootBracketCoboundary
  simp_rw [mul_smul_comm, smul_mul_assoc,
    Finset.mul_sum, Finset.sum_mul]
  apply congrArg (fun z => ((2 : ℝ)⁻¹) • z)
  apply Finset.sum_congr rfl
  intro α _
  apply Finset.sum_congr rfl
  intro β _
  apply Finset.sum_congr rfl
  intro δ _
  rw [mul_smul_comm, smul_mul_assoc]
  apply congrArg (fun z => rootStructureConstant α β δ • z)
  have hα := fullRootExteriorPolynomialAction_creation_commute
    (n := n) γ α
  have hβ := fullRootExteriorPolynomialAction_creation_commute
    (n := n) γ β
  have hδ := fullRootExteriorPolynomialAction_contraction_commute
    (n := n) γ δ
  calc
    _ = (fullRootExteriorPolynomialAction r n γ *
          actualExteriorRootCreation (PolynomialSpace r n) α) *
        (actualExteriorRootCreation (PolynomialSpace r n) β *
          actualExteriorRootContraction (PolynomialSpace r n) δ) := by
          noncomm_ring
    _ = (actualExteriorRootCreation (PolynomialSpace r n) α *
          fullRootExteriorPolynomialAction r n γ) *
        (actualExteriorRootCreation (PolynomialSpace r n) β *
          actualExteriorRootContraction (PolynomialSpace r n) δ) := by
          rw [hα]
    _ = actualExteriorRootCreation (PolynomialSpace r n) α *
        (fullRootExteriorPolynomialAction r n γ *
          actualExteriorRootCreation (PolynomialSpace r n) β) *
          actualExteriorRootContraction (PolynomialSpace r n) δ := by
          noncomm_ring
    _ = actualExteriorRootCreation (PolynomialSpace r n) α *
        (actualExteriorRootCreation (PolynomialSpace r n) β *
          fullRootExteriorPolynomialAction r n γ) *
          actualExteriorRootContraction (PolynomialSpace r n) δ := by
          rw [hβ]
    _ = actualExteriorRootCreation (PolynomialSpace r n) α *
        actualExteriorRootCreation (PolynomialSpace r n) β *
        (fullRootExteriorPolynomialAction r n γ *
          actualExteriorRootContraction (PolynomialSpace r n) δ) := by
          noncomm_ring
    _ = actualExteriorRootCreation (PolynomialSpace r n) α *
        actualExteriorRootCreation (PolynomialSpace r n) β *
        (actualExteriorRootContraction (PolynomialSpace r n) δ *
          fullRootExteriorPolynomialAction r n γ) := by
          rw [hδ]
    _ = _ := by noncomm_ring

def fullRootExteriorLowerRootStructureIncidence (r n : ℕ) :
    Module.End ℝ (FullRootExteriorPolynomialChain r n) :=
  ∑ α : PositiveRoot r, ∑ β : PositiveRoot r, ∑ γ : PositiveRoot r,
    rootStructureConstant γ α β •
      (fullRootExteriorPolynomialAction r n γ *
        (actualExteriorRootCreation (PolynomialSpace r n) α *
          actualExteriorRootContraction (PolynomialSpace r n) β))

theorem fullRootExteriorAction_orderedBracketCoboundary_anticommute
    {r n : ℕ} :
    fullRootExteriorAction r n *
          actualOrderedRootBracketCoboundary
            (M := PolynomialSpace r n) (r := r) +
        actualOrderedRootBracketCoboundary
            (M := PolynomialSpace r n) (r := r) *
          fullRootExteriorAction r n =
      fullRootExteriorLowerRootStructureIncidence r n := by
  classical
  unfold fullRootExteriorAction fullRootExteriorActionAtom
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  calc
    _ = ∑ γ : PositiveRoot r,
          fullRootExteriorPolynomialAction r n γ *
            (actualExteriorRootContraction (PolynomialSpace r n) γ *
              actualOrderedRootBracketCoboundary
                (M := PolynomialSpace r n) (r := r) +
              actualOrderedRootBracketCoboundary
                (M := PolynomialSpace r n) (r := r) *
                actualExteriorRootContraction (PolynomialSpace r n) γ) := by
          apply Finset.sum_congr rfl
          intro γ _
          have hcomm :=
            fullRootExteriorPolynomialAction_orderedBracketCoboundary_commute
              (n := n) γ
          calc
            _ = fullRootExteriorPolynomialAction r n γ *
                  actualExteriorRootContraction (PolynomialSpace r n) γ *
                    actualOrderedRootBracketCoboundary
                      (M := PolynomialSpace r n) (r := r) +
                (actualOrderedRootBracketCoboundary
                    (M := PolynomialSpace r n) (r := r) *
                  fullRootExteriorPolynomialAction r n γ) *
                    actualExteriorRootContraction (PolynomialSpace r n) γ := by
                  apply congrArg₂ (· + ·) rfl
                  exact (mul_assoc _ _ _).symm
            _ = fullRootExteriorPolynomialAction r n γ *
                  actualExteriorRootContraction (PolynomialSpace r n) γ *
                    actualOrderedRootBracketCoboundary
                      (M := PolynomialSpace r n) (r := r) +
                fullRootExteriorPolynomialAction r n γ *
                  actualOrderedRootBracketCoboundary
                    (M := PolynomialSpace r n) (r := r) *
                    actualExteriorRootContraction (PolynomialSpace r n) γ := by
                  rw [← hcomm]
            _ = _ := by noncomm_ring
    _ = ∑ γ : PositiveRoot r, ∑ α : PositiveRoot r,
          ∑ β : PositiveRoot r,
            rootStructureConstant γ α β •
              (fullRootExteriorPolynomialAction r n γ *
                (actualExteriorRootCreation (PolynomialSpace r n) α *
                  actualExteriorRootContraction (PolynomialSpace r n) β)) := by
          apply Finset.sum_congr rfl
          intro γ _
          rw [actualExteriorRootContraction_orderedBracketCoboundary_anticommute]
          simp_rw [Finset.mul_sum, mul_smul_comm]
    _ = fullRootExteriorLowerRootStructureIncidence r n := by
          unfold fullRootExteriorLowerRootStructureIncidence
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro α _
          rw [Finset.sum_comm]

end

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 500000

open scoped BigOperators
open MetricCodes.Spherical.HigherHarmonicYoung

section LowerStructureAtom

local instance positiveRootLowerIncidenceDecidableEq (r : ℕ) :
    DecidableEq (PositiveRoot r) :=
  (positiveRootLinearOrder r).toDecidableEq

end LowerStructureAtom

theorem rootJointHarmonicActionLowerRootStructureCross_apply_coe
    {r n k : ℕ} (lam : Fin (r + 1) → ℕ)
    (f : RootJointHarmonicChain n lam k)
    (S : AdmissibleRootWedge lam k) :
    (((rootJointHarmonicActionLowerRootStructureCross n lam k f S).val :
      youngMultihomogeneousSubmodule n (rootWedgeWeight lam S)) :
      PolynomialSpace r n) =
      ∑ α : PositiveRoot r,
        if hα : α ∈ S.val.val then
          ∑ β : PositiveRoot r,
            if hβ : β ∈ S.val.val then 0
            else if hadm : ∀ i,
                0 ≤ signedRootWeight lam (insert β (S.val.val.erase α)) i then
              ∑ γ : PositiveRoot r,
                if hγ : rootStructureConstant α γ β = 0 then 0
                else (rootSwapExteriorHodgeSign S α β *
                    rootStructureConstant α γ β) •
                  polarization r n (positiveRootSecond γ) (positiveRootFirst γ)
                    ((f (rootAdmissibleSwap lam S α β hα hβ hadm)).val :
                      PolynomialSpace r n)
            else 0
        else 0 := by
  classical
  rw [rootJointHarmonicActionLowerRootStructureCross_apply]
  simp only [Submodule.coe_sum]
  apply Finset.sum_congr rfl
  intro α _
  split_ifs with hα
  · simp only [Submodule.coe_sum]
    apply Finset.sum_congr rfl
    intro β _
    split_ifs with hβ hadm
    · simp
    · simp only [Submodule.coe_sum]
      apply Finset.sum_congr rfl
      intro γ _
      split_ifs with hγ
      · simp
      · simp only [Submodule.coe_smul]
        rw [rootSwapLowerStructureEdge_coe]
    · simp
  · simp

end

noncomputable section

set_option autoImplicit false

open scoped BigOperators

theorem rootVectorBracket_single_rootBracket
    {r : ℕ} (α β γ : PositiveRoot r) :
    rootVectorBracket (Finsupp.single α (1 : ℝ)) (rootBracket β γ) =
      ∑ δ : PositiveRoot r,
        rootStructureConstant β γ δ • rootBracket α δ := by
  classical
  simp [rootVectorBracket, rootBracket, map_sum, map_smul]

theorem rootStructureConstant_jacobi
    {r : ℕ} (α β γ ε : PositiveRoot r) :
    (∑ δ : PositiveRoot r,
        rootStructureConstant β γ δ * rootStructureConstant α δ ε) +
      (∑ δ : PositiveRoot r,
        rootStructureConstant γ α δ * rootStructureConstant β δ ε) +
      (∑ δ : PositiveRoot r,
        rootStructureConstant α β δ * rootStructureConstant γ δ ε) = 0 := by
  have h := rootVectorBracket_jacobi
    (Finsupp.single α (1 : ℝ))
    (Finsupp.single β (1 : ℝ))
    (Finsupp.single γ (1 : ℝ))
  simp only [rootVectorBracket_single_single, one_mul, one_smul] at h
  simp only [rootVectorBracket_single_rootBracket] at h
  have hcoeff := congrArg (fun z : RootVector r => z ε) h
  simpa [Finset.sum_apply, Finsupp.smul_apply, rootBracket_apply] using hcoeff

theorem actualExteriorRootCreation_anticommute
    {ι M : Type*} [LinearOrder ι]
    [AddCommGroup M] [Module ℝ M]
    (a b : ι) :
    actualExteriorRootCreation M a * actualExteriorRootCreation M b +
      actualExteriorRootCreation M b * actualExteriorRootCreation M a = 0 := by
  classical
  ext f S
  change
    actualExteriorRootCreation M a
        (actualExteriorRootCreation M b f) S +
      actualExteriorRootCreation M b
        (actualExteriorRootCreation M a f) S = 0
  by_cases hab : a = b
  · subst b
    by_cases ha : a ∈ S <;>
      simp [actualExteriorRootCreation_apply, ha]
  · have hba : b ≠ a := Ne.symm hab
    by_cases ha : a ∈ S
    · by_cases hb : b ∈ S
      · have hbErase : b ∈ S.erase a := by simp [hb, hba]
        have haErase : a ∈ S.erase b := by simp [ha, hab]
        have hsign := realExteriorRootSign_erase_anticommute S ha hb hab
        have hset : (S.erase a).erase b = (S.erase b).erase a :=
          Finset.erase_right_comm
        simp only [actualExteriorRootCreation_apply, ha, hb,
          hbErase, haErase, ↓reduceIte, smul_smul]
        rw [hset, hsign, neg_smul]
        exact neg_add_cancel _
      · simp [actualExteriorRootCreation_apply, ha, hb]
    · simp [actualExteriorRootCreation_apply, ha,
        Finset.mem_erase, hba]

end

noncomputable section

set_option autoImplicit false

variable {ι M : Type*} [LinearOrder ι]
variable [AddCommGroup M] [Module ℝ M]

private theorem cubicExteriorExpansion_metriccodes2_a978fd60 {R : Type*} [Ring R]
    (G B A Z F D : R) :
    (G * (B * A)) * (Z * (F * D)) +
      (Z * (F * D)) * (G * (B * A)) =
      G * B * (A * Z + Z * A) * F * D -
      G * (B * Z + Z * B) * A * F * D +
      Z * F * (D * G + G * D) * B * A -
      Z * (F * G + G * F) * D * B * A +
      (G * Z + Z * G) * B * A * F * D +
      Z * G *
        (F * (D * B + B * D) * A -
          (F * B + B * F) * D * A +
          B * F * (D * A + A * D) -
          B * (F * A + A * F) * D) := by
  noncomm_ring

theorem actualExteriorRootCreation_contraction_contraction_cubic_anticommute
    (α β γ δ ε ζ : ι) :
    (actualExteriorRootCreation M γ *
        (actualExteriorRootContraction M β *
          actualExteriorRootContraction M α)) *
      (actualExteriorRootCreation M ζ *
        (actualExteriorRootContraction M ε *
          actualExteriorRootContraction M δ)) +
      (actualExteriorRootCreation M ζ *
        (actualExteriorRootContraction M ε *
          actualExteriorRootContraction M δ)) *
        (actualExteriorRootCreation M γ *
          (actualExteriorRootContraction M β *
            actualExteriorRootContraction M α)) =
      (if α = ζ then
        actualExteriorRootCreation M γ *
          (actualExteriorRootContraction M β *
            (actualExteriorRootContraction M ε *
              actualExteriorRootContraction M δ)) else 0) -
      (if β = ζ then
        actualExteriorRootCreation M γ *
          (actualExteriorRootContraction M α *
            (actualExteriorRootContraction M ε *
              actualExteriorRootContraction M δ)) else 0) +
      (if δ = γ then
        actualExteriorRootCreation M ζ *
          (actualExteriorRootContraction M ε *
            (actualExteriorRootContraction M β *
              actualExteriorRootContraction M α)) else 0) -
      (if ε = γ then
        actualExteriorRootCreation M ζ *
          (actualExteriorRootContraction M δ *
            (actualExteriorRootContraction M β *
              actualExteriorRootContraction M α)) else 0) := by
  let G : Module.End ℝ (Finset ι → M) := actualExteriorRootCreation M γ
  let B : Module.End ℝ (Finset ι → M) := actualExteriorRootContraction M β
  let A : Module.End ℝ (Finset ι → M) := actualExteriorRootContraction M α
  let Z : Module.End ℝ (Finset ι → M) := actualExteriorRootCreation M ζ
  let F : Module.End ℝ (Finset ι → M) := actualExteriorRootContraction M ε
  let D : Module.End ℝ (Finset ι → M) := actualExteriorRootContraction M δ
  change
    (G * (B * A)) * (Z * (F * D)) +
      (Z * (F * D)) * (G * (B * A)) =
      (if α = ζ then G * (B * (F * D)) else 0) -
      (if β = ζ then G * (A * (F * D)) else 0) +
      (if δ = γ then Z * (F * (B * A)) else 0) -
      (if ε = γ then Z * (D * (B * A)) else 0)
  have hαζ : A * Z + Z * A = if α = ζ then 1 else 0 :=
    actualExteriorRootContraction_creation_anticommute (M := M) α ζ
  have hβζ : B * Z + Z * B = if β = ζ then 1 else 0 :=
    actualExteriorRootContraction_creation_anticommute (M := M) β ζ
  have hδγ : D * G + G * D = if δ = γ then 1 else 0 :=
    actualExteriorRootContraction_creation_anticommute (M := M) δ γ
  have hεγ : F * G + G * F = if ε = γ then 1 else 0 :=
    actualExteriorRootContraction_creation_anticommute (M := M) ε γ
  have hγζ : G * Z + Z * G = 0 :=
    actualExteriorRootCreation_anticommute (M := M) γ ζ
  have hδβ : D * B + B * D = 0 :=
    actualExteriorRootContraction_anticommute (M := M) δ β
  have hεβ : F * B + B * F = 0 :=
    actualExteriorRootContraction_anticommute (M := M) ε β
  have hδα : D * A + A * D = 0 :=
    actualExteriorRootContraction_anticommute (M := M) δ α
  have hεα : F * A + A * F = 0 :=
    actualExteriorRootContraction_anticommute (M := M) ε α
  rw [cubicExteriorExpansion_metriccodes2_a978fd60, hαζ, hβζ, hδγ, hεγ,
    hγζ, hδβ, hεβ, hδα, hεα]
  split_ifs <;> simp <;> noncomm_ring

end

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 8000000

open scoped BigOperators
open MetricCodes.Spherical.HigherHarmonicYoung

theorem fullRootExteriorBracketAtom_swap
    {r n : ℕ} (α β γ : PositiveRoot r) :
    fullRootExteriorBracketAtom r n β α γ =
      -fullRootExteriorBracketAtom r n α β γ := by
  have h := actualExteriorRootContraction_anticommute
    (M := PolynomialSpace r n) α β
  have hswap :
      actualExteriorRootContraction (PolynomialSpace r n) α *
          actualExteriorRootContraction (PolynomialSpace r n) β =
        -(actualExteriorRootContraction (PolynomialSpace r n) β *
          actualExteriorRootContraction (PolynomialSpace r n) α) :=
    eq_neg_of_add_eq_zero_left h
  change
    actualExteriorRootCreation (PolynomialSpace r n) γ *
        (actualExteriorRootContraction (PolynomialSpace r n) α *
          actualExteriorRootContraction (PolynomialSpace r n) β) =
      -(actualExteriorRootCreation (PolynomialSpace r n) γ *
        (actualExteriorRootContraction (PolynomialSpace r n) β *
          actualExteriorRootContraction (PolynomialSpace r n) α))
  rw [hswap]
  exact LinearMap.comp_neg _ _

theorem fullRootExteriorBracket_weightedAtom_swap
    {r n : ℕ} (α β γ : PositiveRoot r) :
    rootStructureConstant β α γ •
        fullRootExteriorBracketAtom r n β α γ =
      rootStructureConstant α β γ •
        fullRootExteriorBracketAtom r n α β γ := by
  rw [rootStructureConstant_swap, fullRootExteriorBracketAtom_swap]
  simp

def fullRootExteriorBracketUnordered (r n : ℕ) :
    Module.End ℝ (FullRootExteriorPolynomialChain r n) :=
  ∑ α : PositiveRoot r, ∑ β : PositiveRoot r,
    ∑ γ : PositiveRoot r,
      rootStructureConstant α β γ •
        fullRootExteriorBracketAtom r n α β γ

theorem rootStructureConstant_eq_zero_of_incomparable
    {r : ℕ} (α β γ : PositiveRoot r)
    (hαβ : ¬ α < β) (hβα : ¬ β < α) :
    rootStructureConstant α β γ = 0 := by
  have hfirst : α.val.1 ≠ β.val.2 := by
    intro h
    apply hβα
    change β.val < α.val
    apply (Prod.lt_iff).2
    left
    constructor
    · simpa [h] using β.property
    · exact le_of_lt (by simpa [h] using α.property)
  have hsecond : β.val.1 ≠ α.val.2 := by
    intro h
    apply hαβ
    change α.val < β.val
    apply (Prod.lt_iff).2
    left
    constructor
    · simpa [h] using α.property
    · exact le_of_lt (by simpa [h] using β.property)
  simp [rootStructureConstant, hfirst, hsecond]

theorem fullRootExteriorBracketUnordered_eq_two_smul
    (r n : ℕ) :
    fullRootExteriorBracketUnordered r n =
      (2 : ℝ) • fullRootExteriorBracket r n := by
  classical
  let F : PositiveRoot r → PositiveRoot r →
      Module.End ℝ (FullRootExteriorPolynomialChain r n) :=
    fun α β => ∑ γ : PositiveRoot r,
      rootStructureConstant α β γ •
        fullRootExteriorBracketAtom r n α β γ
  have hswap : ∀ α β : PositiveRoot r, F β α = F α β := by
    intro α β
    dsimp [F]
    apply Finset.sum_congr rfl
    intro γ hγ
    exact fullRootExteriorBracket_weightedAtom_swap α β γ
  have hdiag : ∀ α : PositiveRoot r, F α α = 0 := by
    intro α
    dsimp [F]
    apply Finset.sum_eq_zero
    intro γ hγ
    have h := rootStructureConstant_swap α α γ
    have hz : rootStructureConstant α α γ = 0 := by linarith
    simp [hz]
  have hincomparable : ∀ α β : PositiveRoot r,
      (¬ α < β) → (¬ β < α) → F α β = 0 := by
    intro α β hαβ hβα
    dsimp [F]
    apply Finset.sum_eq_zero
    intro γ hγ
    simp [rootStructureConstant_eq_zero_of_incomparable α β γ hαβ hβα]
  change (∑ α : PositiveRoot r, ∑ β : PositiveRoot r, F α β) =
    (2 : ℝ) •
      (∑ α : PositiveRoot r, ∑ β : PositiveRoot r,
        if α < β then F α β else 0)
  have hsplit :
      (∑ α : PositiveRoot r, ∑ β : PositiveRoot r, F α β) =
        (∑ α : PositiveRoot r, ∑ β : PositiveRoot r,
          if α < β then F α β else 0) +
        (∑ α : PositiveRoot r, ∑ β : PositiveRoot r,
          if β < α then F α β else 0) := by
    simp_rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro α hα
    apply Finset.sum_congr rfl
    intro β hβ
    by_cases hab : α < β
    · have hnot : ¬ β < α := fun h => (lt_asymm hab h).elim
      simp [hab, hnot]
    · by_cases hba : β < α
      · simp [hab, hba]
      · simp [hab, hba, hincomparable α β hab hba]
  have hreverse :
      (∑ α : PositiveRoot r, ∑ β : PositiveRoot r,
        if β < α then F α β else 0) =
      (∑ α : PositiveRoot r, ∑ β : PositiveRoot r,
        if α < β then F α β else 0) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro α hα
    apply Finset.sum_congr rfl
    intro β hβ
    split_ifs with h
    · exact hswap α β
    · rfl
  rw [hsplit, hreverse]
  simp [two_smul]

end

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 8000000

open scoped BigOperators

attribute [local instance] Classical.propDecidable

variable {M : Type*} [AddCommGroup M] [Module ℝ M]

theorem rootExteriorCoboundaryAtom_swap
    {r : ℕ} (α β γ : PositiveRoot r) :
    actualExteriorRootCreation M β *
        (actualExteriorRootCreation M α *
          actualExteriorRootContraction M γ) =
      -(actualExteriorRootCreation M α *
        (actualExteriorRootCreation M β *
          actualExteriorRootContraction M γ)) := by
  have h := actualExteriorRootCreation_anticommute
    (M := M) α β
  have hswap :
      actualExteriorRootCreation M β *
          actualExteriorRootCreation M α =
        -(actualExteriorRootCreation M α *
          actualExteriorRootCreation M β) :=
    eq_neg_of_add_eq_zero_right h
  rw [← mul_assoc, hswap]
  change
    (-(actualExteriorRootCreation M α).comp
      (actualExteriorRootCreation M β)).comp
      (actualExteriorRootContraction M γ) = _
  rw [LinearMap.neg_comp]
  rfl

theorem rootExteriorCoboundary_weightedAtom_swap
    {r : ℕ} (α β γ : PositiveRoot r) :
    rootStructureConstant β α γ •
        (actualExteriorRootCreation M β *
          (actualExteriorRootCreation M α *
            actualExteriorRootContraction M γ)) =
      rootStructureConstant α β γ •
        (actualExteriorRootCreation M α *
          (actualExteriorRootCreation M β *
            actualExteriorRootContraction M γ)) := by
  rw [rootStructureConstant_swap, rootExteriorCoboundaryAtom_swap]
  simp

theorem actualExteriorRootBracketCoboundary_eq_two_ordered_sum
    {r : ℕ} :
    actualExteriorRootBracketCoboundary (M := M)
        (rootStructureConstant (r := r)) =
      (2 : ℝ) •
        (∑ α : PositiveRoot r, ∑ β : PositiveRoot r,
          if α < β then
            ∑ γ : PositiveRoot r,
              rootStructureConstant α β γ •
                (actualExteriorRootCreation M α *
                  (actualExteriorRootCreation M β *
                    actualExteriorRootContraction M γ))
          else 0) := by
  classical
  let F : PositiveRoot r → PositiveRoot r →
      Module.End ℝ (Finset (PositiveRoot r) → M) :=
    fun α β => ∑ γ : PositiveRoot r,
      rootStructureConstant α β γ •
        (actualExteriorRootCreation M α *
          (actualExteriorRootCreation M β *
            actualExteriorRootContraction M γ))
  have hswap : ∀ α β : PositiveRoot r, F β α = F α β := by
    intro α β
    dsimp [F]
    apply Finset.sum_congr rfl
    intro γ _
    exact rootExteriorCoboundary_weightedAtom_swap (M := M) α β γ
  have hincomparable : ∀ α β : PositiveRoot r,
      (¬ α < β) → (¬ β < α) → F α β = 0 := by
    intro α β hαβ hβα
    dsimp [F]
    apply Finset.sum_eq_zero
    intro γ _
    simp [rootStructureConstant_eq_zero_of_incomparable α β γ hαβ hβα]
  change (∑ α : PositiveRoot r, ∑ β : PositiveRoot r, F α β) =
    (2 : ℝ) •
      (∑ α : PositiveRoot r, ∑ β : PositiveRoot r,
        if α < β then F α β else 0)
  have hsplit :
      (∑ α : PositiveRoot r, ∑ β : PositiveRoot r, F α β) =
        (∑ α : PositiveRoot r, ∑ β : PositiveRoot r,
          if α < β then F α β else 0) +
        (∑ α : PositiveRoot r, ∑ β : PositiveRoot r,
          if β < α then F α β else 0) := by
    simp_rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro α _
    apply Finset.sum_congr rfl
    intro β _
    by_cases hab : α < β
    · have hnot : ¬ β < α := fun h => (lt_asymm hab h).elim
      simp [hab, hnot]
    · by_cases hba : β < α
      · simp [hab, hba]
      · simp [hab, hba, hincomparable α β hab hba]
  have hreverse :
      (∑ α : PositiveRoot r, ∑ β : PositiveRoot r,
        if β < α then F α β else 0) =
      (∑ α : PositiveRoot r, ∑ β : PositiveRoot r,
        if α < β then F α β else 0) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro α _
    apply Finset.sum_congr rfl
    intro β _
    split_ifs with h
    · exact hswap α β
    · rfl
  rw [hsplit, hreverse]
  simp [two_smul]

theorem actualOrderedRootBracketCoboundary_eq_ordered_sum
    {r : ℕ} :
    actualOrderedRootBracketCoboundary (M := M) (r := r) =
      ∑ α : PositiveRoot r, ∑ β : PositiveRoot r,
        if α < β then
          ∑ γ : PositiveRoot r,
            rootStructureConstant α β γ •
              (actualExteriorRootCreation M α *
                (actualExteriorRootCreation M β *
                  actualExteriorRootContraction M γ))
        else 0 := by
  unfold actualOrderedRootBracketCoboundary
  rw [actualExteriorRootBracketCoboundary_eq_two_ordered_sum,
    smul_smul]
  norm_num

theorem actualExteriorRootBracketCoboundary_zeroExtension_of_card_ne
    {r n k : ℕ} (f : RootPolynomialChain r n k)
    (S : Finset (PositiveRoot r)) (hS : S.card ≠ k + 1) :
    actualExteriorRootBracketCoboundary (M := PolynomialSpace r n)
      (rootStructureConstant (r := r))
      (rootPolynomialChainZeroExtension r n k f) S = 0 := by
  classical
  letI : DecidableEq (PositiveRoot r) :=
    (positiveRootLinearOrder r).toDecidableEq
  unfold actualExteriorRootBracketCoboundary
  simp only [LinearMap.sum_apply, LinearMap.smul_apply,
    Finset.sum_apply, Pi.smul_apply]
  apply Finset.sum_eq_zero
  intro α _
  apply Finset.sum_eq_zero
  intro β _
  apply Finset.sum_eq_zero
  intro γ _
  simp only [Module.End.mul_apply, actualExteriorRootCreation_apply,
    actualExteriorRootContraction_apply,
    rootPolynomialChainZeroExtension_apply]
  split_ifs with hα hβ hγ hcard <;> simp
  exfalso
  apply hS
  have hcarderaseα := Finset.card_erase_add_one hα
  have hcarderaseβ := Finset.card_erase_add_one hβ
  have hcardinsert :
      (insert γ ((S.erase α).erase β)).card =
        ((S.erase α).erase β).card + 1 := by
    exact Finset.card_insert_of_notMem hγ
  omega

theorem actualOrderedRootBracketCoboundary_zeroExtension_of_card_ne
    {r n k : ℕ} (f : RootPolynomialChain r n k)
    (S : Finset (PositiveRoot r)) (hS : S.card ≠ k + 1) :
    actualOrderedRootBracketCoboundary (M := PolynomialSpace r n) (r := r)
      (rootPolynomialChainZeroExtension r n k f) S = 0 := by
  unfold actualOrderedRootBracketCoboundary
  simp [actualExteriorRootBracketCoboundary_zeroExtension_of_card_ne f S hS]

theorem actualOrderedRootBracketCoboundary_zeroExtension_apply_of_single
    {r n k : ℕ} (f : RootPolynomialChain r n k)
    (S : RootWedge r (k + 1))
    (hsingle : ∀ (T : RootWedge r k) (p : PolynomialSpace r n),
      actualOrderedRootBracketCoboundary (M := PolynomialSpace r n) (r := r)
          (Pi.single T.val p) S.val =
        rootBracketBoundaryCoefficient S T • p) :
    actualOrderedRootBracketCoboundary (M := PolynomialSpace r n) (r := r)
        (rootPolynomialChainZeroExtension r n k f) S.val =
      rootBracketCoboundary r n k f S := by
  classical
  rw [rootPolynomialChainZeroExtension_eq_sum_single, map_sum,
    rootBracketCoboundary_apply]
  simp only [Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro T _
  exact hsingle T (f T)

end

noncomputable section

set_option autoImplicit false

private theorem rootOrderCode_lt_of_first_lt_metriccodes2_356f06be {r : ℕ}
    (α β : PositiveRoot r) (hfirst : α.val.1 < β.val.1) :
    positiveRootOrderCode α < positiveRootOrderCode β := by
  change (finProdFinEquiv α.val).val < (finProdFinEquiv β.val).val
  rw [finProdFinEquiv_apply_val, finProdFinEquiv_apply_val]
  have hfirst' : α.val.1.val < β.val.1.val := hfirst
  have hmul :
      (r + 1) * α.val.1.val + (r + 1) ≤
        (r + 1) * β.val.1.val := by
    simpa [Nat.mul_add] using
      Nat.mul_le_mul_left (r + 1) (Nat.succ_le_of_lt hfirst')
  have hbound : α.val.2.val < r + 1 := α.val.2.isLt
  omega

theorem positiveRootOrderCode_lt_iff_of_structureConstant_ne_zero
    {r : ℕ} (α β γ : PositiveRoot r)
    (h : rootStructureConstant α β γ ≠ 0) :
    positiveRootOrderCode α < positiveRootOrderCode β ↔ α < β := by
  rcases (rootStructureConstant_ne_zero_iff α β γ).mp h with
    ⟨hjoin, _⟩ | ⟨hjoin, _⟩
  · have hfirst : β.val.1 < α.val.1 := by
      rw [hjoin]
      exact β.property
    have hsecond : β.val.2 < α.val.2 := by
      rw [← hjoin]
      exact α.property
    have hcode : positiveRootOrderCode β < positiveRootOrderCode α :=
      rootOrderCode_lt_of_first_lt_metriccodes2_356f06be β α hfirst
    have hroot : β < α := by
      change β.val < α.val
      exact (Prod.lt_iff).2 (Or.inl ⟨hfirst, le_of_lt hsecond⟩)
    constructor
    · exact fun hbad => (not_lt_of_gt hcode hbad).elim
    · exact fun hbad => (not_lt_of_gt hroot hbad).elim
  · have hfirst : α.val.1 < β.val.1 := by
      rw [hjoin]
      exact α.property
    have hsecond : α.val.2 < β.val.2 := by
      rw [← hjoin]
      exact β.property
    have hcode : positiveRootOrderCode α < positiveRootOrderCode β :=
      rootOrderCode_lt_of_first_lt_metriccodes2_356f06be α β hfirst
    have hroot : α < β := by
      change α.val < β.val
      exact (Prod.lt_iff).2 (Or.inl ⟨hfirst, le_of_lt hsecond⟩)
    exact ⟨fun _ => hroot, fun _ => hcode⟩

end

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 9000000
set_option maxRecDepth 4000

open scoped BigOperators

attribute [local instance] Classical.propDecidable

open MetricCodes.Spherical.HigherHarmonicYoung

theorem fullRootExteriorActionAtom_mul_self_zero
    {r n : ℕ} (α : PositiveRoot r) :
    fullRootExteriorActionAtom r n α *
        fullRootExteriorActionAtom r n α = 0 := by
  let P := fullRootExteriorPolynomialAction r n α
  let C := actualExteriorRootContraction (PolynomialSpace r n) α
  have hcomm : P * C = C * P :=
    fullRootExteriorPolynomialAction_contraction_commute α α
  have hzero : C * C = 0 :=
    actualExteriorRootContraction_mul_self_zero α
  change (P * C) * (P * C) = 0
  calc
    (P * C) * (P * C) = P * (C * P) * C := by noncomm_ring
    _ = P * (P * C) * C := by rw [← hcomm]
    _ = P * P * (C * C) := by noncomm_ring
    _ = 0 := by rw [hzero]; simp

theorem fullRootExteriorActionAtom_pair
    {r n : ℕ} (α β : PositiveRoot r) :
    fullRootExteriorActionAtom r n α *
          fullRootExteriorActionAtom r n β +
        fullRootExteriorActionAtom r n β *
          fullRootExteriorActionAtom r n α =
      (fullRootExteriorPolynomialAction r n α *
        fullRootExteriorPolynomialAction r n β -
        fullRootExteriorPolynomialAction r n β *
          fullRootExteriorPolynomialAction r n α) *
        (actualExteriorRootContraction (PolynomialSpace r n) α *
          actualExteriorRootContraction (PolynomialSpace r n) β) := by
  let Pα := fullRootExteriorPolynomialAction r n α
  let Pβ := fullRootExteriorPolynomialAction r n β
  let Cα := actualExteriorRootContraction (PolynomialSpace r n) α
  let Cβ := actualExteriorRootContraction (PolynomialSpace r n) β
  have hαβ : Pβ * Cα = Cα * Pβ :=
    fullRootExteriorPolynomialAction_contraction_commute β α
  have hβα : Pα * Cβ = Cβ * Pα :=
    fullRootExteriorPolynomialAction_contraction_commute α β
  have hanti : Cα * Cβ + Cβ * Cα = 0 :=
    actualExteriorRootContraction_anticommute α β
  have hreverse : Cβ * Cα = -(Cα * Cβ) := by
    exact eq_neg_of_add_eq_zero_right hanti
  change
    (Pα * Cα) * (Pβ * Cβ) + (Pβ * Cβ) * (Pα * Cα) =
      (Pα * Pβ - Pβ * Pα) * (Cα * Cβ)
  have hfirst :
      (Pα * Cα) * (Pβ * Cβ) =
        (Pα * Pβ) * (Cα * Cβ) := by
    calc
      _ = Pα * (Cα * Pβ) * Cβ := by noncomm_ring
      _ = Pα * (Pβ * Cα) * Cβ := by rw [← hαβ]
      _ = _ := by noncomm_ring
  have hsecond :
      (Pβ * Cβ) * (Pα * Cα) =
        (Pβ * Pα) * (Cβ * Cα) := by
    calc
      _ = Pβ * (Cβ * Pα) * Cα := by noncomm_ring
      _ = Pβ * (Pα * Cβ) * Cα := by rw [← hβα]
      _ = _ := by noncomm_ring
  rw [hfirst, hsecond, hreverse, sub_mul]
  apply LinearMap.ext
  intro f
  funext S
  simp [Module.End.mul_apply, sub_eq_add_neg]

theorem fullRootExteriorAction_square_eq_unordered_structureConstants
    (r n : ℕ) :
    fullRootExteriorAction r n * fullRootExteriorAction r n =
      ∑ α : PositiveRoot r, ∑ β : PositiveRoot r,
        if positiveRootOrderCode α < positiveRootOrderCode β then
          ∑ γ : PositiveRoot r,
            rootStructureConstant α β γ •
              (fullRootExteriorPolynomialAction r n γ *
                (actualExteriorRootContraction (PolynomialSpace r n) α *
                  actualExteriorRootContraction (PolynomialSpace r n) β))
        else 0 := by
  classical
  have hcode : Function.Injective (positiveRootOrderCode (r := r)) := by
    intro α β h
    exact Subtype.ext
      ((finProdFinEquiv (m := r + 1) (n := r + 1)).injective h)
  unfold fullRootExteriorAction
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  calc
    (∑ α : PositiveRoot r, ∑ β : PositiveRoot r,
        fullRootExteriorActionAtom r n α *
          fullRootExteriorActionAtom r n β) =
      ∑ α : PositiveRoot r, ∑ β : PositiveRoot r,
        if α = β then 0
        else fullRootExteriorActionAtom r n α *
          fullRootExteriorActionAtom r n β := by
      apply Finset.sum_congr rfl
      intro α _
      apply Finset.sum_congr rfl
      intro β _
      split_ifs with h
      · subst β
        exact fullRootExteriorActionAtom_mul_self_zero α
      · rfl
    _ = ∑ α : PositiveRoot r, ∑ β : PositiveRoot r,
        if positiveRootOrderCode α < positiveRootOrderCode β then
          fullRootExteriorActionAtom r n α *
            fullRootExteriorActionAtom r n β +
          fullRootExteriorActionAtom r n β *
            fullRootExteriorActionAtom r n α
        else 0 :=
      sum_offDiagonal_eq_sum_orderedPairs
        (positiveRootOrderCode (r := r)) hcode
        (fun α β => fullRootExteriorActionAtom r n α *
          fullRootExteriorActionAtom r n β)
    _ = ∑ α : PositiveRoot r, ∑ β : PositiveRoot r,
        if positiveRootOrderCode α < positiveRootOrderCode β then
          ∑ γ : PositiveRoot r,
            rootStructureConstant α β γ •
              (fullRootExteriorPolynomialAction r n γ *
                (actualExteriorRootContraction (PolynomialSpace r n) α *
                  actualExteriorRootContraction (PolynomialSpace r n) β))
        else 0 := by
      apply Finset.sum_congr rfl
      intro α _
      apply Finset.sum_congr rfl
      intro β _
      split_ifs with h
      · rw [fullRootExteriorActionAtom_pair α β,
          fullRootExteriorPolynomialAction_commutator α β,
          Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro γ _
        rw [smul_mul_assoc]
      · rfl

theorem fullRootExteriorPolynomialAction_bracketAtom_commute
    {r n : ℕ} (δ α β γ : PositiveRoot r) :
    fullRootExteriorPolynomialAction r n δ *
        fullRootExteriorBracketAtom r n α β γ =
      fullRootExteriorBracketAtom r n α β γ *
        fullRootExteriorPolynomialAction r n δ := by
  let P := fullRootExteriorPolynomialAction r n δ
  let E := actualExteriorRootCreation (PolynomialSpace r n) γ
  let Cβ := actualExteriorRootContraction (PolynomialSpace r n) β
  let Cα := actualExteriorRootContraction (PolynomialSpace r n) α
  have hE : P * E = E * P :=
    fullRootExteriorPolynomialAction_creation_commute δ γ
  have hβ : P * Cβ = Cβ * P :=
    fullRootExteriorPolynomialAction_contraction_commute δ β
  have hα : P * Cα = Cα * P :=
    fullRootExteriorPolynomialAction_contraction_commute δ α
  change P * (E * (Cβ * Cα)) = (E * (Cβ * Cα)) * P
  calc
    P * (E * (Cβ * Cα)) = (P * E) * (Cβ * Cα) := by noncomm_ring
    _ = (E * P) * (Cβ * Cα) := by rw [hE]
    _ = E * (P * Cβ) * Cα := by noncomm_ring
    _ = E * (Cβ * P) * Cα := by rw [hβ]
    _ = E * Cβ * (P * Cα) := by noncomm_ring
    _ = E * Cβ * (Cα * P) := by rw [hα]
    _ = (E * (Cβ * Cα)) * P := by noncomm_ring

theorem fullRootExteriorActionAtom_bracketAtom_anticommute
    {r n : ℕ} (δ α β γ : PositiveRoot r) :
    fullRootExteriorActionAtom r n δ *
          fullRootExteriorBracketAtom r n α β γ +
        fullRootExteriorBracketAtom r n α β γ *
          fullRootExteriorActionAtom r n δ =
      if δ = γ then
        fullRootExteriorPolynomialAction r n γ *
          (actualExteriorRootContraction (PolynomialSpace r n) β *
            actualExteriorRootContraction (PolynomialSpace r n) α)
      else 0 := by
  classical
  let P := fullRootExteriorPolynomialAction r n δ
  let C := actualExteriorRootContraction (PolynomialSpace r n) δ
  let J := fullRootExteriorBracketAtom r n α β γ
  let Cβ := actualExteriorRootContraction (PolynomialSpace r n) β
  let Cα := actualExteriorRootContraction (PolynomialSpace r n) α
  have hcomm : P * J = J * P :=
    fullRootExteriorPolynomialAction_bracketAtom_commute δ α β γ
  have hcar : C * J + J * C =
      if δ = γ then Cβ * Cα else 0 := by
    by_cases h : δ = γ
    · subst γ
      simpa [C, J, Cβ, Cα, fullRootExteriorBracketAtom] using
        (actualExteriorRootContraction_creation_contraction_contraction_anticommute
          (M := PolynomialSpace r n) δ δ β α)
    · simpa [h, C, J, Cβ, Cα, fullRootExteriorBracketAtom] using
        (actualExteriorRootContraction_creation_contraction_contraction_anticommute
          (M := PolynomialSpace r n) δ γ β α)
  change
    (P * C) * J + J * (P * C) =
      if δ = γ then
        fullRootExteriorPolynomialAction r n γ * (Cβ * Cα) else 0
  calc
    (P * C) * J + J * (P * C) =
        P * (C * J) + (J * P) * C := by noncomm_ring
    _ = P * (C * J) + (P * J) * C := by rw [← hcomm]
    _ = P * (C * J + J * C) := by noncomm_ring
    _ = P * (if δ = γ then Cβ * Cα else 0) := by rw [hcar]
    _ = _ := by split_ifs with h <;> simp [h, P]

theorem fullRootExteriorAction_bracketAtom_anticommute
    {r n : ℕ} (α β γ : PositiveRoot r) :
    fullRootExteriorAction r n * fullRootExteriorBracketAtom r n α β γ +
        fullRootExteriorBracketAtom r n α β γ * fullRootExteriorAction r n =
      fullRootExteriorPolynomialAction r n γ *
        (actualExteriorRootContraction (PolynomialSpace r n) β *
          actualExteriorRootContraction (PolynomialSpace r n) α) := by
  classical
  unfold fullRootExteriorAction
  rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  simp_rw [fullRootExteriorActionAtom_bracketAtom_anticommute]
  simp

theorem fullRootExteriorAction_bracket_anticommute
    (r n : ℕ) :
    fullRootExteriorAction r n * fullRootExteriorBracket r n +
        fullRootExteriorBracket r n * fullRootExteriorAction r n =
      ∑ α : PositiveRoot r, ∑ β : PositiveRoot r,
        if α < β then
          ∑ γ : PositiveRoot r,
            rootStructureConstant α β γ •
              (fullRootExteriorPolynomialAction r n γ *
                (actualExteriorRootContraction (PolynomialSpace r n) β *
                  actualExteriorRootContraction (PolynomialSpace r n) α))
        else 0 := by
  classical
  unfold fullRootExteriorBracket
  simp only [Finset.mul_sum, Finset.sum_mul, mul_ite, ite_mul,
    mul_zero, zero_mul, mul_smul_comm, smul_mul_assoc]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro α _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro β _
  split_ifs with hαβ
  · rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro γ _
    rw [← smul_add, fullRootExteriorAction_bracketAtom_anticommute]
  · simp

theorem fullRootExteriorAction_square_add_mixed_eq_zero
    (r n : ℕ) :
    fullRootExteriorAction r n * fullRootExteriorAction r n +
        fullRootExteriorAction r n * fullRootExteriorBracket r n +
        fullRootExteriorBracket r n * fullRootExteriorAction r n = 0 := by
  classical
  rw [show fullRootExteriorAction r n * fullRootExteriorAction r n +
        fullRootExteriorAction r n * fullRootExteriorBracket r n +
        fullRootExteriorBracket r n * fullRootExteriorAction r n =
      fullRootExteriorAction r n * fullRootExteriorAction r n +
        (fullRootExteriorAction r n * fullRootExteriorBracket r n +
          fullRootExteriorBracket r n * fullRootExteriorAction r n)
      by abel]
  rw [fullRootExteriorAction_square_eq_unordered_structureConstants,
    fullRootExteriorAction_bracket_anticommute,
    ← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro α _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro β _
  by_cases hcode : positiveRootOrderCode α < positiveRootOrderCode β
  · by_cases hproduct : α < β
    · simp only [hcode, hproduct, ↓reduceIte]
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_eq_zero
      intro γ _
      rw [← smul_add, ← mul_add,
        actualExteriorRootContraction_anticommute]
      simp
    · simp only [hcode, hproduct, ↓reduceIte, add_zero]
      apply Finset.sum_eq_zero
      intro γ _
      have hconstant : rootStructureConstant α β γ = 0 := by
        by_contra hnonzero
        exact hproduct
          ((positiveRootOrderCode_lt_iff_of_structureConstant_ne_zero
            α β γ hnonzero).mp hcode)
      simp [hconstant]
  · by_cases hproduct : α < β
    · simp only [hcode, hproduct, ↓reduceIte, zero_add]
      apply Finset.sum_eq_zero
      intro γ _
      have hconstant : rootStructureConstant α β γ = 0 := by
        by_contra hnonzero
        exact hcode
          ((positiveRootOrderCode_lt_iff_of_structureConstant_ne_zero
            α β γ hnonzero).mpr hproduct)
      simp [hconstant]
    · simp [hcode, hproduct]

end

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 8000000

open scoped BigOperators
open MetricCodes.Spherical.HigherHarmonicYoung

local instance positiveRootExteriorBridgeDecidableEq (r : ℕ) :
    DecidableEq (PositiveRoot r) :=
  (positiveRootLinearOrder r).toDecidableEq

theorem fullRootExteriorBracketAtom_single_apply
    {r n k : ℕ} (S : RootWedge r (k + 1)) (T : RootWedge r k)
    (α β γ : PositiveRoot r) (p : PolynomialSpace r n) :
    fullRootExteriorBracketAtom r n α β γ
        (Pi.single S.val p) T.val =
      if α ∈ S.val ∧ β ∈ S.val.erase α ∧
          γ ∉ (S.val.erase α).erase β ∧
          T.val = insert γ ((S.val.erase α).erase β) then
        (realExteriorRootSign S.val α *
          realExteriorRootSign (S.val.erase α) β *
          realExteriorRootSign T.val γ) • p
      else 0 := by
  classical
  have hsupport := rootExteriorBracketAtom_support_iff
    S.val T.val α β γ
  simp only [fullRootExteriorBracketAtom, Module.End.mul_apply,
    actualExteriorRootCreation_apply, actualExteriorRootContraction_apply,
    Pi.single_apply]
  by_cases hγ : γ ∈ T.val
  · by_cases hβ : β ∈ T.val.erase γ
    · have hnot : ¬ (α ∈ S.val ∧ β ∈ S.val.erase α ∧
          γ ∉ (S.val.erase α).erase β ∧
          T.val = insert γ ((S.val.erase α).erase β)) := by
        intro h
        exact (hsupport.mpr h).2.1 hβ
      rw [if_neg hnot]
      simp only [hγ, hβ, if_true, if_false, smul_zero]
    · by_cases hα : α ∈ insert β (T.val.erase γ)
      · have hnot : ¬ (α ∈ S.val ∧ β ∈ S.val.erase α ∧
            γ ∉ (S.val.erase α).erase β ∧
            T.val = insert γ ((S.val.erase α).erase β)) := by
          intro h
          exact (hsupport.mpr h).2.2.1 hα
        rw [if_neg hnot]
        simp only [hγ, hβ, hα, if_true, if_false, smul_zero]
      · by_cases hW : insert α (insert β (T.val.erase γ)) = S.val
        · have hsrc : α ∈ S.val ∧ β ∈ S.val.erase α ∧
              γ ∉ (S.val.erase α).erase β ∧
              T.val = insert γ ((S.val.erase α).erase β) :=
            hsupport.mp ⟨hγ, hβ, hα, hW⟩
          have hSα : S.val.erase α = insert β (T.val.erase γ) := by
            rw [← hW, Finset.erase_insert hα]
          rw [if_pos hsrc]
          simp only [hγ, hβ, hα, hW, if_true, if_false,
            smul_zero]
          rw [hSα, ← hW]
          simp only [smul_smul]
          congr 1
          ring
        · have hnot : ¬ (α ∈ S.val ∧ β ∈ S.val.erase α ∧
              γ ∉ (S.val.erase α).erase β ∧
              T.val = insert γ ((S.val.erase α).erase β)) := by
            intro h
            exact hW (hsupport.mpr h).2.2.2
          rw [if_neg hnot]
          simp only [hγ, hβ, hα, hW, if_true, if_false,
            smul_zero]
  · have hnot : ¬ (α ∈ S.val ∧ β ∈ S.val.erase α ∧
        γ ∉ (S.val.erase α).erase β ∧
        T.val = insert γ ((S.val.erase α).erase β)) := by
      intro h
      exact hγ (hsupport.mpr h).1
    rw [if_neg hnot]
    simp only [hγ, if_false]

theorem fullRootExteriorBracket_single_apply
    {r n k : ℕ} (S : RootWedge r (k + 1)) (T : RootWedge r k)
    (p : PolynomialSpace r n) :
    fullRootExteriorBracket r n (Pi.single S.val p) T.val =
      rootBracketBoundaryCoefficient S T • p := by
  classical
  unfold fullRootExteriorBracket
  simp only [LinearMap.sum_apply, Finset.sum_apply, ite_apply, apply_ite,
    LinearMap.zero_apply, Pi.zero_apply, LinearMap.smul_apply,
    Pi.smul_apply]
  simp_rw [fullRootExteriorBracketAtom_single_apply]
  unfold rootBracketBoundaryCoefficient
  simp_rw [Finset.sum_smul, ite_smul, zero_smul, smul_ite,
    smul_zero, smul_smul]
  have houtα : ∀ α ∈ (Finset.univ : Finset (PositiveRoot r)),
      α ∉ S.val →
      (∑ β : PositiveRoot r,
        if α < β then
          ∑ γ : PositiveRoot r,
            if α ∈ S.val ∧ β ∈ S.val.erase α ∧
                γ ∉ (S.val.erase α).erase β ∧
                T.val = insert γ ((S.val.erase α).erase β) then
              (rootStructureConstant α β γ *
                (realExteriorRootSign S.val α *
                  realExteriorRootSign (S.val.erase α) β *
                  realExteriorRootSign T.val γ)) • p
            else 0
        else 0) = 0 := by
    intro α _ hα
    simp [hα]
  rw [← Finset.sum_subset (Finset.subset_univ S.val) houtα]
  apply Finset.sum_congr rfl
  intro α hα
  have houtβ : ∀ β ∈ (Finset.univ : Finset (PositiveRoot r)),
      β ∉ S.val.erase α →
      (if α < β then
        ∑ γ : PositiveRoot r,
          if α ∈ S.val ∧ β ∈ S.val.erase α ∧
              γ ∉ (S.val.erase α).erase β ∧
              T.val = insert γ ((S.val.erase α).erase β) then
            (rootStructureConstant α β γ *
              (realExteriorRootSign S.val α *
                realExteriorRootSign (S.val.erase α) β *
                realExteriorRootSign T.val γ)) • p
          else 0
      else 0) = 0 := by
    intro β _ hβ
    simp [hβ]
  rw [← Finset.sum_subset (Finset.subset_univ (S.val.erase α)) houtβ]
  apply Finset.sum_congr (by ext β; simp)
  intro β hβ
  split_ifs with hlt
  · rw [Finset.sum_smul]
    apply Finset.sum_congr rfl
    intro γ _
    have hβ' : β ∈ S.val.erase α := by
      simpa only [Finset.mem_erase] using hβ
    have herase : S.val.erase α =
        @Finset.erase (PositiveRoot r)
          (fun a b => Subtype.instDecidableEq a b) S.val α := by
      ext z
      simp only [Finset.mem_erase]
    simp only [hα, hβ', true_and, ite_smul, zero_smul,
      Finset.ext_iff, Finset.mem_insert, Finset.mem_erase]
    split_ifs
    · rw [herase]
      congr 1
      ring
    · rfl
  · rfl

theorem fullRootExteriorBracket_zeroExtension_apply
    {r n k : ℕ}
    (f : RootPolynomialChain r n (k + 1))
    (T : RootWedge r k) :
    fullRootExteriorBracket r n
        (rootPolynomialChainZeroExtension r n (k + 1) f) T.val =
      rootBracketBoundary r n k f T := by
  classical
  rw [rootPolynomialChainZeroExtension_eq_sum_single,
    map_sum, Finset.sum_apply, rootBracketBoundary_apply]
  apply Finset.sum_congr rfl
  intro S _
  convert fullRootExteriorBracket_single_apply S T (f S) using 1
  apply congrArg (fun q : Finset (PositiveRoot r) → PolynomialSpace r n =>
    fullRootExteriorBracket r n q T.val)
  funext U
  simp [Pi.single_apply]

end

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 12000000

open scoped BigOperators
open MetricCodes.Spherical.HigherHarmonicYoung

theorem two_smul_sum_mul_sum_eq_sum_anticommutator
    {ι V : Type*} [Fintype ι]
    [AddCommGroup V] [Module ℝ V]
    (A : ι → Module.End ℝ V) :
    (2 : ℝ) • ((∑ i, A i) * (∑ i, A i)) =
      ∑ i, ∑ j, (A i * A j + A j * A i) := by
  classical
  have hswap :
      (∑ i, ∑ j, A j * A i) =
        ∑ i, ∑ j, A i * A j := by
    rw [Finset.sum_comm]
  calc
    (2 : ℝ) • ((∑ i, A i) * (∑ i, A i)) =
        ((∑ i, A i) * (∑ i, A i)) +
          ((∑ i, A i) * (∑ i, A i)) := by
      simp [two_smul]
    _ = (∑ i, ∑ j, A i * A j) +
          (∑ i, ∑ j, A j * A i) := by
      have hprod :
          (∑ i, A i) * (∑ i, A i) =
            ∑ i, ∑ j, A i * A j := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro i _
        rw [Finset.mul_sum]
      rw [hprod]
      rw [hswap]
    _ = ∑ i, ∑ j, (A i * A j + A j * A i) := by
      simp_rw [← Finset.sum_add_distrib]

theorem smul_operator_anticommutator
    {V : Type*} [AddCommGroup V] [Module ℝ V]
    (a b : ℝ) (A B : Module.End ℝ V) :
    (a • A) * (b • B) + (b • B) * (a • A) =
      (a * b) • (A * B + B * A) := by
  apply LinearMap.ext
  intro x
  simp only [LinearMap.add_apply, Module.End.mul_apply,
    LinearMap.smul_apply, map_smul, smul_smul, smul_add]
  module

end

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 16000000

open scoped BigOperators
open MetricCodes.Spherical.HigherHarmonicYoung

def fullRootExteriorCubicIncidenceOne (r n : ℕ) :
    Module.End ℝ (FullRootExteriorPolynomialChain r n) :=
  ∑ α : PositiveRoot r, ∑ β : PositiveRoot r,
    ∑ γ : PositiveRoot r, ∑ δ : PositiveRoot r,
      ∑ ε : PositiveRoot r,
        (rootStructureConstant α β γ * rootStructureConstant δ ε α) •
          (actualExteriorRootCreation (PolynomialSpace r n) γ *
            (actualExteriorRootContraction (PolynomialSpace r n) β *
              (actualExteriorRootContraction (PolynomialSpace r n) ε *
                actualExteriorRootContraction (PolynomialSpace r n) δ)))

def fullRootExteriorCubicIncidenceTwo (r n : ℕ) :
    Module.End ℝ (FullRootExteriorPolynomialChain r n) :=
  ∑ α : PositiveRoot r, ∑ β : PositiveRoot r,
    ∑ γ : PositiveRoot r, ∑ δ : PositiveRoot r,
      ∑ ε : PositiveRoot r,
        (rootStructureConstant α β γ * rootStructureConstant δ ε β) •
          (actualExteriorRootCreation (PolynomialSpace r n) γ *
            (actualExteriorRootContraction (PolynomialSpace r n) α *
              (actualExteriorRootContraction (PolynomialSpace r n) ε *
                actualExteriorRootContraction (PolynomialSpace r n) δ)))

def fullRootExteriorCubicIncidenceThree (r n : ℕ) :
    Module.End ℝ (FullRootExteriorPolynomialChain r n) :=
  ∑ α : PositiveRoot r, ∑ β : PositiveRoot r,
    ∑ γ : PositiveRoot r, ∑ ε : PositiveRoot r,
      ∑ ζ : PositiveRoot r,
        (rootStructureConstant α β γ * rootStructureConstant γ ε ζ) •
          (actualExteriorRootCreation (PolynomialSpace r n) ζ *
            (actualExteriorRootContraction (PolynomialSpace r n) ε *
              (actualExteriorRootContraction (PolynomialSpace r n) β *
                actualExteriorRootContraction (PolynomialSpace r n) α)))

def fullRootExteriorCubicIncidenceFour (r n : ℕ) :
    Module.End ℝ (FullRootExteriorPolynomialChain r n) :=
  ∑ α : PositiveRoot r, ∑ β : PositiveRoot r,
    ∑ γ : PositiveRoot r, ∑ δ : PositiveRoot r,
      ∑ ζ : PositiveRoot r,
        (rootStructureConstant α β γ * rootStructureConstant δ γ ζ) •
          (actualExteriorRootCreation (PolynomialSpace r n) ζ *
            (actualExteriorRootContraction (PolynomialSpace r n) δ *
              (actualExteriorRootContraction (PolynomialSpace r n) β *
                actualExteriorRootContraction (PolynomialSpace r n) α)))

theorem fullRootExteriorBracketUnordered_square_eq_cubicIncidences
    (r n : ℕ) :
    (2 : ℝ) •
        (fullRootExteriorBracketUnordered r n *
          fullRootExteriorBracketUnordered r n) =
      fullRootExteriorCubicIncidenceOne r n -
        fullRootExteriorCubicIncidenceTwo r n +
        fullRootExteriorCubicIncidenceThree r n -
        fullRootExteriorCubicIncidenceFour r n := by
  classical
  let I := PositiveRoot r × PositiveRoot r × PositiveRoot r
  let A : I → Module.End ℝ (FullRootExteriorPolynomialChain r n) := fun x =>
    rootStructureConstant x.1 x.2.1 x.2.2 •
      fullRootExteriorBracketAtom r n x.1 x.2.1 x.2.2
  have hU :
      fullRootExteriorBracketUnordered r n = ∑ x : I, A x := by
    simp only [fullRootExteriorBracketUnordered, A, I, Fintype.sum_prod_type]
  rw [hU, two_smul_sum_mul_sum_eq_sum_anticommutator]
  simp only [I, Fintype.sum_prod_type] at *
  dsimp [A]
  simp_rw [smul_operator_anticommutator]
  simp only [fullRootExteriorBracketAtom]
  simp_rw [actualExteriorRootCreation_contraction_contraction_cubic_anticommute]
  simp only [smul_add, smul_sub, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, smul_ite, smul_zero]
  simp [fullRootExteriorCubicIncidenceOne,
    fullRootExteriorCubicIncidenceTwo,
    fullRootExteriorCubicIncidenceThree,
    fullRootExteriorCubicIncidenceFour,
    Finset.sum_ite_irrel]

end

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 8000000

open scoped BigOperators

theorem actualExteriorRootContraction_triple_cyclic
    {r n : ℕ} (a b c : PositiveRoot r) :
    actualExteriorRootContraction (PolynomialSpace r n) a *
      (actualExteriorRootContraction (PolynomialSpace r n) b *
        actualExteriorRootContraction (PolynomialSpace r n) c) =
      actualExteriorRootContraction (PolynomialSpace r n) b *
        (actualExteriorRootContraction (PolynomialSpace r n) c *
          actualExteriorRootContraction (PolynomialSpace r n) a) := by
  have hab := actualExteriorRootContraction_anticommute
    (M := PolynomialSpace r n) a b
  have hac := actualExteriorRootContraction_anticommute
    (M := PolynomialSpace r n) a c
  calc
    _ =
        (actualExteriorRootContraction (PolynomialSpace r n) a *
          actualExteriorRootContraction (PolynomialSpace r n) b +
            actualExteriorRootContraction (PolynomialSpace r n) b *
              actualExteriorRootContraction (PolynomialSpace r n) a) *
                actualExteriorRootContraction (PolynomialSpace r n) c -
        actualExteriorRootContraction (PolynomialSpace r n) b *
          (actualExteriorRootContraction (PolynomialSpace r n) a *
            actualExteriorRootContraction (PolynomialSpace r n) c +
              actualExteriorRootContraction (PolynomialSpace r n) c *
                actualExteriorRootContraction (PolynomialSpace r n) a) +
        actualExteriorRootContraction (PolynomialSpace r n) b *
          (actualExteriorRootContraction (PolynomialSpace r n) c *
            actualExteriorRootContraction (PolynomialSpace r n) a) := by
      noncomm_ring
    _ = _ := by rw [hab, hac]; simp

private abbrev RootTriple_metriccodes2_177cedff (r : ℕ) :=
  PositiveRoot r × PositiveRoot r × PositiveRoot r

private def rootTripleCycle_metriccodes2_177cedff (r : ℕ) : RootTriple_metriccodes2_177cedff r ≃ RootTriple_metriccodes2_177cedff r where
  toFun x := (x.2.1, x.2.2, x.1)
  invFun x := (x.2.2, x.1, x.2.1)
  left_inv x := by rcases x with ⟨a, b, c⟩; rfl
  right_inv x := by rcases x with ⟨a, b, c⟩; rfl

private abbrev RootQuintuple_metriccodes2_177cedff (r : ℕ) :=
  PositiveRoot r × PositiveRoot r × PositiveRoot r ×
    PositiveRoot r × PositiveRoot r

private def rootIncidenceQuintupleReindex_metriccodes2_177cedff (r : ℕ) :
    RootQuintuple_metriccodes2_177cedff r ≃ RootQuintuple_metriccodes2_177cedff r where
  toFun x := (x.2.2.1, x.2.1, x.2.2.2.2, x.2.2.2.1, x.1)
  invFun x := (x.2.2.2.2, x.2.1, x.1, x.2.2.2.1, x.2.2.1)
  left_inv x := by rcases x with ⟨a, b, c, d, e⟩; rfl
  right_inv x := by rcases x with ⟨a, b, c, d, e⟩; rfl

theorem rootStructureConstant_exteriorJacobi_sum_zero
    {r n : ℕ} (γ : PositiveRoot r) :
    (∑ x : PositiveRoot r × PositiveRoot r × PositiveRoot r,
      (∑ a : PositiveRoot r,
        rootStructureConstant x.2.1 x.2.2 a *
          rootStructureConstant x.1 a γ) •
        (actualExteriorRootCreation (PolynomialSpace r n) γ *
          (actualExteriorRootContraction (PolynomialSpace r n) x.1 *
            (actualExteriorRootContraction (PolynomialSpace r n) x.2.1 *
              actualExteriorRootContraction (PolynomialSpace r n) x.2.2)))) = 0 := by
  let J : RootTriple_metriccodes2_177cedff r → ℝ := fun x =>
    ∑ a : PositiveRoot r,
      rootStructureConstant x.2.1 x.2.2 a *
        rootStructureConstant x.1 a γ
  let V : RootTriple_metriccodes2_177cedff r → Module.End ℝ (FullRootExteriorPolynomialChain r n) :=
    fun x => actualExteriorRootCreation (PolynomialSpace r n) γ *
      (actualExteriorRootContraction (PolynomialSpace r n) x.1 *
        (actualExteriorRootContraction (PolynomialSpace r n) x.2.1 *
          actualExteriorRootContraction (PolynomialSpace r n) x.2.2))
  change (∑ x : RootTriple_metriccodes2_177cedff r, J x • V x) = 0
  have hV : ∀ x : RootTriple_metriccodes2_177cedff r,
      V (rootTripleCycle_metriccodes2_177cedff r x) = V x := by
    intro x
    change
      actualExteriorRootCreation (PolynomialSpace r n) γ *
          (actualExteriorRootContraction (PolynomialSpace r n) x.2.1 *
            (actualExteriorRootContraction (PolynomialSpace r n) x.2.2 *
              actualExteriorRootContraction (PolynomialSpace r n) x.1)) =
        actualExteriorRootCreation (PolynomialSpace r n) γ *
          (actualExteriorRootContraction (PolynomialSpace r n) x.1 *
            (actualExteriorRootContraction (PolynomialSpace r n) x.2.1 *
              actualExteriorRootContraction (PolynomialSpace r n) x.2.2))
    rw [actualExteriorRootContraction_triple_cyclic x.1 x.2.1 x.2.2]
  have hJ : ∀ x : RootTriple_metriccodes2_177cedff r,
      J x + J (rootTripleCycle_metriccodes2_177cedff r x) +
        J (rootTripleCycle_metriccodes2_177cedff r (rootTripleCycle_metriccodes2_177cedff r x)) = 0 := by
    intro x
    exact rootStructureConstant_jacobi x.1 x.2.1 x.2.2 γ
  have hcycle :
      (∑ x : RootTriple_metriccodes2_177cedff r, J (rootTripleCycle_metriccodes2_177cedff r x) • V x) =
        ∑ x : RootTriple_metriccodes2_177cedff r, J x • V x := by
    calc
      _ = ∑ x : RootTriple_metriccodes2_177cedff r,
          J (rootTripleCycle_metriccodes2_177cedff r x) • V (rootTripleCycle_metriccodes2_177cedff r x) := by
        apply Finset.sum_congr rfl
        intro x hx
        rw [hV]
      _ = _ := Equiv.sum_comp (rootTripleCycle_metriccodes2_177cedff r)
        (fun x => J x • V x)
  have hcycle2 :
      (∑ x : RootTriple_metriccodes2_177cedff r,
        J (rootTripleCycle_metriccodes2_177cedff r (rootTripleCycle_metriccodes2_177cedff r x)) • V x) =
        ∑ x : RootTriple_metriccodes2_177cedff r, J x • V x := by
    calc
      _ = ∑ x : RootTriple_metriccodes2_177cedff r,
          J (rootTripleCycle_metriccodes2_177cedff r (rootTripleCycle_metriccodes2_177cedff r x)) •
            V (rootTripleCycle_metriccodes2_177cedff r (rootTripleCycle_metriccodes2_177cedff r x)) := by
        apply Finset.sum_congr rfl
        intro x hx
        rw [hV, hV]
      _ = _ := Equiv.sum_comp
        ((rootTripleCycle_metriccodes2_177cedff r).trans (rootTripleCycle_metriccodes2_177cedff r))
          (fun x => J x • V x)
  have hsum :
      (∑ x : RootTriple_metriccodes2_177cedff r, J x • V x) +
        (∑ x : RootTriple_metriccodes2_177cedff r, J x • V x) +
          (∑ x : RootTriple_metriccodes2_177cedff r, J x • V x) = 0 := by
    calc
      _ = (∑ x : RootTriple_metriccodes2_177cedff r, J x • V x) +
            (∑ x : RootTriple_metriccodes2_177cedff r,
              J (rootTripleCycle_metriccodes2_177cedff r x) • V x) +
            (∑ x : RootTriple_metriccodes2_177cedff r,
              J (rootTripleCycle_metriccodes2_177cedff r (rootTripleCycle_metriccodes2_177cedff r x)) • V x) := by
        rw [hcycle, hcycle2]
      _ = ∑ x : RootTriple_metriccodes2_177cedff r,
          (J x + J (rootTripleCycle_metriccodes2_177cedff r x) +
            J (rootTripleCycle_metriccodes2_177cedff r (rootTripleCycle_metriccodes2_177cedff r x))) • V x := by
        simp_rw [add_smul, Finset.sum_add_distrib]
      _ = 0 := by
        simp_rw [hJ, zero_smul]
        simp
  have hthree :
      (3 : ℝ) • (∑ x : RootTriple_metriccodes2_177cedff r, J x • V x) = 0 := by
    simpa [show (3 : ℝ) = 1 + 1 + 1 by norm_num, add_smul] using hsum
  exact (smul_eq_zero.mp hthree).resolve_left (by norm_num)

theorem fullRootExteriorBracket_incidence_sum_zero
    (r n : ℕ) :
    (∑ α : PositiveRoot r, ∑ β : PositiveRoot r,
      ∑ γ : PositiveRoot r, ∑ δ : PositiveRoot r,
        ∑ ε : PositiveRoot r,
          (rootStructureConstant α β γ *
            rootStructureConstant δ ε α) •
              (actualExteriorRootCreation (PolynomialSpace r n) γ *
                (actualExteriorRootContraction (PolynomialSpace r n) β *
                  (actualExteriorRootContraction (PolynomialSpace r n) ε *
                    actualExteriorRootContraction (PolynomialSpace r n) δ)))) = 0 := by
  let F : RootQuintuple_metriccodes2_177cedff r →
      Module.End ℝ (FullRootExteriorPolynomialChain r n) := fun x =>
    (rootStructureConstant x.1 x.2.1 x.2.2.1 *
      rootStructureConstant x.2.2.2.1 x.2.2.2.2 x.1) •
        (actualExteriorRootCreation (PolynomialSpace r n) x.2.2.1 *
          (actualExteriorRootContraction (PolynomialSpace r n) x.2.1 *
            (actualExteriorRootContraction (PolynomialSpace r n) x.2.2.2.2 *
              actualExteriorRootContraction (PolynomialSpace r n) x.2.2.2.1)))
  let G : RootQuintuple_metriccodes2_177cedff r →
      Module.End ℝ (FullRootExteriorPolynomialChain r n) := fun x =>
    (rootStructureConstant x.2.2.1 x.2.2.2.1 x.2.2.2.2 *
      rootStructureConstant x.2.1 x.2.2.2.2 x.1) •
        (actualExteriorRootCreation (PolynomialSpace r n) x.1 *
          (actualExteriorRootContraction (PolynomialSpace r n) x.2.1 *
            (actualExteriorRootContraction (PolynomialSpace r n) x.2.2.1 *
              actualExteriorRootContraction (PolynomialSpace r n) x.2.2.2.1)))
  have hpoint : ∀ x : RootQuintuple_metriccodes2_177cedff r,
      F x = G (rootIncidenceQuintupleReindex_metriccodes2_177cedff r x) := by
    intro x
    rcases x with ⟨α, β, γ, δ, ε⟩
    change
      (rootStructureConstant α β γ * rootStructureConstant δ ε α) • _ =
        (rootStructureConstant ε δ α * rootStructureConstant β α γ) • _
    rw [rootStructureConstant_swap β α γ,
      rootStructureConstant_swap ε δ α]
    simp [rootIncidenceQuintupleReindex_metriccodes2_177cedff, mul_comm]
  have hG : (∑ x : RootQuintuple_metriccodes2_177cedff r, G x) = 0 := by
    simp only [Fintype.sum_prod_type]
    apply Finset.sum_eq_zero
    intro γ hγ
    have h := rootStructureConstant_exteriorJacobi_sum_zero
      (n := n) γ
    simp only [Fintype.sum_prod_type] at h
    simpa only [G, Finset.sum_smul] using h
  change (∑ α : PositiveRoot r, ∑ β : PositiveRoot r,
    ∑ γ : PositiveRoot r, ∑ δ : PositiveRoot r,
      ∑ ε : PositiveRoot r, F (α, β, γ, δ, ε)) = 0
  calc
    _ = ∑ x : RootQuintuple_metriccodes2_177cedff r, F x := by
      simp only [Fintype.sum_prod_type]
    _ = ∑ x : RootQuintuple_metriccodes2_177cedff r, G x :=
      Fintype.sum_equiv (rootIncidenceQuintupleReindex_metriccodes2_177cedff r) F G hpoint
    _ = 0 := hG

end

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 16000000

open scoped BigOperators

private abbrev FiveRoots_metriccodes2_31abf157 (r : ℕ) :=
  PositiveRoot r × PositiveRoot r × PositiveRoot r ×
    PositiveRoot r × PositiveRoot r

private theorem sum_five_root_equiv_metriccodes2_31abf157
    {r : ℕ} {V : Type*} [AddCommMonoid V]
    (f g : FiveRoots_metriccodes2_31abf157 r → V) (e : FiveRoots_metriccodes2_31abf157 r ≃ FiveRoots_metriccodes2_31abf157 r)
    (h : ∀ x, f x = g (e x)) :
    (∑ a : PositiveRoot r, ∑ b : PositiveRoot r,
      ∑ c : PositiveRoot r, ∑ d : PositiveRoot r,
        ∑ k : PositiveRoot r, f (a, b, c, d, k)) =
      ∑ a : PositiveRoot r, ∑ b : PositiveRoot r,
        ∑ c : PositiveRoot r, ∑ d : PositiveRoot r,
          ∑ k : PositiveRoot r, g (a, b, c, d, k) := by
  calc
    _ = ∑ x : FiveRoots_metriccodes2_31abf157 r, f x := by
      simp only [Fintype.sum_prod_type]
    _ = ∑ x : FiveRoots_metriccodes2_31abf157 r, g x := Fintype.sum_equiv e f g h
    _ = _ := by
      simp only [Fintype.sum_prod_type]

private def rootFiveSwapFirstTwo_metriccodes2_31abf157 (r : ℕ) : FiveRoots_metriccodes2_31abf157 r ≃ FiveRoots_metriccodes2_31abf157 r where
  toFun x := (x.2.1, x.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2)
  invFun x := (x.2.1, x.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2)
  left_inv x := by rcases x with ⟨a, b, c, d, e⟩; rfl
  right_inv x := by rcases x with ⟨a, b, c, d, e⟩; rfl

private def rootFiveSwapBracketTriples_metriccodes2_31abf157 (r : ℕ) :
    FiveRoots_metriccodes2_31abf157 r ≃ FiveRoots_metriccodes2_31abf157 r where
  toFun x := (x.2.2.1, x.2.2.2.1, x.2.2.2.2, x.1, x.2.1)
  invFun x := (x.2.2.2.1, x.2.2.2.2, x.1, x.2.1, x.2.2.1)
  left_inv x := by rcases x with ⟨a, b, c, d, e⟩; rfl
  right_inv x := by rcases x with ⟨a, b, c, d, e⟩; rfl

theorem fullRootExteriorCubicIncidenceTwo_eq_neg
    (r n : ℕ) :
    fullRootExteriorCubicIncidenceTwo r n =
      -fullRootExteriorCubicIncidenceOne r n := by
  unfold fullRootExteriorCubicIncidenceOne
    fullRootExteriorCubicIncidenceTwo
  rw [← Finset.sum_neg_distrib]
  simp_rw [← Finset.sum_neg_distrib]
  apply sum_five_root_equiv_metriccodes2_31abf157
    (fun x : FiveRoots_metriccodes2_31abf157 r =>
      (rootStructureConstant x.1 x.2.1 x.2.2.1 *
        rootStructureConstant x.2.2.2.1 x.2.2.2.2 x.2.1) •
        (actualExteriorRootCreation (PolynomialSpace r n) x.2.2.1 *
          (actualExteriorRootContraction (PolynomialSpace r n) x.1 *
            (actualExteriorRootContraction (PolynomialSpace r n) x.2.2.2.2 *
              actualExteriorRootContraction (PolynomialSpace r n)
                x.2.2.2.1))))
    (fun x : FiveRoots_metriccodes2_31abf157 r =>
      -((rootStructureConstant x.1 x.2.1 x.2.2.1 *
        rootStructureConstant x.2.2.2.1 x.2.2.2.2 x.1) •
        (actualExteriorRootCreation (PolynomialSpace r n) x.2.2.1 *
          (actualExteriorRootContraction (PolynomialSpace r n) x.2.1 *
            (actualExteriorRootContraction (PolynomialSpace r n) x.2.2.2.2 *
              actualExteriorRootContraction (PolynomialSpace r n)
                x.2.2.2.1)))))
    (rootFiveSwapFirstTwo_metriccodes2_31abf157 r)
  intro x
  rcases x with ⟨a, b, c, d, e⟩
  simp only [rootFiveSwapFirstTwo_metriccodes2_31abf157, Equiv.coe_fn_mk]
  rw [rootStructureConstant_swap a b c]
  module

theorem fullRootExteriorCubicIncidenceThree_eq
    (r n : ℕ) :
    fullRootExteriorCubicIncidenceThree r n =
      fullRootExteriorCubicIncidenceOne r n := by
  unfold fullRootExteriorCubicIncidenceOne
    fullRootExteriorCubicIncidenceThree
  apply sum_five_root_equiv_metriccodes2_31abf157
    (fun x : FiveRoots_metriccodes2_31abf157 r =>
      (rootStructureConstant x.1 x.2.1 x.2.2.1 *
        rootStructureConstant x.2.2.1 x.2.2.2.1 x.2.2.2.2) •
        (actualExteriorRootCreation (PolynomialSpace r n) x.2.2.2.2 *
          (actualExteriorRootContraction (PolynomialSpace r n)
            x.2.2.2.1 *
            (actualExteriorRootContraction (PolynomialSpace r n) x.2.1 *
              actualExteriorRootContraction (PolynomialSpace r n) x.1))))
    (fun x : FiveRoots_metriccodes2_31abf157 r =>
      (rootStructureConstant x.1 x.2.1 x.2.2.1 *
        rootStructureConstant x.2.2.2.1 x.2.2.2.2 x.1) •
        (actualExteriorRootCreation (PolynomialSpace r n) x.2.2.1 *
          (actualExteriorRootContraction (PolynomialSpace r n) x.2.1 *
            (actualExteriorRootContraction (PolynomialSpace r n)
              x.2.2.2.2 *
              actualExteriorRootContraction (PolynomialSpace r n)
                x.2.2.2.1))))
    (rootFiveSwapBracketTriples_metriccodes2_31abf157 r)
  intro x
  rcases x with ⟨a, b, c, d, e⟩
  simp [rootFiveSwapBracketTriples_metriccodes2_31abf157, mul_comm]

theorem fullRootExteriorCubicIncidenceFour_eq_neg
    (r n : ℕ) :
    fullRootExteriorCubicIncidenceFour r n =
      -fullRootExteriorCubicIncidenceOne r n := by
  unfold fullRootExteriorCubicIncidenceOne
    fullRootExteriorCubicIncidenceFour
  rw [← Finset.sum_neg_distrib]
  simp_rw [← Finset.sum_neg_distrib]
  apply sum_five_root_equiv_metriccodes2_31abf157
    (fun x : FiveRoots_metriccodes2_31abf157 r =>
      (rootStructureConstant x.1 x.2.1 x.2.2.1 *
        rootStructureConstant x.2.2.2.1 x.2.2.1 x.2.2.2.2) •
        (actualExteriorRootCreation (PolynomialSpace r n) x.2.2.2.2 *
          (actualExteriorRootContraction (PolynomialSpace r n)
            x.2.2.2.1 *
            (actualExteriorRootContraction (PolynomialSpace r n) x.2.1 *
              actualExteriorRootContraction (PolynomialSpace r n) x.1))))
    (fun x : FiveRoots_metriccodes2_31abf157 r =>
      -((rootStructureConstant x.1 x.2.1 x.2.2.1 *
        rootStructureConstant x.2.2.2.1 x.2.2.2.2 x.1) •
        (actualExteriorRootCreation (PolynomialSpace r n) x.2.2.1 *
          (actualExteriorRootContraction (PolynomialSpace r n) x.2.1 *
            (actualExteriorRootContraction (PolynomialSpace r n)
              x.2.2.2.2 *
              actualExteriorRootContraction (PolynomialSpace r n)
                x.2.2.2.1)))))
    (rootFiveSwapBracketTriples_metriccodes2_31abf157 r)
  intro x
  rcases x with ⟨a, b, c, d, e⟩
  simp only [rootFiveSwapBracketTriples_metriccodes2_31abf157, Equiv.coe_fn_mk]
  rw [rootStructureConstant_swap c d e]
  module

theorem fullRootExteriorCubicIncidenceOne_eq_zero
    (r n : ℕ) :
    fullRootExteriorCubicIncidenceOne r n = 0 := by
  exact fullRootExteriorBracket_incidence_sum_zero r n

theorem fullRootExteriorBracketUnordered_mul_self_zero
    (r n : ℕ) :
    fullRootExteriorBracketUnordered r n *
      fullRootExteriorBracketUnordered r n = 0 := by
  have h := fullRootExteriorBracketUnordered_square_eq_cubicIncidences r n
  rw [fullRootExteriorCubicIncidenceTwo_eq_neg,
    fullRootExteriorCubicIncidenceThree_eq,
    fullRootExteriorCubicIncidenceFour_eq_neg,
    fullRootExteriorCubicIncidenceOne_eq_zero] at h
  simp only [neg_zero, sub_zero, zero_add, add_zero] at h
  exact (smul_eq_zero.mp h).resolve_left (by norm_num)

theorem fullRootExteriorBracket_mul_self_zero
    (r n : ℕ) :
    fullRootExteriorBracket r n * fullRootExteriorBracket r n = 0 := by
  have h := fullRootExteriorBracketUnordered_mul_self_zero r n
  rw [fullRootExteriorBracketUnordered_eq_two_smul] at h
  have hfour :
      (4 : ℝ) •
        (fullRootExteriorBracket r n * fullRootExteriorBracket r n) = 0 := by
    calc
      _ = ((2 : ℝ) • fullRootExteriorBracket r n) *
            ((2 : ℝ) • fullRootExteriorBracket r n) := by
        rw [smul_mul_assoc, mul_smul_comm, smul_smul]
        norm_num
      _ = 0 := h
  exact (smul_eq_zero.mp hfour).resolve_left (by norm_num)

end

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 9000000

open scoped BigOperators
open MetricCodes.Spherical.HigherHarmonicYoung

local instance positiveRootGradedMixedDecidableEq (r : ℕ) :
    DecidableEq (PositiveRoot r) :=
  (positiveRootLinearOrder r).toDecidableEq

theorem fullRootExteriorAction_zeroExtension_of_card_ne
    {r n k : ℕ} (f : RootPolynomialChain r n (k + 1))
    (S : Finset (PositiveRoot r)) (hS : S.card ≠ k) :
    fullRootExteriorAction r n
        (rootPolynomialChainZeroExtension r n (k + 1) f) S = 0 := by
  classical
  unfold fullRootExteriorAction
  simp only [LinearMap.sum_apply, Finset.sum_apply]
  apply Finset.sum_eq_zero
  intro α _
  unfold fullRootExteriorActionAtom
  simp only [Module.End.mul_apply, fullRootExteriorPolynomialAction_apply]
  by_cases hα : α ∈ S
  · simp [actualExteriorRootContraction_apply, hα]
  · have hcard : (insert α S).card ≠ k + 1 := by
      rw [Finset.card_insert_of_notMem hα]
      omega
    simp [actualExteriorRootContraction_apply, hα,
      rootPolynomialChainZeroExtension_apply, hcard, hS]

theorem fullRootExteriorAction_zeroExtension_eq_zeroExtension
    {r n k : ℕ} (f : RootPolynomialChain r n (k + 1)) :
    fullRootExteriorAction r n
        (rootPolynomialChainZeroExtension r n (k + 1) f) =
      rootPolynomialChainZeroExtension r n k
        (rootActionBoundary r n k f) := by
  classical
  funext S
  by_cases hS : S.card = k
  · rw [rootPolynomialChainZeroExtension_apply, dif_pos hS]
    exact fullRootExteriorAction_zeroExtension_apply f ⟨S, hS⟩
  · rw [fullRootExteriorAction_zeroExtension_of_card_ne f S hS]
    simp [rootPolynomialChainZeroExtension_apply, hS]

theorem fullRootExteriorBracketAtom_zeroExtension_of_card_ne
    {r n k : ℕ} (f : RootPolynomialChain r n (k + 1))
    (S : Finset (PositiveRoot r)) (hS : S.card ≠ k)
    (α β γ : PositiveRoot r) :
    fullRootExteriorBracketAtom r n α β γ
        (rootPolynomialChainZeroExtension r n (k + 1) f) S = 0 := by
  classical
  simp only [fullRootExteriorBracketAtom, Module.End.mul_apply,
    actualExteriorRootCreation_apply, actualExteriorRootContraction_apply]
  by_cases hγ : γ ∈ S
  · by_cases hβ : β ∈ S.erase γ
    · simp only [hγ, hβ, if_true, if_false, smul_zero]
    · by_cases hα : α ∈ insert β (S.erase γ)
      · simp only [hγ, hβ, hα, if_true, if_false, smul_zero]
      · have hSpos : 0 < S.card := Finset.card_pos.mpr ⟨γ, hγ⟩
        have hcard : (insert α (insert β (S.erase γ))).card ≠ k + 1 := by
          rw [Finset.card_insert_of_notMem hα,
            Finset.card_insert_of_notMem hβ,
            Finset.card_erase_of_mem hγ]
          omega
        simp only [hγ, hβ, hα, if_true, if_false,
          rootPolynomialChainZeroExtension_apply, dif_neg hcard,
          smul_zero]
  · simp only [hγ, if_false]

theorem fullRootExteriorBracket_zeroExtension_of_card_ne
    {r n k : ℕ} (f : RootPolynomialChain r n (k + 1))
    (S : Finset (PositiveRoot r)) (hS : S.card ≠ k) :
    fullRootExteriorBracket r n
        (rootPolynomialChainZeroExtension r n (k + 1) f) S = 0 := by
  classical
  unfold fullRootExteriorBracket
  simp only [LinearMap.sum_apply, Finset.sum_apply, apply_ite,
    LinearMap.zero_apply, Pi.zero_apply]
  apply Finset.sum_eq_zero
  intro α _
  apply Finset.sum_eq_zero
  intro β _
  split_ifs with hαβ
  · simp only [LinearMap.sum_apply, Finset.sum_apply,
      LinearMap.smul_apply, Pi.smul_apply]
    apply Finset.sum_eq_zero
    intro γ _
    simp [fullRootExteriorBracketAtom_zeroExtension_of_card_ne
      f S hS α β γ]
  · rfl

theorem fullRootExteriorBracket_zeroExtension_eq_zeroExtension_of_apply
    {r n k : ℕ} (f : RootPolynomialChain r n (k + 1))
    (happly : ∀ T : RootWedge r k,
      fullRootExteriorBracket r n
          (rootPolynomialChainZeroExtension r n (k + 1) f) T.val =
        rootBracketBoundary r n k f T) :
    fullRootExteriorBracket r n
        (rootPolynomialChainZeroExtension r n (k + 1) f) =
      rootPolynomialChainZeroExtension r n k
        (rootBracketBoundary r n k f) := by
  classical
  funext S
  by_cases hS : S.card = k
  · rw [rootPolynomialChainZeroExtension_apply, dif_pos hS]
    exact happly ⟨S, hS⟩
  · rw [fullRootExteriorBracket_zeroExtension_of_card_ne f S hS]
    simp [rootPolynomialChainZeroExtension_apply, hS]

theorem rootActionBracketBoundary_mixed_square_eq_zero_of_bridge
    {r n k : ℕ} (f : RootPolynomialChain r n (k + 2))
    (T : RootWedge r k)
    (hbridge : ∀ (j : ℕ) (g : RootPolynomialChain r n (j + 1))
      (U : RootWedge r j),
      fullRootExteriorBracket r n
          (rootPolynomialChainZeroExtension r n (j + 1) g) U.val =
        rootBracketBoundary r n j g U) :
    rootActionBoundary r n k
          (rootActionBoundary r n (k + 1) f) T +
        rootActionBoundary r n k
          (rootBracketBoundary r n (k + 1) f) T +
        rootBracketBoundary r n k
          (rootActionBoundary r n (k + 1) f) T = 0 := by
  classical
  have hB {j : ℕ} (g : RootPolynomialChain r n (j + 1)) :
      fullRootExteriorBracket r n
          (rootPolynomialChainZeroExtension r n (j + 1) g) =
        rootPolynomialChainZeroExtension r n j
          (rootBracketBoundary r n j g) :=
    fullRootExteriorBracket_zeroExtension_eq_zeroExtension_of_apply
      g (hbridge j g)
  have hfull := congrArg
    (fun L : Module.End ℝ (FullRootExteriorPolynomialChain r n) =>
      L (rootPolynomialChainZeroExtension r n (k + 2) f) T.val)
    (fullRootExteriorAction_square_add_mixed_eq_zero r n)
  simp only [LinearMap.add_apply, Pi.add_apply, Module.End.mul_apply,
    LinearMap.zero_apply, Pi.zero_apply] at hfull
  rw [fullRootExteriorAction_zeroExtension_eq_zeroExtension f,
    hB f] at hfull
  rw [fullRootExteriorAction_zeroExtension_apply,
    fullRootExteriorAction_zeroExtension_apply,
    hbridge] at hfull
  exact hfull

theorem fullRootExteriorBracket_zeroExtension_eq_zeroExtension
    {r n k : ℕ} (f : RootPolynomialChain r n (k + 1)) :
    fullRootExteriorBracket r n
        (rootPolynomialChainZeroExtension r n (k + 1) f) =
      rootPolynomialChainZeroExtension r n k
        (rootBracketBoundary r n k f) := by
  apply fullRootExteriorBracket_zeroExtension_eq_zeroExtension_of_apply
  intro T
  exact fullRootExteriorBracket_zeroExtension_apply f T

theorem rootActionBracketBoundary_mixed_square_eq_zero
    {r n k : ℕ} (f : RootPolynomialChain r n (k + 2))
    (T : RootWedge r k) :
    rootActionBoundary r n k
          (rootActionBoundary r n (k + 1) f) T +
        rootActionBoundary r n k
          (rootBracketBoundary r n (k + 1) f) T +
        rootBracketBoundary r n k
          (rootActionBoundary r n (k + 1) f) T = 0 := by
  apply rootActionBracketBoundary_mixed_square_eq_zero_of_bridge f T
  intro j g U
  exact fullRootExteriorBracket_zeroExtension_apply g U

theorem rootBracketBoundary_comp_self_apply_eq_zero
    {r n k : ℕ} (f : RootPolynomialChain r n (k + 2))
    (T : RootWedge r k) :
    rootBracketBoundary r n k
        (rootBracketBoundary r n (k + 1) f) T = 0 := by
  have hfull := congrArg
    (fun L : Module.End ℝ (FullRootExteriorPolynomialChain r n) =>
      L (rootPolynomialChainZeroExtension r n (k + 2) f) T.val)
    (fullRootExteriorBracket_mul_self_zero r n)
  simp only [Module.End.mul_apply, LinearMap.zero_apply,
    Pi.zero_apply] at hfull
  rw [fullRootExteriorBracket_zeroExtension_eq_zeroExtension f,
    fullRootExteriorBracket_zeroExtension_apply] at hfull
  exact hfull

end

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 4000
set_option synthInstance.maxHeartbeats 800000

open scoped BigOperators
open MetricCodes.Spherical.HigherHarmonicYoung

private theorem lowerHodgeExteriorStructureAtom_apply_metriccodes2_30c2550d
    {r n : ℕ} (α β γ : PositiveRoot r)
    (f : FullRootExteriorPolynomialChain r n)
    (S : Finset (PositiveRoot r)) :
    (fullRootExteriorPolynomialAction r n γ *
      (actualExteriorRootCreation (PolynomialSpace r n) α *
        actualExteriorRootContraction (PolynomialSpace r n) β)) f S =
      if hα : α ∈ S then
        if hβ : β ∈ S.erase α then 0
        else (realExteriorRootSign S α *
            realExteriorRootSign (insert β (S.erase α)) β) •
          positiveRootOperator n γ (f (insert β (S.erase α)))
      else 0 := by
  classical
  by_cases hα : α ∈ S
  · by_cases hβ : β ∈ S.erase α
    · simp only [Module.End.mul_apply, fullRootExteriorPolynomialAction_apply,
        actualExteriorRootCreation_apply, actualExteriorRootContraction_apply,
        hα, hβ, ite_true, dite_true]
      split
      · simp only [smul_zero, map_zero]
      · next h =>
          exfalso
          apply h
          simpa only [Finset.mem_erase] using hβ
    · simp only [Module.End.mul_apply, fullRootExteriorPolynomialAction_apply,
        actualExteriorRootCreation_apply, actualExteriorRootContraction_apply,
        hα, hβ, ite_true, dite_true, dite_false, map_smul]
      split
      · next h =>
          exfalso
          apply hβ
          simpa only [Finset.mem_erase] using h
      · simp only [map_smul, smul_smul]
        congr 2
        · congr 1
          ext δ
          simp
        · congr 1
          ext δ
          simp
  · simp only [Module.End.mul_apply, fullRootExteriorPolynomialAction_apply,
      actualExteriorRootCreation_apply, hα, ite_false, dite_false, map_zero]

theorem fullRootExteriorLowerRootStructureIncidence_zeroExtension_apply
    {r n k : ℕ} (lam : Fin (r + 1) → ℕ)
    (f : RootJointHarmonicChain n lam k)
    (S : AdmissibleRootWedge lam k) :
    fullRootExteriorLowerRootStructureIncidence r n
        (rootPolynomialChainZeroExtension r n k
          (rootJointHarmonicPolynomialInclusion n lam k f)) S.val.val =
      -(((rootJointHarmonicActionLowerRootStructureCross n lam k f S).val :
        youngMultihomogeneousSubmodule n (rootWedgeWeight lam S)) :
        PolynomialSpace r n) := by
  classical
  rw [rootJointHarmonicActionLowerRootStructureCross_apply_coe,
    ← Finset.sum_neg_distrib]
  unfold fullRootExteriorLowerRootStructureIncidence
  simp only [LinearMap.sum_apply, Finset.sum_apply, LinearMap.smul_apply,
    Pi.smul_apply]
  apply Finset.sum_congr rfl
  intro α _
  by_cases hα : α ∈ S.val.val
  · rw [dif_pos hα, ← Finset.sum_neg_distrib]
    have hkpos : 0 < k := by
      have hcardpos : 0 < S.val.val.card :=
        Finset.card_pos.mpr ⟨α, hα⟩
      simpa [S.val.property] using hcardpos
    apply Finset.sum_congr rfl
    intro β _
    by_cases hβ : β ∈ S.val.val
    · rw [dif_pos hβ]
      simp only [neg_zero]
      apply Finset.sum_eq_zero
      intro γ _
      by_cases heq : β = α
      · subst β
        simp [rootStructureConstant_output_eq_right_zero]
      · have herase : β ∈ S.val.val.erase α := by
          simp [hβ, heq]
        rw [lowerHodgeExteriorStructureAtom_apply_metriccodes2_30c2550d]
        simp [hα, herase]
    · rw [dif_neg hβ]
      have herase : β ∉ S.val.val.erase α := by
        exact fun h => hβ (Finset.mem_of_mem_erase h)
      by_cases hadm : ∀ i,
          0 ≤ signedRootWeight lam (insert β (S.val.val.erase α)) i
      · rw [dif_pos hadm, ← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl
        intro γ _
        by_cases hγ : rootStructureConstant α γ β = 0
        · rw [dif_pos hγ]
          have hγ' : rootStructureConstant γ α β = 0 := by
            rw [rootStructureConstant_swap, hγ, neg_zero]
          simp [hγ']
        · rw [dif_neg hγ, lowerHodgeExteriorStructureAtom_apply_metriccodes2_30c2550d]
          simp only [hα, herase, ↓reduceDIte]
          have hcard : (insert β (S.val.val.erase α)).card = k := by
            rw [Finset.card_insert_of_notMem herase,
              Finset.card_erase_of_mem hα, S.val.property]
            omega
          let W : RootWedge r k :=
            ⟨insert β (S.val.val.erase α), hcard⟩
          let U : AdmissibleRootWedge lam k := ⟨W, hadm⟩
          have hswap :
              rootAdmissibleSwap lam S α β hα hβ hadm = U := by
            apply Subtype.ext
            apply Subtype.ext
            rfl
          have hinclusion :
              rootPolynomialChainZeroExtension r n k
                  (rootJointHarmonicPolynomialInclusion n lam k f)
                  (insert β (S.val.val.erase α)) =
                ((f U).val : PolynomialSpace r n) := by
            change
              rootPolynomialChainZeroExtension r n k
                (rootJointHarmonicPolynomialInclusion n lam k f) W.val = _
            rw [rootPolynomialChainZeroExtension_wedge]
            change rootJointHarmonicPolynomialInclusion n lam k f U.val = _
            exact rootJointHarmonicPolynomialInclusion_apply_admissible lam f U
          rw [hinclusion, hswap, rootStructureConstant_swap α γ β]
          change
            (-rootStructureConstant α γ β) •
              ((realExteriorRootSign S.val.val α *
                realExteriorRootSign (insert β (S.val.val.erase α)) β) •
                positiveRootOperator n γ
                  ((f U).val : PolynomialSpace r n)) =
              -((rootSwapExteriorHodgeSign S α β *
                rootStructureConstant α γ β) •
                polarization r n (positiveRootSecond γ)
                  (positiveRootFirst γ) ((f U).val : PolynomialSpace r n))
          unfold rootSwapExteriorHodgeSign positiveRootOperator
          rw [smul_smul, ← neg_smul]
          congr 1
          ring
      · rw [dif_neg hadm]
        simp only [neg_zero]
        apply Finset.sum_eq_zero
        intro γ _
        rw [lowerHodgeExteriorStructureAtom_apply_metriccodes2_30c2550d]
        simp only [hα, herase, ↓reduceDIte]
        have hcard : (insert β (S.val.val.erase α)).card = k := by
          rw [Finset.card_insert_of_notMem herase,
            Finset.card_erase_of_mem hα, S.val.property]
          omega
        let W : RootWedge r k :=
          ⟨insert β (S.val.val.erase α), hcard⟩
        have hzero :
            rootJointHarmonicPolynomialInclusion n lam k f W = 0 := by
          simp [rootJointHarmonicPolynomialInclusion, W, hadm]
        change
          rootStructureConstant γ α β •
            ((realExteriorRootSign S.val.val α *
              realExteriorRootSign (insert β (S.val.val.erase α)) β) •
              positiveRootOperator n γ
                (rootPolynomialChainZeroExtension r n k
                  (rootJointHarmonicPolynomialInclusion n lam k f) W.val)) = 0
        rw [rootPolynomialChainZeroExtension_wedge, hzero, map_zero]
        simp
  · rw [dif_neg hα]
    simp only [neg_zero]
    apply Finset.sum_eq_zero
    intro β _
    apply Finset.sum_eq_zero
    intro γ _
    rw [lowerHodgeExteriorStructureAtom_apply_metriccodes2_30c2550d]
    simp [hα]

section ExteriorTranspose

local instance positiveRootHodgeLowerDecidableEq (r : ℕ) :
    DecidableEq (PositiveRoot r) :=
  (positiveRootLinearOrder r).toDecidableEq

theorem actualOrderedRootBracketCoboundaryAtom_single_transpose
    {r n k : ℕ} (S : RootWedge r (k + 1)) (T : RootWedge r k)
    (α β γ : PositiveRoot r) (p : PolynomialSpace r n) :
    (actualExteriorRootCreation (PolynomialSpace r n) α *
      (actualExteriorRootCreation (PolynomialSpace r n) β *
        actualExteriorRootContraction (PolynomialSpace r n) γ))
        (Pi.single T.val p) S.val =
      fullRootExteriorBracketAtom r n α β γ
        (Pi.single S.val p) T.val := by
  classical
  rw [fullRootExteriorBracketAtom_single_apply]
  simp only [Module.End.mul_apply, actualExteriorRootCreation_apply,
    actualExteriorRootContraction_apply, Pi.single_apply]
  by_cases hα : α ∈ S.val
  · by_cases hβ : β ∈ S.val.erase α
    · by_cases hγ : γ ∈ (S.val.erase α).erase β
      · simp [hα, hβ, hγ]
      · by_cases hT : T.val = insert γ ((S.val.erase α).erase β)
        · rw [hT]
          simp [hα, hβ, hγ, smul_smul, mul_assoc]
        · simp [hα, hβ, hγ, hT, Ne.symm hT]
    · simp [hα, hβ]
  · simp [hα]

theorem actualOrderedRootBracketCoboundary_single_apply
    {r n k : ℕ} (S : RootWedge r (k + 1)) (T : RootWedge r k)
    (p : PolynomialSpace r n) :
    actualOrderedRootBracketCoboundary
        (M := PolynomialSpace r n) (r := r)
          (Pi.single T.val p) S.val =
      rootBracketBoundaryCoefficient S T • p := by
  classical
  rw [← fullRootExteriorBracket_single_apply S T p,
    actualOrderedRootBracketCoboundary_eq_ordered_sum]
  unfold fullRootExteriorBracket
  simp only [LinearMap.sum_apply, Finset.sum_apply, ite_apply,
    apply_ite, LinearMap.zero_apply, Pi.zero_apply,
    LinearMap.smul_apply, Pi.smul_apply]
  apply Finset.sum_congr rfl
  intro α _
  apply Finset.sum_congr rfl
  intro β _
  split_ifs with hαβ
  · apply Finset.sum_congr rfl
    intro γ _
    congr 1
    exact actualOrderedRootBracketCoboundaryAtom_single_transpose
      S T α β γ p
  · rfl

end ExteriorTranspose

theorem actualOrderedRootBracketCoboundary_zeroExtension_apply
    {r n k : ℕ} (f : RootPolynomialChain r n k)
    (S : RootWedge r (k + 1)) :
    actualOrderedRootBracketCoboundary
        (M := PolynomialSpace r n) (r := r)
          (rootPolynomialChainZeroExtension r n k f) S.val =
      rootBracketCoboundary r n k f S := by
  classical
  apply actualOrderedRootBracketCoboundary_zeroExtension_apply_of_single
  intro T p
  convert actualOrderedRootBracketCoboundary_single_apply S T p using 1
  apply congrArg (fun h : FullRootExteriorPolynomialChain r n =>
    actualOrderedRootBracketCoboundary
      (M := PolynomialSpace r n) (r := r) h S.val)
  funext U
  by_cases hU : U = T.val <;> simp [hU]

theorem actualOrderedRootBracketCoboundary_zeroExtension
    {r n k : ℕ} (f : RootPolynomialChain r n k) :
    actualOrderedRootBracketCoboundary
        (M := PolynomialSpace r n) (r := r)
          (rootPolynomialChainZeroExtension r n k f) =
      rootPolynomialChainZeroExtension r n (k + 1)
        (rootBracketCoboundary r n k f) := by
  classical
  funext S
  by_cases hS : S.card = k + 1
  · rw [rootPolynomialChainZeroExtension_apply, dif_pos hS]
    exact actualOrderedRootBracketCoboundary_zeroExtension_apply
      f ⟨S, hS⟩
  · rw [actualOrderedRootBracketCoboundary_zeroExtension_of_card_ne
      f S hS]
    simp [rootPolynomialChainZeroExtension_apply, hS]

theorem rootJointHarmonicBracketActionMixed_add_lowerStructure_eq_zero
    {r n k : ℕ} (lam : Fin (r + 1) → ℕ) :
    rootJointHarmonicBracketActionMixed n lam k +
      rootJointHarmonicActionLowerRootStructureCross n lam (k + 1) = 0 := by
  apply LinearMap.ext
  intro f
  funext S
  apply Subtype.ext
  apply Subtype.ext
  let g : RootPolynomialChain r n (k + 1) :=
    rootJointHarmonicPolynomialInclusion n lam (k + 1) f
  have hmixed := LinearMap.congr_fun
    (rootJointHarmonicPolynomialInclusion_bracketActionMixed_intertwines lam) f
  have hmixedS := congrFun hmixed S.val
  have hfull := congrArg
    (fun L : Module.End ℝ (FullRootExteriorPolynomialChain r n) =>
      L (rootPolynomialChainZeroExtension r n (k + 1) g) S.val.val)
    (fullRootExteriorAction_orderedBracketCoboundary_anticommute
      (r := r) (n := n))
  simp only [LinearMap.add_apply, Pi.add_apply,
    Module.End.mul_apply] at hfull
  rw [actualOrderedRootBracketCoboundary_zeroExtension g,
    fullRootExteriorAction_zeroExtension_eq_zeroExtension,
    fullRootExteriorAction_zeroExtension_eq_zeroExtension g,
    actualOrderedRootBracketCoboundary_zeroExtension,
    rootPolynomialChainZeroExtension_wedge,
    rootPolynomialChainZeroExtension_wedge] at hfull
  change
    (((rootJointHarmonicBracketActionMixed n lam k f S).val :
      youngMultihomogeneousSubmodule n (rootWedgeWeight lam S)) :
      PolynomialSpace r n) +
      (((rootJointHarmonicActionLowerRootStructureCross n lam (k + 1) f S).val :
        youngMultihomogeneousSubmodule n (rootWedgeWeight lam S)) :
        PolynomialSpace r n) = 0
  change
    rootJointHarmonicPolynomialInclusion n lam (k + 1)
        (rootJointHarmonicBracketActionMixed n lam k f) S.val =
      rootPolynomialBracketActionMixed r n k g S.val at hmixedS
  rw [rootJointHarmonicPolynomialInclusion_apply_admissible] at hmixedS
  rw [hmixedS]
  change
    rootBracketCoboundary r n k (rootActionBoundary r n k g) S.val +
        rootActionBoundary r n (k + 1)
          (rootBracketCoboundary r n (k + 1) g) S.val +
      (((rootJointHarmonicActionLowerRootStructureCross n lam (k + 1) f S).val :
        youngMultihomogeneousSubmodule n (rootWedgeWeight lam S)) :
        PolynomialSpace r n) = 0
  rw [add_comm
    (rootBracketCoboundary r n k (rootActionBoundary r n k g) S.val)
    (rootActionBoundary r n (k + 1)
      (rootBracketCoboundary r n (k + 1) g) S.val), hfull]
  rw [fullRootExteriorLowerRootStructureIncidence_zeroExtension_apply lam f S]
  exact neg_add_cancel _

end

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 3000

open scoped BigOperators

variable {ι M : Type*} [LinearOrder ι]
variable [AddCommGroup M] [Module ℝ M]

theorem actualExteriorRootCreation_creation_contraction_contraction_anticommute
    (a b c d : ι) :
    actualExteriorRootCreation M a *
          (actualExteriorRootCreation M b *
            (actualExteriorRootContraction M c *
              actualExteriorRootContraction M d)) +
        (actualExteriorRootCreation M b *
          (actualExteriorRootContraction M c *
            actualExteriorRootContraction M d)) *
          actualExteriorRootCreation M a =
      (if a = d then
        actualExteriorRootCreation M b *
          actualExteriorRootContraction M c else 0) -
      (if a = c then
        actualExteriorRootCreation M b *
          actualExteriorRootContraction M d else 0) := by
  have hac := actualExteriorRootContraction_creation_anticommute
    (M := M) c a
  have had := actualExteriorRootContraction_creation_anticommute
    (M := M) d a
  have hab := actualExteriorRootCreation_anticommute
    (M := M) a b
  calc
    _ =
        -(actualExteriorRootCreation M b *
          (actualExteriorRootContraction M c *
            actualExteriorRootCreation M a +
            actualExteriorRootCreation M a *
              actualExteriorRootContraction M c) *
              actualExteriorRootContraction M d) +
        actualExteriorRootCreation M b *
          actualExteriorRootContraction M c *
            (actualExteriorRootContraction M d *
              actualExteriorRootCreation M a +
              actualExteriorRootCreation M a *
                actualExteriorRootContraction M d) +
        (actualExteriorRootCreation M a *
          actualExteriorRootCreation M b +
          actualExteriorRootCreation M b *
            actualExteriorRootCreation M a) *
              actualExteriorRootContraction M c *
                actualExteriorRootContraction M d := by
          noncomm_ring
    _ = _ := by
      rw [hac, had, hab]
      by_cases hc : c = a
      · subst c
        by_cases hd : d = a
        · subst d
          simp
        · have hda : a ≠ d := Ne.symm hd
          simp [hd, hda]
      · have hac' : a ≠ c := Ne.symm hc
        by_cases hd : d = a
        · subst d
          simp [hc, hac']
        · have had' : a ≠ d := Ne.symm hd
          simp [hc, hac', hd, had']

end

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 6000000

open scoped BigOperators

attribute [local instance] Classical.propDecidable

open MetricCodes.Spherical.HigherHarmonicYoung

theorem fullRootExteriorUpperPolynomialAction_creation_commute
    {r n : ℕ} (α β : PositiveRoot r) :
    fullRootExteriorUpperPolynomialAction r n α *
        actualExteriorRootCreation (PolynomialSpace r n) β =
      actualExteriorRootCreation (PolynomialSpace r n) β *
        fullRootExteriorUpperPolynomialAction r n α := by
  apply LinearMap.ext
  intro f
  funext S
  simp only [Module.End.mul_apply,
    fullRootExteriorUpperPolynomialAction_apply,
    actualExteriorRootCreation_apply]
  split_ifs <;> simp

theorem fullRootExteriorUpperPolynomialAction_contraction_commute
    {r n : ℕ} (α β : PositiveRoot r) :
    fullRootExteriorUpperPolynomialAction r n α *
        actualExteriorRootContraction (PolynomialSpace r n) β =
      actualExteriorRootContraction (PolynomialSpace r n) β *
        fullRootExteriorUpperPolynomialAction r n α := by
  apply LinearMap.ext
  intro f
  funext S
  simp only [Module.End.mul_apply,
    fullRootExteriorUpperPolynomialAction_apply,
    actualExteriorRootContraction_apply]
  split_ifs <;> simp

def fullRootExteriorUpperActionAtom (r n : ℕ) (α : PositiveRoot r) :
    Module.End ℝ (FullRootExteriorPolynomialChain r n) :=
  fullRootExteriorUpperPolynomialAction r n α *
    actualExteriorRootCreation (PolynomialSpace r n) α

theorem fullRootExteriorUpperPolynomialAction_bracketAtom_commute
    {r n : ℕ} (δ α β γ : PositiveRoot r) :
    fullRootExteriorUpperPolynomialAction r n δ *
        fullRootExteriorBracketAtom r n α β γ =
      fullRootExteriorBracketAtom r n α β γ *
        fullRootExteriorUpperPolynomialAction r n δ := by
  let P := fullRootExteriorUpperPolynomialAction r n δ
  let E := actualExteriorRootCreation (PolynomialSpace r n) γ
  let Cβ := actualExteriorRootContraction (PolynomialSpace r n) β
  let Cα := actualExteriorRootContraction (PolynomialSpace r n) α
  have hE : P * E = E * P :=
    fullRootExteriorUpperPolynomialAction_creation_commute δ γ
  have hβ : P * Cβ = Cβ * P :=
    fullRootExteriorUpperPolynomialAction_contraction_commute δ β
  have hα : P * Cα = Cα * P :=
    fullRootExteriorUpperPolynomialAction_contraction_commute δ α
  change P * (E * (Cβ * Cα)) = (E * (Cβ * Cα)) * P
  calc
    P * (E * (Cβ * Cα)) = (P * E) * (Cβ * Cα) := by noncomm_ring
    _ = (E * P) * (Cβ * Cα) := by rw [hE]
    _ = E * (P * Cβ) * Cα := by noncomm_ring
    _ = E * (Cβ * P) * Cα := by rw [hβ]
    _ = E * Cβ * (P * Cα) := by noncomm_ring
    _ = E * Cβ * (Cα * P) := by rw [hα]
    _ = (E * (Cβ * Cα)) * P := by noncomm_ring

theorem fullRootExteriorUpperActionAtom_bracketAtom_anticommute
    {r n : ℕ} (δ α β γ : PositiveRoot r) :
    fullRootExteriorUpperActionAtom r n δ *
        fullRootExteriorBracketAtom r n α β γ +
      fullRootExteriorBracketAtom r n α β γ *
        fullRootExteriorUpperActionAtom r n δ =
      (if δ = α then
        fullRootExteriorUpperPolynomialAction r n α *
          (actualExteriorRootCreation (PolynomialSpace r n) γ *
            actualExteriorRootContraction (PolynomialSpace r n) β)
        else 0) -
      (if δ = β then
        fullRootExteriorUpperPolynomialAction r n β *
          (actualExteriorRootCreation (PolynomialSpace r n) γ *
            actualExteriorRootContraction (PolynomialSpace r n) α)
        else 0) := by
  classical
  let P := fullRootExteriorUpperPolynomialAction r n δ
  let E := actualExteriorRootCreation (PolynomialSpace r n) δ
  let J := fullRootExteriorBracketAtom r n α β γ
  let Eγ := actualExteriorRootCreation (PolynomialSpace r n) γ
  let Cβ := actualExteriorRootContraction (PolynomialSpace r n) β
  let Cα := actualExteriorRootContraction (PolynomialSpace r n) α
  have hcomm : P * J = J * P :=
    fullRootExteriorUpperPolynomialAction_bracketAtom_commute δ α β γ
  have hcar : E * J + J * E =
      (if δ = α then Eγ * Cβ else 0) -
        (if δ = β then Eγ * Cα else 0) := by
    by_cases hδα : δ = α <;> by_cases hδβ : δ = β
    all_goals
      simpa [E, J, Eγ, Cβ, Cα, fullRootExteriorBracketAtom,
        hδα, hδβ] using
        actualExteriorRootCreation_creation_contraction_contraction_anticommute
          (M := PolynomialSpace r n) δ γ β α
  change
    (P * E) * J + J * (P * E) =
      (if δ = α then
        fullRootExteriorUpperPolynomialAction r n α * (Eγ * Cβ) else 0) -
      (if δ = β then
        fullRootExteriorUpperPolynomialAction r n β * (Eγ * Cα) else 0)
  calc
    (P * E) * J + J * (P * E) =
        P * (E * J) + (J * P) * E := by noncomm_ring
    _ = P * (E * J) + (P * J) * E := by rw [← hcomm]
    _ = P * (E * J + J * E) := by noncomm_ring
    _ = P * ((if δ = α then Eγ * Cβ else 0) -
        (if δ = β then Eγ * Cα else 0)) := by rw [hcar]
    _ = _ := by
      split_ifs <;> simp_all [P, mul_sub] <;> try abel
      simpa only [neg_one_zsmul] using
        mul_neg (fullRootExteriorUpperPolynomialAction r n β) (Eγ * Cα)

theorem fullRootExteriorActionCoboundary_bracketAtom_anticommute
    {r n : ℕ} (α β γ : PositiveRoot r) :
    fullRootExteriorActionCoboundary r n *
        fullRootExteriorBracketAtom r n α β γ +
      fullRootExteriorBracketAtom r n α β γ *
        fullRootExteriorActionCoboundary r n =
      fullRootExteriorUpperPolynomialAction r n α *
        (actualExteriorRootCreation (PolynomialSpace r n) γ *
          actualExteriorRootContraction (PolynomialSpace r n) β) -
      fullRootExteriorUpperPolynomialAction r n β *
        (actualExteriorRootCreation (PolynomialSpace r n) γ *
          actualExteriorRootContraction (PolynomialSpace r n) α) := by
  classical
  change
    (∑ δ : PositiveRoot r, fullRootExteriorUpperActionAtom r n δ) *
        fullRootExteriorBracketAtom r n α β γ +
      fullRootExteriorBracketAtom r n α β γ *
        (∑ δ : PositiveRoot r, fullRootExteriorUpperActionAtom r n δ) = _
  rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  simp_rw [fullRootExteriorUpperActionAtom_bracketAtom_anticommute,
    Finset.sum_sub_distrib]
  simp

theorem fullRootExteriorActionCoboundary_bracket_anticommute
    (r n : ℕ) :
    fullRootExteriorActionCoboundary r n *
        fullRootExteriorBracket r n +
      fullRootExteriorBracket r n *
        fullRootExteriorActionCoboundary r n =
      ∑ α : PositiveRoot r, ∑ β : PositiveRoot r,
        if α < β then
          ∑ γ : PositiveRoot r,
            rootStructureConstant α β γ •
              (fullRootExteriorUpperPolynomialAction r n α *
                (actualExteriorRootCreation (PolynomialSpace r n) γ *
                  actualExteriorRootContraction (PolynomialSpace r n) β) -
               fullRootExteriorUpperPolynomialAction r n β *
                (actualExteriorRootCreation (PolynomialSpace r n) γ *
                  actualExteriorRootContraction (PolynomialSpace r n) α))
        else 0 := by
  classical
  unfold fullRootExteriorBracket
  simp only [Finset.mul_sum, Finset.sum_mul, mul_ite, ite_mul,
    mul_zero, zero_mul, mul_smul_comm, smul_mul_assoc]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro α _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro β _
  split_ifs with hαβ
  · rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro γ _
    rw [← smul_add,
      fullRootExteriorActionCoboundary_bracketAtom_anticommute]
  · simp

end

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 500000

open scoped BigOperators
open MetricCodes.Spherical.HigherHarmonicYoung

theorem fullRootExteriorUpperStructureAtom_apply
    {r n : ℕ} (α β γ : PositiveRoot r)
    (f : FullRootExteriorPolynomialChain r n)
    (S : Finset (PositiveRoot r)) :
    (fullRootExteriorUpperPolynomialAction r n γ *
      (actualExteriorRootCreation (PolynomialSpace r n) α *
        actualExteriorRootContraction (PolynomialSpace r n) β)) f S =
      if hα : α ∈ S then
        if hβ : β ∈ S.erase α then 0
        else (realExteriorRootSign S α *
            realExteriorRootSign (insert β (S.erase α)) β) •
          positiveRootUpperOperator n γ (f (insert β (S.erase α)))
      else 0 := by
  classical
  by_cases hα : α ∈ S
  · by_cases hβ : β ∈ S.erase α
    · simp only [Module.End.mul_apply, fullRootExteriorUpperPolynomialAction_apply,
        actualExteriorRootCreation_apply, actualExteriorRootContraction_apply,
        hα, hβ, ite_true, dite_true]
      split
      · simp only [smul_zero, map_zero]
      · next h =>
          exfalso
          apply h
          simpa only [Finset.mem_erase] using hβ
    · simp only [Module.End.mul_apply, fullRootExteriorUpperPolynomialAction_apply,
        actualExteriorRootCreation_apply, actualExteriorRootContraction_apply,
        hα, hβ, ite_true, dite_true, dite_false, map_smul]
      split
      · next h =>
          exfalso
          apply hβ
          simpa only [Finset.mem_erase] using h
      · simp only [map_smul, smul_smul]
        congr 2
        · congr 1
          ext δ
          simp
        · congr 1
          ext δ
          simp
  · simp only [Module.End.mul_apply, fullRootExteriorUpperPolynomialAction_apply,
      actualExteriorRootCreation_apply, hα, ite_false, dite_false, map_zero]

theorem rootJointHarmonicActionUpperRootStructureCross_apply_coe
    {r n k : ℕ} (lam : Fin (r + 1) → ℕ)
    (f : RootJointHarmonicChain n lam k)
    (S : AdmissibleRootWedge lam k) :
    (((rootJointHarmonicActionUpperRootStructureCross n lam k f S).val :
      youngMultihomogeneousSubmodule n (rootWedgeWeight lam S)) :
      PolynomialSpace r n) =
      ∑ α : PositiveRoot r,
        if hα : α ∈ S.val.val then
          ∑ β : PositiveRoot r,
            if hβ : β ∈ S.val.val then 0
            else if hadm : ∀ i,
                0 ≤ signedRootWeight lam (insert β (S.val.val.erase α)) i then
              ∑ γ : PositiveRoot r,
                if hγ : rootStructureConstant β γ α = 0 then 0
                else (rootSwapExteriorHodgeSign S α β *
                    rootStructureConstant β γ α) •
                  polarization r n (positiveRootFirst γ) (positiveRootSecond γ)
                    ((f (rootAdmissibleSwap lam S α β hα hβ hadm)).val :
                      PolynomialSpace r n)
            else 0
        else 0 := by
  classical
  rw [rootJointHarmonicActionUpperRootStructureCross_apply]
  simp only [Submodule.coe_sum]
  apply Finset.sum_congr rfl
  intro α _
  split_ifs with hα
  · simp only [Submodule.coe_sum]
    apply Finset.sum_congr rfl
    intro β _
    split_ifs with hβ hadm
    · simp
    · simp only [Submodule.coe_sum]
      apply Finset.sum_congr rfl
      intro γ _
      split_ifs with hγ
      · simp
      · simp only [Submodule.coe_smul]
        rw [rootSwapUpperStructureEdge_coe]
    · simp
  · simp

end

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 400000

open scoped BigOperators
open MetricCodes.Spherical.HigherHarmonicYoung

def rootJointHarmonicActionBracketMixed {r : ℕ}
    (n : ℕ) (lam : Fin (r + 1) → ℕ) (k : ℕ) :
    RootJointHarmonicChain n lam (k + 1) →ₗ[ℝ]
      RootJointHarmonicChain n lam (k + 1) :=
  (weightedExteriorActionCoboundary n lam k).comp
      (weightedRootBracketBoundary n lam k) +
    (weightedRootBracketBoundary n lam (k + 1)).comp
      (weightedExteriorActionCoboundary n lam (k + 1))

def rootJointHarmonicFullMixedHodge {r : ℕ}
    (n : ℕ) (lam : Fin (r + 1) → ℕ) (k : ℕ) :
    RootJointHarmonicChain n lam (k + 1) →ₗ[ℝ]
      RootJointHarmonicChain n lam (k + 1) :=
  (weightedExteriorActionCoboundary n lam k).comp
      (weightedRootBracketBoundary n lam k) +
    (weightedRootBracketCoboundary n lam k).comp
      (weightedExteriorActionDifferential n lam k) +
    (weightedExteriorActionDifferential n lam (k + 1)).comp
      (weightedRootBracketCoboundary n lam (k + 1)) +
    (weightedRootBracketBoundary n lam (k + 1)).comp
      (weightedExteriorActionCoboundary n lam (k + 1))

theorem rootJointHarmonicFullMixedHodge_eq_halves
    {r n k : ℕ} (lam : Fin (r + 1) → ℕ) :
    rootJointHarmonicFullMixedHodge n lam k =
      rootJointHarmonicActionBracketMixed n lam k +
        ((weightedRootBracketCoboundary n lam k).comp
          (weightedExteriorActionDifferential n lam k) +
        (weightedExteriorActionDifferential n lam (k + 1)).comp
          (weightedRootBracketCoboundary n lam (k + 1))) := by
  unfold rootJointHarmonicFullMixedHodge rootJointHarmonicActionBracketMixed
  abel

theorem rootJointHarmonicFullMixedHodge_eq_actionBracket_add_bracketAction
    {r n k : ℕ} (lam : Fin (r + 1) → ℕ) :
    rootJointHarmonicFullMixedHodge n lam k =
      rootJointHarmonicActionBracketMixed n lam k +
        rootJointHarmonicBracketActionMixed n lam k := by
  rw [rootJointHarmonicFullMixedHodge_eq_halves]
  rfl

theorem rootJointHarmonicFullMixedHodge_add_offDiagonal_eq_zero_of_halves
    {r n k : ℕ} (lam : Fin (r + 1) → ℕ)
    (hupper : rootJointHarmonicActionBracketMixed n lam k +
      rootJointHarmonicActionUpperRootStructureCross n lam (k + 1) = 0)
    (hlower : rootJointHarmonicBracketActionMixed n lam k +
      rootJointHarmonicActionLowerRootStructureCross n lam (k + 1) = 0) :
    rootJointHarmonicFullMixedHodge n lam k +
      rootJointHarmonicActionHodgeOffDiagonal n lam (k + 1) = 0 := by
  rw [rootJointHarmonicFullMixedHodge_eq_actionBracket_add_bracketAction]
  unfold rootJointHarmonicActionHodgeOffDiagonal
  calc
    (rootJointHarmonicActionBracketMixed n lam k +
        rootJointHarmonicBracketActionMixed n lam k) +
      (rootJointHarmonicActionUpperRootStructureCross n lam (k + 1) +
        rootJointHarmonicActionLowerRootStructureCross n lam (k + 1)) =
      (rootJointHarmonicActionBracketMixed n lam k +
        rootJointHarmonicActionUpperRootStructureCross n lam (k + 1)) +
      (rootJointHarmonicBracketActionMixed n lam k +
        rootJointHarmonicActionLowerRootStructureCross n lam (k + 1)) :=
      add_add_add_comm _ _ _ _
    _ = 0 := by rw [hupper, hlower, add_zero]

end

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 400000

open MetricCodes.Spherical.HigherHarmonicYoung

def rootPolynomialActionBracketMixed (r n k : ℕ) :
    RootPolynomialChain r n (k + 1) →ₗ[ℝ]
      RootPolynomialChain r n (k + 1) :=
  (rootActionCoboundary r n k).comp (rootBracketBoundary r n k) +
    (rootBracketBoundary r n (k + 1)).comp
      (rootActionCoboundary r n (k + 1))

theorem rootJointHarmonicPolynomialInclusion_actionBracketMixed_intertwines
    {r n k : ℕ} (lam : Fin (r + 1) → ℕ) :
    (rootJointHarmonicPolynomialInclusion n lam (k + 1)).comp
        (rootJointHarmonicActionBracketMixed n lam k) =
      (rootPolynomialActionBracketMixed r n k).comp
        (rootJointHarmonicPolynomialInclusion n lam (k + 1)) := by
  apply LinearMap.ext
  intro f
  have hfirst := LinearMap.congr_fun
    (rootJointHarmonicPolynomialInclusion_actionCoboundary_intertwines
      (n := n) (k := k) lam)
    (weightedRootBracketBoundary n lam k f)
  have hsecond := congrArg (rootActionCoboundary r n k)
    (LinearMap.congr_fun
      (rootJointHarmonicPolynomialInclusion_bracket_intertwines
        (n := n) (k := k) lam) f)
  have hthird := LinearMap.congr_fun
    (rootJointHarmonicPolynomialInclusion_bracket_intertwines
      (n := n) (k := k + 1) lam)
    (weightedExteriorActionCoboundary n lam (k + 1) f)
  have hfourth := congrArg (rootBracketBoundary r n (k + 1))
    (LinearMap.congr_fun
      (rootJointHarmonicPolynomialInclusion_actionCoboundary_intertwines
        (n := n) (k := k + 1) lam) f)
  change
    rootJointHarmonicPolynomialInclusion n lam (k + 1)
        (weightedExteriorActionCoboundary n lam k
          (weightedRootBracketBoundary n lam k f) +
          weightedRootBracketBoundary n lam (k + 1)
            (weightedExteriorActionCoboundary n lam (k + 1) f)) =
      rootActionCoboundary r n k
          (rootBracketBoundary r n k
            (rootJointHarmonicPolynomialInclusion n lam (k + 1) f)) +
        rootBracketBoundary r n (k + 1)
          (rootActionCoboundary r n (k + 1)
            (rootJointHarmonicPolynomialInclusion n lam (k + 1) f))
  rw [map_add]
  exact congrArg₂ (· + ·) (hfirst.trans hsecond) (hthird.trans hfourth)

end

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 9000000
set_option synthInstance.maxHeartbeats 500000

open scoped BigOperators
open MetricCodes.Spherical.HigherHarmonicYoung

attribute [local instance] Classical.propDecidable

def fullRootExteriorUpperRootStructureIncidence (r n : ℕ) :
    Module.End ℝ (FullRootExteriorPolynomialChain r n) :=
  ∑ α : PositiveRoot r, ∑ β : PositiveRoot r, ∑ γ : PositiveRoot r,
    rootStructureConstant β γ α •
      (fullRootExteriorUpperPolynomialAction r n γ *
        (actualExteriorRootCreation (PolynomialSpace r n) α *
          actualExteriorRootContraction (PolynomialSpace r n) β))

theorem rootStructureConstant_output_eq_left_zero {r : ℕ}
    (α β : PositiveRoot r) : rootStructureConstant α β α = 0 := by
  calc
    rootStructureConstant α β α = -rootStructureConstant β α α :=
      rootStructureConstant_swap β α α
    _ = 0 := by rw [rootStructureConstant_output_eq_right_zero, neg_zero]

theorem sum_root_pairs_eq_ordered_add_reverse
    {r : ℕ} {V : Type*} [AddCommGroup V]
    (F : PositiveRoot r → PositiveRoot r → V)
    (hzero : ∀ α β, ¬ α < β → ¬ β < α → F α β = 0) :
    (∑ α : PositiveRoot r, ∑ β : PositiveRoot r, F α β) =
      ∑ α : PositiveRoot r, ∑ β : PositiveRoot r,
        if α < β then F α β + F β α else 0 := by
  classical
  have hsplit :
      (∑ α : PositiveRoot r, ∑ β : PositiveRoot r, F α β) =
        (∑ α : PositiveRoot r, ∑ β : PositiveRoot r,
          if α < β then F α β else 0) +
        (∑ α : PositiveRoot r, ∑ β : PositiveRoot r,
          if β < α then F α β else 0) := by
    simp_rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro α _
    apply Finset.sum_congr rfl
    intro β _
    by_cases hαβ : α < β
    · have hβα : ¬ β < α := (lt_asymm hαβ)
      simp [hαβ, hβα]
    · by_cases hβα : β < α
      · simp [hαβ, hβα]
      · simp [hαβ, hβα, hzero α β hαβ hβα]
  have hreverse :
      (∑ α : PositiveRoot r, ∑ β : PositiveRoot r,
        if β < α then F α β else 0) =
      (∑ α : PositiveRoot r, ∑ β : PositiveRoot r,
        if α < β then F β α else 0) := by
    rw [Finset.sum_comm]
  rw [hsplit, hreverse, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro α _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro β _
  split_ifs <;> simp

theorem fullRootExteriorActionCoboundary_bracket_eq_neg_upperStructure
    (r n : ℕ) :
    fullRootExteriorActionCoboundary r n * fullRootExteriorBracket r n +
      fullRootExteriorBracket r n * fullRootExteriorActionCoboundary r n =
      -fullRootExteriorUpperRootStructureIncidence r n := by
  classical
  rw [fullRootExteriorActionCoboundary_bracket_anticommute]
  let F : PositiveRoot r → PositiveRoot r →
      Module.End ℝ (FullRootExteriorPolynomialChain r n) :=
    fun α β => ∑ γ : PositiveRoot r,
      rootStructureConstant α β γ •
        (fullRootExteriorUpperPolynomialAction r n β *
          (actualExteriorRootCreation (PolynomialSpace r n) γ *
            actualExteriorRootContraction (PolynomialSpace r n) α))
  have hzero : ∀ α β : PositiveRoot r,
      ¬ α < β → ¬ β < α → F α β = 0 := by
    intro α β hαβ hβα
    dsimp [F]
    apply Finset.sum_eq_zero
    intro γ _
    rw [rootStructureConstant_eq_zero_of_incomparable α β γ hαβ hβα]
    simp
  have hsplit := sum_root_pairs_eq_ordered_add_reverse F hzero
  have hincidence : fullRootExteriorUpperRootStructureIncidence r n =
      ∑ α : PositiveRoot r, ∑ β : PositiveRoot r, F α β := by
    unfold fullRootExteriorUpperRootStructureIncidence
    dsimp [F]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro β _
    rw [Finset.sum_comm]
  rw [hincidence, hsplit, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro α _
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro β _
  split_ifs with hαβ
  · dsimp [F]
    rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro γ _
    rw [rootStructureConstant_swap β α γ]
    module
  · simp

theorem fullRootExteriorUpperRootStructureIncidence_zeroExtension_apply
    {r n k : ℕ} (lam : Fin (r + 1) → ℕ)
    (f : RootJointHarmonicChain n lam k)
    (S : AdmissibleRootWedge lam k) :
    fullRootExteriorUpperRootStructureIncidence r n
        (rootPolynomialChainZeroExtension r n k
          (rootJointHarmonicPolynomialInclusion n lam k f)) S.val.val =
      (((rootJointHarmonicActionUpperRootStructureCross n lam k f S).val :
        youngMultihomogeneousSubmodule n (rootWedgeWeight lam S)) :
        PolynomialSpace r n) := by
  classical
  rw [rootJointHarmonicActionUpperRootStructureCross_apply_coe]
  unfold fullRootExteriorUpperRootStructureIncidence
  simp only [LinearMap.sum_apply, Finset.sum_apply, LinearMap.smul_apply,
    Pi.smul_apply]
  apply Finset.sum_congr rfl
  intro α _
  by_cases hα : α ∈ S.val.val
  · rw [dif_pos hα]
    have hkpos : 0 < k := by
      have hcardpos : 0 < S.val.val.card := Finset.card_pos.mpr ⟨α, hα⟩
      simpa [S.val.property] using hcardpos
    apply Finset.sum_congr rfl
    intro β _
    by_cases hβ : β ∈ S.val.val
    · rw [dif_pos hβ]
      apply Finset.sum_eq_zero
      intro γ _
      by_cases heq : β = α
      · subst β
        simp [rootStructureConstant_output_eq_left_zero]
      · have herase : β ∈ S.val.val.erase α := by
          simp [hβ, heq]
        rw [fullRootExteriorUpperStructureAtom_apply]
        simp [hα, herase]
    · rw [dif_neg hβ]
      have herase : β ∉ S.val.val.erase α := by
        exact fun h => hβ (Finset.mem_of_mem_erase h)
      by_cases hadm : ∀ i,
          0 ≤ signedRootWeight lam (insert β (S.val.val.erase α)) i
      · rw [dif_pos hadm]
        apply Finset.sum_congr rfl
        intro γ _
        by_cases hγ : rootStructureConstant β γ α = 0
        · rw [dif_pos hγ]
          simp [hγ]
        · rw [dif_neg hγ, fullRootExteriorUpperStructureAtom_apply]
          simp only [hα, herase, ↓reduceIte]
          have hcard : (insert β (S.val.val.erase α)).card = k := by
            rw [Finset.card_insert_of_notMem herase,
              Finset.card_erase_of_mem hα, S.val.property]
            omega
          let W : RootWedge r k :=
            ⟨insert β (S.val.val.erase α), hcard⟩
          let U : AdmissibleRootWedge lam k := ⟨W, hadm⟩
          have hswap :
              rootAdmissibleSwap lam S α β hα hβ hadm = U := by
            apply Subtype.ext
            apply Subtype.ext
            rfl
          have hinclusion :
              rootPolynomialChainZeroExtension r n k
                  (rootJointHarmonicPolynomialInclusion n lam k f)
                  (insert β (S.val.val.erase α)) =
                ((f U).val : PolynomialSpace r n) := by
            change
              rootPolynomialChainZeroExtension r n k
                (rootJointHarmonicPolynomialInclusion n lam k f) W.val = _
            rw [rootPolynomialChainZeroExtension_wedge]
            change rootJointHarmonicPolynomialInclusion n lam k f U.val = _
            exact rootJointHarmonicPolynomialInclusion_apply_admissible lam f U
          rw [hinclusion, hswap]
          change
            rootStructureConstant β γ α •
              ((realExteriorRootSign S.val.val α *
                realExteriorRootSign (insert β (S.val.val.erase α)) β) •
                positiveRootUpperOperator n γ
                  ((f U).val : PolynomialSpace r n)) =
            (rootSwapExteriorHodgeSign S α β *
              rootStructureConstant β γ α) •
              polarization r n (positiveRootFirst γ)
                (positiveRootSecond γ) ((f U).val : PolynomialSpace r n)
          unfold rootSwapExteriorHodgeSign positiveRootUpperOperator
          rw [smul_smul]
          congr 1
          ring
      · rw [dif_neg hadm]
        apply Finset.sum_eq_zero
        intro γ _
        rw [fullRootExteriorUpperStructureAtom_apply]
        simp only [hα, herase, ↓reduceIte]
        have hcard : (insert β (S.val.val.erase α)).card = k := by
          rw [Finset.card_insert_of_notMem herase,
            Finset.card_erase_of_mem hα, S.val.property]
          omega
        let W : RootWedge r k :=
          ⟨insert β (S.val.val.erase α), hcard⟩
        have hzero :
            rootJointHarmonicPolynomialInclusion n lam k f W = 0 := by
          simp [rootJointHarmonicPolynomialInclusion, W, hadm]
        change
          rootStructureConstant β γ α •
            ((realExteriorRootSign S.val.val α *
              realExteriorRootSign (insert β (S.val.val.erase α)) β) •
              positiveRootUpperOperator n γ
                (rootPolynomialChainZeroExtension r n k
                  (rootJointHarmonicPolynomialInclusion n lam k f) W.val)) = 0
        rw [rootPolynomialChainZeroExtension_wedge, hzero, map_zero]
        simp
  · rw [dif_neg hα]
    apply Finset.sum_eq_zero
    intro β _
    apply Finset.sum_eq_zero
    intro γ _
    rw [fullRootExteriorUpperStructureAtom_apply]
    simp [hα]

theorem rootJointHarmonicActionBracketMixed_add_upperStructure_eq_zero
    {r n k : ℕ} (lam : Fin (r + 1) → ℕ) :
    rootJointHarmonicActionBracketMixed n lam k +
      rootJointHarmonicActionUpperRootStructureCross n lam (k + 1) = 0 := by
  apply LinearMap.ext
  intro f
  funext S
  apply Subtype.ext
  apply Subtype.ext
  let g : RootPolynomialChain r n (k + 1) :=
    rootJointHarmonicPolynomialInclusion n lam (k + 1) f
  have hmixed := LinearMap.congr_fun
    (rootJointHarmonicPolynomialInclusion_actionBracketMixed_intertwines lam) f
  have hmixedS := congrFun hmixed S.val
  have hfull := congrArg
    (fun L : Module.End ℝ (FullRootExteriorPolynomialChain r n) =>
      L (rootPolynomialChainZeroExtension r n (k + 1) g) S.val.val)
    (fullRootExteriorActionCoboundary_bracket_eq_neg_upperStructure r n)
  simp only [LinearMap.add_apply, Pi.add_apply, Module.End.mul_apply,
    LinearMap.neg_apply, Pi.neg_apply] at hfull
  rw [fullRootExteriorBracket_zeroExtension_eq_zeroExtension g,
    ← rootActionCoboundary_zeroExtension,
    ← rootActionCoboundary_zeroExtension g,
    fullRootExteriorBracket_zeroExtension_eq_zeroExtension,
    rootPolynomialChainZeroExtension_wedge,
    rootPolynomialChainZeroExtension_wedge] at hfull
  change
    (((rootJointHarmonicActionBracketMixed n lam k f S).val :
      youngMultihomogeneousSubmodule n (rootWedgeWeight lam S)) :
      PolynomialSpace r n) +
      (((rootJointHarmonicActionUpperRootStructureCross n lam (k + 1) f S).val :
        youngMultihomogeneousSubmodule n (rootWedgeWeight lam S)) :
        PolynomialSpace r n) = 0
  change
    rootJointHarmonicPolynomialInclusion n lam (k + 1)
        (rootJointHarmonicActionBracketMixed n lam k f) S.val =
      rootPolynomialActionBracketMixed r n k g S.val at hmixedS
  rw [rootJointHarmonicPolynomialInclusion_apply_admissible] at hmixedS
  rw [hmixedS]
  change
    rootActionCoboundary r n k (rootBracketBoundary r n k g) S.val +
        rootBracketBoundary r n (k + 1)
          (rootActionCoboundary r n (k + 1) g) S.val +
      (((rootJointHarmonicActionUpperRootStructureCross n lam (k + 1) f S).val :
        youngMultihomogeneousSubmodule n (rootWedgeWeight lam S)) :
        PolynomialSpace r n) = 0
  rw [hfull]
  rw [fullRootExteriorUpperRootStructureIncidence_zeroExtension_apply lam f S]
  exact neg_add_cancel _

end

noncomputable section

set_option autoImplicit false

open MetricCodes.Spherical.HigherHarmonicYoung

theorem rootChevalleyEilenbergBoundary_comp_self_of_actionBracket
    (r n k : ℕ)
    (ha :
      (rootActionBoundary r n k).comp
          (rootActionBoundary r n (k + 1)) +
        (rootActionBoundary r n k).comp
          (rootBracketBoundary r n (k + 1)) +
        (rootBracketBoundary r n k).comp
          (rootActionBoundary r n (k + 1)) = 0)
    (hb :
      (rootBracketBoundary r n k).comp
        (rootBracketBoundary r n (k + 1)) = 0) :
    (rootChevalleyEilenbergBoundary r n k).comp
      (rootChevalleyEilenbergBoundary r n (k + 1)) = 0 := by
  change
    (rootActionBoundary r n k + rootBracketBoundary r n k).comp
      (rootActionBoundary r n (k + 1) +
        rootBracketBoundary r n (k + 1)) = 0
  rw [LinearMap.add_comp, LinearMap.comp_add, LinearMap.comp_add]
  have hreassoc :
      (rootActionBoundary r n k).comp
          (rootActionBoundary r n (k + 1)) +
        (rootActionBoundary r n k).comp
          (rootBracketBoundary r n (k + 1)) +
        ((rootBracketBoundary r n k).comp
          (rootActionBoundary r n (k + 1)) +
          (rootBracketBoundary r n k).comp
            (rootBracketBoundary r n (k + 1))) =
      ((rootActionBoundary r n k).comp
          (rootActionBoundary r n (k + 1)) +
        (rootActionBoundary r n k).comp
          (rootBracketBoundary r n (k + 1)) +
        (rootBracketBoundary r n k).comp
          (rootActionBoundary r n (k + 1))) +
        (rootBracketBoundary r n k).comp
          (rootBracketBoundary r n (k + 1)) := by
    abel
  rw [hreassoc, ha, hb, add_zero]

theorem weightedChevalleyEilenbergDifferential_comp_self_of_unweighted
    {r n k : ℕ} (lam : Fin (r + 1) → ℕ)
    (h : (rootChevalleyEilenbergBoundary r n k).comp
      (rootChevalleyEilenbergBoundary r n (k + 1)) = 0) :
    (weightedChevalleyEilenbergDifferential n lam k).comp
      (weightedChevalleyEilenbergDifferential n lam (k + 1)) = 0 := by
  apply LinearMap.ext
  intro f
  apply (rootJointHarmonicPolynomialInclusion_injective lam)
  change
    rootJointHarmonicPolynomialInclusion n lam k
        (weightedChevalleyEilenbergDifferential n lam k
          (weightedChevalleyEilenbergDifferential n lam (k + 1) f)) =
      rootJointHarmonicPolynomialInclusion n lam k 0
  rw [map_zero]
  have hfirst := LinearMap.congr_fun
    (rootJointHarmonicPolynomialInclusion_chevalley_intertwines
      (n := n) (k := k) lam)
      (weightedChevalleyEilenbergDifferential n lam (k + 1) f)
  change
    rootJointHarmonicPolynomialInclusion n lam k
        (weightedChevalleyEilenbergDifferential n lam k
          (weightedChevalleyEilenbergDifferential n lam (k + 1) f)) =
      rootChevalleyEilenbergBoundary r n k
        (rootJointHarmonicPolynomialInclusion n lam (k + 1)
          (weightedChevalleyEilenbergDifferential n lam (k + 1) f))
    at hfirst
  have hsecond := LinearMap.congr_fun
    (rootJointHarmonicPolynomialInclusion_chevalley_intertwines
      (n := n) (k := k + 1) lam) f
  change
    rootJointHarmonicPolynomialInclusion n lam (k + 1)
        (weightedChevalleyEilenbergDifferential n lam (k + 1) f) =
      rootChevalleyEilenbergBoundary r n (k + 1)
        (rootJointHarmonicPolynomialInclusion n lam (k + 2) f)
    at hsecond
  change
    rootJointHarmonicPolynomialInclusion n lam k
        (weightedChevalleyEilenbergDifferential n lam k
          (weightedChevalleyEilenbergDifferential n lam (k + 1) f)) = 0
  rw [hfirst, hsecond]
  exact LinearMap.congr_fun h
    (rootJointHarmonicPolynomialInclusion n lam (k + 2) f)

end

end UniversalBGGRootComplex

noncomputable section

set_option autoImplicit false

private theorem core_inner_comm_metriccodes2_16f8f8ca {V : Type*}
    [AddCommGroup V] [Module ℝ V]
    (c : InnerProductSpace.Core ℝ V) (x y : V) :
    c.inner x y = c.inner y x := by
  simpa using c.conj_inner_symm y x

private theorem core_inner_add_right_metriccodes2_16f8f8ca {V : Type*}
    [AddCommGroup V] [Module ℝ V]
    (c : InnerProductSpace.Core ℝ V) (x y z : V) :
    c.inner x (y + z) = c.inner x y + c.inner x z := by
  rw [core_inner_comm_metriccodes2_16f8f8ca c x (y + z), c.add_left,
    core_inner_comm_metriccodes2_16f8f8ca c y x, core_inner_comm_metriccodes2_16f8f8ca c z x]

theorem fischerCore_injective_of_coercive_add_adjoint_squares
    {E F G : Type*}
    [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F]
    [AddCommGroup G] [Module ℝ G]
    (cE : InnerProductSpace.Core ℝ E)
    (cF : InnerProductSpace.Core ℝ F)
    (cG : InnerProductSpace.Core ℝ G)
    (L : F →ₗ[ℝ] F)
    (B : F →ₗ[ℝ] E) (Bstar : E →ₗ[ℝ] F)
    (C : G →ₗ[ℝ] F) (Cstar : F →ₗ[ℝ] G)
    (hBstar : ∀ x : E, ∀ y : F,
      cF.inner (Bstar x) y = cE.inner x (B y))
    (hCstar : ∀ x : F, ∀ y : G,
      cG.inner (Cstar x) y = cF.inner x (C y))
    (hL : ∀ x : F, x ≠ 0 → 0 < cF.inner x (L x)) :
    Function.Injective
      (L + Bstar.comp B + C.comp Cstar) := by
  intro x y hxy
  apply sub_eq_zero.mp
  let z : F := x - y
  have hz : (L + Bstar.comp B + C.comp Cstar) z = 0 := by
    change (L + Bstar.comp B + C.comp Cstar) (x - y) = 0
    rw [map_sub, hxy, sub_self]
  by_contra hnonzero
  have henergy :
      cF.inner z (L z) +
        cE.inner (B z) (B z) +
        cG.inner (Cstar z) (Cstar z) = 0 := by
    have hzero :
        cF.inner z ((L + Bstar.comp B + C.comp Cstar) z) = 0 := by
      rw [hz]
      rw [core_inner_comm_metriccodes2_16f8f8ca]
      simpa using cF.smul_left z z (0 : ℝ)
    simp only [LinearMap.add_apply, LinearMap.comp_apply,
      core_inner_add_right_metriccodes2_16f8f8ca] at hzero
    have hB : cF.inner z (Bstar (B z)) =
        cE.inner (B z) (B z) := by
      rw [core_inner_comm_metriccodes2_16f8f8ca cF z (Bstar (B z))]
      exact hBstar (B z) z
    have hC : cF.inner z (C (Cstar z)) =
        cG.inner (Cstar z) (Cstar z) :=
      (hCstar z (Cstar z)).symm
    rwa [hB, hC] at hzero
  have hpositive : 0 < cF.inner z (L z) := hL z hnonzero
  have hBnonneg : 0 ≤ cE.inner (B z) (B z) := by
    simpa using cE.re_inner_nonneg (B z)
  have hCnonneg : 0 ≤ cG.inner (Cstar z) (Cstar z) := by
    simpa using cG.re_inner_nonneg (Cstar z)
  linarith

theorem bgg_range_eq_ker_of_coercive_add_adjoint_squares
    {E F G U V : Type*}
    [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F]
    [AddCommGroup G] [Module ℝ G]
    [AddCommGroup U] [Module ℝ U]
    [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    [FiniteDimensional ℝ G]
    (cE : InnerProductSpace.Core ℝ E)
    (cF : InnerProductSpace.Core ℝ F)
    (cG : InnerProductSpace.Core ℝ G)
    (cU : InnerProductSpace.Core ℝ U)
    (cV : InnerProductSpace.Core ℝ V)
    (d : F →ₗ[ℝ] E) (dStar : E →ₗ[ℝ] F)
    (e : G →ₗ[ℝ] F) (eStar : F →ₗ[ℝ] G)
    (L : F →ₗ[ℝ] F)
    (B : F →ₗ[ℝ] U) (Bstar : U →ₗ[ℝ] F)
    (C : V →ₗ[ℝ] F) (Cstar : F →ₗ[ℝ] V)
    (hdStar : ∀ x : E, ∀ y : F,
      cF.inner (dStar x) y = cE.inner x (d y))
    (heStar : ∀ x : F, ∀ y : G,
      cG.inner (eStar x) y = cF.inner x (e y))
    (hBstar : ∀ x : U, ∀ y : F,
      cF.inner (Bstar x) y = cU.inner x (B y))
    (hCstar : ∀ x : F, ∀ y : V,
      cV.inner (Cstar x) y = cF.inner x (C y))
    (hchain : d.comp e = 0)
    (hdecomposition :
      dStar.comp d + e.comp eStar =
        L + Bstar.comp B + C.comp Cstar)
    (hL : ∀ x : F, x ≠ 0 → 0 < cF.inner x (L x)) :
    LinearMap.range e = LinearMap.ker d := by
  apply bgg_range_eq_ker_of_fischerCore_hodgeLaplacian_injective
    cE cF cG d dStar e eStar hdStar heStar hchain
  rw [hdecomposition]
  exact fischerCore_injective_of_coercive_add_adjoint_squares
    cU cF cV L B Bstar C Cstar hBstar hCstar hL

end

namespace UniversalBGGRootComplex

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 4000
set_option synthInstance.maxHeartbeats 500000

open MetricCodes.Spherical.HigherHarmonicYoung

def weightedChevalleyEilenbergCoboundary {r : ℕ}
    (n : ℕ) (lam : Fin (r + 1) → ℕ) (k : ℕ) :
    RootJointHarmonicChain n lam k →ₗ[ℝ]
      RootJointHarmonicChain n lam (k + 1) :=
  weightedExteriorActionCoboundary n lam k +
    weightedRootBracketCoboundary n lam k

private theorem ceFischerCore_inner_comm_metriccodes2_1a8ab4cc
    {V : Type*} [AddCommGroup V] [Module ℝ V]
    (c : InnerProductSpace.Core ℝ V) (x y : V) :
    c.inner x y = c.inner y x := by
  simpa using c.conj_inner_symm y x

private theorem ceFischerCore_add_right_metriccodes2_1a8ab4cc
    {V : Type*} [AddCommGroup V] [Module ℝ V]
    (c : InnerProductSpace.Core ℝ V) (x y z : V) :
    c.inner x (y + z) = c.inner x y + c.inner x z := by
  rw [ceFischerCore_inner_comm_metriccodes2_1a8ab4cc c x (y + z), c.add_left,
    ceFischerCore_inner_comm_metriccodes2_1a8ab4cc c y x,
    ceFischerCore_inner_comm_metriccodes2_1a8ab4cc c z x]

theorem weightedChevalleyEilenberg_fischer_adjoint
    {r n k : ℕ} (lam : Fin (r + 1) → ℕ)
    (p : RootJointHarmonicChain n lam (k + 1))
    (q : RootJointHarmonicChain n lam k) :
    (rootJointHarmonicChainFischerCore n lam k).inner
        (weightedChevalleyEilenbergDifferential n lam k p) q =
      (rootJointHarmonicChainFischerCore n lam (k + 1)).inner
        p (weightedChevalleyEilenbergCoboundary n lam k q) := by
  change
    (rootJointHarmonicChainFischerCore n lam k).inner
      (weightedExteriorActionDifferential n lam k p +
        weightedRootBracketBoundary n lam k p) q =
      (rootJointHarmonicChainFischerCore n lam (k + 1)).inner p
        (weightedExteriorActionCoboundary n lam k q +
          weightedRootBracketCoboundary n lam k q)
  calc
    _ = (rootJointHarmonicChainFischerCore n lam k).inner
          (weightedExteriorActionDifferential n lam k p) q +
        (rootJointHarmonicChainFischerCore n lam k).inner
          (weightedRootBracketBoundary n lam k p) q :=
      (rootJointHarmonicChainFischerCore n lam k).add_left _ _ _
    _ = (rootJointHarmonicChainFischerCore n lam (k + 1)).inner p
          (weightedExteriorActionCoboundary n lam k q) +
        (rootJointHarmonicChainFischerCore n lam (k + 1)).inner p
          (weightedRootBracketCoboundary n lam k q) := by
      rw [weightedExteriorActionDifferential_fischer_adjoint,
        weightedRootBracketBoundary_fischer_adjoint]
    _ = _ :=
      (ceFischerCore_add_right_metriccodes2_1a8ab4cc
        (rootJointHarmonicChainFischerCore n lam (k + 1)) p _ _).symm

theorem weightedChevalleyEilenberg_fischer_adjoint_reverse
    {r n k : ℕ} (lam : Fin (r + 1) → ℕ)
    (q : RootJointHarmonicChain n lam k)
    (p : RootJointHarmonicChain n lam (k + 1)) :
    (rootJointHarmonicChainFischerCore n lam (k + 1)).inner
        (weightedChevalleyEilenbergCoboundary n lam k q) p =
      (rootJointHarmonicChainFischerCore n lam k).inner
        q (weightedChevalleyEilenbergDifferential n lam k p) := by
  calc
    _ = (rootJointHarmonicChainFischerCore n lam (k + 1)).inner
          p (weightedChevalleyEilenbergCoboundary n lam k q) :=
      ceFischerCore_inner_comm_metriccodes2_1a8ab4cc _ _ _
    _ = (rootJointHarmonicChainFischerCore n lam k).inner
          (weightedChevalleyEilenbergDifferential n lam k p) q :=
      (weightedChevalleyEilenberg_fischer_adjoint lam p q).symm
    _ = _ := ceFischerCore_inner_comm_metriccodes2_1a8ab4cc _ _ _

theorem weightedRootBracketBoundary_fischer_adjoint_reverse
    {r n k : ℕ} (lam : Fin (r + 1) → ℕ)
    (q : RootJointHarmonicChain n lam k)
    (p : RootJointHarmonicChain n lam (k + 1)) :
    (rootJointHarmonicChainFischerCore n lam (k + 1)).inner
        (weightedRootBracketCoboundary n lam k q) p =
      (rootJointHarmonicChainFischerCore n lam k).inner
        q (weightedRootBracketBoundary n lam k p) := by
  calc
    _ = (rootJointHarmonicChainFischerCore n lam (k + 1)).inner
          p (weightedRootBracketCoboundary n lam k q) :=
      ceFischerCore_inner_comm_metriccodes2_1a8ab4cc _ _ _
    _ = (rootJointHarmonicChainFischerCore n lam k).inner
          (weightedRootBracketBoundary n lam k p) q :=
      (weightedRootBracketBoundary_fischer_adjoint lam p q).symm
    _ = _ := ceFischerCore_inner_comm_metriccodes2_1a8ab4cc _ _ _

theorem weightedChevalleyEilenberg_exact_of_hodge_diagonal
    {r n k : ℕ} (lam : Fin (r + 1) → ℕ)
    (hdom : Antitone lam)
    (L : RootJointHarmonicChain n lam (k + 1) →ₗ[ℝ]
      RootJointHarmonicChain n lam (k + 1))
    (hchain :
      (weightedChevalleyEilenbergDifferential n lam k).comp
        (weightedChevalleyEilenbergDifferential n lam (k + 1)) = 0)
    (hmixed :
      ((weightedExteriorActionCoboundary n lam k).comp
          (weightedExteriorActionDifferential n lam k) +
        (weightedExteriorActionDifferential n lam (k + 1)).comp
          (weightedExteriorActionCoboundary n lam (k + 1))) +
      ((weightedExteriorActionCoboundary n lam k).comp
          (weightedRootBracketBoundary n lam k) +
        (weightedRootBracketCoboundary n lam k).comp
          (weightedExteriorActionDifferential n lam k) +
        (weightedExteriorActionDifferential n lam (k + 1)).comp
          (weightedRootBracketCoboundary n lam (k + 1)) +
        (weightedRootBracketBoundary n lam (k + 1)).comp
          (weightedExteriorActionCoboundary n lam (k + 1))) = L)
    (hLge : ∀ f : RootJointHarmonicChain n lam (k + 1),
      (rootJointHarmonicChainFischerCore n lam (k + 1)).inner f
        (rootJointHarmonicIncludedDescendingFischerLaplacian
          n lam (k + 1) f) ≤
      (rootJointHarmonicChainFischerCore n lam (k + 1)).inner f (L f)) :
    LinearMap.range
        (weightedChevalleyEilenbergDifferential n lam (k + 1)) =
      LinearMap.ker
        (weightedChevalleyEilenbergDifferential n lam k) := by
  apply bgg_range_eq_ker_of_coercive_add_adjoint_squares
    (rootJointHarmonicChainFischerCore n lam k)
    (rootJointHarmonicChainFischerCore n lam (k + 1))
    (rootJointHarmonicChainFischerCore n lam (k + 2))
    (rootJointHarmonicChainFischerCore n lam k)
    (rootJointHarmonicChainFischerCore n lam (k + 2))
    (weightedChevalleyEilenbergDifferential n lam k)
    (weightedChevalleyEilenbergCoboundary n lam k)
    (weightedChevalleyEilenbergDifferential n lam (k + 1))
    (weightedChevalleyEilenbergCoboundary n lam (k + 1))
    L
    (weightedRootBracketBoundary n lam k)
    (weightedRootBracketCoboundary n lam k)
    (weightedRootBracketBoundary n lam (k + 1))
    (weightedRootBracketCoboundary n lam (k + 1))
  · intro x y
    exact weightedChevalleyEilenberg_fischer_adjoint_reverse lam x y
  · intro x y
    exact weightedChevalleyEilenberg_fischer_adjoint_reverse lam x y
  · intro x y
    exact weightedRootBracketBoundary_fischer_adjoint_reverse lam x y
  · intro x y
    exact weightedRootBracketBoundary_fischer_adjoint_reverse lam x y
  · exact hchain
  · apply LinearMap.ext
    intro f
    have h := LinearMap.congr_fun hmixed f
    simp only [LinearMap.add_apply, LinearMap.comp_apply,
      weightedChevalleyEilenbergCoboundary,
      weightedChevalleyEilenbergDifferential, map_add] at h ⊢
    rw [← h]
    abel
  · intro f hf
    exact lt_of_lt_of_le
      (rootJointHarmonicIncludedDescendingFischerLaplacian_energy_pos
        lam hdom (by omega) f hf)
      (hLge f)

end

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 400000

open MetricCodes.Spherical.HigherHarmonicYoung

theorem rootJointHarmonic_action_plus_mixed_hodge_eq_diagonal_of_cross_cancellation
    {r n k : ℕ} (lam : Fin (r + 1) → ℕ)
    (haction :
      (weightedExteriorActionCoboundary n lam k).comp
          (weightedExteriorActionDifferential n lam k) +
        (weightedExteriorActionDifferential n lam (k + 1)).comp
          (weightedExteriorActionCoboundary n lam (k + 1)) =
        rootJointHarmonicHodgeDiagonal n lam (k + 1) +
          rootJointHarmonicActionHodgeOffDiagonal n lam (k + 1))
    (hmixed :
      rootJointHarmonicFullMixedHodge n lam k +
        rootJointHarmonicActionHodgeOffDiagonal n lam (k + 1) = 0) :
    ((weightedExteriorActionCoboundary n lam k).comp
          (weightedExteriorActionDifferential n lam k) +
        (weightedExteriorActionDifferential n lam (k + 1)).comp
          (weightedExteriorActionCoboundary n lam (k + 1))) +
      rootJointHarmonicFullMixedHodge n lam k =
        rootJointHarmonicHodgeDiagonal n lam (k + 1) := by
  rw [haction]
  calc
    (rootJointHarmonicHodgeDiagonal n lam (k + 1) +
        rootJointHarmonicActionHodgeOffDiagonal n lam (k + 1)) +
        rootJointHarmonicFullMixedHodge n lam k =
      rootJointHarmonicHodgeDiagonal n lam (k + 1) +
        (rootJointHarmonicFullMixedHodge n lam k +
          rootJointHarmonicActionHodgeOffDiagonal n lam (k + 1)) := by
            abel
    _ = rootJointHarmonicHodgeDiagonal n lam (k + 1) := by
      rw [hmixed, add_zero]

theorem weightedChevalleyEilenberg_mixed_hodge_eq_diagonal_of_root_cross_halves
    {r n k : ℕ} (lam : Fin (r + 1) → ℕ)
    (haction :
      (weightedExteriorActionCoboundary n lam k).comp
          (weightedExteriorActionDifferential n lam k) +
        (weightedExteriorActionDifferential n lam (k + 1)).comp
          (weightedExteriorActionCoboundary n lam (k + 1)) =
        rootJointHarmonicHodgeDiagonal n lam (k + 1) +
          rootJointHarmonicActionHodgeOffDiagonal n lam (k + 1))
    (hupper :
      rootJointHarmonicActionBracketMixed n lam k +
        rootJointHarmonicActionUpperRootStructureCross n lam (k + 1) = 0)
    (hlower :
      rootJointHarmonicBracketActionMixed n lam k +
        rootJointHarmonicActionLowerRootStructureCross n lam (k + 1) = 0) :
    ((weightedExteriorActionCoboundary n lam k).comp
        (weightedExteriorActionDifferential n lam k) +
      (weightedExteriorActionDifferential n lam (k + 1)).comp
        (weightedExteriorActionCoboundary n lam (k + 1))) +
      ((weightedExteriorActionCoboundary n lam k).comp
          (weightedRootBracketBoundary n lam k) +
        (weightedRootBracketCoboundary n lam k).comp
          (weightedExteriorActionDifferential n lam k) +
        (weightedExteriorActionDifferential n lam (k + 1)).comp
          (weightedRootBracketCoboundary n lam (k + 1)) +
        (weightedRootBracketBoundary n lam (k + 1)).comp
          (weightedExteriorActionCoboundary n lam (k + 1))) =
      rootJointHarmonicHodgeDiagonal n lam (k + 1) := by
  exact rootJointHarmonic_action_plus_mixed_hodge_eq_diagonal_of_cross_cancellation
    lam haction
      (rootJointHarmonicFullMixedHodge_add_offDiagonal_eq_zero_of_halves
        lam hupper hlower)

end

noncomputable section

set_option autoImplicit false

open MetricCodes.Spherical.HigherHarmonicYoung

theorem rootActionBracketBoundary_mixed_comp_self_zero
    (r n k : ℕ) :
    (rootActionBoundary r n k).comp
        (rootActionBoundary r n (k + 1)) +
      (rootActionBoundary r n k).comp
        (rootBracketBoundary r n (k + 1)) +
      (rootBracketBoundary r n k).comp
        (rootActionBoundary r n (k + 1)) = 0 := by
  apply LinearMap.ext
  intro f
  funext T
  exact rootActionBracketBoundary_mixed_square_eq_zero f T

theorem rootBracketBoundary_comp_self_zero (r n k : ℕ) :
    (rootBracketBoundary r n k).comp
      (rootBracketBoundary r n (k + 1)) = 0 := by
  apply LinearMap.ext
  intro f
  funext T
  exact rootBracketBoundary_comp_self_apply_eq_zero f T

theorem rootChevalleyEilenbergBoundary_comp_self_zero (r n k : ℕ) :
    (rootChevalleyEilenbergBoundary r n k).comp
      (rootChevalleyEilenbergBoundary r n (k + 1)) = 0 :=
  rootChevalleyEilenbergBoundary_comp_self_of_actionBracket r n k
    (rootActionBracketBoundary_mixed_comp_self_zero r n k)
    (rootBracketBoundary_comp_self_zero r n k)

theorem weightedChevalleyEilenbergDifferential_comp_self_zero
    {r n k : ℕ} (lam : Fin (r + 1) → ℕ) :
    (weightedChevalleyEilenbergDifferential n lam k).comp
      (weightedChevalleyEilenbergDifferential n lam (k + 1)) = 0 :=
  weightedChevalleyEilenbergDifferential_comp_self_of_unweighted lam
    (rootChevalleyEilenbergBoundary_comp_self_zero r n k)

theorem weightedChevalleyEilenberg_exact_of_hodge_root_identities
    {r n k : ℕ} (lam : Fin (r + 1) → ℕ)
    (hdom : Antitone lam)
    (haction :
      (weightedExteriorActionCoboundary n lam k).comp
          (weightedExteriorActionDifferential n lam k) +
        (weightedExteriorActionDifferential n lam (k + 1)).comp
          (weightedExteriorActionCoboundary n lam (k + 1)) =
        rootJointHarmonicHodgeDiagonal n lam (k + 1) +
          rootJointHarmonicActionHodgeOffDiagonal n lam (k + 1))
    (hupper :
      rootJointHarmonicActionBracketMixed n lam k +
        rootJointHarmonicActionUpperRootStructureCross n lam (k + 1) = 0)
    (hlower :
      rootJointHarmonicBracketActionMixed n lam k +
        rootJointHarmonicActionLowerRootStructureCross n lam (k + 1) = 0) :
    LinearMap.range
        (weightedChevalleyEilenbergDifferential n lam (k + 1)) =
      LinearMap.ker
        (weightedChevalleyEilenbergDifferential n lam k) := by
  apply weightedChevalleyEilenberg_exact_of_hodge_diagonal
    lam hdom (rootJointHarmonicHodgeDiagonal n lam (k + 1))
  · exact weightedChevalleyEilenbergDifferential_comp_self_zero lam
  · exact weightedChevalleyEilenberg_mixed_hodge_eq_diagonal_of_root_cross_halves
      lam haction hupper hlower
  · exact rootJointHarmonicHodgeDiagonal_energy_ge_included lam

end

end UniversalBGGRootComplex

end HigherHarmonicYoung

end Spherical

end MetricCodes
