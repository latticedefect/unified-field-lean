import Vendor.Whole.Dec24.MetricCodes.Part08
-- PORT: lines 92977 to 111505 of the source file (MetricCodes.lean); the file is split at top-level boundaries,
-- and the top-level options set before line 92977 are set again here.
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unnecessarySimpa false
set_option maxHeartbeats 1800000

noncomputable section

set_option autoImplicit false

namespace MetricCodes.Spherical.HigherHarmonicYoung.UniversalBGGRootComplex

open MetricCodes.Spherical.HigherHarmonicYoung

theorem weightedChevalleyEilenberg_exact
    {r n k : ℕ} (lam : Fin (r + 1) → ℕ)
    (hdom : Antitone lam) :
    LinearMap.range
        (weightedChevalleyEilenbergDifferential n lam (k + 1)) =
      LinearMap.ker
        (weightedChevalleyEilenbergDifferential n lam k) := by
  exact weightedChevalleyEilenberg_exact_of_hodge_root_identities lam hdom
    (weightedExteriorActionHodge_eq_diagonal_add_offDiagonal lam)
    (rootJointHarmonicActionBracketMixed_add_upperStructure_eq_zero lam)
    (rootJointHarmonicBracketActionMixed_add_lowerStructure_eq_zero lam)

end MetricCodes.Spherical.HigherHarmonicYoung.UniversalBGGRootComplex

namespace MetricCodes.Spherical.HigherHarmonicYoung

open MetricCodes.Spherical.HigherHierarchy
open MetricCodes.Spherical.HigherHarmonicYoung.UniversalBGGRootComplex

theorem weyl_dimension_eq_finrank_harmonicYoung
    {r n : ℕ} (hn : 2 * r + 4 ≤ n)
    (lam : Fin (r + 1) → ℕ) (hdom : Antitone lam) :
    Weyl.dimension n lam =
      (Module.finrank ℝ (HarmonicYoungSpace (n := n) lam) : ℝ) := by
  apply weyl_dimension_eq_finrank_harmonicYoung_of_chevalleyExactness hn lam
  intro k _
  exact weightedChevalleyEilenberg_exact lam hdom

end MetricCodes.Spherical.HigherHarmonicYoung

end

namespace MetricCodes

namespace Spherical

noncomputable section

set_option autoImplicit false

open scoped BigOperators InnerProductSpace TensorProduct

namespace HigherHarmonicYoung.AllRankFischerGramWeylRecurrence

open MetricCodes.Spherical.HigherChannel
open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRankInternalRowLowerGram
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRowRaiseLowerTensorTrace
open MetricCodes.Spherical.HigherHarmonicYoung.DeterminantVectors
open MetricCodes.Spherical.HigherYoungPenultimateRowProjectedLower

@[simp] theorem loweredInternalYoungWeight_raiseWeight
    {r : ℕ} (low : Fin (r + 1) → ℕ) (row : Fin (r + 1)) :
    loweredInternalYoungWeight (raiseWeight low row) row = low := by
  funext j
  by_cases hj : j = row
  · subst j
    simp [loweredInternalYoungWeight, raiseWeight]
  · simp [loweredInternalYoungWeight, raiseWeight, hj]

theorem finrank_raiseWeight_eq_finrank_mul_weylEdgeRatio
    {r n : ℕ} (low : Fin (r + 1) → ℕ) (mu : Fin r → ℕ)
    (row : Fin (r + 1))
    (hlow : FiniteInterlacing n low mu)
    (hhigh : FiniteInterlacing n (raiseWeight low row) mu) :
    (Module.finrank ℝ
      (HarmonicYoungSpace (n := n) (raiseWeight low row)) : ℝ) =
      (Module.finrank ℝ
        (HarmonicYoungSpace (n := n) low) : ℝ) *
        weylEdgeRatio n low row := by
  calc
    (Module.finrank ℝ
      (HarmonicYoungSpace (n := n) (raiseWeight low row)) : ℝ) =
        HigherHierarchy.Weyl.dimension n (raiseWeight low row) :=
      (weyl_dimension_eq_finrank_harmonicYoung
        hhigh.1 (raiseWeight low row) hhigh.antitone_ambient).symm
    _ = HigherHierarchy.Weyl.dimension n low *
          weylEdgeRatio n low row :=
      weylDimension_raiseWeight row hlow
    _ = (Module.finrank ℝ
          (HarmonicYoungSpace (n := n) low) : ℝ) *
          weylEdgeRatio n low row := by
      rw [weyl_dimension_eq_finrank_harmonicYoung
        hlow.1 low hlow.antitone_ambient]

theorem arbitraryRowRaiseTensorGramScalar_eq_lowerGram_mul_weylEdgeRatio
    {r n : ℕ} (low : Fin (r + 1) → ℕ) (mu : Fin r → ℕ)
    (row : Fin (r + 1))
    (hlow : FiniteInterlacing n low mu)
    (hhigh : FiniteInterlacing n (raiseWeight low row) mu) :
    arbitraryRowRaiseTensorGramScalar (n := n)
        (raiseWeight low row) row =
      internalRowLowerGramScalar (raiseWeight low row) row *
        weylEdgeRatio n low row := by
  unfold arbitraryRowRaiseTensorGramScalar
  rw [loweredInternalYoungWeight_raiseWeight,
    finrank_raiseWeight_eq_finrank_mul_weylEdgeRatio
      low mu row hlow hhigh]
  have hstable : 2 * r + 4 ≤ n := hlow.1
  have hdimension :
      (Module.finrank ℝ (HarmonicYoungSpace (n := n) low) : ℝ) ≠ 0 := by
    exact_mod_cast Nat.ne_of_gt
      (finrank_harmonicYoung_pos_of_antitone
        (by omega : 2 * (r + 1) ≤ n) low hlow.antitone_ambient)
  field_simp [hdimension]

end HigherHarmonicYoung.AllRankFischerGramWeylRecurrence

end

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 2500000

open scoped BigOperators

namespace HigherYoungArbitraryRankColumnHighestCoefficientDescent

open MetricCodes.Spherical.HigherHarmonicYoung.BideterminantHighestLine
open MetricCodes.Spherical.HigherYoungAllRankSourceCoefficientStraightening

def sourceMatrixTranspose (m : ℕ) :
    SourceMatrix m ≃ₐ[ℂ] SourceMatrix m :=
  MvPolynomial.renameEquiv ℂ (Equiv.prodComm (Fin m) (Fin m))

def sourceExponentTranspose {m : ℕ}
    (d : Fin m × Fin m →₀ ℕ) : Fin m × Fin m →₀ ℕ :=
  Finsupp.mapDomain (Equiv.prodComm (Fin m) (Fin m)) d

@[simp] theorem sourceMatrixTranspose_X {m : ℕ}
    (i j : Fin m) :
    sourceMatrixTranspose m (MvPolynomial.X (i, j)) =
      MvPolynomial.X (j, i) := by
  simp [sourceMatrixTranspose]

theorem sourceMatrixTranspose_pderiv {m : ℕ}
    (i j : Fin m) (p : SourceMatrix m) :
    sourceMatrixTranspose m (MvPolynomial.pderiv (i, j) p) =
      MvPolynomial.pderiv (j, i) (sourceMatrixTranspose m p) := by
  simpa [sourceMatrixTranspose] using
    (MvPolynomial.pderiv_rename
      (Equiv.prodComm (Fin m) (Fin m)).injective (i, j) p).symm

theorem sourceMatrixTranspose_columnRoot {m : ℕ}
    (i j : Fin m) (p : SourceMatrix m) :
    sourceMatrixTranspose m (sourceColumnRoot i j p) =
      sourceRowRoot i j (sourceMatrixTranspose m p) := by
  rw [sourceColumnRoot_apply, sourceRowRoot_apply, map_sum]
  apply Finset.sum_congr rfl
  intro k hk
  rw [map_mul, sourceMatrixTranspose_X,
    sourceMatrixTranspose_pderiv]

@[simp] theorem sourceExponentTranspose_apply {m : ℕ}
    (d : Fin m × Fin m →₀ ℕ) (i j : Fin m) :
    sourceExponentTranspose d (i, j) = d (j, i) := by
  have h := Finsupp.mapDomain_apply
    (Equiv.prodComm (Fin m) (Fin m)).injective d (j, i)
  simpa [sourceExponentTranspose] using h

@[simp] theorem sourceExponentTranspose_transpose {m : ℕ}
    (d : Fin m × Fin m →₀ ℕ) :
    sourceExponentTranspose (sourceExponentTranspose d) = d := by
  ext ⟨i, j⟩
  simp

theorem sourceMatrixTranspose_coeff {m : ℕ}
    (p : SourceMatrix m) (d : Fin m × Fin m →₀ ℕ) :
    (sourceMatrixTranspose m p).coeff (sourceExponentTranspose d) =
      p.coeff d := by
  exact MvPolynomial.coeff_rename_mapDomain
    (Equiv.prodComm (Fin m) (Fin m))
    (Equiv.prodComm (Fin m) (Fin m)).injective p d

theorem exists_lowerTriangular_coeff_ne_zero_of_columnHighest
    {m : ℕ} (p : SourceMatrix m) (hp : p ≠ 0)
    (hhighest : ∀ i j : Fin m, i < j → sourceColumnRoot i j p = 0) :
    ∃ d : Fin m × Fin m →₀ ℕ,
      p.coeff d ≠ 0 ∧
        ∀ i j : Fin m, i < j → d (i, j) = 0 := by
  classical
  let q := sourceMatrixTranspose m p
  have hq : q ≠ 0 := by
    intro hzero
    apply hp
    exact (sourceMatrixTranspose m).injective
      (by simpa [q] using hzero)
  have hrow : ∀ i j : Fin m, i < j → sourceRowRoot i j q = 0 := by
    intro i j hij
    dsimp [q]
    rw [← sourceMatrixTranspose_columnRoot,
      hhighest i j hij, map_zero]
  have hex : ∃ e : Fin m × Fin m →₀ ℕ,
      belowDiagonalMass e = 0 ∧ q.coeff e ≠ 0 := by
    by_contra hnone
    push Not at hnone
    exact hq
      (eq_zero_of_upperRoots_of_massZero_coeff q hrow hnone)
  obtain ⟨e, he, hcoeff⟩ := hex
  refine ⟨sourceExponentTranspose e, ?_, ?_⟩
  · intro hzero
    apply hcoeff
    dsimp [q]
    rw [← sourceMatrixTranspose_coeff p
      (sourceExponentTranspose e),
      sourceExponentTranspose_transpose] at hzero
    exact hzero
  · intro i j hij
    rw [sourceExponentTranspose_apply]
    exact belowDiagonal_entry_eq_zero_of_mass_eq_zero e he j i hij

end HigherYoungArbitraryRankColumnHighestCoefficientDescent

end

noncomputable section

set_option autoImplicit false

open scoped BigOperators

namespace HigherYoungArbitraryRankTriangularMarginDominance

open MetricCodes.Spherical.HigherHarmonicYoung.BideterminantHighestLine

def sourceMarginPrefix {m : ℕ} (f : Fin m → ℕ) (k : ℕ) : ℕ :=
  ∑ i : Fin m, if i.val < k then f i else 0

theorem sourceColumnPrefix_le_sourceRowPrefix_of_upper
    {m : ℕ} (d : Fin m × Fin m →₀ ℕ)
    (hupper : ∀ i j : Fin m, j < i → d (i, j) = 0)
    (k : ℕ) :
    sourceMarginPrefix (sourceColumnDegree d) k ≤
      sourceMarginPrefix (sourceRowDegree d) k := by
  classical
  unfold sourceMarginPrefix sourceColumnDegree sourceRowDegree
  have hleft :
      (∑ j : Fin m, if j.val < k then ∑ i : Fin m, d (i, j) else 0) =
        ∑ j : Fin m, ∑ i : Fin m,
          if j.val < k then d (i, j) else 0 := by
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : j.val < k <;> simp [hj]
  rw [hleft, Finset.sum_comm]
  apply Finset.sum_le_sum
  intro i _
  by_cases hi : i.val < k
  · simp only [hi, ite_true]
    apply Finset.sum_le_sum
    intro j _
    split_ifs <;> omega
  · simp only [hi, ite_false]
    apply Nat.le_zero.mpr
    apply Finset.sum_eq_zero
    intro j _
    by_cases hj : j.val < k
    · simp [hj, hupper i j (show j < i by
        change j.val < i.val
        omega)]
    · simp [hj]

theorem sourceRowPrefix_le_sourceColumnPrefix_of_lower
    {m : ℕ} (d : Fin m × Fin m →₀ ℕ)
    (hlower : ∀ i j : Fin m, i < j → d (i, j) = 0)
    (k : ℕ) :
    sourceMarginPrefix (sourceRowDegree d) k ≤
      sourceMarginPrefix (sourceColumnDegree d) k := by
  classical
  unfold sourceMarginPrefix sourceRowDegree sourceColumnDegree
  have hleft :
      (∑ i : Fin m, if i.val < k then ∑ j : Fin m, d (i, j) else 0) =
        ∑ i : Fin m, ∑ j : Fin m,
          if i.val < k then d (i, j) else 0 := by
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : i.val < k <;> simp [hi]
  rw [hleft, Finset.sum_comm]
  apply Finset.sum_le_sum
  intro j _
  by_cases hj : j.val < k
  · simp only [hj, ite_true]
    apply Finset.sum_le_sum
    intro i _
    split_ifs <;> omega
  · simp only [hj, ite_false]
    apply Nat.le_zero.mpr
    apply Finset.sum_eq_zero
    intro i _
    by_cases hi : i.val < k
    · simp [hi, hlower i j (show i < j by
        change i.val < j.val
        omega)]
    · simp [hi]

theorem sourceMarginPrefix_succ
    {m : ℕ} (f : Fin m → ℕ) (i : Fin m) :
    sourceMarginPrefix f (i.val + 1) =
      sourceMarginPrefix f i.val + f i := by
  classical
  unfold sourceMarginPrefix
  have hterm (j : Fin m) :
      (if j.val < i.val + 1 then f j else 0) =
        (if j.val < i.val then f j else 0) +
          if i = j then f j else 0 := by
    by_cases hlt : j.val < i.val
    · have hne : i ≠ j := by
        intro h
        subst j
        omega
      simp [hlt, hne, show j.val < i.val + 1 by omega]
    · by_cases heq : i = j
      · subst j
        simp
      · have hge : i.val + 1 ≤ j.val := by
          have hneq : i.val ≠ j.val := fun h => heq (Fin.ext h)
          omega
        simp [hlt, heq, show ¬j.val < i.val + 1 by omega]
  simp_rw [hterm]
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq]
  simp

theorem sourceMargins_eq_of_upper_and_lower
    {m : ℕ} (lam nu : Fin m → ℕ)
    (dUpper dLower : Fin m × Fin m →₀ ℕ)
    (hupper : ∀ i j : Fin m, j < i → dUpper (i, j) = 0)
    (hlower : ∀ i j : Fin m, i < j → dLower (i, j) = 0)
    (hupperRow : ∀ i : Fin m, sourceRowDegree dUpper i = lam i)
    (hupperColumn : ∀ i : Fin m, sourceColumnDegree dUpper i = nu i)
    (hlowerRow : ∀ i : Fin m, sourceRowDegree dLower i = lam i)
    (hlowerColumn : ∀ i : Fin m, sourceColumnDegree dLower i = nu i) :
    lam = nu := by
  have hprefix (k : ℕ) :
      sourceMarginPrefix lam k = sourceMarginPrefix nu k := by
    apply le_antisymm
    · simpa [sourceMarginPrefix, hlowerRow, hlowerColumn] using
        sourceRowPrefix_le_sourceColumnPrefix_of_lower dLower hlower k
    · simpa [sourceMarginPrefix, hupperRow, hupperColumn] using
        sourceColumnPrefix_le_sourceRowPrefix_of_upper dUpper hupper k
  funext i
  have hprev := hprefix i.val
  have hnext := hprefix (i.val + 1)
  rw [sourceMarginPrefix_succ, sourceMarginPrefix_succ] at hnext
  omega

end HigherYoungArbitraryRankTriangularMarginDominance

end

namespace HigherHarmonicYoung

noncomputable section

set_option autoImplicit false

open scoped BigOperators

namespace ArbitraryRankColumnWeightProjection

open MetricCodes.Spherical.HigherHarmonicYoung.BideterminantHighestLine

def columnVariableWeight (m : ℕ) :
    (Fin m × Fin m) → (Fin m → ℕ) :=
  fun z => Pi.single z.2 1

theorem columnVariableWeight_weight {m : ℕ}
    (d : Fin m × Fin m →₀ ℕ) :
    Finsupp.weight (columnVariableWeight m) d =
      fun j : Fin m => sourceColumnDegree d j := by
  classical
  ext j
  rw [Finsupp.weight_apply,
    Finsupp.sum_fintype d
      (fun z a => a • columnVariableWeight m z)
      (by intro z; simp)]
  simp [Fintype.sum_prod_type, columnVariableWeight,
    sourceColumnDegree, Pi.single_apply]

def columnWeightComponent {m : ℕ} (ν : Fin m → ℕ)
    (p : SourceMatrix m) : SourceMatrix m :=
  MvPolynomial.weightedHomogeneousComponent
    (columnVariableWeight m) ν p

@[simp] theorem coeff_columnWeightComponent {m : ℕ}
    (ν : Fin m → ℕ) (p : SourceMatrix m)
    (d : Fin m × Fin m →₀ ℕ) :
    (columnWeightComponent ν p).coeff d =
      if (fun j : Fin m => sourceColumnDegree d j) = ν
      then p.coeff d else 0 := by
  classical
  rw [columnWeightComponent,
    MvPolynomial.coeff_weightedHomogeneousComponent,
    columnVariableWeight_weight]

theorem columnWeightComponent_ne_zero_of_coeff_ne_zero {m : ℕ}
    (p : SourceMatrix m) (d : Fin m × Fin m →₀ ℕ)
    (hd : p.coeff d ≠ 0) :
    columnWeightComponent
      (fun j : Fin m => sourceColumnDegree d j) p ≠ 0 := by
  intro hzero
  have hcoeff := congrArg (MvPolynomial.coeff d) hzero
  exact hd (by simpa using hcoeff)

end ArbitraryRankColumnWeightProjection

end

noncomputable section

set_option autoImplicit false

namespace ArbitraryRankColumnWeightCartan

open MetricCodes.Spherical.HigherHarmonicYoung.BideterminantHighestLine
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRankColumnWeightProjection

theorem sourceColumnRoot_self_columnWeightComponent {m : ℕ}
    (ν : Fin m → ℕ) (p : SourceMatrix m) (i : Fin m) :
    sourceColumnRoot i i (columnWeightComponent ν p) =
      (ν i : ℂ) • columnWeightComponent ν p := by
  classical
  ext d
  rw [coeff_sourceColumnRoot_self, MvPolynomial.coeff_smul,
    coeff_columnWeightComponent]
  by_cases hd : (fun j : Fin m => sourceColumnDegree d j) = ν
  · have hi : sourceColumnDegree d i = ν i := congrFun hd i
    simp [hd, hi, nsmul_eq_mul]
  · simp [hd]

end ArbitraryRankColumnWeightCartan

end

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1600000

open scoped BigOperators

namespace ArbitraryRankColumnWeightRowRoot

open MetricCodes.Spherical.HigherHarmonicYoung.BideterminantHighestLine
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRankColumnWeightProjection
open MetricCodes.Spherical.TwoRowYoungBidegreeDecomposition

theorem sourceColumnDegree_add {m : ℕ}
    (d e : Fin m × Fin m →₀ ℕ) (column : Fin m) :
    sourceColumnDegree (d + e) column =
      sourceColumnDegree d column + sourceColumnDegree e column := by
  simp [sourceColumnDegree, Finset.sum_add_distrib]

theorem sourceColumnDegree_single {m : ℕ}
    (row column target : Fin m) (degree : ℕ) :
    sourceColumnDegree (Finsupp.single (row, column) degree) target =
      if column = target then degree else 0 := by
  classical
  by_cases h : column = target
  · subst target
    simp [sourceColumnDegree, Finsupp.single_apply]
  · simp [sourceColumnDegree, h]

theorem sourceColumnDegree_rowTransfer {m : ℕ}
    (d : Fin m × Fin m →₀ ℕ)
    (source target column test : Fin m)
    (hoccupied : 0 < d (source, column)) :
    sourceColumnDegree
        (d - Finsupp.single (source, column) 1 +
          Finsupp.single (target, column) 1) test =
      sourceColumnDegree d test := by
  have hle : (Finsupp.single (source, column) 1 :
      Fin m × Fin m →₀ ℕ) ≤ d :=
    Finsupp.single_le_iff.mpr hoccupied
  have hcancel :
      d - Finsupp.single (source, column) 1 +
          Finsupp.single (source, column) 1 = d :=
    tsub_add_cancel_of_le hle
  have hbalance :
      (d - Finsupp.single (source, column) 1 +
          Finsupp.single (target, column) 1) +
        Finsupp.single (source, column) 1 =
      d + Finsupp.single (target, column) 1 := by
    calc
      (d - Finsupp.single (source, column) 1 +
          Finsupp.single (target, column) 1) +
          Finsupp.single (source, column) 1 =
        (d - Finsupp.single (source, column) 1 +
          Finsupp.single (source, column) 1) +
          Finsupp.single (target, column) 1 := by ac_rfl
      _ = d + Finsupp.single (target, column) 1 := by rw [hcancel]
  have hdegree := congrArg (fun e => sourceColumnDegree e test) hbalance
  rw [sourceColumnDegree_add
    (d - Finsupp.single (source, column) 1 +
      Finsupp.single (target, column) 1)
    (Finsupp.single (source, column) 1) test,
    sourceColumnDegree_add d
      (Finsupp.single (target, column) 1) test,
    sourceColumnDegree_single, sourceColumnDegree_single] at hdegree
  exact Nat.add_right_cancel hdegree

theorem columnWeightComponent_X_mul_pderiv_row {m : ℕ}
    (ν : Fin m → ℕ) (p : SourceMatrix m)
    (source target column : Fin m) :
    MvPolynomial.X (target, column) *
        MvPolynomial.pderiv (source, column)
          (columnWeightComponent ν p) =
      columnWeightComponent ν
        (MvPolynomial.X (target, column) *
          MvPolynomial.pderiv (source, column) p) := by
  classical
  apply MvPolynomial.ext
  intro d
  by_cases hrows : target = source
  · subst target
    rw [coeff_columnWeightComponent, coeff_X_mul_pderiv,
      coeff_X_mul_pderiv, coeff_columnWeightComponent]
    split <;> simp
  · have hne : (target, column) ≠ (source, column) := by
      intro heq
      exact hrows (Prod.mk.inj heq).1
    rw [coeff_columnWeightComponent,
      coeff_X_mul_pderiv_ne _ _ _ hne,
      coeff_X_mul_pderiv_ne _ _ _ hne]
    by_cases hoccupied : d (target, column) = 0
    · simp [hoccupied]
    · simp only [hoccupied, ↓reduceIte]
      have hweight :
          (fun test : Fin m =>
            sourceColumnDegree
              (d - Finsupp.single (target, column) 1 +
                Finsupp.single (source, column) 1) test) =
          fun test : Fin m => sourceColumnDegree d test := by
        funext test
        exact sourceColumnDegree_rowTransfer d target source column test
          (Nat.pos_of_ne_zero hoccupied)
      rw [coeff_columnWeightComponent, hweight]
      split <;> simp

theorem sourceRowRoot_columnWeightComponent {m : ℕ}
    (ν : Fin m → ℕ) (p : SourceMatrix m)
    (source target : Fin m) :
    sourceRowRoot target source (columnWeightComponent ν p) =
      columnWeightComponent ν (sourceRowRoot target source p) := by
  rw [sourceRowRoot_apply, sourceRowRoot_apply]
  simp_rw [columnWeightComponent_X_mul_pderiv_row]
  change
    (∑ column : Fin m,
      MvPolynomial.weightedHomogeneousComponent
        (columnVariableWeight m) ν
        (MvPolynomial.X (target, column) *
          MvPolynomial.pderiv (source, column) p)) =
      MvPolynomial.weightedHomogeneousComponent
        (columnVariableWeight m) ν
        (∑ column : Fin m,
          MvPolynomial.X (target, column) *
            MvPolynomial.pderiv (source, column) p)
  rw [map_sum]

theorem columnWeightComponent_rowHighest {m : ℕ}
    (ν : Fin m → ℕ) (p : SourceMatrix m)
    (hhighest : ∀ i j : Fin m, i < j → sourceRowRoot i j p = 0) :
    ∀ i j : Fin m, i < j →
      sourceRowRoot i j (columnWeightComponent ν p) = 0 := by
  intro i j hij
  rw [sourceRowRoot_columnWeightComponent,
    hhighest i j hij]
  change MvPolynomial.weightedHomogeneousComponent
      (columnVariableWeight m) ν 0 = 0
  exact map_zero _

theorem columnWeightComponent_rowCartan {m : ℕ}
    (ν lam : Fin m → ℕ) (p : SourceMatrix m)
    (hcartan : ∀ i : Fin m,
      sourceRowRoot i i p = (lam i : ℂ) • p) :
    ∀ i : Fin m,
      sourceRowRoot i i (columnWeightComponent ν p) =
        (lam i : ℂ) • columnWeightComponent ν p := by
  intro i
  rw [sourceRowRoot_columnWeightComponent, hcartan i]
  change MvPolynomial.weightedHomogeneousComponent
      (columnVariableWeight m) ν ((lam i : ℂ) • p) = _
  rw [map_smul]
  rfl

end ArbitraryRankColumnWeightRowRoot

end

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 2400000

open scoped BigOperators

namespace ArbitraryRankColumnWeightRootShift

open MetricCodes.Spherical.HigherHarmonicYoung.BideterminantHighestLine
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRankColumnWeightProjection

theorem columnWeight_shift_sub_single_add
    {m : ℕ} (d : Fin m × Fin m →₀ ℕ)
    (k i j : Fin m) (hd : d (k, i) ≠ 0) :
    (fun t : Fin m =>
      sourceColumnDegree
        (d - Finsupp.single (k, i) 1 + Finsupp.single (k, j) 1) t) +
      Pi.single i 1 =
        (fun t : Fin m => sourceColumnDegree d t) +
          Pi.single j 1 := by
  classical
  rw [← columnVariableWeight_weight, ← columnVariableWeight_weight,
    map_add, Finsupp.weight_single]
  simp only [one_smul, columnVariableWeight]
  have hsub := Finsupp.weight_sub_single_add
    (w := columnVariableWeight m) hd
  change
    (Finsupp.weight (columnVariableWeight m)
        (d - Finsupp.single (k, i) 1) + Pi.single j 1) +
      Pi.single i 1 =
        Finsupp.weight (columnVariableWeight m) d + Pi.single j 1
  calc
    _ = (Finsupp.weight (columnVariableWeight m)
          (d - Finsupp.single (k, i) 1) + Pi.single i 1) +
            Pi.single j 1 := by abel
    _ = _ := by
      simpa [columnVariableWeight] using hsub

theorem coeff_sourceColumnRoot_columnWeightComponent
    {m : ℕ} (ν : Fin m → ℕ) (p : SourceMatrix m)
    (i j : Fin m) (hij : i ≠ j)
    (d : Fin m × Fin m →₀ ℕ) :
    (sourceColumnRoot i j (columnWeightComponent ν p)).coeff d =
      if ν + Pi.single i 1 =
          (fun t : Fin m => sourceColumnDegree d t) + Pi.single j 1
      then (sourceColumnRoot i j p).coeff d else 0 := by
  classical
  by_cases hweight : ν + Pi.single i 1 =
      (fun t : Fin m => sourceColumnDegree d t) + Pi.single j 1
  · rw [if_pos hweight, sourceColumnRoot_apply, sourceColumnRoot_apply,
      MvPolynomial.coeff_sum, MvPolynomial.coeff_sum]
    apply Finset.sum_congr rfl
    intro k _
    have hne : (k, i) ≠ (k, j) := by
      intro heq
      exact hij (congrArg Prod.snd heq)
    rw [coeff_X_mul_pderiv_ne (columnWeightComponent ν p)
      (k, i) (k, j) hne d,
      coeff_X_mul_pderiv_ne p (k, i) (k, j) hne d]
    by_cases hk : d (k, i) = 0
    · simp [hk]
    · rw [if_neg hk, if_neg hk,
        coeff_columnWeightComponent]
      have hshift := columnWeight_shift_sub_single_add d k i j hk
      have hdegree :
          (fun t : Fin m =>
            sourceColumnDegree
              (d - Finsupp.single (k, i) 1 +
                Finsupp.single (k, j) 1) t) = ν := by
        apply add_right_cancel
        exact hshift.trans hweight.symm
      simp [hdegree]
  · rw [if_neg hweight, sourceColumnRoot_apply,
      MvPolynomial.coeff_sum]
    apply Finset.sum_eq_zero
    intro k _
    have hne : (k, i) ≠ (k, j) := by
      intro heq
      exact hij (congrArg Prod.snd heq)
    rw [coeff_X_mul_pderiv_ne (columnWeightComponent ν p)
      (k, i) (k, j) hne d]
    by_cases hk : d (k, i) = 0
    · simp [hk]
    · rw [if_neg hk, coeff_columnWeightComponent]
      have hshift := columnWeight_shift_sub_single_add d k i j hk
      have hdegree :
          (fun t : Fin m =>
            sourceColumnDegree
              (d - Finsupp.single (k, i) 1 +
                Finsupp.single (k, j) 1) t) ≠ ν := by
        intro heq
        apply hweight
        rw [← heq]
        exact hshift
      simp [hdegree]

theorem columnWeightComponent_columnHighest
    {m : ℕ} (ν : Fin m → ℕ) (p : SourceMatrix m)
    (i j : Fin m) (hij : i < j)
    (hhighest : sourceColumnRoot i j p = 0) :
    sourceColumnRoot i j (columnWeightComponent ν p) = 0 := by
  apply MvPolynomial.ext
  intro d
  rw [coeff_sourceColumnRoot_columnWeightComponent ν p i j
    (ne_of_lt hij) d, hhighest]
  simp

theorem columnWeightComponent_columnHighest_all
    {m : ℕ} (ν : Fin m → ℕ) (p : SourceMatrix m)
    (hhighest : ∀ i j : Fin m, i < j → sourceColumnRoot i j p = 0)
    (i j : Fin m) (hij : i < j) :
    sourceColumnRoot i j (columnWeightComponent ν p) = 0 :=
  columnWeightComponent_columnHighest ν p i j hij (hhighest i j hij)

end ArbitraryRankColumnWeightRootShift

namespace ArbitraryRankIsotropicSupportCartanWeight

open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherHarmonicYoung.BideterminantHighestLine
open MetricCodes.Spherical.HigherYoungAllRankSourceCoefficientStraightening
open MetricCodes.Spherical.HigherYoungArbitraryRankColumnHighestCoefficientDescent
open MetricCodes.Spherical.HigherYoungArbitraryRankTriangularMarginDominance
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRankColumnWeightProjection
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRankColumnWeightCartan
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRankColumnWeightRowRoot
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRankColumnWeightRootShift

theorem exists_upperTriangular_coeff_ne_zero_of_rowHighest
    {m : ℕ} (p : SourceMatrix m) (hp : p ≠ 0)
    (hhighest : ∀ i j : Fin m, i < j → sourceRowRoot i j p = 0) :
    ∃ d : Fin m × Fin m →₀ ℕ,
      p.coeff d ≠ 0 ∧
        ∀ i j : Fin m, j < i → d (i, j) = 0 := by
  classical
  by_contra hnone
  apply hp
  apply eq_zero_of_upperRoots_of_massZero_coeff p hhighest
  intro d hmass
  by_contra hd
  apply hnone
  exact ⟨d, hd, fun i j hji =>
    belowDiagonal_entry_eq_zero_of_mass_eq_zero d hmass i j hji⟩

theorem source_rowWeight_eq_columnWeight_of_biHighest
    {m : ℕ} (lam nu : Fin m → ℕ)
    (p : SourceMatrix m) (hp : p ≠ 0)
    (hrow : ∀ i : Fin m,
      sourceRowRoot i i p = (lam i : ℂ) • p)
    (hcolumn : ∀ i : Fin m,
      sourceColumnRoot i i p = (nu i : ℂ) • p)
    (hrowHighest : ∀ i j : Fin m,
      i < j → sourceRowRoot i j p = 0)
    (hcolumnHighest : ∀ i j : Fin m,
      i < j → sourceColumnRoot i j p = 0) :
    lam = nu := by
  obtain ⟨dUpper, hdUpper, hupper⟩ :=
    exists_upperTriangular_coeff_ne_zero_of_rowHighest p hp hrowHighest
  obtain ⟨dLower, hdLower, hlower⟩ :=
    exists_lowerTriangular_coeff_ne_zero_of_columnHighest
      p hp hcolumnHighest
  exact sourceMargins_eq_of_upper_and_lower lam nu dUpper dLower
    hupper hlower
    (sourceRowDegree_eq_of_coeff_ne_zero p lam hrow dUpper hdUpper)
    (sourceColumnDegree_eq_of_coeff_ne_zero p nu hcolumn dUpper hdUpper)
    (sourceRowDegree_eq_of_coeff_ne_zero p lam hrow dLower hdLower)
    (sourceColumnDegree_eq_of_coeff_ne_zero p nu hcolumn dLower hdLower)

theorem sourceColumnDegree_eq_rowWeight_of_coeff_ne_zero_of_biHighest
    {m : ℕ} (lam : Fin m → ℕ)
    (p : SourceMatrix m)
    (hrow : ∀ i : Fin m,
      sourceRowRoot i i p = (lam i : ℂ) • p)
    (hrowHighest : ∀ i j : Fin m,
      i < j → sourceRowRoot i j p = 0)
    (hcolumnHighest : ∀ i j : Fin m,
      i < j → sourceColumnRoot i j p = 0)
    (d : Fin m × Fin m →₀ ℕ)
    (hd : p.coeff d ≠ 0) :
    (fun i : Fin m => sourceColumnDegree d i) = lam := by
  let nu : Fin m → ℕ := fun i => sourceColumnDegree d i
  let q : SourceMatrix m := columnWeightComponent nu p
  have hq : q ≠ 0 :=
    columnWeightComponent_ne_zero_of_coeff_ne_zero p d hd
  have hrowq : ∀ i : Fin m,
      sourceRowRoot i i q = (lam i : ℂ) • q :=
    columnWeightComponent_rowCartan nu lam p hrow
  have hcolumnq : ∀ i : Fin m,
      sourceColumnRoot i i q = (nu i : ℂ) • q :=
    sourceColumnRoot_self_columnWeightComponent nu p
  have hrowHighestq : ∀ i j : Fin m,
      i < j → sourceRowRoot i j q = 0 :=
    columnWeightComponent_rowHighest nu p hrowHighest
  have hcolumnHighestq : ∀ i j : Fin m,
      i < j → sourceColumnRoot i j q = 0 :=
    columnWeightComponent_columnHighest_all nu p hcolumnHighest
  exact (source_rowWeight_eq_columnWeight_of_biHighest lam nu q hq
    hrowq hcolumnq hrowHighestq hcolumnHighestq).symm

theorem sourceColumnRoot_self_eq_rowWeight_of_biHighest
    {m : ℕ} (lam : Fin m → ℕ)
    (p : SourceMatrix m)
    (hrow : ∀ i : Fin m,
      sourceRowRoot i i p = (lam i : ℂ) • p)
    (hrowHighest : ∀ i j : Fin m,
      i < j → sourceRowRoot i j p = 0)
    (hcolumnHighest : ∀ i j : Fin m,
      i < j → sourceColumnRoot i j p = 0)
    (i : Fin m) :
    sourceColumnRoot i i p = (lam i : ℂ) • p := by
  classical
  apply MvPolynomial.ext
  intro d
  rw [coeff_sourceColumnRoot_self, MvPolynomial.coeff_smul]
  by_cases hd : p.coeff d = 0
  · simp [hd]
  · have hdegree := congrFun
      (sourceColumnDegree_eq_rowWeight_of_coeff_ne_zero_of_biHighest
        lam p hrow hrowHighest hcolumnHighest d hd) i
    simp [hdegree, nsmul_eq_mul]

end ArbitraryRankIsotropicSupportCartanWeight

end

end HigherHarmonicYoung

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1200000

open scoped BigOperators

namespace HigherYoungFullComplexSpanRowEquations

open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherHarmonicYoung.DeterminantVectors
open MetricCodes.Spherical.HigherYoungTwoRowLieIrreducibility

theorem rowDerivation_polynomialComplexification
    {r n : ℕ} (i j : Fin (r + 1)) (p : PolynomialSpace r n) :
    rowDerivation i j (polynomialComplexification p) =
      polynomialComplexification (polarization r n i j p) := by
  rw [rowDerivation_apply, polarization_apply]
  change
    (∑ k : Fin n,
      MvPolynomial.X (variableIndex i k) *
        MvPolynomial.pderiv (variableIndex j k)
          (MvPolynomial.map Complex.ofRealHom p)) =
      MvPolynomial.map Complex.ofRealHom
        (∑ k : Fin n,
          MvPolynomial.X (variableIndex i k) *
            MvPolynomial.pderiv (variableIndex j k) p)
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [map_mul, MvPolynomial.map_X, MvPolynomial.pderiv_map]

theorem rowDerivation_self_of_mem_fullYoungComplexPolynomialSpan
    {r n : ℕ} (lam : Fin (r + 1) → ℕ)
    {f : MvPolynomial (Fin ((r + 1) * n)) ℂ}
    (hf : f ∈ fullYoungComplexPolynomialSpan lam)
    (i : Fin (r + 1)) :
    rowDerivation i i f = (lam i : ℂ) • f := by
  unfold fullYoungComplexPolynomialSpan polynomialComplexSpan at hf
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hf
  · intro f hf
    rcases hf with ⟨p, hp, rfl⟩
    rw [rowDerivation_polynomialComplexification, polarization_self]
    have hweight := ((mem_harmonicYoungSubmodule lam p).mp hp).2.1 i
    rw [hweight, map_smul]
    apply MvPolynomial.ext
    intro d
    simp [MvPolynomial.coeff_smul]
  · simp
  · intro p q _ _ hp hq
    rw [map_add, hp, hq, smul_add]
  · intro c p _ hp
    rw [(rowDerivation i i).map_smul, hp]
    module

theorem rowDerivation_upper_of_mem_fullYoungComplexPolynomialSpan
    {r n : ℕ} (lam : Fin (r + 1) → ℕ)
    {f : MvPolynomial (Fin ((r + 1) * n)) ℂ}
    (hf : f ∈ fullYoungComplexPolynomialSpan lam)
    (i j : Fin (r + 1)) (hij : i < j) :
    rowDerivation i j f = 0 := by
  unfold fullYoungComplexPolynomialSpan polynomialComplexSpan at hf
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hf
  · intro f hf
    rcases hf with ⟨p, hp, rfl⟩
    rw [rowDerivation_polynomialComplexification,
      ((mem_harmonicYoungSubmodule lam p).mp hp).2.2.2 i j hij,
      map_zero]
  · simp
  · intro p q _ _ hp hq
    rw [map_add, hp, hq, add_zero]
  · intro c p _ hp
    rw [(rowDerivation i j).map_smul, hp, smul_zero]

end HigherYoungFullComplexSpanRowEquations

end

noncomputable section

set_option autoImplicit false

open scoped BigOperators

namespace HigherYoungFullComplexSpanTraceFree

open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherYoungTwoRowLieIrreducibility

theorem complexTraceOperator_polynomialComplexification
    {r n : ℕ} (i j : Fin (r + 1)) (p : PolynomialSpace r n) :
    complexTraceOperator i j (polynomialComplexification p) =
      polynomialComplexification (traceOperator r n i j p) := by
  rw [traceOperator_apply]
  change
    (∑ k : Fin n,
      MvPolynomial.pderiv (variableIndex i k)
        (MvPolynomial.pderiv (variableIndex j k)
          (MvPolynomial.map Complex.ofRealHom p))) =
      MvPolynomial.map Complex.ofRealHom
        (∑ k : Fin n,
          MvPolynomial.pderiv (variableIndex i k)
            (MvPolynomial.pderiv (variableIndex j k) p))
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [MvPolynomial.pderiv_map, MvPolynomial.pderiv_map]

theorem complexTraceOperator_of_mem_fullYoungComplexPolynomialSpan
    {r n : ℕ} (lam : Fin (r + 1) → ℕ)
    {f : MvPolynomial (Fin ((r + 1) * n)) ℂ}
    (hf : f ∈ fullYoungComplexPolynomialSpan lam)
    (i j : Fin (r + 1)) :
    complexTraceOperator i j f = 0 := by
  unfold fullYoungComplexPolynomialSpan polynomialComplexSpan at hf
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hf
  · intro f hf
    rcases hf with ⟨p, hp, rfl⟩
    rw [complexTraceOperator_polynomialComplexification,
      ((mem_harmonicYoungSubmodule lam p).mp hp).2.2.1 i j,
      map_zero]
  · simp [complexTraceOperator]
  · intro p q _ _ hp hq
    simp only [complexTraceOperator, map_add,
      Finset.sum_add_distrib] at hp hq ⊢
    rw [hp, hq, add_zero]
  · intro c p _ hp
    simp only [complexTraceOperator,
      (MvPolynomial.pderiv _).map_smul] at hp ⊢
    rw [← Finset.smul_sum, hp, smul_zero]

end HigherYoungFullComplexSpanTraceFree

namespace HigherYoungFullComplexSpanHomogeneity

open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherYoungTwoRowLieIrreducibility

theorem isHomogeneous_of_mem_fullYoungComplexPolynomialSpan
    {r n : ℕ} (lam : Fin (r + 1) → ℕ)
    {f : MvPolynomial (Fin ((r + 1) * n)) ℂ}
    (hf : f ∈ fullYoungComplexPolynomialSpan (n := n) lam) :
    f.IsHomogeneous (∑ i, lam i) := by
  unfold fullYoungComplexPolynomialSpan polynomialComplexSpan at hf
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hf
  · intro f hf
    obtain ⟨p, hp, rfl⟩ := hf
    exact (((mem_harmonicYoungSubmodule lam p).mp hp).1).map
      Complex.ofRealHom
  · exact MvPolynomial.isHomogeneous_zero
      (Fin ((r + 1) * n)) ℂ (∑ i, lam i)
  · intro f g _ _ hf hg
    exact hf.add hg
  · intro c f _ hf
    exact (MvPolynomial.homogeneousSubmodule
      (Fin ((r + 1) * n)) ℂ (∑ i, lam i)).smul_mem c hf

end HigherYoungFullComplexSpanHomogeneity

namespace HigherYoungOrthogonalPositiveRootKernelIsotropicSupport

open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherHarmonicYoung.DeterminantVectors
open MetricCodes.Spherical.HigherYoungAmbientCartanIsotropicEigenvalues
open MetricCodes.Spherical.HigherYoungTwoRowLieIrreducibility
open MetricCodes.Spherical.HigherYoungFullComplexSpanHomogeneity
open MetricCodes.Spherical.HigherYoungMaximalCartanNullSubstitutionRange

theorem exists_nullSubstitution_of_mem_fullYoungComplexPolynomialSpan_maximalCartan
    {r n : ℕ} (h : 2 * (r + 1) ≤ n)
    (lam : Fin (r + 1) → ℕ)
    {f : MvPolynomial (Fin ((r + 1) * n)) ℂ}
    (hf : f ∈ fullYoungComplexPolynomialSpan (n := n) lam)
    (hcartan : totalAmbientCartan h f =
      ((2 * (∑ i, lam i) : ℕ) : ℂ) • f) :
    ∃ q : MvPolynomial (Fin (r + 1) × Fin (r + 1)) ℂ,
      nullSubstitution h q = f :=
  maximalTotalAmbientCartan_mem_nullSubstitution_range h f
    (∑ i, lam i)
    (isHomogeneous_of_mem_fullYoungComplexPolynomialSpan lam hf)
    hcartan

end HigherYoungOrthogonalPositiveRootKernelIsotropicSupport

end

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1800000

open scoped BigOperators

namespace HigherYoungArbitraryRankHarmonicHoweHighestRigidity

open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherHarmonicYoung.DeterminantVectors
open MetricCodes.Spherical.HigherHarmonicYoung.BideterminantHighestLine
open MetricCodes.Spherical.HigherHarmonicYoung.IsotropicAmbientHighestLine
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRankIsotropicSupportCartanWeight
open MetricCodes.Spherical.HigherYoungAllRankIsotropicHighestMultiplicityOne
open MetricCodes.Spherical.HigherYoungAmbientCartanIsotropicEigenvalues
open MetricCodes.Spherical.HigherYoungArbitraryRankOrthogonalRootHighestKernel
open MetricCodes.Spherical.HigherYoungFullComplexSpanRowEquations
open MetricCodes.Spherical.HigherYoungOrthogonalPositiveRootKernelIsotropicSupport
open MetricCodes.Spherical.HigherYoungTwoRowLieIrreducibility

theorem sourceColumnRoot_upper_of_positiveRootKernel
    {r n : ℕ} (hn : 2 * (r + 1) ≤ n)
    (p : SourceMatrix (r + 1))
    (hroots : ∀ α : OrthogonalPositiveRoot r n,
      orthogonalPositiveRootDerivation hn α (nullSubstitution hn p) = 0)
    (i j : Fin (r + 1)) (hij : i < j) :
    sourceColumnRoot i j p = 0 := by
  have hroot := hroots (.difference i j hij)
  change ambientPositiveRoot hn i j (nullSubstitution hn p) = 0 at hroot
  rw [ambientPositiveRoot_nullSubstitution_sourceColumnRoot] at hroot
  have himage : nullSubstitution hn (sourceColumnRoot i j p) = 0 := by
    exact (smul_eq_zero.mp hroot).resolve_left (by norm_num)
  apply nullSubstitution_injective hn
  simpa using himage

theorem sourceRowRoot_self_of_mem_fullYoungComplexPolynomialSpan
    {r n : ℕ} (hn : 2 * (r + 1) ≤ n)
    (lam : Fin (r + 1) → ℕ) (p : SourceMatrix (r + 1))
    (hp : nullSubstitution hn p ∈ fullYoungComplexPolynomialSpan lam)
    (i : Fin (r + 1)) :
    sourceRowRoot i i p = (lam i : ℂ) • p := by
  apply nullSubstitution_injective hn
  rw [map_smul, ← rowDerivation_nullSubstitution_sourceRowRoot,
    rowDerivation_self_of_mem_fullYoungComplexPolynomialSpan lam hp i]

theorem sourceRowRoot_upper_of_mem_fullYoungComplexPolynomialSpan
    {r n : ℕ} (hn : 2 * (r + 1) ≤ n)
    (lam : Fin (r + 1) → ℕ) (p : SourceMatrix (r + 1))
    (hp : nullSubstitution hn p ∈ fullYoungComplexPolynomialSpan lam)
    (i j : Fin (r + 1)) (hij : i < j) :
    sourceRowRoot i j p = 0 := by
  apply nullSubstitution_injective hn
  rw [map_zero, ← rowDerivation_nullSubstitution_sourceRowRoot,
    rowDerivation_upper_of_mem_fullYoungComplexPolynomialSpan lam hp i j hij]

theorem mem_ambientIsotropicHighestSubmodule_of_isotropic_positiveRootKernel
    {r n : ℕ} (hn : 2 * (r + 1) ≤ n)
    (lam : Fin (r + 1) → ℕ)
    {f : MvPolynomial (Fin ((r + 1) * n)) ℂ}
    (hf : f ∈ fullYoungComplexPolynomialSpan lam)
    (hsupport : ∃ p : SourceMatrix (r + 1), nullSubstitution hn p = f)
    (hroots : ∀ α : OrthogonalPositiveRoot r n,
      orthogonalPositiveRootDerivation hn α f = 0)
    (hsourceCartan : ∀ (p : SourceMatrix (r + 1)),
      (∀ i : Fin (r + 1),
        sourceRowRoot i i p = (lam i : ℂ) • p) →
      (∀ i j : Fin (r + 1), i < j → sourceRowRoot i j p = 0) →
      (∀ i j : Fin (r + 1), i < j → sourceColumnRoot i j p = 0) →
      ∀ i : Fin (r + 1), sourceColumnRoot i i p = (lam i : ℂ) • p) :
    f ∈ ambientIsotropicHighestSubmodule hn lam := by
  obtain ⟨p, rfl⟩ := hsupport
  have hrow : ∀ i : Fin (r + 1),
      sourceRowRoot i i p = (lam i : ℂ) • p :=
    sourceRowRoot_self_of_mem_fullYoungComplexPolynomialSpan hn lam p hf
  have hrowUpper : ∀ i j : Fin (r + 1),
      i < j → sourceRowRoot i j p = 0 :=
    sourceRowRoot_upper_of_mem_fullYoungComplexPolynomialSpan hn lam p hf
  have hcolumnUpper : ∀ i j : Fin (r + 1),
      i < j → sourceColumnRoot i j p = 0 :=
    sourceColumnRoot_upper_of_positiveRootKernel hn p hroots
  have hcolumn : ∀ i : Fin (r + 1),
      sourceColumnRoot i i p = (lam i : ℂ) • p :=
    hsourceCartan p hrow hrowUpper hcolumnUpper
  rw [ambientIsotropicHighestSubmodule_eq_map_source]
  exact ⟨p, (mem_sourceMatrixHighestSubmodule lam p).mpr
    ⟨hrow, hcolumn, hrowUpper⟩, rfl⟩

theorem mem_ambientIsotropicHighestSubmodule_of_positiveRootKernel_and_support
    {r n : ℕ} (hn : 2 * (r + 1) ≤ n)
    (lam : Fin (r + 1) → ℕ)
    {f : MvPolynomial (Fin ((r + 1) * n)) ℂ}
    (hf : f ∈ fullYoungComplexPolynomialSpan lam)
    (hsupport : ∃ p : SourceMatrix (r + 1), nullSubstitution hn p = f)
    (hroots : ∀ α : OrthogonalPositiveRoot r n,
      orthogonalPositiveRootDerivation hn α f = 0) :
    f ∈ ambientIsotropicHighestSubmodule hn lam := by
  apply mem_ambientIsotropicHighestSubmodule_of_isotropic_positiveRootKernel
    hn lam hf hsupport hroots
  intro p hrow hrowUpper hcolumnUpper i
  exact sourceColumnRoot_self_eq_rowWeight_of_biHighest
    lam p hrow hrowUpper hcolumnUpper i

theorem mem_ambientIsotropicHighestSubmodule_of_positiveRootKernel_maximalCartan
    {r n : ℕ} (hn : 2 * (r + 1) ≤ n)
    (lam : Fin (r + 1) → ℕ)
    {f : MvPolynomial (Fin ((r + 1) * n)) ℂ}
    (hf : f ∈ fullYoungComplexPolynomialSpan lam)
    (hroots : ∀ α : OrthogonalPositiveRoot r n,
      orthogonalPositiveRootDerivation hn α f = 0)
    (hcartan : totalAmbientCartan hn f =
      ((2 * (∑ i, lam i) : ℕ) : ℂ) • f) :
    f ∈ ambientIsotropicHighestSubmodule hn lam := by
  exact mem_ambientIsotropicHighestSubmodule_of_positiveRootKernel_and_support
    hn lam hf
    (exists_nullSubstitution_of_mem_fullYoungComplexPolynomialSpan_maximalCartan
      hn lam hf hcartan)
    hroots

end HigherYoungArbitraryRankHarmonicHoweHighestRigidity

namespace HigherYoungAllRankHarmonicHighestCartanEulerIdentity

open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherHarmonicYoung.DeterminantVectors
open MetricCodes.Spherical.HigherYoungAmbientCartanIsotropicEigenvalues
open MetricCodes.Spherical.HigherYoungAmbientRootNilpotence

def totalYoungRowEuler {r n : ℕ} :
    Derivation ℂ (MvPolynomial (Fin ((r + 1) * n)) ℂ)
      (MvPolynomial (Fin ((r + 1) * n)) ℂ) :=
  ∑ a : Fin (r + 1), rowDerivation a a

def antiholomorphicEulerDefect {r n : ℕ}
    (h : 2 * (r + 1) ≤ n) :
    Derivation ℂ (MvPolynomial (Fin ((r + 1) * n)) ℂ)
      (MvPolynomial (Fin ((r + 1) * n)) ℂ) :=
  ∑ a : Fin (r + 1), ∑ p : Fin (r + 1),
    conjugateIsotropicVariable h a p • antiholomorphicDerivative h a p

def unusedCoordinateEulerDefect {r n : ℕ}
    (h : 2 * (r + 1) ≤ n) :
    Derivation ℂ (MvPolynomial (Fin ((r + 1) * n)) ℂ)
      (MvPolynomial (Fin ((r + 1) * n)) ℂ) :=
  ∑ a : Fin (r + 1),
    ∑ t ∈ Finset.univ.filter
      (fun t : Fin n => 2 * (r + 1) ≤ t.val),
        (MvPolynomial.X (variableIndex a t) :
          MvPolynomial (Fin ((r + 1) * n)) ℂ) •
          (MvPolynomial.pderiv (variableIndex a t) :
            Derivation ℂ (MvPolynomial (Fin ((r + 1) * n)) ℂ)
              (MvPolynomial (Fin ((r + 1) * n)) ℂ))

@[simp] theorem totalYoungRowEuler_apply {r n : ℕ}
    (f : MvPolynomial (Fin ((r + 1) * n)) ℂ) :
    totalYoungRowEuler f = ∑ a : Fin (r + 1), rowDerivation a a f := by
  change (Derivation.coeFnAddMonoidHom
    (∑ a : Fin (r + 1), rowDerivation a a)) f = _
  rw [map_sum, Finset.sum_apply]
  rfl

theorem totalYoungRowEuler_of_rowCartan {r n : ℕ}
    (lam : Fin (r + 1) → ℕ)
    (f : MvPolynomial (Fin ((r + 1) * n)) ℂ)
    (hrow : ∀ a : Fin (r + 1),
      rowDerivation a a f = (lam a : ℂ) • f) :
    totalYoungRowEuler f = ((∑ a : Fin (r + 1), lam a : ℕ) : ℂ) • f := by
  rw [totalYoungRowEuler_apply]
  simp_rw [hrow]
  rw [← Finset.sum_smul]
  norm_cast

theorem totalYoungRowEuler_X {r n : ℕ}
    (a : Fin (r + 1)) (t : Fin n) :
    totalYoungRowEuler
      (MvPolynomial.X (variableIndex a t) :
        MvPolynomial (Fin ((r + 1) * n)) ℂ) =
      MvPolynomial.X (variableIndex a t) := by
  classical
  rw [totalYoungRowEuler_apply]
  simp only [rowDerivation_apply, MvPolynomial.pderiv_X,
    Pi.single_apply, DeterminantVectors.variableIndex_eq_iff,
    mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single a]
  · rw [Finset.sum_eq_single t]
    · simp
    · intro u hu htu
      simp [htu, Ne.symm htu]
    · simp
  · intro b hb hab
    apply Finset.sum_eq_zero
    intro u hu
    simp [hab, Ne.symm hab]
  · simp

@[simp] theorem antiholomorphicEulerDefect_apply {r n : ℕ}
    (h : 2 * (r + 1) ≤ n)
    (f : MvPolynomial (Fin ((r + 1) * n)) ℂ) :
    antiholomorphicEulerDefect h f =
      ∑ a : Fin (r + 1), ∑ p : Fin (r + 1),
        conjugateIsotropicVariable h a p *
          antiholomorphicDerivative h a p f := by
  change (Derivation.coeFnAddMonoidHom
    (∑ a : Fin (r + 1), ∑ p : Fin (r + 1),
      conjugateIsotropicVariable h a p •
        antiholomorphicDerivative h a p)) f = _
  rw [map_sum, Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro a ha
  change (Derivation.coeFnAddMonoidHom
    (∑ p : Fin (r + 1), conjugateIsotropicVariable h a p •
      antiholomorphicDerivative h a p)) f = _
  rw [map_sum, Finset.sum_apply]
  rfl

theorem antiholomorphicDerivative_X_even {r n : ℕ}
    (h : 2 * (r + 1) ≤ n)
    (a p b q : Fin (r + 1)) :
    antiholomorphicDerivative h a p
      (MvPolynomial.X (variableIndex b (evenCoordinate h q))) =
      if a = b ∧ p = q then 1 else 0 := by
  classical
  change
    MvPolynomial.pderiv (variableIndex a (evenCoordinate h p))
        (MvPolynomial.X (variableIndex b (evenCoordinate h q))) +
      MvPolynomial.C Complex.I *
        MvPolynomial.pderiv (variableIndex a (oddCoordinate h p))
          (MvPolynomial.X (variableIndex b (evenCoordinate h q))) = _
  by_cases hab : a = b
  · subst b
    by_cases hpq : p = q
    · subst q
      simp [MvPolynomial.pderiv_X, Pi.single_apply,
        DeterminantVectors.variableIndex_eq_iff,
        evenCoordinate_ne_oddCoordinate,
        Ne.symm (evenCoordinate_ne_oddCoordinate h p p)]
    · simp [MvPolynomial.pderiv_X, Pi.single_apply,
        DeterminantVectors.variableIndex_eq_iff,
        evenCoordinate_inj, hpq, Ne.symm hpq,
        evenCoordinate_ne_oddCoordinate,
        Ne.symm (evenCoordinate_ne_oddCoordinate h q p)]
  · simp [MvPolynomial.pderiv_X, Pi.single_apply,
      DeterminantVectors.variableIndex_eq_iff, hab, Ne.symm hab]

theorem antiholomorphicDerivative_X_odd {r n : ℕ}
    (h : 2 * (r + 1) ≤ n)
    (a p b q : Fin (r + 1)) :
    antiholomorphicDerivative h a p
      (MvPolynomial.X (variableIndex b (oddCoordinate h q))) =
      if a = b ∧ p = q then MvPolynomial.C Complex.I else 0 := by
  classical
  change
    MvPolynomial.pderiv (variableIndex a (evenCoordinate h p))
        (MvPolynomial.X (variableIndex b (oddCoordinate h q))) +
      MvPolynomial.C Complex.I *
        MvPolynomial.pderiv (variableIndex a (oddCoordinate h p))
          (MvPolynomial.X (variableIndex b (oddCoordinate h q))) = _
  by_cases hab : a = b
  · subst b
    by_cases hpq : p = q
    · subst q
      simp [MvPolynomial.pderiv_X, Pi.single_apply,
        DeterminantVectors.variableIndex_eq_iff,
        evenCoordinate_ne_oddCoordinate]
    · simp [MvPolynomial.pderiv_X, Pi.single_apply,
        DeterminantVectors.variableIndex_eq_iff,
        oddCoordinate_inj, hpq, Ne.symm hpq,
        evenCoordinate_ne_oddCoordinate]
  · simp [MvPolynomial.pderiv_X, Pi.single_apply,
      DeterminantVectors.variableIndex_eq_iff, hab, Ne.symm hab]

theorem antiholomorphicDerivative_X_unused {r n : ℕ}
    (h : 2 * (r + 1) ≤ n)
    (a p b : Fin (r + 1)) (t : Fin n)
    (ht : 2 * (r + 1) ≤ t.val) :
    antiholomorphicDerivative h a p
      (MvPolynomial.X (variableIndex b t)) = 0 := by
  have he : evenCoordinate h p ≠ t := by
    intro heq
    have hv := congrArg Fin.val heq
    have hp := p.isLt
    simp only [evenCoordinate_val] at hv
    omega
  have ho : oddCoordinate h p ≠ t := by
    intro heq
    have hv := congrArg Fin.val heq
    have hp := p.isLt
    simp only [oddCoordinate_val] at hv
    omega
  change
    MvPolynomial.pderiv (variableIndex a (evenCoordinate h p))
        (MvPolynomial.X (variableIndex b t)) +
      MvPolynomial.C Complex.I *
        MvPolynomial.pderiv (variableIndex a (oddCoordinate h p))
          (MvPolynomial.X (variableIndex b t)) = 0
  simp [MvPolynomial.pderiv_X, Pi.single_apply,
    DeterminantVectors.variableIndex_eq_iff,
    he, ho, Ne.symm he, Ne.symm ho]

@[simp] theorem unusedCoordinateEulerDefect_apply {r n : ℕ}
    (h : 2 * (r + 1) ≤ n)
    (f : MvPolynomial (Fin ((r + 1) * n)) ℂ) :
    unusedCoordinateEulerDefect h f =
      ∑ a : Fin (r + 1),
        ∑ t ∈ Finset.univ.filter
          (fun t : Fin n => 2 * (r + 1) ≤ t.val),
            MvPolynomial.X (variableIndex a t) *
              MvPolynomial.pderiv (variableIndex a t) f := by
  change (Derivation.coeFnAddMonoidHom
    (∑ a : Fin (r + 1),
      ∑ t ∈ Finset.univ.filter
        (fun t : Fin n => 2 * (r + 1) ≤ t.val),
          (MvPolynomial.X (variableIndex a t) :
            MvPolynomial (Fin ((r + 1) * n)) ℂ) •
            (MvPolynomial.pderiv (variableIndex a t) :
              Derivation ℂ (MvPolynomial (Fin ((r + 1) * n)) ℂ)
                (MvPolynomial (Fin ((r + 1) * n)) ℂ)))) f = _
  rw [map_sum, Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro a ha
  change (Derivation.coeFnAddMonoidHom
    (∑ t ∈ Finset.univ.filter
      (fun t : Fin n => 2 * (r + 1) ≤ t.val),
        (MvPolynomial.X (variableIndex a t) :
          MvPolynomial (Fin ((r + 1) * n)) ℂ) •
          (MvPolynomial.pderiv (variableIndex a t) :
            Derivation ℂ (MvPolynomial (Fin ((r + 1) * n)) ℂ)
              (MvPolynomial (Fin ((r + 1) * n)) ℂ)))) f = _
  rw [map_sum, Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro t ht
  change (Derivation.coeFnAddMonoidHom
    ((MvPolynomial.X (variableIndex a t) :
      MvPolynomial (Fin ((r + 1) * n)) ℂ) •
      (MvPolynomial.pderiv (variableIndex a t) :
        Derivation ℂ (MvPolynomial (Fin ((r + 1) * n)) ℂ)
          (MvPolynomial (Fin ((r + 1) * n)) ℂ)))) f = _
  rfl

theorem antiholomorphicEulerDefect_X_even {r n : ℕ}
    (h : 2 * (r + 1) ≤ n) (a p : Fin (r + 1)) :
    antiholomorphicEulerDefect h
      (MvPolynomial.X (variableIndex a (evenCoordinate h p))) =
      conjugateIsotropicVariable h a p := by
  classical
  rw [antiholomorphicEulerDefect_apply]
  simp_rw [antiholomorphicDerivative_X_even]
  rw [Finset.sum_eq_single a]
  · rw [Finset.sum_eq_single p]
    · simp
    · intro q hq hpq
      simp [hpq]
    · simp
  · intro b hb hab
    apply Finset.sum_eq_zero
    intro q hq
    simp [hab]
  · simp

theorem antiholomorphicEulerDefect_X_odd {r n : ℕ}
    (h : 2 * (r + 1) ≤ n) (a p : Fin (r + 1)) :
    antiholomorphicEulerDefect h
      (MvPolynomial.X (variableIndex a (oddCoordinate h p))) =
      conjugateIsotropicVariable h a p * MvPolynomial.C Complex.I := by
  classical
  rw [antiholomorphicEulerDefect_apply]
  simp_rw [antiholomorphicDerivative_X_odd]
  rw [Finset.sum_eq_single a]
  · rw [Finset.sum_eq_single p]
    · simp
    · intro q hq hpq
      simp [hpq]
    · simp
  · intro b hb hab
    apply Finset.sum_eq_zero
    intro q hq
    simp [hab]
  · simp

theorem antiholomorphicEulerDefect_X_unused {r n : ℕ}
    (h : 2 * (r + 1) ≤ n)
    (a : Fin (r + 1)) (t : Fin n)
    (ht : 2 * (r + 1) ≤ t.val) :
    antiholomorphicEulerDefect h
      (MvPolynomial.X (variableIndex a t)) = 0 := by
  rw [antiholomorphicEulerDefect_apply]
  simp [antiholomorphicDerivative_X_unused h _ _ _ t ht]

theorem unusedCoordinateEulerDefect_X {r n : ℕ}
    (h : 2 * (r + 1) ≤ n) (a : Fin (r + 1)) (t : Fin n) :
    unusedCoordinateEulerDefect h
      (MvPolynomial.X (variableIndex a t)) =
      if 2 * (r + 1) ≤ t.val then
        MvPolynomial.X (variableIndex a t) else 0 := by
  classical
  rw [unusedCoordinateEulerDefect_apply]
  simp only [MvPolynomial.pderiv_X, Pi.single_apply,
    DeterminantVectors.variableIndex_eq_iff, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single a]
  · by_cases ht : 2 * (r + 1) ≤ t.val
    · rw [if_pos ht, Finset.sum_eq_single t]
      · simp
      · intro u hu htu
        simp [htu, Ne.symm htu]
      · simp [ht]
    · rw [if_neg ht]
      apply Finset.sum_eq_zero
      intro u hu
      have htu : t ≠ u := by
        intro heq
        subst u
        exact ht (Finset.mem_filter.mp hu).2
      simp [htu]
  · intro b hb hab
    apply Finset.sum_eq_zero
    intro u hu
    simp [Ne.symm hab]
  · simp

theorem totalAmbientCartan_X_even {r n : ℕ}
    (h : 2 * (r + 1) ≤ n) (a p : Fin (r + 1)) :
    totalAmbientCartan h
      (MvPolynomial.X (variableIndex a (evenCoordinate h p))) =
      isotropicVariable h a p - conjugateIsotropicVariable h a p := by
  have hdecomp :
      (MvPolynomial.X (variableIndex a (evenCoordinate h p)) :
        MvPolynomial (Fin ((r + 1) * n)) ℂ) =
      ((2 : ℂ)⁻¹) •
        (isotropicVariable h a p + conjugateIsotropicVariable h a p) := by
    simpa [isotropicVariable, conjugateIsotropicVariable,
      MvPolynomial.C_mul'] using
      (isotropic_inverse_even_identity
        (MvPolynomial.X (variableIndex a (evenCoordinate h p)) :
          MvPolynomial (Fin ((r + 1) * n)) ℂ)
        (MvPolynomial.X (variableIndex a (oddCoordinate h p)))).symm
  rw [hdecomp, (totalAmbientCartan h).map_smul, map_add,
    totalAmbientCartan_isotropicVariable,
    totalAmbientCartan_conjugateIsotropicVariable]
  module

theorem totalAmbientCartan_X_odd {r n : ℕ}
    (h : 2 * (r + 1) ≤ n) (a p : Fin (r + 1)) :
    totalAmbientCartan h
      (MvPolynomial.X (variableIndex a (oddCoordinate h p))) =
      (-Complex.I) •
        (isotropicVariable h a p + conjugateIsotropicVariable h a p) := by
  have hdecomp :
      (MvPolynomial.X (variableIndex a (oddCoordinate h p)) :
        MvPolynomial (Fin ((r + 1) * n)) ℂ) =
      (-(Complex.I / 2)) • isotropicVariable h a p +
        (Complex.I / 2) • conjugateIsotropicVariable h a p := by
    simpa [isotropicVariable, conjugateIsotropicVariable,
      MvPolynomial.C_mul'] using
      (isotropic_inverse_odd_identity
        (MvPolynomial.X (variableIndex a (evenCoordinate h p)) :
          MvPolynomial (Fin ((r + 1) * n)) ℂ)
        (MvPolynomial.X (variableIndex a (oddCoordinate h p)))).symm
  rw [hdecomp, map_add, (totalAmbientCartan h).map_smul,
    (totalAmbientCartan h).map_smul,
    totalAmbientCartan_isotropicVariable,
    totalAmbientCartan_conjugateIsotropicVariable]
  module

theorem antiholomorphicEulerDefect_eq_zero
    {r n : ℕ} (h : 2 * (r + 1) ≤ n)
    (f : MvPolynomial (Fin ((r + 1) * n)) ℂ)
    (hanti : ∀ a p : Fin (r + 1),
      antiholomorphicDerivative h a p f = 0) :
    antiholomorphicEulerDefect h f = 0 := by
  rw [antiholomorphicEulerDefect_apply]
  simp [hanti]

theorem unusedCoordinateEulerDefect_eq_zero
    {r n : ℕ} (h : 2 * (r + 1) ≤ n)
    (f : MvPolynomial (Fin ((r + 1) * n)) ℂ)
    (hunused : ∀ a : Fin (r + 1), ∀ t : Fin n,
      2 * (r + 1) ≤ t.val →
        MvPolynomial.pderiv (variableIndex a t) f = 0) :
    unusedCoordinateEulerDefect h f = 0 := by
  rw [unusedCoordinateEulerDefect_apply]
  apply Finset.sum_eq_zero
  intro a ha
  apply Finset.sum_eq_zero
  intro t ht
  rw [hunused a t (Finset.mem_filter.mp ht).2]
  simp

theorem totalYoungRowEuler_sub_totalAmbientCartan_eq_defects
    {r n : ℕ} (h : 2 * (r + 1) ≤ n) :
    (2 : ℂ) • (totalYoungRowEuler :
      Derivation ℂ (MvPolynomial (Fin ((r + 1) * n)) ℂ)
        (MvPolynomial (Fin ((r + 1) * n)) ℂ)) -
      totalAmbientCartan h =
      (2 : ℂ) • antiholomorphicEulerDefect h +
        (2 : ℂ) • unusedCoordinateEulerDefect h := by
  classical
  apply MvPolynomial.derivation_ext
  intro v
  obtain ⟨⟨a, t⟩, rfl⟩ :=
    (finProdFinEquiv (m := r + 1) (n := n)).surjective v
  change
    (2 : ℂ) • totalYoungRowEuler
        (MvPolynomial.X (variableIndex a t)) -
      totalAmbientCartan h (MvPolynomial.X (variableIndex a t)) =
      (2 : ℂ) • antiholomorphicEulerDefect h
        (MvPolynomial.X (variableIndex a t)) +
        (2 : ℂ) • unusedCoordinateEulerDefect h
          (MvPolynomial.X (variableIndex a t))
  by_cases ht : t.val < 2 * (r + 1)
  · let p := ambientPairIndex h t ht
    by_cases he : t.val % 2 = 0
    · have hpair : evenCoordinate h p = t := by
        apply Fin.ext
        change 2 * (t.val / 2) = t.val
        omega
      have hnot : ¬ 2 * (r + 1) ≤ (evenCoordinate h p).val := by
        simp only [evenCoordinate_val]
        have hp := p.isLt
        omega
      rw [← hpair, totalYoungRowEuler_X, totalAmbientCartan_X_even,
        antiholomorphicEulerDefect_X_even,
        unusedCoordinateEulerDefect_X, if_neg hnot]
      simp only [smul_zero, add_zero]
      simp [isotropicVariable, conjugateIsotropicVariable,
        MvPolynomial.C_mul']
      module
    · have hpair : oddCoordinate h p = t := by
        apply Fin.ext
        change 2 * (t.val / 2) + 1 = t.val
        have hrem : t.val % 2 = 1 := by omega
        omega
      have hnot : ¬ 2 * (r + 1) ≤ (oddCoordinate h p).val := by
        simp only [oddCoordinate_val]
        have hp := p.isLt
        omega
      rw [← hpair, totalYoungRowEuler_X, totalAmbientCartan_X_odd,
        antiholomorphicEulerDefect_X_odd,
        unusedCoordinateEulerDefect_X, if_neg hnot]
      simp only [smul_zero, add_zero]
      have hI :
          (MvPolynomial.C Complex.I :
            MvPolynomial (Fin ((r + 1) * n)) ℂ) ^ 2 = -1 := by
        rw [pow_two, ← map_mul, Complex.I_mul_I, map_neg, map_one]
      simp only [isotropicVariable, conjugateIsotropicVariable,
        Algebra.smul_def, MvPolynomial.algebraMap_eq, map_neg, map_ofNat]
      linear_combination
        (2 : MvPolynomial (Fin ((r + 1) * n)) ℂ) *
          MvPolynomial.X (variableIndex a (oddCoordinate h p)) * hI
  · have htge : 2 * (r + 1) ≤ t.val := Nat.le_of_not_gt ht
    rw [totalYoungRowEuler_X, totalAmbientCartan_X_unused h a t htge,
      antiholomorphicEulerDefect_X_unused h a t htge,
      unusedCoordinateEulerDefect_X, if_pos htge]
    simp

theorem totalAmbientCartan_eq_maximal_of_rowCartan_antiholomorphic_unused
    {r n : ℕ} (h : 2 * (r + 1) ≤ n)
    (lam : Fin (r + 1) → ℕ)
    (f : MvPolynomial (Fin ((r + 1) * n)) ℂ)
    (hrow : ∀ a : Fin (r + 1),
      rowDerivation a a f = (lam a : ℂ) • f)
    (hanti : ∀ a p : Fin (r + 1),
      antiholomorphicDerivative h a p f = 0)
    (hunused : ∀ a : Fin (r + 1), ∀ t : Fin n,
      2 * (r + 1) ≤ t.val →
        MvPolynomial.pderiv (variableIndex a t) f = 0) :
    totalAmbientCartan h f =
      ((2 * (∑ a : Fin (r + 1), lam a) : ℕ) : ℂ) • f := by
  have hidentity := congrArg
    (fun D : Derivation ℂ
      (MvPolynomial (Fin ((r + 1) * n)) ℂ)
      (MvPolynomial (Fin ((r + 1) * n)) ℂ) => D f)
      (totalYoungRowEuler_sub_totalAmbientCartan_eq_defects h)
  change
    (2 : ℂ) • totalYoungRowEuler f - totalAmbientCartan h f =
      (2 : ℂ) • antiholomorphicEulerDefect h f +
        (2 : ℂ) • unusedCoordinateEulerDefect h f at hidentity
  rw [totalYoungRowEuler_of_rowCartan lam f hrow,
    antiholomorphicEulerDefect_eq_zero h f hanti,
    unusedCoordinateEulerDefect_eq_zero h f hunused] at hidentity
  have heq : totalAmbientCartan h f =
      (2 : ℂ) • (((∑ a : Fin (r + 1), lam a : ℕ) : ℂ) • f) := by
    have hzero :
        (2 : ℂ) • (((∑ a : Fin (r + 1), lam a : ℕ) : ℂ) • f) -
          totalAmbientCartan h f = 0 := by
      simpa only [smul_zero, add_zero] using hidentity
    exact (sub_eq_zero.mp hzero).symm
  simpa only [smul_smul, Nat.cast_mul, Nat.cast_ofNat] using heq

end HigherYoungAllRankHarmonicHighestCartanEulerIdentity

end

noncomputable section

set_option autoImplicit false

open scoped BigOperators

namespace HigherYoungAllRankHarmonicHighestUnusedDerivativeVanishing

open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherHarmonicYoung.DeterminantVectors
open MetricCodes.Spherical.HigherYoungAmbientRootRotationDecomposition
open MetricCodes.Spherical.HigherYoungArbitraryRankOrthogonalRootHighestKernel

theorem isotropicMatrix_det_ne_zero
    {r n : ℕ} (h : 2 * (r + 1) ≤ n) :
    Matrix.det (fun a p : Fin (r + 1) => isotropicVariable h a p) ≠ 0 := by
  intro hzero
  have heval := congrArg (MvPolynomial.eval diagonalEvaluation) hzero
  -- PORT: at this pin `rw` does not see a function as a matrix; the matrix is named with `Matrix.of` first.
  replace heval : MvPolynomial.eval diagonalEvaluation
      (Matrix.det (Matrix.of fun a p : Fin (r + 1) => isotropicVariable h a p)) =
        MvPolynomial.eval diagonalEvaluation 0 := heval
  rw [(MvPolynomial.eval diagonalEvaluation).map_det, map_zero] at heval
  have hmatrix :
      (fun a p : Fin (r + 1) =>
        MvPolynomial.eval diagonalEvaluation (isotropicVariable h a p)) =
        (1 : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ) := by
    ext a p
    simp [eval_isotropicVariable, Matrix.one_apply]
  change Matrix.det (fun a p : Fin (r + 1) =>
    MvPolynomial.eval diagonalEvaluation (isotropicVariable h a p)) = 0 at heval
  rw [hmatrix, Matrix.det_one] at heval
  exact one_ne_zero heval

theorem isotropicMatrix_transpose_mulVec_injective
    {r n : ℕ} (h : 2 * (r + 1) ≤ n)
    (v : Fin (r + 1) → MvPolynomial (Fin ((r + 1) * n)) ℂ)
    (hv : Matrix.mulVec
      (Matrix.transpose (fun a p : Fin (r + 1) => isotropicVariable h a p))
      v = 0) :
    v = 0 := by
  by_contra hne
  have hdet := (Matrix.exists_mulVec_eq_zero_iff).mp ⟨v, hne, hv⟩
  -- PORT: `rw [Matrix.det_transpose] at hdet` of the source; at this pin `rw` does not see a function as a matrix, so
  -- `Matrix.det_transpose` is applied to the matrix named with `Matrix.of`.
  replace hdet : Matrix.det (Matrix.of fun a p : Fin (r + 1) => isotropicVariable h a p) = 0 :=
    (Matrix.det_transpose _).symm.trans hdet
  exact isotropicMatrix_det_ne_zero h hdet

theorem isotropicMatrix_unusedDerivative_eq_zero_of_shortRoot
    {r n : ℕ} (h : 2 * (r + 1) ≤ n)
    (f : MvPolynomial (Fin ((r + 1) * n)) ℂ)
    (hantiholomorphic : ∀ a p : Fin (r + 1),
      antiholomorphicDerivative h a p f = 0)
    (t : Fin n)
    (hshort : ∀ p : Fin (r + 1), ambientShortPositiveRoot h p t f = 0)
    (p : Fin (r + 1)) :
    (∑ a : Fin (r + 1),
      isotropicVariable h a p *
        MvPolynomial.pderiv (variableIndex a t) f) = 0 := by
  have hp := hshort p
  rw [ambientShortPositiveRoot_apply] at hp
  have hanti (a : Fin (r + 1)) :
      MvPolynomial.pderiv (variableIndex a (evenCoordinate h p)) f +
        MvPolynomial.C Complex.I *
          MvPolynomial.pderiv (variableIndex a (oddCoordinate h p)) f = 0 :=
    hantiholomorphic a p
  simpa only [hanti, mul_zero, sub_zero] using hp

theorem unused_pderiv_eq_zero_of_antiholomorphic_and_shortRoot
    {r n : ℕ} (h : 2 * (r + 1) ≤ n)
    (f : MvPolynomial (Fin ((r + 1) * n)) ℂ)
    (hantiholomorphic : ∀ a p : Fin (r + 1),
      antiholomorphicDerivative h a p f = 0)
    (hshort : ∀ (p : Fin (r + 1)) (t : Fin n),
      2 * (r + 1) ≤ t.val → ambientShortPositiveRoot h p t f = 0)
    (a : Fin (r + 1)) (t : Fin n)
    (ht : 2 * (r + 1) ≤ t.val) :
    MvPolynomial.pderiv (variableIndex a t) f = 0 := by
  let v : Fin (r + 1) → MvPolynomial (Fin ((r + 1) * n)) ℂ :=
    fun b => MvPolynomial.pderiv (variableIndex b t) f
  have hv : Matrix.mulVec
      (Matrix.transpose (fun b p : Fin (r + 1) => isotropicVariable h b p))
      v = 0 := by
    funext p
    change (∑ b : Fin (r + 1),
      isotropicVariable h b p *
        MvPolynomial.pderiv (variableIndex b t) f) = 0
    exact isotropicMatrix_unusedDerivative_eq_zero_of_shortRoot
      h f hantiholomorphic t (fun p => hshort p t ht) p
  exact congrFun (isotropicMatrix_transpose_mulVec_injective h v hv) a

theorem unused_pderiv_eq_zero_of_antiholomorphic_and_positiveRootKernel
    {r n : ℕ} (h : 2 * (r + 1) ≤ n)
    (f : MvPolynomial (Fin ((r + 1) * n)) ℂ)
    (hantiholomorphic : ∀ a p : Fin (r + 1),
      antiholomorphicDerivative h a p f = 0)
    (hroot : ∀ α : OrthogonalPositiveRoot r n,
      orthogonalPositiveRootDerivation h α f = 0)
    (a : Fin (r + 1)) (t : Fin n)
    (ht : 2 * (r + 1) ≤ t.val) :
    MvPolynomial.pderiv (variableIndex a t) f = 0 :=
  unused_pderiv_eq_zero_of_antiholomorphic_and_shortRoot h f
    hantiholomorphic
    (fun p t ht => hroot (.short p t ht)) a t ht

end HigherYoungAllRankHarmonicHighestUnusedDerivativeVanishing

end

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1800000

open scoped BigOperators

namespace HigherYoungAllRankHarmonicHighestRootEnergyIdentity

open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherHarmonicYoung.DeterminantVectors
open MetricCodes.Spherical.HigherYoungAmbientRootRotationDecomposition

def unusedAmbientCoordinates {r n : ℕ}
    (h : 2 * (r + 1) ≤ n) : Finset (Fin n) :=
  Finset.univ.filter (fun t : Fin n => 2 * (r + 1) ≤ t.val)

@[simp] theorem mem_unusedAmbientCoordinates {r n : ℕ}
    (h : 2 * (r + 1) ≤ n) (t : Fin n) :
    t ∈ unusedAmbientCoordinates h ↔ 2 * (r + 1) ≤ t.val := by
  simp [unusedAmbientCoordinates]

theorem shortRoot_unusedDerivative
    {r n : ℕ} (h : 2 * (r + 1) ≤ n)
    (b p : Fin (r + 1)) (t : Fin n)
    (ht : 2 * (r + 1) ≤ t.val)
    (f : MvPolynomial (Fin ((r + 1) * n)) ℂ) :
    MvPolynomial.pderiv (variableIndex b t)
        (ambientShortPositiveRoot h p t f) =
      (∑ a : Fin (r + 1),
        (isotropicVariable h a p *
          MvPolynomial.pderiv (variableIndex b t)
            (MvPolynomial.pderiv (variableIndex a t) f) -
        MvPolynomial.X (variableIndex a t) *
          MvPolynomial.pderiv (variableIndex b t)
            (antiholomorphicDerivative h a p f))) -
        antiholomorphicDerivative h b p f := by
  classical
  rw [ambientShortPositiveRoot_apply, map_sum]
  change
    (∑ a : Fin (r + 1),
      MvPolynomial.pderiv (variableIndex b t)
        (isotropicVariable h a p *
            MvPolynomial.pderiv (variableIndex a t) f -
          MvPolynomial.X (variableIndex a t) *
            antiholomorphicDerivative h a p f)) = _
  simp_rw [map_sub, MvPolynomial.pderiv_mul,
    pderiv_outside_isotropicVariable h b _ p t ht,
    zero_mul, zero_add, MvPolynomial.pderiv_X]
  simp only [Pi.single_apply, DeterminantVectors.variableIndex_eq_iff,
    and_true, ite_mul, one_mul, zero_mul]
  calc
    _ = ∑ a : Fin (r + 1),
          ((isotropicVariable h a p *
            MvPolynomial.pderiv (variableIndex b t)
              (MvPolynomial.pderiv (variableIndex a t) f) -
            MvPolynomial.X (variableIndex a t) *
              MvPolynomial.pderiv (variableIndex b t)
                (antiholomorphicDerivative h a p f)) -
            if a = b then antiholomorphicDerivative h a p f else 0) := by
      apply Finset.sum_congr rfl
      intro a _
      split_ifs <;> ring
    _ = _ := by
      rw [Finset.sum_sub_distrib]
      simp

theorem shortRoot_unusedDerivative_sum
    {r n : ℕ} (h : 2 * (r + 1) ≤ n)
    (b p : Fin (r + 1))
    (f : MvPolynomial (Fin ((r + 1) * n)) ℂ) :
    (∑ t ∈ unusedAmbientCoordinates h,
      MvPolynomial.pderiv (variableIndex b t)
        (ambientShortPositiveRoot h p t f)) =
      (∑ t ∈ unusedAmbientCoordinates h,
        ∑ a : Fin (r + 1),
          (isotropicVariable h a p *
            MvPolynomial.pderiv (variableIndex b t)
              (MvPolynomial.pderiv (variableIndex a t) f) -
          MvPolynomial.X (variableIndex a t) *
            MvPolynomial.pderiv (variableIndex b t)
              (antiholomorphicDerivative h a p f))) -
        (unusedAmbientCoordinates h).card •
          antiholomorphicDerivative h b p f := by
  classical
  calc
    _ = ∑ t ∈ unusedAmbientCoordinates h,
          ((∑ a : Fin (r + 1),
            (isotropicVariable h a p *
              MvPolynomial.pderiv (variableIndex b t)
                (MvPolynomial.pderiv (variableIndex a t) f) -
            MvPolynomial.X (variableIndex a t) *
              MvPolynomial.pderiv (variableIndex b t)
                (antiholomorphicDerivative h a p f))) -
            antiholomorphicDerivative h b p f) := by
      apply Finset.sum_congr rfl
      intro t ht
      exact shortRoot_unusedDerivative h b p t
        ((mem_unusedAmbientCoordinates h t).mp ht) f
    _ = _ := by
      rw [Finset.sum_sub_distrib]
      simp

theorem shortRoot_unusedDerivative_sum_eq_card_smul_of_rootKernel
    {r n : ℕ} (h : 2 * (r + 1) ≤ n)
    (b p : Fin (r + 1))
    (f : MvPolynomial (Fin ((r + 1) * n)) ℂ)
    (hroot : ∀ t : Fin n, 2 * (r + 1) ≤ t.val →
      ambientShortPositiveRoot h p t f = 0) :
    (∑ t ∈ unusedAmbientCoordinates h,
      ∑ a : Fin (r + 1),
        (isotropicVariable h a p *
          MvPolynomial.pderiv (variableIndex b t)
            (MvPolynomial.pderiv (variableIndex a t) f) -
        MvPolynomial.X (variableIndex a t) *
          MvPolynomial.pderiv (variableIndex b t)
            (antiholomorphicDerivative h a p f))) =
      (unusedAmbientCoordinates h).card •
        antiholomorphicDerivative h b p f := by
  have hzero :
      (∑ t ∈ unusedAmbientCoordinates h,
        MvPolynomial.pderiv (variableIndex b t)
          (ambientShortPositiveRoot h p t f)) = 0 := by
    apply Finset.sum_eq_zero
    intro t ht
    rw [hroot t ((mem_unusedAmbientCoordinates h t).mp ht), map_zero]
  rw [shortRoot_unusedDerivative_sum h b p f] at hzero
  exact sub_eq_zero.mp hzero

end HigherYoungAllRankHarmonicHighestRootEnergyIdentity

end

namespace HigherYoungIsotropicComplexTraceDecomposition

noncomputable section

set_option autoImplicit false

open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherHarmonicYoung.DeterminantVectors

def holomorphicDerivative {r n : ℕ}
    (h : 2 * (r + 1) ≤ n) (a p : Fin (r + 1)) :
    Derivation ℂ (MvPolynomial (Fin ((r + 1) * n)) ℂ)
      (MvPolynomial (Fin ((r + 1) * n)) ℂ) :=
  (MvPolynomial.pderiv (variableIndex a (evenCoordinate h p)) :
    Derivation ℂ (MvPolynomial (Fin ((r + 1) * n)) ℂ)
      (MvPolynomial (Fin ((r + 1) * n)) ℂ)) -
    (MvPolynomial.C Complex.I :
      MvPolynomial (Fin ((r + 1) * n)) ℂ) •
      MvPolynomial.pderiv (variableIndex a (oddCoordinate h p))

@[simp] theorem holomorphicDerivative_apply {r n : ℕ}
    (h : 2 * (r + 1) ≤ n) (a p : Fin (r + 1))
    (f : MvPolynomial (Fin ((r + 1) * n)) ℂ) :
    holomorphicDerivative h a p f =
      MvPolynomial.pderiv (variableIndex a (evenCoordinate h p)) f -
        MvPolynomial.C Complex.I *
          MvPolynomial.pderiv (variableIndex a (oddCoordinate h p)) f := by
  rfl

@[simp] theorem antiholomorphicDerivative_apply {r n : ℕ}
    (h : 2 * (r + 1) ≤ n) (a p : Fin (r + 1))
    (f : MvPolynomial (Fin ((r + 1) * n)) ℂ) :
    antiholomorphicDerivative h a p f =
      MvPolynomial.pderiv (variableIndex a (evenCoordinate h p)) f +
        MvPolynomial.C Complex.I *
          MvPolynomial.pderiv (variableIndex a (oddCoordinate h p)) f := by
  rfl

end

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1600000

open scoped BigOperators
open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherHarmonicYoung.DeterminantVectors
open MetricCodes.Spherical.HigherYoungAllRankHarmonicHighestRootEnergyIdentity
open MetricCodes.Spherical.HigherYoungFullComplexSpanTraceFree
open MetricCodes.Spherical.HigherYoungTwoRowLieIrreducibility

theorem occupiedEven_disjoint_occupiedOdd
    {r n : ℕ} (h : 2 * (r + 1) ≤ n) :
    Disjoint
      (Finset.univ.image (evenCoordinate h))
      (Finset.univ.image (oddCoordinate h)) := by
  classical
  apply Finset.disjoint_left.mpr
  intro t ht he
  obtain ⟨p, _, hp⟩ := Finset.mem_image.mp ht
  obtain ⟨q, _, hq⟩ := Finset.mem_image.mp he
  exact evenCoordinate_ne_oddCoordinate h p q (hp.trans hq.symm)

theorem occupiedCoordinates_eq_even_union_odd
    {r n : ℕ} (h : 2 * (r + 1) ≤ n) :
    Finset.univ.filter (fun t : Fin n => t.val < 2 * (r + 1)) =
      Finset.univ.image (evenCoordinate h) ∪
        Finset.univ.image (oddCoordinate h) := by
  classical
  ext t
  constructor
  · intro ht
    have hlt : t.val < 2 * (r + 1) :=
      (Finset.mem_filter.mp ht).2
    let p : Fin (r + 1) := ⟨t.val / 2, by omega⟩
    by_cases he : t.val % 2 = 0
    · have hp : evenCoordinate h p = t := by
        apply Fin.ext
        change 2 * (t.val / 2) = t.val
        omega
      exact Finset.mem_union_left _
        (Finset.mem_image.mpr ⟨p, Finset.mem_univ p, hp⟩)
    · have hp : oddCoordinate h p = t := by
        apply Fin.ext
        change 2 * (t.val / 2) + 1 = t.val
        have hrem : t.val % 2 = 1 := by omega
        omega
      exact Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨p, Finset.mem_univ p, hp⟩)
  · intro ht
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ t, ?_⟩
    rcases Finset.mem_union.mp ht with ht | ht
    · obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp ht
      have hp := p.isLt
      simp only [evenCoordinate_val]
      omega
    · obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp ht
      have hp := p.isLt
      simp only [oddCoordinate_val]
      omega

theorem sum_occupied_eq_even_odd
    {r n : ℕ} {A : Type*} [AddCommMonoid A]
    (h : 2 * (r + 1) ≤ n) (g : Fin n → A) :
    (∑ t ∈ Finset.univ.filter
      (fun t : Fin n => t.val < 2 * (r + 1)), g t) =
      ∑ p : Fin (r + 1),
        (g (evenCoordinate h p) + g (oddCoordinate h p)) := by
  classical
  rw [occupiedCoordinates_eq_even_union_odd h,
    Finset.sum_union (occupiedEven_disjoint_occupiedOdd h)]
  have heven : Set.InjOn (evenCoordinate h)
      (↑(Finset.univ : Finset (Fin (r + 1))) : Set (Fin (r + 1))) := by
    intro p _ q _ hpq
    exact (evenCoordinate_inj h p q).mp hpq
  have hodd : Set.InjOn (oddCoordinate h)
      (↑(Finset.univ : Finset (Fin (r + 1))) : Set (Fin (r + 1))) := by
    intro p _ q _ hpq
    exact (oddCoordinate_inj h p q).mp hpq
  rw [Finset.sum_image heven, Finset.sum_image hodd,
    ← Finset.sum_add_distrib]

theorem sum_univ_eq_even_odd_add_unused
    {r n : ℕ} {A : Type*} [AddCommMonoid A]
    (h : 2 * (r + 1) ≤ n) (g : Fin n → A) :
    (∑ t : Fin n, g t) =
      (∑ p : Fin (r + 1),
        (g (evenCoordinate h p) + g (oddCoordinate h p))) +
      ∑ t ∈ unusedAmbientCoordinates h, g t := by
  classical
  have hsplit := Finset.sum_filter_add_sum_filter_not
    Finset.univ (fun t : Fin n => t.val < 2 * (r + 1)) g
  have hunused :
      Finset.univ.filter
        (fun t : Fin n => ¬t.val < 2 * (r + 1)) =
        unusedAmbientCoordinates h := by
    ext t
    simp [unusedAmbientCoordinates, Nat.not_lt]
  rw [hunused, sum_occupied_eq_even_odd h g] at hsplit
  exact hsplit.symm

theorem occupiedMixedTrace_eq_holomorphic_antiholomorphic
    {r n : ℕ} (h : 2 * (r + 1) ≤ n)
    (a b p : Fin (r + 1))
    (f : MvPolynomial (Fin ((r + 1) * n)) ℂ) :
    MvPolynomial.pderiv (variableIndex a (evenCoordinate h p))
          (MvPolynomial.pderiv (variableIndex b (evenCoordinate h p)) f) +
        MvPolynomial.pderiv (variableIndex a (oddCoordinate h p))
          (MvPolynomial.pderiv (variableIndex b (oddCoordinate h p)) f) =
      ((2 : ℂ)⁻¹) •
        (holomorphicDerivative h a p (antiholomorphicDerivative h b p f) +
          antiholomorphicDerivative h a p (holomorphicDerivative h b p f)) := by
  change
    MvPolynomial.pderiv (variableIndex a (evenCoordinate h p))
          (MvPolynomial.pderiv (variableIndex b (evenCoordinate h p)) f) +
        MvPolynomial.pderiv (variableIndex a (oddCoordinate h p))
          (MvPolynomial.pderiv (variableIndex b (oddCoordinate h p)) f) = _
  simp only [holomorphicDerivative_apply, antiholomorphicDerivative_apply,
    map_add, map_sub, MvPolynomial.pderiv_C_mul,
    MvPolynomial.smul_eq_C_mul]
  have hI : (MvPolynomial.C Complex.I :
      MvPolynomial (Fin ((r + 1) * n)) ℂ) ^ 2 = -1 := by
    rw [pow_two, ← map_mul, Complex.I_mul_I, map_neg, map_one]
  have hhalf :
      (MvPolynomial.C ((2 : ℂ)⁻¹) :
          MvPolynomial (Fin ((r + 1) * n)) ℂ) * 2 = 1 := by
    rw [← map_ofNat (MvPolynomial.C :
      ℂ →+* MvPolynomial (Fin ((r + 1) * n)) ℂ) 2,
      ← map_mul]
    norm_num
  linear_combination
    -(MvPolynomial.pderiv (variableIndex a (evenCoordinate h p))
        (MvPolynomial.pderiv (variableIndex b (evenCoordinate h p)) f) +
      MvPolynomial.pderiv (variableIndex a (oddCoordinate h p))
        (MvPolynomial.pderiv (variableIndex b (oddCoordinate h p)) f)) * hhalf +
    (2 * MvPolynomial.C ((2 : ℂ)⁻¹) *
      MvPolynomial.pderiv (variableIndex a (oddCoordinate h p))
        (MvPolynomial.pderiv (variableIndex b (oddCoordinate h p)) f)) * hI

theorem complexTraceOperator_eq_isotropicDerivative_add_unused
    {r n : ℕ} (h : 2 * (r + 1) ≤ n)
    (a b : Fin (r + 1))
    (f : MvPolynomial (Fin ((r + 1) * n)) ℂ) :
    complexTraceOperator a b f =
      ((2 : ℂ)⁻¹) •
        (∑ p : Fin (r + 1),
          (holomorphicDerivative h a p
            (antiholomorphicDerivative h b p f) +
            antiholomorphicDerivative h a p
              (holomorphicDerivative h b p f))) +
        ∑ t ∈ unusedAmbientCoordinates h,
          MvPolynomial.pderiv (variableIndex a t)
            (MvPolynomial.pderiv (variableIndex b t) f) := by
  unfold complexTraceOperator
  rw [sum_univ_eq_even_odd_add_unused h]
  congr 1
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro p _
  exact occupiedMixedTrace_eq_holomorphic_antiholomorphic h a b p f

theorem unusedMixedHessian_eq_neg_isotropicDerivative_of_traceFree
    {r n : ℕ} (h : 2 * (r + 1) ≤ n)
    (a b : Fin (r + 1))
    (f : MvPolynomial (Fin ((r + 1) * n)) ℂ)
    (htrace : complexTraceOperator a b f = 0) :
    (∑ t ∈ unusedAmbientCoordinates h,
      MvPolynomial.pderiv (variableIndex a t)
        (MvPolynomial.pderiv (variableIndex b t) f)) =
      -(((2 : ℂ)⁻¹) •
        (∑ p : Fin (r + 1),
          (holomorphicDerivative h a p
            (antiholomorphicDerivative h b p f) +
            antiholomorphicDerivative h a p
              (holomorphicDerivative h b p f)))) := by
  rw [complexTraceOperator_eq_isotropicDerivative_add_unused h a b f]
    at htrace
  exact eq_neg_of_add_eq_zero_right htrace

theorem unusedMixedHessian_of_mem_fullYoungComplexPolynomialSpan
    {r n : ℕ} (h : 2 * (r + 1) ≤ n)
    (lam : Fin (r + 1) → ℕ)
    {f : MvPolynomial (Fin ((r + 1) * n)) ℂ}
    (hf : f ∈ fullYoungComplexPolynomialSpan lam)
    (a b : Fin (r + 1)) :
    (∑ t ∈ unusedAmbientCoordinates h,
      MvPolynomial.pderiv (variableIndex a t)
        (MvPolynomial.pderiv (variableIndex b t) f)) =
      -(((2 : ℂ)⁻¹) •
        (∑ p : Fin (r + 1),
          (holomorphicDerivative h a p
            (antiholomorphicDerivative h b p f) +
            antiholomorphicDerivative h a p
              (holomorphicDerivative h b p f)))) := by
  apply unusedMixedHessian_eq_neg_isotropicDerivative_of_traceFree
  exact complexTraceOperator_of_mem_fullYoungComplexPolynomialSpan
    lam hf a b

end

end HigherYoungIsotropicComplexTraceDecomposition

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1200000

open scoped BigOperators

namespace HigherYoungAllRankAntiHolomorphicRootCommutators

open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherHarmonicYoung.DeterminantVectors

theorem complex_pderiv_commute
    {N : ℕ} (i j : Fin N) (f : MvPolynomial (Fin N) ℂ) :
    MvPolynomial.pderiv i (MvPolynomial.pderiv j f) =
      MvPolynomial.pderiv j (MvPolynomial.pderiv i f) := by
  classical
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add f g hf hg => simp [hf, hg]
  | mul_X f a hf =>
      simp [Pi.single_apply, hf]
      split <;> split <;> simp_all <;> ring

theorem pderiv_rowDerivation
    {r n : ℕ} (a i j : Fin (r + 1)) (k : Fin n)
    (f : MvPolynomial (Fin ((r + 1) * n)) ℂ) :
    MvPolynomial.pderiv (variableIndex a k) (rowDerivation i j f) =
      (if a = i then MvPolynomial.pderiv (variableIndex j k) f else 0) +
        rowDerivation i j (MvPolynomial.pderiv (variableIndex a k) f) := by
  classical
  simp only [rowDerivation_apply, map_sum, MvPolynomial.pderiv_mul,
    Finset.sum_add_distrib]
  apply congrArg₂ (fun x y : MvPolynomial (Fin ((r + 1) * n)) ℂ => x + y)
  · by_cases hai : a = i
    · subst a
      simp [MvPolynomial.pderiv_X, Pi.single_apply,
        DeterminantVectors.variableIndex_eq_iff]
    · simp [MvPolynomial.pderiv_X, Pi.single_apply,
        DeterminantVectors.variableIndex_eq_iff, hai]
  · apply Finset.sum_congr rfl
    intro l _
    rw [complex_pderiv_commute]

theorem rowDerivation_antiholomorphicDerivative_commutator
    {r n : ℕ} (h : 2 * (r + 1) ≤ n)
    (a b c p : Fin (r + 1))
    (f : MvPolynomial (Fin ((r + 1) * n)) ℂ) :
    rowDerivation a b (antiholomorphicDerivative h c p f) -
        antiholomorphicDerivative h c p (rowDerivation a b f) =
      if a = c then -antiholomorphicDerivative h b p f else 0 := by
  classical
  change
    rowDerivation a b
        (MvPolynomial.pderiv (variableIndex c (evenCoordinate h p)) f +
          MvPolynomial.C Complex.I *
            MvPolynomial.pderiv (variableIndex c (oddCoordinate h p)) f) -
      (MvPolynomial.pderiv (variableIndex c (evenCoordinate h p))
          (rowDerivation a b f) +
        MvPolynomial.C Complex.I *
          MvPolynomial.pderiv (variableIndex c (oddCoordinate h p))
            (rowDerivation a b f)) =
      if a = c then
        -(MvPolynomial.pderiv (variableIndex b (evenCoordinate h p)) f +
          MvPolynomial.C Complex.I *
            MvPolynomial.pderiv (variableIndex b (oddCoordinate h p)) f)
      else 0
  rw [(rowDerivation a b).map_add, (rowDerivation a b).leibniz,
    pderiv_rowDerivation c a b (evenCoordinate h p) f,
    pderiv_rowDerivation c a b (oddCoordinate h p) f]
  have hconstant :
      rowDerivation a b (MvPolynomial.C Complex.I :
        MvPolynomial (Fin ((r + 1) * n)) ℂ) = 0 := by
    exact (rowDerivation a b).map_algebraMap Complex.I
  rw [hconstant]
  by_cases hac : a = c
  · subst c
    simp only [ite_true, smul_zero, add_zero, Algebra.smul_def,
      Algebra.algebraMap_self_apply]
    ring
  · have hca : c ≠ a := Ne.symm hac
    simp only [hac, hca, ite_false, smul_zero, add_zero, Algebra.smul_def,
      Algebra.algebraMap_self_apply]
    ring

theorem rowDerivation_antiholomorphicDerivative_matching
    {r n : ℕ} (h : 2 * (r + 1) ≤ n)
    (a b p : Fin (r + 1))
    (f : MvPolynomial (Fin ((r + 1) * n)) ℂ) :
    rowDerivation a b (antiholomorphicDerivative h a p f) -
        antiholomorphicDerivative h a p (rowDerivation a b f) =
      -antiholomorphicDerivative h b p f := by
  simpa using rowDerivation_antiholomorphicDerivative_commutator h a b a p f

end HigherYoungAllRankAntiHolomorphicRootCommutators

end

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 8000000

open scoped BigOperators

namespace HigherYoungAllRankShortRootAntiHolomorphicMixedTraceCancellation

open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherHarmonicYoung.DeterminantVectors
open MetricCodes.Spherical.HigherYoungAmbientRootRotationDecomposition
open MetricCodes.Spherical.HigherYoungAllRankHarmonicHighestRootEnergyIdentity
open MetricCodes.Spherical.HigherYoungIsotropicComplexTraceDecomposition
open MetricCodes.Spherical.HigherYoungAllRankAntiHolomorphicRootCommutators

theorem occupiedRowEuler_eq_isotropicDerivatives
    {r n : ℕ} (h : 2 * (r + 1) ≤ n)
    (a b q : Fin (r + 1))
    (g : MvPolynomial (Fin ((r + 1) * n)) ℂ) :
    MvPolynomial.X (variableIndex a (evenCoordinate h q)) *
          MvPolynomial.pderiv (variableIndex b (evenCoordinate h q)) g +
        MvPolynomial.X (variableIndex a (oddCoordinate h q)) *
          MvPolynomial.pderiv (variableIndex b (oddCoordinate h q)) g =
      ((2 : ℂ)⁻¹) •
        (isotropicVariable h a q * holomorphicDerivative h b q g +
          conjugateIsotropicVariable h a q *
            antiholomorphicDerivative h b q g) := by
  simp only [holomorphicDerivative, antiholomorphicDerivative,
    isotropicVariable, conjugateIsotropicVariable,
    Derivation.add_apply, Derivation.sub_apply,
    Derivation.smul_apply, Algebra.smul_def]
  have hI : (MvPolynomial.C Complex.I :
      MvPolynomial (Fin ((r + 1) * n)) ℂ) ^ 2 = -1 := by
    rw [pow_two, ← map_mul, Complex.I_mul_I, map_neg, map_one]
  have hhalf :
      (MvPolynomial.C ((2 : ℂ)⁻¹) :
          MvPolynomial (Fin ((r + 1) * n)) ℂ) * 2 = 1 := by
    rw [← map_ofNat (MvPolynomial.C :
      ℂ →+* MvPolynomial (Fin ((r + 1) * n)) ℂ) 2,
      ← map_mul]
    norm_num
  change
    MvPolynomial.X (variableIndex a (evenCoordinate h q)) *
          MvPolynomial.pderiv (variableIndex b (evenCoordinate h q)) g +
        MvPolynomial.X (variableIndex a (oddCoordinate h q)) *
          MvPolynomial.pderiv (variableIndex b (oddCoordinate h q)) g =
      MvPolynomial.C ((2 : ℂ)⁻¹) *
        ((MvPolynomial.X (variableIndex a (evenCoordinate h q)) +
            MvPolynomial.C Complex.I *
              MvPolynomial.X (variableIndex a (oddCoordinate h q))) *
          (MvPolynomial.pderiv (variableIndex b (evenCoordinate h q)) g -
            MvPolynomial.C Complex.I *
              MvPolynomial.pderiv (variableIndex b (oddCoordinate h q)) g) +
          (MvPolynomial.X (variableIndex a (evenCoordinate h q)) -
            MvPolynomial.C Complex.I *
              MvPolynomial.X (variableIndex a (oddCoordinate h q))) *
            (MvPolynomial.pderiv (variableIndex b (evenCoordinate h q)) g +
              MvPolynomial.C Complex.I *
                MvPolynomial.pderiv (variableIndex b (oddCoordinate h q)) g))
  linear_combination
    -(MvPolynomial.X (variableIndex a (evenCoordinate h q)) *
        MvPolynomial.pderiv (variableIndex b (evenCoordinate h q)) g +
      MvPolynomial.X (variableIndex a (oddCoordinate h q)) *
        MvPolynomial.pderiv (variableIndex b (oddCoordinate h q)) g) * hhalf +
    (2 * MvPolynomial.C ((2 : ℂ)⁻¹) *
      MvPolynomial.X (variableIndex a (oddCoordinate h q)) *
      MvPolynomial.pderiv (variableIndex b (oddCoordinate h q)) g) * hI

theorem rowDerivation_eq_isotropicDerivatives_add_unused
    {r n : ℕ} (h : 2 * (r + 1) ≤ n)
    (a b : Fin (r + 1))
    (g : MvPolynomial (Fin ((r + 1) * n)) ℂ) :
    rowDerivation a b g =
      ((2 : ℂ)⁻¹) •
        (∑ q : Fin (r + 1),
          (isotropicVariable h a q * holomorphicDerivative h b q g +
            conjugateIsotropicVariable h a q *
              antiholomorphicDerivative h b q g)) +
        ∑ t ∈ unusedAmbientCoordinates h,
          MvPolynomial.X (variableIndex a t) *
            MvPolynomial.pderiv (variableIndex b t) g := by
  rw [rowDerivation_apply, sum_univ_eq_even_odd_add_unused h]
  congr 1
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro q _
  exact occupiedRowEuler_eq_isotropicDerivatives h a b q g

end HigherYoungAllRankShortRootAntiHolomorphicMixedTraceCancellation

end

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 4000000

open scoped BigOperators

namespace HigherYoungAllRankHarmonicRootEnergyTraceRowCancellation

open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherHarmonicYoung.DeterminantVectors
open MetricCodes.Spherical.HigherYoungAllRankHarmonicHighestRootEnergyIdentity
open MetricCodes.Spherical.HigherYoungIsotropicComplexTraceDecomposition
open MetricCodes.Spherical.HigherYoungAllRankShortRootAntiHolomorphicMixedTraceCancellation
open MetricCodes.Spherical.HigherYoungTwoRowLieIrreducibility

private theorem energy_trace_row_algebra_metriccodes2_0c475dba
    {ι κ τ S : Type*} [Fintype ι] [Fintype κ]
    [CommRing S]
    (U : Finset τ) (p : κ) (half : S)
    (z zbar : ι → κ → S)
    (H V : ι → τ → S)
    (HBA ABH : ι → κ → S)
    (HA AB : ι → κ → S)
    (row : ι → S)
    (hh : ∀ a : ι,
      (∑ t ∈ U, H a t) =
        -(half * ∑ q : κ, (HBA a q + ABH a q)))
    (hr : ∀ a : ι,
      row a = half * (∑ q : κ,
        (z a q * HA a q + zbar a q * AB a q)) +
          ∑ t ∈ U, V a t) :
    (∑ t ∈ U, ∑ a : ι, (z a p * H a t - V a t)) =
      -(∑ a : ι, row a) +
        half * (∑ q : κ, ∑ a : ι,
          (z a q * HA a q + zbar a q * AB a q -
            z a p * HBA a q - z a p * ABH a q)) := by
  classical
  calc
    (∑ t ∈ U, ∑ a : ι, (z a p * H a t - V a t)) =
        ∑ a : ι,
          (z a p * (∑ t ∈ U, H a t) - ∑ t ∈ U, V a t) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.sum_sub_distrib, Finset.mul_sum]
    _ = ∑ a : ι,
        (-row a + half * ∑ q : κ,
          (z a q * HA a q + zbar a q * AB a q -
            z a p * HBA a q - z a p * ABH a q)) := by
      apply Finset.sum_congr rfl
      intro a _
      rw [hh a, hr a]
      simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
      simp_rw [← Finset.mul_sum]
      simp_rw [Finset.sum_add_distrib]
      ring
    _ = -(∑ a : ι, row a) +
        half * (∑ q : κ, ∑ a : ι,
          (z a q * HA a q + zbar a q * AB a q -
            z a p * HBA a q - z a p * ABH a q)) := by
      rw [Finset.sum_add_distrib, Finset.sum_neg_distrib,
        ← Finset.mul_sum, Finset.sum_comm]

theorem shortRoot_mixedRemainder_eq_neg_rowDerivation_add_isotropic_traces
    {r n : ℕ} (h : 2 * (r + 1) ≤ n)
    (lam : Fin (r + 1) → ℕ)
    {f : MvPolynomial (Fin ((r + 1) * n)) ℂ}
    (hf : f ∈ fullYoungComplexPolynomialSpan lam)
    (b p : Fin (r + 1)) :
    (∑ t ∈ unusedAmbientCoordinates h,
      ∑ a : Fin (r + 1),
        (isotropicVariable h a p *
          MvPolynomial.pderiv (variableIndex b t)
            (MvPolynomial.pderiv (variableIndex a t) f) -
          MvPolynomial.X (variableIndex a t) *
            MvPolynomial.pderiv (variableIndex b t)
              (antiholomorphicDerivative h a p f))) =
      -(∑ a : Fin (r + 1),
        rowDerivation a b (antiholomorphicDerivative h a p f)) +
        ((2 : ℂ)⁻¹) •
          (∑ q : Fin (r + 1), ∑ a : Fin (r + 1),
            (isotropicVariable h a q *
              holomorphicDerivative h b q
                (antiholomorphicDerivative h a p f) +
              conjugateIsotropicVariable h a q *
                antiholomorphicDerivative h b q
                  (antiholomorphicDerivative h a p f) -
              isotropicVariable h a p *
                holomorphicDerivative h b q
                  (antiholomorphicDerivative h a q f) -
              isotropicVariable h a p *
                antiholomorphicDerivative h b q
                  (holomorphicDerivative h a q f))) := by
  classical
  let P := MvPolynomial (Fin ((r + 1) * n)) ℂ
  let half : P := MvPolynomial.C ((2 : ℂ)⁻¹)
  have hh (a : Fin (r + 1)) :
      (∑ t ∈ unusedAmbientCoordinates h,
        MvPolynomial.pderiv (variableIndex b t)
          (MvPolynomial.pderiv (variableIndex a t) f)) =
        -(half * ∑ q : Fin (r + 1),
          (holomorphicDerivative h b q
            (antiholomorphicDerivative h a q f) +
            antiholomorphicDerivative h b q
              (holomorphicDerivative h a q f))) := by
    simpa [half, MvPolynomial.smul_eq_C_mul] using
      (unusedMixedHessian_of_mem_fullYoungComplexPolynomialSpan
        h lam hf b a)
  have hr (a : Fin (r + 1)) :
      rowDerivation a b (antiholomorphicDerivative h a p f) =
        half * (∑ q : Fin (r + 1),
          (isotropicVariable h a q *
            holomorphicDerivative h b q
              (antiholomorphicDerivative h a p f) +
            conjugateIsotropicVariable h a q *
              antiholomorphicDerivative h b q
                (antiholomorphicDerivative h a p f))) +
          ∑ t ∈ unusedAmbientCoordinates h,
            MvPolynomial.X (variableIndex a t) *
              MvPolynomial.pderiv (variableIndex b t)
                (antiholomorphicDerivative h a p f) := by
    simpa [half, MvPolynomial.smul_eq_C_mul] using
      (rowDerivation_eq_isotropicDerivatives_add_unused h a b
        (antiholomorphicDerivative h a p f))
  have hidentity := energy_trace_row_algebra_metriccodes2_0c475dba
    (unusedAmbientCoordinates h) p half
    (fun a q => isotropicVariable h a q)
    (fun a q => conjugateIsotropicVariable h a q)
    (fun a t => MvPolynomial.pderiv (variableIndex b t)
      (MvPolynomial.pderiv (variableIndex a t) f))
    (fun a t => MvPolynomial.X (variableIndex a t) *
      MvPolynomial.pderiv (variableIndex b t)
        (antiholomorphicDerivative h a p f))
    (fun a q => holomorphicDerivative h b q
      (antiholomorphicDerivative h a q f))
    (fun a q => antiholomorphicDerivative h b q
      (holomorphicDerivative h a q f))
    (fun a q => holomorphicDerivative h b q
      (antiholomorphicDerivative h a p f))
    (fun a q => antiholomorphicDerivative h b q
      (antiholomorphicDerivative h a p f))
    (fun a => rowDerivation a b (antiholomorphicDerivative h a p f))
    hh hr
  simpa [half, MvPolynomial.smul_eq_C_mul] using hidentity

end HigherYoungAllRankHarmonicRootEnergyTraceRowCancellation

end

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1800000

open scoped BigOperators

namespace HigherYoungAmbientDifferenceRootAntiHolomorphicDerivativeCommutator

open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherHarmonicYoung.DeterminantVectors

private theorem complexPolynomial_pderiv_commute_metriccodes2_3f70f505
    {N : ℕ} (i j : Fin N) (f : MvPolynomial (Fin N) ℂ) :
    MvPolynomial.pderiv i (MvPolynomial.pderiv j f) =
      MvPolynomial.pderiv j (MvPolynomial.pderiv i f) := by
  classical
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add f g hf hg => simp [hf, hg]
  | mul_X f a hf =>
      simp [Pi.single_apply, hf]
      split <;> split <;> simp_all <;> ring

private def differenceHolomorphicDerivative_metriccodes2_3f70f505 {r n : ℕ}
    (h : 2 * (r + 1) ≤ n) (a p : Fin (r + 1)) :
    Derivation ℂ (MvPolynomial (Fin ((r + 1) * n)) ℂ)
      (MvPolynomial (Fin ((r + 1) * n)) ℂ) :=
  MvPolynomial.pderiv (variableIndex a (evenCoordinate h p)) -
    (MvPolynomial.C Complex.I : MvPolynomial (Fin ((r + 1) * n)) ℂ) •
      MvPolynomial.pderiv (variableIndex a (oddCoordinate h p))

private theorem pderiv_even_conjugateIsotropicVariable_metriccodes2_3f70f505
    {r n : ℕ} (h : 2 * (r + 1) ≤ n)
    (a p i j : Fin (r + 1)) :
    MvPolynomial.pderiv (variableIndex a (evenCoordinate h p))
        (conjugateIsotropicVariable h i j) =
      if a = i ∧ p = j then 1 else 0 := by
  classical
  simp [conjugateIsotropicVariable, MvPolynomial.pderiv_C_mul,
    Pi.single_apply, DeterminantVectors.variableIndex_eq_iff,
    evenCoordinate_inj, evenCoordinate_ne_oddCoordinate,
    Ne.symm (evenCoordinate_ne_oddCoordinate h p j), eq_comm]

private theorem pderiv_odd_conjugateIsotropicVariable_metriccodes2_3f70f505
    {r n : ℕ} (h : 2 * (r + 1) ≤ n)
    (a p i j : Fin (r + 1)) :
    MvPolynomial.pderiv (variableIndex a (oddCoordinate h p))
        (conjugateIsotropicVariable h i j) =
      if a = i ∧ p = j then -MvPolynomial.C Complex.I else 0 := by
  classical
  simp [conjugateIsotropicVariable, MvPolynomial.pderiv_C_mul,
    Pi.single_apply, DeterminantVectors.variableIndex_eq_iff,
    oddCoordinate_inj, evenCoordinate_ne_oddCoordinate,
    Ne.symm (evenCoordinate_ne_oddCoordinate h j p), eq_comm]
  split_ifs <;> simp

private theorem antiholomorphicDerivative_conjugateIsotropicVariable_metriccodes2_3f70f505
    {r n : ℕ} (h : 2 * (r + 1) ≤ n)
    (a p i j : Fin (r + 1)) :
    antiholomorphicDerivative h a p (conjugateIsotropicVariable h i j) =
      if a = i ∧ p = j then 2 else 0 := by
  change MvPolynomial.pderiv (variableIndex a (evenCoordinate h p))
      (conjugateIsotropicVariable h i j) +
    MvPolynomial.C Complex.I *
      MvPolynomial.pderiv (variableIndex a (oddCoordinate h p))
        (conjugateIsotropicVariable h i j) = _
  rw [pderiv_even_conjugateIsotropicVariable_metriccodes2_3f70f505,
    pderiv_odd_conjugateIsotropicVariable_metriccodes2_3f70f505]
  split_ifs with hp
  · simp [← map_mul, Complex.I_mul_I]
    norm_num
  · simp

private theorem antiholomorphicDerivative_differenceHolomorphicDerivative_commute_metriccodes2_3f70f505
    {r n : ℕ} (h : 2 * (r + 1) ≤ n)
    (a p b q : Fin (r + 1))
    (f : MvPolynomial (Fin ((r + 1) * n)) ℂ) :
    antiholomorphicDerivative h a p (differenceHolomorphicDerivative_metriccodes2_3f70f505 h b q f) =
      differenceHolomorphicDerivative_metriccodes2_3f70f505 h b q (antiholomorphicDerivative h a p f) := by
  change
    MvPolynomial.pderiv (variableIndex a (evenCoordinate h p))
        (MvPolynomial.pderiv (variableIndex b (evenCoordinate h q)) f -
          MvPolynomial.C Complex.I *
            MvPolynomial.pderiv (variableIndex b (oddCoordinate h q)) f) +
      MvPolynomial.C Complex.I *
        MvPolynomial.pderiv (variableIndex a (oddCoordinate h p))
          (MvPolynomial.pderiv (variableIndex b (evenCoordinate h q)) f -
            MvPolynomial.C Complex.I *
              MvPolynomial.pderiv (variableIndex b (oddCoordinate h q)) f) =
      MvPolynomial.pderiv (variableIndex b (evenCoordinate h q))
        (MvPolynomial.pderiv (variableIndex a (evenCoordinate h p)) f +
          MvPolynomial.C Complex.I *
            MvPolynomial.pderiv (variableIndex a (oddCoordinate h p)) f) -
        MvPolynomial.C Complex.I *
          MvPolynomial.pderiv (variableIndex b (oddCoordinate h q))
            (MvPolynomial.pderiv (variableIndex a (evenCoordinate h p)) f +
              MvPolynomial.C Complex.I *
                MvPolynomial.pderiv (variableIndex a (oddCoordinate h p)) f)
  simp only [map_sub, map_add, MvPolynomial.pderiv_C_mul]
  rw [complexPolynomial_pderiv_commute_metriccodes2_3f70f505
      (variableIndex a (evenCoordinate h p))
      (variableIndex b (evenCoordinate h q)) f,
    complexPolynomial_pderiv_commute_metriccodes2_3f70f505
      (variableIndex a (evenCoordinate h p))
      (variableIndex b (oddCoordinate h q)) f,
    complexPolynomial_pderiv_commute_metriccodes2_3f70f505
      (variableIndex a (oddCoordinate h p))
      (variableIndex b (evenCoordinate h q)) f,
    complexPolynomial_pderiv_commute_metriccodes2_3f70f505
      (variableIndex a (oddCoordinate h p))
      (variableIndex b (oddCoordinate h q)) f]
  ring

theorem antiholomorphicDerivative_antiholomorphicDerivative_commute
    {r n : ℕ} (h : 2 * (r + 1) ≤ n)
    (a p b q : Fin (r + 1))
    (f : MvPolynomial (Fin ((r + 1) * n)) ℂ) :
    antiholomorphicDerivative h a p (antiholomorphicDerivative h b q f) =
      antiholomorphicDerivative h b q (antiholomorphicDerivative h a p f) := by
  change
    MvPolynomial.pderiv (variableIndex a (evenCoordinate h p))
        (MvPolynomial.pderiv (variableIndex b (evenCoordinate h q)) f +
          MvPolynomial.C Complex.I *
            MvPolynomial.pderiv (variableIndex b (oddCoordinate h q)) f) +
      MvPolynomial.C Complex.I *
        MvPolynomial.pderiv (variableIndex a (oddCoordinate h p))
          (MvPolynomial.pderiv (variableIndex b (evenCoordinate h q)) f +
            MvPolynomial.C Complex.I *
              MvPolynomial.pderiv (variableIndex b (oddCoordinate h q)) f) =
      MvPolynomial.pderiv (variableIndex b (evenCoordinate h q))
        (MvPolynomial.pderiv (variableIndex a (evenCoordinate h p)) f +
          MvPolynomial.C Complex.I *
            MvPolynomial.pderiv (variableIndex a (oddCoordinate h p)) f) +
        MvPolynomial.C Complex.I *
          MvPolynomial.pderiv (variableIndex b (oddCoordinate h q))
            (MvPolynomial.pderiv (variableIndex a (evenCoordinate h p)) f +
              MvPolynomial.C Complex.I *
                MvPolynomial.pderiv (variableIndex a (oddCoordinate h p)) f)
  simp only [map_add, MvPolynomial.pderiv_C_mul]
  rw [complexPolynomial_pderiv_commute_metriccodes2_3f70f505
      (variableIndex a (evenCoordinate h p))
      (variableIndex b (evenCoordinate h q)) f,
    complexPolynomial_pderiv_commute_metriccodes2_3f70f505
      (variableIndex a (evenCoordinate h p))
      (variableIndex b (oddCoordinate h q)) f,
    complexPolynomial_pderiv_commute_metriccodes2_3f70f505
      (variableIndex a (oddCoordinate h p))
      (variableIndex b (evenCoordinate h q)) f,
    complexPolynomial_pderiv_commute_metriccodes2_3f70f505
      (variableIndex a (oddCoordinate h p))
      (variableIndex b (oddCoordinate h q)) f]
  ring

private theorem ambientPositiveRoot_apply_holomorphic_antiholomorphic_metriccodes2_3f70f505
    {r n : ℕ} (h : 2 * (r + 1) ≤ n)
    (p q : Fin (r + 1))
    (f : MvPolynomial (Fin ((r + 1) * n)) ℂ) :
    ambientPositiveRoot h p q f =
      ∑ a : Fin (r + 1),
        (isotropicVariable h a p * differenceHolomorphicDerivative_metriccodes2_3f70f505 h a q f -
          conjugateIsotropicVariable h a q *
            antiholomorphicDerivative h a p f) := by
  rw [ambientPositiveRoot_apply]
  rfl

theorem ambientPositiveRoot_antiholomorphicDerivative_commutator_apply
    {r n : ℕ} (h : 2 * (r + 1) ≤ n)
    (p q b s : Fin (r + 1))
    (f : MvPolynomial (Fin ((r + 1) * n)) ℂ) :
    ambientPositiveRoot h p q (antiholomorphicDerivative h b s f) -
      antiholomorphicDerivative h b s (ambientPositiveRoot h p q f) =
      if s = q then (2 : ℂ) • antiholomorphicDerivative h b p f else 0 := by
  classical
  rw [ambientPositiveRoot_apply_holomorphic_antiholomorphic_metriccodes2_3f70f505,
    ambientPositiveRoot_apply_holomorphic_antiholomorphic_metriccodes2_3f70f505, map_sum,
    ← Finset.sum_sub_distrib]
  have hterm (a : Fin (r + 1)) :
      (isotropicVariable h a p *
          differenceHolomorphicDerivative_metriccodes2_3f70f505 h a q
            (antiholomorphicDerivative h b s f) -
        conjugateIsotropicVariable h a q *
          antiholomorphicDerivative h a p
            (antiholomorphicDerivative h b s f)) -
        antiholomorphicDerivative h b s
          (isotropicVariable h a p * differenceHolomorphicDerivative_metriccodes2_3f70f505 h a q f -
            conjugateIsotropicVariable h a q *
              antiholomorphicDerivative h a p f) =
      if a = b ∧ s = q then
        (2 : ℂ) • antiholomorphicDerivative h b p f
      else 0 := by
    rw [map_sub, (antiholomorphicDerivative h b s).leibniz,
      (antiholomorphicDerivative h b s).leibniz,
      antiholomorphicDerivative_isotropicVariable,
      antiholomorphicDerivative_conjugateIsotropicVariable_metriccodes2_3f70f505,
      antiholomorphicDerivative_differenceHolomorphicDerivative_commute_metriccodes2_3f70f505,
      antiholomorphicDerivative_antiholomorphicDerivative_commute]
    by_cases hab : a = b
    · subst a
      by_cases hsq : s = q
      · subst s
        simp [Algebra.smul_def]
        rw [map_ofNat (MvPolynomial.C :
          ℂ →+* MvPolynomial (Fin ((r + 1) * n)) ℂ) 2]
        ring
      · simp [hsq]
    · simp [hab, Ne.symm hab]
  simp_rw [hterm]
  by_cases hsq : s = q <;> simp [hsq]

theorem ambientPositiveRoot_antiholomorphicDerivative_of_rootKernel
    {r n : ℕ} (h : 2 * (r + 1) ≤ n)
    (p q b : Fin (r + 1)) (_hpq : p ≠ q)
    (f : MvPolynomial (Fin ((r + 1) * n)) ℂ)
    (hf : ambientPositiveRoot h p q f = 0) :
    ambientPositiveRoot h p q (antiholomorphicDerivative h b q f) =
      (2 : ℂ) • antiholomorphicDerivative h b p f := by
  have hcomm :=
    ambientPositiveRoot_antiholomorphicDerivative_commutator_apply
      h p q b q f
  simpa [hf] using hcomm

end HigherYoungAmbientDifferenceRootAntiHolomorphicDerivativeCommutator

namespace HigherYoungAmbientSumRootHolomorphicDerivativeCommutator

open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherHarmonicYoung.DeterminantVectors
open MetricCodes.Spherical.HigherYoungAmbientRootRotationDecomposition
open MetricCodes.Spherical.HigherYoungAmbientPositiveRootGeneratorAction
open MetricCodes.Spherical.HigherYoungIsotropicComplexTraceDecomposition

attribute [-simp] antiholomorphicDerivative_apply holomorphicDerivative_apply

@[simp] theorem holomorphicDerivative_isotropicVariable {r n : ℕ}
    (h : 2 * (r + 1) ≤ n)
    (a p i j : Fin (r + 1)) :
    holomorphicDerivative h a p (isotropicVariable h i j) =
      if a = i ∧ p = j then 2 else 0 := by
  rw [holomorphicDerivative_apply, pderiv_even_isotropicVariable,
    pderiv_odd_isotropicVariable]
  split_ifs with heq
  · simp [← map_mul, Complex.I_mul_I]
    norm_num
  · simp

theorem complexPolynomial_pderiv_commute {ι : Type*}
    (i j : ι) (f : MvPolynomial ι ℂ) :
    MvPolynomial.pderiv i (MvPolynomial.pderiv j f) =
      MvPolynomial.pderiv j (MvPolynomial.pderiv i f) := by
  classical
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p a hp =>
      simp [Pi.single_apply, hp]
      split <;> split <;> simp_all <;> ring

theorem antiholomorphicDerivative_holomorphicDerivative_commute
    {r n : ℕ} (h : 2 * (r + 1) ≤ n)
    (a p b q : Fin (r + 1))
    (f : MvPolynomial (Fin ((r + 1) * n)) ℂ) :
    antiholomorphicDerivative h a p (holomorphicDerivative h b q f) =
      holomorphicDerivative h b q (antiholomorphicDerivative h a p f) := by
  change
    MvPolynomial.pderiv (variableIndex a (evenCoordinate h p))
        (MvPolynomial.pderiv (variableIndex b (evenCoordinate h q)) f -
          MvPolynomial.C Complex.I *
            MvPolynomial.pderiv (variableIndex b (oddCoordinate h q)) f) +
      MvPolynomial.C Complex.I *
        MvPolynomial.pderiv (variableIndex a (oddCoordinate h p))
          (MvPolynomial.pderiv (variableIndex b (evenCoordinate h q)) f -
            MvPolynomial.C Complex.I *
              MvPolynomial.pderiv (variableIndex b (oddCoordinate h q)) f) =
      MvPolynomial.pderiv (variableIndex b (evenCoordinate h q))
        (MvPolynomial.pderiv (variableIndex a (evenCoordinate h p)) f +
          MvPolynomial.C Complex.I *
            MvPolynomial.pderiv (variableIndex a (oddCoordinate h p)) f) -
        MvPolynomial.C Complex.I *
          MvPolynomial.pderiv (variableIndex b (oddCoordinate h q))
            (MvPolynomial.pderiv (variableIndex a (evenCoordinate h p)) f +
              MvPolynomial.C Complex.I *
                MvPolynomial.pderiv (variableIndex a (oddCoordinate h p)) f)
  simp only [map_sub, map_add, MvPolynomial.pderiv_C_mul]
  rw [complexPolynomial_pderiv_commute
      (variableIndex a (evenCoordinate h p))
      (variableIndex b (evenCoordinate h q)) f,
    complexPolynomial_pderiv_commute
      (variableIndex a (evenCoordinate h p))
      (variableIndex b (oddCoordinate h q)) f,
    complexPolynomial_pderiv_commute
      (variableIndex a (oddCoordinate h p))
      (variableIndex b (evenCoordinate h q)) f,
    complexPolynomial_pderiv_commute
      (variableIndex a (oddCoordinate h p))
      (variableIndex b (oddCoordinate h q)) f]
  ring

@[simp] theorem ambientSumPositiveRoot_self {r n : ℕ}
    (h : 2 * (r + 1) ≤ n) (p : Fin (r + 1)) :
    ambientSumPositiveRoot h p p = 0 := by
  simp [ambientSumPositiveRoot]

theorem ambientSumPositiveRoot_apply_antiholomorphic {r n : ℕ}
    (h : 2 * (r + 1) ≤ n) (p q : Fin (r + 1))
    (f : MvPolynomial (Fin ((r + 1) * n)) ℂ) :
    ambientSumPositiveRoot h p q f =
      ∑ a : Fin (r + 1),
        (isotropicVariable h a p * antiholomorphicDerivative h a q f -
          isotropicVariable h a q * antiholomorphicDerivative h a p f) := by
  change (Derivation.coeFnAddMonoidHom
    (∑ a : Fin (r + 1),
      (isotropicVariable h a p • antiholomorphicDerivative h a q -
        isotropicVariable h a q • antiholomorphicDerivative h a p))) f = _
  rw [map_sum, Finset.sum_apply]
  rfl

theorem ambientSumPositiveRoot_holomorphicDerivative_commutator_apply
    {r n : ℕ} (h : 2 * (r + 1) ≤ n)
    (p q b s : Fin (r + 1))
    (f : MvPolynomial (Fin ((r + 1) * n)) ℂ) :
    ambientSumPositiveRoot h p q (holomorphicDerivative h b s f) -
      holomorphicDerivative h b s (ambientSumPositiveRoot h p q f) =
      (if s = q then (2 : ℂ) • antiholomorphicDerivative h b p f else 0) -
        (if s = p then (2 : ℂ) • antiholomorphicDerivative h b q f else 0) := by
  classical
  rw [ambientSumPositiveRoot_apply_antiholomorphic,
    ambientSumPositiveRoot_apply_antiholomorphic, map_sum]
  rw [← Finset.sum_sub_distrib]
  have hterm (a : Fin (r + 1)) :
      (isotropicVariable h a p *
          antiholomorphicDerivative h a q (holomorphicDerivative h b s f) -
        isotropicVariable h a q *
          antiholomorphicDerivative h a p (holomorphicDerivative h b s f)) -
        holomorphicDerivative h b s
          (isotropicVariable h a p * antiholomorphicDerivative h a q f -
            isotropicVariable h a q * antiholomorphicDerivative h a p f) =
      (if a = b ∧ s = q then
        (2 : ℂ) • antiholomorphicDerivative h b p f else 0) -
      (if a = b ∧ s = p then
        (2 : ℂ) • antiholomorphicDerivative h b q f else 0) := by
    rw [map_sub, (holomorphicDerivative h b s).leibniz,
      (holomorphicDerivative h b s).leibniz,
      antiholomorphicDerivative_holomorphicDerivative_commute,
      antiholomorphicDerivative_holomorphicDerivative_commute,
      holomorphicDerivative_isotropicVariable,
      holomorphicDerivative_isotropicVariable]
    by_cases hab : a = b
    · subst a
      by_cases hsq : s = q <;> by_cases hsp : s = p <;>
        simp_all [smul_eq_mul, Algebra.smul_def] <;>
        rw [map_ofNat (MvPolynomial.C :
          ℂ →+* MvPolynomial (Fin ((r + 1) * n)) ℂ) 2] <;> ring
    · simp [hab, Ne.symm hab, smul_eq_mul]
  simp_rw [hterm]
  by_cases hsq : s = q <;> by_cases hsp : s = p <;>
    simp_all [Finset.sum_sub_distrib, eq_comm]

theorem ambientSumPositiveRoot_holomorphicDerivative_commutator
    {r n : ℕ} (h : 2 * (r + 1) ≤ n)
    (p q b : Fin (r + 1)) (hpq : p ≠ q)
    (f : MvPolynomial (Fin ((r + 1) * n)) ℂ) :
    ambientSumPositiveRoot h p q (holomorphicDerivative h b q f) -
      holomorphicDerivative h b q (ambientSumPositiveRoot h p q f) =
      (2 : ℂ) • antiholomorphicDerivative h b p f := by
  rw [ambientSumPositiveRoot_holomorphicDerivative_commutator_apply]
  simp [Ne.symm hpq]

theorem ambientSumPositiveRoot_holomorphicDerivative_of_rootKernel
    {r n : ℕ} (h : 2 * (r + 1) ≤ n)
    (p q b : Fin (r + 1)) (hpq : p ≠ q)
    (f : MvPolynomial (Fin ((r + 1) * n)) ℂ)
    (hf : ambientSumPositiveRoot h p q f = 0) :
    ambientSumPositiveRoot h p q (holomorphicDerivative h b q f) =
      (2 : ℂ) • antiholomorphicDerivative h b p f := by
  have hcomm := ambientSumPositiveRoot_holomorphicDerivative_commutator
    h p q b hpq f
  simpa [hf] using hcomm

end HigherYoungAmbientSumRootHolomorphicDerivativeCommutator

end

noncomputable section

set_option autoImplicit false

open scoped BigOperators

namespace HigherYoungAmbientSumRootAllHighestHolomorphicEvaluation

open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherHarmonicYoung.DeterminantVectors
open MetricCodes.Spherical.HigherYoungIsotropicComplexTraceDecomposition
open MetricCodes.Spherical.HigherYoungArbitraryRankOrthogonalRootHighestKernel
open MetricCodes.Spherical.HigherYoungAmbientSumRootHolomorphicDerivativeCommutator

theorem ambientSumPositiveRoot_swap {r n : ℕ}
    (h : 2 * (r + 1) ≤ n) (p q : Fin (r + 1)) :
    ambientSumPositiveRoot h p q = -ambientSumPositiveRoot h q p := by
  classical
  unfold ambientSumPositiveRoot
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro a _
  abel

theorem ambientSumPositiveRoot_eq_zero_of_all_positive_root_highest
    {r n : ℕ} (h : 2 * (r + 1) ≤ n)
    (f : MvPolynomial (Fin ((r + 1) * n)) ℂ)
    (hroots : ∀ α : OrthogonalPositiveRoot r n,
      orthogonalPositiveRootDerivation h α f = 0)
    (p q : Fin (r + 1)) :
    ambientSumPositiveRoot h p q f = 0 := by
  rcases lt_trichotomy p q with hpq | hpq | hqp
  · exact hroots (.sum p q hpq)
  · subst q
    simp [ambientSumPositiveRoot_self]
  · have hroot : ambientSumPositiveRoot h q p f = 0 :=
      hroots (.sum q p hqp)
    have hswap := DFunLike.congr_fun (ambientSumPositiveRoot_swap h p q) f
    simpa [hroot] using hswap

theorem ambientSumPositiveRoot_holomorphicDerivative_of_all_positive_root_highest
    {r n : ℕ} (h : 2 * (r + 1) ≤ n)
    (f : MvPolynomial (Fin ((r + 1) * n)) ℂ)
    (hroots : ∀ α : OrthogonalPositiveRoot r n,
      orthogonalPositiveRootDerivation h α f = 0)
    (p q b : Fin (r + 1)) :
    ambientSumPositiveRoot h p q (holomorphicDerivative h b q f) =
      if p = q then 0 else
        (2 : ℂ) • antiholomorphicDerivative h b p f := by
  classical
  by_cases hpq : p = q
  · subst q
    simp [ambientSumPositiveRoot_self]
  · rw [if_neg hpq]
    exact ambientSumPositiveRoot_holomorphicDerivative_of_rootKernel
      h p q b hpq f
      (ambientSumPositiveRoot_eq_zero_of_all_positive_root_highest
        h f hroots p q)

theorem sum_ambientSumPositiveRoot_holomorphicDerivative_of_all_positive_root_highest
    {r n : ℕ} (h : 2 * (r + 1) ≤ n)
    (f : MvPolynomial (Fin ((r + 1) * n)) ℂ)
    (hroots : ∀ α : OrthogonalPositiveRoot r n,
      orthogonalPositiveRootDerivation h α f = 0)
    (p b : Fin (r + 1)) :
    (∑ q : Fin (r + 1),
      ambientSumPositiveRoot h p q (holomorphicDerivative h b q f)) =
      ((2 * r : ℕ) : ℂ) • antiholomorphicDerivative h b p f := by
  classical
  simp_rw [ambientSumPositiveRoot_holomorphicDerivative_of_all_positive_root_highest
    h f hroots p _ b]
  have hcount :
      (∑ q : Fin (r + 1), if p = q then (0 : ℂ) else 2) =
        (r : ℂ) * 2 := by
    calc
      (∑ q : Fin (r + 1), if p = q then (0 : ℂ) else 2) =
          ∑ q ∈ Finset.univ.erase p,
            (if p = q then (0 : ℂ) else 2) := by
            simpa using
              (Finset.sum_erase_add (Finset.univ : Finset (Fin (r + 1)))
                (fun q => if p = q then (0 : ℂ) else 2)
                (Finset.mem_univ p)).symm
      _ = ∑ _q ∈ Finset.univ.erase p, (2 : ℂ) := by
            apply Finset.sum_congr rfl
            intro q hq
            have hneq : p ≠ q :=
              Ne.symm (Finset.ne_of_mem_erase hq)
            simp [hneq]
      _ = (r : ℂ) * 2 := by
            rw [Finset.sum_const,
              Finset.card_erase_of_mem (Finset.mem_univ p)]
            simp [nsmul_eq_mul]
  calc
    (∑ q : Fin (r + 1),
        if p = q then 0 else
          (2 : ℂ) • antiholomorphicDerivative h b p f) =
      (∑ q : Fin (r + 1), if p = q then (0 : ℂ) else 2) •
        antiholomorphicDerivative h b p f := by
          rw [Finset.sum_smul]
          apply Finset.sum_congr rfl
          intro q _
          split_ifs <;> simp
    _ = ((2 * r : ℕ) : ℂ) • antiholomorphicDerivative h b p f := by
          rw [hcount]
          congr 1
          push_cast
          ring

end HigherYoungAmbientSumRootAllHighestHolomorphicEvaluation

end

noncomputable section

set_option autoImplicit false

namespace HigherYoungAllRankHarmonicHighestRootCoercivity

open MetricCodes.Spherical.HigherYoungAllRankHarmonicHighestRootEnergyIdentity

theorem card_unusedAmbientCoordinates {r n : ℕ}
    (h : 2 * (r + 1) ≤ n) :
    (unusedAmbientCoordinates h).card = n - 2 * (r + 1) := by
  rcases lt_or_eq_of_le h with hlt | heq
  · let first : Fin n := ⟨2 * (r + 1), hlt⟩
    have hinterval : unusedAmbientCoordinates h = Finset.Ici first := by
      ext t
      simp only [mem_unusedAmbientCoordinates, Finset.mem_Ici]
      change 2 * (r + 1) ≤ t.val ↔ first.val ≤ t.val
      rfl
    rw [hinterval, Fin.card_Ici]
  · have hempty : unusedAmbientCoordinates h = ∅ := by
      ext t
      simp [unusedAmbientCoordinates]
      omega
    rw [hempty, Finset.card_empty]
    omega

theorem two_le_card_unusedAmbientCoordinates {r n : ℕ}
    (h : 2 * (r + 1) ≤ n)
    (hstable : 2 * (r + 1) + 2 ≤ n) :
    2 ≤ (unusedAmbientCoordinates h).card := by
  rw [card_unusedAmbientCoordinates h]
  omega

theorem triangularResidual_eq_rowTail_add_columnTail {r : ℕ}
    (b p : Fin (r + 1)) :
    2 * (r + 1) - 2 - b.val - p.val =
      (r - b.val) + (r - p.val) := by
  have hb := b.isLt
  have hp := p.isLt
  omega

def harmonicHighestTriangularCoefficient {r n : ℕ}
    (h : 2 * (r + 1) ≤ n)
    (lam mu : Fin (r + 1) → ℕ)
    (b p : Fin (r + 1)) : ℕ :=
  (unusedAmbientCoordinates h).card + lam b + mu p +
    (2 * (r + 1) - 2 - b.val - p.val)

theorem harmonicHighestTriangularCoefficient_eq_tails {r n : ℕ}
    (h : 2 * (r + 1) ≤ n)
    (lam mu : Fin (r + 1) → ℕ)
    (b p : Fin (r + 1)) :
    harmonicHighestTriangularCoefficient h lam mu b p =
      (unusedAmbientCoordinates h).card + lam b + mu p +
        (r - b.val) + (r - p.val) := by
  rw [harmonicHighestTriangularCoefficient,
    triangularResidual_eq_rowTail_add_columnTail]
  omega

theorem two_le_harmonicHighestTriangularCoefficient {r n : ℕ}
    (h : 2 * (r + 1) ≤ n)
    (hstable : 2 * (r + 1) + 2 ≤ n)
    (lam mu : Fin (r + 1) → ℕ)
    (b p : Fin (r + 1)) :
    2 ≤ harmonicHighestTriangularCoefficient h lam mu b p := by
  have hcard := two_le_card_unusedAmbientCoordinates h hstable
  unfold harmonicHighestTriangularCoefficient
  omega

theorem harmonicHighestTriangularCoefficient_ne_zero {r n : ℕ}
    (h : 2 * (r + 1) ≤ n)
    (hstable : 2 * (r + 1) + 2 ≤ n)
    (lam mu : Fin (r + 1) → ℕ)
    (b p : Fin (r + 1)) :
    harmonicHighestTriangularCoefficient h lam mu b p ≠ 0 := by
  have hpositive :=
    two_le_harmonicHighestTriangularCoefficient h hstable lam mu b p
  omega

theorem harmonicHighestTriangularCoefficient_complex_ne_zero {r n : ℕ}
    (h : 2 * (r + 1) ≤ n)
    (hstable : 2 * (r + 1) + 2 ≤ n)
    (lam mu : Fin (r + 1) → ℕ)
    (b p : Fin (r + 1)) :
    (harmonicHighestTriangularCoefficient h lam mu b p : ℂ) ≠ 0 := by
  exact_mod_cast
    harmonicHighestTriangularCoefficient_ne_zero h hstable lam mu b p

end HigherYoungAllRankHarmonicHighestRootCoercivity

end

noncomputable section

set_option autoImplicit false

open scoped BigOperators

namespace HigherYoungAllRankHarmonicHighestTriangularScalarBookkeeping

open MetricCodes.Spherical.HigherYoungAllRankHarmonicHighestRootCoercivity
open MetricCodes.Spherical.HigherYoungAllRankHarmonicHighestRootEnergyIdentity

theorem sum_ite_lt_scalar {r : ℕ} (b : Fin (r + 1)) (c : ℂ) :
    (∑ a : Fin (r + 1), if a < b then c else 0) =
      (b.val : ℂ) * c := by
  classical
  rw [← Finset.sum_filter]
  have hfilter :
      Finset.univ.filter (fun a : Fin (r + 1) => a < b) =
        Finset.Iio b := by
    ext a
    simp
  rw [hfilter, Finset.sum_const, Fin.card_Iio]
  simp [nsmul_eq_mul]

theorem sum_ite_gt_scalar {r : ℕ} (p : Fin (r + 1)) (c : ℂ) :
    (∑ q : Fin (r + 1), if p < q then c else 0) =
      ((r - p.val : ℕ) : ℂ) * c := by
  classical
  rw [← Finset.sum_filter]
  have hfilter :
      Finset.univ.filter (fun q : Fin (r + 1) => p < q) =
        Finset.Ioi p := by
    ext q
    simp
  rw [hfilter, Finset.sum_const, Fin.card_Ioi]
  simp [nsmul_eq_mul]

theorem sum_rowHighest_scalar {r : ℕ}
    (lam : Fin (r + 1) → ℕ) (b : Fin (r + 1)) :
    (∑ a : Fin (r + 1),
      if a < b then -(1 : ℂ)
      else if a = b then (lam b : ℂ) - 1 else 0) =
      (lam b : ℂ) - 1 - (b.val : ℂ) := by
  classical
  calc
    _ = (∑ a : Fin (r + 1), if a < b then -(1 : ℂ) else 0) +
          (∑ a : Fin (r + 1),
            if a = b then (lam b : ℂ) - 1 else 0) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro a _
      by_cases hab : a < b
      · simp [hab, ne_of_lt hab]
      · simp [hab]
    _ = _ := by
      rw [sum_ite_lt_scalar]
      simp
      ring

theorem sum_differenceHighest_scalar {r : ℕ}
    (mu : Fin (r + 1) → ℕ) (p : Fin (r + 1)) :
    (∑ q : Fin (r + 1),
      if q < p then 0
      else if q = p then (2 * mu p : ℕ) + (2 : ℂ)
      else (2 : ℂ)) =
      (2 * mu p : ℕ) + 2 + 2 * ((r - p.val : ℕ) : ℂ) := by
  classical
  calc
    _ = (∑ q : Fin (r + 1),
          if q = p then (2 * mu p : ℕ) + (2 : ℂ) else 0) +
        (∑ q : Fin (r + 1), if p < q then (2 : ℂ) else 0) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro q _
      rcases lt_trichotomy q p with hlt | heq | hgt
      · simp [hlt, hlt.ne, not_lt_of_gt hlt]
      · subst q
        simp
      · simp [not_lt_of_gt hgt, hgt.ne', hgt]
    _ = _ := by
      rw [sum_ite_gt_scalar]
      simp
      ring

theorem harmonicHighestTriangularCoefficient_complex_eq
    {r n : ℕ} (h : 2 * (r + 1) ≤ n)
    (lam mu : Fin (r + 1) → ℕ) (b p : Fin (r + 1)) :
    ((harmonicHighestTriangularCoefficient h lam mu b p : ℕ) : ℂ) =
      ((unusedAmbientCoordinates h).card : ℂ) +
      ((lam b : ℂ) - 1 - (b.val : ℂ)) +
      ((2 : ℂ)⁻¹) *
        (((2 * mu p : ℕ) : ℂ) + 2 +
          2 * ((r - p.val : ℕ) : ℂ) + 2 * (r : ℂ)) := by
  rw [harmonicHighestTriangularCoefficient_eq_tails]
  have hb : b.val ≤ r := by omega
  have hp : p.val ≤ r := by omega
  push_cast
  rw [Nat.cast_sub hb, Nat.cast_sub hp]
  norm_num
  ring

end HigherYoungAllRankHarmonicHighestTriangularScalarBookkeeping

namespace HigherYoungAllRankAntiHolomorphicTriangularSums

open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherHarmonicYoung.DeterminantVectors
open MetricCodes.Spherical.HigherYoungTwoRowLieIrreducibility
open MetricCodes.Spherical.HigherYoungFullComplexSpanRowEquations
open MetricCodes.Spherical.HigherYoungAllRankAntiHolomorphicRootCommutators
open MetricCodes.Spherical.HigherYoungAllRankHarmonicHighestTriangularScalarBookkeeping

theorem rowDerivation_antiholomorphic_sum_of_later_rows
    {r n : ℕ} (h : 2 * (r + 1) ≤ n)
    (lam : Fin (r + 1) → ℕ)
    {f : MvPolynomial (Fin ((r + 1) * n)) ℂ}
    (hf : f ∈ fullYoungComplexPolynomialSpan lam)
    (b p : Fin (r + 1))
    (hrowLater : ∀ a : Fin (r + 1), b < a →
      antiholomorphicDerivative h a p f = 0) :
    (∑ a : Fin (r + 1),
      rowDerivation a b (antiholomorphicDerivative h a p f)) =
      ((lam b : ℂ) - 1 - (b.val : ℂ)) •
        antiholomorphicDerivative h b p f := by
  classical
  have hterm (a : Fin (r + 1)) :
      rowDerivation a b (antiholomorphicDerivative h a p f) =
        (if a < b then -(1 : ℂ)
          else if a = b then (lam b : ℂ) - 1 else 0) •
            antiholomorphicDerivative h b p f := by
    rcases lt_trichotomy a b with hab | hab | hab
    · have hupper :=
        rowDerivation_upper_of_mem_fullYoungComplexPolynomialSpan
          lam hf a b hab
      have hcomm :=
        rowDerivation_antiholomorphicDerivative_matching h a b p f
      rw [hupper, map_zero, sub_zero] at hcomm
      simpa [hab, add_comm] using hcomm
    · subst a
      have hrow :=
        rowDerivation_self_of_mem_fullYoungComplexPolynomialSpan lam hf b
      have hcomm :=
        rowDerivation_antiholomorphicDerivative_matching h b b p f
      rw [hrow, (antiholomorphicDerivative h b p).map_smul] at hcomm
      simp only [lt_self_iff_false, ite_false, ite_true]
      calc
        _ = (lam b : ℂ) • antiholomorphicDerivative h b p f -
              antiholomorphicDerivative h b p f := by
          linear_combination hcomm
        _ = _ := by
          module
    · have hzero := hrowLater a hab
      rw [hzero, map_zero]
      simp [not_lt_of_gt hab, ne_of_gt hab]
  calc
    (∑ a : Fin (r + 1),
      rowDerivation a b (antiholomorphicDerivative h a p f)) =
        ∑ a : Fin (r + 1),
          (if a < b then -(1 : ℂ)
            else if a = b then (lam b : ℂ) - 1 else 0) •
              antiholomorphicDerivative h b p f := by
          apply Finset.sum_congr rfl
          intro a _
          exact hterm a
    _ = (∑ a : Fin (r + 1),
          if a < b then -(1 : ℂ)
          else if a = b then (lam b : ℂ) - 1 else 0) •
            antiholomorphicDerivative h b p f := by
          rw [Finset.sum_smul]
    _ = _ := by
          rw [sum_rowHighest_scalar]

end HigherYoungAllRankAntiHolomorphicTriangularSums

namespace HigherYoungAllRankActualHighestCasimirRigidity

open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherHarmonicYoung.DeterminantVectors
open MetricCodes.Spherical.HigherYoungAmbientDifferenceRootAntiHolomorphicDerivativeCommutator
open MetricCodes.Spherical.HigherYoungArbitraryRankOrthogonalRootHighestKernel
open MetricCodes.Spherical.HigherYoungAllRankHarmonicHighestTriangularScalarBookkeeping

theorem ambientPositiveRoot_antiholomorphic_sum_of_earlier_columns
    {r n : ℕ} (h : 2 * (r + 1) ≤ n)
    (mu : Fin (r + 1) → ℕ)
    (f : MvPolynomial (Fin ((r + 1) * n)) ℂ)
    (hroots : ∀ α : OrthogonalPositiveRoot r n,
      orthogonalPositiveRootDerivation h α f = 0)
    (hcartan : ∀ p : Fin (r + 1),
      ambientCartan h p f = ((2 * mu p : ℕ) : ℂ) • f)
    (b p : Fin (r + 1))
    (hcolEarlier : ∀ q : Fin (r + 1), q < p →
      antiholomorphicDerivative h b q f = 0) :
    (∑ q : Fin (r + 1),
      ambientPositiveRoot h p q
        (antiholomorphicDerivative h b q f)) =
      (((2 * mu p : ℕ) : ℂ) + 2 +
        2 * ((r - p.val : ℕ) : ℂ)) •
          antiholomorphicDerivative h b p f := by
  classical
  have hterm (q : Fin (r + 1)) :
      ambientPositiveRoot h p q
          (antiholomorphicDerivative h b q f) =
        (if q < p then 0
          else if q = p then ((2 * mu p : ℕ) : ℂ) + 2
          else (2 : ℂ)) • antiholomorphicDerivative h b p f := by
    rcases lt_trichotomy q p with hqp | hqp | hqp
    · rw [hcolEarlier q hqp, map_zero]
      simp [hqp]
    · subst q
      have hcomm :
        ambientCartan h p (antiholomorphicDerivative h b p f) -
          antiholomorphicDerivative h b p (ambientCartan h p f) =
            (2 : ℂ) • antiholomorphicDerivative h b p f := by
        simpa [ambientCartan] using
          ambientPositiveRoot_antiholomorphicDerivative_commutator_apply
            h p p b p f
      rw [hcartan p, (antiholomorphicDerivative h b p).map_smul] at hcomm
      simp only [lt_self_iff_false, ite_false, ite_true]
      rw [add_smul]
      simpa [ambientCartan, add_comm] using (sub_eq_iff_eq_add.mp hcomm)
    · have hroot := hroots (.difference p q hqp)
      have hdiff := ambientPositiveRoot_antiholomorphicDerivative_of_rootKernel
        h p q b (ne_of_lt hqp) f hroot
      simpa [not_lt_of_gt hqp, ne_of_gt hqp] using hdiff
  calc
    (∑ q : Fin (r + 1),
      ambientPositiveRoot h p q
        (antiholomorphicDerivative h b q f)) =
        ∑ q : Fin (r + 1),
          (if q < p then 0
            else if q = p then ((2 * mu p : ℕ) : ℂ) + 2
            else (2 : ℂ)) • antiholomorphicDerivative h b p f := by
          apply Finset.sum_congr rfl
          intro q _
          exact hterm q
    _ = (∑ q : Fin (r + 1),
          if q < p then 0
          else if q = p then ((2 * mu p : ℕ) : ℂ) + 2
          else (2 : ℂ)) • antiholomorphicDerivative h b p f := by
          rw [Finset.sum_smul]
    _ = _ := by
          rw [sum_differenceHighest_scalar mu p]

end HigherYoungAllRankActualHighestCasimirRigidity

end

section

set_option autoImplicit false

namespace HigherYoungFiniteDescendingAscendingInduction

theorem fin_descending_ascending_induction
    {m : ℕ} {P : Fin m → Fin m → Prop}
    (hstep : ∀ b p : Fin m,
      (∀ a : Fin m, b < a → ∀ q : Fin m, P a q) →
      (∀ q : Fin m, q < p → P b q) → P b p) :
    ∀ b p : Fin m, P b p := by
  intro b
  induction hd : m - b.val using Nat.strong_induction_on generalizing b with
  | h d ih =>
      intro p
      induction hp : p.val using Nat.strong_induction_on generalizing p with
      | h e ihe =>
          apply hstep b p
          · intro a hba q
            apply ih (m - a.val) (by omega) a rfl q
          · intro q hqp
            apply ihe q.val (by omega) q rfl

end HigherYoungFiniteDescendingAscendingInduction

end

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 3200000

open scoped BigOperators

namespace HigherYoungAllRankActualHighestAntiHolomorphicRecurrence

open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherHarmonicYoung.DeterminantVectors
open MetricCodes.Spherical.HigherYoungTwoRowLieIrreducibility
open MetricCodes.Spherical.HigherYoungIsotropicComplexTraceDecomposition
open MetricCodes.Spherical.HigherYoungAmbientRootRotationDecomposition
open MetricCodes.Spherical.HigherYoungArbitraryRankOrthogonalRootHighestKernel
open MetricCodes.Spherical.HigherYoungAmbientSumRootHolomorphicDerivativeCommutator
open MetricCodes.Spherical.HigherYoungAmbientDifferenceRootAntiHolomorphicDerivativeCommutator
open MetricCodes.Spherical.HigherYoungAmbientSumRootAllHighestHolomorphicEvaluation
open MetricCodes.Spherical.HigherYoungAllRankHarmonicHighestRootEnergyIdentity
open MetricCodes.Spherical.HigherYoungAllRankHarmonicHighestRootCoercivity
open MetricCodes.Spherical.HigherYoungAllRankHarmonicHighestTriangularScalarBookkeeping
open MetricCodes.Spherical.HigherYoungAllRankHarmonicRootEnergyTraceRowCancellation
open MetricCodes.Spherical.HigherYoungAllRankAntiHolomorphicTriangularSums
open MetricCodes.Spherical.HigherYoungAllRankActualHighestCasimirRigidity
open MetricCodes.Spherical.HigherYoungFiniteDescendingAscendingInduction

private theorem ambientPositiveRoot_apply_isotropicDerivatives_metriccodes2_4c407e12
    {r n : ℕ} (h : 2 * (r + 1) ≤ n)
    (p q : Fin (r + 1))
    (g : MvPolynomial (Fin ((r + 1) * n)) ℂ) :
    ambientPositiveRoot h p q g =
      ∑ a : Fin (r + 1),
        (isotropicVariable h a p * holomorphicDerivative h a q g -
          conjugateIsotropicVariable h a q *
            antiholomorphicDerivative h a p g) := by
  rw [ambientPositiveRoot_apply]
  rfl

private theorem mixedIsotropicRemainder_eq_negative_root_actions_metriccodes2_4c407e12
    {r n : ℕ} (h : 2 * (r + 1) ≤ n)
    (f : MvPolynomial (Fin ((r + 1) * n)) ℂ)
    (b p q : Fin (r + 1)) :
    (∑ a : Fin (r + 1),
      (isotropicVariable h a q *
          holomorphicDerivative h b q
            (antiholomorphicDerivative h a p f) +
        conjugateIsotropicVariable h a q *
          antiholomorphicDerivative h b q
            (antiholomorphicDerivative h a p f) -
        isotropicVariable h a p *
          holomorphicDerivative h b q
            (antiholomorphicDerivative h a q f) -
        isotropicVariable h a p *
          antiholomorphicDerivative h b q
            (holomorphicDerivative h a q f))) =
      -(ambientSumPositiveRoot h p q
          (holomorphicDerivative h b q f) +
        ambientPositiveRoot h p q
          (antiholomorphicDerivative h b q f)) := by
  classical
  rw [ambientSumPositiveRoot_apply_antiholomorphic,
    ambientPositiveRoot_apply_isotropicDerivatives_metriccodes2_4c407e12,
    ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro a _
  rw [← antiholomorphicDerivative_holomorphicDerivative_commute
        h a p b q f,
      antiholomorphicDerivative_antiholomorphicDerivative_commute
        h b q a p f,
      ← antiholomorphicDerivative_holomorphicDerivative_commute
        h a q b q f,
      antiholomorphicDerivative_holomorphicDerivative_commute
        h b q a q f]
  ring

theorem harmonicHighestRoot_antiholomorphic_operator_recurrence
    {r n : ℕ} (h : 2 * (r + 1) ≤ n)
    (lam : Fin (r + 1) → ℕ)
    {f : MvPolynomial (Fin ((r + 1) * n)) ℂ}
    (hf : f ∈ fullYoungComplexPolynomialSpan lam)
    (hroots : ∀ α : OrthogonalPositiveRoot r n,
      orthogonalPositiveRootDerivation h α f = 0)
    (b p : Fin (r + 1)) :
    (((unusedAmbientCoordinates h).card + r : ℕ) : ℂ) •
          antiholomorphicDerivative h b p f +
        (∑ a : Fin (r + 1),
          rowDerivation a b (antiholomorphicDerivative h a p f)) +
        ((2 : ℂ)⁻¹) •
          (∑ q : Fin (r + 1),
            ambientPositiveRoot h p q
              (antiholomorphicDerivative h b q f)) = 0 := by
  classical
  have henergy :=
    shortRoot_unusedDerivative_sum_eq_card_smul_of_rootKernel
      h b p f (fun t ht => hroots (.short p t ht))
  rw [shortRoot_mixedRemainder_eq_neg_rowDerivation_add_isotropic_traces
        h lam hf b p] at henergy
  have hdouble :
      (∑ q : Fin (r + 1),
        ∑ a : Fin (r + 1),
          (isotropicVariable h a q *
              holomorphicDerivative h b q
                (antiholomorphicDerivative h a p f) +
            conjugateIsotropicVariable h a q *
              antiholomorphicDerivative h b q
                (antiholomorphicDerivative h a p f) -
            isotropicVariable h a p *
              holomorphicDerivative h b q
                (antiholomorphicDerivative h a q f) -
            isotropicVariable h a p *
              antiholomorphicDerivative h b q
                (holomorphicDerivative h a q f))) =
        -((∑ q : Fin (r + 1),
            ambientSumPositiveRoot h p q
              (holomorphicDerivative h b q f)) +
          (∑ q : Fin (r + 1),
            ambientPositiveRoot h p q
              (antiholomorphicDerivative h b q f))) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl
      (fun q _ => mixedIsotropicRemainder_eq_negative_root_actions_metriccodes2_4c407e12 h f b p q)
  rw [hdouble,
    sum_ambientSumPositiveRoot_holomorphicDerivative_of_all_positive_root_highest
      h f hroots p b,
    ← Nat.cast_smul_eq_nsmul ℂ] at henergy
  have hhalf :
      ((2 : ℂ)⁻¹) * (((2 * r : ℕ) : ℂ)) = (r : ℂ) := by
    push_cast
    ring
  rw [smul_neg, smul_add, smul_smul, hhalf] at henergy
  have hcard :
      (((unusedAmbientCoordinates h).card + r : ℕ) : ℂ) =
        ((unusedAmbientCoordinates h).card : ℂ) + (r : ℂ) := by
    push_cast
    rfl
  rw [hcard, add_smul]
  linear_combination -henergy

theorem antiholomorphicDerivative_eq_zero_of_positiveRootKernel_nonnegativeCartan
    {r n : ℕ} (h : 2 * (r + 1) ≤ n)
    (hstable : 2 * (r + 1) + 2 ≤ n)
    (lam mu : Fin (r + 1) → ℕ)
    {f : MvPolynomial (Fin ((r + 1) * n)) ℂ}
    (hf : f ∈ fullYoungComplexPolynomialSpan lam)
    (hroots : ∀ α : OrthogonalPositiveRoot r n,
      orthogonalPositiveRootDerivation h α f = 0)
    (hcartan : ∀ p : Fin (r + 1),
      ambientCartan h p f = ((2 * mu p : ℕ) : ℂ) • f) :
    ∀ b p : Fin (r + 1), antiholomorphicDerivative h b p f = 0 := by
  apply fin_descending_ascending_induction
  intro b p hrowLater hcolEarlier
  have hrec := harmonicHighestRoot_antiholomorphic_operator_recurrence
    h lam hf hroots b p
  rw [rowDerivation_antiholomorphic_sum_of_later_rows
        h lam hf b p (fun a ha => hrowLater a ha p),
      ambientPositiveRoot_antiholomorphic_sum_of_earlier_columns
        h mu f hroots hcartan b p hcolEarlier] at hrec
  have hcoefficient :
      (harmonicHighestTriangularCoefficient h lam mu b p : ℂ) •
        antiholomorphicDerivative h b p f = 0 := by
    have hcard :
        (((unusedAmbientCoordinates h).card + r : ℕ) : ℂ) =
          ((unusedAmbientCoordinates h).card : ℂ) + (r : ℂ) := by
      push_cast
      rfl
    rw [hcard] at hrec
    calc
      (harmonicHighestTriangularCoefficient h lam mu b p : ℂ) •
          antiholomorphicDerivative h b p f =
        (((unusedAmbientCoordinates h).card : ℂ) + (r : ℂ) +
          ((lam b : ℂ) - 1 - (b.val : ℂ)) +
          ((2 : ℂ)⁻¹) *
            (((2 * mu p : ℕ) : ℂ) + 2 +
              2 * ((r - p.val : ℕ) : ℂ))) •
            antiholomorphicDerivative h b p f := by
              congr 1
              rw [harmonicHighestTriangularCoefficient_complex_eq]
              field_simp
              ring
      _ = 0 := by
            rw [add_smul, add_smul, mul_smul]
            exact hrec
  exact (smul_eq_zero.mp hcoefficient).resolve_left
    (harmonicHighestTriangularCoefficient_complex_ne_zero
      h hstable lam mu b p)

end HigherYoungAllRankActualHighestAntiHolomorphicRecurrence

end

noncomputable section

set_option autoImplicit false

namespace HigherYoungAllRankShortNegativeRootNilpotence

open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherHarmonicYoung.DeterminantVectors
open MetricCodes.Spherical.HigherYoungTwoRowLieIrreducibility

def ambientShortNegativeRoot {r n : ℕ}
    (h : 2 * (r + 1) ≤ n) (p : Fin (r + 1)) (t : Fin n) :
    Derivation ℂ (MvPolynomial (Fin ((r + 1) * n)) ℂ)
      (MvPolynomial (Fin ((r + 1) * n)) ℂ) :=
  -complexAmbientRotation (r := r) (evenCoordinate h p) t +
    Complex.I • complexAmbientRotation (r := r) (oddCoordinate h p) t

end HigherYoungAllRankShortNegativeRootNilpotence

end

namespace HigherYoungAllRankHighestShortRootWeightNonnegative

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1200000

open scoped BigOperators
open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherHarmonicYoung.DeterminantVectors
open MetricCodes.Spherical.HigherYoungAmbientRootRotationDecomposition
open MetricCodes.Spherical.HigherYoungArbitraryRankDominantHighestLinePreservation
open MetricCodes.Spherical.HigherYoungAllRankShortNegativeRootNilpotence
open MetricCodes.Spherical.HigherYoungTwoRowLieIrreducibility

@[simp] theorem complexAmbientCoordinateDerivation_X
    {r n : ℕ} (a b : Fin n) (i : Fin (r + 1)) (k : Fin n) :
    complexAmbientCoordinateDerivation (r := r) a b
        (MvPolynomial.X (variableIndex i k) :
          MvPolynomial (Fin ((r + 1) * n)) ℂ) =
      if b = k then MvPolynomial.X (variableIndex i a) else 0 := by
  classical
  rw [complexAmbientCoordinateDerivation_apply]
  by_cases hbk : b = k
  · subst k
    simp [MvPolynomial.pderiv_X, Pi.single_apply,
      DeterminantVectors.variableIndex_eq_iff]
  · have hkb : k ≠ b := Ne.symm hbk
    simp [MvPolynomial.pderiv_X, Pi.single_apply,
      DeterminantVectors.variableIndex_eq_iff, hbk, hkb]

@[simp] theorem complexAmbientRotation_X
    {r n : ℕ} (a b : Fin n) (i : Fin (r + 1)) (k : Fin n) :
    complexAmbientRotation (r := r) a b
        (MvPolynomial.X (variableIndex i k) :
          MvPolynomial (Fin ((r + 1) * n)) ℂ) =
      (if b = k then MvPolynomial.X (variableIndex i a) else 0) -
        (if a = k then MvPolynomial.X (variableIndex i b) else 0) := by
  change
    complexAmbientCoordinateDerivation (r := r) a b
        (MvPolynomial.X (variableIndex i k)) -
      complexAmbientCoordinateDerivation (r := r) b a
        (MvPolynomial.X (variableIndex i k)) = _
  rw [complexAmbientCoordinateDerivation_X,
    complexAmbientCoordinateDerivation_X]

theorem complexAmbientRotation_commutator_same_right
    {r n : ℕ} (a b t : Fin n)
    (hab : a ≠ b) (hat : a ≠ t) (hbt : b ≠ t) :
    ⁅complexAmbientRotation (r := r) a t,
      complexAmbientRotation (r := r) b t⁆ =
      complexAmbientRotation (r := r) b a := by
  classical
  have hcoordinate (i : Fin (r + 1)) (k : Fin n) :
      ⁅complexAmbientRotation (r := r) a t,
        complexAmbientRotation (r := r) b t⁆
          (MvPolynomial.X (variableIndex i k)) =
        complexAmbientRotation (r := r) b a
          (MvPolynomial.X (variableIndex i k)) := by
    simp only [Derivation.commutator_apply, complexAmbientRotation_X]
    split_ifs <;> simp_all [complexAmbientRotation_X, eq_comm]
  apply MvPolynomial.derivation_ext
  intro x
  let i := ((finProdFinEquiv (m := r + 1) (n := n)).symm x).1
  let k := ((finProdFinEquiv (m := r + 1) (n := n)).symm x).2
  have hx : variableIndex i k = x :=
    (finProdFinEquiv (m := r + 1) (n := n)).apply_symm_apply x
  simpa only [hx] using hcoordinate i k

theorem ambientShortPositiveRoot_negative_commutator
    {r n : ℕ} (hn : 2 * (r + 1) ≤ n)
    (p : Fin (r + 1)) (t : Fin n)
    (ht : 2 * (r + 1) ≤ t.val) :
    ⁅ambientShortPositiveRoot hn p t,
      ambientShortNegativeRoot hn p t⁆ =
      ambientCartan hn p := by
  have heo : evenCoordinate hn p ≠ oddCoordinate hn p :=
    evenCoordinate_ne_oddCoordinate hn p p
  have het : evenCoordinate hn p ≠ t := by
    intro h
    have hx := congrArg Fin.val h
    simp only [evenCoordinate_val] at hx
    have hp := p.isLt
    omega
  have hot : oddCoordinate hn p ≠ t := by
    intro h
    have hx := congrArg Fin.val h
    simp only [oddCoordinate_val] at hx
    have hp := p.isLt
    omega
  rw [ambientShortPositiveRoot_eq_complexRotations,
    ambientShortNegativeRoot, ambientCartan_eq_twice_I_complexRotation]
  calc
    ⁅complexAmbientRotation (r := r) (evenCoordinate hn p) t +
        Complex.I • complexAmbientRotation (r := r) (oddCoordinate hn p) t,
      -complexAmbientRotation (r := r) (evenCoordinate hn p) t +
        Complex.I • complexAmbientRotation (r := r) (oddCoordinate hn p) t⁆ =
        ((2 : ℂ) * Complex.I) •
          ⁅complexAmbientRotation (r := r) (evenCoordinate hn p) t,
            complexAmbientRotation (r := r) (oddCoordinate hn p) t⁆ := by
      apply Derivation.ext
      intro f
      simp only [Derivation.commutator_apply, Derivation.add_apply,
        Derivation.neg_apply, Derivation.smul_apply,
        map_add, map_neg, Derivation.map_smul]
      module
    _ = _ := by
      rw [complexAmbientRotation_commutator_same_right
        (evenCoordinate hn p) (oddCoordinate hn p) t heo het hot]

end

noncomputable section

set_option autoImplicit false

open scoped BigOperators InnerProductSpace
open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherHarmonicYoung.DeterminantVectors
open MetricCodes.Spherical.HigherHarmonicYoung.MixedSignature
open MetricCodes.Spherical.HigherYoungAmbientRootRotationDecomposition
open MetricCodes.Spherical.HigherYoungArbitraryRankDominantHighestLinePreservation
open MetricCodes.Spherical.HigherYoungArbitraryRankOrthogonalRootHighestKernel
open MetricCodes.Spherical.HigherYoungAllRankShortNegativeRootNilpotence
open MetricCodes.Spherical.HigherYoungTwoRowLieIrreducibility

theorem ambientShortPositiveRoot_youngComplexPair
    {r n : ℕ} (hn : 2 * (r + 1) ≤ n)
    (lam : Fin (r + 1) → ℕ)
    (p : Fin (r + 1)) (t : Fin n)
    (u v : HarmonicYoungSpace (n := n) lam) :
    ambientShortPositiveRoot hn p t (youngComplexPair lam u v) =
      youngComplexPair lam
        (youngAmbientRotation lam (evenCoordinate hn p) t u -
          youngAmbientRotation lam (oddCoordinate hn p) t v)
        (youngAmbientRotation lam (evenCoordinate hn p) t v +
          youngAmbientRotation lam (oddCoordinate hn p) t u) := by
  rw [ambientShortPositiveRoot_eq_complexRotations]
  change
    complexAmbientRotation (r := r) (evenCoordinate hn p) t
        (youngComplexPair lam u v) +
      Complex.I • complexAmbientRotation (r := r)
        (oddCoordinate hn p) t (youngComplexPair lam u v) = _
  rw [complexAmbientRotation_youngComplexPair,
    complexAmbientRotation_youngComplexPair,
    complex_smul_youngComplexPair]
  simp only [Complex.I_re, Complex.I_im, zero_smul, one_smul,
    zero_sub, zero_add]
  rw [← youngComplexPair_add]
  simp [sub_eq_add_neg]

theorem ambientShortNegativeRoot_youngComplexPair
    {r n : ℕ} (hn : 2 * (r + 1) ≤ n)
    (lam : Fin (r + 1) → ℕ)
    (p : Fin (r + 1)) (t : Fin n)
    (u v : HarmonicYoungSpace (n := n) lam) :
    ambientShortNegativeRoot hn p t (youngComplexPair lam u v) =
      youngComplexPair lam
        (-youngAmbientRotation lam (evenCoordinate hn p) t u -
          youngAmbientRotation lam (oddCoordinate hn p) t v)
        (-youngAmbientRotation lam (evenCoordinate hn p) t v +
          youngAmbientRotation lam (oddCoordinate hn p) t u) := by
  unfold ambientShortNegativeRoot
  change
    -complexAmbientRotation (r := r) (evenCoordinate hn p) t
        (youngComplexPair lam u v) +
      Complex.I • complexAmbientRotation (r := r)
        (oddCoordinate hn p) t (youngComplexPair lam u v) = _
  rw [complexAmbientRotation_youngComplexPair,
    complexAmbientRotation_youngComplexPair]
  rw [← neg_one_smul ℂ]
  rw [complex_smul_youngComplexPair,
    complex_smul_youngComplexPair]
  simp only [Complex.I_re, Complex.I_im, Complex.neg_re, Complex.neg_im,
    Complex.one_re, Complex.one_im, neg_zero, zero_smul, one_smul,
    neg_smul, sub_zero, zero_add, zero_sub]
  rw [← youngComplexPair_add]
  simp [sub_eq_add_neg]

theorem shortRootYoungPair_inner_adjoint
    {r n : ℕ} (hn : 2 * (r + 1) ≤ n)
    (lam : Fin (r + 1) → ℕ)
    (p : Fin (r + 1)) (t : Fin n)
    (u v x y : HarmonicYoungSpace (n := n) lam) :
    ⟪youngAmbientRotation lam (evenCoordinate hn p) t u -
          youngAmbientRotation lam (oddCoordinate hn p) t v, x⟫_ℝ +
      ⟪youngAmbientRotation lam (evenCoordinate hn p) t v +
          youngAmbientRotation lam (oddCoordinate hn p) t u, y⟫_ℝ =
      ⟪u, -youngAmbientRotation lam (evenCoordinate hn p) t x -
          youngAmbientRotation lam (oddCoordinate hn p) t y⟫_ℝ +
        ⟪v, -youngAmbientRotation lam (evenCoordinate hn p) t y +
          youngAmbientRotation lam (oddCoordinate hn p) t x⟫_ℝ := by
  have hsubL (a b c : HarmonicYoungSpace (n := n) lam) :
      ⟪a - b, c⟫_ℝ = ⟪a, c⟫_ℝ - ⟪b, c⟫_ℝ := by
    simp_rw [young_inner_eq_polynomialInner]
    exact SpherePacking.fischer_polynomialInner_sub_left
      ((r + 1) * n) a b c
  have haddL (a b c : HarmonicYoungSpace (n := n) lam) :
      ⟪a + b, c⟫_ℝ = ⟪a, c⟫_ℝ + ⟪b, c⟫_ℝ := by
    simp_rw [young_inner_eq_polynomialInner]
    exact SpherePacking.Fischer.polynomialInner_add_left
      ((r + 1) * n) a b c
  have hsubR (a b c : HarmonicYoungSpace (n := n) lam) :
      ⟪a, b - c⟫_ℝ = ⟪a, b⟫_ℝ - ⟪a, c⟫_ℝ := by
    simp_rw [young_inner_eq_polynomialInner]
    exact MetricCodes.Spherical.AssociatedOverlap.polynomialInner_sub_right
      ((r + 1) * n) a b c
  have haddR (a b c : HarmonicYoungSpace (n := n) lam) :
      ⟪a, b + c⟫_ℝ = ⟪a, b⟫_ℝ + ⟪a, c⟫_ℝ := by
    simp_rw [young_inner_eq_polynomialInner]
    exact SpherePacking.Fischer.polynomialInner_add_right
      ((r + 1) * n) a b c
  have hnegR (a b : HarmonicYoungSpace (n := n) lam) :
      ⟪a, -b⟫_ℝ = -⟪a, b⟫_ℝ := by
    simp_rw [young_inner_eq_polynomialInner]
    simpa using SpherePacking.Fischer.polynomialInner_smul_right
      ((r + 1) * n) (-1 : ℝ) a b
  rw [hsubL, haddL, hsubR, haddR, hnegR, hnegR,
    youngAmbientRotation_inner, youngAmbientRotation_inner,
    youngAmbientRotation_inner, youngAmbientRotation_inner]
  ring

theorem shortRootHighest_signedWeight_nonnegative
    {r n : ℕ} (hn : 2 * (r + 1) ≤ n)
    (lam : Fin (r + 1) → ℕ)
    {f : MvPolynomial (Fin ((r + 1) * n)) ℂ}
    (hf : f ∈ fullYoungComplexPolynomialSpan (n := n) lam)
    (hfzero : f ≠ 0)
    (p : Fin (r + 1)) (t : Fin n)
    (ht : 2 * (r + 1) ≤ t.val)
    (hroot : ambientShortPositiveRoot hn p t f = 0)
    (mu : ℤ)
    (hcartan : ambientCartan hn p f =
      ((2 : ℂ) * (mu : ℂ)) • f) :
    0 ≤ mu := by
  have hparts := realPart_imaginaryPart_mem_of_mem_polynomialComplexSpan
    (harmonicYoungSubmodule lam) f hf
  let u : HarmonicYoungSpace (n := n) lam :=
    ⟨polynomialRealPart f, hparts.1⟩
  let v : HarmonicYoungSpace (n := n) lam :=
    ⟨polynomialImaginaryPart f, hparts.2⟩
  have hfPair : f = youngComplexPair lam u v := by
    apply complexPolynomial_eq_of_real_imaginary
    · exact (polynomialRealPart_youngComplexPair lam u v).symm
    · exact (polynomialImaginaryPart_youngComplexPair lam u v).symm
  let x := -youngAmbientRotation lam (evenCoordinate hn p) t u -
    youngAmbientRotation lam (oddCoordinate hn p) t v
  let y := -youngAmbientRotation lam (evenCoordinate hn p) t v +
    youngAmbientRotation lam (oddCoordinate hn p) t u
  have hcomm := congrArg (fun D => D f)
    (ambientShortPositiveRoot_negative_commutator hn p t ht)
  simp only [Derivation.commutator_apply] at hcomm
  rw [hroot, map_zero, sub_zero, hcartan] at hcomm
  rw [hfPair, ambientShortNegativeRoot_youngComplexPair,
    ambientShortPositiveRoot_youngComplexPair] at hcomm
  change
    youngComplexPair lam
      (youngAmbientRotation lam (evenCoordinate hn p) t x -
        youngAmbientRotation lam (oddCoordinate hn p) t y)
      (youngAmbientRotation lam (evenCoordinate hn p) t y +
        youngAmbientRotation lam (oddCoordinate hn p) t x) =
      ((2 : ℂ) * (mu : ℂ)) • youngComplexPair lam u v at hcomm
  have hreal := congrArg polynomialRealPart hcomm
  have himag := congrArg polynomialImaginaryPart hcomm
  rw [polynomialRealPart_youngComplexPair,
    polynomialRealPart_complex_smul,
    polynomialRealPart_youngComplexPair,
    polynomialImaginaryPart_youngComplexPair] at hreal
  rw [polynomialImaginaryPart_youngComplexPair,
    polynomialImaginaryPart_complex_smul,
    polynomialImaginaryPart_youngComplexPair,
    polynomialRealPart_youngComplexPair] at himag
  have hrealVec :
      youngAmbientRotation lam (evenCoordinate hn p) t x -
        youngAmbientRotation lam (oddCoordinate hn p) t y =
        (2 * (mu : ℝ)) • u := by
    apply Subtype.ext
    simpa [u, Complex.mul_re] using hreal
  have himagVec :
      youngAmbientRotation lam (evenCoordinate hn p) t y +
        youngAmbientRotation lam (oddCoordinate hn p) t x =
        (2 * (mu : ℝ)) • v := by
    apply Subtype.ext
    simpa [v, Complex.mul_im] using himag
  have hadj := shortRootYoungPair_inner_adjoint hn lam p t x y u v
  change
    ⟪youngAmbientRotation lam (evenCoordinate hn p) t x -
        youngAmbientRotation lam (oddCoordinate hn p) t y, u⟫_ℝ +
      ⟪youngAmbientRotation lam (evenCoordinate hn p) t y +
        youngAmbientRotation lam (oddCoordinate hn p) t x, v⟫_ℝ =
      ⟪x, x⟫_ℝ + ⟪y, y⟫_ℝ at hadj
  have hsmulL (a b : HarmonicYoungSpace (n := n) lam) (c : ℝ) :
      ⟪c • a, b⟫_ℝ = c * ⟪a, b⟫_ℝ := by
    simp_rw [young_inner_eq_polynomialInner]
    exact SpherePacking.Fischer.polynomialInner_smul_left
      ((r + 1) * n) c a b
  rw [hrealVec, himagVec, hsmulL, hsmulL] at hadj
  have hnonzero : u ≠ 0 ∨ v ≠ 0 := by
    by_cases hu : u = 0
    · right
      intro hv
      apply hfzero
      rw [hfPair]
      exact (youngComplexPair_eq_zero_iff lam u v).mpr ⟨hu, hv⟩
    · exact Or.inl hu
  have hnormpos : 0 < ⟪u, u⟫_ℝ + ⟪v, v⟫_ℝ := by
    rcases hnonzero with hu | hv
    · exact add_pos_of_pos_of_nonneg (real_inner_self_pos.mpr hu)
        (real_inner_self_nonneg : 0 ≤ ⟪v, v⟫_ℝ)
    · exact add_pos_of_nonneg_of_pos
        (real_inner_self_nonneg : 0 ≤ ⟪u, u⟫_ℝ)
        (real_inner_self_pos.mpr hv)
  have hnormnonneg : 0 ≤ ⟪x, x⟫_ℝ + ⟪y, y⟫_ℝ :=
    add_nonneg
      (real_inner_self_nonneg : 0 ≤ ⟪x, x⟫_ℝ)
      (real_inner_self_nonneg : 0 ≤ ⟪y, y⟫_ℝ)
  have hmureal : (0 : ℝ) ≤ (mu : ℝ) := by
    nlinarith
  exact_mod_cast hmureal

theorem positiveRootHighest_signedWeight_nonnegative
    {r n : ℕ} (hn : 2 * (r + 1) ≤ n)
    (hstrict : 2 * (r + 1) < n)
    (lam : Fin (r + 1) → ℕ)
    {f : MvPolynomial (Fin ((r + 1) * n)) ℂ}
    (hf : f ∈ fullYoungComplexPolynomialSpan (n := n) lam)
    (hfzero : f ≠ 0)
    (mu : Fin (r + 1) → ℤ)
    (hroot : ∀ alpha : OrthogonalPositiveRoot r n,
      orthogonalPositiveRootDerivation hn alpha f = 0)
    (hcartan : ∀ p : Fin (r + 1),
      ambientCartan hn p f = ((2 : ℂ) * (mu p : ℂ)) • f)
    (p : Fin (r + 1)) :
    0 ≤ mu p := by
  let t : Fin n := ⟨2 * (r + 1), hstrict⟩
  have ht : 2 * (r + 1) ≤ t.val := le_rfl
  exact shortRootHighest_signedWeight_nonnegative hn lam hf hfzero p t ht
    (hroot (.short p t ht)) (mu p) (hcartan p)

theorem positiveRootHighest_exists_naturalCartanEigenvalues
    {r n : ℕ} (hn : 2 * (r + 1) ≤ n)
    (hstrict : 2 * (r + 1) < n)
    (lam : Fin (r + 1) → ℕ)
    {f : MvPolynomial (Fin ((r + 1) * n)) ℂ}
    (hf : f ∈ fullYoungComplexPolynomialSpan (n := n) lam)
    (mu : Fin (r + 1) → ℤ)
    (hroot : ∀ alpha : OrthogonalPositiveRoot r n,
      orthogonalPositiveRootDerivation hn alpha f = 0)
    (hcartan : ∀ p : Fin (r + 1),
      ambientCartan hn p f = ((2 : ℂ) * (mu p : ℂ)) • f) :
    ∃ nu : Fin (r + 1) → ℕ,
      ∀ p : Fin (r + 1),
        ambientCartan hn p f = ((2 * nu p : ℕ) : ℂ) • f := by
  by_cases hfzero : f = 0
  · refine ⟨fun _ => 0, ?_⟩
    intro p
    simp [hfzero]
  · have hnonneg (p : Fin (r + 1)) : 0 ≤ mu p :=
      positiveRootHighest_signedWeight_nonnegative hn hstrict lam hf hfzero
        mu hroot hcartan p
    refine ⟨fun p => (mu p).toNat, ?_⟩
    intro p
    rw [hcartan p]
    have hp : ((mu p).toNat : ℤ) = mu p :=
      Int.toNat_of_nonneg (hnonneg p)
    have hcast : ((mu p : ℤ) : ℂ) = (((mu p).toNat : ℕ) : ℂ) := by
      exact_mod_cast hp.symm
    simp [hcast]

end

end HigherYoungAllRankHighestShortRootWeightNonnegative

noncomputable section

set_option autoImplicit false

namespace HigherHarmonicYoung.ArbitraryRankAmbientSignedWeightProjection

open MetricCodes.Spherical.HigherHarmonicYoung.DeterminantVectors
open MetricCodes.Spherical.HigherYoungAmbientRootNilpotence

def ambientSignedVariableWeight {r n : ℕ}
    (h : 2 * (r + 1) ≤ n)
    (v : Fin ((r + 1) * n)) : Fin (r + 1) → ℤ :=
  let t := ((finProdFinEquiv (m := r + 1) (n := n)).symm v).2
  if ht : t.val < 2 * (r + 1) then
    if t.val % 2 = 0 then
      Pi.single (ambientPairIndex h t ht) (1 : ℤ)
    else
      Pi.single (ambientPairIndex h t ht) (-1 : ℤ)
  else 0

@[simp] theorem ambientSignedVariableWeight_even {r n : ℕ}
    (h : 2 * (r + 1) ≤ n) (a p : Fin (r + 1)) :
    ambientSignedVariableWeight h
      (variableIndex a (evenCoordinate h p)) =
      Pi.single p (1 : ℤ) := by
  have hcut : (evenCoordinate h p).val < 2 * (r + 1) := by
    simp [evenCoordinate]
    have hp := p.isLt
    omega
  simp only [ambientSignedVariableWeight, variableIndex,
    Equiv.symm_apply_apply, dif_pos hcut]
  simp [evenCoordinate_val, ambientPairIndex_even]

@[simp] theorem ambientSignedVariableWeight_odd {r n : ℕ}
    (h : 2 * (r + 1) ≤ n) (a p : Fin (r + 1)) :
    ambientSignedVariableWeight h
      (variableIndex a (oddCoordinate h p)) =
      Pi.single p (-1 : ℤ) := by
  have hcut : (oddCoordinate h p).val < 2 * (r + 1) := by
    simp [oddCoordinate]
    have hp := p.isLt
    omega
  simp only [ambientSignedVariableWeight, variableIndex,
    Equiv.symm_apply_apply, dif_pos hcut]
  simp [oddCoordinate_val, ambientPairIndex_odd]

@[simp] theorem ambientSignedVariableWeight_unused {r n : ℕ}
    (h : 2 * (r + 1) ≤ n) (a : Fin (r + 1)) (t : Fin n)
    (ht : 2 * (r + 1) ≤ t.val) :
    ambientSignedVariableWeight h (variableIndex a t) = 0 := by
  simp [ambientSignedVariableWeight, variableIndex, not_lt_of_ge ht]

def ambientSignedWeightComponent {r n : ℕ}
    (h : 2 * (r + 1) ≤ n)
    (mu : Fin (r + 1) → ℤ)
    (f : MvPolynomial (Fin ((r + 1) * n)) ℂ) :
    MvPolynomial (Fin ((r + 1) * n)) ℂ :=
  isotropicCoordinateEquiv h
    (MvPolynomial.weightedHomogeneousComponent
      (ambientSignedVariableWeight h) mu
      ((isotropicCoordinateEquiv h).symm f))

@[simp] theorem coeff_isotropicInverse_ambientSignedWeightComponent
    {r n : ℕ} (h : 2 * (r + 1) ≤ n)
    (mu : Fin (r + 1) → ℤ)
    (f : MvPolynomial (Fin ((r + 1) * n)) ℂ)
    (d : Fin ((r + 1) * n) →₀ ℕ) :
    (((isotropicCoordinateEquiv h).symm
      (ambientSignedWeightComponent h mu f))).coeff d =
      if Finsupp.weight (ambientSignedVariableWeight h) d = mu
      then (((isotropicCoordinateEquiv h).symm f)).coeff d
      else 0 := by
  classical
  simp [ambientSignedWeightComponent,
    MvPolynomial.coeff_weightedHomogeneousComponent]

end HigherHarmonicYoung.ArbitraryRankAmbientSignedWeightProjection

namespace HigherYoungArbitraryRankAmbientSignedWeightGeneratorCartan

open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherHarmonicYoung.DeterminantVectors
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRankAmbientSignedWeightProjection
open MetricCodes.Spherical.HigherYoungAmbientRootNilpotence
open MetricCodes.Spherical.HigherYoungAmbientCartanIsotropicEigenvalues

theorem ambientCartan_isotropicCoordinateGenerator
    {r n : ℕ} (h : 2 * (r + 1) ≤ n)
    (p : Fin (r + 1)) (v : Fin ((r + 1) * n)) :
    ambientCartan h p (isotropicCoordinateGenerator h v) =
      ((2 : ℂ) * ((ambientSignedVariableWeight h v p : ℤ) : ℂ)) •
        isotropicCoordinateGenerator h v := by
  classical
  obtain ⟨⟨a, t⟩, rfl⟩ :=
    (finProdFinEquiv (m := r + 1) (n := n)).surjective v
  change
    ambientCartan h p (isotropicCoordinateGenerator h (variableIndex a t)) =
      ((2 : ℂ) *
        ((ambientSignedVariableWeight h (variableIndex a t) p : ℤ) : ℂ)) •
        isotropicCoordinateGenerator h (variableIndex a t)
  by_cases ht : t.val < 2 * (r + 1)
  · by_cases he : t.val % 2 = 0
    · have hgen :
          isotropicCoordinateGenerator h (variableIndex a t) =
            isotropicVariable h a (ambientPairIndex h t ht) := by
        simp [isotropicCoordinateGenerator, variableIndex, ht, he]
      have hweight :
          ambientSignedVariableWeight h (variableIndex a t) =
            Pi.single (ambientPairIndex h t ht) (1 : ℤ) := by
        simp [ambientSignedVariableWeight, variableIndex, ht, he]
      rw [hgen, hweight, ambientCartan_isotropicVariable]
      by_cases hpq : p = ambientPairIndex h t ht
      · subst p
        simp [Pi.single_apply]
      · simp [hpq, Pi.single_apply]
    · have hgen :
          isotropicCoordinateGenerator h (variableIndex a t) =
            conjugateIsotropicVariable h a (ambientPairIndex h t ht) := by
        simp [isotropicCoordinateGenerator, variableIndex, ht, he]
      have hweight :
          ambientSignedVariableWeight h (variableIndex a t) =
            Pi.single (ambientPairIndex h t ht) (-1 : ℤ) := by
        simp [ambientSignedVariableWeight, variableIndex, ht, he]
      rw [hgen, hweight, ambientCartan_conjugateIsotropicVariable]
      by_cases hpq : p = ambientPairIndex h t ht
      · subst p
        simp [Pi.single_apply]
      · simp [hpq, Pi.single_apply]
  · have htu : 2 * (r + 1) ≤ t.val := Nat.le_of_not_gt ht
    rw [isotropicCoordinateGenerator_unused h a t htu,
      ambientSignedVariableWeight_unused h a t htu,
      ambientCartan_X_unused h p a t htu]
    simp

end HigherYoungArbitraryRankAmbientSignedWeightGeneratorCartan

end

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1400000

open scoped BigOperators

namespace HigherYoungArbitraryRankSignedDiagonalDerivation

open MetricCodes.Spherical.HigherYoungMaximalCartanNullSubstitutionRange

def signedDiagonalDerivation {ι : Type*} {m : ℕ}
    (w : ι → Fin m → ℤ) (p : Fin m) :
    Derivation ℂ (MvPolynomial ι ℂ) (MvPolynomial ι ℂ) :=
  MvPolynomial.mkDerivation ℂ
    (fun i => ((2 : ℂ) * ((w i p : ℤ) : ℂ)) • MvPolynomial.X i)

@[simp] theorem signedDiagonalDerivation_X {ι : Type*} {m : ℕ}
    (w : ι → Fin m → ℤ) (p : Fin m) (i : ι) :
    signedDiagonalDerivation w p (MvPolynomial.X i) =
      ((2 : ℂ) * ((w i p : ℤ) : ℂ)) • MvPolynomial.X i := by
  simp [signedDiagonalDerivation]

theorem signedDiagonalDerivation_eq_sum
    {ι : Type*} [Fintype ι] {m : ℕ}
    (w : ι → Fin m → ℤ) (p : Fin m) :
    signedDiagonalDerivation w p =
      ∑ i : ι, ((2 : ℂ) * ((w i p : ℤ) : ℂ)) •
        ((MvPolynomial.X i : MvPolynomial ι ℂ) •
          (MvPolynomial.pderiv i :
            Derivation ℂ (MvPolynomial ι ℂ) (MvPolynomial ι ℂ))) := by
  classical
  apply MvPolynomial.derivation_ext
  intro j
  rw [signedDiagonalDerivation_X]
  change _ = (Derivation.coeFnAddMonoidHom
    (∑ i : ι, ((2 : ℂ) * ((w i p : ℤ) : ℂ)) •
      ((MvPolynomial.X i : MvPolynomial ι ℂ) •
        (MvPolynomial.pderiv i :
          Derivation ℂ (MvPolynomial ι ℂ) (MvPolynomial ι ℂ)))))
      (MvPolynomial.X j)
  rw [map_sum, Finset.sum_apply]
  simp [Derivation.smul_apply, MvPolynomial.pderiv_X,
    Pi.single_apply, smul_eq_mul]

theorem signedDiagonalDerivation_apply
    {ι : Type*} [Fintype ι] {m : ℕ}
    (w : ι → Fin m → ℤ) (p : Fin m)
    (q : MvPolynomial ι ℂ) :
    signedDiagonalDerivation w p q =
      ∑ i : ι, ((2 : ℂ) * ((w i p : ℤ) : ℂ)) •
        (MvPolynomial.X i * MvPolynomial.pderiv i q) := by
  rw [signedDiagonalDerivation_eq_sum]
  change (Derivation.coeFnAddMonoidHom
    (∑ i : ι, ((2 : ℂ) * ((w i p : ℤ) : ℂ)) •
      ((MvPolynomial.X i : MvPolynomial ι ℂ) •
        (MvPolynomial.pderiv i :
          Derivation ℂ (MvPolynomial ι ℂ) (MvPolynomial ι ℂ))))) q = _
  rw [map_sum, Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  simp [Derivation.smul_apply, smul_eq_mul]

theorem signedWeight_apply
    {ι : Type*} [Fintype ι] {m : ℕ}
    (w : ι → Fin m → ℤ) (d : ι →₀ ℕ) (p : Fin m) :
    Finsupp.weight w d p =
      ∑ i : ι, (d i : ℤ) * w i p := by
  classical
  rw [Finsupp.weight_apply,
    Finsupp.sum_fintype d (fun i a => a • w i)
      (by intro i; simp)]
  simp [nsmul_eq_mul]

theorem coeff_signedDiagonalDerivation
    {ι : Type*} [Fintype ι] {m : ℕ}
    (w : ι → Fin m → ℤ) (p : Fin m)
    (q : MvPolynomial ι ℂ) (d : ι →₀ ℕ) :
    (signedDiagonalDerivation w p q).coeff d =
      ((2 : ℂ) * ((Finsupp.weight w d p : ℤ) : ℂ)) * q.coeff d := by
  rw [signedDiagonalDerivation_apply]
  simp_rw [MvPolynomial.coeff_sum, MvPolynomial.coeff_smul,
    coeff_X_mul_pderiv, smul_eq_mul]
  rw [signedWeight_apply]
  push_cast
  rw [Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem signedDiagonal_weightedHomogeneousComponent
    {ι : Type*} [Fintype ι] {m : ℕ}
    (w : ι → Fin m → ℤ) (p : Fin m) (mu : Fin m → ℤ)
    (q : MvPolynomial ι ℂ) :
    signedDiagonalDerivation w p
        (MvPolynomial.weightedHomogeneousComponent w mu q) =
      ((2 : ℂ) * ((mu p : ℤ) : ℂ)) •
        MvPolynomial.weightedHomogeneousComponent w mu q := by
  classical
  ext d
  rw [coeff_signedDiagonalDerivation, MvPolynomial.coeff_smul,
    MvPolynomial.coeff_weightedHomogeneousComponent]
  by_cases hd : Finsupp.weight w d = mu
  · have hdp : Finsupp.weight w d p = mu p := congrFun hd p
    simp [hd, hdp, smul_eq_mul]
  · simp [hd]

end HigherYoungArbitraryRankSignedDiagonalDerivation

end

noncomputable section

set_option autoImplicit false

namespace HigherYoungAllRankActualSignedWeightCartanEigen

open MetricCodes.Spherical.HigherHarmonicYoung.DeterminantVectors
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRankAmbientSignedWeightProjection
open MetricCodes.Spherical.HigherYoungAmbientRootNilpotence
open MetricCodes.Spherical.HigherYoungArbitraryRankOrthogonalRootHighestKernel
open MetricCodes.Spherical.HigherYoungArbitraryRankAmbientSignedWeightGeneratorCartan
open MetricCodes.Spherical.HigherYoungArbitraryRankSignedDiagonalDerivation

theorem conjugatedAmbientCartan_eq_signedDiagonal
    {r n : ℕ} (h : 2 * (r + 1) ≤ n) (p : Fin (r + 1)) :
    conjugatedPolynomialDerivation (isotropicCoordinateEquiv h)
        (ambientCartan h p) =
      signedDiagonalDerivation (ambientSignedVariableWeight h) p := by
  apply MvPolynomial.derivation_ext
  intro v
  rw [conjugatedPolynomialDerivation_X, isotropicCoordinateEquiv_X,
    ambientCartan_isotropicCoordinateGenerator, map_smul,
    ← isotropicCoordinateEquiv_X, AlgEquiv.symm_apply_apply,
    signedDiagonalDerivation_X]

theorem ambientCartan_ambientSignedWeightComponent
    {r n : ℕ} (h : 2 * (r + 1) ≤ n)
    (mu : Fin (r + 1) → ℤ)
    (f : MvPolynomial (Fin ((r + 1) * n)) ℂ)
    (p : Fin (r + 1)) :
    ambientCartan h p (ambientSignedWeightComponent h mu f) =
      ((2 : ℂ) * (mu p : ℂ)) • ambientSignedWeightComponent h mu f := by
  unfold ambientSignedWeightComponent
  rw [← conjugatedPolynomialDerivation_intertwine,
    conjugatedAmbientCartan_eq_signedDiagonal,
    signedDiagonal_weightedHomogeneousComponent, map_smul]

end HigherYoungAllRankActualSignedWeightCartanEigen

end

noncomputable section

set_option autoImplicit false

open scoped BigOperators

namespace HigherHarmonicYoung.ArbitraryRankAmbientSignedWeightYoungPreservation

open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherHarmonicYoung.DeterminantVectors
open MetricCodes.Spherical.HigherHarmonicYoung.MixedSignature
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRankAmbientSignedWeightProjection
open MetricCodes.Spherical.HigherYoungAmbientRootNilpotence
open MetricCodes.Spherical.HigherYoungMixedGapLieGram
open MetricCodes.Spherical.HigherYoungTwoRowLieIrreducibility
open MetricCodes.Spherical.HigherYoungAmbientRootRotationDecomposition

theorem youngComplexPolynomialSpan_top_eq_full
    {r n : ℕ} (lam : Fin (r + 1) → ℕ) :
    youngComplexPolynomialSpan lam
        (⊤ : Submodule ℝ (HarmonicYoungSpace (n := n) lam)) =
      fullYoungComplexPolynomialSpan lam := by
  simp [youngComplexPolynomialSpan, fullYoungComplexPolynomialSpan,
    youngRealPolynomialImage, Submodule.map_top, Submodule.range_subtype]

theorem ambientCartan_mem_fullYoungComplexPolynomialSpan
    {r n : ℕ} (h : 2 * (r + 1) ≤ n)
    (lam : Fin (r + 1) → ℕ) (p : Fin (r + 1))
    (f : MvPolynomial (Fin ((r + 1) * n)) ℂ)
    (hf : f ∈ fullYoungComplexPolynomialSpan lam) :
    ambientCartan h p f ∈ fullYoungComplexPolynomialSpan lam := by
  rw [← youngComplexPolynomialSpan_top_eq_full] at hf ⊢
  exact ambientCartan_youngComplexPolynomialSpan_mem h lam ⊤
    (fun _ _ _ => Submodule.mem_top) p f hf

def ambientSignedWeightSupport {r n : ℕ}
    (h : 2 * (r + 1) ≤ n)
    (f : MvPolynomial (Fin ((r + 1) * n)) ℂ) :
    Finset (Fin (r + 1) → ℤ) :=
  (((isotropicCoordinateEquiv h).symm f).support).image
    (Finsupp.weight (ambientSignedVariableWeight h))

theorem ambientSignedWeightComponent_eq_zero_of_not_mem_support
    {r n : ℕ} (h : 2 * (r + 1) ≤ n)
    (mu : Fin (r + 1) → ℤ)
    (f : MvPolynomial (Fin ((r + 1) * n)) ℂ)
    (hmu : mu ∉ ambientSignedWeightSupport h f) :
    ambientSignedWeightComponent h mu f = 0 := by
  classical
  rw [ambientSignedWeightComponent,
    MvPolynomial.weightedHomogeneousComponent_eq_zero_of_notMem]
  · exact map_zero _
  · simpa [ambientSignedWeightSupport] using hmu

theorem sum_ambientSignedWeightComponent
    {r n : ℕ} (h : 2 * (r + 1) ≤ n)
    (f : MvPolynomial (Fin ((r + 1) * n)) ℂ) :
    ∑ mu ∈ ambientSignedWeightSupport h f,
      ambientSignedWeightComponent h mu f = f := by
  classical
  apply (isotropicCoordinateEquiv h).symm.injective
  apply MvPolynomial.ext
  intro d
  simp only [map_sum, MvPolynomial.coeff_sum,
    coeff_isotropicInverse_ambientSignedWeightComponent]
  by_cases hd : (((isotropicCoordinateEquiv h).symm f)).coeff d = 0
  · simp [hd]
  · have hweight : Finsupp.weight (ambientSignedVariableWeight h) d ∈
        ambientSignedWeightSupport h f := by
      exact Finset.mem_image.mpr
        ⟨d, MvPolynomial.mem_support_iff.mpr hd, rfl⟩
    simpa [hweight] using
      (Finset.sum_ite_eq' (ambientSignedWeightSupport h f)
        (Finsupp.weight (ambientSignedVariableWeight h) d)
        (fun _ => (((isotropicCoordinateEquiv h).symm f)).coeff d))

end HigherHarmonicYoung.ArbitraryRankAmbientSignedWeightYoungPreservation

namespace HigherYoungFiniteJointWeightProjectorInvariant

theorem jointEigenComponent_mem_of_invariant_sum
    {K V α ι : Type*} [Field K]
    [AddCommGroup V] [Module K V]
    (T : ι → V →ₗ[K] V)
    (W : Submodule K V)
    (hW : ∀ (i : ι) (x : V), x ∈ W → T i x ∈ W)
    (S : Finset α) (v : α → V) (eigen : α → ι → K)
    (heigen : ∀ a ∈ S, ∀ i : ι, T i (v a) = eigen a i • v a)
    (hseparated : ∀ a ∈ S, ∀ b ∈ S, a ≠ b →
      ∃ i : ι, eigen a i ≠ eigen b i)
    (hsum : (∑ a ∈ S, v a) ∈ W)
    (a : α) (ha : a ∈ S) :
    v a ∈ W := by
  classical
  have hmain : ∀ (k : ℕ) (U : Finset α) (u : α → V),
      U.card = k →
      (∀ c ∈ U, ∀ i : ι, T i (u c) = eigen c i • u c) →
      (∀ c ∈ U, ∀ d ∈ U, c ≠ d →
        ∃ i : ι, eigen c i ≠ eigen d i) →
      (∑ c ∈ U, u c) ∈ W →
      ∀ c ∈ U, u c ∈ W := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro U u hcard hueigen huseparated husum c hc
      by_cases hempty : U.erase c = ∅
      · have hsingleton : U = {c} := by
          rcases (Finset.erase_eq_empty_iff U c).mp hempty with hz | hz
          · simp [hz] at hc
          · exact hz
        simpa [hsingleton] using husum
      · obtain ⟨d, hdErase⟩ := Finset.nonempty_iff_ne_empty.mpr hempty
        have hdc : d ≠ c := (Finset.mem_erase.mp hdErase).1
        have hd : d ∈ U := (Finset.mem_erase.mp hdErase).2
        obtain ⟨i, hi⟩ := huseparated c hc d hd (Ne.symm hdc)
        let u' : α → V :=
          fun b => (eigen b i - eigen d i) • u b
        have hfiltered :
            T i (∑ b ∈ U, u b) -
              eigen d i • (∑ b ∈ U, u b) ∈ W :=
          W.sub_mem (hW i _ husum) (W.smul_mem _ husum)
        have hrewrite :
            T i (∑ b ∈ U, u b) -
                eigen d i • (∑ b ∈ U, u b) =
              ∑ b ∈ U.erase d, u' b := by
          rw [map_sum, Finset.smul_sum, ← Finset.sum_sub_distrib]
          calc
            (∑ b ∈ U, (T i (u b) - eigen d i • u b)) =
                ∑ b ∈ U, u' b := by
                  apply Finset.sum_congr rfl
                  intro b hb
                  rw [hueigen b hb i]
                  exact (sub_smul (eigen b i) (eigen d i) (u b)).symm
            _ = ∑ b ∈ U.erase d, u' b := by
                  rw [← Finset.sum_erase_add U u' hd]
                  simp [u']
        have hsum' : (∑ b ∈ U.erase d, u' b) ∈ W :=
          hrewrite ▸ hfiltered
        have heigen' : ∀ b ∈ U.erase d, ∀ j : ι,
            T j (u' b) = eigen b j • u' b := by
          intro b hb j
          dsimp [u']
          rw [map_smul, hueigen b (Finset.mem_of_mem_erase hb) j]
          simp [smul_smul, mul_comm]
        have hseparated' : ∀ b ∈ U.erase d, ∀ e ∈ U.erase d,
            b ≠ e → ∃ j : ι, eigen b j ≠ eigen e j := by
          intro b hb e he hbe
          exact huseparated b (Finset.mem_of_mem_erase hb)
            e (Finset.mem_of_mem_erase he) hbe
        have hcard' : (U.erase d).card < k := by
          rw [← hcard]
          exact Finset.card_erase_lt_of_mem hd
        have hc' : c ∈ U.erase d :=
          Finset.mem_erase.mpr ⟨Ne.symm hdc, hc⟩
        have hcomponent : u' c ∈ W :=
          ih _ hcard' (U.erase d) u' rfl heigen' hseparated'
            hsum' c hc'
        have hscalar : eigen c i - eigen d i ≠ 0 :=
          sub_ne_zero.mpr hi
        have hrescaled := W.smul_mem (eigen c i - eigen d i)⁻¹ hcomponent
        simpa [u', smul_smul, hscalar] using hrescaled
  exact hmain S.card S v rfl heigen hseparated hsum a ha

end HigherYoungFiniteJointWeightProjectorInvariant

namespace HigherYoungAllRankActualSignedWeightYoungPreservation

open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherHarmonicYoung.DeterminantVectors
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRankAmbientSignedWeightProjection
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRankAmbientSignedWeightYoungPreservation
open MetricCodes.Spherical.HigherYoungTwoRowLieIrreducibility
open MetricCodes.Spherical.HigherYoungFiniteJointWeightProjectorInvariant
open MetricCodes.Spherical.HigherYoungAllRankActualSignedWeightCartanEigen

theorem ambientSignedWeightComponent_mem_fullYoungComplexPolynomialSpan
    {r n : ℕ} (h : 2 * (r + 1) ≤ n)
    (lam : Fin (r + 1) → ℕ) (mu : Fin (r + 1) → ℤ)
    (f : MvPolynomial (Fin ((r + 1) * n)) ℂ)
    (hf : f ∈ fullYoungComplexPolynomialSpan lam) :
    ambientSignedWeightComponent h mu f ∈
      fullYoungComplexPolynomialSpan lam := by
  classical
  by_cases hmu : mu ∈ ambientSignedWeightSupport h f
  · apply jointEigenComponent_mem_of_invariant_sum
      (fun p : Fin (r + 1) => (ambientCartan h p).toLinearMap)
      (fullYoungComplexPolynomialSpan lam)
      (fun p g hg => ambientCartan_mem_fullYoungComplexPolynomialSpan
        h lam p g hg)
      (ambientSignedWeightSupport h f)
      (fun nu => ambientSignedWeightComponent h nu f)
      (fun nu p => (2 : ℂ) * ((nu p : ℤ) : ℂ))
      (fun nu _ p => ambientCartan_ambientSignedWeightComponent h nu f p)
      (by
        intro a _ b _ hab
        have hdiff : ∃ p : Fin (r + 1), a p ≠ b p := by
          by_contra hnone
          push Not at hnone
          exact hab (funext hnone)
        obtain ⟨p, hp⟩ := hdiff
        refine ⟨p, ?_⟩
        intro heq
        apply hp
        have hcast : (a p : ℂ) = (b p : ℂ) := by
          exact mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0) heq
        exact_mod_cast hcast)
      (by rw [sum_ambientSignedWeightComponent h f]; exact hf)
      mu hmu
  · rw [ambientSignedWeightComponent_eq_zero_of_not_mem_support h mu f hmu]
    exact (fullYoungComplexPolynomialSpan lam).zero_mem

end HigherYoungAllRankActualSignedWeightYoungPreservation

end

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 2400000

open scoped BigOperators

namespace HigherYoungArbitraryRankAmbientSignedWeightRootShift

open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherHarmonicYoung.DeterminantVectors
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRankAmbientSignedWeightProjection
open MetricCodes.Spherical.HigherYoungAmbientRootNilpotence
open MetricCodes.Spherical.HigherYoungArbitraryRankOrthogonalRootHighestKernel

theorem derivation_isWeightedHomogeneous_of_variable_shift
    {σ M : Type*} [AddCommGroup M]
    (w : σ → M) (delta : M)
    (D : Derivation ℂ (MvPolynomial σ ℂ) (MvPolynomial σ ℂ))
    (hD : ∀ i : σ,
      (D (MvPolynomial.X i)).IsWeightedHomogeneous w (w i + delta))
    {mu : M} {p : MvPolynomial σ ℂ}
    (hp : p.IsWeightedHomogeneous w mu) :
    (D p).IsWeightedHomogeneous w (mu + delta) := by
  classical
  have hrepr : D = MvPolynomial.mkDerivation ℂ
      (fun i : σ => D (MvPolynomial.X i)) := by
    apply MvPolynomial.derivation_ext
    intro i
    simp
  change D p ∈ MvPolynomial.weightedHomogeneousSubmodule ℂ w (mu + delta)
  rw [p.as_sum, map_sum]
  apply (MvPolynomial.weightedHomogeneousSubmodule ℂ w (mu + delta)).sum_mem
  intro d hd
  rw [hrepr, MvPolynomial.mkDerivation_monomial]
  apply (MvPolynomial.weightedHomogeneousSubmodule ℂ w (mu + delta)).smul_mem
  apply (MvPolynomial.weightedHomogeneousSubmodule ℂ w (mu + delta)).sum_mem
  intro i hi
  have hi0 : d i ≠ 0 := Finsupp.mem_support_iff.mp hi
  have hdweight : Finsupp.weight w d = mu :=
    hp (MvPolynomial.mem_support_iff.mp hd)
  have hshift :
      Finsupp.weight w (d - Finsupp.single i 1) + (w i + delta) =
        mu + delta := by
    rw [← add_assoc, Finsupp.weight_sub_single_add hi0, hdweight]
  have hmono := MvPolynomial.isWeightedHomogeneous_monomial w
    (d - Finsupp.single i 1) (d i : ℂ) rfl
  have hproduct := hmono.mul (hD i)
  rw [hshift] at hproduct
  simpa [smul_eq_mul] using hproduct

theorem derivation_weightedHomogeneousComponent_shift
    {σ M : Type*} [AddCommGroup M]
    (w : σ → M) (delta : M)
    (D : Derivation ℂ (MvPolynomial σ ℂ) (MvPolynomial σ ℂ))
    (hD : ∀ i : σ,
      (D (MvPolynomial.X i)).IsWeightedHomogeneous w (w i + delta))
    (mu : M) (p : MvPolynomial σ ℂ) :
    D (MvPolynomial.weightedHomogeneousComponent w mu p) =
      MvPolynomial.weightedHomogeneousComponent w (mu + delta) (D p) := by
  classical
  rw [p.as_sum, map_sum, map_sum, map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro d hd
  have hmono := MvPolynomial.isWeightedHomogeneous_monomial w
    d (p.coeff d) rfl
  have hDmono := derivation_isWeightedHomogeneous_of_variable_shift
    w delta D hD hmono
  rw [MvPolynomial.weightedHomogeneousComponent_of_mem hmono,
    MvPolynomial.weightedHomogeneousComponent_of_mem hDmono]
  by_cases heq : mu = Finsupp.weight w d
  · simp [heq]
  · have hshift : mu + delta ≠ Finsupp.weight w d + delta := by
      intro h
      exact heq (add_right_cancel h)
    simp [heq, hshift]

def orthogonalPositiveRootSignedCharge
    {r n : ℕ} (alpha : OrthogonalPositiveRoot r n) : Fin (r + 1) → ℤ :=
  match alpha with
  | .difference p q _ => Pi.single p 1 - Pi.single q 1
  | .sum p q _ => Pi.single p 1 + Pi.single q 1
  | .short p _ _ => Pi.single p 1

theorem smul_X_isWeightedHomogeneous
    {σ M : Type*} [AddCommGroup M]
    (w : σ → M) (i : σ) (c : ℂ) :
    (c • MvPolynomial.X i : MvPolynomial σ ℂ).IsWeightedHomogeneous
      w (w i) :=
  (MvPolynomial.weightedHomogeneousSubmodule ℂ w (w i)).smul_mem c
    (MvPolynomial.isWeightedHomogeneous_X ℂ w i)

theorem isotropicOrthogonalPositiveRoot_X_even_isWeightedHomogeneous
    {r n : ℕ} (h : 2 * (r + 1) ≤ n)
    (alpha : OrthogonalPositiveRoot r n)
    (a j : Fin (r + 1)) :
    (isotropicOrthogonalPositiveRootDerivation h alpha
      (MvPolynomial.X (variableIndex a (evenCoordinate h j)))).IsWeightedHomogeneous
      (ambientSignedVariableWeight h)
        (ambientSignedVariableWeight h
          (variableIndex a (evenCoordinate h j)) +
            orthogonalPositiveRootSignedCharge alpha) := by
  cases alpha with
  | difference p q hpq =>
      rw [conjugatedDifferenceRoot_X_even h p q hpq a j]
      split_ifs with hq
      · subst j
        have hx := smul_X_isWeightedHomogeneous
          (ambientSignedVariableWeight h)
          (variableIndex a (evenCoordinate h p)) (2 : ℂ)
        have hweight :
            ambientSignedVariableWeight h
                (variableIndex a (evenCoordinate h q)) +
              orthogonalPositiveRootSignedCharge
                (.difference p q hpq : OrthogonalPositiveRoot r n) =
              ambientSignedVariableWeight h
                (variableIndex a (evenCoordinate h p)) := by
          simp only [ambientSignedVariableWeight_even,
            orthogonalPositiveRootSignedCharge]
          abel
        rw [hweight]
        exact hx
      · exact MvPolynomial.isWeightedHomogeneous_zero ℂ _ _
  | sum p q hpq =>
      rw [conjugatedSumRoot_X_even h p q hpq a j]
      exact MvPolynomial.isWeightedHomogeneous_zero ℂ _ _
  | short p t ht =>
      rw [conjugatedShortRoot_X_even h p t ht a j]
      exact MvPolynomial.isWeightedHomogeneous_zero ℂ _ _

theorem isotropicOrthogonalPositiveRoot_X_odd_isWeightedHomogeneous
    {r n : ℕ} (h : 2 * (r + 1) ≤ n)
    (alpha : OrthogonalPositiveRoot r n)
    (a j : Fin (r + 1)) :
    (isotropicOrthogonalPositiveRootDerivation h alpha
      (MvPolynomial.X (variableIndex a (oddCoordinate h j)))).IsWeightedHomogeneous
      (ambientSignedVariableWeight h)
        (ambientSignedVariableWeight h
          (variableIndex a (oddCoordinate h j)) +
            orthogonalPositiveRootSignedCharge alpha) := by
  cases alpha with
  | difference p q hpq =>
      rw [conjugatedDifferenceRoot_X_odd h p q hpq a j]
      split_ifs with hp
      · subst j
        have hx := smul_X_isWeightedHomogeneous
          (ambientSignedVariableWeight h)
          (variableIndex a (oddCoordinate h q)) (-2 : ℂ)
        have hweight :
            ambientSignedVariableWeight h
                (variableIndex a (oddCoordinate h p)) +
              orthogonalPositiveRootSignedCharge
                (.difference p q hpq : OrthogonalPositiveRoot r n) =
              ambientSignedVariableWeight h
                (variableIndex a (oddCoordinate h q)) := by
          simp only [ambientSignedVariableWeight_odd,
            orthogonalPositiveRootSignedCharge, Pi.single_neg]
          abel
        rw [hweight]
        exact hx
      · exact MvPolynomial.isWeightedHomogeneous_zero ℂ _ _
  | sum p q hpq =>
      rw [conjugatedSumRoot_X_odd h p q hpq a j]
      by_cases hq : q = j
      · subst j
        have hp : p ≠ q := ne_of_lt hpq
        simp only [↓reduceIte, hp, ite_false, sub_zero]
        have hx := smul_X_isWeightedHomogeneous
          (ambientSignedVariableWeight h)
          (variableIndex a (evenCoordinate h p)) (2 : ℂ)
        have hweight :
            ambientSignedVariableWeight h
                (variableIndex a (oddCoordinate h q)) +
              orthogonalPositiveRootSignedCharge
                (.sum p q hpq : OrthogonalPositiveRoot r n) =
              ambientSignedVariableWeight h
                (variableIndex a (evenCoordinate h p)) := by
          simp only [ambientSignedVariableWeight_even,
            ambientSignedVariableWeight_odd,
            orthogonalPositiveRootSignedCharge, Pi.single_neg]
          abel
        rw [hweight]
        exact hx
      · by_cases hp : p = j
        · subst j
          simp only [hq, ite_false, ↓reduceIte, zero_sub]
          have hx := smul_X_isWeightedHomogeneous
            (ambientSignedVariableWeight h)
            (variableIndex a (evenCoordinate h q)) (-2 : ℂ)
          have hneg :
              -((2 : ℂ) •
                (MvPolynomial.X (variableIndex a (evenCoordinate h q)) :
                  MvPolynomial (Fin ((r + 1) * n)) ℂ)) =
              (-2 : ℂ) •
                (MvPolynomial.X (variableIndex a (evenCoordinate h q)) :
                  MvPolynomial (Fin ((r + 1) * n)) ℂ) := by
            module
          have hweight :
              ambientSignedVariableWeight h
                  (variableIndex a (oddCoordinate h p)) +
                orthogonalPositiveRootSignedCharge
                  (.sum p q hpq : OrthogonalPositiveRoot r n) =
                ambientSignedVariableWeight h
                  (variableIndex a (evenCoordinate h q)) := by
            simp only [ambientSignedVariableWeight_even,
              ambientSignedVariableWeight_odd,
              orthogonalPositiveRootSignedCharge, Pi.single_neg]
            abel
          rw [hneg, hweight]
          exact hx
        · simp only [hq, hp, ite_false, sub_zero]
          exact MvPolynomial.isWeightedHomogeneous_zero ℂ _ _
  | short p t ht =>
      rw [conjugatedShortRoot_X_odd h p t ht a j]
      split_ifs with hp
      · subst j
        have hx := smul_X_isWeightedHomogeneous
          (ambientSignedVariableWeight h) (variableIndex a t) (-2 : ℂ)
        have hweight :
            ambientSignedVariableWeight h
                (variableIndex a (oddCoordinate h p)) +
              orthogonalPositiveRootSignedCharge
                (.short p t ht : OrthogonalPositiveRoot r n) =
              ambientSignedVariableWeight h (variableIndex a t) := by
          simp only [ambientSignedVariableWeight_odd,
            ambientSignedVariableWeight_unused h a t ht,
            orthogonalPositiveRootSignedCharge, Pi.single_neg]
          abel
        rw [hweight]
        exact hx
      · exact MvPolynomial.isWeightedHomogeneous_zero ℂ _ _

theorem isotropicOrthogonalPositiveRoot_X_unused_isWeightedHomogeneous
    {r n : ℕ} (h : 2 * (r + 1) ≤ n)
    (alpha : OrthogonalPositiveRoot r n)
    (a : Fin (r + 1)) (t : Fin n)
    (ht : 2 * (r + 1) ≤ t.val) :
    (isotropicOrthogonalPositiveRootDerivation h alpha
      (MvPolynomial.X (variableIndex a t))).IsWeightedHomogeneous
      (ambientSignedVariableWeight h)
        (ambientSignedVariableWeight h (variableIndex a t) +
          orthogonalPositiveRootSignedCharge alpha) := by
  cases alpha with
  | difference p q hpq =>
      rw [conjugatedDifferenceRoot_X_unused h p q hpq a t ht]
      exact MvPolynomial.isWeightedHomogeneous_zero ℂ _ _
  | sum p q hpq =>
      rw [conjugatedSumRoot_X_unused h p q hpq a t ht]
      exact MvPolynomial.isWeightedHomogeneous_zero ℂ _ _
  | short p u hu =>
      rw [conjugatedShortRoot_X_unused h p u t hu ht a]
      split_ifs with hut
      · have hx := MvPolynomial.isWeightedHomogeneous_X ℂ
          (ambientSignedVariableWeight h)
          (variableIndex a (evenCoordinate h p))
        convert hx using 1
        simp [ambientSignedVariableWeight_unused h a t ht,
          orthogonalPositiveRootSignedCharge]
      · exact MvPolynomial.isWeightedHomogeneous_zero ℂ _ _

theorem isotropicOrthogonalPositiveRoot_X_isWeightedHomogeneous
    {r n : ℕ} (h : 2 * (r + 1) ≤ n)
    (alpha : OrthogonalPositiveRoot r n)
    (v : Fin ((r + 1) * n)) :
    (isotropicOrthogonalPositiveRootDerivation h alpha (MvPolynomial.X v)).IsWeightedHomogeneous
      (ambientSignedVariableWeight h)
        (ambientSignedVariableWeight h v +
          orthogonalPositiveRootSignedCharge alpha) := by
  obtain ⟨⟨a, t⟩, rfl⟩ :=
    (finProdFinEquiv (m := r + 1) (n := n)).surjective v
  change (isotropicOrthogonalPositiveRootDerivation h alpha
      (MvPolynomial.X (variableIndex a t))).IsWeightedHomogeneous
    (ambientSignedVariableWeight h)
    (ambientSignedVariableWeight h (variableIndex a t) +
      orthogonalPositiveRootSignedCharge alpha)
  by_cases ht : t.val < 2 * (r + 1)
  · let j := ambientPairIndex h t ht
    by_cases he : t.val % 2 = 0
    · have hpair : evenCoordinate h j = t := by
        apply Fin.ext
        change 2 * (t.val / 2) = t.val
        omega
      have hweight := isotropicOrthogonalPositiveRoot_X_even_isWeightedHomogeneous
        h alpha a j
      rw [hpair] at hweight
      exact hweight
    · have hpair : oddCoordinate h j = t := by
        apply Fin.ext
        change 2 * (t.val / 2) + 1 = t.val
        have hrem : t.val % 2 = 1 := by omega
        omega
      have hweight := isotropicOrthogonalPositiveRoot_X_odd_isWeightedHomogeneous
        h alpha a j
      rw [hpair] at hweight
      exact hweight
  · exact isotropicOrthogonalPositiveRoot_X_unused_isWeightedHomogeneous
      h alpha a t (Nat.le_of_not_gt ht)

end HigherYoungArbitraryRankAmbientSignedWeightRootShift

end

noncomputable section

set_option autoImplicit false

open scoped BigOperators

namespace HigherYoungArbitraryRankActualSignedWeightRootPreservation

open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherHarmonicYoung.DeterminantVectors
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRankAmbientSignedWeightProjection
open MetricCodes.Spherical.HigherYoungAmbientRootNilpotence
open MetricCodes.Spherical.HigherYoungArbitraryRankOrthogonalRootHighestKernel
open MetricCodes.Spherical.HigherYoungArbitraryRankAmbientSignedWeightRootShift

theorem orthogonalPositiveRoot_ambientSignedWeightComponent_shift
    {r n : ℕ} (h : 2 * (r + 1) ≤ n)
    (alpha : OrthogonalPositiveRoot r n)
    (mu : Fin (r + 1) → ℤ)
    (f : MvPolynomial (Fin ((r + 1) * n)) ℂ) :
    orthogonalPositiveRootDerivation h alpha
        (ambientSignedWeightComponent h mu f) =
      ambientSignedWeightComponent h
        (mu + orthogonalPositiveRootSignedCharge alpha)
        (orthogonalPositiveRootDerivation h alpha f) := by
  let e := isotropicCoordinateEquiv h
  let D := isotropicOrthogonalPositiveRootDerivation h alpha
  let p := e.symm f
  have hintertwine (q : MvPolynomial (Fin ((r + 1) * n)) ℂ) :
      e (D q) = orthogonalPositiveRootDerivation h alpha (e q) :=
    isotropicOrthogonalPositiveRootDerivation_intertwine h alpha q
  have hD : ∀ v : Fin ((r + 1) * n),
      (D (MvPolynomial.X v)).IsWeightedHomogeneous
        (ambientSignedVariableWeight h)
        (ambientSignedVariableWeight h v +
          orthogonalPositiveRootSignedCharge alpha) :=
    isotropicOrthogonalPositiveRoot_X_isWeightedHomogeneous h alpha
  have hinverse :
      e.symm (orthogonalPositiveRootDerivation h alpha f) = D p := by
    apply e.injective
    rw [AlgEquiv.apply_symm_apply]
    rw [hintertwine]
    simp [p]
  change
    orthogonalPositiveRootDerivation h alpha
      (e (MvPolynomial.weightedHomogeneousComponent
        (ambientSignedVariableWeight h) mu p)) =
      e (MvPolynomial.weightedHomogeneousComponent
        (ambientSignedVariableWeight h)
        (mu + orthogonalPositiveRootSignedCharge alpha)
        (e.symm (orthogonalPositiveRootDerivation h alpha f)))
  rw [← hintertwine, hinverse]
  congr 1
  exact derivation_weightedHomogeneousComponent_shift
    (ambientSignedVariableWeight h)
    (orthogonalPositiveRootSignedCharge alpha) D hD mu p

theorem ambientSignedWeightComponent_positiveRootHighest
    {r n : ℕ} (h : 2 * (r + 1) ≤ n)
    (mu : Fin (r + 1) → ℤ)
    (f : MvPolynomial (Fin ((r + 1) * n)) ℂ)
    (hroots : ∀ alpha : OrthogonalPositiveRoot r n,
      orthogonalPositiveRootDerivation h alpha f = 0) :
    ∀ alpha : OrthogonalPositiveRoot r n,
      orthogonalPositiveRootDerivation h alpha
        (ambientSignedWeightComponent h mu f) = 0 := by
  intro alpha
  rw [orthogonalPositiveRoot_ambientSignedWeightComponent_shift
    h alpha mu f, hroots alpha]
  simp [ambientSignedWeightComponent]

end HigherYoungArbitraryRankActualSignedWeightRootPreservation

namespace HigherHarmonicYoung.ArbitraryRankAmbientSignedWeightDecomposition

open MetricCodes.Spherical.HigherHarmonicYoung.DeterminantVectors
open MetricCodes.Spherical.HigherYoungAmbientRootNilpotence
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRankAmbientSignedWeightProjection

def ambientSignedWeightSupport {r n : ℕ}
    (h : 2 * (r + 1) ≤ n)
    (f : MvPolynomial (Fin ((r + 1) * n)) ℂ) :
    Finset (Fin (r + 1) → ℤ) :=
  (((isotropicCoordinateEquiv h).symm f).support).image
    (Finsupp.weight (ambientSignedVariableWeight h))

theorem weight_mem_ambientSignedWeightSupport_of_coeff_ne_zero
    {r n : ℕ} (h : 2 * (r + 1) ≤ n)
    (f : MvPolynomial (Fin ((r + 1) * n)) ℂ)
    (d : Fin ((r + 1) * n) →₀ ℕ)
    (hd : (((isotropicCoordinateEquiv h).symm f)).coeff d ≠ 0) :
    Finsupp.weight (ambientSignedVariableWeight h) d ∈
      ambientSignedWeightSupport h f := by
  exact Finset.mem_image_of_mem _ (MvPolynomial.mem_support_iff.mpr hd)

theorem sum_ambientSignedWeightComponent_eq
    {r n : ℕ} (h : 2 * (r + 1) ≤ n)
    (f : MvPolynomial (Fin ((r + 1) * n)) ℂ) :
    (∑ mu ∈ ambientSignedWeightSupport h f,
      ambientSignedWeightComponent h mu f) = f := by
  classical
  apply (isotropicCoordinateEquiv h).symm.injective
  rw [map_sum]
  ext d
  simp_rw [MvPolynomial.coeff_sum,
    coeff_isotropicInverse_ambientSignedWeightComponent]
  by_cases hd : (((isotropicCoordinateEquiv h).symm f)).coeff d = 0
  · simp [hd]
  · have hweight :=
      weight_mem_ambientSignedWeightSupport_of_coeff_ne_zero h f d hd
    simp [hweight]

end HigherHarmonicYoung.ArbitraryRankAmbientSignedWeightDecomposition

end

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 4000000

open scoped BigOperators

namespace HigherYoungAllRankActualHighestAntiHolomorphicVanishing

open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherHarmonicYoung.DeterminantVectors
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRankAmbientSignedWeightProjection
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRankAmbientSignedWeightDecomposition
open MetricCodes.Spherical.HigherYoungArbitraryRankOrthogonalRootHighestKernel
open MetricCodes.Spherical.HigherYoungTwoRowLieIrreducibility
open MetricCodes.Spherical.HigherYoungAllRankActualHighestAntiHolomorphicRecurrence
open MetricCodes.Spherical.HigherYoungAllRankHighestShortRootWeightNonnegative
open MetricCodes.Spherical.HigherYoungAllRankActualSignedWeightCartanEigen
open MetricCodes.Spherical.HigherYoungAllRankActualSignedWeightYoungPreservation
open MetricCodes.Spherical.HigherYoungArbitraryRankActualSignedWeightRootPreservation

theorem antiholomorphicDerivative_eq_zero_of_fullYoung_positiveRootHighest
    {r n : ℕ} (h : 2 * (r + 1) ≤ n)
    (hstable : 2 * (r + 1) + 2 ≤ n)
    (lam : Fin (r + 1) → ℕ)
    {f : MvPolynomial (Fin ((r + 1) * n)) ℂ}
    (hf : f ∈ fullYoungComplexPolynomialSpan (n := n) lam)
    (hroots : ∀ α : OrthogonalPositiveRoot r n,
      orthogonalPositiveRootDerivation h α f = 0) :
    ∀ a p : Fin (r + 1), antiholomorphicDerivative h a p f = 0 := by
  intro a p
  rw [← sum_ambientSignedWeightComponent_eq h f, map_sum]
  apply Finset.sum_eq_zero
  intro mu hmu
  have hyoung : ambientSignedWeightComponent h mu f ∈
      fullYoungComplexPolynomialSpan (n := n) lam :=
    ambientSignedWeightComponent_mem_fullYoungComplexPolynomialSpan
      h lam mu f hf
  have hhighest : ∀ α : OrthogonalPositiveRoot r n,
      orthogonalPositiveRootDerivation h α
        (ambientSignedWeightComponent h mu f) = 0 :=
    ambientSignedWeightComponent_positiveRootHighest h mu f hroots
  have heigen : ∀ q : Fin (r + 1),
      ambientCartan h q (ambientSignedWeightComponent h mu f) =
        ((2 : ℂ) * (mu q : ℂ)) •
          ambientSignedWeightComponent h mu f :=
    ambientCartan_ambientSignedWeightComponent h mu f
  obtain ⟨nu, hnu⟩ := positiveRootHighest_exists_naturalCartanEigenvalues
    h (by omega) lam hyoung mu hhighest heigen
  exact antiholomorphicDerivative_eq_zero_of_positiveRootKernel_nonnegativeCartan
    h hstable lam nu hyoung hhighest hnu a p

end HigherYoungAllRankActualHighestAntiHolomorphicVanishing

end

noncomputable section

set_option autoImplicit false

open scoped BigOperators

namespace HigherYoungAllRankActualHighestKernelRigidity

open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherHarmonicYoung.DeterminantVectors
open MetricCodes.Spherical.HigherHarmonicYoung.IsotropicAmbientHighestLine
open MetricCodes.Spherical.HigherYoungAmbientCartanIsotropicEigenvalues
open MetricCodes.Spherical.HigherYoungArbitraryRankOrthogonalRootHighestKernel
open MetricCodes.Spherical.HigherYoungArbitraryRankHarmonicHoweHighestRigidity
open MetricCodes.Spherical.HigherYoungAllRankHarmonicHighestCartanEulerIdentity
open MetricCodes.Spherical.HigherYoungAllRankHarmonicHighestUnusedDerivativeVanishing
open MetricCodes.Spherical.HigherYoungAllRankActualHighestAntiHolomorphicVanishing
open MetricCodes.Spherical.HigherYoungFullComplexSpanRowEquations
open MetricCodes.Spherical.HigherYoungTwoRowLieIrreducibility

theorem totalAmbientCartan_eq_maximal_of_positiveRootKernel_antiholomorphic
    {r n : ℕ} (hn : 2 * (r + 1) ≤ n)
    (lam : Fin (r + 1) → ℕ)
    {f : MvPolynomial (Fin ((r + 1) * n)) ℂ}
    (hf : f ∈ fullYoungComplexPolynomialSpan lam)
    (hroots : ∀ α : OrthogonalPositiveRoot r n,
      orthogonalPositiveRootDerivation hn α f = 0)
    (hanti : ∀ a p : Fin (r + 1),
      antiholomorphicDerivative hn a p f = 0) :
    totalAmbientCartan hn f =
      ((2 * (∑ i, lam i) : ℕ) : ℂ) • f := by
  apply totalAmbientCartan_eq_maximal_of_rowCartan_antiholomorphic_unused
    hn lam f
  · exact rowDerivation_self_of_mem_fullYoungComplexPolynomialSpan lam hf
  · exact hanti
  · intro a t ht
    exact unused_pderiv_eq_zero_of_antiholomorphic_and_positiveRootKernel
      hn f hanti hroots a t ht

theorem mem_ambientIsotropicHighestSubmodule_of_positiveRootKernel_antiholomorphic
    {r n : ℕ} (hn : 2 * (r + 1) ≤ n)
    (lam : Fin (r + 1) → ℕ)
    {f : MvPolynomial (Fin ((r + 1) * n)) ℂ}
    (hf : f ∈ fullYoungComplexPolynomialSpan lam)
    (hroots : ∀ α : OrthogonalPositiveRoot r n,
      orthogonalPositiveRootDerivation hn α f = 0)
    (hanti : ∀ a p : Fin (r + 1),
      antiholomorphicDerivative hn a p f = 0) :
    f ∈ ambientIsotropicHighestSubmodule hn lam := by
  exact mem_ambientIsotropicHighestSubmodule_of_positiveRootKernel_maximalCartan
    hn lam hf hroots
    (totalAmbientCartan_eq_maximal_of_positiveRootKernel_antiholomorphic
      hn lam hf hroots hanti)

theorem mem_ambientIsotropicHighestSubmodule_of_positiveRootKernel
    {r n : ℕ} (hn : 2 * (r + 1) ≤ n)
    (hstable : 2 * (r + 1) + 2 ≤ n)
    (lam : Fin (r + 1) → ℕ)
    {f : MvPolynomial (Fin ((r + 1) * n)) ℂ}
    (hf : f ∈ fullYoungComplexPolynomialSpan lam)
    (hroots : ∀ α : OrthogonalPositiveRoot r n,
      orthogonalPositiveRootDerivation hn α f = 0) :
    f ∈ ambientIsotropicHighestSubmodule hn lam := by
  exact mem_ambientIsotropicHighestSubmodule_of_positiveRootKernel_antiholomorphic
    hn lam hf hroots
    (antiholomorphicDerivative_eq_zero_of_fullYoung_positiveRootHighest
      hn hstable lam hf hroots)

end HigherYoungAllRankActualHighestKernelRigidity

end

noncomputable section

set_option autoImplicit false

namespace HigherYoungAllRankInvariantPositiveRootKernel

open MetricCodes.Spherical.HigherYoungTwoRowLieIrreducibility

theorem exists_jointRootKernel_mem_of_vector_wordKills
    {K V I : Type*} [Semiring K]
    [AddCommMonoid V] [Module K V]
    (E : I → V →ₗ[K] V) (W : Submodule K V)
    (hinvariant : ∀ i : I, ∀ v : V, v ∈ W → E i v ∈ W)
    (N : ℕ) (v : V) (hv : v ∈ W) (hvzero : v ≠ 0)
    (hwords : ∀ word : List I, word.length = N →
      rootOperatorWord E word v = 0) :
    ∃ w : V, w ∈ W ∧ w ≠ 0 ∧ ∀ i : I, E i w = 0 := by
  classical
  induction N generalizing v with
  | zero =>
      exact False.elim (hvzero (by simpa using hwords [] rfl))
  | succ N ih =>
      by_cases hkill : ∀ i : I, E i v = 0
      · exact ⟨v, hv, hvzero, hkill⟩
      · push Not at hkill
        obtain ⟨i, hi⟩ := hkill
        apply ih (E i v) (hinvariant i v hv) hi
        intro word hlength
        have hfull : (i :: word).length = N + 1 := by
          simp [hlength]
        simpa only [rootOperatorWord_cons_apply] using
          hwords (i :: word) hfull

theorem exists_jointRootKernel_mem_of_wordKills
    {K V I : Type*} [Semiring K]
    [AddCommMonoid V] [Module K V]
    (E : I → V →ₗ[K] V) (W : Submodule K V)
    (hW : W ≠ ⊥)
    (hinvariant : ∀ i : I, ∀ v : V, v ∈ W → E i v ∈ W)
    (N : ℕ)
    (hwords : ∀ (v : V), v ∈ W → ∀ word : List I,
      word.length = N → rootOperatorWord E word v = 0) :
    ∃ v : V, v ∈ W ∧ v ≠ 0 ∧ ∀ i : I, E i v = 0 := by
  obtain ⟨v, hv, hvzero⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW
  exact exists_jointRootKernel_mem_of_vector_wordKills
    E W hinvariant N v hv hvzero (hwords v hv)

end HigherYoungAllRankInvariantPositiveRootKernel

end

noncomputable section

set_option autoImplicit false

open scoped BigOperators

namespace HigherYoungFullComplexSpanHomogeneous

open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherYoungTwoRowLieIrreducibility

theorem polynomialComplexSpan_le_homogeneousSubmodule
    {r n d : ℕ}
    (W : Submodule ℝ (PolynomialSpace r n))
    (hW : ∀ p ∈ W, p.IsHomogeneous d) :
    polynomialComplexSpan W ≤
      MvPolynomial.homogeneousSubmodule
        (Fin ((r + 1) * n)) ℂ d := by
  apply Submodule.span_le.mpr
  rintro _ ⟨p, hp, rfl⟩
  exact (hW p hp).map Complex.ofRealHom

theorem fullYoungComplexPolynomialSpan_isHomogeneous
    {r n : ℕ} (lam : Fin (r + 1) → ℕ)
    {z : MvPolynomial (Fin ((r + 1) * n)) ℂ}
    (hz : z ∈ fullYoungComplexPolynomialSpan (n := n) lam) :
    z.IsHomogeneous (∑ i, lam i) := by
  exact polynomialComplexSpan_le_homogeneousSubmodule
    (harmonicYoungSubmodule lam)
    (fun p hp => ((mem_harmonicYoungSubmodule lam p).mp hp).1) hz

end HigherYoungFullComplexSpanHomogeneous

namespace HigherYoungRotationInvariantComplexRootStability

open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherYoungMixedGapLieGram
open MetricCodes.Spherical.HigherYoungTwoRowLieIrreducibility
open MetricCodes.Spherical.HigherYoungAmbientRootRotationDecomposition
open MetricCodes.Spherical.HigherYoungArbitraryRankOrthogonalRootHighestKernel

theorem orthogonalPositiveRootDerivation_youngComplexPolynomialSpan_mem
    {r n : ℕ} (h : 2 * (r + 1) ≤ n)
    (lam : Fin (r + 1) → ℕ)
    (W : Submodule ℝ (HarmonicYoungSpace (n := n) lam))
    (hW : IsRotationInvariant (youngRotationFamily lam) W)
    (α : OrthogonalPositiveRoot r n)
    (f : MvPolynomial (Fin ((r + 1) * n)) ℂ)
    (hf : f ∈ youngComplexPolynomialSpan lam W) :
    orthogonalPositiveRootDerivation h α f ∈
      youngComplexPolynomialSpan lam W := by
  cases α with
  | difference p q hpq =>
      exact ambientPositiveRoot_youngComplexPolynomialSpan_mem
        h lam W hW p q f hf
  | sum p q hpq =>
      exact ambientSumPositiveRoot_youngComplexPolynomialSpan_mem
        h lam W hW p q f hf
  | short p t ht =>
      exact ambientShortPositiveRoot_youngComplexPolynomialSpan_mem
        h lam W hW p t f hf

def orthogonalPositiveRootLinearFamily
    {r n : ℕ} (h : 2 * (r + 1) ≤ n) :
    OrthogonalPositiveRoot r n →
      MvPolynomial (Fin ((r + 1) * n)) ℂ →ₗ[ℂ]
        MvPolynomial (Fin ((r + 1) * n)) ℂ :=
  fun α => (orthogonalPositiveRootDerivation h α).toLinearMap

end HigherYoungRotationInvariantComplexRootStability

end

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1500000

open scoped BigOperators InnerProductSpace

namespace HigherYoungAllRankStabilizerHighestCyclicity

open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherHarmonicYoung.IsotropicAmbientHighestLine
open MetricCodes.Spherical.HigherYoungAllRankInvariantPositiveRootKernel
open MetricCodes.Spherical.HigherYoungAllRankIsotropicHighestMultiplicityOne
open MetricCodes.Spherical.HigherYoungArbitraryRankOrthogonalRootHighestKernel
open MetricCodes.Spherical.HigherYoungCyclicHighestSchur
open MetricCodes.Spherical.HigherYoungFullComplexSpanHomogeneous
open MetricCodes.Spherical.HigherYoungMixedGapLieGram
open MetricCodes.Spherical.HigherYoungRotationInvariantComplexRootStability
open MetricCodes.Spherical.HigherYoungTwoRowLieIrreducibility

theorem allRankRotationIrreducible_of_complexJointRootLine
    {r n : ℕ} (lam : Fin (r + 1) → ℕ) {J : Type*}
    (E : J →
      MvPolynomial (Fin ((r + 1) * n)) ℂ →ₗ[ℂ]
        MvPolynomial (Fin ((r + 1) * n)) ℂ)
    (L : Submodule ℂ (MvPolynomial (Fin ((r + 1) * n)) ℂ))
    (hline : Module.finrank ℂ L = 1)
    (N : ℕ)
    (hnil : ∀ z ∈ fullYoungComplexPolynomialSpan (n := n) lam,
      ∀ word : List J, word.length = N → rootOperatorWord E word z = 0)
    (hroot : ∀ W : Submodule ℝ (HarmonicYoungSpace (n := n) lam),
      IsRotationInvariant (youngRotationFamily lam) W →
      ∀ (j : J) (z : MvPolynomial (Fin ((r + 1) * n)) ℂ),
        z ∈ youngComplexPolynomialSpan lam W →
          E j z ∈ youngComplexPolynomialSpan lam W)
    (hhighest : ∀ z ∈ fullYoungComplexPolynomialSpan (n := n) lam,
      (∀ j : J, E j z = 0) → z ∈ L)
    (W : Submodule ℝ (HarmonicYoungSpace (n := n) lam))
    (hW : IsRotationInvariant (youngRotationFamily lam) W) :
    W = ⊥ ∨ W = ⊤ := by
  by_cases hbot : W = ⊥
  · exact Or.inl hbot
  right
  by_contra htop
  have hperp : Wᗮ ≠ ⊥ := by
    intro hzero
    exact htop (Submodule.orthogonal_eq_bot_iff.mp hzero)
  have hperpInvariant :
      IsRotationInvariant (youngRotationFamily lam) Wᗮ :=
    rotationInvariant_orthogonal (youngRotationFamily lam)
      (youngRotationFamily_inner lam) W hW
  have hcomplexW : youngComplexPolynomialSpan lam W ≠ ⊥ :=
    youngComplexPolynomialSpan_ne_bot_of_ne_bot lam W hbot
  have hcomplexPerp : youngComplexPolynomialSpan lam Wᗮ ≠ ⊥ :=
    youngComplexPolynomialSpan_ne_bot_of_ne_bot lam Wᗮ hperp
  obtain ⟨u, hu, hu0, huroot⟩ :=
    exists_jointRootKernel_mem_of_wordKills E
      (youngComplexPolynomialSpan lam W) hcomplexW (hroot W hW) N (by
        intro z hz word hlength
        exact hnil z (youngComplexPolynomialSpan_le_full lam W hz)
          word hlength)
  obtain ⟨u', hu', hu'0, hu'root⟩ :=
    exists_jointRootKernel_mem_of_wordKills E
      (youngComplexPolynomialSpan lam Wᗮ) hcomplexPerp
      (hroot Wᗮ hperpInvariant) N (by
        intro z hz word hlength
        exact hnil z (youngComplexPolynomialSpan_le_full lam Wᗮ hz)
          word hlength)
  have huL : u ∈ L :=
    hhighest u (youngComplexPolynomialSpan_le_full lam W hu) huroot
  have hu'L : u' ∈ L :=
    hhighest u' (youngComplexPolynomialSpan_le_full lam Wᗮ hu') hu'root
  have hspan : L = Submodule.span ℂ {u} :=
    eq_span_singleton_of_mem_of_finrank_eq_one hline huL hu0
  have hu'span : u' ∈ Submodule.span ℂ {u} := hspan ▸ hu'L
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hu'span
  have hu'inW : u' ∈ youngComplexPolynomialSpan lam W := by
    rw [← hc]
    exact (youngComplexPolynomialSpan lam W).smul_mem c hu
  have hintersection :
      u' ∈ youngComplexPolynomialSpan lam W ⊓
        youngComplexPolynomialSpan lam Wᗮ :=
    Submodule.mem_inf.mpr ⟨hu'inW, hu'⟩
  rw [youngComplexPolynomialSpan_inf_orthogonal_eq_bot] at hintersection
  exact hu'0 (by simpa using hintersection)

theorem rootOperatorWord_append_singleton_apply
    {K V I : Type*} [Semiring K]
    [AddCommMonoid V] [Module K V]
    (R : I → V →ₗ[K] V) (word : List I) (i : I) (v : V) :
    rootOperatorWord R (word ++ [i]) v = R i (rootOperatorWord R word v) := by
  induction word generalizing v with
  | nil => rfl
  | cons j word ih => exact ih (R j v)

theorem operatorWordSpan_rotationInvariant
    {V I : Type*} [AddCommGroup V] [Module ℝ V]
    (R : I → V →ₗ[ℝ] V) (v : V) :
    IsRotationInvariant R (operatorWordSpan R v) := by
  intro i p hp
  change p ∈ Submodule.span ℝ
    (Set.range (fun word : List I => rootOperatorWord R word v)) at hp
  induction hp using Submodule.span_induction with
  | mem p hp =>
      obtain ⟨word, rfl⟩ := hp
      apply Submodule.subset_span
      refine ⟨word ++ [i], ?_⟩
      exact rootOperatorWord_append_singleton_apply R word i v
  | zero => simp
  | add p q _ _ hp hq => simpa using
      (operatorWordSpan R v).add_mem hp hq
  | smul c p _ hp => simpa using
      (operatorWordSpan R v).smul_mem c hp

theorem dominantHighestRotationWordSpan_rotationInvariant
    {r n : ℕ} (hn : 2 * (r + 1) ≤ n)
    (lam : Fin (r + 1) → ℕ) (hdom : Antitone lam) :
    IsRotationInvariant (youngRotationFamily lam)
      (dominantHighestRotationWordSpan hn lam hdom) := by
  intro i p hp
  change p ∈ operatorWordSpan (youngRotationFamily lam)
      (dominantHighestRealVector hn lam hdom) ⊔
    operatorWordSpan (youngRotationFamily lam)
      (dominantHighestImaginaryVector hn lam hdom) at hp
  change youngRotationFamily lam i p ∈
    operatorWordSpan (youngRotationFamily lam)
      (dominantHighestRealVector hn lam hdom) ⊔
    operatorWordSpan (youngRotationFamily lam)
      (dominantHighestImaginaryVector hn lam hdom)
  obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.mp hp
  rw [← huv, map_add]
  apply (operatorWordSpan (youngRotationFamily lam)
      (dominantHighestRealVector hn lam hdom) ⊔
    operatorWordSpan (youngRotationFamily lam)
      (dominantHighestImaginaryVector hn lam hdom)).add_mem
  · exact (show operatorWordSpan (youngRotationFamily lam)
        (dominantHighestRealVector hn lam hdom) ≤
      operatorWordSpan (youngRotationFamily lam)
        (dominantHighestRealVector hn lam hdom) ⊔
      operatorWordSpan (youngRotationFamily lam)
        (dominantHighestImaginaryVector hn lam hdom) from le_sup_left)
      (operatorWordSpan_rotationInvariant (youngRotationFamily lam)
        (dominantHighestRealVector hn lam hdom) i u hu)
  · exact (show operatorWordSpan (youngRotationFamily lam)
        (dominantHighestImaginaryVector hn lam hdom) ≤
      operatorWordSpan (youngRotationFamily lam)
        (dominantHighestRealVector hn lam hdom) ⊔
      operatorWordSpan (youngRotationFamily lam)
        (dominantHighestImaginaryVector hn lam hdom) from le_sup_right)
      (operatorWordSpan_rotationInvariant (youngRotationFamily lam)
        (dominantHighestImaginaryVector hn lam hdom) i v hv)

theorem dominantHighestRotationWordSpan_ne_bot
    {r n : ℕ} (hn : 2 * (r + 1) ≤ n)
    (lam : Fin (r + 1) → ℕ) (hdom : Antitone lam) :
    dominantHighestRotationWordSpan hn lam hdom ≠ ⊥ := by
  intro hbot
  rcases dominantHighestRealVector_ne_zero_or_imaginary_ne_zero
    hn lam hdom with hreal | himag
  · apply hreal
    have hmem : dominantHighestRealVector hn lam hdom ∈
        dominantHighestRotationWordSpan hn lam hdom := by
      change dominantHighestRealVector hn lam hdom ∈
        operatorWordSpan (youngRotationFamily lam)
          (dominantHighestRealVector hn lam hdom) ⊔
        operatorWordSpan (youngRotationFamily lam)
          (dominantHighestImaginaryVector hn lam hdom)
      exact (show operatorWordSpan (youngRotationFamily lam)
          (dominantHighestRealVector hn lam hdom) ≤
        operatorWordSpan (youngRotationFamily lam)
          (dominantHighestRealVector hn lam hdom) ⊔
        operatorWordSpan (youngRotationFamily lam)
          (dominantHighestImaginaryVector hn lam hdom) from le_sup_left)
        (Submodule.subset_span ⟨[], rfl⟩)
    rw [hbot] at hmem
    simpa using hmem
  · apply himag
    have hmem : dominantHighestImaginaryVector hn lam hdom ∈
        dominantHighestRotationWordSpan hn lam hdom := by
      change dominantHighestImaginaryVector hn lam hdom ∈
        operatorWordSpan (youngRotationFamily lam)
          (dominantHighestRealVector hn lam hdom) ⊔
        operatorWordSpan (youngRotationFamily lam)
          (dominantHighestImaginaryVector hn lam hdom)
      exact (show operatorWordSpan (youngRotationFamily lam)
          (dominantHighestImaginaryVector hn lam hdom) ≤
        operatorWordSpan (youngRotationFamily lam)
          (dominantHighestRealVector hn lam hdom) ⊔
        operatorWordSpan (youngRotationFamily lam)
          (dominantHighestImaginaryVector hn lam hdom) from le_sup_right)
        (Submodule.subset_span ⟨[], rfl⟩)
    rw [hbot] at hmem
    simpa using hmem

theorem allRankRotationIrreducible_of_orthogonalPositiveRootRigidity
    {r n : ℕ} (hn : 2 * (r + 1) ≤ n)
    (lam : Fin (r + 1) → ℕ) (hdom : Antitone lam)
    (N : ℕ)
    (hnil : ∀ z ∈ fullYoungComplexPolynomialSpan (n := n) lam,
      ∀ word : List (OrthogonalPositiveRoot r n), word.length = N →
        rootOperatorWord (orthogonalPositiveRootLinearFamily hn) word z = 0)
    (hhighest : ∀ z ∈ fullYoungComplexPolynomialSpan (n := n) lam,
      (∀ α : OrthogonalPositiveRoot r n,
        orthogonalPositiveRootDerivation hn α z = 0) →
      z ∈ ambientIsotropicHighestSubmodule hn lam)
    (W : Submodule ℝ (HarmonicYoungSpace (n := n) lam))
    (hW : IsRotationInvariant (youngRotationFamily lam) W) :
    W = ⊥ ∨ W = ⊤ := by
  apply allRankRotationIrreducible_of_complexJointRootLine lam
    (orthogonalPositiveRootLinearFamily hn)
    (ambientIsotropicHighestSubmodule hn lam)
    (finrank_ambientIsotropicHighestSubmodule hn lam hdom) N hnil
    (fun U hU α z hz =>
      orthogonalPositiveRootDerivation_youngComplexPolynomialSpan_mem
        hn lam U hU α z hz)
    (fun z hz hroots => hhighest z hz hroots)
    W hW

theorem dominantHighestRotationWordSpan_eq_top_of_orthogonalPositiveRootRigidity
    {r n : ℕ} (hn : 2 * (r + 1) ≤ n)
    (lam : Fin (r + 1) → ℕ) (hdom : Antitone lam)
    (N : ℕ)
    (hnil : ∀ z ∈ fullYoungComplexPolynomialSpan (n := n) lam,
      ∀ word : List (OrthogonalPositiveRoot r n), word.length = N →
        rootOperatorWord (orthogonalPositiveRootLinearFamily hn) word z = 0)
    (hhighest : ∀ z ∈ fullYoungComplexPolynomialSpan (n := n) lam,
      (∀ α : OrthogonalPositiveRoot r n,
        orthogonalPositiveRootDerivation hn α z = 0) →
      z ∈ ambientIsotropicHighestSubmodule hn lam) :
    dominantHighestRotationWordSpan hn lam hdom = ⊤ := by
  apply (allRankRotationIrreducible_of_orthogonalPositiveRootRigidity
    hn lam hdom N hnil hhighest
    (dominantHighestRotationWordSpan hn lam hdom)
    (dominantHighestRotationWordSpan_rotationInvariant hn lam hdom)).resolve_left
  exact dominantHighestRotationWordSpan_ne_bot hn lam hdom

theorem orthogonalPositiveRootWord_eq_zero_of_mem_fullYoungComplexPolynomialSpan
    {r n : ℕ} (hn : 2 * (r + 1) ≤ n)
    (lam : Fin (r + 1) → ℕ)
    {z : MvPolynomial (Fin ((r + 1) * n)) ℂ}
    (hz : z ∈ fullYoungComplexPolynomialSpan (n := n) lam)
    (word : List (OrthogonalPositiveRoot r n))
    (hlength : (∑ i, lam i) * (2 * (r + 1)) < word.length) :
    rootOperatorWord (orthogonalPositiveRootLinearFamily hn) word z = 0 := by
  exact orthogonalPositiveRootWord_eq_zero_of_isHomogeneous hn
    (fullYoungComplexPolynomialSpan_isHomogeneous lam hz) word hlength

theorem orthogonalPositiveRootWord_eq_zero_of_fullYoung_uniform
    {r n : ℕ} (hn : 2 * (r + 1) ≤ n)
    (lam : Fin (r + 1) → ℕ)
    {z : MvPolynomial (Fin ((r + 1) * n)) ℂ}
    (hz : z ∈ fullYoungComplexPolynomialSpan (n := n) lam)
    (word : List (OrthogonalPositiveRoot r n))
    (hlength : word.length = (∑ i, lam i) * (2 * (r + 1)) + 1) :
    rootOperatorWord (orthogonalPositiveRootLinearFamily hn) word z = 0 := by
  apply orthogonalPositiveRootWord_eq_zero_of_mem_fullYoungComplexPolynomialSpan
    hn lam hz word
  omega

theorem allRankRotationIrreducible_of_orthogonalPositiveRootHighestRigidity
    {r n : ℕ} (hn : 2 * (r + 1) ≤ n)
    (lam : Fin (r + 1) → ℕ) (hdom : Antitone lam)
    (hhighest : ∀ z ∈ fullYoungComplexPolynomialSpan (n := n) lam,
      (∀ α : OrthogonalPositiveRoot r n,
        orthogonalPositiveRootDerivation hn α z = 0) →
      z ∈ ambientIsotropicHighestSubmodule hn lam)
    (W : Submodule ℝ (HarmonicYoungSpace (n := n) lam))
    (hW : IsRotationInvariant (youngRotationFamily lam) W) :
    W = ⊥ ∨ W = ⊤ := by
  exact allRankRotationIrreducible_of_orthogonalPositiveRootRigidity
    hn lam hdom ((∑ i, lam i) * (2 * (r + 1)) + 1)
    (fun z hz word hlength =>
      orthogonalPositiveRootWord_eq_zero_of_fullYoung_uniform
        hn lam hz word hlength)
    hhighest W hW

theorem dominantHighestRotationWordSpan_eq_top_of_orthogonalPositiveRootHighestRigidity
    {r n : ℕ} (hn : 2 * (r + 1) ≤ n)
    (lam : Fin (r + 1) → ℕ) (hdom : Antitone lam)
    (hhighest : ∀ z ∈ fullYoungComplexPolynomialSpan (n := n) lam,
      (∀ α : OrthogonalPositiveRoot r n,
        orthogonalPositiveRootDerivation hn α z = 0) →
      z ∈ ambientIsotropicHighestSubmodule hn lam) :
    dominantHighestRotationWordSpan hn lam hdom = ⊤ := by
  exact dominantHighestRotationWordSpan_eq_top_of_orthogonalPositiveRootRigidity
    hn lam hdom ((∑ i, lam i) * (2 * (r + 1)) + 1)
    (fun z hz word hlength =>
      orthogonalPositiveRootWord_eq_zero_of_fullYoung_uniform
        hn lam hz word hlength)
    hhighest

end HigherYoungAllRankStabilizerHighestCyclicity

end

namespace HigherHarmonicYoung

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 2000000

open scoped BigOperators InnerProductSpace TensorProduct

namespace AllRankCanonicalEdgeRaisingGram

open MetricCodes.Spherical.HigherChannel
open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankFischerGramWeylRecurrence
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRankInternalRowLowerGram
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRowMickelssonWeightHomogeneity
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRowRaiseLowerTensorTrace
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRowRaiseTensorGram
open MetricCodes.Spherical.HigherHierarchy
open MetricCodes.Spherical.HigherYoungAllRankActualHighestKernelRigidity
open MetricCodes.Spherical.HigherYoungAllRankStabilizerHighestCyclicity
open MetricCodes.Spherical.HigherYoungCyclicHighestSchur
open MetricCodes.Spherical.HigherYoungPenultimateRowProjectedLower

theorem finiteInterlacing_two_mul_row_count_le
    {r n : ℕ} {low : Fin (r + 1) → ℕ} {mu : Fin r → ℕ}
    (h : FiniteInterlacing n low mu) : 2 * (r + 1) ≤ n := by
  have hstable := h.1
  omega

@[simp] theorem canonicalEdge_loweredInternalYoungWeight_raiseWeight
    {r : ℕ} (low : Fin (r + 1) → ℕ) (row : Fin (r + 1)) :
    loweredInternalYoungWeight (raiseWeight low row) row = low := by
  funext j
  by_cases hj : j = row
  · subst j
    simp [loweredInternalYoungWeight, raiseWeight]
  · simp [loweredInternalYoungWeight, raiseWeight, hj]

theorem canonicalEdge_raiseWeight_strictly_removable
    {r : ℕ} (low : Fin (r + 1) → ℕ) (hdom : Antitone low)
    (row j : Fin (r + 1)) (hj : j.val = row.val + 1) :
    raiseWeight low row j < raiseWeight low row row := by
  have hne : j ≠ row := by
    intro heq
    subst j
    omega
  have hle : low j ≤ low row := by
    apply hdom
    change row.val ≤ j.val
    omega
  simpa [raiseWeight, hne] using Nat.lt_succ_of_le hle

private theorem canonicalEdgeRaise_inner_of_cyclic_and_loweredSignature_metriccodes2_fa003c49
    {r n : ℕ} (high low : Fin (r + 1) → ℕ)
    (row : Fin (r + 1))
    (hlowered : low = loweredInternalYoungWeight high row)
    (ha : 0 < high row)
    (hn : 2 * (r + 1) ≤ n)
    (hdomhigh : Antitone high)
    (hdomlow : Antitone low)
    (hcyclic : dominantHighestRotationWordSpan hn low hdomlow = ⊤)
    (hdeg : (∑ j, high j) = (∑ j, low j) + 1)
    (p q : HarmonicYoungSpace (n := n) low) :
    ⟪youngClebschRaise high low hdeg row p,
      youngClebschRaise high low hdeg row q⟫_ℝ =
      arbitraryRowRaiseTensorGramScalar (n := n) high row * ⟪p, q⟫_ℝ := by
  subst low
  exact youngClebschRaise_arbitrary_inner_of_cyclic
    high row ha hn hdomhigh hdomlow hcyclic p q

theorem canonicalEdgeRaisingGram_of_cyclic
    {r n : ℕ} (low : Fin (r + 1) → ℕ) (mu : Fin r → ℕ)
    (row : Fin (r + 1))
    (h : FiniteInterlacing n low mu)
    (hraise : FiniteInterlacing n (raiseWeight low row) mu)
    (hcyclic : dominantHighestRotationWordSpan
      (finiteInterlacing_two_mul_row_count_le h)
      low h.antitone_ambient = ⊤) :
    ∃ raisingGram : ℝ, 0 < raisingGram ∧
      (∀ p q : HarmonicYoungSpace (n := n) low,
        ⟪youngClebschRaise (raiseWeight low row) low
            (sum_raiseWeight low row) row p,
          youngClebschRaise (raiseWeight low row) low
            (sum_raiseWeight low row) row q⟫_ℝ =
          raisingGram * ⟪p, q⟫_ℝ) ∧
      raisingGram = internalRowLowerGramScalar (raiseWeight low row) row *
        weylEdgeRatio n low row := by
  let high : Fin (r + 1) → ℕ := raiseWeight low row
  have hn : 2 * (r + 1) ≤ n :=
    finiteInterlacing_two_mul_row_count_le h
  have ha : 0 < high row := by
    simp [high, raiseWeight]
  have hdomlow : Antitone low := h.antitone_ambient
  have hdomhigh : Antitone high := by
    simpa only [high] using hraise.antitone_ambient
  have hdomlower : Antitone (loweredInternalYoungWeight high row) := by
    simpa only [high, canonicalEdge_loweredInternalYoungWeight_raiseWeight]
      using hdomlow
  have hstrict : ∀ j : Fin (r + 1),
      j.val = row.val + 1 → high j < high row := by
    intro j hj
    exact canonicalEdge_raiseWeight_strictly_removable low hdomlow row j hj
  have hlowered : low = loweredInternalYoungWeight high row := by
    symm
    simpa [high] using
      canonicalEdge_loweredInternalYoungWeight_raiseWeight low row
  refine ⟨arbitraryRowRaiseTensorGramScalar (n := n) high row, ?_, ?_, ?_⟩
  · exact arbitraryRowRaiseTensorGram_pos high row hn ha
      hdomhigh hdomlower hstrict
  · intro p q
    exact canonicalEdgeRaise_inner_of_cyclic_and_loweredSignature_metriccodes2_fa003c49
      high low row hlowered ha hn hdomhigh hdomlow hcyclic
      (sum_raiseWeight low row) p q
  · simpa only [high] using
      arbitraryRowRaiseTensorGramScalar_eq_lowerGram_mul_weylEdgeRatio
        low mu row h hraise

theorem canonicalEdgeRaisingGram
    {r n : ℕ} (low : Fin (r + 1) → ℕ) (mu : Fin r → ℕ)
    (row : Fin (r + 1))
    (h : FiniteInterlacing n low mu)
    (hraise : FiniteInterlacing n (raiseWeight low row) mu) :
    ∃ raisingGram : ℝ, 0 < raisingGram ∧
      (∀ p q : HarmonicYoungSpace (n := n) low,
        ⟪youngClebschRaise (raiseWeight low row) low
            (sum_raiseWeight low row) row p,
          youngClebschRaise (raiseWeight low row) low
            (sum_raiseWeight low row) row q⟫_ℝ =
          raisingGram * ⟪p, q⟫_ℝ) ∧
      raisingGram = internalRowLowerGramScalar (raiseWeight low row) row *
        weylEdgeRatio n low row := by
  have hstable : 2 * r + 4 ≤ n := h.1
  apply canonicalEdgeRaisingGram_of_cyclic low mu row h hraise
  apply dominantHighestRotationWordSpan_eq_top_of_orthogonalPositiveRootHighestRigidity
    (finiteInterlacing_two_mul_row_count_le h) low h.antitone_ambient
  intro z hz hroots
  exact mem_ambientIsotropicHighestSubmodule_of_positiveRootKernel
    (finiteInterlacing_two_mul_row_count_le h) (by omega) low hz hroots

end AllRankCanonicalEdgeRaisingGram

end

noncomputable section

set_option autoImplicit false

open scoped BigOperators InnerProductSpace TensorProduct

namespace AllRankGelfandTsetlinCanonicalFibre

open MetricCodes.Spherical.HigherChannel
open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRankBranching
open MetricCodes.Spherical.HigherHarmonicYoung.IsotropicAmbientHighestLine
open MetricCodes.Spherical.HigherHarmonicYoung.MixedSignature
open MetricCodes.Spherical.HigherHierarchy
open MetricCodes.Spherical.HigherHierarchyActualBoxSufficiency
open MetricCodes.Spherical.HigherRepresentationGraph
open MetricCodes.Spherical.HigherYoungActualGraphAssembly
open MetricCodes.Spherical.HigherYoungAllRankActualBoxInstantiation
open MetricCodes.Spherical.HigherYoungAllRankActualHighestKernelRigidity
open MetricCodes.Spherical.HigherYoungAllRankStabilizerHighestCyclicity
open MetricCodes.Spherical.HigherYoungArbitraryRankOrthogonalRootHighestKernel
open MetricCodes.Spherical.HigherYoungMixedGapLieGram
open MetricCodes.Spherical.HigherYoungTwoRowLieIrreducibility

theorem positiveGelfandTsetlinFischerGram_of_positiveRootHighestRigidity
    {r n : ℕ} (hn : 2 * (r + 1) < n)
    (lam : Fin (r + 2) → ℕ)
    (mu : Fin (r + 1) → ℕ) (h : Interlaces lam mu)
    (hhighest : ∀ z ∈ fullYoungComplexPolynomialSpan (n := n) mu,
      (∀ α : OrthogonalPositiveRoot r n,
        orthogonalPositiveRootDerivation (Nat.le_of_lt hn) α z = 0) →
      z ∈ ambientIsotropicHighestSubmodule (Nat.le_of_lt hn) mu) :
    PositiveGelfandTsetlinFischerGram (n := n) lam mu h := by
  apply positiveGelfandTsetlinFischerGram_of_irreducible hn lam mu h
  intro W hW
  exact allRankRotationIrreducible_of_orthogonalPositiveRootHighestRigidity
    (Nat.le_of_lt hn) mu (interlaces_antitone_stabilizer h)
    hhighest W hW

theorem positiveGelfandTsetlinFischerGram
    {r n : ℕ} (hn : 2 * (r + 1) + 2 ≤ n)
    (lam : Fin (r + 2) → ℕ)
    (mu : Fin (r + 1) → ℕ) (h : Interlaces lam mu) :
    PositiveGelfandTsetlinFischerGram (n := n) lam mu h := by
  have hstrict : 2 * (r + 1) < n := by omega
  apply positiveGelfandTsetlinFischerGram_of_positiveRootHighestRigidity
    hstrict lam mu h
  intro z hz hroots
  exact mem_ambientIsotropicHighestSubmodule_of_positiveRootKernel
    (Nat.le_of_lt hstrict) hn mu hz hroots

theorem canonicalBoxPositiveFischerGram
    {r m n : ℕ}
    (a : Fin (r + 2) → ℝ) (b : Fin (r + 1) → ℝ)
    (hstable : ∀ v : RectangularVertices.Vertex (r + 1) m,
      FiniteInterlacing n (RectangularVertices.signature a n v)
        (flooredCoordinates b n))
    (i : BoxIndex (r + 1) m) :
    PositiveGelfandTsetlinFischerGram (n := n - 1)
      (boxSignature (m := m) a n i)
      (Weyl.flooredWeight b n)
      (boxSignature_interlaces a b hstable i) := by
  apply positiveGelfandTsetlinFischerGram
  have hn := box_stableRange a b hstable
  omega

end AllRankGelfandTsetlinCanonicalFibre

end

end HigherHarmonicYoung

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1800000

open scoped BigOperators InnerProductSpace

namespace HigherYoungAllRankActualProjectedAxisAssembly

open MetricCodes.Spherical.HigherChannel
open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankCanonicalBoxActualForward
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankCanonicalBoxProjectedAxisWitness
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankCanonicalEdgeRaisingGram
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGelfandTsetlinCanonicalFibre
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRankInternalRowLowerGram
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRankInterlacingAdjacentPathExchange
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRowMickelssonWeightHomogeneity
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRowSameAxisDiamond
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRowSameAxisDiamondSpectralSuffixClosure
open MetricCodes.Spherical.HigherHierarchy
open MetricCodes.Spherical.HigherHierarchyActualBoxSufficiency
open MetricCodes.Spherical.HigherProjectionInstantiation
open MetricCodes.Spherical.HigherRepresentationGraph
open MetricCodes.Spherical.HigherYoungActualGraphAssembly
open MetricCodes.Spherical.HigherYoungAllRankActualBoxInstantiation
open MetricCodes.Spherical.HigherYoungArbitraryRowLoweringProjectedAxisWitness
open MetricCodes.Spherical.HigherYoungCyclicHighestSchur
open MetricCodes.Spherical.HigherYoungMovingFibres

def CanonicalBoxReverseAxisRange {r m n : ℕ}
    (a : Fin (r + 2) → ℝ) (b : Fin (r + 1) → ℝ)
    (hstable : ∀ v : RectangularVertices.Vertex (r + 1) m,
      FiniteInterlacing (n + 1)
        (RectangularVertices.signature a (n + 1) v)
        (flooredCoordinates b (n + 1)))
    (hgram : ∀ i : BoxIndex (r + 1) m,
      PositiveGelfandTsetlinFischerGram (n := n)
        (boxSignature (m := m) a (n + 1) i)
        (Weyl.flooredWeight b (n + 1))
        (boxSignature_interlaces a b hstable i))
    (low high : BoxIndex (r + 1) m) (row : Fin (r + 2))
    (hrow : boxSignature (m := m) a (n + 1) high =
      raiseWeight (boxSignature (m := m) a (n + 1) low) row) : Prop :=
  ∀ v : BoxStabilizer (n + 1) b,
    projectedCoordinateLower
      (boxSignature (m := m) a (n + 1) low)
      (boxSignature (m := m) a (n + 1) high)
      (by rw [hrow]; exact sum_raiseWeight _ row)
      row (boxAxis (n + 1) (by omega)).val
      (canonicalBoxGelfandTsetlinFibre a b hstable hgram high v) ∈
      LinearMap.range
        (canonicalBoxGelfandTsetlinFibre a b hstable hgram low).toLinearMap

def canonicalBoxEdgeAxisData_of_forward_and_raisingGram
    {r m n : ℕ}
    (a : Fin (r + 2) → ℝ) (b : Fin (r + 1) → ℝ)
    (hstable : ∀ v : RectangularVertices.Vertex (r + 1) m,
      FiniteInterlacing (n + 1)
        (RectangularVertices.signature a (n + 1) v)
        (flooredCoordinates b (n + 1)))
    (hgram : ∀ i : BoxIndex (r + 1) m,
      PositiveGelfandTsetlinFischerGram (n := n)
        (boxSignature (m := m) a (n + 1) i)
        (Weyl.flooredWeight b (n + 1))
        (boxSignature_interlaces a b hstable i))
    (low high : BoxIndex (r + 1) m) (row : Fin (r + 2))
    (hrow : boxSignature (m := m) a (n + 1) high =
      raiseWeight (boxSignature (m := m) a (n + 1) low) row)
    (hforward : GenuineLoweringFibreAxisData a b
      (boxAxis (n + 1) (by omega))
      (canonicalBoxGelfandTsetlinFibre a b hstable hgram)
      low high row
      (by rw [hrow]; exact sum_raiseWeight _ row))
    (hraising : ∃ raisingGram : ℝ, 0 < raisingGram ∧
      (∀ p q : YoungVertex (n := n + 1)
          (boxSignature (m := m) a (n + 1)) low,
        ⟪youngClebschRaise
            (boxSignature (m := m) a (n + 1) high)
            (boxSignature (m := m) a (n + 1) low)
            (by rw [hrow]; exact sum_raiseWeight _ row) row p,
          youngClebschRaise
            (boxSignature (m := m) a (n + 1) high)
            (boxSignature (m := m) a (n + 1) low)
            (by rw [hrow]; exact sum_raiseWeight _ row) row q⟫_ℝ =
          raisingGram * ⟪p, q⟫_ℝ) ∧
      raisingGram =
        internalRowLowerGramScalar
          (boxSignature (m := m) a (n + 1) high) row *
        weylEdgeRatio (n + 1)
          (boxSignature (m := m) a (n + 1) low) row)
    (hreverse : CanonicalBoxReverseAxisRange
      a b hstable hgram low high row hrow) :
    CanonicalBoxEdgeAxisData a b
      (boxAxis (n + 1) (by omega))
      (canonicalBoxGelfandTsetlinFibre a b hstable hgram)
      low high row hrow := by
  classical
  exact
    { forward := hforward
      raisingGram := Classical.choose hraising
      raisingGram_pos := (Classical.choose_spec hraising).1
      raisingGram_inner := (Classical.choose_spec hraising).2.1
      raisingGram_ratio := (Classical.choose_spec hraising).2.2
      reverse_range := hreverse }

theorem canonicalEdgeRaisingGram_of_signature_eq
    {r n : ℕ} (low high : Fin (r + 1) → ℕ) (mu : Fin r → ℕ)
    (row : Fin (r + 1))
    (hrow : high = raiseWeight low row)
    (hlow : FiniteInterlacing n low mu)
    (hhigh : FiniteInterlacing n high mu) :
    ∃ raisingGram : ℝ, 0 < raisingGram ∧
      (∀ p q : HarmonicYoungSpace (n := n) low,
        ⟪youngClebschRaise high low
            (by rw [hrow]; exact sum_raiseWeight low row) row p,
          youngClebschRaise high low
            (by rw [hrow]; exact sum_raiseWeight low row) row q⟫_ℝ =
          raisingGram * ⟪p, q⟫_ℝ) ∧
      raisingGram = internalRowLowerGramScalar high row *
        weylEdgeRatio n low row := by
  subst high
  exact canonicalEdgeRaisingGram low mu row hlow hhigh

def canonicalBoxEdgeAxisData_of_polynomialData
    {r m n : ℕ}
    (a : Fin (r + 2) → ℝ) (b : Fin (r + 1) → ℝ)
    (hstable : ∀ v : RectangularVertices.Vertex (r + 1) m,
      FiniteInterlacing (n + 1)
        (RectangularVertices.signature a (n + 1) v)
        (flooredCoordinates b (n + 1)))
    (hgram : ∀ i : BoxIndex (r + 1) m,
      PositiveGelfandTsetlinFischerGram (n := n)
        (boxSignature (m := m) a (n + 1) i)
        (Weyl.flooredWeight b (n + 1))
        (boxSignature_interlaces a b hstable i))
    (low high : BoxIndex (r + 1) m) (row : Fin (r + 2))
    (hrow : boxSignature (m := m) a (n + 1) high =
      raiseWeight (boxSignature (m := m) a (n + 1) low) row)
    (D : CanonicalBoxForwardPolynomialData
      a b hstable hgram low high row hrow)
    (hreverse : CanonicalBoxReverseAxisRange
      a b hstable hgram low high row hrow) :
    CanonicalBoxEdgeAxisData a b
      (boxAxis (n + 1) (by omega))
      (canonicalBoxGelfandTsetlinFibre a b hstable hgram)
      low high row hrow := by
  let lowSignature := boxSignature (m := m) a (n + 1) low
  let highSignature := boxSignature (m := m) a (n + 1) high
  let stabilizer := Weyl.flooredWeight b (n + 1)
  have hlow : FiniteInterlacing (n + 1) lowSignature stabilizer :=
    hstable ((Fintype.equivFin
      (RectangularVertices.Vertex (r + 1) m)).symm low)
  have hhigh : FiniteInterlacing (n + 1) highSignature stabilizer :=
    hstable ((Fintype.equivFin
      (RectangularVertices.Vertex (r + 1) m)).symm high)
  have hraising := canonicalEdgeRaisingGram_of_signature_eq
    lowSignature highSignature stabilizer row hrow hlow hhigh
  refine canonicalBoxEdgeAxisData_of_forward_and_raisingGram
    a b hstable hgram low high row hrow
    (canonicalBoxGenuineForwardAxisData
      a b hstable hgram low high row hrow D) ?_ hreverse
  exact hraising

end HigherYoungAllRankActualProjectedAxisAssembly

end

noncomputable section

set_option autoImplicit false

open scoped BigOperators InnerProductSpace

namespace HigherHarmonicYoung.AllRankActualBranchingDimension

open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherHarmonicYoung.BranchingDimension
open MetricCodes.Spherical.HigherHierarchy

theorem finrank_harmonicYoung_eq_sum_fullBranch_of_weylBranching
    {r n : ℕ} (lam : Fin (r + 1) → ℕ)
    (hn : 2 * r + 5 ≤ n) (hdom : Antitone lam)
    (hbranch : WeylBranchingRecurrence n lam) :
    Module.finrank ℝ (HarmonicYoungSpace (n := n) lam) =
      ∑ mu : FullBranchWeight lam,
        Module.finrank ℝ
          (HarmonicYoungSpace (n := n - 1)
            (fullBranchSignature mu)) := by
  have hreal :
      (Module.finrank ℝ (HarmonicYoungSpace (n := n) lam) : ℝ) =
        (∑ mu : FullBranchWeight lam,
          Module.finrank ℝ
            (HarmonicYoungSpace (n := n - 1)
              (fullBranchSignature mu)) : ℕ) := by
    calc
      (Module.finrank ℝ (HarmonicYoungSpace (n := n) lam) : ℝ) =
          Weyl.dimension n lam :=
        (weyl_dimension_eq_finrank_harmonicYoung (by omega) lam hdom).symm
      _ = ∑ mu : FullBranchWeight lam,
          Weyl.dimension (n - 1) (fullBranchSignature mu) := hbranch
      _ = ∑ mu : FullBranchWeight lam,
          (Module.finrank ℝ
            (HarmonicYoungSpace (n := n - 1)
              (fullBranchSignature mu)) : ℝ) := by
        apply Finset.sum_congr rfl
        intro mu _
        exact weyl_dimension_eq_finrank_harmonicYoung (by omega)
          (fullBranchSignature mu) (fullBranchSignature_antitone mu)
      _ = (∑ mu : FullBranchWeight lam,
          Module.finrank ℝ
            (HarmonicYoungSpace (n := n - 1)
              (fullBranchSignature mu)) : ℕ) := by
        rw [Nat.cast_sum]
  exact_mod_cast hreal

end HigherHarmonicYoung.AllRankActualBranchingDimension

end

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

open scoped BigOperators InnerProductSpace

namespace HigherYoungAllRankDistinctSignatureStabilizerIntertwiner

open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherHarmonicYoung.DeterminantVectors
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGelfandTsetlinCanonicalFibre
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRankBranching
open MetricCodes.Spherical.HigherHarmonicYoung.CrossGram
open MetricCodes.Spherical.HigherHarmonicYoung.IsotropicAmbientHighestLine
open MetricCodes.Spherical.HigherHarmonicYoung.MixedSignature
open MetricCodes.Spherical.HigherRepresentationGraph
open MetricCodes.Spherical.HigherYoungAmbientRootRotationDecomposition
open MetricCodes.Spherical.HigherYoungAllRankActualHighestKernelRigidity
open MetricCodes.Spherical.HigherYoungAllRankStabilizerHighestCyclicity
open MetricCodes.Spherical.HigherYoungArbitraryRankDominantHighestLinePreservation
open MetricCodes.Spherical.HigherYoungArbitraryRankOrthogonalRootHighestKernel
open MetricCodes.Spherical.HigherYoungCyclicHighestSchur
open MetricCodes.Spherical.HigherYoungMixedGapLieGram
open MetricCodes.Spherical.HigherYoungTwoRowLieIrreducibility

theorem rotationIntertwiner_complexCombination_eigen_of_signatures
    {r n k : ℕ} (mu nu : Fin (r + 1) → ℕ)
    (A : HarmonicYoungSpace (n := n) mu →ₗ[ℝ]
      HarmonicYoungSpace (n := n) nu)
    (hcomm : ∀ a b : Fin n,
      A.comp (youngAmbientRotation mu a b) =
        (youngAmbientRotation nu a b).comp A)
    (a b : Fin k → Fin n) (c : Fin k → ℂ) (z : ℂ)
    (p q : HarmonicYoungSpace (n := n) mu)
    (heigen :
      (∑ i : Fin k,
        c i • complexAmbientRotation (r := r) (a i) (b i)
          (youngComplexPair mu p q)) =
        z • youngComplexPair mu p q) :
    (∑ i : Fin k,
      c i • complexAmbientRotation (r := r) (a i) (b i)
        (youngComplexPair nu (A p) (A q))) =
      z • youngComplexPair nu (A p) (A q) := by
  rw [complexRotationCombination_youngComplexPair,
    complex_smul_youngComplexPair] at heigen ⊢
  have hreal :
      (∑ i : Fin k,
        ((c i).re • youngAmbientRotation mu (a i) (b i) p -
          (c i).im • youngAmbientRotation mu (a i) (b i) q)) =
        z.re • p - z.im • q := by
    apply Subtype.ext
    simpa using congrArg polynomialRealPart heigen
  have himag :
      (∑ i : Fin k,
        ((c i).im • youngAmbientRotation mu (a i) (b i) p +
          (c i).re • youngAmbientRotation mu (a i) (b i) q)) =
        z.im • p + z.re • q := by
    apply Subtype.ext
    simpa using congrArg polynomialImaginaryPart heigen
  have hArot (i : Fin k) (v : HarmonicYoungSpace (n := n) mu) :
      A (youngAmbientRotation mu (a i) (b i) v) =
        youngAmbientRotation nu (a i) (b i) (A v) :=
    LinearMap.congr_fun (hcomm (a i) (b i)) v
  have hrealA := congrArg A hreal
  have himagA := congrArg A himag
  simp only [map_sum, map_sub, map_add, map_smul, hArot]
    at hrealA himagA
  exact congrArg₂ (youngComplexPair nu) hrealA himagA

theorem youngComplexPair_mem_fullYoungComplexPolynomialSpan
    {r n : ℕ} (nu : Fin (r + 1) → ℕ)
    (p q : HarmonicYoungSpace (n := n) nu) :
    youngComplexPair nu p q ∈ fullYoungComplexPolynomialSpan nu := by
  unfold youngComplexPair fullYoungComplexPolynomialSpan polynomialComplexSpan
  apply (Submodule.span ℂ
    ((polynomialComplexification (r := r) (n := n)) ''
      (harmonicYoungSubmodule (n := n) nu : Set (PolynomialSpace r n)))).add_mem
  · exact Submodule.subset_span ⟨p, p.property, rfl⟩
  · exact (Submodule.span ℂ
      ((polynomialComplexification (r := r) (n := n)) ''
        (harmonicYoungSubmodule (n := n) nu : Set (PolynomialSpace r n)))).smul_mem
      Complex.I (Submodule.subset_span ⟨q, q.property, rfl⟩)

theorem rotationIntertwiner_complexRotation_eigen_of_signatures
    {r n : ℕ} (mu nu : Fin (r + 1) → ℕ)
    (A : HarmonicYoungSpace (n := n) mu →ₗ[ℝ]
      HarmonicYoungSpace (n := n) nu)
    (hcomm : ∀ a b : Fin n,
      A.comp (youngAmbientRotation mu a b) =
        (youngAmbientRotation nu a b).comp A)
    (a b : Fin n) (c z : ℂ)
    (p q : HarmonicYoungSpace (n := n) mu)
    (heigen :
      c • complexAmbientRotation (r := r) a b
          (youngComplexPair mu p q) =
        z • youngComplexPair mu p q) :
    c • complexAmbientRotation (r := r) a b
        (youngComplexPair nu (A p) (A q)) =
      z • youngComplexPair nu (A p) (A q) := by
  have h := rotationIntertwiner_complexCombination_eigen_of_signatures
    mu nu A hcomm (fun _ : Fin 1 => a) (fun _ : Fin 1 => b)
    (fun _ : Fin 1 => c) z p q (by
      simpa only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] using heigen)
  simpa only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] using h

def youngIntertwinerHighestPolynomial
    {r n : ℕ} (hn : 2 * (r + 1) ≤ n)
    (mu nu : Fin (r + 1) → ℕ) (hdom : Antitone mu)
    (A : HarmonicYoungSpace (n := n) mu →ₗ[ℝ]
      HarmonicYoungSpace (n := n) nu) :
    MvPolynomial (Fin ((r + 1) * n)) ℂ :=
  youngComplexPair nu
    (A (dominantHighestRealVector hn mu hdom))
    (A (dominantHighestImaginaryVector hn mu hdom))

theorem rotationIntertwiner_ambientCartan_dominantHighest_of_signatures
    {r n : ℕ} (hn : 2 * (r + 1) ≤ n)
    (mu nu : Fin (r + 1) → ℕ) (hdom : Antitone mu)
    (A : HarmonicYoungSpace (n := n) mu →ₗ[ℝ]
      HarmonicYoungSpace (n := n) nu)
    (hcomm : ∀ a b : Fin n,
      A.comp (youngAmbientRotation mu a b) =
        (youngAmbientRotation nu a b).comp A)
    (i : Fin (r + 1)) :
    ambientCartan hn i
        (youngIntertwinerHighestPolynomial hn mu nu hdom A) =
      ((2 * mu i : ℕ) : ℂ) •
        youngIntertwinerHighestPolynomial hn mu nu hdom A := by
  unfold youngIntertwinerHighestPolynomial
  rw [ambientCartan_eq_twice_I_complexRotation]
  change
    ((2 : ℂ) * Complex.I) •
      complexAmbientRotation (r := r)
        (oddCoordinate hn i) (evenCoordinate hn i)
        (youngComplexPair nu
          (A (dominantHighestRealVector hn mu hdom))
          (A (dominantHighestImaginaryVector hn mu hdom))) = _
  apply rotationIntertwiner_complexRotation_eigen_of_signatures
    mu nu A hcomm (oddCoordinate hn i) (evenCoordinate hn i)
    ((2 : ℂ) * Complex.I) ((2 * mu i : ℕ) : ℂ)
    (dominantHighestRealVector hn mu hdom)
    (dominantHighestImaginaryVector hn mu hdom)
  rw [youngComplexPair_dominantHighest]
  change
    (((2 : ℂ) * Complex.I) •
      complexAmbientRotation (r := r)
        (oddCoordinate hn i) (evenCoordinate hn i))
        (dominantHighestWeightWitness hn mu hdom).polynomial = _
  rw [← ambientCartan_eq_twice_I_complexRotation]
  exact ambientCartan_dominantHighestWeightWitness hn mu hdom i

theorem rotationIntertwiner_ambientPositiveRoot_zero_of_signatures
    {r n : ℕ} (hn : 2 * (r + 1) ≤ n)
    (mu nu : Fin (r + 1) → ℕ)
    (A : HarmonicYoungSpace (n := n) mu →ₗ[ℝ]
      HarmonicYoungSpace (n := n) nu)
    (hcomm : ∀ a b : Fin n,
      A.comp (youngAmbientRotation mu a b) =
        (youngAmbientRotation nu a b).comp A)
    (i j : Fin (r + 1))
    (p q : HarmonicYoungSpace (n := n) mu)
    (hroot : ambientPositiveRoot hn i j (youngComplexPair mu p q) = 0) :
    ambientPositiveRoot hn i j
        (youngComplexPair nu (A p) (A q)) = 0 := by
  rw [ambientPositiveRoot_eq_complexRotations] at hroot ⊢
  change
    complexAmbientRotation (r := r) (evenCoordinate hn i)
        (evenCoordinate hn j) (youngComplexPair nu (A p) (A q)) +
      complexAmbientRotation (r := r) (oddCoordinate hn i)
        (oddCoordinate hn j) (youngComplexPair nu (A p) (A q)) +
      Complex.I • complexAmbientRotation (r := r)
        (oddCoordinate hn i) (evenCoordinate hn j)
          (youngComplexPair nu (A p) (A q)) +
      Complex.I • complexAmbientRotation (r := r)
        (oddCoordinate hn j) (evenCoordinate hn i)
          (youngComplexPair nu (A p) (A q)) = 0
  have h := rotationIntertwiner_complexCombination_eigen_of_signatures
    mu nu A hcomm
    ![evenCoordinate hn i, oddCoordinate hn i,
      oddCoordinate hn i, oddCoordinate hn j]
    ![evenCoordinate hn j, oddCoordinate hn j,
      evenCoordinate hn j, evenCoordinate hn i]
    ![(1 : ℂ), 1, Complex.I, Complex.I] 0 p q (by
      simpa only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.cons_zero,
        Fin.cons_succ, Matrix.cons_val_zero, Matrix.cons_val_succ,
        one_smul, zero_smul, add_zero, zero_add, add_assoc,
        Derivation.add_apply, Derivation.smul_apply]
        using hroot)
  simpa only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.cons_zero,
    Fin.cons_succ, Matrix.cons_val_zero, Matrix.cons_val_succ,
    one_smul, zero_smul, add_zero, zero_add, add_assoc]
    using h

theorem rotationIntertwiner_ambientSumPositiveRoot_zero_of_signatures
    {r n : ℕ} (hn : 2 * (r + 1) ≤ n)
    (mu nu : Fin (r + 1) → ℕ)
    (A : HarmonicYoungSpace (n := n) mu →ₗ[ℝ]
      HarmonicYoungSpace (n := n) nu)
    (hcomm : ∀ a b : Fin n,
      A.comp (youngAmbientRotation mu a b) =
        (youngAmbientRotation nu a b).comp A)
    (i j : Fin (r + 1))
    (p q : HarmonicYoungSpace (n := n) mu)
    (hroot : ambientSumPositiveRoot hn i j
      (youngComplexPair mu p q) = 0) :
    ambientSumPositiveRoot hn i j
        (youngComplexPair nu (A p) (A q)) = 0 := by
  rw [ambientSumPositiveRoot_eq_complexRotations] at hroot ⊢
  change
    complexAmbientRotation (r := r) (evenCoordinate hn i)
        (evenCoordinate hn j) (youngComplexPair nu (A p) (A q)) -
      complexAmbientRotation (r := r) (oddCoordinate hn i)
        (oddCoordinate hn j) (youngComplexPair nu (A p) (A q)) +
      Complex.I • complexAmbientRotation (r := r)
        (evenCoordinate hn i) (oddCoordinate hn j)
          (youngComplexPair nu (A p) (A q)) +
      Complex.I • complexAmbientRotation (r := r)
        (oddCoordinate hn i) (evenCoordinate hn j)
          (youngComplexPair nu (A p) (A q)) = 0
  have h := rotationIntertwiner_complexCombination_eigen_of_signatures
    mu nu A hcomm
    ![evenCoordinate hn i, oddCoordinate hn i,
      evenCoordinate hn i, oddCoordinate hn i]
    ![evenCoordinate hn j, oddCoordinate hn j,
      oddCoordinate hn j, evenCoordinate hn j]
    ![(1 : ℂ), -1, Complex.I, Complex.I] 0 p q (by
      simpa only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.cons_zero,
        Fin.cons_succ, Matrix.cons_val_zero, Matrix.cons_val_succ,
        one_smul, neg_one_smul, zero_smul, add_zero,
        zero_add, sub_eq_add_neg, add_assoc, Derivation.add_apply,
        neg_apply, LinearMap.neg_apply, Derivation.neg_apply,
        Derivation.smul_apply] using hroot)
  simpa only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.cons_zero,
    Fin.cons_succ, Matrix.cons_val_zero, Matrix.cons_val_succ,
    one_smul, neg_one_smul, zero_smul, add_zero,
    zero_add, sub_eq_add_neg, add_assoc] using h

theorem rotationIntertwiner_ambientShortPositiveRoot_zero_of_signatures
    {r n : ℕ} (hn : 2 * (r + 1) ≤ n)
    (mu nu : Fin (r + 1) → ℕ)
    (A : HarmonicYoungSpace (n := n) mu →ₗ[ℝ]
      HarmonicYoungSpace (n := n) nu)
    (hcomm : ∀ a b : Fin n,
      A.comp (youngAmbientRotation mu a b) =
        (youngAmbientRotation nu a b).comp A)
    (i : Fin (r + 1)) (t : Fin n)
    (p q : HarmonicYoungSpace (n := n) mu)
    (hroot : ambientShortPositiveRoot hn i t
      (youngComplexPair mu p q) = 0) :
    ambientShortPositiveRoot hn i t
        (youngComplexPair nu (A p) (A q)) = 0 := by
  rw [ambientShortPositiveRoot_eq_complexRotations] at hroot ⊢
  change
    complexAmbientRotation (r := r) (evenCoordinate hn i) t
        (youngComplexPair nu (A p) (A q)) +
      Complex.I • complexAmbientRotation (r := r)
        (oddCoordinate hn i) t
          (youngComplexPair nu (A p) (A q)) = 0
  have h := rotationIntertwiner_complexCombination_eigen_of_signatures
    mu nu A hcomm
    ![evenCoordinate hn i, oddCoordinate hn i]
    ![t, t] ![(1 : ℂ), Complex.I] 0 p q (by
      simpa only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.cons_zero,
        Fin.cons_succ, Matrix.cons_val_zero, Matrix.cons_val_succ,
        one_smul, zero_smul, add_zero, zero_add, Derivation.add_apply,
        Derivation.smul_apply] using hroot)
  simpa only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.cons_zero,
    Fin.cons_succ, Matrix.cons_val_zero, Matrix.cons_val_succ,
    one_smul, zero_smul, add_zero, zero_add] using h

theorem rotationIntertwiner_positiveRoot_dominantHighest_of_signatures
    {r n : ℕ} (hn : 2 * (r + 1) ≤ n)
    (mu nu : Fin (r + 1) → ℕ) (hdom : Antitone mu)
    (A : HarmonicYoungSpace (n := n) mu →ₗ[ℝ]
      HarmonicYoungSpace (n := n) nu)
    (hcomm : ∀ a b : Fin n,
      A.comp (youngAmbientRotation mu a b) =
        (youngAmbientRotation nu a b).comp A)
    (α : OrthogonalPositiveRoot r n) :
    orthogonalPositiveRootDerivation hn α
      (youngIntertwinerHighestPolynomial hn mu nu hdom A) = 0 := by
  cases α with
  | difference i j hij =>
      apply rotationIntertwiner_ambientPositiveRoot_zero_of_signatures
        hn mu nu A hcomm i j
      rw [youngComplexPair_dominantHighest]
      exact ambientPositiveRoot_dominantHighestWeightWitness
        hn mu hdom i j hij
  | sum i j hij =>
      apply rotationIntertwiner_ambientSumPositiveRoot_zero_of_signatures
        hn mu nu A hcomm i j
      rw [youngComplexPair_dominantHighest]
      exact ambientSumPositiveRoot_dominantHighestWeightWitness
        hn mu hdom i j
  | short i t ht =>
      apply rotationIntertwiner_ambientShortPositiveRoot_zero_of_signatures
        hn mu nu A hcomm i t
      rw [youngComplexPair_dominantHighest]
      exact ambientShortPositiveRoot_dominantHighestWeightWitness
        hn mu hdom i t ht

theorem youngRotationIntertwiner_eq_zero_of_signature_ne_of_highest_and_cyclic
    {r n : ℕ} (hn : 2 * (r + 1) ≤ n)
    (mu nu : Fin (r + 1) → ℕ) (hmu : Antitone mu)
    (hne : mu ≠ nu)
    (A : HarmonicYoungSpace (n := n) mu →ₗ[ℝ]
      HarmonicYoungSpace (n := n) nu)
    (hcomm : ∀ a b : Fin n,
      A.comp (youngAmbientRotation mu a b) =
        (youngAmbientRotation nu a b).comp A)
    (hhighest : ∀ z ∈ fullYoungComplexPolynomialSpan (n := n) nu,
      (∀ α : OrthogonalPositiveRoot r n,
        orthogonalPositiveRootDerivation hn α z = 0) →
      z ∈ ambientIsotropicHighestSubmodule hn nu)
    (hcyclic : dominantHighestRotationWordSpan hn mu hmu = ⊤) :
    A = 0 := by
  classical
  let p := dominantHighestRealVector hn mu hmu
  let q := dominantHighestImaginaryVector hn mu hmu
  let f := youngIntertwinerHighestPolynomial hn mu nu hmu A
  have hfspan : f ∈ fullYoungComplexPolynomialSpan nu :=
    youngComplexPair_mem_fullYoungComplexPolynomialSpan nu (A p) (A q)
  have hfhighest : f ∈ ambientIsotropicHighestSubmodule hn nu :=
    hhighest f hfspan
      (rotationIntertwiner_positiveRoot_dominantHighest_of_signatures
        hn mu nu hmu A hcomm)
  obtain ⟨i, hi⟩ : ∃ i, mu i ≠ nu i :=
    not_forall.mp (fun h => hne (funext h))
  have hsource :=
    rotationIntertwiner_ambientCartan_dominantHighest_of_signatures
      hn mu nu hmu A hcomm i
  have htarget :=
    ((mem_ambientIsotropicHighestSubmodule hn nu f).mp hfhighest).2.2.1 i
  have hscalar :
      (((2 * mu i : ℕ) : ℂ) - ((2 * nu i : ℕ) : ℂ)) • f = 0 := by
    rw [sub_smul, ← hsource, ← htarget, sub_self]
  have hneNat : 2 * mu i ≠ 2 * nu i := by omega
  have hneComplex :
      (((2 * mu i : ℕ) : ℂ) - ((2 * nu i : ℕ) : ℂ)) ≠ 0 := by
    apply sub_ne_zero.mpr
    exact_mod_cast hneNat
  have hfzero : f = 0 := (smul_eq_zero.mp hscalar).resolve_left hneComplex
  have hpair : A p = 0 ∧ A q = 0 :=
    (youngComplexPair_eq_zero_iff nu (A p) (A q)).mp hfzero
  have hword (v : HarmonicYoungSpace (n := n) mu)
      (hv : A v = 0) :
      operatorWordSpan (youngRotationFamily mu) v ≤ LinearMap.ker A := by
    rw [operatorWordSpan, Submodule.span_le]
    rintro _ ⟨word, rfl⟩
    induction word generalizing v with
    | nil => exact hv
    | cons ab rest ih =>
        apply ih (youngRotationFamily mu ab v)
        have hrot := LinearMap.congr_fun (hcomm ab.1 ab.2) v
        change A (youngRotationFamily mu ab v) =
          youngRotationFamily nu ab (A v) at hrot
        rw [hrot, hv, map_zero]
  have hker : LinearMap.ker A = ⊤ := by
    apply top_unique
    rw [← hcyclic]
    exact sup_le (hword p hpair.1) (hword q hpair.2)
  exact LinearMap.ker_eq_top.mp hker

private theorem actualPositiveRootHighestRigidity_metriccodes2_459a111e
    {r n : ℕ} (hn : 2 * (r + 1) ≤ n)
    (hstable : 2 * (r + 1) + 2 ≤ n)
    (lam : Fin (r + 1) → ℕ)
    {f : MvPolynomial (Fin ((r + 1) * n)) ℂ}
    (hf : f ∈ fullYoungComplexPolynomialSpan (n := n) lam)
    (hroots : ∀ α : OrthogonalPositiveRoot r n,
      orthogonalPositiveRootDerivation hn α f = 0) :
    f ∈ ambientIsotropicHighestSubmodule hn lam :=
  mem_ambientIsotropicHighestSubmodule_of_positiveRootKernel
    hn hstable lam hf hroots

theorem youngRotationIntertwiner_eq_zero_of_signature_ne
    {r n : ℕ} (hstable : 2 * (r + 1) + 2 ≤ n)
    (mu nu : Fin (r + 1) → ℕ) (hmu : Antitone mu)
    (hne : mu ≠ nu)
    (A : HarmonicYoungSpace (n := n) mu →ₗ[ℝ]
      HarmonicYoungSpace (n := n) nu)
    (hcomm : ∀ a b : Fin n,
      A.comp (youngAmbientRotation mu a b) =
        (youngAmbientRotation nu a b).comp A) :
    A = 0 := by
  have hn : 2 * (r + 1) ≤ n := by omega
  apply youngRotationIntertwiner_eq_zero_of_signature_ne_of_highest_and_cyclic
    hn mu nu hmu hne A hcomm
  · intro z hz hroots
    exact actualPositiveRootHighestRigidity_metriccodes2_459a111e hn hstable nu hz hroots
  · apply dominantHighestRotationWordSpan_eq_top_of_orthogonalPositiveRootHighestRigidity
      hn mu hmu
    intro z hz hroots
    exact actualPositiveRootHighestRigidity_metriccodes2_459a111e hn hstable mu hz hroots

theorem canonicalGelfandTsetlinFibre_crossGram_rotation_intertwine
    {r n : ℕ} (lam : Fin (r + 2) → ℕ)
    (mu nu : Fin (r + 1) → ℕ)
    (hmu : Interlaces lam mu) (hnu : Interlaces lam nu)
    (hmuGram : PositiveGelfandTsetlinFischerGram
      (n := n) lam mu hmu)
    (hnuGram : PositiveGelfandTsetlinFischerGram
      (n := n) lam nu hnu)
    (a b : Fin n) :
    (((canonicalGelfandTsetlinFibre lam nu hnu hnuGram).toLinearMap.adjoint.comp
        (canonicalGelfandTsetlinFibre lam mu hmu hmuGram).toLinearMap).comp
          (youngAmbientRotation mu a b)) =
      (youngAmbientRotation nu a b).comp
        ((canonicalGelfandTsetlinFibre lam nu hnu hnuGram).toLinearMap.adjoint.comp
          (canonicalGelfandTsetlinFibre lam mu hmu hmuGram).toLinearMap) := by
  exact crossGram_intertwines_of_skew
    (canonicalGelfandTsetlinFibre lam nu hnu hnuGram).toLinearMap
    (canonicalGelfandTsetlinFibre lam mu hmu hmuGram).toLinearMap
    (youngAmbientRotation nu a b)
    (youngAmbientRotation mu a b)
    (youngAmbientRotation lam a.castSucc b.castSucc)
    (youngAmbientRotation_adjoint nu a b)
    (youngAmbientRotation_adjoint lam a.castSucc b.castSucc)
    (canonicalGelfandTsetlinFibre_rotation_intertwine
      lam nu hnu hnuGram a b)
    (canonicalGelfandTsetlinFibre_rotation_intertwine
      lam mu hmu hmuGram a b)

theorem canonicalGelfandTsetlinFibre_inner_eq_zero_of_signature_ne
    {r n : ℕ} (hstable : 2 * (r + 1) + 2 ≤ n)
    (lam : Fin (r + 2) → ℕ)
    (mu nu : Fin (r + 1) → ℕ)
    (hmu : Interlaces lam mu) (hnu : Interlaces lam nu)
    (hmuGram : PositiveGelfandTsetlinFischerGram
      (n := n) lam mu hmu)
    (hnuGram : PositiveGelfandTsetlinFischerGram
      (n := n) lam nu hnu)
    (hne : mu ≠ nu)
    (p : HarmonicYoungSpace (n := n) mu)
    (q : HarmonicYoungSpace (n := n) nu) :
    ⟪canonicalGelfandTsetlinFibre lam mu hmu hmuGram p,
      canonicalGelfandTsetlinFibre lam nu hnu hnuGram q⟫_ℝ = 0 := by
  let A :=
    (canonicalGelfandTsetlinFibre lam nu hnu hnuGram).toLinearMap.adjoint.comp
      (canonicalGelfandTsetlinFibre lam mu hmu hmuGram).toLinearMap
  have hzero : A = 0 :=
    youngRotationIntertwiner_eq_zero_of_signature_ne hstable mu nu
      (interlaces_antitone_stabilizer hmu) hne A
      (canonicalGelfandTsetlinFibre_crossGram_rotation_intertwine
        lam mu nu hmu hnu hmuGram hnuGram)
  calc
    ⟪canonicalGelfandTsetlinFibre lam mu hmu hmuGram p,
      canonicalGelfandTsetlinFibre lam nu hnu hnuGram q⟫_ℝ =
      ⟪A p, q⟫_ℝ := by
        change
          ⟪canonicalGelfandTsetlinFibre lam mu hmu hmuGram p,
            canonicalGelfandTsetlinFibre lam nu hnu hnuGram q⟫_ℝ =
          ⟪(canonicalGelfandTsetlinFibre lam nu hnu hnuGram).toLinearMap.adjoint
            (canonicalGelfandTsetlinFibre lam mu hmu hmuGram p), q⟫_ℝ
        exact (LinearMap.adjoint_inner_left
          (canonicalGelfandTsetlinFibre lam nu hnu hnuGram).toLinearMap
          q (canonicalGelfandTsetlinFibre lam mu hmu hmuGram p)).symm
    _ = 0 := by
      rw [hzero, LinearMap.zero_apply, young_inner_eq_polynomialInner]
      rw [SpherePacking.Fischer.polynomialInner_comm]
      exact SpherePacking.fischer_polynomialInner_zero_right _ _

end HigherYoungAllRankDistinctSignatureStabilizerIntertwiner

end

noncomputable section

set_option autoImplicit false

open scoped BigOperators InnerProductSpace

namespace HigherHarmonicYoung.AllRankOrthogonalBranchCompleteness

variable {ι : Type*} [Fintype ι]
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V]

variable {E : ι → Type*}
  [∀ i, NormedAddCommGroup (E i)]
  [∀ i, InnerProductSpace ℝ (E i)]
  [∀ i, FiniteDimensional ℝ (E i)]

def orthogonalBranchSum (f : (i : ι) → E i →ₗᵢ[ℝ] V) :
    ((i : ι) → E i) →ₗ[ℝ] V := by
  classical
  exact LinearMap.lsum ℝ E ℝ (fun i => (f i).toLinearMap)

@[simp] theorem orthogonalBranchSum_apply
    (f : (i : ι) → E i →ₗᵢ[ℝ] V) (x : (i : ι) → E i) :
    orthogonalBranchSum f x = ∑ i, f i (x i) := by
  simp [orthogonalBranchSum, LinearMap.lsum_apply]

theorem orthogonalBranchSum_range
    (f : (i : ι) → E i →ₗᵢ[ℝ] V) :
    LinearMap.range (orthogonalBranchSum f) =
      ⨆ i, LinearMap.range (f i).toLinearMap := by
  classical
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    rw [orthogonalBranchSum_apply]
    apply Submodule.sum_mem
    intro i _
    exact (le_iSup
      (fun j => LinearMap.range (f j).toLinearMap) i)
      ⟨x i, rfl⟩
  · apply iSup_le
    intro i
    rintro _ ⟨x, rfl⟩
    refine ⟨Pi.single i x, ?_⟩
    exact LinearMap.lsum_piSingle ℝ E ℝ
      (fun j => (f j).toLinearMap) i x

theorem orthogonalBranchSum_injective
    (f : (i : ι) → E i →ₗᵢ[ℝ] V)
    (horth : ∀ i j : ι, i ≠ j →
      ∀ p : E i, ∀ q : E j, ⟪f i p, f j q⟫_ℝ = 0) :
    Function.Injective (orthogonalBranchSum f) := by
  classical
  intro x y heq
  let z : (i : ι) → E i := x - y
  have hz : orthogonalBranchSum f z = 0 := by
    dsimp [z]
    rw [map_sub, heq, sub_self]
  apply funext
  intro i
  have hsingle :
      (∑ j : ι, ⟪f i (z i), f j (z j)⟫_ℝ) =
        ⟪f i (z i), f i (z i)⟫_ℝ := by
    apply Finset.sum_eq_single i
    · intro j _ hji
      exact horth i j (Ne.symm hji) (z i) (z j)
    · simp
  have hinner : ⟪f i (z i), f i (z i)⟫_ℝ = 0 := by
    calc
      ⟪f i (z i), f i (z i)⟫_ℝ =
          ∑ j : ι, ⟪f i (z i), f j (z j)⟫_ℝ := hsingle.symm
      _ = ⟪f i (z i), orthogonalBranchSum f z⟫_ℝ := by
        rw [orthogonalBranchSum_apply, inner_sum]
      _ = 0 := by rw [hz, inner_zero_right]
  have hzi : z i = 0 := (inner_self_eq_zero (𝕜 := ℝ)).mp <| by
    calc
      ⟪z i, z i⟫_ℝ = ⟪f i (z i), f i (z i)⟫_ℝ :=
        ((f i).inner_map_map (z i) (z i)).symm
      _ = 0 := hinner
  change x i - y i = 0 at hzi
  exact sub_eq_zero.mp hzi

theorem orthogonalBranch_iSup_range_eq_top
    (f : (i : ι) → E i →ₗᵢ[ℝ] V)
    (horth : ∀ i j : ι, i ≠ j →
      ∀ p : E i, ∀ q : E j, ⟪f i p, f j q⟫_ℝ = 0)
    (hdim : Module.finrank ℝ V =
      ∑ i : ι, Module.finrank ℝ (E i)) :
    (⨆ i, LinearMap.range (f i).toLinearMap) =
      (⊤ : Submodule ℝ V) := by
  rw [← orthogonalBranchSum_range]
  apply Submodule.eq_top_of_finrank_eq
  calc
    Module.finrank ℝ (LinearMap.range (orthogonalBranchSum f)) =
        Module.finrank ℝ ((i : ι) → E i) :=
      LinearMap.finrank_range_of_inj
        (orthogonalBranchSum_injective f horth)
    _ = ∑ i : ι, Module.finrank ℝ (E i) :=
      Module.finrank_pi_fintype ℝ
    _ = Module.finrank ℝ V := hdim.symm

theorem orthogonalBranch_family
    (f : (i : ι) → E i →ₗᵢ[ℝ] V)
    (horth : ∀ i j : ι, i ≠ j →
      ∀ p : E i, ∀ q : E j, ⟪f i p, f j q⟫_ℝ = 0) :
    OrthogonalFamily ℝ
      (fun i => LinearMap.range (f i).toLinearMap)
      (fun i => (LinearMap.range (f i).toLinearMap).subtypeₗᵢ) := by
  apply OrthogonalFamily.of_pairwise
  intro i j hij
  apply Submodule.isOrtho_iff_inner_eq.mpr
  rintro _ ⟨p, rfl⟩ _ ⟨q, rfl⟩
  exact horth i j hij p q

theorem orthogonalBranch_sum_projection
    (f : (i : ι) → E i →ₗᵢ[ℝ] V)
    (horth : ∀ i j : ι, i ≠ j →
      ∀ p : E i, ∀ q : E j, ⟪f i p, f j q⟫_ℝ = 0)
    (hdim : Module.finrank ℝ V =
      ∑ i : ι, Module.finrank ℝ (E i))
    (x : V) :
    (∑ i : ι, (LinearMap.range (f i).toLinearMap).starProjection x) = x := by
  apply (orthogonalBranch_family f horth).sum_projection_of_mem_iSup
  rw [orthogonalBranch_iSup_range_eq_top f horth hdim]
  trivial

theorem orthogonalBranch_mem_range_iff
    (f : (i : ι) → E i →ₗᵢ[ℝ] V)
    (horth : ∀ i j : ι, i ≠ j →
      ∀ p : E i, ∀ q : E j, ⟪f i p, f j q⟫_ℝ = 0)
    (hdim : Module.finrank ℝ V =
      ∑ i : ι, Module.finrank ℝ (E i))
    (i : ι) (x : V) :
    x ∈ LinearMap.range (f i).toLinearMap ↔
      ∀ j : ι, j ≠ i → ∀ y : E j, ⟪x, f j y⟫_ℝ = 0 := by
  classical
  constructor
  · rintro ⟨p, rfl⟩ j hji y
    exact horth i j (Ne.symm hji) p y
  · intro hx
    have hzero : ∀ j : ι, j ≠ i →
        (LinearMap.range (f j).toLinearMap).starProjection x = 0 := by
      intro j hji
      apply (Submodule.starProjection_apply_eq_zero_iff
        (LinearMap.range (f j).toLinearMap)).mpr
      apply ((LinearMap.range (f j).toLinearMap).mem_orthogonal' x).mpr
      rintro _ ⟨y, rfl⟩
      exact hx j hji y
    have hsum := orthogonalBranch_sum_projection f horth hdim x
    have hsingle :
        (∑ j : ι,
          (LinearMap.range (f j).toLinearMap).starProjection x) =
          (LinearMap.range (f i).toLinearMap).starProjection x := by
      apply Finset.sum_eq_single i
      · intro j _ hji
        exact hzero j hji
      · simp
    rw [hsingle] at hsum
    rw [← hsum]
    exact Submodule.starProjection_apply_mem _ x

theorem orthogonalBranch_mem_range_of_orthogonal
    (f : (i : ι) → E i →ₗᵢ[ℝ] V)
    (horth : ∀ i j : ι, i ≠ j →
      ∀ p : E i, ∀ q : E j, ⟪f i p, f j q⟫_ℝ = 0)
    (hdim : Module.finrank ℝ V =
      ∑ i : ι, Module.finrank ℝ (E i))
    (i : ι) (x : V)
    (hx : ∀ j : ι, j ≠ i → ∀ y : E j, ⟪x, f j y⟫_ℝ = 0) :
    x ∈ LinearMap.range (f i).toLinearMap :=
  (orthogonalBranch_mem_range_iff f horth hdim i x).mpr hx

end HigherHarmonicYoung.AllRankOrthogonalBranchCompleteness

end

section

set_option autoImplicit false

namespace HigherYoungAllRankWeylBranchingRowDifference

def adjacentRowDifference {R : Type*} [CommRing R] {r : ℕ}
    (M : Matrix (Fin (r + 1)) (Fin (r + 1)) R) :
    Matrix (Fin (r + 1)) (Fin (r + 1)) R :=
  fun i j =>
    Fin.lastCases (M (Fin.last r) j)
      (fun k : Fin r => M k.castSucc j - M k.succ j) i

@[simp] theorem adjacentRowDifference_castSucc
    {R : Type*} [CommRing R] {r : ℕ}
    (M : Matrix (Fin (r + 1)) (Fin (r + 1)) R)
    (i : Fin r) (j : Fin (r + 1)) :
    adjacentRowDifference M i.castSucc j =
      M i.castSucc j - M i.succ j := by
  simp [adjacentRowDifference]

@[simp] theorem adjacentRowDifference_last
    {R : Type*} [CommRing R] {r : ℕ}
    (M : Matrix (Fin (r + 1)) (Fin (r + 1)) R)
    (j : Fin (r + 1)) :
    adjacentRowDifference M (Fin.last r) j = M (Fin.last r) j := by
  simp [adjacentRowDifference]

theorem det_adjacentRowDifference {R : Type*} [CommRing R] {r : ℕ}
    (M : Matrix (Fin (r + 1)) (Fin (r + 1)) R) :
    (adjacentRowDifference M).det = M.det := by
  let e : Equiv.Perm (Fin (r + 1)) := Fin.revPerm
  have hdet : (M.submatrix e e).det =
      ((adjacentRowDifference M).submatrix e e).det := by
    apply Matrix.det_eq_of_forall_row_eq_smul_add_pred
      (fun _ : Fin r => (1 : R))
    · intro j
      simp [adjacentRowDifference, e]
    · intro i j
      change M (Fin.rev i.succ) (Fin.rev j) =
        adjacentRowDifference M (Fin.rev i.succ) (Fin.rev j) +
          1 * M (Fin.rev i.castSucc) (Fin.rev j)
      rw [Fin.rev_succ, Fin.rev_castSucc]
      simp [adjacentRowDifference]
  simpa [e] using hdet.symm

end HigherYoungAllRankWeylBranchingRowDifference

namespace HigherHarmonicYoung.BranchingDimension

def branchLower {r : ℕ} (lam : Fin (r + 1) → ℕ)
    (i : Fin (r + 1)) : ℕ :=
  Fin.lastCases 0 (fun j : Fin r => lam j.succ) i

@[simp] theorem branchLower_castSucc {r : ℕ}
    (lam : Fin (r + 1) → ℕ) (i : Fin r) :
    branchLower lam i.castSucc = lam i.succ := by
  simp [branchLower]

@[simp] theorem branchLower_last {r : ℕ}
    (lam : Fin (r + 1) → ℕ) :
    branchLower lam (Fin.last r) = 0 := by
  simp [branchLower]

def fullBranchWeightProductEquiv {r : ℕ}
    (lam : Fin (r + 1) → ℕ) :
    FullBranchWeight lam ≃
      (∀ i : Fin (r + 1),
        {x : Fin (lam i + 1) // branchLower lam i ≤ x.val}) where
  toFun mu i := ⟨mu.val i, by
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp
    · simpa using mu.property j⟩
  invFun x := ⟨fun i => (x i).val, by
    intro i
    simpa using (x i.castSucc).property⟩
  left_inv mu := by
    apply Subtype.ext
    rfl
  right_inv x := by
    funext i
    apply Subtype.ext
    rfl

end HigherHarmonicYoung.BranchingDimension

end

noncomputable section

set_option autoImplicit false

open scoped BigOperators

namespace HigherYoungAllRankWeylBranchingDeterminantSum

open MetricCodes.Spherical.HigherHarmonicYoung.BranchingDimension
open MetricCodes.Spherical.HigherWeylBinomialDeterminant
open MetricCodes.Spherical.HigherYoungAllRankWeylBranchingRowDifference

theorem det_rowSum_eq_sum_det
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {R : Type*} [CommRing R]
    {κ : ι → Type*} [∀ i, Fintype (κ i)]
    (row : ∀ i, κ i → ι → R) :
    Matrix.det (fun i j => ∑ a : κ i, row i a j) =
      ∑ a : (∀ i, κ i),
        Matrix.det (fun i j => row i (a i) j) := by
  change Matrix.detRowAlternating (fun i j => ∑ a : κ i, row i a j) =
    ∑ a : (∀ i, κ i), Matrix.detRowAlternating (fun i j => row i (a i) j)
  have hrows :
      (fun i => ∑ a : κ i, row i a) =
        (fun i j => ∑ a : κ i, row i a j) := by
    funext i j
    simp
  rw [← hrows]
  exact
    (Matrix.detRowAlternating : (ι → R) [⋀^ι]→ₗ[R] R).toMultilinearMap.map_sum row

theorem sum_det_eq_det_rowSum
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {R : Type*} [CommRing R]
    {κ : ι → Type*} [∀ i, Fintype (κ i)]
    (row : ∀ i, κ i → ι → R) :
    (∑ a : (∀ i, κ i),
        Matrix.det (fun i j => row i (a i) j)) =
      Matrix.det (fun i j => ∑ a : κ i, row i a j) :=
  (det_rowSum_eq_sum_det row).symm

def branchJacobiTrudiRow {r : ℕ} (n : ℕ)
    (lam : Fin (r + 1) → ℕ) (i : Fin (r + 1))
    (x : {a : Fin (lam i + 1) // branchLower lam i ≤ a.val})
    (j : Fin (r + 1)) : ℤ :=
  orthogonalCompleteSymmetricCoefficient n
      ((x.val.val : ℤ) - (i.val : ℤ) + (j.val : ℤ)) -
    orthogonalCompleteSymmetricCoefficient n
      ((x.val.val : ℤ) - (i.val : ℤ) - (j.val : ℤ) - 2)

theorem sum_orthogonalJacobiTrudiDimension_eq_det_branchRowSum
    {r n : ℕ} (lam : Fin (r + 1) → ℕ) :
    (∑ mu : FullBranchWeight lam,
      orthogonalJacobiTrudiDimension n (fullBranchSignature mu)) =
      Matrix.det (fun i j =>
        ∑ x : {a : Fin (lam i + 1) // branchLower lam i ≤ a.val},
          branchJacobiTrudiRow n lam i x j) := by
  classical
  let row : ∀ i : Fin (r + 1),
      {a : Fin (lam i + 1) // branchLower lam i ≤ a.val} →
        Fin (r + 1) → ℤ :=
    branchJacobiTrudiRow n lam
  calc
    (∑ mu : FullBranchWeight lam,
        orthogonalJacobiTrudiDimension n (fullBranchSignature mu)) =
      ∑ x : (∀ i : Fin (r + 1),
          {a : Fin (lam i + 1) // branchLower lam i ≤ a.val}),
        Matrix.det (fun i j => row i (x i) j) := by
      rw [← (fullBranchWeightProductEquiv lam).sum_comp]
      apply Finset.sum_congr rfl
      intro mu _
      unfold orthogonalJacobiTrudiDimension orthogonalJacobiTrudiMatrix
      congr 1
    _ = Matrix.det (fun i j => ∑ x, row i x j) :=
      sum_det_eq_det_rowSum row
    _ = _ := rfl

theorem orthogonalJacobiTrudiDimension_eq_branchSum_of_rowSum
    {r n : ℕ} (lam : Fin (r + 1) → ℕ)
    (hrow : ∀ (i j : Fin (r + 1)),
      (∑ x : {a : Fin (lam i + 1) // branchLower lam i ≤ a.val},
        branchJacobiTrudiRow (n - 1) lam i x j) =
        adjacentRowDifference (orthogonalJacobiTrudiMatrix n lam) i j) :
    orthogonalJacobiTrudiDimension n lam =
      ∑ mu : FullBranchWeight lam,
        orthogonalJacobiTrudiDimension (n - 1)
          (fullBranchSignature mu) := by
  calc
    orthogonalJacobiTrudiDimension n lam =
        Matrix.det (adjacentRowDifference
          (orthogonalJacobiTrudiMatrix n lam)) := by
      exact (det_adjacentRowDifference
        (orthogonalJacobiTrudiMatrix n lam)).symm
    _ = Matrix.det (fun i j =>
        ∑ x : {a : Fin (lam i + 1) // branchLower lam i ≤ a.val},
          branchJacobiTrudiRow (n - 1) lam i x j) := by
      congr 1
      funext i j
      exact (hrow i j).symm
    _ = _ :=
      (sum_orthogonalJacobiTrudiDimension_eq_det_branchRowSum
        (n := n - 1) lam).symm

end HigherYoungAllRankWeylBranchingDeterminantSum

namespace HigherYoungOrthogonalBranchCompleteCoefficient

open MetricCodes.Spherical.HigherWeylBinomialDeterminant

theorem orthogonalCompleteSymmetricCoefficient_dimension_sub
    {n : ℕ} (hn : 2 ≤ n) (k : ℤ) :
    orthogonalCompleteSymmetricCoefficient n k -
        orthogonalCompleteSymmetricCoefficient n (k - 1) =
      orthogonalCompleteSymmetricCoefficient (n - 1) k := by
  by_cases hk : 0 ≤ k
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hk
    cases m with
    | zero =>
        simp [orthogonalCompleteSymmetricCoefficient]
    | succ m =>
        have hprev : ((m + 1 : ℕ) : ℤ) - 1 = (m : ℤ) := by omega
        rw [hprev, orthogonalCompleteSymmetricCoefficient_nat,
          orthogonalCompleteSymmetricCoefficient_nat,
          orthogonalCompleteSymmetricCoefficient_nat]
        have hfirst : n + (m + 1) - 1 = n + m := by omega
        have hthird : n - 1 + (m + 1) - 1 = n + m - 1 := by omega
        rw [hfirst, hthird]
        have hpascal := Nat.choose_succ_succ (n + m - 1) m
        have htop : n + m - 1 + 1 = n + m := by omega
        have hpascal' :
            ((n + m).choose (m + 1) : ℤ) =
              ((n + m - 1).choose m : ℤ) +
                ((n + m - 1).choose (m + 1) : ℤ) := by
          exact_mod_cast (show
            (n + m).choose (m + 1) =
              (n + m - 1).choose m +
                (n + m - 1).choose (m + 1) by
            simpa [Nat.succ_eq_add_one, htop] using hpascal)
        omega
  · have hkneg : k < 0 := lt_of_not_ge hk
    have hkprev : k - 1 < 0 := by omega
    rw [orthogonalCompleteSymmetricCoefficient_of_neg n hkneg,
      orthogonalCompleteSymmetricCoefficient_of_neg n hkprev,
      orthogonalCompleteSymmetricCoefficient_of_neg (n - 1) hkneg]
    rfl

theorem orthogonalCompleteSymmetricCoefficient_dimension_sum_range
    {n : ℕ} (hn : 2 ≤ n) (a : ℤ) (q : ℕ) :
    (∑ j ∈ Finset.range q,
      orthogonalCompleteSymmetricCoefficient (n - 1) (a + (j : ℤ))) =
      orthogonalCompleteSymmetricCoefficient n (a + (q : ℤ) - 1) -
        orthogonalCompleteSymmetricCoefficient n (a - 1) := by
  induction q with
  | zero => simp
  | succ q ih =>
      rw [Finset.sum_range_succ, ih]
      have hstep := orthogonalCompleteSymmetricCoefficient_dimension_sub
        hn (a + (q : ℤ))
      push_cast
      have hnext : a + ((q : ℤ) + 1) - 1 = a + (q : ℤ) := by omega
      rw [hnext]
      omega

theorem orthogonalCompleteSymmetricCoefficient_dimension_sum_range_add
    {n : ℕ} (hn : 2 ≤ n) (shift : ℤ) (q : ℕ) :
    (∑ j ∈ Finset.range q,
      orthogonalCompleteSymmetricCoefficient (n - 1) ((j : ℤ) + shift)) =
      orthogonalCompleteSymmetricCoefficient n ((q : ℤ) + shift - 1) -
        orthogonalCompleteSymmetricCoefficient n (shift - 1) := by
  simpa [add_comm] using
    orthogonalCompleteSymmetricCoefficient_dimension_sum_range hn shift q

theorem orthogonalCompleteSymmetricCoefficient_dimension_sum_Icc
    {n : ℕ} (hn : 2 ≤ n) {L U : ℕ} (hLU : L ≤ U) (shift : ℤ) :
    (∑ k ∈ Finset.Icc L U,
      orthogonalCompleteSymmetricCoefficient (n - 1) ((k : ℤ) + shift)) =
      orthogonalCompleteSymmetricCoefficient n ((U : ℤ) + shift) -
        orthogonalCompleteSymmetricCoefficient n (((L : ℤ) - 1) + shift) := by
  rw [← Finset.Ico_add_one_right_eq_Icc]
  rw [Finset.sum_Ico_eq_sub _ (show L ≤ U + 1 by omega)]
  rw [orthogonalCompleteSymmetricCoefficient_dimension_sum_range_add hn shift
    (U + 1),
    orthogonalCompleteSymmetricCoefficient_dimension_sum_range_add hn shift L]
  push_cast
  have hupper : (U : ℤ) + 1 + shift - 1 = (U : ℤ) + shift := by omega
  have hlower : (L : ℤ) + shift - 1 = ((L : ℤ) - 1) + shift := by omega
  rw [hupper, hlower]
  ring

theorem orthogonalCompleteSymmetricCoefficient_dimension_sum_subtype
    {n : ℕ} (hn : 2 ≤ n) {L U : ℕ} (hLU : L ≤ U) (shift : ℤ) :
    (∑ k : {k : Fin (U + 1) // L ≤ k.val},
      orthogonalCompleteSymmetricCoefficient (n - 1)
        ((k.val.val : ℤ) + shift)) =
      orthogonalCompleteSymmetricCoefficient n ((U : ℤ) + shift) -
        orthogonalCompleteSymmetricCoefficient n (((L : ℤ) - 1) + shift) := by
  classical
  let branchIndex (k : ℕ) (hk : k ∈ Finset.Icc L U) :
      {j : Fin (U + 1) // L ≤ j.val} :=
    ⟨⟨k, by have h := (Finset.mem_Icc.mp hk).2; omega⟩,
      (Finset.mem_Icc.mp hk).1⟩
  have hindex :
      (∑ k ∈ Finset.Icc L U,
        orthogonalCompleteSymmetricCoefficient (n - 1)
          ((k : ℤ) + shift)) =
        ∑ k : {k : Fin (U + 1) // L ≤ k.val},
          orthogonalCompleteSymmetricCoefficient (n - 1)
            ((k.val.val : ℤ) + shift) := by
    apply Finset.sum_bij branchIndex
    · intro k hk
      exact Finset.mem_univ _
    · intro k₁ hk₁ k₂ hk₂ heq
      exact congrArg (fun j : {j : Fin (U + 1) // L ≤ j.val} => j.val.val) heq
    · intro k hk
      have hmem : k.val.val ∈ Finset.Icc L U := by
        apply Finset.mem_Icc.mpr
        exact ⟨k.property, by have h := k.val.isLt; omega⟩
      refine ⟨k.val.val, hmem, ?_⟩
      apply Subtype.ext
      apply Fin.ext
      rfl
    · intro k hk
      rfl
  rw [← hindex]
  exact orthogonalCompleteSymmetricCoefficient_dimension_sum_Icc hn hLU shift

end HigherYoungOrthogonalBranchCompleteCoefficient

end

noncomputable section

set_option autoImplicit false

open scoped BigOperators InnerProductSpace

namespace HigherHarmonicYoung.AllRankWeylBranchingRecurrence

open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherHarmonicYoung.BranchingDimension
open MetricCodes.Spherical.HigherYoungAllRankWeylBranchingDeterminantSum
open MetricCodes.Spherical.HigherYoungAllRankWeylBranchingRowDifference
open MetricCodes.Spherical.HigherYoungOrthogonalBranchCompleteCoefficient
open MetricCodes.Spherical.HigherWeylAllRankJacobiTrudiWeylEvaluation
open MetricCodes.Spherical.HigherWeylBinomialDeterminant
open MetricCodes.Spherical.HigherHierarchy

abbrev OrthogonalBranchCoordinate {r : ℕ}
    (lam : Fin (r + 1) → ℕ) (i : Fin (r + 1)) :=
  {a : Fin (lam i + 1) // branchLower lam i ≤ a.val}

def orthogonalBranchRow {r : ℕ} (n : ℕ)
    (lam : Fin (r + 1) → ℕ)
    (i : Fin (r + 1)) (a : OrthogonalBranchCoordinate lam i)
    (j : Fin (r + 1)) : ℤ :=
  orthogonalCompleteSymmetricCoefficient (n - 1)
      ((a.val.val : ℤ) - (i.val : ℤ) + (j.val : ℤ)) -
    orthogonalCompleteSymmetricCoefficient (n - 1)
      ((a.val.val : ℤ) - (i.val : ℤ) - (j.val : ℤ) - 2)

theorem branchLower_le_of_antitone {r : ℕ}
    (lam : Fin (r + 1) → ℕ) (hdom : Antitone lam)
    (i : Fin (r + 1)) : branchLower lam i ≤ lam i := by
  refine Fin.lastCases ?_ (fun k => ?_) i
  · simp
  · simpa using hdom (Fin.castSucc_le_succ k)

theorem orthogonalBranchRows_eq_adjacentRowDifference_of_interval
    {r n : ℕ} (lam : Fin (r + 1) → ℕ) (hdom : Antitone lam)
    (hinterval : ∀ (L U : ℕ), L ≤ U → ∀ shift : ℤ,
      (∑ a : {k : Fin (U + 1) // L ≤ k.val},
        orthogonalCompleteSymmetricCoefficient (n - 1)
          ((a.val.val : ℤ) + shift)) =
        orthogonalCompleteSymmetricCoefficient n
            ((U : ℤ) + shift) -
          orthogonalCompleteSymmetricCoefficient n
            (((L : ℤ) - 1) + shift)) :
    (fun i j =>
      ∑ a : OrthogonalBranchCoordinate lam i,
        orthogonalBranchRow n lam i a j) =
      adjacentRowDifference (orthogonalJacobiTrudiMatrix n lam) := by
  classical
  funext i j
  have hsum (shift : ℤ) :
      (∑ a : OrthogonalBranchCoordinate lam i,
        orthogonalCompleteSymmetricCoefficient (n - 1)
          ((a.val.val : ℤ) + shift)) =
        orthogonalCompleteSymmetricCoefficient n
            ((lam i : ℤ) + shift) -
          orthogonalCompleteSymmetricCoefficient n
            (((branchLower lam i : ℤ) - 1) + shift) :=
    hinterval (branchLower lam i) (lam i)
      (branchLower_le_of_antitone lam hdom i) shift
  have hfirst (a : OrthogonalBranchCoordinate lam i) :
      (a.val.val : ℤ) - (i.val : ℤ) + (j.val : ℤ) =
        (a.val.val : ℤ) + (-(i.val : ℤ) + (j.val : ℤ)) := by omega
  have hsecond (a : OrthogonalBranchCoordinate lam i) :
      (a.val.val : ℤ) - (i.val : ℤ) - (j.val : ℤ) - 2 =
        (a.val.val : ℤ) + (-(i.val : ℤ) - (j.val : ℤ) - 2) := by omega
  simp only [orthogonalBranchRow, Finset.sum_sub_distrib]
  simp_rw [hfirst, hsecond]
  rw [hsum (-(i.val : ℤ) + (j.val : ℤ)),
    hsum (-(i.val : ℤ) - (j.val : ℤ) - 2)]
  refine Fin.lastCases ?_ (fun k => ?_) i
  · simp only [branchLower_last, adjacentRowDifference_last,
      orthogonalJacobiTrudiMatrix, Fin.val_last, Nat.cast_zero]
    have hj : j.val ≤ r := by have := j.isLt; omega
    have hneg₁ : ((0 : ℤ) - 1) + (-(r : ℤ) + (j.val : ℤ)) < 0 := by
      omega
    have hneg₂ :
        ((0 : ℤ) - 1) + (-(r : ℤ) - (j.val : ℤ) - 2) < 0 := by omega
    rw [orthogonalCompleteSymmetricCoefficient_of_neg n hneg₁,
      orthogonalCompleteSymmetricCoefficient_of_neg n hneg₂]
    simp
    ring_nf
  · simp only [branchLower_castSucc, adjacentRowDifference_castSucc,
      orthogonalJacobiTrudiMatrix]
    simp only [Fin.val_castSucc, Fin.val_succ]
    push_cast
    ring_nf

theorem orthogonalJacobiTrudiDimension_branching_allRank
    {r n : ℕ} (hn : 2 ≤ n)
    (lam : Fin (r + 1) → ℕ) (hdom : Antitone lam) :
    orthogonalJacobiTrudiDimension n lam =
      ∑ mu : FullBranchWeight lam,
        orthogonalJacobiTrudiDimension (n - 1)
          (fullBranchSignature mu) := by
  have hrows := orthogonalBranchRows_eq_adjacentRowDifference_of_interval
    lam hdom (fun L U hLU shift =>
      orthogonalCompleteSymmetricCoefficient_dimension_sum_subtype
        hn hLU shift)
  apply orthogonalJacobiTrudiDimension_eq_branchSum_of_rowSum lam
  intro i j
  exact congrFun (congrFun hrows i) j

theorem weylBranchingRecurrence_of_jacobiTrudi_branching
    {r n : ℕ} (hn : 2 * r + 5 ≤ n)
    (lam : Fin (r + 1) → ℕ)
    (hbranch : orthogonalJacobiTrudiDimension n lam =
      ∑ mu : FullBranchWeight lam,
        orthogonalJacobiTrudiDimension (n - 1)
          (fullBranchSignature mu)) :
    WeylBranchingRecurrence n lam := by
  unfold WeylBranchingRecurrence
  calc
    Weyl.dimension n lam =
        (orthogonalJacobiTrudiDimension n lam : ℝ) :=
      (orthogonalJacobiTrudiDimension_eq_weyl (by omega) lam).symm
    _ = (∑ mu : FullBranchWeight lam,
        orthogonalJacobiTrudiDimension (n - 1)
          (fullBranchSignature mu) : ℤ) := by
      exact_mod_cast hbranch
    _ = ∑ mu : FullBranchWeight lam,
        (orthogonalJacobiTrudiDimension (n - 1)
          (fullBranchSignature mu) : ℝ) := by
      rw [Int.cast_sum]
    _ = ∑ mu : FullBranchWeight lam,
        Weyl.dimension (n - 1) (fullBranchSignature mu) := by
      apply Finset.sum_congr rfl
      intro mu _
      exact orthogonalJacobiTrudiDimension_eq_weyl (by omega)
        (fullBranchSignature mu)

theorem weylBranchingRecurrence_allRank
    {r n : ℕ} (hn : 2 * r + 5 ≤ n)
    (lam : Fin (r + 1) → ℕ) (hdom : Antitone lam) :
    WeylBranchingRecurrence n lam :=
  weylBranchingRecurrence_of_jacobiTrudi_branching hn lam
    (orthogonalJacobiTrudiDimension_branching_allRank (by omega) lam hdom)

end HigherHarmonicYoung.AllRankWeylBranchingRecurrence

namespace HigherYoungAllRankZeroRowRotationEquivariance

open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherHarmonicYoung.MixedSignature
open MetricCodes.Spherical.ThreeRowYoungBranching

theorem ambientCoordinateDerivation_zeroRowPolynomial
    {r n : ℕ} (a b : Fin n) (p : PolynomialSpace r n) :
    ambientCoordinateDerivation (r := r + 1) a b
        (zeroRowPolynomial n p) =
      zeroRowPolynomial n
        (ambientCoordinateDerivation (r := r) a b p) := by
  rw [ambientCoordinateDerivation_apply, Fin.sum_univ_castSucc]
  simp only [pderiv_zeroRowPolynomial_castSucc,
    pderiv_zeroRowPolynomial_lastRow, mul_zero, add_zero]
  rw [ambientCoordinateDerivation_apply, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_mul, zeroRowPolynomial_X]

theorem ambientRotation_zeroRowPolynomial
    {r n : ℕ} (a b : Fin n) (p : PolynomialSpace r n) :
    ambientRotation (r := r + 1) a b (zeroRowPolynomial n p) =
      zeroRowPolynomial n (ambientRotation (r := r) a b p) := by
  rw [ambientRotation_apply, ambientRotation_apply, map_sub,
    ambientCoordinateDerivation_zeroRowPolynomial,
    ambientCoordinateDerivation_zeroRowPolynomial]

theorem appendZeroRowIsometryEquiv_rotation_intertwine
    {r n : ℕ} (lam : Fin (r + 1) → ℕ) (a b : Fin n) :
    (appendZeroRowIsometryEquiv (n := n) lam).toLinearMap.comp
        (youngAmbientRotation lam a b) =
      (youngAmbientRotation (appendZeroWeight lam) a b).comp
        (appendZeroRowIsometryEquiv (n := n) lam).toLinearMap := by
  apply LinearMap.ext
  intro p
  apply Subtype.ext
  exact (ambientRotation_zeroRowPolynomial a b
    (p : PolynomialSpace r n)).symm

theorem appendZeroRowIsometryEquiv_symm_rotation_intertwine
    {r n : ℕ} (lam : Fin (r + 1) → ℕ) (a b : Fin n) :
    (appendZeroRowIsometryEquiv (n := n) lam).symm.toLinearMap.comp
        (youngAmbientRotation (appendZeroWeight lam) a b) =
      (youngAmbientRotation lam a b).comp
        (appendZeroRowIsometryEquiv (n := n) lam).symm.toLinearMap := by
  apply LinearMap.ext
  intro p
  have h := LinearMap.congr_fun
    (appendZeroRowIsometryEquiv_rotation_intertwine lam a b)
    ((appendZeroRowIsometryEquiv (n := n) lam).symm p)
  have hp := congrArg
    (appendZeroRowIsometryEquiv (n := n) lam).symm h
  simpa using hp.symm

end HigherYoungAllRankZeroRowRotationEquivariance

namespace HigherYoungAllRankCanonicalGelfandTsetlinCompleteness

open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankActualBranchingDimension
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGelfandTsetlinCanonicalFibre
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankOrthogonalBranchCompleteness
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankWeylBranchingRecurrence
open MetricCodes.Spherical.HigherHarmonicYoung.BranchingDimension
open MetricCodes.Spherical.HigherHarmonicYoung.MixedSignature
open MetricCodes.Spherical.HigherRepresentationGraph
open MetricCodes.Spherical.HigherYoungAllRankZeroRowRotationEquivariance
open MetricCodes.Spherical.HigherYoungAllRankDistinctSignatureStabilizerIntertwiner
open MetricCodes.Spherical.ThreeRowYoungBranching

theorem fullBranchSignature_interlaces_appendZeroWeight
    {r : ℕ} (lam : Fin (r + 1) → ℕ)
    (mu : FullBranchWeight lam) :
    Interlaces (appendZeroWeight lam) (fullBranchSignature mu) := by
  intro i
  constructor
  · simpa only [appendZeroWeight_castSucc] using
      fullBranchSignature_le mu i
  · refine Fin.lastCases ?_ (fun j => ?_) i
    · simp
    · simpa only [← Fin.castSucc_succ, appendZeroWeight_castSucc] using
        fullBranchSignature_succ_le mu j

theorem fullBranchSignature_injective {r : ℕ}
    (lam : Fin (r + 1) → ℕ) :
    Function.Injective
      (fullBranchSignature (lam := lam)) := by
  intro mu nu h
  apply Subtype.ext
  funext i
  apply Fin.ext
  exact congrFun h i

def canonicalFullBranchFibre {r n : ℕ}
    (lam : Fin (r + 1) → ℕ) (hn : 2 * r + 5 ≤ n)
    (mu : FullBranchWeight lam) :
    HarmonicYoungSpace (n := n - 1) (fullBranchSignature mu) →ₗᵢ[ℝ]
      HarmonicYoungSpace (n := n) lam := by
  cases n with
  | zero => omega
  | succ n =>
      let h := fullBranchSignature_interlaces_appendZeroWeight lam mu
      let hgram : PositiveGelfandTsetlinFischerGram (n := n)
          (appendZeroWeight lam) (fullBranchSignature mu) h :=
        positiveGelfandTsetlinFischerGram (by omega)
          (appendZeroWeight lam) (fullBranchSignature mu) h
      exact
        ((appendZeroRowIsometryEquiv (n := n + 1) lam).symm.toLinearIsometry).comp
          (canonicalGelfandTsetlinFibre
            (appendZeroWeight lam) (fullBranchSignature mu) h hgram)

theorem canonicalFullBranchFibre_rotation_intertwine {r n : ℕ}
    (lam : Fin (r + 1) → ℕ) (hn : 2 * r + 5 ≤ n + 1)
    (mu : FullBranchWeight lam) (a b : Fin n) :
    (canonicalFullBranchFibre lam hn mu).toLinearMap.comp
        (youngAmbientRotation (fullBranchSignature mu) a b) =
      (youngAmbientRotation lam a.castSucc b.castSucc).comp
        (canonicalFullBranchFibre lam hn mu).toLinearMap := by
  let h := fullBranchSignature_interlaces_appendZeroWeight lam mu
  let hgram : PositiveGelfandTsetlinFischerGram (n := n)
      (appendZeroWeight lam) (fullBranchSignature mu) h :=
    positiveGelfandTsetlinFischerGram (by omega)
      (appendZeroWeight lam) (fullBranchSignature mu) h
  let B := canonicalGelfandTsetlinFibre
    (appendZeroWeight lam) (fullBranchSignature mu) h hgram
  let Z := (appendZeroRowIsometryEquiv
    (n := n + 1) lam).symm.toLinearIsometry
  have hB := canonicalGelfandTsetlinFibre_rotation_intertwine
    (appendZeroWeight lam) (fullBranchSignature mu) h hgram a b
  have hZ := appendZeroRowIsometryEquiv_symm_rotation_intertwine
    lam a.castSucc b.castSucc
  apply LinearMap.ext
  intro p
  change Z (B (youngAmbientRotation (fullBranchSignature mu) a b p)) =
    youngAmbientRotation lam a.castSucc b.castSucc (Z (B p))
  have hBp := LinearMap.congr_fun hB p
  have hZp := LinearMap.congr_fun hZ (B p)
  exact (congrArg Z hBp).trans hZp

theorem canonicalFullBranchFibre_orthogonal {r n : ℕ}
    (lam : Fin (r + 1) → ℕ) (hn : 2 * r + 5 ≤ n)
    (mu nu : FullBranchWeight lam) (hne : mu ≠ nu)
    (p : HarmonicYoungSpace
      (n := n - 1) (fullBranchSignature mu))
    (q : HarmonicYoungSpace
      (n := n - 1) (fullBranchSignature nu)) :
    ⟪canonicalFullBranchFibre lam hn mu p,
      canonicalFullBranchFibre lam hn nu q⟫_ℝ = 0 := by
  cases n with
  | zero => omega
  | succ n =>
      let hmu := fullBranchSignature_interlaces_appendZeroWeight lam mu
      let hnu := fullBranchSignature_interlaces_appendZeroWeight lam nu
      let hmuGram : PositiveGelfandTsetlinFischerGram (n := n)
          (appendZeroWeight lam) (fullBranchSignature mu) hmu :=
        positiveGelfandTsetlinFischerGram (by omega)
          (appendZeroWeight lam) (fullBranchSignature mu) hmu
      let hnuGram : PositiveGelfandTsetlinFischerGram (n := n)
          (appendZeroWeight lam) (fullBranchSignature nu) hnu :=
        positiveGelfandTsetlinFischerGram (by omega)
          (appendZeroWeight lam) (fullBranchSignature nu) hnu
      let Z := (appendZeroRowIsometryEquiv
        (n := n + 1) lam).symm.toLinearIsometry
      let Bmu := canonicalGelfandTsetlinFibre
        (appendZeroWeight lam) (fullBranchSignature mu) hmu hmuGram
      let Bnu := canonicalGelfandTsetlinFibre
        (appendZeroWeight lam) (fullBranchSignature nu) hnu hnuGram
      change ⟪Z (Bmu p), Z (Bnu q)⟫_ℝ = 0
      calc
        ⟪Z (Bmu p), Z (Bnu q)⟫_ℝ = ⟪Bmu p, Bnu q⟫_ℝ :=
          Z.inner_map_map (Bmu p) (Bnu q)
        _ = 0 := canonicalGelfandTsetlinFibre_inner_eq_zero_of_signature_ne
          (by omega) (appendZeroWeight lam)
          (fullBranchSignature mu) (fullBranchSignature nu)
          hmu hnu hmuGram hnuGram
          (fun heq => hne (fullBranchSignature_injective lam heq)) p q

theorem canonicalFullBranch_finrank_sum {r n : ℕ}
    (lam : Fin (r + 1) → ℕ) (hn : 2 * r + 5 ≤ n)
    (hdom : Antitone lam) (hbranch : WeylBranchingRecurrence n lam) :
    Module.finrank ℝ (HarmonicYoungSpace (n := n) lam) =
      ∑ mu : FullBranchWeight lam,
        Module.finrank ℝ
          (HarmonicYoungSpace (n := n - 1) (fullBranchSignature mu)) :=
  finrank_harmonicYoung_eq_sum_fullBranch_of_weylBranching
    lam hn hdom hbranch

theorem canonicalFullBranch_finrank_sum_allRank {r n : ℕ}
    (lam : Fin (r + 1) → ℕ) (hn : 2 * r + 5 ≤ n)
    (hdom : Antitone lam) :
    Module.finrank ℝ (HarmonicYoungSpace (n := n) lam) =
      ∑ mu : FullBranchWeight lam,
        Module.finrank ℝ
          (HarmonicYoungSpace (n := n - 1) (fullBranchSignature mu)) :=
  canonicalFullBranch_finrank_sum lam hn hdom
    (weylBranchingRecurrence_allRank hn lam hdom)

theorem canonicalFullBranch_iSup_range_eq_top_allRank {r n : ℕ}
    (lam : Fin (r + 1) → ℕ) (hn : 2 * r + 5 ≤ n)
    (hdom : Antitone lam)
    (horth : ∀ (mu nu : FullBranchWeight lam), mu ≠ nu →
      ∀ (p : HarmonicYoungSpace
          (n := n - 1) (fullBranchSignature mu))
        (q : HarmonicYoungSpace
          (n := n - 1) (fullBranchSignature nu)),
        ⟪canonicalFullBranchFibre lam hn mu p,
          canonicalFullBranchFibre lam hn nu q⟫_ℝ = 0) :
    (⨆ mu : FullBranchWeight lam,
      LinearMap.range (canonicalFullBranchFibre lam hn mu).toLinearMap) =
        ⊤ :=
  orthogonalBranch_iSup_range_eq_top (canonicalFullBranchFibre lam hn)
    horth (canonicalFullBranch_finrank_sum_allRank lam hn hdom)

theorem canonicalFullBranch_iSup_range_eq_top_unconditional {r n : ℕ}
    (lam : Fin (r + 1) → ℕ) (hn : 2 * r + 5 ≤ n)
    (hdom : Antitone lam) :
    (⨆ mu : FullBranchWeight lam,
      LinearMap.range (canonicalFullBranchFibre lam hn mu).toLinearMap) =
        ⊤ :=
  canonicalFullBranch_iSup_range_eq_top_allRank lam hn hdom
    (canonicalFullBranchFibre_orthogonal lam hn)

theorem canonicalFullBranch_sum_projection {r n : ℕ}
    (lam : Fin (r + 1) → ℕ) (hn : 2 * r + 5 ≤ n)
    (hdom : Antitone lam) (x : HarmonicYoungSpace (n := n) lam) :
    (∑ mu : FullBranchWeight lam,
      (LinearMap.range
        (canonicalFullBranchFibre lam hn mu).toLinearMap).starProjection x) =
      x :=
  orthogonalBranch_sum_projection (canonicalFullBranchFibre lam hn)
    (canonicalFullBranchFibre_orthogonal lam hn)
    (canonicalFullBranch_finrank_sum_allRank lam hn hdom) x

theorem canonicalFullBranch_mem_range_of_orthogonal_allRank {r n : ℕ}
    (lam : Fin (r + 1) → ℕ) (hn : 2 * r + 5 ≤ n)
    (hdom : Antitone lam)
    (horth : ∀ (mu nu : FullBranchWeight lam), mu ≠ nu →
      ∀ (p : HarmonicYoungSpace
          (n := n - 1) (fullBranchSignature mu))
        (q : HarmonicYoungSpace
          (n := n - 1) (fullBranchSignature nu)),
        ⟪canonicalFullBranchFibre lam hn mu p,
          canonicalFullBranchFibre lam hn nu q⟫_ℝ = 0)
    (mu : FullBranchWeight lam) (x : HarmonicYoungSpace (n := n) lam)
    (hx : ∀ (nu : FullBranchWeight lam), nu ≠ mu →
      ∀ q : HarmonicYoungSpace
        (n := n - 1) (fullBranchSignature nu),
        ⟪x, canonicalFullBranchFibre lam hn nu q⟫_ℝ = 0) :
    x ∈ LinearMap.range (canonicalFullBranchFibre lam hn mu).toLinearMap :=
  orthogonalBranch_mem_range_of_orthogonal (canonicalFullBranchFibre lam hn)
    horth (canonicalFullBranch_finrank_sum_allRank lam hn hdom) mu x hx

end HigherYoungAllRankCanonicalGelfandTsetlinCompleteness

end

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1200000

open scoped BigOperators InnerProductSpace

namespace HigherYoungAllRankGTProjectedLowerRange

open MetricCodes.Spherical.HigherChannel
open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRankGelfandTsetlinHarmonicIsometry
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRankHarmonicBranchRotationIntertwining
open MetricCodes.Spherical.HigherHarmonicYoung.ClebschRotation
open MetricCodes.Spherical.HigherHarmonicYoung.MixedSignature
open MetricCodes.Spherical.HigherYoungCyclicHighestSchur
open MetricCodes.Spherical.HigherYoungMixedGapLieGram
open MetricCodes.Spherical.HigherYoungTwoRowLieIrreducibility
open MetricCodes.Spherical.HigherRepresentationGraph

theorem euclideanAmbientRotation_castSucc_last {n : ℕ}
    (a b : Fin n) :
    euclideanAmbientRotation a.castSucc b.castSucc
      (EuclideanSpace.basisFun (Fin (n + 1)) ℝ (Fin.last n)) = 0 := by
  simp [euclideanAmbientRotation_apply, EuclideanSpace.basisFun_apply,
    Fin.castSucc_ne_last, ne_eq]

theorem projectedCoordinateLower_fixedAxis_rotation_intertwine
    {r n : ℕ} (low high : Fin (r + 2) → ℕ)
    (hdeg : (∑ i, high i) = (∑ i, low i) + 1)
    (row : Fin (r + 2)) (a b : Fin n) :
    (projectedCoordinateLower low high hdeg row
      (EuclideanSpace.basisFun (Fin (n + 1)) ℝ (Fin.last n))).comp
        (youngAmbientRotation high a.castSucc b.castSucc) =
      (youngAmbientRotation low a.castSucc b.castSucc).comp
        (projectedCoordinateLower low high hdeg row
          (EuclideanSpace.basisFun (Fin (n + 1)) ℝ (Fin.last n))) := by
  apply LinearMap.ext
  intro p
  have h := projectedCoordinateLower_rotation low high hdeg row
    a.castSucc b.castSucc
    (EuclideanSpace.basisFun (Fin (n + 1)) ℝ (Fin.last n)) p
  rw [euclideanAmbientRotation_castSucc_last] at h
  have hzero : projectedCoordinateLower low high hdeg row 0 p = 0 :=
    map_zero (projectedCoordinateLowerAxis low high hdeg row p)
  rw [hzero, zero_add] at h
  exact h.symm

end HigherYoungAllRankGTProjectedLowerRange

end

noncomputable section

set_option autoImplicit false

namespace HigherYoungAllRankSelectedBranchSignature

open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRankBranching
open MetricCodes.Spherical.HigherHarmonicYoung.BranchingDimension
open MetricCodes.Spherical.HigherRepresentationGraph
open MetricCodes.Spherical.ThreeRowYoungBranching

theorem fullBranch_eq_selected_iff_signature_eq_appendZeroWeight
    {r : ℕ} {lam : Fin (r + 2) → ℕ}
    (mu : Fin (r + 1) → ℕ) (h : Interlaces lam mu)
    (nu : FullBranchWeight lam) :
    nu = fullBranchOfInterlaces mu h ↔
      fullBranchSignature nu = appendZeroWeight mu := by
  constructor
  · intro hnu
    rw [hnu, fullBranchOfInterlaces_signature_eq_appendZeroWeight]
  · intro hnu
    apply Subtype.ext
    funext i
    apply Fin.ext
    change fullBranchSignature nu i =
      fullBranchSignature (fullBranchOfInterlaces mu h) i
    rw [fullBranchOfInterlaces_signature_eq_appendZeroWeight]
    exact congrFun hnu i

theorem fullBranch_ne_selected_iff_signature_ne_appendZeroWeight
    {r : ℕ} {lam : Fin (r + 2) → ℕ}
    (mu : Fin (r + 1) → ℕ) (h : Interlaces lam mu)
    (nu : FullBranchWeight lam) :
    nu ≠ fullBranchOfInterlaces mu h ↔
      fullBranchSignature nu ≠ appendZeroWeight mu := by
  exact not_congr
    (fullBranch_eq_selected_iff_signature_eq_appendZeroWeight mu h nu)

end HigherYoungAllRankSelectedBranchSignature

end

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1800000

open scoped BigOperators InnerProductSpace

namespace HigherYoungAllRankCanonicalBranchProjectedLowerCrossGram

open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRankBranching
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGelfandTsetlinCanonicalFibre
open MetricCodes.Spherical.HigherHarmonicYoung.BranchingDimension
open MetricCodes.Spherical.HigherHarmonicYoung.CrossGram
open MetricCodes.Spherical.HigherHarmonicYoung.MixedSignature
open MetricCodes.Spherical.HigherRepresentationGraph
open MetricCodes.Spherical.HigherYoungAllRankCanonicalGelfandTsetlinCompleteness
open MetricCodes.Spherical.HigherYoungAllRankDistinctSignatureStabilizerIntertwiner
open MetricCodes.Spherical.HigherYoungAllRankGTProjectedLowerRange
open MetricCodes.Spherical.HigherYoungAllRankSelectedBranchSignature
open MetricCodes.Spherical.HigherYoungAllRankZeroRowRotationEquivariance
open MetricCodes.Spherical.ThreeRowYoungBranching

def canonicalBranchProjectedLowerCrossGram
    {r n : ℕ} (low high : Fin (r + 2) → ℕ)
    (mu : Fin (r + 1) → ℕ)
    (hlow : Interlaces low mu) (hhigh : Interlaces high mu)
    (hdeg : (∑ i, high i) = (∑ i, low i) + 1)
    (row : Fin (r + 2)) (hn : 2 * (r + 1) + 5 ≤ n + 1)
    (nu : FullBranchWeight low) :
    HarmonicYoungSpace (n := n) (appendZeroWeight mu) →ₗ[ℝ]
      HarmonicYoungSpace (n := n) (fullBranchSignature nu) :=
  (canonicalFullBranchFibre low hn nu).toLinearMap.adjoint.comp
    ((projectedCoordinateLower low high hdeg row
      (EuclideanSpace.basisFun (Fin (n + 1)) ℝ (Fin.last n))).comp
      ((canonicalGelfandTsetlinFibre high mu hhigh
        (positiveGelfandTsetlinFischerGram (r := r) (n := n) (by omega)
          high mu hhigh)).toLinearMap.comp
        (appendZeroRowIsometryEquiv (n := n) mu).symm.toLinearMap))

theorem canonicalBranchProjectedLowerCrossGram_rotation_intertwine
    {r n : ℕ} (low high : Fin (r + 2) → ℕ)
    (mu : Fin (r + 1) → ℕ)
    (hlow : Interlaces low mu) (hhigh : Interlaces high mu)
    (hdeg : (∑ i, high i) = (∑ i, low i) + 1)
    (row : Fin (r + 2)) (hn : 2 * (r + 1) + 5 ≤ n + 1)
    (nu : FullBranchWeight low) (a b : Fin n) :
    (canonicalBranchProjectedLowerCrossGram
      low high mu hlow hhigh hdeg row hn nu).comp
        (youngAmbientRotation (appendZeroWeight mu) a b) =
      (youngAmbientRotation (fullBranchSignature nu) a b).comp
        (canonicalBranchProjectedLowerCrossGram
          low high mu hlow hhigh hdeg row hn nu) := by
  let F := (canonicalFullBranchFibre low hn nu).toLinearMap
  let H := (canonicalGelfandTsetlinFibre high mu hhigh
    (positiveGelfandTsetlinFischerGram (r := r) (n := n) (by omega)
      high mu hhigh)).toLinearMap
  let Z := (appendZeroRowIsometryEquiv (n := n) mu).symm.toLinearMap
  let D := projectedCoordinateLower low high hdeg row
    (EuclideanSpace.basisFun (Fin (n + 1)) ℝ (Fin.last n))
  change (F.adjoint.comp (D.comp (H.comp Z))).comp
      (youngAmbientRotation (appendZeroWeight mu) a b) =
    (youngAmbientRotation (fullBranchSignature nu) a b).comp
      (F.adjoint.comp (D.comp (H.comp Z)))
  apply crossGram_intertwines_of_skew F (D.comp (H.comp Z))
    (youngAmbientRotation (fullBranchSignature nu) a b)
    (youngAmbientRotation (appendZeroWeight mu) a b)
    (youngAmbientRotation low a.castSucc b.castSucc)
    (youngAmbientRotation_adjoint (fullBranchSignature nu) a b)
    (youngAmbientRotation_adjoint low a.castSucc b.castSucc)
    (canonicalFullBranchFibre_rotation_intertwine low hn nu a b)
  apply LinearMap.ext
  intro p
  change D (H (Z (youngAmbientRotation (appendZeroWeight mu) a b p))) =
    youngAmbientRotation low a.castSucc b.castSucc (D (H (Z p)))
  have hZ := LinearMap.congr_fun
    (appendZeroRowIsometryEquiv_symm_rotation_intertwine mu a b) p
  have hH := LinearMap.congr_fun
    (canonicalGelfandTsetlinFibre_rotation_intertwine
      high mu hhigh
      (positiveGelfandTsetlinFischerGram (r := r) (n := n) (by omega)
        high mu hhigh) a b) (Z p)
  have hD := LinearMap.congr_fun
    (projectedCoordinateLower_fixedAxis_rotation_intertwine
      low high hdeg row a b) (H (Z p))
  exact (congrArg (fun q => D (H q)) hZ).trans
    ((congrArg D hH).trans hD)

theorem canonicalBranchProjectedLowerCrossGram_eq_zero_of_ne_selected
    {r n : ℕ} (low high : Fin (r + 2) → ℕ)
    (mu : Fin (r + 1) → ℕ)
    (hlow : Interlaces low mu) (hhigh : Interlaces high mu)
    (hdeg : (∑ i, high i) = (∑ i, low i) + 1)
    (row : Fin (r + 2)) (hn : 2 * (r + 1) + 5 ≤ n + 1)
    (nu : FullBranchWeight low)
    (hne : nu ≠ fullBranchOfInterlaces mu hlow) :
    canonicalBranchProjectedLowerCrossGram
      low high mu hlow hhigh hdeg row hn nu = 0 := by
  have hsignature : appendZeroWeight mu ≠ fullBranchSignature nu :=
    Ne.symm
      ((fullBranch_ne_selected_iff_signature_ne_appendZeroWeight
        mu hlow nu).mp hne)
  have hdom : Antitone (appendZeroWeight mu) := by
    have h := fullBranchSignature_antitone
      (fullBranchOfInterlaces mu hlow)
    rwa [fullBranchOfInterlaces_signature_eq_appendZeroWeight mu hlow] at h
  exact youngRotationIntertwiner_eq_zero_of_signature_ne
    (by omega) (appendZeroWeight mu) (fullBranchSignature nu)
    hdom hsignature
    (canonicalBranchProjectedLowerCrossGram
      low high mu hlow hhigh hdeg row hn nu)
    (canonicalBranchProjectedLowerCrossGram_rotation_intertwine
      low high mu hlow hhigh hdeg row hn nu)

theorem canonicalBranchProjectedLower_orthogonal_of_ne_selected
    {r n : ℕ} (low high : Fin (r + 2) → ℕ)
    (mu : Fin (r + 1) → ℕ)
    (hlow : Interlaces low mu) (hhigh : Interlaces high mu)
    (hdeg : (∑ i, high i) = (∑ i, low i) + 1)
    (row : Fin (r + 2)) (hn : 2 * (r + 1) + 5 ≤ n + 1)
    (nu : FullBranchWeight low)
    (hne : nu ≠ fullBranchOfInterlaces mu hlow)
    (p : HarmonicYoungSpace (n := n) mu)
    (q : HarmonicYoungSpace (n := n) (fullBranchSignature nu)) :
    ⟪projectedCoordinateLower low high hdeg row
        (EuclideanSpace.basisFun (Fin (n + 1)) ℝ (Fin.last n))
        (canonicalGelfandTsetlinFibre high mu hhigh
          (positiveGelfandTsetlinFischerGram (r := r) (n := n) (by omega)
            high mu hhigh) p),
      canonicalFullBranchFibre low hn nu q⟫_ℝ = 0 := by
  let F := (canonicalFullBranchFibre low hn nu).toLinearMap
  let H := (canonicalGelfandTsetlinFibre high mu hhigh
    (positiveGelfandTsetlinFischerGram (r := r) (n := n) (by omega)
      high mu hhigh)).toLinearMap
  let Z := appendZeroRowIsometryEquiv (n := n) mu
  let D := projectedCoordinateLower low high hdeg row
    (EuclideanSpace.basisFun (Fin (n + 1)) ℝ (Fin.last n))
  have hzero := LinearMap.congr_fun
    (canonicalBranchProjectedLowerCrossGram_eq_zero_of_ne_selected
      low high mu hlow hhigh hdeg row hn nu hne) (Z p)
  change ⟪D (H p), F q⟫_ℝ = 0
  calc
    ⟪D (H p), F q⟫_ℝ = ⟪F.adjoint (D (H p)), q⟫_ℝ :=
      (LinearMap.adjoint_inner_left F q (D (H p))).symm
    _ = 0 := by
      change ⟪F.adjoint (D (H p)), q⟫_ℝ = 0
      have hz : F.adjoint (D (H p)) = 0 := by
        change F.adjoint (D (H (Z.symm (Z p)))) = 0 at hzero
        simpa using hzero
      rw [hz, young_inner_eq_polynomialInner,
        SpherePacking.Fischer.polynomialInner_comm]
      exact SpherePacking.fischer_polynomialInner_zero_right _ _

end HigherYoungAllRankCanonicalBranchProjectedLowerCrossGram

end

noncomputable section

set_option autoImplicit false

open scoped BigOperators InnerProductSpace

namespace HigherYoungAllRankCanonicalGTFullCrossOrthogonality

open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRankBranching
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGelfandTsetlinCanonicalFibre
open MetricCodes.Spherical.HigherHarmonicYoung.BranchingDimension
open MetricCodes.Spherical.HigherHarmonicYoung.CrossGram
open MetricCodes.Spherical.HigherHarmonicYoung.MixedSignature
open MetricCodes.Spherical.HigherRepresentationGraph
open MetricCodes.Spherical.HigherYoungAllRankCanonicalGelfandTsetlinCompleteness
open MetricCodes.Spherical.HigherYoungAllRankDistinctSignatureStabilizerIntertwiner
open MetricCodes.Spherical.HigherYoungAllRankSelectedBranchSignature
open MetricCodes.Spherical.HigherYoungAllRankZeroRowRotationEquivariance
open MetricCodes.Spherical.ThreeRowYoungBranching

def canonicalGelfandTsetlinFullBranchCrossGram
    {r n : ℕ} (lam : Fin (r + 2) → ℕ)
    (mu : Fin (r + 1) → ℕ) (h : Interlaces lam mu)
    (hn : 2 * (r + 1) + 5 ≤ n + 1)
    (hgram : PositiveGelfandTsetlinFischerGram (n := n) lam mu h)
    (nu : FullBranchWeight lam) :
    HarmonicYoungSpace (n := n) (appendZeroWeight mu) →ₗ[ℝ]
      HarmonicYoungSpace (n := n) (fullBranchSignature nu) :=
  (canonicalFullBranchFibre lam hn nu).toLinearMap.adjoint.comp
    ((canonicalGelfandTsetlinFibre lam mu h hgram).toLinearMap.comp
      (appendZeroRowIsometryEquiv (n := n) mu).symm.toLinearMap)

theorem canonicalGelfandTsetlinFullBranchCrossGram_rotation_intertwine
    {r n : ℕ} (lam : Fin (r + 2) → ℕ)
    (mu : Fin (r + 1) → ℕ) (h : Interlaces lam mu)
    (hn : 2 * (r + 1) + 5 ≤ n + 1)
    (hgram : PositiveGelfandTsetlinFischerGram (n := n) lam mu h)
    (nu : FullBranchWeight lam) (a b : Fin n) :
    (canonicalGelfandTsetlinFullBranchCrossGram lam mu h hn hgram nu).comp
        (youngAmbientRotation (appendZeroWeight mu) a b) =
      (youngAmbientRotation (fullBranchSignature nu) a b).comp
        (canonicalGelfandTsetlinFullBranchCrossGram lam mu h hn hgram nu) := by
  let F := (canonicalFullBranchFibre lam hn nu).toLinearMap
  let G := (canonicalGelfandTsetlinFibre lam mu h hgram).toLinearMap
  let Z := (appendZeroRowIsometryEquiv (n := n) mu).symm.toLinearMap
  change (F.adjoint.comp (G.comp Z)).comp
      (youngAmbientRotation (appendZeroWeight mu) a b) =
    (youngAmbientRotation (fullBranchSignature nu) a b).comp
      (F.adjoint.comp (G.comp Z))
  apply crossGram_intertwines_of_skew F (G.comp Z)
    (youngAmbientRotation (fullBranchSignature nu) a b)
    (youngAmbientRotation (appendZeroWeight mu) a b)
    (youngAmbientRotation lam a.castSucc b.castSucc)
    (youngAmbientRotation_adjoint (fullBranchSignature nu) a b)
    (youngAmbientRotation_adjoint lam a.castSucc b.castSucc)
    (canonicalFullBranchFibre_rotation_intertwine lam hn nu a b)
  apply LinearMap.ext
  intro p
  change G (Z (youngAmbientRotation (appendZeroWeight mu) a b p)) =
    youngAmbientRotation lam a.castSucc b.castSucc (G (Z p))
  have hZ := LinearMap.congr_fun
    (appendZeroRowIsometryEquiv_symm_rotation_intertwine mu a b) p
  have hG := LinearMap.congr_fun
    (canonicalGelfandTsetlinFibre_rotation_intertwine
      lam mu h hgram a b) (Z p)
  exact (congrArg G hZ).trans hG

theorem canonicalGelfandTsetlinFullBranchCrossGram_eq_zero_of_ne_selected
    {r n : ℕ} (lam : Fin (r + 2) → ℕ)
    (mu : Fin (r + 1) → ℕ) (h : Interlaces lam mu)
    (hn : 2 * (r + 1) + 5 ≤ n + 1)
    (hgram : PositiveGelfandTsetlinFischerGram (n := n) lam mu h)
    (nu : FullBranchWeight lam)
    (hne : nu ≠ fullBranchOfInterlaces mu h) :
    canonicalGelfandTsetlinFullBranchCrossGram lam mu h hn hgram nu = 0 := by
  have hsignature : appendZeroWeight mu ≠ fullBranchSignature nu :=
    Ne.symm
      ((fullBranch_ne_selected_iff_signature_ne_appendZeroWeight
        mu h nu).mp hne)
  have hdom : Antitone (appendZeroWeight mu) := by
    have hfull := fullBranchSignature_antitone
      (fullBranchOfInterlaces mu h)
    rwa [fullBranchOfInterlaces_signature_eq_appendZeroWeight mu h] at hfull
  exact youngRotationIntertwiner_eq_zero_of_signature_ne
    (by omega) (appendZeroWeight mu) (fullBranchSignature nu)
    hdom hsignature
    (canonicalGelfandTsetlinFullBranchCrossGram lam mu h hn hgram nu)
    (canonicalGelfandTsetlinFullBranchCrossGram_rotation_intertwine
      lam mu h hn hgram nu)

theorem canonicalGelfandTsetlinFibre_fullBranch_orthogonal_of_ne_selected
    {r n : ℕ} (lam : Fin (r + 2) → ℕ)
    (mu : Fin (r + 1) → ℕ) (h : Interlaces lam mu)
    (hn : 2 * (r + 1) + 5 ≤ n + 1)
    (hgram : PositiveGelfandTsetlinFischerGram (n := n) lam mu h)
    (nu : FullBranchWeight lam)
    (hne : nu ≠ fullBranchOfInterlaces mu h)
    (p : HarmonicYoungSpace (n := n) mu)
    (q : HarmonicYoungSpace (n := n) (fullBranchSignature nu)) :
    ⟪canonicalGelfandTsetlinFibre lam mu h hgram p,
      canonicalFullBranchFibre lam hn nu q⟫_ℝ = 0 := by
  let F := (canonicalFullBranchFibre lam hn nu).toLinearMap
  let G := (canonicalGelfandTsetlinFibre lam mu h hgram).toLinearMap
  let Z := appendZeroRowIsometryEquiv (n := n) mu
  have hzero := LinearMap.congr_fun
    (canonicalGelfandTsetlinFullBranchCrossGram_eq_zero_of_ne_selected
      lam mu h hn hgram nu hne) (Z p)
  change ⟪G p, F q⟫_ℝ = 0
  calc
    ⟪G p, F q⟫_ℝ = ⟪F.adjoint (G p), q⟫_ℝ :=
      (LinearMap.adjoint_inner_left F q (G p)).symm
    _ = 0 := by
      have hz : F.adjoint (G p) = 0 := by
        change F.adjoint (G (Z.symm (Z p))) = 0 at hzero
        simpa only [LinearIsometryEquiv.symm_apply_apply] using hzero
      rw [hz]
      exact inner_zero_left q

end HigherYoungAllRankCanonicalGTFullCrossOrthogonality

namespace HigherHarmonicYoung.AllRankCanonicalSelectedBranchRange

open MetricCodes.Spherical.HigherHarmonicYoung.AllRankOrthogonalBranchCompleteness
open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGelfandTsetlinCanonicalFibre
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRankBranching
open MetricCodes.Spherical.HigherHarmonicYoung.BranchingDimension
open MetricCodes.Spherical.HigherRepresentationGraph
open MetricCodes.Spherical.HigherYoungAllRankCanonicalGelfandTsetlinCompleteness
open MetricCodes.Spherical.HigherYoungAllRankCanonicalGTFullCrossOrthogonality
open MetricCodes.Spherical.ThreeRowYoungBranching

variable {ι : Type*} [Fintype ι]
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V]

variable {E : ι → Type*}
  [∀ i, NormedAddCommGroup (E i)]
  [∀ i, InnerProductSpace ℝ (E i)]
  [∀ i, FiniteDimensional ℝ (E i)]

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

theorem orthogonalBranch_range_eq_of_cross_orthogonal
    (f : (i : ι) → E i →ₗᵢ[ℝ] V)
    (horth : ∀ i j : ι, i ≠ j →
      ∀ p : E i, ∀ q : E j, ⟪f i p, f j q⟫_ℝ = 0)
    (hdim : Module.finrank ℝ V =
      ∑ i : ι, Module.finrank ℝ (E i))
    (g : F →ₗᵢ[ℝ] V) (i : ι)
    (hcross : ∀ j : ι, j ≠ i →
      ∀ p : F, ∀ q : E j, ⟪g p, f j q⟫_ℝ = 0)
    (heqdim : Module.finrank ℝ F = Module.finrank ℝ (E i)) :
    LinearMap.range g.toLinearMap =
      LinearMap.range (f i).toLinearMap := by
  apply Submodule.eq_of_le_of_finrank_eq
  · rintro _ ⟨p, rfl⟩
    apply orthogonalBranch_mem_range_of_orthogonal f horth hdim i (g p)
    intro j hji q
    exact hcross j hji p q
  · calc
      Module.finrank ℝ (LinearMap.range g.toLinearMap) =
          Module.finrank ℝ F :=
        LinearMap.finrank_range_of_inj g.injective
      _ = Module.finrank ℝ (E i) := heqdim
      _ = Module.finrank ℝ (LinearMap.range (f i).toLinearMap) :=
        (LinearMap.finrank_range_of_inj (f i).injective).symm

theorem orthogonalBranch_range_eq_of_cross_orthogonal_of_equiv
    (f : (i : ι) → E i →ₗᵢ[ℝ] V)
    (horth : ∀ i j : ι, i ≠ j →
      ∀ p : E i, ∀ q : E j, ⟪f i p, f j q⟫_ℝ = 0)
    (hdim : Module.finrank ℝ V =
      ∑ i : ι, Module.finrank ℝ (E i))
    (g : F →ₗᵢ[ℝ] V) (i : ι)
    (hcross : ∀ j : ι, j ≠ i →
      ∀ p : F, ∀ q : E j, ⟪g p, f j q⟫_ℝ = 0)
    (e : F ≃ₗᵢ[ℝ] E i) :
    LinearMap.range g.toLinearMap =
      LinearMap.range (f i).toLinearMap :=
  orthogonalBranch_range_eq_of_cross_orthogonal f horth hdim g i hcross
    e.toLinearEquiv.finrank_eq

theorem canonicalGelfandTsetlinFibre_range_eq_selectedFullBranch
    {r n : ℕ} (lam : Fin (r + 2) → ℕ)
    (mu : Fin (r + 1) → ℕ) (h : Interlaces lam mu)
    (hn : 2 * (r + 1) + 5 ≤ n + 1) (hdom : Antitone lam)
    (hgram : PositiveGelfandTsetlinFischerGram (n := n) lam mu h) :
    LinearMap.range (canonicalGelfandTsetlinFibre lam mu h hgram).toLinearMap =
      LinearMap.range
        (canonicalFullBranchFibre lam hn
          (fullBranchOfInterlaces mu h)).toLinearMap := by
  apply orthogonalBranch_range_eq_of_cross_orthogonal
    (canonicalFullBranchFibre lam hn)
    (canonicalFullBranchFibre_orthogonal lam hn)
    (canonicalFullBranch_finrank_sum_allRank lam hn hdom)
    (canonicalGelfandTsetlinFibre lam mu h hgram)
    (fullBranchOfInterlaces mu h)
  · intro nu hne p q
    exact canonicalGelfandTsetlinFibre_fullBranch_orthogonal_of_ne_selected
      lam mu h hn hgram nu hne p q
  · rw [fullBranchOfInterlaces_signature_eq_appendZeroWeight mu h]
    exact (finrank_harmonicYoung_appendZero_eq mu).symm

end HigherHarmonicYoung.AllRankCanonicalSelectedBranchRange

namespace HigherYoungAllRankCanonicalBoxReverseRange

open MetricCodes.Spherical.HigherChannel
open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankCanonicalBoxActualForward
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankCanonicalSelectedBranchRange
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGelfandTsetlinCanonicalFibre
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRankBranching
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRowMickelssonWeightHomogeneity
open MetricCodes.Spherical.HigherHarmonicYoung.BranchingDimension
open MetricCodes.Spherical.HigherHierarchy
open MetricCodes.Spherical.HigherHierarchyActualBoxSufficiency
open MetricCodes.Spherical.HigherProjectionInstantiation
open MetricCodes.Spherical.HigherRepresentationGraph
open MetricCodes.Spherical.HigherYoungActualGraphAssembly
open MetricCodes.Spherical.HigherYoungAllRankActualBoxInstantiation
open MetricCodes.Spherical.HigherYoungAllRankActualProjectedAxisAssembly
open MetricCodes.Spherical.HigherYoungAllRankCanonicalBranchProjectedLowerCrossGram
open MetricCodes.Spherical.HigherYoungAllRankCanonicalGelfandTsetlinCompleteness

theorem canonicalBoxReverseAxisRange_of_strongStable
    {r m n : ℕ}
    (a : Fin (r + 2) → ℝ) (b : Fin (r + 1) → ℝ)
    (hstable : ∀ v : RectangularVertices.Vertex (r + 1) m,
      FiniteInterlacing (n + 1)
        (RectangularVertices.signature a (n + 1) v)
        (flooredCoordinates b (n + 1)))
    (hgram : ∀ i : BoxIndex (r + 1) m,
      PositiveGelfandTsetlinFischerGram (n := n)
        (boxSignature (m := m) a (n + 1) i)
        (Weyl.flooredWeight b (n + 1))
        (boxSignature_interlaces a b hstable i))
    (hnstrong : 2 * (r + 1) + 5 ≤ n + 1)
    (low high : BoxIndex (r + 1) m) (row : Fin (r + 2))
    (hrow : boxSignature (m := m) a (n + 1) high =
      raiseWeight (boxSignature (m := m) a (n + 1) low) row) :
    CanonicalBoxReverseAxisRange
      a b hstable hgram low high row hrow := by
  let lam := boxSignature (m := m) a (n + 1) low
  let highLam := boxSignature (m := m) a (n + 1) high
  let mu := Weyl.flooredWeight b (n + 1)
  let hlow : Interlaces lam mu := boxSignature_interlaces a b hstable low
  let hhigh : Interlaces highLam mu :=
    boxSignature_interlaces a b hstable high
  let selected : FullBranchWeight lam := fullBranchOfInterlaces mu hlow
  have hdom : Antitone lam := hlow.antitone_ambient
  have hdeg : (∑ i, highLam i) = (∑ i, lam i) + 1 := by
    change (∑ i, boxSignature (m := m) a (n + 1) high i) =
      (∑ i, boxSignature (m := m) a (n + 1) low i) + 1
    rw [hrow]
    exact sum_raiseWeight (boxSignature (m := m) a (n + 1) low) row
  have hrange :
      LinearMap.range
        (canonicalBoxGelfandTsetlinFibre a b hstable hgram low).toLinearMap =
        LinearMap.range
          (canonicalFullBranchFibre lam hnstrong selected).toLinearMap := by
    change LinearMap.range
        (canonicalGelfandTsetlinFibre lam mu hlow (hgram low)).toLinearMap = _
    exact canonicalGelfandTsetlinFibre_range_eq_selectedFullBranch
      lam mu hlow hnstrong hdom (hgram low)
  intro p
  rw [hrange]
  apply canonicalFullBranch_mem_range_of_orthogonal_allRank
    lam hnstrong hdom
    (canonicalFullBranchFibre_orthogonal lam hnstrong) selected
  intro nu hnu q
  rw [boxAxis_succ_val_eq_basisFun]
  exact canonicalBranchProjectedLower_orthogonal_of_ne_selected
    lam highLam mu hlow hhigh hdeg row hnstrong nu hnu p q

end HigherYoungAllRankCanonicalBoxReverseRange

end

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1800000

open scoped BigOperators InnerProductSpace

namespace HigherHarmonicYoung.AllRankActualFischerGramRecurrence

open MetricCodes.Spherical.HigherChannel
open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankArbitraryRowBranchingOperator
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankCanonicalForwardAxisRange
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGelfandTsetlinCanonicalFibre
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankRawProjectedRaiseMickelsson
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRankBranching
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRankGelfandTsetlinHarmonicIsometry
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRankInternalRowLowerGram
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRankReverseInterlacingPolynomialSeed
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRowAxialAdjointGram
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRowBaseAxisChannel
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRowMickelssonGramIdeal
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRowMickelssonWeightHomogeneity
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRowUnconditionalBranch
open MetricCodes.Spherical.HigherHarmonicYoung.DeterminantVectors
open MetricCodes.Spherical.HigherRepresentationGraph

theorem canonicalGelfandTsetlinFischerGram_adjacent_of_projectedLower
    {r n : ℕ} (low : Fin (r + 2) → ℕ)
    (mu : Fin (r + 1) → ℕ) (row : Fin (r + 2))
    (hlow : Interlaces low mu)
    (hhigh : Interlaces (raiseWeight low row) mu)
    (hdom : Antitone low)
    (hlowGram : PositiveGelfandTsetlinFischerGram (n := n) low mu hlow)
    (hhighGram : PositiveGelfandTsetlinFischerGram
      (n := n) (raiseWeight low row) mu hhigh)
    (hexchange : ∀ p : HarmonicYoungSpace (n := n) mu,
      arbitraryRowAxialRaise low row (Fin.last n)
          (reverseInterlacingPolynomialSeed low mu p) -
        reverseInterlacingPolynomialSeed (raiseWeight low row) mu p ∈
          youngGramRadialIdeal (r + 1) (n + 1))
    (hcartan : ∀ p : HarmonicYoungSpace (n := n) mu,
      projectedCoordinateLower low (raiseWeight low row)
          (sum_raiseWeight low row) row
          (EuclideanSpace.basisFun (Fin (n + 1)) ℝ (Fin.last n))
          (arbitraryRowSameAxisHarmonicRaise low hdom row (Fin.last n)
            (reverseInterlacingHarmonicBranch low mu hlow p)) =
        (arbitraryRowAxialLowerScalar low row *
          internalRowLowerGramScalar (raiseWeight low row) row *
          plusProbability (n + 1) low mu row) •
          reverseInterlacingHarmonicBranch low mu hlow p)
    (p : HarmonicYoungSpace (n := n) mu) (hp : p ≠ 0) :
    canonicalGelfandTsetlinFischerGram
        (raiseWeight low row) mu hhigh hhighGram =
      arbitraryRowAxialLowerScalar low row ^ 2 *
        internalRowLowerGramScalar (raiseWeight low row) row *
        canonicalGelfandTsetlinFischerGram low mu hlow hlowGram *
        plusProbability (n + 1) low mu row := by
  have hraise := arbitraryRowSameAxisHarmonicRaise_reverseBranch_eq_of_pathExchange
    low mu row hlow hhigh hdom 1 (by simpa using hexchange) p
  simp only [one_smul] at hraise
  have hforward :=
    projectedCoordinateRaise_reverseInterlacingHarmonicBranch_eq_of_pathExchange
      low mu row hlow hhigh hdom 1 (by simpa using hexchange) p
  simp only [mul_one] at hforward
  have hlower := hcartan p
  rw [hraise] at hlower
  have hactual := projectedCoordinateRaise_inner
    (raiseWeight low row) low (sum_raiseWeight low row) row
    (EuclideanSpace.basisFun (Fin (n + 1)) ℝ (Fin.last n))
    (reverseInterlacingHarmonicBranch low mu hlow p)
    (reverseInterlacingHarmonicBranch
      (raiseWeight low row) mu hhigh p)
  rw [hforward, hlower] at hactual
  have hleft := real_inner_smul_left
    (reverseInterlacingHarmonicBranch
      (raiseWeight low row) mu hhigh p)
    (reverseInterlacingHarmonicBranch
      (raiseWeight low row) mu hhigh p)
    (arbitraryRowAxialLowerScalar low row)⁻¹
  have hright := real_inner_smul_right
    (reverseInterlacingHarmonicBranch low mu hlow p)
    (reverseInterlacingHarmonicBranch low mu hlow p)
    (arbitraryRowAxialLowerScalar low row *
      internalRowLowerGramScalar (raiseWeight low row) row *
      plusProbability (n + 1) low mu row)
  have hpairHigh := canonicalGelfandTsetlinFischerGram_inner
    (raiseWeight low row) mu hhigh hhighGram p p
  have hpairLow := canonicalGelfandTsetlinFischerGram_inner
    low mu hlow hlowGram p p
  have hscalar :
      (arbitraryRowAxialLowerScalar low row)⁻¹ *
          (canonicalGelfandTsetlinFischerGram
            (raiseWeight low row) mu hhigh hhighGram * ⟪p, p⟫_ℝ) =
        (arbitraryRowAxialLowerScalar low row *
          internalRowLowerGramScalar (raiseWeight low row) row *
          plusProbability (n + 1) low mu row) *
          (canonicalGelfandTsetlinFischerGram low mu hlow hlowGram *
            ⟪p, p⟫_ℝ) := by
    calc
      _ = (arbitraryRowAxialLowerScalar low row)⁻¹ *
          ⟪reverseInterlacingHarmonicBranch
              (raiseWeight low row) mu hhigh p,
            reverseInterlacingHarmonicBranch
              (raiseWeight low row) mu hhigh p⟫_ℝ :=
        congrArg ((arbitraryRowAxialLowerScalar low row)⁻¹ * ·)
          hpairHigh.symm
      _ = (arbitraryRowAxialLowerScalar low row *
            internalRowLowerGramScalar (raiseWeight low row) row *
            plusProbability (n + 1) low mu row) *
          ⟪reverseInterlacingHarmonicBranch low mu hlow p,
            reverseInterlacingHarmonicBranch low mu hlow p⟫_ℝ :=
        hleft.symm.trans (hactual.trans hright)
      _ = _ := congrArg
        ((arbitraryRowAxialLowerScalar low row *
          internalRowLowerGramScalar (raiseWeight low row) row *
          plusProbability (n + 1) low mu row) * ·) hpairLow
  have hpositive : 0 < ⟪p, p⟫_ℝ := real_inner_self_pos.mpr hp
  have hgap : arbitraryRowAxialLowerScalar low row ≠ 0 :=
    (arbitraryRowAxialLowerScalar_pos low row).ne'
  field_simp [hgap] at hscalar
  simpa [mul_assoc, mul_left_comm, mul_comm] using hscalar

end HigherHarmonicYoung.AllRankActualFischerGramRecurrence

end

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 500000

open scoped BigOperators

namespace HigherYoungAllRankGTCharacteristicResidue

open MetricCodes.Spherical.HigherChannel

def signedAmbientCharacteristic {r : ℕ}
    (L : Fin (r + 1) → ℝ) : Polynomial ℝ :=
  Lagrange.nodal
    (Finset.univ : Finset (Fin (r + 1) × Bool))
    (signedNode L)

theorem signedAmbientCharacteristic_derivative_eval_pos {r : ℕ}
    (L : Fin (r + 1) → ℝ) (row : Fin (r + 1)) :
    (signedAmbientCharacteristic L).derivative.eval (L row) =
      activeDenominator L row := by
  classical
  change Polynomial.eval (L row)
    (Polynomial.derivative
      (Lagrange.nodal
        (Finset.univ : Finset (Fin (r + 1) × Bool))
        (signedNode L))) = _
  have hnode : signedNode L (row, true) = L row := by
    simp [signedNode]
  rw [← hnode,
    Lagrange.eval_nodal_derivative_eval_node_eq
      (Finset.mem_univ (row, true)),
    Lagrange.eval_nodal]
  simpa [hnode] using signedNode_denominator_pos_eq_active L row

theorem signedAmbientCharacteristic_derivative_eval_neg {r : ℕ}
    (L : Fin (r + 1) → ℝ) (row : Fin (r + 1)) :
    (signedAmbientCharacteristic L).derivative.eval (-L row) =
      -activeDenominator L row := by
  classical
  change Polynomial.eval (-L row)
    (Polynomial.derivative
      (Lagrange.nodal
        (Finset.univ : Finset (Fin (r + 1) × Bool))
        (signedNode L))) = _
  have hnode : signedNode L (row, false) = -L row := by
    simp [signedNode]
  rw [← hnode,
    Lagrange.eval_nodal_derivative_eval_node_eq
      (Finset.mem_univ (row, false)),
    Lagrange.eval_nodal]
  simpa [hnode] using signedNode_denominator_neg_eq_active L row

def gtChannelCharacteristicPolynomial {r : ℕ}
    (n : ℕ) (lam : Fin (r + 1) → ℕ) : Polynomial ℝ :=
  signedAmbientCharacteristic (ambientShift n lam)

theorem gtChannelCharacteristic_derivative_eval_pos {r n : ℕ}
    (lam : Fin (r + 1) → ℕ) (row : Fin (r + 1)) :
    (gtChannelCharacteristicPolynomial n lam).derivative.eval
        (ambientShift n lam row) =
      activeDenominator (ambientShift n lam) row :=
  signedAmbientCharacteristic_derivative_eval_pos
    (ambientShift n lam) row

theorem gtChannelCharacteristic_derivative_eval_neg {r n : ℕ}
    (lam : Fin (r + 1) → ℕ) (row : Fin (r + 1)) :
    (gtChannelCharacteristicPolynomial n lam).derivative.eval
        (-ambientShift n lam row) =
      -activeDenominator (ambientShift n lam) row :=
  signedAmbientCharacteristic_derivative_eval_neg
    (ambientShift n lam) row

theorem plusProbability_eq_gtCharacteristic_residue {r n : ℕ}
    (lam : Fin (r + 1) → ℕ) (mu : Fin r → ℕ)
    (row : Fin (r + 1)) :
    plusProbability n lam mu row =
      (channelNumeratorPolynomial (wallShift n r)
          (stabilizerShift n mu)).eval (ambientShift n lam row) /
        (gtChannelCharacteristicPolynomial n lam).derivative.eval
          (ambientShift n lam row) := by
  rw [channelNumeratorPolynomial_eval_pos,
    gtChannelCharacteristic_derivative_eval_pos]
  rfl

theorem FiniteInterlacing.gtChannelCharacteristic_derivative_eval_ne_zero
    {r n : ℕ} {lam : Fin (r + 1) → ℕ} {mu : Fin r → ℕ}
    (h : FiniteInterlacing n lam mu)
    (row : Fin (r + 1)) (sign : Bool) :
    (gtChannelCharacteristicPolynomial n lam).derivative.eval
      (signedNode (ambientShift n lam) (row, sign)) ≠ 0 := by
  cases sign
  · simp only [signedNode, Bool.false_eq_true, ↓reduceIte,
      gtChannelCharacteristic_derivative_eval_neg, neg_ne_zero]
    exact h.activeDenominator_ne_zero row
  · simp only [signedNode, ↓reduceIte,
      gtChannelCharacteristic_derivative_eval_pos]
    exact h.activeDenominator_ne_zero row

theorem characteristicResidue_unique_of_resolvent
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (nodes : ι → ℝ) (hinjective : Function.Injective nodes)
    (numerator : Polynomial ℝ) (weight : ι → ℝ)
    (hresolvent : ∀ z : ℝ, (∀ i : ι, z ≠ nodes i) →
      numerator.eval z /
          (Lagrange.nodal (Finset.univ : Finset ι) nodes).eval z =
        ∑ i : ι, weight i / (z - nodes i))
    (i : ι) :
    weight i = numerator.eval (nodes i) /
      (Lagrange.nodal (Finset.univ : Finset ι) nodes).derivative.eval
        (nodes i) := by
  classical
  let characteristic : Polynomial ℝ :=
    Lagrange.nodal (Finset.univ : Finset ι) nodes
  have hderivative (j : ι) :
      characteristic.derivative.eval (nodes j) ≠ 0 := by
    intro hzero
    have hweight := Lagrange.nodalWeight_ne_zero
      (s := (Finset.univ : Finset ι)) (v := nodes)
      hinjective.injOn (Finset.mem_univ j)
    rw [Lagrange.nodalWeight_eq_eval_derivative_nodal
      (Finset.mem_univ j)] at hweight
    exact hweight (by simp [characteristic, hzero])
  let values : ι → ℝ := fun j =>
    weight j * characteristic.derivative.eval (nodes j)
  let interpolation : Polynomial ℝ :=
    Lagrange.interpolate (Finset.univ : Finset ι) nodes values
  have hinterpolation (z : ℝ) (hz : ∀ j : ι, z ≠ nodes j) :
      interpolation.eval z / characteristic.eval z =
        ∑ j : ι, weight j / (z - nodes j) := by
    have hz' : ∀ j ∈ (Finset.univ : Finset ι), z ≠ nodes j := by
      intro j _
      exact hz j
    have hvalue := Lagrange.eval_interpolate_not_at_node
      (s := (Finset.univ : Finset ι)) (v := nodes) (x := z)
      values hz'
    have hnonzero : characteristic.eval z ≠ 0 :=
      Lagrange.eval_nodal_not_at_node hz'
    change
      (Lagrange.interpolate (Finset.univ : Finset ι) nodes values).eval z /
          characteristic.eval z = _
    rw [hvalue, mul_div_cancel_left₀ _ hnonzero]
    apply Finset.sum_congr rfl
    intro j _
    rw [Lagrange.nodalWeight_eq_eval_derivative_nodal
      (Finset.mem_univ j)]
    dsimp [values]
    change
      (characteristic.derivative.eval (nodes j))⁻¹ *
        (z - nodes j)⁻¹ *
        (weight j * characteristic.derivative.eval (nodes j)) =
        weight j / (z - nodes j)
    have hsub : z - nodes j ≠ 0 := sub_ne_zero.mpr (hz j)
    field_simp [hderivative j, hsub]
  have hpoly : numerator = interpolation := by
    apply Polynomial.eq_of_infinite_eval_eq
    refine (Set.finite_range nodes).infinite_compl.mono ?_
    intro z hz
    have haway : ∀ j : ι, z ≠ nodes j := by
      intro j heq
      exact hz ⟨j, heq.symm⟩
    have hnonzero : characteristic.eval z ≠ 0 :=
      Lagrange.eval_nodal_not_at_node
        (fun j _ => haway j)
    exact (div_left_inj' hnonzero).mp
      ((hresolvent z haway).trans (hinterpolation z haway).symm)
  apply (eq_div_iff (hderivative i)).2
  calc
    weight i * characteristic.derivative.eval (nodes i) = values i := rfl
    _ = interpolation.eval (nodes i) :=
      (Lagrange.eval_interpolate_at_node values hinjective.injOn
        (Finset.mem_univ i)).symm
    _ = numerator.eval (nodes i) := by rw [hpoly]

theorem characteristicResidue_scaled_unique_of_resolvent
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (nodes : ι → ℝ) (hinjective : Function.Injective nodes)
    (numerator : Polynomial ℝ) (weight : ι → ℝ) (scale : ℝ)
    (hresolvent : ∀ z : ℝ, (∀ i : ι, z ≠ nodes i) →
      scale * numerator.eval z /
          (Lagrange.nodal (Finset.univ : Finset ι) nodes).eval z =
        ∑ i : ι, weight i / (z - nodes i))
    (i : ι) :
    weight i = scale * numerator.eval (nodes i) /
      (Lagrange.nodal (Finset.univ : Finset ι) nodes).derivative.eval
        (nodes i) := by
  have h := characteristicResidue_unique_of_resolvent
    nodes hinjective (Polynomial.C scale * numerator) weight (by
      intro z hz
      simpa [Polynomial.eval_mul] using hresolvent z hz) i
  simpa [Polynomial.eval_mul] using h

theorem FiniteInterlacing.gtChannel_positiveWeight_eq_mul_plusProbability_of_resolvent
    {r n : ℕ} {lam : Fin (r + 1) → ℕ} {mu : Fin r → ℕ}
    (h : FiniteInterlacing n lam mu)
    (weight : Fin (r + 1) × Bool → ℝ) (scale : ℝ)
    (hresolvent : ∀ z : ℝ,
      (∀ i : Fin (r + 1) × Bool,
        z ≠ signedNode (ambientShift n lam) i) →
      scale * (channelNumeratorPolynomial (wallShift n r)
          (stabilizerShift n mu)).eval z /
          (gtChannelCharacteristicPolynomial n lam).eval z =
        ∑ i : Fin (r + 1) × Bool,
          weight i / (z - signedNode (ambientShift n lam) i))
    (row : Fin (r + 1)) :
    weight (row, true) = scale * plusProbability n lam mu row := by
  rw [plusProbability_eq_gtCharacteristic_residue lam mu row]
  have hresidue := characteristicResidue_scaled_unique_of_resolvent
    (signedNode (ambientShift n lam))
    (signedNode_injective h.ambientShift_pos
      h.ambientShift_strictAnti.injective)
    (channelNumeratorPolynomial (wallShift n r)
      (stabilizerShift n mu)) weight scale hresolvent (row, true)
  simpa [signedNode, gtChannelCharacteristicPolynomial,
    signedAmbientCharacteristic, div_eq_mul_inv, mul_assoc] using hresidue

end HigherYoungAllRankGTCharacteristicResidue

end

namespace HigherHarmonicYoung

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000

open scoped BigOperators

namespace AllRankCartanCharacteristicInterpolation

open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherHarmonicYoung.MixedSignature
open MetricCodes.Spherical.HigherChannel
open MetricCodes.Spherical.HigherYoungAllRankGTCharacteristicResidue

def cartanCharacteristicInterpolationProjector
    {ι V : Type*} [Fintype ι] [DecidableEq ι]
    [AddCommGroup V] [Module ℝ V]
    (nodes : ι → ℝ) (T : Module.End ℝ V) (i : ι) :
    Module.End ℝ V :=
  Polynomial.aeval T (Lagrange.basis Finset.univ nodes i)

theorem cartanCharacteristicInterpolationProjector_apply_of_eigenvector
    {ι V : Type*} [Fintype ι] [DecidableEq ι]
    [AddCommGroup V] [Module ℝ V]
    (nodes : ι → ℝ) (T : Module.End ℝ V)
    (hnode : Function.Injective nodes)
    (i j : ι) (x : V) (hx : T x = nodes j • x) :
    cartanCharacteristicInterpolationProjector nodes T i x =
      if i = j then x else 0 := by
  unfold cartanCharacteristicInterpolationProjector
  rw [Module.End.aeval_apply_of_mem_apply_eq_smul hx]
  by_cases hij : i = j
  · subst j
    rw [Lagrange.eval_basis_self hnode.injOn (Finset.mem_univ i)]
    simp
  · rw [Lagrange.eval_basis_of_ne hij (Finset.mem_univ j)]
    simp [hij]

theorem cartanCharacteristicInterpolationBasis_mul_eq_nodal
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (nodes : ι → ℝ) (i : ι) :
    (Polynomial.X - Polynomial.C (nodes i)) *
        Lagrange.basis Finset.univ nodes i =
      Polynomial.C (Lagrange.nodalWeight Finset.univ nodes i) *
        Lagrange.nodal Finset.univ nodes := by
  rw [Lagrange.basis_eq_prod_sub_inv_mul_nodal_div (Finset.mem_univ i),
    ← Lagrange.nodal_erase_eq_nodal_div (Finset.mem_univ i),
    Lagrange.nodal_eq_mul_nodal_erase (Finset.mem_univ i)]
  ring

theorem signedAmbientCharacteristicNodes_injective
    {r n : ℕ} {lam : Fin (r + 1) → ℕ} {mu : Fin r → ℕ}
    (h : FiniteInterlacing n lam mu) :
    Function.Injective (signedNode (ambientShift n lam)) :=
  signedNode_injective h.ambientShift_pos h.ambientShift_strictAnti.injective

end AllRankCartanCharacteristicInterpolation

end

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 600000

open scoped BigOperators TensorProduct

namespace AllRankGTRelativeCasimirProjector

open MetricCodes.Spherical.HigherChannel
open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherHarmonicYoung.MixedSignature

def gtTensorCasimir {r n : ℕ} (lam : Fin (r + 1) → ℕ) :
    Module.End ℝ (SpherePacking.Euclidean n ⊗[ℝ]
      HarmonicYoungSpace (n := n) lam) :=
  (2 : ℝ)⁻¹ • ∑ a : Fin n, ∑ b : Fin n,
    -((ClebschRotation.tensorAmbientRotation lam a b).comp
      (ClebschRotation.tensorAmbientRotation lam a b))

theorem gtTensorCasimir_intertwiner {r n : ℕ}
    (source target : Fin (r + 1) → ℕ)
    (A : HarmonicYoungSpace (n := n) source →ₗ[ℝ]
      (SpherePacking.Euclidean n ⊗[ℝ]
        HarmonicYoungSpace (n := n) target))
    (hA : ∀ a b : Fin n,
      A.comp (youngAmbientRotation source a b) =
        (ClebschRotation.tensorAmbientRotation target a b).comp A) :
    (gtTensorCasimir target).comp A =
      A.comp (youngAmbientCasimir source) := by
  apply LinearMap.ext
  intro p
  have hrot (a b : Fin n)
      (q : HarmonicYoungSpace (n := n) source) :
      ClebschRotation.tensorAmbientRotation target a b (A q) =
        A (youngAmbientRotation source a b q) :=
    (LinearMap.congr_fun (hA a b) q).symm
  simp only [LinearMap.comp_apply, gtTensorCasimir, youngAmbientCasimir,
    LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.neg_apply]
  simp_rw [hrot]
  simp [map_sum, map_neg, map_smul]

theorem gtTensorCasimir_channel {r n : ℕ}
    (source target : Fin (r + 1) → ℕ)
    (A : HarmonicYoungSpace (n := n) source →ₗ[ℝ]
      (SpherePacking.Euclidean n ⊗[ℝ]
        HarmonicYoungSpace (n := n) target))
    (hA : ∀ a b : Fin n,
      A.comp (youngAmbientRotation source a b) =
        (ClebschRotation.tensorAmbientRotation target a b).comp A)
    (p : HarmonicYoungSpace (n := n) source) :
    gtTensorCasimir target (A p) =
      allRankCasimirEigenvalue n source • A p := by
  have h := LinearMap.congr_fun
    (gtTensorCasimir_intertwiner source target A hA) p
  rw [youngAmbientCasimir_allRank_eq_smul_id] at h
  simpa using h

def gtRelativeCasimir {r n : ℕ} (lam : Fin (r + 1) → ℕ) :
    Module.End ℝ (SpherePacking.Euclidean n ⊗[ℝ]
      HarmonicYoungSpace (n := n) lam) :=
  (2 : ℝ)⁻¹ • (gtTensorCasimir lam -
    (allRankCasimirEigenvalue n lam + 1) • LinearMap.id)

theorem gtRelativeCasimir_channel {r n : ℕ}
    (source target : Fin (r + 1) → ℕ)
    (A : HarmonicYoungSpace (n := n) source →ₗ[ℝ]
      (SpherePacking.Euclidean n ⊗[ℝ]
        HarmonicYoungSpace (n := n) target))
    (hA : ∀ a b : Fin n,
      A.comp (youngAmbientRotation source a b) =
        (ClebschRotation.tensorAmbientRotation target a b).comp A)
    (p : HarmonicYoungSpace (n := n) source) :
    gtRelativeCasimir target (A p) =
      ((allRankCasimirEigenvalue n source -
          allRankCasimirEigenvalue n target - 1) / 2) • A p := by
  simp only [gtRelativeCasimir, LinearMap.smul_apply,
    LinearMap.sub_apply, LinearMap.id_apply,
    gtTensorCasimir_channel source target A hA]
  rw [← sub_smul, smul_smul]
  congr 1
  ring

theorem gtRelativeCasimir_raise_eigenvalue {r n : ℕ}
    (target : Fin (r + 1) → ℕ) (row : Fin (r + 1)) :
    (allRankCasimirEigenvalue n (raiseWeight target row) -
      allRankCasimirEigenvalue n target - 1) / 2 =
      ambientShift n target row := by
  change
    (adjacentCasimirEigenvalue n (raiseWeight target row) -
      adjacentCasimirEigenvalue n target - 1) / 2 = _
  rw [adjacentCasimirEigenvalue_raiseWeight]
  unfold ambientShift
  ring

theorem gtRelativeCasimir_lower_eigenvalue {r n : ℕ}
    (target source : Fin (r + 1) → ℕ) (row : Fin (r + 1))
    (hsource : target = raiseWeight source row) :
    (allRankCasimirEigenvalue n source -
      allRankCasimirEigenvalue n target - 1) / 2 =
      -ambientShift n target row := by
  subst target
  change
    (adjacentCasimirEigenvalue n source -
      adjacentCasimirEigenvalue n (raiseWeight source row) - 1) / 2 = _
  rw [adjacentCasimirEigenvalue_raiseWeight]
  unfold ambientShift raiseWeight
  simp only [Function.update_self, Nat.cast_add, Nat.cast_one]
  ring

theorem gtRelativeCasimir_raise_channel {r n : ℕ}
    (target : Fin (r + 1) → ℕ) (row : Fin (r + 1))
    (A : HarmonicYoungSpace (n := n) (raiseWeight target row) →ₗ[ℝ]
      (SpherePacking.Euclidean n ⊗[ℝ]
        HarmonicYoungSpace (n := n) target))
    (hA : ∀ a b : Fin n,
      A.comp (youngAmbientRotation (raiseWeight target row) a b) =
        (ClebschRotation.tensorAmbientRotation target a b).comp A)
    (p : HarmonicYoungSpace (n := n) (raiseWeight target row)) :
    gtRelativeCasimir target (A p) =
      signedNode (ambientShift n target) (row, true) • A p := by
  rw [gtRelativeCasimir_channel _ _ A hA,
    gtRelativeCasimir_raise_eigenvalue]
  rfl

theorem gtRelativeCasimir_lower_channel {r n : ℕ}
    (target source : Fin (r + 1) → ℕ) (row : Fin (r + 1))
    (hsource : target = raiseWeight source row)
    (A : HarmonicYoungSpace (n := n) source →ₗ[ℝ]
      (SpherePacking.Euclidean n ⊗[ℝ]
        HarmonicYoungSpace (n := n) target))
    (hA : ∀ a b : Fin n,
      A.comp (youngAmbientRotation source a b) =
        (ClebschRotation.tensorAmbientRotation target a b).comp A)
    (p : HarmonicYoungSpace (n := n) source) :
    gtRelativeCasimir target (A p) =
      signedNode (ambientShift n target) (row, false) • A p := by
  rw [gtRelativeCasimir_channel source target A hA,
    gtRelativeCasimir_lower_eigenvalue target source row hsource]
  rfl

def gtCharacteristicProjector {r n : ℕ}
    (target : Fin (r + 1) → ℕ) (z : Fin (r + 1) × Bool) :
    Module.End ℝ (SpherePacking.Euclidean n ⊗[ℝ]
      HarmonicYoungSpace (n := n) target) :=
  Polynomial.aeval (gtRelativeCasimir target)
    (Lagrange.basis Finset.univ (signedNode (ambientShift n target)) z)

end AllRankGTRelativeCasimirProjector

end

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 600000

open scoped BigOperators InnerProductSpace TensorProduct

namespace AllRankGTCompressedResolvent

open MetricCodes.Spherical.HigherChannel
open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankCartanCharacteristicInterpolation
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGelfandTsetlinCanonicalFibre
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTRelativeCasimirProjector
open MetricCodes.Spherical.HigherRepresentationGraph
open MetricCodes.Spherical.HigherYoungAllRankGTCharacteristicResidue

def canonicalGelfandTsetlinAxisTensor
    {r n : ℕ} (lam : Fin (r + 2) → ℕ)
    (mu : Fin (r + 1) → ℕ) (h : Interlaces lam mu)
    (hgram : PositiveGelfandTsetlinFischerGram (n := n) lam mu h) :
    HarmonicYoungSpace (n := n) mu →ₗ[ℝ]
      (SpherePacking.Euclidean (n + 1) ⊗[ℝ]
        HarmonicYoungSpace (n := n + 1) lam) :=
  (TensorProduct.mk ℝ (SpherePacking.Euclidean (n + 1))
      (HarmonicYoungSpace (n := n + 1) lam)
      (EuclideanSpace.basisFun (Fin (n + 1)) ℝ (Fin.last n))).comp
    (canonicalGelfandTsetlinFibre lam mu h hgram).toLinearMap

@[simp] theorem canonicalGelfandTsetlinAxisTensor_apply
    {r n : ℕ} (lam : Fin (r + 2) → ℕ)
    (mu : Fin (r + 1) → ℕ) (h : Interlaces lam mu)
    (hgram : PositiveGelfandTsetlinFischerGram (n := n) lam mu h)
    (p : HarmonicYoungSpace (n := n) mu) :
    canonicalGelfandTsetlinAxisTensor lam mu h hgram p =
      (EuclideanSpace.basisFun (Fin (n + 1)) ℝ (Fin.last n)) ⊗ₜ[ℝ]
        canonicalGelfandTsetlinFibre lam mu h hgram p := rfl

theorem canonicalGelfandTsetlinAxisTensor_inner
    {r n : ℕ} (lam : Fin (r + 2) → ℕ)
    (mu : Fin (r + 1) → ℕ) (h : Interlaces lam mu)
    (hgram : PositiveGelfandTsetlinFischerGram (n := n) lam mu h)
    (p q : HarmonicYoungSpace (n := n) mu) :
    ⟪canonicalGelfandTsetlinAxisTensor lam mu h hgram p,
      canonicalGelfandTsetlinAxisTensor lam mu h hgram q⟫_ℝ =
      ⟪p, q⟫_ℝ := by
  rw [canonicalGelfandTsetlinAxisTensor_apply,
    canonicalGelfandTsetlinAxisTensor_apply, TensorProduct.inner_tmul,
    (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).inner_eq_one,
    one_mul, (canonicalGelfandTsetlinFibre lam mu h hgram).inner_map_map]
  rfl

def signedCharacteristicProjector {r : ℕ}
    {V : Type*} [AddCommGroup V] [Module ℝ V]
    (L : Fin (r + 1) → ℝ) (T : Module.End ℝ V)
    (i : Fin (r + 1) × Bool) : Module.End ℝ V :=
  Polynomial.aeval T
    (Lagrange.basis Finset.univ (signedNode L) i)

theorem sum_signedCharacteristicProjector
    {r : ℕ} {V : Type*} [AddCommGroup V] [Module ℝ V]
    (L : Fin (r + 1) → ℝ)
    (hL : Function.Injective (signedNode L))
    (T : Module.End ℝ V) :
    (∑ i : Fin (r + 1) × Bool,
      signedCharacteristicProjector L T i) = LinearMap.id := by
  classical
  unfold signedCharacteristicProjector
  rw [← map_sum]
  have hsum := Lagrange.sum_basis
    (s := (Finset.univ : Finset (Fin (r + 1) × Bool)))
    hL.injOn (Finset.univ_nonempty)
  rw [hsum]
  exact Polynomial.aeval_one T

theorem signedNode_sub_mul_basis
    {r : ℕ} (L : Fin (r + 1) → ℝ)
    (i : Fin (r + 1) × Bool) :
    (Polynomial.X - Polynomial.C (signedNode L i)) *
        Lagrange.basis Finset.univ (signedNode L) i =
      Polynomial.C
        (Lagrange.nodalWeight Finset.univ (signedNode L) i) *
        signedAmbientCharacteristic L := by
  exact cartanCharacteristicInterpolationBasis_mul_eq_nodal
    (signedNode L) i

theorem signedCharacteristicProjector_eigen_of_aeval_apply
    {r : ℕ} {V : Type*} [AddCommGroup V] [Module ℝ V]
    (L : Fin (r + 1) → ℝ) (T : Module.End ℝ V)
    (i : Fin (r + 1) × Bool) (v : V)
    (hchar : Polynomial.aeval T (signedAmbientCharacteristic L) v = 0) :
    T (signedCharacteristicProjector L T i v) =
      signedNode L i • signedCharacteristicProjector L T i v := by
  have hzero := congrArg (Polynomial.aeval T)
    (signedNode_sub_mul_basis L i)
  simp only [map_mul, Polynomial.aeval_sub, Polynomial.aeval_X,
    Polynomial.aeval_C] at hzero
  have happly := LinearMap.congr_fun hzero v
  apply sub_eq_zero.mp
  simpa [signedCharacteristicProjector,
    Module.algebraMap_end_eq_smul_id,
    LinearMap.sub_apply, hchar] using happly

end AllRankGTCompressedResolvent

end

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 600000

open scoped BigOperators TensorProduct

namespace AllRankGTRelativeCasimirPureAxis

open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherHarmonicYoung.ClebschRotation
open MetricCodes.Spherical.HigherHarmonicYoung.MixedSignature
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTRelativeCasimirProjector

def gtEuclideanCasimir (n : ℕ) :
    Module.End ℝ (SpherePacking.Euclidean n) :=
  (2 : ℝ)⁻¹ • ∑ a : Fin n, ∑ b : Fin n,
    -((euclideanAmbientRotation a b).comp
      (euclideanAmbientRotation a b))

theorem gtEuclideanCasimir_eq_smul_id (n : ℕ) :
    gtEuclideanCasimir n = ((n : ℝ) - 1) • LinearMap.id := by
  apply LinearMap.ext
  intro v
  ext k
  simp [gtEuclideanCasimir, euclideanAmbientRotation_apply,
    EuclideanSpace.basisFun_apply, PiLp.single_apply, Pi.single_apply]
  ring

theorem gtTensorCasimir_tmul {r n : ℕ}
    (lam : Fin (r + 1) → ℕ)
    (v : SpherePacking.Euclidean n)
    (p : HarmonicYoungSpace (n := n) lam) :
    gtTensorCasimir lam (v ⊗ₜ[ℝ] p) =
      (2 : ℝ)⁻¹ • ∑ a : Fin n, ∑ b : Fin n,
        -(((euclideanAmbientRotation a b
              (euclideanAmbientRotation a b v)) ⊗ₜ[ℝ] p +
            (euclideanAmbientRotation a b v) ⊗ₜ[ℝ]
              (youngAmbientRotation lam a b p)) +
          ((euclideanAmbientRotation a b v) ⊗ₜ[ℝ]
              (youngAmbientRotation lam a b p) +
            v ⊗ₜ[ℝ]
              (youngAmbientRotation lam a b
                (youngAmbientRotation lam a b p)))) := by
  simp only [gtTensorCasimir, LinearMap.smul_apply,
    LinearMap.sum_apply, LinearMap.neg_apply, LinearMap.comp_apply]
  congr 1

def gtMixedRotationOperator {r n : ℕ}
    (lam : Fin (r + 1) → ℕ) :
    Module.End ℝ (SpherePacking.Euclidean n ⊗[ℝ]
      HarmonicYoungSpace (n := n) lam) :=
  ∑ a : Fin n, ∑ b : Fin n,
    TensorProduct.map (euclideanAmbientRotation a b)
      (youngAmbientRotation lam a b)

@[simp] theorem gtMixedRotationOperator_tmul {r n : ℕ}
    (lam : Fin (r + 1) → ℕ)
    (v : SpherePacking.Euclidean n)
    (p : HarmonicYoungSpace (n := n) lam) :
    gtMixedRotationOperator lam (v ⊗ₜ[ℝ] p) =
      ∑ a : Fin n, ∑ b : Fin n,
        (euclideanAmbientRotation a b v) ⊗ₜ[ℝ]
          (youngAmbientRotation lam a b p) := by
  simp [gtMixedRotationOperator, TensorProduct.map_tmul]

theorem gtEuclideanCasimir_tmul
    {r n : ℕ} (lam : Fin (r + 1) → ℕ)
    (v : SpherePacking.Euclidean n)
    (p : HarmonicYoungSpace (n := n) lam) :
    (gtEuclideanCasimir n v) ⊗ₜ[ℝ] p =
      (2 : ℝ)⁻¹ • ∑ a : Fin n, ∑ b : Fin n,
        -((euclideanAmbientRotation a b
          (euclideanAmbientRotation a b v)) ⊗ₜ[ℝ] p) := by
  simp only [gtEuclideanCasimir, LinearMap.smul_apply,
    LinearMap.sum_apply, LinearMap.neg_apply, LinearMap.comp_apply]
  rw [← TensorProduct.smul_tmul']
  congr 1
  change
    ((TensorProduct.mk ℝ (SpherePacking.Euclidean n)
      (HarmonicYoungSpace (n := n) lam)).flip p)
        (∑ a : Fin n, ∑ b : Fin n,
          -(euclideanAmbientRotation a b
            (euclideanAmbientRotation a b v))) = _
  rw [map_sum]
  simp_rw [map_sum, map_neg]
  rfl

theorem gtYoungCasimir_tmul
    {r n : ℕ} (lam : Fin (r + 1) → ℕ)
    (v : SpherePacking.Euclidean n)
    (p : HarmonicYoungSpace (n := n) lam) :
    v ⊗ₜ[ℝ] (youngAmbientCasimir lam p) =
      (2 : ℝ)⁻¹ • ∑ a : Fin n, ∑ b : Fin n,
        -(v ⊗ₜ[ℝ]
          (youngAmbientRotation lam a b
            (youngAmbientRotation lam a b p))) := by
  simp only [youngAmbientCasimir, LinearMap.smul_apply,
    LinearMap.sum_apply, LinearMap.neg_apply, LinearMap.comp_apply]
  rw [TensorProduct.tmul_smul]
  congr 1
  change
    ((TensorProduct.mk ℝ (SpherePacking.Euclidean n)
      (HarmonicYoungSpace (n := n) lam)) v)
        (∑ a : Fin n, ∑ b : Fin n,
          -(youngAmbientRotation lam a b
            (youngAmbientRotation lam a b p))) = _
  rw [map_sum]
  simp_rw [map_sum, map_neg]
  rfl

theorem gtTensorCasimir_tmul_eq_vector_add_young_sub_mixed
    {r n : ℕ} (lam : Fin (r + 1) → ℕ)
    (v : SpherePacking.Euclidean n)
    (p : HarmonicYoungSpace (n := n) lam) :
    gtTensorCasimir lam (v ⊗ₜ[ℝ] p) =
      (gtEuclideanCasimir n v) ⊗ₜ[ℝ] p +
        v ⊗ₜ[ℝ] (youngAmbientCasimir lam p) -
          gtMixedRotationOperator lam (v ⊗ₜ[ℝ] p) := by
  rw [gtTensorCasimir_tmul, gtEuclideanCasimir_tmul,
    gtYoungCasimir_tmul, gtMixedRotationOperator_tmul]
  simp_rw [Finset.smul_sum]
  rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro a _
  rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro b _
  module

theorem gtRelativeCasimir_tmul_eq_scalar_sub_mixed
    {r n : ℕ} (lam : Fin (r + 1) → ℕ)
    (v : SpherePacking.Euclidean n)
    (p : HarmonicYoungSpace (n := n) lam) :
    gtRelativeCasimir lam (v ⊗ₜ[ℝ] p) =
      (((n : ℝ) - 2) / 2) • (v ⊗ₜ[ℝ] p) -
        (2 : ℝ)⁻¹ • gtMixedRotationOperator lam (v ⊗ₜ[ℝ] p) := by
  simp only [gtRelativeCasimir, LinearMap.smul_apply,
    LinearMap.sub_apply, LinearMap.id_apply]
  rw [gtTensorCasimir_tmul_eq_vector_add_young_sub_mixed,
    gtEuclideanCasimir_eq_smul_id,
    youngAmbientCasimir_allRank_eq_smul_id]
  simp only [LinearMap.smul_apply, LinearMap.id_apply]
  rw [← TensorProduct.smul_tmul', TensorProduct.tmul_smul]
  module

end AllRankGTRelativeCasimirPureAxis

namespace AllRankCartanCharacteristicProjector

open MetricCodes.Spherical.HigherChannel
open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankCartanCharacteristicInterpolation
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTRelativeCasimirProjector
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRowMickelssonWeightHomogeneity
open MetricCodes.Spherical.HigherHarmonicYoung.MixedSignature

def allRankCartanCharacteristicProjector {r n : ℕ}
    (target : Fin (r + 1) → ℕ) (channel : Fin (r + 1) × Bool) :
    Module.End ℝ (SpherePacking.Euclidean n ⊗[ℝ]
      HarmonicYoungSpace (n := n) target) :=
  cartanCharacteristicInterpolationProjector
    (signedNode (ambientShift n target))
    (gtRelativeCasimir target) channel

theorem allRankCartanCharacteristicProjector_apply_eigenvector
    {r n : ℕ} (target : Fin (r + 1) → ℕ)
    (mu : Fin r → ℕ) (h : FiniteInterlacing n target mu)
    (selected actual : Fin (r + 1) × Bool)
    (x : SpherePacking.Euclidean n ⊗[ℝ]
      HarmonicYoungSpace (n := n) target)
    (hx : gtRelativeCasimir target x =
      signedNode (ambientShift n target) actual • x) :
    allRankCartanCharacteristicProjector target selected x =
      if selected = actual then x else 0 := by
  exact cartanCharacteristicInterpolationProjector_apply_of_eigenvector
    (signedNode (ambientShift n target)) (gtRelativeCasimir target)
    (signedAmbientCharacteristicNodes_injective h)
    selected actual x hx

theorem allRankCartanCharacteristicProjector_raise_channel
    {r n : ℕ} (target : Fin (r + 1) → ℕ)
    (mu : Fin r → ℕ) (h : FiniteInterlacing n target mu)
    (selected : Fin (r + 1) × Bool) (row : Fin (r + 1))
    (A : HarmonicYoungSpace (n := n) (raiseWeight target row) →ₗ[ℝ]
      (SpherePacking.Euclidean n ⊗[ℝ]
        HarmonicYoungSpace (n := n) target))
    (hA : ∀ a b : Fin n,
      A.comp (youngAmbientRotation (raiseWeight target row) a b) =
        (ClebschRotation.tensorAmbientRotation target a b).comp A)
    (p : HarmonicYoungSpace (n := n) (raiseWeight target row)) :
    allRankCartanCharacteristicProjector target selected (A p) =
      if selected = (row, true) then A p else 0 := by
  apply allRankCartanCharacteristicProjector_apply_eigenvector
    target mu h selected (row, true) (A p)
  exact gtRelativeCasimir_raise_channel target row A hA p

theorem allRankCartanCharacteristicProjector_lower_channel
    {r n : ℕ} (target : Fin (r + 1) → ℕ)
    (mu : Fin r → ℕ) (h : FiniteInterlacing n target mu)
    (selected : Fin (r + 1) × Bool)
    (row : Fin (r + 1)) (source : Fin (r + 1) → ℕ)
    (hsource : target = raiseWeight source row)
    (A : HarmonicYoungSpace (n := n) source →ₗ[ℝ]
      (SpherePacking.Euclidean n ⊗[ℝ]
        HarmonicYoungSpace (n := n) target))
    (hA : ∀ a b : Fin n,
      A.comp (youngAmbientRotation source a b) =
        (ClebschRotation.tensorAmbientRotation target a b).comp A)
    (p : HarmonicYoungSpace (n := n) source) :
    allRankCartanCharacteristicProjector target selected (A p) =
      if selected = (row, false) then A p else 0 := by
  apply allRankCartanCharacteristicProjector_apply_eigenvector
    target mu h selected (row, false) (A p)
  exact gtRelativeCasimir_lower_channel target source row hsource A hA p

theorem allRankCartanCharacteristicProjector_youngClebschLower
    {r n : ℕ} (target : Fin (r + 1) → ℕ)
    (mu : Fin r → ℕ) (h : FiniteInterlacing n target mu)
    (selected : Fin (r + 1) × Bool) (row : Fin (r + 1))
    (p : HarmonicYoungSpace (n := n) (raiseWeight target row)) :
    allRankCartanCharacteristicProjector target selected
        (youngClebschLower target (raiseWeight target row)
          (sum_raiseWeight target row) row p) =
      if selected = (row, true) then
        youngClebschLower target (raiseWeight target row)
          (sum_raiseWeight target row) row p
      else 0 := by
  exact allRankCartanCharacteristicProjector_raise_channel
    target mu h selected row
    (youngClebschLower target (raiseWeight target row)
      (sum_raiseWeight target row) row)
    (fun a b => ClebschRotation.youngClebschLower_rotation_intertwine
      target (raiseWeight target row) (sum_raiseWeight target row) row a b)
    p

end AllRankCartanCharacteristicProjector

end

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 700000

open scoped BigOperators InnerProductSpace TensorProduct

namespace AllRankGTAxisCompressedCharacteristicMinor

open MetricCodes.Spherical.HigherChannel
open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGelfandTsetlinCanonicalFibre
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTCompressedResolvent
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTRelativeCasimirProjector
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankCartanCharacteristicInterpolation
open MetricCodes.Spherical.HigherRepresentationGraph (Interlaces)
open MetricCodes.Spherical.HigherYoungAllRankGTCharacteristicResidue

def gtAxisCompressedSignedProjectorCoefficient
    {r n : ℕ} (lam : Fin (r + 2) → ℕ)
    (mu : Fin (r + 1) → ℕ) (h : Interlaces lam mu)
    (hgram : PositiveGelfandTsetlinFischerGram (n := n) lam mu h)
    (p q : HarmonicYoungSpace (n := n) mu)
    (channel : Fin (r + 2) × Bool) : ℝ :=
  ⟪canonicalGelfandTsetlinAxisTensor lam mu h hgram p,
    signedCharacteristicProjector
      (ambientShift (n + 1) lam)
      (gtRelativeCasimir (n := n + 1) lam) channel
        (canonicalGelfandTsetlinAxisTensor lam mu h hgram q)⟫_ℝ

def gtAxisCompressedCharacteristicMinor
    {r n : ℕ} (lam : Fin (r + 2) → ℕ)
    (mu : Fin (r + 1) → ℕ) (h : Interlaces lam mu)
    (hgram : PositiveGelfandTsetlinFischerGram (n := n) lam mu h)
    (p q : HarmonicYoungSpace (n := n) mu) : Polynomial ℝ :=
  Lagrange.interpolate Finset.univ
    (signedNode (ambientShift (n + 1) lam))
      (fun channel : Fin (r + 2) × Bool =>
        (gtChannelCharacteristicPolynomial (n + 1) lam).derivative.eval
            (signedNode (ambientShift (n + 1) lam) channel) *
          gtAxisCompressedSignedProjectorCoefficient
            lam mu h hgram p q channel)

theorem gtAxisCompressedCharacteristicMinor_eval_signedNode
    {r n : ℕ} (lam : Fin (r + 2) → ℕ)
    (mu : Fin (r + 1) → ℕ) (h : Interlaces lam mu)
    (hgram : PositiveGelfandTsetlinFischerGram (n := n) lam mu h)
    (hfinite : FiniteInterlacing (n + 1) lam mu)
    (p q : HarmonicYoungSpace (n := n) mu)
    (channel : Fin (r + 2) × Bool) :
    (gtAxisCompressedCharacteristicMinor lam mu h hgram p q).eval
        (signedNode (ambientShift (n + 1) lam) channel) =
      (gtChannelCharacteristicPolynomial (n + 1) lam).derivative.eval
          (signedNode (ambientShift (n + 1) lam) channel) *
        gtAxisCompressedSignedProjectorCoefficient
          lam mu h hgram p q channel := by
  unfold gtAxisCompressedCharacteristicMinor
  exact Lagrange.eval_interpolate_at_node _
    (signedNode_injective hfinite.ambientShift_pos
      hfinite.ambientShift_strictAnti.injective).injOn
    (Finset.mem_univ channel)

theorem gtAxisCompressedCharacteristicMinor_degree_lt
    {r n : ℕ} (lam : Fin (r + 2) → ℕ)
    (mu : Fin (r + 1) → ℕ) (h : Interlaces lam mu)
    (hgram : PositiveGelfandTsetlinFischerGram (n := n) lam mu h)
    (hfinite : FiniteInterlacing (n + 1) lam mu)
    (p q : HarmonicYoungSpace (n := n) mu) :
    (gtAxisCompressedCharacteristicMinor lam mu h hgram p q).degree <
      (Finset.univ : Finset (Fin (r + 2) × Bool)).card := by
  unfold gtAxisCompressedCharacteristicMinor
  exact Lagrange.degree_interpolate_lt _
    (signedNode_injective hfinite.ambientShift_pos
      hfinite.ambientShift_strictAnti.injective).injOn

theorem sum_gtAxisCompressedSignedProjectorCoefficient
    {r n : ℕ} (lam : Fin (r + 2) → ℕ)
    (mu : Fin (r + 1) → ℕ) (h : Interlaces lam mu)
    (hgram : PositiveGelfandTsetlinFischerGram (n := n) lam mu h)
    (hfinite : FiniteInterlacing (n + 1) lam mu)
    (p q : HarmonicYoungSpace (n := n) mu) :
    (∑ channel : Fin (r + 2) × Bool,
      gtAxisCompressedSignedProjectorCoefficient
        lam mu h hgram p q channel) = ⟪p, q⟫_ℝ := by
  classical
  unfold gtAxisCompressedSignedProjectorCoefficient
  calc
    (∑ channel : Fin (r + 2) × Bool,
      ⟪canonicalGelfandTsetlinAxisTensor lam mu h hgram p,
        signedCharacteristicProjector
          (ambientShift (n + 1) lam)
          (gtRelativeCasimir (n := n + 1) lam) channel
            (canonicalGelfandTsetlinAxisTensor lam mu h hgram q)⟫_ℝ) =
      ⟪canonicalGelfandTsetlinAxisTensor lam mu h hgram p,
        (∑ channel : Fin (r + 2) × Bool,
          signedCharacteristicProjector
            (ambientShift (n + 1) lam)
            (gtRelativeCasimir (n := n + 1) lam) channel
              (canonicalGelfandTsetlinAxisTensor lam mu h hgram q))⟫_ℝ := by
        exact (map_sum
          (innerₛₗ ℝ (canonicalGelfandTsetlinAxisTensor lam mu h hgram p))
          (fun channel : Fin (r + 2) × Bool =>
            signedCharacteristicProjector
              (ambientShift (n + 1) lam)
              (gtRelativeCasimir (n := n + 1) lam) channel
                (canonicalGelfandTsetlinAxisTensor lam mu h hgram q))
          Finset.univ).symm
    _ = ⟪canonicalGelfandTsetlinAxisTensor lam mu h hgram p,
      (∑ channel : Fin (r + 2) × Bool,
        signedCharacteristicProjector
          (ambientShift (n + 1) lam)
          (gtRelativeCasimir (n := n + 1) lam) channel)
        (canonicalGelfandTsetlinAxisTensor lam mu h hgram q)⟫_ℝ := by
          rw [LinearMap.sum_apply]
    _ = ⟪p, q⟫_ℝ := by
      rw [sum_signedCharacteristicProjector
        (ambientShift (n + 1) lam)
        (signedNode_injective hfinite.ambientShift_pos
          hfinite.ambientShift_strictAnti.injective), LinearMap.id_apply,
        canonicalGelfandTsetlinAxisTensor_inner]

theorem gtAxisCompressedCharacteristicMinor_eq_sum_nodal_erase
    {r n : ℕ} (lam : Fin (r + 2) → ℕ)
    (mu : Fin (r + 1) → ℕ) (h : Interlaces lam mu)
    (hgram : PositiveGelfandTsetlinFischerGram (n := n) lam mu h)
    (hfinite : FiniteInterlacing (n + 1) lam mu)
    (p q : HarmonicYoungSpace (n := n) mu) :
    gtAxisCompressedCharacteristicMinor lam mu h hgram p q =
      ∑ channel : Fin (r + 2) × Bool,
        Polynomial.C
          (gtAxisCompressedSignedProjectorCoefficient
            lam mu h hgram p q channel) *
          Lagrange.nodal
            ((Finset.univ : Finset (Fin (r + 2) × Bool)).erase channel)
            (signedNode (ambientShift (n + 1) lam)) := by
  classical
  unfold gtAxisCompressedCharacteristicMinor
  rw [Lagrange.interpolate_apply]
  apply Finset.sum_congr rfl
  intro channel _
  rw [Lagrange.basis_eq_prod_sub_inv_mul_nodal_div
    (Finset.mem_univ channel),
    ← Lagrange.nodal_erase_eq_nodal_div (Finset.mem_univ channel),
    Lagrange.nodalWeight_eq_eval_derivative_nodal
      (Finset.mem_univ channel)]
  have hderivative :
      (gtChannelCharacteristicPolynomial (n + 1) lam).derivative.eval
        (signedNode (ambientShift (n + 1) lam) channel) ≠ 0 := by
    rcases channel with ⟨row, sign⟩
    exact FiniteInterlacing.gtChannelCharacteristic_derivative_eval_ne_zero
      hfinite row sign
  have hcharacteristic :
      Lagrange.nodal
        (Finset.univ : Finset (Fin (r + 2) × Bool))
        (signedNode (ambientShift (n + 1) lam)) =
        gtChannelCharacteristicPolynomial (n + 1) lam := rfl
  rw [hcharacteristic]
  rw [← mul_assoc, ← Polynomial.C_mul]
  congr 1
  congr 1
  field_simp [hderivative]

theorem gtAxisCompressedCharacteristicMinor_div_characteristic
    {r n : ℕ} (lam : Fin (r + 2) → ℕ)
    (mu : Fin (r + 1) → ℕ) (h : Interlaces lam mu)
    (hgram : PositiveGelfandTsetlinFischerGram (n := n) lam mu h)
    (hfinite : FiniteInterlacing (n + 1) lam mu)
    (p q : HarmonicYoungSpace (n := n) mu)
    (z : ℝ)
    (hz : ∀ channel : Fin (r + 2) × Bool,
      z ≠ signedNode (ambientShift (n + 1) lam) channel) :
    (gtAxisCompressedCharacteristicMinor lam mu h hgram p q).eval z /
        (gtChannelCharacteristicPolynomial (n + 1) lam).eval z =
      ∑ channel : Fin (r + 2) × Bool,
        gtAxisCompressedSignedProjectorCoefficient
            lam mu h hgram p q channel /
          (z - signedNode (ambientShift (n + 1) lam) channel) := by
  classical
  let nodes : Fin (r + 2) × Bool → ℝ :=
    signedNode (ambientShift (n + 1) lam)
  let characteristic : Polynomial ℝ :=
    gtChannelCharacteristicPolynomial (n + 1) lam
  let weights : Fin (r + 2) × Bool → ℝ :=
    gtAxisCompressedSignedProjectorCoefficient lam mu h hgram p q
  have hnonzero : characteristic.eval z ≠ 0 := by
    apply Lagrange.eval_nodal_not_at_node
    intro channel _
    exact hz channel
  have hvalue := Lagrange.eval_interpolate_not_at_node
    (s := (Finset.univ : Finset (Fin (r + 2) × Bool)))
    (v := nodes) (x := z)
    (fun channel => characteristic.derivative.eval (nodes channel) *
      weights channel)
    (fun channel _ => hz channel)
  change
    (Lagrange.interpolate Finset.univ nodes
      (fun channel => characteristic.derivative.eval (nodes channel) *
        weights channel)).eval z / characteristic.eval z = _
  have hcharacteristic :
      Lagrange.nodal (Finset.univ : Finset (Fin (r + 2) × Bool)) nodes =
        characteristic := rfl
  rw [hvalue, hcharacteristic, mul_div_cancel_left₀ _ hnonzero]
  apply Finset.sum_congr rfl
  intro channel _
  rw [Lagrange.nodalWeight_eq_eval_derivative_nodal
    (Finset.mem_univ channel)]
  have hderivative : characteristic.derivative.eval (nodes channel) ≠ 0 := by
    rcases channel with ⟨row, sign⟩
    exact FiniteInterlacing.gtChannelCharacteristic_derivative_eval_ne_zero
      hfinite row sign
  change
    (characteristic.derivative.eval (nodes channel))⁻¹ *
        (z - nodes channel)⁻¹ *
        (characteristic.derivative.eval (nodes channel) *
          weights channel) =
      weights channel / (z - nodes channel)
  field_simp [hderivative, sub_ne_zero.mpr (hz channel)]

theorem gtAxisCompressedSignedProjectorCoefficient_pos_eq_plusProbability_of_minor
    {r n : ℕ} (lam : Fin (r + 2) → ℕ)
    (mu : Fin (r + 1) → ℕ) (h : Interlaces lam mu)
    (hgram : PositiveGelfandTsetlinFischerGram (n := n) lam mu h)
    (hfinite : FiniteInterlacing (n + 1) lam mu)
    (p q : HarmonicYoungSpace (n := n) mu)
    (hminor : gtAxisCompressedCharacteristicMinor lam mu h hgram p q =
      Polynomial.C ⟪p, q⟫_ℝ *
        channelNumeratorPolynomial (wallShift (n + 1) (r + 1))
          (stabilizerShift (n + 1) mu))
    (row : Fin (r + 2)) :
    gtAxisCompressedSignedProjectorCoefficient
        lam mu h hgram p q (row, true) =
      ⟪p, q⟫_ℝ * plusProbability (n + 1) lam mu row := by
  apply FiniteInterlacing.gtChannel_positiveWeight_eq_mul_plusProbability_of_resolvent
    hfinite
    (gtAxisCompressedSignedProjectorCoefficient lam mu h hgram p q)
    ⟪p, q⟫_ℝ
  · intro z hz
    rw [← gtAxisCompressedCharacteristicMinor_div_characteristic
      lam mu h hgram hfinite p q z hz, hminor]
    simp [Polynomial.eval_mul]

end AllRankGTAxisCompressedCharacteristicMinor

namespace AllRankGTCartanHodgeSelector

open MetricCodes.Spherical.HigherChannel
open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankCartanCharacteristicProjector
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGelfandTsetlinCanonicalFibre
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTRelativeCasimirProjector
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankRawProjectedRaiseMickelsson
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRankGelfandTsetlinHarmonicIsometry
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRankInternalRowLowerGram
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRowAxialAdjointGram
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRowBaseAxisChannel
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRowDownstreamActualChannels
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRowMickelssonWeightHomogeneity
open MetricCodes.Spherical.HigherHarmonicYoung.MixedSignature
open MetricCodes.Spherical.HigherHarmonicYoung.UniversalBGGRootComplex
open MetricCodes.Spherical.HigherYoungArbitraryRowLoweringProjectedAxisWitness
open MetricCodes.Spherical.HigherYoungPenultimateRowProjectedLower
open MetricCodes.Spherical.HigherRepresentationGraph

def gtYoungAxisTensor {r n : ℕ}
    (lam : Fin (r + 1) → ℕ) (axis : SpherePacking.Euclidean n) :
    HarmonicYoungSpace (n := n) lam →ₗ[ℝ]
      (SpherePacking.Euclidean n ⊗[ℝ]
        HarmonicYoungSpace (n := n) lam) :=
  TensorProduct.mk ℝ (SpherePacking.Euclidean n)
    (HarmonicYoungSpace (n := n) lam) axis

@[simp] theorem gtYoungAxisTensor_apply {r n : ℕ}
    (lam : Fin (r + 1) → ℕ) (axis : SpherePacking.Euclidean n)
    (p : HarmonicYoungSpace (n := n) lam) :
    gtYoungAxisTensor lam axis p = axis ⊗ₜ[ℝ] p := rfl

theorem youngClebschLower_adjoint_comp_gtYoungAxisTensor
    {r n : ℕ} (low high : Fin (r + 1) → ℕ)
    (hdeg : (∑ i, high i) = (∑ i, low i) + 1)
    (row : Fin (r + 1)) (axis : SpherePacking.Euclidean n) :
    (youngClebschLower low high hdeg row).adjoint.comp
        (gtYoungAxisTensor low axis) =
      projectedCoordinateRaise high low hdeg row axis := by
  apply LinearMap.ext
  intro p
  exact youngClebschLower_adjoint_tmul low high hdeg row axis p

theorem gtYoungAxisTensor_adjoint_comp_youngClebschLower
    {r n : ℕ} (low high : Fin (r + 1) → ℕ)
    (hdeg : (∑ i, high i) = (∑ i, low i) + 1)
    (row : Fin (r + 1)) (axis : SpherePacking.Euclidean n) :
    (gtYoungAxisTensor low axis).adjoint.comp
        (youngClebschLower low high hdeg row) =
      projectedCoordinateLower low high hdeg row axis := by
  apply LinearMap.ext
  intro p
  apply ext_inner_left ℝ
  intro q
  calc
    ⟪q, (gtYoungAxisTensor low axis).adjoint
        (youngClebschLower low high hdeg row p)⟫_ℝ =
      ⟪gtYoungAxisTensor low axis q,
        youngClebschLower low high hdeg row p⟫_ℝ :=
        LinearMap.adjoint_inner_right (gtYoungAxisTensor low axis)
          q (youngClebschLower low high hdeg row p)
    _ = ⟪(youngClebschLower low high hdeg row).adjoint
          (gtYoungAxisTensor low axis q), p⟫_ℝ :=
        (LinearMap.adjoint_inner_left
          (youngClebschLower low high hdeg row) p
            (gtYoungAxisTensor low axis q)).symm
    _ = ⟪projectedCoordinateRaise high low hdeg row axis q, p⟫_ℝ := by
        rw [gtYoungAxisTensor_apply,
          youngClebschLower_adjoint_tmul]
    _ = ⟪q, projectedCoordinateLower low high hdeg row axis p⟫_ℝ :=
        projectedCoordinateRaise_inner high low hdeg row axis q p

theorem arbitraryRowSameAxisHarmonicRaise_eq_lowerScalar_smul_projectedCoordinateRaise
    {r n : ℕ} (low : Fin (r + 1) → ℕ) (hdom : Antitone low)
    (row : Fin (r + 1)) (k : Fin n)
    (p : HarmonicYoungSpace (n := n) low) :
    arbitraryRowSameAxisHarmonicRaise low hdom row k p =
      arbitraryRowAxialLowerScalar low row •
        projectedCoordinateRaise (raiseWeight low row) low
          (sum_raiseWeight low row) row
          (EuclideanSpace.basisFun (Fin n) ℝ k) p := by
  rw [projectedCoordinateRaise_eq_arbitraryRowSameAxisHarmonicRaise low hdom]
  simp [smul_smul, (arbitraryRowAxialLowerScalar_pos low row).ne']

theorem projectedCoordinateLower_sameAxisHarmonicRaise_eq_axisClebschGram
    {r n : ℕ} (low : Fin (r + 1) → ℕ) (hdom : Antitone low)
    (row : Fin (r + 1)) (k : Fin n)
    (p : HarmonicYoungSpace (n := n) low) :
    projectedCoordinateLower low (raiseWeight low row)
        (sum_raiseWeight low row) row
        (EuclideanSpace.basisFun (Fin n) ℝ k)
        (arbitraryRowSameAxisHarmonicRaise low hdom row k p) =
      arbitraryRowAxialLowerScalar low row •
        (gtYoungAxisTensor low (EuclideanSpace.basisFun (Fin n) ℝ k)).adjoint
          (((youngClebschLower low (raiseWeight low row)
              (sum_raiseWeight low row) row).comp
            (youngClebschLower low (raiseWeight low row)
              (sum_raiseWeight low row) row).adjoint)
            (gtYoungAxisTensor low (EuclideanSpace.basisFun (Fin n) ℝ k) p)) := by
  rw [arbitraryRowSameAxisHarmonicRaise_eq_lowerScalar_smul_projectedCoordinateRaise,
    map_smul]
  congr 1
  have hlower := LinearMap.congr_fun
    (gtYoungAxisTensor_adjoint_comp_youngClebschLower
      low (raiseWeight low row) (sum_raiseWeight low row) row
      (EuclideanSpace.basisFun (Fin n) ℝ k))
    (projectedCoordinateRaise (raiseWeight low row) low
      (sum_raiseWeight low row) row
      (EuclideanSpace.basisFun (Fin n) ℝ k) p)
  have hraise := LinearMap.congr_fun
    (youngClebschLower_adjoint_comp_gtYoungAxisTensor
      low (raiseWeight low row) (sum_raiseWeight low row) row
      (EuclideanSpace.basisFun (Fin n) ℝ k)) p
  simp only [LinearMap.comp_apply] at hraise
  simp only [LinearMap.comp_apply]
  rw [hraise]
  simpa only [LinearMap.comp_apply] using hlower.symm

def gtSelectedRowClebschRangeProjector {r n : ℕ}
    (low : Fin (r + 1) → ℕ) (row : Fin (r + 1)) :
    Module.End ℝ (SpherePacking.Euclidean n ⊗[ℝ]
      HarmonicYoungSpace (n := n) low) :=
  (internalRowLowerGramScalar (raiseWeight low row) row)⁻¹ •
    ((youngClebschLower low (raiseWeight low row)
      (sum_raiseWeight low row) row).comp
      (youngClebschLower low (raiseWeight low row)
        (sum_raiseWeight low row) row).adjoint)

theorem internalRowLowerGramScalar_raiseWeight_pos
    {r : ℕ} (low : Fin (r + 1) → ℕ)
    (hdom : Antitone low) (row : Fin (r + 1)) :
    0 < internalRowLowerGramScalar (raiseWeight low row) row := by
  apply internalRowLowerGramScalar_pos
  · simp [raiseWeight]
  · exact raiseWeight_strictly_removable low hdom row

theorem youngClebschLower_raiseWeight_adjoint_comp_self
    {r n : ℕ} (low : Fin (r + 1) → ℕ)
    (row : Fin (r + 1)) (hhigh : Antitone (raiseWeight low row)) :
    (youngClebschLower (n := n) low (raiseWeight low row)
      (sum_raiseWeight low row) row).adjoint.comp
      (youngClebschLower low (raiseWeight low row)
        (sum_raiseWeight low row) row) =
      internalRowLowerGramScalar (raiseWeight low row) row • LinearMap.id := by
  apply SpherePacking.HarmonicCoordinateOperators.adjoint_comp_self_of_inner
  intro p q
  exact youngClebschLower_inner_of_raisedSignature
    (raiseWeight low row) low row
    (loweredInternalYoungWeight_raiseWeight low row).symm
    (by simp [raiseWeight]) hhigh (sum_raiseWeight low row) p q

theorem gtSelectedRowClebschRangeProjector_youngClebschLower
    {r n : ℕ} (low : Fin (r + 1) → ℕ)
    (hdom : Antitone low) (row : Fin (r + 1))
    (hhigh : Antitone (raiseWeight low row))
    (p : HarmonicYoungSpace (n := n) (raiseWeight low row)) :
    gtSelectedRowClebschRangeProjector (n := n) low row
        (youngClebschLower low (raiseWeight low row)
          (sum_raiseWeight low row) row p) =
      youngClebschLower low (raiseWeight low row)
        (sum_raiseWeight low row) row p := by
  have hgram := LinearMap.congr_fun
    (youngClebschLower_raiseWeight_adjoint_comp_self
      (n := n) low row hhigh) p
  simp only [LinearMap.comp_apply, LinearMap.smul_apply,
    LinearMap.id_coe, id_eq] at hgram
  unfold gtSelectedRowClebschRangeProjector
  simp only [LinearMap.smul_apply, LinearMap.comp_apply]
  rw [hgram, map_smul, smul_smul]
  simp [(internalRowLowerGramScalar_raiseWeight_pos low hdom row).ne']

theorem projectedCoordinateLower_sameAxisHarmonicRaise_eq_selectedClebschProjector_compression
    {r n : ℕ} (low : Fin (r + 1) → ℕ) (hdom : Antitone low)
    (row : Fin (r + 1)) (k : Fin n)
    (p : HarmonicYoungSpace (n := n) low) :
    projectedCoordinateLower low (raiseWeight low row)
        (sum_raiseWeight low row) row
        (EuclideanSpace.basisFun (Fin n) ℝ k)
        (arbitraryRowSameAxisHarmonicRaise low hdom row k p) =
      (arbitraryRowAxialLowerScalar low row *
        internalRowLowerGramScalar (raiseWeight low row) row) •
          (gtYoungAxisTensor low (EuclideanSpace.basisFun (Fin n) ℝ k)).adjoint
            (gtSelectedRowClebschRangeProjector low row
              (gtYoungAxisTensor low (EuclideanSpace.basisFun (Fin n) ℝ k) p)) := by
  rw [projectedCoordinateLower_sameAxisHarmonicRaise_eq_axisClebschGram]
  unfold gtSelectedRowClebschRangeProjector
  simp only [LinearMap.smul_apply, map_smul, smul_smul]
  simp [(internalRowLowerGramScalar_raiseWeight_pos low hdom row).ne']

theorem projectedCoordinateLower_sameAxisHarmonicRaise_eq_plusProbability_iff
    {r n : ℕ} (low : Fin (r + 1) → ℕ) (mu : Fin r → ℕ)
    (hdom : Antitone low) (row : Fin (r + 1)) (k : Fin n)
    (p : HarmonicYoungSpace (n := n) low) :
    projectedCoordinateLower low (raiseWeight low row)
        (sum_raiseWeight low row) row
        (EuclideanSpace.basisFun (Fin n) ℝ k)
        (arbitraryRowSameAxisHarmonicRaise low hdom row k p) =
      (arbitraryRowAxialLowerScalar low row *
        internalRowLowerGramScalar (raiseWeight low row) row *
        plusProbability n low mu row) • p ↔
      (gtYoungAxisTensor low (EuclideanSpace.basisFun (Fin n) ℝ k)).adjoint
          (gtSelectedRowClebschRangeProjector low row
            (gtYoungAxisTensor low (EuclideanSpace.basisFun (Fin n) ℝ k) p)) =
        plusProbability n low mu row • p := by
  rw [projectedCoordinateLower_sameAxisHarmonicRaise_eq_selectedClebschProjector_compression]
  have hnonzero :
      arbitraryRowAxialLowerScalar low row *
        internalRowLowerGramScalar (raiseWeight low row) row ≠ 0 :=
    mul_ne_zero (arbitraryRowAxialLowerScalar_pos low row).ne'
      (internalRowLowerGramScalar_raiseWeight_pos low hdom row).ne'
  constructor
  · intro h
    apply smul_right_injective (HarmonicYoungSpace (n := n) low) hnonzero
    simpa [mul_smul] using h
  · intro h
    rw [h, smul_smul]

theorem reverseInterlacing_projectedCoordinateLower_sameAxis_eq_plusProbability_iff
    {r n : ℕ} (low : Fin (r + 2) → ℕ)
    (mu : Fin (r + 1) → ℕ) (hlow : Interlaces low mu)
    (hdom : Antitone low) (row : Fin (r + 2))
    (p : HarmonicYoungSpace (n := n) mu) :
    projectedCoordinateLower low (raiseWeight low row)
        (sum_raiseWeight low row) row
        (EuclideanSpace.basisFun (Fin (n + 1)) ℝ (Fin.last n))
        (arbitraryRowSameAxisHarmonicRaise low hdom row (Fin.last n)
          (reverseInterlacingHarmonicBranch low mu hlow p)) =
      (arbitraryRowAxialLowerScalar low row *
        internalRowLowerGramScalar (raiseWeight low row) row *
        plusProbability (n + 1) low mu row) •
        reverseInterlacingHarmonicBranch low mu hlow p ↔
      (gtYoungAxisTensor low
        (EuclideanSpace.basisFun (Fin (n + 1)) ℝ (Fin.last n))).adjoint
          (gtSelectedRowClebschRangeProjector low row
            (gtYoungAxisTensor low
              (EuclideanSpace.basisFun (Fin (n + 1)) ℝ (Fin.last n))
                (reverseInterlacingHarmonicBranch low mu hlow p))) =
        plusProbability (n + 1) low mu row •
          reverseInterlacingHarmonicBranch low mu hlow p :=
  projectedCoordinateLower_sameAxisHarmonicRaise_eq_plusProbability_iff
    low mu hdom row (Fin.last n)
      (reverseInterlacingHarmonicBranch low mu hlow p)

theorem canonicalGelfandTsetlinFibre_selectedClebschCompression_iff_reverse
    {r n : ℕ} (low : Fin (r + 2) → ℕ)
    (mu : Fin (r + 1) → ℕ) (hlow : Interlaces low mu)
    (hgram : PositiveGelfandTsetlinFischerGram (n := n) low mu hlow)
    (row : Fin (r + 2)) (p : HarmonicYoungSpace (n := n) mu) :
    (gtYoungAxisTensor low
      (EuclideanSpace.basisFun (Fin (n + 1)) ℝ (Fin.last n))).adjoint
        (gtSelectedRowClebschRangeProjector low row
          (gtYoungAxisTensor low
            (EuclideanSpace.basisFun (Fin (n + 1)) ℝ (Fin.last n))
              (canonicalGelfandTsetlinFibre low mu hlow hgram p))) =
      plusProbability (n + 1) low mu row •
        canonicalGelfandTsetlinFibre low mu hlow hgram p ↔
    (gtYoungAxisTensor low
      (EuclideanSpace.basisFun (Fin (n + 1)) ℝ (Fin.last n))).adjoint
        (gtSelectedRowClebschRangeProjector low row
          (gtYoungAxisTensor low
            (EuclideanSpace.basisFun (Fin (n + 1)) ℝ (Fin.last n))
              (reverseInterlacingHarmonicBranch low mu hlow p))) =
      plusProbability (n + 1) low mu row •
        reverseInterlacingHarmonicBranch low mu hlow p := by
  have hscalar := (canonicalGelfandTsetlinFibre_phase_pos
    low mu hlow hgram).ne'
  simp only [canonicalGelfandTsetlinFibre_apply, map_smul, smul_smul]
  rw [mul_comm (plusProbability (n + 1) low mu row), mul_smul,
    smul_right_inj hscalar]

theorem gtSelectedRowClebschRangeProjector_axisCompression_mem_reverseBranch_range
    {r n : ℕ} (low : Fin (r + 2) → ℕ)
    (mu : Fin (r + 1) → ℕ) (row : Fin (r + 2))
    (hlow : Interlaces low mu)
    (hhigh : Interlaces (raiseWeight low row) mu)
    (hforward : ∀ p : HarmonicYoungSpace (n := n) mu,
      projectedCoordinateRaise (raiseWeight low row) low
        (sum_raiseWeight low row) row
        (EuclideanSpace.basisFun (Fin (n + 1)) ℝ (Fin.last n))
        (reverseInterlacingHarmonicBranch low mu hlow p) ∈
      LinearMap.range
        (reverseInterlacingHarmonicBranch (raiseWeight low row) mu hhigh))
    (hreverse : ∀ p : HarmonicYoungSpace (n := n) mu,
      projectedCoordinateLower low (raiseWeight low row)
        (sum_raiseWeight low row) row
        (EuclideanSpace.basisFun (Fin (n + 1)) ℝ (Fin.last n))
        (reverseInterlacingHarmonicBranch
          (raiseWeight low row) mu hhigh p) ∈
      LinearMap.range (reverseInterlacingHarmonicBranch low mu hlow))
    (p : HarmonicYoungSpace (n := n) mu) :
    (gtYoungAxisTensor low
      (EuclideanSpace.basisFun (Fin (n + 1)) ℝ (Fin.last n))).adjoint
        (gtSelectedRowClebschRangeProjector low row
          (gtYoungAxisTensor low
            (EuclideanSpace.basisFun (Fin (n + 1)) ℝ (Fin.last n))
              (reverseInterlacingHarmonicBranch low mu hlow p))) ∈
      LinearMap.range (reverseInterlacingHarmonicBranch low mu hlow) := by
  obtain ⟨q, hq⟩ := hforward p
  unfold gtSelectedRowClebschRangeProjector
  simp only [LinearMap.smul_apply, LinearMap.comp_apply, map_smul]
  apply Submodule.smul_mem
    (LinearMap.range (reverseInterlacingHarmonicBranch low mu hlow))
  have hraise := LinearMap.congr_fun
    (youngClebschLower_adjoint_comp_gtYoungAxisTensor
      low (raiseWeight low row) (sum_raiseWeight low row) row
      (EuclideanSpace.basisFun (Fin (n + 1)) ℝ (Fin.last n)))
    (reverseInterlacingHarmonicBranch low mu hlow p)
  simp only [LinearMap.comp_apply] at hraise
  rw [hraise, ← hq]
  have hlower := LinearMap.congr_fun
    (gtYoungAxisTensor_adjoint_comp_youngClebschLower
      low (raiseWeight low row) (sum_raiseWeight low row) row
      (EuclideanSpace.basisFun (Fin (n + 1)) ℝ (Fin.last n)))
    (reverseInterlacingHarmonicBranch (raiseWeight low row) mu hhigh q)
  simp only [LinearMap.comp_apply] at hlower
  rw [hlower]
  exact hreverse q

theorem gtSelectedRowClebschRangeProjector_axisCompression_mem_canonicalFibre_range
    {r n : ℕ} (low : Fin (r + 2) → ℕ)
    (mu : Fin (r + 1) → ℕ) (row : Fin (r + 2))
    (hlow : Interlaces low mu)
    (hhigh : Interlaces (raiseWeight low row) mu)
    (hgram : PositiveGelfandTsetlinFischerGram (n := n) low mu hlow)
    (hforward : ∀ p : HarmonicYoungSpace (n := n) mu,
      projectedCoordinateRaise (raiseWeight low row) low
        (sum_raiseWeight low row) row
        (EuclideanSpace.basisFun (Fin (n + 1)) ℝ (Fin.last n))
        (reverseInterlacingHarmonicBranch low mu hlow p) ∈
      LinearMap.range
        (reverseInterlacingHarmonicBranch (raiseWeight low row) mu hhigh))
    (hreverse : ∀ p : HarmonicYoungSpace (n := n) mu,
      projectedCoordinateLower low (raiseWeight low row)
        (sum_raiseWeight low row) row
        (EuclideanSpace.basisFun (Fin (n + 1)) ℝ (Fin.last n))
        (reverseInterlacingHarmonicBranch
          (raiseWeight low row) mu hhigh p) ∈
      LinearMap.range (reverseInterlacingHarmonicBranch low mu hlow))
    (p : HarmonicYoungSpace (n := n) mu) :
    (gtYoungAxisTensor low
      (EuclideanSpace.basisFun (Fin (n + 1)) ℝ (Fin.last n))).adjoint
        (gtSelectedRowClebschRangeProjector low row
          (gtYoungAxisTensor low
            (EuclideanSpace.basisFun (Fin (n + 1)) ℝ (Fin.last n))
              (canonicalGelfandTsetlinFibre low mu hlow hgram p))) ∈
      LinearMap.range (canonicalGelfandTsetlinFibre low mu hlow hgram).toLinearMap := by
  obtain ⟨q, hq⟩ :=
    gtSelectedRowClebschRangeProjector_axisCompression_mem_reverseBranch_range
      low mu row hlow hhigh hforward hreverse p
  refine ⟨q, ?_⟩
  simp only [canonicalGelfandTsetlinFibre_apply, map_smul]
  change
    (Real.sqrt (canonicalGelfandTsetlinFischerGram
      low mu hlow hgram))⁻¹ •
        reverseInterlacingHarmonicBranch low mu hlow q = _
  rw [hq]

end AllRankGTCartanHodgeSelector

end

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 3000000

open scoped BigOperators InnerProductSpace TensorProduct

namespace AllRankGTSelectedProjectorCompression

open MetricCodes.Spherical.HigherChannel
open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGelfandTsetlinCanonicalFibre
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTAxisCompressedCharacteristicMinor
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankCartanCharacteristicProjector
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTCartanHodgeSelector
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTCompressedResolvent
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTRelativeCasimirProjector
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRankInternalRowLowerGram
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankRawProjectedRaiseMickelsson
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRankGelfandTsetlinHarmonicIsometry
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRowAxialAdjointGram
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRowMickelssonWeightHomogeneity
open MetricCodes.Spherical.HigherRepresentationGraph (Interlaces)
open MetricCodes.Spherical.HigherYoungAllRankGTCharacteristicResidue

def gtSelectedProjectorCompression
    {r n : ℕ} (lam : Fin (r + 2) → ℕ)
    (mu : Fin (r + 1) → ℕ) (h : Interlaces lam mu)
    (hgram : PositiveGelfandTsetlinFischerGram (n := n) lam mu h)
    (row : Fin (r + 2)) :
    Module.End ℝ (HarmonicYoungSpace (n := n) mu) :=
  (canonicalGelfandTsetlinAxisTensor lam mu h hgram).adjoint.comp
    ((signedCharacteristicProjector
      (ambientShift (n + 1) lam)
      (gtRelativeCasimir (n := n + 1) lam) (row, true)).comp
        (canonicalGelfandTsetlinAxisTensor lam mu h hgram))

theorem gtSelectedProjectorCompression_inner
    {r n : ℕ} (lam : Fin (r + 2) → ℕ)
    (mu : Fin (r + 1) → ℕ) (h : Interlaces lam mu)
    (hgram : PositiveGelfandTsetlinFischerGram (n := n) lam mu h)
    (row : Fin (r + 2))
    (p q : HarmonicYoungSpace (n := n) mu) :
    ⟪p, gtSelectedProjectorCompression lam mu h hgram row q⟫_ℝ =
      gtAxisCompressedSignedProjectorCoefficient
        lam mu h hgram p q (row, true) := by
  unfold gtSelectedProjectorCompression
    gtAxisCompressedSignedProjectorCoefficient
  simp only [LinearMap.comp_apply]
  exact LinearMap.adjoint_inner_right
    (canonicalGelfandTsetlinAxisTensor lam mu h hgram) p _

theorem gtSelectedProjectorCompression_inner_eq_plusProbability_of_minor
    {r n : ℕ} (lam : Fin (r + 2) → ℕ)
    (mu : Fin (r + 1) → ℕ) (h : Interlaces lam mu)
    (hgram : PositiveGelfandTsetlinFischerGram (n := n) lam mu h)
    (hfinite : FiniteInterlacing (n + 1) lam mu)
    (row : Fin (r + 2))
    (p q : HarmonicYoungSpace (n := n) mu)
    (hminor : gtAxisCompressedCharacteristicMinor lam mu h hgram p q =
      Polynomial.C ⟪p, q⟫_ℝ *
        channelNumeratorPolynomial (wallShift (n + 1) (r + 1))
          (stabilizerShift (n + 1) mu)) :
    ⟪p, gtSelectedProjectorCompression lam mu h hgram row q⟫_ℝ =
      ⟪p, q⟫_ℝ * plusProbability (n + 1) lam mu row := by
  rw [gtSelectedProjectorCompression_inner]
  exact gtAxisCompressedSignedProjectorCoefficient_pos_eq_plusProbability_of_minor
    lam mu h hgram hfinite p q hminor row

theorem gtSelectedProjectorCompression_eq_plusProbability_of_minor
    {r n : ℕ} (lam : Fin (r + 2) → ℕ)
    (mu : Fin (r + 1) → ℕ) (h : Interlaces lam mu)
    (hgram : PositiveGelfandTsetlinFischerGram (n := n) lam mu h)
    (hfinite : FiniteInterlacing (n + 1) lam mu)
    (row : Fin (r + 2))
    (hminor : ∀ p q : HarmonicYoungSpace (n := n) mu,
      gtAxisCompressedCharacteristicMinor lam mu h hgram p q =
        Polynomial.C ⟪p, q⟫_ℝ *
          channelNumeratorPolynomial (wallShift (n + 1) (r + 1))
            (stabilizerShift (n + 1) mu)) :
    gtSelectedProjectorCompression lam mu h hgram row =
      plusProbability (n + 1) lam mu row • LinearMap.id := by
  apply LinearMap.ext
  intro q
  apply ext_inner_left ℝ
  intro p
  calc
    ⟪p, gtSelectedProjectorCompression lam mu h hgram row q⟫_ℝ =
        ⟪p, q⟫_ℝ * plusProbability (n + 1) lam mu row :=
      gtSelectedProjectorCompression_inner_eq_plusProbability_of_minor
        lam mu h hgram hfinite row p q (hminor p q)
    _ = ⟪p, (plusProbability (n + 1) lam mu row • LinearMap.id) q⟫_ℝ := by
      simp only [LinearMap.smul_apply, LinearMap.id_apply]
      rw [young_inner_eq_polynomialInner mu p q,
        young_inner_eq_polynomialInner mu p
          (plusProbability (n + 1) lam mu row • q)]
      change
        SpherePacking.Fischer.polynomialInner ((r + 1) * n)
            (p : PolynomialSpace r n) (q : PolynomialSpace r n) *
              plusProbability (n + 1) lam mu row =
          SpherePacking.Fischer.polynomialInner ((r + 1) * n)
            (p : PolynomialSpace r n)
            (plusProbability (n + 1) lam mu row •
              (q : PolynomialSpace r n))
      rw [SpherePacking.Fischer.polynomialInner_smul_right]
      ring

def gtSelectedPhysicalAxisCompression
    {r n : ℕ} (lam : Fin (r + 2) → ℕ) (row : Fin (r + 2)) :
    Module.End ℝ (HarmonicYoungSpace (n := n + 1) lam) :=
  (gtYoungAxisTensor lam
    (EuclideanSpace.basisFun (Fin (n + 1)) ℝ (Fin.last n))).adjoint.comp
      ((gtSelectedRowClebschRangeProjector lam row).comp
        (gtYoungAxisTensor lam
          (EuclideanSpace.basisFun (Fin (n + 1)) ℝ (Fin.last n))))

theorem gtSelectedProjectorCompression_eq_fibre_adjoint_physical_of_selected
    {r n : ℕ} (lam : Fin (r + 2) → ℕ)
    (mu : Fin (r + 1) → ℕ) (h : Interlaces lam mu)
    (hgram : PositiveGelfandTsetlinFischerGram (n := n) lam mu h)
    (row : Fin (r + 2))
    (hselected : ∀ p : HarmonicYoungSpace (n := n) mu,
      allRankCartanCharacteristicProjector lam (row, true)
          (canonicalGelfandTsetlinAxisTensor lam mu h hgram p) =
        gtSelectedRowClebschRangeProjector lam row
          (canonicalGelfandTsetlinAxisTensor lam mu h hgram p)) :
    gtSelectedProjectorCompression lam mu h hgram row =
      (canonicalGelfandTsetlinFibre lam mu h hgram).toLinearMap.adjoint.comp
        ((gtSelectedPhysicalAxisCompression lam row).comp
          (canonicalGelfandTsetlinFibre lam mu h hgram).toLinearMap) := by
  let axis := EuclideanSpace.basisFun (Fin (n + 1)) ℝ (Fin.last n)
  let F := canonicalGelfandTsetlinFibre lam mu h hgram
  let A := gtYoungAxisTensor lam axis
  have haxis : canonicalGelfandTsetlinAxisTensor lam mu h hgram =
      A.comp F.toLinearMap := rfl
  apply LinearMap.ext
  intro p
  unfold gtSelectedProjectorCompression gtSelectedPhysicalAxisCompression
  rw [haxis, LinearMap.adjoint_comp]
  simp only [LinearMap.comp_apply]
  change
    F.adjoint (A.adjoint
      (allRankCartanCharacteristicProjector lam (row, true)
        (canonicalGelfandTsetlinAxisTensor lam mu h hgram p))) =
      F.adjoint (A.adjoint
        (gtSelectedRowClebschRangeProjector lam row
          (canonicalGelfandTsetlinAxisTensor lam mu h hgram p)))
  rw [hselected p]

theorem gtSelectedPhysicalAxisCompression_fibre_eq_plusProbability_of_minor_and_range
    {r n : ℕ} (lam : Fin (r + 2) → ℕ)
    (mu : Fin (r + 1) → ℕ) (h : Interlaces lam mu)
    (hgram : PositiveGelfandTsetlinFischerGram (n := n) lam mu h)
    (hfinite : FiniteInterlacing (n + 1) lam mu)
    (row : Fin (r + 2))
    (hminor : ∀ p q : HarmonicYoungSpace (n := n) mu,
      gtAxisCompressedCharacteristicMinor lam mu h hgram p q =
        Polynomial.C ⟪p, q⟫_ℝ *
          channelNumeratorPolynomial (wallShift (n + 1) (r + 1))
            (stabilizerShift (n + 1) mu))
    (hselected : ∀ p : HarmonicYoungSpace (n := n) mu,
      allRankCartanCharacteristicProjector lam (row, true)
          (canonicalGelfandTsetlinAxisTensor lam mu h hgram p) =
        gtSelectedRowClebschRangeProjector lam row
          (canonicalGelfandTsetlinAxisTensor lam mu h hgram p))
    (hrange : ∀ p : HarmonicYoungSpace (n := n) mu,
      gtSelectedPhysicalAxisCompression lam row
          (canonicalGelfandTsetlinFibre lam mu h hgram p) ∈
        LinearMap.range
          (canonicalGelfandTsetlinFibre lam mu h hgram).toLinearMap)
    (p : HarmonicYoungSpace (n := n) mu) :
    gtSelectedPhysicalAxisCompression lam row
        (canonicalGelfandTsetlinFibre lam mu h hgram p) =
      plusProbability (n + 1) lam mu row •
        canonicalGelfandTsetlinFibre lam mu h hgram p := by
  let F := canonicalGelfandTsetlinFibre lam mu h hgram
  obtain ⟨q, hq⟩ := hrange p
  have hcompressed := LinearMap.congr_fun
    (gtSelectedProjectorCompression_eq_plusProbability_of_minor
      lam mu h hgram hfinite row hminor) p
  rw [gtSelectedProjectorCompression_eq_fibre_adjoint_physical_of_selected
    lam mu h hgram row hselected] at hcompressed
  simp only [LinearMap.comp_apply, LinearMap.smul_apply,
    LinearMap.id_apply] at hcompressed
  change F.adjoint (gtSelectedPhysicalAxisCompression lam row (F p)) =
    plusProbability (n + 1) lam mu row • p at hcompressed
  rw [← hq] at hcompressed
  have hleft := LinearMap.congr_fun F.adjoint_comp_self' q
  simp only [LinearMap.comp_apply, LinearMap.id_apply] at hleft
  rw [hleft] at hcompressed
  calc
    gtSelectedPhysicalAxisCompression lam row (F p) = F q := hq.symm
    _ = F (plusProbability (n + 1) lam mu row • p) := by
      rw [hcompressed]
    _ = plusProbability (n + 1) lam mu row • F p := F.map_smul _ _

theorem reverseInterlacing_projectedCoordinateLower_sameAxis_eq_plusProbability_of_minor
    {r n : ℕ} (low : Fin (r + 2) → ℕ)
    (mu : Fin (r + 1) → ℕ) (hlow : Interlaces low mu)
    (hgram : PositiveGelfandTsetlinFischerGram (n := n) low mu hlow)
    (hfinite : FiniteInterlacing (n + 1) low mu)
    (hdom : Antitone low) (row : Fin (r + 2))
    (hminor : ∀ p q : HarmonicYoungSpace (n := n) mu,
      gtAxisCompressedCharacteristicMinor low mu hlow hgram p q =
        Polynomial.C ⟪p, q⟫_ℝ *
          channelNumeratorPolynomial (wallShift (n + 1) (r + 1))
            (stabilizerShift (n + 1) mu))
    (hselected : ∀ p : HarmonicYoungSpace (n := n) mu,
      allRankCartanCharacteristicProjector low (row, true)
          (canonicalGelfandTsetlinAxisTensor low mu hlow hgram p) =
        gtSelectedRowClebschRangeProjector low row
          (canonicalGelfandTsetlinAxisTensor low mu hlow hgram p))
    (hrange : ∀ p : HarmonicYoungSpace (n := n) mu,
      gtSelectedPhysicalAxisCompression low row
          (canonicalGelfandTsetlinFibre low mu hlow hgram p) ∈
        LinearMap.range
          (canonicalGelfandTsetlinFibre low mu hlow hgram).toLinearMap)
    (p : HarmonicYoungSpace (n := n) mu) :
    projectedCoordinateLower low (raiseWeight low row)
        (sum_raiseWeight low row) row
        (EuclideanSpace.basisFun (Fin (n + 1)) ℝ (Fin.last n))
        (arbitraryRowSameAxisHarmonicRaise low hdom row (Fin.last n)
          (reverseInterlacingHarmonicBranch low mu hlow p)) =
      (arbitraryRowAxialLowerScalar low row *
        internalRowLowerGramScalar (raiseWeight low row) row *
        plusProbability (n + 1) low mu row) •
        reverseInterlacingHarmonicBranch low mu hlow p := by
  apply (reverseInterlacing_projectedCoordinateLower_sameAxis_eq_plusProbability_iff
    low mu hlow hdom row p).2
  apply (canonicalGelfandTsetlinFibre_selectedClebschCompression_iff_reverse
    low mu hlow hgram row p).1
  simpa only [gtSelectedPhysicalAxisCompression, LinearMap.comp_apply] using
    gtSelectedPhysicalAxisCompression_fibre_eq_plusProbability_of_minor_and_range
      low mu hlow hgram hfinite row hminor hselected hrange p

end AllRankGTSelectedProjectorCompression

end

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1800000

open scoped BigOperators InnerProductSpace

namespace AllRankGTSelectedPhysicalAxisRange

open MetricCodes.Spherical.HigherChannel
open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankCanonicalBoxActualForward
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankCanonicalForwardAxisRange
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankCartanCharacteristicProjector
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankCanonicalSelectedBranchRange
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGelfandTsetlinCanonicalFibre
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTAxisCompressedCharacteristicMinor
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTCartanHodgeSelector
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTCompressedResolvent
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTSelectedProjectorCompression
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankRawProjectedRaiseMickelsson
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRankBranching
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRankGelfandTsetlinHarmonicIsometry
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRankInternalRowLowerGram
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRankInterlacingAdjacentPathExchange
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRankReverseInterlacingPolynomialSeed
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRowAxialAdjointGram
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRowMickelssonWeightHomogeneity
open MetricCodes.Spherical.HigherHarmonicYoung.BranchingDimension
open MetricCodes.Spherical.HigherRepresentationGraph
open MetricCodes.Spherical.HigherYoungAllRankCanonicalBranchProjectedLowerCrossGram
open MetricCodes.Spherical.HigherYoungAllRankCanonicalGelfandTsetlinCompleteness
open MetricCodes.Spherical.ThreeRowYoungBranching

theorem projectedCoordinateLower_canonicalGelfandTsetlinFibre_mem_range_of_strongStable
    {r n : ℕ} (low : Fin (r + 2) → ℕ)
    (mu : Fin (r + 1) → ℕ) (row : Fin (r + 2))
    (hnstrong : 2 * (r + 1) + 5 ≤ n + 1)
    (hlow : Interlaces low mu)
    (hhigh : Interlaces (raiseWeight low row) mu)
    (hlowGram : PositiveGelfandTsetlinFischerGram
      (n := n) low mu hlow)
    (hhighGram : PositiveGelfandTsetlinFischerGram
      (n := n) (raiseWeight low row) mu hhigh)
    (p : HarmonicYoungSpace (n := n) mu) :
    projectedCoordinateLower low (raiseWeight low row)
        (sum_raiseWeight low row) row
        (EuclideanSpace.basisFun (Fin (n + 1)) ℝ (Fin.last n))
        (canonicalGelfandTsetlinFibre
          (raiseWeight low row) mu hhigh hhighGram p) ∈
      LinearMap.range
        (canonicalGelfandTsetlinFibre low mu hlow hlowGram).toLinearMap := by
  let selected : FullBranchWeight low := fullBranchOfInterlaces mu hlow
  have hdom : Antitone low := hlow.antitone_ambient
  rw [canonicalGelfandTsetlinFibre_range_eq_selectedFullBranch
    low mu hlow hnstrong hdom hlowGram]
  apply canonicalFullBranch_mem_range_of_orthogonal_allRank
    low hnstrong hdom
    (canonicalFullBranchFibre_orthogonal low hnstrong) selected
  intro nu hnu q
  exact canonicalBranchProjectedLower_orthogonal_of_ne_selected
    low (raiseWeight low row) mu hlow hhigh
    (sum_raiseWeight low row) row hnstrong nu hnu p q

theorem projectedCoordinateLower_reverseInterlacingHarmonicBranch_mem_range_of_strongStable
    {r n : ℕ} (low : Fin (r + 2) → ℕ)
    (mu : Fin (r + 1) → ℕ) (row : Fin (r + 2))
    (hnstrong : 2 * (r + 1) + 5 ≤ n + 1)
    (hlow : Interlaces low mu)
    (hhigh : Interlaces (raiseWeight low row) mu)
    (p : HarmonicYoungSpace (n := n) mu) :
    projectedCoordinateLower low (raiseWeight low row)
        (sum_raiseWeight low row) row
        (EuclideanSpace.basisFun (Fin (n + 1)) ℝ (Fin.last n))
        (reverseInterlacingHarmonicBranch
          (raiseWeight low row) mu hhigh p) ∈
      LinearMap.range
        (reverseInterlacingHarmonicBranch low mu hlow) := by
  have hstable : 2 * (r + 1) + 2 ≤ n := by omega
  let glow : PositiveGelfandTsetlinFischerGram
    (n := n) low mu hlow :=
      positiveGelfandTsetlinFischerGram hstable low mu hlow
  let ghigh : PositiveGelfandTsetlinFischerGram
    (n := n) (raiseWeight low row) mu hhigh :=
      positiveGelfandTsetlinFischerGram hstable
        (raiseWeight low row) mu hhigh
  let highScale : ℝ := Real.sqrt
    (canonicalGelfandTsetlinFischerGram
      (raiseWeight low row) mu hhigh ghigh)
  have hscale : highScale ≠ 0 :=
    (Real.sqrt_pos.mpr
      (canonicalGelfandTsetlinFischerGram_pos
        (raiseWeight low row) mu hhigh ghigh)).ne'
  have hinput :
      canonicalGelfandTsetlinFibre
          (raiseWeight low row) mu hhigh ghigh
          (highScale • p) =
        reverseInterlacingHarmonicBranch
          (raiseWeight low row) mu hhigh p := by
    simp [canonicalGelfandTsetlinFibre_apply, map_smul,
      smul_smul, highScale, hscale]
  have hrange :=
    projectedCoordinateLower_canonicalGelfandTsetlinFibre_mem_range_of_strongStable
      low mu row hnstrong hlow hhigh glow ghigh (highScale • p)
  rw [hinput] at hrange
  obtain ⟨q, hq⟩ := hrange
  refine ⟨(Real.sqrt
    (canonicalGelfandTsetlinFischerGram low mu hlow glow))⁻¹ • q, ?_⟩
  simpa [canonicalGelfandTsetlinFibre_apply, map_smul] using hq

theorem projectedCoordinateRaise_reverseInterlacingHarmonicBranch_mem_range
    {r n : ℕ} (low : Fin (r + 2) → ℕ)
    (mu : Fin (r + 1) → ℕ) (row : Fin (r + 2))
    (hlow : Interlaces low mu)
    (hhigh : Interlaces (raiseWeight low row) mu)
    (p : HarmonicYoungSpace (n := n) mu) :
    projectedCoordinateRaise (raiseWeight low row) low
        (sum_raiseWeight low row) row
        (EuclideanSpace.basisFun (Fin (n + 1)) ℝ (Fin.last n))
        (reverseInterlacingHarmonicBranch low mu hlow p) ∈
      LinearMap.range
        (reverseInterlacingHarmonicBranch
          (raiseWeight low row) mu hhigh) := by
  apply projectedCoordinateRaise_reverseInterlacingHarmonicBranch_mem_range_of_pathExchange
    low mu row hlow hhigh hlow.antitone_ambient 1
  · intro q
    rw [reverseInterlacingPolynomialSeed_adjacent_raise_of_diamond
      (dominantSameAxisDiamond_allRows (r + 1) (n + 1)) hlow row q]
    simp

theorem gtSelectedPhysicalAxisCompression_canonicalFibre_mem_range_of_strongStable
    {r n : ℕ} (low : Fin (r + 2) → ℕ)
    (mu : Fin (r + 1) → ℕ) (row : Fin (r + 2))
    (hnstrong : 2 * (r + 1) + 5 ≤ n + 1)
    (hlow : Interlaces low mu)
    (hhigh : Interlaces (raiseWeight low row) mu)
    (hgram : PositiveGelfandTsetlinFischerGram
      (n := n) low mu hlow)
    (p : HarmonicYoungSpace (n := n) mu) :
    gtSelectedPhysicalAxisCompression low row
        (canonicalGelfandTsetlinFibre low mu hlow hgram p) ∈
      LinearMap.range
        (canonicalGelfandTsetlinFibre low mu hlow hgram).toLinearMap := by
  exact
    gtSelectedRowClebschRangeProjector_axisCompression_mem_canonicalFibre_range
      low mu row hlow hhigh hgram
      (projectedCoordinateRaise_reverseInterlacingHarmonicBranch_mem_range
        low mu row hlow hhigh)
      (projectedCoordinateLower_reverseInterlacingHarmonicBranch_mem_range_of_strongStable
        low mu row hnstrong hlow hhigh) p

theorem reverseInterlacing_projectedCoordinateLower_sameAxis_eq_plusProbability_of_minor_of_strongStable
    {r n : ℕ} (low : Fin (r + 2) → ℕ)
    (mu : Fin (r + 1) → ℕ) (row : Fin (r + 2))
    (hnstrong : 2 * (r + 1) + 5 ≤ n + 1)
    (hlow : Interlaces low mu)
    (hhigh : Interlaces (raiseWeight low row) mu)
    (hgram : PositiveGelfandTsetlinFischerGram
      (n := n) low mu hlow)
    (hfinite : FiniteInterlacing (n + 1) low mu)
    (hdom : Antitone low)
    (hminor : ∀ p q : HarmonicYoungSpace (n := n) mu,
      gtAxisCompressedCharacteristicMinor low mu hlow hgram p q =
        Polynomial.C ⟪p, q⟫_ℝ *
          channelNumeratorPolynomial (wallShift (n + 1) (r + 1))
            (HigherChannel.stabilizerShift (n + 1) mu))
    (hselected : ∀ p : HarmonicYoungSpace (n := n) mu,
      allRankCartanCharacteristicProjector low (row, true)
          (canonicalGelfandTsetlinAxisTensor low mu hlow hgram p) =
        gtSelectedRowClebschRangeProjector low row
          (canonicalGelfandTsetlinAxisTensor low mu hlow hgram p))
    (p : HarmonicYoungSpace (n := n) mu) :
    projectedCoordinateLower low (raiseWeight low row)
        (sum_raiseWeight low row) row
        (EuclideanSpace.basisFun (Fin (n + 1)) ℝ (Fin.last n))
        (arbitraryRowSameAxisHarmonicRaise low hdom row (Fin.last n)
          (reverseInterlacingHarmonicBranch low mu hlow p)) =
      (arbitraryRowAxialLowerScalar low row *
        internalRowLowerGramScalar (raiseWeight low row) row *
        plusProbability (n + 1) low mu row) •
        reverseInterlacingHarmonicBranch low mu hlow p := by
  exact reverseInterlacing_projectedCoordinateLower_sameAxis_eq_plusProbability_of_minor
    low mu hlow hgram hfinite hdom row hminor hselected
    (gtSelectedPhysicalAxisCompression_canonicalFibre_mem_range_of_strongStable
      low mu row hnstrong hlow hhigh hgram) p

end AllRankGTSelectedPhysicalAxisRange

end

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 8000000

open scoped BigOperators InnerProductSpace TensorProduct

namespace AllRankCanonicalBoxFischerRecurrenceOfCharacteristicMinor

open MetricCodes.Spherical.HigherChannel
open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankCanonicalBoxActualForward
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankCartanCharacteristicProjector
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGelfandTsetlinCanonicalFibre
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTAxisCompressedCharacteristicMinor
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTCompressedResolvent
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTCartanHodgeSelector
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTSelectedPhysicalAxisRange
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRankBranching
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRankGelfandTsetlinHarmonicIsometry
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRowMickelssonGramIdeal
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRowMickelssonWeightHomogeneity
open MetricCodes.Spherical.HigherHierarchy
open MetricCodes.Spherical.HigherHierarchyActualBoxSufficiency
open MetricCodes.Spherical.HigherRepresentationGraph
open MetricCodes.Spherical.HigherYoungActualGraphAssembly
open MetricCodes.Spherical.HigherYoungAllRankActualBoxInstantiation
open MetricCodes.Spherical.HigherYoungAllRankActualProjectedAxisAssembly

theorem canonicalBoxAdjacentFischerRecurrence_of_minor_of_strongStable
    {r m n : ℕ}
    (a : Fin (r + 2) → ℝ) (b : Fin (r + 1) → ℝ)
    (hstable : ∀ v : RectangularVertices.Vertex (r + 1) m,
      FiniteInterlacing (n + 1)
        (RectangularVertices.signature a (n + 1) v)
        (flooredCoordinates b (n + 1)))
    (hgram : ∀ i : BoxIndex (r + 1) m,
      PositiveGelfandTsetlinFischerGram (n := n)
        (boxSignature (m := m) a (n + 1) i)
        (Weyl.flooredWeight b (n + 1))
        (boxSignature_interlaces a b hstable i))
    (low high : BoxIndex (r + 1) m) (row : Fin (r + 2))
    (hrow : boxSignature (m := m) a (n + 1) high =
      raiseWeight (boxSignature (m := m) a (n + 1) low) row)
    (hnstrong : 2 * (r + 1) + 5 ≤ n + 1)
    (hminor : ∀ p q : HarmonicYoungSpace (n := n)
        (Weyl.flooredWeight b (n + 1)),
      gtAxisCompressedCharacteristicMinor
          (boxSignature (m := m) a (n + 1) low)
          (Weyl.flooredWeight b (n + 1))
          (boxSignature_interlaces a b hstable low)
          (hgram low) p q =
        Polynomial.C ⟪p, q⟫_ℝ *
          channelNumeratorPolynomial (wallShift (n + 1) (r + 1))
            (HigherChannel.stabilizerShift (n + 1)
              (Weyl.flooredWeight b (n + 1))))
    (hselected : ∀ p : HarmonicYoungSpace (n := n)
        (Weyl.flooredWeight b (n + 1)),
      allRankCartanCharacteristicProjector
          (boxSignature (m := m) a (n + 1) low) (row, true)
          (canonicalGelfandTsetlinAxisTensor
            (boxSignature (m := m) a (n + 1) low)
            (Weyl.flooredWeight b (n + 1))
            (boxSignature_interlaces a b hstable low) (hgram low) p) =
        gtSelectedRowClebschRangeProjector
          (boxSignature (m := m) a (n + 1) low) row
          (canonicalGelfandTsetlinAxisTensor
            (boxSignature (m := m) a (n + 1) low)
            (Weyl.flooredWeight b (n + 1))
            (boxSignature_interlaces a b hstable low) (hgram low) p)) :
    CanonicalBoxAdjacentFischerRecurrence
      a b hstable hgram low high row := by
  let lam := boxSignature (m := m) a (n + 1) low
  let mu := Weyl.flooredWeight b (n + 1)
  have hfinite : FiniteInterlacing (n + 1) lam mu := by
    exact hstable
      ((Fintype.equivFin (RectangularVertices.Vertex (r + 1) m)).symm low)
  have hn : 2 * (r + 1) ≤ n := by
    have hbound := box_stableRange a b hstable
    omega
  let hlow : Interlaces lam mu := boxSignature_interlaces a b hstable low
  have hhigh : Interlaces (raiseWeight lam row) mu := by
    rw [← hrow]
    exact boxSignature_interlaces a b hstable high
  have hhighGram : PositiveGelfandTsetlinFischerGram
      (n := n) (raiseWeight lam row) mu hhigh := by
    simpa only [lam, mu, hrow] using (hgram high)
  obtain ⟨p, hp⟩ :=
    DeterminantVectors.exists_nonzero_harmonicYoung_of_antitone
      hn mu (interlaces_antitone_stabilizer hlow)
  have hresult :=
    AllRankActualFischerGramRecurrence.canonicalGelfandTsetlinFischerGram_adjacent_of_projectedLower
      lam mu row hlow hhigh hlow.antitone_ambient
      (hgram low) hhighGram
      (fun q => by
        rw [ArbitraryRankInterlacingAdjacentPathExchange.reverseInterlacingPolynomialSeed_adjacent_raise_of_diamond
          (dominantSameAxisDiamond_allRows (r + 1) (n + 1)) hlow row q,
          sub_self]
        exact (youngGramRadialIdeal (r + 1) (n + 1)).zero_mem)
      (reverseInterlacing_projectedCoordinateLower_sameAxis_eq_plusProbability_of_minor_of_strongStable
        lam mu row hnstrong hlow hhigh (hgram low) hfinite
        hlow.antitone_ambient hminor hselected)
      p hp
  simpa only [CanonicalBoxAdjacentFischerRecurrence, lam, mu, hrow]
    using hresult

end AllRankCanonicalBoxFischerRecurrenceOfCharacteristicMinor

end

end HigherHarmonicYoung

noncomputable section

set_option autoImplicit false

namespace HigherYoungAllRankOrthogonalTensorPieriCoefficient

open MetricCodes.Spherical.HigherWeylBinomialDeterminant

def orthogonalTensorPieriCoefficient (n : ℕ) (z j : ℤ) : ℤ :=
  orthogonalCompleteSymmetricCoefficient n (z + j) -
    orthogonalCompleteSymmetricCoefficient n (z - j - 2)

theorem orthogonalTensorPieriCoefficient_row_shift
    (n : ℕ) (z j : ℤ) :
    orthogonalTensorPieriCoefficient n (z + 1) j +
        orthogonalTensorPieriCoefficient n (z - 1) j =
      orthogonalTensorPieriCoefficient n z (j + 1) +
        orthogonalTensorPieriCoefficient n z (j - 1) := by
  unfold orthogonalTensorPieriCoefficient
  have h₁ : z + 1 + j = z + (j + 1) := by ring
  have h₂ : z + 1 - j - 2 = z - (j - 1) - 2 := by ring
  have h₃ : z - 1 + j = z + (j - 1) := by ring
  have h₄ : z - 1 - j - 2 = z - (j + 1) - 2 := by ring
  rw [h₁, h₂, h₃, h₄]
  ring

@[simp] theorem orthogonalTensorPieriCoefficient_neg_one
    (n : ℕ) (z : ℤ) :
    orthogonalTensorPieriCoefficient n z (-1) = 0 := by
  unfold orthogonalTensorPieriCoefficient
  have h : z - (-1) - 2 = z + (-1) := by ring
  rw [h]
  ring

theorem orthogonalTensorPieriCoefficient_padded_zero_lt
    (n r j : ℕ) (hj : j < r) :
    orthogonalTensorPieriCoefficient n (-(r : ℤ)) (j : ℤ) = 0 := by
  unfold orthogonalTensorPieriCoefficient
  have hj' : (j : ℤ) < (r : ℤ) := by exact_mod_cast hj
  have hfirst : -(r : ℤ) + (j : ℤ) < 0 := by omega
  have hsecond : -(r : ℤ) - (j : ℤ) - 2 < 0 := by omega
  rw [orthogonalCompleteSymmetricCoefficient_of_neg n hfirst,
    orthogonalCompleteSymmetricCoefficient_of_neg n hsecond]
  rfl

@[simp] theorem orthogonalTensorPieriCoefficient_padded_zero_self
    (n r : ℕ) :
    orthogonalTensorPieriCoefficient n (-(r : ℤ)) (r : ℤ) = 1 := by
  unfold orthogonalTensorPieriCoefficient
  have hfirst : -(r : ℤ) + (r : ℤ) = 0 := by ring
  have hsecond : -(r : ℤ) - (r : ℤ) - 2 < 0 := by omega
  rw [hfirst, orthogonalCompleteSymmetricCoefficient_of_neg n hsecond]
  simp [orthogonalCompleteSymmetricCoefficient]

@[simp] theorem orthogonalTensorPieriCoefficient_padded_zero_succ
    (n r : ℕ) :
    orthogonalTensorPieriCoefficient n (-(r : ℤ)) ((r + 1 : ℕ) : ℤ) =
      (n : ℤ) := by
  unfold orthogonalTensorPieriCoefficient
  have hfirst : -(r : ℤ) + ((r + 1 : ℕ) : ℤ) = 1 := by omega
  have hsecond : -(r : ℤ) - ((r + 1 : ℕ) : ℤ) - 2 < 0 := by omega
  rw [hfirst, orthogonalCompleteSymmetricCoefficient_of_neg n hsecond]
  norm_num [orthogonalCompleteSymmetricCoefficient, Nat.choose_one_right]

theorem orthogonalTensorPieriCoefficient_padded_zero_fin
    (n r : ℕ) (j : Fin (r + 1)) :
    orthogonalTensorPieriCoefficient n (-(r : ℤ)) (j.val : ℤ) =
      if j.val = r then 1 else 0 := by
  split_ifs with h
  · simpa [h] using orthogonalTensorPieriCoefficient_padded_zero_self n r
  · apply orthogonalTensorPieriCoefficient_padded_zero_lt n r j.val
    have hj := j.isLt
    omega

theorem orthogonalTensorPieriCoefficient_padded_zero_pred_fin
    (n r : ℕ) (j : Fin (r + 1)) :
    orthogonalTensorPieriCoefficient n (-(r : ℤ) - 1) (j.val : ℤ) = 0 := by
  unfold orthogonalTensorPieriCoefficient
  have hj := j.isLt
  have hfirst : -(r : ℤ) - 1 + (j.val : ℤ) < 0 := by omega
  have hsecond : -(r : ℤ) - 1 - (j.val : ℤ) - 2 < 0 := by omega
  rw [orthogonalCompleteSymmetricCoefficient_of_neg n hfirst,
    orthogonalCompleteSymmetricCoefficient_of_neg n hsecond]
  rfl

theorem orthogonalTensorPieriCoefficient_eq_matrix
    {r : ℕ} (n : ℕ) (lam : Fin (r + 1) → ℕ)
    (i j : Fin (r + 1)) :
    orthogonalJacobiTrudiMatrix n lam i j =
      orthogonalTensorPieriCoefficient n
        ((lam i : ℤ) - (i.val : ℤ)) (j.val : ℤ) := by
  simp [orthogonalJacobiTrudiMatrix, orthogonalTensorPieriCoefficient]

theorem orthogonalTensorPieriCoefficient_raise_row
    {r : ℕ} (n : ℕ) (lam : Fin (r + 1) → ℕ)
    (i j : Fin (r + 1)) :
    orthogonalJacobiTrudiMatrix n
        (Function.update lam i (lam i + 1)) i j =
      orthogonalTensorPieriCoefficient n
        (((lam i : ℤ) - (i.val : ℤ)) + 1) (j.val : ℤ) := by
  rw [orthogonalTensorPieriCoefficient_eq_matrix]
  simp only [Function.update_self, Nat.cast_add, Nat.cast_one]
  congr 1
  ring

theorem orthogonalTensorPieriCoefficient_lower_row
    {r : ℕ} (n : ℕ) (lam : Fin (r + 1) → ℕ)
    (i j : Fin (r + 1)) (hi : 0 < lam i) :
    orthogonalJacobiTrudiMatrix n
        (Function.update lam i (lam i - 1)) i j =
      orthogonalTensorPieriCoefficient n
        (((lam i : ℤ) - (i.val : ℤ)) - 1) (j.val : ℤ) := by
  rw [orthogonalTensorPieriCoefficient_eq_matrix]
  simp only [Function.update_self]
  rw [Nat.cast_sub (show 1 ≤ lam i by omega)]
  norm_num
  congr 1
  ring

theorem orthogonalTensorPieriCoefficient_update_row_ne
    {r : ℕ} (n : ℕ) (lam : Fin (r + 1) → ℕ)
    (i ell j : Fin (r + 1)) (m : ℕ) (hi : i ≠ ell) :
    orthogonalJacobiTrudiMatrix n (Function.update lam ell m) i j =
      orthogonalJacobiTrudiMatrix n lam i j := by
  simp [orthogonalJacobiTrudiMatrix, Function.update_of_ne hi]

end HigherYoungAllRankOrthogonalTensorPieriCoefficient

namespace HigherYoungAllRankOrthogonalTensorPieriInvalidRows

open MetricCodes.Spherical.HigherWeylBinomialDeterminant
open MetricCodes.Spherical.HigherChannel
open MetricCodes.Spherical.HigherYoungPenultimateRowProjectedLower
open MetricCodes.Spherical.HigherYoungAllRankOrthogonalTensorPieriCoefficient

theorem orthogonalJacobiTrudiMatrix_raiseWeight_eq_updateRow
    {r : ℕ} (n : ℕ) (lam : Fin (r + 1) → ℕ) (i : Fin (r + 1)) :
    orthogonalJacobiTrudiMatrix n (raiseWeight lam i) =
      (orthogonalJacobiTrudiMatrix n lam).updateRow i
        (fun j => orthogonalTensorPieriCoefficient n
          (((lam i : ℤ) - (i.val : ℤ)) + 1) (j.val : ℤ)) := by
  ext k j
  by_cases hk : k = i
  -- PORT: in this proof and the next `Matrix.updateRow` in the `simp` sets of the source is `Matrix.updateRow_apply`:
  -- at this pin unfolding `Matrix.updateRow` leaves a `Function.update` of a matrix that `simp` does not evaluate.
  · subst k
    simp [Matrix.updateRow_apply,
      orthogonalTensorPieriCoefficient_raise_row, raiseWeight]
  · simp [Matrix.updateRow_apply, hk, raiseWeight,
      orthogonalTensorPieriCoefficient_update_row_ne n lam k i j
        (lam i + 1) hk]

theorem orthogonalJacobiTrudiMatrix_lowered_eq_updateRow
    {r : ℕ} (n : ℕ) (lam : Fin (r + 1) → ℕ)
    (i : Fin (r + 1)) (hi : 0 < lam i) :
    orthogonalJacobiTrudiMatrix n (loweredInternalYoungWeight lam i) =
      (orthogonalJacobiTrudiMatrix n lam).updateRow i
        (fun j => orthogonalTensorPieriCoefficient n
          (((lam i : ℤ) - (i.val : ℤ)) - 1) (j.val : ℤ)) := by
  ext k j
  by_cases hk : k = i
  · subst k
    simp [Matrix.updateRow_apply,
      orthogonalTensorPieriCoefficient_lower_row n lam i j hi,
      loweredInternalYoungWeight]
  · simp [Matrix.updateRow_apply, hk, loweredInternalYoungWeight,
      orthogonalTensorPieriCoefficient_update_row_ne n lam k i j
        (lam i - 1) hk]

theorem orthogonalJacobiTrudiDimension_raiseWeight_eq_zero_of_not_antitone
    {r : ℕ} (n : ℕ) {lam : Fin (r + 1) → ℕ}
    (hlam : Antitone lam) (i : Fin (r + 1))
    (hbad : ¬ Antitone (raiseWeight lam i)) :
    orthogonalJacobiTrudiDimension n (raiseWeight lam i) = 0 := by
  classical
  have hviol : ∃ j : Fin r,
      raiseWeight lam i j.castSucc < raiseWeight lam i j.succ := by
    have hnot : ¬ ∀ j : Fin r,
        raiseWeight lam i j.succ ≤ raiseWeight lam i j.castSucc := by
      intro h
      exact hbad (Fin.antitone_iff_succ_le.mpr h)
    push Not at hnot
    exact hnot
  obtain ⟨j, hlt⟩ := hviol
  have hdom := hlam (Fin.castSucc_le_succ j)
  have hji : j.succ = i := by
    by_contra hsucc
    by_cases hcast : j.castSucc = i
    · subst i
      simp [raiseWeight, hsucc] at hlt
      omega
    · simp [raiseWeight, hcast, hsucc] at hlt
      omega
  subst i
  have hne : j.castSucc ≠ j.succ := ne_of_lt Fin.castSucc_lt_succ
  have heq : lam j.castSucc = lam j.succ := by
    simp [raiseWeight, hne] at hlt
    omega
  unfold orthogonalJacobiTrudiDimension
  apply Matrix.det_zero_of_row_eq hne
  funext k
  rw [orthogonalTensorPieriCoefficient_eq_matrix,
    orthogonalTensorPieriCoefficient_eq_matrix]
  have hshift :
      ((raiseWeight lam j.succ j.castSucc : ℤ) -
          (j.castSucc.val : ℤ)) =
        ((raiseWeight lam j.succ j.succ : ℤ) -
          (j.succ.val : ℤ)) := by
    simp [raiseWeight, hne, heq]
  rw [hshift]

theorem orthogonalJacobiTrudiDimension_lowered_eq_zero_of_not_antitone
    {r : ℕ} (n : ℕ) {lam : Fin (r + 1) → ℕ}
    (hlam : Antitone lam) (i : Fin (r + 1))
    (hbad : ¬ Antitone (loweredInternalYoungWeight lam i)) :
    orthogonalJacobiTrudiDimension n (loweredInternalYoungWeight lam i) = 0 := by
  classical
  have hviol : ∃ j : Fin r,
      loweredInternalYoungWeight lam i j.castSucc <
        loweredInternalYoungWeight lam i j.succ := by
    have hnot : ¬ ∀ j : Fin r,
        loweredInternalYoungWeight lam i j.succ ≤
          loweredInternalYoungWeight lam i j.castSucc := by
      intro h
      exact hbad (Fin.antitone_iff_succ_le.mpr h)
    push Not at hnot
    exact hnot
  obtain ⟨j, hlt⟩ := hviol
  have hdom := hlam (Fin.castSucc_le_succ j)
  have hji : j.castSucc = i := by
    by_contra hcast
    by_cases hsucc : j.succ = i
    · subst i
      simp [loweredInternalYoungWeight, hcast] at hlt
      omega
    · simp [loweredInternalYoungWeight, hcast, hsucc] at hlt
      omega
  subst i
  have hne : j.castSucc ≠ j.succ := ne_of_lt Fin.castSucc_lt_succ
  have hne' : j.succ ≠ j.castSucc := Ne.symm hne
  have hpos : 0 < lam j.castSucc := by
    simp [loweredInternalYoungWeight, hne'] at hlt
    omega
  have heq : lam j.castSucc = lam j.succ := by
    simp [loweredInternalYoungWeight, hne'] at hlt
    omega
  unfold orthogonalJacobiTrudiDimension
  apply Matrix.det_zero_of_row_eq hne
  funext k
  rw [orthogonalTensorPieriCoefficient_eq_matrix,
    orthogonalTensorPieriCoefficient_eq_matrix]
  have hshift :
      ((loweredInternalYoungWeight lam j.castSucc j.castSucc : ℤ) -
          (j.castSucc.val : ℤ)) =
        ((loweredInternalYoungWeight lam j.castSucc j.succ : ℤ) -
          (j.succ.val : ℤ)) := by
    simp [loweredInternalYoungWeight, hne']
    rw [Nat.cast_sub (show 1 ≤ lam j.castSucc by omega)]
    push_cast
    have heq' : (lam j.castSucc : ℤ) = (lam j.succ : ℤ) := by
      exact_mod_cast heq
    omega
  rw [hshift]

theorem orthogonalJacobiTrudiMatrix_signed_lower_update_det_eq_zero
    {r : ℕ} (n : ℕ) {lam : Fin (r + 1) → ℕ}
    (hlam : Antitone lam) (i : Fin (r + 1)) (hi : lam i = 0) :
    ((orthogonalJacobiTrudiMatrix n lam).updateRow i
      (fun j => orthogonalTensorPieriCoefficient n
        (((lam i : ℤ) - (i.val : ℤ)) - 1) (j.val : ℤ))).det = 0 := by
  classical
  by_cases hilast : i = Fin.last r
  · subst i
    apply Matrix.det_eq_zero_of_row_eq_zero (Fin.last r)
    intro j
    rw [Matrix.updateRow_self]
    simpa [hi] using
      orthogonalTensorPieriCoefficient_padded_zero_pred_fin n r j
  · have hilt : i < Fin.last r := Fin.lt_last_iff_ne_last.mpr hilast
    let next : Fin (r + 1) :=
      ⟨i.val + 1, by have h := hilt; omega⟩
    have hinext : i < next := by
      change i.val < i.val + 1
      omega
    have hnext : lam next = 0 := by
      have h := hlam hinext.le
      omega
    apply Matrix.det_zero_of_row_eq (ne_of_lt hinext)
    funext j
    rw [Matrix.updateRow_self,
      Matrix.updateRow_ne (Ne.symm (ne_of_lt hinext)),
      orthogonalTensorPieriCoefficient_eq_matrix]
    congr 1
    simp [hi, hnext, next]
    push_cast
    ring

end HigherYoungAllRankOrthogonalTensorPieriInvalidRows

end

noncomputable section

set_option autoImplicit false

open scoped BigOperators

namespace HigherYoungAllRankOrthogonalTensorPieriRowFiltering

open MetricCodes.Spherical.HigherChannel
open MetricCodes.Spherical.HigherWeylBinomialDeterminant
open MetricCodes.Spherical.HigherYoungAllRankOrthogonalTensorPieriCoefficient
open MetricCodes.Spherical.HigherYoungAllRankOrthogonalTensorPieriInvalidRows
open MetricCodes.Spherical.HigherYoungPenultimateRowProjectedLower

def orthogonalTensorPieriRaiseRow {r : ℕ} (n : ℕ)
    (lam : Fin (r + 1) → ℕ) (i : Fin (r + 1)) : Fin (r + 1) → ℤ :=
  fun j => orthogonalTensorPieriCoefficient n
    (((lam i : ℤ) - (i.val : ℤ)) + 1) (j.val : ℤ)

def orthogonalTensorPieriLowerRow {r : ℕ} (n : ℕ)
    (lam : Fin (r + 1) → ℕ) (i : Fin (r + 1)) : Fin (r + 1) → ℤ :=
  fun j => orthogonalTensorPieriCoefficient n
    (((lam i : ℤ) - (i.val : ℤ)) - 1) (j.val : ℤ)

theorem sum_eq_subtype_of_eq_zero
    {ι A : Type*} [Fintype ι] [AddCommMonoid A]
    (P : ι → Prop) [DecidablePred P]
    (f : ι → A) (hzero : ∀ i : ι, ¬ P i → f i = 0) :
    (∑ i : ι, f i) = ∑ i : {i : ι // P i}, f i.val := by
  classical
  calc
    (∑ i : ι, f i) = ∑ i : ι, if P i then f i else 0 := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : P i
      · simp [hi]
      · simp [hi, hzero i hi]
    _ = ∑ i : {i : ι // P i}, f i.val := by
      rw [← Finset.sum_filter]
      exact Finset.sum_subtype (Finset.univ.filter P) (by simp) f

theorem sum_det_updateRow_raise_eq_dominant_subtype
    {r : ℕ} (n : ℕ) (lam : Fin (r + 1) → ℕ)
    (hlam : Antitone lam) :
    (∑ i : Fin (r + 1),
      ((orthogonalJacobiTrudiMatrix n lam).updateRow i
        (orthogonalTensorPieriRaiseRow n lam i)).det) =
      ∑ i : {i : Fin (r + 1) // Antitone (raiseWeight lam i)},
        orthogonalJacobiTrudiDimension n (raiseWeight lam i.val) := by
  classical
  have hterm (i : Fin (r + 1)) :
      ((orthogonalJacobiTrudiMatrix n lam).updateRow i
        (orthogonalTensorPieriRaiseRow n lam i)).det =
        orthogonalJacobiTrudiDimension n (raiseWeight lam i) := by
    unfold orthogonalJacobiTrudiDimension orthogonalTensorPieriRaiseRow
    rw [orthogonalJacobiTrudiMatrix_raiseWeight_eq_updateRow]
  calc
    (∑ i : Fin (r + 1),
      ((orthogonalJacobiTrudiMatrix n lam).updateRow i
        (orthogonalTensorPieriRaiseRow n lam i)).det) =
        ∑ i : Fin (r + 1),
          orthogonalJacobiTrudiDimension n (raiseWeight lam i) := by
            apply Finset.sum_congr rfl
            intro i _
            exact hterm i
    _ = ∑ i : {i : Fin (r + 1) // Antitone (raiseWeight lam i)},
          orthogonalJacobiTrudiDimension n (raiseWeight lam i.val) := by
            apply sum_eq_subtype_of_eq_zero
              (fun i : Fin (r + 1) => Antitone (raiseWeight lam i))
            intro i hbad
            exact orthogonalJacobiTrudiDimension_raiseWeight_eq_zero_of_not_antitone
              n hlam i hbad

theorem sum_det_updateRow_lower_eq_positive_dominant_subtype
    {r : ℕ} (n : ℕ) (lam : Fin (r + 1) → ℕ)
    (hlam : Antitone lam) :
    (∑ i : Fin (r + 1),
      ((orthogonalJacobiTrudiMatrix n lam).updateRow i
        (orthogonalTensorPieriLowerRow n lam i)).det) =
      ∑ i : {i : Fin (r + 1) //
        0 < lam i ∧ Antitone (loweredInternalYoungWeight lam i)},
        orthogonalJacobiTrudiDimension n
          (loweredInternalYoungWeight lam i.val) := by
  classical
  let P : Fin (r + 1) → Prop :=
    fun i => 0 < lam i ∧ Antitone (loweredInternalYoungWeight lam i)
  let f : Fin (r + 1) → ℤ := fun i =>
    ((orthogonalJacobiTrudiMatrix n lam).updateRow i
      (orthogonalTensorPieriLowerRow n lam i)).det
  have hpositive (i : Fin (r + 1)) (hi : 0 < lam i) :
      f i = orthogonalJacobiTrudiDimension n
        (loweredInternalYoungWeight lam i) := by
    dsimp [f]
    unfold orthogonalJacobiTrudiDimension orthogonalTensorPieriLowerRow
    rw [orthogonalJacobiTrudiMatrix_lowered_eq_updateRow n lam i hi]
  have hzero (i : Fin (r + 1)) (hi : ¬ P i) : f i = 0 := by
    by_cases hpos : 0 < lam i
    · have hbad : ¬ Antitone (loweredInternalYoungWeight lam i) := by
        intro hdom
        exact hi ⟨hpos, hdom⟩
      rw [hpositive i hpos]
      exact orthogonalJacobiTrudiDimension_lowered_eq_zero_of_not_antitone
        n hlam i hbad
    · have hweight : lam i = 0 := by omega
      exact orthogonalJacobiTrudiMatrix_signed_lower_update_det_eq_zero
        n hlam i hweight
  change (∑ i : Fin (r + 1), f i) =
    ∑ i : {i : Fin (r + 1) // P i},
      orthogonalJacobiTrudiDimension n
        (loweredInternalYoungWeight lam i.val)
  rw [sum_eq_subtype_of_eq_zero P f hzero]
  apply Finset.sum_congr rfl
  intro i _
  exact hpositive i.val i.property.1

end HigherYoungAllRankOrthogonalTensorPieriRowFiltering

end

noncomputable section

set_option autoImplicit false

namespace HigherYoungAllRankOrthogonalTensorPieriSourceSignatureInjectivity

open MetricCodes.Spherical.HigherChannel
open MetricCodes.Spherical.HigherHarmonicYoung.MixedSignature
open MetricCodes.Spherical.HigherYoungPenultimateRowProjectedLower

def PaddedPieriRaiseRow {r : ℕ} (lam : Fin (r + 1) → ℕ) :=
  {i : Fin (r + 1) // Antitone (raiseWeight lam i)}

noncomputable instance paddedPieriRaiseRowFintype {r : ℕ}
    (lam : Fin (r + 1) → ℕ) : Fintype (PaddedPieriRaiseRow lam) := by
  classical
  unfold PaddedPieriRaiseRow
  infer_instance

def PaddedPieriLowerRow {r : ℕ} (lam : Fin (r + 1) → ℕ) :=
  {i : Fin (r + 1) //
    0 < lam i ∧ Antitone (loweredInternalYoungWeight lam i)}

noncomputable instance paddedPieriLowerRowFintype {r : ℕ}
    (lam : Fin (r + 1) → ℕ) : Fintype (PaddedPieriLowerRow lam) := by
  classical
  unfold PaddedPieriLowerRow
  infer_instance

def PaddedPieriChannel {r : ℕ} (lam : Fin (r + 1) → ℕ) :=
  PaddedPieriRaiseRow lam ⊕ PaddedPieriLowerRow lam

noncomputable instance paddedPieriChannelFintype {r : ℕ}
    (lam : Fin (r + 1) → ℕ) : Fintype (PaddedPieriChannel lam) := by
  unfold PaddedPieriChannel
  infer_instance

def paddedPieriSource {r : ℕ} (lam : Fin (r + 1) → ℕ) :
    PaddedPieriChannel lam → Fin (r + 1) → ℕ :=
  Sum.elim
    (fun i : PaddedPieriRaiseRow lam => raiseWeight lam i.val)
    (fun i : PaddedPieriLowerRow lam =>
      loweredInternalYoungWeight lam i.val)

@[simp] theorem paddedPieriSource_inl {r : ℕ}
    (lam : Fin (r + 1) → ℕ) (i : PaddedPieriRaiseRow lam) :
    paddedPieriSource lam (Sum.inl i) = raiseWeight lam i.val := rfl

@[simp] theorem paddedPieriSource_inr {r : ℕ}
    (lam : Fin (r + 1) → ℕ) (i : PaddedPieriLowerRow lam) :
    paddedPieriSource lam (Sum.inr i) =
      loweredInternalYoungWeight lam i.val := rfl

theorem raiseWeight_row_injective {r : ℕ}
    (lam : Fin (r + 1) → ℕ) :
    Function.Injective (raiseWeight lam) := by
  intro i j hij
  by_contra hne
  have hcoordinate := congrFun hij i
  simp [raiseWeight, hne] at hcoordinate

theorem loweredInternalYoungWeight_row_injective_of_positive {r : ℕ}
    (lam : Fin (r + 1) → ℕ)
    {i j : Fin (r + 1)} (hi : 0 < lam i)
    (hij : loweredInternalYoungWeight lam i =
      loweredInternalYoungWeight lam j) : i = j := by
  by_contra hne
  have hcoordinate := congrFun hij i
  simp [loweredInternalYoungWeight, hne] at hcoordinate
  omega

theorem raiseWeight_ne_loweredInternalYoungWeight {r : ℕ}
    (lam : Fin (r + 1) → ℕ) (i j : Fin (r + 1)) :
    raiseWeight lam i ≠ loweredInternalYoungWeight lam j := by
  intro hij
  have hcoordinate := congrFun hij i
  by_cases heq : i = j
  · subst j
    simp [raiseWeight, loweredInternalYoungWeight] at hcoordinate
    omega
  · simp [raiseWeight, loweredInternalYoungWeight, heq] at hcoordinate

theorem paddedPieriSource_injective {r : ℕ}
    (lam : Fin (r + 1) → ℕ) :
    Function.Injective (paddedPieriSource lam) := by
  intro i j hij
  cases i with
  | inl a =>
      cases j with
      | inl b =>
          have hab : a.val = b.val :=
            raiseWeight_row_injective lam hij
          exact congrArg Sum.inl (Subtype.ext hab)
      | inr b =>
          exact False.elim
            (raiseWeight_ne_loweredInternalYoungWeight lam a.val b.val hij)
  | inr a =>
      cases j with
      | inl b =>
          exact False.elim
            (raiseWeight_ne_loweredInternalYoungWeight lam b.val a.val
              hij.symm)
      | inr b =>
          have hab : a.val = b.val :=
            loweredInternalYoungWeight_row_injective_of_positive lam
              a.property.1 hij
          exact congrArg Sum.inr (Subtype.ext hab)

theorem raiseWeight_loweredInternalYoungWeight {r : ℕ}
    (lam : Fin (r + 1) → ℕ) (i : Fin (r + 1))
    (hi : 0 < lam i) :
    raiseWeight (loweredInternalYoungWeight lam i) i = lam := by
  funext j
  by_cases hji : j = i
  · subst j
    simp [raiseWeight, loweredInternalYoungWeight]
    omega
  · simp [raiseWeight, loweredInternalYoungWeight, hji]

theorem paddedPieriSource_isOneBoxNeighbor {r : ℕ}
    (lam : Fin (r + 1) → ℕ) (i : PaddedPieriChannel lam) :
    IsAllRankOneBoxNeighbor lam (paddedPieriSource lam i) := by
  cases i with
  | inl a =>
      exact ⟨a.val, Or.inl rfl⟩
  | inr a =>
      exact ⟨a.val, Or.inr
        (raiseWeight_loweredInternalYoungWeight lam a.val a.property.1).symm⟩

end HigherYoungAllRankOrthogonalTensorPieriSourceSignatureInjectivity

end

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1800000

open scoped BigOperators InnerProductSpace TensorProduct

namespace HigherHarmonicYoung.AllRankPaddedLowerClebschIntertwining

open MetricCodes.Spherical.HigherChannel
open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRankInternalRowLowerGram
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRowDownstreamActualChannels
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRowMickelssonWeightHomogeneity
open MetricCodes.Spherical.HigherHarmonicYoung.MixedSignature
open MetricCodes.Spherical.HigherYoungArbitraryRowLoweringProjectedAxisWitness
open MetricCodes.Spherical.HigherYoungPenultimateRowProjectedLower

def normalizedPaddedPieriLower
    {r n : ℕ} (target : Fin (r + 1) → ℕ)
    (hdominant : Antitone target)
    (row : Fin (r + 1))
    (hsource : Antitone (raiseWeight target row)) :
    HarmonicYoungSpace (n := n) (raiseWeight target row) →ₗᵢ[ℝ]
      (SpherePacking.Euclidean n ⊗[ℝ]
        HarmonicYoungSpace (n := n) target) :=
  normalizedYoungClebschLower target (raiseWeight target row)
    (sum_raiseWeight target row) row
    (internalRowLowerGramScalar (raiseWeight target row) row)
    (internalRowLowerGramScalar_pos (raiseWeight target row) row
      (by simp [raiseWeight])
      (raiseWeight_strictly_removable target hdominant row))
    (youngClebschLower_inner_of_raisedSignature
      (raiseWeight target row) target row
      (loweredInternalYoungWeight_raiseWeight target row).symm
      (by simp [raiseWeight]) hsource
      (sum_raiseWeight target row))

@[simp] theorem normalizedPaddedPieriLower_toLinearMap
    {r n : ℕ} (target : Fin (r + 1) → ℕ)
    (hdominant : Antitone target)
    (row : Fin (r + 1))
    (hsource : Antitone (raiseWeight target row)) :
    (normalizedPaddedPieriLower (n := n)
      target hdominant row hsource).toLinearMap =
      (Real.sqrt (internalRowLowerGramScalar
        (raiseWeight target row) row))⁻¹ •
        youngClebschLower target (raiseWeight target row)
          (sum_raiseWeight target row) row := rfl

theorem normalizedPaddedPieriLower_rotation_intertwine
    {r n : ℕ} (target : Fin (r + 1) → ℕ)
    (hdominant : Antitone target)
    (row : Fin (r + 1))
    (hsource : Antitone (raiseWeight target row))
    (i j : Fin n) :
    (normalizedPaddedPieriLower (n := n)
      target hdominant row hsource).toLinearMap.comp
        (youngAmbientRotation (raiseWeight target row) i j) =
      (ClebschRotation.tensorAmbientRotation target i j).comp
        (normalizedPaddedPieriLower (n := n)
          target hdominant row hsource).toLinearMap := by
  exact boundaryNormalizedYoungClebschLower_rotation_intertwine
    target (raiseWeight target row) (sum_raiseWeight target row) row
    (internalRowLowerGramScalar (raiseWeight target row) row)
    (internalRowLowerGramScalar_pos (raiseWeight target row) row
      (by simp [raiseWeight])
      (raiseWeight_strictly_removable target hdominant row))
    (youngClebschLower_inner_of_raisedSignature
      (raiseWeight target row) target row
      (loweredInternalYoungWeight_raiseWeight target row).symm
      (by simp [raiseWeight]) hsource
      (sum_raiseWeight target row))
    i j

end HigherHarmonicYoung.AllRankPaddedLowerClebschIntertwining

end

noncomputable section

set_option autoImplicit false

open scoped BigOperators InnerProductSpace TensorProduct

namespace HigherYoungAllRankGTAppendedRowLegality

open MetricCodes.Spherical.HigherChannel
open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherHarmonicYoung.MixedSignature
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankPaddedLowerClebschIntertwining
open MetricCodes.Spherical.HigherYoungAllRankOrthogonalTensorPieriSourceSignatureInjectivity
open MetricCodes.Spherical.ThreeRowYoungBranching

theorem appendZeroWeight_antitone {r : ℕ}
    (lam : Fin (r + 1) → ℕ) (hdom : Antitone lam) :
    Antitone (appendZeroWeight lam) := by
  intro i j hij
  induction i using Fin.lastCases with
  | last =>
      have hj : j = Fin.last (r + 1) := by
        apply Fin.ext
        have hbound := j.isLt
        change r + 1 ≤ j.val at hij
        change j.val = r + 1
        omega
      subst j
      exact le_rfl
  | cast i =>
      induction j using Fin.lastCases with
      | last => simp
      | cast j =>
          have hle : i ≤ j := by simpa using hij
          simpa using hdom hle

end HigherYoungAllRankGTAppendedRowLegality

end

namespace HigherHarmonicYoung

noncomputable section

set_option autoImplicit false

namespace AllRankGTAppendedRowExclusion

open MetricCodes.Spherical.HigherChannel
open MetricCodes.Spherical.HigherHarmonicYoung.BranchingDimension
open MetricCodes.Spherical.HigherRepresentationGraph
open MetricCodes.Spherical.ThreeRowYoungBranching

theorem appendedRowFullBranchSignature_terminal_pos
    {r : ℕ} (lam : Fin (r + 1) → ℕ)
    (nu : FullBranchWeight
      (raiseWeight (appendZeroWeight lam) (Fin.last (r + 1)))) :
    0 < fullBranchSignature nu (Fin.last r).castSucc := by
  have hlast := fullBranchSignature_succ_le nu (Fin.last r)
  have hpositive : 1 ≤ fullBranchSignature nu (Fin.last r).castSucc := by
    simpa [raiseWeight] using hlast
  omega

theorem appendedRowFullBranchSignature_ne_appendZero
    {r : ℕ} (lam : Fin (r + 2) → ℕ)
    (mu : Fin (r + 1) → ℕ)
    (nu : FullBranchWeight
      (raiseWeight (appendZeroWeight lam) (Fin.last (r + 2)))) :
    fullBranchSignature nu ≠ appendZeroWeight (appendZeroWeight mu) := by
  intro hsignature
  have hpositive := appendedRowFullBranchSignature_terminal_pos lam nu
  rw [hsignature] at hpositive
  simp at hpositive

end AllRankGTAppendedRowExclusion

end

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 500000

open scoped BigOperators InnerProductSpace TensorProduct

namespace AllRankTensorClebschCompleteness

open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherHarmonicYoung.MixedSignature
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankOrthogonalBranchCompleteness
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTRelativeCasimirProjector

theorem actualTensorClebsch_iSup_range_eq_top_of_finrank
    {ι : Type*} [Fintype ι]
    {r n : ℕ} (hn : 2 * r + 2 ≤ n)
    (target : Fin (r + 1) → ℕ) (hdom : Antitone target)
    (source : ι → Fin (r + 1) → ℕ)
    (hsource : ∀ i, IsAllRankOneBoxNeighbor target (source i))
    (hinj : Function.Injective source)
    (A : (i : ι) → HarmonicYoungSpace (n := n) (source i) →ₗᵢ[ℝ]
      (SpherePacking.Euclidean n ⊗[ℝ]
        HarmonicYoungSpace (n := n) target))
    (hA : ∀ (i : ι) (a b : Fin n),
      (A i).toLinearMap.comp (youngAmbientRotation (source i) a b) =
        (ClebschRotation.tensorAmbientRotation target a b).comp
          (A i).toLinearMap)
    (hdim : n * Module.finrank ℝ (HarmonicYoungSpace (n := n) target) =
      ∑ i : ι, Module.finrank ℝ
        (HarmonicYoungSpace (n := n) (source i))) :
    (⨆ i : ι, LinearMap.range (A i).toLinearMap) =
      (⊤ : Submodule ℝ
        (SpherePacking.Euclidean n ⊗[ℝ]
          HarmonicYoungSpace (n := n) target)) := by
  apply orthogonalBranch_iSup_range_eq_top A
  · intro i j hij p q
    have hne : source i ≠ source j := fun h => hij (hinj h)
    have hzero := allRankYoungChannel_crossGram_eq_zero_of_oneBoxNeighbors
      hn target (source i) (source j) hdom (hsource i) (hsource j) hne
      (A i).toLinearMap (A j).toLinearMap (hA i) (hA j)
    calc
      ⟪A i p, A j q⟫_ℝ =
          ⟪p, (A i).toLinearMap.adjoint (A j q)⟫_ℝ :=
            (LinearMap.adjoint_inner_right (A i).toLinearMap p (A j q)).symm
      _ = 0 := by
        have hz : (A i).toLinearMap.adjoint (A j q) = 0 := by
          simpa using LinearMap.congr_fun hzero q
        rw [hz]
        exact @inner_zero_right ℝ
          (HarmonicYoungSpace (n := n) (source i)) _ _ _ p
  · rw [Module.finrank_tensorProduct]
    simpa [SpherePacking.Euclidean] using hdim

theorem orthogonalCompleteBranch_mem_selected_iSup
    {ι V : Type*} [Fintype ι]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V]
    {E : ι → Type*}
    [∀ i, NormedAddCommGroup (E i)]
    [∀ i, InnerProductSpace ℝ (E i)]
    [∀ i, FiniteDimensional ℝ (E i)]
    (A : (i : ι) → E i →ₗᵢ[ℝ] V)
    (horth : ∀ i j : ι, i ≠ j →
      ∀ p : E i, ∀ q : E j, ⟪A i p, A j q⟫_ℝ = 0)
    (hdim : Module.finrank ℝ V =
      ∑ i : ι, Module.finrank ℝ (E i))
    (P : ι → Prop) [DecidablePred P]
    (x : V)
    (hexcluded : ∀ i : ι, ¬ P i → ∀ y : E i, ⟪x, A i y⟫_ℝ = 0) :
    x ∈ (⨆ i : {i : ι // P i}, LinearMap.range (A i.val).toLinearMap) := by
  classical
  have hsum := orthogonalBranch_sum_projection A horth hdim x
  rw [← hsum]
  apply Submodule.sum_mem
  intro i _
  by_cases hi : P i
  · exact
      (le_iSup
        (fun j : {i : ι // P i} =>
          LinearMap.range (A j.val).toLinearMap)
        ⟨i, hi⟩)
          (Submodule.starProjection_apply_mem
            (LinearMap.range (A i).toLinearMap) x)
  · have hzero :
        (LinearMap.range (A i).toLinearMap).starProjection x = 0 := by
      apply (Submodule.starProjection_apply_eq_zero_iff
        (LinearMap.range (A i).toLinearMap)).mpr
      apply ((LinearMap.range (A i).toLinearMap).mem_orthogonal' x).mpr
      rintro _ ⟨y, rfl⟩
      exact hexcluded i hi y
    rw [hzero]
    exact Submodule.zero_mem _

end AllRankTensorClebschCompleteness

end

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 600000

open scoped BigOperators InnerProductSpace TensorProduct

namespace AllRankGTCompressedResolventSpectral

open MetricCodes.Spherical.HigherChannel
open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGelfandTsetlinCanonicalFibre
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTAppendedRowExclusion
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTCompressedResolvent
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTRelativeCasimirProjector
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankTensorClebschCompleteness
open MetricCodes.Spherical.HigherHarmonicYoung.MixedSignature
open MetricCodes.Spherical.HigherRepresentationGraph
open MetricCodes.Spherical.HigherYoungAllRankGTCharacteristicResidue
open MetricCodes.Spherical.ThreeRowYoungBranching

def gtSignedEigenvectorSpan {r n : ℕ}
    (lam : Fin (r + 1) → ℕ) :
    Submodule ℝ
      (SpherePacking.Euclidean n ⊗[ℝ]
        HarmonicYoungSpace (n := n) lam) :=
  ⨆ z : Fin (r + 1) × Bool,
    Module.End.eigenspace (gtRelativeCasimir (n := n) lam)
      (signedNode (HigherChannel.ambientShift n lam) z)

theorem gtChannelCharacteristic_eval_signedNode {r n : ℕ}
    (lam : Fin (r + 1) → ℕ) (z : Fin (r + 1) × Bool) :
    (gtChannelCharacteristicPolynomial n lam).eval
      (signedNode (HigherChannel.ambientShift n lam) z) = 0 := by
  unfold gtChannelCharacteristicPolynomial signedAmbientCharacteristic
  exact Lagrange.eval_nodal_at_node (Finset.mem_univ z)

theorem gtChannelCharacteristic_aeval_apply_eigen {r n : ℕ}
    (lam : Fin (r + 1) → ℕ) (z : Fin (r + 1) × Bool)
    (v : SpherePacking.Euclidean n ⊗[ℝ]
      HarmonicYoungSpace (n := n) lam)
    (hv : gtRelativeCasimir (n := n) lam v =
      signedNode (HigherChannel.ambientShift n lam) z • v) :
    Polynomial.aeval (gtRelativeCasimir (n := n) lam)
      (gtChannelCharacteristicPolynomial n lam) v = 0 := by
  rw [Module.End.aeval_apply_of_mem_apply_eq_smul hv,
    gtChannelCharacteristic_eval_signedNode lam z, zero_smul]

theorem gtSignedEigenspace_le_characteristic_ker {r n : ℕ}
    (lam : Fin (r + 1) → ℕ) (z : Fin (r + 1) × Bool) :
    Module.End.eigenspace (gtRelativeCasimir (n := n) lam)
        (signedNode (HigherChannel.ambientShift n lam) z) ≤
      LinearMap.ker
        (Polynomial.aeval (gtRelativeCasimir (n := n) lam)
          (gtChannelCharacteristicPolynomial n lam)) := by
  intro v hv
  exact gtChannelCharacteristic_aeval_apply_eigen lam z v
    ((Module.End.mem_eigenspace_iff).mp hv)

theorem gtSignedEigenvectorSpan_le_characteristic_ker {r n : ℕ}
    (lam : Fin (r + 1) → ℕ) :
    gtSignedEigenvectorSpan (n := n) lam ≤
      LinearMap.ker
        (Polynomial.aeval (gtRelativeCasimir (n := n) lam)
          (gtChannelCharacteristicPolynomial n lam)) := by
  unfold gtSignedEigenvectorSpan
  exact iSup_le (gtSignedEigenspace_le_characteristic_ker lam)

theorem gtSignedEigenvectorSpan_mem_of_orthogonalComplete_retained_channels
    {ι : Type*} [Fintype ι]
    {r n : ℕ} (lam : Fin (r + 1) → ℕ)
    (E : ι → Type*)
    [∀ i, NormedAddCommGroup (E i)]
    [∀ i, InnerProductSpace ℝ (E i)]
    [∀ i, FiniteDimensional ℝ (E i)]
    (A : (i : ι) → E i →ₗᵢ[ℝ]
      (SpherePacking.Euclidean n ⊗[ℝ]
        HarmonicYoungSpace (n := n) lam))
    (horth : ∀ i j : ι, i ≠ j →
      ∀ p : E i, ∀ q : E j, ⟪A i p, A j q⟫_ℝ = 0)
    (hdim : Module.finrank ℝ
        (SpherePacking.Euclidean n ⊗[ℝ]
          HarmonicYoungSpace (n := n) lam) =
      ∑ i : ι, Module.finrank ℝ (E i))
    (P : ι → Prop) [DecidablePred P]
    (heigen : ∀ i : ι, P i → ∃ z : Fin (r + 1) × Bool,
      ∀ q : E i,
        gtRelativeCasimir (n := n) lam (A i q) =
          signedNode (HigherChannel.ambientShift n lam) z • A i q)
    (v : SpherePacking.Euclidean n ⊗[ℝ]
      HarmonicYoungSpace (n := n) lam)
    (hexcluded : ∀ i : ι, ¬ P i →
      ∀ q : E i, ⟪v, A i q⟫_ℝ = 0) :
    v ∈ gtSignedEigenvectorSpan (n := n) lam := by
  have hretained := orthogonalCompleteBranch_mem_selected_iSup
    A horth hdim P v hexcluded
  have hle :
      (⨆ i : {i : ι // P i}, LinearMap.range (A i.val).toLinearMap) ≤
        gtSignedEigenvectorSpan (n := n) lam := by
    apply iSup_le
    intro i
    rintro _ ⟨q, rfl⟩
    obtain ⟨z, hz⟩ := heigen i.val i.property
    apply Submodule.mem_iSup_of_mem z
    exact Module.End.mem_eigenspace_iff.mpr (hz q)
  exact hle hretained

theorem gtSignedEigenvectorSpan_gtRelativeCasimir_mem {r n : ℕ}
    (lam : Fin (r + 1) → ℕ)
    (v : SpherePacking.Euclidean n ⊗[ℝ]
      HarmonicYoungSpace (n := n) lam)
    (hv : v ∈ gtSignedEigenvectorSpan (n := n) lam) :
    gtRelativeCasimir (n := n) lam v ∈
      gtSignedEigenvectorSpan (n := n) lam := by
  change v ∈ ⨆ z : Fin (r + 1) × Bool,
    Module.End.eigenspace (gtRelativeCasimir (n := n) lam)
      (signedNode (HigherChannel.ambientShift n lam) z) at hv
  change gtRelativeCasimir (n := n) lam v ∈
    ⨆ z : Fin (r + 1) × Bool,
      Module.End.eigenspace (gtRelativeCasimir (n := n) lam)
        (signedNode (HigherChannel.ambientShift n lam) z)
  refine Submodule.iSup_induction
    (motive := fun w => gtRelativeCasimir (n := n) lam w ∈
      gtSignedEigenvectorSpan (n := n) lam) _ hv ?_ ?_ ?_
  · intro z w hw
    apply Submodule.mem_iSup_of_mem z
    rw [(Module.End.mem_eigenspace_iff).mp hw]
    exact (Module.End.eigenspace _ _).smul_mem _ hw
  · simp
  · intro v w hv hw
    rw [map_add]
    exact (gtSignedEigenvectorSpan (n := n) lam).add_mem hv hw

theorem gtSignedEigenvectorSpan_gtRelativeCasimir_iterate_mem
    {r n : ℕ} (lam : Fin (r + 1) → ℕ)
    (v : SpherePacking.Euclidean n ⊗[ℝ]
      HarmonicYoungSpace (n := n) lam)
    (hv : v ∈ gtSignedEigenvectorSpan (n := n) lam) (k : ℕ) :
    (gtRelativeCasimir (n := n) lam ^ k) v ∈
      gtSignedEigenvectorSpan (n := n) lam := by
  induction k with
  | zero => simpa using hv
  | succ k ih =>
      rw [pow_succ', Module.End.mul_eq_comp, LinearMap.comp_apply]
      exact gtSignedEigenvectorSpan_gtRelativeCasimir_mem lam _ ih

theorem gtChannelCharacteristic_aeval_apply_iterate_eq_zero
    {r n : ℕ} (lam : Fin (r + 1) → ℕ)
    (v : SpherePacking.Euclidean n ⊗[ℝ]
      HarmonicYoungSpace (n := n) lam)
    (hv : v ∈ gtSignedEigenvectorSpan (n := n) lam) (k : ℕ) :
    Polynomial.aeval (gtRelativeCasimir (n := n) lam)
        (gtChannelCharacteristicPolynomial n lam)
        ((gtRelativeCasimir (n := n) lam ^ k) v) = 0 :=
  gtSignedEigenvectorSpan_le_characteristic_ker lam
    (gtSignedEigenvectorSpan_gtRelativeCasimir_iterate_mem lam v hv k)

theorem gtChannelCharacteristic_aeval_apply_canonicalAxis_iterate_eq_zero
    {r n : ℕ} (lam : Fin (r + 2) → ℕ)
    (mu : Fin (r + 1) → ℕ) (h : Interlaces lam mu)
    (hgram : PositiveGelfandTsetlinFischerGram (n := n) lam mu h)
    (p : HarmonicYoungSpace (n := n) mu)
    (hp : canonicalGelfandTsetlinAxisTensor lam mu h hgram p ∈
      gtSignedEigenvectorSpan (n := n + 1) lam) (k : ℕ) :
    Polynomial.aeval (gtRelativeCasimir (n := n + 1) lam)
        (gtChannelCharacteristicPolynomial (n + 1) lam)
        ((gtRelativeCasimir (n := n + 1) lam ^ k)
          (canonicalGelfandTsetlinAxisTensor lam mu h hgram p)) = 0 :=
  gtChannelCharacteristic_aeval_apply_iterate_eq_zero lam _ hp k

end AllRankGTCompressedResolventSpectral

end

end HigherHarmonicYoung

noncomputable section

set_option autoImplicit false

namespace HigherYoungAllRankOrthogonalTensorPieriBoundaryColumn

theorem det_updateCol_of_row_delta
    {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι R) (i : ι) (v : ι → R)
    (hrow : ∀ j, M i j = if j = i then 1 else 0) :
    (M.updateCol i v).det = v i * M.det := by
  classical
  let residual : ι → R := fun k => v k - v i * M k i
  have hv : v = v i • (fun k => M k i) + residual := by
    funext k
    simp [residual]
  have hzero : (M.updateCol i residual).det = 0 := by
    apply Matrix.det_eq_zero_of_row_eq_zero i
    intro j
    by_cases hji : j = i
    · subst j
      simp [residual, hrow i]
    · simp [Matrix.updateCol, hji, hrow j]
  calc
    (M.updateCol i v).det =
        (M.updateCol i (v i • (fun k => M k i) + residual)).det := by
      exact congrArg (fun w => (M.updateCol i w).det) hv
    _ = (M.updateCol i (v i • (fun k => M k i))).det +
        (M.updateCol i residual).det :=
      Matrix.det_updateCol_add M i _ _
    _ = v i * M.det + (M.updateCol i residual).det := by
      rw [Matrix.det_updateCol_smul, Matrix.updateCol_eq_self]
    _ = v i * M.det := by rw [hzero, add_zero]

theorem det_updateCol_last_of_lastRow_delta
    {R : Type*} [CommRing R] {r : ℕ}
    (M : Matrix (Fin (r + 1)) (Fin (r + 1)) R)
    (v : Fin (r + 1) → R)
    (hrow : ∀ j, M (Fin.last r) j = if j = Fin.last r then 1 else 0) :
    (M.updateCol (Fin.last r) v).det = v (Fin.last r) * M.det :=
  det_updateCol_of_row_delta M (Fin.last r) v hrow

end HigherYoungAllRankOrthogonalTensorPieriBoundaryColumn

end

namespace HigherHarmonicYoung

noncomputable section

set_option autoImplicit false

open scoped BigOperators

namespace AllRankOrthogonalTensorPieriDimension

open MetricCodes.Spherical.HigherChannel
open MetricCodes.Spherical.HigherHierarchy
open MetricCodes.Spherical.HigherWeylAllRankJacobiTrudiWeylEvaluation
open MetricCodes.Spherical.HigherWeylBinomialDeterminant
open MetricCodes.Spherical.HigherYoungAllRankOrthogonalTensorPieriCoefficient
open MetricCodes.Spherical.HigherYoungAllRankOrthogonalTensorPieriBoundaryColumn
open MetricCodes.Spherical.HigherYoungAllRankOrthogonalTensorPieriRowFiltering
open MetricCodes.Spherical.HigherYoungPenultimateRowProjectedLower

def orthogonalTensorPieriSignedShiftMatrix {r : ℕ} (n : ℕ)
    (lam : Fin (r + 1) → ℕ) :
    Matrix (Fin (r + 1)) (Fin (r + 1)) ℤ :=
  fun i j =>
    orthogonalTensorPieriCoefficient n
        (((lam i : ℤ) - (i.val : ℤ)) + 1) (j.val : ℤ) +
      orthogonalTensorPieriCoefficient n
        (((lam i : ℤ) - (i.val : ℤ)) - 1) (j.val : ℤ)

def orthogonalTensorPieriNextColumn {r : ℕ} (n : ℕ)
    (lam : Fin (r + 1) → ℕ) (j : Fin (r + 1)) : Fin (r + 1) → ℤ :=
  fun i => orthogonalTensorPieriCoefficient n
    ((lam i : ℤ) - (i.val : ℤ)) ((j.val : ℤ) + 1)

def orthogonalTensorPieriPrevColumn {r : ℕ} (n : ℕ)
    (lam : Fin (r + 1) → ℕ) (j : Fin (r + 1)) : Fin (r + 1) → ℤ :=
  fun i => orthogonalTensorPieriCoefficient n
    ((lam i : ℤ) - (i.val : ℤ)) ((j.val : ℤ) - 1)

theorem orthogonalTensorPieriSignedShiftMatrix_column
    {r : ℕ} (n : ℕ) (lam : Fin (r + 1) → ℕ)
    (j : Fin (r + 1)) :
    (fun i => orthogonalTensorPieriSignedShiftMatrix n lam i j) =
      orthogonalTensorPieriNextColumn n lam j +
        orthogonalTensorPieriPrevColumn n lam j := by
  funext i
  exact orthogonalTensorPieriCoefficient_row_shift n
    ((lam i : ℤ) - (i.val : ℤ)) (j.val : ℤ)

theorem det_updateCol_orthogonalTensorPieriNextColumn_eq_zero
    {r : ℕ} (n : ℕ) (lam : Fin (r + 1) → ℕ)
    (j : Fin (r + 1)) (hj : j ≠ Fin.last r) :
    ((orthogonalJacobiTrudiMatrix n lam).updateCol j
      (orthogonalTensorPieriNextColumn n lam j)).det = 0 := by
  have hlt : j.val < r := by
    have h := Fin.lt_last_iff_ne_last.mpr hj
    exact h
  let next : Fin (r + 1) := ⟨j.val + 1, by omega⟩
  have hne : next ≠ j := by
    intro h
    have hv := congrArg Fin.val h
    simp [next] at hv
  have hcol : orthogonalTensorPieriNextColumn n lam j =
      (fun i => orthogonalJacobiTrudiMatrix n lam i next) := by
    funext i
    rw [orthogonalTensorPieriCoefficient_eq_matrix]
    change
      orthogonalTensorPieriCoefficient n
          ((lam i : ℤ) - (i.val : ℤ)) ((j.val : ℤ) + 1) =
        orthogonalTensorPieriCoefficient n
          ((lam i : ℤ) - (i.val : ℤ)) (next.val : ℤ)
    simp [next]
  rw [hcol]
  exact Matrix.det_updateCol_eq_zero hne

theorem det_updateCol_orthogonalTensorPieriPrevColumn_eq_zero
    {r : ℕ} (n : ℕ) (lam : Fin (r + 1) → ℕ)
    (j : Fin (r + 1)) :
    ((orthogonalJacobiTrudiMatrix n lam).updateCol j
      (orthogonalTensorPieriPrevColumn n lam j)).det = 0 := by
  by_cases hj : j.val = 0
  · apply Matrix.det_eq_zero_of_column_eq_zero j
    intro i
    simp [orthogonalTensorPieriPrevColumn, hj,
      orthogonalTensorPieriCoefficient_neg_one]
  · have hpositive : 0 < j.val := Nat.pos_of_ne_zero hj
    let prev : Fin (r + 1) := ⟨j.val - 1, by have := j.isLt; omega⟩
    have hne : prev ≠ j := by
      intro h
      have hv := congrArg Fin.val h
      simp [prev] at hv
      omega
    have hcol : orthogonalTensorPieriPrevColumn n lam j =
        (fun i => orthogonalJacobiTrudiMatrix n lam i prev) := by
      funext i
      rw [orthogonalTensorPieriCoefficient_eq_matrix]
      change
        orthogonalTensorPieriCoefficient n
            ((lam i : ℤ) - (i.val : ℤ)) ((j.val : ℤ) - 1) =
          orthogonalTensorPieriCoefficient n
            ((lam i : ℤ) - (i.val : ℤ)) (prev.val : ℤ)
      congr 1
      simp [prev, Nat.cast_sub (show 1 ≤ j.val by omega)]
    rw [hcol]
    exact Matrix.det_updateCol_eq_zero hne

theorem sum_det_updateCol_orthogonalTensorPieriSignedShiftMatrix
    {r : ℕ} (n : ℕ) (lam : Fin (r + 1) → ℕ) :
    (∑ j : Fin (r + 1),
      ((orthogonalJacobiTrudiMatrix n lam).updateCol j
        (fun i => orthogonalTensorPieriSignedShiftMatrix n lam i j)).det) =
      ((orthogonalJacobiTrudiMatrix n lam).updateCol (Fin.last r)
        (orthogonalTensorPieriNextColumn n lam (Fin.last r))).det := by
  classical
  rw [Finset.sum_eq_single (Fin.last r)]
  · rw [orthogonalTensorPieriSignedShiftMatrix_column,
      Matrix.det_updateCol_add,
      det_updateCol_orthogonalTensorPieriPrevColumn_eq_zero,
      add_zero]
  · intro j _ hj
    rw [orthogonalTensorPieriSignedShiftMatrix_column,
      Matrix.det_updateCol_add,
      det_updateCol_orthogonalTensorPieriNextColumn_eq_zero n lam j hj,
      det_updateCol_orthogonalTensorPieriPrevColumn_eq_zero,
      add_zero]
  · simp

theorem sum_det_updateRow_eq_sum_det_updateCol
    {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    (M B : Matrix ι ι R) :
    (∑ i : ι, (M.updateRow i (B i)).det) =
      ∑ j : ι, (M.updateCol j (fun i => B i j)).det := by
  classical
  calc
    (∑ i : ι, (M.updateRow i (B i)).det) =
        ∑ i : ι, ∑ j : ι, M.adjugate j i * B i j := by
      apply Finset.sum_congr rfl
      intro i _
      rw [← Matrix.cramer_transpose_apply M (B i) i,
        Matrix.cramer_eq_adjugate_mulVec]
      simp [Matrix.mulVec, dotProduct, ← Matrix.adjugate_transpose]
    _ = ∑ j : ι, ∑ i : ι, M.adjugate j i * B i j := by
      rw [Finset.sum_comm]
    _ = ∑ j : ι, (M.updateCol j (fun i => B i j)).det := by
      apply Finset.sum_congr rfl
      intro j _
      rw [← Matrix.cramer_apply M (fun i => B i j) j,
        Matrix.cramer_eq_adjugate_mulVec]
      simp [Matrix.mulVec, dotProduct]

theorem orthogonalJacobiTrudiMatrix_lastRow_delta
    {r : ℕ} (n : ℕ) (lam : Fin (r + 1) → ℕ)
    (hzero : lam (Fin.last r) = 0) (j : Fin (r + 1)) :
    orthogonalJacobiTrudiMatrix n lam (Fin.last r) j =
      if j = Fin.last r then 1 else 0 := by
  rw [orthogonalTensorPieriCoefficient_eq_matrix]
  have harg :
      ((lam (Fin.last r) : ℤ) - ((Fin.last r).val : ℤ)) =
        -(r : ℤ) := by simp [hzero]
  rw [harg, orthogonalTensorPieriCoefficient_padded_zero_fin]
  by_cases hj : j = Fin.last r
  · subst j
    simp
  · have hval : j.val ≠ r := by
      intro heq
      apply hj
      apply Fin.ext
      simpa using heq
    simp [hj, hval]

theorem orthogonalTensorPieriNextColumn_last
    {r : ℕ} (n : ℕ) (lam : Fin (r + 1) → ℕ)
    (hzero : lam (Fin.last r) = 0) :
    orthogonalTensorPieriNextColumn n lam (Fin.last r)
      (Fin.last r) = (n : ℤ) := by
  unfold orthogonalTensorPieriNextColumn
  simp only [Fin.val_last]
  have harg : ((lam (Fin.last r) : ℤ) - (r : ℤ)) =
      -(r : ℤ) := by simp [hzero]
  rw [harg]
  convert orthogonalTensorPieriCoefficient_padded_zero_succ n r using 1
  push_cast
  ring

theorem sum_det_updateRow_orthogonalTensorPieriSignedShiftMatrix
    {r : ℕ} (n : ℕ) (lam : Fin (r + 1) → ℕ)
    (hzero : lam (Fin.last r) = 0) :
    (∑ i : Fin (r + 1),
      ((orthogonalJacobiTrudiMatrix n lam).updateRow i
        (orthogonalTensorPieriSignedShiftMatrix n lam i)).det) =
      (n : ℤ) * orthogonalJacobiTrudiDimension n lam := by
  calc
    (∑ i : Fin (r + 1),
        ((orthogonalJacobiTrudiMatrix n lam).updateRow i
          (orthogonalTensorPieriSignedShiftMatrix n lam i)).det) =
        ∑ j : Fin (r + 1),
          ((orthogonalJacobiTrudiMatrix n lam).updateCol j
            (fun i => orthogonalTensorPieriSignedShiftMatrix n lam i j)).det :=
      sum_det_updateRow_eq_sum_det_updateCol
        (orthogonalJacobiTrudiMatrix n lam)
        (orthogonalTensorPieriSignedShiftMatrix n lam)
    _ = ((orthogonalJacobiTrudiMatrix n lam).updateCol (Fin.last r)
          (orthogonalTensorPieriNextColumn n lam (Fin.last r))).det :=
      sum_det_updateCol_orthogonalTensorPieriSignedShiftMatrix n lam
    _ = orthogonalTensorPieriNextColumn n lam (Fin.last r)
          (Fin.last r) * (orthogonalJacobiTrudiMatrix n lam).det :=
      det_updateCol_last_of_lastRow_delta
        (orthogonalJacobiTrudiMatrix n lam)
        (orthogonalTensorPieriNextColumn n lam (Fin.last r))
        (orthogonalJacobiTrudiMatrix_lastRow_delta n lam hzero)
    _ = (n : ℤ) * orthogonalJacobiTrudiDimension n lam := by
      rw [orthogonalTensorPieriNextColumn_last n lam hzero]
      rfl

theorem orthogonalJacobiTrudiDimension_tensorPieri
    {r : ℕ} (n : ℕ) (lam : Fin (r + 1) → ℕ)
    (hdom : Antitone lam) (hzero : lam (Fin.last r) = 0) :
    (∑ i : {i : Fin (r + 1) // Antitone (raiseWeight lam i)},
      orthogonalJacobiTrudiDimension n (raiseWeight lam i.val)) +
      (∑ i : {i : Fin (r + 1) //
        0 < lam i ∧ Antitone (loweredInternalYoungWeight lam i)},
        orthogonalJacobiTrudiDimension n
          (loweredInternalYoungWeight lam i.val)) =
      (n : ℤ) * orthogonalJacobiTrudiDimension n lam := by
  classical
  have hsplit :
      (∑ i : Fin (r + 1),
        ((orthogonalJacobiTrudiMatrix n lam).updateRow i
          (orthogonalTensorPieriSignedShiftMatrix n lam i)).det) =
        (∑ i : Fin (r + 1),
          ((orthogonalJacobiTrudiMatrix n lam).updateRow i
            (orthogonalTensorPieriRaiseRow n lam i)).det) +
        (∑ i : Fin (r + 1),
          ((orthogonalJacobiTrudiMatrix n lam).updateRow i
            (orthogonalTensorPieriLowerRow n lam i)).det) := by
    calc
      (∑ i : Fin (r + 1),
        ((orthogonalJacobiTrudiMatrix n lam).updateRow i
          (orthogonalTensorPieriSignedShiftMatrix n lam i)).det) =
          ∑ i : Fin (r + 1),
            (((orthogonalJacobiTrudiMatrix n lam).updateRow i
              (orthogonalTensorPieriRaiseRow n lam i)).det +
            ((orthogonalJacobiTrudiMatrix n lam).updateRow i
              (orthogonalTensorPieriLowerRow n lam i)).det) := by
        apply Finset.sum_congr rfl
        intro i _
        change
          ((orthogonalJacobiTrudiMatrix n lam).updateRow i
            (orthogonalTensorPieriRaiseRow n lam i +
              orthogonalTensorPieriLowerRow n lam i)).det = _
        exact Matrix.det_updateRow_add _ _ _ _
      _ = _ := by rw [Finset.sum_add_distrib]
  have hraw := sum_det_updateRow_orthogonalTensorPieriSignedShiftMatrix
    n lam hzero
  rw [hsplit,
    sum_det_updateRow_raise_eq_dominant_subtype n lam hdom,
    sum_det_updateRow_lower_eq_positive_dominant_subtype n lam hdom] at hraw
  exact hraw

theorem weyl_tensorPieri_dimension
    {r n : ℕ} (hn : 2 * r + 4 ≤ n)
    (lam : Fin (r + 1) → ℕ)
    (hdom : Antitone lam) (hzero : lam (Fin.last r) = 0) :
    (∑ i : {i : Fin (r + 1) // Antitone (raiseWeight lam i)},
      Weyl.dimension n (raiseWeight lam i.val)) +
      (∑ i : {i : Fin (r + 1) //
        0 < lam i ∧ Antitone (loweredInternalYoungWeight lam i)},
        Weyl.dimension n (loweredInternalYoungWeight lam i.val)) =
      (n : ℝ) * Weyl.dimension n lam := by
  have h := congrArg (fun z : ℤ => (z : ℝ))
    (orthogonalJacobiTrudiDimension_tensorPieri n lam hdom hzero)
  push_cast at h
  simpa only [orthogonalJacobiTrudiDimension_eq_weyl hn] using h

theorem finrank_harmonicYoung_tensorPieri
    {r n : ℕ} (hn : 2 * r + 4 ≤ n)
    (lam : Fin (r + 1) → ℕ)
    (hdom : Antitone lam) (hzero : lam (Fin.last r) = 0) :
    (∑ i : {i : Fin (r + 1) // Antitone (raiseWeight lam i)},
      Module.finrank ℝ
        (HarmonicYoungSpace (n := n) (raiseWeight lam i.val))) +
      (∑ i : {i : Fin (r + 1) //
        0 < lam i ∧ Antitone (loweredInternalYoungWeight lam i)},
        Module.finrank ℝ
          (HarmonicYoungSpace (n := n)
            (loweredInternalYoungWeight lam i.val))) =
      n * Module.finrank ℝ (HarmonicYoungSpace (n := n) lam) := by
  have h := weyl_tensorPieri_dimension hn lam hdom hzero
  have hreal :
      ((∑ i : {i : Fin (r + 1) // Antitone (raiseWeight lam i)},
          Module.finrank ℝ
            (HarmonicYoungSpace (n := n) (raiseWeight lam i.val))) +
        (∑ i : {i : Fin (r + 1) //
          0 < lam i ∧ Antitone (loweredInternalYoungWeight lam i)},
          Module.finrank ℝ
            (HarmonicYoungSpace (n := n)
              (loweredInternalYoungWeight lam i.val))) : ℕ) =
        ((n * Module.finrank ℝ
          (HarmonicYoungSpace (n := n) lam) : ℕ) : ℝ) := by
    push_cast
    convert h using 1
    · apply congrArg₂ (· + ·)
      · apply Finset.sum_congr rfl
        intro i _
        exact (weyl_dimension_eq_finrank_harmonicYoung hn
          (raiseWeight lam i.val) i.property).symm
      · apply Finset.sum_congr rfl
        intro i _
        exact (weyl_dimension_eq_finrank_harmonicYoung hn
          (loweredInternalYoungWeight lam i.val) i.property.2).symm
    · rw [weyl_dimension_eq_finrank_harmonicYoung hn lam hdom]
  exact_mod_cast hreal

end AllRankOrthogonalTensorPieriDimension

end

noncomputable section

set_option autoImplicit false

open scoped BigOperators InnerProductSpace TensorProduct

namespace AllRankGTTensorPieriNormalizedChannels

open MetricCodes.Spherical.HigherChannel
open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherHarmonicYoung.MixedSignature
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankCanonicalEdgeRaisingGram
open MetricCodes.Spherical.HigherYoungAllRankActualProjectedAxisAssembly
open MetricCodes.Spherical.HigherYoungAllRankOrthogonalTensorPieriSourceSignatureInjectivity
open MetricCodes.Spherical.HigherYoungPenultimateRowProjectedLower

private theorem target_tail_finiteInterlacing_metriccodes2_9210a270
    {r n : ℕ} (hn : 2 * r + 4 ≤ n)
    (target : Fin (r + 1) → ℕ) (hdom : Antitone target) :
    FiniteInterlacing n target (fun i : Fin r => target i.succ) := by
  refine ⟨hn, ?_⟩
  intro i
  exact ⟨hdom (Fin.castSucc_le_succ i), le_rfl⟩

private theorem lowered_target_tail_finiteInterlacing_metriccodes2_9210a270
    {r n : ℕ} (hn : 2 * r + 4 ≤ n)
    (target : Fin (r + 1) → ℕ) (hdom : Antitone target)
    (row : Fin (r + 1))
    (hlow : Antitone (loweredInternalYoungWeight target row)) :
    FiniteInterlacing n
      (loweredInternalYoungWeight target row)
      (fun i : Fin r => target i.succ) := by
  refine ⟨hn, ?_⟩
  intro i
  constructor
  · by_cases hrow : i.castSucc = row
    · have hnext : i.succ ≠ row := by
        rw [← hrow]
        exact ne_of_gt (Fin.castSucc_lt_succ (i := i))
      have h := hlow (Fin.castSucc_le_succ i)
      simpa [loweredInternalYoungWeight, hrow, hnext] using h
    · simpa [loweredInternalYoungWeight, hrow] using
        hdom (Fin.castSucc_le_succ i)
  · by_cases hrow : i.succ = row
    · simp [loweredInternalYoungWeight, hrow]
    · simp [loweredInternalYoungWeight, hrow]

private theorem existsNormalizedPaddedPieriRaising_metriccodes2_9210a270
    {r n : ℕ} (hn : 2 * r + 4 ≤ n)
    (target : Fin (r + 1) → ℕ) (hdom : Antitone target)
    (row : PaddedPieriLowerRow target) :
    ∃ A : HarmonicYoungSpace (n := n)
        (loweredInternalYoungWeight target row.val) →ₗᵢ[ℝ]
          (SpherePacking.Euclidean n ⊗[ℝ]
            HarmonicYoungSpace (n := n) target),
      ∀ a b : Fin n,
        A.toLinearMap.comp
            (youngAmbientRotation
              (loweredInternalYoungWeight target row.val) a b) =
          (ClebschRotation.tensorAmbientRotation target a b).comp
            A.toLinearMap := by
  let low := loweredInternalYoungWeight target row.val
  let mu : Fin r → ℕ := fun i => target i.succ
  have hrecover : raiseWeight low row.val = target :=
    raiseWeight_loweredInternalYoungWeight target row.val row.property.1
  have htail : FiniteInterlacing n target mu :=
    target_tail_finiteInterlacing_metriccodes2_9210a270 hn target hdom
  have hlowtail : FiniteInterlacing n low mu :=
    lowered_target_tail_finiteInterlacing_metriccodes2_9210a270 hn target hdom
      row.val row.property.2
  obtain ⟨c, hc, hinner, _⟩ :=
    canonicalEdgeRaisingGram_of_signature_eq low target mu row.val
      hrecover.symm hlowtail htail
  let hdegree : (∑ i, target i) = (∑ i, low i) + 1 :=
    loweredInternalYoungWeight_sum_add_one target row.val row.property.1
  let A := normalizedYoungClebschRaise target low hdegree row.val c hc hinner
  refine ⟨A, ?_⟩
  intro a b
  exact boundaryNormalizedYoungClebschRaise_rotation_intertwine
    target low hdegree row.val c hc hinner a b

def normalizedPaddedPieriRaising
    {r n : ℕ} (hn : 2 * r + 4 ≤ n)
    (target : Fin (r + 1) → ℕ) (hdom : Antitone target)
    (row : PaddedPieriLowerRow target) :
    HarmonicYoungSpace (n := n)
        (loweredInternalYoungWeight target row.val) →ₗᵢ[ℝ]
      (SpherePacking.Euclidean n ⊗[ℝ]
        HarmonicYoungSpace (n := n) target) :=
  Classical.choose (existsNormalizedPaddedPieriRaising_metriccodes2_9210a270 hn target hdom row)

theorem normalizedPaddedPieriRaising_rotation_intertwine
    {r n : ℕ} (hn : 2 * r + 4 ≤ n)
    (target : Fin (r + 1) → ℕ) (hdom : Antitone target)
    (row : PaddedPieriLowerRow target) (a b : Fin n) :
    (normalizedPaddedPieriRaising hn target hdom row).toLinearMap.comp
        (youngAmbientRotation
          (loweredInternalYoungWeight target row.val) a b) =
      (ClebschRotation.tensorAmbientRotation target a b).comp
        (normalizedPaddedPieriRaising hn target hdom row).toLinearMap :=
  Classical.choose_spec
    (existsNormalizedPaddedPieriRaising_metriccodes2_9210a270 hn target hdom row) a b

end AllRankGTTensorPieriNormalizedChannels

end

end HigherHarmonicYoung

noncomputable section

set_option autoImplicit false

open scoped BigOperators InnerProductSpace TensorProduct

namespace HigherYoungAllRankOrthogonalTensorPieriActualChannels

open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherHarmonicYoung.MixedSignature
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankOrthogonalTensorPieriDimension
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankPaddedLowerClebschIntertwining
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTTensorPieriNormalizedChannels
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankTensorClebschCompleteness
open MetricCodes.Spherical.HigherYoungAllRankOrthogonalTensorPieriSourceSignatureInjectivity

def paddedOrthogonalTensorPieriChannel
    {r n : ℕ} (hn : 2 * r + 4 ≤ n)
    (target : Fin (r + 1) → ℕ) (hdom : Antitone target) :
    (i : PaddedPieriChannel target) →
      HarmonicYoungSpace (n := n) (paddedPieriSource target i) →ₗᵢ[ℝ]
        (SpherePacking.Euclidean n ⊗[ℝ]
          HarmonicYoungSpace (n := n) target)
  | Sum.inl row =>
      normalizedPaddedPieriLower target hdom row.val row.property
  | Sum.inr row =>
      normalizedPaddedPieriRaising hn target hdom row

theorem paddedOrthogonalTensorPieriChannel_rotation_intertwine
    {r n : ℕ} (hn : 2 * r + 4 ≤ n)
    (target : Fin (r + 1) → ℕ) (hdom : Antitone target)
    (i : PaddedPieriChannel target) (a b : Fin n) :
    (paddedOrthogonalTensorPieriChannel hn target hdom i).toLinearMap.comp
        (youngAmbientRotation (paddedPieriSource target i) a b) =
      (ClebschRotation.tensorAmbientRotation target a b).comp
        (paddedOrthogonalTensorPieriChannel hn target hdom i).toLinearMap := by
  cases i with
  | inl row =>
      exact normalizedPaddedPieriLower_rotation_intertwine
        target hdom row.val row.property a b
  | inr row =>
      exact normalizedPaddedPieriRaising_rotation_intertwine
        hn target hdom row a b

theorem paddedOrthogonalTensorPieri_finrank
    {r n : ℕ} (hn : 2 * r + 4 ≤ n)
    (target : Fin (r + 1) → ℕ) (hdom : Antitone target)
    (hzero : target (Fin.last r) = 0) :
    n * Module.finrank ℝ (HarmonicYoungSpace (n := n) target) =
      ∑ i : PaddedPieriChannel target,
        Module.finrank ℝ
          (HarmonicYoungSpace (n := n) (paddedPieriSource target i)) := by
  change
    n * Module.finrank ℝ (HarmonicYoungSpace (n := n) target) =
      ∑ i : PaddedPieriRaiseRow target ⊕ PaddedPieriLowerRow target,
        Module.finrank ℝ
          (HarmonicYoungSpace (n := n) (paddedPieriSource target i))
  rw [Fintype.sum_sum_type]
  exact (finrank_harmonicYoung_tensorPieri hn target hdom hzero).symm

theorem paddedOrthogonalTensorPieri_iSup_range_eq_top
    {r n : ℕ} (hn : 2 * r + 4 ≤ n)
    (target : Fin (r + 1) → ℕ) (hdom : Antitone target)
    (hzero : target (Fin.last r) = 0) :
    (⨆ i : PaddedPieriChannel target,
      LinearMap.range
        (paddedOrthogonalTensorPieriChannel hn target hdom i).toLinearMap) =
      (⊤ : Submodule ℝ
        (SpherePacking.Euclidean n ⊗[ℝ]
          HarmonicYoungSpace (n := n) target)) := by
  apply actualTensorClebsch_iSup_range_eq_top_of_finrank
    (by omega) target hdom (paddedPieriSource target)
    (paddedPieriSource_isOneBoxNeighbor target)
    (paddedPieriSource_injective target)
    (paddedOrthogonalTensorPieriChannel hn target hdom)
    (paddedOrthogonalTensorPieriChannel_rotation_intertwine hn target hdom)
  exact paddedOrthogonalTensorPieri_finrank hn target hdom hzero

end HigherYoungAllRankOrthogonalTensorPieriActualChannels

end

namespace HigherHarmonicYoung

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 600000

open scoped BigOperators InnerProductSpace TensorProduct

namespace AllRankZeroRowTensorCasimirConjugacy

open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherHarmonicYoung.MixedSignature
open MetricCodes.Spherical.HigherHarmonicYoung.ClebschRotation
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTRelativeCasimirProjector
open MetricCodes.Spherical.HigherYoungAllRankZeroRowRotationEquivariance
open MetricCodes.Spherical.ThreeRowYoungBranching

@[simp] theorem allRankCasimirEigenvalue_appendZeroWeight
    {r n : ℕ} (lam : Fin (r + 1) → ℕ) :
    allRankCasimirEigenvalue n (appendZeroWeight lam) =
      allRankCasimirEigenvalue n lam := by
  unfold allRankCasimirEigenvalue
  rw [Fin.sum_univ_castSucc]
  simp

def zeroRowTensorIsometryEquiv {r n : ℕ}
    (lam : Fin (r + 1) → ℕ) :
    (SpherePacking.Euclidean n ⊗[ℝ]
      HarmonicYoungSpace (n := n) lam) ≃ₗᵢ[ℝ]
        (SpherePacking.Euclidean n ⊗[ℝ]
          HarmonicYoungSpace (n := n) (appendZeroWeight lam)) :=
  (appendZeroRowIsometryEquiv (n := n) lam).lTensor
    (SpherePacking.Euclidean n)

@[simp] theorem zeroRowTensorIsometryEquiv_tmul
    {r n : ℕ} (lam : Fin (r + 1) → ℕ)
    (v : SpherePacking.Euclidean n)
    (p : HarmonicYoungSpace (n := n) lam) :
    zeroRowTensorIsometryEquiv lam (v ⊗ₜ[ℝ] p) =
      v ⊗ₜ[ℝ] appendZeroRowIsometryEquiv lam p := rfl

@[simp] theorem zeroRowTensorIsometryEquiv_symm_tmul
    {r n : ℕ} (lam : Fin (r + 1) → ℕ)
    (v : SpherePacking.Euclidean n)
    (p : HarmonicYoungSpace (n := n) (appendZeroWeight lam)) :
    (zeroRowTensorIsometryEquiv lam).symm (v ⊗ₜ[ℝ] p) =
      v ⊗ₜ[ℝ] (appendZeroRowIsometryEquiv lam).symm p := rfl

theorem zeroRowTensorIsometryEquiv_rotation_intertwine
    {r n : ℕ} (lam : Fin (r + 1) → ℕ) (a b : Fin n) :
    (zeroRowTensorIsometryEquiv lam).toLinearMap.comp
        (tensorAmbientRotation lam a b) =
      (tensorAmbientRotation (appendZeroWeight lam) a b).comp
        (zeroRowTensorIsometryEquiv lam).toLinearMap := by
  apply TensorProduct.ext'
  intro v p
  change zeroRowTensorIsometryEquiv lam
      (tensorAmbientRotation lam a b (v ⊗ₜ[ℝ] p)) =
    tensorAmbientRotation (appendZeroWeight lam) a b
      (zeroRowTensorIsometryEquiv lam (v ⊗ₜ[ℝ] p))
  simp only [tensorAmbientRotation_tmul, map_add,
    zeroRowTensorIsometryEquiv_tmul]
  congr 1
  exact congrArg (fun q => v ⊗ₜ[ℝ] q)
    (LinearMap.congr_fun
      (appendZeroRowIsometryEquiv_rotation_intertwine lam a b) p)

theorem zeroRowTensorIsometryEquiv_symm_rotation_intertwine
    {r n : ℕ} (lam : Fin (r + 1) → ℕ) (a b : Fin n) :
    (zeroRowTensorIsometryEquiv (n := n) lam).symm.toLinearMap.comp
        (tensorAmbientRotation (appendZeroWeight lam) a b) =
      (tensorAmbientRotation lam a b).comp
        (zeroRowTensorIsometryEquiv (n := n) lam).symm.toLinearMap := by
  apply TensorProduct.ext'
  intro v p
  change (zeroRowTensorIsometryEquiv (n := n) lam).symm
      (tensorAmbientRotation (appendZeroWeight lam) a b (v ⊗ₜ[ℝ] p)) =
    tensorAmbientRotation lam a b
      ((zeroRowTensorIsometryEquiv (n := n) lam).symm (v ⊗ₜ[ℝ] p))
  simp only [tensorAmbientRotation_tmul, map_add,
    zeroRowTensorIsometryEquiv_symm_tmul]
  congr 1
  exact congrArg (fun q => v ⊗ₜ[ℝ] q)
    (LinearMap.congr_fun
      (appendZeroRowIsometryEquiv_symm_rotation_intertwine lam a b) p)

theorem zeroRowTensorIsometryEquiv_symm_tensorCasimir_intertwine
    {r n : ℕ} (lam : Fin (r + 1) → ℕ) :
    (zeroRowTensorIsometryEquiv (n := n) lam).symm.toLinearMap.comp
        (gtTensorCasimir (appendZeroWeight lam)) =
      (gtTensorCasimir lam).comp
        (zeroRowTensorIsometryEquiv (n := n) lam).symm.toLinearMap := by
  apply LinearMap.ext
  intro x
  have hrot (a b : Fin n)
      (y : SpherePacking.Euclidean n ⊗[ℝ]
        HarmonicYoungSpace (n := n) (appendZeroWeight lam)) :
      (zeroRowTensorIsometryEquiv (n := n) lam).symm.toLinearMap
          (tensorAmbientRotation (appendZeroWeight lam) a b y) =
        tensorAmbientRotation lam a b
          ((zeroRowTensorIsometryEquiv (n := n) lam).symm.toLinearMap y) :=
    LinearMap.congr_fun
      (zeroRowTensorIsometryEquiv_symm_rotation_intertwine lam a b) y
  simp only [LinearMap.comp_apply, gtTensorCasimir, LinearMap.smul_apply,
    LinearMap.sum_apply, LinearMap.neg_apply, map_smul, map_sum, map_neg]
  simp_rw [hrot]

theorem zeroRowTensorIsometryEquiv_symm_relativeCasimir_intertwine
    {r n : ℕ} (lam : Fin (r + 1) → ℕ) :
    (zeroRowTensorIsometryEquiv (n := n) lam).symm.toLinearMap.comp
        (gtRelativeCasimir (appendZeroWeight lam)) =
      (gtRelativeCasimir lam).comp
        (zeroRowTensorIsometryEquiv (n := n) lam).symm.toLinearMap := by
  apply LinearMap.ext
  intro x
  have h := LinearMap.congr_fun
    (zeroRowTensorIsometryEquiv_symm_tensorCasimir_intertwine lam) x
  simp only [LinearMap.comp_apply] at h
  simp only [gtRelativeCasimir, LinearMap.comp_apply, LinearMap.smul_apply,
    LinearMap.sub_apply, LinearMap.id_apply, map_smul, map_sub]
  rw [allRankCasimirEigenvalue_appendZeroWeight, h]

end AllRankZeroRowTensorCasimirConjugacy

namespace AllRankGTRelativeCasimirZeroRowTransport

open MetricCodes.Spherical.HigherChannel
open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTCompressedResolvent
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTCompressedResolventSpectral
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTRelativeCasimirProjector
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankZeroRowTensorCasimirConjugacy
open MetricCodes.Spherical.HigherRepresentationGraph (Interlaces)
open MetricCodes.Spherical.HigherYoungAllRankGTCharacteristicResidue
open MetricCodes.Spherical.HigherYoungAllRankOrthogonalTensorPieriActualChannels
open MetricCodes.Spherical.HigherYoungAllRankOrthogonalTensorPieriSourceSignatureInjectivity
open MetricCodes.Spherical.HigherYoungPenultimateRowProjectedLower
open MetricCodes.Spherical.ThreeRowYoungBranching

@[simp] theorem ambientShift_appendZeroWeight_castSucc
    {r n : ℕ} (lam : Fin (r + 1) → ℕ) (i : Fin (r + 1)) :
    HigherChannel.ambientShift n (appendZeroWeight lam) i.castSucc =
      HigherChannel.ambientShift n lam i := by
  simp [HigherChannel.ambientShift]

def retainedPaddedPieriChannel {r : ℕ}
    (lam : Fin (r + 1) → ℕ) :
    PaddedPieriChannel (appendZeroWeight lam) → Prop
  | Sum.inl row => row.val ≠ Fin.last (r + 1)
  | Sum.inr _ => True

theorem paddedPieriLowerRow_ne_last {r : ℕ}
    (lam : Fin (r + 1) → ℕ)
    (row : PaddedPieriLowerRow (appendZeroWeight lam)) :
    row.val ≠ Fin.last (r + 1) := by
  intro h
  have hpos := row.property.1
  rw [h, appendZeroWeight_last] at hpos
  omega

theorem raiseWeight_appendZeroWeight_castSucc
    {r : ℕ} (lam : Fin (r + 1) → ℕ) (row : Fin (r + 1)) :
    raiseWeight (appendZeroWeight lam) row.castSucc =
      appendZeroWeight (raiseWeight lam row) := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [raiseWeight, appendZeroWeight_last,
      Function.update_of_ne (Ne.symm (Fin.castSucc_ne_last row))]
  · by_cases h : j = row
    · subst j
      simp [raiseWeight]
    · have hcast : j.castSucc ≠ row.castSucc := by
        intro h'
        exact h (Fin.ext (congrArg (fun k : Fin (r + 2) => k.val) h'))
      simp [raiseWeight, h, hcast]

theorem loweredInternalYoungWeight_appendZeroWeight_castSucc
    {r : ℕ} (lam : Fin (r + 1) → ℕ) (row : Fin (r + 1)) :
    loweredInternalYoungWeight (appendZeroWeight lam) row.castSucc =
      appendZeroWeight (loweredInternalYoungWeight lam row) := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [loweredInternalYoungWeight, appendZeroWeight_last,
      Function.update_of_ne (Ne.symm (Fin.castSucc_ne_last row))]
  · by_cases h : j = row
    · subst j
      simp [loweredInternalYoungWeight]
    · have hcast : j.castSucc ≠ row.castSucc := by
        intro h'
        exact h (Fin.ext (congrArg (fun k : Fin (r + 2) => k.val) h'))
      simp [loweredInternalYoungWeight, h, hcast]

def retainedPaddedPieriSignedNode {r : ℕ}
    (lam : Fin (r + 1) → ℕ) :
    {i : PaddedPieriChannel (appendZeroWeight lam) //
      retainedPaddedPieriChannel lam i} → Fin (r + 1) × Bool
  | ⟨Sum.inl row, hrow⟩ => ⟨row.val.castPred hrow, true⟩
  | ⟨Sum.inr row, _⟩ =>
      ⟨row.val.castPred (paddedPieriLowerRow_ne_last lam row), false⟩

def retainedPaddedPieriPhysicalSource {r : ℕ}
    (lam : Fin (r + 1) → ℕ) :
    {i : PaddedPieriChannel (appendZeroWeight lam) //
      retainedPaddedPieriChannel lam i} → Fin (r + 1) → ℕ
  | ⟨Sum.inl row, hrow⟩ =>
      raiseWeight lam (row.val.castPred hrow)
  | ⟨Sum.inr row, _⟩ =>
      loweredInternalYoungWeight lam
        (row.val.castPred (paddedPieriLowerRow_ne_last lam row))

theorem paddedPieriSource_retained_eq_appendZero
    {r : ℕ} (lam : Fin (r + 1) → ℕ)
    (i : {j : PaddedPieriChannel (appendZeroWeight lam) //
      retainedPaddedPieriChannel lam j}) :
    paddedPieriSource (appendZeroWeight lam) i.val =
      appendZeroWeight (retainedPaddedPieriPhysicalSource lam i) := by
  rcases i with ⟨(row | row), hrow⟩
  · change raiseWeight (appendZeroWeight lam) row.val =
      appendZeroWeight (raiseWeight lam (row.val.castPred hrow))
    calc
      raiseWeight (appendZeroWeight lam) row.val =
          raiseWeight (appendZeroWeight lam)
            (row.val.castPred hrow).castSucc := by
              -- PORT: `rw [Fin.castSucc_castPred]` of the source, which does not find its pattern at this pin.
              exact congrArg (raiseWeight (appendZeroWeight lam)) (Fin.castSucc_castPred _ _).symm
      _ = _ := raiseWeight_appendZeroWeight_castSucc lam _
  · change loweredInternalYoungWeight (appendZeroWeight lam) row.val =
      appendZeroWeight (loweredInternalYoungWeight lam
        (row.val.castPred (paddedPieriLowerRow_ne_last lam row)))
    calc
      loweredInternalYoungWeight (appendZeroWeight lam) row.val =
          loweredInternalYoungWeight (appendZeroWeight lam)
            (row.val.castPred
              (paddedPieriLowerRow_ne_last lam row)).castSucc := by
                rw [Fin.castSucc_castPred]
      _ = _ := loweredInternalYoungWeight_appendZeroWeight_castSucc lam _

theorem retainedPaddedPieriSignedNode_injective {r : ℕ}
    (lam : Fin (r + 1) → ℕ) :
    Function.Injective (retainedPaddedPieriSignedNode lam) := by
  intro i j hij
  rcases i with ⟨(a | a), ha⟩
  · rcases j with ⟨(b | b), hb⟩
    · have hrow := congrArg Prod.fst hij
      change a.val.castPred ha = b.val.castPred hb at hrow
      have hab : a.val = b.val :=
        Fin.ext (congrArg (fun k : Fin (r + 1) => k.val) hrow)
      apply Subtype.ext
      exact congrArg Sum.inl (Subtype.ext hab)
    · have hsign := congrArg Prod.snd hij
      simp [retainedPaddedPieriSignedNode] at hsign
  · rcases j with ⟨(b | b), hb⟩
    · have hsign := congrArg Prod.snd hij
      simp [retainedPaddedPieriSignedNode] at hsign
    · have hrow := congrArg Prod.fst hij
      change a.val.castPred (paddedPieriLowerRow_ne_last lam a) =
        b.val.castPred (paddedPieriLowerRow_ne_last lam b) at hrow
      have hab : a.val = b.val :=
        Fin.ext (congrArg (fun k : Fin (r + 1) => k.val) hrow)
      apply Subtype.ext
      exact congrArg Sum.inr (Subtype.ext hab)

theorem signedNode_appendZeroWeight_retained_raise
    {r n : ℕ} (lam : Fin (r + 1) → ℕ)
    (row : PaddedPieriRaiseRow (appendZeroWeight lam))
    (hrow : row.val ≠ Fin.last (r + 1)) :
    signedNode (HigherChannel.ambientShift n (appendZeroWeight lam))
        (row.val, true) =
      signedNode (HigherChannel.ambientShift n lam)
        (retainedPaddedPieriSignedNode lam
          ⟨Sum.inl row, hrow⟩) := by
  change HigherChannel.ambientShift n (appendZeroWeight lam) row.val =
    HigherChannel.ambientShift n lam (row.val.castPred hrow)
  calc
    HigherChannel.ambientShift n (appendZeroWeight lam) row.val =
        HigherChannel.ambientShift n (appendZeroWeight lam)
          (row.val.castPred hrow).castSucc := by
            rw [Fin.castSucc_castPred]
    _ = _ := ambientShift_appendZeroWeight_castSucc lam _

theorem signedNode_appendZeroWeight_retained_lower
    {r n : ℕ} (lam : Fin (r + 1) → ℕ)
    (row : PaddedPieriLowerRow (appendZeroWeight lam)) :
    signedNode (HigherChannel.ambientShift n (appendZeroWeight lam))
        (row.val, false) =
      signedNode (HigherChannel.ambientShift n lam)
        (retainedPaddedPieriSignedNode lam
          ⟨Sum.inr row, trivial⟩) := by
  change -HigherChannel.ambientShift n (appendZeroWeight lam) row.val =
    -HigherChannel.ambientShift n lam
      (row.val.castPred (paddedPieriLowerRow_ne_last lam row))
  congr 1
  calc
    HigherChannel.ambientShift n (appendZeroWeight lam) row.val =
        HigherChannel.ambientShift n (appendZeroWeight lam)
          (row.val.castPred
            (paddedPieriLowerRow_ne_last lam row)).castSucc := by
              rw [Fin.castSucc_castPred]
    _ = _ := ambientShift_appendZeroWeight_castSucc lam _

def zeroRowTransportPaddedPieriChannel
    {r n : ℕ} (lam : Fin (r + 1) → ℕ)
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (A : E →ₗᵢ[ℝ]
      (SpherePacking.Euclidean n ⊗[ℝ]
        HarmonicYoungSpace (n := n) (appendZeroWeight lam))) :
    E →ₗᵢ[ℝ]
      (SpherePacking.Euclidean n ⊗[ℝ]
        HarmonicYoungSpace (n := n) lam) :=
  (zeroRowTensorIsometryEquiv (n := n) lam).symm.toLinearIsometry.comp A

@[simp] theorem zeroRowTransportPaddedPieriChannel_apply
    {r n : ℕ} (lam : Fin (r + 1) → ℕ)
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (A : E →ₗᵢ[ℝ]
      (SpherePacking.Euclidean n ⊗[ℝ]
        HarmonicYoungSpace (n := n) (appendZeroWeight lam)))
    (p : E) :
    zeroRowTransportPaddedPieriChannel lam A p =
      (zeroRowTensorIsometryEquiv (n := n) lam).symm (A p) := rfl

theorem zeroRowTransportPaddedPieriChannel_eigen_of_intertwine
    {r n : ℕ} (lam : Fin (r + 1) → ℕ)
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (A : E →ₗᵢ[ℝ]
      (SpherePacking.Euclidean n ⊗[ℝ]
        HarmonicYoungSpace (n := n) (appendZeroWeight lam)))
    (hconj :
      (gtRelativeCasimir (n := n) lam).comp
        (zeroRowTensorIsometryEquiv (n := n) lam).symm.toLinearMap =
      (zeroRowTensorIsometryEquiv (n := n) lam).symm.toLinearMap.comp
        (gtRelativeCasimir (n := n) (appendZeroWeight lam)))
    (c : ℝ) (p : E)
    (heigen : gtRelativeCasimir (n := n) (appendZeroWeight lam) (A p) =
      c • A p) :
    gtRelativeCasimir (n := n) lam
        (zeroRowTransportPaddedPieriChannel lam A p) =
      c • zeroRowTransportPaddedPieriChannel lam A p := by
  have h := LinearMap.congr_fun hconj (A p)
  change gtRelativeCasimir (n := n) lam
      ((zeroRowTensorIsometryEquiv (n := n) lam).symm (A p)) =
    (zeroRowTensorIsometryEquiv (n := n) lam).symm
      (gtRelativeCasimir (n := n) (appendZeroWeight lam) (A p)) at h
  rw [heigen, map_smul] at h
  exact h

theorem transportedPaddedPieriChannel_eigen_of_retained
    {r n : ℕ} (hn : 2 * (r + 1) + 4 ≤ n)
    (lam : Fin (r + 1) → ℕ)
    (hdom : Antitone (appendZeroWeight lam))
    (i : {j : PaddedPieriChannel (appendZeroWeight lam) //
      retainedPaddedPieriChannel lam j})
    (p : HarmonicYoungSpace (n := n)
      (paddedPieriSource (appendZeroWeight lam) i.val)) :
    gtRelativeCasimir (n := n) lam
        (zeroRowTransportPaddedPieriChannel lam
          (paddedOrthogonalTensorPieriChannel
            hn (appendZeroWeight lam) hdom i.val) p) =
      signedNode (HigherChannel.ambientShift n lam)
          (retainedPaddedPieriSignedNode lam i) •
        zeroRowTransportPaddedPieriChannel lam
          (paddedOrthogonalTensorPieriChannel
            hn (appendZeroWeight lam) hdom i.val) p := by
  rcases i with ⟨(row | row), hrow⟩
  · have hchannel := gtRelativeCasimir_raise_channel
      (appendZeroWeight lam) row.val
      (paddedOrthogonalTensorPieriChannel hn
        (appendZeroWeight lam) hdom (Sum.inl row)).toLinearMap
      (paddedOrthogonalTensorPieriChannel_rotation_intertwine hn
        (appendZeroWeight lam) hdom (Sum.inl row)) p
    have htransport := zeroRowTransportPaddedPieriChannel_eigen_of_intertwine
      lam
      (paddedOrthogonalTensorPieriChannel hn
        (appendZeroWeight lam) hdom (Sum.inl row))
      (zeroRowTensorIsometryEquiv_symm_relativeCasimir_intertwine lam).symm
      (signedNode
        (HigherChannel.ambientShift n (appendZeroWeight lam))
        (row.val, true)) p hchannel
    rw [signedNode_appendZeroWeight_retained_raise lam row hrow]
      at htransport
    exact htransport
  · have hsource : appendZeroWeight lam =
        raiseWeight
          (paddedPieriSource (appendZeroWeight lam) (Sum.inr row)) row.val := by
      simpa using
        (raiseWeight_loweredInternalYoungWeight
          (appendZeroWeight lam) row.val row.property.1).symm
    have hchannel := gtRelativeCasimir_lower_channel
      (appendZeroWeight lam)
      (paddedPieriSource (appendZeroWeight lam) (Sum.inr row)) row.val
      hsource
      (paddedOrthogonalTensorPieriChannel hn
        (appendZeroWeight lam) hdom (Sum.inr row)).toLinearMap
      (paddedOrthogonalTensorPieriChannel_rotation_intertwine hn
        (appendZeroWeight lam) hdom (Sum.inr row)) p
    have htransport := zeroRowTransportPaddedPieriChannel_eigen_of_intertwine
      lam
      (paddedOrthogonalTensorPieriChannel hn
        (appendZeroWeight lam) hdom (Sum.inr row))
      (zeroRowTensorIsometryEquiv_symm_relativeCasimir_intertwine lam).symm
      (signedNode
        (HigherChannel.ambientShift n (appendZeroWeight lam))
        (row.val, false)) p hchannel
    rw [signedNode_appendZeroWeight_retained_lower lam row] at htransport
    exact htransport

end AllRankGTRelativeCasimirZeroRowTransport

end

end HigherHarmonicYoung

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 500000

open scoped BigOperators

namespace HigherYoungAllRankGTArrowheadSchurComplement

open MetricCodes.Spherical.HigherChannel

def gtStabilizerArrowheadNode {r : ℕ} (rho : ℝ) (M : Fin r → ℝ) :
    Unit ⊕ (Fin r × Bool) → ℝ
  | .inl _ => -rho
  | .inr (m, true) => M m - 1 / 2
  | .inr (m, false) => -M m - 1 / 2

@[simp] theorem gtStabilizerArrowheadNode_pos {r : ℕ}
    (rho : ℝ) (M : Fin r → ℝ) (m : Fin r) :
    gtStabilizerArrowheadNode rho M (.inr (m, true)) =
      M m - 1 / 2 := rfl

@[simp] theorem gtStabilizerArrowheadNode_neg {r : ℕ}
    (rho : ℝ) (M : Fin r → ℝ) (m : Fin r) :
    gtStabilizerArrowheadNode rho M (.inr (m, false)) =
      -M m - 1 / 2 := rfl

def gtStabilizerArrowheadMinor {r : ℕ}
    (rho : ℝ) (M : Fin r → ℝ) : Polynomial ℝ :=
  Lagrange.nodal
    (Finset.univ : Finset (Unit ⊕ (Fin r × Bool)))
    (gtStabilizerArrowheadNode rho M)

theorem gtStabilizerArrowheadMinor_eq_channelNumerator {r : ℕ}
    (rho : ℝ) (M : Fin r → ℝ) :
    gtStabilizerArrowheadMinor rho M =
      channelNumeratorPolynomial rho M := by
  classical
  unfold gtStabilizerArrowheadMinor Lagrange.nodal
    channelNumeratorPolynomial
  rw [Fintype.prod_sum_type]
  simp only [Fintype.prod_unique, Fintype.prod_prod_type,
    Fintype.prod_bool]
  congr 1
  · simp [gtStabilizerArrowheadNode]
  · apply Finset.prod_congr rfl
    intro m _
    simp only [gtStabilizerArrowheadNode, map_sub, map_neg, map_add]
    ring

end HigherYoungAllRankGTArrowheadSchurComplement

end

namespace HigherHarmonicYoung

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 2400000

open scoped BigOperators InnerProductSpace

namespace AllRankGTInvalidRowCharacteristicMinorVanishing

open MetricCodes.Spherical.HigherChannel
open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGelfandTsetlinCanonicalFibre
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTAxisCompressedCharacteristicMinor
open MetricCodes.Spherical.HigherRepresentationGraph (Interlaces)
open MetricCodes.Spherical.HigherYoungAllRankGTArrowheadSchurComplement
open MetricCodes.Spherical.HigherYoungAllRankGTCharacteristicResidue
open MetricCodes.Spherical.HigherYoungPenultimateRowProjectedLower

theorem not_interlaces_raiseWeight_iff_upperWall
    {r : ℕ} (lam : Fin (r + 2) → ℕ) (mu : Fin (r + 1) → ℕ)
    (h : Interlaces lam mu) (row : Fin (r + 1)) :
    ¬ Interlaces lam (raiseWeight mu row) ↔
      lam row.castSucc = mu row := by
  constructor
  · intro hbad
    by_contra hne
    have hstrict : mu row < lam row.castSucc := by
      have hle := (h row).1
      omega
    apply hbad
    intro j
    by_cases hj : j = row
    · subst j
      simp only [raiseWeight, Function.update_self]
      constructor
      · omega
      · have hle := (h row).2
        omega
    · simpa [raiseWeight, hj] using h j
  · intro hwall hraise
    have hupper := (hraise row).1
    simp [raiseWeight, hwall] at hupper

theorem not_interlaces_loweredInternalYoungWeight_iff_lowerWall
    {r : ℕ} (lam : Fin (r + 2) → ℕ) (mu : Fin (r + 1) → ℕ)
    (h : Interlaces lam mu) (row : Fin (r + 1))
    (hpositive : 0 < mu row) :
    ¬ Interlaces lam (loweredInternalYoungWeight mu row) ↔
      lam row.succ = mu row := by
  constructor
  · intro hbad
    by_contra hne
    have hstrict : lam row.succ < mu row := by
      have hle := (h row).2
      omega
    apply hbad
    intro j
    by_cases hj : j = row
    · subst j
      simp only [loweredInternalYoungWeight, Function.update_self]
      constructor
      · have hle := (h row).1
        omega
      · omega
    · simpa [loweredInternalYoungWeight, hj] using h j
  · intro hwall hlower
    have hlowerwall := (hlower row).2
    simp [loweredInternalYoungWeight, hwall] at hlowerwall
    omega

theorem negativeStabilizerNode_eq_negativeAmbient_of_upperWall
    {r n : ℕ} (lam : Fin (r + 2) → ℕ) (mu : Fin (r + 1) → ℕ)
    (row : Fin (r + 1)) (hwall : lam row.castSucc = mu row) :
    gtStabilizerArrowheadNode
        (wallShift (n + 1) (r + 1))
        (stabilizerShift (n + 1) mu) (.inr (row, false)) =
      signedNode (ambientShift (n + 1) lam)
        (row.castSucc, false) := by
  simp [gtStabilizerArrowheadNode_neg, signedNode,
    stabilizerShift, ambientShift, hwall]
  ring

theorem positiveStabilizerNode_eq_positiveAmbient_of_lowerWall
    {r n : ℕ} (lam : Fin (r + 2) → ℕ) (mu : Fin (r + 1) → ℕ)
    (row : Fin (r + 1)) (hwall : lam row.succ = mu row) :
    gtStabilizerArrowheadNode
        (wallShift (n + 1) (r + 1))
        (stabilizerShift (n + 1) mu) (.inr (row, true)) =
      signedNode (ambientShift (n + 1) lam) (row.succ, true) := by
  simp [gtStabilizerArrowheadNode_pos, signedNode,
    stabilizerShift, ambientShift, hwall]
  ring

theorem not_interlaces_raiseAmbient_of_lowerWall
    {r : ℕ} (lam : Fin (r + 2) → ℕ) (mu : Fin (r + 1) → ℕ)
    (row : Fin (r + 1)) (hwall : lam row.succ = mu row) :
    ¬ Interlaces (raiseWeight lam row.succ) mu := by
  intro h
  have hbad := (h row).2
  simp [raiseWeight, hwall] at hbad

theorem not_interlaces_lowerAmbient_of_upperWall
    {r : ℕ} (lam : Fin (r + 2) → ℕ) (mu : Fin (r + 1) → ℕ)
    (row : Fin (r + 1)) (hwall : lam row.castSucc = mu row)
    (hpositive : 0 < lam row.castSucc) :
    ¬ Interlaces (loweredInternalYoungWeight lam row.castSucc) mu := by
  intro h
  have hbad := (h row).1
  simp [loweredInternalYoungWeight, hwall] at hbad
  omega

theorem gtAxisCompressedCharacteristicMinor_eval_negativeStabilizerNode
    {r n : ℕ} (lam : Fin (r + 2) → ℕ) (mu : Fin (r + 1) → ℕ)
    (h : Interlaces lam mu)
    (hgram : PositiveGelfandTsetlinFischerGram (n := n) lam mu h)
    (hfinite : FiniteInterlacing (n + 1) lam mu)
    (row : Fin (r + 1)) (hbad : ¬ Interlaces lam (raiseWeight mu row))
    (p q : HarmonicYoungSpace (n := n) mu) :
    (gtAxisCompressedCharacteristicMinor lam mu h hgram p q).eval
        (gtStabilizerArrowheadNode
          (wallShift (n + 1) (r + 1))
          (stabilizerShift (n + 1) mu) (.inr (row, false))) =
      (gtChannelCharacteristicPolynomial (n + 1) lam).derivative.eval
          (signedNode (ambientShift (n + 1) lam)
            (row.castSucc, false)) *
        gtAxisCompressedSignedProjectorCoefficient lam mu h hgram p q
          (row.castSucc, false) := by
  rw [negativeStabilizerNode_eq_negativeAmbient_of_upperWall lam mu row
    ((not_interlaces_raiseWeight_iff_upperWall lam mu h row).mp hbad)]
  exact gtAxisCompressedCharacteristicMinor_eval_signedNode
    lam mu h hgram hfinite p q (row.castSucc, false)

theorem lowerWall_of_invalid_lower_stabilizer
    {r : ℕ} (lam : Fin (r + 2) → ℕ) (mu : Fin (r + 1) → ℕ)
    (h : Interlaces lam mu) (row : Fin (r + 1))
    (hbad : mu row = 0 ∨
      ¬ Interlaces lam (loweredInternalYoungWeight mu row)) :
    lam row.succ = mu row := by
  rcases hbad with hzero | hnot
  · have hle := (h row).2
    omega
  · by_cases hzero : mu row = 0
    · have hle := (h row).2
      omega
    · exact
        (not_interlaces_loweredInternalYoungWeight_iff_lowerWall
          lam mu h row (Nat.pos_of_ne_zero hzero)).mp hnot

theorem gtAxisCompressedCharacteristicMinor_eval_positiveStabilizerNode
    {r n : ℕ} (lam : Fin (r + 2) → ℕ) (mu : Fin (r + 1) → ℕ)
    (h : Interlaces lam mu)
    (hgram : PositiveGelfandTsetlinFischerGram (n := n) lam mu h)
    (hfinite : FiniteInterlacing (n + 1) lam mu)
    (row : Fin (r + 1))
    (hbad : mu row = 0 ∨
      ¬ Interlaces lam (loweredInternalYoungWeight mu row))
    (p q : HarmonicYoungSpace (n := n) mu) :
    (gtAxisCompressedCharacteristicMinor lam mu h hgram p q).eval
        (gtStabilizerArrowheadNode
          (wallShift (n + 1) (r + 1))
          (stabilizerShift (n + 1) mu) (.inr (row, true))) =
      (gtChannelCharacteristicPolynomial (n + 1) lam).derivative.eval
          (signedNode (ambientShift (n + 1) lam) (row.succ, true)) *
        gtAxisCompressedSignedProjectorCoefficient lam mu h hgram p q
          (row.succ, true) := by
  rw [positiveStabilizerNode_eq_positiveAmbient_of_lowerWall lam mu row
    (lowerWall_of_invalid_lower_stabilizer lam mu h row hbad)]
  exact gtAxisCompressedCharacteristicMinor_eval_signedNode
    lam mu h hgram hfinite p q (row.succ, true)

theorem gtAxisCompressedCharacteristicMinor_eval_negativeStabilizerNode_eq_zero
    {r n : ℕ} (lam : Fin (r + 2) → ℕ) (mu : Fin (r + 1) → ℕ)
    (h : Interlaces lam mu)
    (hgram : PositiveGelfandTsetlinFischerGram (n := n) lam mu h)
    (hfinite : FiniteInterlacing (n + 1) lam mu)
    (row : Fin (r + 1)) (hbad : ¬ Interlaces lam (raiseWeight mu row))
    (p q : HarmonicYoungSpace (n := n) mu)
    (hzero : gtAxisCompressedSignedProjectorCoefficient
      lam mu h hgram p q (row.castSucc, false) = 0) :
    (gtAxisCompressedCharacteristicMinor lam mu h hgram p q).eval
        (gtStabilizerArrowheadNode
          (wallShift (n + 1) (r + 1))
          (stabilizerShift (n + 1) mu) (.inr (row, false))) = 0 := by
  rw [gtAxisCompressedCharacteristicMinor_eval_negativeStabilizerNode
    lam mu h hgram hfinite row hbad p q, hzero, mul_zero]

theorem gtAxisCompressedCharacteristicMinor_eval_positiveStabilizerNode_eq_zero
    {r n : ℕ} (lam : Fin (r + 2) → ℕ) (mu : Fin (r + 1) → ℕ)
    (h : Interlaces lam mu)
    (hgram : PositiveGelfandTsetlinFischerGram (n := n) lam mu h)
    (hfinite : FiniteInterlacing (n + 1) lam mu)
    (row : Fin (r + 1))
    (hbad : mu row = 0 ∨
      ¬ Interlaces lam (loweredInternalYoungWeight mu row))
    (p q : HarmonicYoungSpace (n := n) mu)
    (hzero : gtAxisCompressedSignedProjectorCoefficient
      lam mu h hgram p q (row.succ, true) = 0) :
    (gtAxisCompressedCharacteristicMinor lam mu h hgram p q).eval
        (gtStabilizerArrowheadNode
          (wallShift (n + 1) (r + 1))
          (stabilizerShift (n + 1) mu) (.inr (row, true))) = 0 := by
  rw [gtAxisCompressedCharacteristicMinor_eval_positiveStabilizerNode
    lam mu h hgram hfinite row hbad p q, hzero, mul_zero]

end AllRankGTInvalidRowCharacteristicMinorVanishing

end

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000

open scoped BigOperators InnerProductSpace

namespace AllRankTensorClebschSpectralProjection

open MetricCodes.Spherical.HigherHarmonicYoung.AllRankOrthogonalBranchCompleteness
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankCartanCharacteristicInterpolation

theorem orthogonalChannelSelector_apply_eq_comp_adjoint_of_mem_span
    {ι V : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V]
    {E : ι → Type*}
    [∀ i, NormedAddCommGroup (E i)]
    [∀ i, InnerProductSpace ℝ (E i)]
    [∀ i, FiniteDimensional ℝ (E i)]
    (A : (i : ι) → E i →ₗᵢ[ℝ] V)
    (horth : ∀ i j : ι, i ≠ j →
      ∀ p : E i, ∀ q : E j, ⟪A i p, A j q⟫_ℝ = 0)
    (P : Module.End ℝ V) (selected : ι)
    (hselector : ∀ (j : ι) (p : E j),
      P (A j p) = if selected = j then A j p else 0)
    (x : V)
    (hx : x ∈ (⨆ j : ι, LinearMap.range (A j).toLinearMap)) :
    P x =
      ((A selected).toLinearMap.comp
        (A selected).toLinearMap.adjoint) x := by
  have hadjoint_zero (i j : ι) (hij : i ≠ j) (p : E j) :
      (A i).toLinearMap.adjoint (A j p) = 0 := by
    apply ext_inner_left ℝ
    intro q
    rw [LinearMap.adjoint_inner_right, inner_zero_right]
    exact horth i j hij q p
  have hadjoint_self (i : ι) (p : E i) :
      (A i).toLinearMap.adjoint (A i p) = p :=
    LinearMap.congr_fun (A i).adjoint_comp_self' p
  let Q : Module.End ℝ V :=
    (A selected).toLinearMap.comp (A selected).toLinearMap.adjoint
  have hle : (⨆ j : ι, LinearMap.range (A j).toLinearMap) ≤
      LinearMap.ker (P - Q) := by
    apply iSup_le
    intro j
    rintro _ ⟨p, rfl⟩
    change (P - Q) (A j p) = 0
    simp only [LinearMap.sub_apply, Q, LinearMap.comp_apply]
    rw [hselector j p]
    by_cases h : selected = j
    · subst j
      simp [hadjoint_self]
    · simp [h, hadjoint_zero selected j h p]
  have hzero := hle hx
  change (P - Q) x = 0 at hzero
  exact sub_eq_zero.mp hzero

theorem cartanCharacteristicProjector_eq_channel_comp_adjoint_of_complete
    {ι V : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V]
    {E : ι → Type*}
    [∀ i, NormedAddCommGroup (E i)]
    [∀ i, InnerProductSpace ℝ (E i)]
    [∀ i, FiniteDimensional ℝ (E i)]
    (nodes : ι → ℝ) (hnode : Function.Injective nodes)
    (T : Module.End ℝ V)
    (A : (i : ι) → E i →ₗᵢ[ℝ] V)
    (horth : ∀ i j : ι, i ≠ j →
      ∀ p : E i, ∀ q : E j, ⟪A i p, A j q⟫_ℝ = 0)
    (hcomplete : (⨆ i : ι, LinearMap.range (A i).toLinearMap) = ⊤)
    (heigen : ∀ (i : ι) (p : E i), T (A i p) = nodes i • A i p)
    (selected : ι) :
    cartanCharacteristicInterpolationProjector nodes T selected =
      (A selected).toLinearMap.comp (A selected).toLinearMap.adjoint := by
  have hadjoint_zero (i j : ι) (hij : i ≠ j) (p : E j) :
      (A i).toLinearMap.adjoint (A j p) = 0 := by
    apply ext_inner_left ℝ
    intro q
    rw [LinearMap.adjoint_inner_right, inner_zero_right]
    exact horth i j hij q p
  have hadjoint_self (i : ι) (p : E i) :
      (A i).toLinearMap.adjoint (A i p) = p := by
    exact LinearMap.congr_fun (A i).adjoint_comp_self' p
  let P : Module.End ℝ V :=
    cartanCharacteristicInterpolationProjector nodes T selected
  let Q : Module.End ℝ V :=
    (A selected).toLinearMap.comp (A selected).toLinearMap.adjoint
  have hle : (⨆ j : ι, LinearMap.range (A j).toLinearMap) ≤
      LinearMap.ker (P - Q) := by
    apply iSup_le
    intro j
    rintro _ ⟨p, rfl⟩
    change (P - Q) (A j p) = 0
    simp only [LinearMap.sub_apply, P, Q, LinearMap.comp_apply]
    rw [cartanCharacteristicInterpolationProjector_apply_of_eigenvector
      nodes T hnode selected j (A j p) (heigen j p)]
    by_cases h : selected = j
    · subst j
      simp [hadjoint_self]
    · simp [h, hadjoint_zero selected j h p]
  rw [hcomplete] at hle
  apply LinearMap.ext
  intro x
  have hx := hle (show x ∈ (⊤ : Submodule ℝ V) from trivial)
  change (P - Q) x = 0 at hx
  exact sub_eq_zero.mp hx

end AllRankTensorClebschSpectralProjection

end

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 500000

open scoped BigOperators InnerProductSpace TensorProduct

namespace AllRankGTAbsentSignedProjectorOnRetainedSpan

open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankCartanCharacteristicInterpolation
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankTensorClebschSpectralProjection
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTRelativeCasimirProjector
open MetricCodes.Spherical.HigherHarmonicYoung.MixedSignature
open MetricCodes.Spherical.HigherChannel

theorem cartanCharacteristicProjector_apply_eq_zero_of_absent_eigenchannel_span
    {κ ι V : Type*} [Fintype κ] [DecidableEq κ] [Fintype ι]
    [AddCommGroup V] [Module ℝ V]
    {E : ι → Type*} [∀ i, AddCommGroup (E i)] [∀ i, Module ℝ (E i)]
    (nodes : κ → ℝ) (hnode : Function.Injective nodes)
    (T : Module.End ℝ V) (selected : κ)
    (channelIndex : ι → κ)
    (A : (i : ι) → E i →ₗ[ℝ] V)
    (heigen : ∀ (i : ι) (p : E i),
      T (A i p) = nodes (channelIndex i) • A i p)
    (habsent : ∀ i : ι, selected ≠ channelIndex i)
    (x : V) (hx : x ∈ (⨆ i : ι, LinearMap.range (A i))) :
    cartanCharacteristicInterpolationProjector nodes T selected x = 0 := by
  let P := cartanCharacteristicInterpolationProjector nodes T selected
  have hle : (⨆ i : ι, LinearMap.range (A i)) ≤ LinearMap.ker P := by
    apply iSup_le
    intro i
    rintro _ ⟨p, rfl⟩
    change P (A i p) = 0
    dsimp [P]
    rw [cartanCharacteristicInterpolationProjector_apply_of_eigenvector
      nodes T hnode selected (channelIndex i) (A i p) (heigen i p),
      if_neg (habsent i)]
  exact hle hx

theorem cartanCharacteristicProjector_apply_eq_zero_of_matching_adjoint_zero
    {κ ι V : Type*} [Fintype κ] [DecidableEq κ]
    [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V]
    {E : ι → Type*}
    [∀ i, NormedAddCommGroup (E i)]
    [∀ i, InnerProductSpace ℝ (E i)]
    [∀ i, FiniteDimensional ℝ (E i)]
    (nodes : κ → ℝ) (hnode : Function.Injective nodes)
    (T : Module.End ℝ V) (selected : κ)
    (channelIndex : ι → κ) (hindex : Function.Injective channelIndex)
    (A : (i : ι) → E i →ₗᵢ[ℝ] V)
    (horth : ∀ i j : ι, i ≠ j →
      ∀ p : E i, ∀ q : E j, ⟪A i p, A j q⟫_ℝ = 0)
    (heigen : ∀ (i : ι) (p : E i),
      T (A i p) = nodes (channelIndex i) • A i p)
    (x : V)
    (hx : x ∈ (⨆ i : ι, LinearMap.range (A i).toLinearMap))
    (hzero : ∀ i : ι, channelIndex i = selected →
      (A i).toLinearMap.adjoint x = 0) :
    cartanCharacteristicInterpolationProjector nodes T selected x = 0 := by
  classical
  by_cases hmatch : ∃ i : ι, channelIndex i = selected
  · obtain ⟨i, hi⟩ := hmatch
    have hselector (j : ι) (p : E j) :
        cartanCharacteristicInterpolationProjector nodes T selected (A j p) =
          if i = j then A j p else 0 := by
      rw [cartanCharacteristicInterpolationProjector_apply_of_eigenvector
        nodes T hnode selected (channelIndex j) (A j p) (heigen j p)]
      by_cases hij : i = j
      · subst j
        simp [hi]
      · have hne : selected ≠ channelIndex j := by
          intro heq
          exact hij (hindex (hi.trans heq))
        simp [hij, hne]
    rw [orthogonalChannelSelector_apply_eq_comp_adjoint_of_mem_span
      A horth (cartanCharacteristicInterpolationProjector nodes T selected)
      i hselector x hx, LinearMap.comp_apply, hzero i hi, map_zero]
  · apply cartanCharacteristicProjector_apply_eq_zero_of_absent_eigenchannel_span
      nodes hnode T selected channelIndex (fun i => (A i).toLinearMap)
      heigen _ x hx
    intro i h
    exact hmatch ⟨i, h.symm⟩

theorem gtCharacteristicProjector_apply_eq_zero_of_matching_adjoint_zero
    {r n : ℕ} (target : Fin (r + 1) → ℕ)
    (mu : Fin r → ℕ) (hfinite : FiniteInterlacing n target mu)
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {E : ι → Type*}
    [∀ i, NormedAddCommGroup (E i)]
    [∀ i, InnerProductSpace ℝ (E i)]
    [∀ i, FiniteDimensional ℝ (E i)]
    (channelIndex : ι → Fin (r + 1) × Bool)
    (hindex : Function.Injective channelIndex)
    (A : (i : ι) → E i →ₗᵢ[ℝ]
      (SpherePacking.Euclidean n ⊗[ℝ]
        HarmonicYoungSpace (n := n) target))
    (horth : ∀ i j : ι, i ≠ j →
      ∀ p : E i, ∀ q : E j, ⟪A i p, A j q⟫_ℝ = 0)
    (heigen : ∀ (i : ι) (p : E i),
      gtRelativeCasimir target (A i p) =
        signedNode (ambientShift n target) (channelIndex i) • A i p)
    (selected : Fin (r + 1) × Bool)
    (x : SpherePacking.Euclidean n ⊗[ℝ]
      HarmonicYoungSpace (n := n) target)
    (hx : x ∈ (⨆ i : ι, LinearMap.range (A i).toLinearMap))
    (hzero : ∀ i : ι, channelIndex i = selected →
      (A i).toLinearMap.adjoint x = 0) :
    gtCharacteristicProjector target selected x = 0 := by
  change cartanCharacteristicInterpolationProjector
    (signedNode (ambientShift n target))
      (gtRelativeCasimir target) selected x = 0
  apply cartanCharacteristicProjector_apply_eq_zero_of_matching_adjoint_zero
    (signedNode (ambientShift n target))
    (signedNode_injective hfinite.ambientShift_pos
      hfinite.ambientShift_strictAnti.injective)
    (gtRelativeCasimir target) selected channelIndex hindex A horth heigen
    x hx hzero

end AllRankGTAbsentSignedProjectorOnRetainedSpan

end

noncomputable section

set_option autoImplicit false

namespace AllRankGTInvalidFullBranchExclusion

open MetricCodes.Spherical.HigherChannel
open MetricCodes.Spherical.HigherHarmonicYoung.BranchingDimension
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTInvalidRowCharacteristicMinorVanishing
open MetricCodes.Spherical.HigherRepresentationGraph
open MetricCodes.Spherical.HigherYoungAllRankCanonicalGelfandTsetlinCompleteness
open MetricCodes.Spherical.HigherYoungPenultimateRowProjectedLower
open MetricCodes.Spherical.ThreeRowYoungBranching

theorem interlaces_of_fullBranchSignature_eq_appendZeroWeight
    {r : ℕ} (lam : Fin (r + 2) → ℕ)
    (mu : Fin (r + 1) → ℕ)
    (nu : FullBranchWeight lam)
    (hsignature : fullBranchSignature nu = appendZeroWeight mu) :
    Interlaces lam mu := by
  intro i
  have hi :=
    fullBranchSignature_interlaces_appendZeroWeight lam nu i.castSucc
  rw [hsignature] at hi
  simpa [← Fin.castSucc_succ] using hi

theorem fullBranchSignature_ne_appendZeroWeight_of_not_interlaces
    {r : ℕ} (lam : Fin (r + 2) → ℕ)
    (mu : Fin (r + 1) → ℕ)
    (hbad : ¬ Interlaces lam mu)
    (nu : FullBranchWeight lam) :
    fullBranchSignature nu ≠ appendZeroWeight mu := by
  intro heq
  exact hbad
    (interlaces_of_fullBranchSignature_eq_appendZeroWeight lam mu nu heq)

end AllRankGTInvalidFullBranchExclusion

end

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 600000

open scoped BigOperators InnerProductSpace

namespace AllRankGTIllegalStabilizerIntertwiner

open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherHarmonicYoung.BranchingDimension
open MetricCodes.Spherical.HigherHarmonicYoung.CrossGram
open MetricCodes.Spherical.HigherHarmonicYoung.MixedSignature
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTInvalidFullBranchExclusion
open MetricCodes.Spherical.HigherYoungAllRankCanonicalGelfandTsetlinCompleteness
open MetricCodes.Spherical.HigherYoungAllRankDistinctSignatureStabilizerIntertwiner
open MetricCodes.Spherical.HigherRepresentationGraph
open MetricCodes.Spherical.ThreeRowYoungBranching

private theorem appendZeroWeight_antitone_metriccodes2_2d029a10 {r : ℕ}
    (mu : Fin (r + 1) → ℕ) (hmu : Antitone mu) :
    Antitone (appendZeroWeight mu) := by
  intro i j hij
  induction i using Fin.lastCases with
  | last =>
      have hj : j = Fin.last (r + 1) := by
        apply Fin.ext
        have hbound := j.isLt
        change r + 1 ≤ j.val at hij
        change j.val = r + 1
        omega
      subst j
      exact le_rfl
  | cast i =>
      induction j using Fin.lastCases with
      | last => simp
      | cast j =>
          have hle : i ≤ j := by simpa using hij
          simpa using hmu hle

theorem illegalYoungStabilizerIntertwiner_eq_zero
    {r n : ℕ} (S : Fin (r + 2) → ℕ)
    (mu : Fin (r + 1) → ℕ)
    (hn : 2 * (r + 2) + 2 ≤ n)
    (hdomS : Antitone S) (hdomMu : Antitone mu)
    (hbad : ¬ Interlaces S mu)
    (A : HarmonicYoungSpace (n := n) (appendZeroWeight mu) →ₗ[ℝ]
      HarmonicYoungSpace (n := n + 1) S)
    (hA : ∀ a b : Fin n,
      A.comp (youngAmbientRotation (appendZeroWeight mu) a b) =
        (youngAmbientRotation S a.castSucc b.castSucc).comp A) :
    A = 0 := by
  have hnbranch : 2 * (r + 1) + 5 ≤ n + 1 := by omega
  have hdomPadded := appendZeroWeight_antitone_metriccodes2_2d029a10 mu hdomMu
  have hcross (nu : FullBranchWeight S) :
      (canonicalFullBranchFibre S hnbranch nu).toLinearMap.adjoint.comp A =
        0 := by
    have hne : appendZeroWeight mu ≠ fullBranchSignature nu := by
      intro heq
      exact fullBranchSignature_ne_appendZeroWeight_of_not_interlaces
        S mu hbad nu heq.symm
    apply youngRotationIntertwiner_eq_zero_of_signature_ne
      (by omega : 2 * ((r + 1) + 1) + 2 ≤ n)
      (appendZeroWeight mu) (fullBranchSignature nu)
      hdomPadded hne
    intro a b
    exact crossGram_intertwines_of_skew
      (canonicalFullBranchFibre S hnbranch nu).toLinearMap A
      (youngAmbientRotation (fullBranchSignature nu) a b)
      (youngAmbientRotation (appendZeroWeight mu) a b)
      (youngAmbientRotation S a.castSucc b.castSucc)
      (youngAmbientRotation_adjoint (fullBranchSignature nu) a b)
      (youngAmbientRotation_adjoint S a.castSucc b.castSucc)
      (canonicalFullBranchFibre_rotation_intertwine S hnbranch nu a b)
      (hA a b)
  apply LinearMap.ext
  intro p
  have hsum := canonicalFullBranch_sum_projection
    S hnbranch hdomS (A p)
  have hprojection (nu : FullBranchWeight S) :
      (LinearMap.range
        (canonicalFullBranchFibre S hnbranch nu).toLinearMap).starProjection
          (A p) = 0 := by
    apply (Submodule.starProjection_apply_eq_zero_iff _).mpr
    apply ((LinearMap.range
      (canonicalFullBranchFibre S hnbranch nu).toLinearMap).mem_orthogonal'
        (A p)).mpr
    rintro _ ⟨q, rfl⟩
    have hzero := LinearMap.congr_fun (hcross nu) p
    simp only [LinearMap.comp_apply, LinearMap.zero_apply] at hzero
    rw [real_inner_comm,
      ← LinearMap.adjoint_inner_right
        (canonicalFullBranchFibre S hnbranch nu).toLinearMap q (A p),
      hzero, inner_zero_right]
  simp only [hprojection, Finset.sum_const_zero] at hsum
  simpa using hsum.symm

end AllRankGTIllegalStabilizerIntertwiner

end

end HigherHarmonicYoung

noncomputable section

set_option autoImplicit false

open scoped BigOperators InnerProductSpace TensorProduct

namespace HigherYoungAllRankGTAxisTensorRotationIntertwining

open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGelfandTsetlinCanonicalFibre
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTCompressedResolvent
open MetricCodes.Spherical.HigherHarmonicYoung.ClebschRotation
open MetricCodes.Spherical.HigherHarmonicYoung.MixedSignature
open MetricCodes.Spherical.HigherRepresentationGraph
open MetricCodes.Spherical.HigherYoungAllRankZeroRowRotationEquivariance
open MetricCodes.Spherical.ThreeRowYoungBranching

theorem euclideanAmbientRotation_castSucc_last
    {n : ℕ} (a b : Fin n) :
    euclideanAmbientRotation a.castSucc b.castSucc
      (EuclideanSpace.basisFun (Fin (n + 1)) ℝ (Fin.last n)) = 0 := by
  simp [euclideanAmbientRotation_apply, EuclideanSpace.basisFun_apply,
    Fin.castSucc_ne_last, ne_eq]

theorem canonicalGelfandTsetlinAxisTensor_rotation_intertwine
    {r n : ℕ} (lam : Fin (r + 2) → ℕ)
    (mu : Fin (r + 1) → ℕ) (h : Interlaces lam mu)
    (hgram : PositiveGelfandTsetlinFischerGram (n := n) lam mu h)
    (a b : Fin n) :
    (canonicalGelfandTsetlinAxisTensor lam mu h hgram).comp
        (youngAmbientRotation mu a b) =
      (tensorAmbientRotation lam a.castSucc b.castSucc).comp
        (canonicalGelfandTsetlinAxisTensor lam mu h hgram) := by
  apply LinearMap.ext
  intro p
  simp only [LinearMap.comp_apply,
    canonicalGelfandTsetlinAxisTensor_apply,
    tensorAmbientRotation_tmul,
    euclideanAmbientRotation_castSucc_last,
    TensorProduct.zero_tmul, zero_add]
  congr 1
  exact LinearMap.congr_fun
    (canonicalGelfandTsetlinFibre_rotation_intertwine
      lam mu h hgram a b) p

end HigherYoungAllRankGTAxisTensorRotationIntertwining

end

namespace HigherHarmonicYoung

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 4000000

open scoped BigOperators InnerProductSpace TensorProduct

namespace AllRankGTNoninterlacingTensorChannelAxisOrthogonality

open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGelfandTsetlinCanonicalFibre
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTCompressedResolvent
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRankBranching
open MetricCodes.Spherical.HigherHarmonicYoung.ClebschRotation
open MetricCodes.Spherical.HigherHarmonicYoung.CrossGram
open MetricCodes.Spherical.HigherHarmonicYoung.MixedSignature
open MetricCodes.Spherical.HigherRepresentationGraph
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTIllegalStabilizerIntertwiner
open MetricCodes.Spherical.HigherYoungAllRankGTAxisTensorRotationIntertwining
open MetricCodes.Spherical.HigherYoungAllRankOrthogonalTensorPieriActualChannels
open MetricCodes.Spherical.HigherYoungAllRankOrthogonalTensorPieriSourceSignatureInjectivity
open MetricCodes.Spherical.ThreeRowYoungBranching

theorem paddedPieriSource_antitone
    {r : ℕ} (lam : Fin (r + 1) → ℕ)
    (i : PaddedPieriChannel lam) : Antitone (paddedPieriSource lam i) := by
  cases i with
  | inl row => exact row.property
  | inr row => exact row.property.2

end AllRankGTNoninterlacingTensorChannelAxisOrthogonality

end

noncomputable section

set_option autoImplicit false

open scoped BigOperators InnerProductSpace TensorProduct

namespace AllRankGTInvalidNonterminalProjectorVanishing

open MetricCodes.Spherical.HigherChannel
open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTAbsentSignedProjectorOnRetainedSpan
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTCompressedResolvent
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGelfandTsetlinCanonicalFibre
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTAxisCompressedCharacteristicMinor
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTInvalidRowCharacteristicMinorVanishing
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTNoninterlacingTensorChannelAxisOrthogonality
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTRelativeCasimirProjector
open MetricCodes.Spherical.HigherHarmonicYoung.MixedSignature
open MetricCodes.Spherical.HigherRepresentationGraph
open MetricCodes.Spherical.HigherYoungAllRankOrthogonalTensorPieriActualChannels
open MetricCodes.Spherical.HigherYoungAllRankOrthogonalTensorPieriSourceSignatureInjectivity
open MetricCodes.Spherical.HigherYoungPenultimateRowProjectedLower

def paddedPieriSignedChannel {r : ℕ} (lam : Fin (r + 1) → ℕ) :
    PaddedPieriChannel lam → Fin (r + 1) × Bool
  | Sum.inl row => (row.val, true)
  | Sum.inr row => (row.val, false)

@[simp] theorem paddedPieriSignedChannel_inl {r : ℕ}
    (lam : Fin (r + 1) → ℕ) (row : PaddedPieriRaiseRow lam) :
    paddedPieriSignedChannel lam (Sum.inl row) = (row.val, true) := rfl

@[simp] theorem paddedPieriSignedChannel_inr {r : ℕ}
    (lam : Fin (r + 1) → ℕ) (row : PaddedPieriLowerRow lam) :
    paddedPieriSignedChannel lam (Sum.inr row) = (row.val, false) := rfl

theorem paddedPieriSignedChannel_injective {r : ℕ}
    (lam : Fin (r + 1) → ℕ) :
    Function.Injective (paddedPieriSignedChannel lam) := by
  intro i j hij
  cases i with
  | inl a =>
      cases j with
      | inl b =>
          exact congrArg Sum.inl
            (Subtype.ext (congrArg Prod.fst hij))
      | inr b =>
          have hsign := congrArg Prod.snd hij
          simp at hsign
  | inr a =>
      cases j with
      | inl b =>
          have hsign := congrArg Prod.snd hij
          simp at hsign
      | inr b =>
          exact congrArg Sum.inr
            (Subtype.ext (congrArg Prod.fst hij))

theorem paddedOrthogonalTensorPieriChannel_relativeCasimir
    {r n : ℕ} (hn : 2 * r + 4 ≤ n)
    (target : Fin (r + 1) → ℕ) (hdom : Antitone target)
    (i : PaddedPieriChannel target)
    (p : HarmonicYoungSpace (n := n) (paddedPieriSource target i)) :
    gtRelativeCasimir target
        (paddedOrthogonalTensorPieriChannel hn target hdom i p) =
      signedNode (HigherChannel.ambientShift n target)
        (paddedPieriSignedChannel target i) •
        paddedOrthogonalTensorPieriChannel hn target hdom i p := by
  cases i with
  | inl row =>
      exact gtRelativeCasimir_raise_channel target row.val
        (paddedOrthogonalTensorPieriChannel hn target hdom
          (Sum.inl row)).toLinearMap
        (paddedOrthogonalTensorPieriChannel_rotation_intertwine
          hn target hdom (Sum.inl row)) p
  | inr row =>
      have hsource : target =
          raiseWeight (paddedPieriSource target (Sum.inr row)) row.val :=
        (raiseWeight_loweredInternalYoungWeight
          target row.val row.property.1).symm
      exact gtRelativeCasimir_lower_channel target
        (paddedPieriSource target (Sum.inr row)) row.val hsource
        (paddedOrthogonalTensorPieriChannel hn target hdom
          (Sum.inr row)).toLinearMap
        (paddedOrthogonalTensorPieriChannel_rotation_intertwine
          hn target hdom (Sum.inr row)) p

end AllRankGTInvalidNonterminalProjectorVanishing

namespace AllRankGTRelativeCasimirCompressedResolvent

open MetricCodes.Spherical.HigherChannel
open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherHarmonicYoung.ClebschRotation
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTCompressedResolvent
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTRelativeCasimirProjector

theorem gtTensorCasimir_adjoint
    {r n : ℕ} (lam : Fin (r + 1) → ℕ) :
    (gtTensorCasimir (n := n) lam).adjoint =
      gtTensorCasimir (n := n) lam := by
  unfold gtTensorCasimir
  simp [tensorAmbientRotation_adjoint, LinearMap.neg_comp,
    LinearMap.comp_neg]

theorem gtRelativeCasimir_adjoint
    {r n : ℕ} (lam : Fin (r + 1) → ℕ) :
    (gtRelativeCasimir (n := n) lam).adjoint =
      gtRelativeCasimir (n := n) lam := by
  unfold gtRelativeCasimir
  simp [gtTensorCasimir_adjoint]

theorem gtRelativeCasimir_isSymmetric
    {r n : ℕ} (lam : Fin (r + 1) → ℕ) :
    (gtRelativeCasimir (n := n) lam).IsSymmetric := by
  rw [LinearMap.isSymmetric_iff_isSelfAdjoint,
    LinearMap.isSelfAdjoint_iff']
  exact gtRelativeCasimir_adjoint (n := n) lam

theorem gtRelativeCasimir_eigen_inner_eq_zero
    {r n : ℕ} (lam : Fin (r + 1) → ℕ)
    (u v : SpherePacking.Euclidean n ⊗[ℝ]
      HarmonicYoungSpace (n := n) lam)
    (s t : ℝ)
    (hu : gtRelativeCasimir lam u = s • u)
    (hv : gtRelativeCasimir lam v = t • v)
    (hne : s ≠ t) :
    ⟪u, v⟫_ℝ = 0 := by
  have hsym := gtRelativeCasimir_isSymmetric lam u v
  rw [hu, hv] at hsym
  rw [real_inner_smul_left u v s,
    real_inner_smul_right u v t] at hsym
  have hmul : (s - t) * ⟪u, v⟫_ℝ = 0 := by
    nlinarith
  exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hne)

end AllRankGTRelativeCasimirCompressedResolvent

namespace AllRankGTTransportedPieriOrthogonality

open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherHarmonicYoung.MixedSignature
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankZeroRowTensorCasimirConjugacy
open MetricCodes.Spherical.HigherYoungAllRankOrthogonalTensorPieriActualChannels
open MetricCodes.Spherical.HigherYoungAllRankOrthogonalTensorPieriSourceSignatureInjectivity
open MetricCodes.Spherical.ThreeRowYoungBranching

def physicalPaddedPieriChannel {r n : ℕ}
    (hn : 2 * (r + 1) + 4 ≤ n)
    (lam : Fin (r + 1) → ℕ)
    (hdom : Antitone (appendZeroWeight lam))
    (i : PaddedPieriChannel (appendZeroWeight lam)) :
    HarmonicYoungSpace (n := n)
        (paddedPieriSource (appendZeroWeight lam) i) →ₗᵢ[ℝ]
      (SpherePacking.Euclidean n ⊗[ℝ]
        HarmonicYoungSpace (n := n) lam) :=
  (zeroRowTensorIsometryEquiv (n := n) lam).symm.toLinearIsometry.comp
    (paddedOrthogonalTensorPieriChannel hn (appendZeroWeight lam) hdom i)

theorem physicalPaddedPieriChannel_inner_eq_zero {r n : ℕ}
    (hn : 2 * (r + 1) + 4 ≤ n)
    (lam : Fin (r + 1) → ℕ)
    (hdom : Antitone (appendZeroWeight lam))
    (i j : PaddedPieriChannel (appendZeroWeight lam)) (hij : i ≠ j)
    (p : HarmonicYoungSpace (n := n)
      (paddedPieriSource (appendZeroWeight lam) i))
    (q : HarmonicYoungSpace (n := n)
      (paddedPieriSource (appendZeroWeight lam) j)) :
    ⟪physicalPaddedPieriChannel hn lam hdom i p,
      physicalPaddedPieriChannel hn lam hdom j q⟫_ℝ = 0 := by
  change
    ⟪(zeroRowTensorIsometryEquiv (n := n) lam).symm
        (paddedOrthogonalTensorPieriChannel hn
          (appendZeroWeight lam) hdom i p),
      (zeroRowTensorIsometryEquiv (n := n) lam).symm
        (paddedOrthogonalTensorPieriChannel hn
          (appendZeroWeight lam) hdom j q)⟫_ℝ = 0
  rw [(zeroRowTensorIsometryEquiv (n := n) lam).symm.inner_map_map]
  have hne :
      paddedPieriSource (appendZeroWeight lam) i ≠
        paddedPieriSource (appendZeroWeight lam) j := by
    intro heq
    exact hij (paddedPieriSource_injective (appendZeroWeight lam) heq)
  have hzero := allRankYoungChannel_crossGram_eq_zero_of_oneBoxNeighbors
    (by omega) (appendZeroWeight lam)
    (paddedPieriSource (appendZeroWeight lam) i)
    (paddedPieriSource (appendZeroWeight lam) j)
    hdom
    (paddedPieriSource_isOneBoxNeighbor (appendZeroWeight lam) i)
    (paddedPieriSource_isOneBoxNeighbor (appendZeroWeight lam) j)
    hne
    (paddedOrthogonalTensorPieriChannel hn
      (appendZeroWeight lam) hdom i).toLinearMap
    (paddedOrthogonalTensorPieriChannel hn
      (appendZeroWeight lam) hdom j).toLinearMap
    (paddedOrthogonalTensorPieriChannel_rotation_intertwine hn
      (appendZeroWeight lam) hdom i)
    (paddedOrthogonalTensorPieriChannel_rotation_intertwine hn
      (appendZeroWeight lam) hdom j)
  calc
    ⟪paddedOrthogonalTensorPieriChannel hn
        (appendZeroWeight lam) hdom i p,
      paddedOrthogonalTensorPieriChannel hn
        (appendZeroWeight lam) hdom j q⟫_ℝ =
        ⟪p, (paddedOrthogonalTensorPieriChannel hn
          (appendZeroWeight lam) hdom i).toLinearMap.adjoint
            (paddedOrthogonalTensorPieriChannel hn
              (appendZeroWeight lam) hdom j q)⟫_ℝ :=
      (LinearMap.adjoint_inner_right
        (paddedOrthogonalTensorPieriChannel hn
          (appendZeroWeight lam) hdom i).toLinearMap p
        (paddedOrthogonalTensorPieriChannel hn
          (appendZeroWeight lam) hdom j q)).symm
    _ = 0 := by
      have hz :
          (paddedOrthogonalTensorPieriChannel hn
            (appendZeroWeight lam) hdom i).toLinearMap.adjoint
              (paddedOrthogonalTensorPieriChannel hn
                (appendZeroWeight lam) hdom j q) = 0 := by
        simpa using LinearMap.congr_fun hzero q
      rw [hz]
      exact @inner_zero_right ℝ
        (HarmonicYoungSpace (n := n)
          (paddedPieriSource (appendZeroWeight lam) i)) _ _ _ p

theorem physicalPaddedPieriChannel_finrank {r n : ℕ}
    (hn : 2 * (r + 1) + 4 ≤ n)
    (lam : Fin (r + 1) → ℕ)
    (hdom : Antitone (appendZeroWeight lam)) :
    Module.finrank ℝ
        (SpherePacking.Euclidean n ⊗[ℝ]
          HarmonicYoungSpace (n := n) lam) =
      ∑ i : PaddedPieriChannel (appendZeroWeight lam),
        Module.finrank ℝ
          (HarmonicYoungSpace (n := n)
            (paddedPieriSource (appendZeroWeight lam) i)) := by
  calc
    Module.finrank ℝ
        (SpherePacking.Euclidean n ⊗[ℝ]
          HarmonicYoungSpace (n := n) lam) =
        Module.finrank ℝ
          (SpherePacking.Euclidean n ⊗[ℝ]
            HarmonicYoungSpace (n := n) (appendZeroWeight lam)) :=
      (zeroRowTensorIsometryEquiv (n := n) lam).toLinearEquiv.finrank_eq
    _ = n * Module.finrank ℝ
          (HarmonicYoungSpace (n := n) (appendZeroWeight lam)) := by
      rw [Module.finrank_tensorProduct]
      simp [SpherePacking.Euclidean]
    _ = _ := paddedOrthogonalTensorPieri_finrank hn
      (appendZeroWeight lam) hdom (appendZeroWeight_last lam)

end AllRankGTTransportedPieriOrthogonality

namespace AllRankGTTransverseWignerEckartHighest

open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherHarmonicYoung.ClebschRotation
open MetricCodes.Spherical.HigherHarmonicYoung.CrossGram
open MetricCodes.Spherical.HigherHarmonicYoung.MixedSignature
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankOrthogonalBranchCompleteness
open MetricCodes.Spherical.HigherYoungAllRankOrthogonalTensorPieriActualChannels
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankZeroRowTensorCasimirConjugacy
open MetricCodes.Spherical.HigherYoungAllRankDistinctSignatureStabilizerIntertwiner
open MetricCodes.Spherical.HigherYoungAllRankOrthogonalTensorPieriSourceSignatureInjectivity
open MetricCodes.Spherical.HigherYoungAllRankZeroRowRotationEquivariance
open MetricCodes.Spherical.ThreeRowYoungBranching

def appendZeroRowIsometryEquiv_of_weight_eq
    {r n : ℕ} (physicalSource : Fin (r + 1) → ℕ)
    (paddedSource : Fin (r + 2) → ℕ)
    (hweight : paddedSource = appendZeroWeight physicalSource) :
    HarmonicYoungSpace (n := n) physicalSource ≃ₗᵢ[ℝ]
      HarmonicYoungSpace (n := n) paddedSource := by
  rw [hweight]
  exact appendZeroRowIsometryEquiv physicalSource

def paddedSelectedYoungSourceIsometryEquiv
    {r n : ℕ} (target physicalSource : Fin (r + 1) → ℕ)
    (selected : PaddedPieriChannel (appendZeroWeight target))
    (hselected : paddedPieriSource (appendZeroWeight target) selected =
      appendZeroWeight physicalSource) :
    HarmonicYoungSpace (n := n) physicalSource ≃ₗᵢ[ℝ]
      HarmonicYoungSpace (n := n)
        (paddedPieriSource (appendZeroWeight target) selected) :=
  appendZeroRowIsometryEquiv_of_weight_eq
    physicalSource (paddedPieriSource (appendZeroWeight target) selected)
    hselected

end AllRankGTTransverseWignerEckartHighest

end

end HigherHarmonicYoung

noncomputable section

set_option autoImplicit false

open scoped BigOperators InnerProductSpace

namespace HigherYoungAllRankOrthogonalEigenchannelEigenspace

open MetricCodes.Spherical.HigherHarmonicYoung.AllRankCartanCharacteristicInterpolation
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankOrthogonalBranchCompleteness
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankTensorClebschSpectralProjection

theorem orthogonalEigenchannel_eigenspace_eq_range
    {ι V : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V]
    {E : ι → Type*}
    [∀ i, NormedAddCommGroup (E i)]
    [∀ i, InnerProductSpace ℝ (E i)]
    [∀ i, FiniteDimensional ℝ (E i)]
    (nodes : ι → ℝ) (hnode : Function.Injective nodes)
    (T : Module.End ℝ V)
    (A : (i : ι) → E i →ₗᵢ[ℝ] V)
    (horth : ∀ i j : ι, i ≠ j →
      ∀ p : E i, ∀ q : E j, ⟪A i p, A j q⟫_ℝ = 0)
    (hcomplete : (⨆ i : ι, LinearMap.range (A i).toLinearMap) = ⊤)
    (heigen : ∀ (i : ι) (p : E i), T (A i p) = nodes i • A i p)
    (selected : ι) :
    Module.End.eigenspace T (nodes selected) =
      LinearMap.range (A selected).toLinearMap := by
  apply le_antisymm
  · intro x hx
    have hxeigen := (Module.End.mem_eigenspace_iff).mp hx
    have hselector :
        cartanCharacteristicInterpolationProjector nodes T selected x = x := by
      simpa using
        cartanCharacteristicInterpolationProjector_apply_of_eigenvector
          nodes T hnode selected selected x hxeigen
    have hproject := LinearMap.congr_fun
      (cartanCharacteristicProjector_eq_channel_comp_adjoint_of_complete
        nodes hnode T A horth hcomplete heigen selected) x
    rw [hselector] at hproject
    exact ⟨(A selected).toLinearMap.adjoint x, hproject.symm⟩
  · rintro _ ⟨y, rfl⟩
    exact (Module.End.mem_eigenspace_iff).mpr (heigen selected y)

theorem orthogonalEigenchannel_eigenspace_eq_range_of_finrank
    {ι V : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V]
    {E : ι → Type*}
    [∀ i, NormedAddCommGroup (E i)]
    [∀ i, InnerProductSpace ℝ (E i)]
    [∀ i, FiniteDimensional ℝ (E i)]
    (nodes : ι → ℝ) (hnode : Function.Injective nodes)
    (T : Module.End ℝ V)
    (A : (i : ι) → E i →ₗᵢ[ℝ] V)
    (horth : ∀ i j : ι, i ≠ j →
      ∀ p : E i, ∀ q : E j, ⟪A i p, A j q⟫_ℝ = 0)
    (hdim : Module.finrank ℝ V =
      ∑ i : ι, Module.finrank ℝ (E i))
    (heigen : ∀ (i : ι) (p : E i), T (A i p) = nodes i • A i p)
    (selected : ι) :
    Module.End.eigenspace T (nodes selected) =
      LinearMap.range (A selected).toLinearMap :=
  orthogonalEigenchannel_eigenspace_eq_range nodes hnode T A horth
    (orthogonalBranch_iSup_range_eq_top A horth hdim) heigen selected

end HigherYoungAllRankOrthogonalEigenchannelEigenspace

end

namespace HigherHarmonicYoung

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 600000

open scoped BigOperators InnerProductSpace TensorProduct

namespace AllRankGTSelectedPhysicalChannelRange

open MetricCodes.Spherical.HigherChannel
open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankCanonicalSelectedBranchRange
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankCartanCharacteristicInterpolation
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTCartanHodgeSelector
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTRelativeCasimirCompressedResolvent
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTRelativeCasimirProjector
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTRelativeCasimirZeroRowTransport
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTInvalidNonterminalProjectorVanishing
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTTransportedPieriOrthogonality
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTTransverseWignerEckartHighest
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankPaddedLowerClebschIntertwining
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankZeroRowTensorCasimirConjugacy
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRankBranching
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRankInternalRowLowerGram
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRowMickelssonWeightHomogeneity
open MetricCodes.Spherical.HigherHarmonicYoung.BranchingDimension
open MetricCodes.Spherical.HigherHarmonicYoung.ClebschRotation
open MetricCodes.Spherical.HigherRepresentationGraph
open MetricCodes.Spherical.HigherYoungAllRankCanonicalGelfandTsetlinCompleteness
open MetricCodes.Spherical.HigherYoungAllRankGTAppendedRowLegality
open MetricCodes.Spherical.HigherYoungAllRankOrthogonalTensorPieriActualChannels
open MetricCodes.Spherical.HigherYoungAllRankOrthogonalEigenchannelEigenspace
open MetricCodes.Spherical.HigherYoungAllRankOrthogonalTensorPieriSourceSignatureInjectivity
open MetricCodes.Spherical.HigherYoungArbitraryRowLoweringProjectedAxisWitness
open MetricCodes.Spherical.HigherYoungPenultimateRowProjectedLower
open MetricCodes.Spherical.ThreeRowYoungBranching

theorem physicalPaddedPieriChannel_relativeCasimir
    {r n : ℕ} (hn : 2 * (r + 1) + 4 ≤ n)
    (low : Fin (r + 1) → ℕ)
    (hdom : Antitone (appendZeroWeight low))
    (channel : PaddedPieriChannel (appendZeroWeight low))
    (q : HarmonicYoungSpace (n := n)
      (paddedPieriSource (appendZeroWeight low) channel)) :
    gtRelativeCasimir low
        (physicalPaddedPieriChannel hn low hdom channel q) =
      signedNode (HigherChannel.ambientShift n (appendZeroWeight low))
          (paddedPieriSignedChannel (appendZeroWeight low) channel) •
        physicalPaddedPieriChannel hn low hdom channel q := by
  exact zeroRowTransportPaddedPieriChannel_eigen_of_intertwine
    low (paddedOrthogonalTensorPieriChannel
      hn (appendZeroWeight low) hdom channel)
    (zeroRowTensorIsometryEquiv_symm_relativeCasimir_intertwine low).symm
    (signedNode (HigherChannel.ambientShift n (appendZeroWeight low))
      (paddedPieriSignedChannel (appendZeroWeight low) channel)) q
    (paddedOrthogonalTensorPieriChannel_relativeCasimir
      hn (appendZeroWeight low) hdom channel q)

theorem selectedSignedEigenspace_le_youngClebschLower_range
    {r n : ℕ} (hn : 2 * (r + 2) + 4 ≤ n + 1)
    (low : Fin (r + 2) → ℕ)
    (mu : Fin (r + 1) → ℕ)
    (hfinite : FiniteInterlacing (n + 1) low mu)
    (hdom : Antitone low)
    (row : Fin (r + 2))
    (hhigh : Antitone (raiseWeight low row)) :
    Module.End.eigenspace (gtRelativeCasimir (n := n + 1) low)
        (signedNode (HigherChannel.ambientShift (n + 1) low)
          (row, true)) ≤
      LinearMap.range
        (youngClebschLower low (raiseWeight low row)
          (sum_raiseWeight low row) row) := by
  classical
  let padded := appendZeroWeight low
  have hpadded : Antitone padded := appendZeroWeight_antitone low hdom
  have hraised : Antitone (raiseWeight padded row.castSucc) := by
    rw [raiseWeight_appendZeroWeight_castSucc]
    exact appendZeroWeight_antitone (raiseWeight low row) hhigh
  let selected : PaddedPieriChannel padded :=
    Sum.inl ⟨row.castSucc, hraised⟩
  have hselected : paddedPieriSource padded selected =
      appendZeroWeight (raiseWeight low row) :=
    raiseWeight_appendZeroWeight_castSucc low row
  have hpadInter : Interlaces padded (appendZeroWeight mu) := by
    have h := fullBranchSignature_interlaces_appendZeroWeight low
      (fullBranchOfInterlaces mu hfinite.2)
    -- PORT: `simpa only [padded, fullBranchOfInterlaces_signature_eq_appendZeroWeight] using h` of the source, which does
    -- not rewrite at this pin; the equation is applied directly.
    exact Eq.mp (congrArg (Interlaces padded)
      (fullBranchOfInterlaces_signature_eq_appendZeroWeight mu hfinite.2)) h
  have hpadFinite : FiniteInterlacing (n + 1) padded
      (appendZeroWeight mu) := ⟨hn, hpadInter⟩
  let F := physicalPaddedPieriChannel hn low hpadded
  let G := normalizedPaddedPieriLower (n := n + 1)
    low hdom row hhigh
  let nodes : PaddedPieriChannel padded → ℝ := fun channel =>
    signedNode (HigherChannel.ambientShift (n + 1) padded)
      (paddedPieriSignedChannel padded channel)
  have hnodes : Function.Injective nodes := by
    intro i j hij
    apply paddedPieriSignedChannel_injective padded
    exact signedAmbientCharacteristicNodes_injective hpadFinite hij
  have horth := physicalPaddedPieriChannel_inner_eq_zero hn low hpadded
  have hdim := physicalPaddedPieriChannel_finrank hn low hpadded
  have hnode :
      signedNode (HigherChannel.ambientShift (n + 1) low) (row, true) =
        nodes selected := by
    change HigherChannel.ambientShift (n + 1) low row =
      HigherChannel.ambientShift (n + 1) (appendZeroWeight low) row.castSucc
    exact (ambientShift_appendZeroWeight_castSucc low row).symm
  have hspectral : Module.End.eigenspace (gtRelativeCasimir low)
      (nodes selected) = LinearMap.range (F selected).toLinearMap := by
    apply orthogonalEigenchannel_eigenspace_eq_range_of_finrank
      nodes hnodes (gtRelativeCasimir low) F horth hdim
    intro channel q
    exact physicalPaddedPieriChannel_relativeCasimir
      hn low hpadded channel q
  have hcross : ∀ other : PaddedPieriChannel padded, other ≠ selected →
      ∀ p : HarmonicYoungSpace (n := n + 1) (raiseWeight low row),
      ∀ q : HarmonicYoungSpace (n := n + 1)
        (paddedPieriSource padded other),
        ⟪G p, F other q⟫_ℝ = 0 := by
    intro other hother p q
    apply gtRelativeCasimir_eigen_inner_eq_zero low (G p) (F other q)
      (signedNode (HigherChannel.ambientShift (n + 1) low) (row, true))
      (nodes other)
    · exact gtRelativeCasimir_raise_channel low row G.toLinearMap
        (normalizedPaddedPieriLower_rotation_intertwine
          low hdom row hhigh) p
    · exact physicalPaddedPieriChannel_relativeCasimir
        hn low hpadded other q
    · intro heq
      rw [hnode] at heq
      exact hother (hnodes heq).symm
  have hGrange : LinearMap.range G.toLinearMap =
      LinearMap.range (F selected).toLinearMap :=
    orthogonalBranch_range_eq_of_cross_orthogonal_of_equiv
      F horth hdim G selected hcross
      (paddedSelectedYoungSourceIsometryEquiv
        low (raiseWeight low row) selected hselected)
  have hGphysical : LinearMap.range G.toLinearMap =
      LinearMap.range
        (youngClebschLower low (raiseWeight low row)
          (sum_raiseWeight low row) row) := by
    dsimp only [G]
    rw [normalizedPaddedPieriLower_toLinearMap, LinearMap.range_smul]
    exact inv_ne_zero
      (Real.sqrt_pos.2
        (internalRowLowerGramScalar_raiseWeight_pos low hdom row)).ne'
  intro v hv
  rw [hnode, hspectral, ← hGrange, hGphysical] at hv
  exact hv

end AllRankGTSelectedPhysicalChannelRange

end

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 3000000

open scoped BigOperators InnerProductSpace TensorProduct

namespace AllRankGTSelectedRestrictedProjectorEquality

open MetricCodes.Spherical.HigherChannel
open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankCartanCharacteristicInterpolation
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankCartanCharacteristicProjector
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGelfandTsetlinCanonicalFibre
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTCartanHodgeSelector
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTCompressedResolvent
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTCompressedResolventSpectral
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTRelativeCasimirCompressedResolvent
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTRelativeCasimirProjector
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRowMickelssonWeightHomogeneity
open MetricCodes.Spherical.HigherRepresentationGraph

def gtSelectedPhysicalSignedSpan {r n : ℕ}
    (low : Fin (r + 1) → ℕ) (row : Fin (r + 1)) :
    Submodule ℝ
      (SpherePacking.Euclidean n ⊗[ℝ]
        HarmonicYoungSpace (n := n) low) :=
  LinearMap.range
      (youngClebschLower low (raiseWeight low row)
        (sum_raiseWeight low row) row) ⊔
    ⨆ channel : {channel : Fin (r + 1) × Bool //
        channel ≠ (row, true)},
      Module.End.eigenspace (gtRelativeCasimir (n := n) low)
        (signedNode (HigherChannel.ambientShift n low) channel.val)

theorem youngClebschLower_adjoint_signedEigen_eq_zero
    {r n : ℕ} (low : Fin (r + 1) → ℕ)
    (mu : Fin r → ℕ) (hfinite : FiniteInterlacing n low mu)
    (row : Fin (r + 1)) (channel : Fin (r + 1) × Bool)
    (hne : channel ≠ (row, true))
    (v : SpherePacking.Euclidean n ⊗[ℝ]
      HarmonicYoungSpace (n := n) low)
    (hv : gtRelativeCasimir low v =
      signedNode (HigherChannel.ambientShift n low) channel • v) :
    (youngClebschLower low (raiseWeight low row)
      (sum_raiseWeight low row) row).adjoint v = 0 := by
  apply ext_inner_left ℝ
  intro p
  rw [LinearMap.adjoint_inner_right, inner_zero_right]
  apply gtRelativeCasimir_eigen_inner_eq_zero low
    (youngClebschLower low (raiseWeight low row)
      (sum_raiseWeight low row) row p) v
    (signedNode (HigherChannel.ambientShift n low) (row, true))
    (signedNode (HigherChannel.ambientShift n low) channel)
  · exact gtRelativeCasimir_raise_channel low row
      (youngClebschLower low (raiseWeight low row)
        (sum_raiseWeight low row) row)
      (fun a b => ClebschRotation.youngClebschLower_rotation_intertwine
        low (raiseWeight low row) (sum_raiseWeight low row) row a b) p
  · exact hv
  · intro heq
    apply hne
    exact (signedAmbientCharacteristicNodes_injective hfinite heq).symm

theorem gtSelectedRowClebschRangeProjector_signedEigen_eq_zero
    {r n : ℕ} (low : Fin (r + 1) → ℕ)
    (mu : Fin r → ℕ) (hfinite : FiniteInterlacing n low mu)
    (row : Fin (r + 1)) (channel : Fin (r + 1) × Bool)
    (hne : channel ≠ (row, true))
    (v : SpherePacking.Euclidean n ⊗[ℝ]
      HarmonicYoungSpace (n := n) low)
    (hv : gtRelativeCasimir low v =
      signedNode (HigherChannel.ambientShift n low) channel • v) :
    gtSelectedRowClebschRangeProjector low row v = 0 := by
  unfold gtSelectedRowClebschRangeProjector
  simp only [LinearMap.smul_apply, LinearMap.comp_apply]
  rw [youngClebschLower_adjoint_signedEigen_eq_zero
    low mu hfinite row channel hne v hv, map_zero, smul_zero]

theorem allRankCartanCharacteristicProjector_eq_selectedClebsch_of_mem_physicalSignedSpan
    {r n : ℕ} (low : Fin (r + 1) → ℕ)
    (mu : Fin r → ℕ) (hfinite : FiniteInterlacing n low mu)
    (hdom : Antitone low) (row : Fin (r + 1))
    (hhigh : Antitone (raiseWeight low row))
    (v : SpherePacking.Euclidean n ⊗[ℝ]
      HarmonicYoungSpace (n := n) low)
    (hv : v ∈ gtSelectedPhysicalSignedSpan (n := n) low row) :
    allRankCartanCharacteristicProjector low (row, true) v =
      gtSelectedRowClebschRangeProjector low row v := by
  let P := allRankCartanCharacteristicProjector (n := n) low (row, true)
  let Q := gtSelectedRowClebschRangeProjector (n := n) low row
  have hle : gtSelectedPhysicalSignedSpan (n := n) low row ≤
      LinearMap.ker (P - Q) := by
    unfold gtSelectedPhysicalSignedSpan
    apply sup_le
    · rintro _ ⟨p, rfl⟩
      change
        (P - Q)
            (youngClebschLower low (raiseWeight low row)
              (sum_raiseWeight low row) row p) = 0
      change
        allRankCartanCharacteristicProjector low (row, true)
            (youngClebschLower low (raiseWeight low row)
              (sum_raiseWeight low row) row p) -
          gtSelectedRowClebschRangeProjector low row
            (youngClebschLower low (raiseWeight low row)
              (sum_raiseWeight low row) row p) = 0
      rw [allRankCartanCharacteristicProjector_youngClebschLower
        low mu hfinite (row, true) row,
        gtSelectedRowClebschRangeProjector_youngClebschLower
          low hdom row hhigh]
      simp
    · apply iSup_le
      intro channel v hv
      have heigen := (Module.End.mem_eigenspace_iff).mp hv
      change (P - Q) v = 0
      change
        allRankCartanCharacteristicProjector low (row, true) v -
          gtSelectedRowClebschRangeProjector low row v = 0
      rw [allRankCartanCharacteristicProjector_apply_eigenvector
        low mu hfinite (row, true) channel.val v heigen,
        gtSelectedRowClebschRangeProjector_signedEigen_eq_zero
          low mu hfinite row channel.val channel.property v heigen]
      simp [Ne.symm channel.property]
  have hzero := hle hv
  change (P - Q) v = 0 at hzero
  exact sub_eq_zero.mp hzero

theorem gtSignedEigenvectorSpan_le_selectedPhysicalSignedSpan
    {r n : ℕ} (low : Fin (r + 1) → ℕ) (row : Fin (r + 1))
    (hselected :
      Module.End.eigenspace (gtRelativeCasimir (n := n) low)
        (signedNode (HigherChannel.ambientShift n low) (row, true)) ≤
      LinearMap.range
        (youngClebschLower low (raiseWeight low row)
          (sum_raiseWeight low row) row)) :
    gtSignedEigenvectorSpan (n := n) low ≤
      gtSelectedPhysicalSignedSpan (n := n) low row := by
  unfold gtSignedEigenvectorSpan gtSelectedPhysicalSignedSpan
  apply iSup_le
  intro channel
  by_cases hchannel : channel = (row, true)
  · subst channel
    exact hselected.trans le_sup_left
  · exact
      (le_iSup
        (fun channel : {channel : Fin (r + 1) × Bool //
          channel ≠ (row, true)} =>
          Module.End.eigenspace (gtRelativeCasimir (n := n) low)
            (signedNode (HigherChannel.ambientShift n low) channel.val))
        ⟨channel, hchannel⟩).trans le_sup_right

end AllRankGTSelectedRestrictedProjectorEquality

end

noncomputable section

set_option autoImplicit false

open scoped BigOperators InnerProductSpace TensorProduct

namespace AllRankGTAppendedClebschOrthogonality

open MetricCodes.Spherical.HigherChannel
open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGelfandTsetlinCanonicalFibre
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTAppendedRowExclusion
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTCompressedResolvent
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankPaddedLowerClebschIntertwining
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRankBranching
open MetricCodes.Spherical.HigherHarmonicYoung.BranchingDimension
open MetricCodes.Spherical.HigherHarmonicYoung.ClebschRotation
open MetricCodes.Spherical.HigherHarmonicYoung.CrossGram
open MetricCodes.Spherical.HigherHarmonicYoung.MixedSignature
open MetricCodes.Spherical.HigherRepresentationGraph
open MetricCodes.Spherical.HigherYoungAllRankCanonicalGelfandTsetlinCompleteness
open MetricCodes.Spherical.HigherYoungAllRankDistinctSignatureStabilizerIntertwiner
open MetricCodes.Spherical.HigherYoungAllRankGTAxisTensorRotationIntertwining
open MetricCodes.Spherical.HigherYoungAllRankZeroRowRotationEquivariance
open MetricCodes.Spherical.ThreeRowYoungBranching

def appendedFullBranchPieriLower
    {r n : ℕ} (lam : Fin (r + 2) → ℕ)
    (hdominant : Antitone (appendZeroWeight lam))
    (hsource : Antitone
      (raiseWeight (appendZeroWeight lam) (Fin.last (r + 2))))
    (hn : 2 * (r + 2) + 5 ≤ n + 1)
    (nu : FullBranchWeight
      (raiseWeight (appendZeroWeight lam) (Fin.last (r + 2)))) :
    HarmonicYoungSpace (n := n) (fullBranchSignature nu) →ₗ[ℝ]
      (SpherePacking.Euclidean (n + 1) ⊗[ℝ]
        HarmonicYoungSpace (n := n + 1) (appendZeroWeight lam)) :=
  (normalizedPaddedPieriLower (n := n + 1)
    (appendZeroWeight lam) hdominant (Fin.last (r + 2)) hsource).toLinearMap.comp
      (canonicalFullBranchFibre
        (raiseWeight (appendZeroWeight lam) (Fin.last (r + 2))) hn nu).toLinearMap

theorem appendedFullBranchPieriLower_rotation_intertwine
    {r n : ℕ} (lam : Fin (r + 2) → ℕ)
    (hdominant : Antitone (appendZeroWeight lam))
    (hsource : Antitone
      (raiseWeight (appendZeroWeight lam) (Fin.last (r + 2))))
    (hn : 2 * (r + 2) + 5 ≤ n + 1)
    (nu : FullBranchWeight
      (raiseWeight (appendZeroWeight lam) (Fin.last (r + 2))))
    (a b : Fin n) :
    (appendedFullBranchPieriLower lam hdominant hsource hn nu).comp
        (youngAmbientRotation (fullBranchSignature nu) a b) =
      (tensorAmbientRotation (appendZeroWeight lam)
        a.castSucc b.castSucc).comp
          (appendedFullBranchPieriLower lam hdominant hsource hn nu) := by
  let C := (normalizedPaddedPieriLower (n := n + 1)
    (appendZeroWeight lam) hdominant (Fin.last (r + 2)) hsource).toLinearMap
  let F := (canonicalFullBranchFibre
    (raiseWeight (appendZeroWeight lam) (Fin.last (r + 2))) hn nu).toLinearMap
  apply LinearMap.ext
  intro p
  change C (F (youngAmbientRotation (fullBranchSignature nu) a b p)) =
    tensorAmbientRotation (appendZeroWeight lam)
      a.castSucc b.castSucc (C (F p))
  have hF := LinearMap.congr_fun
    (canonicalFullBranchFibre_rotation_intertwine
      (raiseWeight (appendZeroWeight lam) (Fin.last (r + 2)))
      hn nu a b) p
  have hC := LinearMap.congr_fun
    (normalizedPaddedPieriLower_rotation_intertwine
      (appendZeroWeight lam) hdominant (Fin.last (r + 2)) hsource
      a.castSucc b.castSucc) (F p)
  exact (congrArg C hF).trans hC

end AllRankGTAppendedClebschOrthogonality

end

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 600000

open scoped BigOperators InnerProductSpace TensorProduct

namespace AllRankGTAppendedPieriPhysicalAxisOrthogonality

open MetricCodes.Spherical.HigherChannel
open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGelfandTsetlinCanonicalFibre
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTAppendedClebschOrthogonality
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTAppendedRowExclusion
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTCompressedResolvent
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTRelativeCasimirZeroRowTransport
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankPaddedLowerClebschIntertwining
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankZeroRowTensorCasimirConjugacy
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRankBranching
open MetricCodes.Spherical.HigherHarmonicYoung.BranchingDimension
open MetricCodes.Spherical.HigherHarmonicYoung.ClebschRotation
open MetricCodes.Spherical.HigherHarmonicYoung.CrossGram
open MetricCodes.Spherical.HigherHarmonicYoung.MixedSignature
open MetricCodes.Spherical.HigherRepresentationGraph
open MetricCodes.Spherical.HigherYoungAllRankCanonicalGelfandTsetlinCompleteness
open MetricCodes.Spherical.HigherYoungAllRankDistinctSignatureStabilizerIntertwiner
open MetricCodes.Spherical.HigherYoungAllRankGTAxisTensorRotationIntertwining
open MetricCodes.Spherical.HigherYoungAllRankOrthogonalTensorPieriActualChannels
open MetricCodes.Spherical.HigherYoungAllRankOrthogonalTensorPieriSourceSignatureInjectivity
open MetricCodes.Spherical.HigherYoungAllRankZeroRowRotationEquivariance
open MetricCodes.Spherical.ThreeRowYoungBranching

private theorem appendZeroWeight_antitone_metriccodes2_17c0be6a {r : ℕ}
    (lam : Fin (r + 1) → ℕ) (hdom : Antitone lam) :
    Antitone (appendZeroWeight lam) := by
  intro i j hij
  induction i using Fin.lastCases with
  | last =>
      have hj : j = Fin.last (r + 1) := by
        apply Fin.ext
        have hbound := j.isLt
        change r + 1 ≤ j.val at hij
        change j.val = r + 1
        omega
      subst j
      exact le_rfl
  | cast i =>
      induction j using Fin.lastCases with
      | last => simp
      | cast j =>
          have hle : i ≤ j := by simpa using hij
          simpa using hdom hle

def originalPaddedSelectedAxisTensor
    {r n : ℕ} (lam : Fin (r + 2) → ℕ)
    (mu : Fin (r + 1) → ℕ) (h : Interlaces lam mu)
    (hgram : PositiveGelfandTsetlinFischerGram (n := n) lam mu h) :
    HarmonicYoungSpace (n := n)
        (appendZeroWeight (appendZeroWeight mu)) →ₗ[ℝ]
      (SpherePacking.Euclidean (n + 1) ⊗[ℝ]
        HarmonicYoungSpace (n := n + 1) (appendZeroWeight lam)) :=
  (zeroRowTensorIsometryEquiv (n := n + 1) lam).toLinearMap.comp
    ((canonicalGelfandTsetlinAxisTensor lam mu h hgram).comp
      ((appendZeroRowIsometryEquiv (n := n) mu).symm.toLinearMap.comp
        (appendZeroRowIsometryEquiv
          (n := n) (appendZeroWeight mu)).symm.toLinearMap))

theorem originalPaddedSelectedAxisTensor_rotation_intertwine
    {r n : ℕ} (lam : Fin (r + 2) → ℕ)
    (mu : Fin (r + 1) → ℕ) (h : Interlaces lam mu)
    (hgram : PositiveGelfandTsetlinFischerGram (n := n) lam mu h)
    (a b : Fin n) :
    (originalPaddedSelectedAxisTensor lam mu h hgram).comp
        (youngAmbientRotation
          (appendZeroWeight (appendZeroWeight mu)) a b) =
      (tensorAmbientRotation (appendZeroWeight lam)
        a.castSucc b.castSucc).comp
          (originalPaddedSelectedAxisTensor lam mu h hgram) := by
  let T := (zeroRowTensorIsometryEquiv (n := n + 1) lam).toLinearMap
  let A := canonicalGelfandTsetlinAxisTensor lam mu h hgram
  let Z := (appendZeroRowIsometryEquiv (n := n) mu).symm.toLinearMap
  let W := (appendZeroRowIsometryEquiv
    (n := n) (appendZeroWeight mu)).symm.toLinearMap
  apply LinearMap.ext
  intro p
  change T (A (Z (W (youngAmbientRotation
    (appendZeroWeight (appendZeroWeight mu)) a b p)))) =
    tensorAmbientRotation (appendZeroWeight lam)
      a.castSucc b.castSucc (T (A (Z (W p))))
  have hW := LinearMap.congr_fun
    (appendZeroRowIsometryEquiv_symm_rotation_intertwine
      (appendZeroWeight mu) a b) p
  have hZ := LinearMap.congr_fun
    (appendZeroRowIsometryEquiv_symm_rotation_intertwine
      mu a b) (W p)
  have hA := LinearMap.congr_fun
    (canonicalGelfandTsetlinAxisTensor_rotation_intertwine
      lam mu h hgram a b) (Z (W p))
  have hT := LinearMap.congr_fun
    (zeroRowTensorIsometryEquiv_rotation_intertwine
      lam a.castSucc b.castSucc) (A (Z (W p)))
  exact (congrArg (fun q => T (A (Z q))) hW).trans
    ((congrArg (fun q => T (A q)) hZ).trans
      ((congrArg T hA).trans hT))

def originalAppendedFullBranchAxisCrossGram
    {r n : ℕ} (lam : Fin (r + 2) → ℕ)
    (mu : Fin (r + 1) → ℕ) (h : Interlaces lam mu)
    (hgram : PositiveGelfandTsetlinFischerGram (n := n) lam mu h)
    (hdominant : Antitone (appendZeroWeight lam))
    (hsource : Antitone
      (raiseWeight (appendZeroWeight lam) (Fin.last (r + 2))))
    (hn : 2 * (r + 2) + 5 ≤ n + 1)
    (nu : FullBranchWeight
      (raiseWeight (appendZeroWeight lam) (Fin.last (r + 2)))) :
    HarmonicYoungSpace (n := n)
        (appendZeroWeight (appendZeroWeight mu)) →ₗ[ℝ]
      HarmonicYoungSpace (n := n) (fullBranchSignature nu) :=
  (appendedFullBranchPieriLower lam hdominant hsource hn nu).adjoint.comp
    (originalPaddedSelectedAxisTensor lam mu h hgram)

theorem originalAppendedFullBranchAxisCrossGram_eq_zero
    {r n : ℕ} (lam : Fin (r + 2) → ℕ)
    (mu : Fin (r + 1) → ℕ) (h : Interlaces lam mu)
    (hgram : PositiveGelfandTsetlinFischerGram (n := n) lam mu h)
    (hdominant : Antitone (appendZeroWeight lam))
    (hsource : Antitone
      (raiseWeight (appendZeroWeight lam) (Fin.last (r + 2))))
    (hn : 2 * (r + 2) + 5 ≤ n + 1)
    (nu : FullBranchWeight
      (raiseWeight (appendZeroWeight lam) (Fin.last (r + 2)))) :
    originalAppendedFullBranchAxisCrossGram
      lam mu h hgram hdominant hsource hn nu = 0 := by
  have hmu : Antitone (appendZeroWeight (appendZeroWeight mu)) :=
    appendZeroWeight_antitone_metriccodes2_17c0be6a (appendZeroWeight mu)
      (appendZeroWeight_antitone_metriccodes2_17c0be6a mu
        (interlaces_antitone_stabilizer h))
  apply youngRotationIntertwiner_eq_zero_of_signature_ne
    (by omega)
    (appendZeroWeight (appendZeroWeight mu)) (fullBranchSignature nu)
    hmu (Ne.symm (appendedRowFullBranchSignature_ne_appendZero lam mu nu))
  intro a b
  exact crossGram_intertwines_of_skew
    (appendedFullBranchPieriLower lam hdominant hsource hn nu)
    (originalPaddedSelectedAxisTensor lam mu h hgram)
    (youngAmbientRotation (fullBranchSignature nu) a b)
    (youngAmbientRotation (appendZeroWeight (appendZeroWeight mu)) a b)
    (tensorAmbientRotation (appendZeroWeight lam) a.castSucc b.castSucc)
    (youngAmbientRotation_adjoint (fullBranchSignature nu) a b)
    (tensorAmbientRotation_adjoint (appendZeroWeight lam)
      a.castSucc b.castSucc)
    (appendedFullBranchPieriLower_rotation_intertwine
      lam hdominant hsource hn nu a b)
    (originalPaddedSelectedAxisTensor_rotation_intertwine
      lam mu h hgram a b)

theorem originalAppendedFullBranchAxis_inner_eq_zero
    {r n : ℕ} (lam : Fin (r + 2) → ℕ)
    (mu : Fin (r + 1) → ℕ) (h : Interlaces lam mu)
    (hgram : PositiveGelfandTsetlinFischerGram (n := n) lam mu h)
    (hdominant : Antitone (appendZeroWeight lam))
    (hsource : Antitone
      (raiseWeight (appendZeroWeight lam) (Fin.last (r + 2))))
    (hn : 2 * (r + 2) + 5 ≤ n + 1)
    (nu : FullBranchWeight
      (raiseWeight (appendZeroWeight lam) (Fin.last (r + 2))))
    (p : HarmonicYoungSpace (n := n)
      (appendZeroWeight (appendZeroWeight mu)))
    (q : HarmonicYoungSpace (n := n) (fullBranchSignature nu)) :
    ⟪originalPaddedSelectedAxisTensor lam mu h hgram p,
      appendedFullBranchPieriLower lam hdominant hsource hn nu q⟫_ℝ = 0 := by
  let A := originalPaddedSelectedAxisTensor lam mu h hgram
  let B := appendedFullBranchPieriLower lam hdominant hsource hn nu
  have hzero := LinearMap.congr_fun
    (originalAppendedFullBranchAxisCrossGram_eq_zero
      lam mu h hgram hdominant hsource hn nu) p
  have hz : B.adjoint (A p) = 0 := by
    simpa only [originalAppendedFullBranchAxisCrossGram,
      LinearMap.comp_apply, LinearMap.zero_apply] using hzero
  change ⟪A p, B q⟫_ℝ = 0
  calc
    ⟪A p, B q⟫_ℝ = ⟪B.adjoint (A p), q⟫_ℝ :=
      (LinearMap.adjoint_inner_left B q (A p)).symm
    _ = 0 := by
      rw [hz, young_inner_eq_polynomialInner,
        SpherePacking.Fischer.polynomialInner_comm]
      exact SpherePacking.fischer_polynomialInner_zero_right _ _

theorem appendedPaddedPieriLower_adjoint_originalPaddedSelectedAxisTensor_eq_zero
    {r n : ℕ} (lam : Fin (r + 2) → ℕ)
    (mu : Fin (r + 1) → ℕ) (h : Interlaces lam mu)
    (hgram : PositiveGelfandTsetlinFischerGram (n := n) lam mu h)
    (hdominant : Antitone (appendZeroWeight lam))
    (hsource : Antitone
      (raiseWeight (appendZeroWeight lam) (Fin.last (r + 2))))
    (hn : 2 * (r + 2) + 5 ≤ n + 1) :
    (normalizedPaddedPieriLower (n := n + 1)
      (appendZeroWeight lam) hdominant (Fin.last (r + 2)) hsource).adjoint.comp
        (originalPaddedSelectedAxisTensor lam mu h hgram) = 0 := by
  classical
  let source := raiseWeight (appendZeroWeight lam) (Fin.last (r + 2))
  let C := (normalizedPaddedPieriLower (n := n + 1)
    (appendZeroWeight lam) hdominant (Fin.last (r + 2)) hsource).toLinearMap
  let A := originalPaddedSelectedAxisTensor lam mu h hgram
  apply LinearMap.ext
  intro p
  change C.adjoint (A p) = 0
  apply ext_inner_left ℝ
  intro q
  rw [inner_zero_right]
  have hsum := canonicalFullBranch_sum_projection source hn hsource q
  rw [← hsum, sum_inner]
  apply Finset.sum_eq_zero
  intro nu _
  let F := (canonicalFullBranchFibre source hn nu).toLinearMap
  obtain ⟨z, hz⟩ := Submodule.starProjection_apply_mem
    (LinearMap.range F) q
  change F z = (LinearMap.range F).starProjection q at hz
  rw [← hz]
  calc
    ⟪F z, C.adjoint (A p)⟫_ℝ = ⟪C (F z), A p⟫_ℝ :=
      LinearMap.adjoint_inner_right C (F z) (A p)
    _ = ⟪A p, C (F z)⟫_ℝ := real_inner_comm (A p) (C (F z))
    _ = 0 := originalAppendedFullBranchAxis_inner_eq_zero
      lam mu h hgram hdominant hsource hn nu p z

theorem appendedPaddedPieriLower_originalCanonicalAxis_orthogonal
    {r n : ℕ} (lam : Fin (r + 2) → ℕ)
    (mu : Fin (r + 1) → ℕ) (h : Interlaces lam mu)
    (hgram : PositiveGelfandTsetlinFischerGram (n := n) lam mu h)
    (hdominant : Antitone (appendZeroWeight lam))
    (hsource : Antitone
      (raiseWeight (appendZeroWeight lam) (Fin.last (r + 2))))
    (hn : 2 * (r + 2) + 5 ≤ n + 1)
    (p : HarmonicYoungSpace (n := n) mu)
    (q : HarmonicYoungSpace (n := n + 1)
      (raiseWeight (appendZeroWeight lam) (Fin.last (r + 2)))) :
    ⟪zeroRowTensorIsometryEquiv (n := n + 1) lam
        (canonicalGelfandTsetlinAxisTensor lam mu h hgram p),
      normalizedPaddedPieriLower (n := n + 1)
        (appendZeroWeight lam) hdominant (Fin.last (r + 2)) hsource q⟫_ℝ =
      0 := by
  let C := (normalizedPaddedPieriLower (n := n + 1)
    (appendZeroWeight lam) hdominant (Fin.last (r + 2)) hsource).toLinearMap
  let A := originalPaddedSelectedAxisTensor lam mu h hgram
  let Z := appendZeroRowIsometryEquiv (n := n) mu
  let W := appendZeroRowIsometryEquiv (n := n) (appendZeroWeight mu)
  have hzero := LinearMap.congr_fun
    (appendedPaddedPieriLower_adjoint_originalPaddedSelectedAxisTensor_eq_zero
      lam mu h hgram hdominant hsource hn) (W (Z p))
  have hz : C.adjoint
      (zeroRowTensorIsometryEquiv (n := n + 1) lam
        (canonicalGelfandTsetlinAxisTensor lam mu h hgram p)) = 0 := by
    change C.adjoint (A (W (Z p))) = 0 at hzero
    change C.adjoint
      (zeroRowTensorIsometryEquiv (n := n + 1) lam
        (canonicalGelfandTsetlinAxisTensor lam mu h hgram
          (Z.symm (W.symm (W (Z p)))))) = 0 at hzero
    rw [W.symm_apply_apply, Z.symm_apply_apply] at hzero
    exact hzero
  calc
    ⟪zeroRowTensorIsometryEquiv (n := n + 1) lam
        (canonicalGelfandTsetlinAxisTensor lam mu h hgram p), C q⟫_ℝ =
      ⟪C.adjoint (zeroRowTensorIsometryEquiv (n := n + 1) lam
        (canonicalGelfandTsetlinAxisTensor lam mu h hgram p)), q⟫_ℝ :=
        (LinearMap.adjoint_inner_left C q _).symm
    _ = 0 := by
      rw [hz, young_inner_eq_polynomialInner,
        SpherePacking.Fischer.polynomialInner_comm]
      exact SpherePacking.fischer_polynomialInner_zero_right _ _

theorem paddedOrthogonalTensorPieriChannel_appended_originalCanonicalAxis_orthogonal
    {r n : ℕ} (lam : Fin (r + 2) → ℕ)
    (mu : Fin (r + 1) → ℕ) (h : Interlaces lam mu)
    (hgram : PositiveGelfandTsetlinFischerGram (n := n) lam mu h)
    (hdominant : Antitone (appendZeroWeight lam))
    (hsource : Antitone
      (raiseWeight (appendZeroWeight lam) (Fin.last (r + 2))))
    (hn : 2 * (r + 2) + 5 ≤ n + 1)
    (p : HarmonicYoungSpace (n := n) mu)
    (q : HarmonicYoungSpace (n := n + 1)
      (raiseWeight (appendZeroWeight lam) (Fin.last (r + 2)))) :
    ⟪canonicalGelfandTsetlinAxisTensor lam mu h hgram p,
      zeroRowTransportPaddedPieriChannel lam
        (paddedOrthogonalTensorPieriChannel (by omega)
          (appendZeroWeight lam) hdominant
          (Sum.inl ⟨Fin.last (r + 2), hsource⟩)) q⟫_ℝ = 0 := by
  let T := zeroRowTensorIsometryEquiv (n := n + 1) lam
  let x := canonicalGelfandTsetlinAxisTensor lam mu h hgram p
  let y := normalizedPaddedPieriLower (n := n + 1)
    (appendZeroWeight lam) hdominant (Fin.last (r + 2)) hsource q
  change ⟪x, T.symm y⟫_ℝ = 0
  calc
    ⟪x, T.symm y⟫_ℝ = ⟪T x, T (T.symm y)⟫_ℝ :=
      (T.inner_map_map x (T.symm y)).symm
    _ = ⟪T x, y⟫_ℝ := by rw [LinearIsometryEquiv.apply_symm_apply]
    _ = 0 := appendedPaddedPieriLower_originalCanonicalAxis_orthogonal
      lam mu h hgram hdominant hsource hn p q

end AllRankGTAppendedPieriPhysicalAxisOrthogonality

end

noncomputable section

set_option autoImplicit false

open scoped BigOperators InnerProductSpace TensorProduct

namespace AllRankGTPhysicalPaddedPieriSignedSpan

open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTCompressedResolvent
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTCompressedResolventSpectral
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTRelativeCasimirZeroRowTransport
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTTransportedPieriOrthogonality
open MetricCodes.Spherical.HigherYoungAllRankOrthogonalTensorPieriSourceSignatureInjectivity
open MetricCodes.Spherical.ThreeRowYoungBranching

theorem gtSignedEigenvectorSpan_mem_of_physicalPaddedPieriChannel_excluded
    {r n : ℕ} (hn : 2 * (r + 1) + 4 ≤ n)
    (lam : Fin (r + 1) → ℕ)
    (hdom : Antitone (appendZeroWeight lam))
    (v : SpherePacking.Euclidean n ⊗[ℝ]
      HarmonicYoungSpace (n := n) lam)
    (hexcluded :
      ∀ i : PaddedPieriChannel (appendZeroWeight lam),
        ¬ retainedPaddedPieriChannel lam i →
          ∀ q : HarmonicYoungSpace (n := n)
            (paddedPieriSource (appendZeroWeight lam) i),
              ⟪v, physicalPaddedPieriChannel hn lam hdom i q⟫_ℝ = 0) :
    v ∈ gtSignedEigenvectorSpan (n := n) lam := by
  classical
  refine gtSignedEigenvectorSpan_mem_of_orthogonalComplete_retained_channels
    lam
    (fun i : PaddedPieriChannel (appendZeroWeight lam) =>
      HarmonicYoungSpace (n := n)
        (paddedPieriSource (appendZeroWeight lam) i))
    (physicalPaddedPieriChannel hn lam hdom)
    (physicalPaddedPieriChannel_inner_eq_zero hn lam hdom)
    (physicalPaddedPieriChannel_finrank hn lam hdom)
    (retainedPaddedPieriChannel lam) ?_ v hexcluded
  intro i hi
  refine ⟨retainedPaddedPieriSignedNode lam ⟨i, hi⟩, ?_⟩
  intro q
  exact transportedPaddedPieriChannel_eigen_of_retained
    hn lam hdom ⟨i, hi⟩ q

end AllRankGTPhysicalPaddedPieriSignedSpan

end

noncomputable section

set_option autoImplicit false

open scoped InnerProductSpace TensorProduct

namespace AllRankGTTransverseOrthogonalCompleteness

open MetricCodes.Spherical.HigherChannel
open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGelfandTsetlinCanonicalFibre
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTAppendedPieriPhysicalAxisOrthogonality
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTCompressedResolvent
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTCompressedResolventSpectral
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTPhysicalPaddedPieriSignedSpan
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTRelativeCasimirZeroRowTransport
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTTransportedPieriOrthogonality
open MetricCodes.Spherical.HigherHarmonicYoung.BranchingDimension
open MetricCodes.Spherical.HigherRepresentationGraph
open MetricCodes.Spherical.HigherYoungAllRankOrthogonalTensorPieriActualChannels
open MetricCodes.Spherical.HigherYoungAllRankOrthogonalTensorPieriSourceSignatureInjectivity
open MetricCodes.Spherical.HigherYoungAllRankCanonicalGelfandTsetlinCompleteness
open MetricCodes.Spherical.ThreeRowYoungBranching

theorem canonicalGelfandTsetlinAxisTensor_mem_gtSignedEigenvectorSpan
    {r n : ℕ} (lam : Fin (r + 2) → ℕ)
    (mu : Fin (r + 1) → ℕ) (h : Interlaces lam mu)
    (hn : 2 * (r + 2) + 5 ≤ n + 1)
    (hgram : PositiveGelfandTsetlinFischerGram (n := n) lam mu h)
    (p : HarmonicYoungSpace (n := n) mu) :
    canonicalGelfandTsetlinAxisTensor lam mu h hgram p ∈
      gtSignedEigenvectorSpan (n := n + 1) lam := by
  have hdominant : Antitone (appendZeroWeight lam) :=
    (fullBranchSignature_interlaces_appendZeroWeight lam
      (fullBranchOfInterlaces mu h)).antitone_ambient
  have hfamily : 2 * (r + 2) + 4 ≤ n + 1 := by omega
  apply gtSignedEigenvectorSpan_mem_of_physicalPaddedPieriChannel_excluded
    hfamily lam hdominant
    (canonicalGelfandTsetlinAxisTensor lam mu h hgram p)
  intro i hi q
  cases i with
  | inl row =>
      have hlast : row.val = Fin.last (r + 2) := by
        by_contra hne
        exact hi hne
      have hsource : Antitone
          (raiseWeight (appendZeroWeight lam) (Fin.last (r + 2))) := by
        simpa [hlast] using row.property
      have hrow : row = ⟨Fin.last (r + 2), hsource⟩ :=
        Subtype.ext hlast
      subst row
      exact paddedOrthogonalTensorPieriChannel_appended_originalCanonicalAxis_orthogonal
        lam mu h hgram hdominant hsource hn p q
  | inr row =>
      exact False.elim (hi trivial)

end AllRankGTTransverseOrthogonalCompleteness

end

noncomputable section

set_option autoImplicit false

open scoped BigOperators InnerProductSpace TensorProduct

namespace AllRankGTCanonicalPhysicalSignedSpan

open MetricCodes.Spherical.HigherChannel
open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankCartanCharacteristicProjector
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGelfandTsetlinCanonicalFibre
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTCartanHodgeSelector
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTCompressedResolvent
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTSelectedPhysicalChannelRange
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTSelectedRestrictedProjectorEquality
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTTransverseOrthogonalCompleteness
open MetricCodes.Spherical.HigherRepresentationGraph

theorem canonicalGelfandTsetlinAxisTensor_mem_gtSelectedPhysicalSignedSpan
    {r n : ℕ} (low : Fin (r + 2) → ℕ)
    (mu : Fin (r + 1) → ℕ) (h : Interlaces low mu)
    (hgram : PositiveGelfandTsetlinFischerGram (n := n) low mu h)
    (hfinite : FiniteInterlacing (n + 1) low mu)
    (hdom : Antitone low) (row : Fin (r + 2))
    (hhigh : Antitone (raiseWeight low row))
    (hn : 2 * (r + 2) + 5 ≤ n + 1)
    (p : HarmonicYoungSpace (n := n) mu) :
    canonicalGelfandTsetlinAxisTensor low mu h hgram p ∈
      gtSelectedPhysicalSignedSpan (n := n + 1) low row := by
  apply gtSignedEigenvectorSpan_le_selectedPhysicalSignedSpan
    low row
      (selectedSignedEigenspace_le_youngClebschLower_range
        (by omega) low mu hfinite hdom row hhigh)
  exact canonicalGelfandTsetlinAxisTensor_mem_gtSignedEigenvectorSpan
    low mu h hn hgram p

theorem allRankCartanCharacteristicProjector_canonicalAxis_eq_physicalClebsch
    {r n : ℕ} (low : Fin (r + 2) → ℕ)
    (mu : Fin (r + 1) → ℕ) (h : Interlaces low mu)
    (hgram : PositiveGelfandTsetlinFischerGram (n := n) low mu h)
    (hfinite : FiniteInterlacing (n + 1) low mu)
    (hdom : Antitone low) (row : Fin (r + 2))
    (hhigh : Antitone (raiseWeight low row))
    (hn : 2 * (r + 2) + 5 ≤ n + 1)
    (p : HarmonicYoungSpace (n := n) mu) :
    allRankCartanCharacteristicProjector low (row, true)
        (canonicalGelfandTsetlinAxisTensor low mu h hgram p) =
      gtSelectedRowClebschRangeProjector low row
        (canonicalGelfandTsetlinAxisTensor low mu h hgram p) :=
  allRankCartanCharacteristicProjector_eq_selectedClebsch_of_mem_physicalSignedSpan
    low mu hfinite hdom row hhigh _
      (canonicalGelfandTsetlinAxisTensor_mem_gtSelectedPhysicalSignedSpan
        low mu h hgram hfinite hdom row hhigh hn p)

end AllRankGTCanonicalPhysicalSignedSpan

end

end HigherHarmonicYoung

noncomputable section

set_option autoImplicit false

open Filter Topology
open scoped BigOperators InnerProductSpace Topology

namespace HigherYoungAllRankStrongStableActualBoxSufficiency

open MetricCodes.Spherical.HigherChannel
open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherHierarchy
open MetricCodes.Spherical.HigherHierarchyActualBoxSufficiency
open MetricCodes.Spherical.HigherProjectionInstantiation
open MetricCodes.Spherical.HigherRepresentationGraph
open MetricCodes.Spherical.HigherYoungActualGraphAssembly
open MetricCodes.Spherical.HigherYoungAllRankActualBoxInstantiation
open MetricCodes.Spherical.HigherYoungMovingFibres

theorem fixedLevelHierarchyCodeBound_of_extraStrongStableBoxRepresentationData
    (hrepresentation : ∀ {r m n : ℕ}
      (a : Fin (r + 2) → ℝ) (b : Fin (r + 1) → ℝ),
        Interlacing a b → 0 < a (Fin.last (r + 1)) →
        2 * (r + 2) + 5 ≤ n →
        (∀ v : RectangularVertices.Vertex (r + 1) m,
          FiniteInterlacing n (RectangularVertices.signature a n v)
            (flooredCoordinates b n)) →
        Nonempty (BoxRepresentationData (m := m) (n := n) a b)) :
    FixedLevelHierarchyCodeBound := by
  classical
  apply fixedLevelHierarchyCodeBound_of_actualRectangularGraphs
  intro r s R hs hs' a b hinterlacing hlast hspectral hR
  have hpositive : ∀ i : Fin (r + 2), 0 < a i := by
    intro i
    exact hlast.trans_le
      (hinterlacing.strictAnti_ambient.antitone i.le_last)
  obtain ⟨m, gap, _hm, hgap, hperron⟩ :=
    HigherHierarchyBoxPerron.exists_boxWidth_positive_gap_eventually_positive_eigenpair
      hinterlacing hpositive hspectral
  let stable : ℕ → Prop := fun n =>
    2 * (r + 2) + 5 ≤ n ∧
      (∀ v : RectangularVertices.Vertex (r + 1) m,
        FiniteInterlacing n (RectangularVertices.signature a n v)
          (flooredCoordinates b n)) ∧
      Nonempty (BoxPerronData (m := m) (n := n) a b s gap)
  letI : DecidablePred stable := Classical.decPred stable
  have heventual : ∀ᶠ n : ℕ in atTop, stable n := by
    filter_upwards
      [eventually_ge_atTop (2 * (r + 2) + 5),
        RectangularVertices.eventually_finiteInterlacing_all
          (m := m) a b hinterlacing, hperron] with n hn hinter he
    refine ⟨hn, hinter, ?_⟩
    obtain ⟨eigenvalue, eigenvector, hmargin, hpos, hunit, heq⟩ := he
    exact ⟨⟨eigenvalue, eigenvector, hmargin, hpos, hunit, heq⟩⟩
  let D : (n : ℕ) → stable n →
      BoxRepresentationData (m := m) (n := n) a b :=
    fun n h => Classical.choice
      (hrepresentation a b hinterlacing hlast h.1 h.2.1)
  let P : (n : ℕ) → (h : stable n) →
      BoxPerronData (m := m) (n := n) a b s gap :=
    fun n h => Classical.choice h.2.2
  let H : (n : ℕ) → (h : stable n) →
      RealizedHilbertGraph
        (BoxIndex (r + 1) m) (SpherePoint n) (BoxStabilizer n b)
        (YoungAmbient n (boxSignature (m := m) a n))
        (YoungCoordinateAmbient n (boxSignature (m := m) a n)) :=
    fun n h =>
      (D n h).toHilbertGraph h.2.1 (P n h).eigenvalue
        (by linarith [(P n h).spectral_gap])
        (P n h).eigenvector (P n h).positive (P n h).unit
        (P n h).equation
  let G : (n : ℕ) → stable n → IndexedHierarchyGraph n :=
    fun n h => actualYoungIndexedHierarchyGraph
      (boxSignature (m := m) a n) (H n h)
  refine ⟨m, gap, hgap, stable, inferInstance, heventual, G,
    ?_, ?_, ?_, ?_, ?_⟩
  · intro n h
    change 0 < Fintype.card (RectangularVertices.Vertex (r + 1) m)
    exact Fintype.card_pos_iff.mpr ⟨fun _ => 0⟩
  · intro n h
    exact (D n h).stabilizer_pos
  · intro n h x y
    rfl
  · exact Filter.Eventually.of_forall fun n h => (P n h).spectral_gap
  · apply Filter.Eventually.of_forall
    intro n h
    exact actualYoungBox_rankQuotient_eq_weyl a b (H n h)
      (fun _ => rfl) (D n h).vertex_weyl (D n h).stabilizer_weyl

theorem fixedLevelHierarchyCodeBound_of_extraStrongStableProjectedAxis
    (hrealization : ∀ {r m n : ℕ}
      (a : Fin (r + 2) → ℝ) (b : Fin (r + 1) → ℝ),
      Interlacing a b → 0 < a (Fin.last (r + 1)) →
      2 * (r + 2) + 5 ≤ n →
      (hstable : ∀ v : RectangularVertices.Vertex (r + 1) m,
        FiniteInterlacing n (RectangularVertices.signature a n v)
          (flooredCoordinates b n)) →
      ∃ (o : SpherePoint n)
        (fibre : (i : BoxIndex (r + 1) m) →
          BoxStabilizer n b →ₗᵢ[ℝ]
            YoungVertex (n := n) (boxSignature (m := m) a n) i),
        ∀ (target source : BoxIndex (r + 1) m)
          (h : 0 < boxProbability a b n target source),
          Nonempty (BoxProjectedAxisWitness a b o fibre target source h)) :
    FixedLevelHierarchyCodeBound := by
  classical
  apply fixedLevelHierarchyCodeBound_of_extraStrongStableBoxRepresentationData
  intro r m n a b hinterlacing hlast hn hstable
  obtain ⟨o, fibre, hwitness⟩ :=
    hrealization a b hinterlacing hlast hn hstable
  exact ⟨boxRepresentationData_of_projectedAxisWitnesses a b hstable
    (fun lam hd hdom =>
      weyl_dimension_eq_finrank_harmonicYoung hd lam hdom)
    o fibre (fun target source h =>
      Classical.choice (hwitness target source h))⟩

end HigherYoungAllRankStrongStableActualBoxSufficiency

end

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1800000

open scoped BigOperators InnerProductSpace

namespace HigherYoungAllRankActualProjectedAxisCompletion

open MetricCodes.Spherical.HigherChannel
open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankCanonicalBoxActualForward
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankCanonicalBoxFischerRecurrenceOfCharacteristicMinor
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankCanonicalBoxProjectedAxisWitness
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankCartanCharacteristicProjector
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGelfandTsetlinCanonicalFibre
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTAxisCompressedCharacteristicMinor
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTCanonicalPhysicalSignedSpan
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTCompressedResolvent
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTCartanHodgeSelector
open MetricCodes.Spherical.HigherHierarchy
open MetricCodes.Spherical.HigherHierarchyActualBoxSufficiency
open MetricCodes.Spherical.HigherProjectionInstantiation
open MetricCodes.Spherical.HigherRepresentationGraph
open MetricCodes.Spherical.HigherYoungActualGraphAssembly
open MetricCodes.Spherical.HigherYoungAllRankActualBoxInstantiation
open MetricCodes.Spherical.HigherYoungAllRankActualProjectedAxisAssembly
open MetricCodes.Spherical.HigherYoungAllRankCanonicalBoxReverseRange
open MetricCodes.Spherical.HigherYoungAllRankStrongStableActualBoxSufficiency

theorem fixedLevelHierarchyCodeBound_of_extraStrongCanonicalFischerRecurrence
    (hrecurrence : ∀ {r m n : ℕ}
      (a : Fin (r + 2) → ℝ) (b : Fin (r + 1) → ℝ),
      Interlacing a b → 0 < a (Fin.last (r + 1)) →
      2 * (r + 2) + 5 ≤ n + 1 →
      (hstable : ∀ v : RectangularVertices.Vertex (r + 1) m,
        FiniteInterlacing (n + 1)
          (RectangularVertices.signature a (n + 1) v)
          (flooredCoordinates b (n + 1))) →
      ∀ (low high : BoxIndex (r + 1) m)
        (row : Fin (r + 2))
        (_ : boxSignature (m := m) a (n + 1) high =
          raiseWeight (boxSignature (m := m) a (n + 1) low) row),
        CanonicalBoxAdjacentFischerRecurrence a b hstable
          (fun i => canonicalBoxPositiveFischerGram a b hstable i)
          low high row) :
    FixedLevelHierarchyCodeBound := by
  classical
  apply fixedLevelHierarchyCodeBound_of_extraStrongStableProjectedAxis
  intro r m n a b hinterlacing hlast hnextra hstable
  cases n with
  | zero => omega
  | succ n =>
      have hnstrong : 2 * (r + 1) + 5 ≤ n + 1 := by omega
      let hgram := fun i => canonicalBoxPositiveFischerGram a b hstable i
      let fibre := canonicalBoxGelfandTsetlinFibre a b hstable hgram
      let o := boxAxis (n + 1) (by omega)
      refine ⟨o, fibre, ?_⟩
      intro target source h
      refine ⟨canonicalBoxProjectedAxisWitness a b hstable hgram o ?_
        target source h⟩
      intro low high row hrow
      exact canonicalBoxEdgeAxisData_of_polynomialData a b hstable hgram
        low high row hrow
        (canonicalBoxForwardPolynomialData_of_recurrence
          a b hstable hgram low high row hrow
          (hrecurrence a b hinterlacing hlast hnextra hstable
            low high row hrow))
        (canonicalBoxReverseAxisRange_of_strongStable a b hstable hgram
          hnstrong low high row hrow)

def ActualBoxAxisCharacteristicMinor
    {r m n : ℕ}
    (a : Fin (r + 2) → ℝ) (b : Fin (r + 1) → ℝ)
    (hstable : ∀ v : RectangularVertices.Vertex (r + 1) m,
      FiniteInterlacing (n + 1)
        (RectangularVertices.signature a (n + 1) v)
        (flooredCoordinates b (n + 1)))
    (hgram : ∀ i : BoxIndex (r + 1) m,
      PositiveGelfandTsetlinFischerGram (n := n)
        (boxSignature (m := m) a (n + 1) i)
        (Weyl.flooredWeight b (n + 1))
        (boxSignature_interlaces a b hstable i))
    (low : BoxIndex (r + 1) m) : Prop :=
  ∀ p q : HarmonicYoungSpace (n := n)
      (Weyl.flooredWeight b (n + 1)),
    gtAxisCompressedCharacteristicMinor
        (boxSignature (m := m) a (n + 1) low)
        (Weyl.flooredWeight b (n + 1))
        (boxSignature_interlaces a b hstable low)
        (hgram low) p q =
      Polynomial.C ⟪p, q⟫_ℝ *
        channelNumeratorPolynomial (wallShift (n + 1) (r + 1))
          (HigherChannel.stabilizerShift (n + 1)
            (Weyl.flooredWeight b (n + 1)))

def ActualBoxSelectedAxisProjectorAgreement
    {r m n : ℕ}
    (a : Fin (r + 2) → ℝ) (b : Fin (r + 1) → ℝ)
    (hstable : ∀ v : RectangularVertices.Vertex (r + 1) m,
      FiniteInterlacing (n + 1)
        (RectangularVertices.signature a (n + 1) v)
        (flooredCoordinates b (n + 1)))
    (hgram : ∀ i : BoxIndex (r + 1) m,
      PositiveGelfandTsetlinFischerGram (n := n)
        (boxSignature (m := m) a (n + 1) i)
        (Weyl.flooredWeight b (n + 1))
        (boxSignature_interlaces a b hstable i))
    (low : BoxIndex (r + 1) m) (row : Fin (r + 2)) : Prop :=
  ∀ p : HarmonicYoungSpace (n := n)
      (Weyl.flooredWeight b (n + 1)),
    allRankCartanCharacteristicProjector
        (boxSignature (m := m) a (n + 1) low) (row, true)
        (canonicalGelfandTsetlinAxisTensor
          (boxSignature (m := m) a (n + 1) low)
          (Weyl.flooredWeight b (n + 1))
          (boxSignature_interlaces a b hstable low) (hgram low) p) =
      gtSelectedRowClebschRangeProjector
        (boxSignature (m := m) a (n + 1) low) row
        (canonicalGelfandTsetlinAxisTensor
          (boxSignature (m := m) a (n + 1) low)
          (Weyl.flooredWeight b (n + 1))
          (boxSignature_interlaces a b hstable low) (hgram low) p)

theorem fixedLevelHierarchyCodeBound_of_actualCharacteristicMinorAndProjector
    (hedges : ∀ {r m n : ℕ}
      (a : Fin (r + 2) → ℝ) (b : Fin (r + 1) → ℝ),
      Interlacing a b → 0 < a (Fin.last (r + 1)) →
      2 * (r + 2) + 5 ≤ n + 1 →
      (hstable : ∀ v : RectangularVertices.Vertex (r + 1) m,
        FiniteInterlacing (n + 1)
          (RectangularVertices.signature a (n + 1) v)
          (flooredCoordinates b (n + 1))) →
      ∀ (low high : BoxIndex (r + 1) m)
        (row : Fin (r + 2))
        (_ : boxSignature (m := m) a (n + 1) high =
          raiseWeight (boxSignature (m := m) a (n + 1) low) row),
        ActualBoxAxisCharacteristicMinor a b hstable
          (fun i => canonicalBoxPositiveFischerGram a b hstable i) low ∧
        ActualBoxSelectedAxisProjectorAgreement a b hstable
          (fun i => canonicalBoxPositiveFischerGram a b hstable i)
          low row) :
    FixedLevelHierarchyCodeBound := by
  apply fixedLevelHierarchyCodeBound_of_extraStrongCanonicalFischerRecurrence
  intro r m n a b hinterlacing hlast hnextra hstable low high row hrow
  let hgram := fun i => canonicalBoxPositiveFischerGram a b hstable i
  obtain ⟨hminor, hselected⟩ :=
    hedges a b hinterlacing hlast hnextra hstable low high row hrow
  have hnstrong : 2 * (r + 1) + 5 ≤ n + 1 := by omega
  exact canonicalBoxAdjacentFischerRecurrence_of_minor_of_strongStable
    a b hstable hgram low high row hrow hnstrong hminor hselected

theorem fixedLevelHierarchyCodeBound_of_actualCharacteristicMinor
    (hminor : ∀ {r m n : ℕ}
      (a : Fin (r + 2) → ℝ) (b : Fin (r + 1) → ℝ),
      Interlacing a b → 0 < a (Fin.last (r + 1)) →
      2 * (r + 2) + 5 ≤ n + 1 →
      (hstable : ∀ v : RectangularVertices.Vertex (r + 1) m,
        FiniteInterlacing (n + 1)
          (RectangularVertices.signature a (n + 1) v)
          (flooredCoordinates b (n + 1))) →
      ∀ low : BoxIndex (r + 1) m,
        ActualBoxAxisCharacteristicMinor a b hstable
          (fun i => canonicalBoxPositiveFischerGram a b hstable i) low) :
    FixedLevelHierarchyCodeBound := by
  apply fixedLevelHierarchyCodeBound_of_actualCharacteristicMinorAndProjector
  intro r m n a b hinterlacing hlast hn hstable low high row hrow
  refine ⟨hminor a b hinterlacing hlast hn hstable low, ?_⟩
  let lam := boxSignature (m := m) a (n + 1) low
  let mu := Weyl.flooredWeight b (n + 1)
  let h := boxSignature_interlaces a b hstable low
  let hgram := canonicalBoxPositiveFischerGram a b hstable low
  have hfinite : FiniteInterlacing (n + 1) lam mu := by
    constructor
    · exact (hstable
        ((Fintype.equivFin (RectangularVertices.Vertex (r + 1) m)).symm low)).1
    · exact h
  have hdom : Antitone lam := h.antitone_ambient
  have hhigh : Antitone (raiseWeight lam row) := by
    rw [← hrow]
    exact (boxSignature_interlaces a b hstable high).antitone_ambient
  intro p
  exact allRankCartanCharacteristicProjector_canonicalAxis_eq_physicalClebsch
    lam mu h hgram hfinite hdom row hhigh hn p

end HigherYoungAllRankActualProjectedAxisCompletion

end

namespace HigherHarmonicYoung

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 3500000

open scoped BigOperators InnerProductSpace TensorProduct

namespace AllRankGTTerminalNegativeProjectorVanishing

open MetricCodes.Spherical.HigherChannel
open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankCartanCharacteristicProjector
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGelfandTsetlinCanonicalFibre
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTAxisCompressedCharacteristicMinor
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTCompressedResolvent
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTRelativeCasimirProjector
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRowMickelssonWeightHomogeneity
open MetricCodes.Spherical.HigherHarmonicYoung.MixedSignature
open MetricCodes.Spherical.HigherRepresentationGraph
open MetricCodes.Spherical.HigherYoungAllRankOrthogonalTensorPieriActualChannels
open MetricCodes.Spherical.HigherYoungAllRankOrthogonalTensorPieriSourceSignatureInjectivity

theorem allRankCartanCharacteristicProjector_last_false_eq_zero
    {r n : ℕ} (hn : 2 * r + 4 ≤ n)
    (lam : Fin (r + 1) → ℕ) (hdom : Antitone lam)
    (hzero : lam (Fin.last r) = 0)
    (mu : Fin r → ℕ) (hfinite : FiniteInterlacing n lam mu) :
    allRankCartanCharacteristicProjector (n := n)
        lam (Fin.last r, false) = 0 := by
  let P := allRankCartanCharacteristicProjector (n := n)
    lam (Fin.last r, false)
  let A := paddedOrthogonalTensorPieriChannel hn lam hdom
  have hle : (⨆ i : PaddedPieriChannel lam,
      LinearMap.range (A i).toLinearMap) ≤ LinearMap.ker P := by
    apply iSup_le
    intro i
    rintro _ ⟨q, rfl⟩
    change P (A i q) = 0
    cases i with
    | inl row =>
        change allRankCartanCharacteristicProjector lam
          (Fin.last r, false)
            ((paddedOrthogonalTensorPieriChannel hn lam hdom
              (Sum.inl row)).toLinearMap q) = 0
        have hraise := allRankCartanCharacteristicProjector_raise_channel
          lam mu hfinite (Fin.last r, false) row.val
          (paddedOrthogonalTensorPieriChannel hn lam hdom
            (Sum.inl row)).toLinearMap
          (paddedOrthogonalTensorPieriChannel_rotation_intertwine
            hn lam hdom (Sum.inl row)) q
        rw [if_neg (by simp)] at hraise
        exact hraise
    | inr row =>
        have hsource : lam =
            raiseWeight (paddedPieriSource lam (Sum.inr row)) row.val :=
          (raiseWeight_loweredInternalYoungWeight
            lam row.val row.property.1).symm
        change allRankCartanCharacteristicProjector lam
          (Fin.last r, false)
            ((paddedOrthogonalTensorPieriChannel hn lam hdom
              (Sum.inr row)).toLinearMap q) = 0
        rw [allRankCartanCharacteristicProjector_lower_channel
          lam mu hfinite (Fin.last r, false) row.val
          (paddedPieriSource lam (Sum.inr row)) hsource
          (paddedOrthogonalTensorPieriChannel hn lam hdom
            (Sum.inr row)).toLinearMap
          (paddedOrthogonalTensorPieriChannel_rotation_intertwine
            hn lam hdom (Sum.inr row))]
        have hne : (Fin.last r, false) ≠ (row.val, false) := by
          intro heq
          have hrow := congrArg Prod.fst heq
          change Fin.last r = row.val at hrow
          have hpos := row.property.1
          rw [← hrow, hzero] at hpos
          omega
        simp [hne]
  rw [paddedOrthogonalTensorPieri_iSup_range_eq_top hn lam hdom hzero] at hle
  apply LinearMap.ext
  intro x
  have hx := hle (show x ∈ (⊤ : Submodule ℝ
    (SpherePacking.Euclidean n ⊗[ℝ]
      HarmonicYoungSpace (n := n) lam)) from trivial)
  exact hx

theorem signedCharacteristicProjector_last_false_eq_zero
    {r n : ℕ} (hn : 2 * r + 4 ≤ n)
    (lam : Fin (r + 1) → ℕ) (hdom : Antitone lam)
    (hzero : lam (Fin.last r) = 0)
    (mu : Fin r → ℕ) (hfinite : FiniteInterlacing n lam mu) :
    signedCharacteristicProjector
      (HigherChannel.ambientShift n lam)
      (gtRelativeCasimir (n := n) lam) (Fin.last r, false) = 0 :=
  allRankCartanCharacteristicProjector_last_false_eq_zero
    hn lam hdom hzero mu hfinite

theorem gtAxisCompressedSignedProjectorCoefficient_last_false_eq_zero
    {r n : ℕ} (hn : 2 * (r + 1) + 4 ≤ n + 1)
    (lam : Fin (r + 2) → ℕ) (mu : Fin (r + 1) → ℕ)
    (h : Interlaces lam mu)
    (hgram : PositiveGelfandTsetlinFischerGram (n := n) lam mu h)
    (hdom : Antitone lam) (hzero : lam (Fin.last (r + 1)) = 0)
    (hfinite : FiniteInterlacing (n + 1) lam mu)
    (p q : HarmonicYoungSpace (n := n) mu) :
    gtAxisCompressedSignedProjectorCoefficient
      lam mu h hgram p q (Fin.last (r + 1), false) = 0 := by
  unfold gtAxisCompressedSignedProjectorCoefficient
  rw [signedCharacteristicProjector_last_false_eq_zero
    hn lam hdom hzero mu hfinite]
  simp

end AllRankGTTerminalNegativeProjectorVanishing

end

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 4000000

open scoped InnerProductSpace

namespace AllRankGTAbsentWallCharacteristicFactor

open MetricCodes.Spherical.HigherChannel
open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGelfandTsetlinCanonicalFibre
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTAxisCompressedCharacteristicMinor
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTTerminalNegativeProjectorVanishing
open MetricCodes.Spherical.HigherRepresentationGraph (Interlaces)
open MetricCodes.Spherical.HigherYoungAllRankGTCharacteristicResidue

theorem ambientShift_last_eq_wallShift_of_last_eq_zero
    {r n : ℕ} (lam : Fin (r + 2) → ℕ)
    (hlast : lam (Fin.last (r + 1)) = 0) :
    ambientShift (n + 1) lam (Fin.last (r + 1)) =
      wallShift (n + 1) (r + 1) := by
  rw [ambientShift_last, hlast]
  norm_num

theorem signedNode_last_false_eq_neg_wallShift
    {r n : ℕ} (lam : Fin (r + 2) → ℕ)
    (hlast : lam (Fin.last (r + 1)) = 0) :
    signedNode (ambientShift (n + 1) lam)
        (Fin.last (r + 1), false) =
      -(wallShift (n + 1) (r + 1)) := by
  simp only [signedNode, Bool.false_eq_true, ↓reduceIte]
  rw [ambientShift_last_eq_wallShift_of_last_eq_zero lam hlast]

theorem gtAxisCompressedCharacteristicMinor_eval_neg_wallShift
    {r n : ℕ} (lam : Fin (r + 2) → ℕ)
    (mu : Fin (r + 1) → ℕ) (h : Interlaces lam mu)
    (hgram : PositiveGelfandTsetlinFischerGram (n := n) lam mu h)
    (hfinite : FiniteInterlacing (n + 1) lam mu)
    (hlast : lam (Fin.last (r + 1)) = 0)
    (p q : HarmonicYoungSpace (n := n) mu) :
    (gtAxisCompressedCharacteristicMinor lam mu h hgram p q).eval
        (-(wallShift (n + 1) (r + 1))) =
      (gtChannelCharacteristicPolynomial (n + 1) lam).derivative.eval
          (-(wallShift (n + 1) (r + 1))) *
        gtAxisCompressedSignedProjectorCoefficient
          lam mu h hgram p q (Fin.last (r + 1), false) := by
  simpa [signedNode_last_false_eq_neg_wallShift lam hlast] using
    gtAxisCompressedCharacteristicMinor_eval_signedNode
      lam mu h hgram hfinite p q (Fin.last (r + 1), false)

theorem gtAxisCompressedCharacteristicMinor_eval_neg_wallShift_eq_zero_iff
    {r n : ℕ} (lam : Fin (r + 2) → ℕ)
    (mu : Fin (r + 1) → ℕ) (h : Interlaces lam mu)
    (hgram : PositiveGelfandTsetlinFischerGram (n := n) lam mu h)
    (hfinite : FiniteInterlacing (n + 1) lam mu)
    (hlast : lam (Fin.last (r + 1)) = 0)
    (p q : HarmonicYoungSpace (n := n) mu) :
    (gtAxisCompressedCharacteristicMinor lam mu h hgram p q).eval
        (-(wallShift (n + 1) (r + 1))) = 0 ↔
      gtAxisCompressedSignedProjectorCoefficient
        lam mu h hgram p q (Fin.last (r + 1), false) = 0 := by
  rw [gtAxisCompressedCharacteristicMinor_eval_neg_wallShift
    lam mu h hgram hfinite hlast p q, mul_eq_zero]
  have hderivative :
      (gtChannelCharacteristicPolynomial (n + 1) lam).derivative.eval
          (-(wallShift (n + 1) (r + 1))) ≠ 0 := by
    simpa [signedNode_last_false_eq_neg_wallShift lam hlast] using
      (FiniteInterlacing.gtChannelCharacteristic_derivative_eval_ne_zero
        hfinite (Fin.last (r + 1)) false)
  simp [hderivative]

theorem gtAxisCompressedCharacteristicMinor_eval_neg_wallShift_eq_zero
    {r n : ℕ} (lam : Fin (r + 2) → ℕ)
    (mu : Fin (r + 1) → ℕ) (h : Interlaces lam mu)
    (hgram : PositiveGelfandTsetlinFischerGram (n := n) lam mu h)
    (hfinite : FiniteInterlacing (n + 1) lam mu)
    (hlast : lam (Fin.last (r + 1)) = 0)
    (p q : HarmonicYoungSpace (n := n) mu)
    (hforbidden : gtAxisCompressedSignedProjectorCoefficient
      lam mu h hgram p q (Fin.last (r + 1), false) = 0) :
    (gtAxisCompressedCharacteristicMinor lam mu h hgram p q).eval
      (-(wallShift (n + 1) (r + 1))) = 0 :=
  (gtAxisCompressedCharacteristicMinor_eval_neg_wallShift_eq_zero_iff
    lam mu h hgram hfinite hlast p q).2 hforbidden

theorem gtAxisCompressedCharacteristicMinor_eval_neg_wallShift_eq_zero_of_last_eq_zero
    {r n : ℕ} (lam : Fin (r + 2) → ℕ)
    (mu : Fin (r + 1) → ℕ) (h : Interlaces lam mu)
    (hgram : PositiveGelfandTsetlinFischerGram (n := n) lam mu h)
    (hfinite : FiniteInterlacing (n + 1) lam mu)
    (hlast : lam (Fin.last (r + 1)) = 0)
    (p q : HarmonicYoungSpace (n := n) mu) :
    (gtAxisCompressedCharacteristicMinor lam mu h hgram p q).eval
      (-(wallShift (n + 1) (r + 1))) = 0 := by
  apply gtAxisCompressedCharacteristicMinor_eval_neg_wallShift_eq_zero
    lam mu h hgram hfinite hlast p q
  exact gtAxisCompressedSignedProjectorCoefficient_last_false_eq_zero
    hfinite.1 lam mu h hgram h.antitone_ambient hlast hfinite p q

end AllRankGTAbsentWallCharacteristicFactor

end

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 500000

open scoped BigOperators InnerProductSpace TensorProduct

namespace AllRankGTPhysicalInvalidRowProjectorVanishing

open MetricCodes.Spherical.HigherChannel
open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankCartanCharacteristicInterpolation
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGelfandTsetlinCanonicalFibre
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTAbsentSignedProjectorOnRetainedSpan
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTAppendedPieriPhysicalAxisOrthogonality
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTCompressedResolvent
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTAxisCompressedCharacteristicMinor
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTIllegalStabilizerIntertwiner
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTInvalidNonterminalProjectorVanishing
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTInvalidRowCharacteristicMinorVanishing
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTNoninterlacingTensorChannelAxisOrthogonality
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTRelativeCasimirProjector
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTRelativeCasimirZeroRowTransport
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTTransportedPieriOrthogonality
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankPaddedLowerClebschIntertwining
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankZeroRowTensorCasimirConjugacy
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRankBranching
open MetricCodes.Spherical.HigherHarmonicYoung.ClebschRotation
open MetricCodes.Spherical.HigherHarmonicYoung.CrossGram
open MetricCodes.Spherical.HigherHarmonicYoung.MixedSignature
open MetricCodes.Spherical.HigherRepresentationGraph
open MetricCodes.Spherical.HigherYoungAllRankGTAppendedRowLegality
open MetricCodes.Spherical.HigherYoungAllRankGTArrowheadSchurComplement
open MetricCodes.Spherical.HigherYoungAllRankGTAxisTensorRotationIntertwining
open MetricCodes.Spherical.HigherYoungAllRankOrthogonalTensorPieriActualChannels
open MetricCodes.Spherical.HigherYoungAllRankOrthogonalTensorPieriSourceSignatureInjectivity
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankTensorClebschCompleteness
open MetricCodes.Spherical.HigherYoungPenultimateRowProjectedLower
open MetricCodes.Spherical.ThreeRowYoungBranching

theorem interlaces_of_appendZeroWeight
    {r : ℕ} (lam : Fin (r + 2) → ℕ) (mu : Fin (r + 1) → ℕ)
    (h : Interlaces (appendZeroWeight lam) (appendZeroWeight mu)) :
    Interlaces lam mu := by
  intro row
  constructor
  · simpa using (h row.castSucc).1
  · have hcast : row.castSucc.succ = row.succ.castSucc := by
      apply Fin.ext
      rfl
    have hrow := (h row.castSucc).2
    rw [hcast] at hrow
    simpa only [appendZeroWeight_castSucc] using hrow

theorem physicalPaddedPieriChannel_adjoint_canonicalAxis_eq_zero_of_not_interlaces
    {r n : ℕ} (lam : Fin (r + 2) → ℕ)
    (mu : Fin (r + 1) → ℕ) (h : Interlaces lam mu)
    (hgram : PositiveGelfandTsetlinFischerGram (n := n) lam mu h)
    (hdom : Antitone lam)
    (hn : 2 * (r + 2) + 5 ≤ n + 1)
    (i : PaddedPieriChannel (appendZeroWeight lam))
    (hbad : ¬ Interlaces (paddedPieriSource (appendZeroWeight lam) i)
      (appendZeroWeight mu))
    (p : HarmonicYoungSpace (n := n) mu) :
    (physicalPaddedPieriChannel (n := n + 1) (by omega) lam
      (appendZeroWeight_antitone lam hdom) i).toLinearMap.adjoint
        (canonicalGelfandTsetlinAxisTensor lam mu h hgram p) = 0 := by
  let hpadded := appendZeroWeight_antitone lam hdom
  let C := (paddedOrthogonalTensorPieriChannel
    (by omega : 2 * (r + 2) + 4 ≤ n + 1)
    (appendZeroWeight lam) hpadded i).toLinearMap
  let A := originalPaddedSelectedAxisTensor lam mu h hgram
  let Z := appendZeroRowIsometryEquiv (n := n) mu
  let W := appendZeroRowIsometryEquiv (n := n) (appendZeroWeight mu)
  let T := zeroRowTensorIsometryEquiv (n := n + 1) lam
  have hcross : C.adjoint.comp A = 0 := by
    apply illegalYoungStabilizerIntertwiner_eq_zero
      (paddedPieriSource (appendZeroWeight lam) i)
      (appendZeroWeight mu) (by omega)
      (paddedPieriSource_antitone (appendZeroWeight lam) i)
      (appendZeroWeight_antitone mu
        (interlaces_antitone_stabilizer h)) hbad
    intro a b
    apply crossGram_intertwines_of_skew C A
      (youngAmbientRotation
        (paddedPieriSource (appendZeroWeight lam) i)
          a.castSucc b.castSucc)
      (youngAmbientRotation (appendZeroWeight (appendZeroWeight mu)) a b)
      (tensorAmbientRotation (appendZeroWeight lam)
        a.castSucc b.castSucc)
      (youngAmbientRotation_adjoint
        (paddedPieriSource (appendZeroWeight lam) i)
          a.castSucc b.castSucc)
      (tensorAmbientRotation_adjoint (appendZeroWeight lam)
        a.castSucc b.castSucc)
    · exact paddedOrthogonalTensorPieriChannel_rotation_intertwine
        (by omega) (appendZeroWeight lam) hpadded i
          a.castSucc b.castSucc
    · exact originalPaddedSelectedAxisTensor_rotation_intertwine
        lam mu h hgram a b
  have hz := LinearMap.congr_fun hcross (W (Z p))
  have hC : C.adjoint (T
      (canonicalGelfandTsetlinAxisTensor lam mu h hgram p)) = 0 := by
    change C.adjoint
      (T (canonicalGelfandTsetlinAxisTensor lam mu h hgram
        (Z.symm (W.symm (W (Z p)))))) = 0 at hz
    simpa using hz
  apply ext_inner_left ℝ
  intro q
  rw [inner_zero_right, LinearMap.adjoint_inner_right]
  change ⟪T.symm (C q),
    canonicalGelfandTsetlinAxisTensor lam mu h hgram p⟫_ℝ = 0
  calc
    ⟪T.symm (C q),
      canonicalGelfandTsetlinAxisTensor lam mu h hgram p⟫_ℝ =
        ⟪canonicalGelfandTsetlinAxisTensor lam mu h hgram p,
          T.symm (C q)⟫_ℝ :=
            real_inner_comm
              (canonicalGelfandTsetlinAxisTensor lam mu h hgram p)
              (T.symm (C q))
    _ = ⟪T (canonicalGelfandTsetlinAxisTensor lam mu h hgram p), C q⟫_ℝ := by
          rw [← T.inner_map_map,
            LinearIsometryEquiv.apply_symm_apply]
    _ = ⟪C.adjoint
        (T (canonicalGelfandTsetlinAxisTensor lam mu h hgram p)), q⟫_ℝ :=
          (LinearMap.adjoint_inner_left C q _).symm
    _ = 0 := by
      rw [hC, young_inner_eq_polynomialInner,
        SpherePacking.Fischer.polynomialInner_comm]
      exact SpherePacking.fischer_polynomialInner_zero_right _ _

theorem canonicalAxis_mem_retainedPhysicalPieriSpan
    {r n : ℕ} (lam : Fin (r + 2) → ℕ)
    (mu : Fin (r + 1) → ℕ) (h : Interlaces lam mu)
    (hgram : PositiveGelfandTsetlinFischerGram (n := n) lam mu h)
    (hdom : Antitone lam)
    (hn : 2 * (r + 2) + 5 ≤ n + 1)
    (p : HarmonicYoungSpace (n := n) mu) :
    canonicalGelfandTsetlinAxisTensor lam mu h hgram p ∈
      ⨆ i : {j : PaddedPieriChannel (appendZeroWeight lam) //
        retainedPaddedPieriChannel lam j},
        LinearMap.range
          (physicalPaddedPieriChannel (n := n + 1) (by omega) lam
            (appendZeroWeight_antitone lam hdom) i.val).toLinearMap := by
  classical
  let hfamily : 2 * (r + 2) + 4 ≤ n + 1 := by omega
  let hpadded := appendZeroWeight_antitone lam hdom
  let A := physicalPaddedPieriChannel hfamily lam hpadded
  apply orthogonalCompleteBranch_mem_selected_iSup A
    (physicalPaddedPieriChannel_inner_eq_zero hfamily lam hpadded)
    (physicalPaddedPieriChannel_finrank hfamily lam hpadded)
    (retainedPaddedPieriChannel lam)
    (canonicalGelfandTsetlinAxisTensor lam mu h hgram p)
  intro i hnot q
  cases i with
  | inl row =>
      change ¬ row.val ≠ Fin.last (r + 2) at hnot
      have hlast : row.val = Fin.last (r + 2) := Classical.byContradiction hnot
      rcases row with ⟨row, hsource⟩
      dsimp at hlast
      subst row
      exact paddedOrthogonalTensorPieriChannel_appended_originalCanonicalAxis_orthogonal
        lam mu h hgram hpadded hsource hn p q
  | inr row =>
      exact (hnot trivial).elim

theorem signedCharacteristicProjector_canonicalAxis_eq_zero_of_matching_noninterlacing
    {r n : ℕ} (lam : Fin (r + 2) → ℕ)
    (mu : Fin (r + 1) → ℕ) (h : Interlaces lam mu)
    (hgram : PositiveGelfandTsetlinFischerGram (n := n) lam mu h)
    (hfinite : FiniteInterlacing (n + 1) lam mu)
    (hn : 2 * (r + 2) + 5 ≤ n + 1)
    (selected : Fin (r + 2) × Bool)
    (hbad : ∀ i : {j : PaddedPieriChannel (appendZeroWeight lam) //
        retainedPaddedPieriChannel lam j},
      retainedPaddedPieriSignedNode lam i = selected →
        ¬ Interlaces (retainedPaddedPieriPhysicalSource lam i) mu)
    (p : HarmonicYoungSpace (n := n) mu) :
    signedCharacteristicProjector (HigherChannel.ambientShift (n + 1) lam)
      (gtRelativeCasimir lam) selected
      (canonicalGelfandTsetlinAxisTensor lam mu h hgram p) = 0 := by
  classical
  let hfamily : 2 * (r + 2) + 4 ≤ n + 1 := by omega
  let hpadded := appendZeroWeight_antitone lam hfinite.antitone_ambient
  let A := physicalPaddedPieriChannel hfamily lam hpadded
  change gtCharacteristicProjector lam selected
    (canonicalGelfandTsetlinAxisTensor lam mu h hgram p) = 0
  apply gtCharacteristicProjector_apply_eq_zero_of_matching_adjoint_zero
    lam mu hfinite (retainedPaddedPieriSignedNode lam)
    (retainedPaddedPieriSignedNode_injective lam)
    (fun i => A i.val)
  · intro i j hij u v
    exact physicalPaddedPieriChannel_inner_eq_zero hfamily lam hpadded
      i.val j.val (fun heq => hij (Subtype.ext heq)) u v
  · intro i q
    exact transportedPaddedPieriChannel_eigen_of_retained
      hfamily lam hpadded i q
  · exact canonicalAxis_mem_retainedPhysicalPieriSpan
      lam mu h hgram hfinite.antitone_ambient hn p
  · intro i hi
    apply physicalPaddedPieriChannel_adjoint_canonicalAxis_eq_zero_of_not_interlaces
      lam mu h hgram hfinite.antitone_ambient hn i.val
    intro hsource
    apply hbad i hi
    apply interlaces_of_appendZeroWeight
      (retainedPaddedPieriPhysicalSource lam i) mu
    rw [← paddedPieriSource_retained_eq_appendZero lam i]
    exact hsource

theorem retainedPhysicalSource_not_interlaces_of_invalid_negative
    {r : ℕ} (lam : Fin (r + 2) → ℕ)
    (mu : Fin (r + 1) → ℕ) (h : Interlaces lam mu)
    (row : Fin (r + 1))
    (hbad : ¬ Interlaces lam (raiseWeight mu row))
    (i : {j : PaddedPieriChannel (appendZeroWeight lam) //
      retainedPaddedPieriChannel lam j})
    (hi : retainedPaddedPieriSignedNode lam i = (row.castSucc, false)) :
    ¬ Interlaces (retainedPaddedPieriPhysicalSource lam i) mu := by
  have hwall : lam row.castSucc = mu row :=
    (not_interlaces_raiseWeight_iff_upperWall lam mu h row).mp hbad
  rcases i with ⟨(actual | actual), hretained⟩
  · have hsign := congrArg Prod.snd hi
    simp [retainedPaddedPieriSignedNode] at hsign
  · have hrow :
        actual.val.castPred (paddedPieriLowerRow_ne_last lam actual) =
          row.castSucc := congrArg Prod.fst hi
    change ¬ Interlaces
      (loweredInternalYoungWeight lam
        (actual.val.castPred (paddedPieriLowerRow_ne_last lam actual))) mu
    rw [hrow]
    apply not_interlaces_lowerAmbient_of_upperWall lam mu row hwall
    have hcast : actual.val = row.castSucc.castSucc := by
      calc
        actual.val =
            (actual.val.castPred
              (paddedPieriLowerRow_ne_last lam actual)).castSucc :=
                (Fin.castSucc_castPred _ _).symm
        _ = row.castSucc.castSucc := congrArg Fin.castSucc hrow
    simpa [hcast] using actual.property.1

theorem retainedPhysicalSource_not_interlaces_of_invalid_positive
    {r : ℕ} (lam : Fin (r + 2) → ℕ)
    (mu : Fin (r + 1) → ℕ) (h : Interlaces lam mu)
    (row : Fin (r + 1))
    (hbad : mu row = 0 ∨
      ¬ Interlaces lam (loweredInternalYoungWeight mu row))
    (i : {j : PaddedPieriChannel (appendZeroWeight lam) //
      retainedPaddedPieriChannel lam j})
    (hi : retainedPaddedPieriSignedNode lam i = (row.succ, true)) :
    ¬ Interlaces (retainedPaddedPieriPhysicalSource lam i) mu := by
  have hwall : lam row.succ = mu row :=
    lowerWall_of_invalid_lower_stabilizer lam mu h row hbad
  rcases i with ⟨(actual | actual), hretained⟩
  · have hrow : actual.val.castPred hretained = row.succ :=
      congrArg Prod.fst hi
    change ¬ Interlaces
      (raiseWeight lam (actual.val.castPred hretained)) mu
    rw [hrow]
    exact not_interlaces_raiseAmbient_of_lowerWall lam mu row hwall
  · have hsign := congrArg Prod.snd hi
    simp [retainedPaddedPieriSignedNode] at hsign

theorem signedCharacteristicProjector_canonicalAxis_invalid_negative_eq_zero
    {r n : ℕ} (lam : Fin (r + 2) → ℕ)
    (mu : Fin (r + 1) → ℕ) (h : Interlaces lam mu)
    (hgram : PositiveGelfandTsetlinFischerGram (n := n) lam mu h)
    (hfinite : FiniteInterlacing (n + 1) lam mu)
    (hn : 2 * (r + 2) + 5 ≤ n + 1)
    (row : Fin (r + 1))
    (hbad : ¬ Interlaces lam (raiseWeight mu row))
    (p : HarmonicYoungSpace (n := n) mu) :
    signedCharacteristicProjector (HigherChannel.ambientShift (n + 1) lam)
      (gtRelativeCasimir lam) (row.castSucc, false)
      (canonicalGelfandTsetlinAxisTensor lam mu h hgram p) = 0 := by
  apply signedCharacteristicProjector_canonicalAxis_eq_zero_of_matching_noninterlacing
    lam mu h hgram hfinite hn (row.castSucc, false) _ p
  intro i hi
  exact retainedPhysicalSource_not_interlaces_of_invalid_negative
    lam mu h row hbad i hi

theorem signedCharacteristicProjector_canonicalAxis_invalid_positive_eq_zero
    {r n : ℕ} (lam : Fin (r + 2) → ℕ)
    (mu : Fin (r + 1) → ℕ) (h : Interlaces lam mu)
    (hgram : PositiveGelfandTsetlinFischerGram (n := n) lam mu h)
    (hfinite : FiniteInterlacing (n + 1) lam mu)
    (hn : 2 * (r + 2) + 5 ≤ n + 1)
    (row : Fin (r + 1))
    (hbad : mu row = 0 ∨
      ¬ Interlaces lam (loweredInternalYoungWeight mu row))
    (p : HarmonicYoungSpace (n := n) mu) :
    signedCharacteristicProjector (HigherChannel.ambientShift (n + 1) lam)
      (gtRelativeCasimir lam) (row.succ, true)
      (canonicalGelfandTsetlinAxisTensor lam mu h hgram p) = 0 := by
  apply signedCharacteristicProjector_canonicalAxis_eq_zero_of_matching_noninterlacing
    lam mu h hgram hfinite hn (row.succ, true) _ p
  intro i hi
  exact retainedPhysicalSource_not_interlaces_of_invalid_positive
    lam mu h row hbad i hi

theorem gtAxisCompressedSignedProjectorCoefficient_invalid_negative_eq_zero
    {r n : ℕ} (lam : Fin (r + 2) → ℕ)
    (mu : Fin (r + 1) → ℕ) (h : Interlaces lam mu)
    (hgram : PositiveGelfandTsetlinFischerGram (n := n) lam mu h)
    (hfinite : FiniteInterlacing (n + 1) lam mu)
    (hn : 2 * (r + 2) + 5 ≤ n + 1)
    (row : Fin (r + 1))
    (hbad : ¬ Interlaces lam (raiseWeight mu row))
    (p q : HarmonicYoungSpace (n := n) mu) :
    gtAxisCompressedSignedProjectorCoefficient lam mu h hgram p q
      (row.castSucc, false) = 0 := by
  unfold gtAxisCompressedSignedProjectorCoefficient
  rw [signedCharacteristicProjector_canonicalAxis_invalid_negative_eq_zero
    lam mu h hgram hfinite hn row hbad q, inner_zero_right]

theorem gtAxisCompressedSignedProjectorCoefficient_invalid_positive_eq_zero
    {r n : ℕ} (lam : Fin (r + 2) → ℕ)
    (mu : Fin (r + 1) → ℕ) (h : Interlaces lam mu)
    (hgram : PositiveGelfandTsetlinFischerGram (n := n) lam mu h)
    (hfinite : FiniteInterlacing (n + 1) lam mu)
    (hn : 2 * (r + 2) + 5 ≤ n + 1)
    (row : Fin (r + 1))
    (hbad : mu row = 0 ∨
      ¬ Interlaces lam (loweredInternalYoungWeight mu row))
    (p q : HarmonicYoungSpace (n := n) mu) :
    gtAxisCompressedSignedProjectorCoefficient lam mu h hgram p q
      (row.succ, true) = 0 := by
  unfold gtAxisCompressedSignedProjectorCoefficient
  rw [signedCharacteristicProjector_canonicalAxis_invalid_positive_eq_zero
    lam mu h hgram hfinite hn row hbad q, inner_zero_right]

theorem gtAxisCompressedCharacteristicMinor_eval_negativeStabilizerNode_eq_zero_of_invalid
    {r n : ℕ} (lam : Fin (r + 2) → ℕ)
    (mu : Fin (r + 1) → ℕ) (h : Interlaces lam mu)
    (hgram : PositiveGelfandTsetlinFischerGram (n := n) lam mu h)
    (hfinite : FiniteInterlacing (n + 1) lam mu)
    (hn : 2 * (r + 2) + 5 ≤ n + 1)
    (row : Fin (r + 1))
    (hbad : ¬ Interlaces lam (raiseWeight mu row))
    (p q : HarmonicYoungSpace (n := n) mu) :
    (gtAxisCompressedCharacteristicMinor lam mu h hgram p q).eval
        (gtStabilizerArrowheadNode
          (wallShift (n + 1) (r + 1))
          (HigherChannel.stabilizerShift (n + 1) mu) (.inr (row, false))) = 0 :=
  gtAxisCompressedCharacteristicMinor_eval_negativeStabilizerNode_eq_zero
    lam mu h hgram hfinite row hbad p q
    (gtAxisCompressedSignedProjectorCoefficient_invalid_negative_eq_zero
      lam mu h hgram hfinite hn row hbad p q)

theorem gtAxisCompressedCharacteristicMinor_eval_positiveStabilizerNode_eq_zero_of_invalid
    {r n : ℕ} (lam : Fin (r + 2) → ℕ)
    (mu : Fin (r + 1) → ℕ) (h : Interlaces lam mu)
    (hgram : PositiveGelfandTsetlinFischerGram (n := n) lam mu h)
    (hfinite : FiniteInterlacing (n + 1) lam mu)
    (hn : 2 * (r + 2) + 5 ≤ n + 1)
    (row : Fin (r + 1))
    (hbad : mu row = 0 ∨
      ¬ Interlaces lam (loweredInternalYoungWeight mu row))
    (p q : HarmonicYoungSpace (n := n) mu) :
    (gtAxisCompressedCharacteristicMinor lam mu h hgram p q).eval
        (gtStabilizerArrowheadNode
          (wallShift (n + 1) (r + 1))
          (HigherChannel.stabilizerShift (n + 1) mu) (.inr (row, true))) = 0 :=
  gtAxisCompressedCharacteristicMinor_eval_positiveStabilizerNode_eq_zero
    lam mu h hgram hfinite row hbad p q
    (gtAxisCompressedSignedProjectorCoefficient_invalid_positive_eq_zero
      lam mu h hgram hfinite hn row hbad p q)

end AllRankGTPhysicalInvalidRowProjectorVanishing

end

noncomputable section

set_option autoImplicit false

open scoped BigOperators InnerProductSpace

namespace AllRankGTTransverseCharacteristicDeterminant

open MetricCodes.Spherical.HigherChannel
open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGelfandTsetlinCanonicalFibre
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTAxisCompressedCharacteristicMinor
open MetricCodes.Spherical.HigherRepresentationGraph (Interlaces)
open MetricCodes.Spherical.HigherYoungAllRankGTArrowheadSchurComplement

theorem nodal_erase_coeff_card_pred
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (nodes : ι → ℝ) (i : ι) :
    (Lagrange.nodal (Finset.univ.erase i) nodes).coeff
      (Fintype.card ι - 1) = 1 := by
  have h := (Lagrange.nodal_monic
    (s := Finset.univ.erase i) (v := nodes)).leadingCoeff
  rw [Polynomial.leadingCoeff, Lagrange.natDegree_nodal] at h
  simpa [Finset.card_erase_of_mem (Finset.mem_univ i)] using h

theorem gtAxisCompressedCharacteristicMinor_coeff_card_pred
    {r n : ℕ} (lam : Fin (r + 2) → ℕ)
    (mu : Fin (r + 1) → ℕ) (h : Interlaces lam mu)
    (hgram : PositiveGelfandTsetlinFischerGram (n := n) lam mu h)
    (hfinite : FiniteInterlacing (n + 1) lam mu)
    (p q : HarmonicYoungSpace (n := n) mu) :
    (gtAxisCompressedCharacteristicMinor lam mu h hgram p q).coeff
      (Fintype.card (Fin (r + 2) × Bool) - 1) =
      ⟪p, q⟫_ℝ := by
  rw [gtAxisCompressedCharacteristicMinor_eq_sum_nodal_erase
    lam mu h hgram hfinite p q, Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_C_mul,
    nodal_erase_coeff_card_pred
      (signedNode (ambientShift (n + 1) lam)), mul_one]
  exact sum_gtAxisCompressedSignedProjectorCoefficient
    lam mu h hgram hfinite p q

theorem polynomial_eq_C_mul_nodal_of_roots_and_topCoeff
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (nodes : ι → ℝ) (hinj : Function.Injective nodes)
    (P : Polynomial ℝ) (c : ℝ)
    (hdeg : P.degree < Fintype.card ι + 1)
    (hcoeff : P.coeff (Fintype.card ι) = c)
    (hroot : ∀ i : ι, P.eval (nodes i) = 0) :
    P = Polynomial.C c * Lagrange.nodal Finset.univ nodes := by
  classical
  let Q : Polynomial ℝ :=
    P - Polynomial.C c * Lagrange.nodal Finset.univ nodes
  have hqdeg : Q.degree < Fintype.card ι := by
    rw [Polynomial.degree_lt_iff_coeff_zero]
    intro k hk
    unfold Q
    rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul]
    by_cases heq : k = Fintype.card ι
    · subst k
      rw [hcoeff]
      have hmonic := (Lagrange.nodal_monic
        (s := Finset.univ) (v := nodes)).leadingCoeff
      rw [Polynomial.leadingCoeff, Lagrange.natDegree_nodal] at hmonic
      simp only [Finset.card_univ] at hmonic
      rw [hmonic]
      ring
    · have hstrict : Fintype.card ι < k := lt_of_le_of_ne hk (Ne.symm heq)
      have hpzero : P.coeff k = 0 := by
        apply Polynomial.coeff_eq_zero_of_degree_lt
        exact hdeg.trans_le (by exact_mod_cast hstrict)
      have hnzero :
          (Lagrange.nodal (Finset.univ : Finset ι) nodes).coeff k = 0 := by
        apply Polynomial.coeff_eq_zero_of_degree_lt
        rw [Lagrange.degree_nodal]
        exact_mod_cast hstrict
      rw [hpzero, hnzero, mul_zero, sub_zero]
  have hqzero : Q = 0 :=
    Polynomial.eq_zero_of_degree_lt_of_eval_index_eq_zero
      (Finset.univ : Finset ι) hinj.injOn hqdeg (by
        intro i _
        simp [Q, hroot i, Lagrange.eval_nodal_at_node
          (Finset.mem_univ i)])
  exact sub_eq_zero.mp hqzero

theorem gtStabilizerArrowheadNode_injective_of_gap
    {r : ℕ} (rho : ℝ) (M : Fin r → ℝ)
    (hrho : 0 < rho)
    (hgap : ∀ i : Fin r, rho + 1 / 2 ≤ M i)
    (hinj : Function.Injective M) :
    Function.Injective (gtStabilizerArrowheadNode rho M) := by
  intro x y hxy
  cases x with
  | inl x =>
      cases y with
      | inl y => cases x; cases y; rfl
      | inr y =>
          rcases y with ⟨j, b⟩
          cases b <;>
            simp only [gtStabilizerArrowheadNode] at hxy <;>
            linarith [hgap j]
  | inr x =>
      rcases x with ⟨i, a⟩
      cases y with
      | inl y =>
          cases a <;>
            simp only [gtStabilizerArrowheadNode] at hxy <;>
            linarith [hgap i]
      | inr y =>
          rcases y with ⟨j, b⟩
          cases a <;> cases b
          · have heq : M i = M j := by
              simp only [gtStabilizerArrowheadNode] at hxy
              linarith
            have hij := hinj heq
            subst j
            rfl
          · simp only [gtStabilizerArrowheadNode] at hxy
            linarith [hgap i, hgap j]
          · simp only [gtStabilizerArrowheadNode] at hxy
            linarith [hgap i, hgap j]
          · have heq : M i = M j := by
              simp only [gtStabilizerArrowheadNode] at hxy
              linarith
            have hij := hinj heq
            subst j
            rfl

theorem gtStabilizerArrowheadNode_injective_of_interlacing
    {r n : ℕ} {lam : Fin (r + 2) → ℕ}
    {mu : Fin (r + 1) → ℕ}
    (h : FiniteInterlacing (n + 1) lam mu) :
    Function.Injective
      (gtStabilizerArrowheadNode
        (wallShift (n + 1) (r + 1))
        (stabilizerShift (n + 1) mu)) := by
  apply gtStabilizerArrowheadNode_injective_of_gap
    (wallShift (n + 1) (r + 1))
    (stabilizerShift (n + 1) mu) h.wallShift_pos
  · intro i
    unfold stabilizerShift wallShift
    have hi : i.val ≤ r := by have := i.isLt; omega
    have hireal : (i.val : ℝ) ≤ r := by exact_mod_cast hi
    have hmu : (0 : ℝ) ≤ mu i := Nat.cast_nonneg _
    push_cast
    linarith
  · have hanti : Antitone mu := by
      apply Fin.antitone_iff_succ_le.mpr
      intro i
      exact (h.2 i.succ).1.trans (by
        simpa using (h.2 i.castSucc).2)
    have hstrict : StrictAnti (stabilizerShift (n + 1) mu) := by
      apply Fin.strictAnti_iff_succ_lt.mpr
      intro i
      have hm := hanti (Fin.castSucc_le_succ i)
      unfold stabilizerShift
      simp only [Fin.val_castSucc, Fin.val_succ]
      have hmreal : (mu i.succ : ℝ) ≤ (mu i.castSucc : ℝ) := by
        exact_mod_cast hm
      push_cast
      linarith
    exact hstrict.injective

theorem gtAxisCompressedCharacteristicMinor_eq_stabilizerArrowheadMinor_of_roots
    {r n : ℕ} (lam : Fin (r + 2) → ℕ)
    (mu : Fin (r + 1) → ℕ) (h : Interlaces lam mu)
    (hgram : PositiveGelfandTsetlinFischerGram (n := n) lam mu h)
    (hfinite : FiniteInterlacing (n + 1) lam mu)
    (p q : HarmonicYoungSpace (n := n) mu)
    (hroot : ∀ j : Unit ⊕ (Fin (r + 1) × Bool),
      (gtAxisCompressedCharacteristicMinor lam mu h hgram p q).eval
        (gtStabilizerArrowheadNode
          (wallShift (n + 1) (r + 1))
          (stabilizerShift (n + 1) mu) j) = 0) :
    gtAxisCompressedCharacteristicMinor lam mu h hgram p q =
      Polynomial.C ⟪p, q⟫_ℝ *
        gtStabilizerArrowheadMinor
          (wallShift (n + 1) (r + 1))
          (stabilizerShift (n + 1) mu) := by
  unfold gtStabilizerArrowheadMinor
  apply polynomial_eq_C_mul_nodal_of_roots_and_topCoeff
    (gtStabilizerArrowheadNode
      (wallShift (n + 1) (r + 1))
      (stabilizerShift (n + 1) mu))
    (gtStabilizerArrowheadNode_injective_of_interlacing hfinite)
  · have hdegree := gtAxisCompressedCharacteristicMinor_degree_lt
      lam mu h hgram hfinite p q
    convert hdegree using 1 <;>
      simp [Fintype.card_sum, Fintype.card_prod,
        Fintype.card_fin, Fintype.card_bool] <;> push_cast <;> ring
  · convert gtAxisCompressedCharacteristicMinor_coeff_card_pred
      lam mu h hgram hfinite p q using 2 <;>
      simp [Fintype.card_sum, Fintype.card_prod,
        Fintype.card_fin, Fintype.card_bool] <;> omega
  · exact hroot

theorem gtAxisCompressedCharacteristicMinor_eq_channelNumerator_of_roots
    {r n : ℕ} (lam : Fin (r + 2) → ℕ)
    (mu : Fin (r + 1) → ℕ) (h : Interlaces lam mu)
    (hgram : PositiveGelfandTsetlinFischerGram (n := n) lam mu h)
    (hfinite : FiniteInterlacing (n + 1) lam mu)
    (p q : HarmonicYoungSpace (n := n) mu)
    (hroot : ∀ j : Unit ⊕ (Fin (r + 1) × Bool),
      (gtAxisCompressedCharacteristicMinor lam mu h hgram p q).eval
        (gtStabilizerArrowheadNode
          (wallShift (n + 1) (r + 1))
          (stabilizerShift (n + 1) mu) j) = 0) :
    gtAxisCompressedCharacteristicMinor lam mu h hgram p q =
      Polynomial.C ⟪p, q⟫_ℝ *
        channelNumeratorPolynomial
          (wallShift (n + 1) (r + 1))
          (stabilizerShift (n + 1) mu) := by
  rw [← gtStabilizerArrowheadMinor_eq_channelNumerator]
  exact gtAxisCompressedCharacteristicMinor_eq_stabilizerArrowheadMinor_of_roots
    lam mu h hgram hfinite p q hroot

end AllRankGTTransverseCharacteristicDeterminant

end

noncomputable section

set_option autoImplicit false

open scoped InnerProductSpace

namespace AllRankGTCharacteristicMinorOfValidRoots

open MetricCodes.Spherical.HigherChannel
open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGelfandTsetlinCanonicalFibre
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTAxisCompressedCharacteristicMinor
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTPhysicalInvalidRowProjectorVanishing
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTTransverseCharacteristicDeterminant
open MetricCodes.Spherical.HigherRepresentationGraph (Interlaces)
open MetricCodes.Spherical.HigherYoungAllRankGTArrowheadSchurComplement
open MetricCodes.Spherical.HigherYoungPenultimateRowProjectedLower

theorem gtAxisCompressedCharacteristicMinor_eq_channelNumerator_of_validRoots
    {r n : ℕ} (lam : Fin (r + 2) → ℕ)
    (mu : Fin (r + 1) → ℕ) (h : Interlaces lam mu)
    (hgram : PositiveGelfandTsetlinFischerGram (n := n) lam mu h)
    (hfinite : FiniteInterlacing (n + 1) lam mu)
    (hn : 2 * (r + 2) + 5 ≤ n + 1)
    (p q : HarmonicYoungSpace (n := n) mu)
    (hwall : (gtAxisCompressedCharacteristicMinor lam mu h hgram p q).eval
      (-(wallShift (n + 1) (r + 1))) = 0)
    (hnegative : ∀ row : Fin (r + 1),
      Interlaces lam (raiseWeight mu row) →
        (gtAxisCompressedCharacteristicMinor lam mu h hgram p q).eval
          (gtStabilizerArrowheadNode (wallShift (n + 1) (r + 1))
            (HigherChannel.stabilizerShift (n + 1) mu)
              (.inr (row, false))) = 0)
    (hpositive : ∀ row : Fin (r + 1), 0 < mu row →
      Interlaces lam (loweredInternalYoungWeight mu row) →
        (gtAxisCompressedCharacteristicMinor lam mu h hgram p q).eval
          (gtStabilizerArrowheadNode (wallShift (n + 1) (r + 1))
            (HigherChannel.stabilizerShift (n + 1) mu)
              (.inr (row, true))) = 0) :
    gtAxisCompressedCharacteristicMinor lam mu h hgram p q =
      Polynomial.C ⟪p, q⟫_ℝ *
        channelNumeratorPolynomial (wallShift (n + 1) (r + 1))
          (HigherChannel.stabilizerShift (n + 1) mu) := by
  apply gtAxisCompressedCharacteristicMinor_eq_channelNumerator_of_roots
    lam mu h hgram hfinite p q
  intro node
  cases node with
  | inl wall =>
      cases wall
      exact hwall
  | inr signed =>
      rcases signed with ⟨row, sign⟩
      cases sign with
      | false =>
          by_cases hvalid : Interlaces lam (raiseWeight mu row)
          · exact hnegative row hvalid
          · exact
              gtAxisCompressedCharacteristicMinor_eval_negativeStabilizerNode_eq_zero_of_invalid
                lam mu h hgram hfinite hn row hvalid p q
      | true =>
          by_cases hzero : mu row = 0
          · exact
              gtAxisCompressedCharacteristicMinor_eval_positiveStabilizerNode_eq_zero_of_invalid
                lam mu h hgram hfinite hn row (.inl hzero) p q
          · by_cases hvalid :
              Interlaces lam (loweredInternalYoungWeight mu row)
            · exact hpositive row (Nat.pos_of_ne_zero hzero) hvalid
            · exact
                gtAxisCompressedCharacteristicMinor_eval_positiveStabilizerNode_eq_zero_of_invalid
                  lam mu h hgram hfinite hn row (.inr hvalid) p q

end AllRankGTCharacteristicMinorOfValidRoots

end

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 2500000

open scoped BigOperators TensorProduct

namespace AllRankGTStabilizerCasimirShift

open MetricCodes.Spherical.HigherChannel
open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTRelativeCasimirProjector
open MetricCodes.Spherical.HigherHarmonicYoung.MixedSignature
open MetricCodes.Spherical.HigherYoungAllRankGTArrowheadSchurComplement

theorem stabilizerShift_succ_eq_ambientShift {r n : ℕ}
    (mu : Fin (r + 1) → ℕ) (row : Fin (r + 1)) :
    stabilizerShift (n + 1) mu row = ambientShift n mu row := by
  simp only [stabilizerShift, ambientShift, Nat.cast_add, Nat.cast_one]
  ring

theorem gtStabilizerCasimir_raiseBranch_eigenvalue {r n : ℕ}
    (mu : Fin (r + 1) → ℕ) (row : Fin (r + 1)) :
    (allRankCasimirEigenvalue n mu -
      allRankCasimirEigenvalue n (raiseWeight mu row)) / 2 =
      -stabilizerShift (n + 1) mu row - 1 / 2 := by
  have h := gtRelativeCasimir_raise_eigenvalue (n := n) mu row
  rw [← stabilizerShift_succ_eq_ambientShift] at h
  linarith

theorem gtStabilizerCasimir_lowerBranch_eigenvalue {r n : ℕ}
    (mu nu : Fin (r + 1) → ℕ) (row : Fin (r + 1))
    (hnu : mu = raiseWeight nu row) :
    (allRankCasimirEigenvalue n mu -
      allRankCasimirEigenvalue n nu) / 2 =
      stabilizerShift (n + 1) mu row - 1 / 2 := by
  have h := gtRelativeCasimir_lower_eigenvalue
    (n := n) mu nu row hnu
  rw [← stabilizerShift_succ_eq_ambientShift] at h
  linarith

theorem gtStabilizerRelativeCasimir_raiseTarget_eigenvalue {r n : ℕ}
    (mu : Fin (r + 1) → ℕ) (row : Fin (r + 1)) :
    (allRankCasimirEigenvalue n mu -
      allRankCasimirEigenvalue n (raiseWeight mu row) - 1) / 2 =
      -stabilizerShift (n + 1) mu row - 1 := by
  have h := gtStabilizerCasimir_raiseBranch_eigenvalue (n := n) mu row
  linarith

theorem gtStabilizerRelativeCasimir_lowerTarget_eigenvalue {r n : ℕ}
    (mu nu : Fin (r + 1) → ℕ) (row : Fin (r + 1))
    (hnu : mu = raiseWeight nu row) :
    (allRankCasimirEigenvalue n mu -
      allRankCasimirEigenvalue n nu - 1) / 2 =
      stabilizerShift (n + 1) mu row - 1 := by
  have h := gtStabilizerCasimir_lowerBranch_eigenvalue
    (n := n) mu nu row hnu
  linarith

def gtStabilizerShiftedRelativeCasimir {r n : ℕ}
    (nu : Fin (r + 1) → ℕ) :
    Module.End ℝ (SpherePacking.Euclidean n ⊗[ℝ]
      HarmonicYoungSpace (n := n) nu) :=
  gtRelativeCasimir nu + (1 / 2 : ℝ) • LinearMap.id

theorem gtStabilizerShiftedRelativeCasimir_raiseTarget_channel
    {r n : ℕ} (mu : Fin (r + 1) → ℕ) (row : Fin (r + 1))
    (A : HarmonicYoungSpace (n := n) mu →ₗ[ℝ]
      (SpherePacking.Euclidean n ⊗[ℝ]
        HarmonicYoungSpace (n := n) (raiseWeight mu row)))
    (hA : ∀ a b : Fin n,
      A.comp (youngAmbientRotation mu a b) =
        (ClebschRotation.tensorAmbientRotation
          (raiseWeight mu row) a b).comp A)
    (p : HarmonicYoungSpace (n := n) mu) :
    gtStabilizerShiftedRelativeCasimir (raiseWeight mu row) (A p) =
      gtStabilizerArrowheadNode (wallShift (n + 1) (r + 1))
        (stabilizerShift (n + 1) mu) (.inr (row, false)) • A p := by
  simp only [gtStabilizerShiftedRelativeCasimir, LinearMap.add_apply,
    LinearMap.smul_apply, LinearMap.id_apply,
    gtStabilizerArrowheadNode_neg]
  rw [gtRelativeCasimir_channel mu (raiseWeight mu row) A hA,
    gtStabilizerRelativeCasimir_raiseTarget_eigenvalue]
  rw [← add_smul]
  congr 1
  ring

theorem gtStabilizerShiftedRelativeCasimir_lowerTarget_channel
    {r n : ℕ} (mu nu : Fin (r + 1) → ℕ)
    (row : Fin (r + 1)) (hnu : mu = raiseWeight nu row)
    (A : HarmonicYoungSpace (n := n) mu →ₗ[ℝ]
      (SpherePacking.Euclidean n ⊗[ℝ]
        HarmonicYoungSpace (n := n) nu))
    (hA : ∀ a b : Fin n,
      A.comp (youngAmbientRotation mu a b) =
        (ClebschRotation.tensorAmbientRotation nu a b).comp A)
    (p : HarmonicYoungSpace (n := n) mu) :
    gtStabilizerShiftedRelativeCasimir nu (A p) =
      gtStabilizerArrowheadNode (wallShift (n + 1) (r + 1))
        (stabilizerShift (n + 1) mu) (.inr (row, true)) • A p := by
  simp only [gtStabilizerShiftedRelativeCasimir, LinearMap.add_apply,
    LinearMap.smul_apply, LinearMap.id_apply,
    gtStabilizerArrowheadNode_pos]
  rw [gtRelativeCasimir_channel mu nu A hA,
    gtStabilizerRelativeCasimir_lowerTarget_eigenvalue
      mu nu row hnu]
  rw [← add_smul]
  congr 1
  ring

end AllRankGTStabilizerCasimirShift

end

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 2400000

open scoped BigOperators InnerProductSpace TensorProduct

namespace AllRankGTTransverseCasimirEmbedding

open MetricCodes.Spherical.HigherChannel
open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGelfandTsetlinCanonicalFibre
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTCompressedResolvent
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTRelativeCasimirProjector
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTStabilizerCasimirShift
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRowMickelssonWeightHomogeneity
open MetricCodes.Spherical.HigherHarmonicYoung.ClebschRotation
open MetricCodes.Spherical.HigherHarmonicYoung.MixedSignature
open MetricCodes.Spherical.HigherRepresentationGraph
open MetricCodes.Spherical.HigherYoungAllRankGTArrowheadSchurComplement

def gtTransverseEuclidean (n : ℕ) :
    SpherePacking.Euclidean n →ₗ[ℝ] SpherePacking.Euclidean (n + 1) where
  toFun x := WithLp.toLp 2 (Fin.snoc (WithLp.ofLp x) 0)
  map_add' x y := by
    ext i
    induction i using Fin.lastCases with
    | last => simp
    | cast j => simp
  map_smul' c x := by
    ext i
    induction i using Fin.lastCases with
    | last => simp
    | cast j => simp

@[simp] theorem gtTransverseEuclidean_castSucc
    (n : ℕ) (x : SpherePacking.Euclidean n) (i : Fin n) :
    gtTransverseEuclidean n x i.castSucc = x i := by
  simp [gtTransverseEuclidean]

@[simp] theorem gtTransverseEuclidean_last
    (n : ℕ) (x : SpherePacking.Euclidean n) :
    gtTransverseEuclidean n x (Fin.last n) = 0 := by
  simp [gtTransverseEuclidean]

theorem gtTransverseEuclidean_inner
    (n : ℕ) (x y : SpherePacking.Euclidean n) :
    ⟪gtTransverseEuclidean n x, gtTransverseEuclidean n y⟫_ℝ =
      ⟪x, y⟫_ℝ := by
  rw [PiLp.inner_apply, Fin.sum_univ_castSucc]
  simp [PiLp.inner_apply]

def gtTransverseEuclideanIsometry (n : ℕ) :
    SpherePacking.Euclidean n →ₗᵢ[ℝ] SpherePacking.Euclidean (n + 1) :=
  (gtTransverseEuclidean n).isometryOfInner (gtTransverseEuclidean_inner n)

@[simp] theorem gtTransverseEuclideanIsometry_castSucc
    (n : ℕ) (x : SpherePacking.Euclidean n) (i : Fin n) :
    gtTransverseEuclideanIsometry n x i.castSucc = x i := by
  simp [gtTransverseEuclideanIsometry, gtTransverseEuclidean]

@[simp] theorem gtTransverseEuclideanIsometry_last
    (n : ℕ) (x : SpherePacking.Euclidean n) :
    gtTransverseEuclideanIsometry n x (Fin.last n) = 0 := by
  simp [gtTransverseEuclideanIsometry, gtTransverseEuclidean]

theorem gtTransverseEuclideanIsometry_orthogonal_last
    (n : ℕ) (x : SpherePacking.Euclidean n) :
    ⟪gtTransverseEuclideanIsometry n x,
      EuclideanSpace.basisFun (Fin (n + 1)) ℝ (Fin.last n)⟫_ℝ = 0 := by
  rw [EuclideanSpace.inner_basisFun_real,
    gtTransverseEuclideanIsometry_last]

def gtTransverseTensorEmbedding
    {r n : ℕ} (lam : Fin (r + 2) → ℕ)
    (nu : Fin (r + 1) → ℕ)
    (h : Interlaces lam nu)
    (hgram : PositiveGelfandTsetlinFischerGram (n := n) lam nu h) :
    (SpherePacking.Euclidean n ⊗[ℝ] HarmonicYoungSpace (n := n) nu) →ₗᵢ[ℝ]
      (SpherePacking.Euclidean (n + 1) ⊗[ℝ]
        HarmonicYoungSpace (n := n + 1) lam) :=
  TensorProduct.mapIsometry (gtTransverseEuclideanIsometry n)
    (canonicalGelfandTsetlinFibre lam nu h hgram)

@[simp] theorem gtTransverseTensorEmbedding_tmul
    {r n : ℕ} (lam : Fin (r + 2) → ℕ)
    (nu : Fin (r + 1) → ℕ)
    (h : Interlaces lam nu)
    (hgram : PositiveGelfandTsetlinFischerGram (n := n) lam nu h)
    (v : SpherePacking.Euclidean n)
    (p : HarmonicYoungSpace (n := n) nu) :
    gtTransverseTensorEmbedding lam nu h hgram (v ⊗ₜ[ℝ] p) =
      gtTransverseEuclideanIsometry n v ⊗ₜ[ℝ]
        canonicalGelfandTsetlinFibre lam nu h hgram p := rfl

theorem gtTransverseTensorEmbedding_axis_inner_eq_zero
    {r n : ℕ} (lam : Fin (r + 2) → ℕ)
    (nu mu : Fin (r + 1) → ℕ)
    (hnu : Interlaces lam nu)
    (hnuGram : PositiveGelfandTsetlinFischerGram (n := n) lam nu hnu)
    (hmu : Interlaces lam mu)
    (hmuGram : PositiveGelfandTsetlinFischerGram (n := n) lam mu hmu)
    (x : SpherePacking.Euclidean n ⊗[ℝ]
      HarmonicYoungSpace (n := n) nu)
    (q : HarmonicYoungSpace (n := n) mu) :
    ⟪gtTransverseTensorEmbedding lam nu hnu hnuGram x,
      canonicalGelfandTsetlinAxisTensor lam mu hmu hmuGram q⟫_ℝ = 0 := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul v p =>
      rw [gtTransverseTensorEmbedding_tmul,
        canonicalGelfandTsetlinAxisTensor_apply,
        TensorProduct.inner_tmul,
        gtTransverseEuclideanIsometry_orthogonal_last]
      simp
  | add x y hx hy =>
      rw [map_add, inner_add_left, hx, hy, zero_add]

def gtTransverseNegativeSector
    {r n : ℕ} (lam : Fin (r + 2) → ℕ)
    (mu : Fin (r + 1) → ℕ) (row : Fin (r + 1))
    (hnu : Interlaces lam (raiseWeight mu row))
    (hgram : PositiveGelfandTsetlinFischerGram (n := n)
      lam (raiseWeight mu row) hnu) :
    HarmonicYoungSpace (n := n) mu →ₗ[ℝ]
      (SpherePacking.Euclidean (n + 1) ⊗[ℝ]
        HarmonicYoungSpace (n := n + 1) lam) :=
  (gtTransverseTensorEmbedding lam (raiseWeight mu row)
    hnu hgram).toLinearMap.comp
      (youngClebschRaise (raiseWeight mu row) mu
        (sum_raiseWeight mu row) row)

def gtTransversePositiveSector
    {r n : ℕ} (lam : Fin (r + 2) → ℕ)
    (mu nu : Fin (r + 1) → ℕ) (row : Fin (r + 1))
    (hmu : mu = raiseWeight nu row)
    (hnu : Interlaces lam nu)
    (hgram : PositiveGelfandTsetlinFischerGram (n := n)
      lam nu hnu) :
    HarmonicYoungSpace (n := n) mu →ₗ[ℝ]
      (SpherePacking.Euclidean (n + 1) ⊗[ℝ]
        HarmonicYoungSpace (n := n + 1) lam) :=
  (gtTransverseTensorEmbedding lam nu hnu hgram).toLinearMap.comp
    (youngClebschLower nu mu
      (by rw [hmu]; exact sum_raiseWeight nu row) row)

theorem gtTransverseNegativeSector_axis_inner_eq_zero
    {r n : ℕ} (lam : Fin (r + 2) → ℕ)
    (mu : Fin (r + 1) → ℕ) (row : Fin (r + 1))
    (hnu : Interlaces lam (raiseWeight mu row))
    (hnuGram : PositiveGelfandTsetlinFischerGram (n := n)
      lam (raiseWeight mu row) hnu)
    (hmu : Interlaces lam mu)
    (hmuGram : PositiveGelfandTsetlinFischerGram (n := n) lam mu hmu)
    (p q : HarmonicYoungSpace (n := n) mu) :
    ⟪gtTransverseNegativeSector lam mu row hnu hnuGram p,
      canonicalGelfandTsetlinAxisTensor lam mu hmu hmuGram q⟫_ℝ = 0 := by
  exact gtTransverseTensorEmbedding_axis_inner_eq_zero
    lam (raiseWeight mu row) mu hnu hnuGram hmu hmuGram
    (youngClebschRaise (raiseWeight mu row) mu
      (sum_raiseWeight mu row) row p) q

theorem gtTransversePositiveSector_axis_inner_eq_zero
    {r n : ℕ} (lam : Fin (r + 2) → ℕ)
    (mu nu : Fin (r + 1) → ℕ) (row : Fin (r + 1))
    (hmunu : mu = raiseWeight nu row)
    (hnu : Interlaces lam nu)
    (hnuGram : PositiveGelfandTsetlinFischerGram (n := n) lam nu hnu)
    (hmu : Interlaces lam mu)
    (hmuGram : PositiveGelfandTsetlinFischerGram (n := n) lam mu hmu)
    (p q : HarmonicYoungSpace (n := n) mu) :
    ⟪gtTransversePositiveSector lam mu nu row hmunu hnu hnuGram p,
      canonicalGelfandTsetlinAxisTensor lam mu hmu hmuGram q⟫_ℝ = 0 := by
  exact gtTransverseTensorEmbedding_axis_inner_eq_zero
    lam nu mu hnu hnuGram hmu hmuGram
    (youngClebschLower nu mu
      (by rw [hmunu]; exact sum_raiseWeight nu row) row p) q

end AllRankGTTransverseCasimirEmbedding

end

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 500000

open scoped BigOperators InnerProductSpace TensorProduct

namespace AllRankGTTransverseTangentialCompression

open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGelfandTsetlinCanonicalFibre
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTRelativeCasimirPureAxis
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTTransverseCasimirEmbedding
open MetricCodes.Spherical.HigherHarmonicYoung.ClebschRotation
open MetricCodes.Spherical.HigherHarmonicYoung.MixedSignature
open MetricCodes.Spherical.HigherRepresentationGraph

theorem canonicalGelfandTsetlinFibre_rotation_adjoint_compression
    {r n : ℕ} (lam : Fin (r + 2) → ℕ)
    (nu : Fin (r + 1) → ℕ) (h : Interlaces lam nu)
    (hgram : PositiveGelfandTsetlinFischerGram (n := n) lam nu h)
    (a b : Fin n) :
    (canonicalGelfandTsetlinFibre lam nu h hgram).toLinearMap.adjoint.comp
        ((youngAmbientRotation lam a.castSucc b.castSucc).comp
          (canonicalGelfandTsetlinFibre lam nu h hgram).toLinearMap) =
      youngAmbientRotation nu a b := by
  rw [← canonicalGelfandTsetlinFibre_rotation_intertwine
    lam nu h hgram a b]
  rw [← LinearMap.comp_assoc,
    (canonicalGelfandTsetlinFibre lam nu h hgram).adjoint_comp_self',
    LinearMap.id_comp]

theorem gtTransverseEuclideanIsometry_rotation_intertwine
    (n : ℕ) (a b : Fin n) :
    (gtTransverseEuclideanIsometry n).toLinearMap.comp
        (euclideanAmbientRotation a b) =
      (euclideanAmbientRotation a.castSucc b.castSucc).comp
        (gtTransverseEuclideanIsometry n).toLinearMap := by
  apply LinearMap.ext
  intro v
  ext i
  induction i using Fin.lastCases with
  | last =>
      simp [euclideanAmbientRotation_apply,
        gtTransverseEuclideanIsometry_last,
        EuclideanSpace.basisFun_apply]
  | cast i =>
      simp [euclideanAmbientRotation_apply,
        gtTransverseEuclideanIsometry_castSucc,
        EuclideanSpace.basisFun_apply, PiLp.single_apply]

theorem gtTransverseEuclideanIsometry_rotation_adjoint_compression
    (n : ℕ) (a b : Fin n) :
    (gtTransverseEuclideanIsometry n).toLinearMap.adjoint.comp
        ((euclideanAmbientRotation a.castSucc b.castSucc).comp
          (gtTransverseEuclideanIsometry n).toLinearMap) =
      euclideanAmbientRotation a b := by
  rw [← gtTransverseEuclideanIsometry_rotation_intertwine n a b]
  rw [← LinearMap.comp_assoc,
    (gtTransverseEuclideanIsometry n).adjoint_comp_self',
    LinearMap.id_comp]

theorem gtTransverseEuclideanIsometry_adjoint_basisFun_last
    (n : ℕ) :
    (gtTransverseEuclideanIsometry n).toLinearMap.adjoint
        (EuclideanSpace.basisFun (Fin (n + 1)) ℝ (Fin.last n)) = 0 := by
  apply ext_inner_right ℝ
  intro v
  rw [LinearMap.adjoint_inner_left, inner_zero_left]
  rw [real_inner_comm]
  exact gtTransverseEuclideanIsometry_orthogonal_last n v

theorem gtTransverseEuclideanIsometry_cross_rotation_compression
    (n : ℕ) (a : Fin n) :
    (gtTransverseEuclideanIsometry n).toLinearMap.adjoint.comp
        ((euclideanAmbientRotation a.castSucc (Fin.last n)).comp
          (gtTransverseEuclideanIsometry n).toLinearMap) = 0 := by
  apply LinearMap.ext
  intro v
  change
    (gtTransverseEuclideanIsometry n).toLinearMap.adjoint
      (euclideanAmbientRotation a.castSucc (Fin.last n)
        (gtTransverseEuclideanIsometry n v)) = 0
  rw [euclideanAmbientRotation_apply,
    gtTransverseEuclideanIsometry_last, zero_smul, zero_sub,
    map_neg, map_smul,
    gtTransverseEuclideanIsometry_adjoint_basisFun_last,
    smul_zero, neg_zero]

theorem gtTransverseEuclideanIsometry_cross_rotation_compression_swap
    (n : ℕ) (a : Fin n) :
    (gtTransverseEuclideanIsometry n).toLinearMap.adjoint.comp
        ((euclideanAmbientRotation (Fin.last n) a.castSucc).comp
          (gtTransverseEuclideanIsometry n).toLinearMap) = 0 := by
  apply LinearMap.ext
  intro v
  change
    (gtTransverseEuclideanIsometry n).toLinearMap.adjoint
      (euclideanAmbientRotation (Fin.last n) a.castSucc
        (gtTransverseEuclideanIsometry n v)) = 0
  rw [euclideanAmbientRotation_apply,
    gtTransverseEuclideanIsometry_last, zero_smul, sub_zero,
    map_smul,
    gtTransverseEuclideanIsometry_adjoint_basisFun_last,
    smul_zero]

theorem gtTransverseTensorEmbedding_rotationTerm_adjoint_compression
    {r n : ℕ} (lam : Fin (r + 2) → ℕ)
    (nu : Fin (r + 1) → ℕ) (h : Interlaces lam nu)
    (hgram : PositiveGelfandTsetlinFischerGram (n := n) lam nu h)
    (a b : Fin (n + 1)) :
    (gtTransverseTensorEmbedding lam nu h hgram).toLinearMap.adjoint.comp
        ((TensorProduct.map (euclideanAmbientRotation a b)
          (youngAmbientRotation lam a b)).comp
          (gtTransverseTensorEmbedding lam nu h hgram).toLinearMap) =
      TensorProduct.map
        ((gtTransverseEuclideanIsometry n).toLinearMap.adjoint.comp
          ((euclideanAmbientRotation a b).comp
            (gtTransverseEuclideanIsometry n).toLinearMap))
        ((canonicalGelfandTsetlinFibre lam nu h hgram).toLinearMap.adjoint.comp
          ((youngAmbientRotation lam a b).comp
            (canonicalGelfandTsetlinFibre lam nu h hgram).toLinearMap)) := by
  change
    (TensorProduct.map
      (gtTransverseEuclideanIsometry n).toLinearMap
      (canonicalGelfandTsetlinFibre lam nu h hgram).toLinearMap).adjoint.comp
        ((TensorProduct.map (euclideanAmbientRotation a b)
          (youngAmbientRotation lam a b)).comp
          (TensorProduct.map
            (gtTransverseEuclideanIsometry n).toLinearMap
            (canonicalGelfandTsetlinFibre lam nu h hgram).toLinearMap)) = _
  rw [TensorProduct.adjoint_map]
  apply TensorProduct.ext
  ext v p
  rfl

theorem gtTransverseTensorEmbedding_tangentialTerm_adjoint_compression
    {r n : ℕ} (lam : Fin (r + 2) → ℕ)
    (nu : Fin (r + 1) → ℕ) (h : Interlaces lam nu)
    (hgram : PositiveGelfandTsetlinFischerGram (n := n) lam nu h)
    (a b : Fin n) :
    (gtTransverseTensorEmbedding lam nu h hgram).toLinearMap.adjoint.comp
        ((TensorProduct.map
          (euclideanAmbientRotation a.castSucc b.castSucc)
          (youngAmbientRotation lam a.castSucc b.castSucc)).comp
          (gtTransverseTensorEmbedding lam nu h hgram).toLinearMap) =
      TensorProduct.map (euclideanAmbientRotation a b)
        (youngAmbientRotation nu a b) := by
  rw [gtTransverseTensorEmbedding_rotationTerm_adjoint_compression,
    gtTransverseEuclideanIsometry_rotation_adjoint_compression,
    canonicalGelfandTsetlinFibre_rotation_adjoint_compression]

theorem gtTransverseTensorEmbedding_crossTerm_adjoint_compression
    {r n : ℕ} (lam : Fin (r + 2) → ℕ)
    (nu : Fin (r + 1) → ℕ) (h : Interlaces lam nu)
    (hgram : PositiveGelfandTsetlinFischerGram (n := n) lam nu h)
    (a : Fin n) :
    (gtTransverseTensorEmbedding lam nu h hgram).toLinearMap.adjoint.comp
        ((TensorProduct.map
          (euclideanAmbientRotation a.castSucc (Fin.last n))
          (youngAmbientRotation lam a.castSucc (Fin.last n))).comp
          (gtTransverseTensorEmbedding lam nu h hgram).toLinearMap) = 0 := by
  rw [gtTransverseTensorEmbedding_rotationTerm_adjoint_compression,
    gtTransverseEuclideanIsometry_cross_rotation_compression]
  apply TensorProduct.ext
  ext v p
  simp

theorem gtTransverseTensorEmbedding_crossTerm_adjoint_compression_swap
    {r n : ℕ} (lam : Fin (r + 2) → ℕ)
    (nu : Fin (r + 1) → ℕ) (h : Interlaces lam nu)
    (hgram : PositiveGelfandTsetlinFischerGram (n := n) lam nu h)
    (a : Fin n) :
    (gtTransverseTensorEmbedding lam nu h hgram).toLinearMap.adjoint.comp
        ((TensorProduct.map
          (euclideanAmbientRotation (Fin.last n) a.castSucc)
          (youngAmbientRotation lam (Fin.last n) a.castSucc)).comp
          (gtTransverseTensorEmbedding lam nu h hgram).toLinearMap) = 0 := by
  rw [gtTransverseTensorEmbedding_rotationTerm_adjoint_compression,
    gtTransverseEuclideanIsometry_cross_rotation_compression_swap]
  apply TensorProduct.ext
  ext v p
  simp

theorem gtTransverseTensorEmbedding_lastTerm_adjoint_compression
    {r n : ℕ} (lam : Fin (r + 2) → ℕ)
    (nu : Fin (r + 1) → ℕ) (h : Interlaces lam nu)
    (hgram : PositiveGelfandTsetlinFischerGram (n := n) lam nu h) :
    (gtTransverseTensorEmbedding lam nu h hgram).toLinearMap.adjoint.comp
        ((TensorProduct.map
          (euclideanAmbientRotation (Fin.last n) (Fin.last n))
          (youngAmbientRotation lam (Fin.last n) (Fin.last n))).comp
          (gtTransverseTensorEmbedding lam nu h hgram).toLinearMap) = 0 := by
  rw [gtTransverseTensorEmbedding_rotationTerm_adjoint_compression]
  have hzero : euclideanAmbientRotation (Fin.last n) (Fin.last n) = 0 := by
    apply LinearMap.ext
    intro v
    simp [euclideanAmbientRotation_apply]
  rw [hzero]
  simp

theorem gtTransverseTensorEmbedding_mixedRotation_adjoint_compression
    {r n : ℕ} (lam : Fin (r + 2) → ℕ)
    (nu : Fin (r + 1) → ℕ) (h : Interlaces lam nu)
    (hgram : PositiveGelfandTsetlinFischerGram (n := n) lam nu h) :
    (gtTransverseTensorEmbedding lam nu h hgram).toLinearMap.adjoint.comp
        ((gtMixedRotationOperator (n := n + 1) lam).comp
          (gtTransverseTensorEmbedding lam nu h hgram).toLinearMap) =
      gtMixedRotationOperator (n := n) nu := by
  unfold gtMixedRotationOperator
  apply TensorProduct.ext'
  intro v p
  simp only [LinearMap.comp_apply, LinearMap.sum_apply, map_sum]
  rw [Fin.sum_univ_castSucc]
  simp_rw [Fin.sum_univ_castSucc]
  have htangential (a b : Fin n) := LinearMap.congr_fun
    (gtTransverseTensorEmbedding_tangentialTerm_adjoint_compression
      lam nu h hgram a b) (v ⊗ₜ[ℝ] p)
  have hcross (a : Fin n) := LinearMap.congr_fun
    (gtTransverseTensorEmbedding_crossTerm_adjoint_compression
      lam nu h hgram a) (v ⊗ₜ[ℝ] p)
  have hcrossSwap (a : Fin n) := LinearMap.congr_fun
    (gtTransverseTensorEmbedding_crossTerm_adjoint_compression_swap
      lam nu h hgram a) (v ⊗ₜ[ℝ] p)
  have hlast := LinearMap.congr_fun
    (gtTransverseTensorEmbedding_lastTerm_adjoint_compression
      lam nu h hgram) (v ⊗ₜ[ℝ] p)
  simp only [LinearMap.comp_apply, LinearMap.zero_apply] at htangential hcross hcrossSwap hlast
  simp only [htangential, hcross, hcrossSwap, hlast,
    Finset.sum_const_zero, add_zero]

end AllRankGTTransverseTangentialCompression

end

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 3000000

open scoped BigOperators InnerProductSpace TensorProduct

namespace AllRankGTTransverseTensorRelativeCompression

open MetricCodes.Spherical.HigherChannel
open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGelfandTsetlinCanonicalFibre
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTRelativeCasimirProjector
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTRelativeCasimirPureAxis
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTStabilizerCasimirShift
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTTransverseCasimirEmbedding
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTTransverseTangentialCompression
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRowMickelssonWeightHomogeneity
open MetricCodes.Spherical.HigherHarmonicYoung.ClebschRotation
open MetricCodes.Spherical.HigherHarmonicYoung.MixedSignature
open MetricCodes.Spherical.HigherRepresentationGraph
open MetricCodes.Spherical.HigherYoungAllRankGTArrowheadSchurComplement

theorem gtRelativeCasimir_eq_scalar_sub_mixed
    {r n : ℕ} (lam : Fin (r + 1) → ℕ) :
    gtRelativeCasimir (n := n) lam =
      (((n : ℝ) - 2) / 2) • LinearMap.id -
        (2 : ℝ)⁻¹ • gtMixedRotationOperator lam := by
  apply TensorProduct.ext
  ext x y
  exact gtRelativeCasimir_tmul_eq_scalar_sub_mixed lam x y

theorem gtRelativeCasimir_transverse_compression_of_mixed
    {r n : ℕ} (lam : Fin (r + 2) → ℕ)
    (nu : Fin (r + 1) → ℕ)
    (I : (SpherePacking.Euclidean n ⊗[ℝ]
      HarmonicYoungSpace (n := n) nu) →ₗ[ℝ]
      (SpherePacking.Euclidean (n + 1) ⊗[ℝ]
        HarmonicYoungSpace (n := n + 1) lam))
    (hisom : I.adjoint.comp I = LinearMap.id)
    (hmixed : I.adjoint.comp
        ((gtMixedRotationOperator (n := n + 1) lam).comp I) =
      gtMixedRotationOperator (n := n) nu) :
    I.adjoint.comp ((gtRelativeCasimir (n := n + 1) lam).comp I) =
      gtStabilizerShiftedRelativeCasimir nu := by
  rw [gtRelativeCasimir_eq_scalar_sub_mixed (n := n + 1) lam,
    gtStabilizerShiftedRelativeCasimir,
    gtRelativeCasimir_eq_scalar_sub_mixed (n := n) nu]
  simp only [LinearMap.sub_comp, LinearMap.smul_comp,
    LinearMap.id_comp, LinearMap.comp_sub, LinearMap.comp_smul]
  rw [hisom, hmixed]
  norm_num
  module

theorem gtRelativeCasimir_gtTransverseTensorEmbedding_adjoint_compression_of_mixed
    {r n : ℕ} (lam : Fin (r + 2) → ℕ)
    (nu : Fin (r + 1) → ℕ) (h : Interlaces lam nu)
    (hgram : PositiveGelfandTsetlinFischerGram (n := n) lam nu h)
    (hmixed :
      (gtTransverseTensorEmbedding lam nu h hgram).toLinearMap.adjoint.comp
        ((gtMixedRotationOperator (n := n + 1) lam).comp
          (gtTransverseTensorEmbedding lam nu h hgram).toLinearMap) =
        gtMixedRotationOperator (n := n) nu) :
    (gtTransverseTensorEmbedding lam nu h hgram).toLinearMap.adjoint.comp
      ((gtRelativeCasimir (n := n + 1) lam).comp
        (gtTransverseTensorEmbedding lam nu h hgram).toLinearMap) =
      gtStabilizerShiftedRelativeCasimir nu := by
  exact gtRelativeCasimir_transverse_compression_of_mixed lam nu
    (gtTransverseTensorEmbedding lam nu h hgram).toLinearMap
    (gtTransverseTensorEmbedding lam nu h hgram).adjoint_comp_self'
    hmixed

theorem gtTransverseNegativeSector_relativeCasimir_adjoint_compression_of_mixed
    {r n : ℕ} (lam : Fin (r + 2) → ℕ)
    (mu : Fin (r + 1) → ℕ) (row : Fin (r + 1))
    (hnu : Interlaces lam (raiseWeight mu row))
    (hgram : PositiveGelfandTsetlinFischerGram (n := n)
      lam (raiseWeight mu row) hnu)
    (hmixed :
      (gtTransverseTensorEmbedding lam (raiseWeight mu row) hnu hgram).toLinearMap.adjoint.comp
          ((gtMixedRotationOperator (n := n + 1) lam).comp
            (gtTransverseTensorEmbedding lam (raiseWeight mu row)
              hnu hgram).toLinearMap) =
        gtMixedRotationOperator (n := n) (raiseWeight mu row))
    (p : HarmonicYoungSpace (n := n) mu) :
    (gtTransverseTensorEmbedding lam (raiseWeight mu row) hnu hgram).toLinearMap.adjoint
        (gtRelativeCasimir (n := n + 1) lam
          (gtTransverseNegativeSector lam mu row hnu hgram p)) =
      gtStabilizerArrowheadNode (wallShift (n + 1) (r + 1))
        (MetricCodes.Spherical.HigherChannel.stabilizerShift (n + 1) mu)
          (.inr (row, false)) •
          youngClebschRaise (raiseWeight mu row) mu
            (sum_raiseWeight mu row) row p := by
  exact (LinearMap.congr_fun
    (gtRelativeCasimir_gtTransverseTensorEmbedding_adjoint_compression_of_mixed
      lam (raiseWeight mu row) hnu hgram hmixed)
    (youngClebschRaise (raiseWeight mu row) mu
      (sum_raiseWeight mu row) row p)).trans
    (gtStabilizerShiftedRelativeCasimir_raiseTarget_channel mu row
      (youngClebschRaise (raiseWeight mu row) mu
        (sum_raiseWeight mu row) row)
      (fun a b => youngClebschRaise_rotation_intertwine
        (raiseWeight mu row) mu (sum_raiseWeight mu row) row a b)
      p)

theorem gtTransversePositiveSector_relativeCasimir_adjoint_compression_of_mixed
    {r n : ℕ} (lam : Fin (r + 2) → ℕ)
    (mu nu : Fin (r + 1) → ℕ) (row : Fin (r + 1))
    (hmu : mu = raiseWeight nu row)
    (hnu : Interlaces lam nu)
    (hgram : PositiveGelfandTsetlinFischerGram (n := n) lam nu hnu)
    (hmixed :
      (gtTransverseTensorEmbedding lam nu hnu hgram).toLinearMap.adjoint.comp
        ((gtMixedRotationOperator (n := n + 1) lam).comp
          (gtTransverseTensorEmbedding lam nu hnu hgram).toLinearMap) =
        gtMixedRotationOperator (n := n) nu)
    (p : HarmonicYoungSpace (n := n) mu) :
    (gtTransverseTensorEmbedding lam nu hnu hgram).toLinearMap.adjoint
        (gtRelativeCasimir (n := n + 1) lam
          (gtTransversePositiveSector lam mu nu row hmu hnu hgram p)) =
      gtStabilizerArrowheadNode (wallShift (n + 1) (r + 1))
        (MetricCodes.Spherical.HigherChannel.stabilizerShift (n + 1) mu)
          (.inr (row, true)) •
          youngClebschLower nu mu
            (by rw [hmu]; exact sum_raiseWeight nu row) row p := by
  exact (LinearMap.congr_fun
    (gtRelativeCasimir_gtTransverseTensorEmbedding_adjoint_compression_of_mixed
      lam nu hnu hgram hmixed)
    (youngClebschLower nu mu
      (by rw [hmu]; exact sum_raiseWeight nu row) row p)).trans
    (gtStabilizerShiftedRelativeCasimir_lowerTarget_channel mu nu row hmu
      (youngClebschLower nu mu
        (by rw [hmu]; exact sum_raiseWeight nu row) row)
      (fun a b => youngClebschLower_rotation_intertwine
        nu mu (by rw [hmu]; exact sum_raiseWeight nu row) row a b)
      p)

theorem gtTransverseNegativeSector_relativeCasimir_adjoint_compression
    {r n : ℕ} (lam : Fin (r + 2) → ℕ)
    (mu : Fin (r + 1) → ℕ) (row : Fin (r + 1))
    (hnu : Interlaces lam (raiseWeight mu row))
    (hgram : PositiveGelfandTsetlinFischerGram (n := n)
      lam (raiseWeight mu row) hnu)
    (p : HarmonicYoungSpace (n := n) mu) :
    (gtTransverseTensorEmbedding lam (raiseWeight mu row) hnu hgram).toLinearMap.adjoint
        (gtRelativeCasimir (n := n + 1) lam
          (gtTransverseNegativeSector lam mu row hnu hgram p)) =
      gtStabilizerArrowheadNode (wallShift (n + 1) (r + 1))
        (MetricCodes.Spherical.HigherChannel.stabilizerShift (n + 1) mu)
          (.inr (row, false)) •
          youngClebschRaise (raiseWeight mu row) mu
            (sum_raiseWeight mu row) row p :=
  gtTransverseNegativeSector_relativeCasimir_adjoint_compression_of_mixed
    lam mu row hnu hgram
    (gtTransverseTensorEmbedding_mixedRotation_adjoint_compression
      lam (raiseWeight mu row) hnu hgram) p

theorem gtTransversePositiveSector_relativeCasimir_adjoint_compression
    {r n : ℕ} (lam : Fin (r + 2) → ℕ)
    (mu nu : Fin (r + 1) → ℕ) (row : Fin (r + 1))
    (hmu : mu = raiseWeight nu row)
    (hnu : Interlaces lam nu)
    (hgram : PositiveGelfandTsetlinFischerGram (n := n) lam nu hnu)
    (p : HarmonicYoungSpace (n := n) mu) :
    (gtTransverseTensorEmbedding lam nu hnu hgram).toLinearMap.adjoint
        (gtRelativeCasimir (n := n + 1) lam
          (gtTransversePositiveSector lam mu nu row hmu hnu hgram p)) =
      gtStabilizerArrowheadNode (wallShift (n + 1) (r + 1))
        (MetricCodes.Spherical.HigherChannel.stabilizerShift (n + 1) mu)
          (.inr (row, true)) •
          youngClebschLower nu mu
            (by rw [hmu]; exact sum_raiseWeight nu row) row p :=
  gtTransversePositiveSector_relativeCasimir_adjoint_compression_of_mixed
    lam mu nu row hmu hnu hgram
    (gtTransverseTensorEmbedding_mixedRotation_adjoint_compression
      lam nu hnu hgram) p

end AllRankGTTransverseTensorRelativeCompression

namespace AllRankGTTransverseWignerEckartPhase

open MetricCodes.Spherical.HigherChannel
open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankCanonicalEdgeRaisingGram
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGelfandTsetlinCanonicalFibre
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTTransverseCasimirEmbedding
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRankBranching
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRankInternalRowLowerGram
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRowDownstreamActualChannels
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRowMickelssonWeightHomogeneity
open MetricCodes.Spherical.HigherHarmonicYoung.MixedSignature
open MetricCodes.Spherical.HigherRepresentationGraph
open MetricCodes.Spherical.HigherYoungPenultimateRowProjectedLower

theorem gtTransverseNegativeSector_inner
    {r n : ℕ} (lam : Fin (r + 2) → ℕ)
    (mu : Fin (r + 1) → ℕ) (kappa : Fin r → ℕ)
    (row : Fin (r + 1))
    (hnu : Interlaces lam (raiseWeight mu row))
    (hnuGram : PositiveGelfandTsetlinFischerGram
      (n := n) lam (raiseWeight mu row) hnu)
    (hfinite : FiniteInterlacing n mu kappa)
    (hraise : FiniteInterlacing n (raiseWeight mu row) kappa)
    (p q : HarmonicYoungSpace (n := n) mu) :
    ⟪gtTransverseNegativeSector lam mu row hnu hnuGram p,
      gtTransverseNegativeSector lam mu row hnu hnuGram q⟫_ℝ =
      (internalRowLowerGramScalar (raiseWeight mu row) row *
        weylEdgeRatio n mu row) * ⟪p, q⟫_ℝ := by
  obtain ⟨c, _hc, hinner, hc⟩ :=
    canonicalEdgeRaisingGram mu kappa row hfinite hraise
  change
    ⟪gtTransverseTensorEmbedding lam (raiseWeight mu row) hnu hnuGram
        (youngClebschRaise (raiseWeight mu row) mu
          (sum_raiseWeight mu row) row p),
      gtTransverseTensorEmbedding lam (raiseWeight mu row) hnu hnuGram
        (youngClebschRaise (raiseWeight mu row) mu
          (sum_raiseWeight mu row) row q)⟫_ℝ = _
  rw [(gtTransverseTensorEmbedding lam (raiseWeight mu row)
    hnu hnuGram).inner_map_map, hinner p q, hc]

theorem gtTransverseNegativeSector_gram_pos
    {r n : ℕ} (mu : Fin (r + 1) → ℕ)
    (kappa : Fin r → ℕ) (row : Fin (r + 1))
    (hfinite : FiniteInterlacing n mu kappa)
    (hraise : FiniteInterlacing n (raiseWeight mu row) kappa) :
    0 < internalRowLowerGramScalar (raiseWeight mu row) row *
      weylEdgeRatio n mu row := by
  obtain ⟨c, hc, _hinner, heq⟩ :=
    canonicalEdgeRaisingGram mu kappa row hfinite hraise
  simpa [heq] using hc

def normalizedGTTransverseNegativeSector
    {r n : ℕ} (lam : Fin (r + 2) → ℕ)
    (mu : Fin (r + 1) → ℕ) (kappa : Fin r → ℕ)
    (row : Fin (r + 1))
    (hnu : Interlaces lam (raiseWeight mu row))
    (hnuGram : PositiveGelfandTsetlinFischerGram
      (n := n) lam (raiseWeight mu row) hnu)
    (hfinite : FiniteInterlacing n mu kappa)
    (hraise : FiniteInterlacing n (raiseWeight mu row) kappa) :
    HarmonicYoungSpace (n := n) mu →ₗᵢ[ℝ]
      (SpherePacking.Euclidean (n + 1) ⊗[ℝ]
        HarmonicYoungSpace (n := n + 1) lam) :=
  SpherePacking.HarmonicCoordinateOperators.normalizedChannelIsometry
    (gtTransverseNegativeSector lam mu row hnu hnuGram)
    (internalRowLowerGramScalar (raiseWeight mu row) row *
      weylEdgeRatio n mu row)
    (gtTransverseNegativeSector_gram_pos mu kappa row hfinite hraise)
    (gtTransverseNegativeSector_inner lam mu kappa row
      hnu hnuGram hfinite hraise)

@[simp] theorem normalizedGTTransverseNegativeSector_toLinearMap
    {r n : ℕ} (lam : Fin (r + 2) → ℕ)
    (mu : Fin (r + 1) → ℕ) (kappa : Fin r → ℕ)
    (row : Fin (r + 1))
    (hnu : Interlaces lam (raiseWeight mu row))
    (hnuGram : PositiveGelfandTsetlinFischerGram
      (n := n) lam (raiseWeight mu row) hnu)
    (hfinite : FiniteInterlacing n mu kappa)
    (hraise : FiniteInterlacing n (raiseWeight mu row) kappa) :
    (normalizedGTTransverseNegativeSector lam mu kappa row
      hnu hnuGram hfinite hraise).toLinearMap =
      (Real.sqrt (internalRowLowerGramScalar (raiseWeight mu row) row *
        weylEdgeRatio n mu row))⁻¹ •
        gtTransverseNegativeSector lam mu row hnu hnuGram := rfl

private theorem youngClebschLower_inner_of_loweredSignature_metriccodes2_32e91722
    {r n : ℕ} (high low : Fin (r + 1) → ℕ)
    (row : Fin (r + 1))
    (hlowered : low = loweredInternalYoungWeight high row)
    (hpositive : 0 < high row)
    (hdominant : Antitone high)
    (hdegree : (∑ j, high j) = (∑ j, low j) + 1)
    (p q : HarmonicYoungSpace (n := n) high) :
    ⟪youngClebschLower low high hdegree row p,
      youngClebschLower low high hdegree row q⟫_ℝ =
      internalRowLowerGramScalar high row * ⟪p, q⟫_ℝ := by
  subst low
  exact youngClebschLower_arbitrary_inner high row hpositive hdominant p q

theorem gtTransversePositiveSector_inner
    {r n : ℕ} (lam : Fin (r + 2) → ℕ)
    (mu nu : Fin (r + 1) → ℕ) (row : Fin (r + 1))
    (hmunu : mu = raiseWeight nu row)
    (hmu : Interlaces lam mu)
    (hnu : Interlaces lam nu)
    (hnuGram : PositiveGelfandTsetlinFischerGram
      (n := n) lam nu hnu)
    (p q : HarmonicYoungSpace (n := n) mu) :
    ⟪gtTransversePositiveSector lam mu nu row hmunu hnu hnuGram p,
      gtTransversePositiveSector lam mu nu row hmunu hnu hnuGram q⟫_ℝ =
      internalRowLowerGramScalar mu row * ⟪p, q⟫_ℝ := by
  subst mu
  have hpositive : 0 < raiseWeight nu row row := by
    simp [raiseWeight]
  have hdominant : Antitone (raiseWeight nu row) :=
    interlaces_antitone_stabilizer hmu
  change
    ⟪gtTransverseTensorEmbedding lam nu hnu hnuGram
        (youngClebschLower nu (raiseWeight nu row)
          (sum_raiseWeight nu row) row p),
      gtTransverseTensorEmbedding lam nu hnu hnuGram
        (youngClebschLower nu (raiseWeight nu row)
          (sum_raiseWeight nu row) row q)⟫_ℝ = _
  rw [(gtTransverseTensorEmbedding lam nu hnu hnuGram).inner_map_map]
  exact youngClebschLower_inner_of_loweredSignature_metriccodes2_32e91722
    (raiseWeight nu row) nu row
    (canonicalEdge_loweredInternalYoungWeight_raiseWeight nu row).symm
    hpositive hdominant (sum_raiseWeight nu row) p q

theorem gtTransversePositiveSector_gram_pos
    {r : ℕ} (nu : Fin (r + 1) → ℕ)
    (row : Fin (r + 1)) (hdominant : Antitone nu) :
    0 < internalRowLowerGramScalar (raiseWeight nu row) row := by
  apply internalRowLowerGramScalar_pos
  · simp [raiseWeight]
  · intro j hj
    exact canonicalEdge_raiseWeight_strictly_removable
      nu hdominant row j hj

def normalizedGTTransversePositiveSector
    {r n : ℕ} (lam : Fin (r + 2) → ℕ)
    (mu nu : Fin (r + 1) → ℕ) (row : Fin (r + 1))
    (hmunu : mu = raiseWeight nu row)
    (hmu : Interlaces lam mu)
    (hnu : Interlaces lam nu)
    (hnuGram : PositiveGelfandTsetlinFischerGram
      (n := n) lam nu hnu) :
    HarmonicYoungSpace (n := n) mu →ₗᵢ[ℝ]
      (SpherePacking.Euclidean (n + 1) ⊗[ℝ]
        HarmonicYoungSpace (n := n + 1) lam) :=
  SpherePacking.HarmonicCoordinateOperators.normalizedChannelIsometry
    (gtTransversePositiveSector lam mu nu row hmunu hnu hnuGram)
    (internalRowLowerGramScalar mu row)
    (by
      subst mu
      exact gtTransversePositiveSector_gram_pos nu row
        (interlaces_antitone_stabilizer hnu))
    (gtTransversePositiveSector_inner lam mu nu row
      hmunu hmu hnu hnuGram)

@[simp] theorem normalizedGTTransversePositiveSector_toLinearMap
    {r n : ℕ} (lam : Fin (r + 2) → ℕ)
    (mu nu : Fin (r + 1) → ℕ) (row : Fin (r + 1))
    (hmunu : mu = raiseWeight nu row)
    (hmu : Interlaces lam mu)
    (hnu : Interlaces lam nu)
    (hnuGram : PositiveGelfandTsetlinFischerGram
      (n := n) lam nu hnu) :
    (normalizedGTTransversePositiveSector lam mu nu row
      hmunu hmu hnu hnuGram).toLinearMap =
      (Real.sqrt (internalRowLowerGramScalar mu row))⁻¹ •
        gtTransversePositiveSector lam mu nu row hmunu hnu hnuGram := rfl

end AllRankGTTransverseWignerEckartPhase

namespace AllRankGTNormalizedTransverseSector

open MetricCodes.Spherical.HigherChannel
open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGelfandTsetlinCanonicalFibre
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTRelativeCasimirProjector
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTTransverseCasimirEmbedding
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTTransverseTensorRelativeCompression
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTTransverseWignerEckartPhase
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRankBranching
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRankInternalRowLowerGram
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRowMickelssonWeightHomogeneity
open MetricCodes.Spherical.HigherHarmonicYoung.MixedSignature
open MetricCodes.Spherical.HigherRepresentationGraph
open MetricCodes.Spherical.HigherYoungAllRankGTArrowheadSchurComplement

theorem isometric_scaled_sector_adjoint_compression
    {X Y Z : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
    [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y]
    [FiniteDimensional ℝ Z]
    (I : X →ₗᵢ[ℝ] Y) (C : Z →ₗ[ℝ] X)
    (B : Z →ₗᵢ[ℝ] Y) (T : Module.End ℝ Y)
    (phase node : ℝ)
    (hphase : B.toLinearMap = phase • I.toLinearMap.comp C)
    (hnode : ∀ p : Z,
      I.toLinearMap.adjoint (T (I (C p))) = node • C p) :
    B.toLinearMap.adjoint.comp (T.comp B.toLinearMap) =
      node • LinearMap.id := by
  apply LinearMap.ext
  intro p
  apply ext_inner_left ℝ
  intro q
  simp only [LinearMap.comp_apply, LinearMap.smul_apply,
    LinearMap.id_coe, id_eq]
  rw [LinearMap.adjoint_inner_right, real_inner_smul_right]
  have hinner := B.inner_map_map q p
  change ⟪B.toLinearMap q, B.toLinearMap p⟫_ℝ = ⟪q, p⟫_ℝ at hinner
  rw [hphase] at hinner ⊢
  change
    ⟪phase • I (C q), T (phase • I (C p))⟫_ℝ =
      node * ⟪q, p⟫_ℝ
  change
    ⟪phase • I (C q), phase • I (C p)⟫_ℝ =
      ⟪q, p⟫_ℝ at hinner
  rw [real_inner_smul_left, real_inner_smul_right,
    I.inner_map_map] at hinner
  have hpair :
      ⟪I (C q), T (I (C p))⟫_ℝ =
        node * ⟪C q, C p⟫_ℝ := by
    change
      ⟪I.toLinearMap (C q), T (I (C p))⟫_ℝ =
        node * ⟪C q, C p⟫_ℝ
    rw [← LinearMap.adjoint_inner_right I.toLinearMap (C q)
      (T (I (C p))), hnode p, real_inner_smul_right]
  rw [map_smul, real_inner_smul_left, real_inner_smul_right,
    hpair, ← hinner]
  ring

theorem normalizedGTTransverseNegativeSector_relativeCasimir_adjoint_compression
    {r n : ℕ} (lam : Fin (r + 2) → ℕ)
    (mu : Fin (r + 1) → ℕ) (kappa : Fin r → ℕ)
    (row : Fin (r + 1))
    (hnu : Interlaces lam (raiseWeight mu row))
    (hnuGram : PositiveGelfandTsetlinFischerGram
      (n := n) lam (raiseWeight mu row) hnu)
    (hfinite : FiniteInterlacing n mu kappa)
    (hraise : FiniteInterlacing n (raiseWeight mu row) kappa) :
    (normalizedGTTransverseNegativeSector lam mu kappa row
      hnu hnuGram hfinite hraise).toLinearMap.adjoint.comp
        ((gtRelativeCasimir (n := n + 1) lam).comp
          (normalizedGTTransverseNegativeSector lam mu kappa row
            hnu hnuGram hfinite hraise).toLinearMap) =
      gtStabilizerArrowheadNode (wallShift (n + 1) (r + 1))
        (MetricCodes.Spherical.HigherChannel.stabilizerShift
          (n + 1) mu) (.inr (row, false)) •
          LinearMap.id := by
  apply isometric_scaled_sector_adjoint_compression
    (gtTransverseTensorEmbedding lam (raiseWeight mu row) hnu hnuGram)
    (youngClebschRaise (raiseWeight mu row) mu
      (sum_raiseWeight mu row) row)
    (normalizedGTTransverseNegativeSector lam mu kappa row
      hnu hnuGram hfinite hraise)
    (gtRelativeCasimir lam)
    (Real.sqrt (internalRowLowerGramScalar (raiseWeight mu row) row *
      weylEdgeRatio n mu row))⁻¹
    (gtStabilizerArrowheadNode (wallShift (n + 1) (r + 1))
      (MetricCodes.Spherical.HigherChannel.stabilizerShift
        (n + 1) mu) (.inr (row, false)))
  · exact normalizedGTTransverseNegativeSector_toLinearMap
      lam mu kappa row hnu hnuGram hfinite hraise
  · intro p
    exact gtTransverseNegativeSector_relativeCasimir_adjoint_compression
      lam mu row hnu hnuGram p

theorem normalizedGTTransversePositiveSector_relativeCasimir_adjoint_compression
    {r n : ℕ} (lam : Fin (r + 2) → ℕ)
    (mu nu : Fin (r + 1) → ℕ) (row : Fin (r + 1))
    (hmunu : mu = raiseWeight nu row)
    (hmu : Interlaces lam mu)
    (hnu : Interlaces lam nu)
    (hnuGram : PositiveGelfandTsetlinFischerGram
      (n := n) lam nu hnu) :
    (normalizedGTTransversePositiveSector lam mu nu row
      hmunu hmu hnu hnuGram).toLinearMap.adjoint.comp
        ((gtRelativeCasimir (n := n + 1) lam).comp
          (normalizedGTTransversePositiveSector lam mu nu row
            hmunu hmu hnu hnuGram).toLinearMap) =
      gtStabilizerArrowheadNode (wallShift (n + 1) (r + 1))
        (MetricCodes.Spherical.HigherChannel.stabilizerShift
          (n + 1) mu) (.inr (row, true)) •
          LinearMap.id := by
  apply isometric_scaled_sector_adjoint_compression
    (gtTransverseTensorEmbedding lam nu hnu hnuGram)
    (youngClebschLower nu mu
      (by rw [hmunu]; exact sum_raiseWeight nu row) row)
    (normalizedGTTransversePositiveSector lam mu nu row
      hmunu hmu hnu hnuGram)
    (gtRelativeCasimir lam)
    (Real.sqrt (internalRowLowerGramScalar mu row))⁻¹
    (gtStabilizerArrowheadNode (wallShift (n + 1) (r + 1))
      (MetricCodes.Spherical.HigherChannel.stabilizerShift
        (n + 1) mu) (.inr (row, true)))
  · exact normalizedGTTransversePositiveSector_toLinearMap
      lam mu nu row hmunu hmu hnu hnuGram
  · intro p
    exact gtTransversePositiveSector_relativeCasimir_adjoint_compression
      lam mu nu row hmunu hnu hnuGram p

end AllRankGTNormalizedTransverseSector

namespace AllRankGTNormalizedTransverseRotationIntertwining

open MetricCodes.Spherical.HigherChannel
open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGelfandTsetlinCanonicalFibre
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTTransverseCasimirEmbedding
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTTransverseTangentialCompression
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTTransverseWignerEckartPhase
open MetricCodes.Spherical.HigherHarmonicYoung.ClebschRotation
open MetricCodes.Spherical.HigherHarmonicYoung.MixedSignature
open MetricCodes.Spherical.HigherRepresentationGraph

theorem gtTransverseTensorEmbedding_rotation_intertwine
    {r n : ℕ} (lam : Fin (r + 2) → ℕ)
    (nu : Fin (r + 1) → ℕ) (h : Interlaces lam nu)
    (hgram : PositiveGelfandTsetlinFischerGram (n := n) lam nu h)
    (a b : Fin n) :
    (gtTransverseTensorEmbedding lam nu h hgram).toLinearMap.comp
        (tensorAmbientRotation nu a b) =
      (tensorAmbientRotation lam a.castSucc b.castSucc).comp
        (gtTransverseTensorEmbedding lam nu h hgram).toLinearMap := by
  apply LinearMap.ext
  intro x
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy =>
      simpa only [map_add] using congrArg₂ (· + ·) hx hy
  | tmul v p =>
      have hE := LinearMap.congr_fun
        (gtTransverseEuclideanIsometry_rotation_intertwine n a b) v
      have hF := LinearMap.congr_fun
        (canonicalGelfandTsetlinFibre_rotation_intertwine
          lam nu h hgram a b) p
      change
        gtTransverseEuclideanIsometry n (euclideanAmbientRotation a b v) =
          euclideanAmbientRotation a.castSucc b.castSucc
            (gtTransverseEuclideanIsometry n v) at hE
      change
        canonicalGelfandTsetlinFibre lam nu h hgram
            (youngAmbientRotation nu a b p) =
          youngAmbientRotation lam a.castSucc b.castSucc
            (canonicalGelfandTsetlinFibre lam nu h hgram p) at hF
      change
        gtTransverseEuclideanIsometry n
            (euclideanAmbientRotation a b v) ⊗ₜ[ℝ]
          canonicalGelfandTsetlinFibre lam nu h hgram p +
        gtTransverseEuclideanIsometry n v ⊗ₜ[ℝ]
          canonicalGelfandTsetlinFibre lam nu h hgram
            (youngAmbientRotation nu a b p) =
        euclideanAmbientRotation a.castSucc b.castSucc
            (gtTransverseEuclideanIsometry n v) ⊗ₜ[ℝ]
          canonicalGelfandTsetlinFibre lam nu h hgram p +
        gtTransverseEuclideanIsometry n v ⊗ₜ[ℝ]
          youngAmbientRotation lam a.castSucc b.castSucc
            (canonicalGelfandTsetlinFibre lam nu h hgram p)
      rw [hE, hF]

theorem gtTransverseNegativeSector_rotation_intertwine
    {r n : ℕ} (lam : Fin (r + 2) → ℕ)
    (mu : Fin (r + 1) → ℕ) (row : Fin (r + 1))
    (hnu : Interlaces lam (raiseWeight mu row))
    (hnuGram : PositiveGelfandTsetlinFischerGram
      (n := n) lam (raiseWeight mu row) hnu)
    (a b : Fin n) :
    (gtTransverseNegativeSector lam mu row hnu hnuGram).comp
        (youngAmbientRotation mu a b) =
      (tensorAmbientRotation lam a.castSucc b.castSucc).comp
        (gtTransverseNegativeSector lam mu row hnu hnuGram) := by
  unfold gtTransverseNegativeSector
  rw [LinearMap.comp_assoc,
    youngClebschRaise_rotation_intertwine,
    ← LinearMap.comp_assoc,
    gtTransverseTensorEmbedding_rotation_intertwine,
    LinearMap.comp_assoc]

theorem gtTransversePositiveSector_rotation_intertwine
    {r n : ℕ} (lam : Fin (r + 2) → ℕ)
    (mu nu : Fin (r + 1) → ℕ) (row : Fin (r + 1))
    (hmu : mu = raiseWeight nu row)
    (hnu : Interlaces lam nu)
    (hnuGram : PositiveGelfandTsetlinFischerGram
      (n := n) lam nu hnu)
    (a b : Fin n) :
    (gtTransversePositiveSector lam mu nu row hmu hnu hnuGram).comp
        (youngAmbientRotation mu a b) =
      (tensorAmbientRotation lam a.castSucc b.castSucc).comp
        (gtTransversePositiveSector lam mu nu row hmu hnu hnuGram) := by
  unfold gtTransversePositiveSector
  rw [LinearMap.comp_assoc,
    youngClebschLower_rotation_intertwine,
    ← LinearMap.comp_assoc,
    gtTransverseTensorEmbedding_rotation_intertwine,
    LinearMap.comp_assoc]

theorem normalizedGTTransverseNegativeSector_rotation_intertwine
    {r n : ℕ} (lam : Fin (r + 2) → ℕ)
    (mu : Fin (r + 1) → ℕ) (kappa : Fin r → ℕ)
    (row : Fin (r + 1))
    (hnu : Interlaces lam (raiseWeight mu row))
    (hnuGram : PositiveGelfandTsetlinFischerGram
      (n := n) lam (raiseWeight mu row) hnu)
    (hfinite : FiniteInterlacing n mu kappa)
    (hraise : FiniteInterlacing n (raiseWeight mu row) kappa)
    (a b : Fin n) :
    (normalizedGTTransverseNegativeSector
      lam mu kappa row hnu hnuGram hfinite hraise).toLinearMap.comp
        (youngAmbientRotation mu a b) =
      (tensorAmbientRotation lam a.castSucc b.castSucc).comp
        (normalizedGTTransverseNegativeSector
          lam mu kappa row hnu hnuGram hfinite hraise).toLinearMap := by
  rw [normalizedGTTransverseNegativeSector_toLinearMap,
    LinearMap.smul_comp, LinearMap.comp_smul,
    gtTransverseNegativeSector_rotation_intertwine]

theorem normalizedGTTransversePositiveSector_rotation_intertwine
    {r n : ℕ} (lam : Fin (r + 2) → ℕ)
    (mu nu : Fin (r + 1) → ℕ) (row : Fin (r + 1))
    (hmunu : mu = raiseWeight nu row)
    (hmu : Interlaces lam mu)
    (hnu : Interlaces lam nu)
    (hnuGram : PositiveGelfandTsetlinFischerGram
      (n := n) lam nu hnu)
    (a b : Fin n) :
    (normalizedGTTransversePositiveSector
      lam mu nu row hmunu hmu hnu hnuGram).toLinearMap.comp
        (youngAmbientRotation mu a b) =
      (tensorAmbientRotation lam a.castSucc b.castSucc).comp
        (normalizedGTTransversePositiveSector
          lam mu nu row hmunu hmu hnu hnuGram).toLinearMap := by
  rw [normalizedGTTransversePositiveSector_toLinearMap,
    LinearMap.smul_comp, LinearMap.comp_smul,
    gtTransversePositiveSector_rotation_intertwine]

end AllRankGTNormalizedTransverseRotationIntertwining

end

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 600000

open scoped BigOperators InnerProductSpace TensorProduct

namespace AllRankGTTransverseAppendedChannelOrthogonality

open MetricCodes.Spherical.HigherChannel
open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGelfandTsetlinCanonicalFibre
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTAppendedClebschOrthogonality
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTAppendedRowExclusion
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTCompressedResolvent
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTRelativeCasimirZeroRowTransport
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTNormalizedTransverseRotationIntertwining
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTTransverseWignerEckartPhase
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankPaddedLowerClebschIntertwining
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankZeroRowTensorCasimirConjugacy
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRankBranching
open MetricCodes.Spherical.HigherHarmonicYoung.BranchingDimension
open MetricCodes.Spherical.HigherHarmonicYoung.ClebschRotation
open MetricCodes.Spherical.HigherHarmonicYoung.CrossGram
open MetricCodes.Spherical.HigherHarmonicYoung.MixedSignature
open MetricCodes.Spherical.HigherRepresentationGraph
open MetricCodes.Spherical.HigherYoungAllRankCanonicalGelfandTsetlinCompleteness
open MetricCodes.Spherical.HigherYoungAllRankDistinctSignatureStabilizerIntertwiner
open MetricCodes.Spherical.HigherYoungAllRankOrthogonalTensorPieriActualChannels
open MetricCodes.Spherical.HigherYoungAllRankOrthogonalTensorPieriSourceSignatureInjectivity
open MetricCodes.Spherical.HigherYoungAllRankZeroRowRotationEquivariance
open MetricCodes.Spherical.ThreeRowYoungBranching

private theorem appendZeroWeight_antitone_metriccodes2_021c7d5c {r : ℕ}
    (mu : Fin (r + 1) → ℕ) (hmu : Antitone mu) :
    Antitone (appendZeroWeight mu) := by
  intro i j hij
  induction i using Fin.lastCases with
  | last =>
      have hj : j = Fin.last (r + 1) := by
        apply Fin.ext
        have hbound := j.isLt
        change r + 1 ≤ j.val at hij
        change j.val = r + 1
        omega
      subst j
      exact le_rfl
  | cast i =>
      induction j using Fin.lastCases with
      | last => simp
      | cast j =>
          have hle : i ≤ j := by simpa using hij
          simpa using hmu hle

def paddedPhysicalStabilizerTensor
    {r n : ℕ} (lam : Fin (r + 2) → ℕ)
    (mu : Fin (r + 1) → ℕ)
    (B : HarmonicYoungSpace (n := n) mu →ₗ[ℝ]
      (SpherePacking.Euclidean (n + 1) ⊗[ℝ]
        HarmonicYoungSpace (n := n + 1) lam)) :
    HarmonicYoungSpace (n := n)
        (appendZeroWeight (appendZeroWeight mu)) →ₗ[ℝ]
      (SpherePacking.Euclidean (n + 1) ⊗[ℝ]
        HarmonicYoungSpace (n := n + 1) (appendZeroWeight lam)) :=
  (zeroRowTensorIsometryEquiv (n := n + 1) lam).toLinearMap.comp
    (B.comp
      ((appendZeroRowIsometryEquiv (n := n) mu).symm.toLinearMap.comp
        (appendZeroRowIsometryEquiv
          (n := n) (appendZeroWeight mu)).symm.toLinearMap))

theorem paddedPhysicalStabilizerTensor_rotation_intertwine
    {r n : ℕ} (lam : Fin (r + 2) → ℕ)
    (mu : Fin (r + 1) → ℕ)
    (B : HarmonicYoungSpace (n := n) mu →ₗ[ℝ]
      (SpherePacking.Euclidean (n + 1) ⊗[ℝ]
        HarmonicYoungSpace (n := n + 1) lam))
    (hB : ∀ a b : Fin n,
      B.comp (youngAmbientRotation mu a b) =
        (tensorAmbientRotation lam a.castSucc b.castSucc).comp B)
    (a b : Fin n) :
    (paddedPhysicalStabilizerTensor lam mu B).comp
        (youngAmbientRotation
          (appendZeroWeight (appendZeroWeight mu)) a b) =
      (tensorAmbientRotation (appendZeroWeight lam)
        a.castSucc b.castSucc).comp
          (paddedPhysicalStabilizerTensor lam mu B) := by
  let T := (zeroRowTensorIsometryEquiv (n := n + 1) lam).toLinearMap
  let Z := (appendZeroRowIsometryEquiv (n := n) mu).symm.toLinearMap
  let W := (appendZeroRowIsometryEquiv
    (n := n) (appendZeroWeight mu)).symm.toLinearMap
  apply LinearMap.ext
  intro p
  change T (B (Z (W (youngAmbientRotation
    (appendZeroWeight (appendZeroWeight mu)) a b p)))) =
    tensorAmbientRotation (appendZeroWeight lam)
      a.castSucc b.castSucc (T (B (Z (W p))))
  have hW := LinearMap.congr_fun
    (appendZeroRowIsometryEquiv_symm_rotation_intertwine
      (appendZeroWeight mu) a b) p
  have hZ := LinearMap.congr_fun
    (appendZeroRowIsometryEquiv_symm_rotation_intertwine
      mu a b) (W p)
  have hsector := LinearMap.congr_fun (hB a b) (Z (W p))
  have hT := LinearMap.congr_fun
    (zeroRowTensorIsometryEquiv_rotation_intertwine
      lam a.castSucc b.castSucc) (B (Z (W p)))
  exact (congrArg (fun q => T (B (Z q))) hW).trans
    ((congrArg (fun q => T (B q)) hZ).trans
      ((congrArg T hsector).trans hT))

theorem appendedFullBranchPieriLower_adjoint_paddedPhysicalStabilizerTensor_eq_zero
    {r n : ℕ} (lam : Fin (r + 2) → ℕ)
    (mu : Fin (r + 1) → ℕ) (hmu : Antitone mu)
    (B : HarmonicYoungSpace (n := n) mu →ₗ[ℝ]
      (SpherePacking.Euclidean (n + 1) ⊗[ℝ]
        HarmonicYoungSpace (n := n + 1) lam))
    (hB : ∀ a b : Fin n,
      B.comp (youngAmbientRotation mu a b) =
        (tensorAmbientRotation lam a.castSucc b.castSucc).comp B)
    (hdominant : Antitone (appendZeroWeight lam))
    (hsource : Antitone
      (raiseWeight (appendZeroWeight lam) (Fin.last (r + 2))))
    (hn : 2 * (r + 2) + 5 ≤ n + 1)
    (nu : FullBranchWeight
      (raiseWeight (appendZeroWeight lam) (Fin.last (r + 2)))) :
    (appendedFullBranchPieriLower
      lam hdominant hsource hn nu).adjoint.comp
        (paddedPhysicalStabilizerTensor lam mu B) = 0 := by
  have hpadded : Antitone (appendZeroWeight (appendZeroWeight mu)) :=
    appendZeroWeight_antitone_metriccodes2_021c7d5c (appendZeroWeight mu)
      (appendZeroWeight_antitone_metriccodes2_021c7d5c mu hmu)
  apply youngRotationIntertwiner_eq_zero_of_signature_ne
    (by omega)
    (appendZeroWeight (appendZeroWeight mu)) (fullBranchSignature nu)
    hpadded (Ne.symm (appendedRowFullBranchSignature_ne_appendZero lam mu nu))
  intro a b
  exact crossGram_intertwines_of_skew
    (appendedFullBranchPieriLower lam hdominant hsource hn nu)
    (paddedPhysicalStabilizerTensor lam mu B)
    (youngAmbientRotation (fullBranchSignature nu) a b)
    (youngAmbientRotation (appendZeroWeight (appendZeroWeight mu)) a b)
    (tensorAmbientRotation (appendZeroWeight lam) a.castSucc b.castSucc)
    (youngAmbientRotation_adjoint (fullBranchSignature nu) a b)
    (tensorAmbientRotation_adjoint (appendZeroWeight lam)
      a.castSucc b.castSucc)
    (appendedFullBranchPieriLower_rotation_intertwine
      lam hdominant hsource hn nu a b)
    (paddedPhysicalStabilizerTensor_rotation_intertwine
      lam mu B hB a b)

theorem appendedFullBranchPieriLower_paddedPhysicalStabilizerTensor_inner_eq_zero
    {r n : ℕ} (lam : Fin (r + 2) → ℕ)
    (mu : Fin (r + 1) → ℕ) (hmu : Antitone mu)
    (B : HarmonicYoungSpace (n := n) mu →ₗ[ℝ]
      (SpherePacking.Euclidean (n + 1) ⊗[ℝ]
        HarmonicYoungSpace (n := n + 1) lam))
    (hB : ∀ a b : Fin n,
      B.comp (youngAmbientRotation mu a b) =
        (tensorAmbientRotation lam a.castSucc b.castSucc).comp B)
    (hdominant : Antitone (appendZeroWeight lam))
    (hsource : Antitone
      (raiseWeight (appendZeroWeight lam) (Fin.last (r + 2))))
    (hn : 2 * (r + 2) + 5 ≤ n + 1)
    (nu : FullBranchWeight
      (raiseWeight (appendZeroWeight lam) (Fin.last (r + 2))))
    (p : HarmonicYoungSpace (n := n)
      (appendZeroWeight (appendZeroWeight mu)))
    (q : HarmonicYoungSpace (n := n) (fullBranchSignature nu)) :
    ⟪paddedPhysicalStabilizerTensor lam mu B p,
      appendedFullBranchPieriLower lam hdominant hsource hn nu q⟫_ℝ = 0 := by
  let A := paddedPhysicalStabilizerTensor lam mu B
  let C := appendedFullBranchPieriLower lam hdominant hsource hn nu
  have hzero := LinearMap.congr_fun
    (appendedFullBranchPieriLower_adjoint_paddedPhysicalStabilizerTensor_eq_zero
      lam mu hmu B hB hdominant hsource hn nu) p
  have hz : C.adjoint (A p) = 0 := by
    simpa only [LinearMap.comp_apply, LinearMap.zero_apply] using hzero
  change ⟪A p, C q⟫_ℝ = 0
  calc
    ⟪A p, C q⟫_ℝ = ⟪C.adjoint (A p), q⟫_ℝ :=
      (LinearMap.adjoint_inner_left C q (A p)).symm
    _ = 0 := by
      rw [hz, young_inner_eq_polynomialInner,
        SpherePacking.Fischer.polynomialInner_comm]
      exact SpherePacking.fischer_polynomialInner_zero_right _ _

theorem appendedPaddedPieriLower_adjoint_paddedPhysicalStabilizerTensor_eq_zero
    {r n : ℕ} (lam : Fin (r + 2) → ℕ)
    (mu : Fin (r + 1) → ℕ) (hmu : Antitone mu)
    (B : HarmonicYoungSpace (n := n) mu →ₗ[ℝ]
      (SpherePacking.Euclidean (n + 1) ⊗[ℝ]
        HarmonicYoungSpace (n := n + 1) lam))
    (hB : ∀ a b : Fin n,
      B.comp (youngAmbientRotation mu a b) =
        (tensorAmbientRotation lam a.castSucc b.castSucc).comp B)
    (hdominant : Antitone (appendZeroWeight lam))
    (hsource : Antitone
      (raiseWeight (appendZeroWeight lam) (Fin.last (r + 2))))
    (hn : 2 * (r + 2) + 5 ≤ n + 1) :
    (normalizedPaddedPieriLower (n := n + 1)
      (appendZeroWeight lam) hdominant (Fin.last (r + 2)) hsource).adjoint.comp
        (paddedPhysicalStabilizerTensor lam mu B) = 0 := by
  classical
  let source := raiseWeight (appendZeroWeight lam) (Fin.last (r + 2))
  let C := (normalizedPaddedPieriLower (n := n + 1)
    (appendZeroWeight lam) hdominant (Fin.last (r + 2)) hsource).toLinearMap
  let A := paddedPhysicalStabilizerTensor lam mu B
  apply LinearMap.ext
  intro p
  change C.adjoint (A p) = 0
  apply ext_inner_left ℝ
  intro q
  rw [inner_zero_right]
  have hsum := canonicalFullBranch_sum_projection source hn hsource q
  rw [← hsum, sum_inner]
  apply Finset.sum_eq_zero
  intro nu _
  let F := (canonicalFullBranchFibre source hn nu).toLinearMap
  obtain ⟨z, hz⟩ := Submodule.starProjection_apply_mem
    (LinearMap.range F) q
  change F z = (LinearMap.range F).starProjection q at hz
  rw [← hz]
  calc
    ⟪F z, C.adjoint (A p)⟫_ℝ = ⟪C (F z), A p⟫_ℝ :=
      LinearMap.adjoint_inner_right C (F z) (A p)
    _ = ⟪A p, C (F z)⟫_ℝ := real_inner_comm (A p) (C (F z))
    _ = 0 :=
      appendedFullBranchPieriLower_paddedPhysicalStabilizerTensor_inner_eq_zero
        lam mu hmu B hB hdominant hsource hn nu p z

theorem paddedOrthogonalTensorPieriChannel_appended_stabilizerIntertwiner_orthogonal
    {r n : ℕ} (lam : Fin (r + 2) → ℕ)
    (mu : Fin (r + 1) → ℕ) (hmu : Antitone mu)
    (B : HarmonicYoungSpace (n := n) mu →ₗ[ℝ]
      (SpherePacking.Euclidean (n + 1) ⊗[ℝ]
        HarmonicYoungSpace (n := n + 1) lam))
    (hB : ∀ a b : Fin n,
      B.comp (youngAmbientRotation mu a b) =
        (tensorAmbientRotation lam a.castSucc b.castSucc).comp B)
    (hdominant : Antitone (appendZeroWeight lam))
    (hsource : Antitone
      (raiseWeight (appendZeroWeight lam) (Fin.last (r + 2))))
    (hn : 2 * (r + 2) + 5 ≤ n + 1)
    (p : HarmonicYoungSpace (n := n) mu)
    (q : HarmonicYoungSpace (n := n + 1)
      (raiseWeight (appendZeroWeight lam) (Fin.last (r + 2)))) :
    ⟪B p,
      zeroRowTransportPaddedPieriChannel lam
        (paddedOrthogonalTensorPieriChannel (by omega)
          (appendZeroWeight lam) hdominant
          (Sum.inl ⟨Fin.last (r + 2), hsource⟩)) q⟫_ℝ = 0 := by
  let C := (normalizedPaddedPieriLower (n := n + 1)
    (appendZeroWeight lam) hdominant (Fin.last (r + 2)) hsource).toLinearMap
  let A := paddedPhysicalStabilizerTensor lam mu B
  let Z := appendZeroRowIsometryEquiv (n := n) mu
  let W := appendZeroRowIsometryEquiv (n := n) (appendZeroWeight mu)
  let T := zeroRowTensorIsometryEquiv (n := n + 1) lam
  have hzero := LinearMap.congr_fun
    (appendedPaddedPieriLower_adjoint_paddedPhysicalStabilizerTensor_eq_zero
      lam mu hmu B hB hdominant hsource hn) (W (Z p))
  have hz : C.adjoint (T (B p)) = 0 := by
    change C.adjoint (A (W (Z p))) = 0 at hzero
    change C.adjoint (T (B (Z.symm (W.symm (W (Z p)))))) = 0 at hzero
    rw [W.symm_apply_apply, Z.symm_apply_apply] at hzero
    exact hzero
  change ⟪B p, T.symm (C q)⟫_ℝ = 0
  calc
    ⟪B p, T.symm (C q)⟫_ℝ =
      ⟪T (B p), T (T.symm (C q))⟫_ℝ :=
        (T.inner_map_map (B p) (T.symm (C q))).symm
    _ = ⟪T (B p), C q⟫_ℝ := by
      rw [LinearIsometryEquiv.apply_symm_apply]
    _ = ⟪C.adjoint (T (B p)), q⟫_ℝ :=
      (LinearMap.adjoint_inner_left C q (T (B p))).symm
    _ = 0 := by
      rw [hz, young_inner_eq_polynomialInner,
        SpherePacking.Fischer.polynomialInner_comm]
      exact SpherePacking.fischer_polynomialInner_zero_right _ _

theorem paddedOrthogonalTensorPieriChannel_appended_normalizedGTTransverseNegativeSector_orthogonal
    {r n : ℕ} (lam : Fin (r + 2) → ℕ)
    (mu : Fin (r + 1) → ℕ) (kappa : Fin r → ℕ)
    (row : Fin (r + 1))
    (hnu : Interlaces lam (raiseWeight mu row))
    (hnuGram : PositiveGelfandTsetlinFischerGram
      (n := n) lam (raiseWeight mu row) hnu)
    (hfinite : FiniteInterlacing n mu kappa)
    (hraise : FiniteInterlacing n (raiseWeight mu row) kappa)
    (hdominant : Antitone (appendZeroWeight lam))
    (hsource : Antitone
      (raiseWeight (appendZeroWeight lam) (Fin.last (r + 2))))
    (hn : 2 * (r + 2) + 5 ≤ n + 1)
    (p : HarmonicYoungSpace (n := n) mu)
    (q : HarmonicYoungSpace (n := n + 1)
      (raiseWeight (appendZeroWeight lam) (Fin.last (r + 2)))) :
    ⟪normalizedGTTransverseNegativeSector
        lam mu kappa row hnu hnuGram hfinite hraise p,
      zeroRowTransportPaddedPieriChannel lam
        (paddedOrthogonalTensorPieriChannel (by omega)
          (appendZeroWeight lam) hdominant
          (Sum.inl ⟨Fin.last (r + 2), hsource⟩)) q⟫_ℝ = 0 := by
  apply paddedOrthogonalTensorPieriChannel_appended_stabilizerIntertwiner_orthogonal
    lam mu hfinite.antitone_ambient
    (normalizedGTTransverseNegativeSector
      lam mu kappa row hnu hnuGram hfinite hraise).toLinearMap
    (normalizedGTTransverseNegativeSector_rotation_intertwine
      lam mu kappa row hnu hnuGram hfinite hraise)
    hdominant hsource hn p q

theorem paddedOrthogonalTensorPieriChannel_appended_normalizedGTTransversePositiveSector_orthogonal
    {r n : ℕ} (lam : Fin (r + 2) → ℕ)
    (mu nu : Fin (r + 1) → ℕ) (row : Fin (r + 1))
    (hmunu : mu = raiseWeight nu row)
    (hmu : Interlaces lam mu)
    (hnu : Interlaces lam nu)
    (hnuGram : PositiveGelfandTsetlinFischerGram
      (n := n) lam nu hnu)
    (hdominant : Antitone (appendZeroWeight lam))
    (hsource : Antitone
      (raiseWeight (appendZeroWeight lam) (Fin.last (r + 2))))
    (hn : 2 * (r + 2) + 5 ≤ n + 1)
    (p : HarmonicYoungSpace (n := n) mu)
    (q : HarmonicYoungSpace (n := n + 1)
      (raiseWeight (appendZeroWeight lam) (Fin.last (r + 2)))) :
    ⟪normalizedGTTransversePositiveSector
        lam mu nu row hmunu hmu hnu hnuGram p,
      zeroRowTransportPaddedPieriChannel lam
        (paddedOrthogonalTensorPieriChannel (by omega)
          (appendZeroWeight lam) hdominant
          (Sum.inl ⟨Fin.last (r + 2), hsource⟩)) q⟫_ℝ = 0 := by
  apply paddedOrthogonalTensorPieriChannel_appended_stabilizerIntertwiner_orthogonal
    lam mu (interlaces_antitone_stabilizer hmu)
    (normalizedGTTransversePositiveSector
      lam mu nu row hmunu hmu hnu hnuGram).toLinearMap
    (normalizedGTTransversePositiveSector_rotation_intertwine
      lam mu nu row hmunu hmu hnu hnuGram)
    hdominant hsource hn p q

end AllRankGTTransverseAppendedChannelOrthogonality

end

noncomputable section

set_option autoImplicit false

open scoped BigOperators InnerProductSpace TensorProduct

namespace AllRankGTTransverseSectorSignedSpan

open MetricCodes.Spherical.HigherChannel
open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGelfandTsetlinCanonicalFibre
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTCompressedResolvent
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTCompressedResolventSpectral
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTPhysicalPaddedPieriSignedSpan
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTNormalizedTransverseRotationIntertwining
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTRelativeCasimirProjector
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTRelativeCasimirZeroRowTransport
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTTransportedPieriOrthogonality
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTTransverseAppendedChannelOrthogonality
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTTransverseCasimirEmbedding
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRankBranching
open MetricCodes.Spherical.HigherHarmonicYoung.ClebschRotation
open MetricCodes.Spherical.HigherHarmonicYoung.MixedSignature
open MetricCodes.Spherical.HigherRepresentationGraph
open MetricCodes.Spherical.HigherYoungAllRankOrthogonalTensorPieriActualChannels
open MetricCodes.Spherical.HigherYoungAllRankGTCharacteristicResidue
open MetricCodes.Spherical.HigherYoungAllRankOrthogonalTensorPieriSourceSignatureInjectivity
open MetricCodes.Spherical.ThreeRowYoungBranching

theorem gtSignedEigenvectorSpan_mem_of_appendedPhysicalPaddedPieriChannel_orthogonal
    {r n : ℕ} (hn : 2 * (r + 1) + 4 ≤ n)
    (lam : Fin (r + 1) → ℕ)
    (hdom : Antitone (appendZeroWeight lam))
    (v : SpherePacking.Euclidean n ⊗[ℝ]
      HarmonicYoungSpace (n := n) lam)
    (happended :
      ∀ (hsource : Antitone
          (raiseWeight (appendZeroWeight lam) (Fin.last (r + 1))))
        (q : HarmonicYoungSpace (n := n)
          (raiseWeight (appendZeroWeight lam) (Fin.last (r + 1)))),
        ⟪v, physicalPaddedPieriChannel hn lam hdom
          (Sum.inl ⟨Fin.last (r + 1), hsource⟩) q⟫_ℝ = 0) :
    v ∈ gtSignedEigenvectorSpan (n := n) lam := by
  apply gtSignedEigenvectorSpan_mem_of_physicalPaddedPieriChannel_excluded
    hn lam hdom v
  intro i hnot q
  cases i with
  | inl row =>
      rcases row with ⟨row, hsource⟩
      change ¬ row ≠ Fin.last (r + 1) at hnot
      have hrow : row = Fin.last (r + 1) := Classical.byContradiction hnot
      subst row
      exact happended hsource q
  | inr row =>
      exact False.elim (hnot trivial)

theorem gtPhysicalStabilizerIntertwiner_mem_gtSignedEigenvectorSpan
    {r n : ℕ} (hn : 2 * (r + 2) + 5 ≤ n + 1)
    (lam : Fin (r + 2) → ℕ)
    (mu : Fin (r + 1) → ℕ) (hmu : Antitone mu)
    (B : HarmonicYoungSpace (n := n) mu →ₗ[ℝ]
      (SpherePacking.Euclidean (n + 1) ⊗[ℝ]
        HarmonicYoungSpace (n := n + 1) lam))
    (hB : ∀ a b : Fin n,
      B.comp (youngAmbientRotation mu a b) =
        (tensorAmbientRotation lam a.castSucc b.castSucc).comp B)
    (hdom : Antitone (appendZeroWeight lam))
    (p : HarmonicYoungSpace (n := n) mu) :
    B p ∈ gtSignedEigenvectorSpan (n := n + 1) lam := by
  apply gtSignedEigenvectorSpan_mem_of_appendedPhysicalPaddedPieriChannel_orthogonal
    (by omega) lam hdom (B p)
  intro hsource q
  change
    ⟪B p,
      zeroRowTransportPaddedPieriChannel lam
        (paddedOrthogonalTensorPieriChannel (by omega)
          (appendZeroWeight lam) hdom
          (Sum.inl ⟨Fin.last (r + 2), hsource⟩)) q⟫_ℝ = 0
  exact
    paddedOrthogonalTensorPieriChannel_appended_stabilizerIntertwiner_orthogonal
      lam mu hmu B hB hdom hsource hn p q

end AllRankGTTransverseSectorSignedSpan

end

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 3000000

open scoped BigOperators InnerProductSpace TensorProduct

namespace AllRankGTNormalizedTransverseCharacteristicAnnihilation

open MetricCodes.Spherical.HigherChannel
open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGelfandTsetlinCanonicalFibre
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTCompressedResolvent
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTCompressedResolventSpectral
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTRelativeCasimirProjector
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTRelativeCasimirZeroRowTransport
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTTransverseAppendedChannelOrthogonality
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTTransverseCasimirEmbedding
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTTransverseSectorSignedSpan
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTTransverseWignerEckartPhase
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRankBranching
open MetricCodes.Spherical.HigherHarmonicYoung.MixedSignature
open MetricCodes.Spherical.HigherRepresentationGraph
open MetricCodes.Spherical.HigherYoungAllRankGTAppendedRowLegality
open MetricCodes.Spherical.HigherYoungAllRankGTCharacteristicResidue
open MetricCodes.Spherical.HigherYoungAllRankOrthogonalTensorPieriActualChannels
open MetricCodes.Spherical.ThreeRowYoungBranching

theorem normalizedGTTransverseNegativeSector_mem_gtSignedEigenvectorSpan
    {r n : ℕ} (hn : 2 * (r + 2) + 5 ≤ n + 1)
    (lam : Fin (r + 2) → ℕ)
    (mu : Fin (r + 1) → ℕ) (kappa : Fin r → ℕ)
    (row : Fin (r + 1))
    (hnu : Interlaces lam (raiseWeight mu row))
    (hnuGram : PositiveGelfandTsetlinFischerGram
      (n := n) lam (raiseWeight mu row) hnu)
    (hfinite : FiniteInterlacing n mu kappa)
    (hraise : FiniteInterlacing n (raiseWeight mu row) kappa)
    (p : HarmonicYoungSpace (n := n) mu) :
    normalizedGTTransverseNegativeSector lam mu kappa row
      hnu hnuGram hfinite hraise p ∈
        gtSignedEigenvectorSpan (n := n + 1) lam := by
  let hdom : Antitone (appendZeroWeight lam) :=
    appendZeroWeight_antitone lam hnu.antitone_ambient
  apply gtSignedEigenvectorSpan_mem_of_appendedPhysicalPaddedPieriChannel_orthogonal
    (by omega) lam hdom
    (normalizedGTTransverseNegativeSector
      lam mu kappa row hnu hnuGram hfinite hraise p)
  intro hsource q
  change
    ⟪normalizedGTTransverseNegativeSector
        lam mu kappa row hnu hnuGram hfinite hraise p,
      zeroRowTransportPaddedPieriChannel lam
        (paddedOrthogonalTensorPieriChannel (by omega)
          (appendZeroWeight lam) hdom
          (Sum.inl ⟨Fin.last (r + 2), hsource⟩)) q⟫_ℝ = 0
  exact
    paddedOrthogonalTensorPieriChannel_appended_normalizedGTTransverseNegativeSector_orthogonal
      lam mu kappa row hnu hnuGram hfinite hraise hdom hsource hn p q

theorem normalizedGTTransversePositiveSector_mem_gtSignedEigenvectorSpan
    {r n : ℕ} (hn : 2 * (r + 2) + 5 ≤ n + 1)
    (lam : Fin (r + 2) → ℕ)
    (mu nu : Fin (r + 1) → ℕ) (row : Fin (r + 1))
    (hmunu : mu = raiseWeight nu row)
    (hmu : Interlaces lam mu)
    (hnu : Interlaces lam nu)
    (hnuGram : PositiveGelfandTsetlinFischerGram
      (n := n) lam nu hnu)
    (p : HarmonicYoungSpace (n := n) mu) :
    normalizedGTTransversePositiveSector lam mu nu row
      hmunu hmu hnu hnuGram p ∈
        gtSignedEigenvectorSpan (n := n + 1) lam := by
  let hdom : Antitone (appendZeroWeight lam) :=
    appendZeroWeight_antitone lam hmu.antitone_ambient
  apply gtSignedEigenvectorSpan_mem_of_appendedPhysicalPaddedPieriChannel_orthogonal
    (by omega) lam hdom
    (normalizedGTTransversePositiveSector
      lam mu nu row hmunu hmu hnu hnuGram p)
  intro hsource q
  change
    ⟪normalizedGTTransversePositiveSector
        lam mu nu row hmunu hmu hnu hnuGram p,
      zeroRowTransportPaddedPieriChannel lam
        (paddedOrthogonalTensorPieriChannel (by omega)
          (appendZeroWeight lam) hdom
          (Sum.inl ⟨Fin.last (r + 2), hsource⟩)) q⟫_ℝ = 0
  exact
    paddedOrthogonalTensorPieriChannel_appended_normalizedGTTransversePositiveSector_orthogonal
      lam mu nu row hmunu hmu hnu hnuGram hdom hsource hn p q

theorem normalizedGTTransverseNegativeSector_characteristic_aeval_eq_zero
    {r n : ℕ} (hn : 2 * (r + 2) + 5 ≤ n + 1)
    (lam : Fin (r + 2) → ℕ)
    (mu : Fin (r + 1) → ℕ) (kappa : Fin r → ℕ)
    (row : Fin (r + 1))
    (hnu : Interlaces lam (raiseWeight mu row))
    (hnuGram : PositiveGelfandTsetlinFischerGram
      (n := n) lam (raiseWeight mu row) hnu)
    (hfinite : FiniteInterlacing n mu kappa)
    (hraise : FiniteInterlacing n (raiseWeight mu row) kappa)
    (p : HarmonicYoungSpace (n := n) mu) :
    Polynomial.aeval (gtRelativeCasimir (n := n + 1) lam)
        (gtChannelCharacteristicPolynomial (n + 1) lam)
        (normalizedGTTransverseNegativeSector lam mu kappa row
          hnu hnuGram hfinite hraise p) = 0 :=
  gtSignedEigenvectorSpan_le_characteristic_ker lam
    (normalizedGTTransverseNegativeSector_mem_gtSignedEigenvectorSpan
      hn lam mu kappa row hnu hnuGram hfinite hraise p)

theorem normalizedGTTransversePositiveSector_characteristic_aeval_eq_zero
    {r n : ℕ} (hn : 2 * (r + 2) + 5 ≤ n + 1)
    (lam : Fin (r + 2) → ℕ)
    (mu nu : Fin (r + 1) → ℕ) (row : Fin (r + 1))
    (hmunu : mu = raiseWeight nu row)
    (hmu : Interlaces lam mu)
    (hnu : Interlaces lam nu)
    (hnuGram : PositiveGelfandTsetlinFischerGram
      (n := n) lam nu hnu)
    (p : HarmonicYoungSpace (n := n) mu) :
    Polynomial.aeval (gtRelativeCasimir (n := n + 1) lam)
        (gtChannelCharacteristicPolynomial (n + 1) lam)
        (normalizedGTTransversePositiveSector lam mu nu row
          hmunu hmu hnu hnuGram p) = 0 :=
  gtSignedEigenvectorSpan_le_characteristic_ker lam
    (normalizedGTTransversePositiveSector_mem_gtSignedEigenvectorSpan
      hn lam mu nu row hmunu hmu hnu hnuGram p)

end AllRankGTNormalizedTransverseCharacteristicAnnihilation

end

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 2500000

open scoped BigOperators InnerProductSpace TensorProduct

namespace AllRankGTWallTransverseCompression

open MetricCodes.Spherical.HigherChannel
open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGelfandTsetlinCanonicalFibre
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTCompressedResolvent
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTTransverseCasimirEmbedding
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRowMickelssonWeightHomogeneity
open MetricCodes.Spherical.HigherHarmonicYoung.BranchingDimension
open MetricCodes.Spherical.HigherHarmonicYoung.ClebschRotation
open MetricCodes.Spherical.HigherHarmonicYoung.MixedSignature
open MetricCodes.Spherical.HigherRepresentationGraph (Interlaces)
open MetricCodes.Spherical.HigherYoungAllRankCanonicalGelfandTsetlinCompleteness
open MetricCodes.Spherical.ThreeRowYoungBranching

def gtWallFullBranchOfSignature {r : ℕ}
    (lam signature : Fin (r + 1) → ℕ)
    (hupper : ∀ i, signature i ≤ lam i)
    (hlower : ∀ i : Fin r, lam i.succ ≤ signature i.castSucc) :
    FullBranchWeight lam :=
  ⟨fun i => ⟨signature i, Nat.lt_succ_of_le (hupper i)⟩,
    fun i => hlower i⟩

theorem exists_fullBranchSignature_wall_of_last_pos {r : ℕ}
    (lam : Fin (r + 2) → ℕ) (mu : Fin (r + 1) → ℕ)
    (h : Interlaces lam mu)
    (hlast : 0 < lam (Fin.last (r + 1))) :
    ∃ nu : FullBranchWeight lam,
      fullBranchSignature nu =
        raiseWeight (appendZeroWeight mu) (Fin.last (r + 1)) := by
  let signature : Fin (r + 2) → ℕ :=
    raiseWeight (appendZeroWeight mu) (Fin.last (r + 1))
  have hupper : ∀ i, signature i ≤ lam i := by
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa [signature, raiseWeight] using
        (show 1 ≤ lam (Fin.last (r + 1)) by omega)
    · simpa [signature, raiseWeight, Fin.castSucc_ne_last] using (h j).1
  have hlower : ∀ i : Fin (r + 1),
      lam i.succ ≤ signature i.castSucc := by
    intro i
    simpa [signature, raiseWeight, Fin.castSucc_ne_last] using (h i).2
  exact ⟨gtWallFullBranchOfSignature lam signature hupper hlower, rfl⟩

def gtWallFullBranch
    {r : ℕ} (lam : Fin (r + 2) → ℕ) (mu : Fin (r + 1) → ℕ)
    (h : Interlaces lam mu)
    (hlast : 0 < lam (Fin.last (r + 1))) : FullBranchWeight lam :=
  Classical.choose (exists_fullBranchSignature_wall_of_last_pos
    lam mu h hlast)

@[simp] theorem gtWallFullBranch_signature
    {r : ℕ} (lam : Fin (r + 2) → ℕ) (mu : Fin (r + 1) → ℕ)
    (h : Interlaces lam mu)
    (hlast : 0 < lam (Fin.last (r + 1))) :
    fullBranchSignature (gtWallFullBranch lam mu h hlast) =
      raiseWeight (appendZeroWeight mu) (Fin.last (r + 1)) :=
  Classical.choose_spec
    (exists_fullBranchSignature_wall_of_last_pos lam mu h hlast)

def gtWallCanonicalFullBranchFibre
    {r n : ℕ} (lam : Fin (r + 2) → ℕ) (mu : Fin (r + 1) → ℕ)
    (h : Interlaces lam mu)
    (hn : 2 * (r + 1) + 5 ≤ n + 1)
    (hlast : 0 < lam (Fin.last (r + 1))) :
    HarmonicYoungSpace (n := n)
        (raiseWeight (appendZeroWeight mu) (Fin.last (r + 1))) →ₗᵢ[ℝ]
      HarmonicYoungSpace (n := n + 1) lam :=
  (gtWallFullBranch_signature lam mu h hlast) ▸
    canonicalFullBranchFibre lam hn (gtWallFullBranch lam mu h hlast)

def gtTransverseWallTensorEmbedding
    {r n : ℕ} (lam : Fin (r + 2) → ℕ) (mu : Fin (r + 1) → ℕ)
    (h : Interlaces lam mu)
    (hn : 2 * (r + 1) + 5 ≤ n + 1)
    (hlast : 0 < lam (Fin.last (r + 1))) :
    (SpherePacking.Euclidean n ⊗[ℝ]
      HarmonicYoungSpace (n := n)
        (raiseWeight (appendZeroWeight mu) (Fin.last (r + 1)))) →ₗᵢ[ℝ]
      (SpherePacking.Euclidean (n + 1) ⊗[ℝ]
        HarmonicYoungSpace (n := n + 1) lam) :=
  TensorProduct.mapIsometry (gtTransverseEuclideanIsometry n)
    (gtWallCanonicalFullBranchFibre lam mu h hn hlast)

def gtTransverseWallSector
    {r n : ℕ} (lam : Fin (r + 2) → ℕ) (mu : Fin (r + 1) → ℕ)
    (h : Interlaces lam mu)
    (hn : 2 * (r + 1) + 5 ≤ n + 1)
    (hlast : 0 < lam (Fin.last (r + 1))) :
    HarmonicYoungSpace (n := n) mu →ₗ[ℝ]
      (SpherePacking.Euclidean (n + 1) ⊗[ℝ]
        HarmonicYoungSpace (n := n + 1) lam) :=
  (gtTransverseWallTensorEmbedding
    lam mu h hn hlast).toLinearMap.comp
      ((youngClebschRaise
        (raiseWeight (appendZeroWeight mu) (Fin.last (r + 1)))
        (appendZeroWeight mu)
        (sum_raiseWeight (appendZeroWeight mu) (Fin.last (r + 1)))
        (Fin.last (r + 1))).comp
          (appendZeroRowIsometryEquiv mu).toLinearMap)

end AllRankGTWallTransverseCompression

end

noncomputable section

set_option autoImplicit false

open scoped BigOperators InnerProductSpace TensorProduct

namespace AllRankGTWallSectorGram

open MetricCodes.Spherical.HigherChannel
open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankCanonicalEdgeRaisingGram
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTWallTransverseCompression
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRankBranching
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRankInternalRowLowerGram
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRowMickelssonWeightHomogeneity
open MetricCodes.Spherical.HigherRepresentationGraph (Interlaces)
open MetricCodes.Spherical.ThreeRowYoungBranching

def gtWallSectorGram {r : ℕ} (n : ℕ) (mu : Fin (r + 1) → ℕ) : ℝ :=
  internalRowLowerGramScalar
      (raiseWeight (appendZeroWeight mu) (Fin.last (r + 1)))
      (Fin.last (r + 1)) *
    weylEdgeRatio n (appendZeroWeight mu) (Fin.last (r + 1))

theorem gtWallZeroRow_finiteInterlacing
    {r n : ℕ} (lam : Fin (r + 2) → ℕ)
    (mu : Fin (r + 1) → ℕ) (h : Interlaces lam mu)
    (hn : 2 * (r + 1) + 5 ≤ n + 1) :
    FiniteInterlacing n (appendZeroWeight mu) mu := by
  refine ⟨by omega, ?_⟩
  intro row
  constructor
  · simp
  · refine Fin.lastCases ?_ (fun row => ?_) row
    · simp
    · simpa only [← Fin.castSucc_succ, appendZeroWeight_castSucc] using
        (interlaces_antitone_stabilizer h)
          (Fin.castSucc_le_succ row)

theorem gtWallRaisedZeroRow_finiteInterlacing
    {r n : ℕ} (lam : Fin (r + 2) → ℕ)
    (mu : Fin (r + 1) → ℕ) (h : Interlaces lam mu)
    (hn : 2 * (r + 1) + 5 ≤ n + 1)
    (hlast : 0 < lam (Fin.last (r + 1))) :
    FiniteInterlacing n
      (raiseWeight (appendZeroWeight mu) (Fin.last (r + 1))) mu := by
  have hmuLast : 0 < mu (Fin.last r) := by
    have hbound := (h (Fin.last r)).2
    have hbound' : lam (Fin.last (r + 1)) ≤ mu (Fin.last r) := by
      simpa using hbound
    omega
  refine ⟨by omega, ?_⟩
  intro row
  constructor
  · simp [raiseWeight, Fin.castSucc_ne_last]
  · refine Fin.lastCases ?_ (fun row => ?_) row
    · simpa [raiseWeight] using
        (show 1 ≤ mu (Fin.last r) by omega)
    · simpa [raiseWeight, ← Fin.castSucc_succ,
        Fin.castSucc_ne_last] using
        (interlaces_antitone_stabilizer h)
          (Fin.castSucc_le_succ row)

theorem gtWallSectorGram_pos
    {r n : ℕ} (lam : Fin (r + 2) → ℕ)
    (mu : Fin (r + 1) → ℕ) (h : Interlaces lam mu)
    (hn : 2 * (r + 1) + 5 ≤ n + 1)
    (hlast : 0 < lam (Fin.last (r + 1))) :
    0 < gtWallSectorGram n mu := by
  obtain ⟨raisingGram, hpositive, _, heq⟩ :=
    canonicalEdgeRaisingGram (appendZeroWeight mu) mu
      (Fin.last (r + 1))
      (gtWallZeroRow_finiteInterlacing lam mu h hn)
      (gtWallRaisedZeroRow_finiteInterlacing lam mu h hn hlast)
  change 0 <
    internalRowLowerGramScalar
        (raiseWeight (appendZeroWeight mu) (Fin.last (r + 1)))
        (Fin.last (r + 1)) *
      weylEdgeRatio n (appendZeroWeight mu) (Fin.last (r + 1))
  rw [← heq]
  exact hpositive

theorem gtTransverseWallSector_inner
    {r n : ℕ} (lam : Fin (r + 2) → ℕ)
    (mu : Fin (r + 1) → ℕ) (h : Interlaces lam mu)
    (hn : 2 * (r + 1) + 5 ≤ n + 1)
    (hlast : 0 < lam (Fin.last (r + 1)))
    (p q : HarmonicYoungSpace (n := n) mu) :
    ⟪gtTransverseWallSector lam mu h hn hlast p,
      gtTransverseWallSector lam mu h hn hlast q⟫_ℝ =
      gtWallSectorGram n mu * ⟪p, q⟫_ℝ := by
  obtain ⟨raisingGram, _, hinner, heq⟩ :=
    canonicalEdgeRaisingGram (appendZeroWeight mu) mu
      (Fin.last (r + 1))
      (gtWallZeroRow_finiteInterlacing lam mu h hn)
      (gtWallRaisedZeroRow_finiteInterlacing lam mu h hn hlast)
  change
    ⟪gtTransverseWallTensorEmbedding lam mu h hn hlast
        (youngClebschRaise
          (raiseWeight (appendZeroWeight mu) (Fin.last (r + 1)))
          (appendZeroWeight mu)
          (sum_raiseWeight (appendZeroWeight mu) (Fin.last (r + 1)))
          (Fin.last (r + 1)) (appendZeroRowIsometryEquiv mu p)),
      gtTransverseWallTensorEmbedding lam mu h hn hlast
        (youngClebschRaise
          (raiseWeight (appendZeroWeight mu) (Fin.last (r + 1)))
          (appendZeroWeight mu)
          (sum_raiseWeight (appendZeroWeight mu) (Fin.last (r + 1)))
          (Fin.last (r + 1)) (appendZeroRowIsometryEquiv mu q))⟫_ℝ = _
  calc
    _ = ⟪youngClebschRaise
          (raiseWeight (appendZeroWeight mu) (Fin.last (r + 1)))
          (appendZeroWeight mu)
          (sum_raiseWeight (appendZeroWeight mu) (Fin.last (r + 1)))
          (Fin.last (r + 1)) (appendZeroRowIsometryEquiv mu p),
        youngClebschRaise
          (raiseWeight (appendZeroWeight mu) (Fin.last (r + 1)))
          (appendZeroWeight mu)
          (sum_raiseWeight (appendZeroWeight mu) (Fin.last (r + 1)))
          (Fin.last (r + 1)) (appendZeroRowIsometryEquiv mu q)⟫_ℝ :=
      (gtTransverseWallTensorEmbedding lam mu h hn hlast).inner_map_map _ _
    _ = raisingGram *
          ⟪appendZeroRowIsometryEquiv mu p,
            appendZeroRowIsometryEquiv mu q⟫_ℝ := hinner _ _
    _ = raisingGram * ⟪p, q⟫_ℝ :=
      congrArg (fun x : ℝ => raisingGram * x)
        ((appendZeroRowIsometryEquiv mu).inner_map_map p q)
    _ = gtWallSectorGram n mu * ⟪p, q⟫_ℝ := by
      rw [heq]
      rfl

end AllRankGTWallSectorGram

end

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 600000

open scoped BigOperators InnerProductSpace TensorProduct

namespace AllRankGTWallTransverseCompression

open MetricCodes.Spherical.HigherChannel
open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGelfandTsetlinCanonicalFibre
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTCompressedResolvent
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTRelativeCasimirProjector
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTRelativeCasimirPureAxis
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTStabilizerCasimirShift
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTTransverseCasimirEmbedding
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTTransverseTangentialCompression
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTTransverseTensorRelativeCompression
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRowMickelssonWeightHomogeneity
open MetricCodes.Spherical.HigherHarmonicYoung.BranchingDimension
open MetricCodes.Spherical.HigherHarmonicYoung.ClebschRotation
open MetricCodes.Spherical.HigherHarmonicYoung.MixedSignature
open MetricCodes.Spherical.HigherRepresentationGraph (Interlaces)
open MetricCodes.Spherical.HigherYoungAllRankCanonicalGelfandTsetlinCompleteness
open MetricCodes.Spherical.ThreeRowYoungBranching

theorem stabilizerIsometry_rotation_adjoint_compression
    {s r n : ℕ} (lam : Fin (r + 1) → ℕ)
    (nu : Fin (s + 1) → ℕ)
    (F : HarmonicYoungSpace (n := n) nu →ₗᵢ[ℝ]
      HarmonicYoungSpace (n := n + 1) lam)
    (hF : ∀ a b : Fin n,
      F.toLinearMap.comp (youngAmbientRotation nu a b) =
        (youngAmbientRotation lam a.castSucc b.castSucc).comp F.toLinearMap)
    (a b : Fin n) :
    F.toLinearMap.adjoint.comp
      ((youngAmbientRotation lam a.castSucc b.castSucc).comp F.toLinearMap) =
      youngAmbientRotation nu a b := by
  rw [← hF a b, ← LinearMap.comp_assoc,
    F.adjoint_comp_self', LinearMap.id_comp]

def transverseTensorEmbeddingOfStabilizerIsometry
    {s r n : ℕ} (lam : Fin (r + 1) → ℕ)
    (nu : Fin (s + 1) → ℕ)
    (F : HarmonicYoungSpace (n := n) nu →ₗᵢ[ℝ]
      HarmonicYoungSpace (n := n + 1) lam) :
    (SpherePacking.Euclidean n ⊗[ℝ]
      HarmonicYoungSpace (n := n) nu) →ₗᵢ[ℝ]
      (SpherePacking.Euclidean (n + 1) ⊗[ℝ]
        HarmonicYoungSpace (n := n + 1) lam) :=
  TensorProduct.mapIsometry (gtTransverseEuclideanIsometry n) F

theorem transverseTensorEmbeddingOfStabilizerIsometry_rotationTerm
    {s r n : ℕ} (lam : Fin (r + 1) → ℕ)
    (nu : Fin (s + 1) → ℕ)
    (F : HarmonicYoungSpace (n := n) nu →ₗᵢ[ℝ]
      HarmonicYoungSpace (n := n + 1) lam)
    (a b : Fin (n + 1)) :
    (transverseTensorEmbeddingOfStabilizerIsometry lam nu F).toLinearMap.adjoint.comp
        ((TensorProduct.map (euclideanAmbientRotation a b)
          (youngAmbientRotation lam a b)).comp
          (transverseTensorEmbeddingOfStabilizerIsometry lam nu F).toLinearMap) =
      TensorProduct.map
        ((gtTransverseEuclideanIsometry n).toLinearMap.adjoint.comp
          ((euclideanAmbientRotation a b).comp
            (gtTransverseEuclideanIsometry n).toLinearMap))
        (F.toLinearMap.adjoint.comp
          ((youngAmbientRotation lam a b).comp F.toLinearMap)) := by
  change
    (TensorProduct.map
      (gtTransverseEuclideanIsometry n).toLinearMap F.toLinearMap).adjoint.comp
        ((TensorProduct.map (euclideanAmbientRotation a b)
          (youngAmbientRotation lam a b)).comp
          (TensorProduct.map
            (gtTransverseEuclideanIsometry n).toLinearMap F.toLinearMap)) = _
  rw [TensorProduct.adjoint_map]
  apply TensorProduct.ext
  ext v p
  rfl

theorem transverseTensorEmbeddingOfStabilizerIsometry_mixedRotation
    {s r n : ℕ} (lam : Fin (r + 1) → ℕ)
    (nu : Fin (s + 1) → ℕ)
    (F : HarmonicYoungSpace (n := n) nu →ₗᵢ[ℝ]
      HarmonicYoungSpace (n := n + 1) lam)
    (hF : ∀ a b : Fin n,
      F.toLinearMap.comp (youngAmbientRotation nu a b) =
        (youngAmbientRotation lam a.castSucc b.castSucc).comp F.toLinearMap) :
    (transverseTensorEmbeddingOfStabilizerIsometry lam nu F).toLinearMap.adjoint.comp
        ((gtMixedRotationOperator (n := n + 1) lam).comp
          (transverseTensorEmbeddingOfStabilizerIsometry lam nu F).toLinearMap) =
      gtMixedRotationOperator (n := n) nu := by
  let I := (transverseTensorEmbeddingOfStabilizerIsometry lam nu F).toLinearMap
  have htangential (a b : Fin n) :
      I.adjoint.comp
          ((TensorProduct.map
            (euclideanAmbientRotation a.castSucc b.castSucc)
            (youngAmbientRotation lam a.castSucc b.castSucc)).comp I) =
        TensorProduct.map (euclideanAmbientRotation a b)
          (youngAmbientRotation nu a b) := by
    change
      (transverseTensorEmbeddingOfStabilizerIsometry lam nu F).toLinearMap.adjoint.comp
          ((TensorProduct.map
            (euclideanAmbientRotation a.castSucc b.castSucc)
            (youngAmbientRotation lam a.castSucc b.castSucc)).comp
            (transverseTensorEmbeddingOfStabilizerIsometry lam nu F).toLinearMap) = _
    rw [transverseTensorEmbeddingOfStabilizerIsometry_rotationTerm,
      gtTransverseEuclideanIsometry_rotation_adjoint_compression,
      stabilizerIsometry_rotation_adjoint_compression lam nu F hF]
  have hcross (a : Fin n) :
      I.adjoint.comp
          ((TensorProduct.map
            (euclideanAmbientRotation a.castSucc (Fin.last n))
            (youngAmbientRotation lam a.castSucc (Fin.last n))).comp I) = 0 := by
    change
      (transverseTensorEmbeddingOfStabilizerIsometry lam nu F).toLinearMap.adjoint.comp
          ((TensorProduct.map
            (euclideanAmbientRotation a.castSucc (Fin.last n))
            (youngAmbientRotation lam a.castSucc (Fin.last n))).comp
            (transverseTensorEmbeddingOfStabilizerIsometry lam nu F).toLinearMap) = 0
    rw [transverseTensorEmbeddingOfStabilizerIsometry_rotationTerm,
      gtTransverseEuclideanIsometry_cross_rotation_compression]
    apply TensorProduct.ext
    ext v p
    simp
  have hcrossSwap (a : Fin n) :
      I.adjoint.comp
          ((TensorProduct.map
            (euclideanAmbientRotation (Fin.last n) a.castSucc)
            (youngAmbientRotation lam (Fin.last n) a.castSucc)).comp I) = 0 := by
    change
      (transverseTensorEmbeddingOfStabilizerIsometry lam nu F).toLinearMap.adjoint.comp
          ((TensorProduct.map
            (euclideanAmbientRotation (Fin.last n) a.castSucc)
            (youngAmbientRotation lam (Fin.last n) a.castSucc)).comp
            (transverseTensorEmbeddingOfStabilizerIsometry lam nu F).toLinearMap) = 0
    rw [transverseTensorEmbeddingOfStabilizerIsometry_rotationTerm,
      gtTransverseEuclideanIsometry_cross_rotation_compression_swap]
    apply TensorProduct.ext
    ext v p
    simp
  have hlast :
      I.adjoint.comp
          ((TensorProduct.map
            (euclideanAmbientRotation (Fin.last n) (Fin.last n))
            (youngAmbientRotation lam (Fin.last n) (Fin.last n))).comp I) = 0 := by
    change
      (transverseTensorEmbeddingOfStabilizerIsometry lam nu F).toLinearMap.adjoint.comp
          ((TensorProduct.map
            (euclideanAmbientRotation (Fin.last n) (Fin.last n))
            (youngAmbientRotation lam (Fin.last n) (Fin.last n))).comp
            (transverseTensorEmbeddingOfStabilizerIsometry lam nu F).toLinearMap) = 0
    rw [transverseTensorEmbeddingOfStabilizerIsometry_rotationTerm]
    have hzero : euclideanAmbientRotation (Fin.last n) (Fin.last n) = 0 := by
      apply LinearMap.ext
      intro v
      simp [euclideanAmbientRotation_apply]
    rw [hzero]
    simp
  unfold gtMixedRotationOperator
  change I.adjoint.comp ((∑ a : Fin (n + 1), ∑ b : Fin (n + 1),
    TensorProduct.map (euclideanAmbientRotation a b)
      (youngAmbientRotation lam a b)).comp I) = _
  apply TensorProduct.ext'
  intro v p
  simp only [LinearMap.comp_apply, LinearMap.sum_apply, map_sum]
  rw [Fin.sum_univ_castSucc]
  simp_rw [Fin.sum_univ_castSucc]
  have htangential' (a b : Fin n) :=
    LinearMap.congr_fun (htangential a b) (v ⊗ₜ[ℝ] p)
  have hcross' (a : Fin n) :=
    LinearMap.congr_fun (hcross a) (v ⊗ₜ[ℝ] p)
  have hcrossSwap' (a : Fin n) :=
    LinearMap.congr_fun (hcrossSwap a) (v ⊗ₜ[ℝ] p)
  have hlast' := LinearMap.congr_fun hlast (v ⊗ₜ[ℝ] p)
  simp only [LinearMap.comp_apply, LinearMap.zero_apply] at htangential' hcross' hcrossSwap' hlast'
  simp only [htangential', hcross', hcrossSwap', hlast',
    Finset.sum_const_zero, add_zero]

theorem transverseTensorEmbeddingOfStabilizerIsometry_relativeCasimir
    {s r n : ℕ} (lam : Fin (r + 1) → ℕ)
    (nu : Fin (s + 1) → ℕ)
    (F : HarmonicYoungSpace (n := n) nu →ₗᵢ[ℝ]
      HarmonicYoungSpace (n := n + 1) lam)
    (hF : ∀ a b : Fin n,
      F.toLinearMap.comp (youngAmbientRotation nu a b) =
        (youngAmbientRotation lam a.castSucc b.castSucc).comp F.toLinearMap) :
    (transverseTensorEmbeddingOfStabilizerIsometry lam nu F).toLinearMap.adjoint.comp
        ((gtRelativeCasimir (n := n + 1) lam).comp
          (transverseTensorEmbeddingOfStabilizerIsometry lam nu F).toLinearMap) =
      gtStabilizerShiftedRelativeCasimir nu := by
  rw [gtRelativeCasimir_eq_scalar_sub_mixed (n := n + 1) lam,
    gtStabilizerShiftedRelativeCasimir,
    gtRelativeCasimir_eq_scalar_sub_mixed (n := n) nu]
  simp only [LinearMap.sub_comp, LinearMap.smul_comp,
    LinearMap.id_comp, LinearMap.comp_sub, LinearMap.comp_smul]
  rw [(transverseTensorEmbeddingOfStabilizerIsometry
    lam nu F).adjoint_comp_self',
    transverseTensorEmbeddingOfStabilizerIsometry_mixedRotation
      lam nu F hF]
  norm_num
  module

theorem stabilizerShift_appendZeroWeight_last_add_half_eq_wall
    {r n : ℕ} (mu : Fin (r + 1) → ℕ) :
    stabilizerShift (n + 1) (appendZeroWeight mu) (Fin.last (r + 1)) +
        (1 / 2 : ℝ) = wallShift (n + 1) (r + 1) := by
  simp only [stabilizerShift, wallShift, appendZeroWeight_last,
    Nat.cast_zero, Nat.cast_add, Nat.cast_one, Fin.val_last]
  ring

theorem gtStabilizerShiftedRelativeCasimir_terminal_youngClebschRaise
    {r n : ℕ} (mu : Fin (r + 1) → ℕ)
    (p : HarmonicYoungSpace (n := n) (appendZeroWeight mu)) :
    gtStabilizerShiftedRelativeCasimir
      (raiseWeight (appendZeroWeight mu) (Fin.last (r + 1)))
      (youngClebschRaise
        (raiseWeight (appendZeroWeight mu) (Fin.last (r + 1)))
        (appendZeroWeight mu)
        (sum_raiseWeight (appendZeroWeight mu) (Fin.last (r + 1)))
        (Fin.last (r + 1)) p) =
      (-wallShift (n + 1) (r + 1)) •
        youngClebschRaise
          (raiseWeight (appendZeroWeight mu) (Fin.last (r + 1)))
          (appendZeroWeight mu)
          (sum_raiseWeight (appendZeroWeight mu) (Fin.last (r + 1)))
          (Fin.last (r + 1)) p := by
  rw [gtStabilizerShiftedRelativeCasimir_raiseTarget_channel
    (appendZeroWeight mu) (Fin.last (r + 1))
    (youngClebschRaise
      (raiseWeight (appendZeroWeight mu) (Fin.last (r + 1)))
      (appendZeroWeight mu)
      (sum_raiseWeight (appendZeroWeight mu) (Fin.last (r + 1)))
      (Fin.last (r + 1)))
    (fun a b => youngClebschRaise_rotation_intertwine
      (raiseWeight (appendZeroWeight mu) (Fin.last (r + 1)))
      (appendZeroWeight mu)
      (sum_raiseWeight (appendZeroWeight mu) (Fin.last (r + 1)))
      (Fin.last (r + 1)) a b) p]
  simp only [MetricCodes.Spherical.HigherYoungAllRankGTArrowheadSchurComplement.gtStabilizerArrowheadNode_neg]
  congr 1
  linarith [stabilizerShift_appendZeroWeight_last_add_half_eq_wall
    (n := n) mu]

@[simp] theorem gtTransverseWallTensorEmbedding_tmul
    {r n : ℕ} (lam : Fin (r + 2) → ℕ) (mu : Fin (r + 1) → ℕ)
    (h : Interlaces lam mu)
    (hn : 2 * (r + 1) + 5 ≤ n + 1)
    (hlast : 0 < lam (Fin.last (r + 1)))
    (v : SpherePacking.Euclidean n)
    (p : HarmonicYoungSpace (n := n)
      (raiseWeight (appendZeroWeight mu) (Fin.last (r + 1)))) :
    gtTransverseWallTensorEmbedding lam mu h hn hlast (v ⊗ₜ[ℝ] p) =
      gtTransverseEuclideanIsometry n v ⊗ₜ[ℝ]
        gtWallCanonicalFullBranchFibre lam mu h hn hlast p := by
  change
    TensorProduct.map
      (gtTransverseEuclideanIsometry n).toLinearMap
      (gtWallCanonicalFullBranchFibre lam mu h hn hlast).toLinearMap
      (v ⊗ₜ[ℝ] p) = _
  exact TensorProduct.map_tmul
    (gtTransverseEuclideanIsometry n).toLinearMap
    (gtWallCanonicalFullBranchFibre lam mu h hn hlast).toLinearMap v p

theorem gtTransverseWallTensorEmbedding_axis_inner_eq_zero
    {r n : ℕ} (lam : Fin (r + 2) → ℕ) (mu : Fin (r + 1) → ℕ)
    (h : Interlaces lam mu)
    (hn : 2 * (r + 1) + 5 ≤ n + 1)
    (hlast : 0 < lam (Fin.last (r + 1)))
    (hgram : PositiveGelfandTsetlinFischerGram (n := n) lam mu h)
    (x : SpherePacking.Euclidean n ⊗[ℝ]
      HarmonicYoungSpace (n := n)
        (raiseWeight (appendZeroWeight mu) (Fin.last (r + 1))))
    (q : HarmonicYoungSpace (n := n) mu) :
    ⟪gtTransverseWallTensorEmbedding lam mu h hn hlast x,
      canonicalGelfandTsetlinAxisTensor lam mu h hgram q⟫_ℝ = 0 := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul v p =>
      rw [gtTransverseWallTensorEmbedding_tmul,
        canonicalGelfandTsetlinAxisTensor_apply,
        TensorProduct.inner_tmul,
        gtTransverseEuclideanIsometry_orthogonal_last]
      simp
  | add x y hx hy =>
      rw [map_add, inner_add_left, hx, hy, zero_add]

theorem gtTransverseWallSector_axis_inner_eq_zero
    {r n : ℕ} (lam : Fin (r + 2) → ℕ) (mu : Fin (r + 1) → ℕ)
    (h : Interlaces lam mu)
    (hn : 2 * (r + 1) + 5 ≤ n + 1)
    (hlast : 0 < lam (Fin.last (r + 1)))
    (hgram : PositiveGelfandTsetlinFischerGram (n := n) lam mu h)
    (p q : HarmonicYoungSpace (n := n) mu) :
    ⟪gtTransverseWallSector lam mu h hn hlast p,
      canonicalGelfandTsetlinAxisTensor lam mu h hgram q⟫_ℝ = 0 := by
  exact gtTransverseWallTensorEmbedding_axis_inner_eq_zero
    lam mu h hn hlast hgram
    (youngClebschRaise
      (raiseWeight (appendZeroWeight mu) (Fin.last (r + 1)))
      (appendZeroWeight mu)
      (sum_raiseWeight (appendZeroWeight mu) (Fin.last (r + 1)))
      (Fin.last (r + 1)) (appendZeroRowIsometryEquiv mu p)) q

private theorem transportedFullBranchFibre_rotation_intertwine_metriccodes2_5c2d5a44
    {r n : ℕ} (lam : Fin (r + 2) → ℕ)
    (hn : 2 * (r + 1) + 5 ≤ n + 1)
    (nu : FullBranchWeight lam)
    (sigma : Fin (r + 2) → ℕ)
    (hsigma : fullBranchSignature nu = sigma)
    (a b : Fin n) :
    let F : HarmonicYoungSpace (n := n) sigma →ₗᵢ[ℝ]
      HarmonicYoungSpace (n := n + 1) lam :=
        hsigma ▸ canonicalFullBranchFibre lam hn nu
    F.toLinearMap.comp (youngAmbientRotation sigma a b) =
      (youngAmbientRotation lam a.castSucc b.castSucc).comp F.toLinearMap := by
  subst sigma
  exact canonicalFullBranchFibre_rotation_intertwine lam hn nu a b

theorem gtWallCanonicalFullBranchFibre_rotation_intertwine
    {r n : ℕ} (lam : Fin (r + 2) → ℕ)
    (mu : Fin (r + 1) → ℕ) (h : Interlaces lam mu)
    (hn : 2 * (r + 1) + 5 ≤ n + 1)
    (hlast : 0 < lam (Fin.last (r + 1)))
    (a b : Fin n) :
    (gtWallCanonicalFullBranchFibre lam mu h hn hlast).toLinearMap.comp
      (youngAmbientRotation
        (raiseWeight (appendZeroWeight mu) (Fin.last (r + 1))) a b) =
      (youngAmbientRotation lam a.castSucc b.castSucc).comp
        (gtWallCanonicalFullBranchFibre lam mu h hn hlast).toLinearMap :=
  transportedFullBranchFibre_rotation_intertwine_metriccodes2_5c2d5a44 lam hn
    (gtWallFullBranch lam mu h hlast)
    (raiseWeight (appendZeroWeight mu) (Fin.last (r + 1)))
    (gtWallFullBranch_signature lam mu h hlast) a b

theorem gtTransverseWallTensorEmbedding_relativeCasimir_compression
    {r n : ℕ} (lam : Fin (r + 2) → ℕ)
    (mu : Fin (r + 1) → ℕ) (h : Interlaces lam mu)
    (hn : 2 * (r + 1) + 5 ≤ n + 1)
    (hlast : 0 < lam (Fin.last (r + 1))) :
    (gtTransverseWallTensorEmbedding lam mu h hn hlast).toLinearMap.adjoint.comp
        ((gtRelativeCasimir (n := n + 1) lam).comp
          (gtTransverseWallTensorEmbedding lam mu h hn hlast).toLinearMap) =
      gtStabilizerShiftedRelativeCasimir
        (raiseWeight (appendZeroWeight mu) (Fin.last (r + 1))) := by
  exact transverseTensorEmbeddingOfStabilizerIsometry_relativeCasimir
    lam (raiseWeight (appendZeroWeight mu) (Fin.last (r + 1)))
    (gtWallCanonicalFullBranchFibre lam mu h hn hlast)
    (gtWallCanonicalFullBranchFibre_rotation_intertwine
      lam mu h hn hlast)

theorem gtTransverseWallSector_relativeCasimir_compression
    {r n : ℕ} (lam : Fin (r + 2) → ℕ)
    (mu : Fin (r + 1) → ℕ) (h : Interlaces lam mu)
    (hn : 2 * (r + 1) + 5 ≤ n + 1)
    (hlast : 0 < lam (Fin.last (r + 1)))
    (p : HarmonicYoungSpace (n := n) mu) :
    (gtTransverseWallTensorEmbedding lam mu h hn hlast).toLinearMap.adjoint
        (gtRelativeCasimir (n := n + 1) lam
          (gtTransverseWallSector lam mu h hn hlast p)) =
      (-wallShift (n + 1) (r + 1)) •
        youngClebschRaise
          (raiseWeight (appendZeroWeight mu) (Fin.last (r + 1)))
          (appendZeroWeight mu)
          (sum_raiseWeight (appendZeroWeight mu) (Fin.last (r + 1)))
          (Fin.last (r + 1))
          (appendZeroRowIsometryEquiv mu p) := by
  unfold gtTransverseWallSector
  change
    ((gtTransverseWallTensorEmbedding lam mu h hn hlast).toLinearMap.adjoint.comp
      ((gtRelativeCasimir (n := n + 1) lam).comp
        (gtTransverseWallTensorEmbedding lam mu h hn hlast).toLinearMap))
        (youngClebschRaise
          (raiseWeight (appendZeroWeight mu) (Fin.last (r + 1)))
          (appendZeroWeight mu)
          (sum_raiseWeight (appendZeroWeight mu) (Fin.last (r + 1)))
          (Fin.last (r + 1))
          (appendZeroRowIsometryEquiv mu p)) = _
  rw [gtTransverseWallTensorEmbedding_relativeCasimir_compression]
  exact gtStabilizerShiftedRelativeCasimir_terminal_youngClebschRaise
    mu (appendZeroRowIsometryEquiv mu p)

end AllRankGTWallTransverseCompression

end

noncomputable section

set_option autoImplicit false

open scoped BigOperators InnerProductSpace TensorProduct

namespace AllRankGTWallSectorIsometry

open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGelfandTsetlinCanonicalFibre
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTCompressedResolvent
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTWallSectorGram
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTWallTransverseCompression
open MetricCodes.Spherical.HigherRepresentationGraph (Interlaces)
open MetricCodes.Spherical.HigherYoungMixedGapAxisProbability

def normalizedGTTransverseWallSector
    {r n : ℕ} (lam : Fin (r + 2) → ℕ)
    (mu : Fin (r + 1) → ℕ) (h : Interlaces lam mu)
    (hn : 2 * (r + 1) + 5 ≤ n + 1)
    (hlast : 0 < lam (Fin.last (r + 1))) :
    HarmonicYoungSpace (n := n) mu →ₗᵢ[ℝ]
      (SpherePacking.Euclidean (n + 1) ⊗[ℝ]
        HarmonicYoungSpace (n := n + 1) lam) :=
  SpherePacking.HarmonicCoordinateOperators.normalizedChannelIsometry
    (gtTransverseWallSector lam mu h hn hlast)
    (gtWallSectorGram n mu)
    (gtWallSectorGram_pos lam mu h hn hlast)
    (gtTransverseWallSector_inner lam mu h hn hlast)

@[simp] theorem normalizedGTTransverseWallSector_toLinearMap
    {r n : ℕ} (lam : Fin (r + 2) → ℕ)
    (mu : Fin (r + 1) → ℕ) (h : Interlaces lam mu)
    (hn : 2 * (r + 1) + 5 ≤ n + 1)
    (hlast : 0 < lam (Fin.last (r + 1))) :
    (normalizedGTTransverseWallSector lam mu h hn hlast).toLinearMap =
      (Real.sqrt (gtWallSectorGram n mu))⁻¹ •
        gtTransverseWallSector lam mu h hn hlast := rfl

@[simp] theorem normalizedGTTransverseWallSector_apply
    {r n : ℕ} (lam : Fin (r + 2) → ℕ)
    (mu : Fin (r + 1) → ℕ) (h : Interlaces lam mu)
    (hn : 2 * (r + 1) + 5 ≤ n + 1)
    (hlast : 0 < lam (Fin.last (r + 1)))
    (p : HarmonicYoungSpace (n := n) mu) :
    normalizedGTTransverseWallSector lam mu h hn hlast p =
      (Real.sqrt (gtWallSectorGram n mu))⁻¹ •
        gtTransverseWallSector lam mu h hn hlast p := rfl

theorem normalizedGTTransverseWallSector_axis_inner_eq_zero
    {r n : ℕ} (lam : Fin (r + 2) → ℕ)
    (mu : Fin (r + 1) → ℕ) (h : Interlaces lam mu)
    (hn : 2 * (r + 1) + 5 ≤ n + 1)
    (hlast : 0 < lam (Fin.last (r + 1)))
    (hgram : PositiveGelfandTsetlinFischerGram (n := n) lam mu h)
    (p q : HarmonicYoungSpace (n := n) mu) :
    ⟪normalizedGTTransverseWallSector lam mu h hn hlast p,
      canonicalGelfandTsetlinAxisTensor lam mu h hgram q⟫_ℝ = 0 := by
  change
    ⟪(normalizedGTTransverseWallSector lam mu h hn hlast).toLinearMap p,
      canonicalGelfandTsetlinAxisTensor lam mu h hgram q⟫_ℝ = 0
  rw [← LinearMap.adjoint_inner_right
    (normalizedGTTransverseWallSector lam mu h hn hlast).toLinearMap p]
  unfold normalizedGTTransverseWallSector
  -- PORT: `rw` of the source is `erw`: at this pin the pattern is found only up to unfolding instances.
  erw [normalizedChannelIsometry_adjoint_apply]
  have hraw :
      (gtTransverseWallSector lam mu h hn hlast).adjoint
        (canonicalGelfandTsetlinAxisTensor lam mu h hgram q) = 0 := by
    apply ext_inner_left ℝ
    intro x
    rw [inner_zero_right, LinearMap.adjoint_inner_right]
    exact gtTransverseWallSector_axis_inner_eq_zero
      lam mu h hn hlast hgram x q
  rw [hraw, smul_zero, inner_zero_right]

theorem canonicalAxis_inner_normalizedGTTransverseWallSector_eq_zero
    {r n : ℕ} (lam : Fin (r + 2) → ℕ)
    (mu : Fin (r + 1) → ℕ) (h : Interlaces lam mu)
    (hn : 2 * (r + 1) + 5 ≤ n + 1)
    (hlast : 0 < lam (Fin.last (r + 1)))
    (hgram : PositiveGelfandTsetlinFischerGram (n := n) lam mu h)
    (p q : HarmonicYoungSpace (n := n) mu) :
    ⟪canonicalGelfandTsetlinAxisTensor lam mu h hgram p,
      normalizedGTTransverseWallSector lam mu h hn hlast q⟫_ℝ = 0 := by
  exact (real_inner_comm
    (canonicalGelfandTsetlinAxisTensor lam mu h hgram p)
    (normalizedGTTransverseWallSector lam mu h hn hlast q)).symm.trans
      (normalizedGTTransverseWallSector_axis_inner_eq_zero
        lam mu h hn hlast hgram q p)

end AllRankGTWallSectorIsometry

end

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 3000000

open scoped BigOperators InnerProductSpace TensorProduct

namespace AllRankGTNormalizedWallCharacteristicAnnihilation

open MetricCodes.Spherical.HigherChannel
open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTCompressedResolventSpectral
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTRelativeCasimirProjector
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTTransverseCasimirEmbedding
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTTransverseSectorSignedSpan
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTTransverseTangentialCompression
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTWallSectorIsometry
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTWallTransverseCompression
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRankBranching
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRowMickelssonWeightHomogeneity
open MetricCodes.Spherical.HigherHarmonicYoung.BranchingDimension
open MetricCodes.Spherical.HigherHarmonicYoung.ClebschRotation
open MetricCodes.Spherical.HigherHarmonicYoung.MixedSignature
open MetricCodes.Spherical.HigherRepresentationGraph
open MetricCodes.Spherical.HigherYoungAllRankCanonicalGelfandTsetlinCompleteness
open MetricCodes.Spherical.HigherYoungAllRankGTCharacteristicResidue
open MetricCodes.Spherical.HigherYoungAllRankZeroRowRotationEquivariance
open MetricCodes.Spherical.ThreeRowYoungBranching

private theorem wallFullBranchFibre_rotation_intertwine_metriccodes2_3a89272e
    {r n : ℕ} (lam : Fin (r + 2) → ℕ)
    (mu : Fin (r + 1) → ℕ) (h : Interlaces lam mu)
    (hn : 2 * (r + 1) + 5 ≤ n + 1)
    (hlast : 0 < lam (Fin.last (r + 1)))
    (a b : Fin n) :
    (gtWallCanonicalFullBranchFibre lam mu h hn hlast).toLinearMap.comp
      (youngAmbientRotation
        (raiseWeight (appendZeroWeight mu) (Fin.last (r + 1))) a b) =
      (youngAmbientRotation lam a.castSucc b.castSucc).comp
        (gtWallCanonicalFullBranchFibre lam mu h hn hlast).toLinearMap :=
  gtWallCanonicalFullBranchFibre_rotation_intertwine
    lam mu h hn hlast a b

private theorem wallTensorEmbedding_rotation_intertwine_metriccodes2_3a89272e
    {r n : ℕ} (lam : Fin (r + 2) → ℕ)
    (mu : Fin (r + 1) → ℕ) (h : Interlaces lam mu)
    (hn : 2 * (r + 1) + 5 ≤ n + 1)
    (hlast : 0 < lam (Fin.last (r + 1)))
    (a b : Fin n) :
    (gtTransverseWallTensorEmbedding lam mu h hn hlast).toLinearMap.comp
        (tensorAmbientRotation
          (raiseWeight (appendZeroWeight mu) (Fin.last (r + 1))) a b) =
      (tensorAmbientRotation lam a.castSucc b.castSucc).comp
        (gtTransverseWallTensorEmbedding lam mu h hn hlast).toLinearMap := by
  apply LinearMap.ext
  intro x
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy =>
      simpa only [map_add] using congrArg₂ (· + ·) hx hy
  | tmul v p =>
      have hE := LinearMap.congr_fun
        (gtTransverseEuclideanIsometry_rotation_intertwine n a b) v
      have hF := LinearMap.congr_fun
        (wallFullBranchFibre_rotation_intertwine_metriccodes2_3a89272e
          lam mu h hn hlast a b) p
      simp only [LinearMap.comp_apply] at hE hF
      change
        gtTransverseEuclideanIsometry n
            (euclideanAmbientRotation a b v) ⊗ₜ[ℝ]
          gtWallCanonicalFullBranchFibre lam mu h hn hlast p +
        gtTransverseEuclideanIsometry n v ⊗ₜ[ℝ]
          gtWallCanonicalFullBranchFibre lam mu h hn hlast
            (youngAmbientRotation
              (raiseWeight (appendZeroWeight mu) (Fin.last (r + 1))) a b p) =
        euclideanAmbientRotation a.castSucc b.castSucc
            (gtTransverseEuclideanIsometry n v) ⊗ₜ[ℝ]
          gtWallCanonicalFullBranchFibre lam mu h hn hlast p +
        gtTransverseEuclideanIsometry n v ⊗ₜ[ℝ]
          youngAmbientRotation lam a.castSucc b.castSucc
            (gtWallCanonicalFullBranchFibre lam mu h hn hlast p)
      exact congrArg₂ (· + ·)
        (congrArg (fun w => w ⊗ₜ[ℝ]
          gtWallCanonicalFullBranchFibre lam mu h hn hlast p) hE)
        (congrArg (fun w => gtTransverseEuclideanIsometry n v ⊗ₜ[ℝ] w) hF)

private theorem wallSector_rotation_intertwine_metriccodes2_3a89272e
    {r n : ℕ} (lam : Fin (r + 2) → ℕ)
    (mu : Fin (r + 1) → ℕ) (h : Interlaces lam mu)
    (hn : 2 * (r + 1) + 5 ≤ n + 1)
    (hlast : 0 < lam (Fin.last (r + 1)))
    (a b : Fin n) :
    (gtTransverseWallSector lam mu h hn hlast).comp
        (youngAmbientRotation mu a b) =
      (tensorAmbientRotation lam a.castSucc b.castSucc).comp
        (gtTransverseWallSector lam mu h hn hlast) := by
  apply LinearMap.ext
  intro p
  have hzero := LinearMap.congr_fun
    (appendZeroRowIsometryEquiv_rotation_intertwine mu a b) p
  have hraise := LinearMap.congr_fun
    (youngClebschRaise_rotation_intertwine
      (raiseWeight (appendZeroWeight mu) (Fin.last (r + 1)))
      (appendZeroWeight mu)
      (sum_raiseWeight (appendZeroWeight mu) (Fin.last (r + 1)))
      (Fin.last (r + 1)) a b)
    (appendZeroRowIsometryEquiv mu p)
  have htensor := LinearMap.congr_fun
    (wallTensorEmbedding_rotation_intertwine_metriccodes2_3a89272e
      lam mu h hn hlast a b)
    (youngClebschRaise
      (raiseWeight (appendZeroWeight mu) (Fin.last (r + 1)))
      (appendZeroWeight mu)
      (sum_raiseWeight (appendZeroWeight mu) (Fin.last (r + 1)))
      (Fin.last (r + 1)) (appendZeroRowIsometryEquiv mu p))
  simp only [LinearMap.comp_apply] at hzero hraise htensor ⊢
  change
    gtTransverseWallTensorEmbedding lam mu h hn hlast
        (youngClebschRaise
          (raiseWeight (appendZeroWeight mu) (Fin.last (r + 1)))
          (appendZeroWeight mu)
          (sum_raiseWeight (appendZeroWeight mu) (Fin.last (r + 1)))
          (Fin.last (r + 1))
          (appendZeroRowIsometryEquiv mu (youngAmbientRotation mu a b p))) = _
  exact (congrArg (fun q =>
    gtTransverseWallTensorEmbedding lam mu h hn hlast
      (youngClebschRaise
        (raiseWeight (appendZeroWeight mu) (Fin.last (r + 1)))
        (appendZeroWeight mu)
        (sum_raiseWeight (appendZeroWeight mu) (Fin.last (r + 1)))
        (Fin.last (r + 1)) q)) hzero).trans
    ((congrArg
      (gtTransverseWallTensorEmbedding lam mu h hn hlast) hraise).trans
      htensor)

theorem normalizedGTTransverseWallSector_rotation_intertwine
    {r n : ℕ} (lam : Fin (r + 2) → ℕ)
    (mu : Fin (r + 1) → ℕ) (h : Interlaces lam mu)
    (hn : 2 * (r + 1) + 5 ≤ n + 1)
    (hlast : 0 < lam (Fin.last (r + 1)))
    (a b : Fin n) :
    (normalizedGTTransverseWallSector lam mu h hn hlast).toLinearMap.comp
        (youngAmbientRotation mu a b) =
      (tensorAmbientRotation lam a.castSucc b.castSucc).comp
        (normalizedGTTransverseWallSector lam mu h hn hlast).toLinearMap := by
  rw [normalizedGTTransverseWallSector_toLinearMap,
    LinearMap.smul_comp, LinearMap.comp_smul,
    wallSector_rotation_intertwine_metriccodes2_3a89272e lam mu h hn hlast a b]

theorem normalizedGTTransverseWallSector_mem_gtSignedEigenvectorSpan
    {r n : ℕ} (lam : Fin (r + 2) → ℕ)
    (mu : Fin (r + 1) → ℕ) (h : Interlaces lam mu)
    (hn : 2 * (r + 1) + 5 ≤ n + 1)
    (hstable : 2 * (r + 2) + 5 ≤ n + 1)
    (hlast : 0 < lam (Fin.last (r + 1)))
    (p : HarmonicYoungSpace (n := n) mu) :
    normalizedGTTransverseWallSector lam mu h hn hlast p ∈
      gtSignedEigenvectorSpan (n := n + 1) lam := by
  have hdominant : Antitone (appendZeroWeight lam) :=
    (fullBranchSignature_interlaces_appendZeroWeight lam
      (fullBranchOfInterlaces mu h)).antitone_ambient
  exact gtPhysicalStabilizerIntertwiner_mem_gtSignedEigenvectorSpan
    hstable lam mu (interlaces_antitone_stabilizer h)
    (normalizedGTTransverseWallSector lam mu h hn hlast).toLinearMap
    (normalizedGTTransverseWallSector_rotation_intertwine
      lam mu h hn hlast)
    hdominant p

theorem normalizedGTTransverseWallSector_characteristic_aeval_eq_zero
    {r n : ℕ} (lam : Fin (r + 2) → ℕ)
    (mu : Fin (r + 1) → ℕ) (h : Interlaces lam mu)
    (hn : 2 * (r + 1) + 5 ≤ n + 1)
    (hstable : 2 * (r + 2) + 5 ≤ n + 1)
    (hlast : 0 < lam (Fin.last (r + 1)))
    (p : HarmonicYoungSpace (n := n) mu) :
    Polynomial.aeval (gtRelativeCasimir (n := n + 1) lam)
      (gtChannelCharacteristicPolynomial (n + 1) lam)
      (normalizedGTTransverseWallSector lam mu h hn hlast p) = 0 :=
  gtSignedEigenvectorSpan_le_characteristic_ker lam
    (normalizedGTTransverseWallSector_mem_gtSignedEigenvectorSpan
      lam mu h hn hstable hlast p)

end AllRankGTNormalizedWallCharacteristicAnnihilation

end

noncomputable section

set_option autoImplicit false

namespace AllRankGTPresentWallSignedNodeSeparation

open MetricCodes.Spherical.HigherChannel

theorem wallShift_lt_ambientShift_of_last_pos
    {r n : ℕ} {lam : Fin (r + 2) → ℕ}
    {mu : Fin (r + 1) → ℕ}
    (hfinite : FiniteInterlacing (n + 1) lam mu)
    (hlast : 0 < lam (Fin.last (r + 1)))
    (row : Fin (r + 2)) :
    wallShift (n + 1) (r + 1) < ambientShift (n + 1) lam row := by
  have hpositive : (0 : ℝ) < (lam (Fin.last (r + 1)) : ℝ) := by
    exact_mod_cast hlast
  have horder := hfinite.ambientShift_strictAnti.antitone row.le_last
  rw [ambientShift_last] at horder
  linarith

theorem presentWall_ne_signedAmbientNode
    {r n : ℕ} {lam : Fin (r + 2) → ℕ}
    {mu : Fin (r + 1) → ℕ}
    (hfinite : FiniteInterlacing (n + 1) lam mu)
    (hlast : 0 < lam (Fin.last (r + 1)))
    (z : Fin (r + 2) × Bool) :
    -(wallShift (n + 1) (r + 1)) ≠
      signedNode (ambientShift (n + 1) lam) z := by
  rcases z with ⟨row, sign⟩
  cases sign with
  | false =>
      simp only [signedNode, Bool.false_eq_true, ↓reduceIte]
      intro heq
      linarith [wallShift_lt_ambientShift_of_last_pos hfinite hlast row]
  | true =>
      simp only [signedNode, ↓reduceIte]
      intro heq
      linarith [hfinite.wallShift_pos, hfinite.ambientShift_pos row]

end AllRankGTPresentWallSignedNodeSeparation

end

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1200000

open scoped BigOperators InnerProductSpace TensorProduct

namespace AllRankGTTransverseFullBranchDecomposition

open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTTransverseCasimirEmbedding
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankOrthogonalBranchCompleteness
open MetricCodes.Spherical.HigherHarmonicYoung.BranchingDimension
open MetricCodes.Spherical.HigherYoungAllRankCanonicalGelfandTsetlinCompleteness

def gtFullTransverseInternalEmbedding {r n : ℕ}
    (lam : Fin (r + 1) → ℕ) (hn : 2 * r + 5 ≤ n + 1)
    (mu : FullBranchWeight lam) :
    (SpherePacking.Euclidean n ⊗[ℝ]
      HarmonicYoungSpace (n := n) (fullBranchSignature mu)) →ₗᵢ[ℝ]
        (SpherePacking.Euclidean n ⊗[ℝ]
          HarmonicYoungSpace (n := n + 1) lam) :=
  TensorProduct.mapIsometry
    (LinearIsometry.id :
      SpherePacking.Euclidean n →ₗᵢ[ℝ] SpherePacking.Euclidean n)
    (canonicalFullBranchFibre lam hn mu)

@[simp] theorem gtFullTransverseInternalEmbedding_tmul {r n : ℕ}
    (lam : Fin (r + 1) → ℕ) (hn : 2 * r + 5 ≤ n + 1)
    (mu : FullBranchWeight lam)
    (v : SpherePacking.Euclidean n)
    (p : HarmonicYoungSpace (n := n) (fullBranchSignature mu)) :
    gtFullTransverseInternalEmbedding lam hn mu (v ⊗ₜ[ℝ] p) =
      v ⊗ₜ[ℝ] canonicalFullBranchFibre lam hn mu p := rfl

theorem gtFullTransverseInternalEmbedding_orthogonal {r n : ℕ}
    (lam : Fin (r + 1) → ℕ) (hn : 2 * r + 5 ≤ n + 1)
    (mu nu : FullBranchWeight lam) (hne : mu ≠ nu)
    (x : SpherePacking.Euclidean n ⊗[ℝ]
      HarmonicYoungSpace (n := n) (fullBranchSignature mu))
    (y : SpherePacking.Euclidean n ⊗[ℝ]
      HarmonicYoungSpace (n := n) (fullBranchSignature nu)) :
    ⟪gtFullTransverseInternalEmbedding lam hn mu x,
      gtFullTransverseInternalEmbedding lam hn nu y⟫_ℝ = 0 := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul v p =>
      induction y using TensorProduct.induction_on with
      | zero => simp
      | tmul w q =>
          rw [gtFullTransverseInternalEmbedding_tmul,
            gtFullTransverseInternalEmbedding_tmul,
            TensorProduct.inner_tmul]
          calc
            ⟪v, w⟫_ℝ *
                ⟪canonicalFullBranchFibre lam hn mu p,
                  canonicalFullBranchFibre lam hn nu q⟫_ℝ =
              ⟪v, w⟫_ℝ * 0 :=
                congrArg (fun z : ℝ => ⟪v, w⟫_ℝ * z)
                  (canonicalFullBranchFibre_orthogonal
                    lam hn mu nu hne p q)
            _ = 0 := mul_zero _
      | add y z hy hz =>
          rw [map_add, inner_add_right, hy, hz, add_zero]
  | add x z hx hz =>
      rw [map_add, inner_add_left, hx, hz, add_zero]

theorem gtFullTransverseInternalEmbedding_finrank_sum {r n : ℕ}
    (lam : Fin (r + 1) → ℕ) (hn : 2 * r + 5 ≤ n + 1)
    (hdom : Antitone lam) :
    Module.finrank ℝ
        (SpherePacking.Euclidean n ⊗[ℝ]
          HarmonicYoungSpace (n := n + 1) lam) =
      ∑ mu : FullBranchWeight lam,
        Module.finrank ℝ
          (SpherePacking.Euclidean n ⊗[ℝ]
            HarmonicYoungSpace (n := n) (fullBranchSignature mu)) := by
  rw [Module.finrank_tensorProduct]
  calc
    Module.finrank ℝ (SpherePacking.Euclidean n) *
        Module.finrank ℝ (HarmonicYoungSpace (n := n + 1) lam) =
      Module.finrank ℝ (SpherePacking.Euclidean n) *
        ∑ mu : FullBranchWeight lam,
          Module.finrank ℝ
            (HarmonicYoungSpace (n := n)
              (fullBranchSignature mu)) := by
          congr 1
          convert canonicalFullBranch_finrank_sum_allRank lam hn hdom using 1
          · apply Finset.sum_congr rfl
            intro mu _
            congr 1
    _ = ∑ mu : FullBranchWeight lam,
          Module.finrank ℝ
            (SpherePacking.Euclidean n ⊗[ℝ]
              HarmonicYoungSpace (n := n)
                (fullBranchSignature mu)) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro mu _
          symm
          exact Module.finrank_tensorProduct

theorem gtFullTransverseInternalEmbedding_iSup_range_eq_top
    {r n : ℕ} (lam : Fin (r + 1) → ℕ)
    (hn : 2 * r + 5 ≤ n + 1) (hdom : Antitone lam) :
    (⨆ mu : FullBranchWeight lam,
      LinearMap.range
        (gtFullTransverseInternalEmbedding lam hn mu).toLinearMap) =
      (⊤ : Submodule ℝ
        (SpherePacking.Euclidean n ⊗[ℝ]
          HarmonicYoungSpace (n := n + 1) lam)) :=
  orthogonalBranch_iSup_range_eq_top
    (gtFullTransverseInternalEmbedding lam hn)
    (gtFullTransverseInternalEmbedding_orthogonal lam hn)
    (gtFullTransverseInternalEmbedding_finrank_sum lam hn hdom)

def gtFullTransverseAmbientInclusion {r n : ℕ}
    (lam : Fin (r + 1) → ℕ) :
    (SpherePacking.Euclidean n ⊗[ℝ]
      HarmonicYoungSpace (n := n + 1) lam) →ₗᵢ[ℝ]
        (SpherePacking.Euclidean (n + 1) ⊗[ℝ]
          HarmonicYoungSpace (n := n + 1) lam) :=
  TensorProduct.mapIsometry (gtTransverseEuclideanIsometry n)
    (LinearIsometry.id :
      HarmonicYoungSpace (n := n + 1) lam →ₗᵢ[ℝ]
        HarmonicYoungSpace (n := n + 1) lam)

def gtFullTransverseEmbedding {r n : ℕ}
    (lam : Fin (r + 1) → ℕ) (hn : 2 * r + 5 ≤ n + 1)
    (mu : FullBranchWeight lam) :
    (SpherePacking.Euclidean n ⊗[ℝ]
      HarmonicYoungSpace (n := n) (fullBranchSignature mu)) →ₗᵢ[ℝ]
        (SpherePacking.Euclidean (n + 1) ⊗[ℝ]
          HarmonicYoungSpace (n := n + 1) lam) :=
  TensorProduct.mapIsometry (gtTransverseEuclideanIsometry n)
    (canonicalFullBranchFibre lam hn mu)

theorem gtFullTransverseEmbedding_eq_comp {r n : ℕ}
    (lam : Fin (r + 1) → ℕ) (hn : 2 * r + 5 ≤ n + 1)
    (mu : FullBranchWeight lam) :
    (gtFullTransverseEmbedding lam hn mu).toLinearMap =
      (gtFullTransverseAmbientInclusion (n := n) lam).toLinearMap.comp
        (gtFullTransverseInternalEmbedding lam hn mu).toLinearMap := by
  apply TensorProduct.ext
  ext v p
  rfl

theorem gtFullTransverseEmbedding_orthogonal {r n : ℕ}
    (lam : Fin (r + 1) → ℕ) (hn : 2 * r + 5 ≤ n + 1)
    (mu nu : FullBranchWeight lam) (hne : mu ≠ nu)
    (x : SpherePacking.Euclidean n ⊗[ℝ]
      HarmonicYoungSpace (n := n) (fullBranchSignature mu))
    (y : SpherePacking.Euclidean n ⊗[ℝ]
      HarmonicYoungSpace (n := n) (fullBranchSignature nu)) :
    ⟪gtFullTransverseEmbedding lam hn mu x,
      gtFullTransverseEmbedding lam hn nu y⟫_ℝ = 0 := by
  have hmu := LinearMap.congr_fun
    (gtFullTransverseEmbedding_eq_comp lam hn mu) x
  have hnu := LinearMap.congr_fun
    (gtFullTransverseEmbedding_eq_comp lam hn nu) y
  change
    ⟪(gtFullTransverseEmbedding lam hn mu).toLinearMap x,
      (gtFullTransverseEmbedding lam hn nu).toLinearMap y⟫_ℝ = 0
  rw [hmu, hnu]
  calc
    _ = ⟪gtFullTransverseInternalEmbedding lam hn mu x,
          gtFullTransverseInternalEmbedding lam hn nu y⟫_ℝ :=
      (gtFullTransverseAmbientInclusion (n := n) lam).inner_map_map _ _
    _ = 0 :=
      gtFullTransverseInternalEmbedding_orthogonal lam hn mu nu hne x y

theorem gtFullTransverseEmbedding_iSup_range {r n : ℕ}
    (lam : Fin (r + 1) → ℕ) (hn : 2 * r + 5 ≤ n + 1)
    (hdom : Antitone lam) :
    (⨆ mu : FullBranchWeight lam,
      LinearMap.range (gtFullTransverseEmbedding lam hn mu).toLinearMap) =
      LinearMap.range
        (gtFullTransverseAmbientInclusion (n := n) lam).toLinearMap := by
  calc
    (⨆ mu : FullBranchWeight lam,
      LinearMap.range (gtFullTransverseEmbedding lam hn mu).toLinearMap) =
        ⨆ mu : FullBranchWeight lam,
          (LinearMap.range
            (gtFullTransverseInternalEmbedding lam hn mu).toLinearMap).map
              (gtFullTransverseAmbientInclusion (n := n) lam).toLinearMap := by
          congr 1
          funext mu
          rw [gtFullTransverseEmbedding_eq_comp, LinearMap.range_comp]
    _ = (⨆ mu : FullBranchWeight lam,
          LinearMap.range
            (gtFullTransverseInternalEmbedding lam hn mu).toLinearMap).map
              (gtFullTransverseAmbientInclusion (n := n) lam).toLinearMap :=
          (Submodule.map_iSup _ _).symm
    _ = (⊤ : Submodule ℝ
          (SpherePacking.Euclidean n ⊗[ℝ]
            HarmonicYoungSpace (n := n + 1) lam)).map
              (gtFullTransverseAmbientInclusion (n := n) lam).toLinearMap := by
          rw [gtFullTransverseInternalEmbedding_iSup_range_eq_top
            lam hn hdom]
    _ = LinearMap.range
          (gtFullTransverseAmbientInclusion (n := n) lam).toLinearMap :=
          Submodule.map_top _

end AllRankGTTransverseFullBranchDecomposition

namespace AllRankGTActualAxisTransverseDecomposition

open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTTransverseCasimirEmbedding
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTTransverseFullBranchDecomposition
open MetricCodes.Spherical.HigherHarmonicYoung.BranchingDimension
open MetricCodes.Spherical.HigherYoungAllRankCanonicalGelfandTsetlinCompleteness

theorem euclidean_eq_gtTransverse_add_last_axis {n : ℕ}
    (v : SpherePacking.Euclidean (n + 1)) :
    v = gtTransverseEuclideanIsometry n
        (WithLp.toLp 2 (fun i : Fin n => v i.castSucc)) +
      v (Fin.last n) •
        (EuclideanSpace.basisFun (Fin (n + 1)) ℝ (Fin.last n)) := by
  ext i
  induction i using Fin.lastCases with
  | last => simp
  | cast j => simp

def gtFullAxisAmbientInclusion {r n : ℕ}
    (lam : Fin (r + 1) → ℕ) :
    HarmonicYoungSpace (n := n + 1) lam →ₗᵢ[ℝ]
      (SpherePacking.Euclidean (n + 1) ⊗[ℝ]
        HarmonicYoungSpace (n := n + 1) lam) :=
  (TensorProduct.mk ℝ (SpherePacking.Euclidean (n + 1))
    (HarmonicYoungSpace (n := n + 1) lam)
    (EuclideanSpace.basisFun (Fin (n + 1)) ℝ (Fin.last n))).isometryOfInner
      (by
        intro p q
        change
          ⟪(EuclideanSpace.basisFun (Fin (n + 1)) ℝ (Fin.last n)) ⊗ₜ[ℝ] p,
            (EuclideanSpace.basisFun (Fin (n + 1)) ℝ (Fin.last n)) ⊗ₜ[ℝ] q⟫_ℝ =
            ⟪p, q⟫_ℝ
        rw [TensorProduct.inner_tmul,
          (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).inner_eq_one,
          one_mul]
        rfl)

theorem gtFullAxisAmbientInclusion_sup_transverse_range_eq_top
    {r n : ℕ} (lam : Fin (r + 1) → ℕ) :
    LinearMap.range (gtFullAxisAmbientInclusion (n := n) lam).toLinearMap ⊔
        LinearMap.range
          (gtFullTransverseAmbientInclusion (n := n) lam).toLinearMap =
      (⊤ : Submodule ℝ
        (SpherePacking.Euclidean (n + 1) ⊗[ℝ]
          HarmonicYoungSpace (n := n + 1) lam)) := by
  apply top_unique
  intro x _
  induction x using TensorProduct.induction_on with
  | zero => exact Submodule.zero_mem _
  | tmul v p =>
      let w : SpherePacking.Euclidean n :=
        WithLp.toLp 2 (fun i : Fin n => v i.castSucc)
      have hv := euclidean_eq_gtTransverse_add_last_axis v
      change v ⊗ₜ[ℝ] p ∈ _
      rw [hv, TensorProduct.add_tmul]
      apply Submodule.add_mem
      · apply Submodule.mem_sup_right
        exact ⟨w ⊗ₜ[ℝ] p, rfl⟩
      · apply Submodule.mem_sup_left
        refine ⟨v (Fin.last n) • p, ?_⟩
        change
          (EuclideanSpace.basisFun (Fin (n + 1)) ℝ (Fin.last n)) ⊗ₜ[ℝ]
              (v (Fin.last n) • p) =
            (v (Fin.last n) •
              (EuclideanSpace.basisFun (Fin (n + 1)) ℝ (Fin.last n))) ⊗ₜ[ℝ] p
        simp only [TensorProduct.tmul_smul, TensorProduct.smul_tmul]
  | add x y hx hy => exact Submodule.add_mem _ (hx trivial) (hy trivial)

def gtFullAxisEmbedding {r n : ℕ}
    (lam : Fin (r + 1) → ℕ) (hn : 2 * r + 5 ≤ n + 1)
    (mu : FullBranchWeight lam) :
    HarmonicYoungSpace (n := n) (fullBranchSignature mu) →ₗᵢ[ℝ]
      (SpherePacking.Euclidean (n + 1) ⊗[ℝ]
        HarmonicYoungSpace (n := n + 1) lam) :=
  (gtFullAxisAmbientInclusion (n := n) lam).comp
    (canonicalFullBranchFibre lam hn mu)

@[simp] theorem gtFullAxisEmbedding_apply {r n : ℕ}
    (lam : Fin (r + 1) → ℕ) (hn : 2 * r + 5 ≤ n + 1)
    (mu : FullBranchWeight lam)
    (p : HarmonicYoungSpace (n := n) (fullBranchSignature mu)) :
    gtFullAxisEmbedding lam hn mu p =
      (EuclideanSpace.basisFun (Fin (n + 1)) ℝ (Fin.last n)) ⊗ₜ[ℝ]
        canonicalFullBranchFibre lam hn mu p := rfl

theorem gtFullAxisEmbedding_orthogonal {r n : ℕ}
    (lam : Fin (r + 1) → ℕ) (hn : 2 * r + 5 ≤ n + 1)
    (mu nu : FullBranchWeight lam) (hne : mu ≠ nu)
    (p : HarmonicYoungSpace (n := n) (fullBranchSignature mu))
    (q : HarmonicYoungSpace (n := n) (fullBranchSignature nu)) :
    ⟪gtFullAxisEmbedding lam hn mu p,
      gtFullAxisEmbedding lam hn nu q⟫_ℝ = 0 := by
  calc
    ⟪gtFullAxisEmbedding lam hn mu p,
        gtFullAxisEmbedding lam hn nu q⟫_ℝ =
      ⟪canonicalFullBranchFibre lam hn mu p,
        canonicalFullBranchFibre lam hn nu q⟫_ℝ :=
          (gtFullAxisAmbientInclusion (n := n) lam).inner_map_map _ _
    _ = 0 := canonicalFullBranchFibre_orthogonal lam hn mu nu hne p q

theorem gtFullAxisEmbedding_inner_transverse_eq_zero {r n : ℕ}
    (lam : Fin (r + 1) → ℕ) (hn : 2 * r + 5 ≤ n + 1)
    (mu nu : FullBranchWeight lam)
    (p : HarmonicYoungSpace (n := n) (fullBranchSignature mu))
    (x : SpherePacking.Euclidean n ⊗[ℝ]
      HarmonicYoungSpace (n := n) (fullBranchSignature nu)) :
    ⟪gtFullAxisEmbedding lam hn mu p,
      gtFullTransverseEmbedding lam hn nu x⟫_ℝ = 0 := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul v q =>
      rw [gtFullAxisEmbedding_apply]
      change
        ⟪(EuclideanSpace.basisFun (Fin (n + 1)) ℝ (Fin.last n)) ⊗ₜ[ℝ]
            canonicalFullBranchFibre lam hn mu p,
          gtTransverseEuclideanIsometry n v ⊗ₜ[ℝ]
            canonicalFullBranchFibre lam hn nu q⟫_ℝ = 0
      rw [TensorProduct.inner_tmul]
      have hzero :
          ⟪EuclideanSpace.basisFun (Fin (n + 1)) ℝ (Fin.last n),
            gtTransverseEuclideanIsometry n v⟫_ℝ = 0 := by
        rw [real_inner_comm]
        exact gtTransverseEuclideanIsometry_orthogonal_last n v
      rw [hzero, zero_mul]
  | add x y hx hy => rw [map_add, inner_add_right, hx, hy, add_zero]

theorem gtFullAxisEmbedding_iSup_range
    {r n : ℕ} (lam : Fin (r + 1) → ℕ)
    (hn : 2 * r + 5 ≤ n + 1) (hdom : Antitone lam) :
    (⨆ mu : FullBranchWeight lam,
      LinearMap.range (gtFullAxisEmbedding lam hn mu).toLinearMap) =
        LinearMap.range
          (gtFullAxisAmbientInclusion (n := n) lam).toLinearMap := by
  calc
    (⨆ mu : FullBranchWeight lam,
      LinearMap.range (gtFullAxisEmbedding lam hn mu).toLinearMap) =
        ⨆ mu : FullBranchWeight lam,
          (LinearMap.range
            (canonicalFullBranchFibre lam hn mu).toLinearMap).map
              (gtFullAxisAmbientInclusion (n := n) lam).toLinearMap := by
          congr 1
          funext mu
          change
            LinearMap.range
                ((gtFullAxisAmbientInclusion (n := n) lam).toLinearMap.comp
                  (canonicalFullBranchFibre lam hn mu).toLinearMap) = _
          rw [LinearMap.range_comp]
    _ = (⨆ mu : FullBranchWeight lam,
          LinearMap.range (canonicalFullBranchFibre lam hn mu).toLinearMap).map
            (gtFullAxisAmbientInclusion (n := n) lam).toLinearMap :=
          (Submodule.map_iSup _ _).symm
    _ = (⊤ : Submodule ℝ
          (HarmonicYoungSpace (n := n + 1) lam)).map
            (gtFullAxisAmbientInclusion (n := n) lam).toLinearMap := by
          rw [canonicalFullBranch_iSup_range_eq_top_unconditional
            lam hn hdom]
    _ = LinearMap.range
          (gtFullAxisAmbientInclusion (n := n) lam).toLinearMap :=
          Submodule.map_top _

theorem gtFullAxisTransverse_iSup_range_eq_top
    {r n : ℕ} (lam : Fin (r + 1) → ℕ)
    (hn : 2 * r + 5 ≤ n + 1) (hdom : Antitone lam) :
    (⨆ mu : FullBranchWeight lam,
      LinearMap.range (gtFullAxisEmbedding lam hn mu).toLinearMap) ⊔
        (⨆ mu : FullBranchWeight lam,
          LinearMap.range (gtFullTransverseEmbedding lam hn mu).toLinearMap) =
      (⊤ : Submodule ℝ
        (SpherePacking.Euclidean (n + 1) ⊗[ℝ]
          HarmonicYoungSpace (n := n + 1) lam)) := by
  rw [gtFullAxisEmbedding_iSup_range lam hn hdom,
    gtFullTransverseEmbedding_iSup_range lam hn hdom]
  exact gtFullAxisAmbientInclusion_sup_transverse_range_eq_top lam

end AllRankGTActualAxisTransverseDecomposition

end

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1600000

open scoped BigOperators InnerProductSpace TensorProduct

namespace AllRankGTPhysicalCompleteBlockReconstruction

open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTActualAxisTransverseDecomposition
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTRelativeCasimirProjector
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTTransverseFullBranchDecomposition
open MetricCodes.Spherical.HigherHarmonicYoung.BranchingDimension
open MetricCodes.Spherical.HigherYoungAllRankCanonicalGelfandTsetlinCompleteness

theorem inner_eq_zero_of_mem_iSup_range_of_adjoint_eq_zero
    {ι : Type*} {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V]
    (E : ι → Type*)
    [∀ i, NormedAddCommGroup (E i)]
    [∀ i, InnerProductSpace ℝ (E i)]
    [∀ i, FiniteDimensional ℝ (E i)]
    (A : (i : ι) → E i →ₗ[ℝ] V)
    (y : V) (hzero : ∀ i : ι, (A i).adjoint y = 0)
    (x : V) (hx : x ∈ ⨆ i : ι, LinearMap.range (A i)) :
    ⟪x, y⟫_ℝ = 0 := by
  refine Submodule.iSup_induction
    (motive := fun z : V => ⟪z, y⟫_ℝ = 0) _ hx ?_ ?_ ?_
  · intro i z hz
    obtain ⟨p, rfl⟩ := hz
    rw [← LinearMap.adjoint_inner_right, hzero i, inner_zero_right]
  · simp
  · intro u v hu hv
    rw [inner_add_left, hu, hv, add_zero]

theorem eq_zero_of_iSup_range_sup_eq_top_of_adjoint_eq_zero
    {ι κ : Type*} {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V]
    (E : ι → Type*) (F : κ → Type*)
    [∀ i, NormedAddCommGroup (E i)]
    [∀ i, InnerProductSpace ℝ (E i)]
    [∀ i, FiniteDimensional ℝ (E i)]
    [∀ j, NormedAddCommGroup (F j)]
    [∀ j, InnerProductSpace ℝ (F j)]
    [∀ j, FiniteDimensional ℝ (F j)]
    (A : (i : ι) → E i →ₗ[ℝ] V)
    (B : (j : κ) → F j →ₗ[ℝ] V)
    (hcomplete :
      (⨆ i : ι, LinearMap.range (A i)) ⊔
        (⨆ j : κ, LinearMap.range (B j)) = ⊤)
    (y : V)
    (haxis : ∀ i : ι, (A i).adjoint y = 0)
    (htransverse : ∀ j : κ, (B j).adjoint y = 0) :
    y = 0 := by
  apply ext_inner_left ℝ
  intro x
  rw [inner_zero_right]
  have hx : x ∈
      (⨆ i : ι, LinearMap.range (A i)) ⊔
        (⨆ j : κ, LinearMap.range (B j)) := by
    rw [hcomplete]
    trivial
  obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp hx
  rw [inner_add_left,
    inner_eq_zero_of_mem_iSup_range_of_adjoint_eq_zero E A y haxis u hu,
    inner_eq_zero_of_mem_iSup_range_of_adjoint_eq_zero F B y htransverse v hv,
    add_zero]

theorem eq_of_iSup_range_sup_eq_top_of_adjoint_eq
    {ι κ : Type*} {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V]
    (E : ι → Type*) (F : κ → Type*)
    [∀ i, NormedAddCommGroup (E i)]
    [∀ i, InnerProductSpace ℝ (E i)]
    [∀ i, FiniteDimensional ℝ (E i)]
    [∀ j, NormedAddCommGroup (F j)]
    [∀ j, InnerProductSpace ℝ (F j)]
    [∀ j, FiniteDimensional ℝ (F j)]
    (A : (i : ι) → E i →ₗ[ℝ] V)
    (B : (j : κ) → F j →ₗ[ℝ] V)
    (hcomplete :
      (⨆ i : ι, LinearMap.range (A i)) ⊔
        (⨆ j : κ, LinearMap.range (B j)) = ⊤)
    (x y : V)
    (haxis : ∀ i : ι, (A i).adjoint x = (A i).adjoint y)
    (htransverse : ∀ j : κ, (B j).adjoint x = (B j).adjoint y) :
    x = y := by
  apply sub_eq_zero.mp
  apply eq_zero_of_iSup_range_sup_eq_top_of_adjoint_eq_zero
    E F A B hcomplete (x - y)
  · intro i
    rw [map_sub, haxis i, sub_self]
  · intro j
    rw [map_sub, htransverse j, sub_self]

end AllRankGTPhysicalCompleteBlockReconstruction

end

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 4000000

open scoped BigOperators InnerProductSpace TensorProduct

namespace AllRankGTValidTransverseArrowheadRow

open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGelfandTsetlinCanonicalFibre
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTCompressedResolvent
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTRelativeCasimirCompressedResolvent
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTRelativeCasimirProjector
open MetricCodes.Spherical.HigherRepresentationGraph (Interlaces)

def canonicalGelfandTsetlinAxisIsometry
    {r n : ℕ} (lam : Fin (r + 2) → ℕ)
    (mu : Fin (r + 1) → ℕ) (h : Interlaces lam mu)
    (hgram : PositiveGelfandTsetlinFischerGram (n := n) lam mu h) :
    HarmonicYoungSpace (n := n) mu →ₗᵢ[ℝ]
      (SpherePacking.Euclidean (n + 1) ⊗[ℝ]
        HarmonicYoungSpace (n := n + 1) lam) :=
  (canonicalGelfandTsetlinAxisTensor lam mu h hgram).isometryOfInner
    (canonicalGelfandTsetlinAxisTensor_inner lam mu h hgram)

end AllRankGTValidTransverseArrowheadRow

end

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 2000000

open scoped BigOperators InnerProductSpace TensorProduct

namespace AllRankGTPhysicalRetainedAdditiveColumn

open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTActualAxisTransverseDecomposition
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTRelativeCasimirProjector
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTPhysicalCompleteBlockReconstruction
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTTransverseFullBranchDecomposition
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTValidTransverseArrowheadRow
open MetricCodes.Spherical.HigherHarmonicYoung.BranchingDimension
open MetricCodes.Spherical.HigherYoungAllRankCanonicalGelfandTsetlinCompleteness

theorem linearMap_comp_eq_smul_add_of_complete_adjoint_block_rows
    {ι κ E F V : Type*}
    [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V]
    (X : ι → Type*) (Y : κ → Type*)
    [∀ i, NormedAddCommGroup (X i)]
    [∀ i, InnerProductSpace ℝ (X i)]
    [∀ i, FiniteDimensional ℝ (X i)]
    [∀ j, NormedAddCommGroup (Y j)]
    [∀ j, InnerProductSpace ℝ (Y j)]
    [∀ j, FiniteDimensional ℝ (Y j)]
    (C : (i : ι) → X i →ₗ[ℝ] V)
    (D : (j : κ) → Y j →ₗ[ℝ] V)
    (hcomplete :
      (⨆ i : ι, LinearMap.range (C i)) ⊔
        (⨆ j : κ, LinearMap.range (D j)) = ⊤)
    (T : Module.End ℝ V)
    (B : E →ₗ[ℝ] V) (A : F →ₗ[ℝ] V)
    (K : E →ₗ[ℝ] F) (d : ℝ)
    (haxis : ∀ i : ι,
      (C i).adjoint.comp (T.comp B) =
        d • ((C i).adjoint.comp B) +
          ((C i).adjoint.comp A).comp K)
    (htransverse : ∀ j : κ,
      (D j).adjoint.comp (T.comp B) =
        d • ((D j).adjoint.comp B) +
          ((D j).adjoint.comp A).comp K) :
    T.comp B = d • B + A.comp K := by
  apply LinearMap.ext
  intro p
  apply eq_of_iSup_range_sup_eq_top_of_adjoint_eq
    X Y C D hcomplete (T (B p)) (d • B p + A (K p))
  · intro i
    have hi := LinearMap.congr_fun (haxis i) p
    simpa only [LinearMap.comp_apply, LinearMap.add_apply,
      LinearMap.smul_apply, map_add, map_smul] using hi
  · intro j
    have hj := LinearMap.congr_fun (htransverse j) p
    simpa only [LinearMap.comp_apply, LinearMap.add_apply,
      LinearMap.smul_apply, map_add, map_smul] using hj

theorem gtRelativeCasimir_comp_eq_smul_add_of_full_axis_transverse_rows
    {r n : ℕ} (lam : Fin (r + 1) → ℕ)
    (hn : 2 * r + 5 ≤ n + 1) (hdom : Antitone lam)
    {E F : Type*}
    [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F]
    (B : E →ₗ[ℝ]
      (SpherePacking.Euclidean (n + 1) ⊗[ℝ]
        HarmonicYoungSpace (n := n + 1) lam))
    (A : F →ₗ[ℝ]
      (SpherePacking.Euclidean (n + 1) ⊗[ℝ]
        HarmonicYoungSpace (n := n + 1) lam))
    (K : E →ₗ[ℝ] F) (d : ℝ)
    (haxis : ∀ mu : FullBranchWeight lam,
      (gtFullAxisEmbedding lam hn mu).toLinearMap.adjoint.comp
          ((gtRelativeCasimir (n := n + 1) lam).comp B) =
        d • ((gtFullAxisEmbedding lam hn mu).toLinearMap.adjoint.comp B) +
          ((gtFullAxisEmbedding lam hn mu).toLinearMap.adjoint.comp A).comp K)
    (htransverse : ∀ mu : FullBranchWeight lam,
      (gtFullTransverseEmbedding lam hn mu).toLinearMap.adjoint.comp
          ((gtRelativeCasimir (n := n + 1) lam).comp B) =
        d • ((gtFullTransverseEmbedding lam hn mu).toLinearMap.adjoint.comp B) +
          ((gtFullTransverseEmbedding lam hn mu).toLinearMap.adjoint.comp A).comp K) :
    (gtRelativeCasimir (n := n + 1) lam).comp B =
      d • B + A.comp K := by
  exact linearMap_comp_eq_smul_add_of_complete_adjoint_block_rows
    (fun mu : FullBranchWeight lam =>
      HarmonicYoungSpace (n := n) (fullBranchSignature mu))
    (fun mu : FullBranchWeight lam =>
      SpherePacking.Euclidean n ⊗[ℝ]
        HarmonicYoungSpace (n := n) (fullBranchSignature mu))
    (fun mu => (gtFullAxisEmbedding lam hn mu).toLinearMap)
    (fun mu => (gtFullTransverseEmbedding lam hn mu).toLinearMap)
    (gtFullAxisTransverse_iSup_range_eq_top lam hn hdom)
    (gtRelativeCasimir (n := n + 1) lam) B A K d haxis htransverse

theorem gtRelativeCasimir_comp_eq_smul_add_of_orthogonal_full_block_rows
    {r n : ℕ} (lam : Fin (r + 1) → ℕ)
    (hn : 2 * r + 5 ≤ n + 1) (hdom : Antitone lam)
    {E F : Type*}
    [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F]
    (B : E →ₗ[ℝ]
      (SpherePacking.Euclidean (n + 1) ⊗[ℝ]
        HarmonicYoungSpace (n := n + 1) lam))
    (A : F →ₗ[ℝ]
      (SpherePacking.Euclidean (n + 1) ⊗[ℝ]
        HarmonicYoungSpace (n := n + 1) lam))
    (K : E →ₗ[ℝ] F) (d : ℝ)
    (haxisOrth : ∀ mu : FullBranchWeight lam,
      (gtFullAxisEmbedding lam hn mu).toLinearMap.adjoint.comp B = 0)
    (htransverseOrth : ∀ mu : FullBranchWeight lam,
      (gtFullTransverseEmbedding lam hn mu).toLinearMap.adjoint.comp A = 0)
    (haxis : ∀ mu : FullBranchWeight lam,
      (gtFullAxisEmbedding lam hn mu).toLinearMap.adjoint.comp
          ((gtRelativeCasimir (n := n + 1) lam).comp B) =
        ((gtFullAxisEmbedding lam hn mu).toLinearMap.adjoint.comp A).comp K)
    (htransverse : ∀ mu : FullBranchWeight lam,
      (gtFullTransverseEmbedding lam hn mu).toLinearMap.adjoint.comp
          ((gtRelativeCasimir (n := n + 1) lam).comp B) =
        d • ((gtFullTransverseEmbedding lam hn mu).toLinearMap.adjoint.comp B)) :
    (gtRelativeCasimir (n := n + 1) lam).comp B =
      d • B + A.comp K := by
  apply gtRelativeCasimir_comp_eq_smul_add_of_full_axis_transverse_rows
    lam hn hdom B A K d
  · intro mu
    rw [haxisOrth mu, smul_zero, zero_add, haxis mu]
  · intro mu
    rw [htransverseOrth mu, LinearMap.zero_comp, add_zero,
      htransverse mu]

end AllRankGTPhysicalRetainedAdditiveColumn

end

noncomputable section

set_option autoImplicit false

open scoped BigOperators InnerProductSpace TensorProduct

namespace AllRankGTRelativeCasimirCrossBlock

open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGelfandTsetlinCanonicalFibre
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTCompressedResolvent
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTRelativeCasimirProjector
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTRelativeCasimirCompressedResolvent
open MetricCodes.Spherical.HigherRepresentationGraph (Interlaces)

def gtTransverseAxisCrossBlock
    {r n : ℕ} (lam : Fin (r + 2) → ℕ)
    (mu : Fin (r + 1) → ℕ) (h : Interlaces lam mu)
    (hgram : PositiveGelfandTsetlinFischerGram (n := n) lam mu h)
    (B : HarmonicYoungSpace (n := n) mu →ₗ[ℝ]
      (SpherePacking.Euclidean (n + 1) ⊗[ℝ]
        HarmonicYoungSpace (n := n + 1) lam)) :
    Module.End ℝ (HarmonicYoungSpace (n := n) mu) :=
  (canonicalGelfandTsetlinAxisTensor lam mu h hgram).adjoint.comp
    ((gtRelativeCasimir lam).comp B)

end AllRankGTRelativeCasimirCrossBlock

end

noncomputable section

set_option autoImplicit false

open scoped TensorProduct

namespace AllRankGTPhysicalPaddedPieriFullEigen

open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTCompressedResolvent
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTInvalidNonterminalProjectorVanishing
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTRelativeCasimirProjector
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTRelativeCasimirZeroRowTransport
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTTransportedPieriOrthogonality
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankZeroRowTensorCasimirConjugacy
open MetricCodes.Spherical.HigherYoungAllRankOrthogonalTensorPieriActualChannels
open MetricCodes.Spherical.HigherYoungAllRankOrthogonalTensorPieriSourceSignatureInjectivity
open MetricCodes.Spherical.ThreeRowYoungBranching

theorem physicalPaddedPieriChannel_relativeCasimir
    {r n : ℕ} (hn : 2 * (r + 1) + 4 ≤ n)
    (lam : Fin (r + 1) → ℕ)
    (hdom : Antitone (appendZeroWeight lam))
    (i : PaddedPieriChannel (appendZeroWeight lam))
    (p : HarmonicYoungSpace (n := n)
      (paddedPieriSource (appendZeroWeight lam) i)) :
    gtRelativeCasimir (n := n) lam
        (physicalPaddedPieriChannel hn lam hdom i p) =
      HigherChannel.signedNode
        (HigherChannel.ambientShift n (appendZeroWeight lam))
        (paddedPieriSignedChannel (appendZeroWeight lam) i) •
        physicalPaddedPieriChannel hn lam hdom i p := by
  exact zeroRowTransportPaddedPieriChannel_eigen_of_intertwine
    lam
    (paddedOrthogonalTensorPieriChannel hn
      (appendZeroWeight lam) hdom i)
    (zeroRowTensorIsometryEquiv_symm_relativeCasimir_intertwine lam).symm
    (HigherChannel.signedNode
      (HigherChannel.ambientShift n (appendZeroWeight lam))
      (paddedPieriSignedChannel (appendZeroWeight lam) i))
    p
    (paddedOrthogonalTensorPieriChannel_relativeCasimir hn
      (appendZeroWeight lam) hdom i p)

end AllRankGTPhysicalPaddedPieriFullEigen

end

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 5000000

open scoped BigOperators InnerProductSpace TensorProduct

namespace AllRankGTSelectedMuAxisProjectionVanishing

open MetricCodes.Spherical.HigherChannel
open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankCanonicalSelectedBranchRange
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGelfandTsetlinCanonicalFibre
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTActualAxisTransverseDecomposition
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTInvalidNonterminalProjectorVanishing
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTPhysicalPaddedPieriFullEigen
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTCompressedResolvent
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTRelativeCasimirCompressedResolvent
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTRelativeCasimirProjector
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTTransportedPieriOrthogonality
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTValidTransverseArrowheadRow
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankOrthogonalBranchCompleteness
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankZeroRowTensorCasimirConjugacy
open MetricCodes.Spherical.HigherHarmonicYoung.ArbitraryRankBranching
open MetricCodes.Spherical.HigherHarmonicYoung.BranchingDimension
open MetricCodes.Spherical.HigherHarmonicYoung.ClebschRotation
open MetricCodes.Spherical.HigherHarmonicYoung.CrossGram
open MetricCodes.Spherical.HigherHarmonicYoung.MixedSignature
open MetricCodes.Spherical.HigherRepresentationGraph
open MetricCodes.Spherical.HigherYoungAllRankCanonicalGelfandTsetlinCompleteness
open MetricCodes.Spherical.HigherYoungAllRankDistinctSignatureStabilizerIntertwiner
open MetricCodes.Spherical.HigherYoungAllRankGTAxisTensorRotationIntertwining
open MetricCodes.Spherical.HigherYoungAllRankOrthogonalTensorPieriActualChannels
open MetricCodes.Spherical.HigherYoungAllRankOrthogonalTensorPieriSourceSignatureInjectivity
open MetricCodes.Spherical.HigherYoungAllRankZeroRowRotationEquivariance
open MetricCodes.Spherical.ThreeRowYoungBranching

theorem physicalPaddedPieriChannel_rotation_intertwine
    {r n : ℕ} (hn : 2 * (r + 1) + 4 ≤ n)
    (lam : Fin (r + 1) → ℕ)
    (hdom : Antitone (appendZeroWeight lam))
    (i : PaddedPieriChannel (appendZeroWeight lam))
    (a b : Fin n) :
    (physicalPaddedPieriChannel hn lam hdom i).toLinearMap.comp
        (youngAmbientRotation
          (paddedPieriSource (appendZeroWeight lam) i) a b) =
      (tensorAmbientRotation lam a b).comp
        (physicalPaddedPieriChannel hn lam hdom i).toLinearMap := by
  apply LinearMap.ext
  intro p
  let Z := (zeroRowTensorIsometryEquiv (n := n) lam).symm.toLinearMap
  let A := (paddedOrthogonalTensorPieriChannel
    hn (appendZeroWeight lam) hdom i).toLinearMap
  change Z (A (youngAmbientRotation
    (paddedPieriSource (appendZeroWeight lam) i) a b p)) =
      tensorAmbientRotation lam a b (Z (A p))
  have hA := LinearMap.congr_fun
    (paddedOrthogonalTensorPieriChannel_rotation_intertwine
      hn (appendZeroWeight lam) hdom i a b) p
  have hZ := LinearMap.congr_fun
    (zeroRowTensorIsometryEquiv_symm_rotation_intertwine lam a b) (A p)
  exact (congrArg Z hA).trans hZ

theorem gtRelativeCasimir_tensorAmbientRotation_commute
    {r n : ℕ} (hn : 2 * (r + 1) + 4 ≤ n)
    (lam : Fin (r + 1) → ℕ)
    (hdom : Antitone (appendZeroWeight lam))
    (a b : Fin n) :
    (gtRelativeCasimir (n := n) lam).comp
        (tensorAmbientRotation lam a b) =
      (tensorAmbientRotation lam a b).comp
        (gtRelativeCasimir (n := n) lam) := by
  classical
  let A := physicalPaddedPieriChannel hn lam hdom
  have hcomplete :
      (⨆ i : PaddedPieriChannel (appendZeroWeight lam),
        LinearMap.range (A i).toLinearMap) =
      (⊤ : Submodule ℝ
        (SpherePacking.Euclidean n ⊗[ℝ]
          HarmonicYoungSpace (n := n) lam)) :=
    orthogonalBranch_iSup_range_eq_top A
      (physicalPaddedPieriChannel_inner_eq_zero hn lam hdom)
      (physicalPaddedPieriChannel_finrank hn lam hdom)
  apply LinearMap.ext
  intro x
  have hx : x ∈ ⨆ i : PaddedPieriChannel (appendZeroWeight lam),
      LinearMap.range (A i).toLinearMap := by
    rw [hcomplete]
    trivial
  change
    gtRelativeCasimir lam (tensorAmbientRotation lam a b x) =
      tensorAmbientRotation lam a b (gtRelativeCasimir lam x)
  refine Submodule.iSup_induction
    (motive := fun x =>
      gtRelativeCasimir lam (tensorAmbientRotation lam a b x) =
        tensorAmbientRotation lam a b (gtRelativeCasimir lam x))
    _ hx ?_ ?_ ?_
  · intro i x hxi
    obtain ⟨p, rfl⟩ := hxi
    let d := signedNode
      (HigherChannel.ambientShift n (appendZeroWeight lam))
      (paddedPieriSignedChannel (appendZeroWeight lam) i)
    have hrot := LinearMap.congr_fun
      (physicalPaddedPieriChannel_rotation_intertwine hn lam hdom i a b) p
    change
      A i (youngAmbientRotation
        (paddedPieriSource (appendZeroWeight lam) i) a b p) =
        tensorAmbientRotation lam a b (A i p) at hrot
    have heigen (q : HarmonicYoungSpace (n := n)
        (paddedPieriSource (appendZeroWeight lam) i)) :
        gtRelativeCasimir lam (A i q) = d • A i q := by
      simpa only [A, d] using
        physicalPaddedPieriChannel_relativeCasimir hn lam hdom i q
    calc
      gtRelativeCasimir lam
          (tensorAmbientRotation lam a b (A i p)) =
        gtRelativeCasimir lam
          (A i (youngAmbientRotation
            (paddedPieriSource (appendZeroWeight lam) i) a b p)) :=
          congrArg (gtRelativeCasimir lam) hrot.symm
      _ = d • A i (youngAmbientRotation
          (paddedPieriSource (appendZeroWeight lam) i) a b p) :=
          heigen _
      _ = d • tensorAmbientRotation lam a b (A i p) :=
          congrArg (d • ·) hrot
      _ = tensorAmbientRotation lam a b (d • A i p) :=
          (map_smul (tensorAmbientRotation lam a b) d (A i p)).symm
      _ = tensorAmbientRotation lam a b
            (gtRelativeCasimir lam (A i p)) :=
          congrArg (tensorAmbientRotation lam a b) (heigen p).symm
  · simp
  · intro x y hx hy
    simpa only [map_add] using congrArg₂ (· + ·) hx hy

theorem gtFullAxisEmbedding_rotation_intertwine
    {r n : ℕ} (lam : Fin (r + 1) → ℕ)
    (hn : 2 * r + 5 ≤ n + 1)
    (nu : FullBranchWeight lam) (a b : Fin n) :
    (gtFullAxisEmbedding lam hn nu).toLinearMap.comp
        (youngAmbientRotation (fullBranchSignature nu) a b) =
      (tensorAmbientRotation lam a.castSucc b.castSucc).comp
        (gtFullAxisEmbedding lam hn nu).toLinearMap := by
  apply LinearMap.ext
  intro p
  change
    (EuclideanSpace.basisFun (Fin (n + 1)) ℝ (Fin.last n)) ⊗ₜ[ℝ]
        canonicalFullBranchFibre lam hn nu
          (youngAmbientRotation (fullBranchSignature nu) a b p) =
      tensorAmbientRotation lam a.castSucc b.castSucc
        ((EuclideanSpace.basisFun (Fin (n + 1)) ℝ (Fin.last n)) ⊗ₜ[ℝ]
          canonicalFullBranchFibre lam hn nu p)
  rw [tensorAmbientRotation_tmul,
    euclideanAmbientRotation_castSucc_last,
    TensorProduct.zero_tmul, zero_add]
  exact congrArg
    (fun q => (EuclideanSpace.basisFun (Fin (n + 1)) ℝ (Fin.last n))
      ⊗ₜ[ℝ] q)
    (LinearMap.congr_fun
      (canonicalFullBranchFibre_rotation_intertwine lam hn nu a b) p)

theorem gtFullAxisEmbedding_selected_range_eq_canonicalAxis
    {r n : ℕ} (lam : Fin (r + 2) → ℕ)
    (mu : Fin (r + 1) → ℕ)
    (hmu : Interlaces lam mu)
    (hn : 2 * (r + 1) + 5 ≤ n + 1)
    (hgram : PositiveGelfandTsetlinFischerGram (n := n) lam mu hmu) :
    LinearMap.range
        (gtFullAxisEmbedding (n := n) lam hn
          (fullBranchOfInterlaces mu hmu)).toLinearMap =
      LinearMap.range
        (canonicalGelfandTsetlinAxisIsometry
          lam mu hmu hgram).toLinearMap := by
  change
    LinearMap.range
        ((gtFullAxisAmbientInclusion (n := n) lam).toLinearMap.comp
          (canonicalFullBranchFibre lam hn
            (fullBranchOfInterlaces mu hmu)).toLinearMap) =
      LinearMap.range
        ((gtFullAxisAmbientInclusion (n := n) lam).toLinearMap.comp
          (canonicalGelfandTsetlinFibre lam mu hmu hgram).toLinearMap)
  rw [LinearMap.range_comp, LinearMap.range_comp,
    canonicalGelfandTsetlinFibre_range_eq_selectedFullBranch
      lam mu hmu hn hmu.antitone_ambient hgram]

theorem gtFullAxisEmbedding_adjoint_relativeCasimir_stabilizerSector_eq_zero
    {r n : ℕ} (lam : Fin (r + 2) → ℕ)
    (mu : Fin (r + 1) → ℕ)
    (hmu : Interlaces lam mu)
    (hstable : 2 * (r + 2) + 5 ≤ n + 1)
    (nu : FullBranchWeight lam)
    (hne : fullBranchSignature nu ≠ appendZeroWeight mu)
    (B : HarmonicYoungSpace (n := n) mu →ₗ[ℝ]
      (SpherePacking.Euclidean (n + 1) ⊗[ℝ]
        HarmonicYoungSpace (n := n + 1) lam))
    (hB : ∀ a b : Fin n,
      B.comp (youngAmbientRotation mu a b) =
        (tensorAmbientRotation lam a.castSucc b.castSucc).comp B)
    (p : HarmonicYoungSpace (n := n) mu) :
    (gtFullAxisEmbedding (n := n) lam (by omega) nu).toLinearMap.adjoint
      (gtRelativeCasimir (n := n + 1) lam (B p)) = 0 := by
  let Z := appendZeroRowIsometryEquiv (n := n) mu
  let F := (gtFullAxisEmbedding (n := n) lam (by omega) nu).toLinearMap
  let Bpad := B.comp Z.symm.toLinearMap
  let C := (gtRelativeCasimir (n := n + 1) lam).comp Bpad
  have hdom : Antitone (appendZeroWeight lam) :=
    (fullBranchSignature_interlaces_appendZeroWeight lam
      (fullBranchOfInterlaces mu hmu)).antitone_ambient
  have hdommu : Antitone (appendZeroWeight mu) := by
    rw [← fullBranchOfInterlaces_signature_eq_appendZeroWeight mu hmu]
    exact fullBranchSignature_antitone (fullBranchOfInterlaces mu hmu)
  have hBpad (a b : Fin n) :
      Bpad.comp (youngAmbientRotation (appendZeroWeight mu) a b) =
        (tensorAmbientRotation lam a.castSucc b.castSucc).comp Bpad := by
    apply LinearMap.ext
    intro q
    have hZ := LinearMap.congr_fun
      (appendZeroRowIsometryEquiv_symm_rotation_intertwine mu a b) q
    have hactual := LinearMap.congr_fun (hB a b) (Z.symm q)
    change B (Z.symm (youngAmbientRotation
      (appendZeroWeight mu) a b q)) =
        tensorAmbientRotation lam a.castSucc b.castSucc
          (B (Z.symm q))
    exact (congrArg B hZ).trans hactual
  have hC (a b : Fin n) :
      C.comp (youngAmbientRotation (appendZeroWeight mu) a b) =
        (tensorAmbientRotation lam a.castSucc b.castSucc).comp C := by
    calc
      C.comp (youngAmbientRotation (appendZeroWeight mu) a b) =
        (gtRelativeCasimir (n := n + 1) lam).comp
          (Bpad.comp (youngAmbientRotation (appendZeroWeight mu) a b)) := by
            ext q
            rfl
      _ = (gtRelativeCasimir (n := n + 1) lam).comp
          ((tensorAmbientRotation lam a.castSucc b.castSucc).comp Bpad) := by
            rw [hBpad a b]
      _ = ((gtRelativeCasimir (n := n + 1) lam).comp
          (tensorAmbientRotation lam a.castSucc b.castSucc)).comp Bpad := by
            ext q
            rfl
      _ = ((tensorAmbientRotation lam a.castSucc b.castSucc).comp
          (gtRelativeCasimir (n := n + 1) lam)).comp Bpad := by
            rw [gtRelativeCasimir_tensorAmbientRotation_commute
              (by omega) lam hdom a.castSucc b.castSucc]
      _ = (tensorAmbientRotation lam a.castSucc b.castSucc).comp C := by
            ext q
            rfl
  have hzero : F.adjoint.comp C = 0 := by
    apply youngRotationIntertwiner_eq_zero_of_signature_ne
      (by omega : 2 * ((r + 1) + 1) + 2 ≤ n)
      (appendZeroWeight mu) (fullBranchSignature nu)
      hdommu (Ne.symm hne)
    intro a b
    exact crossGram_intertwines_of_skew F C
      (youngAmbientRotation (fullBranchSignature nu) a b)
      (youngAmbientRotation (appendZeroWeight mu) a b)
      (tensorAmbientRotation lam a.castSucc b.castSucc)
      (youngAmbientRotation_adjoint (fullBranchSignature nu) a b)
      (tensorAmbientRotation_adjoint lam a.castSucc b.castSucc)
      (gtFullAxisEmbedding_rotation_intertwine lam (by omega) nu a b)
      (hC a b)
  have hp := LinearMap.congr_fun hzero (Z p)
  change F.adjoint
    (gtRelativeCasimir lam (B (Z.symm (Z p)))) = 0 at hp
  simpa only [LinearIsometryEquiv.symm_apply_apply] using hp

end AllRankGTSelectedMuAxisProjectionVanishing

end

end HigherHarmonicYoung

end Spherical

end MetricCodes
