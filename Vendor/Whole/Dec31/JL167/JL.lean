import Vendor.Whole.Dec31.JL167.Bridge
import Vendor.Whole.Dec29.RHPhysics.HeckeLattice
import Vendor.Whole.Dec31.ThesisCh4.CharPoly
import Vendor.Whole.Dec31.ThesisCh5.VacuumPrime
import Vendor.Whole.Dec31.ComputableEq.ComputableEq

/-!
# Jacquet–Langlands at 167: `charpoly(T₂ | S₂(Γ₀(167))) = charpoly(B₂(167))/(T − 3)`

Thesis chapter 5, item 67 (the bridge from the supersingular network to modular forms), as a theorem with no hypothesis.

* **`jl167_eigenvalue`**: every eigenvalue `μ ≠ 3` of the explicit `B₂(167)` (`RH.Thesis.Framework.Brandt.B167`) is an
  eigenvalue of `T₂` on `S₂(Γ₀(167))`.
* **`jl167_charpoly`**: `charpoly(T₂) · (X − 3) = charpoly(B₂(167))` over `ℂ`, and
  **`jl167_charpoly_explicit`**: `charpoly(T₂) = (X² + X − 1) Q_b(X)`, the thesis's `Q_b` of degree 12.

**Proof.** Take a place of `ℚ̄` over 167 (`ValuationSubring.exists_liesOverPrime`). By `Bridge.hecke_entry` FLT's
supersingular Hecke matrix there is `B167ᵀ` after relabelling the places by `Fin 15`. An eigenvalue `μ ≠ 3` of `B167` has an
eigenvector `v` of `B167ᵀ`; since every row of `B167` sums to 3, `(μ − 3) Σ vᵢ = 0`, so `v` has sum zero, and
`RH.Physics.brandt_hecke_exact_every_level` makes `μ` an eigenvalue of `T₂`. The fourteen roots of `(X² + X − 1)Q_b` are
real and simple (`ThesisCh4.qb_roots_eq`, and no root of `Q_b` is golden: `Q_b ≡ −64X + 16 mod X² + X − 1`, whose root
`1/4` is not golden), `3` is not among them, and `dim S₂(Γ₀(167)) = 14` (`ThesisCh5.VacuumPrime.cusp_dims`); fourteen
distinct eigenvalues of an endomorphism of a 14-dimensional space fix its characteristic polynomial.

**What it teaches.** The fourteen cusp tones of the 167 network are exactly the `T₂`-spectrum of weight-two forms of level
167: the golden pair `(−1 ± √5)/2` is the form with Hecke field `ℚ(√5)` (LMFDB 167.2.a.a), and `Q_b` is the other
Galois orbit, of degree 12. Nothing is lost or added between the curves and the forms at `ℓ = 2`.

**Used by name.** `brandt_hecke_exact_every_level`, `Bridge.hecke_entry`, `placeEquiv`; `ThesisCh4.charpoly_eq`,
`cpZ_factor`, `qbZ_map`, `golden_split`, `qb_roots_eq`, `qb_natDegree`, `qb_ne_zero`; `VacuumPrime.cusp_dims`;
`RH.FltInputs.modularCurve_heckeAlphaCIntegral_unconditional`, `…BetaC…`, `valuationSubring_isAlgClosed_residueField_of_isAlgClosed`.
The linear-algebra step `charpoly_eq_prod_of_eigen'` is the endomorphism form of `RH.ShtukaThree.charpoly_eq_prod_of_eigen`
(which is for matrices); written here.

**Triviality check.** The statement compares two different objects: the characteristic polynomial of a Hecke operator on
holomorphic cusp forms (FLT's `CuspForm.heckeTLin`) and that of an explicit 15 × 15 integer matrix. The only finite checks
are on `B167` (row sums, nonnegativity, the spanning tree, equality with the Nov 1 copy) and `Q_b(3) ≠ 0`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.JL167

open Polynomial Matrix ModularCurve
open RH.Thesis.Framework.Brandt (B167)

/-- `T₂` on `S₂(Γ₀(167))`. -/
abbrev T2 : Module.End ℂ (CuspForm (CongruenceSubgroup.Gamma0 167) 2) :=
  CuspForm.heckeTLin 2 Nat.prime_two (by norm_num)

/-- The prime 2. -/
def two : Nat.Primes := ⟨2, Nat.prime_two⟩

instance fd167 : Module.Finite ℂ (CuspForm (CongruenceSubgroup.Gamma0 167) 2) :=
  CuspForm.finiteDimensional_Gamma0 167 2

/-! ## Linear algebra -/

theorem charpoly_eq_prod_of_eigen' {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (f : Module.End ℂ V) (s : Multiset ℂ) (hs : s.Nodup) (hcard : s.card = Module.finrank ℂ V)
    (he : ∀ a ∈ s, f.HasEigenvalue a) : f.charpoly = (s.map fun a => X - C a).prod := by
  have hm := LinearMap.charpoly_monic f
  have hle : s ≤ f.charpoly.roots := (Multiset.le_iff_subset hs).2 fun a ha =>
    (mem_roots hm.ne_zero).2 ((Module.End.hasEigenvalue_iff_isRoot_charpoly f a).1 (he a ha))
  have hdvd : (s.map fun a => X - C a).prod ∣ f.charpoly :=
    (Multiset.prod_X_sub_C_dvd_iff_le_roots hm.ne_zero s).2 hle
  exact eq_of_monic_of_dvd_of_natDegree_le (monic_multiset_prod_of_monic _ _ fun a _ => monic_X_sub_C a) hm hdvd
    (by rw [LinearMap.charpoly_natDegree, natDegree_multiset_prod_X_sub_C_eq_card, hcard])

theorem exists_eigvec {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n ℂ) (μ : ℂ)
    (h : M.charpoly.IsRoot μ) : ∃ v : n → ℂ, v ≠ 0 ∧ M *ᵥ v = μ • v := by
  have : Module.End.HasEigenvalue (Matrix.toLin' M) μ := by
    rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, Matrix.charpoly_toLin']
    exact h
  obtain ⟨v, hv⟩ := this.exists_hasEigenvector
  exact ⟨v, hv.2, by rw [← Matrix.toLin'_apply]; exact hv.apply_eq_smul⟩

/-- An eigenvector of `Bᵀ` for an eigenvalue other than the common row sum `c` of `B` has sum zero. -/
theorem sum_eq_zero_of_transpose {n : Type*} [Fintype n] (B : Matrix n n ℂ) (c μ : ℂ)
    (hB : B *ᵥ (fun _ => 1) = fun _ => c) (v : n → ℂ) (hv : Bᵀ *ᵥ v = μ • v) (hμ : μ ≠ c) :
    ∑ i, v i = 0 := by
  have h := congrArg (fun u => (fun _ => (1 : ℂ)) ⬝ᵥ u) hv
  simp only [dotProduct_mulVec, vecMul_transpose, hB, dotProduct_smul, smul_eq_mul] at h
  have e1 : (fun _ => c) ⬝ᵥ v = c * ∑ i, v i := by simp [dotProduct, Finset.mul_sum]
  have e2 : (fun _ => (1 : ℂ)) ⬝ᵥ v = ∑ i, v i := by simp [dotProduct]
  rw [e1, e2] at h
  have : (μ - c) * ∑ i, v i = 0 := by linear_combination -h
  exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 hμ)

/-! ## `B167` -/

theorem rowSum : ∀ i : Fin 15, ∑ j, B167 i j = 3 := by decide +kernel

theorem same_as_charpoly_copy : RH.Connect.BrandtCharpoly.brandt167 = B167 := by decide +kernel

theorem B167C_rowSum :
    B167.map (Int.castRingHom ℂ) *ᵥ (fun _ => 1) = fun _ => (3 : ℂ) := by
  funext i
  simp only [mulVec, dotProduct, Matrix.map_apply, mul_one]
  rw [← map_sum, rowSum i]
  simp

/-! ## Jacquet–Langlands for the eigenvalues -/

open ModularCurve in
/-- **Jacquet–Langlands at 167 for `T₂`**: every eigenvalue `μ ≠ 3` of `B₂(167)` is an eigenvalue of `T₂` on
`S₂(Γ₀(167))`. -/
theorem jl167_eigenvalue (μ : ℂ) (hμ : (B167.map (Int.castRingHom ℂ)).charpoly.IsRoot μ) (h3 : μ ≠ 3) :
    Module.End.HasEigenvalue T2 μ := by
  classical
  obtain ⟨A, hA⟩ := ValuationSubring.exists_liesOverPrime (L := AlgebraicClosure ℚ) (show Nat.Prime 167 by norm_num)
  haveI : IsAlgClosed (IsLocalRing.ResidueField A) :=
    RH.FltInputs.valuationSubring_isAlgClosed_residueField_of_isAlgClosed A
  haveI : CharP (IsLocalRing.ResidueField A) 167 :=
    ValuationSubring.charP_residueField_of_liesOverPrime_def (by norm_num) hA
  let σ : Fin 15 ≃ ↥(ssPlaces 167 1 (IsLocalRing.ResidueField A)) := placeEquiv
  letI : Fintype ↥(ssPlaces 167 1 (IsLocalRing.ResidueField A)) := Fintype.ofEquiv (Fin 15) σ
  set M : Matrix (Fin 15) (Fin 15) ℂ := B167.map (Int.castRingHom ℂ) with hMdef
  obtain ⟨v, hv0, hv⟩ := exists_eigvec Mᵀ μ (by rw [charpoly_transpose]; exact hμ)
  have hsum : ∑ i, v i = 0 := sum_eq_zero_of_transpose M 3 μ B167C_rowSum v hv h3
  have hα := RH.FltInputs.modularCurve_heckeAlphaCIntegral_unconditional (IsLocalRing.ResidueField A) 1 2
  have hβ := RH.FltInputs.modularCurve_heckeBetaCIntegral_unconditional (IsLocalRing.ResidueField A) 1 2
  haveI : NeZero ((two : Nat.Primes) : ℕ) := ⟨by decide⟩
  let w : ↥(ssPlaces 167 1 (IsLocalRing.ResidueField A)) → ℂ := fun y => v (σ.symm y)
  have hw0 : w ≠ 0 := by
    intro h
    apply hv0
    funext i
    have := congrFun h (σ i)
    simpa [w] using this
  have hwsum : ∑ y, w y = 0 := by
    rw [← hsum]
    exact (Equiv.sum_comp σ w).symm.trans (by simp [w])
  have hwev : ((ssHeckeMatrixC 167 (IsLocalRing.ResidueField A) 1 2 hα hβ).map (Int.cast : ℤ → ℂ)) *ᵥ w = μ • w := by
    funext y
    obtain ⟨k, rfl⟩ := σ.surjective y
    have hk := congrFun hv k
    simp only [mulVec, dotProduct, Matrix.map_apply, Pi.smul_apply, smul_eq_mul, transpose_apply] at hk ⊢
    rw [← Equiv.sum_comp σ]
    simp only [w, Equiv.symm_apply_apply]
    rw [← hk]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hecke_entry A hA hα hβ i k, hMdef, Matrix.map_apply]
    simp
  exact RH.Physics.brandt_hecke_exact_every_level 167 (by norm_num) A hA two (by decide) hα hβ w μ hw0 hwsum hwev

/-! ## The fourteen cusp tones -/

/-- The cusp factor `(X² + X − 1) Q_b` over `ℤ`. -/
def cuspZ : ℤ[X] := (X ^ 2 + X - 1) * RH.ThesisCh4.qbZ

theorem B167_charpoly : B167.charpoly = (X - 3) * cuspZ := by
  rw [← same_as_charpoly_copy, RH.ThesisCh4.charpoly_eq, RH.ThesisCh4.cpZ_factor, cuspZ, mul_assoc]

theorem qbZ_div : RH.ThesisCh4.qbZ = (X ^ 2 + X - 1) * (X ^ 10 - 3 * X ^ 9 - 13 * X ^ 8 + 43 * X ^ 7 + 47 * X ^ 6
    - 193 * X ^ 5 - 37 * X ^ 4 + 291 * X ^ 3 + 35 * X ^ 2 - 177 * X + 7) + (-64 * X + 16) := by
  unfold RH.ThesisCh4.qbZ; ring

/-- **No root of `Q_b` is golden**: `Q_b ≡ −64X + 16 (mod X² + X − 1)`. -/
theorem qbZ_golden {F : Type*} [Field F] [CharZero F] (g : F) (hg : g ^ 2 + g - 1 = 0) :
    (RH.ThesisCh4.qbZ.map (Int.castRingHom F)).eval g ≠ 0 := by
  rw [qbZ_div]
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X,
    Polynomial.map_one, Polynomial.map_neg, Polynomial.map_ofNat, eval_add, eval_mul, eval_sub, eval_pow, eval_X,
    eval_one, eval_neg, eval_ofNat, hg, zero_mul, zero_add]
  intro h
  have h4 : g = 1 / 4 := by linear_combination h / (-64)
  rw [h4] at hg
  norm_num at hg

/-- The real cusp factor. -/
def cuspR : ℝ[X] := cuspZ.map (Int.castRingHom ℝ)

theorem cuspR_eq : cuspR = (X - C RH.ThesisCh4.gp) * (X - C RH.ThesisCh4.gm) * RH.ThesisCh4.qb := by
  rw [cuspR, cuspZ, Polynomial.map_mul, RH.ThesisCh4.qbZ_map, ← RH.ThesisCh4.golden_split]
  simp

theorem gold_eval (g : ℝ) (hg : g = RH.ThesisCh4.gp ∨ g = RH.ThesisCh4.gm) : g ^ 2 + g - 1 = 0 := by
  have h := congrArg (Polynomial.eval g) RH.ThesisCh4.golden_split
  simp only [eval_sub, eval_add, eval_pow, eval_X, eval_one, eval_mul, eval_C] at h
  rw [h]
  rcases hg with rfl | rfl <;> simp

theorem cuspR_ne_zero : cuspR ≠ 0 := by
  rw [cuspR_eq]
  exact mul_ne_zero (mul_ne_zero (X_sub_C_ne_zero _) (X_sub_C_ne_zero _)) RH.ThesisCh4.qb_ne_zero

theorem cuspR_roots : cuspR.roots = {RH.ThesisCh4.gp, RH.ThesisCh4.gm} + RH.ThesisCh4.qb.roots := by
  rw [cuspR_eq, roots_mul (by rw [← cuspR_eq]; exact cuspR_ne_zero),
    roots_mul (mul_ne_zero (X_sub_C_ne_zero _) (X_sub_C_ne_zero _)), roots_X_sub_C, roots_X_sub_C]
  rfl

theorem qb_eval_gold (g : ℝ) (hg : g = RH.ThesisCh4.gp ∨ g = RH.ThesisCh4.gm) : g ∉ RH.ThesisCh4.qb.roots := by
  intro h
  have h0 := (mem_roots RH.ThesisCh4.qb_ne_zero).1 h
  apply qbZ_golden g (gold_eval g hg)
  rw [RH.ThesisCh4.qbZ_map]
  exact h0

/-- **The fourteen cusp roots are real and simple.** -/
theorem cuspR_nodup : cuspR.roots.Nodup := by
  rw [cuspR_roots]
  obtain ⟨x, hm, hx, -⟩ := RH.ThesisCh4.qb_roots_eq
  have hqb : RH.ThesisCh4.qb.roots.Nodup := by rw [hx]; exact Multiset.Nodup.map hm.injective Finset.univ.nodup
  have hne : RH.ThesisCh4.gp ≠ RH.ThesisCh4.gm := by
    have := RH.ThesisCh4.gp_pos; have := RH.ThesisCh4.gm_neg; intro h; linarith
  rw [Multiset.nodup_add]
  refine ⟨by simp [hne], hqb, Multiset.disjoint_left.2 fun {a} ha hb => ?_⟩
  simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at ha
  exact qb_eval_gold a ha hb

theorem cuspR_natDegree : cuspR.natDegree = 14 := by
  rw [cuspR_eq, natDegree_mul (mul_ne_zero (X_sub_C_ne_zero _) (X_sub_C_ne_zero _)) RH.ThesisCh4.qb_ne_zero,
    natDegree_mul (X_sub_C_ne_zero _) (X_sub_C_ne_zero _), natDegree_X_sub_C, natDegree_X_sub_C,
    RH.ThesisCh4.qb_natDegree]

theorem cuspR_card : cuspR.roots.card = cuspR.natDegree := by
  rw [cuspR_natDegree, cuspR_roots]
  obtain ⟨x, -, hx, -⟩ := RH.ThesisCh4.qb_roots_eq
  rw [Multiset.card_add, hx]
  simp

theorem cuspR_monic : cuspR.Monic := by
  rw [cuspR_eq]
  exact ((monic_X_sub_C _).mul (monic_X_sub_C _)).mul
    (by rw [← RH.ThesisCh4.qbZ_map]; exact (show RH.ThesisCh4.qbZ.Monic by unfold RH.ThesisCh4.qbZ; monicity!).map _)

theorem three_not_root : ¬ cuspR.IsRoot 3 := by
  rw [IsRoot.def, cuspR, cuspZ, RH.ThesisCh4.qbZ]
  simp
  norm_num

/-! ## The characteristic polynomial -/

theorem cuspC_eq : cuspZ.map (Int.castRingHom ℂ) = cuspR.map Complex.ofRealHom := by
  rw [cuspR, Polynomial.map_map]; congr 1

/-- **`charpoly(T₂ | S₂(Γ₀(167))) = (X² + X − 1) Q_b(X)`**, the fourteen cusp tones of `B₂(167)`. -/
theorem jl167_charpoly_explicit : LinearMap.charpoly T2 = cuspZ.map (Int.castRingHom ℂ) := by
  set s : Multiset ℂ := cuspR.roots.map (fun r : ℝ => (r : ℂ)) with hs
  have hsplit : (cuspR.roots.map fun a => X - C a).prod = cuspR :=
    prod_multiset_X_sub_C_of_monic_of_roots_card_eq cuspR_monic cuspR_card
  have hC : cuspZ.map (Int.castRingHom ℂ) = (s.map fun a => X - C a).prod := by
    have : cuspZ.map (Int.castRingHom ℂ) = cuspR.map Complex.ofRealHom := cuspC_eq
    rw [this, ← hsplit, Polynomial.map_multiset_prod, Multiset.map_map, hs, Multiset.map_map]
    congr 1
    refine Multiset.map_congr rfl fun a _ => ?_
    simp
  rw [hC]
  refine charpoly_eq_prod_of_eigen' T2 s (cuspR_nodup.map Complex.ofReal_injective) ?_ ?_
  · rw [hs, Multiset.card_map, cuspR_card, cuspR_natDegree, RH.ThesisCh5.VacuumPrime.cusp_dims.1]
  · intro a ha
    obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.1 ha
    have hr0 := (mem_roots cuspR_ne_zero).1 hr
    refine jl167_eigenvalue (r : ℂ) ?_ ?_
    · rw [Matrix.charpoly_map, B167_charpoly, IsRoot.def]
      have : (cuspZ.map (Int.castRingHom ℂ)).eval (r : ℂ) = 0 := by
        rw [cuspC_eq, eval_map, show (r : ℂ) = Complex.ofRealHom r from rfl, Polynomial.eval₂_at_apply,
          hr0.eq_zero, map_zero]
      simp [Polynomial.map_mul, this]
    · intro h
      apply three_not_root
      have : r = 3 := by exact_mod_cast h
      rw [← this]; exact hr0

/-- **Jacquet–Langlands at 167**: `charpoly(T₂ | S₂(Γ₀(167))) · (X − 3) = charpoly(B₂(167))`, i.e. the characteristic
polynomial of `T₂` on weight-two cusp forms of level 167 is `charpoly(B₂(167))/(T − 3)`. -/
theorem jl167_charpoly :
    LinearMap.charpoly T2 * (X - C 3) = B167.charpoly.map (Int.castRingHom ℂ) := by
  rw [jl167_charpoly_explicit, B167_charpoly, Polynomial.map_mul, mul_comm]
  congr 1
  rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_ofNat, ← map_ofNat C 3]

end RH.JL167
