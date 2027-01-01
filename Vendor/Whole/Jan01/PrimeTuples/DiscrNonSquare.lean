import Vendor.Whole.Jan01.PrimeTuples.Monodromy

/-!
# Part 3 of the product `S_nᵐ`: the discriminants of the shifted generic polynomials are independent

Tom, 2027-01-01: "Do the product" (`PRODUCT.md`, Part 3).

For `k` a field of characteristic `≠ 2`, `n ≥ 2`, distinct `h₁, …, h_m ∈ k[X]` of degree `< n` and `Pᵢ = Xⁿ + Σ_{j<n} c_j Xʲ + hᵢ` over
`K = k(c₀, …, c_{n−1})`: for every nonempty `T`, `∏_{i∈T} disc(Pᵢ)` is not a square in `K` (`not_isSquare_prod_discr`).

This is the non-square of `RH.ChowlaMany.inner_bound_many`, generic instead of at a point. Pick `i₀ ∈ T`. The map
`Ψ : k[c] → R[t]`, `R = k[a₀, …, a_{n−2}]`, that shifts `c_j ↦ c_j − h_{i₀, j}` (`shiftMap`) and then sends `c₀ ↦ t`, `c_{j+1} ↦ a_j`
(`toLine`), is injective (`toLine_injective`) and takes `Pᵢ` to the tree's `(famGen n + (hᵢ − h_{i₀})) + t` (`map_line_eq`), so
`disc Pᵢ ↦ Dgen n (hᵢ − h_{i₀})` (`discr_line`). Over `F̄`, the algebraic closure of `Frac R`, `Dgen n 0` is separable of positive degree
(`RH.ChowlaAll.Dgen_zero_separable`) and coprime to each `Dgen n (hᵢ − h_{i₀})`, `i ≠ i₀` (`RH.ChowlaAll.resultant_ne_zero_generic`), so the
product is not a square in `F̄[t]` (`RH.ChowlaAll.not_square_of_separable`). A square of `K` would map to a square of `F̄(t)`, hence
(`F̄[t]` is integrally closed, `isSquare_of_isSquare_algebraMap`) to a square of `F̄[t]`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.PrimeTuples

open Polynomial

section Line

variable (k : Type*) [Field k]

/-- `c₀ ↦ t`, `c_{j+1} ↦ a_j`: the identification `k[c₀, …, c_{n−1}] = R[t]`, `R = k[a₀, …, a_{n−2}]`. -/
def toLine (n : ℕ) : MvPolynomial (Fin n) k →ₐ[k] (MvPolynomial (Fin (n - 1)) k)[X] :=
  MvPolynomial.aeval fun j =>
    if hj : (j : ℕ) = 0 then X else C (MvPolynomial.X ⟨(j : ℕ) - 1, by have := j.isLt; omega⟩)

/-- The inverse: `t ↦ c₀`, `a_j ↦ c_{j+1}`. -/
def fromLine (n : ℕ) (hn : 1 ≤ n) : (MvPolynomial (Fin (n - 1)) k)[X] →+* MvPolynomial (Fin n) k :=
  Polynomial.eval₂RingHom
    (MvPolynomial.rename fun i : Fin (n - 1) => (⟨(i : ℕ) + 1, by have := i.isLt; omega⟩ : Fin n)).toRingHom
    (MvPolynomial.X ⟨0, by omega⟩)

theorem toLine_X {n : ℕ} (j : Fin n) : toLine k n (MvPolynomial.X j) =
    if hj : (j : ℕ) = 0 then X else C (MvPolynomial.X ⟨(j : ℕ) - 1, by have := j.isLt; omega⟩) := by
  rw [toLine, MvPolynomial.aeval_X]

theorem toLine_injective {n : ℕ} (hn : 1 ≤ n) : Function.Injective (toLine k n) := by
  have hinv : (fromLine k n hn).comp (toLine k n).toRingHom = RingHom.id _ := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [toLine, fromLine]
    · intro j
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, toLine_X, RingHom.id_apply]
      split_ifs with hj
      · simp only [fromLine, coe_eval₂RingHom, eval₂_X]
        congr 1; ext; simp [hj]
      · simp only [fromLine, coe_eval₂RingHom, eval₂_C, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          MvPolynomial.rename_X]
        congr 1; ext; simp; omega
  exact Function.LeftInverse.injective (g := fromLine k n hn) fun p => RingHom.congr_fun hinv p

/-- The coefficients of `RH.ChowlaAll.famGen`. -/
theorem coeff_famGen (n m : ℕ) :
    (RH.ChowlaAll.famGen (F := k) n).coeff m =
      (if m = n then 1 else 0) + if hm : 1 ≤ m ∧ m < n then MvPolynomial.X ⟨m - 1, by omega⟩ else 0 := by
  rw [RH.ChowlaAll.famGen, coeff_add, coeff_X_pow, finsetSum_coeff]
  congr 1
  simp only [coeff_C_mul_X_pow]
  split_ifs with hm
  · rw [Finset.sum_eq_single ⟨m - 1, by omega⟩]
    · rw [if_pos (by simp; omega)]
    · intro i _ hi
      rw [if_neg]
      intro h'; apply hi; ext; simp; omega
    · simp
  · apply Finset.sum_eq_zero
    intro i _
    rw [if_neg]
    have := i.isLt
    omega

/-- Each shifted generic polynomial is monic. -/
theorem genericPoly_add_monic {n : ℕ} {g : k[X]} (hg : g.natDegree < n) :
    (genericPoly k n + g.map MvPolynomial.C).Monic := by
  refine monic_of_natDegree_le_of_coeff_eq_one n (natDegree_le_iff_coeff_eq_zero.2 fun N hN => ?_) ?_
  · rw [coeff_add, genericPoly, coeff_genMonic, coeff_map, coeff_eq_zero_of_natDegree_lt (hg.trans hN), map_zero,
      add_zero, dif_neg (by omega), if_neg (by omega)]
  · rw [coeff_add, genericPoly, coeff_genMonic, coeff_map, coeff_eq_zero_of_natDegree_lt hg, map_zero, add_zero,
      dif_neg (lt_irrefl n), if_pos rfl]

theorem line_X {n : ℕ} (g₀ : k[X]) (j : Fin n) :
    ((toLine k n).comp (shiftMap k n g₀)) (MvPolynomial.X j) =
      toLine k n (MvPolynomial.X j) - C (MvPolynomial.C (g₀.coeff j)) := by
  simp [shiftMap, toLine_X]

theorem line_C {n : ℕ} (g₀ : k[X]) (a : k) :
    ((toLine k n).comp (shiftMap k n g₀)) (MvPolynomial.C a) = C (MvPolynomial.C a) := by
  simp [shiftMap, toLine]

/-- **The shift by `h_{i₀}`, then `c ↦ (t, a)`, takes `Pᵢ` to the tree's `(famGen n + (hᵢ − h_{i₀})) + t`.** -/
theorem map_line_eq {n : ℕ} (hn : 1 ≤ n) {g g₀ : k[X]} (hg : g.natDegree < n) (hg₀ : g₀.natDegree < n) :
    (genericPoly k n + g.map MvPolynomial.C).map ((toLine k n).comp (shiftMap k n g₀)).toRingHom =
      ((RH.ChowlaAll.famGen n + (g - g₀).map MvPolynomial.C).map
        (Polynomial.C : MvPolynomial (Fin (n - 1)) k →+* _)) + Polynomial.C Polynomial.X := by
  ext1 m
  simp only [coeff_map, coeff_add, map_add, coeff_C, coeff_sub, coeff_famGen, genericPoly, coeff_genMonic,
    AlgHom.toRingHom_eq_coe, RingHom.coe_coe, line_C]
  rcases Nat.lt_trichotomy m n with hlt | rfl | hgt
  · rw [dif_pos hlt, line_X, toLine_X]
    by_cases h0 : m = 0
    · subst h0
      simp only [dif_pos, if_pos, if_neg (by omega : (0 : ℕ) ≠ n)]
      simp
      ring
    · rw [dif_neg (by simpa using h0), dif_pos ⟨by omega, hlt⟩, if_neg h0, if_neg (by omega)]
      simp
      ring
  · rw [dif_neg (lt_irrefl _), if_pos rfl, if_pos rfl, dif_neg (by omega), if_neg (by omega),
      coeff_eq_zero_of_natDegree_lt hg, coeff_eq_zero_of_natDegree_lt hg₀]
    simp
  · rw [dif_neg (by omega), if_neg (by omega), if_neg (by omega), dif_neg (by omega), if_neg (by omega),
      coeff_eq_zero_of_natDegree_lt (hg.trans hgt), coeff_eq_zero_of_natDegree_lt (hg₀.trans hgt)]
    simp

/-- **`disc Pᵢ ↦ Dgen n (hᵢ − h_{i₀})`.** -/
theorem discr_line {n : ℕ} (hn : 1 ≤ n) {g g₀ : k[X]} (hg : g.natDegree < n) (hg₀ : g₀.natDegree < n) :
    ((toLine k n).comp (shiftMap k n g₀)) (genericPoly k n + g.map MvPolynomial.C).discr =
      RH.ChowlaAll.Dgen n (g - g₀) := by
  have h := RH.TwinPrime.discr_map_of_monic ((toLine k n).comp (shiftMap k n g₀)).toRingHom
    (genericPoly_add_monic k hg)
  rw [map_line_eq k hn hg hg₀, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at h
  rw [← h]
  rfl

end Line

/-- A polynomial over a field that is a square in its field of fractions is a square (`F[X]` is integrally closed). -/
theorem isSquare_of_isSquare_algebraMap {F : Type*} [Field F] {p : F[X]}
    (hp : IsSquare (algebraMap F[X] (FractionRing F[X]) p)) : IsSquare p := by
  obtain ⟨y, hy⟩ := hp
  obtain ⟨g, hg⟩ := IsIntegrallyClosed.exists_algebraMap_eq_of_isIntegral_pow (R := F[X])
    (K := FractionRing F[X]) (x := y) two_pos (by rw [sq, ← hy]; exact isIntegral_algebraMap)
  refine ⟨g, IsFractionRing.injective F[X] (FractionRing F[X]) ?_⟩
  rw [map_mul, hg, hy]

/-- **The discriminants are independent.** For `char k ≠ 2`, `n ≥ 2`, distinct `hᵢ` of degree `< n` and nonempty `T`,
`∏_{i∈T} disc(Xⁿ + Σ_{j<n} c_j Xʲ + hᵢ)` is not a square in `k(c₀, …, c_{n−1})`. -/
theorem not_isSquare_prod_discr (k : Type*) [Field k] (hF : ringChar k ≠ 2) {n : ℕ} (hn : 2 ≤ n) {m : ℕ}
    {h : Fin m → k[X]} (hinj : Function.Injective h) (hd : ∀ i, (h i).natDegree < n) {T : Finset (Fin m)}
    (hT : T.Nonempty) :
    ¬ IsSquare (∏ i ∈ T, ((genericPoly k n + (h i).map MvPolynomial.C).map
      (algebraMap (MvPolynomial (Fin n) k) (FractionRing (MvPolynomial (Fin n) k)))).discr) := by
  classical
  obtain ⟨i₀, hi₀⟩ := hT
  let A := MvPolynomial (Fin n) k
  let R := MvPolynomial (Fin (n - 1)) k
  let Fb := AlgebraicClosure (FractionRing R)
  let ι : R →+* Fb := algebraMap R Fb
  have hι : Function.Injective ι := by
    show Function.Injective (algebraMap R Fb)
    rw [IsScalarTower.algebraMap_eq R (FractionRing R) Fb]
    exact (algebraMap (FractionRing R) Fb).injective.comp (IsFractionRing.injective R (FractionRing R))
  set Ψ : A →+* R[X] := ((toLine k n).comp (shiftMap k n (h i₀))).toRingHom with hΨdef
  have hΨ : Function.Injective Ψ := (toLine_injective k (by omega)).comp (shiftMap_injective k n (h i₀))
  set Φ : A →+* Fb[X] := (Polynomial.mapRingHom ι).comp Ψ with hΦdef
  have hΦ : Function.Injective Φ := (Polynomial.map_injective ι hι).comp hΨ
  -- each discriminant goes to `Dgen n (hᵢ − h_{i₀})`
  have hdisc : ∀ i, Φ (genericPoly k n + (h i).map MvPolynomial.C).discr =
      (RH.ChowlaAll.Dgen n (h i - h i₀)).map ι := by
    intro i
    rw [hΦdef, RingHom.comp_apply, Polynomial.coe_mapRingHom, hΨdef, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      discr_line k (by omega) (hd i) (hd i₀)]
  -- the product, in `A`
  set D := ∏ i ∈ T, (genericPoly k n + (h i).map MvPolynomial.C).discr with hD
  have hprodK : ∏ i ∈ T, ((genericPoly k n + (h i).map MvPolynomial.C).map (algebraMap A (FractionRing A))).discr =
      algebraMap A (FractionRing A) D := by
    rw [hD, map_prod]
    exact Finset.prod_congr rfl fun i _ =>
      RH.TwinPrime.discr_map_of_monic _ (genericPoly_add_monic k (hd i))
  rw [hprodK]
  rintro ⟨y, hy⟩
  -- a square of `K` is a square of `F̄(t)`, hence of `F̄[t]`
  let L := FractionRing Fb[X]
  have hinjL : Function.Injective ((algebraMap Fb[X] L).comp Φ) := (IsFractionRing.injective Fb[X] L).comp hΦ
  let φ : FractionRing A →+* L := IsFractionRing.lift hinjL
  have hsq : IsSquare (algebraMap Fb[X] L (Φ D)) := by
    refine ⟨φ y, ?_⟩
    rw [← map_mul, ← hy, IsFractionRing.lift_algebraMap]
    rfl
  obtain ⟨g, hg⟩ := isSquare_of_isSquare_algebraMap hsq
  -- `Φ D = D₀ · D₁`
  set D₀ := (RH.ChowlaAll.Dgen (F := k) n 0).map ι with hD₀
  set D₁ := ∏ i ∈ T.erase i₀, (RH.ChowlaAll.Dgen n (h i - h i₀)).map ι with hD₁
  have hsplit : Φ D = D₀ * D₁ := by
    rw [hD, map_prod, Finset.prod_congr rfl fun i _ => hdisc i, ← Finset.mul_prod_erase T _ hi₀, sub_self]
  obtain ⟨hpos, hres0⟩ := RH.ChowlaAll.Dgen_zero_separable (F := k) hF hn
  have hdeg : 1 ≤ D₀.natDegree := by rw [hD₀, natDegree_map_eq_of_injective hι]; exact hpos
  have hD₀ne : D₀ ≠ 0 := by intro h0; rw [h0, natDegree_zero] at hdeg; omega
  have hsep : D₀.Separable := by
    have hder : derivative D₀ = (derivative (RH.ChowlaAll.Dgen (F := k) n 0)).map ι := derivative_map _ ι
    apply RH.ChowlaAll.isCoprime_of_resultant_ne_zero hD₀ne (k := (derivative (RH.ChowlaAll.Dgen (F := k) n 0)).natDegree)
    · rw [hder]; exact natDegree_map_le
    · rw [hD₀, natDegree_map_eq_of_injective hι, hder, resultant_map_map]
      exact (map_ne_zero_iff ι hι).mpr hres0
  have hne : ∀ i ∈ T.erase i₀, h i - h i₀ ≠ 0 := fun i hi =>
    sub_ne_zero.2 (hinj.ne (Finset.ne_of_mem_erase hi))
  have hdeg' : ∀ i, (h i - h i₀).natDegree < n := fun i =>
    (natDegree_sub_le _ _).trans_lt (max_lt (hd i) (hd i₀))
  have hcop : IsCoprime D₀ D₁ := by
    refine IsCoprime.prod_right fun i hi => ?_
    apply RH.ChowlaAll.isCoprime_of_resultant_ne_zero hD₀ne le_rfl
    rw [hD₀, natDegree_map_eq_of_injective hι, natDegree_map_eq_of_injective hι, resultant_map_map]
    exact (map_ne_zero_iff ι hι).mpr (RH.ChowlaAll.resultant_ne_zero_generic hF hn (hne i hi) (hdeg' i))
  have hD₁ne : D₁ ≠ 0 := Finset.prod_ne_zero_iff.2 fun i hi =>
    (Polynomial.map_ne_zero_iff hι).2 (RH.ChowlaMany.Dgen_ne_zero hF hn (hne i hi) (hdeg' i))
  exact RH.ChowlaAll.not_square_of_separable hsep hdeg hcop hD₁ne ⟨g, by rw [← hsplit, hg, sq]⟩

end RH.PrimeTuples

#print axioms RH.PrimeTuples.toLine_injective
#print axioms RH.PrimeTuples.map_line_eq
#print axioms RH.PrimeTuples.discr_line
#print axioms RH.PrimeTuples.isSquare_of_isSquare_algebraMap
#print axioms RH.PrimeTuples.not_isSquare_prod_discr
