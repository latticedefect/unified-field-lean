import Vendor.Whole.Dec31.JL167.Bridge
import Vendor.Whole.Jan01.ZerosBalance.Exhaust

/-!
# The two classes at `11` are the curves `j = 1728` and `j = 0`

Tom, 2027-01-01: "Join the curves".

`Eleven.lean` and `Exhaust.lean` built the supersingular network at `11` as lattices: two classes, `O` and `I`, and at the
prime `2` exactly six ideal arrows, with the Brandt matrix `[[1, 2], [3, 0]]` (`brandt`, `exhaustive`). Here the other side,
the curves, in the way `RH.JL167` did it at `167`:

* **`fibre_sj`**: for every modular polynomial of level `2` (FLT's `ModularPolynomialData.phi_eq_phiTwo`: it is the classical
  `Φ₂`), in characteristic `11`, `Φ₂(1728, Y) = (Y − 1728) Y²` and `Φ₂(0, Y) = (Y − 1728)³`: the matrix `[[1, 2], [3, 0]]`
  on `(1728, 0)`.
* **`sj_mem`**: `1728` and `0` are supersingular: `1728` since `11 ≡ 3 (mod 4)` (FLT's `ofNat1728_mem_ssJSetHasse_iff`), `0`
  as a root of `Φ₂(1728, Y)` (FLT's `mem_ssJSet_of_mem_roots_fibrePoly`).
* **`placeEquiv`**: they are all the supersingular places: FLT counts `11/12 + 1 + 1 = 2` supersingular `j`'s
  (`card_eq_of_ssJSet`).
* **`hecke_entry`**: FLT's supersingular Hecke matrix at `(11, 2)` is `[[1, 2], [3, 0]]`, transposed (FLT's convention),
  on the places `j = 1728`, `j = 0` (`entry_eq_rootMult`).
* **`classes_are_curves`**: so the number of ideal arrows from class `x` to class `y`, built from the lattices, is FLT's
  supersingular Hecke entry at `(j_y, j_x)`, with `O ↦ 1728` and `I ↦ 0`; and this is the only matching of the two classes
  with the two curves that carries the one matrix to the other (`matching_unique`).

**Triviality check.** The supersingularity of `0` is not computed: it is carried from `1728` along `Φ₂`. The identification
is by the Hecke structure at `2`: the class with a loop at `2` (`O`) is the curve with a `2`-isogeny to itself (`1728`),
the other class the other curve.

**Not here.** `End(E_{1728}) ≅ O`: that is `Deuring.lean` (`end_eq_O`). Other `ℓ`: `ThreeCurves.lean` at `3`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

noncomputable section

namespace RH.ZerosBalance.Curves

open Polynomial ModularCurve RH.JL167

instance fact11 : Fact (Nat.Prime 11) := ⟨by norm_num⟩

/-- The Brandt matrix at `2` on `(1728, 0)`. -/
def B11 : Fin 2 → Fin 2 → ℤ := ![![1, 2], ![3, 0]]

section Places

variable {K : Type} [Field K] [DecidableEq K] [IsAlgClosed K] [CharP K 11]

/-- The two supersingular `j`'s in characteristic `11`. -/
def sj (i : Fin 2) : K := ![1728, 0] i

omit [DecidableEq K] [IsAlgClosed K] in
theorem h11 : (11 : K) = 0 := by exact_mod_cast CharP.cast_eq_zero K 11

omit [DecidableEq K] [IsAlgClosed K] in
/-- `Φ₂(c, Y)` with its coefficients at `c`. -/
theorem fibre_phiTwo (c : K) : fibrePoly phiTwo c = X ^ 3 + C (-c ^ 2 + 1488 * c - 162000) * X ^ 2 +
    C (1488 * c ^ 2 + 40773375 * c + 8748000000) * X + C (c ^ 3 - 162000 * c ^ 2 + 8748000000 * c - 157464000000000) := by
  simp only [fibrePoly, phiTwo, phiTwoC2, phiTwoC1, phiTwoC0, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_mul,
    Polynomial.map_X, Polynomial.map_C, coe_eval₂RingHom]
  congr 3 <;> simp

theorem j1728_ne_zero : (1728 : K) ≠ 0 := by
  have : (1728 : K) = 1 := by linear_combination (157 : K) * h11 (K := K)
  rw [this]; exact one_ne_zero

theorem sj_injective : Function.Injective (sj (K := K)) := by
  intro a b h
  fin_cases a <;> fin_cases b <;> simp [sj] at h ⊢
  · exact j1728_ne_zero h
  · exact j1728_ne_zero h.symm

/-- **`Φ₂(1728, Y) = (Y − 1728) Y²` and `Φ₂(0, Y) = (Y − 1728)³` in characteristic `11`**, for every modular polynomial of
level `2`. -/
theorem fibre_sj0 (d : ModularPolynomialData 2) :
    fibrePoly d.Φ (sj (K := K) 0) = ∏ j, (X - C (sj (K := K) j)) ^ (B11 0 j).toNat := by
  have hs0 : sj (K := K) 0 = 1728 := rfl
  have hs1 : sj (K := K) 1 = 0 := rfl
  rw [ModularPolynomialData.phi_eq_phiTwo d, fibre_phiTwo, Fin.prod_univ_two, hs0, hs1]
  have e2 : -(1728 : K) ^ 2 + 1488 * 1728 - 162000 = -1728 := by linear_combination (-52272 : K) * h11 (K := K)
  have e1 : 1488 * (1728 : K) ^ 2 + 40773375 * 1728 + 8748000000 = 0 := by
    linear_combination (7604321472 : K) * h11 (K := K)
  have e0 : (1728 : K) ^ 3 - 162000 * 1728 ^ 2 + 8748000000 * 1728 - 157464000000000 = 0 := by
    linear_combination (-12984184147968 : K) * h11 (K := K)
  rw [e2, e1, e0]
  have b0 : (B11 0 0).toNat = 1 := by decide
  have b1 : (B11 0 1).toNat = 2 := by decide
  rw [b0, b1, C_0, C_neg]
  ring

theorem fibre_sj1 (d : ModularPolynomialData 2) :
    fibrePoly d.Φ (sj (K := K) 1) = ∏ j, (X - C (sj (K := K) j)) ^ (B11 1 j).toNat := by
  have hs0 : sj (K := K) 0 = 1728 := rfl
  have hs1 : sj (K := K) 1 = 0 := rfl
  rw [ModularPolynomialData.phi_eq_phiTwo d, fibre_phiTwo, Fin.prod_univ_two, hs0, hs1]
  have e2 : -(0 : K) ^ 2 + 1488 * 0 - 162000 = -(3 * 1728) := by linear_combination (-14256 : K) * h11 (K := K)
  have e1 : 1488 * (0 : K) ^ 2 + 40773375 * 0 + 8748000000 = 3 * 1728 ^ 2 := by
    linear_combination (794458368 : K) * h11 (K := K)
  have e0 : (0 : K) ^ 3 - 162000 * 0 ^ 2 + 8748000000 * 0 - 157464000000000 = -(1728 ^ 3) := by
    linear_combination (-14314440019968 : K) * h11 (K := K)
  rw [e2, e1, e0]
  have b0 : (B11 1 0).toNat = 3 := by decide
  have b1 : (B11 1 1).toNat = 0 := by decide
  rw [b0, b1, pow_zero, mul_one, C_neg, C_neg, C_mul, C_mul, C_pow, C_pow, map_ofNat C 3]
  ring

/-- **`Φ₂(1728, Y) = (Y − 1728) Y²` and `Φ₂(0, Y) = (Y − 1728)³` in characteristic `11`**, for every modular polynomial of
level `2`. -/
theorem fibre_sj (d : ModularPolynomialData 2) (i : Fin 2) :
    fibrePoly d.Φ (sj (K := K) i) = ∏ j, (X - C (sj (K := K) j)) ^ (B11 i j).toNat := by
  fin_cases i
  · exact fibre_sj0 d
  · exact fibre_sj1 d

theorem sj_zero_mem : sj (K := K) 0 ∈ ssJSet 11 K := by
  rw [ssJSet_eq_ssJSetHasse 11 (by norm_num) K]
  show (1728 : K) ∈ ssJSetHasse 11 K
  exact (ofNat1728_mem_ssJSetHasse_iff 11 (by norm_num) K).2 (by norm_num)

/-- **`1728` and `0` are supersingular in characteristic `11`.** -/
theorem sj_mem (i : Fin 2) : sj (K := K) i ∈ ssJSet 11 K := by
  obtain ⟨d⟩ := nonempty_modularPolynomialData 2
  fin_cases i
  · exact sj_zero_mem
  · refine mem_ssJSet_of_mem_roots_fibrePoly 11 (ℓ := 2) (by norm_num) d sj_zero_mem ?_
    rw [fibre_sj, mem_roots (Finset.prod_ne_zero_iff.2 fun k _ => pow_ne_zero _ (X_sub_C_ne_zero _)), ← dvd_iff_isRoot]
    exact (dvd_pow_self _ (by decide)).trans
      (Finset.dvd_prod_of_mem (fun k => (X - C (sj (K := K) k)) ^ (B11 0 k).toNat) (Finset.mem_univ 1))

theorem exists_place (i : Fin 2) : ∃ x : ↥(ssPlaces 11 1 K), x.1.evalAt (jGeomGen K 1) = sj i :=
  RH.PastExtremal.HeckeMatrix.exists_ssPlace (p := 11) (by norm_num) (sj_mem i)

/-- The supersingular place with `j = jᵢ`. -/
def place (i : Fin 2) : ↥(ssPlaces 11 1 K) := Classical.choose (exists_place (K := K) i)

theorem place_j (i : Fin 2) : (place (K := K) i).1.evalAt (jGeomGen K 1) = sj i :=
  Classical.choose_spec (exists_place i)

theorem place_injective : Function.Injective (place (K := K)) := fun a b h =>
  sj_injective (K := K) (by rw [← place_j (K := K) a, ← place_j (K := K) b, h])

/-- **`1728` and `0` are all the supersingular places at `11`.** -/
theorem place_surjective : Function.Surjective (place (K := K)) := by
  intro y
  have hy : y.1.evalAt (jGeomGen K 1) ∈ ssJSet 11 K := RH.PastExtremal.HeckeMatrix.jv_mem y
  set T := (ssJSet_finite 11 K).toFinset
  have hT := card_eq_of_ssJSet 11 (by norm_num) K T (fun j => Set.Finite.mem_toFinset _)
  set S := Finset.univ.image (sj (K := K))
  have hS : S.card = 2 := by rw [Finset.card_image_of_injective _ sj_injective]; simp
  have hST : S ⊆ T := fun a ha => by
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 ha
    exact (Set.Finite.mem_toFinset _).2 (sj_mem i)
  have heq : S = T := Finset.eq_of_subset_of_card_le hST (by rw [hT, hS]; decide)
  have hyS : y.1.evalAt (jGeomGen K 1) ∈ S := heq ▸ (Set.Finite.mem_toFinset _).2 hy
  obtain ⟨i, -, hi⟩ := Finset.mem_image.1 hyS
  refine ⟨i, Subtype.ext (RH.PastExtremal.TraceBound.ss_evalAt_injOn (p := 11) (K := K) (by norm_num)
    (place i).2 y.2 ?_)⟩
  show (place i).1.evalAt (jGeomGen K 1) = y.1.evalAt (jGeomGen K 1)
  rw [place_j, hi]

/-- **`Fin 2 ≃` the supersingular places at `11`**: `0 ↦ j = 1728`, `1 ↦ j = 0`. -/
def placeEquiv : Fin 2 ≃ ↥(ssPlaces 11 1 K) := Equiv.ofBijective _ ⟨place_injective, place_surjective⟩

theorem placeEquiv_j (i : Fin 2) : (placeEquiv (K := K) i).1.evalAt (jGeomGen K 1) = sj i := place_j i

theorem B11_nonneg (i k : Fin 2) : 0 ≤ B11 i k := by fin_cases i <;> fin_cases k <;> decide

theorem rootMult_sj (d : ModularPolynomialData 2) (i k : Fin 2) :
    ((fibrePoly d.Φ (sj (K := K) i)).rootMultiplicity (sj k) : ℤ) = B11 i k := by
  rw [fibre_sj, rootMult_prod_pow _ sj_injective]
  exact Int.toNat_of_nonneg (B11_nonneg i k)

end Places

/-- **FLT's supersingular Hecke matrix at `(11, 2)` is `[[1, 2], [3, 0]]` on `(1728, 0)`**, transposed. -/
theorem hecke_entry (A : ValuationSubring (AlgebraicClosure ℚ)) (hA : A.LiesOverPrime 11)
    [DecidableEq (IsLocalRing.ResidueField A)] [IsAlgClosed (IsLocalRing.ResidueField A)]
    [CharP (IsLocalRing.ResidueField A) 11]
    (hα : (heckeAlphaC (IsLocalRing.ResidueField A) 1 2).toRingHom.IsIntegral)
    (hβ : (heckeBetaC (IsLocalRing.ResidueField A) 1 2).toRingHom.IsIntegral) (i k : Fin 2) :
    ssHeckeMatrixC 11 (IsLocalRing.ResidueField A) 1 2 hα hβ (placeEquiv k) (placeEquiv i) = B11 i k := by
  obtain ⟨d⟩ := nonempty_modularPolynomialData 2
  rw [RH.PastExtremal.EntryMult.entry_eq_rootMult (p := 11) (by norm_num) A hA (by norm_num) hα hβ d,
    placeEquiv_j, placeEquiv_j]
  exact rootMult_sj d i k

open RH.ZerosBalance.Eleven in
/-- The lattice network's count of arrows from class `x` to class `y` is `B11 x y`. -/
theorem arrows_eq_B11 (x y : Fin 2) :
    (((Finset.univ.filter fun e => src e = x ∧ tgt e = y).card : ℕ) : ℤ) = B11 x y := by
  have h := congrFun (congrFun brandt x) y
  beta_reduce at h
  rw [h]
  fin_cases x <;> fin_cases y <;> rfl

/-- **The matching is forced**: the swap of the two classes does not carry `B11` to itself. -/
theorem matching_unique (σ : Equiv.Perm (Fin 2)) (h : ∀ x y, B11 (σ x) (σ y) = B11 x y) : σ = Equiv.refl _ := by
  have hσ0 : σ 0 = 0 := by
    have h00 := h 0 0
    revert h00
    generalize σ 0 = a
    fin_cases a <;> decide
  have hσ1 : σ 1 = 1 := by
    have hne : σ 1 ≠ σ 0 := fun h' => absurd (σ.injective h') (by decide)
    rw [hσ0] at hne
    revert hne
    generalize σ 1 = a
    fin_cases a <;> decide
  ext x
  fin_cases x
  · simp [hσ0]
  · simp [hσ1]

open RH.ZerosBalance.Eleven in
/-- **The two classes at `11` are the curves `j = 1728` and `j = 0`.** Over the residue field of a place of `ℚ̄` over `11`:
the ideal arrows at `2` from class `x` to class `y`, built from the lattices and all of them (`exhaustive`), are as many as
FLT's supersingular Hecke entry between the curves `j_x` and `j_y`, with `O ↦ 1728` and `I ↦ 0` (`placeEquiv_j`); and no
other matching of classes and curves does this. -/
theorem classes_are_curves (A : ValuationSubring (AlgebraicClosure ℚ)) (hA : A.LiesOverPrime 11)
    [DecidableEq (IsLocalRing.ResidueField A)] [IsAlgClosed (IsLocalRing.ResidueField A)]
    [CharP (IsLocalRing.ResidueField A) 11]
    (hα : (heckeAlphaC (IsLocalRing.ResidueField A) 1 2).toRingHom.IsIntegral)
    (hβ : (heckeBetaC (IsLocalRing.ResidueField A) 1 2).toRingHom.IsIntegral) :
    (placeEquiv (K := IsLocalRing.ResidueField A) 0).1.evalAt (jGeomGen _ 1) = 1728 ∧
      (placeEquiv (K := IsLocalRing.ResidueField A) 1).1.evalAt (jGeomGen _ 1) = 0 ∧
      (∀ x y : Fin 2, (((Finset.univ.filter fun e => src e = x ∧ tgt e = y).card : ℕ) : ℤ) =
        ssHeckeMatrixC 11 (IsLocalRing.ResidueField A) 1 2 hα hβ (placeEquiv y) (placeEquiv x)) ∧
      (∀ σ : Equiv.Perm (Fin 2), (∀ x y, B11 (σ x) (σ y) = B11 x y) → σ = Equiv.refl _) := by
  refine ⟨placeEquiv_j 0, placeEquiv_j 1, fun x y => ?_, matching_unique⟩
  rw [arrows_eq_B11, hecke_entry A hA hα hβ x y]

end RH.ZerosBalance.Curves
