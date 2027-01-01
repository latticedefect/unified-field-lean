import Vendor.Whole.Dec27.PastExtremal.EntryMult
import Vendor.Whole.Dec30.ThesisCh5.Network
import Vendor.FLT.Theorems.Thm_ModularCurve_ssJSet_eq_ssJSetHasse
import Vendor.FLT.Theorems.Thm_ModularCurve_ofNat1728_mem_ssJSetHasse_iff
import Vendor.FLT.Theorems.Thm_ModularCurve_ModularPolynomialData_phi_eq_phiTwo
import Vendor.FLT.Theorems.Thm_ModularCurve_card_eq_of_ssJSet
import Vendor.FLT.Theorems.Thm_ModularCurve_ssJSet_finite
import Vendor.FLT.Theorems.Thm_ModularCurve_nonempty_modularPolynomialData
import Vendor.Whole.Dec31.ComputableEq.ComputableEq

/-!
# Jacquet–Langlands at 167, the bridge: the explicit `B₂(167)` is FLT's supersingular Hecke matrix

Thesis chapter 5, item 67. The tree had Jacquet–Langlands for the abstract supersingular Hecke matrix
`ssHeckeMatrixC p K 1 ℓ` at every prime level (`RH.Physics.brandt_hecke_exact_every_level`), the abstract entry as a
root multiplicity of `Φ_ℓ(j(x), Y)` (`RH.PastExtremal.EntryMult.entry_eq_rootMult`), and the explicit matrix `B167` as
the `Φ₂`-factorisation over `𝔽₁₆₇² = 𝔽₁₆₇[i]` of the fifteen listed `j`'s (`RH.ThesisCh5.phi_two_correspondence`).
What was missing (the Nov 1 file says "Not done: supersingularity of each `ssJ i`") is the map between the two: this file.

**What is proved here.**
* **`emb`**: `𝔽₁₆₇[i] → K` for any algebraically closed `K` of characteristic 167 (`i ↦` a square root of `−1`,
  Mathlib's `QuadraticAlgebra.lift`).
* **`sj_mem`**: the fifteen `j`'s are supersingular in `K`. `1728` is (`167 ≡ 3 mod 4`, FLT's
  `ofNat1728_mem_ssJSetHasse_iff`), and every root of `Φ₂(j, Y)` at a supersingular `j` is supersingular (FLT's
  `mem_ssJSet_of_mem_roots_fibrePoly`); the roots of `Φ₂(jᵢ, Y)` are the `j`'s of row `i` of `B167`, and a spanning tree of
  `B167`'s graph from `1728` (`parent`, `depth`, checked by `decide`) reaches all fifteen.
* **`placeEquiv`**: `Fin 15 ≃` the level-one supersingular places of `K`: each `j` is the `j` of one place
  (`exists_ssPlace`), places are determined by `j` (`ss_evalAt_injOn`), and there are exactly 15 supersingular `j`'s
  (FLT's `card_eq_of_ssJSet`), so the fifteen are all of them.
* **`hecke_entry`**: over the residue field of a place of `ℚ̄` over 167,
  `ssHeckeMatrixC 167 K 1 2 (σ k) (σ i) = B167 i k`: FLT's matrix is `B167ᵀ` after relabelling.

**Used by name.** `entry_eq_rootMult`, `exists_ssPlace`, `TraceBound.ss_evalAt_injOn`, `HeckeRelation.fibrePoly_map`,
`phi_two_correspondence`, `FLT167.ssJ_injective`, `ssJ_zero`; FLT's `phi_eq_phiTwo`, `ssJSet_eq_ssJSetHasse`,
`ofNat1728_mem_ssJSetHasse_iff`, `mem_ssJSet_of_mem_roots_fibrePoly`, `card_eq_of_ssJSet`, `ssJSet_finite`.

**Triviality check.** The supersingularity of the fifteen elements is not computed (no Hasse invariant is evaluated): it
is carried from `1728` along the edges of the matrix by FLT's theorem that isogenous curves are both supersingular. The
matching of entries is FLT's place-theoretic matrix on one side and the explicit matrix on the other.
-/

set_option autoImplicit false


noncomputable section

namespace RH.JL167

open Polynomial ModularCurve AlgebraicCurve
open RH.Thesis.Framework.Brandt (B167)
open RH.Thesis.FLT167 (F167 ssJ)

/-! ## The graph of `B167` is connected: a spanning tree from `ssJ 0 = 1728` -/

/-- The parent of each vertex in a breadth-first tree of `B167` rooted at `0`. -/
def parent : Fin 15 → Fin 15 := ![0, 0, 1, 1, 3, 4, 3, 6, 4, 2, 9, 2, 9, 7, 10]

/-- The depth of each vertex in that tree. -/
def depth : Fin 15 → ℕ := ![0, 1, 2, 2, 3, 4, 3, 4, 4, 3, 4, 3, 4, 5, 5]

theorem tree_edges : ∀ j : Fin 15, j ≠ 0 → B167 (parent j) j ≠ 0 ∧ depth (parent j) < depth j := by
  decide +kernel

theorem B167_nonneg : ∀ i j : Fin 15, 0 ≤ B167 i j := by
  letI : ∀ i j : Fin 15, Decidable (0 ≤ B167 i j) := fun i j => Int.decLe _ _
  decide

/-! ## `𝔽₁₆₇[i]` in an algebraically closed field of characteristic 167 -/

section Embed

variable (K : Type*) [Field K] [IsAlgClosed K] [CharP K 167]

theorem exists_sqrt_neg_one : ∃ u : K, u * u = -1 := by
  obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : K) (by norm_num : 0 < 2)
  exact ⟨u, by rw [← hu, sq]⟩

/-- **`𝔽₁₆₇[i] → K`**, `i ↦` a square root of `−1`. -/
def emb : F167 →+* K :=
  letI : Algebra (ZMod 167) K := (ZMod.castHom (dvd_refl 167) K).toAlgebra
  (QuadraticAlgebra.lift ⟨Classical.choose (exists_sqrt_neg_one K), by
    rw [Classical.choose_spec (exists_sqrt_neg_one K), zero_smul, add_zero, neg_smul, one_smul]⟩).toRingHom

end Embed

/-! ## Root multiplicities in a product of linear factors -/

theorem rootMult_prod_pow {L ι : Type*} [Field L] [Fintype ι] [DecidableEq ι] (s : ι → L)
    (hs : Function.Injective s) (n : ι → ℕ) (k : ι) :
    (∏ j, (X - C (s j)) ^ n j).rootMultiplicity (s k) = n k := by
  classical
  rw [← count_roots, roots_prod _ _ (Finset.prod_ne_zero_iff.2 fun j _ => pow_ne_zero _ (X_sub_C_ne_zero _)),
    Multiset.count_bind]
  simp only [roots_pow, roots_X_sub_C, Multiset.count_nsmul, Multiset.count_singleton, hs.eq_iff]
  rw [← Finset.sum_eq_multiset_sum]
  simp

/-! ## The fifteen `j`'s in `K` and the supersingular places -/

section Places

variable {K : Type} [Field K] [DecidableEq K] [IsAlgClosed K] [CharP K 167]

/-- The fifteen supersingular `j`'s, in `K`. -/
def sj (i : Fin 15) : K := emb K (ssJ i)

theorem sj_injective : Function.Injective (sj (K := K)) :=
  (emb K).injective.comp RH.Thesis.FLT167.ssJ_injective

/-- **`Φ₂(jᵢ, Y) = ∏ⱼ (Y − jⱼ)^{B_ij}` in `K`**, for any modular polynomial data at 2. -/
theorem fibre_sj (d : ModularPolynomialData 2) (i : Fin 15) :
    fibrePoly d.Φ (sj (K := K) i) = ∏ j, (X - C (sj (K := K) j)) ^ (B167 i j).toNat := by
  rw [ModularPolynomialData.phi_eq_phiTwo d, sj, ← RH.PastExtremal.HeckeRelation.fibrePoly_map,
    RH.ThesisCh5.phi_two_correspondence, Polynomial.map_prod]
  simp only [Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
  rfl

theorem sj_zero_mem : sj (K := K) 0 ∈ ssJSet 167 K := by
  rw [ssJSet_eq_ssJSetHasse 167 (by norm_num) K, sj, RH.Thesis.FLT167.ssJ_zero, map_ofNat]
  exact (ofNat1728_mem_ssJSetHasse_iff 167 (by norm_num) K).2 (by norm_num)

/-- A `Φ₂`-neighbour of a supersingular `j` is supersingular. -/
theorem sj_step (d : ModularPolynomialData 2) {i j : Fin 15} (hi : sj (K := K) i ∈ ssJSet 167 K)
    (hij : B167 i j ≠ 0) : sj (K := K) j ∈ ssJSet 167 K := by
  refine mem_ssJSet_of_mem_roots_fibrePoly 167 (ℓ := 2) (by norm_num) d hi ?_
  rw [fibre_sj, mem_roots (Finset.prod_ne_zero_iff.2 fun k _ => pow_ne_zero _ (X_sub_C_ne_zero _)),
    ← dvd_iff_isRoot]
  have hpos : 0 < (B167 i j).toNat := by have := B167_nonneg i j; omega
  exact (dvd_pow_self _ hpos.ne').trans
    (Finset.dvd_prod_of_mem (fun k => (X - C (sj (K := K) k)) ^ (B167 i k).toNat) (Finset.mem_univ j))

/-- **The fifteen `j`'s are supersingular.** -/
theorem sj_mem (i : Fin 15) : sj (K := K) i ∈ ssJSet 167 K := by
  obtain ⟨d⟩ := nonempty_modularPolynomialData 2
  suffices h : ∀ n, ∀ j : Fin 15, depth j = n → sj (K := K) j ∈ ssJSet 167 K from h _ i rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro j hj
    by_cases h0 : j = 0
    · subst h0; exact sj_zero_mem
    · obtain ⟨hB, hd⟩ := tree_edges j h0
      exact sj_step d (ih _ (hj ▸ hd) _ rfl) hB

theorem exists_place (i : Fin 15) : ∃ x : ↥(ssPlaces 167 1 K), x.1.evalAt (jGeomGen K 1) = sj i :=
  RH.PastExtremal.HeckeMatrix.exists_ssPlace (p := 167) (by norm_num) (sj_mem i)

/-- The supersingular place with `j = jᵢ`. -/
def place (i : Fin 15) : ↥(ssPlaces 167 1 K) := Classical.choose (exists_place (K := K) i)

theorem place_j (i : Fin 15) : (place (K := K) i).1.evalAt (jGeomGen K 1) = sj i :=
  Classical.choose_spec (exists_place i)

theorem place_injective : Function.Injective (place (K := K)) := fun a b h =>
  sj_injective (K := K) (by rw [← place_j (K := K) a, ← place_j (K := K) b, h])

/-- **The fifteen are all the supersingular places.** -/
theorem place_surjective : Function.Surjective (place (K := K)) := by
  intro y
  have hy : y.1.evalAt (jGeomGen K 1) ∈ ssJSet 167 K := RH.PastExtremal.HeckeMatrix.jv_mem y
  set T := (ssJSet_finite 167 K).toFinset
  have hT := card_eq_of_ssJSet 167 (by norm_num) K T (fun j => Set.Finite.mem_toFinset _)
  set S := Finset.univ.image (sj (K := K))
  have hS : S.card = 15 := by rw [Finset.card_image_of_injective _ sj_injective]; simp
  have hST : S ⊆ T := fun a ha => by
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 ha
    exact (Set.Finite.mem_toFinset _).2 (sj_mem i)
  have heq : S = T := Finset.eq_of_subset_of_card_le hST (by rw [hT, hS]; decide)
  have hyS : y.1.evalAt (jGeomGen K 1) ∈ S := heq ▸ (Set.Finite.mem_toFinset _).2 hy
  obtain ⟨i, -, hi⟩ := Finset.mem_image.1 hyS
  refine ⟨i, Subtype.ext (RH.PastExtremal.TraceBound.ss_evalAt_injOn (p := 167) (K := K) (by norm_num)
    (place i).2 y.2 ?_)⟩
  show (place i).1.evalAt (jGeomGen K 1) = y.1.evalAt (jGeomGen K 1)
  rw [place_j, hi]

/-- **`Fin 15 ≃` the level-one supersingular places at 167**, `i ↦` the place with `j = jᵢ`. -/
def placeEquiv : Fin 15 ≃ ↥(ssPlaces 167 1 K) := Equiv.ofBijective _ ⟨place_injective, place_surjective⟩

theorem placeEquiv_j (i : Fin 15) : (placeEquiv (K := K) i).1.evalAt (jGeomGen K 1) = sj i := place_j i

theorem rootMult_sj (d : ModularPolynomialData 2) (i k : Fin 15) :
    ((fibrePoly d.Φ (sj (K := K) i)).rootMultiplicity (sj k) : ℤ) = B167 i k := by
  rw [fibre_sj, rootMult_prod_pow _ sj_injective]
  exact Int.toNat_of_nonneg (B167_nonneg i k)

end Places

/-! ## FLT's supersingular Hecke matrix at `(167, 2)` is `B167ᵀ` -/

open ModularCurve in
/-- **FLT's supersingular Hecke matrix at level 167 and `ℓ = 2` is the explicit `B₂(167)`, transposed and relabelled**:
`ssHeckeMatrixC 167 K 1 2 (σ k) (σ i) = B167 i k`, `K` the residue field of a place of `ℚ̄` over 167. -/
theorem hecke_entry (A : ValuationSubring (AlgebraicClosure ℚ)) (hA : A.LiesOverPrime 167)
    [DecidableEq (IsLocalRing.ResidueField A)] [IsAlgClosed (IsLocalRing.ResidueField A)]
    [CharP (IsLocalRing.ResidueField A) 167]
    (hα : (heckeAlphaC (IsLocalRing.ResidueField A) 1 2).toRingHom.IsIntegral)
    (hβ : (heckeBetaC (IsLocalRing.ResidueField A) 1 2).toRingHom.IsIntegral) (i k : Fin 15) :
    ssHeckeMatrixC 167 (IsLocalRing.ResidueField A) 1 2 hα hβ (placeEquiv k) (placeEquiv i) = B167 i k := by
  obtain ⟨d⟩ := nonempty_modularPolynomialData 2
  rw [RH.PastExtremal.EntryMult.entry_eq_rootMult (p := 167) (by norm_num) A hA (by norm_num) hα hβ d,
    placeEquiv_j, placeEquiv_j]
  exact rootMult_sj d i k

end RH.JL167
