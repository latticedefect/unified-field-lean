import Vendor.Whole.Jan01.ZerosBalance.Curves
import Vendor.Whole.Jan01.EichlerTrace.PartB
import Vendor.Whole.Jan01.EichlerTrace.PartD3b
import Vendor.Whole.Dec15.CdData.Families
import Vendor.Whole.Dec15.CdData.ClassFinite
import Vendor.Whole.Dec24.HeckeMatchLevelOne.DegeneracyLegs
import Vendor.FLT.Theorems.Thm_CerednikDrinfeld_exists_classSet_equiv_ssPlaces_one_kernelIdealSet_of_rationalEndSubring
import Vendor.FLT.Theorems.Thm_WeierstrassCurve_exists_supersingular_rationalEndSubring_range_eq_of_isMaximalOrder

/-!
# `End(E) ≅ O` for the curve `j = 1728` in characteristic `11`

Tom, 2027-01-01: "Prove End(E) ≅ O".

`Curves.lean` matched the two classes of `ℍ(−1, −11)` with the curves `j = 1728`, `j = 0` through the Hecke structure at `2`.
Here the endomorphism ring: **every elliptic curve with `j = 1728` over the residue field of a place of `ℚ̄` over `11` has its
ring of endomorphisms isomorphic to `O = Lam1 2 = ⟨1, i, (1 + j)/2, (i + k)/2⟩`**, the order the lattice network is built on
(`end_eq_O`).

**The argument.**
* `hdef11`: `ℍ(−1, −11)` is definite and ramified exactly at `11` (the tree's family theorem, `11 ≡ 3 mod 4`).
* FLT's Deuring theorem gives a supersingular curve `X₀` with `End(X₀) ≅ O`; FLT's Čerednik–Drinfeld matching `Φ` from the
  class set of `O` to the supersingular places gives, at every curve `W` at the place `Φ(mk x)`, `End(W) ≅ x O x⁻¹`
  (`conjByFiniteIdele`), and carries the Hecke matrices. At `x = 1` that order is `O` (`conjByFiniteIdele_one`).
* **Which place is `Φ(mk 1)`.** FLT's Brandt diagonal at a class is `#{γ ∈ O_x : nrd γ = ℓ} / |O_x^×|` (`heckeKernel_diag`).
  For the class of `1` the order is a conjugate `δ O δ⁻¹` (`conj_of_mk_one`), so the counts are those of `O`: the elements of
  norm `2` are `±1 ± i` (`normTwo_card`) and the units `±1, ±i` (`normOne_card`), `4/4 = 1` (`diag_one`). On the curves, the
  diagonal at `2` is `1` at `j = 1728` and `0` at `j = 0` (`hecke_entry`). So `Φ(mk 1)` is the place `j = 1728`.

**Triviality check.** The content is FLT's Deuring and Čerednik–Drinfeld theorems, used by name, and the identification of the
place, which uses the lattice counts of `O` and the curve side of `Curves.lean`.

**Not here.** `j = 0` and the left order of `I`: `JZero.lean` (`end_eq_leftOrder`). An explicit isomorphism (the statement is
through FLT's `θ`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2000000

noncomputable section

namespace RH.ZerosBalance.Deuring

open RH.ZerosBalance.Eleven RH.CdBalance RH.Thesis.Ricci.CMOrders QuaternionAlgebra ModularCurve CerednikDrinfeld
open scoped Quaternion TensorProduct

/-- **`ℍ(−1, −11)` is definite and ramified exactly at `11`.** -/
theorem hdef11 : IsDefiniteRamifiedExactlyAt (-1 : ℚ) (-(4 * ((2 : ℤ) : ℚ) + 3)) 11 := by
  have h := RH.CdData.isDefiniteRamifiedExactlyAt_neg_one_family 11 (by norm_num) (by norm_num)
  have e : (-(4 * ((2 : ℤ) : ℚ) + 3)) = -((11 : ℕ) : ℚ) := by norm_num
  rw [e]; exact h

theorem isOrder : IsOrder (Lam1 2) := maximal.isOrder

/-! ## 1. The elements of norm `1` and `2` of `O` -/

theorem mem_O_iff (γ : B) : γ ∈ Lam1 2 ↔ γ ∈ Submodule.span ℤ (Set.range vO) := by
  rw [vO, span_vLam1]

/-- The coordinates of an element of `O`, and its norm. -/
theorem nrd_of_mem {γ : B} (hγ : γ ∈ Submodule.span ℤ (Set.range vO)) :
    ∃ c : Fin 4 → ℤ, γ = ∑ m, (c m : ℚ) • vO m ∧
      4 * nrd γ = ((2 * c 0 + c 2) ^ 2 + (2 * c 1 + c 3) ^ 2 + 11 * (c 2 ^ 2 + c 3 ^ 2) : ℤ) := by
  obtain ⟨c, rfl⟩ := coords_of_mem hγ
  refine ⟨c, rfl, ?_⟩
  rw [nrd_eq_def]
  simp [Fin.sum_univ_four, vO, vLam1, f0, f1, f2, f3]
  ring

def two4 : Fin 4 → B := ![⟨1, 1, 0, 0⟩, ⟨1, -1, 0, 0⟩, ⟨-1, 1, 0, 0⟩, ⟨-1, -1, 0, 0⟩]
def one4 : Fin 4 → B := ![⟨1, 0, 0, 0⟩, ⟨-1, 0, 0, 0⟩, ⟨0, 1, 0, 0⟩, ⟨0, -1, 0, 0⟩]

theorem two4_injective : Function.Injective two4 := by
  intro p q h; fin_cases p <;> fin_cases q <;> simp_all [two4, QuaternionAlgebra.ext_iff] <;> norm_num at h

theorem one4_injective : Function.Injective one4 := by
  intro p q h; fin_cases p <;> fin_cases q <;> simp_all [one4, QuaternionAlgebra.ext_iff] <;> norm_num at h

theorem mem_of_coords (c0 c1 c2 c3 : ℤ) :
    ((⟨(c0 : ℚ) + c2 / 2, c1 + c3 / 2, c2 / 2, c3 / 2⟩ : B)) ∈ Submodule.span ℤ (Set.range vO) := by
  refine mem_of_certN ![c0, c1, c2, c3] ?_
  ext <;> simp [Fin.sum_univ_four, vO, vLam1, f0, f1, f2, f3] <;> ring

/-- **The elements of `O` of norm `2` are `±1 ± i`.** -/
theorem normTwo_iff (γ : B) : (γ ∈ Lam1 2 ∧ nrd γ = 2) ↔ γ ∈ Set.range two4 := by
  rw [mem_O_iff]
  constructor
  · rintro ⟨hγ, h2⟩
    obtain ⟨c, rfl, h4⟩ := nrd_of_mem hγ
    rw [h2] at h4
    have e' : (((2 * c 0 + c 2) ^ 2 + (2 * c 1 + c 3) ^ 2 + 11 * (c 2 ^ 2 + c 3 ^ 2) : ℤ) : ℚ) = 8 := by rw [← h4]; norm_num
    have e : (2 * c 0 + c 2) ^ 2 + (2 * c 1 + c 3) ^ 2 + 11 * (c 2 ^ 2 + c 3 ^ 2) = 8 := by exact_mod_cast e'
    have h2' : c 2 = 0 := by nlinarith [sq_nonneg (c 2), sq_nonneg (c 3), sq_nonneg (2 * c 0 + c 2), sq_nonneg (2 * c 1 + c 3)]
    have h3' : c 3 = 0 := by nlinarith [sq_nonneg (c 2), sq_nonneg (c 3), sq_nonneg (2 * c 0 + c 2), sq_nonneg (2 * c 1 + c 3)]
    rw [h2', h3'] at e
    have b0 : c 0 ≤ 1 := by nlinarith [sq_nonneg (c 1)]
    have b0' : -1 ≤ c 0 := by nlinarith [sq_nonneg (c 1)]
    have b1 : c 1 ≤ 1 := by nlinarith [sq_nonneg (c 0)]
    have b1' : -1 ≤ c 1 := by nlinarith [sq_nonneg (c 0)]
    have hc : c = ![c 0, c 1, c 2, c 3] := by ext m; fin_cases m <;> rfl
    rw [hc, h2', h3']
    interval_cases (c 0) <;> interval_cases (c 1) <;> simp at e
    · exact ⟨3, by ext <;> simp [two4, Fin.sum_univ_four, vO, vLam1, f0, f1, f2, f3]⟩
    · exact ⟨2, by ext <;> simp [two4, Fin.sum_univ_four, vO, vLam1, f0, f1, f2, f3]⟩
    · exact ⟨1, by ext <;> simp [two4, Fin.sum_univ_four, vO, vLam1, f0, f1, f2, f3]⟩
    · exact ⟨0, by ext <;> simp [two4, Fin.sum_univ_four, vO, vLam1, f0, f1, f2, f3]⟩
  · rintro ⟨p, rfl⟩
    fin_cases p
    · exact ⟨by convert mem_of_coords 1 1 0 0 using 1; ext <;> simp [two4], by simp [two4, nrd_eq_def]; norm_num⟩
    · exact ⟨by convert mem_of_coords 1 (-1) 0 0 using 1; ext <;> simp [two4], by simp [two4, nrd_eq_def]; norm_num⟩
    · exact ⟨by convert mem_of_coords (-1) 1 0 0 using 1; ext <;> simp [two4], by simp [two4, nrd_eq_def]; norm_num⟩
    · exact ⟨by convert mem_of_coords (-1) (-1) 0 0 using 1; ext <;> simp [two4], by simp [two4, nrd_eq_def]; norm_num⟩

/-- **The units of `O` are `±1, ±i`.** -/
theorem normOne_iff (γ : B) : (γ ∈ Lam1 2 ∧ nrd γ = 1) ↔ γ ∈ Set.range one4 := by
  rw [mem_O_iff]
  constructor
  · rintro ⟨hγ, h1⟩
    obtain ⟨c, rfl, h4⟩ := nrd_of_mem hγ
    rw [h1] at h4
    have e' : (((2 * c 0 + c 2) ^ 2 + (2 * c 1 + c 3) ^ 2 + 11 * (c 2 ^ 2 + c 3 ^ 2) : ℤ) : ℚ) = 4 := by rw [← h4]; norm_num
    have e : (2 * c 0 + c 2) ^ 2 + (2 * c 1 + c 3) ^ 2 + 11 * (c 2 ^ 2 + c 3 ^ 2) = 4 := by exact_mod_cast e'
    have h2' : c 2 = 0 := by nlinarith [sq_nonneg (c 2), sq_nonneg (c 3), sq_nonneg (2 * c 0 + c 2), sq_nonneg (2 * c 1 + c 3)]
    have h3' : c 3 = 0 := by nlinarith [sq_nonneg (c 2), sq_nonneg (c 3), sq_nonneg (2 * c 0 + c 2), sq_nonneg (2 * c 1 + c 3)]
    rw [h2', h3'] at e
    have b0 : c 0 ≤ 1 := by nlinarith [sq_nonneg (c 1)]
    have b0' : -1 ≤ c 0 := by nlinarith [sq_nonneg (c 1)]
    have b1 : c 1 ≤ 1 := by nlinarith [sq_nonneg (c 0)]
    have b1' : -1 ≤ c 1 := by nlinarith [sq_nonneg (c 0)]
    have hc : c = ![c 0, c 1, c 2, c 3] := by ext m; fin_cases m <;> rfl
    rw [hc, h2', h3']
    interval_cases (c 0) <;> interval_cases (c 1) <;> simp at e
    · exact ⟨1, by ext <;> simp [one4, Fin.sum_univ_four, vO, vLam1, f0, f1, f2, f3]⟩
    · exact ⟨3, by ext <;> simp [one4, Fin.sum_univ_four, vO, vLam1, f0, f1, f2, f3]⟩
    · exact ⟨2, by ext <;> simp [one4, Fin.sum_univ_four, vO, vLam1, f0, f1, f2, f3]⟩
    · exact ⟨0, by ext <;> simp [one4, Fin.sum_univ_four, vO, vLam1, f0, f1, f2, f3]⟩
  · rintro ⟨p, rfl⟩
    fin_cases p
    · exact ⟨by convert mem_of_coords 1 0 0 0 using 1; ext <;> simp [one4], by simp [one4, nrd_eq_def]⟩
    · exact ⟨by convert mem_of_coords (-1) 0 0 0 using 1; ext <;> simp [one4], by simp [one4, nrd_eq_def]⟩
    · exact ⟨by convert mem_of_coords 0 1 0 0 using 1; ext <;> simp [one4], by simp [one4, nrd_eq_def]⟩
    · exact ⟨by convert mem_of_coords 0 (-1) 0 0 using 1; ext <;> simp [one4], by simp [one4, nrd_eq_def]⟩

theorem card_of_range {f : Fin 4 → B} (hf : Function.Injective f) {P : B → Prop} (h : ∀ γ, P γ ↔ γ ∈ Set.range f) :
    Nat.card {γ : B // P γ} = 4 := by
  rw [Nat.card_congr (Equiv.subtypeEquivRight h), Nat.card_congr (Equiv.ofInjective f hf).symm, Nat.card_eq_fintype_card,
    Fintype.card_fin]

/-! ## 2. The class of `1` -/

abbrev U := Submodule.finiteIdeleStabilizer (Lam1 2)

/-- The order of any representative of the class of `1` is a conjugate of `O`. -/
theorem conj_of_mk_one (y : (B ⊗[ℚ] IsDedekindDomain.FiniteAdeleRing (NumberField.RingOfIntegers ℚ) ℚ)ˣ)
    (hy : ClassSet.mk U y = ClassSet.mk U 1) :
    ∃ δ : Bˣ, ∀ z : B, z ∈ Submodule.conjByFiniteIdele (Lam1 2) y ↔ ((δ⁻¹ : Bˣ) : B) * z * δ ∈ Lam1 2 := by
  obtain ⟨h, hh, k, hk, rfl⟩ := (DoubleCoset.eq _ _ _ _).mp hy.symm
  obtain ⟨δ, rfl⟩ := MonoidHom.mem_range.mp hh
  refine ⟨δ, fun z => ?_⟩
  rw [mul_one, RH.EichlerTrace.D3.conj_mul_stab (Lam1 2) isOrder _ k hk,
    show Submodule.finiteIdeleDiagonal B δ = Submodule.finiteIdeleDiagonal B δ * 1 by rw [mul_one],
    RH.EichlerTrace.D3.mem_conj_diag_mul_iff, conjByFiniteIdele_one (Lam1 2) isOrder.fg isOrder.spanTop]

/-- Conjugation keeps the counts. -/
theorem card_conj (δ : Bˣ) (O' : Submodule ℤ B) (hO' : ∀ z : B, z ∈ O' ↔ ((δ⁻¹ : Bˣ) : B) * z * δ ∈ Lam1 2) (m : ℚ) :
    Nat.card {γ : B // γ ∈ O' ∧ nrd γ = m} = Nat.card {γ : B // γ ∈ Lam1 2 ∧ nrd γ = m} := by
  have h1 : nrd ((δ⁻¹ : Bˣ) : B) * nrd (δ : B) = 1 := by rw [← nrd_mul, Units.inv_mul, nrd_one]
  have hn : ∀ z : B, nrd (((δ⁻¹ : Bˣ) : B) * z * (δ : B)) = nrd z := fun z => by
    rw [nrd_mul, nrd_mul]
    calc nrd ((δ⁻¹ : Bˣ) : B) * nrd z * nrd (δ : B) = nrd z * (nrd ((δ⁻¹ : Bˣ) : B) * nrd (δ : B)) := by ring
      _ = nrd z := by rw [h1, mul_one]
  refine Nat.card_congr
    { toFun := fun γ => ⟨((δ⁻¹ : Bˣ) : B) * γ.1 * (δ : B), (hO' _).1 γ.2.1, by rw [hn, γ.2.2]⟩
      invFun := fun γ => ⟨(δ : B) * γ.1 * ((δ⁻¹ : Bˣ) : B), (hO' _).2 (by
        rw [show ((δ⁻¹ : Bˣ) : B) * ((δ : B) * γ.1 * ((δ⁻¹ : Bˣ) : B)) * (δ : B) = γ.1 by
          simp [mul_assoc]]; exact γ.2.1), by
          rw [← hn, show ((δ⁻¹ : Bˣ) : B) * ((δ : B) * γ.1 * ((δ⁻¹ : Bˣ) : B)) * (δ : B) = γ.1 by simp [mul_assoc], γ.2.2]⟩
      left_inv := fun γ => Subtype.ext (by simp [mul_assoc])
      right_inv := fun γ => Subtype.ext (by simp [mul_assoc]) }

/-- **FLT's Brandt diagonal at the class of `1`, at `2`, is `1`**: `#{γ ∈ O : nrd γ = 2} / |O^×| = 4 / 4`. -/
theorem diag_one :
    classSetHeckeMatrix U (primeHeckeSet (Lam1 2) 2) (ClassSet.mk U 1) (ClassSet.mk U 1) = 1 := by
  have h := RH.EichlerTrace.heckeKernel_diag ha hb (Lam1 2) isOrder 2 Nat.prime_two (ClassSet.mk U 1)
  obtain ⟨δ, hδ⟩ := conj_of_mk_one (ClassSet.mk U 1).out (DoubleCoset.out_eq' _ _ _)
  have hnorm : (RH.EichlerTrace.normCount (Lam1 2) (ClassSet.mk U 1).out 2 : ℚ) = 4 := by
    unfold RH.EichlerTrace.normCount
    rw [card_conj δ _ hδ, card_of_range two4_injective (fun γ => by push_cast; exact normTwo_iff γ)]
    norm_num
  have hO : IsOrder (Submodule.conjByFiniteIdele (Lam1 2) (ClassSet.mk U 1).out) :=
    QuaternionAlgebra.IsOrder.conjByFiniteIdele (Lam1 2) isOrder _
  have hunit : (RH.EichlerTrace.unitCount (Submodule.conjByFiniteIdele (Lam1 2) (ClassSet.mk U 1).out) : ℚ) = 4 := by
    unfold RH.EichlerTrace.unitCount
    rw [Nat.card_congr (Equiv.subtypeEquivRight (RH.EichlerTrace.PartB.isUnitOf_iff ha hb hO)), card_conj δ _ hδ,
      card_of_range one4_injective normOne_iff]
    norm_num
  rw [hnorm, hunit] at h
  have : (classSetHeckeMatrix U (primeHeckeSet (Lam1 2) 2) (ClassSet.mk U 1) (ClassSet.mk U 1) : ℚ) = 1 := by
    simp only [classSetHeckeMatrix, Matrix.of_apply]
    rw [h]; norm_num
  exact_mod_cast this

/-! ## 3. `End(E_{1728}) ≅ O` -/

open RH.ZerosBalance.Curves in
/-- **Every elliptic curve with `j = 1728` in characteristic `11` has endomorphism ring `O`**, over the residue field of a
place of `ℚ̄` over `11`: there is an injective ring map from its endomorphisms to `ℍ(−1, −11)` with image exactly
`O = Lam1 2`, the order whose two ideal classes and arrows are the lattice network at `11`. -/
theorem end_eq_O (A : ValuationSubring (AlgebraicClosure ℚ)) (hA : A.LiesOverPrime 11)
    [DecidableEq (IsLocalRing.ResidueField A)] [IsAlgClosed (IsLocalRing.ResidueField A)]
    [CharP (IsLocalRing.ResidueField A) 11] [Algebra (ZMod 11) (IsLocalRing.ResidueField A)]
    [Algebra.IsAlgebraic (ZMod 11) (IsLocalRing.ResidueField A)]
    (W : WeierstrassCurve (IsLocalRing.ResidueField A)) [W.IsElliptic] (hW : W.j = 1728) :
    ∃ θW : ↥(WeierstrassCurve.rationalEndSubring (IsLocalRing.ResidueField A) W) →+* B,
      Function.Injective θW ∧ Set.range θW = (Lam1 2 : Set B) := by
  obtain ⟨hα, hβ⟩ := RH.HeckeMatchLevelOne.heckeAlphaC_heckeBetaC_isIntegral (IsLocalRing.ResidueField A) 1 2
  obtain ⟨X₀, hX₀, hss, θ, hθ, hθΛ⟩ :=
    WeierstrassCurve.exists_supersingular_rationalEndSubring_range_eq_of_isMaximalOrder (κ := IsLocalRing.ResidueField A) 11 (-1)
      (-(4 * ((2 : ℤ) : ℚ) + 3)) hdef11 (Lam1 2) maximal
  letI : Fintype (ClassSet U) :=
    @Fintype.ofFinite _ (RH.CdData.finite_classSet_of_isOrder (by norm_num) (by norm_num) (Lam1 2) isOrder)
  letI : Fintype ↥(ssPlaces 11 1 (IsLocalRing.ResidueField A)) := (ModularCurve.ssPlaces_finite 11 1 (IsLocalRing.ResidueField A)).fintype
  obtain ⟨Φ, hcurve, hΦ⟩ := CerednikDrinfeld.exists_classSet_equiv_ssPlaces_one_kernelIdealSet_of_rationalEndSubring
    11 X₀ hss (-1) (-(4 * ((2 : ℤ) : ℚ) + 3)) hdef11 (Lam1 2) maximal θ hθ hθΛ
  -- the place of the class of `1` has Hecke diagonal `1` at `2`
  have hd : ssHeckeMatrixC 11 (IsLocalRing.ResidueField A) 1 2 hα hβ (Φ (ClassSet.mk U 1)) (Φ (ClassSet.mk U 1)) = 1 := by
    rw [hΦ 2 Nat.prime_two (by norm_num) hα hβ, diag_one]
  set t := (placeEquiv (K := IsLocalRing.ResidueField A)).symm (Φ (ClassSet.mk U 1)) with ht
  have hΦt : Φ (ClassSet.mk U 1) = placeEquiv t := by rw [ht, Equiv.apply_symm_apply]
  rw [hΦt, hecke_entry A hA hα hβ t t] at hd
  have key : ∀ s : Fin 2, B11 s s = 1 → s = 0 := by decide
  have ht0 : t = 0 := key t hd
  have hj : ((Φ (ClassSet.mk U 1)).1).evalAt (jGeomGen (IsLocalRing.ResidueField A) 1) = 1728 := by
    rw [hΦt, ht0, placeEquiv_j]; rfl
  obtain ⟨-, θW, hθW, hrange⟩ := hcurve 1 W (by rw [hW, hj])
  refine ⟨θW, hθW, ?_⟩
  rw [hrange, conjByFiniteIdele_one (Lam1 2) isOrder.fg isOrder.spanTop]

end RH.ZerosBalance.Deuring
