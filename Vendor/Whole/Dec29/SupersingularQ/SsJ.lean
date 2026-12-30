import Vendor.Whole.Dec29.SupersingularQ.Hasse
import Vendor.FLT.Theorems.Thm_ModularCurve_pow_q_sq_eq_self_of_mem_ssJSet
import Vendor.FLT.Theorems.Thm_ModularCurve_card_eq_of_ssJSet
import Vendor.FLT.Theorems.Thm_ModularCurve_ssJSet_finite

/-!
# The supersingular `j` over `𝔽_q`: where they lie and how many there are

Tom, 2026-12-29: "Prove TowerShape". Plan: `dag/plans/2026-12-29_towershape_supersingular_found.md`, parts (b), (c).

`ssJ F p` is the set of `j ∈ F` whose image in `F̄` lies in the Fermat tree's supersingular set `ssJSet p F̄`. (The
Fermat tree's `ssJSet p F` itself is about `F`-rational torsion and is larger over a finite field.)

* `mem_ssJ_iff_hasse`: `j(W) ∈ ssJ ↔ H_p(W) = 0`, every elliptic `W` over `F` (`hasse_eq_zero_iff_mem_ssJSet`);
* `pow_p_sq_of_mem_ssJ`: `j^{p²} = j` (the Fermat tree's `pow_q_sq_eq_self_of_mem_ssJSet`);
* `mem_ssJ_map_iff`: a field map `F → L` preserves and reflects `ssJ` (through `WeierstrassCurve.ofJ`, `map_j` and the
  Hasse invariant);
* **`card_ssJ_le`**: `#ssJ ≤ d_p = ⌊p/12⌋ + [p ≡ 2 (3)] + [p ≡ 3 (4)]` (the Fermat tree's `card_eq_of_ssJSet`);
* **`card_ssJ_of_even`**: `#ssJ = d_p` when `#F = p^{2m}`: every supersingular `j` of `F̄` is in `F`;
* **`card_ssJ_of_odd`**: `#ssJ(F) = #ssJ(𝔽_p)` when `#F = p^{2m+1}`: a supersingular `j ∈ F` has `j^{p²} = j = j^{p^{2m+1}}`,
  so `j^p = j` and `j ∈ 𝔽_p`.
-/

set_option autoImplicit false
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false

noncomputable section

open Polynomial
open scoped Classical

namespace RH.SupersingularQ

/-- `d_p = ⌊p/12⌋ + [p ≡ 2 (3)] + [p ≡ 3 (4)]`, the Fermat tree's count of supersingular `j`. -/
def ssCount (p : ℕ) : ℕ := p / 12 + (if p % 3 = 2 then 1 else 0) + (if p % 4 = 3 then 1 else 0)

/-- `x^a = x ⇒ x^{aᵐ} = x`. -/
theorem pow_pow_eq_self' {M : Type*} [Monoid M] {x : M} {a : ℕ} (h : x ^ a = x) : ∀ m : ℕ, x ^ (a ^ m) = x
  | 0 => by simp
  | m + 1 => by rw [pow_succ, pow_mul, pow_pow_eq_self' h m, h]

/-- **`z^{#F} = z` puts `z` in `F`**, inside any field `L ⊇ F` (`RH.FFFrobenius.pow_eq_self_iff_mem_range`'s argument):
`X^{#F} − X` has at most `#F` roots in `L`, and the image of `F` gives `#F` of them. -/
theorem mem_range_of_pow_card_eq {F L : Type*} [Field F] [Fintype F] [Field L] [Algebra F L] {z : L}
    (hz : z ^ Fintype.card F = z) : z ∈ Set.range (algebraMap F L) := by
  have hq : 1 < Fintype.card F := Fintype.one_lt_card
  have hne : (X ^ Fintype.card F - X : L[X]) ≠ 0 := FiniteField.X_pow_card_sub_X_ne_zero L hq
  have hmem : ∀ w : L, w ∈ (X ^ Fintype.card F - X : L[X]).roots.toFinset ↔ w ^ Fintype.card F = w := fun w => by
    rw [Multiset.mem_toFinset, mem_roots hne]
    simp [sub_eq_zero]
  have hinj : Function.Injective (algebraMap F L) := (algebraMap F L).injective
  have hsub : Finset.univ.image (algebraMap F L) ⊆ (X ^ Fintype.card F - X : L[X]).roots.toFinset := by
    intro w hw
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.mp hw
    rw [hmem, ← map_pow, FiniteField.pow_card]
  have hle : (X ^ Fintype.card F - X : L[X]).roots.toFinset.card ≤ (Finset.univ.image (algebraMap F L)).card := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ]
    calc _ ≤ Multiset.card (X ^ Fintype.card F - X : L[X]).roots := Multiset.toFinset_card_le _
      _ ≤ (X ^ Fintype.card F - X : L[X]).natDegree := card_roots' _
      _ = Fintype.card F := FiniteField.X_pow_card_sub_X_natDegree_eq L hq
  have heq := Finset.eq_of_subset_of_card_le hsub hle
  have hz' : z ∈ Finset.univ.image (algebraMap F L) := by rw [heq, hmem]; exact hz
  obtain ⟨v, -, hv⟩ := Finset.mem_image.mp hz'
  exact ⟨v, hv⟩

section

variable {F : Type*} [Field F] [Fintype F] (p : ℕ) [hp : Fact p.Prime] [CharP F p]

/-- The supersingular `j` in `F`, read in `F̄`. -/
def ssJ : Finset F :=
  Finset.univ.filter fun j => algebraMap F (AlgebraicClosure F) j ∈ ModularCurve.ssJSet p (AlgebraicClosure F)

theorem mem_ssJ_iff (j : F) :
    j ∈ ssJ (F := F) p ↔ algebraMap F (AlgebraicClosure F) j ∈ ModularCurve.ssJSet p (AlgebraicClosure F) := by
  simp [ssJ]

/-- **`j(W) ∈ ssJ ↔ H_p(W) = 0`.** -/
theorem mem_ssJ_iff_hasse (hp2 : p ≠ 2) (W : WeierstrassCurve F) [W.IsElliptic] :
    W.j ∈ ssJ (F := F) p ↔ W.hasseInvariant p = 0 := by
  rw [mem_ssJ_iff, hasse_eq_zero_iff_mem_ssJSet hp2 W]

/-- **A supersingular `j` has `j^{p²} = j`** (the Fermat tree's `pow_q_sq_eq_self_of_mem_ssJSet`). -/
theorem pow_p_sq_of_mem_ssJ {j : F} (hj : j ∈ ssJ (F := F) p) : j ^ (p ^ 2) = j := by
  rw [mem_ssJ_iff] at hj
  haveI := charP_algebraicClosure F p
  have h := ModularCurve.pow_q_sq_eq_self_of_mem_ssJSet p hj
  rw [← map_pow] at h
  exact (algebraMap F (AlgebraicClosure F)).injective h

/-- **A field map preserves and reflects `ssJ`.** -/
theorem mem_ssJ_map_iff (hp2 : p ≠ 2) {L : Type*} [Field L] [Fintype L] [CharP L p] (e : F →+* L) (j : F) :
    e j ∈ ssJ (F := L) p ↔ j ∈ ssJ (F := F) p := by
  have h1 := mem_ssJ_iff_hasse p hp2 (WeierstrassCurve.ofJ j)
  have h2 := mem_ssJ_iff_hasse p hp2 ((WeierstrassCurve.ofJ j).map e)
  rw [WeierstrassCurve.map_j, WeierstrassCurve.ofJ_j] at h2
  rw [WeierstrassCurve.ofJ_j] at h1
  rw [h2, h1, hasseInvariant_map, map_eq_zero_iff _ e.injective]

/-- **`#ssJ ≤ d_p`** (the Fermat tree's `card_eq_of_ssJSet`). -/
theorem card_ssJ_le (hp5 : 5 ≤ p) : (ssJ (F := F) p).card ≤ ssCount p := by
  haveI := charP_algebraicClosure F p
  have hS := ModularCurve.card_eq_of_ssJSet p hp5 (AlgebraicClosure F)
    (ModularCurve.ssJSet_finite p (AlgebraicClosure F)).toFinset (fun j => Set.Finite.mem_toFinset _)
  rw [← Finset.card_image_of_injective _ (algebraMap F (AlgebraicClosure F)).injective, ssCount, ← hS]
  refine Finset.card_le_card fun x hx => ?_
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hx
  rw [Set.Finite.mem_toFinset]
  exact (mem_ssJ_iff p j).1 hj

/-- **`#ssJ = d_p` over `𝔽_{p^{2m}}`**: every supersingular `j` of `F̄` lies in `F`. -/
theorem card_ssJ_of_even (hp5 : 5 ≤ p) {n : ℕ} (hF : Fintype.card F = p ^ n) (hn : Even n) :
    (ssJ (F := F) p).card = ssCount p := by
  haveI := charP_algebraicClosure F p
  have hS := ModularCurve.card_eq_of_ssJSet p hp5 (AlgebraicClosure F)
    (ModularCurve.ssJSet_finite p (AlgebraicClosure F)).toFinset (fun j => Set.Finite.mem_toFinset _)
  rw [← Finset.card_image_of_injective _ (algebraMap F (AlgebraicClosure F)).injective, ssCount, ← hS]
  congr 1
  ext x
  rw [Finset.mem_image, Set.Finite.mem_toFinset]
  constructor
  · rintro ⟨j, hj, rfl⟩
    exact (mem_ssJ_iff p j).1 hj
  · intro hx
    have h2 := ModularCurve.pow_q_sq_eq_self_of_mem_ssJSet p hx
    obtain ⟨m, rfl⟩ := hn
    have hq : x ^ Fintype.card F = x := by
      rw [hF, show p ^ (m + m) = (p ^ 2) ^ m by rw [← pow_mul]; ring_nf]
      exact pow_pow_eq_self' h2 m
    obtain ⟨j, rfl⟩ := mem_range_of_pow_card_eq hq
    exact ⟨j, (mem_ssJ_iff p j).2 hx, rfl⟩

/-- **Over `𝔽_{p^{2m+1}}` a supersingular `j` lies in `𝔽_p`.** -/
theorem mem_range_of_mem_ssJ_of_odd {n : ℕ} (hF : Fintype.card F = p ^ n) (hn : Odd n) {j : F}
    (hj : j ∈ ssJ (F := F) p) : j ∈ Set.range (ZMod.castHom (dvd_refl p) F) := by
  have h2 := pow_p_sq_of_mem_ssJ p hj
  obtain ⟨m, rfl⟩ := hn
  have hq : j ^ Fintype.card F = j := FiniteField.pow_card j
  rw [hF, pow_succ p (2 * m), pow_mul p 2 m, pow_mul j ((p ^ 2) ^ m) p, pow_pow_eq_self' h2 m] at hq
  letI : Algebra (ZMod p) F := ZMod.algebra F p
  have hcard : Fintype.card (ZMod p) = p := ZMod.card p
  have hz : j ^ Fintype.card (ZMod p) = j := by rw [hcard]; exact hq
  obtain ⟨v, hv⟩ := mem_range_of_pow_card_eq hz
  refine ⟨v, ?_⟩
  rw [← hv]
  exact congrFun (congrArg DFunLike.coe (Subsingleton.elim (ZMod.castHom (dvd_refl p) F) (algebraMap (ZMod p) F))) v

/-- **`#ssJ(𝔽_{p^{2m+1}}) = #ssJ(𝔽_p)`.** -/
theorem card_ssJ_of_odd (hp2 : p ≠ 2) {n : ℕ} (hF : Fintype.card F = p ^ n) (hn : Odd n) :
    (ssJ (F := F) p).card = (ssJ (F := ZMod p) p).card := by
  have he : Function.Injective (ZMod.castHom (dvd_refl p) F) := (ZMod.castHom (dvd_refl p) F).injective
  rw [← Finset.card_image_of_injective (ssJ (F := ZMod p) p) he]
  congr 1
  ext x
  rw [Finset.mem_image]
  constructor
  · intro hx
    obtain ⟨j, rfl⟩ := mem_range_of_mem_ssJ_of_odd p hF hn hx
    exact ⟨j, (mem_ssJ_map_iff p hp2 _ j).1 hx, rfl⟩
  · rintro ⟨j, hj, rfl⟩
    exact (mem_ssJ_map_iff p hp2 _ j).2 hj

end

end RH.SupersingularQ
