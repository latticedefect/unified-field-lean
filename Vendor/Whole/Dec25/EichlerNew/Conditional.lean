import Vendor.Whole.Dec25.EichlerNew.Operators
import Vendor.Whole.Dec25.EichlerNew.Dimensions
import Vendor.Whole.Dec25.EichlerNew.NotOld

/-!
# The open half of Eichler's link, N6: what is left, as named hypotheses, and everything that follows from them

Two statements are left for the full Jacquet–Langlands picture at the Hurwitz order; both are named `Prop`s here, and
every theorem that uses one says so in its hypotheses.

* `MultOne n` (**multiplicity one on the quaternion side**): two unit-invariant joint eigenvectors with the same
  eigenvalue at every prime are the same vector of the eigenbasis. **`multOne_iff`**: it is equivalent to
  `numSystems n = invDim n` (no repeated system). **Unconditional** when `invDim n ≤ 1` (`multOne_of_invDim_le_one`:
  `n = 6, 8, 14, …`).
* `EichlerBasisAt2 n` (**Eichler's basis problem at level 2, new part**): every normalized eigenform of weight `n + 2` on
  `Γ₀(2)` with `a(2)² = 2ⁿ` has the eigenvalue system of some unit-invariant joint eigenvector.

What follows:
* **`eichler_link_basis`** (conditional on `MultOne n`): the `invDim n` forms of the link are linearly independent,
  their span has dimension `invDim n`, `invDim n ≤ dim S_{n+2}(Γ₀(2)) ≤ invDim n + 2 dim S_{n+2}(SL₂(ℤ)) + 1`, and
  **`heckeTr n p = 24 · tr(T_p | span g)`** at every odd prime, **`heckeTr n 2 = 24 · tr(U₂ | span g)`**: the Hurwitz sum
  over the quaternions of norm `p` is 24 times the trace of the Hecke operator on the span of the link's forms.
* **`newforms_eq_link`** (conditional on `EichlerBasisAt2 n`): every normalized eigenform with `a(2)² = 2ⁿ` is one of
  the `g_i` (unconditionally, every `g_i` is one: `eichler_link_atkinLehner`).
* **`eichler_jacquet_langlands_two`** (conditional on both): the set `F` of normalized eigenforms of weight `n + 2` on
  `Γ₀(2)` with `a(2)² = 2ⁿ` is finite with exactly `invDim n` elements, linearly independent, and
  `heckeTr n m = 24 ∑_{f ∈ F} a_f(m)` for every `m`. With `DimGammaZeroTwo (n+2)` as well:
  `dim S_{n+2}(Γ₀(2)) = #F + 2 dim S_{n+2}(SL₂(ℤ))`.

**Used by name.** `Operators.lean`: `eichler_link_ops`, `trace_restrict_span`, `mapsTo_span`, `U₂`; `Independent.lean`:
`coeffLin`, `eq_of_coeff`, `seqOp`, `seqOp_eigen`, `sys`, `systems`, `numSystems`, `eigenval_eq_of_primes`,
`linearIndependent_of_joint`, `numSystems_le_finrank`; `Dimensions.lean`: `finrank_le_new_add_old_add_one`,
`new_dim_of_dim`, `DimGammaZeroTwo`; Part C: `card_invariant`; the Fermat tree: `CuspForm.finiteDimensional_Gamma0`;
Mathlib: `finrank_span_eq_card`, `Finset.card_image_iff`.
-/

set_option autoImplicit false

noncomputable section

attribute [-instance] Classical.decEq
attribute [local instance 10000] instDecidableEqFin

open scoped Classical

namespace RH.EichlerNew

open RH.EichlerHurwitz RH.EichlerLink Finset CongruenceSubgroup UpperHalfPlane ModularFormClass
open scoped MatrixGroups

/-! ## Multiplicity one -/

/-- **Multiplicity one on the quaternion side**: two unit-invariant joint eigenvectors with the same eigenvalue at
every prime are equal. A named hypothesis. -/
def MultOne (n : ℕ) : Prop :=
  ∀ a b : Idx n, eigenval n a 1 = 1 → eigenval n b 1 = 1 → (∀ p, p.Prime → eigenval n a p = eigenval n b p) → a = b

/-- **`MultOne n ↔ numSystems n = invDim n`.** -/
theorem multOne_iff (n : ℕ) (hn : 1 ≤ n) : MultOne n ↔ numSystems n = invDim n := by
  rw [numSystems, systems, ← card_invariant n, Finset.card_image_iff]
  constructor
  · intro h a ha b hb hab
    have ha' : eigenval n a 1 = 1 := by simpa using ha
    have hb' : eigenval n b 1 = 1 := by simpa using hb
    exact h a b ha' hb' (fun p _ => congrFun hab p)
  · intro h a b ha hb hp
    apply h (by simpa using ha) (by simpa using hb)
    funext m
    exact eigenval_eq_of_primes n hn a b ha hb hp m

/-- **Unconditional when at most one vector is fixed** (`invDim n ≤ 1`: `n = 6, 8, 14, …`). -/
theorem multOne_of_invDim_le_one (n : ℕ) (h : invDim n ≤ 1) : MultOne n := by
  intro a b ha hb _
  rw [← card_invariant n] at h
  exact Finset.card_le_one.mp h a (by simpa using ha) b (by simpa using hb)

/-! ## The basis of the link's forms -/

/-- The forms of the link are linearly independent under multiplicity one (their coefficient sequences are joint
eigen-sequences of the `seqOp n p` with pairwise different eigenvalue systems). -/
theorem link_linearIndependent (n : ℕ) (hM : MultOne n) (e : Fin (invDim n) → Idx n)
    (g : Fin (invDim n) → CuspForm (Gamma0 2) ((n : ℤ) + 2)) (he : Function.Injective e)
    (he1 : ∀ i, eigenval n (e i) 1 = 1) (hc : ∀ i m, (qExpansion 1 (g i)).coeff m = eigenval n (e i) m) :
    LinearIndependent ℂ g := by
  have hcl : ∀ i, coeffLin ((n : ℤ) + 2) (g i) = sys n (e i) := fun i => funext (hc i)
  apply LinearIndependent.of_comp (coeffLin ((n : ℤ) + 2))
  refine linearIndependent_of_joint (κ := {p : ℕ // p.Prime}) (fun p => seqOp n p.1) _
    (fun i p => eigenval n (e i) p.1) ?_ ?_ ?_
  · intro i h0
    have := congrFun h0 1
    simp only [Function.comp_apply, hcl, sys, Pi.zero_apply, he1 i] at this
    exact one_ne_zero this
  · intro i p
    simp only [Function.comp_apply, hcl]
    exact seqOp_eigen n (e i) p.2
  · intro i j hij
    exact he (hM (e i) (e j) (he1 i) (he1 j) (fun p hp => congrFun hij ⟨p, hp⟩))

/-- **Conditional on `MultOne n`**: the forms of the link are linearly independent; their span has dimension
`invDim n`; `invDim n ≤ dim S_{n+2}(Γ₀(2)) ≤ invDim n + 2 dim S_{n+2}(SL₂(ℤ)) + 1` (even `n ≥ 2`); and the Hurwitz sums at
the primes are 24 times the traces of `T_p` (odd `p`) and `U₂` on the span. -/
theorem eichler_link_basis (n : ℕ) (hn : 1 ≤ n) (hM : MultOne n) :
    ∃ g : Fin (invDim n) → CuspForm (Gamma0 2) ((n : ℤ) + 2),
      (∀ i, IsNormalizedEigenformWt ((n : ℤ) + 2) 2 (g i)) ∧
      (∀ m : ℕ, (heckeTr n m : ℂ) = 24 * ∑ i, (qExpansion 1 (g i)).coeff m) ∧
      (∀ i, (qExpansion 1 (g i)).coeff 2 ^ 2 = 2 ^ n) ∧
      LinearIndependent ℂ g ∧
      Module.finrank ℂ (Submodule.span ℂ (Set.range g)) = invDim n ∧
      invDim n ≤ Module.finrank ℂ (CuspForm (Gamma0 2) ((n : ℤ) + 2)) ∧
      (∀ (p : ℕ) (hp : p.Prime) (hpN : ¬ p ∣ 2),
        ∃ hmaps : ∀ w ∈ Submodule.span ℂ (Set.range g),
            CuspForm.heckeTLin ((n : ℤ) + 2) hp hpN w ∈ Submodule.span ℂ (Set.range g),
          (heckeTr n p : ℂ) = 24 * LinearMap.trace ℂ _ ((CuspForm.heckeTLin ((n : ℤ) + 2) hp hpN).restrict hmaps)) ∧
      ∃ hmaps : ∀ w ∈ Submodule.span ℂ (Set.range g), U₂ n w ∈ Submodule.span ℂ (Set.range g),
        (heckeTr n 2 : ℂ) = 24 * LinearMap.trace ℂ _ ((U₂ n).restrict hmaps) := by
  obtain ⟨e, g, he, he1, -, hc, h1, h3, hT, hU, -, -⟩ := eichler_link_ops n hn
  have hli := link_linearIndependent n hM e g he he1 hc
  haveI := CuspForm.finiteDimensional_Gamma0 2 ((n : ℤ) + 2)
  refine ⟨g, h1, h3, fun i => by rw [hc i 2]; exact eigenval_two_sq_of_inv n (e i) (he1 i), hli, ?_, ?_,
    fun p hp hpN => ⟨mapsTo_span _ g _ (fun i => hT i p hp hpN), ?_⟩, ⟨mapsTo_span _ g _ hU, ?_⟩⟩
  · rw [finrank_span_eq_card hli, Fintype.card_fin]
  · have := hli.fintype_card_le_finrank
    rwa [Fintype.card_fin] at this
  · rw [trace_restrict_span _ g hli _ (fun i => hT i p hp hpN)]
    exact h3 p
  · rw [trace_restrict_span _ g hli _ hU]
    exact h3 2

/-- **Conditional on `MultOne n`, the two-sided bound**: for even `n ≥ 2`,
`invDim n ≤ dim S_{n+2}(Γ₀(2)) ≤ invDim n + 2 dim S_{n+2}(SL₂(ℤ)) + 1`. -/
theorem finrank_bounds_of_multOne (n : ℕ) (he : Even n) (h2 : 2 ≤ n) (hM : MultOne n) :
    invDim n ≤ Module.finrank ℂ (CuspForm (Gamma0 2) ((n : ℤ) + 2)) ∧
      Module.finrank ℂ (CuspForm (Gamma0 2) ((n : ℤ) + 2)) ≤
        invDim n + 2 * Module.finrank ℂ (CuspForm 𝒮ℒ ((n + 2 : ℕ) : ℤ)) + 1 := by
  obtain ⟨-, -, -, -, -, -, hle, -⟩ := eichler_link_basis n (by omega) hM
  exact ⟨hle, finrank_le_new_add_old_add_one n he h2⟩

/-! ## Eichler's basis problem at level 2 -/

/-- **Eichler's basis problem at level 2, new part**: every normalized eigenform of weight `n + 2` on `Γ₀(2)` with
`a(2)² = 2ⁿ` has the eigenvalue system of a unit-invariant joint eigenvector. A named hypothesis. -/
def EichlerBasisAt2 (n : ℕ) : Prop :=
  ∀ f : CuspForm (Gamma0 2) ((n : ℤ) + 2), IsNormalizedEigenformWt ((n : ℤ) + 2) 2 f →
    (qExpansion 1 f).coeff 2 ^ 2 = 2 ^ n →
      ∃ a : Idx n, eigenval n a 1 = 1 ∧ ∀ m, (qExpansion 1 f).coeff m = eigenval n a m

/-- **Conditional on `EichlerBasisAt2 n`**: the normalized eigenforms with `a(2)² = 2ⁿ` are exactly the forms of the
link. -/
theorem newforms_eq_link (n : ℕ) (hn : 1 ≤ n) (hB : EichlerBasisAt2 n) :
    ∃ g : Fin (invDim n) → CuspForm (Gamma0 2) ((n : ℤ) + 2),
      (∀ m : ℕ, (heckeTr n m : ℂ) = 24 * ∑ i, (qExpansion 1 (g i)).coeff m) ∧
      ∀ f : CuspForm (Gamma0 2) ((n : ℤ) + 2),
        (IsNormalizedEigenformWt ((n : ℤ) + 2) 2 f ∧ (qExpansion 1 f).coeff 2 ^ 2 = 2 ^ n) ↔ ∃ i, f = g i := by
  obtain ⟨e, g, -, he1, hes, hc, h1, h3, -⟩ := eichler_link_ops n hn
  refine ⟨g, h3, fun f => ⟨fun ⟨hf, h2⟩ => ?_, ?_⟩⟩
  · obtain ⟨a, ha, hfa⟩ := hB f hf h2
    obtain ⟨i, rfl⟩ := hes a ha
    exact ⟨i, eq_of_coeff fun m => by rw [hfa, hc]⟩
  · rintro ⟨i, rfl⟩
    exact ⟨h1 i, by rw [hc i 2]; exact eigenval_two_sq_of_inv n (e i) (he1 i)⟩

/-- **Jacquet–Langlands at the Hurwitz order, conditional on `MultOne n` and `EichlerBasisAt2 n`.** The normalized
eigenforms of weight `n + 2` on `Γ₀(2)` with `a(2)² = 2ⁿ` form a finite set `F`, the image of an injective, linearly
independent family `g` of `invDim n` forms, so `#F = invDim n`; the Hurwitz sums are `heckeTr n m = 24 ∑_{f ∈ F} a_f(m)`
for every `m`; and with `DimGammaZeroTwo (n + 2)` in addition (even `n ≥ 2`),
`dim S_{n+2}(Γ₀(2)) = #F + 2 dim S_{n+2}(SL₂(ℤ))`. -/
theorem eichler_jacquet_langlands_two (n : ℕ) (hn : 1 ≤ n) (hM : MultOne n) (hB : EichlerBasisAt2 n) :
    ∃ (F : Finset (CuspForm (Gamma0 2) ((n : ℤ) + 2))) (g : Fin (invDim n) → CuspForm (Gamma0 2) ((n : ℤ) + 2)),
      (∀ f, f ∈ F ↔ IsNormalizedEigenformWt ((n : ℤ) + 2) 2 f ∧ (qExpansion 1 f).coeff 2 ^ 2 = 2 ^ n) ∧
      F = univ.image g ∧ LinearIndependent ℂ g ∧ F.card = invDim n ∧
      (∀ m : ℕ, (heckeTr n m : ℂ) = 24 * ∑ f ∈ F, (qExpansion 1 f).coeff m) ∧
      (Even n → 2 ≤ n → DimGammaZeroTwo (n + 2) →
        Module.finrank ℂ (CuspForm (Gamma0 2) ((n : ℤ) + 2)) =
          F.card + 2 * Module.finrank ℂ (CuspForm 𝒮ℒ ((n + 2 : ℕ) : ℤ))) := by
  obtain ⟨e, g, he, he1, hes, hc, h1, h3, -⟩ := eichler_link_ops n hn
  have hli := link_linearIndependent n hM e g he he1 hc
  have hcard : (univ.image g).card = invDim n := by
    rw [Finset.card_image_of_injective _ hli.injective, Finset.card_univ, Fintype.card_fin]
  refine ⟨univ.image g, g, fun f => ?_, rfl, hli, hcard, fun m => ?_, fun he2 h2 hD => ?_⟩
  · rw [Finset.mem_image]
    constructor
    · rintro ⟨i, -, rfl⟩
      exact ⟨h1 i, by rw [hc i 2]; exact eigenval_two_sq_of_inv n (e i) (he1 i)⟩
    · rintro ⟨hf, h2⟩
      obtain ⟨a, ha, hfa⟩ := hB f hf h2
      obtain ⟨i, rfl⟩ := hes a ha
      exact ⟨i, Finset.mem_univ _, eq_of_coeff fun m => by rw [hfa, hc]⟩
  · rw [Finset.sum_image (fun i _ j _ h => hli.injective h)]
    exact h3 m
  · rw [hcard]
    exact new_dim_of_dim n he2 h2 hD

end RH.EichlerNew

#print axioms RH.EichlerNew.multOne_iff
#print axioms RH.EichlerNew.multOne_of_invDim_le_one
#print axioms RH.EichlerNew.link_linearIndependent
#print axioms RH.EichlerNew.eichler_link_basis
#print axioms RH.EichlerNew.finrank_bounds_of_multOne
#print axioms RH.EichlerNew.newforms_eq_link
#print axioms RH.EichlerNew.eichler_jacquet_langlands_two
