import Vendor.Whole.Jan01.OpenAILanglands.Uses
import Vendor.Whole.Jan01.OpenAILanglands.GenRamanujan
import Vendor.Whole.Jan01.OpenAILanglands.Functoriality
import Vendor.Whole.Jan01.OpenAILanglands.StrongArtin

/-!
# What OpenAI's generalized Ramanujan, functoriality and strong Artin give, proved here

On the named statements `GeneralizedRamanujanStatement`, `LanglandsFunctorialityStatement`, `StrongArtinStatement`
(OpenAI, release of 31 December 2026, commit `a2bbc6fd79ca`, accepted comparator challenges). Proved here, inside
OpenAI's own definitions, with no other hypothesis:

* **`ramanujan_every_match`**: every Satake parameter of every cusp, at every finite place where it has one, has all its
  roots of norm one. Stronger than `satake_unit` (which gets some parameter, at almost every place): here every
  parameter at every place.
* **`tempered_everywhere`**, **`tempered_at_infinity`**: every local component of every cusp, at every place and in
  particular at every infinite place, is almost `L²` (`AlmostL2`): temperedness, Selberg's `¼` in rank two over `ℚ`.
* **`transfer_unit`**: under functoriality, at every place where the sources are unramified, the Satake roots of the
  sources and of every cusp in the transfer have norm one.
* **`exists_eigvec`**, **`pow_mulVec_eigen`**, **`norm_root_of_finite_order`**: a root of the characteristic polynomial
  of a matrix of finite order is a root of unity in norm.
* **`artin_unit`**: for an Artin representation `ρ` of `Gal(E/F)`, the cusp of strong Artin has at each unramified
  place the Satake parameter `roots (ρ σ)` of a geometric Frobenius `σ`, all of norm one.

**What it teaches.** In OpenAI's statements the Ramanujan bound comes three ways: as a clause (generalized Ramanujan),
from unitarity of the parameter (the Langlands group, functoriality), and from finiteness of the Galois group
(strong Artin, where the Satake roots are roots of unity).

**Not proved here.** The comparison with constantterm/gln's `RH.GLnGalois.Functoriality` and with the tree's waves
needs the bridge named at the end of `Uses.lean`; it is not asserted. Selberg's eigenvalue bound on congruence quotients
of the upper half plane, as a statement about the Laplacian, needs the passage from Maass forms to OpenAI's cusps at the
real place, which is not here.
-/

set_option autoImplicit false

noncomputable section

namespace RH.OpenAILanglands

open OAI.NumberTheory.Langlands OAI.NumberTheory.Langlands.Challenges
open NumberField Filter Matrix

/-! ## 1. Generalized Ramanujan -/

/-- **Every Satake parameter has roots of norm one**, at every finite place where it exists. -/
theorem ramanujan_every_match (H : GeneralizedRamanujanStatement) (F : Type) [Field F] [NumberField F] :
    ∃ (C : Completions F) (A : ∀ n, Atlas C n), ∀ n, n ≠ 0 → ∀ π, (A n).Cusp π →
      ∀ (v : FinPlace F) (β : Multiset ℂ), (A n).SatakeMatch π v β → ∀ z ∈ β, ‖z‖ = 1 := by
  obtain ⟨C, A, hA⟩ := H F
  refine ⟨C, A, fun n hn π hπ v β hβ => ?_⟩
  obtain ⟨-, -, h⟩ := hA n hn
  obtain ⟨-, -, -, hsph⟩ := h π hπ
  obtain ⟨σ, hc, hH⟩ := hβ
  obtain ⟨α, hα, hiff⟩ := hsph v σ hc hH.spherical
  rw [(hiff β).1 hH]
  exact hα

/-- **Tempered at every place**: each cusp has at every place a local component, and every local component is almost
`L²`. -/
theorem tempered_everywhere (H : GeneralizedRamanujanStatement) (F : Type) [Field F] [NumberField F] :
    ∃ (C : Completions F) (A : ∀ n, Atlas C n), ∀ n, n ≠ 0 → ∀ π, (A n).Cusp π →
      ∀ v : Place F, ∃ σ, (A n).Component π v σ ∧ AlmostL2 C v σ := by
  obtain ⟨C, A, hA⟩ := H F
  refine ⟨C, A, fun n hn π hπ v => ?_⟩
  obtain ⟨-, -, h⟩ := hA n hn
  obtain ⟨hex, hL2, -, -⟩ := h π hπ
  obtain ⟨σ, hσ⟩ := hex v
  exact ⟨σ, hσ, hL2 v σ hσ⟩

/-- **Tempered at infinity** (Selberg's `¼` in rank two over `ℚ`, in OpenAI's form). -/
theorem tempered_at_infinity (H : GeneralizedRamanujanStatement) (F : Type) [Field F] [NumberField F] :
    ∃ (C : Completions F) (A : ∀ n, Atlas C n), ∀ n, n ≠ 0 → ∀ π, (A n).Cusp π →
      ∀ v : InfinitePlace F, ∃ σ, (A n).Component π (v : Place F) σ ∧ AlmostL2 C (v : Place F) σ := by
  obtain ⟨C, A, h⟩ := tempered_everywhere H F
  exact ⟨C, A, fun n hn π hπ v => h n hn π hπ v⟩

/-! ## 2. Functoriality -/

/-- **The transfer is Ramanujan at the unramified places**: there the Satake roots of the sources and of every cusp of
the transfer have norm one. -/
theorem transfer_unit (H : LanglandsFunctorialityStatement) (F : Type) [Field F] [NumberField F] :
    ∃ (C : Completions F) (A : ∀ n, Atlas C n),
      ∀ (d : ℕ) (n : Fin d → ℕ) (m : ℕ) (π : ∀ j, Global C (n j))
        (r : (∀ j, GLC (n j)) →ₜ* GLC m),
        (∀ j, n j ≠ 0) → m ≠ 0 → (∀ j, (A (n j)).Cusp (π j)) →
        ∃ (k : ℕ) (b : Fin k → ℕ) (τ : ∀ i, Global C (b i)),
          (∀ i, b i ≠ 0) ∧ ∑ i, b i = m ∧ (∀ i, (A (b i)).Cusp (τ i)) ∧
          ∀ v, (∀ j, Unramified (A (n j)) (π j) v) →
            (∃ S : ∀ j, GLC (n j), ∀ j, (A (n j)).SatakeMatch (π j) v (roots (S j)) ∧
              ∀ z ∈ roots (S j), ‖z‖ = 1) ∧
            ∃ α : Fin k → Multiset ℂ, (∀ i, (A (b i)).SatakeMatch (τ i) v (α i)) ∧
              ∀ i, ∀ z ∈ α i, ‖z‖ = 1 := by
  obtain ⟨C, A, -, -, h⟩ := H F
  refine ⟨C, A, fun d n m π r hn hm hπ => ?_⟩
  obtain ⟨k, b, τ, hb, hsum, hτ, hv⟩ := h d n m π r hn hm hπ
  refine ⟨k, b, τ, hb, hsum, hτ, fun v hu => ?_⟩
  obtain ⟨S, α, hS, ⟨p, hp⟩, hroots, hmatch⟩ := hv v hu
  refine ⟨⟨S, fun j => ⟨(hS j).2, fun z hz => ?_⟩⟩, α, hmatch, fun i z hz => ?_⟩
  · obtain ⟨⟨q, hq⟩, -⟩ := hS j
    rw [← roots_conj q (S j)] at hz
    exact norm_root_of_unitary hq hz
  · have hz' : z ∈ roots (r S) := by
      rw [hroots]
      exact Multiset.mem_sum.2 ⟨i, Finset.mem_univ _, hz⟩
    rw [← roots_conj p (r S)] at hz'
    exact norm_root_of_unitary hp hz'

/-! ## 3. Strong Artin -/

/-- An eigenvector for each root of the characteristic polynomial. -/
theorem exists_eigvec {n : ℕ} {M : Matrix (Fin n) (Fin n) ℂ} {a : ℂ} (ha : a ∈ M.charpoly.roots) :
    ∃ v : Fin n → ℂ, v ≠ 0 ∧ M *ᵥ v = a • v := by
  have hroot : M.charpoly.IsRoot a := Polynomial.isRoot_of_mem_roots ha
  rw [← Matrix.charpoly_toLin', ← Module.End.hasEigenvalue_iff_isRoot_charpoly] at hroot
  obtain ⟨v, hv⟩ := hroot.exists_hasEigenvector
  refine ⟨v, hv.2, ?_⟩
  have := Module.End.mem_eigenspace_iff.1 hv.1
  simpa [Matrix.toLin'_apply] using this

theorem pow_mulVec_eigen {n : ℕ} {M : Matrix (Fin n) (Fin n) ℂ} {a : ℂ} {v : Fin n → ℂ}
    (h : M *ᵥ v = a • v) : ∀ k : ℕ, (M ^ k) *ᵥ v = a ^ k • v
  | 0 => by simp
  | k + 1 => by
    rw [pow_succ', ← Matrix.mulVec_mulVec, pow_mulVec_eigen h k, Matrix.mulVec_smul, h, smul_smul, pow_succ]

/-- **A root of the characteristic polynomial of a matrix of finite order has norm one.** -/
theorem norm_root_of_finite_order {n N : ℕ} (hN : N ≠ 0) {M : Matrix (Fin n) (Fin n) ℂ} (hM : M ^ N = 1)
    {a : ℂ} (ha : a ∈ M.charpoly.roots) : ‖a‖ = 1 := by
  obtain ⟨v, hv0, hv⟩ := exists_eigvec ha
  have h1 := pow_mulVec_eigen hv N
  rw [hM, Matrix.one_mulVec] at h1
  have h2 : (a ^ N - 1) • v = 0 := by rw [sub_smul, one_smul, ← h1, sub_self]
  have h3 : a ^ N = 1 := sub_eq_zero.1 ((smul_eq_zero.1 h2).resolve_right hv0)
  exact Complex.norm_eq_one_of_pow_eq_one h3 hN

/-- **Strong Artin is Ramanujan**: the cusp attached to an irreducible representation `ρ` of `Gal(E/F)` has at each
unramified place the Satake parameter `roots (ρ σ)` of every geometric Frobenius `σ`, with all roots of norm one. -/
theorem artin_unit (H : StrongArtinStatement) (F : Type) [Field F] [NumberField F] :
    ∃ (C : Completions F) (A : ∀ n, Atlas C n), Regular A ∧
      ∀ (E : Type) [Field E] [NumberField E] [Algebra F E] [IsGalois F E],
        ∀ n : ℕ, n ≠ 0 → ∀ ρ : Gal(E/F) →* GLC n, Irreducible ρ →
          ∃ π, (A n).Cusp π ∧
            ∀ v (w : FinPlace E), Above w v → Unramified (A n) π v → ∀ σ, Geometric v w σ →
              (A n).SatakeMatch π v (roots (ρ σ)) ∧ ∀ z ∈ roots (ρ σ), ‖z‖ = 1 := by
  obtain ⟨C, A, hReg, h⟩ := H F
  refine ⟨C, A, hReg, fun E _ _ _ _ n hn ρ hρ => ?_⟩
  obtain ⟨-, -, hE⟩ := h E
  obtain ⟨π, hπ, hv⟩ := hE n hn ρ hρ
  refine ⟨π, hπ, fun v w hw hu σ hσ => ⟨(hv v w hw).2 hu σ hσ, fun z hz => ?_⟩⟩
  haveI : FiniteDimensional F E := Module.Finite.of_restrictScalars_finite ℚ F E
  have hfin : IsOfFinOrder σ := isOfFinOrder_of_finite σ
  have hpow : (ρ σ).val ^ orderOf σ = 1 := by
    rw [← Units.val_pow_eq_pow_val, ← map_pow, pow_orderOf_eq_one, map_one, Units.val_one]
  exact norm_root_of_finite_order (orderOf_pos_iff.2 hfin).ne' hpow hz

end RH.OpenAILanglands

#print axioms RH.OpenAILanglands.ramanujan_every_match
#print axioms RH.OpenAILanglands.tempered_everywhere
#print axioms RH.OpenAILanglands.tempered_at_infinity
#print axioms RH.OpenAILanglands.transfer_unit
#print axioms RH.OpenAILanglands.exists_eigvec
#print axioms RH.OpenAILanglands.pow_mulVec_eigen
#print axioms RH.OpenAILanglands.norm_root_of_finite_order
#print axioms RH.OpenAILanglands.artin_unit
