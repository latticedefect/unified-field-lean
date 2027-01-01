import Vendor.Whole.Jan01.OpenAILanglands.GrandRH
import Vendor.Whole.Jan01.OpenAILanglands.LanglandsGroup

/-!
# What OpenAI's two statements give, proved here

On the named statements `GrandRiemannHypothesisStatement` and `GlobalLanglandsGroupStatement` (OpenAI, release of
31 December 2026, commit `a2bbc6fd79ca`, accepted comparator challenges). Everything below is proved from them here,
inside OpenAI's own definitions (`Defs.lean`), with no other hypothesis.

* **`norm_root_of_unitary`**: a root of the characteristic polynomial of a unitary matrix has norm one.
* **`roots_conj`**: OpenAI's `roots` is unchanged by conjugation in `GL_n(ℂ)`.
* **`satake_unit`** (Ramanujan, from the Langlands group): over every number field, in every rank `n ≥ 1`, every cusp
  has at almost every finite place a Satake parameter all of whose roots have norm one. The reason: the correspondence
  matches the cusp with a representation `ρ` of `ℝ × K` conjugate to a unitary one, and the Satake roots at `v` are
  the eigenvalues of `ρ(φ v)`.
* **`self_pair`** (from the grand Riemann hypothesis): every cusp `π` has Satake parameters `α` outside a finite set
  `S` with both `IncompleteRH S α` and `IncompleteRH S (α ⊗ α)`, where `α ⊗ α` is the multiset of products
  `(α v).bind fun a => (α v).map (a * ·)`. So the self-pair `π × π` is covered, with the pole allowed simple on
  `Re s = 1`.
* **`pair`**: the same for any two cusps `π`, `τ` of any ranks, with `α ⊗ β`.
* **`zeros_on_line`**: what `IncompleteRH` says about zeros, unpacked: an `L` equal to the Euler product on `Re s > 1`
  whose orders of zero in `Re s > 0` are only on `Re s = ½`.

**What it teaches.** In OpenAI's statement Ramanujan at almost every place is not a separate input: it is unitarity of
the Langlands parameter, read off its eigenvalues. And the Rankin–Selberg clause covers the pair of a cusp with itself,
the one case the tree's `RH.WavePowers.wave_products` excludes because `ψ ⊗ ψ` contains the trivial representation.

**Not proved here.** Any join to the tree's waves or to constantterm/gln's `CuspidalRep`; see the last section, which
names what such a bridge would have to say and does not assert it.
-/

set_option autoImplicit false

noncomputable section

namespace RH.OpenAILanglands

open OAI.NumberTheory.Langlands OAI.NumberTheory.Langlands.Challenges
open NumberField Filter Matrix
open scoped ComplexOrder

/-! ## 1. Unitary matrices -/

/-- **A root of the characteristic polynomial of a unitary matrix has norm one.** -/
theorem norm_root_of_unitary {n : ℕ} {U : Matrix (Fin n) (Fin n) ℂ}
    (hU : U ∈ unitary (Matrix (Fin n) (Fin n) ℂ)) {a : ℂ} (ha : a ∈ U.charpoly.roots) : ‖a‖ = 1 := by
  have hroot : U.charpoly.IsRoot a := Polynomial.isRoot_of_mem_roots ha
  rw [← Matrix.charpoly_toLin', ← Module.End.hasEigenvalue_iff_isRoot_charpoly] at hroot
  obtain ⟨v, hv⟩ := hroot.exists_hasEigenvector
  have hUv : U *ᵥ v = a • v := by
    have := Module.End.mem_eigenspace_iff.1 hv.1
    simpa [Matrix.toLin'_apply] using this
  have hv0 : v ≠ 0 := hv.2
  have hs : star U * U = 1 := hU.1
  have key : star (U *ᵥ v) ⬝ᵥ (U *ᵥ v) = star v ⬝ᵥ v := by
    rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, ← Matrix.star_eq_conjTranspose,
      hs, Matrix.one_mulVec]
  have hsm : star (a • v) ⬝ᵥ (a • v) = (star a * a) * (star v ⬝ᵥ v) := by
    rw [star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    ring
  rw [hUv, hsm] at key
  have hne : star v ⬝ᵥ v ≠ 0 := fun h => hv0 (dotProduct_star_self_eq_zero.1 h)
  have h1 : star a * a = 1 := mul_right_cancel₀ hne (key.trans (one_mul _).symm)
  have h2 : ((‖a‖ ^ 2 : ℝ) : ℂ) = 1 := by
    rw [← h1, Complex.star_def, Complex.conj_mul']
    push_cast; ring
  have h3 : ‖a‖ ^ 2 = 1 := by exact_mod_cast h2
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg a) (by norm_num)).1 h3

/-- **OpenAI's `roots` is a class function.** -/
theorem roots_conj {n : ℕ} (p g : GLC n) : roots (p * g * p⁻¹) = roots g := by
  unfold roots
  rw [Units.val_mul, Units.val_mul, Matrix.coe_units_inv, Matrix.charpoly_units_conj]

/-! ## 2. Ramanujan from the Langlands group -/

/-- **Ramanujan at almost every place, from `globalLanglandsGroup`**: every cusp of every rank over every number field
has, at almost every finite place, Satake roots of norm one. -/
theorem satake_unit (H : GlobalLanglandsGroupStatement) (F : Type) [Field F] [NumberField F] :
    ∃ (C : Completions F) (A : ∀ n, Atlas C n), Regular A ∧
      ∀ n, n ≠ 0 → ∀ π, (A n).Cusp π →
        ∀ᶠ v in cofinite, ∃ α, (A n).SatakeMatch π v α ∧ ∀ a ∈ α, ‖a‖ = 1 := by
  obtain ⟨C, A, hReg, K, _, _, _, _, _, φ, I, L, _, _, _, gal, _, hCorr⟩ := H F
  refine ⟨C, A, hReg, fun n hn π hπ => ?_⟩
  obtain ⟨ρ, hM⟩ := (hCorr n hn).toMatrix π hπ
  obtain ⟨_, ⟨_, p, hp⟩, hev⟩ := (show _ ∧ _ ∧ _ from hM)
  filter_upwards [hev] with v hv
  refine ⟨_, hv, fun a ha => ?_⟩
  rw [← roots_conj p (ρ (φ v))] at ha
  exact norm_root_of_unitary (hp (φ v)) ha

/-! ## 3. Rankin–Selberg from the grand Riemann hypothesis -/

/-- **A cusp paired with itself**: `IncompleteRH` for `α` and for `α ⊗ α`. -/
theorem self_pair (H : GrandRiemannHypothesisStatement) (F : Type) [Field F] [NumberField F] :
    ∃ (C : Completions F) (A : ∀ n, Atlas C n),
      (∀ n, n ≠ 0 → (A n).Sound ∧ ∃ π, (A n).Cusp π) ∧
      ∀ n, n ≠ 0 → ∀ π, (A n).Cusp π → ∃ S α, (A n).SatakeAway π S α ∧ IncompleteRH S α ∧
        IncompleteRH S (fun v => (α v).bind fun a => (α v).map fun b => a * b) := by
  obtain ⟨C, A, h1, h2, h3, h4⟩ := H F
  refine ⟨C, A, h1, fun n hn π hπ => ?_⟩
  obtain ⟨S, α, β, hα, -⟩ := h2 n n hn hn π π hπ hπ
  exact ⟨S, α, hα, h3 n hn π S α hπ hα, h4 n n hn hn π π S α α hπ hπ hα hα⟩

/-- **Any two cusps**: `IncompleteRH` for `α ⊗ β`. -/
theorem pair (H : GrandRiemannHypothesisStatement) (F : Type) [Field F] [NumberField F] :
    ∃ (C : Completions F) (A : ∀ n, Atlas C n),
      ∀ n m, n ≠ 0 → m ≠ 0 → ∀ π τ, (A n).Cusp π → (A m).Cusp τ →
        ∃ S α β, (A n).SatakeAway π S α ∧ (A m).SatakeAway τ S β ∧
          IncompleteRH S (fun v => (α v).bind fun a => (β v).map fun b => a * b) := by
  obtain ⟨C, A, -, h2, -, h4⟩ := H F
  refine ⟨C, A, fun n m hn hm π τ hπ hτ => ?_⟩
  obtain ⟨S, α, β, hα, hβ⟩ := h2 n m hn hm π τ hπ hτ
  exact ⟨S, α, β, hα, hβ, h4 n m hn hm π τ S α β hπ hτ hα hβ⟩

/-- **What `IncompleteRH` says of zeros**: a function equal to the Euler product on `Re s > 1`, with an integer order
at every point, whose zeros in `Re s > 0` are on `Re s = ½`. -/
theorem zeros_on_line {F : Type} [Field F] [NumberField F] {S : Finset (FinPlace F)} {α : FinPlace F → Multiset ℂ}
    (h : IncompleteRH S α) :
    ∃ (L : ℂ → ℂ) (k : ℂ → ℤ),
      (∀ s : ℂ, 1 < s.re → HasProd (fun v : {v // v ∉ S} =>
          (((α v.val).map fun a => 1 - a * ((v.val.q : ℕ) : ℂ) ^ (-s)).prod)⁻¹) (L s)) ∧
      ∀ s : ℂ, 0 < s.re → 0 < k s → s.re = 1 / 2 := by
  obtain ⟨L, k, h1, -, h3, -⟩ := h
  exact ⟨L, k, fun s hs => (h1 s hs).2.2, h3⟩

/-! ## 4. A bridge to the tree's waves: named, not proved

The joins to the tree (`RH.WavePowers.productPhases`, `RH.WavePowers.wave_products`, the billiard's waves through
constantterm/gln's `CuspidalRep`) need a bridge that is **not** stated as a theorem here and is **not proved**:

  structure CuspBridge (F) … where
    toCusp : gln's `CuspidalRep F` of rank `n` → an OpenAI cusp `π` with `(A n).Cusp π`
    roots  : at almost every place `v`, `(A n).SatakeMatch π v (gln's π.roots v)`, with OpenAI's unitary
             normalisation of the Hecke eigenvalues (`q_v^{r(n−r)/2} e_r`) matched to gln's

With such a bridge, `self_pair` and `pair` would give `IncompleteRH` for `productPhases m n lam₁ lam₂` (whose roots are
`(α v).bind fun a => (β v).map (a * ·)` word for word) and for the same wave twice. The bridge identifies two
formalisations of cuspidal representations and their Satake parameters; it is left open.
-/

end RH.OpenAILanglands

#print axioms RH.OpenAILanglands.norm_root_of_unitary
#print axioms RH.OpenAILanglands.roots_conj
#print axioms RH.OpenAILanglands.satake_unit
#print axioms RH.OpenAILanglands.self_pair
#print axioms RH.OpenAILanglands.pair
#print axioms RH.OpenAILanglands.zeros_on_line
