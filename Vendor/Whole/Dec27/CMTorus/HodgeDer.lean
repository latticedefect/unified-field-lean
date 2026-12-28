import Vendor.Whole.Dec27.CMTorus.HodgeRing

/-!
# The `sl₂` of `Eⁿ`: derivations of `Λ = ⋀(ℂ² ⊗ ℂⁿ)`

An endomorphism `A` of `M = ℂ^{2n}` extends to a derivation of the exterior algebra `Λ`,
`der A = Σₖ ι(A bₖ) · (bₖ* ⌋ ·)`, built from Mathlib's contraction `CliffordAlgebra.contractLeft`
(`der_ι_mul`, `der_mul`). The bracket of two such derivations is the derivation of the bracket (`der_comm`).

The `sl₂` acting on the factor `ℂ²` of `ℂ² ⊗ ℂⁿ`, with basis `αᵢ, βᵢ` of `H¹(Eⁿ)`:
* `E : αᵢ ↦ βᵢ, βᵢ ↦ 0`, `F : αᵢ ↦ 0, βᵢ ↦ αᵢ`, `H : αᵢ ↦ αᵢ, βᵢ ↦ −βᵢ`,
* `[F, E] = H`, `[H, E] = −2E`, `[H, F] = 2F` (`Fo_Eo`, `Ho_Eo`, `Ho_Fo`).

The complex structure of `E_τ` is `J = (Re τ · H + E − |τ|² F)/Im τ`: the operator `K = Re τ · H + E − |τ|² F` sends `dz`
to `i Im τ dz` and `dz̄` to `−i Im τ dz̄` (`K_e`, `K_eb`), so its derivation kills `H^{p,p}` (`der_K_Hpq`). `E, F, H` send
rational classes to rational classes (`Eo_ratH`, `Fo_ratH`, `Ho_ratH`).
-/

set_option autoImplicit false

noncomputable section

namespace RH.CMTorus.HodgeRing

attribute [-instance] Classical.decEq Classical.propDecidable

open ExteriorAlgebra

variable {n : ℕ}

/-- **The derivation of `Λ` extending an endomorphism `A` of `M`.** -/
def der (A : M n →ₗ[ℂ] M n) : Λ n →ₗ[ℂ] Λ n :=
  ∑ k, LinearMap.mulLeft ℂ (ι ℂ (A (bas n k))) ∘ₗ CliffordAlgebra.contractLeft ((bas n).coord k)

theorem der_apply (A : M n →ₗ[ℂ] M n) (x : Λ n) :
    der A x = ∑ k, ι ℂ (A (bas n k)) * CliffordAlgebra.contractLeft ((bas n).coord k) x := by
  simp [der]

theorem der_ι_mul (A : M n →ₗ[ℂ] M n) (m : M n) (x : Λ n) :
    der A (ι ℂ m * x) = ι ℂ (A m) * x + ι ℂ m * der A x := by
  rw [der_apply, der_apply]
  simp only [CliffordAlgebra.contractLeft_ι_mul, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
  rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  · have hm : m = ∑ k, (bas n).coord k m • bas n k := by
      simp only [Module.Basis.coord_apply]
      exact ((bas n).sum_repr m).symm
    conv_rhs => rw [hm]
    rw [map_sum, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul, map_smul, smul_mul_assoc, mul_smul_comm]
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [← mul_assoc, ← mul_assoc]
    erw [ι_swap n (A (bas n k)) m]
    simp only [neg_mul, neg_neg]

theorem der_one (A : M n →ₗ[ℂ] M n) : der A 1 = 0 := by
  rw [der_apply]
  simp [CliffordAlgebra.contractLeft_one]

theorem der_algebraMap (A : M n →ₗ[ℂ] M n) (r : ℂ) : der A (algebraMap ℂ (Λ n) r) = 0 := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul, der_one, smul_zero]

theorem der_ι (A : M n →ₗ[ℂ] M n) (m : M n) : der A (ι ℂ m) = ι ℂ (A m) := by
  have := der_ι_mul A m 1
  rw [mul_one, mul_one, der_one, mul_zero, add_zero] at this
  exact this

/-- **`der A` is a derivation.** -/
theorem der_mul (A : M n →ₗ[ℂ] M n) (x y : Λ n) : der A (x * y) = der A x * y + x * der A y := by
  induction x using ExteriorAlgebra.induction generalizing y with
  | algebraMap r =>
    rw [der_algebraMap, zero_mul, zero_add, ← Algebra.smul_def, ← Algebra.smul_def, map_smul]
  | ι m => rw [der_ι_mul, der_ι]
  | mul a b ha hb =>
    rw [mul_assoc, ha, hb, ha b]
    noncomm_ring
  | add a b ha hb => rw [add_mul, map_add, ha, hb, map_add]; noncomm_ring

theorem der_add (A B : M n →ₗ[ℂ] M n) : der (A + B) = der A + der B := by
  refine LinearMap.ext fun x => ?_
  simp only [der_apply, LinearMap.add_apply, map_add, add_mul, Finset.sum_add_distrib]

theorem der_smul (c : ℂ) (A : M n →ₗ[ℂ] M n) : der (c • A) = c • der A := by
  refine LinearMap.ext fun x => ?_
  simp only [der_apply, LinearMap.smul_apply, map_smul, smul_mul_assoc, Finset.smul_sum]

theorem der_sub (A B : M n →ₗ[ℂ] M n) : der (A - B) = der A - der B := by
  refine LinearMap.ext fun x => ?_
  simp only [der_apply, LinearMap.sub_apply, map_sub, sub_mul, Finset.sum_sub_distrib]

/-- **Two derivations that agree on `M` agree.** -/
theorem der_ext (D : Λ n →ₗ[ℂ] Λ n) (hD : ∀ x y, D (x * y) = D x * y + x * D y) (A : M n →ₗ[ℂ] M n)
    (h : ∀ m, D (ι ℂ m) = ι ℂ (A m)) : D = der A := by
  have h1 : D 1 = 0 := by
    have := hD 1 1
    simp only [mul_one, one_mul] at this
    simpa using this
  refine LinearMap.ext fun x => ?_
  induction x using ExteriorAlgebra.induction with
  | algebraMap r =>
    rw [der_algebraMap, Algebra.algebraMap_eq_smul_one, map_smul, h1, smul_zero]
  | ι m => rw [h m, der_ι]
  | mul a b ha hb => rw [hD, der_mul, ha, hb]
  | add a b ha hb => rw [map_add, map_add, ha, hb]

/-- **The bracket of derivations is the derivation of the bracket.** -/
theorem der_comm (A B : M n →ₗ[ℂ] M n) : der A ∘ₗ der B - der B ∘ₗ der A = der (A ∘ₗ B - B ∘ₗ A) := by
  refine der_ext _ (fun x y => ?_) _ (fun m => ?_)
  · simp only [LinearMap.sub_apply, LinearMap.comp_apply, der_mul, map_add]
    noncomm_ring
  · simp only [LinearMap.sub_apply, LinearMap.comp_apply, der_ι, map_sub]

/-- **The derivation of a product of eigenvectors.** -/
theorem der_ιMulti_eigen (A : M n →ₗ[ℂ] M n) (k : ℕ) (v : Fin k → M n) (c : Fin k → ℂ)
    (hv : ∀ r, A (v r) = c r • v r) : der A (ιMulti ℂ k v) = (∑ r, c r) • ιMulti ℂ k v := by
  induction k with
  | zero => simp [ιMulti_apply, der_one, Fin.sum_univ_zero]
  | succ k ih =>
    rw [ιMulti_succ_apply, der_mul, der_ι, hv 0, ih (Matrix.vecTail v) (Matrix.vecTail c) (fun r => hv r.succ),
      Fin.sum_univ_succ]
    simp only [map_smul, smul_mul_assoc, mul_smul_comm, add_smul]
    rfl

/-- **The derivation of a product of vectors**: `Σᵣ` the product with the `r`-th vector replaced by its image. -/
theorem der_ιMulti (A : M n →ₗ[ℂ] M n) (k : ℕ) (v : Fin k → M n) :
    der A (ιMulti ℂ k v) = ∑ r, ιMulti ℂ k (Function.update v r (A (v r))) := by
  induction k with
  | zero => simp [ιMulti_apply, der_one]
  | succ k ih =>
    rw [ιMulti_succ_apply, der_mul, der_ι, ih, Fin.sum_univ_succ, Finset.mul_sum]
    congr 1
    · have h : Matrix.vecTail (Function.update v 0 (A (v 0))) = Matrix.vecTail v := by
        funext j
        simp [Matrix.vecTail]
      rw [ιMulti_succ_apply, Function.update_self, h]
    · refine Finset.sum_congr rfl fun r _ => ?_
      have h1 : Function.update v r.succ (A (v r.succ)) 0 = v 0 :=
        Function.update_of_ne (Fin.succ_ne_zero r).symm _ _
      have h2 : Matrix.vecTail (Function.update v r.succ (A (v r.succ))) =
          Function.update (Matrix.vecTail v) r (A (Matrix.vecTail v r)) := by
        funext j
        by_cases hj : j = r
        · subst hj; simp [Matrix.vecTail]
        · simp [Matrix.vecTail, Function.update_of_ne hj, Function.update_of_ne (fun h => hj (Fin.succ_injective _ h))]
      rw [ιMulti_succ_apply, h1, h2]

/-! ## The `sl₂` -/

variable (n)

/-- `E : αᵢ ↦ βᵢ, βᵢ ↦ 0`. -/
def hE : M n →ₗ[ℂ] M n := (bas n).constr ℂ (Fin.append (fun i => β n i) (fun _ => 0))

/-- `F : αᵢ ↦ 0, βᵢ ↦ αᵢ`. -/
def hF : M n →ₗ[ℂ] M n := (bas n).constr ℂ (Fin.append (fun _ => 0) (fun i => α n i))

/-- `H : αᵢ ↦ αᵢ, βᵢ ↦ −βᵢ`. -/
def hH : M n →ₗ[ℂ] M n := (bas n).constr ℂ (Fin.append (fun i => α n i) (fun i => -β n i))

variable {n}

@[simp] theorem hE_α (i : Fin n) : hE n (α n i) = β n i := by
  simp only [hE, α, Module.Basis.constr_basis, Fin.append_left]
@[simp] theorem hE_β (i : Fin n) : hE n (β n i) = 0 := by
  simp only [hE, β, Module.Basis.constr_basis, Fin.append_right]
@[simp] theorem hF_α (i : Fin n) : hF n (α n i) = 0 := by
  simp only [hF, α, Module.Basis.constr_basis, Fin.append_left]
@[simp] theorem hF_β (i : Fin n) : hF n (β n i) = α n i := by
  simp only [hF, β, Module.Basis.constr_basis, Fin.append_right]
@[simp] theorem hH_α (i : Fin n) : hH n (α n i) = α n i := by
  simp only [hH, α, Module.Basis.constr_basis, Fin.append_left]
@[simp] theorem hH_β (i : Fin n) : hH n (β n i) = -β n i := by
  simp only [hH, β, Module.Basis.constr_basis, Fin.append_right]

/-- Two endomorphisms that agree on every `αᵢ` and `βᵢ` are equal. -/
theorem endo_ext {A B : M n →ₗ[ℂ] M n} (ha : ∀ i, A (α n i) = B (α n i)) (hb : ∀ i, A (β n i) = B (β n i)) :
    A = B := by
  refine (bas n).ext fun j => ?_
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · exact ha i
  · exact hb i

variable (n)

/-- `E` on `Λ`. -/
def Eo : Λ n →ₗ[ℂ] Λ n := der (hE n)
/-- `F` on `Λ`. -/
def Fo : Λ n →ₗ[ℂ] Λ n := der (hF n)
/-- `H` on `Λ`. -/
def Ho : Λ n →ₗ[ℂ] Λ n := der (hH n)

variable {n}

/-- **`[F, E] = H`.** -/
theorem Fo_Eo (x : Λ n) : Fo n (Eo n x) - Eo n (Fo n x) = Ho n x := by
  have h := der_comm (hF n) (hE n)
  have e : hF n ∘ₗ hE n - hE n ∘ₗ hF n = hH n := endo_ext (fun i => by simp) (fun i => by simp)
  rw [e] at h
  exact LinearMap.congr_fun h x

/-- **`[H, E] = −2E`.** -/
theorem Ho_Eo (x : Λ n) : Ho n (Eo n x) - Eo n (Ho n x) = -(2 : ℂ) • Eo n x := by
  have h := der_comm (hH n) (hE n)
  have e : hH n ∘ₗ hE n - hE n ∘ₗ hH n = -(2 : ℂ) • hE n := endo_ext (fun i => by simp; module)
    (fun i => by simp)
  rw [e, der_smul] at h
  exact LinearMap.congr_fun h x

/-- **`[H, F] = 2F`.** -/
theorem Ho_Fo (x : Λ n) : Ho n (Fo n x) - Fo n (Ho n x) = (2 : ℂ) • Fo n x := by
  have h := der_comm (hH n) (hF n)
  have e : hH n ∘ₗ hF n - hF n ∘ₗ hH n = (2 : ℂ) • hF n := endo_ext (fun i => by simp)
    (fun i => by simp; module)
  rw [e, der_smul] at h
  exact LinearMap.congr_fun h x

/-! ## The complex structure -/

/-- `K = Re τ · H + E − |τ|² F`, `Im τ` times the complex structure of `E_τ`. -/
def Kτ (τ : ℂ) : M n →ₗ[ℂ] M n := (τ.re : ℂ) • hH n + hE n - ((Complex.normSq τ : ℝ) : ℂ) • hF n

theorem K_e (τ : ℂ) (i : Fin n) : Kτ τ (e n τ i) = (Complex.I * τ.im) • e n τ i := by
  simp only [Kτ, e, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply, map_add, map_smul, hH_α,
    hH_β, hE_α, hE_β, hF_α, hF_β, smul_zero, add_zero, smul_neg]
  have h1 : (τ.re : ℂ) * τ - (Complex.normSq τ : ℂ) = Complex.I * τ.im * τ := by
    apply Complex.ext
    · simp [Complex.normSq_apply]
    · simp [Complex.normSq_apply]; ring
  have h2 : τ - (τ.re : ℂ) = Complex.I * τ.im := Complex.ext (by simp) (by simp)
  linear_combination (norm := module) h1 • α n i + h2 • β n i

theorem K_eb (τ : ℂ) (i : Fin n) : Kτ τ (eb n τ i) = -(Complex.I * τ.im) • eb n τ i := by
  simp only [Kτ, eb, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply, map_add, map_smul, hH_α,
    hH_β, hE_α, hE_β, hF_α, hF_β, smul_zero, add_zero, smul_neg]
  have h1 : (τ.re : ℂ) * starRingEnd ℂ τ - (Complex.normSq τ : ℂ) = -(Complex.I * τ.im) * starRingEnd ℂ τ := by
    apply Complex.ext
    · simp [Complex.normSq_apply]
    · simp [Complex.normSq_apply]; ring
  have h2 : starRingEnd ℂ τ - (τ.re : ℂ) = -(Complex.I * τ.im) := Complex.ext (by simp) (by simp)
  linear_combination (norm := module) h1 • α n i + h2 • β n i

theorem der_K (τ : ℂ) :
    der (Kτ (n := n) τ) = (τ.re : ℂ) • Ho n + Eo n - ((Complex.normSq τ : ℝ) : ℂ) • Fo n := by
  rw [Kτ, der_sub, der_add, der_smul, der_smul]
  rfl

/-- **The derivation of the complex structure kills `H^{p,p}`.** -/
theorem der_K_Hpq (τ : ℂ) (p : ℕ) {x : Λ n} (hx : x ∈ Hpq n τ p p) : der (Kτ τ) x = 0 := by
  have hle : Hpq n τ p p ≤ LinearMap.ker (der (Kτ (n := n) τ)) := by
    rw [Hpq, Submodule.span_le]
    rintro _ ⟨IJ, rfl⟩
    simp only [SetLike.mem_coe, LinearMap.mem_ker]
    rw [der_mul, der_ιMulti_eigen (Kτ τ) p (e n τ ∘ IJ.1) (fun _ => Complex.I * τ.im) (fun r => K_e τ (IJ.1 r)),
      der_ιMulti_eigen (Kτ τ) p (eb n τ ∘ IJ.2) (fun _ => -(Complex.I * τ.im)) (fun r => K_eb τ (IJ.2 r))]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, smul_mul_assoc,
      mul_smul_comm, ← add_smul]
    rw [show ((p : ℂ) * (Complex.I * τ.im) + (p : ℂ) * -(Complex.I * τ.im)) = 0 by ring, zero_smul]
  exact hle hx

/-! ## Rationality -/

/-- An endomorphism sending each basis vector to `0` or to `±` a basis vector. -/
def SignedPerm (A : M n →ₗ[ℂ] M n) : Prop :=
  ∀ j, A (bas n j) = 0 ∨ ∃ j', A (bas n j) = bas n j' ∨ A (bas n j) = -bas n j'

theorem der_ratH {A : M n →ₗ[ℂ] M n} (hA : SignedPerm A) (k : ℕ) {x : Λ n} (hx : x ∈ RatH n k) :
    der A x ∈ RatH n k := by
  have hle : RatH n k ≤ (RatH n k).comap ((der A).restrictScalars ℚ) := by
    rw [RatH, Submodule.span_le]
    rintro _ ⟨f, rfl⟩
    simp only [SetLike.mem_coe, Submodule.mem_comap, LinearMap.coe_restrictScalars]
    rw [der_ιMulti]
    refine Submodule.sum_mem _ fun r _ => ?_
    rcases hA (f r) with h0 | ⟨j', h1 | h1⟩
    · simp only [Function.comp_apply, h0]
      rw [AlternatingMap.map_update_zero]
      exact zero_mem _
    · simp only [Function.comp_apply, h1]
      refine Submodule.subset_span ⟨Function.update f r j', ?_⟩
      simp only
      congr 1
      funext t
      by_cases ht : t = r
      · subst ht; simp
      · simp [Function.update, ht]
    · simp only [Function.comp_apply, h1]
      have : ιMulti ℂ k (Function.update (bas n ∘ f) r (-bas n j')) =
          -ιMulti ℂ k (Function.update (bas n ∘ f) r (bas n j')) := by
        rw [← neg_one_smul ℂ (bas n j'), AlternatingMap.map_update_smul, neg_one_smul]
      rw [this]
      refine neg_mem (Submodule.subset_span ⟨Function.update f r j', ?_⟩)
      simp only
      congr 1
      funext t
      by_cases ht : t = r
      · subst ht; simp
      · simp [Function.update, ht]
  exact hle hx

theorem hE_signed : SignedPerm (hE n) := by
  intro j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · exact Or.inr ⟨Fin.natAdd n i, Or.inl (hE_α i)⟩
  · exact Or.inl (hE_β i)

theorem hF_signed : SignedPerm (hF n) := by
  intro j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · exact Or.inl (hF_α i)
  · exact Or.inr ⟨Fin.castAdd n i, Or.inl (hF_β i)⟩

theorem hH_signed : SignedPerm (hH n) := by
  intro j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · exact Or.inr ⟨Fin.castAdd n i, Or.inl (hH_α i)⟩
  · exact Or.inr ⟨Fin.natAdd n i, Or.inr (hH_β i)⟩

theorem Eo_ratH (k : ℕ) {x : Λ n} (hx : x ∈ RatH n k) : Eo n x ∈ RatH n k := der_ratH hE_signed k hx
theorem Fo_ratH (k : ℕ) {x : Λ n} (hx : x ∈ RatH n k) : Fo n x ∈ RatH n k := der_ratH hF_signed k hx
theorem Ho_ratH (k : ℕ) {x : Λ n} (hx : x ∈ RatH n k) : Ho n x ∈ RatH n k := der_ratH hH_signed k hx

end RH.CMTorus.HodgeRing
