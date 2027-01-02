import Mathlib

/-!
# Lemma 1, the algebra of hyperplanes

Tom, 2027-01-02: "Go on".

* **`affineSub k σ`**: the affine forms `b + Σ aᵢ xᵢ` in `k[σ]`, the `k`-span of `1` and the variables. **`aeval_mem_affineSub`**:
  substituting affine forms into an affine form gives an affine form.
* **`pivotEquiv`**: for `p = b + Σ aᵢ xᵢ` with `a_{i₀} ≠ 0`, the change of coordinates with `p ↦ x_{i₀}` (**`pivot_form`**), which keeps
  affine forms affine (**`pivot_mem`**).
* **`theta`**: `Θ : k[x₀,…,x_s] ≃ₐ[k] k[t][x₁,…,x_s]` with `Θ p = t` (**`theta_form`**); restricting to `t = 0` keeps affine forms affine
  (**`restrict_theta_mem`**).
* **`awayRingEquiv`**, **`awayMulUnitEquiv`**: `R_x ≅ S_{e x}` along a ring isomorphism, and `R_{x y} ≅ R_x` for `y` a unit.
* **`succEquiv`**: `k[x₀,…,x_s] ≃ₐ[k] k[x₁,…,x_s][t]`.
-/

set_option autoImplicit false

noncomputable section

open MvPolynomial

universe u

namespace RH.ArrangementLemma1

variable {k : Type u} [Field k]

section Forms

variable (k) in
/-- **Affine forms** `b + Σ aᵢ xᵢ` in `k[σ]`: the `k`-span of `1` and the variables. -/
def affineSub (σ : Type*) : Submodule k (MvPolynomial σ k) := Submodule.span k (insert 1 (Set.range X))

variable {σ τ : Type*}

theorem one_mem_affineSub : (1 : MvPolynomial σ k) ∈ affineSub k σ :=
  Submodule.subset_span (Set.mem_insert _ _)

theorem X_mem_affineSub (i : σ) : (X i : MvPolynomial σ k) ∈ affineSub k σ :=
  Submodule.subset_span (Set.mem_insert_of_mem _ ⟨i, rfl⟩)

theorem C_mem_affineSub (b : k) : (C b : MvPolynomial σ k) ∈ affineSub k σ := by
  have : (C b : MvPolynomial σ k) = b • 1 := by rw [smul_eq_C_mul, mul_one]
  rw [this]
  exact Submodule.smul_mem _ _ one_mem_affineSub

theorem zero_mem_affineSub : (0 : MvPolynomial σ k) ∈ affineSub k σ := Submodule.zero_mem _

/-- **Substituting affine forms into an affine form gives an affine form.** -/
theorem aeval_mem_affineSub (v : σ → MvPolynomial τ k) (hv : ∀ i, v i ∈ affineSub k τ)
    {p : MvPolynomial σ k} (hp : p ∈ affineSub k σ) : aeval v p ∈ affineSub k τ := by
  have h : affineSub k σ ≤ (affineSub k τ).comap (aeval v).toLinearMap := by
    refine Submodule.span_le.2 ?_
    rintro _ (rfl | ⟨i, rfl⟩)
    · show aeval v 1 ∈ affineSub k τ
      rw [map_one]
      exact one_mem_affineSub
    · show aeval v (X i) ∈ affineSub k τ
      rw [aeval_X]
      exact hv i
  exact h hp

/-- **A `k`-algebra map sending the variables to affine forms keeps affine forms affine.** -/
theorem algHom_mem_affineSub (φ : MvPolynomial σ k →ₐ[k] MvPolynomial τ k) (hv : ∀ i, φ (X i) ∈ affineSub k τ)
    {p : MvPolynomial σ k} (hp : p ∈ affineSub k σ) : φ p ∈ affineSub k τ := by
  have h : affineSub k σ ≤ (affineSub k τ).comap φ.toLinearMap := by
    refine Submodule.span_le.2 ?_
    rintro _ (rfl | ⟨i, rfl⟩)
    · show φ 1 ∈ affineSub k τ
      rw [map_one]
      exact one_mem_affineSub
    · exact hv i
  exact h hp

/-- Every affine form is `b + Σ aᵢ xᵢ`. -/
theorem exists_eq_of_mem_affineSub [Fintype σ] {p : MvPolynomial σ k} (hp : p ∈ affineSub k σ) :
    ∃ (b : k) (a : σ → k), p = C b + ∑ i, C (a i) * X i := by
  obtain ⟨b, z, hz, rfl⟩ := Submodule.mem_span_insert.1 hp
  obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun k).1 hz
  exact ⟨b, a, by simp [smul_eq_C_mul]⟩

end Forms

section Pivot

variable {σ : Type*} [Fintype σ] [DecidableEq σ] (b : k) (a : σ → k) (i₀ : σ)

/-- The affine form `b + Σ aᵢ xᵢ`. -/
def form : MvPolynomial σ k := C b + ∑ i, C (a i) * X i

/-- `Σ_{i ≠ i₀} aᵢ xᵢ`. -/
def formRest : MvPolynomial σ k := ∑ i ∈ Finset.univ.erase i₀, C (a i) * X i

theorem form_eq : form b a = C b + C (a i₀) * X i₀ + formRest a i₀ := by
  rw [form, formRest, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀), add_assoc]

theorem formRest_mem : formRest a i₀ ∈ affineSub k σ := by
  rw [formRest]
  refine Submodule.sum_mem _ fun i _ => ?_
  rw [← smul_eq_C_mul]
  exact Submodule.smul_mem _ _ (X_mem_affineSub i)

theorem aeval_update_formRest (q : MvPolynomial σ k) :
    aeval (Function.update X i₀ q) (formRest a i₀) = formRest a i₀ := by
  rw [formRest, map_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [map_mul, aeval_C, aeval_X, Function.update_of_ne (Finset.ne_of_mem_erase hi), algebraMap_eq]

/-- `x_{i₀} ↦ p = b + Σ aᵢ xᵢ`. -/
def pivotInv : MvPolynomial σ k →ₐ[k] MvPolynomial σ k := aeval (Function.update X i₀ (form b a))

/-- `x_{i₀} ↦ a_{i₀}⁻¹ (x_{i₀} − b − Σ_{i ≠ i₀} aᵢ xᵢ)`. -/
def pivot : MvPolynomial σ k →ₐ[k] MvPolynomial σ k :=
  aeval (Function.update X i₀ (C (a i₀)⁻¹ * (X i₀ - C b - formRest a i₀)))

variable {a i₀}

theorem pivot_form (h : a i₀ ≠ 0) : pivot b a i₀ (form b a) = X i₀ := by
  rw [form_eq b a i₀, map_add, map_add, pivot, aeval_update_formRest]
  simp only [map_mul, aeval_C, aeval_X, algebraMap_eq, Function.update_self]
  rw [← mul_assoc, ← C_mul, mul_inv_cancel₀ h, C_1, one_mul]
  ring

theorem pivot_pivotInv_X (h : a i₀ ≠ 0) (j : σ) : pivot b a i₀ (pivotInv b a i₀ (X j)) = X j := by
  by_cases hj : j = i₀
  · rw [hj, pivotInv, aeval_X, Function.update_self]
    exact pivot_form b h
  · rw [pivotInv, aeval_X, Function.update_of_ne hj, pivot, aeval_X, Function.update_of_ne hj]

theorem pivotInv_pivot_X (h : a i₀ ≠ 0) (j : σ) : pivotInv b a i₀ (pivot b a i₀ (X j)) = X j := by
  by_cases hj : j = i₀
  · rw [hj, pivot, aeval_X, Function.update_self, map_mul, map_sub, map_sub, pivotInv, aeval_update_formRest]
    simp only [aeval_C, aeval_X, algebraMap_eq, Function.update_self]
    rw [form_eq b a i₀,
      show C b + C (a i₀) * X i₀ + formRest a i₀ - C b - formRest a i₀ = C (a i₀) * X i₀ by ring,
      ← mul_assoc, ← C_mul, inv_mul_cancel₀ h, C_1, one_mul]
  · rw [pivot, aeval_X, Function.update_of_ne hj, pivotInv, aeval_X, Function.update_of_ne hj]

/-- **The pivot change of coordinates**: `pivotEquiv (b + Σ aᵢ xᵢ) = x_{i₀}`. -/
def pivotEquiv (h : a i₀ ≠ 0) : MvPolynomial σ k ≃ₐ[k] MvPolynomial σ k :=
  AlgEquiv.ofAlgHom (pivot b a i₀) (pivotInv b a i₀)
    (algHom_ext fun j => by rw [AlgHom.comp_apply, AlgHom.id_apply]; exact pivot_pivotInv_X b h j)
    (algHom_ext fun j => by rw [AlgHom.comp_apply, AlgHom.id_apply]; exact pivotInv_pivot_X b h j)

theorem pivotEquiv_apply (h : a i₀ ≠ 0) (p : MvPolynomial σ k) : pivotEquiv b h p = pivot b a i₀ p := rfl

theorem pivotEquiv_form (h : a i₀ ≠ 0) : pivotEquiv b h (form b a) = X i₀ := pivot_form b h

/-- **The pivot keeps affine forms affine.** -/
theorem pivot_mem (h : a i₀ ≠ 0) {p : MvPolynomial σ k} (hp : p ∈ affineSub k σ) :
    pivotEquiv b h p ∈ affineSub k σ := by
  rw [pivotEquiv_apply, pivot]
  refine aeval_mem_affineSub _ (fun i => ?_) hp
  by_cases hi : i = i₀
  · rw [hi, Function.update_self, ← smul_eq_C_mul]
    exact Submodule.smul_mem _ _ (Submodule.sub_mem _ (Submodule.sub_mem _ (X_mem_affineSub _) (C_mem_affineSub _))
      (formRest_mem a i₀))
  · rw [Function.update_of_ne hi]
    exact X_mem_affineSub i

end Pivot

section Theta

variable {s : ℕ}

/-- `Fin (s + 1) ≃ Fin s ⊕ ULift (Fin 1)`, sending `i₀` to the last summand. -/
def splitEquiv (i₀ : Fin (s + 1)) : Fin (s + 1) ≃ Fin s ⊕ ULift.{u} (Fin 1) :=
  (finSuccEquiv' i₀).trans ((Equiv.optionEquivSumPUnit.{u} (Fin s)).trans
    (Equiv.sumCongr (Equiv.refl _) (Equiv.ofUnique _ _)))

theorem splitEquiv_self (i₀ : Fin (s + 1)) : splitEquiv i₀ i₀ = Sum.inr ⟨0⟩ := by
  simp only [splitEquiv, Equiv.trans_apply, finSuccEquiv'_at]
  rfl

variable (b : k) {a : Fin (s + 1) → k} {i₀ : Fin (s + 1)}

/-- **`Θ : k[x₀,…,x_s] ≃ₐ[k] k[t][x₁,…,x_s]`**: the pivot, then `x_{i₀}` split off as `t`. -/
def theta (h : a i₀ ≠ 0) :
    MvPolynomial (Fin (s + 1)) k ≃ₐ[k] MvPolynomial (Fin s) (MvPolynomial (ULift.{u} (Fin 1)) k) :=
  (pivotEquiv b h).trans ((renameEquiv k (splitEquiv i₀)).trans (sumAlgEquiv k (Fin s) (ULift.{u} (Fin 1))))

/-- **`Θ p = t`.** -/
theorem theta_form (h : a i₀ ≠ 0) : theta b h (form b a) = C (X ⟨0⟩) := by
  simp only [theta, AlgEquiv.trans_apply]
  rw [pivotEquiv_form b h, renameEquiv_apply, rename_X, splitEquiv_self, sumAlgEquiv_X_inr]

omit [Field k] in
theorem map_sumAlgEquiv_aux [Field k] :
    (MvPolynomial.map MvPolynomial.constantCoeff).comp
        (sumAlgEquiv k (Fin s) (ULift.{u} (Fin 1))).toAlgHom.toRingHom =
      (aeval (Sum.elim X 0 : Fin s ⊕ ULift.{u} (Fin 1) → MvPolynomial (Fin s) k)).toRingHom := by
  refine MvPolynomial.ringHom_ext (fun c => ?_) (fun i => ?_)
  · simp [sumAlgEquiv_C_inl]
  · cases i with
    | inl j => simp [sumAlgEquiv_X_inl]
    | inr j => simp [sumAlgEquiv_X_inr]

/-- **Restriction to `t = 0`** after splitting off `t` is the substitution `t ↦ 0`. -/
theorem map_sumAlgEquiv (q : MvPolynomial (Fin s ⊕ ULift.{u} (Fin 1)) k) :
    MvPolynomial.map MvPolynomial.constantCoeff (sumAlgEquiv k (Fin s) (ULift.{u} (Fin 1)) q) =
      aeval (Sum.elim X 0 : Fin s ⊕ ULift.{u} (Fin 1) → MvPolynomial (Fin s) k) q :=
  RingHom.congr_fun (map_sumAlgEquiv_aux (k := k) (s := s)) q

/-- **Restricting to `t = 0` keeps affine forms affine.** -/
theorem restrict_theta_mem (h : a i₀ ≠ 0) {p : MvPolynomial (Fin (s + 1)) k} (hp : p ∈ affineSub k (Fin (s + 1))) :
    MvPolynomial.map MvPolynomial.constantCoeff (theta b h p) ∈ affineSub k (Fin s) := by
  simp only [theta, AlgEquiv.trans_apply]
  rw [map_sumAlgEquiv]
  refine aeval_mem_affineSub _ (fun i => ?_) ?_
  · cases i with
    | inl j => exact X_mem_affineSub j
    | inr j => exact zero_mem_affineSub
  · rw [renameEquiv_apply]
    exact algHom_mem_affineSub (rename (splitEquiv.{u} i₀)) (fun i => by rw [rename_X]; exact X_mem_affineSub _)
      (pivot_mem b h hp)

/-- `Fin (s + 1) ≃ ULift (Fin 1) ⊕ Fin s`, the first coordinate split off. -/
def splitFirst : Fin (s + 1) ≃ ULift.{u} (Fin 1) ⊕ Fin s := (splitEquiv 0).trans (Equiv.sumComm _ _)

/-- **`k[x₀,…,x_s] ≃ₐ[k] k[x₁,…,x_s][t]`.** -/
def succEquiv (s : ℕ) :
    MvPolynomial (Fin (s + 1)) k ≃ₐ[k] MvPolynomial (ULift.{u} (Fin 1)) (MvPolynomial (Fin s) k) :=
  (renameEquiv k splitFirst).trans (sumAlgEquiv k (ULift.{u} (Fin 1)) (Fin s))

end Theta

section Away

/-- **`R_x ≅ S_{e x}`** along a ring isomorphism `e : R ≃+* S`. -/
def awayRingEquiv {R S : Type*} [CommRing R] [CommRing S] (e : R ≃+* S) (x : R) :
    Localization.Away x ≃+* Localization.Away (e x) :=
  IsLocalization.ringEquivOfRingEquiv (M := Submonoid.powers x) (T := Submonoid.powers (e x))
    (Localization.Away x) (Localization.Away (e x)) e (Submonoid.map_powers e.toMonoidHom x)

/-- **`R_{x y} ≅ R_x`** for `y` a unit. -/
def awayMulUnitEquiv {R : Type*} [CommRing R] (x y : R) (hy : IsUnit y) :
    Localization.Away (x * y) ≃+* Localization.Away x :=
  have : IsLocalization.Away (x * y) (Localization.Away x) :=
    IsLocalization.Away.mul_of_isUnit (S := Localization.Away x) x y (hy.map _)
  (IsLocalization.algEquiv (Submonoid.powers (x * y)) (Localization.Away (x * y))
    (Localization.Away x)).toRingEquiv

/-- `R_0` is the zero ring. -/
theorem subsingleton_away_zero {R : Type*} [CommRing R] : Subsingleton (Localization.Away (0 : R)) :=
  IsLocalization.subsingleton (M := Submonoid.powers (0 : R)) ⟨1, by simp⟩

end Away

end RH.ArrangementLemma1

end
