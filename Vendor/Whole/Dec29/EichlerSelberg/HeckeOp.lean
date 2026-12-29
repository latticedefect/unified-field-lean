import Vendor.Whole.Dec29.EichlerSelberg.PeriodSpace
import Vendor.Whole.Dec29.EichlerSelberg.Support

/-!
# Formal sums of matrices of determinant `p` acting on `V_w`

A function `ξ : Mat → ℤ` with finitely many nonzero values at determinant `p` (`FinAt p ξ`) acts on `V_w` by
`hk w p ξ = Σ_{det M = p} ξ(M) · (P ↦ P|M)` (`finsum`). Right and left translation of `ξ` by `g ∈ SL₂(ℤ)` become
composition with the action of `g` (`hk_right`, `hk_left`), and `M ↦ −M` changes nothing in even weight (`hk_negArg`).
-/

set_option autoImplicit false

noncomputable section

namespace RH.EichlerSelberg

open Polynomial Matrix Mat

/-- An integer matrix over `ℂ`. -/
def toC (M : Mat) : Matrix (Fin 2) (Fin 2) ℂ := !![(M.a : ℂ), M.b; M.c, M.d]

theorem toC_mul (M N : Mat) : toC (M * N) = toC M * toC N := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [toC, Matrix.mul_apply, Fin.sum_univ_two]

theorem toC_neg (M : Mat) : toC (-M) = -toC M := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [toC]

theorem det_toC (M : Mat) : (toC M).det = (M.det : ℂ) := by
  simp [toC, det_fin_two_of, Mat.det]

theorem toC_S : toC S = Sc := by ext i j; fin_cases i <;> fin_cases j <;> simp [toC, S, Sc]
theorem toC_U : toC U = Uc := by ext i j; fin_cases i <;> fin_cases j <;> simp [toC, U, Uc]

instance : InvolutiveNeg Mat := ⟨neg_neg'⟩

/-- Finitely many nonzero values at determinant `p`. -/
def FinAt (p : ℤ) (ξ : Mat → ℤ) : Prop := {M : Mat | M.det = p ∧ ξ M ≠ 0}.Finite

theorem finite_inBox (n : ℤ) : {M : Mat | InBox n M}.Finite := by
  have h : {M : Mat | InBox n M} ⊆ (fun x : ℤ × ℤ × ℤ × ℤ => (⟨x.1, x.2.1, x.2.2.1, x.2.2.2⟩ : Mat)) ''
      (Set.Icc (-n) n ×ˢ Set.Icc (-n) n ×ˢ Set.Icc (-n) n ×ˢ Set.Icc (-n) n) := by
    rintro ⟨a, b, c, d⟩ ⟨h1, h2, h3, h4⟩
    refine ⟨(a, b, c, d), ?_, rfl⟩
    simp only [Set.mem_prod, Set.mem_Icc]
    exact ⟨abs_le.1 h1, abs_le.1 h2, abs_le.1 h3, abs_le.1 h4⟩
  exact Set.Finite.subset (Set.Finite.image _ ((Set.finite_Icc _ _).prod ((Set.finite_Icc _ _).prod
    ((Set.finite_Icc _ _).prod (Set.finite_Icc _ _))))) h

theorem finAt_of_boxed {f : Mat → ℤ} (hf : Boxed f) {p : ℤ} (hp : 0 < p) : FinAt p f :=
  (finite_inBox p).subset fun M hM => hf M p hp hM.1 hM.2

theorem finAt_comp {p : ℤ} {ξ : Mat → ℤ} (h : FinAt p ξ) (e : Mat ≃ Mat) (he : ∀ M, (e M).det = M.det) :
    FinAt p (ξ ∘ e) := by
  refine (h.preimage e.injective.injOn).subset fun M hM => ?_
  exact ⟨by rw [he]; exact hM.1, hM.2⟩

theorem finAt_add {p : ℤ} {ξ η : Mat → ℤ} (h1 : FinAt p ξ) (h2 : FinAt p η) : FinAt p (ξ + η) :=
  (h1.union h2).subset fun M hM => by
    by_contra hc
    simp only [Set.mem_union, Set.mem_setOf_eq, not_or, not_and, not_not] at hc
    exact hM.2 (by simp [hc.1 hM.1, hc.2 hM.1])

theorem finAt_neg {p : ℤ} {ξ : Mat → ℤ} (h1 : FinAt p ξ) : FinAt p (-ξ) :=
  h1.subset fun M hM => ⟨hM.1, fun h => hM.2 (by simp [h])⟩

theorem finAt_sub {p : ℤ} {ξ η : Mat → ℤ} (h1 : FinAt p ξ) (h2 : FinAt p η) : FinAt p (ξ - η) := by
  rw [sub_eq_add_neg]; exact finAt_add h1 (finAt_neg h2)

/-- **The formal sum `ξ` at determinant `p` acting on `V_w`.** -/
def hk (w : ℕ) (p : ℤ) (ξ : Mat → ℤ) : degreeLT ℂ (w + 1) →ₗ[ℂ] degreeLT ℂ (w + 1) :=
  ∑ᶠ M : Mat, if M.det = p then ((ξ M : ℤ) : ℂ) • actLT w (toC M) else 0

theorem support_hk_subset (w : ℕ) (p : ℤ) (ξ : Mat → ℤ) :
    Function.support (fun M : Mat => if M.det = p then ((ξ M : ℤ) : ℂ) • actLT w (toC M) else 0) ⊆
      {M : Mat | M.det = p ∧ ξ M ≠ 0} := by
  intro M hM
  simp only [Function.mem_support, ne_eq, ite_eq_right_iff, Classical.not_imp] at hM
  refine ⟨hM.1, fun h => hM.2 ?_⟩
  simp [h]

theorem hk_add (w : ℕ) {p : ℤ} {ξ η : Mat → ℤ} (h1 : FinAt p ξ) (h2 : FinAt p η) :
    hk w p (ξ + η) = hk w p ξ + hk w p η := by
  unfold hk
  rw [← finsum_add_distrib (h1.subset (support_hk_subset w p ξ)) (h2.subset (support_hk_subset w p η))]
  refine finsum_congr fun M => ?_
  split_ifs <;> simp [add_smul]

theorem hk_zero (w : ℕ) (p : ℤ) : hk w p 0 = 0 := by
  unfold hk
  have e : ∀ M : Mat, (if M.det = p then ((((0 : Mat → ℤ) M : ℤ)) : ℂ) • actLT w (toC M) else 0) = 0 := by
    intro M; split_ifs <;> simp
  rw [finsum_congr e, finsum_zero]

theorem hk_neg (w : ℕ) {p : ℤ} {ξ : Mat → ℤ} (h : FinAt p ξ) : hk w p (-ξ) = -hk w p ξ := by
  have := hk_add w h (finAt_neg h)
  rw [add_neg_cancel, hk_zero] at this
  have h2 : hk w p (-ξ) + hk w p ξ = 0 := by rw [add_comm (hk w p (-ξ))]; exact this.symm
  exact (neg_eq_of_add_eq_zero_left (a := hk w p (-ξ)) (b := hk w p ξ) h2).symm

theorem hk_sub (w : ℕ) {p : ℤ} {ξ η : Mat → ℤ} (h1 : FinAt p ξ) (h2 : FinAt p η) :
    hk w p (ξ - η) = hk w p ξ - hk w p η := by
  rw [sub_eq_add_neg, hk_add w h1 (finAt_neg h2), hk_neg w h2]
  abel

theorem hk_congr (w : ℕ) {p : ℤ} {ξ η : Mat → ℤ} (h : ∀ M : Mat, M.det = p → ξ M = η M) : hk w p ξ = hk w p η := by
  unfold hk
  refine finsum_congr fun M => ?_
  split_ifs with hM
  · rw [h M hM]
  · rfl

/-- Reindexing by an equivalence preserving the determinant. -/
theorem hk_reindex (w : ℕ) (p : ℤ) (ξ : Mat → ℤ) (e : Mat ≃ Mat) (he : ∀ M, (e M).det = M.det) :
    hk w p ξ = ∑ᶠ M : Mat, if M.det = p then ((ξ (e M) : ℤ) : ℂ) • actLT w (toC (e M)) else 0 := by
  unfold hk
  rw [← finsum_comp_equiv e]
  refine finsum_congr fun M => ?_
  simp only [he]

/-- Right multiplication `M ↦ M g`, as an equivalence (`g gi = gi g = 1`). -/
def rightEquiv (g gi : Mat) (h1 : g * gi = 1) (h2 : gi * g = 1) : Mat ≃ Mat where
  toFun M := M * g
  invFun M := M * gi
  left_inv M := by simp only [mul_assoc', h1, mul_one']
  right_inv M := by simp only [mul_assoc', h2, mul_one']

/-- Left multiplication `M ↦ g M`. -/
def leftEquiv (g gi : Mat) (h1 : g * gi = 1) (h2 : gi * g = 1) : Mat ≃ Mat where
  toFun M := g * M
  invFun M := gi * M
  left_inv M := by simp only [← mul_assoc', h2, one_mul']
  right_inv M := by simp only [← mul_assoc', h1, one_mul']

theorem det_toC_ne {p : ℤ} (hp : p ≠ 0) {M : Mat} (h : M.det = p) : (toC M).det ≠ 0 := by
  rw [det_toC, h]; exact_mod_cast hp

theorem comp_hk (w : ℕ) {p : ℤ} {ξ : Mat → ℤ} (hξ : FinAt p ξ) (L : degreeLT ℂ (w + 1) →ₗ[ℂ] degreeLT ℂ (w + 1)) :
    L ∘ₗ hk w p ξ = ∑ᶠ M : Mat, L ∘ₗ (if M.det = p then ((ξ M : ℤ) : ℂ) • actLT w (toC M) else 0) := by
  exact map_finsum (LinearMap.llcomp ℂ _ _ _ L) (hξ.subset (support_hk_subset w p ξ))

theorem hk_comp (w : ℕ) {p : ℤ} {ξ : Mat → ℤ} (hξ : FinAt p ξ) (L : degreeLT ℂ (w + 1) →ₗ[ℂ] degreeLT ℂ (w + 1)) :
    hk w p ξ ∘ₗ L = ∑ᶠ M : Mat, (if M.det = p then ((ξ M : ℤ) : ℂ) • actLT w (toC M) else 0) ∘ₗ L := by
  exact map_finsum ((LinearMap.llcomp ℂ _ _ _).flip L) (hξ.subset (support_hk_subset w p ξ))

/-- **Right translation**: `Σ ξ(M g⁻¹) (·|M) = (·|g) ∘ Σ ξ(M) (·|M)`. -/
theorem hk_right (w : ℕ) {p : ℤ} (hp : p ≠ 0) (ξ : Mat → ℤ) (hξ : FinAt p ξ) (g gi : Mat) (h1 : g * gi = 1)
    (h2 : gi * g = 1) (hg : g.det = 1) :
    hk w p (fun M => ξ (M * gi)) = actLT w (toC g) ∘ₗ hk w p ξ := by
  have he : ∀ M, (rightEquiv g gi h1 h2 M).det = M.det := fun M => by
    show (M * g).det = M.det; rw [det_mul, hg, mul_one]
  rw [hk_reindex w p _ (rightEquiv g gi h1 h2) he, comp_hk w hξ]
  refine finsum_congr fun M => ?_
  simp only [rightEquiv, Equiv.coe_fn_mk, mul_assoc', h1, mul_one']
  have hgd : (toC g).det ≠ 0 := by rw [det_toC, hg]; simp
  split_ifs with hM
  · rw [LinearMap.comp_smul, toC_mul, actLT_mul w (det_toC_ne hp hM) hgd]
  · rw [LinearMap.comp_zero]

/-- **Left translation**: `Σ ξ(g⁻¹ M) (·|M) = Σ ξ(M) (·|M) ∘ (·|g)`. -/
theorem hk_left (w : ℕ) {p : ℤ} (hp : p ≠ 0) (ξ : Mat → ℤ) (hξ : FinAt p ξ) (g gi : Mat) (h1 : g * gi = 1)
    (h2 : gi * g = 1) (hg : g.det = 1) :
    hk w p (fun M => ξ (gi * M)) = hk w p ξ ∘ₗ actLT w (toC g) := by
  have he : ∀ M, (leftEquiv g gi h1 h2 M).det = M.det := fun M => by
    show (g * M).det = M.det; rw [det_mul, hg, one_mul]
  rw [hk_reindex w p _ (leftEquiv g gi h1 h2) he, hk_comp w hξ]
  refine finsum_congr fun M => ?_
  simp only [leftEquiv, Equiv.coe_fn_mk, ← mul_assoc', h2, one_mul']
  have hgd : (toC g).det ≠ 0 := by rw [det_toC, hg]; simp
  split_ifs with hM
  · rw [LinearMap.smul_comp, toC_mul, actLT_mul w hgd (det_toC_ne hp hM)]
  · rw [LinearMap.zero_comp]

/-- **`M ↦ −M` changes nothing** in even weight. -/
theorem hk_negArg (w : ℕ) (hw : Even w) (p : ℤ) (ξ : Mat → ℤ) : hk w p (fun M => ξ (-M)) = hk w p ξ := by
  have he : ∀ M : Mat, ((Equiv.neg Mat) M).det = M.det := fun M => det_neg M
  rw [hk_reindex w p ξ (Equiv.neg Mat) he]
  unfold hk
  refine finsum_congr fun M => ?_
  simp only [Equiv.neg_apply, toC_neg, actLT_neg_even w hw]

theorem hk_sym (w : ℕ) (hw : Even w) {p : ℤ} {f : Mat → ℤ} (hf : FinAt p f) : hk w p (sym f) = 2 • hk w p f := by
  have hf' : FinAt p (fun M => f (-M)) := finAt_comp hf (Equiv.neg Mat) (fun M => det_neg M)
  have : sym f = f + fun M => f (-M) := rfl
  rw [this, hk_add w hf hf', hk_negArg w hw, two_smul]

end RH.EichlerSelberg
