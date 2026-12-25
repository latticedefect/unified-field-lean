import Vendor.Whole.Dec25.EichlerHurwitz.HurwitzRep
import Vendor.Whole.Dec25.EichlerTheta.ThetaForm

/-!
# The join of Part A and Part B: the matrix coefficients of `ρ n` are weights of `isoSpan 4 n`

Part B4 of Eichler's link at level 2. For every `n` and all `u, v : Fin (n+1) → ℂ`, `x ↦ u ⬝ (ρ n x · v)` and
`x ↦ tr ρ n x` are, as functions of the four coordinates of `x`, in `isoSpan 4 n`; so `Σ_m u ⬝ (B n m · v) q^m` and
`Σ_m heckeTr n m q^m` are cusp forms of weight `n + 2` on `Γ₀(2)` for `n ≥ 1` (`eichler_matrixCoeff`, `eichler_trace`).

**Route.** `p ⬝ (M(w) q)` is the linear form `ℓ_a(w)` of `a = (p₀q₀ + p₁q₁, i(p₀q₀ − p₁q₁), p₀q₁ − p₁q₀, i(p₀q₁ + p₁q₀))`,
isotropic since `Σ aᵢ² = 4(p₀q₀p₁q₁ − p₀q₁p₁q₀) = 0` (`isIso_pairForm`; `det` of the rank-one matrix `q pᵀ`). The
binomial theorem and the column formula of `Sym^n` give `((1, t) ⬝ M (1, s))ⁿ = Σ_{i,j} tⁱ C(n,j) sʲ Sym^n(M)ᵢⱼ`
(`pow_pair_eq`); two Vandermonde inversions (`mem_of_sum_pow_mem`) put every entry `Sym^n(M(w))ᵢⱼ` in the span.

**Used by name.** Part A: `RH.EichlerHurwitz.symMat`, `symMat_apply`, `linSubst_monomial`, `monExp`, `monExp_injective`,
`qmat`, `qmat_apply`, `qmatFun`, `ρ`, `B`, `heckeTr`, `trace_B` (`EichlerHurwitz/SymPower.lean`, `HurwitzRep.lean`);
Part B: `isoSpan`, `isoForm`, `IsIso` (`IsoFourier.lean`), `coords` (`HurwitzLattice.lean`), `eichler_theta`
(`ThetaForm.lean`); Mathlib's `Matrix.det_vandermonde_ne_zero_iff`, `MvPolynomial.IsHomogeneous`.

The instances: Part A's import brings grh-compact's `Classical.decEq` instance; it is erased here and the computable
equality of `Fin n` put back, as Part A does.
-/

set_option autoImplicit false

noncomputable section

attribute [-instance] Classical.decEq
attribute [local instance 10000] instDecidableEqFin

namespace RH.EichlerTheta

open RH.EichlerHurwitz RH.DLadder.Four MvPolynomial Matrix CongruenceSubgroup
open scoped MatrixGroups ModularForm

local notation "ℝ⁴" => EuclideanSpace ℝ (Fin 4)

/-! ## 1. The matrix of a point of `ℝ⁴` and the isotropic forms `p ⬝ M q` -/

/-- `w ↦ [[w₀ + w₁i, w₂ + w₃i], [−w₂ + w₃i, w₀ − w₁i]]` on `ℝ⁴`. -/
def qmatR (w : ℝ⁴) : Matrix (Fin 2) (Fin 2) ℂ := !![⟨w 0, w 1⟩, ⟨w 2, w 3⟩; ⟨-w 2, w 3⟩, ⟨w 0, -w 1⟩]

theorem qmat_eq_qmatR (x : Quaternion ℚ) : qmat x = qmatR (coords x) := by
  rw [qmat_apply]
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

theorem ρ_eq_symMat_qmatR (n : ℕ) (x : ℌ) : ρ n x = symMat n (qmatR (coords x)) := by
  rw [ρ, qmat_eq_qmatR]

/-- The coefficients of the linear form `w ↦ p ⬝ (M(w) q)`. -/
def pairForm (p q : Fin 2 → ℂ) : Fin 4 → ℂ :=
  ![p 0 * q 0 + p 1 * q 1, Complex.I * (p 0 * q 0 - p 1 * q 1), p 0 * q 1 - p 1 * q 0,
    Complex.I * (p 0 * q 1 + p 1 * q 0)]

/-- **`p ⬝ (M(w) q)` is isotropic.** -/
theorem isIso_pairForm (p q : Fin 2 → ℂ) : IsIso (pairForm p q) := by
  unfold IsIso
  simp only [Fin.sum_univ_four, pairForm, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  linear_combination ((p 0 * q 0 - p 1 * q 1) ^ 2 + (p 0 * q 1 + p 1 * q 0) ^ 2) * Complex.I_sq

theorem pair_eq_isoForm (p q : Fin 2 → ℂ) (w : ℝ⁴) :
    p ⬝ᵥ (qmatR w *ᵥ q) = isoForm (pairForm p q) w := by
  simp only [dotProduct, mulVec, Fin.sum_univ_two, Fin.sum_univ_four, qmatR, isoForm, pairForm, Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.head_cons, Matrix.tail_cons, Matrix.empty_val', Matrix.cons_val_fin_one, Complex.mk_eq_add_mul_I]
  push_cast
  ring

theorem pow_pair_mem (n : ℕ) (p q : Fin 2 → ℂ) : (fun w : ℝ⁴ => (p ⬝ᵥ (qmatR w *ᵥ q)) ^ n) ∈ isoSpan 4 n :=
  Submodule.subset_span ⟨pairForm p q, isIso_pairForm p q, funext fun w => by rw [pair_eq_isoForm]⟩

/-! ## 2. The column formula of `Sym^n`, evaluated -/

theorem monExp_eq {n : ℕ} (d : Fin 2 →₀ ℕ) (h : d 0 + d 1 = n) : d = monExp n (d 1) := by
  ext k
  fin_cases k
  · simp only [Fin.zero_eta, monExp_apply_zero]; omega
  · simp

/-- **`Σᵢ Sym^n(M)ᵢⱼ xⁿ⁻ⁱ yⁱ = (M₀₀x + M₁₀y)ⁿ⁻ʲ (M₀₁x + M₁₁y)ʲ`.** -/
theorem sum_symMat_mul (M : Matrix (Fin 2) (Fin 2) ℂ) (n : ℕ) (j : Fin (n + 1)) (x y : ℂ) :
    ∑ i : Fin (n + 1), symMat n M i j * (x ^ (n - (i : ℕ)) * y ^ (i : ℕ)) =
      (M 0 0 * x + M 1 0 * y) ^ (n - (j : ℕ)) * (M 0 1 * x + M 1 1 * y) ^ (j : ℕ) := by
  classical
  set F := linSubst M (monomial (monExp n j) (1 : ℂ)) with hFdef
  have hF : F = (M 0 0 • X 0 + M 1 0 • X 1) ^ (n - (j : ℕ)) * (M 0 1 • X 0 + M 1 1 • X 1) ^ (j : ℕ) :=
    linSubst_monomial M n j
  have hj : (j : ℕ) ≤ n := Nat.lt_succ_iff.mp j.2
  have hhom : F.IsHomogeneous n := by
    have h1 : ∀ a b : ℂ, (a • X 0 + b • X 1 : MvPolynomial (Fin 2) ℂ).IsHomogeneous 1 := fun a b => by
      rw [smul_eq_C_mul, smul_eq_C_mul]
      exact ((isHomogeneous_X ℂ 0).C_mul a).add ((isHomogeneous_X ℂ 1).C_mul b)
    have h2 := ((h1 (M 0 0) (M 1 0)).pow (n - (j : ℕ))).mul ((h1 (M 0 1) (M 1 1)).pow (j : ℕ))
    have e : 1 * (n - (j : ℕ)) + 1 * (j : ℕ) = n := by omega
    rw [e] at h2
    rw [hF]
    exact h2
  have heval : eval ![x, y] F =
      (M 0 0 * x + M 1 0 * y) ^ (n - (j : ℕ)) * (M 0 1 * x + M 1 1 * y) ^ (j : ℕ) := by
    rw [hF]
    simp
  rw [← heval, eval_eq']
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  set g : (Fin 2 →₀ ℕ) → ℂ := fun d => coeff d F * (x ^ d 0 * y ^ d 1) with hg
  have hR : ∑ i : Fin (n + 1), symMat n M i j * (x ^ (n - (i : ℕ)) * y ^ (i : ℕ)) =
      ∑ i : Fin (n + 1), g (monExp n i) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    show _ = coeff (monExp n i) F * (x ^ (monExp n i 0) * y ^ (monExp n i 1))
    rw [symMat_apply, monExp_apply_zero, monExp_apply_one]
  rw [hR]
  have hinj : Function.Injective fun i : Fin (n + 1) => monExp n i :=
    fun a b h => Fin.ext (monExp_injective n h)
  rw [← Finset.sum_image (s := Finset.univ) (g := fun i : Fin (n + 1) => monExp n i) (fun a _ b _ h => hinj h)]
  symm
  refine Finset.sum_subset (fun d hd => ?_) (fun d _ hd => ?_)
  · rw [Finset.mem_image]
    have hc : coeff d F ≠ 0 := mem_support_iff.1 hd
    have hdeg : d.degree = n := by
      by_contra hne
      exact hc (hhom.coeff_eq_zero hne)
    have hsum : d 0 + d 1 = n := by
      rw [← hdeg, Finsupp.degree_eq_sum, Fin.sum_univ_two]
    refine ⟨⟨d 1, by omega⟩, Finset.mem_univ _, ?_⟩
    exact (monExp_eq d hsum).symm
  · rw [notMem_support_iff.1 hd, zero_mul]

/-- **The generating identity**: `((1, t) ⬝ M (1, s))ⁿ = Σᵢ tⁱ Σⱼ C(n,j) sʲ Sym^n(M)ᵢⱼ`. -/
theorem pow_pair_eq (M : Matrix (Fin 2) (Fin 2) ℂ) (n : ℕ) (t s : ℂ) :
    (![1, t] ⬝ᵥ (M *ᵥ ![1, s])) ^ n =
      ∑ i : Fin (n + 1), t ^ (i : ℕ) * ∑ j : Fin (n + 1), ((n.choose j : ℂ) * s ^ (j : ℕ)) * symMat n M i j := by
  have hp : ![1, t] ⬝ᵥ (M *ᵥ ![1, s]) = s * (M 0 1 * 1 + M 1 1 * t) + (M 0 0 * 1 + M 1 0 * t) := by
    simp [dotProduct, mulVec, Fin.sum_univ_two]
    ring
  rw [hp, add_pow, ← Fin.sum_univ_eq_sum_range]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h := sum_symMat_mul M n j 1 t
  simp only [one_pow, one_mul] at h
  calc (s * (M 0 1 * 1 + M 1 1 * t)) ^ (j : ℕ) * (M 0 0 * 1 + M 1 0 * t) ^ (n - (j : ℕ)) * (n.choose j : ℂ)
      = ((n.choose j : ℂ) * s ^ (j : ℕ)) *
          ((M 0 0 * 1 + M 1 0 * t) ^ (n - (j : ℕ)) * (M 0 1 * 1 + M 1 1 * t) ^ (j : ℕ)) := by
        rw [mul_pow]; ring
    _ = ((n.choose j : ℂ) * s ^ (j : ℕ)) * ∑ i : Fin (n + 1), symMat n M i j * t ^ (i : ℕ) := by
        rw [mul_one, mul_one] at *
        rw [← h]
    _ = _ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        ring

/-! ## 3. Vandermonde -/

/-- If `Σᵢ tⁱ fᵢ ∈ W` for every `t`, every `fᵢ ∈ W`. -/
theorem mem_of_sum_pow_mem {V : Type*} [AddCommGroup V] [Module ℂ V] (W : Submodule ℂ V) {n : ℕ}
    (f : Fin (n + 1) → V) (h : ∀ t : ℂ, ∑ i : Fin (n + 1), t ^ (i : ℕ) • f i ∈ W) (i : Fin (n + 1)) :
    f i ∈ W := by
  set A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := Matrix.vandermonde fun k : Fin (n + 1) => ((k : ℕ) : ℂ)
  have hdet : IsUnit A.det :=
    isUnit_iff_ne_zero.2 (Matrix.det_vandermonde_ne_zero_iff.2 fun a b hab => Fin.ext (by exact_mod_cast hab))
  have hBA : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A hdet
  have key : f i = ∑ k, A⁻¹ i k • ∑ j, A k j • f j := by
    simp_rw [Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_smul]
    have hij : ∀ j, ∑ k, A⁻¹ i k * A k j = (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) i j := fun j => by
      rw [← hBA, Matrix.mul_apply]
    simp_rw [hij, Matrix.one_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rw [key]
  refine Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ ?_
  have hk := h ((k : ℕ) : ℂ)
  simpa [A, Matrix.vandermonde_apply] using hk

/-! ## 4. The entries, the matrix coefficients and the character are weights -/

/-- **Every entry of `Sym^n(M(w))` is a weight of degree `n`.** -/
theorem symMat_qmatR_mem (n : ℕ) (i j : Fin (n + 1)) : (fun w : ℝ⁴ => symMat n (qmatR w) i j) ∈ isoSpan 4 n := by
  set E : Fin (n + 1) → Fin (n + 1) → (ℝ⁴ → ℂ) := fun i j w => symMat n (qmatR w) i j with hE
  have hgen : ∀ t s : ℂ, ∑ i : Fin (n + 1), t ^ (i : ℕ) • (∑ j : Fin (n + 1),
      ((n.choose j : ℂ) * s ^ (j : ℕ)) • E i j) ∈ isoSpan 4 n := by
    intro t s
    have h := pow_pair_mem n ![1, t] ![1, s]
    convert h using 1
    funext w
    rw [pow_pair_eq]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hE]
  have hrow : ∀ s : ℂ, ∀ i, ∑ j : Fin (n + 1), ((n.choose j : ℂ) * s ^ (j : ℕ)) • E i j ∈ isoSpan 4 n :=
    fun s => mem_of_sum_pow_mem (isoSpan 4 n)
      (fun i => ∑ j : Fin (n + 1), ((n.choose j : ℂ) * s ^ (j : ℕ)) • E i j) (fun t => hgen t s)
  have hcol : ((n.choose j : ℂ)) • E i j ∈ isoSpan 4 n := by
    refine mem_of_sum_pow_mem (isoSpan 4 n) (fun j => ((n.choose j : ℂ)) • E i j) (fun s => ?_) j
    convert hrow s i using 2 with j
    rw [smul_smul, mul_comm]
  have hne : (n.choose j : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (Nat.lt_succ_iff.mp j.2)).ne'
  have := Submodule.smul_mem (isoSpan 4 n) ((n.choose j : ℂ))⁻¹ hcol
  rwa [smul_smul, inv_mul_cancel₀ hne, one_smul] at this

/-- **The matrix coefficients of `Sym^n(M(w))` are weights of degree `n`.** -/
theorem matrixCoeff_mem_isoSpan (n : ℕ) (u v : Fin (n + 1) → ℂ) :
    (fun w : ℝ⁴ => u ⬝ᵥ (symMat n (qmatR w) *ᵥ v)) ∈ isoSpan 4 n := by
  have h : (fun w : ℝ⁴ => u ⬝ᵥ (symMat n (qmatR w) *ᵥ v)) =
      ∑ i : Fin (n + 1), ∑ j : Fin (n + 1), (u i * v j) • fun w : ℝ⁴ => symMat n (qmatR w) i j := by
    funext w
    simp only [dotProduct, mulVec, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [h]
  exact Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ =>
    Submodule.smul_mem _ _ (symMat_qmatR_mem n i j)

/-- **The character of `Sym^n(M(w))` is a weight of degree `n`.** -/
theorem trace_mem_isoSpan (n : ℕ) : (fun w : ℝ⁴ => (symMat n (qmatR w)).trace) ∈ isoSpan 4 n := by
  have h : (fun w : ℝ⁴ => (symMat n (qmatR w)).trace) =
      ∑ i : Fin (n + 1), fun w : ℝ⁴ => symMat n (qmatR w) i i := by
    funext w
    simp only [Matrix.trace, Matrix.diag, Finset.sum_apply]
  rw [h]
  exact Submodule.sum_mem _ fun i _ => symMat_qmatR_mem n i i

/-- **B4, matrix coefficients**: `x ↦ u ⬝ (ρ n x · v)` is a weight of `isoSpan 4 n` read on the coordinates of `x`. -/
theorem matrixCoeff_ρ (n : ℕ) (u v : Fin (n + 1) → ℂ) :
    ∃ P ∈ isoSpan 4 n, ∀ x : ℌ, u ⬝ᵥ (ρ n x *ᵥ v) = P (coords x) :=
  ⟨_, matrixCoeff_mem_isoSpan n u v, fun x => by rw [ρ_eq_symMat_qmatR]⟩

/-- **B4, the character**: `x ↦ tr ρ n x` is a weight of `isoSpan 4 n` read on the coordinates of `x`. -/
theorem trace_ρ_mem (n : ℕ) : ∃ P ∈ isoSpan 4 n, ∀ x : ℌ, (ρ n x).trace = P (coords x) :=
  ⟨_, trace_mem_isoSpan n, fun x => by rw [ρ_eq_symMat_qmatR]⟩

/-! ## 5. The cusp forms of Part A's sums -/

/-- **`Σ_m u ⬝ (B n m · v) q^m` is a cusp form of weight `n + 2` on `Γ₀(2)`**, `n ≥ 1`. -/
theorem eichler_matrixCoeff (n : ℕ) (hn : 1 ≤ n) (u v : Fin (n + 1) → ℂ) :
    ∃ f : CuspForm (Gamma0 2) ((n : ℤ) + 2), ∀ m : ℕ, (UpperHalfPlane.qExpansion 1 f).coeff m = u ⬝ᵥ (B n m *ᵥ v) := by
  obtain ⟨P, hP, hPx⟩ := matrixCoeff_ρ n u v
  obtain ⟨f, hf⟩ := eichler_theta n hn P hP
  refine ⟨f, fun m => ?_⟩
  rw [hf m, B, Matrix.sum_mulVec, dotProduct_sum]
  exact Finset.sum_congr rfl fun x _ => (hPx x).symm

/-- **`Σ_m heckeTr n m q^m` is a cusp form of weight `n + 2` on `Γ₀(2)`**, `n ≥ 1`: the trace of `B n m`
(`RH.EichlerHurwitz.trace_B`) is the `q^m` coefficient. -/
theorem eichler_trace (n : ℕ) (hn : 1 ≤ n) :
    ∃ f : CuspForm (Gamma0 2) ((n : ℤ) + 2), ∀ m : ℕ, (UpperHalfPlane.qExpansion 1 f).coeff m = (heckeTr n m : ℂ) := by
  obtain ⟨P, hP, hPx⟩ := trace_ρ_mem n
  obtain ⟨f, hf⟩ := eichler_theta n hn P hP
  refine ⟨f, fun m => ?_⟩
  rw [hf m, ← trace_B, B, Matrix.trace_sum]
  exact Finset.sum_congr rfl fun x _ => (hPx x).symm

end RH.EichlerTheta

#print axioms RH.EichlerTheta.isIso_pairForm
#print axioms RH.EichlerTheta.sum_symMat_mul
#print axioms RH.EichlerTheta.pow_pair_eq
#print axioms RH.EichlerTheta.mem_of_sum_pow_mem
#print axioms RH.EichlerTheta.symMat_qmatR_mem
#print axioms RH.EichlerTheta.matrixCoeff_mem_isoSpan
#print axioms RH.EichlerTheta.trace_mem_isoSpan
#print axioms RH.EichlerTheta.matrixCoeff_ρ
#print axioms RH.EichlerTheta.trace_ρ_mem
#print axioms RH.EichlerTheta.eichler_matrixCoeff
#print axioms RH.EichlerTheta.eichler_trace
