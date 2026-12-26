import Vendor.Whole.Dec26.EichlerW2.EichlerW2
import Vendor.Whole.Dec25.EichlerNew.AtkinLehner
import Mathlib.NumberTheory.ModularForms.LFunction

/-!
# Where the uniformiser goes: the functional equation of each eigenform of Eichler's link, with its sign

The chain this file ends: the uniformiser `π = 1 + i` of the Hurwitz order (norm 2, the ramified prime) is Fricke's
`W₂` on Eichler's theta series (`EichlerW2.lean`), and on each eigenform `g_i` of the link that makes the functional
equation of `L(g_i, s)`, with its sign read off `π`. Its centre `s = k/2` is the critical line.

**What is new here.**
* **`ρ_piH_fvec`**: the uniformiser acts on each unit-invariant joint eigenvector `v_a` of the Brandt matrices by its
  eigenvalue at 2: `ρ_n(1 + i) v_a = λ_a(2) v_a`. From `B n (2m) = ρ_n(1 + i) B n m` (`B_two_mul`) at `m = 1` and
  `B n m v_a = 24 λ_a(m) v_a` (`B_mulVec_fvec`).
* `eigenval_two_mul`: `λ_a(2m) = λ_a(2) λ_a(m)` for every `m` (the `U₂` relation, not only at powers of 2).
* **`slash_W₂_eigenform`**: the form `g` of `v_a` has `g ∣[n+2] W₂ = −λ_a(2) g`. N1 for each eigenform separately.
* **`eichler_link_fricke`**: every `g_i` of Eichler's link has `g_i ∣ W₂ = w_i 2^{n/2} g_i`, with the same
  `w_i = ±1` as `a(2) = −w_i 2^{n/2}` (`eichler_link_atkinLehner` proved only `w_i² = 1`; its docstring names the slash
  relation as not proved there), and `ρ_n(1 + i) v_i = −w_i 2^{n/2} v_i`: `w_i` is the sign of the uniformiser.
* **`symm_Λ_eigenform`**: Mathlib's FE pair of a modular form pairs `g` with `g ∣ S`; since `W₂ = S · diag(2, 1)`,
  `g ∣ S (2τ) = 2^{1−k} (g ∣ W₂)(τ)` (`slash_S_two_mul`), so the dual completed `L`-function is
  `−λ(2) 2^{1−k} 2^s Λ(g, s)`.
* **`functional_equation_eigenform`** (Mathlib's `WeakFEPair.functional_equation` with this): `Λ(g, k − s) =
  i^k (−λ(2)) 2^{1−k} 2^s Λ(g, s)`.
* **`functional_equation_sign`**: with `Λ₂(s) = 2^{s/2} Λ(g, s)` (`Λ₂ = 2^{s/2} (2π)^{−s} Γ(s) L(g, s)`),
  **`Λ₂(k − s) = i^k w Λ₂(s)`**. The root number is `ε = i^k w = (−1)^{k/2} w`.
* **`central_zero`**: when `ε = −1`, `Λ(g, k/2) = 0` and `L(g, k/2) = 0`.
* `eichler_link_root_number`: the whole link at once, each `g_i` with its `w_i`, its `W₂` eigenvalue and its functional
  equation.
* **`weight_fourteen_central_zero`**: the case `ε = −1` occurs. At `n = 12` the link has two forms
  (`invDim 12 = 2`), each with `a(2) = ∓64`, and `heckeTr 12 2 = 0` (`heckeTr_twelve_two`, by the kernel on the 24
  Hurwitz quaternions of norm 2), so one form has `w = +1`; its root number is `i^14 = −1` and `L(g, 7) = 0`
  (LMFDB `2.14.a.a`: Fricke sign `+1`, analytic rank 1).

**Test against the data.** For every newform of level 2 and weight `≤ 40` in LMFDB (27 forms), `ε = i^k w` computed
from the Fricke sign is `−1` exactly when the analytic rank is odd.

**Where the chain lands.** In the analytic normalisation `s = (k − 1)/2 + s'` the reflection `s ↦ k − s` is
`s' ↦ 1 − s'`, which in Li's variable is `w ↦ 1/w` (`RH.HalfTurns.wOf_one_sub`): Penrose's `a ↦ 1/a` is the functional
equation of each `L(g_i)`, and its sign is the uniformiser's. The zeros of `Λ₂` are symmetric about `Re s = k/2`; that
they lie on it is the Riemann hypothesis for `L(g_i, s)`, which is not proved here.

**Used by name.** `EichlerW2.lean`: `piH`, `B_two_mul`, `W₂`, `slash_W₂_apply`, `coe_W₂_smul`, `det_W₂`,
`eichler_matrixCoeff_W₂`. Part C (`Vendor/Whole/Dec25/EichlerLink/`): `Idx`, `eigenval`, `fvec`, `fvec_ne_zero`,
`B_mulVec_fvec`, `IsNormalizedEigenformWt`. `Vendor/Whole/Dec25/EichlerNew/AtkinLehner.lean`: `eichler_link_idx`,
`eigenval_two_sq_of_inv`, `eq_sign_of_sq`, `even_of_inv`. Part B: `RH.EichlerTheta.one_mem_strictPeriods_Gamma0_two`.
Mathlib (`NumberTheory/ModularForms/LFunction.lean`, D. Loeffler): `ModularForm.weakFEPair`, `ModularForm.Λ`,
`ModularForm.L`, `CuspForm.isStrongFEPair`, `CuspForm.Λ_eq_mellin`, `CuspForm.differentiable_Λ`; `WeakFEPair`'s
`functional_equation`, `IsStrongFEPair.symm_Λ_eq`; `mellin_const_smul`, `mellin_comp_mul_left`;
`ModularForm.hasSum_qExpansion`.

The instances: the imports bring grh-compact's `Classical.decEq` instance; it is erased here and the computable
equality of `Fin n` put back, as Part A does.
-/

set_option autoImplicit false

noncomputable section

attribute [-instance] Classical.decEq
attribute [local instance 10000] instDecidableEqFin

namespace RH.EichlerW2

open RH.EichlerTheta RH.EichlerHurwitz RH.EichlerLink RH.EichlerNew
open UpperHalfPlane Matrix CongruenceSubgroup ModularFormClass
open scoped MatrixGroups ModularForm

/-! ## The uniformiser on the eigenvectors -/

/-- **The uniformiser acts on each invariant eigenvector by its eigenvalue at 2**: `ρ_n(1 + i) v_a = λ_a(2) v_a`. -/
theorem ρ_piH_fvec (n : ℕ) (a : Idx n) (h1 : eigenval n a 1 = 1) :
    ρ n piH *ᵥ fvec n a = eigenval n a 2 • fvec n a := by
  have h := B_mulVec_fvec n a (2 * 1)
  rw [B_two_mul, ← Matrix.mulVec_mulVec, B_mulVec_fvec, h1, Matrix.mulVec_smul] at h
  have h' : (24 : ℂ) • (ρ n piH *ᵥ fvec n a) = (24 : ℂ) • (eigenval n a 2 • fvec n a) := by
    rw [smul_smul]; simpa using h
  exact smul_right_injective _ (by norm_num : (24 : ℂ) ≠ 0) h'

/-- `λ_a(2m) = λ_a(2) λ_a(m)` for every `m`. -/
theorem eigenval_two_mul (n : ℕ) (a : Idx n) (h1 : eigenval n a 1 = 1) (m : ℕ) :
    eigenval n a (2 * m) = eigenval n a 2 * eigenval n a m := by
  have h := B_mulVec_fvec n a (2 * m)
  rw [B_two_mul, ← Matrix.mulVec_mulVec, B_mulVec_fvec, Matrix.mulVec_smul, ρ_piH_fvec n a h1, smul_smul] at h
  have h' : 24 * eigenval n a m * eigenval n a 2 = 24 * eigenval n a (2 * m) :=
    smul_left_injective ℂ (fvec_ne_zero n a) h
  apply mul_left_cancel₀ (by norm_num : (24 : ℂ) ≠ 0)
  linear_combination -h'

/-- A dual vector reading off the eigenvalues: `u ⬝ (B n m v_a) = λ_a(m)`. -/
theorem exists_coeff_vec (n : ℕ) (a : Idx n) :
    ∃ u : Fin (n + 1) → ℂ, ∀ m : ℕ, u ⬝ᵥ (B n m *ᵥ fvec n a) = eigenval n a m := by
  obtain ⟨i, hi⟩ : ∃ i, fvec n a i ≠ 0 := by
    by_contra h
    push Not at h
    exact fvec_ne_zero n a (funext h)
  refine ⟨Pi.single i ((24 : ℂ)⁻¹ * (fvec n a i)⁻¹), fun m => ?_⟩
  rw [B_mulVec_fvec, dotProduct_smul, single_dotProduct, smul_eq_mul]
  field_simp

/-! ## `W₂` on each eigenform -/

/-- **N1 for each eigenform.** The form `g` of an invariant eigenvector `v_a` has `g ∣[n+2] W₂ = −λ_a(2) g`. -/
theorem slash_W₂_eigenform (n : ℕ) (a : Idx n) (h1 : eigenval n a 1 = 1)
    (g : CuspForm (Gamma0 2) ((n : ℤ) + 2)) (hg : ∀ m : ℕ, (qExpansion 1 g).coeff m = eigenval n a m) :
    (⇑g ∣[(n : ℤ) + 2] W₂) = -eigenval n a 2 • ⇑g := by
  have hn : Even n := even_of_inv n a h1
  obtain ⟨u, hu⟩ := exists_coeff_vec n a
  obtain ⟨Q₁, -, Q₂, -, h₁, h₂, hW, hm⟩ := eichler_matrixCoeff_W₂ hn u (fvec n a)
  have hΓ := RH.EichlerTheta.one_mem_strictPeriods_Gamma0_two
  have hg1 : ∀ τ : ℍ, g τ = thetaH Q₁ τ := fun τ => by
    have := ModularForm.hasSum_qExpansion one_pos (f := g) hΓ τ
    simp only [hg] at this
    refine this.unique ?_
    simpa only [hu, smul_eq_mul] using h₁ τ
  have hg2 : ∀ τ : ℍ, thetaH Q₂ τ = eigenval n a 2 * g τ := fun τ => by
    have := (ModularForm.hasSum_qExpansion one_pos (f := g) hΓ τ).mul_left (eigenval n a 2)
    simp only [hg] at this
    refine (h₂ τ).unique ?_
    simp only [hm, hu, eigenval_two_mul n a h1, smul_eq_mul, mul_assoc]
    exact this
  have hfun : (⇑g : ℍ → ℂ) = fun z : ℍ => thetaH Q₁ (z : ℂ) := funext hg1
  rw [hfun, hW]
  funext z
  simp [hg2, hg1]

/-- **Eichler's link with the Fricke eigenvalues.** For `n ≥ 1`, each of the `invDim n` normalized Hecke eigenforms
`g_i` of weight `n + 2` on `Γ₀(2)` (with `heckeTr n m = 24 ∑_i a_{g_i}(m)`) has a sign `w_i = ±1` with
`a_{g_i}(2) = −w_i 2^{n/2}`, `g_i ∣ W₂ = w_i 2^{n/2} g_i`, and the uniformiser acts on its eigenvector by
`ρ_n(1 + i) v_i = −w_i 2^{n/2} v_i`. -/
theorem eichler_link_fricke (n : ℕ) (hn : 1 ≤ n) :
    ∃ (e : Fin (invDim n) → Idx n) (g : Fin (invDim n) → CuspForm (Gamma0 2) ((n : ℤ) + 2)),
      (∀ i, IsNormalizedEigenformWt ((n : ℤ) + 2) 2 (g i)) ∧
      (∀ m : ℕ, (heckeTr n m : ℂ) = 24 * ∑ i, (qExpansion 1 (g i)).coeff m) ∧
      ∀ i, ∃ w : ℂ, (w = 1 ∨ w = -1) ∧ (qExpansion 1 (g i)).coeff 2 = -w * 2 ^ (n / 2) ∧
        (⇑(g i) ∣[(n : ℤ) + 2] W₂) = (w * 2 ^ (n / 2)) • ⇑(g i) ∧
        ρ n piH *ᵥ fvec n (e i) = (-w * 2 ^ (n / 2)) • fvec n (e i) := by
  obtain ⟨e, g, -, he1, -, hc, h1, -, h3⟩ := eichler_link_idx n hn
  refine ⟨e, g, h1, h3, fun i => ?_⟩
  have hsq : (qExpansion 1 (g i)).coeff 2 ^ 2 = 2 ^ n := by
    rw [hc, eigenval_two_sq_of_inv n _ (he1 i)]
  obtain ⟨ε, hε, hx⟩ := eq_sign_of_sq (even_of_inv n (e i) (he1 i)) hsq
  have h2 : eigenval n (e i) 2 = -(-ε) * 2 ^ (n / 2) := by rw [← hc, hx, neg_neg]
  refine ⟨-ε, ?_, by rw [hx, neg_neg], ?_, ?_⟩
  · rcases hε with rfl | rfl
    · exact Or.inr rfl
    · exact Or.inl (neg_neg 1)
  · rw [slash_W₂_eigenform n (e i) (he1 i) (g i) (hc i), h2]
    congr 1
    ring
  · rw [ρ_piH_fvec n (e i) (he1 i), h2]

/-! ## The functional equation -/

theorem kpos (n : ℕ) : (0 : ℤ) < (n : ℤ) + 2 := by positivity

/-- `W₂ = S · diag(2, 1)`, pointwise: `(f ∣ S)(2τ) = 2^{1−k} (f ∣ W₂)(τ)`. -/
theorem slash_S_two_mul (f : ℍ → ℂ) (k : ℤ) (z τ : ℍ) (h : (z : ℂ) = 2 * τ) :
    (f ∣[k] ((ModularGroup.S : SL(2, ℤ)) : GL (Fin 2) ℝ)) z = (2 : ℂ) ^ (1 - k) * (f ∣[k] W₂) τ := by
  have hS : ModularGroup.S • z = W₂ • τ := by
    ext
    rw [coe_W₂_smul, modular_S_smul]
    simp [h, div_eq_mul_inv]
  rw [← ModularForm.SL_slash, ModularForm.SL_slash_apply, ModularGroup.denom_S, hS, slash_W₂_apply, h]
  have h2 : (2 : ℂ) ^ (1 - k) * 2 ^ (k - 1) = 1 := by
    rw [← zpow_add₀ two_ne_zero]; simp
  linear_combination (-(f (W₂ • τ) * (2 * (τ : ℂ)) ^ (-k))) * h2

/-- On the imaginary axis, Mathlib's dual function `g ∣ S` of an eigenform is `−λ(2) 2^{1−k} g(it/2)`. -/
theorem weakFEPair_g_eigenform (n : ℕ) (a : Idx n) (h1 : eigenval n a 1 = 1)
    (g : CuspForm (Gamma0 2) ((n : ℤ) + 2)) (hg : ∀ m : ℕ, (qExpansion 1 g).coeff m = eigenval n a m)
    (t : ℝ) (ht : 0 < t) :
    (ModularForm.weakFEPair (kpos n) g).g t =
      (-eigenval n a 2 * 2 ^ (1 - ((n : ℤ) + 2))) * g (ofComplex (Complex.I * ((2⁻¹ * t : ℝ) : ℂ))) := by
  simp only [ModularForm.weakFEPair_g, ModularForm.coe_translate]
  rw [slash_S_two_mul _ _ _ (ofComplex (Complex.I * ((2⁻¹ * t : ℝ) : ℂ))) ?_, slash_W₂_eigenform n a h1 g hg]
  · simp only [Pi.smul_apply, smul_eq_mul]
    ring
  · rw [ofComplex_apply_of_im_pos (by simp [ht]), ofComplex_apply_of_im_pos (by simp [ht])]
    push_cast
    ring

/-- **The dual completed `L`-function**: `Λ(g ∣ S, s) = −λ(2) 2^{1−k} 2^s Λ(g, s)`. -/
theorem symm_Λ_eigenform (n : ℕ) (a : Idx n) (h1 : eigenval n a 1 = 1)
    (g : CuspForm (Gamma0 2) ((n : ℤ) + 2)) (hg : ∀ m : ℕ, (qExpansion 1 g).coeff m = eigenval n a m) (s : ℂ) :
    (ModularForm.weakFEPair (kpos n) g).symm.Λ s =
      -eigenval n a 2 * 2 ^ (1 - ((n : ℤ) + 2)) * (2 : ℂ) ^ s * ModularForm.Λ (kpos n) g s := by
  rw [(CuspForm.isStrongFEPair (kpos n) g).symm_Λ_eq, CuspForm.Λ_eq_mellin]
  have hcongr : mellin (ModularForm.weakFEPair (kpos n) g).g s =
      mellin (fun t : ℝ => (-eigenval n a 2 * 2 ^ (1 - ((n : ℤ) + 2))) •
        (fun t : ℝ => g (ofComplex (Complex.I * (t : ℂ)))) (2⁻¹ * t)) s := by
    unfold mellin
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    simp only [smul_eq_mul]
    rw [weakFEPair_g_eigenform n a h1 g hg t ht]
  rw [hcongr, mellin_const_smul,
    mellin_comp_mul_left (fun t : ℝ => g (ofComplex (Complex.I * (t : ℂ)))) s (by norm_num : (0 : ℝ) < 2⁻¹)]
  have h2 : (((2⁻¹ : ℝ)) : ℂ) ^ (-s) = (2 : ℂ) ^ s := by
    rw [Complex.ofReal_inv, Complex.inv_cpow _ _ (by rw [Complex.arg_ofReal_of_nonneg (by norm_num)]; exact Real.pi_pos.ne),
      Complex.cpow_neg, inv_inv]
    simp
  rw [h2, smul_eq_mul, smul_eq_mul]
  ring

/-- **The functional equation of an eigenform of the link**: `Λ(g, k − s) = i^k (−λ(2)) 2^{1−k} 2^s Λ(g, s)`. -/
theorem functional_equation_eigenform (n : ℕ) (a : Idx n) (h1 : eigenval n a 1 = 1)
    (g : CuspForm (Gamma0 2) ((n : ℤ) + 2)) (hg : ∀ m : ℕ, (qExpansion 1 g).coeff m = eigenval n a m) (s : ℂ) :
    ModularForm.Λ (kpos n) g ((n : ℂ) + 2 - s) =
      Complex.I ^ ((n : ℤ) + 2) *
        (-eigenval n a 2 * 2 ^ (1 - ((n : ℤ) + 2)) * (2 : ℂ) ^ s * ModularForm.Λ (kpos n) g s) := by
  have h := (ModularForm.weakFEPair (kpos n) g).functional_equation s
  rw [symm_Λ_eigenform n a h1 g hg s] at h
  simp only [ModularForm.weakFEPair_k, ModularForm.weakFEPair_ε, smul_eq_mul] at h
  convert h using 2
  push_cast
  rfl

/-- **The completed `L`-function at level 2**: `Λ₂(g, s) = 2^{s/2} Λ(g, s) = 2^{s/2} (2π)^{−s} Γ(s) L(g, s)`. -/
def Λtwo {n : ℕ} (g : CuspForm (Gamma0 2) ((n : ℤ) + 2)) (s : ℂ) : ℂ :=
  (2 : ℂ) ^ (s / 2) * ModularForm.Λ (kpos n) g s

/-- **The functional equation with its sign.** If `a(2) = −w 2^{n/2}` then `Λ₂(k − s) = i^k w Λ₂(s)`, `k = n + 2`:
the root number is `ε = i^k w`. -/
theorem functional_equation_sign (n : ℕ) (a : Idx n) (h1 : eigenval n a 1 = 1)
    (g : CuspForm (Gamma0 2) ((n : ℤ) + 2)) (hg : ∀ m : ℕ, (qExpansion 1 g).coeff m = eigenval n a m)
    {w : ℂ} (hw : eigenval n a 2 = -w * 2 ^ (n / 2)) (s : ℂ) :
    Λtwo g ((n : ℂ) + 2 - s) = Complex.I ^ ((n : ℤ) + 2) * w * Λtwo g s := by
  have hFE := functional_equation_eigenform n a h1 g hg s
  obtain ⟨j, rfl⟩ := even_of_inv n a h1
  unfold Λtwo
  rw [hFE, hw]
  have hj : (j + j) / 2 = j := by omega
  rw [hj]
  have h2 : (2 : ℂ) ≠ 0 := two_ne_zero
  have e1 : (((j + j : ℕ) : ℂ) + 2 - s) / 2 = ((j + 1 : ℕ) : ℂ) - s / 2 := by push_cast; ring
  have e2 : (1 - (((j + j : ℕ) : ℤ) + 2)) = -((2 * j + 1 : ℕ) : ℤ) := by push_cast; ring
  have e3 : (2 : ℂ) ^ s = (2 : ℂ) ^ (s / 2) * (2 : ℂ) ^ (s / 2) := by
    rw [← Complex.cpow_add _ _ h2]; ring_nf
  have hX : (2 : ℂ) ^ (s / 2) ≠ 0 := by rw [Ne, Complex.cpow_eq_zero_iff]; simp
  rw [e1, Complex.cpow_sub _ _ h2, Complex.cpow_natCast, e2, _root_.zpow_neg, zpow_natCast, e3]
  field_simp
  ring

/-- **The forced central zero.** If the root number is `−1`, `Λ(g, k/2) = 0` and `L(g, k/2) = 0`. -/
theorem central_zero (n : ℕ) (a : Idx n) (h1 : eigenval n a 1 = 1)
    (g : CuspForm (Gamma0 2) ((n : ℤ) + 2)) (hg : ∀ m : ℕ, (qExpansion 1 g).coeff m = eigenval n a m)
    {w : ℂ} (hw : eigenval n a 2 = -w * 2 ^ (n / 2)) (hε : Complex.I ^ ((n : ℤ) + 2) * w = -1) :
    ModularForm.Λ (kpos n) g (((n : ℂ) + 2) / 2) = 0 ∧ ModularForm.L (kpos n) g (((n : ℂ) + 2) / 2) = 0 := by
  have h := functional_equation_sign n a h1 g hg hw (((n : ℂ) + 2) / 2)
  rw [hε, show (n : ℂ) + 2 - ((n : ℂ) + 2) / 2 = ((n : ℂ) + 2) / 2 by ring] at h
  have h0 : Λtwo g (((n : ℂ) + 2) / 2) = 0 := by linear_combination h / 2
  have hX : (2 : ℂ) ^ ((((n : ℂ) + 2) / 2) / 2) ≠ 0 := by rw [Ne, Complex.cpow_eq_zero_iff]; simp
  have hΛ : ModularForm.Λ (kpos n) g (((n : ℂ) + 2) / 2) = 0 := by
    unfold Λtwo at h0
    exact (mul_eq_zero.mp h0).resolve_left hX
  refine ⟨hΛ, ?_⟩
  simp [ModularForm.L, hΛ]

/-- **Eichler's link, each form with its root number.** For `n ≥ 1`, each of the `invDim n` normalized Hecke
eigenforms `g_i` of weight `k = n + 2` on `Γ₀(2)` of the link has a sign `w_i = ±1`, read off the uniformiser
(`ρ_n(1 + i) v_i = −w_i 2^{n/2} v_i`), with `a(2) = −w_i 2^{n/2}`, `g_i ∣ W₂ = w_i 2^{n/2} g_i`, an entire completed
`L`-function `Λ₂(g_i, s) = 2^{s/2} Λ(g_i, s)` with `Λ₂(g_i, k − s) = i^k w_i Λ₂(g_i, s)`, and `L(g_i, k/2) = 0`
whenever `i^k w_i = −1`. -/
theorem eichler_link_root_number (n : ℕ) (hn : 1 ≤ n) :
    ∃ (e : Fin (invDim n) → Idx n) (g : Fin (invDim n) → CuspForm (Gamma0 2) ((n : ℤ) + 2)),
      (∀ i, IsNormalizedEigenformWt ((n : ℤ) + 2) 2 (g i)) ∧
      (∀ m : ℕ, (heckeTr n m : ℂ) = 24 * ∑ i, (qExpansion 1 (g i)).coeff m) ∧
      ∀ i, ∃ w : ℂ, (w = 1 ∨ w = -1) ∧
        ρ n piH *ᵥ fvec n (e i) = (-w * 2 ^ (n / 2)) • fvec n (e i) ∧
        (qExpansion 1 (g i)).coeff 2 = -w * 2 ^ (n / 2) ∧
        (⇑(g i) ∣[(n : ℤ) + 2] W₂) = (w * 2 ^ (n / 2)) • ⇑(g i) ∧
        Differentiable ℂ (Λtwo (g i)) ∧
        (∀ s : ℂ, Λtwo (g i) ((n : ℂ) + 2 - s) = Complex.I ^ ((n : ℤ) + 2) * w * Λtwo (g i) s) ∧
        (Complex.I ^ ((n : ℤ) + 2) * w = -1 → ModularForm.L (kpos n) (g i) (((n : ℂ) + 2) / 2) = 0) := by
  obtain ⟨e, g, -, he1, -, hc, h1, -, h3⟩ := eichler_link_idx n hn
  refine ⟨e, g, h1, h3, fun i => ?_⟩
  have hsq : (qExpansion 1 (g i)).coeff 2 ^ 2 = 2 ^ n := by
    rw [hc, eigenval_two_sq_of_inv n _ (he1 i)]
  obtain ⟨ε, hε, hx⟩ := eq_sign_of_sq (even_of_inv n (e i) (he1 i)) hsq
  have h2 : eigenval n (e i) 2 = -(-ε) * 2 ^ (n / 2) := by rw [← hc, hx, neg_neg]
  refine ⟨-ε, ?_, by rw [ρ_piH_fvec n (e i) (he1 i), h2], by rw [hx, neg_neg], ?_, ?_,
    functional_equation_sign n (e i) (he1 i) (g i) (hc i) h2,
    fun h => (central_zero n (e i) (he1 i) (g i) (hc i) h2 h).2⟩
  · rcases hε with rfl | rfl
    · exact Or.inr rfl
    · exact Or.inl (neg_neg 1)
  · rw [slash_W₂_eigenform n (e i) (he1 i) (g i) (hc i), h2]
    congr 1
    ring
  · unfold Λtwo
    have := CuspForm.differentiable_Λ (kpos n) (g i)
    fun_prop

/-! ## Weight 14: a forced central zero, by the kernel -/

/-- `heckeTr 12 2 = 0`, by the kernel on the 24 points of norm 8. -/
theorem heckeTr_twelve_two : heckeTr 12 2 = 0 := by
  rw [heckeTr_eq_box 12 2 2 (by norm_num) (by norm_num)]
  decide +kernel

theorem I_zpow_fourteen : Complex.I ^ (((12 : ℕ) : ℤ) + 2) = -1 := by
  rw [show (((12 : ℕ) : ℤ) + 2) = ((14 : ℕ) : ℤ) by norm_num, zpow_natCast,
    show (14 : ℕ) = 2 * 7 by rfl, pow_mul, Complex.I_sq]
  norm_num

/-- **A forced central zero at weight 14.** The link at `n = 12` has two forms (`invDim 12 = 2`), each with
`a(2) = ∓64`, and `heckeTr 12 2 = 0` (kernel), so one has `w = +1`: `a(2) = −64`, `g ∣ W₂ = 64 g`, root number
`i^14 · 1 = −1`, `Λ₂(14 − s) = −Λ₂(s)`, and `L(g, 7) = 0` (LMFDB `2.14.a.a`: Fricke sign `+1`, analytic rank 1). -/
theorem weight_fourteen_central_zero :
    ∃ g : CuspForm (Gamma0 2) (((12 : ℕ) : ℤ) + 2), IsNormalizedEigenformWt (((12 : ℕ) : ℤ) + 2) 2 g ∧
      (qExpansion 1 g).coeff 2 = -64 ∧ (⇑g ∣[((12 : ℕ) : ℤ) + 2] W₂) = (64 : ℂ) • ⇑g ∧
      (∀ s : ℂ, Λtwo g (14 - s) = -Λtwo g s) ∧ ModularForm.L (kpos 12) g 7 = 0 := by
  obtain ⟨e, g, hN, htr, hi⟩ := eichler_link_root_number 12 (by norm_num)
  have h12 : invDim 12 = 2 := invDim_checks.2.2.2.1
  choose w hw hρ ha hW hdiff hFE hzero using hi
  have hsum := htr 2
  rw [heckeTr_twelve_two] at hsum
  have hex : ∃ i, w i = 1 := by
    by_contra hne
    push Not at hne
    have hneg : ∀ i, w i = -1 := fun i => (hw i).resolve_left (hne i)
    have hs : ∑ i, (qExpansion 1 (g i)).coeff 2 = ∑ _i : Fin (invDim 12), (64 : ℂ) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [ha i, hneg i]
      norm_num
    rw [hs, Finset.sum_const, Finset.card_univ, Fintype.card_fin, h12] at hsum
    norm_num at hsum
  obtain ⟨i, hi1⟩ := hex
  refine ⟨g i, hN i, ?_, ?_, fun s => ?_, ?_⟩
  · rw [ha i, hi1]
    norm_num
  · rw [hW i, hi1]
    norm_num
  · have h := hFE i s
    rw [hi1, I_zpow_fourteen] at h
    convert h using 2
    · push_cast
      ring
    · ring
  · have h := hzero i (by rw [hi1, I_zpow_fourteen]; ring)
    convert h using 2
    push_cast
    norm_num

end RH.EichlerW2

#print axioms RH.EichlerW2.ρ_piH_fvec
#print axioms RH.EichlerW2.eigenval_two_mul
#print axioms RH.EichlerW2.slash_W₂_eigenform
#print axioms RH.EichlerW2.eichler_link_fricke
#print axioms RH.EichlerW2.slash_S_two_mul
#print axioms RH.EichlerW2.symm_Λ_eigenform
#print axioms RH.EichlerW2.functional_equation_eigenform
#print axioms RH.EichlerW2.functional_equation_sign
#print axioms RH.EichlerW2.central_zero
#print axioms RH.EichlerW2.eichler_link_root_number
#print axioms RH.EichlerW2.heckeTr_twelve_two
#print axioms RH.EichlerW2.weight_fourteen_central_zero
