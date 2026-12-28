import Vendor.Whole.Dec27.CMTorus.HodgeRing
import Lib.Shimura.Uniformisation.LieExponential

/-!
# The divisor classes of `Eⁿ` are grh-compact's Riemann forms

grh-compact's complex abelian varieties (`Lib/Shimura/Uniformisation/LieExponential.lean`) carry their line bundles as
Appell–Humbert data `(B, χ)` on `V/L`: a form `B : RealComplexForm V`, real-linear in the first variable and complex-linear
in the second, with `Re B` symmetric, and a semicharacter `χ` (`IsAppellHumbert`). The class of the bundle is the Riemann
form `E(u, v) = Im(B(u, v) − B(v, u))/2π` (`RealComplexForm.riemannForm`), and `Uniformisation.appell_humbert` reads a
projective embedding of `V/L` as such a datum with `E` positive.

For `Eⁿ_τ = ℂⁿ/(ℤτ + ℤ)ⁿ` the lattice basis is `τeᵢ, eᵢ` (`latBasis`), with dual coordinates `dxᵢ, dyᵢ`. The class of `B`
is the 2-form `riemannClass B = Σ_{a,b} ½ E(ℓ_a, ℓ_b) dξ_a ∧ dξ_b` in the ring `Λ n` of `HodgeRing`.

* `Re B` symmetric makes `E` invariant under `i` (`riemannForm_I_smul`), and then
  `riemannClass B = Σᵢⱼ ¼ E(eᵢ, eⱼ) Sᵢⱼ + ½ Im τ · E(ieᵢ, eⱼ) Dᵢⱼ` (`riemannClass_eq`), so it has type `(1,1)`
  (`riemannClass_mem_Hpq`).
* A semicharacter forces `E` to be integral on `L` (`riemannForm_int_of_isAppellHumbert`), so the class of every
  Appell–Humbert datum on `Eⁿ_τ` is a Hodge class (`riemannClass_mem_Hdg_of_isAppellHumbert`).
* Conversely, the Hermitian pair `(u, v) ↦ w ūₖvₗ + w̄ ūₗvₖ` has class `(Im w/2π) Sₖₗ − (Im τ Re w/π) Dₖₗ`
  (`riemannClass_hermPair`), so every `Dₖₗ` and `Sₖₗ` is the class of a form, and the class map is additive. At a CM
  shape the rational `Dₖₗ, Sₖₗ` span the Hodge classes of degree 2, so these are exactly the rational classes of forms
  with `Re B` symmetric (`Hdg_one_eq_formClasses`): Lefschetz `(1,1)` on `Eⁿ_τ` in Appell–Humbert form.
* With `HodgeRing.hodge_classes_generated_by_divisors`: at a CM shape every Hodge class of `Eⁿ` is a rational
  combination of products of classes of grh-compact's line bundles (`hodge_classes_generated_by_line_bundles`).
-/

namespace RH.CMTorus.HodgeRing

attribute [-instance] Classical.decEq Classical.propDecidable

open ExteriorAlgebra Complex

open scoped Real

variable (n : ℕ)

/-- The lattice basis of `Eⁿ_τ = ℂⁿ/(ℤτ + ℤ)ⁿ`: `τ eᵢ` in the direction `xᵢ`, then `eᵢ` in the direction `yᵢ`. -/
noncomputable def latBasis (τ : ℂ) : Fin (n + n) → (Fin n → ℂ) :=
  Fin.append (fun i => τ • Pi.single i 1) (fun i => Pi.single i 1)

@[simp] theorem latBasis_castAdd (τ : ℂ) (i : Fin n) : latBasis n τ (Fin.castAdd n i) = τ • Pi.single i 1 := by
  rw [latBasis, Fin.append_left]

@[simp] theorem latBasis_natAdd (τ : ℂ) (i : Fin n) : latBasis n τ (Fin.natAdd n i) = Pi.single i 1 := by
  rw [latBasis, Fin.append_right]

/-- **The class of a form `B` on `Eⁿ_τ`**: its Riemann form read in the coordinates `dx, dy`. -/
noncomputable def riemannClass (τ : ℂ) (B : RealComplexForm (Fin n → ℂ)) : Λ n :=
  ∑ a, ∑ b, ((B.riemannForm (latBasis n τ a) (latBasis n τ b) : ℂ) / 2) • (ι ℂ (bas n a) * ι ℂ (bas n b))

variable {n}

theorem riemannForm_anti (B : RealComplexForm (Fin n → ℂ)) (u v : Fin n → ℂ) :
    B.riemannForm v u = -B.riemannForm u v := by
  rw [riemannForm_def, riemannForm_def, ← neg_div, ← Complex.neg_im, neg_sub]

/-- **`Re B` symmetric makes the Riemann form invariant under `i`.** -/
theorem riemannForm_I_smul (B : RealComplexForm (Fin n → ℂ)) (hB : ∀ u v, (B u v).re = (B v u).re)
    (u v : Fin n → ℂ) : B.riemannForm (I • u) (I • v) = B.riemannForm u v := by
  rw [riemannForm_def, riemannForm_def, (B (I • u)).map_smul, (B (I • v)).map_smul]
  congr 1
  simp only [smul_eq_mul, Complex.sub_im, Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_add]
  rw [hB (I • u) v, hB (I • v) u, (B v).map_smul, (B u).map_smul]
  simp only [smul_eq_mul, Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_sub]
  ring

theorem riemannForm_I_left (B : RealComplexForm (Fin n → ℂ)) (hB : ∀ u v, (B u v).re = (B v u).re)
    (u v : Fin n → ℂ) : B.riemannForm u (I • v) = -B.riemannForm (I • u) v := by
  have h := riemannForm_I_smul B hB (I • u) v
  rw [smul_smul, Complex.I_mul_I, neg_one_smul, LinearMap.BilinForm.neg_left] at h
  linarith

theorem smul_eq_re_im (z : ℂ) (u : Fin n → ℂ) : z • u = z.re • u + z.im • (I • u) := by
  funext k
  simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, Complex.real_smul]
  conv_lhs => rw [← Complex.re_add_im z]
  ring

/-- `P_{ij} = E(eᵢ, eⱼ)`. -/
noncomputable def Pm (B : RealComplexForm (Fin n → ℂ)) (i j : Fin n) : ℝ :=
  B.riemannForm (Pi.single i 1) (Pi.single j 1)

/-- `Q_{ij} = E(ieᵢ, eⱼ)`. -/
noncomputable def Qm (B : RealComplexForm (Fin n → ℂ)) (i j : Fin n) : ℝ :=
  B.riemannForm (I • Pi.single i 1) (Pi.single j 1)

section Values

variable (B : RealComplexForm (Fin n → ℂ)) (hB : ∀ u v, (B u v).re = (B v u).re) (τ : ℂ) (i j : Fin n)
include hB

theorem E_xx : B.riemannForm (τ • Pi.single i 1) (τ • Pi.single j 1) = (τ.re ^ 2 + τ.im ^ 2) * Pm B i j := by
  rw [smul_eq_re_im τ (Pi.single i 1), smul_eq_re_im τ (Pi.single j 1)]
  simp only [LinearMap.BilinForm.add_left, LinearMap.BilinForm.add_right, LinearMap.BilinForm.smul_left,
    LinearMap.BilinForm.smul_right]
  rw [riemannForm_I_smul B hB, riemannForm_I_left B hB]
  simp only [Pm]
  ring

omit hB in
theorem E_xy : B.riemannForm (τ • Pi.single i 1) (Pi.single j 1) = τ.re * Pm B i j + τ.im * Qm B i j := by
  rw [smul_eq_re_im τ (Pi.single i 1)]
  simp only [LinearMap.BilinForm.add_left, LinearMap.BilinForm.smul_left, Pm, Qm]

theorem E_yx : B.riemannForm (Pi.single i 1) (τ • Pi.single j 1) = τ.re * Pm B i j - τ.im * Qm B i j := by
  rw [smul_eq_re_im τ (Pi.single j 1)]
  simp only [LinearMap.BilinForm.add_right, LinearMap.BilinForm.smul_right]
  rw [riemannForm_I_left B hB]
  simp only [Pm, Qm]
  ring

end Values

/-- **The class of `B` in the classes `S` and `D`**: `riemannClass B = Σᵢⱼ ¼ Pᵢⱼ Sᵢⱼ + ½ Im τ Qᵢⱼ Dᵢⱼ`. -/
theorem riemannClass_eq (B : RealComplexForm (Fin n → ℂ)) (hB : ∀ u v, (B u v).re = (B v u).re) (τ : ℂ) :
    riemannClass n τ B = ∑ i, ∑ j, (((Pm B i j : ℂ) / 4) • Sc n (τ + starRingEnd ℂ τ) (τ * starRingEnd ℂ τ) i j +
      ((τ.im * Qm B i j : ℂ) / 2) • Dc n i j) := by
  rw [riemannClass]
  simp only [Fin.sum_univ_add, latBasis_castAdd, latBasis_natAdd, E_xx B hB, E_xy B, E_yx B hB]
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have ht : τ + starRingEnd ℂ τ = ((2 * τ.re : ℝ) : ℂ) := by
    apply Complex.ext <;> simp; ring
  have hd : τ * starRingEnd ℂ τ = ((τ.re ^ 2 + τ.im ^ 2 : ℝ) : ℂ) := by
    rw [Complex.mul_conj, Complex.normSq_apply]; push_cast; ring
  rw [ht, hd]
  simp only [Sc, Dc, α, β, Pm]
  push_cast
  module

/-- **The class of a form with `Re B` symmetric has type `(1,1)`.** -/
theorem riemannClass_mem_Hpq (B : RealComplexForm (Fin n → ℂ)) (hB : ∀ u v, (B u v).re = (B v u).re) {τ : ℂ}
    (hτ : τ.im ≠ 0) : riemannClass n τ B ∈ Hpq n τ 1 1 := by
  rw [riemannClass_eq B hB τ]
  exact Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ =>
    Submodule.add_mem _ (Submodule.smul_mem _ _ (Sc_mem_Hpq n τ i j)) (Submodule.smul_mem _ _ (Dc_mem_Hpq n hτ i j))

/-- **A Riemann form rational on the lattice has a rational class.** -/
theorem riemannClass_mem_ratH (B : RealComplexForm (Fin n → ℂ)) (τ : ℂ)
    (hq : ∀ a b, ∃ q : ℚ, B.riemannForm (latBasis n τ a) (latBasis n τ b) = q) : riemannClass n τ B ∈ RatH n 2 := by
  refine Submodule.sum_mem _ fun a _ => Submodule.sum_mem _ fun b _ => ?_
  obtain ⟨q, hq⟩ := hq a b
  rw [hq, show (((q : ℝ) : ℂ) / 2) = ((q / 2 : ℚ) : ℂ) by push_cast; ring, Rat.cast_smul_eq_qsmul]
  exact Submodule.smul_mem _ _ (prod_bas_mem n a b)

/-- The lattice `(ℤτ + ℤ)ⁿ`. -/
noncomputable def lat (τ : ℂ) : Submodule ℤ (Fin n → ℂ) := Submodule.span ℤ (Set.range (latBasis n τ))

/-- **A semicharacter forces the Riemann form to be integral on the lattice**: `χ(l + m) = χ(m + l)` gives
`exp(πi E(m, l)) = exp(πi E(l, m)) = exp(−πi E(m, l))`. -/
theorem riemannForm_int_of_isAppellHumbert {V : Type} [FinComplexSpace V] {L : Submodule ℤ V} (B : LatticeForm L)
    (χ : V → ℂ) [h : IsAppellHumbert B χ] {l m : V} (hl : l ∈ L) (hm : m ∈ L) :
    ∃ k : ℤ, B.riemannForm m l = k := by
  have h1 := h.semicharacter l hl m hm
  have h2 := h.semicharacter m hm l hl
  rw [add_comm] at h2
  have hχl : χ l ≠ 0 := fun h0 => by simpa [h0] using h.norm_eq_one l hl
  have hχm : χ m ≠ 0 := fun h0 => by simpa [h0] using h.norm_eq_one m hm
  have h3 : Complex.exp (π * I * B.riemannForm m l) = Complex.exp (π * I * B.riemannForm l m) := by
    have := h1.symm.trans h2
    rw [mul_comm (χ m) (χ l)] at this
    exact mul_left_cancel₀ (mul_ne_zero hχl hχm) this
  have hanti : B.riemannForm l m = -B.riemannForm m l := by
    rw [riemannForm_def, riemannForm_def, ← neg_div, ← Complex.neg_im, neg_sub]
  rw [hanti] at h3
  have h4 : Complex.exp (2 * π * I * B.riemannForm m l) = 1 := by
    have e1 : (2 * π * I * B.riemannForm m l : ℂ) = π * I * B.riemannForm m l - π * I * ((-B.riemannForm m l : ℝ) : ℂ) := by
      push_cast; ring
    rw [e1, Complex.exp_sub, h3, div_self (Complex.exp_ne_zero _)]
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.1 h4
  refine ⟨k, ?_⟩
  have hπ : (2 * π * I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have : ((B.riemannForm m l : ℝ) : ℂ) = (k : ℂ) := by
    have := hk.trans (mul_comm _ _)
    exact mul_left_cancel₀ hπ (by rw [← this])
  exact_mod_cast this

/-- **The class of every Appell–Humbert datum on `Eⁿ_τ` is a Hodge class**, in grh-compact's sense of a line bundle on
`V/L`: `Re B` symmetric and a semicharacter `χ` of `E` on `L = (ℤτ + ℤ)ⁿ`. -/
theorem riemannClass_mem_Hdg_of_isAppellHumbert {τ : ℂ} (hτ : τ.im ≠ 0) (B : LatticeForm (lat (n := n) τ))
    (χ : (Fin n → ℂ) → ℂ) [h : IsAppellHumbert B χ] : riemannClass n τ B ∈ Hdg n τ 1 := by
  refine ⟨riemannClass_mem_ratH B τ fun a b => ?_, riemannClass_mem_Hpq B h.re_symm hτ⟩
  obtain ⟨k, hk⟩ := riemannForm_int_of_isAppellHumbert B χ (Submodule.subset_span ⟨b, rfl⟩)
    (Submodule.subset_span ⟨a, rfl⟩)
  exact ⟨k, by rw [hk]; push_cast; rfl⟩

/-! ## The converse at a CM shape: every Hodge class of degree 2 is the class of a form -/

theorem Dc_symm (i j : Fin n) : Dc n j i = Dc n i j := by
  rw [Dc, Dc, ι_swap n (α n j) (β n i), ι_swap n (β n j) (α n i)]
  abel

theorem Sc_anti (t d : ℂ) (i j : Fin n) : Sc n t d j i = -Sc n t d i j := by
  simp only [Sc]
  rw [ι_swap n (α n j) (α n i), ι_swap n (α n j) (β n i), ι_swap n (β n j) (α n i), ι_swap n (β n j) (β n i)]
  module

/-- The Hermitian form `(u, v) ↦ w ūₖ vₗ + w̄ ūₗ vₖ`. -/
noncomputable def hermPair (k l : Fin n) (w : ℂ) : RealComplexForm (Fin n → ℂ) :=
  ((Complex.conjCLE.toContinuousLinearMap).comp (ContinuousLinearMap.proj (R := ℝ) k)).smulRight
      (w • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) l) +
    ((Complex.conjCLE.toContinuousLinearMap).comp (ContinuousLinearMap.proj (R := ℝ) l)).smulRight
      ((starRingEnd ℂ w) • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) k)

theorem hermPair_apply (k l : Fin n) (w : ℂ) (u v : Fin n → ℂ) :
    hermPair k l w u v = starRingEnd ℂ (u k) * (w * v l) + starRingEnd ℂ (u l) * (starRingEnd ℂ w * v k) := by
  simp [hermPair]

theorem hermPair_re_symm (k l : Fin n) (w : ℂ) (u v : Fin n → ℂ) :
    (hermPair k l w u v).re = (hermPair k l w v u).re := by
  have : hermPair k l w v u = starRingEnd ℂ (hermPair k l w u v) := by
    simp only [hermPair_apply, map_add, map_mul, Complex.conj_conj]
    ring
  rw [this, Complex.conj_re]

/-- The Kronecker delta, as a real number. -/
noncomputable def dl (a b : Fin n) : ℝ := (Pi.single a (1 : ℝ) : Fin n → ℝ) b

theorem single_eq_dl (a b : Fin n) : (Pi.single a (1 : ℂ) : Fin n → ℂ) b = (dl a b : ℂ) := by
  simp only [dl, Pi.single_apply]
  split_ifs <;> simp

theorem Pm_hermPair (k l : Fin n) (w : ℂ) (i j : Fin n) :
    Pm (hermPair k l w) i j = w.im / π * (dl i k * dl j l - dl i l * dl j k) := by
  have hπ : (π : ℝ) ≠ 0 := Real.pi_ne_zero
  have e : hermPair k l w (Pi.single i 1) (Pi.single j 1) - hermPair k l w (Pi.single j 1) (Pi.single i 1) =
      (w - starRingEnd ℂ w) * ((dl i k * dl j l - dl i l * dl j k : ℝ) : ℂ) := by
    simp only [hermPair_apply, single_eq_dl, Complex.conj_ofReal]
    push_cast
    ring
  rw [Pm, riemannForm_def, e, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add,
    Complex.sub_im, Complex.conj_im]
  field_simp
  ring

theorem Qm_hermPair (k l : Fin n) (w : ℂ) (i j : Fin n) :
    Qm (hermPair k l w) i j = -(w.re / π) * (dl i k * dl j l + dl i l * dl j k) := by
  have hπ : (π : ℝ) ≠ 0 := Real.pi_ne_zero
  have hI : ∀ a b : Fin n, (I • (Pi.single a (1 : ℂ) : Fin n → ℂ)) b = I * (dl a b : ℂ) := by
    intro a b
    rw [Pi.smul_apply, smul_eq_mul, single_eq_dl]
  have e : hermPair k l w (I • Pi.single i 1) (Pi.single j 1) - hermPair k l w (Pi.single j 1) (I • Pi.single i 1) =
      (-I * (w + starRingEnd ℂ w)) * ((dl i k * dl j l + dl i l * dl j k : ℝ) : ℂ) := by
    simp only [hermPair_apply, single_eq_dl, hI, map_mul, Complex.conj_ofReal, Complex.conj_I]
    push_cast
    ring
  rw [Qm, riemannForm_def, e, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add]
  simp only [Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im, Complex.add_re,
    Complex.add_im, Complex.conj_re, Complex.conj_im]
  field_simp
  ring

theorem sum_dl (k l : Fin n) (X : Fin n → Fin n → Λ n) :
    ∑ i, ∑ j, ((dl i k * dl j l : ℝ) : ℂ) • X i j = X k l := by
  simp [dl, Pi.single_apply, ite_smul]

/-- **The class of a Hermitian pair**: `riemannClass (hermPair k l w) = (Im w/2π) Sₖₗ − (Im τ · Re w/π) Dₖₗ`. -/
theorem riemannClass_hermPair (τ : ℂ) (k l : Fin n) (w : ℂ) :
    riemannClass n τ (hermPair k l w) =
      ((w.im / (2 * π) : ℝ) : ℂ) • Sc n (τ + starRingEnd ℂ τ) (τ * starRingEnd ℂ τ) k l -
        ((τ.im * w.re / π : ℝ) : ℂ) • Dc n k l := by
  rw [riemannClass_eq _ (hermPair_re_symm k l w)]
  set S := Sc n (τ + starRingEnd ℂ τ) (τ * starRingEnd ℂ τ)
  have key : ∀ i j, ((Pm (hermPair k l w) i j : ℂ) / 4) • S i j +
      ((τ.im * Qm (hermPair k l w) i j : ℂ) / 2) • Dc n i j =
      ((w.im / (4 * π) : ℝ) : ℂ) • (((dl i k * dl j l : ℝ) : ℂ) • S i j) -
        ((w.im / (4 * π) : ℝ) : ℂ) • (((dl i l * dl j k : ℝ) : ℂ) • S i j) -
        ((τ.im * w.re / (2 * π) : ℝ) : ℂ) • (((dl i k * dl j l : ℝ) : ℂ) • Dc n i j) -
        ((τ.im * w.re / (2 * π) : ℝ) : ℂ) • (((dl i l * dl j k : ℝ) : ℂ) • Dc n i j) := by
    intro i j
    rw [Pm_hermPair, Qm_hermPair]
    push_cast
    module
  rw [Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => key i j]
  simp only [Finset.sum_sub_distrib, ← Finset.smul_sum, sum_dl]
  have hS : S l k = -S k l := Sc_anti _ _ k l
  rw [hS, Dc_symm]
  push_cast
  module

/-- **`Dₖₗ` is the class of a Hermitian pair.** -/
theorem riemannClass_hermPair_D {τ : ℂ} (hτ : τ.im ≠ 0) (k l : Fin n) :
    riemannClass n τ (hermPair k l ((-(π / τ.im) : ℝ) : ℂ)) = Dc n k l := by
  rw [riemannClass_hermPair, Complex.ofReal_im, Complex.ofReal_re]
  have h : (τ.im * -(π / τ.im) / π : ℝ) = -1 := by
    field_simp
  rw [h]
  simp

/-- **`Sₖₗ` is the class of a Hermitian pair.** -/
theorem riemannClass_hermPair_S (τ : ℂ) (k l : Fin n) :
    riemannClass n τ (hermPair k l (((2 * π : ℝ) : ℂ) * I)) = Sc n (τ + starRingEnd ℂ τ) (τ * starRingEnd ℂ τ) k l := by
  rw [riemannClass_hermPair]
  have h1 : ((((2 * π : ℝ) : ℂ) * I).im / (2 * π) : ℝ) = 1 := by
    simp [Real.pi_ne_zero]
  have h2 : (((2 * π : ℝ) : ℂ) * I).re = 0 := by simp
  rw [h1, h2]
  simp

theorem riemannClass_add (τ : ℂ) (B₁ B₂ : RealComplexForm (Fin n → ℂ)) :
    riemannClass n τ (B₁ + B₂) = riemannClass n τ B₁ + riemannClass n τ B₂ := by
  simp only [riemannClass, map_add, LinearMap.add_apply, Complex.ofReal_add, add_div, add_smul,
    Finset.sum_add_distrib]

theorem riemannClass_smul (τ : ℂ) (r : ℝ) (B : RealComplexForm (Fin n → ℂ)) :
    riemannClass n τ (r • B) = (r : ℂ) • riemannClass n τ B := by
  have h : ∀ u v, (r • B).riemannForm u v = r * B.riemannForm u v := by
    intro u v
    rw [riemannForm_def, riemannForm_def]
    simp only [FunLike.coe_smul, Pi.smul_apply, ← smul_sub, Complex.smul_im, smul_eq_mul]
    ring
  simp only [riemannClass, h, Finset.smul_sum, smul_smul]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  push_cast
  ring_nf

theorem riemannClass_zero (τ : ℂ) : riemannClass n τ (0 : RealComplexForm (Fin n → ℂ)) = 0 := by
  simp [riemannClass]

/-- The rational classes of forms with `Re B` symmetric: grh-compact's line-bundle classes on `Eⁿ_τ`. -/
def formClasses (τ : ℂ) : Set (Λ n) :=
  {x | x ∈ RatH n 2 ∧ ∃ B : RealComplexForm (Fin n → ℂ), (∀ u v, (B u v).re = (B v u).re) ∧ riemannClass n τ B = x}

theorem formClasses_subset_Hdg {τ : ℂ} (hτ : τ.im ≠ 0) : formClasses τ ⊆ Hdg n τ 1 := by
  rintro x ⟨hx, B, hB, rfl⟩
  exact ⟨hx, riemannClass_mem_Hpq B hB hτ⟩

/-- **At a CM shape every Hodge class of degree 2 is the class of a single form with `Re B` symmetric.** -/
theorem Hdg_one_subset_formClasses {τ : ℂ} (hτ : τ.im ≠ 0) (hcm : RH.CMTorus.HodgeLocus.IsCM τ) :
    Hdg n τ 1 ⊆ formClasses τ := by
  intro x hx
  refine ⟨hx.1, ?_⟩
  let T : Set (Λ n) := Set.range (fun ij : Fin n × Fin n => Dc n ij.1 ij.2) ∪
    Set.range (fun ij : Fin n × Fin n => Sc n (τ + starRingEnd ℂ τ) (τ * starRingEnd ℂ τ) ij.1 ij.2)
  have hT : T ⊆ RatH n 2 := by
    obtain ⟨t, d, ht, hd⟩ := cm_trace_norm hτ hcm
    rintro _ (⟨ij, rfl⟩ | ⟨ij, rfl⟩)
    · exact Dc_mem_ratH n ij.1 ij.2
    · simp only
      rw [ht, hd]
      exact Sc_mem_ratH n t d ij.1 ij.2
  have hxT : x ∈ Submodule.span ℂ T := by
    have h1 : x ∈ Submodule.span ℂ (H11 n τ) := by simpa using Hpq_le_pow n τ 1 hx.2
    refine (Submodule.span_le.2 ?_) h1
    rintro _ ⟨ij, rfl⟩
    show ι ℂ (e n τ ij.1) * ι ℂ (eb n τ ij.2) ∈ Submodule.span ℂ T
    have e1 : ι ℂ (e n τ ij.1) * ι ℂ (eb n τ ij.2) =
        (1 / 2 : ℂ) • Sc n (τ + starRingEnd ℂ τ) (τ * starRingEnd ℂ τ) ij.1 ij.2 +
          ((τ - starRingEnd ℂ τ) / 2) • Dc n ij.1 ij.2 := by
      have hD : ((τ - starRingEnd ℂ τ) / 2) • Dc n ij.1 ij.2 =
          (1 / 2 : ℂ) • ((τ - starRingEnd ℂ τ) • Dc n ij.1 ij.2) := by
        rw [smul_smul]; congr 1; ring
      rw [hD, ← sum_pair, ← diff_pair]
      module
    rw [e1]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (Or.inr ⟨ij, rfl⟩)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (Or.inl ⟨ij, rfl⟩)))
  have hq := descent n 2 hT hxT hx.1
  clear hxT hx
  induction hq using Submodule.span_induction with
  | mem y hy =>
    rcases hy with ⟨ij, rfl⟩ | ⟨ij, rfl⟩
    · exact ⟨_, hermPair_re_symm _ _ _, riemannClass_hermPair_D hτ ij.1 ij.2⟩
    · exact ⟨_, hermPair_re_symm _ _ _, riemannClass_hermPair_S τ ij.1 ij.2⟩
  | zero => exact ⟨0, fun _ _ => rfl, riemannClass_zero τ⟩
  | add y z _ _ hy hz =>
    obtain ⟨B₁, h₁, e₁⟩ := hy
    obtain ⟨B₂, h₂, e₂⟩ := hz
    refine ⟨B₁ + B₂, fun u v => ?_, by rw [riemannClass_add, e₁, e₂]⟩
    simp only [add_apply, Complex.add_re, h₁ u v, h₂ u v]
  | smul q y _ hy =>
    obtain ⟨B, h, e⟩ := hy
    refine ⟨(q : ℝ) • B, fun u v => ?_, ?_⟩
    · simp only [FunLike.coe_smul, Pi.smul_apply, Complex.smul_re, h u v]
    · rw [riemannClass_smul, e, ← Rat.cast_smul_eq_qsmul ℂ]
      push_cast
      rfl

/-- **At a CM shape the Hodge classes of degree 2 are exactly the line-bundle classes.** -/
theorem Hdg_one_eq_formClasses {τ : ℂ} (hτ : τ.im ≠ 0) (hcm : RH.CMTorus.HodgeLocus.IsCM τ) :
    Hdg n τ 1 = formClasses τ :=
  Set.Subset.antisymm (Hdg_one_subset_formClasses hτ hcm) (formClasses_subset_Hdg hτ)

/-- **On `Eⁿ` at a CM shape every Hodge class is a rational combination of products of classes of line bundles**, the
line bundles of grh-compact's Appell–Humbert theory. -/
theorem hodge_classes_generated_by_line_bundles {τ : ℂ} (hτ : τ.im ≠ 0) (hcm : RH.CMTorus.HodgeLocus.IsCM τ)
    (p : ℕ) : Hdg n τ p ⊆ (Submodule.span ℚ (formClasses (n := n) τ) ^ p : Submodule ℚ (Λ n)) := by
  rw [← Hdg_one_eq_formClasses hτ hcm]
  exact hodge_classes_generated_by_divisors n hτ hcm p

end RH.CMTorus.HodgeRing
