import Mathlib
import Definitions.Def_RH_Rung_EisensteinPoint

/-!
# Hecke's spaces `M(λ, k, γ)` and his dimension theorem

For `λ > 0`, a real weight `k` and a sign `γ`, Hecke's space is the functions `f` on the upper half-plane that are
holomorphic, have period `λ`, satisfy `f(−1/τ) = γ (τ/i)^k f(τ)`, and grow at most like a power of `1/Im τ`
(`IsHeckeForm`, `heckeSpace`). By Hecke's correspondence these are the Dirichlet series `Σ aₙ n^{-s}` whose completion
`(2π/λ)^{-s} Γ(s) φ(s)` satisfies `Φ(k − s) = γ Φ(s)`.

Stated here as propositions, the four parts of Hecke's theorem (`HeckeDimensionTheorem`):
`InfiniteAboveCusp` (`λ > 2`), `FiniteAtCusp` (`λ = 2`), `FiniteOnLadder` (`λ = 2 cos(π/q)`), `VanishOffLadder`
(`0 < λ < 2` otherwise).

Proved here: `heckeSpace` is a subspace; products add weights and multiply signs (`IsHeckeForm.mul`); a period `λ` is a
period `nλ` (`IsHeckeForm.nsmul_period`); Jacobi's theta function lies in `M(2, 1/2, 1)` and does not vanish at `2i`
(`thetaFn_mem`, `thetaFn_twoI_ne_zero`), so `M(2, m/2, 1) ≠ 0` for every natural `m` (`heckeSpace_two_ne_bot`), and
`M(2n, m/2, 1) ≠ 0` for every `n ≥ 1` (`heckeSpace_even_ne_bot`).

On the proof path: with `RH.EisensteinPoint.heckeWidth_sq`, `λ² = ladderS q` on the ladder, so `λ = 2` is the ladder's
limit `4`. The theorem says a single functional equation determines its Dirichlet series only on the rungs and at the
cusp; above the cusp (in particular at a level such as 167, `λ² = 167`) it does not, and the line has to come from the
arithmetic.
-/

set_option autoImplicit false

open Complex UpperHalfPlane

namespace RH.HeckeDimension

/-- `f` is a Hecke form of signature `(λ, k, γ)`. -/
structure IsHeckeForm (lam k : ℝ) (γ : ℂ) (f : ℍ → ℂ) : Prop where
  holo : DifferentiableOn ℂ (f ∘ UpperHalfPlane.ofComplex) {z : ℂ | 0 < z.im}
  periodic : ∀ τ : ℍ, f (lam +ᵥ τ) = f τ
  inversion : ∀ τ : ℍ, f (ModularGroup.S • τ) = γ * (-Complex.I * (τ : ℂ)) ^ (k : ℂ) * f τ
  growth : ∃ C : ℝ, ∃ n : ℕ, ∀ τ : ℍ, ‖f τ‖ ≤ C * (1 + (τ.im⁻¹) ^ n)

/-- A growth bound with exponent `n` gives one with any larger exponent and a non-negative constant. -/
theorem growth_mono {f : ℍ → ℂ} {C : ℝ} {n N : ℕ} (hnN : n ≤ N)
    (h : ∀ τ : ℍ, ‖f τ‖ ≤ C * (1 + (τ.im⁻¹) ^ n)) :
    ∀ τ : ℍ, ‖f τ‖ ≤ (2 * |C|) * (1 + (τ.im⁻¹) ^ N) := by
  intro τ
  have hx : 0 < τ.im⁻¹ := inv_pos.mpr τ.im_pos
  have h2 : 0 ≤ (τ.im⁻¹) ^ N := pow_nonneg hx.le N
  have h3 : 0 ≤ (τ.im⁻¹) ^ n := pow_nonneg hx.le n
  have h1 : (τ.im⁻¹) ^ n ≤ 1 + (τ.im⁻¹) ^ N := by
    rcases le_total (τ.im⁻¹) 1 with h1 | h1
    · have := pow_le_one₀ (n := n) hx.le h1
      linarith
    · have := pow_le_pow_right₀ h1 hnN
      linarith
  have hC : C * (1 + (τ.im⁻¹) ^ n) ≤ |C| * (1 + (τ.im⁻¹) ^ n) :=
    mul_le_mul_of_nonneg_right (le_abs_self C) (by linarith)
  have hC2 : |C| * (1 + (τ.im⁻¹) ^ n) ≤ |C| * (2 * (1 + (τ.im⁻¹) ^ N)) :=
    mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg C)
  calc ‖f τ‖ ≤ C * (1 + (τ.im⁻¹) ^ n) := h τ
    _ ≤ |C| * (2 * (1 + (τ.im⁻¹) ^ N)) := hC.trans hC2
    _ = (2 * |C|) * (1 + (τ.im⁻¹) ^ N) := by ring

/-- **Hecke's space** `M(λ, k, γ)`. -/
def heckeSpace (lam k : ℝ) (γ : ℂ) : Submodule ℂ (ℍ → ℂ) where
  carrier := {f | IsHeckeForm lam k γ f}
  zero_mem' :=
    ⟨(differentiableOn_const (0 : ℂ)).congr fun _ _ => rfl, fun _ => rfl, fun _ => by simp,
      ⟨0, 0, fun _ => by simp⟩⟩
  add_mem' := by
    rintro f g hf hg
    obtain ⟨C₁, n₁, h₁⟩ := hf.growth
    obtain ⟨C₂, n₂, h₂⟩ := hg.growth
    refine ⟨(hf.holo.add hg.holo).congr fun _ _ => rfl, fun τ => ?_, fun τ => ?_,
      ⟨2 * |C₁| + 2 * |C₂|, max n₁ n₂, fun τ => ?_⟩⟩
    · simp only [Pi.add_apply, hf.periodic, hg.periodic]
    · simp only [Pi.add_apply, hf.inversion, hg.inversion]
      ring
    · have a := growth_mono (le_max_left n₁ n₂) h₁ τ
      have b := growth_mono (le_max_right n₁ n₂) h₂ τ
      calc ‖(f + g) τ‖ ≤ ‖f τ‖ + ‖g τ‖ := norm_add_le _ _
        _ ≤ (2 * |C₁| + 2 * |C₂|) * (1 + (τ.im⁻¹) ^ max n₁ n₂) := by linarith
  smul_mem' := by
    rintro c f hf
    obtain ⟨C, n, h⟩ := hf.growth
    refine ⟨(hf.holo.const_smul c).congr fun _ _ => rfl, fun τ => ?_, fun τ => ?_,
      ⟨‖c‖ * (2 * |C|), n, fun τ => ?_⟩⟩
    · simp only [Pi.smul_apply, hf.periodic]
    · simp only [Pi.smul_apply, hf.inversion, smul_eq_mul]
      ring
    · have a := growth_mono le_rfl h τ
      calc ‖(c • f) τ‖ = ‖c‖ * ‖f τ‖ := by simp
        _ ≤ ‖c‖ * ((2 * |C|) * (1 + (τ.im⁻¹) ^ n)) := mul_le_mul_of_nonneg_left a (norm_nonneg c)
        _ = ‖c‖ * (2 * |C|) * (1 + (τ.im⁻¹) ^ n) := by ring

theorem mem_heckeSpace {lam k : ℝ} {γ : ℂ} {f : ℍ → ℂ} : f ∈ heckeSpace lam k γ ↔ IsHeckeForm lam k γ f :=
  Iff.rfl

/-- `−iτ ≠ 0` on the upper half-plane. -/
theorem negI_mul_ne_zero (τ : ℍ) : -Complex.I * (τ : ℂ) ≠ 0 :=
  mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) τ.ne_zero

/-- **Products**: weights add and signs multiply. -/
theorem IsHeckeForm.mul {lam k k' : ℝ} {γ γ' : ℂ} {f g : ℍ → ℂ} (hf : IsHeckeForm lam k γ f)
    (hg : IsHeckeForm lam k' γ' g) : IsHeckeForm lam (k + k') (γ * γ') (f * g) := by
  obtain ⟨C₁, n₁, h₁⟩ := hf.growth
  obtain ⟨C₂, n₂, h₂⟩ := hg.growth
  refine ⟨(hf.holo.mul hg.holo).congr fun _ _ => rfl, fun τ => ?_, fun τ => ?_,
    ⟨2 * ((2 * |C₁|) * (2 * |C₂|)), (max n₁ n₂) * 2, fun τ => ?_⟩⟩
  · simp only [Pi.mul_apply, hf.periodic, hg.periodic]
  · simp only [Pi.mul_apply, hf.inversion, hg.inversion]
    have : (-Complex.I * (τ : ℂ)) ^ ((k + k' : ℝ) : ℂ) = (-Complex.I * (τ : ℂ)) ^ (k : ℂ) * (-Complex.I * (τ : ℂ)) ^ (k' : ℂ) := by
      rw [ofReal_add, cpow_add _ _ (negI_mul_ne_zero τ)]
    rw [this]
    ring
  · have a := growth_mono (le_max_left n₁ n₂) h₁ τ
    have b := growth_mono (le_max_right n₁ n₂) h₂ τ
    set X := (τ.im⁻¹) ^ max n₁ n₂ with hX
    have hX0 : 0 ≤ X := pow_nonneg (inv_pos.mpr τ.im_pos).le _
    have hsq : (τ.im⁻¹) ^ (max n₁ n₂ * 2) = X ^ 2 := by rw [hX, pow_mul]
    have hA : 0 ≤ 2 * |C₁| := by positivity
    have hB : 0 ≤ 2 * |C₂| := by positivity
    have h12 : (1 + X) * (1 + X) ≤ 2 * (1 + X ^ 2) := by nlinarith [sq_nonneg (X - 1)]
    calc ‖(f * g) τ‖ = ‖f τ‖ * ‖g τ‖ := by simp
      _ ≤ ((2 * |C₁|) * (1 + X)) * ((2 * |C₂|) * (1 + X)) :=
          mul_le_mul a b (norm_nonneg _) (mul_nonneg hA (by linarith))
      _ = ((2 * |C₁|) * (2 * |C₂|)) * ((1 + X) * (1 + X)) := by ring
      _ ≤ ((2 * |C₁|) * (2 * |C₂|)) * (2 * (1 + X ^ 2)) :=
          mul_le_mul_of_nonneg_left h12 (mul_nonneg hA hB)
      _ = 2 * ((2 * |C₁|) * (2 * |C₂|)) * (1 + (τ.im⁻¹) ^ (max n₁ n₂ * 2)) := by rw [hsq]; ring

/-- The constant `1` is a Hecke form of weight `0` and sign `1`, for every `λ`. -/
theorem isHeckeForm_one (lam : ℝ) : IsHeckeForm lam 0 1 (1 : ℍ → ℂ) :=
  ⟨(differentiableOn_const (1 : ℂ)).congr fun _ _ => rfl, fun _ => rfl, fun _ => by simp,
    ⟨1, 0, fun _ => by simp⟩⟩

/-- Powers: `fᵐ` has weight `m k` and sign `γᵐ`. -/
theorem IsHeckeForm.pow {lam k : ℝ} {γ : ℂ} {f : ℍ → ℂ} (hf : IsHeckeForm lam k γ f) (m : ℕ) :
    IsHeckeForm lam (m * k) (γ ^ m) (f ^ m) := by
  induction m with
  | zero => simpa using isHeckeForm_one lam
  | succ m ih =>
    have := ih.mul hf
    rw [pow_succ, pow_succ]
    convert this using 2
    push_cast
    ring

/-- **A period `λ` is a period `nλ`.** -/
theorem IsHeckeForm.nsmul_period {lam k : ℝ} {γ : ℂ} {f : ℍ → ℂ} (hf : IsHeckeForm lam k γ f) (n : ℕ) :
    IsHeckeForm (n * lam) k γ f := by
  refine ⟨hf.holo, fun τ => ?_, hf.inversion, hf.growth⟩
  induction n with
  | zero => simp
  | succ n ih =>
    have : ((n + 1 : ℕ) : ℝ) * lam = lam + n * lam := by push_cast; ring
    rw [this, add_vadd, hf.periodic, ih]

/-! ## Jacobi's theta function at the cusp `λ = 2` -/

/-- Jacobi's theta function on the upper half-plane. -/
noncomputable def thetaFn : ℍ → ℂ := fun τ => jacobiTheta (τ : ℂ)

/-- `‖θ(τ) − 1‖ ≤ 1/Im τ`. -/
theorem norm_thetaFn_sub_one_le (τ : ℍ) : ‖thetaFn τ - 1‖ ≤ τ.im⁻¹ := by
  have h := norm_jacobiTheta_sub_one_le (τ := (τ : ℂ)) τ.im_pos
  have hy : 0 < τ.im := τ.im_pos
  have hπ : 0 < Real.pi * τ.im := mul_pos Real.pi_pos hy
  set t := Real.exp (-Real.pi * τ.im) with ht
  have ht0 : 0 < t := Real.exp_pos _
  have ht1 : t < 1 := by
    have := Real.exp_lt_exp.mpr (show -Real.pi * τ.im < 0 by nlinarith)
    simpa [ht] using this
  -- `t (1 + π y) ≤ 1`, from `1 + x ≤ eˣ`
  have hexp : 1 + Real.pi * τ.im ≤ Real.exp (Real.pi * τ.im) := by
    linarith [Real.add_one_le_exp (Real.pi * τ.im)]
  have hprod : t * Real.exp (Real.pi * τ.im) = 1 := by
    rw [ht, ← Real.exp_add]
    simp
  have hkey : t * (Real.pi * τ.im) ≤ 1 - t := by nlinarith
  have hbound : 2 / (1 - t) * t ≤ τ.im⁻¹ := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith), ← div_eq_inv_mul, le_div_iff₀ hy]
    nlinarith [Real.pi_gt_three]
  have : ‖jacobiTheta (τ : ℂ) - 1‖ ≤ 2 / (1 - t) * t := by
    simpa [ht, UpperHalfPlane.coe_im] using h
  exact this.trans hbound

/-- **Jacobi's theta function is a Hecke form of signature `(2, 1/2, 1)`.** -/
theorem thetaFn_mem : IsHeckeForm 2 (1 / 2) 1 thetaFn := by
  refine ⟨?_, fun τ => ?_, fun τ => ?_, ⟨1, 1, fun τ => ?_⟩⟩
  · intro z hz
    have hz' : 0 < z.im := hz
    refine (differentiableAt_jacobiTheta hz').differentiableWithinAt.congr (fun w hw => ?_) ?_
    · simp [thetaFn, Function.comp, UpperHalfPlane.ofComplex_apply_of_im_pos (show 0 < w.im from hw)]
    · simp [thetaFn, Function.comp, UpperHalfPlane.ofComplex_apply_of_im_pos hz']
  · simp only [thetaFn, UpperHalfPlane.coe_vadd]
    exact_mod_cast jacobiTheta_two_add (τ : ℂ)
  · have h := jacobiTheta_S_smul τ
    simp only [thetaFn, one_mul]
    rw [h]
    congr 2
    norm_num
  · have h := norm_thetaFn_sub_one_le τ
    have : ‖thetaFn τ‖ ≤ ‖thetaFn τ - 1‖ + 1 := by
      simpa using norm_add_le (thetaFn τ - 1) 1
    simp only [pow_one, one_mul]
    linarith

/-- The point `2i`. -/
noncomputable def twoI : ℍ := ⟨2 * Complex.I, by simp⟩

/-- `θ(2i) ≠ 0`. -/
theorem thetaFn_twoI_ne_zero : thetaFn twoI ≠ 0 := by
  intro h0
  have h := norm_thetaFn_sub_one_le twoI
  have him : twoI.im = 2 := by simp [twoI, UpperHalfPlane.im]
  rw [h0, him] at h
  norm_num at h

/-- A power of `θ` does not vanish at `2i`. -/
theorem thetaFn_pow_ne_zero (m : ℕ) : thetaFn ^ m ≠ 0 := fun h =>
  pow_ne_zero m thetaFn_twoI_ne_zero (by simpa using congrFun h twoI)

/-- **At the cusp every half-integral weight occurs**: `M(2, m/2, 1) ≠ 0`. -/
theorem heckeSpace_two_ne_bot (m : ℕ) : heckeSpace 2 (m * (1 / 2)) 1 ≠ ⊥ := by
  intro h
  have hmem : thetaFn ^ m ∈ heckeSpace 2 (m * (1 / 2)) 1 := by
    have h1 := thetaFn_mem.pow m
    rw [one_pow] at h1
    exact h1
  rw [h, Submodule.mem_bot] at hmem
  exact thetaFn_pow_ne_zero m hmem

/-- **Above the cusp at even widths**: `M(2n, m/2, 1) ≠ 0`. -/
theorem heckeSpace_even_ne_bot (n m : ℕ) : heckeSpace (n * 2) (m * (1 / 2)) 1 ≠ ⊥ := by
  intro h
  have hmem : thetaFn ^ m ∈ heckeSpace (n * 2) (m * (1 / 2)) 1 := by
    have h1 := (thetaFn_mem.pow m).nsmul_period n
    rw [one_pow] at h1
    exact h1
  rw [h, Submodule.mem_bot] at hmem
  exact thetaFn_pow_ne_zero m hmem

/-! ## The four parts of Hecke's theorem, as propositions -/

/-- **Above the cusp** (`λ > 2`): for every positive weight and either sign the space is infinite-dimensional. -/
def InfiniteAboveCusp : Prop :=
  ∀ lam k : ℝ, 2 < lam → 0 < k → ∀ γ : ℂ, γ = 1 ∨ γ = -1 → ¬ Module.Finite ℂ (heckeSpace lam k γ)

/-- **At the cusp** (`λ = 2`): the space is finite-dimensional. -/
def FiniteAtCusp : Prop := ∀ (k : ℝ) (γ : ℂ), Module.Finite ℂ (heckeSpace 2 k γ)

/-- **On the ladder** (`λ = 2 cos(π/q)`, `q ≥ 3`): the space is finite-dimensional. -/
def FiniteOnLadder : Prop :=
  ∀ q : ℕ, 3 ≤ q → ∀ (k : ℝ) (γ : ℂ), Module.Finite ℂ (heckeSpace (RH.EisensteinPoint.heckeWidth q) k γ)

/-- **Below the cusp, off the ladder**: for positive weight the space is zero. -/
def VanishOffLadder : Prop :=
  ∀ lam k : ℝ, 0 < lam → lam < 2 → 0 < k → (∀ q : ℕ, 3 ≤ q → lam ≠ RH.EisensteinPoint.heckeWidth q) →
    ∀ γ : ℂ, heckeSpace lam k γ = ⊥

/-- **Hecke's dimension theorem**, qualitative form. -/
def HeckeDimensionTheorem : Prop :=
  InfiniteAboveCusp ∧ FiniteAtCusp ∧ FiniteOnLadder ∧ VanishOffLadder

end RH.HeckeDimension
