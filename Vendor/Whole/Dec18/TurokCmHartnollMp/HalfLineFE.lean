import Vendor.Whole.Dec18.TurokCmHartnollMp.GlueAll
import Mathlib.NumberTheory.ModularForms.LFunction

/-!
# The functional equation across the half line

For a cusp form `f` of weight `k > 0` and level one, Mathlib's `ModularForm.Λ hk f` is the completed `L`-function: the
Mellin transform of `t ↦ f(it)`, entire, equal to `π^{−s}Γ(s)∑ a(n)(2n/h)^{−s}` for `Re s > k/2 + 1`
(`CuspForm.hasSum_Λ`). Mathlib's abstract functional equation gives `Λ(k − s) = i^k·Λ_{f∣S}(s)`. At level one `f∣S = f`
(`translate_S`), so the symmetric pair is the pair itself (`symm_Λ_eq`).

**The functional equation** (`functional_equation`): `Λ(k − s) = i^k Λ(s)` for every level-one cusp form. Shifted by the
spin axis, `Λ̃(s) = Λ(s + spinAxis k)` (`Λn`), it is the reflection across the half line: `Λ̃(1 − s) = i^k Λ̃(s)`
(`across_half_line`). The centre `k/2` is `spinAxis k + ½`.

**Δ** (`k = 12`, `i¹² = 1`):
* `Λ̃(1 − s) = Λ̃(s)` (`delta_across`).
* `Δ = η²⁴` is real on the imaginary axis (`delta_real_axis`): `η(it) = e^{−πt/12}∏(1 − e^{−2π(n+1)t})`, a convergent
  product of reals.
* So `Λ` commutes with conjugation, `conj Λ(s) = Λ(s̄)` (`delta_conj`).
* On the half line `1 − s = s̄`, so the functional equation is time reversal there, and `Λ̃` is real on
  `Re s = ½` (`delta_real_on_line`): the global sheet swap is time reversal.

**ζ**: Mathlib's `completedRiemannZeta_one_sub`, `Λ_ζ(1 − s) = Λ_ζ(s)`, is the same reflection at `k = 1`, the photon's
line.
-/

set_option autoImplicit false

namespace RH.HalfLineFE

open Complex ModularForm
open UpperHalfPlane hiding I
open scoped MatrixGroups Real

/-! ## 1. Every level-one cusp form -/

theorem S_mem : (ModularGroup.S : GL (Fin 2) ℝ) ∈ 𝒮ℒ := ⟨ModularGroup.S, rfl⟩

/-- **At level one the `S`-translate is the form itself.** -/
theorem translate_S {k : ℤ} (f : CuspForm 𝒮ℒ k) : ⇑(ModularForm.translate f ModularGroup.S) = ⇑f := by
  rw [ModularForm.coe_translate]
  exact SlashInvariantForm.slash_action_eqn f _ S_mem

/-- **The symmetric pair is the pair itself**, so its `Λ` is `Λ`. -/
theorem symm_Λ_eq {k : ℤ} (hk : 0 < k) (f : CuspForm 𝒮ℒ k) :
    (ModularForm.weakFEPair hk f).symm.Λ = ModularForm.Λ hk f := by
  have hP := CuspForm.isStrongFEPair hk f
  rw [hP.symm.Λ_eq, ModularForm.Λ, hP.Λ_eq]
  congr 1
  funext t
  show (ModularForm.weakFEPair hk f).g t = (ModularForm.weakFEPair hk f).f t
  simp only [ModularForm.weakFEPair_g, ModularForm.weakFEPair_f, translate_S]

/-- **The functional equation**: `Λ(k − s) = i^k Λ(s)` for every cusp form of weight `k > 0` and level one. -/
theorem functional_equation {k : ℤ} (hk : 0 < k) (f : CuspForm 𝒮ℒ k) (s : ℂ) :
    ModularForm.Λ hk f (k - s) = I ^ k * ModularForm.Λ hk f s := by
  have h := (ModularForm.weakFEPair hk f).functional_equation s
  rw [symm_Λ_eq] at h
  simpa [ModularForm.Λ] using h

/-- `Λ̃(s) = Λ(s + spinAxis k)`: the completed `L`-function with its line at `Re s = ½`. -/
noncomputable def Λn {k : ℤ} (hk : 0 < k) (f : CuspForm 𝒮ℒ k) (s : ℂ) : ℂ :=
  ModularForm.Λ hk f (s + (RH.FoldOrbits.spinAxis k : ℂ))

/-- **Across the half line**: `Λ̃(1 − s) = i^k Λ̃(s)`. -/
theorem across_half_line {k : ℤ} (hk : 0 < k) (f : CuspForm 𝒮ℒ k) (s : ℂ) :
    Λn hk f (1 - s) = I ^ k * Λn hk f s := by
  unfold Λn
  rw [← functional_equation hk f]
  congr 1
  unfold RH.FoldOrbits.spinAxis
  push_cast
  ring

/-- `Λ̃` is entire. -/
theorem Λn_differentiable {k : ℤ} (hk : 0 < k) (f : CuspForm 𝒮ℒ k) : Differentiable ℂ (Λn hk f) := by
  unfold Λn
  exact (CuspForm.differentiable_Λ hk f).comp (differentiable_id.add_const _)

/-! ## 2. Δ: across the half line, and real on it -/

theorem twelve_pos : (0 : ℤ) < 12 := by norm_num

theorem I_pow_twelve : I ^ (12 : ℤ) = 1 := by
  rw [show (12 : ℤ) = ((12 : ℕ) : ℤ) from rfl, zpow_natCast, show (12 : ℕ) = 2 * 6 from rfl, pow_mul, I_sq]
  norm_num

/-- **Δ across the half line**: `Λ̃(1 − s) = Λ̃(s)`. -/
theorem delta_across (s : ℂ) :
    Λn twelve_pos CuspForm.discriminant (1 - s) = Λn twelve_pos CuspForm.discriminant s := by
  rw [across_half_line, I_pow_twelve, one_mul]

/-- `q = e^{2πi·it}` is the real `e^{−2πt}`. -/
theorem q_real (t : ℝ) : cexp (2 * π * I * (I * t)) = ((Real.exp (-2 * π * t) : ℝ) : ℂ) := by
  rw [Complex.ofReal_exp]
  congr 1
  push_cast
  ring_nf
  rw [I_sq]
  ring

/-- **`η` is real on the imaginary axis.** -/
theorem eta_real (t : ℝ) (ht : 0 < t) : (starRingEnd ℂ) (ModularForm.eta (I * t)) = ModularForm.eta (I * t) := by
  unfold ModularForm.eta
  set q : ℂ := cexp (2 * π * I * (I * t)) with hq
  have hqr : (starRingEnd ℂ) q = q := by rw [hq, q_real, Complex.conj_ofReal]
  have hqn : ‖q‖ < 1 := by
    rw [hq, q_real, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_lt_one_iff.2 (by nlinarith [Real.pi_pos])
  have hprod : (fun n : ℕ => 1 - ModularForm.eta_q n (I * t)) = fun n => 1 - q ^ (n + 1) := by
    funext n
    rw [ModularForm.eta_q_eq_pow]
  have h24 : Function.Periodic.qParam 24 (I * t) = ((Real.exp (-(π * t / 12)) : ℝ) : ℂ) := by
    unfold Function.Periodic.qParam
    rw [Complex.ofReal_exp]
    congr 1
    push_cast
    ring_nf
    rw [I_sq]
    ring
  rw [map_mul, hprod, h24, Complex.conj_ofReal]
  congr 1
  rw [(ModularForm.multipliable_one_sub_pow hqn).map_tprod (starRingEnd ℂ) Complex.continuous_conj]
  congr 1
  funext n
  rw [map_sub, map_one, map_pow, hqr]

/-- **Δ is real on the imaginary axis**: `conj Δ(it) = Δ(it)` for `t > 0`. -/
theorem delta_real_axis (t : ℝ) (ht : 0 < t) :
    (starRingEnd ℂ) (CuspForm.discriminant (ofComplex (I * t))) = CuspForm.discriminant (ofComplex (I * t)) := by
  have him : 0 < (I * (t : ℂ)).im := by simpa using ht
  have hval : CuspForm.discriminant (ofComplex (I * t)) = ModularForm.eta (I * t) ^ 24 := by
    show ModularForm.discriminant (ofComplex (I * t)) = _
    simp [ModularForm.discriminant, ofComplex_apply_of_im_pos him]
  rw [hval, map_pow, eta_real t ht]

/-- **`Λ_Δ` commutes with conjugation**: `conj Λ(s) = Λ(s̄)`. -/
theorem delta_conj (s : ℂ) :
    (starRingEnd ℂ) (ModularForm.Λ twelve_pos CuspForm.discriminant s) =
      ModularForm.Λ twelve_pos CuspForm.discriminant ((starRingEnd ℂ) s) := by
  rw [CuspForm.Λ_eq_mellin]
  unfold mellin
  rw [← integral_conj]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) => ?_
  simp only [smul_eq_mul, map_mul]
  rw [delta_real_axis t ht, RH.Glue.conj_pos_cpow ht, map_sub, map_one]

/-- **Δ is real on the half line**: on `Re s = ½` the functional equation is time reversal, so `Λ̃(s)` is real. -/
theorem delta_real_on_line {s : ℂ} (h : s.re = 1 / 2) :
    (Λn twelve_pos CuspForm.discriminant s).im = 0 := by
  have hc : (starRingEnd ℂ) (Λn twelve_pos CuspForm.discriminant s) =
      Λn twelve_pos CuspForm.discriminant ((starRingEnd ℂ) s) := by
    unfold Λn
    rw [delta_conj, map_add, Complex.conj_ofReal]
  rw [← RH.Glue.one_sub_eq_conj h, delta_across] at hc
  exact Complex.conj_eq_iff_im.1 hc

/-! ## 3. The seam -/

/-- **The functional equation across the half line.**
- Every level-one cusp form of weight `k > 0`: `Λ(k − s) = i^k Λ(s)`, i.e. `Λ̃(1 − s) = i^k Λ̃(s)` with
  `Λ̃(s) = Λ(s + spinAxis k)` entire.
- Δ: `Λ̃(1 − s) = Λ̃(s)`, `conj Λ(s) = Λ(s̄)`, and `Λ̃` is real on `Re s = ½`.
- ζ: `Λ_ζ(1 − s) = Λ_ζ(s)` (Mathlib). -/
theorem half_line_fe :
    (∀ {k : ℤ} (hk : 0 < k) (f : CuspForm 𝒮ℒ k) (s : ℂ), Λn hk f (1 - s) = I ^ k * Λn hk f s) ∧
      (∀ {k : ℤ} (hk : 0 < k) (f : CuspForm 𝒮ℒ k), Differentiable ℂ (Λn hk f)) ∧
      (∀ s : ℂ, Λn twelve_pos CuspForm.discriminant (1 - s) = Λn twelve_pos CuspForm.discriminant s) ∧
      (∀ s : ℂ, (starRingEnd ℂ) (ModularForm.Λ twelve_pos CuspForm.discriminant s) =
        ModularForm.Λ twelve_pos CuspForm.discriminant ((starRingEnd ℂ) s)) ∧
      (∀ {s : ℂ}, s.re = 1 / 2 → (Λn twelve_pos CuspForm.discriminant s).im = 0) ∧
      (∀ s : ℂ, completedRiemannZeta (1 - s) = completedRiemannZeta s) :=
  ⟨across_half_line, Λn_differentiable, delta_across, delta_conj, delta_real_on_line, completedRiemannZeta_one_sub⟩

end RH.HalfLineFE
