import Vendor.Whole.Dec30.TwinLink.CoxeterIcosian

/-!
# Shell 55's steps are polynomials in E8's Coxeter element, and 11 is `Φ₅(−2)` of its fifth turn

Tom, 2026-12-30: "wire the Coxeter icosian map into the twin chain".

E8's Coxeter element is `x ↦ ζ x ω` on the icosians (`coxeter_is_turn`), and its sixth power is the fifth turn `x ↦ ζ x`
(`coxeter_six`). So the twin chain's two steps at 11, the pentagon step `2 + ζ` and the pentagram step `2 + ζ²` of shell 55, are lattice
maps of `E₈` built from the Coxeter element: `2 + C⁶` and `2 + C¹²`. The lower twin is then a lattice map too:
`(2 + C⁶)(2 + C¹²)(2 + C¹⁸)(2 + C²⁴) = 11`, `Φ₅(−2)` evaluated at the fifth turn.

**What was there**, used by name: `coxeter_is_turn`, `coxeter_pow_turn`, `coxeter_six`, `coxeter_twentyfive`, `coxeter_golden_turn`,
`zeta5_fifth`, `zeta5_sq`, `omega6_pow_six`, `zeta5_pow_five`, `ico_W_add`, `ico_eq_foldHom` (join 470); `eleven_splits` and the ring
`RH.SeedShell.mem_iff`
(Dec27, `ShellFiftyFive`); `norm_two_add_fifth` (`Φ₅(−2) = 11` for a complex fifth root, join 431); E8Fold's `goldE8`.

* `two_add_mulVec`, `ico_W_zsmul`: the matrix `2 + M` and the fold's linearity.
* **`coxeter_twelve`**: `C¹²` is `x ↦ ζ² x`.
* **`coxeter_pentagon_step`**, **`coxeter_pentagram_step`**: `2 + C⁶` is `x ↦ (2 + ζ) x` and `2 + C¹²` is `x ↦ (2 + ζ²) x` on the icosians.
* **`coxeter_eleven`**: `(2 + C⁶)(2 + C¹²)(2 + C¹⁸)(2 + C²⁴) = 11` as matrices.
* **`coxeter_step_pairs`**: `(2 + C⁶)(2 + C²⁴) = 5 + 2G`, `(2 + C¹²)(2 + C¹⁸) = 3 − 2G`, `(5 + 2G)(3 − 2G) = 11`, with `G = goldE8`: the
  steps paired with their conjugates are `3 + 2φ` and `5 − 2φ` (`G` is `φ − 1`, `coxeter_golden_turn`), and the product is `eleven_splits` on
  `E₈`.
* `zeta5_step_norms`: `|2 + ζ|² = 3 + 2φ`, `|2 + ζ²|² = 5 − 2φ` (`normA`, `normB` for this `ζ`; `IcosianChain.lean` puts `2 + ζ` in `stepA`
  and `2 + ζ²` in `stepB`).
* **`coxeter_lands_eleven`**: `(2 + C⁶)(2 + C¹²)` sends every lattice vector whose icosian is a unit to an icosian of squared length 11,
  the set the twin chain counts as `120 · (11 · 13 + 1)`.
* `CoxeterStepsHold`, `coxeter_steps_hold`: these facts in one statement, for files with a larger import cone.

**Triviality check.** `coxeter_eleven` and `coxeter_step_pairs` are finite checks by the kernel, and they follow from E8Fold's
`c6_cyclotomic_vendored` (`Φ₅(C⁶) = 0`) by the algebra of `norm_two_add_fifth`. What is new is that these matrices are, through the fold,
multiplication by shell 55's steps, so the twin chain's step product at 11 is a statement about `E₈`'s Coxeter element.
-/

set_option autoImplicit false

noncomputable section

namespace RH.TwinLink

open GoldenIcosian RH.SeedShell RH.Connect.H4Fold
open scoped Matrix

local notation "φ" => Real.goldenRatio

theorem two_add_mulVec (M : Matrix (Fin 8) (Fin 8) ℤ) (v : Fin 8 → ℤ) : (2 + M) *ᵥ v = (2 : ℤ) • v + M *ᵥ v := by
  have h2 : (2 : Matrix (Fin 8) (Fin 8) ℤ) = (2 : ℤ) • (1 : Matrix (Fin 8) (Fin 8) ℤ) := by rw [two_smul, one_add_one_eq_two]
  rw [Matrix.add_mulVec, h2, Matrix.smul_mulVec, Matrix.one_mulVec]

theorem ico_W_zsmul (n : ℤ) (v : Fin 8 → ℤ) : R φ (ico (coxW *ᵥ (n • v))) = n • R φ (ico (coxW *ᵥ v)) := by
  rw [Matrix.mulVec_smul, ico_eq_foldHom, ico_eq_foldHom, map_zsmul]

/-- **`C¹²` is `x ↦ ζ² x`.** -/
theorem coxeter_twelve (v : Fin 8 → ℤ) :
    R φ (ico (coxW *ᵥ (RH.Connect.E8Fold.coxE8 ^ 12 *ᵥ v))) = R φ zeta5 * R φ zeta5 * R φ (ico (coxW *ᵥ v)) := by
  have z6 : R φ zeta5 ^ 6 = R φ zeta5 := by rw [pow_succ, zeta5_pow_five, one_mul]
  rw [coxeter_pow_turn, show (12 : ℕ) = 6 * 2 by norm_num, pow_mul, pow_mul, z6, omega6_pow_six, one_pow, mul_one, sq]

/-- **The pentagon step is `2 + C⁶`**: on the icosians it is `x ↦ (2 + ζ) x`. -/
theorem coxeter_pentagon_step (v : Fin 8 → ℤ) :
    R φ (ico (coxW *ᵥ ((2 + RH.Connect.E8Fold.coxE8 ^ 6) *ᵥ v))) = (2 + R φ zeta5) * R φ (ico (coxW *ᵥ v)) := by
  rw [two_add_mulVec, ico_W_add, ico_W_zsmul, coxeter_six, add_mul, two_mul, two_zsmul]

/-- **The pentagram step is `2 + C¹²`**: on the icosians it is `x ↦ (2 + ζ²) x`. -/
theorem coxeter_pentagram_step (v : Fin 8 → ℤ) :
    R φ (ico (coxW *ᵥ ((2 + RH.Connect.E8Fold.coxE8 ^ 12) *ᵥ v))) =
      (2 + R φ zeta5 * R φ zeta5) * R φ (ico (coxW *ᵥ v)) := by
  rw [two_add_mulVec, ico_W_add, ico_W_zsmul, coxeter_twelve, add_mul, two_mul, two_zsmul]

/-- **11 is `Φ₅(−2)` of the Coxeter element's fifth turn**, as a matrix identity on `E₈`. -/
theorem coxeter_eleven :
    (2 + RH.Connect.E8Fold.coxE8 ^ 6) * (2 + RH.Connect.E8Fold.coxE8 ^ 12) * (2 + RH.Connect.E8Fold.coxE8 ^ 18) *
      (2 + RH.Connect.E8Fold.coxE8 ^ 24) = 11 := by
  decide +kernel

/-- **The steps with their conjugates**: `(2 + C⁶)(2 + C²⁴) = 5 + 2G` and `(2 + C¹²)(2 + C¹⁸) = 3 − 2G`, whose product is 11. -/
theorem coxeter_step_pairs :
    (2 + RH.Connect.E8Fold.coxE8 ^ 6) * (2 + RH.Connect.E8Fold.coxE8 ^ 24) = 5 + 2 * RH.Connect.E8Fold.goldE8 ∧
    (2 + RH.Connect.E8Fold.coxE8 ^ 12) * (2 + RH.Connect.E8Fold.coxE8 ^ 18) = 3 - 2 * RH.Connect.E8Fold.goldE8 ∧
    (5 + 2 * RH.Connect.E8Fold.goldE8) * (3 - 2 * RH.Connect.E8Fold.goldE8) = 11 :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- The squared lengths of `ζ`'s two steps, `3 + 2φ` and `5 − 2φ` (shell 55's `normA`, `normB` for this `ζ`). -/
theorem zeta5_step_norms :
    Quaternion.normSq (2 + R φ zeta5) = 3 + 2 * φ ∧ Quaternion.normSq (2 + R φ zeta5 * R φ zeta5) = 5 - 2 * φ := by
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h53 : Real.sqrt 5 ^ 3 = 5 * Real.sqrt 5 := by rw [pow_succ, h5]
  have h54 : Real.sqrt 5 ^ 4 = 25 := by rw [pow_succ, h53]; nlinarith [h5]
  refine ⟨?_, ?_⟩
  · rw [show (2 : Quaternion ℝ) = ((2 : ℝ) : Quaternion ℝ) by norm_cast, Quaternion.normSq_def']
    simp only [Quaternion.re_add, Quaternion.imI_add, Quaternion.imJ_add, Quaternion.imK_add, Quaternion.re_coe, Quaternion.imI_coe,
      Quaternion.imJ_coe, Quaternion.imK_coe, R_re_vendored, R_imI_vendored, R_imJ_vendored, R_imK_vendored, cv, zeta5]
    push_cast; ring_nf; linarith [h5, h53, h54]
  · rw [zeta5_sq, show (2 : Quaternion ℝ) = ((2 : ℝ) : Quaternion ℝ) by norm_cast, Quaternion.normSq_def']
    simp only [Quaternion.re_add, Quaternion.imI_add, Quaternion.imJ_add, Quaternion.imK_add, Quaternion.re_sub, Quaternion.imI_sub,
      Quaternion.imJ_sub, Quaternion.imK_sub, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul,
      Quaternion.re_one, Quaternion.imI_one, Quaternion.imJ_one, Quaternion.imK_one, Quaternion.re_coe, Quaternion.imI_coe,
      Quaternion.imJ_coe, Quaternion.imK_coe, R_re_vendored, R_imI_vendored, R_imJ_vendored, R_imK_vendored, cv, zeta5]
    push_cast; ring_nf; linarith [h5, h53, h54]

/-- **The two steps land a unit in the set the twin chain counts**: if the icosian of `v` is a unit, the icosian of
`(2 + C⁶)(2 + C¹²) v` has squared length 11. -/
theorem coxeter_lands_eleven (v : Fin 8 → ℤ) (hv : Quaternion.normSq (R φ (ico (coxW *ᵥ v))) = 1) :
    R φ (ico (coxW *ᵥ (((2 + RH.Connect.E8Fold.coxE8 ^ 6) * (2 + RH.Connect.E8Fold.coxE8 ^ 12)) *ᵥ v))) ∈
      {x : Quaternion ℝ | x ∈ icosianRing ∧ Quaternion.normSq x = 11} := by
  refine ⟨(mem_iff _).2 ⟨_, rfl⟩, ?_⟩
  rw [← Matrix.mulVec_mulVec, coxeter_pentagon_step, coxeter_pentagram_step, map_mul, map_mul, hv, zeta5_step_norms.1,
    zeta5_step_norms.2, mul_one, eleven_splits]

/-- The facts of this file in one statement. -/
def CoxeterStepsHold : Prop :=
  (∀ v : Fin 8 → ℤ, R φ (ico (coxW *ᵥ (RH.Connect.E8Fold.coxE8 *ᵥ v))) = R φ zeta5 * R φ (ico (coxW *ᵥ v)) * R φ omega6) ∧
  (∀ v : Fin 8 → ℤ, R φ (ico (coxW *ᵥ (RH.Connect.E8Fold.coxE8 ^ 6 *ᵥ v))) = R φ zeta5 * R φ (ico (coxW *ᵥ v))) ∧
  (∀ v : Fin 8 → ℤ, R φ (ico (coxW *ᵥ (RH.Connect.E8Fold.coxE8 ^ 25 *ᵥ v))) = R φ (ico (coxW *ᵥ v)) * R φ omega6) ∧
  (∀ v : Fin 8 → ℤ, R φ (ico (coxW *ᵥ (RH.Connect.E8Fold.goldE8 *ᵥ v))) =
    ((φ - 1 : ℝ) : Quaternion ℝ) * R φ (ico (coxW *ᵥ v))) ∧
  (∀ v : Fin 8 → ℤ, R φ (ico (coxW *ᵥ ((2 + RH.Connect.E8Fold.coxE8 ^ 6) *ᵥ v))) = (2 + R φ zeta5) * R φ (ico (coxW *ᵥ v))) ∧
  (∀ v : Fin 8 → ℤ, R φ (ico (coxW *ᵥ ((2 + RH.Connect.E8Fold.coxE8 ^ 12) *ᵥ v))) =
    (2 + R φ zeta5 * R φ zeta5) * R φ (ico (coxW *ᵥ v))) ∧
  (2 + RH.Connect.E8Fold.coxE8 ^ 6) * (2 + RH.Connect.E8Fold.coxE8 ^ 12) * (2 + RH.Connect.E8Fold.coxE8 ^ 18) *
    (2 + RH.Connect.E8Fold.coxE8 ^ 24) = 11 ∧
  (2 + RH.Connect.E8Fold.coxE8 ^ 6) * (2 + RH.Connect.E8Fold.coxE8 ^ 24) = 5 + 2 * RH.Connect.E8Fold.goldE8 ∧
  (2 + RH.Connect.E8Fold.coxE8 ^ 12) * (2 + RH.Connect.E8Fold.coxE8 ^ 18) = 3 - 2 * RH.Connect.E8Fold.goldE8 ∧
  (∀ v : Fin 8 → ℤ, Quaternion.normSq (R φ (ico (coxW *ᵥ v))) = 1 →
    R φ (ico (coxW *ᵥ (((2 + RH.Connect.E8Fold.coxE8 ^ 6) * (2 + RH.Connect.E8Fold.coxE8 ^ 12)) *ᵥ v))) ∈
      {x : Quaternion ℝ | x ∈ icosianRing ∧ Quaternion.normSq x = 11})

theorem coxeter_steps_hold : CoxeterStepsHold :=
  ⟨coxeter_is_turn, coxeter_six, coxeter_twentyfive, coxeter_golden_turn, coxeter_pentagon_step, coxeter_pentagram_step,
    coxeter_eleven, coxeter_step_pairs.1, coxeter_step_pairs.2.1, coxeter_lands_eleven⟩

end RH.TwinLink
