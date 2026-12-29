import Vendor.Whole.Dec29.ThroatNodes.LeechThroat

/-!
# LeechMinimal: `Δ > 0` on the imaginary axis, and the Leech throat is the smallest

Tom 2026-12-29: "Prove Δ > 0".

* **`discriminant_imag`**: for every `z` on the imaginary axis of the upper half plane, `Δ(z)` is a positive real number. Mathlib's product
  `Δ = q ∏ (1 − qⁿ⁺¹)²⁴` (`ModularForm.discriminant_eq_q_prod`) has real factors there, since `q = e^{−2π Im z}`. The infinite product `P = ∏ (1 − qⁿ⁺¹)`
  is its own conjugate (conjugation is continuous and fixes every factor), so it is real; `Δ = q P²⁴` with `q > 0`, and `P ≠ 0` because `Δ ≠ 0`
  (`ModularForm.discriminant_ne_zero`), so the even power `P²⁴` is positive. No positivity of the infinite product is needed.
* **`deltaR_pos`**, **`discriminant_dual`**: at the dual point `i/(e^{2a} + e^{2b})` of the throat, `Δ = deltaR a b > 0`.
* **`code_minus_leech_real`**: for every Type II code of length 24, the throat over its lattice minus the Leech throat is the real number
  `cosh(a − b)^{−12} (48 + 16 A₄) Δ(i/s)`, with `A₄` the number of words of weight 4 (`RH.PlaneJoins.rA_one`).
* **`leech_throat_lt_code`**: **the Leech throat is strictly smaller than the throat over the lattice of every Type II code of length 24**, at every
  `a, b`; **`code_minus_leech_ge`**: by at least `48 cosh(a − b)^{−12} Δ(i/s)`; **`golay_minus_leech_real`**: the Golay code attains that bound
  (`A₄ = 0`, 48 roots).

**What it teaches.** Every Type II code of length 24 has at least `2 · 24 = 48` roots (the vectors `±2eᵢ`), so its lattice is never rootless, and each
root adds the same positive amount `cosh(a − b)^{−12} Δ(i/s)` to the throat. The Leech lattice, with none, sits strictly below all of them, and the
Golay lattice, with the fewest roots a code can give, is the nearest.

**What it does not say.** The comparison is with lattices of codes, not with every even unimodular lattice of `ℝ²⁴`; for those the same argument
needs the throat over a general lattice of `ℝ²⁴`, which is not set up here.
-/

set_option autoImplicit false

noncomputable section

namespace RH.ThroatNodes

open Real Filter Topology Complex RH.CodeLadder RH.ThroatLattice RH.LeechLattice ModularForm

theorem qParam_imag {z : ℂ} (hz : z.re = 0) : Function.Periodic.qParam 1 z = ((Real.exp (-2 * π * z.im) : ℝ) : ℂ) := by
  rw [Function.Periodic.qParam, Complex.ofReal_exp]
  congr 1
  conv_lhs => rw [← Complex.re_add_im z, hz]
  push_cast
  linear_combination (2 * (π : ℂ) * (z.im : ℂ)) * Complex.I_sq

/-- **`Δ` is a positive real number on the imaginary axis.** -/
theorem discriminant_imag {z : UpperHalfPlane} (hz : (z : ℂ).re = 0) :
    ∃ D : ℝ, 0 < D ∧ ModularForm.discriminant z = (D : ℂ) := by
  set u : ℝ := Real.exp (-2 * π * (z : ℂ).im) with hu
  have hq : Function.Periodic.qParam 1 (z : ℂ) = (u : ℂ) := qParam_imag hz
  have hmul : Multipliable fun n : ℕ => 1 - eta_q n (z : ℂ) := multipliableLocallyUniformlyOn_eta.multipliable z.2
  have hreal : ∀ n : ℕ, starRingEnd ℂ (1 - eta_q n (z : ℂ)) = 1 - eta_q n (z : ℂ) := fun n => by
    show starRingEnd ℂ (1 - Function.Periodic.qParam 1 (z : ℂ) ^ (n + 1)) = 1 - Function.Periodic.qParam 1 (z : ℂ) ^ (n + 1)
    rw [hq, map_sub, map_one, map_pow, Complex.conj_ofReal]
  set P : ℂ := ∏' n : ℕ, (1 - eta_q n (z : ℂ)) with hP
  have hconj : starRingEnd ℂ P = P := by
    have h1 := hmul.hasProd.map (starRingEnd ℂ) Complex.continuous_conj
    have e : ((starRingEnd ℂ) ∘ fun n : ℕ => 1 - eta_q n (z : ℂ)) = fun n : ℕ => 1 - eta_q n (z : ℂ) := funext hreal
    rw [e] at h1
    exact h1.unique hmul.hasProd
  have hPr : P = ((P.re : ℝ) : ℂ) := (Complex.conj_eq_iff_re.1 hconj).symm
  have hΔ : ModularForm.discriminant z = ((u * P.re ^ 24 : ℝ) : ℂ) := by
    rw [discriminant_eq_q_prod, hmul.tprod_pow 24, hq, ← hP, hPr, Complex.ofReal_re]
    push_cast; ring
  have hne : P.re ≠ 0 := by
    intro h0
    have := ModularForm.discriminant_ne_zero z
    rw [hΔ, h0] at this
    simp at this
  exact ⟨u * P.re ^ 24, mul_pos (Real.exp_pos _) ((by decide : Even 24).pow_pos hne), hΔ⟩

theorem dualPt_re (a b : ℝ) : ((dualPt a b : UpperHalfPlane) : ℂ).re = 0 := by
  rw [dualPt_coe, Complex.div_ofReal_re, Complex.I_re, zero_div]

/-- `Δ` at the throat's dual point, as a real number. -/
def deltaR (a b : ℝ) : ℝ := (ModularForm.discriminant (dualPt a b)).re

theorem discriminant_dual (a b : ℝ) : ModularForm.discriminant (dualPt a b) = (deltaR a b : ℂ) := by
  obtain ⟨D, -, hD⟩ := discriminant_imag (dualPt_re a b)
  rw [deltaR, hD, Complex.ofReal_re]

theorem deltaR_pos (a b : ℝ) : 0 < deltaR a b := by
  obtain ⟨D, hD0, hD⟩ := discriminant_imag (dualPt_re a b)
  rw [deltaR, hD, Complex.ofReal_re]
  exact hD0

/-! ## The Leech throat is the smallest -/

/-- **Every Type II code of length 24 against Leech, in real numbers**: the difference is `cosh(a − b)^{−12} (48 + 16 A₄) Δ(i/s)`. -/
theorem code_minus_leech_real {k : ℕ} {gen : Matrix (Fin k) (Fin 24) (ZMod 2)} (h : RH.PlaneJoins.TypeII gen 3) (a b : ℝ) :
    wEnum gen (thrQ a b 0) (thrQ a b 1) - leechThroat a b =
      (Real.cosh (a - b))⁻¹ ^ 12 * ((48 + 16 * RH.CodeLadder.wcount gen 4 : ℕ) : ℝ) * deltaR a b := by
  have h1 := code_minus_leech h a b
  rw [RH.PlaneJoins.rA_one h.inj h.dbl, discriminant_dual] at h1
  have e : ((2 * 24 + 16 * RH.CodeLadder.wcount gen 4 : ℕ) : ℂ) = ((48 + 16 * RH.CodeLadder.wcount gen 4 : ℕ) : ℂ) := by norm_num
  rw [e] at h1
  exact_mod_cast h1

/-- **At least `48 cosh(a − b)^{−12} Δ(i/s)` above the Leech throat**: every Type II code of length 24 has at least 48 roots. -/
theorem code_minus_leech_ge {k : ℕ} {gen : Matrix (Fin k) (Fin 24) (ZMod 2)} (h : RH.PlaneJoins.TypeII gen 3) (a b : ℝ) :
    48 * (Real.cosh (a - b))⁻¹ ^ 12 * deltaR a b ≤ wEnum gen (thrQ a b 0) (thrQ a b 1) - leechThroat a b := by
  rw [code_minus_leech_real h]
  have hC : 0 ≤ (Real.cosh (a - b))⁻¹ ^ 12 := by positivity
  have hD := (deltaR_pos a b).le
  have h48 : (48 : ℝ) ≤ ((48 + 16 * RH.CodeLadder.wcount gen 4 : ℕ) : ℝ) := by
    have : (48 : ℕ) ≤ 48 + 16 * RH.CodeLadder.wcount gen 4 := Nat.le_add_right _ _
    exact_mod_cast this
  calc 48 * (Real.cosh (a - b))⁻¹ ^ 12 * deltaR a b = (Real.cosh (a - b))⁻¹ ^ 12 * 48 * deltaR a b := by ring
    _ ≤ _ := by gcongr

/-- **The Leech throat is strictly smaller than the throat over the lattice of every Type II code of length 24.** -/
theorem leech_throat_lt_code {k : ℕ} {gen : Matrix (Fin k) (Fin 24) (ZMod 2)} (h : RH.PlaneJoins.TypeII gen 3) (a b : ℝ) :
    leechThroat a b < wEnum gen (thrQ a b 0) (thrQ a b 1) := by
  have h1 := code_minus_leech_ge h a b
  have h2 : 0 < 48 * (Real.cosh (a - b))⁻¹ ^ 12 * deltaR a b := by
    have := deltaR_pos a b
    have : 0 < (Real.cosh (a - b))⁻¹ := inv_pos.2 (Real.cosh_pos _)
    positivity
  linarith

/-- **Golay attains the bound**: its throat is the Leech throat plus exactly `48 cosh(a − b)^{−12} Δ(i/s)`. -/
theorem golay_minus_leech_real (a b : ℝ) :
    wEnum golayLeech (thrQ a b 0) (thrQ a b 1) - leechThroat a b = 48 * (Real.cosh (a - b))⁻¹ ^ 12 * deltaR a b := by
  have h1 := golay_minus_leech a b
  rw [discriminant_dual] at h1
  have h2 : ((wEnum golayLeech (thrQ a b 0) (thrQ a b 1) - leechThroat a b : ℝ) : ℂ) =
      ((48 * (Real.cosh (a - b))⁻¹ ^ 12 * deltaR a b : ℝ) : ℂ) := by
    push_cast at h1 ⊢
    linear_combination h1
  exact_mod_cast h2

end RH.ThroatNodes
