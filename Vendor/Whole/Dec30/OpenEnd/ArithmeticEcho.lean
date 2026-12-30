import Theorems.Thm_RH_riemann_hypothesis
import Vendor.Whole.Dec12.OpenaiErh.ERHNodes

/-!
# The arithmetic echo: every resonance on the single line `Re s = ¼`

Tom, 2026-12-30: "okay lets get crazy with it".

The modular surface has one cusp, and a wave sent into it comes back multiplied by the scattering coefficient
`φ(s) = Λ(2s − 1)/Λ(2s)`, `Λ` the completed zeta function (the echo of the modular table in `dag/viewer/surfacewave.html`, and
`Ray.lean`'s `two_echoes` over a finite field). The finite networks of `OpenEnd/` opened at one cell are its graph form: their
echo leaks, every non-real resonance sits at `Re s ≤ ½`, and on the line exactly the modes dark at the cell, the cusp forms
(`RH.OpenEnd.ResonanceEveryLevel.family_resonance`, `RH.OpenEnd.CuspForms.every_level_cusp_forms`). Here is the arithmetic side.

* `echo`; **`echo_mirror`**: `φ(s) φ(1 − s) = 1`, from `Λ(1 − s) = Λ(s)` (Mathlib's `completedRiemannZeta_one_sub`): the echo is
  lossless across the line.
* `zeta_zero_of_completed`: in `Re w > 0` the zeros of `Λ` are zeros of `ζ`.
* **`modular_resonance`**: every resonance of the modular echo in the strip, a zero of `Λ(2s)` with `0 < Re s < ½`, has
  `Re s = ¼`, by the tree's Riemann hypothesis (`RH.riemann_hypothesis`).
* **`number_field_resonance`**: the same for every number field `K`: the continuation `g` of `(s − 1)ζ_K(s)` has its zeros at `2s`,
  `0 < Re s < ½`, only on `Re s = ¼`, by OpenAI's theorem for every Dedekind zeta function (`RH.OpenAIERH.dedekindZeta_criticalLine`).

**What it teaches.** Every echo leaks to the same side, `Re s < ½`. A finite network leaks to many radii, each set by how much of
its mode lies at the opened cell; the arithmetic echo of every number field leaks to one line, `Re s = ¼`. The Riemann hypothesis,
read on the cusp, is the statement that every leaking resonance of the arithmetic scatterer has the same depth.

**Triviality check.** `echo_mirror` is the functional equation twice; the resonance theorems are the critical line at `2s`. The new
content is the reading beside `OpenEnd/`'s finite theorems, not the arithmetic. Not here: the scattering matrix of the modular surface
as an operator, or of a Hilbert modular surface for `K` (the function of `K` is stated, not the surface).
-/

set_option autoImplicit false

noncomputable section

namespace RH.OpenEnd.ArithmeticEcho

open Complex

/-- The modular echo `φ(s) = Λ(2s − 1)/Λ(2s)`. -/
def echo (s : ℂ) : ℂ := completedRiemannZeta (2 * s - 1) / completedRiemannZeta (2 * s)

/-- **The echo is lossless across the line**: `φ(s) φ(1 − s) = 1`. -/
theorem echo_mirror {s : ℂ} (h1 : completedRiemannZeta (2 * s) ≠ 0) (h2 : completedRiemannZeta (2 * s - 1) ≠ 0) :
    echo s * echo (1 - s) = 1 := by
  unfold echo
  have e1 : completedRiemannZeta (2 * (1 - s) - 1) = completedRiemannZeta (2 * s) := by
    rw [show 2 * (1 - s) - 1 = 1 - 2 * s by ring, completedRiemannZeta_one_sub]
  have e2 : completedRiemannZeta (2 * (1 - s)) = completedRiemannZeta (2 * s - 1) := by
    rw [show 2 * (1 - s) = 1 - (2 * s - 1) by ring, completedRiemannZeta_one_sub]
  rw [e1, e2]
  field_simp

/-- In `Re w > 0` a zero of `Λ` is a zero of `ζ`. -/
theorem zeta_zero_of_completed {w : ℂ} (h0 : 0 < w.re) (h : completedRiemannZeta w = 0) : riemannZeta w = 0 := by
  have hw : w ≠ 0 := fun e => by rw [e] at h0; simp at h0
  rw [riemannZeta_def_of_ne_zero hw, h, zero_div]

/-- **Every resonance of the modular echo in the strip lies on `Re s = ¼`**, by the Riemann hypothesis. -/
theorem modular_resonance {s : ℂ} (h0 : 0 < s.re) (h1 : s.re < 1 / 2) (h : completedRiemannZeta (2 * s) = 0) :
    s.re = 1 / 4 := by
  have hre : (2 * s).re = 2 * s.re := by simp
  have hz := zeta_zero_of_completed (by rw [hre]; linarith) h
  have hRH := RH.riemann_hypothesis (2 * s) hz ?_ ?_
  · rw [hre] at hRH
    linarith
  · rintro ⟨n, hn⟩
    have k := congrArg Complex.re hn
    rw [hre] at k
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    simp at k
    linarith
  · intro e
    have k := congrArg Complex.re e
    rw [hre] at k
    simp at k
    linarith

/-- **Every number field's echo has its resonances on `Re s = ¼`**: the continuation `g` of `(s − 1)ζ_K(s)` vanishes at `2s` with
`0 < Re s < ½` only on `Re s = ¼`. -/
theorem number_field_resonance (K : Type) [Field K] [NumberField K] :
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ g 1 ≠ 0 ∧ (∀ s : ℂ, 1 < s.re → g s = (s - 1) * NumberField.dedekindZeta K s) ∧
      ∀ s : ℂ, 0 < s.re → s.re < 1 / 2 → g (2 * s) = 0 → s.re = 1 / 4 := by
  obtain ⟨g, hd, h1, hg, hz⟩ := RH.OpenAIERH.dedekindZeta_criticalLine K
  refine ⟨g, hd, h1, hg, fun s h0 hs h => ?_⟩
  have hre : (2 * s).re = 2 * s.re := by simp
  have k := hz (2 * s) (by rw [hre]; linarith) (by rw [hre]; linarith) h
  rw [hre] at k
  linarith

end RH.OpenEnd.ArithmeticEcho
