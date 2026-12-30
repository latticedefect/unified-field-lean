import Vendor.Whole.Dec22.HartnollAdelic.EisensteinTheta
import Theorems.Thm_RH_Paths_Scattering_norm_phi_of_re_eq_half
import Mathlib.NumberTheory.LSeries.Nonvanishing

/-!
# Layer 1a of the wave system: the Eisenstein series of the space of lattices on the critical line

Tom, 2026-12-30: "Start the real one", "Begin with E(z,s) continued to the critical line"; plan `dag/plans/2026-12-30_wave_system.md`.

**What the tree had, used by name.** The continuation of the lattice Eisenstein series to every `s` by Riemann's theta method,
`Vendor/Whole/Dec22/HartnollAdelic/EisensteinTheta.lean`: `RH.Paths.Scattering.eisStar` (the completed series `E*(z, s)`),
`eisStar_eq` (`E* = Λ(2s) E` for `Re s > 1`, `E` the sum over primitive lattice vectors `eisensteinE`),
`differentiableAt_eisStar` (holomorphic off `s = 0, 1`), `eisStar_one_sub` (`E*(z, 1 − s) = E*(z, s)`). The scattering
coefficient `phi = Λ(2s − 1)/Λ(2s)` and `norm_phi_of_re_eq_half` (`|φ| = 1` on the line). Mathlib: `riemannZeta_ne_zero_of_one_le_re`,
`riemannZeta_def_of_ne_zero`, `Gammaℝ_ne_zero_of_re_pos`, `completedRiemannZeta_one_sub`, `differentiableAt_completedZeta`.

**Here.**
* `eisCont z s = E*(z, s)/Λ(2s)`: the Eisenstein series continued. **`eisCont_eq`**: it is the lattice sum for `Re s > 1`.
* `completedZeta_ne_zero_of_one_le_re`: `Λ(w) ≠ 0` for `Re w ≥ 1`, `w ≠ 1`; so `Λ(1 + 2it) ≠ 0` for `t ≠ 0` (`lambda_line_ne`).
* **`eisCont_differentiableAt_line`**: `E(z, ·)` is holomorphic at every point `½ + it` of the critical line, `t ≠ 0`.
* **`eisCont_functional`**: `E(z, s) = φ(s) E(z, 1 − s)` wherever `Λ(2s)` and `Λ(2 − 2s)` are not zero; **`eisCont_line`**: on the
  line, `E(z, ½ + it) = φ(½ + it) E(z, ½ − it)` and `|E(z, ½ + it)| = |E(z, ½ − it)|` for `t ≠ 0`.
* **`eisCont_unique`**: any function holomorphic on a connected open set reaching `Re s > 1` that agrees with the lattice sum there
  is `E(z, ·)` wherever `E(z, ·)` is holomorphic on that set (the identity theorem): the continuation is the lattice sum's own.

**What it teaches.** On the critical line the Eisenstein series of the space of lattices is an incoming wave and its reflection,
tied by the scattering coefficient: `E(z, ½ + it) = φ(½ + it) E(z, ½ − it)` with `|φ| = 1`, so the two have the same size at every
point. The constant term of this relation at the cusp is Track A's 1c.

**What is not here.** The constant term on the line (Track A, 1b–1c), the decay in the cusp (1d), the even spectral decomposition
(layer 2).
-/

set_option autoImplicit false

noncomputable section

namespace RH.WaveSystem

open Complex RH.Paths.Scattering Filter Topology
open UpperHalfPlane hiding I

/-- **The Eisenstein series of the space of lattices, continued**: `E(z, s) = E*(z, s)/Λ(2s)`. -/
def eisCont (z : ℍ) (s : ℂ) : ℂ := eisStar z s / completedRiemannZeta (2 * s)

/-- `Λ(w) ≠ 0` for `Re w ≥ 1`, `w ≠ 1` (non-vanishing of `ζ` on `Re ≥ 1`). -/
theorem completedZeta_ne_zero_of_one_le_re {w : ℂ} (hw : 1 ≤ w.re) : completedRiemannZeta w ≠ 0 := by
  intro h
  have hw0 : w ≠ 0 := fun h0 => by rw [h0, Complex.zero_re] at hw; linarith
  have hz := riemannZeta_def_of_ne_zero hw0
  rw [h, zero_div] at hz
  exact riemannZeta_ne_zero_of_one_le_re hw hz

/-- **It is the lattice sum** for `Re s > 1`. -/
theorem eisCont_eq (z : ℍ) {s : ℂ} (hs : 1 < s.re) : eisCont z s = eisensteinE s z := by
  have h2 : 1 ≤ (2 * s).re := by simp [Complex.mul_re]; linarith
  rw [eisCont, eisStar_eq z hs, mul_div_cancel_left₀ _ (completedZeta_ne_zero_of_one_le_re h2)]

theorem two_mul_line (t : ℝ) : 2 * ((1 / 2 : ℂ) + t * I) = 1 + 2 * t * I := by ring

/-- `Λ(1 + 2it) ≠ 0`. -/
theorem lambda_line_ne (t : ℝ) : completedRiemannZeta (2 * ((1 / 2 : ℂ) + t * I)) ≠ 0 :=
  completedZeta_ne_zero_of_one_le_re (by rw [two_mul_line]; simp)

/-- `Λ(1 − 2it) ≠ 0`, the value at the reflected point `1 − (½ + it)`. -/
theorem lambda_line_ne' (t : ℝ) : completedRiemannZeta (2 * (1 - ((1 / 2 : ℂ) + t * I))) ≠ 0 := by
  have : 2 * (1 - ((1 / 2 : ℂ) + t * I)) = 2 * ((1 / 2 : ℂ) + (-t : ℝ) * I) := by push_cast; ring
  rw [this]; exact lambda_line_ne (-t)

/-- **Holomorphic on the critical line**, away from `s = ½`. -/
theorem eisCont_differentiableAt_line (z : ℍ) {t : ℝ} (ht : t ≠ 0) :
    DifferentiableAt ℂ (eisCont z) ((1 / 2 : ℂ) + t * I) := by
  have him : ((1 / 2 : ℂ) + t * I).im = t := by simp
  have hs0 : (1 / 2 : ℂ) + t * I ≠ 0 := fun h => ht (by rw [← him, h, Complex.zero_im])
  have hs1 : (1 / 2 : ℂ) + t * I ≠ 1 := fun h => ht (by rw [← him, h, Complex.one_im])
  have hw0 : 2 * ((1 / 2 : ℂ) + t * I) ≠ 0 := mul_ne_zero two_ne_zero hs0
  have hw1 : 2 * ((1 / 2 : ℂ) + t * I) ≠ 1 := by
    intro h
    have := congrArg Complex.im h
    rw [two_mul_line] at this
    simp at this
    exact ht this
  have hΛ : DifferentiableAt ℂ (fun s : ℂ => completedRiemannZeta (2 * s)) ((1 / 2 : ℂ) + t * I) :=
    (differentiableAt_completedZeta hw0 hw1).comp _ ((differentiableAt_id.const_mul 2))
  exact (differentiableAt_eisStar z hs0 hs1).div hΛ (lambda_line_ne t)

/-- **The functional equation**: `E(z, s) = φ(s) E(z, 1 − s)` wherever `Λ(2s)` and `Λ(2 − 2s)` are not zero. -/
theorem eisCont_functional (z : ℍ) {s : ℂ} (h1 : completedRiemannZeta (2 * s) ≠ 0)
    (h2 : completedRiemannZeta (2 * (1 - s)) ≠ 0) : eisCont z s = phi s * eisCont z (1 - s) := by
  have hΛ : completedRiemannZeta (2 * (1 - s)) = completedRiemannZeta (2 * s - 1) := by
    rw [← completedRiemannZeta_one_sub (2 * s - 1)]; congr 1; ring
  rw [hΛ] at h2
  rw [eisCont, eisCont, phi, ← eisStar_one_sub z s, hΛ, div_mul_div_comm,
    mul_comm (completedRiemannZeta (2 * s - 1)) (eisStar z (1 - s)), mul_div_mul_right _ _ h2]

/-- **On the critical line**: `E(z, ½ + it) = φ(½ + it) E(z, ½ − it)`, and the two have the same size. -/
theorem eisCont_line (z : ℍ) (t : ℝ) :
    eisCont z ((1 / 2 : ℂ) + t * I) = phi ((1 / 2 : ℂ) + t * I) * eisCont z ((1 / 2 : ℂ) + (-t : ℝ) * I) ∧
      ‖eisCont z ((1 / 2 : ℂ) + t * I)‖ = ‖eisCont z ((1 / 2 : ℂ) + (-t : ℝ) * I)‖ := by
  have hrefl : 1 - ((1 / 2 : ℂ) + t * I) = (1 / 2 : ℂ) + (-t : ℝ) * I := by push_cast; ring
  have h := eisCont_functional z (lambda_line_ne t) (lambda_line_ne' t)
  rw [hrefl] at h
  refine ⟨h, ?_⟩
  rw [h, norm_mul, norm_phi_of_re_eq_half (by simp), one_mul]

/-- **The continuation is the lattice sum's own** (identity theorem). -/
theorem eisCont_unique (z : ℍ) {U : Set ℂ} (hc : IsPreconnected U) {F : ℂ → ℂ} (hF : AnalyticOnNhd ℂ F U)
    (hE : AnalyticOnNhd ℂ (eisCont z) U) {s₀ : ℂ} (hs₀ : s₀ ∈ U) (h1 : 1 < s₀.re)
    (hagree : ∀ s : ℂ, 1 < s.re → F s = eisensteinE s z) : Set.EqOn F (eisCont z) U := by
  have hopen : IsOpen {s : ℂ | 1 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have heq : F =ᶠ[𝓝 s₀] eisCont z := by
    filter_upwards [hopen.mem_nhds h1] with s hs
    rw [hagree s hs, eisCont_eq z hs]
  exact hF.eqOn_of_preconnected_of_eventuallyEq hE hc hs₀ heq

end RH.WaveSystem
