import Vendor.Whole.Dec30.WaveSystem.TrackC2.CuspDerivative

/-!
# The Eisenstein series of the space of lattices is a wave of the table

Track C2 of the wave system, layer L2b.

**Tree hits used by name.**

| file | name | statement |
|---|---|---|
| `Vendor/Whole/Dec30/WaveSystem/TrackC1/EveryS.lean` | `lap1_eisCont`, `contDiffOn_eisStar` | `ΔE(·, s) = s(1 − s) E(·, s)`; `E*` smooth in the point |
| `Vendor/Whole/Dec24/GravityLaw/ManyPoints/Moebius.lean` | `lap1` | `lap1 φ z = hypLap (φ ∘ ofComplex) z` |
| `Definitions/Def_RH_Triangle_Scattering.lean` | `hypLap`, `phi` | `−y²(∂ₓ² + ∂ᵧ²)`; `φ = Λ(2s − 1)/Λ(2s)` |
| `Vendor/Whole/Dec30/WaveSystem/TrackA/ConstantTerm.lean` | `integral_eisStar_div_eq`, `pt` | `∫₀¹ E(x + iy, s) dx = y^s + φ(s) y^{1−s}` |
| `Vendor/Whole/Dec30/WaveSystem/TrackA/CuspDecay.lean` | `cusp_bound_eis` | `‖E − y^s − φ y^{1−s}‖ ≤ C √y e^{−2πy}/‖Λ(2s)‖`, `y ≥ 1` |
| `TrackC2/Symmetry.lean` | `Es`, `sym_Es`, `Es_coe`, `ofComplex_eq` | `E` is `W`-invariant |
| `TrackC2/CuspDerivative.lean` | `Fs`, `py_Fs_le` | `|∂ᵧE*| ≤ C y^K` for `y ≥ e` |

**Here.** `ctE s y = y^s + φ(s) y^{1−s}`, `ctE' s y = s y^{s−1} + φ(s)(1 − s) y^{−s}`; `hypLap_pt`;
**`wave_Es`**: for `s ∉ {0, ½, 1}` with `Λ(2s) ≠ 0`, `Wave (Es s) (s(1 − s)) (ctE s) (ctE' s)`.

**What is not here.** The realisation in `L²(tile)` (`Realisation.lean`).
-/

set_option autoImplicit false

noncomputable section

namespace RH.WaveSystem.TrackC2

open Complex MeasureTheory Set Filter
open UpperHalfPlane hiding I
open scoped Topology Real
open RH.BilliardBound (px py pxx pyy upper mem_upper)
open RH.Paths.Scattering (eisStar hypLap phi)
open RH.WaveSystem (eisCont)

/-- The constant term of `E(·, s)`: `y^s + φ(s) y^{1−s}`. -/
def ctE (s : ℂ) (y : ℝ) : ℂ := (y : ℂ) ^ s + phi s * (y : ℂ) ^ (1 - s)

/-- Its derivative: `s y^{s−1} + φ(s)(1 − s) y^{−s}`. -/
def ctE' (s : ℂ) (y : ℝ) : ℂ := s * (y : ℂ) ^ (s - 1) + phi s * ((1 - s) * (y : ℂ) ^ (-s))

theorem hasDerivAt_ofReal_cpow' (c : ℂ) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (fun y : ℝ => (y : ℂ) ^ c) (c * (y : ℂ) ^ (c - 1)) y :=
  (Complex.hasStrictDerivAt_cpow_const (c := c) (Complex.ofReal_mem_slitPlane.2 hy)).hasDerivAt.comp_ofReal

theorem hasDerivAt_ctE (s : ℂ) {y : ℝ} (hy : 0 < y) : HasDerivAt (ctE s) (ctE' s y) y := by
  have h := (hasDerivAt_ofReal_cpow' s hy).add ((hasDerivAt_ofReal_cpow' (1 - s) hy).const_mul (phi s))
  refine h.congr_deriv ?_
  simp only [ctE']
  rw [show (1 : ℂ) - s - 1 = -s by ring]

theorem hasDerivAt_ctE' (s : ℂ) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (ctE' s) (-((s * (1 - s)) / ((y : ℂ) ^ 2)) * ctE s y) y := by
  have h := ((hasDerivAt_ofReal_cpow' (s - 1) hy).const_mul s).add
    (((hasDerivAt_ofReal_cpow' (-s) hy).const_mul (1 - s)).const_mul (phi s))
  refine h.congr_deriv ?_
  have hy0 : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hy.ne'
  have e1 : (y : ℂ) ^ (s - 1 - 1) = (y : ℂ) ^ s / (y : ℂ) ^ 2 := by
    rw [show s - 1 - 1 = s - 2 by ring, Complex.cpow_sub _ _ hy0, Complex.cpow_two]
  have e2 : (y : ℂ) ^ (-s - 1) = (y : ℂ) ^ (1 - s) / (y : ℂ) ^ 2 := by
    rw [show -s - 1 = (1 - s) - 2 by ring, Complex.cpow_sub _ _ hy0, Complex.cpow_two]
  rw [e1, e2, ctE]
  field_simp
  ring

theorem measurable_ctE (s : ℂ) : Measurable (ctE s) := by
  unfold ctE
  exact (Complex.measurable_ofReal.pow_const s).add (measurable_const.mul (Complex.measurable_ofReal.pow_const _))

/-- `hypLap` at `x + iy` in the coordinates of the table. -/
theorem hypLap_pt (F : ℂ → ℂ) (p : ℝ × ℝ) :
    hypLap F (p.1 + p.2 * I) = -((p.2 : ℂ) ^ 2) * (pxx F p + pyy F p) := by
  have h1 : ((p.1 : ℂ) + (p.2 : ℂ) * I).re = p.1 := by simp
  have h2 : ((p.1 : ℂ) + (p.2 : ℂ) * I).im = p.2 := by simp
  simp only [hypLap, h1, h2]
  rfl

theorem Es_eq_Fs (s : ℂ) : Es s = fun w => Fs s w / completedRiemannZeta (2 * s) := rfl

theorem Es_pt (s : ℂ) {y : ℝ} (hy : 0 < y) (x : ℝ) :
    Es s (x + y * I) = eisStar (RH.WaveSystem.TrackA.pt hy x) s / completedRiemannZeta (2 * s) := by
  rw [Es, ofComplex_eq (mem_upper hy)]
  rfl

/-- **The Eisenstein series is a wave of the table**: `W`-invariant, `C²`, `−y²ΔₑE = s(1 − s)E`, constant term
`y^s + φ(s) y^{1−s}`, decaying like `√y e^{−2πy}` after the constant term is removed, with `∂ᵧ` of polynomial growth. -/
theorem wave_Es {s : ℂ} (h0 : s ≠ 0) (h12 : s ≠ 1 / 2) (h1 : s ≠ 1) (hΛ : completedRiemannZeta (2 * s) ≠ 0) :
    Wave (Es s) (s * (1 - s)) (ctE s) (ctE' s) where
  smooth := by
    rw [Es_eq_Fs]
    have := (RH.WaveSystem.TrackC1.contDiffOn_eisStar h0 h12 h1 2).div_const (completedRiemannZeta (2 * s))
    exact_mod_cast this
  sym := sym_Es s
  eigen := by
    intro p hp
    set z : ℍ := ⟨p.1 + p.2 * I, by simpa using hp⟩
    have hl := RH.WaveSystem.TrackC1.lap1_eisCont h0 h12 h1 z
    change hypLap (Es s) (p.1 + p.2 * I) = s * (1 - s) * eisCont z s at hl
    rw [hypLap_pt, ← Es_coe] at hl
    have hp2 : ((p.2 : ℂ)) ^ 2 ≠ 0 := pow_ne_zero 2 (Complex.ofReal_ne_zero.2 hp.ne')
    change -((p.2 : ℂ) ^ 2) * (pxx (Es s) p + pyy (Es s) p) = s * (1 - s) * fv (Es s) p at hl
    have e : pxx (Es s) p + pyy (Es s) p = -(s * (1 - s)) * fv (Es s) p / (p.2 : ℂ) ^ 2 := by
      rw [eq_div_iff hp2]; linear_combination -hl
    rw [e]; ring
  ct := by
    intro y hy
    simp_rw [Es_pt s hy]
    exact RH.WaveSystem.TrackA.integral_eisStar_div_eq hy h0 h12 h1 hΛ
  deriv_a := fun y hy => hasDerivAt_ctE s hy
  deriv_a' := fun y hy => hasDerivAt_ctE' s hy
  meas := measurable_ctE s
  decay := by
    obtain ⟨C, hC, h⟩ := RH.WaveSystem.TrackA.cusp_bound_eis s.re s.re
    refine ⟨C / ‖completedRiemannZeta (2 * s)‖, fun x y hy => ?_⟩
    have hy0 : 0 < y := by linarith
    have hb := h (RH.WaveSystem.TrackA.pt hy0 x) (by simpa using hy) s le_rfl le_rfl h0 h12 h1 hΛ
    simp only [RH.WaveSystem.TrackA.pt_im] at hb
    rw [Es_pt s hy0, ctE]
    calc _ ≤ C * Real.sqrt y * Real.exp (-(2 * π) * y) / ‖completedRiemannZeta (2 * s)‖ := hb
      _ = C / ‖completedRiemannZeta (2 * s)‖ * Real.sqrt y * Real.exp (-(2 * π) * y) := by ring
  growth := by
    obtain ⟨C, K, hC, hK, h⟩ := py_Fs_le h0 h12 h1
    set K₂ : ℝ := |s.re - 1| + |s.re|
    set Km : ℝ := max K K₂
    refine ⟨C / ‖completedRiemannZeta (2 * s)‖ + (‖s‖ + ‖phi s‖ * ‖1 - s‖), Km, Real.exp 1, fun x y hy => ?_⟩
    have hy1 : 1 ≤ y := le_trans (Real.one_le_exp (by norm_num)) hy
    have hy0 : 0 < y := by linarith
    have hpy : py (Es s) (x, y) = py (Fs s) (x, y) / completedRiemannZeta (2 * s) := by
      rw [Es_eq_Fs]; exact deriv_div_const _
    have hΛn : 0 < ‖completedRiemannZeta (2 * s)‖ := norm_pos_iff.2 hΛ
    have h1' : ‖py (Es s) (x, y)‖ ≤ C / ‖completedRiemannZeta (2 * s)‖ * y ^ Km := by
      rw [hpy, norm_div]
      calc ‖py (Fs s) (x, y)‖ / ‖completedRiemannZeta (2 * s)‖ ≤ C * y ^ K / ‖completedRiemannZeta (2 * s)‖ := by
            gcongr; exact h (x, y) hy
        _ ≤ C * y ^ Km / ‖completedRiemannZeta (2 * s)‖ := by
            gcongr; exact le_max_left _ _
        _ = C / ‖completedRiemannZeta (2 * s)‖ * y ^ Km := by ring
    have hp1 : ‖(y : ℂ) ^ (s - 1)‖ ≤ y ^ Km := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hy0]
      refine Real.rpow_le_rpow_of_exponent_le hy1 (le_trans ?_ (le_max_right _ _))
      simp only [Complex.sub_re, Complex.one_re]
      exact le_trans (le_abs_self _) (le_add_of_nonneg_right (abs_nonneg _))
    have hp2 : ‖(y : ℂ) ^ (-s)‖ ≤ y ^ Km := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hy0]
      refine Real.rpow_le_rpow_of_exponent_le hy1 (le_trans ?_ (le_max_right _ _))
      simp only [Complex.neg_re]
      exact le_trans (neg_le_abs _) (le_add_of_nonneg_left (abs_nonneg _))
    have h2' : ‖ctE' s y‖ ≤ (‖s‖ + ‖phi s‖ * ‖1 - s‖) * y ^ Km := by
      unfold ctE'
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul, norm_mul]
      have := Real.rpow_nonneg hy0.le Km
      calc ‖s‖ * ‖(y : ℂ) ^ (s - 1)‖ + ‖phi s‖ * (‖1 - s‖ * ‖(y : ℂ) ^ (-s)‖)
          ≤ ‖s‖ * y ^ Km + ‖phi s‖ * (‖1 - s‖ * y ^ Km) := by gcongr
        _ = (‖s‖ + ‖phi s‖ * ‖1 - s‖) * y ^ Km := by ring
    calc ‖py (Es s) (x, y) - ctE' s y‖ ≤ ‖py (Es s) (x, y)‖ + ‖ctE' s y‖ := norm_sub_le _ _
      _ ≤ C / ‖completedRiemannZeta (2 * s)‖ * y ^ Km + (‖s‖ + ‖phi s‖ * ‖1 - s‖) * y ^ Km := add_le_add h1' h2'
      _ = (C / ‖completedRiemannZeta (2 * s)‖ + (‖s‖ + ‖phi s‖ * ‖1 - s‖)) * y ^ Km := by ring

end RH.WaveSystem.TrackC2
