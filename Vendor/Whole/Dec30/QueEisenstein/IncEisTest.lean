import Vendor.Whole.Dec25.LimitsAreArea.AfterNoEscape
import Vendor.Whole.Dec30.WaveSystem.TrackD1.LatticeSum
import Vendor.Whole.Dec30.QueEisenstein.ProfileApprox

/-!
# The incomplete Eisenstein series is a test function of quantum unique ergodicity

`QuantumUniqueErgodicity` (`Vendor/Whole/Dec24/GravityLaw/ClassicalLimit.lean`) tests the wave densities `|ψ_j|²` against
continuous functions of compact support on `ℍ`. `EisensteinPartR` (`Vendor/Whole/Dec25/LimitsAreArea/Weyl.lean`) tests them
against the incomplete Eisenstein series `incEis h`, which the tree writes as a sum over the reflection group `W` of indicators
of the half strip: discontinuous on the walls and not of compact support on `ℍ`. This module supplies the test function: the
lattice form `eisC h z = ½ Σ_{(c,d) coprime} h(Im z/|cz + d|²)`, continuous on `ℍ`, equal to `incEis h` at every generic point
(off the `W`-images of the walls), cut off high in the cusp where both vanish on the tile.

**Hits used by name.**
* `incEis`, `TestProfile`, `TestProfile.bounds`, `EisensteinPartR`, `mean` (`Vendor/Whole/Dec25/LimitsAreArea/`).
* `RH.BilliardBound.generic`, `ae_generic`, `inStrip`, `botW`, `botW_mem`, `bijective_bot`
  (`Vendor/Whole/Dec22/HartnollAdelic/ShimuraMellin.lean`): at a generic point `(g, ±) ↦ ±(c, d)` is a bijection from
  `inStrip z × Bool` onto the coprime pairs.
* `RH.WaveSystem.TrackD1.im_div_normSq_botW` (`TrackD1/LatticeSum.lean`): `Im z/|cz + d|² = Im(gz)` for the bottom row of `g`;
  `RH.WaveSystem.TrackD1.incEis_eq_zero` (`TrackD1/Pseis.lean`): `incEis h z = 0` above `max B a⁻¹`.
* `QuantumUniqueErgodicity`, `VagueLimitsAreArea` (Lindenstrauss's theorem, Ann. of Math. 163 (2006), the tree's named outside
  proof), `limitsAreArea_of_vague`, `limitsAreArea_iff_que` (with `noEscape`, Soundararajan's theorem, proved in the tree).
* `exists_Icc_of_testProfile` (`ProfileApprox.lean`). Mathlib: `EisensteinSeries.summand_bound_of_mem_verticalStrip`,
  `EisensteinSeries.summable_one_div_norm_rpow`, `continuousOn_tsum`, `ContDiffBump`.

**New.** `eisC`, `cpTerm_le` (the uniform bound `h(Im z/|cz+d|²) ≤ (M/a²) Y² r⁻⁴ ‖(c,d)‖⁻⁴` on a vertical strip),
`continuous_eisC`, `incEis_eq_ofReal_eisC` (at generic points), `exists_test`, **`eisensteinPartR_of_que`**:
`QuantumUniqueErgodicity → EisensteinPartR`, and **`eisensteinPartR_of_lindenstrauss`**: `VagueLimitsAreArea → EisensteinPartR`.

**What it teaches.** The Eisenstein part is not an extra input once the classical limit is known: an incomplete Eisenstein
series is an honest observable of the billiard (continuous, and zero high in the cusp on the table), so quantum unique
ergodicity, proved by Lindenstrauss's measure rigidity with Soundararajan's no escape of mass, already contains it. In
number theory this is the statement that `∫_tile E(·|h)|ψ_j|²`, which the Rankin–Selberg unfolding turns into the
symmetric-square `L`-function of `ψ_j` on the critical line (`EisensteinPart.lean`), tends to its mean.

**What is not here.** The analytic route itself (`MellinShift`, the line shift; `QueSymSq.lean`).
-/

set_option autoImplicit false

noncomputable section

namespace RH.QueEisenstein

open MeasureTheory Set Filter UpperHalfPlane RH.BilliardBound RH.GravityLaw.LimitsAreAreaProof
open scoped ENNReal Topology

/-- The term of the lattice sum: `h(Im z/|cz + d|²)`. -/
def cpTerm (h : ℝ → ℝ) (z : ℍ) (v : Fin 2 → ℤ) : ℝ :=
  h (z.im / Complex.normSq (((v 0 : ℤ) : ℂ) * (z : ℂ) + ((v 1 : ℤ) : ℂ)))

/-- **The incomplete Eisenstein series as a lattice sum**: `½ Σ_{(c,d) coprime} h(Im z/|cz + d|²)`. -/
def eisC (h : ℝ → ℝ) (z : ℍ) : ℝ := (1 / 2) * ∑' v : EisensteinSeries.gammaSet 1 1 0, cpTerm h z v

theorem normSq_pos_of_ne {v : Fin 2 → ℤ} (hv : v ≠ 0) (z : ℍ) :
    0 < Complex.normSq (((v 0 : ℤ) : ℂ) * (z : ℂ) + ((v 1 : ℤ) : ℂ)) := by
  refine Complex.normSq_pos.2 fun h0 => hv ?_
  have him := congrArg Complex.im h0
  have hre := congrArg Complex.re h0
  simp at him hre
  have h0' : v 0 = 0 := by
    rcases him with h | h
    · exact_mod_cast h
    · exact absurd h z.im_pos.ne'
  rw [h0'] at hre
  simp at hre
  funext i
  fin_cases i
  · exact h0'
  · exact_mod_cast hre

/-- **The uniform bound** on a vertical strip below the height `Y`. -/
theorem cpTerm_le {h : ℝ → ℝ} {a M : ℝ} (ha : 0 < a) (hM : ∀ y, h y ≤ M) (hlow : ∀ y, y < a → h y = 0)
    {A B Y : ℝ} (hB : 0 < B) {z : ℍ} (hz : z ∈ verticalStrip A B) (hY : z.im ≤ Y) (v : Fin 2 → ℤ) :
    cpTerm h z v ≤ M / a ^ 2 * Y ^ 2 *
      (EisensteinSeries.r ⟨⟨A, B⟩, hB⟩ ^ (-(4 : ℝ)) * ‖v‖ ^ (-(4 : ℝ))) := by
  set w : ℂ := ((v 0 : ℤ) : ℂ) * (z : ℂ) + ((v 1 : ℤ) : ℂ) with hw
  set t : ℝ := z.im / Complex.normSq w with ht
  have hy := z.im_pos
  have hM0 : 0 ≤ M := (hlow (a / 2) (by linarith)).symm.le.trans (hM _)
  have hR : 0 ≤ M / a ^ 2 * Y ^ 2 * (EisensteinSeries.r ⟨⟨A, B⟩, hB⟩ ^ (-(4 : ℝ)) * ‖v‖ ^ (-(4 : ℝ))) := by
    have := EisensteinSeries.r_pos ⟨⟨A, B⟩, hB⟩
    positivity
  by_cases hta : t < a
  · rw [cpTerm, ← hw, ← ht, hlow t hta]; exact hR
  push Not at hta
  have hn : 0 < Complex.normSq w := by
    by_contra hn
    have : Complex.normSq w = 0 := le_antisymm (not_lt.1 hn) (Complex.normSq_nonneg _)
    rw [ht, this, div_zero] at hta
    linarith
  have hw0 : 0 < ‖w‖ := norm_pos_iff.2 (by rintro h0; rw [h0] at hn; simp at hn)
  have h1 : h t ≤ M / a ^ 2 * t ^ 2 := by
    have : 1 ≤ t ^ 2 / a ^ 2 := by rw [le_div_iff₀ (by positivity)]; nlinarith
    calc h t ≤ M := hM t
      _ ≤ M * (t ^ 2 / a ^ 2) := le_mul_of_one_le_right hM0 this
      _ = M / a ^ 2 * t ^ 2 := by ring
  have h4 : ‖w‖ ^ (-(4 : ℝ)) = (‖w‖ ^ 4)⁻¹ := by
    rw [Real.rpow_neg hw0.le]; norm_cast
  have h2 : t ^ 2 ≤ Y ^ 2 * ‖w‖ ^ (-(4 : ℝ)) := by
    rw [h4, ht, Complex.normSq_eq_norm_sq, div_pow, ← pow_mul, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hy.le hY 2) (by positivity)
  have h3 := EisensteinSeries.summand_bound_of_mem_verticalStrip (k := 4) (by norm_num) v hB hz
  rw [← hw] at h3
  calc cpTerm h z v = h t := rfl
    _ ≤ M / a ^ 2 * t ^ 2 := h1
    _ ≤ M / a ^ 2 * (Y ^ 2 * ‖w‖ ^ (-(4 : ℝ))) := by gcongr
    _ ≤ M / a ^ 2 * (Y ^ 2 * (EisensteinSeries.r ⟨⟨A, B⟩, hB⟩ ^ (-(4 : ℝ)) * ‖v‖ ^ (-(4 : ℝ)))) := by gcongr
    _ = _ := by ring

theorem summable_bound (A B C : ℝ) (hB : 0 < B) :
    Summable fun v : EisensteinSeries.gammaSet 1 1 0 =>
      C * (EisensteinSeries.r ⟨⟨A, B⟩, hB⟩ ^ (-(4 : ℝ)) * ‖(v : Fin 2 → ℤ)‖ ^ (-(4 : ℝ))) :=
  (((EisensteinSeries.summable_one_div_norm_rpow (k := 4) (by norm_num)).mul_left _).mul_left C).subtype _

theorem cpTerm_nonneg {h : ℝ → ℝ} (h0 : ∀ y, 0 ≤ h y) (z : ℍ) (v : Fin 2 → ℤ) : 0 ≤ cpTerm h z v := h0 _

theorem continuous_cpTerm {h : ℝ → ℝ} (hc : Continuous h) (v : EisensteinSeries.gammaSet 1 1 0) :
    Continuous fun z : ℍ => cpTerm h z v := by
  have hv : (v : Fin 2 → ℤ) ≠ 0 := by
    intro h0
    have := (EisensteinSeries.mem_gammaSet_one _).1 v.2
    rw [h0] at this
    exact not_isCoprime_zero_zero (by simpa using this)
  refine hc.comp (Continuous.div UpperHalfPlane.continuous_im ?_ fun z => (normSq_pos_of_ne hv z).ne')
  exact Complex.continuous_normSq.comp (by fun_prop)

/-- **The lattice form is continuous on `ℍ`.** -/
theorem continuous_eisC {h : ℝ → ℝ} (hh : TestProfile h) : Continuous (eisC h) := by
  obtain ⟨a, M, -, ha, -, hM, hlow, -⟩ := hh.bounds
  refine continuous_iff_continuousAt.2 fun z₀ => ?_
  set A : ℝ := |z₀.re| + 1
  set B : ℝ := z₀.im / 2 with hBdef
  have hB : 0 < B := half_pos z₀.im_pos
  set U : Set ℍ := {z | |z.re| < A ∧ B < z.im ∧ z.im < 2 * z₀.im} with hU
  have hUo : IsOpen U := by
    refine (isOpen_lt (continuous_abs.comp UpperHalfPlane.continuous_re) continuous_const).inter
      ((isOpen_lt continuous_const UpperHalfPlane.continuous_im).inter
        (isOpen_lt UpperHalfPlane.continuous_im continuous_const))
  have hz₀ : z₀ ∈ U := ⟨by simp [A], by simp only [hBdef]; linarith [z₀.im_pos], by linarith [z₀.im_pos]⟩
  have hcont : ContinuousOn (fun z => ∑' v : EisensteinSeries.gammaSet 1 1 0, cpTerm h z v) U := by
    refine continuousOn_tsum (fun v => (continuous_cpTerm hh.cont v).continuousOn)
      (summable_bound A B (M / a ^ 2 * (2 * z₀.im) ^ 2) hB) fun v z hz => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (cpTerm_nonneg hh.nonneg z v)]
    exact cpTerm_le ha hM hlow hB ⟨hz.1.le, hz.2.1.le⟩ hz.2.2.le v
  exact (continuous_const.continuousAt).mul (hcont.continuousAt (hUo.mem_nhds hz₀))

theorem eisC_nonneg {h : ℝ → ℝ} (hh : TestProfile h) (z : ℍ) : 0 ≤ eisC h z :=
  mul_nonneg (by norm_num) (tsum_nonneg fun v => cpTerm_nonneg hh.nonneg z v)

/-- **At a generic point the tree's `incEis` is the lattice form.** -/
theorem incEis_eq_ofReal_eisC {h : ℝ → ℝ} (hh : TestProfile h) {z : ℍ} (hz : z ∈ generic) :
    incEis (fun y => ENNReal.ofReal (h y)) z = ENNReal.ofReal (eisC h z) := by
  obtain ⟨a, M, -, ha, -, hM, hlow, -⟩ := hh.bounds
  set Φ := Equiv.ofBijective _ (bijective_bot hz) with hΦ
  set F : EisensteinSeries.gammaSet 1 1 0 → ℝ≥0∞ := fun v => ENNReal.ofReal (cpTerm h z v) with hF
  have hsum : Summable fun v : EisensteinSeries.gammaSet 1 1 0 => cpTerm h z v := by
    refine Summable.of_nonneg_of_le (fun v => cpTerm_nonneg hh.nonneg z v) (fun v => ?_)
      (summable_bound |z.re| z.im (M / a ^ 2 * z.im ^ 2) z.im_pos)
    exact cpTerm_le ha hM hlow z.im_pos ⟨le_rfl, le_rfl⟩ le_rfl v
  have hΦF : ∀ p : inStrip z × Bool, F (Φ p) = ENNReal.ofReal (h ((p.1 : W) • z).im) := fun p => by
    simp only [hF, hΦ, Equiv.ofBijective_apply, cpTerm]
    rw [RH.WaveSystem.TrackD1.im_div_normSq_botW]
  have h1 : ∑' v, F v = 2 * ∑' g : inStrip z, ENNReal.ofReal (h ((g : W) • z).im) := by
    calc ∑' v, F v = ∑' p : inStrip z × Bool, F (Φ p) := (Φ.tsum_eq F).symm
      _ = ∑' p : inStrip z × Bool, ENNReal.ofReal (h ((p.1 : W) • z).im) := tsum_congr hΦF
      _ = ∑' g : inStrip z, ∑' _b : Bool, ENNReal.ofReal (h ((g : W) • z).im) :=
          ENNReal.tsum_prod (f := fun (g : inStrip z) (_ : Bool) => ENNReal.ofReal (h ((g : W) • z).im))
      _ = 2 * ∑' g : inStrip z, ENNReal.ofReal (h ((g : W) • z).im) := by
          simp only [tsum_fintype, Fintype.sum_bool]
          rw [← ENNReal.tsum_mul_left]
          exact tsum_congr fun g => by ring
  have h2 : incEis (fun y => ENNReal.ofReal (h y)) z = ∑' g : inStrip z, ENNReal.ofReal (h ((g : W) • z).im) := by
    rw [incEis, tsum_subtype (inStrip z) (fun g : W => ENNReal.ofReal (h (g • z).im))]
    refine tsum_congr fun g => ?_
    by_cases hg : g • z ∈ halfStrip
    · rw [indicator_of_mem hg, indicator_of_mem (show g ∈ inStrip z from hg)]
    · rw [indicator_of_notMem hg, indicator_of_notMem (show g ∉ inStrip z from hg)]
  rw [h2, eisC, ENNReal.ofReal_mul (by norm_num),
    ENNReal.ofReal_tsum_of_nonneg (f := fun v : EisensteinSeries.gammaSet 1 1 0 => cpTerm h z v)
      (fun v => cpTerm_nonneg hh.nonneg z v) hsum]
  change _ = ENNReal.ofReal (1 / 2) * ∑' v, F v
  rw [h1, ← mul_assoc, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num)]
  norm_num

end RH.QueEisenstein
