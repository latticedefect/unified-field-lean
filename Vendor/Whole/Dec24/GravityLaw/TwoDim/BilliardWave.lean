import Vendor.Whole.Dec24.GravityLaw.TwoDim.Laplace
import Vendor.Whole.Dec22.HartnollAdelic.WaveCount

/-!
# The billiard's waves solve the wave equation of the half-plane metric

* `heckeWave_waveOpC`: an odd Hecke wave on Hartnoll–Yang's table satisfies `□ψ = −s(1 − s)ψ` for the wave operator of
  `(dx² + dy²)/y²` at every point of `{y > 0}`.
* `exists_waves_of_metric`: there are infinitely many, pairwise orthogonal on the tile, each with `Re s = ½`, so each solves
  `□ψ = −(¼ + (Im s)²)ψ`.

On the proof path: the tree's existence theorem for the billiard's waves becomes one about a metric, whose curvature,
geodesics and area are those of `RH.GravityLaw.TwoDim`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.TwoDim

open MeasureTheory Complex
open RH.BilliardBound (HeckeWave tile upper isOpen_upper)

/-- **A wave on the billiard's table solves the wave equation of the half-plane metric**: `□ψ = −s(1 − s)ψ`. -/
theorem heckeWave_waveOpC {ψ : ℂ → ℂ} {s : ℂ} {lam : ℕ → ℂ} (h : HeckeWave ψ s lam) {p : Coord 2}
    (hp : p ∈ upperHalf) :
    waveOpC (halfPlane 1) (fun q => ψ (cpt q)) p = -(s * (1 - s)) * ψ (cpt p) := by
  have him : 0 < (cpt p).im := by
    have e : (cpt p).im = p 1 := by simp [cpt]
    rw [e]; exact hp
  have hs : ContDiffAt ℝ 2 ψ (cpt p) := by exact_mod_cast (h.smooth 2).contDiffAt (isOpen_upper.mem_nhds him)
  have hl := h.lap ⟨cpt p, him⟩
  rw [waveOpC_halfPlane_eq_neg_hypLap hp hs]
  have e : RH.Paths.Scattering.hypLap ψ (cpt p) = RH.SelbergHalf.lap 2 s * ψ (cpt p) := hl
  rw [e, RH.SelbergHalf.lap]
  push_cast
  ring

/-- **Infinitely many waves of the metric `(dx² + dy²)/y²` on the billiard's tile**: a sequence of odd Hecke waves, pairwise
orthogonal on the tile, each a solution of `□ψ = −(¼ + (Im s)²)ψ` at every point of `{y > 0}`. -/
theorem exists_waves_of_metric : ∃ (ψ : ℕ → ℂ → ℂ) (s : ℕ → ℂ) (lam : ℕ → ℕ → ℂ),
    (∀ j, HeckeWave (ψ j) (s j) (lam j)) ∧
    (∀ i j, i ≠ j → ∫ z in tile, (starRingEnd ℂ) (ψ i z) * ψ j z = 0) ∧
    ∀ j, ∀ p ∈ upperHalf, waveOpC (halfPlane 1) (fun q => ψ j (cpt q)) p =
      -((1 / 4 + (s j).im ^ 2 : ℝ) : ℂ) * ψ j (cpt p) := by
  obtain ⟨ψ, s, lam, h1, h2⟩ := RH.BilliardBound.exists_heckeWave_seq
  refine ⟨ψ, s, lam, h1, h2, fun j p hp => ?_⟩
  rw [heckeWave_waveOpC (h1 j) hp]
  have hre : (s j).re = 1 / 2 := (h1 j).half
  have e : s j * (1 - s j) = ((1 / 4 + (s j).im ^ 2 : ℝ) : ℂ) := by
    apply Complex.ext
    · rw [ofReal_re, mul_re, sub_re, sub_im, one_re, one_im, hre]; ring
    · rw [ofReal_im, mul_im, sub_re, sub_im, one_re, one_im, hre]; ring
  rw [e]

end RH.GravityLaw.TwoDim
