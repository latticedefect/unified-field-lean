import Vendor.Whole.Dec24.GravityLaw.Root.OpenInputs
import Vendor.Whole.Dec25.WaveEdge.OffReal

/-!
# The edge of the strip is its real point

`RH.GravityLaw.Root.WaveEdge` asks that the completed `L`-function `Λ` of every odd Hecke wave has no zero on `Re w = 3/2`.
`RH.GravityLaw.WaveRamanujan.lambda_ne_zero_edge_of_im_ne` (`OffReal.lean`) proves it at every point of that line except
`w = 3/2`. So the open input is one number for each wave:

* `waveEdge_iff_real`: `WaveEdge ↔ ∀ waves, Λ(3/2) ≠ 0`.
* `zeros_on_line_of_real`: with `WaveZerosOnLine` and `Λ(3/2) ≠ 0`, every zero of `Λ` is on `Re w = 1`.

`Λ(3/2) ≠ 0` is the hypothesis of `RH.PrimeLayer.stMoment_one_of_edge` (the first Sato–Tate moment), so that theorem's
hypothesis and the open input are now the same statement.

What is not here: `Λ(3/2) ≠ 0`.

On the proof path: the open input `WaveEdge` of `RH.GravityLaw.Root.OpenInputs`, reduced to its real point.
-/

set_option autoImplicit false

namespace RH.GravityLaw.Root

open RH.BilliardBound RH.GravityLaw

/-- **The edge is its real point.** -/
theorem waveEdge_iff_real :
    WaveEdge ↔ ∀ (ψ : ℂ → ℂ) (s : ℂ) (lam : ℕ → ℂ), HeckeWave ψ s lam → mellin (gx ψ) (3 / 2) ≠ 0 := by
  constructor
  · intro H ψ s lam h
    exact H ψ s lam h (3 / 2) (by norm_num)
  · intro H ψ s lam h w hw
    by_cases hi : w.im = 0
    · have e : w = 3 / 2 := by
        apply Complex.ext
        · rw [hw]; norm_num
        · rw [hi]; norm_num
      rw [e]
      exact H ψ s lam h
    · exact WaveRamanujan.lambda_ne_zero_edge_of_im_ne h hw hi

/-- **Every zero on the centre line, from the open strip and one number.** -/
theorem zeros_on_line_of_real {ψ : ℂ → ℂ} {s : ℂ} {lam : ℕ → ℂ} (h : HeckeWave ψ s lam)
    (hopen : ∀ w : ℂ, 1 / 2 < w.re → w.re < 3 / 2 → mellin (gx ψ) w = 0 → w.re = 1)
    (hreal : mellin (gx ψ) (3 / 2) ≠ 0) : ∀ w : ℂ, mellin (gx ψ) w = 0 → w.re = 1 := by
  refine WaveRamanujan.zeros_on_line_of_edge h hopen fun w hw => ?_
  by_cases hi : w.im = 0
  · have e : w = 3 / 2 := by
      apply Complex.ext
      · rw [hw]; norm_num
      · rw [hi]; norm_num
    rw [e]
    exact hreal
  · exact WaveRamanujan.lambda_ne_zero_edge_of_im_ne h hw hi

end RH.GravityLaw.Root
