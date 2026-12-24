import Vendor.Whole.Dec24.GravityLaw.WaveRamanujan.Zeros
import Vendor.Whole.Dec24.AlpogePortErh.PortErh

/-!
# The ERH route on the wave, with the tree's proof of ERH

`zeros_on_line_of_factor` takes Alpöge's ERH statement as a hypothesis; here it is supplied by `RH.AlpogePortErh.erh`.
What remains for a wave is `DedekindFactor ψ`.
-/

set_option autoImplicit false

namespace RH.GravityLaw.WaveRamanujan

open RH.BilliardBound

/-- **The zeros of a wave's `Λ` that divides a Dedekind zeta function**: every zero with `Re w > ½` has `Re w = 1`, by the
tree's ERH (`RH.AlpogePortErh.erh`). On the path: `WaveZerosOnLine` with its one input `DedekindFactor`. -/
theorem zeros_on_line_of_dedekindFactor {ψ : ℂ → ℂ} (hF : DedekindFactor ψ) :
    ∀ w : ℂ, 1 / 2 < w.re → mellin (gx ψ) w = 0 → w.re = 1 :=
  zeros_on_line_of_factor RH.AlpogePortErh.erh hF

/-- `WaveZerosOnLine` when every wave's `Λ` divides a Dedekind zeta function, by the tree's ERH. -/
theorem waveZerosOnLine_of_dedekindFactor
    (hF : ∀ (ψ : ℂ → ℂ) (s : ℂ) (lam : ℕ → ℂ), HeckeWave ψ s lam → DedekindFactor ψ) : WaveZerosOnLine :=
  waveZerosOnLine_of_factor RH.AlpogePortErh.erh hF

/-- **Every zero of `Λ` on the centre line, for a wave whose `Λ` divides a Dedekind zeta function**: the zeros with
`Re w > ½` by `zeros_on_line_of_dedekindFactor`, the others through `Λ(w) = −Λ(2 − w)`. On the path: the whole zero set
of the wave's `L`-function from the one input `DedekindFactor`. -/
theorem all_zeros_on_line_of_dedekindFactor {ψ : ℂ → ℂ} {s : ℂ} {lam : ℕ → ℂ} (h : HeckeWave ψ s lam)
    (hF : DedekindFactor ψ) : ∀ w : ℂ, mellin (gx ψ) w = 0 → w.re = 1 := by
  intro w h0
  by_cases hw : 1 / 2 < w.re
  · exact zeros_on_line_of_dedekindFactor hF w hw h0
  · have h0' : mellin (gx ψ) (2 - w) = 0 := by rw [← neg_eq_zero, ← h.fe w]; exact h0
    have := zeros_on_line_of_dedekindFactor hF (2 - w) (by simp; linarith) h0'
    simp at this
    linarith

end RH.GravityLaw.WaveRamanujan
