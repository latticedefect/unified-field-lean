import Vendor.Whole.Dec22.YangMillsTheta.AreaTransform
import Theorems.Thm_RH_riemann_hypothesis

/-!
# From the SU(2) lattice to the critical line

* `tendsto_square`: on the `(N + 1) × (N + 1)` lattice torus at coupling `β = (N + 1)²/(2t)`, the partition function on
  product Haar measure, per one-plaquette `Z_β`, tends to `ymTorus t`.
* `ymTorus_zeros_on_line`: the area transform of the renormalised limit vanishes in `0 < Re s < 1/2` only on `Re s = 1/4`.
* `lattice_yangMills_zeta`: the two, with the transform `Γ(s) ζ(2s)`, in one statement whose only input is the lattice.

On the proof path: `RH.riemann_hypothesis` applied to a gauge theory's partition function, through
`RH.YangMillsTheta.riemannHypothesis_iff_ymTorus`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.YangMillsTheta

open Real Filter Topology

/-- The normalised partition function of the `(N + 1) × (N + 1)` SU(2) lattice torus at coupling `(N + 1)²/(2t)`. -/
def squareLattice (t : ℝ) (N : ℕ) : ℝ :=
  YMCentre.Toy2D.torusZ N N (((N : ℝ) + 1) ^ 2 / (2 * t)) 0 /
    YMCentre.Toy2D.Zβ (((N : ℝ) + 1) ^ 2 / (2 * t)) ^ ((N + 1) * (N + 1))

/-- **The square lattices converge to the continuum torus of area `t`.** -/
theorem tendsto_square {t : ℝ} (ht : 0 < t) : Tendsto (squareLattice t) atTop (𝓝 (ymTorus t)) := by
  have h1 : Tendsto (fun N : ℕ => (N : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hb : Tendsto (fun N : ℕ => ((N : ℝ) + 1) ^ 2 / (2 * t)) atTop atTop :=
    ((tendsto_pow_atTop two_ne_zero).comp h1).atTop_div_const (by positivity)
  refine tendsto_torus (m := fun N => N) (n := fun N => N) ht hb ?_
  refine tendsto_const_nhds.congr fun N => ?_
  have : (N : ℝ) + 1 ≠ 0 := by positivity
  push_cast
  field_simp

/-- **The zeros of the gauge theory's area transform lie on one line.** -/
theorem ymTorus_zeros_on_line {s : ℂ} (h0 : 0 < s.re) (h1 : s.re < 1 / 2)
    (hz : mellin (fun t => (ymRenorm t : ℂ)) s = 0) : s.re = 1 / 4 :=
  riemannHypothesis_iff_ymTorus.1 RH.riemann_hypothesis s h0 h1 hz

/-- **SU(2) lattice Yang–Mills on the torus and `ζ`.** The square lattices have a limit `Z(t)` at every area `t > 0`; the
area transform of `e^{−t} Z(t)` is `Γ(s) ζ(2s)` for `Re s > 1/2`, and with the divergence `√(π/t)/2` subtracted it is
`Γ(s) ζ(2s)` for `0 < Re s < 1/2`, where it vanishes only on `Re s = 1/4`. -/
theorem lattice_yangMills_zeta : ∃ Z : ℝ → ℝ,
    (∀ t : ℝ, 0 < t → Tendsto (squareLattice t) atTop (𝓝 (Z t))) ∧
    (∀ s : ℂ, 1 / 2 < s.re →
      mellin (fun t => ((rexp (-t) * Z t : ℝ) : ℂ)) s = Complex.Gamma s * riemannZeta (2 * s)) ∧
    (∀ s : ℂ, 0 < s.re → s.re < 1 / 2 →
      mellin (fun t => ((rexp (-t) * Z t - √(π / t) / 2 : ℝ) : ℂ)) s = Complex.Gamma s * riemannZeta (2 * s)) ∧
    ∀ s : ℂ, 0 < s.re → s.re < 1 / 2 →
      mellin (fun t => ((rexp (-t) * Z t - √(π / t) / 2 : ℝ) : ℂ)) s = 0 → s.re = 1 / 4 :=
  ⟨ymTorus, fun _ ht => tendsto_square ht, fun _ hs => mellin_ymTorus hs, fun _ h0 h1 => mellin_ymRenorm h0 h1,
    fun _ h0 h1 hz => ymTorus_zeros_on_line h0 h1 hz⟩

end RH.YangMillsTheta
