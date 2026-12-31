import Vendor.Whole.Dec28.CircleTime.SlopeRefused
import Vendor.Whole.Dec25.RootIILimit.DirQuiet
import Vendor.Whole.Dec25.RootIILimit.SpeedGround

/-!
# The circle of tables at small coupling is a string: definitions

`N` tables on a circle, coupling `g`, vacuum `Ω_g = vac T N` at `ε = g⁻⁴`. At small `g` the tables sit within `C_N g` of each other and the
circle moves like a free closed string of `N` points. The proof is in `NOTES.md`.

* `nu N k = 2 sin(πk/N)`: the frequencies of the closed string of `N` points. `circ N f`: the kernel on the circle of the function `f` of the frequency;
  `act f c`, `quad f c c'`: its action and its form.
* `sigF`, `cosF`: half the phase of the commutator, and the real part, in real time; `box m i`: the average over the `2m + 1` points nearest `i`.
* `strPhase g c = ∑_j c_j log y_j / g`, `kick T N g c = e^{i strPhase g c} Ω_g`: the vacuum after a kick `c_j` of each table in the direction of its height.
  These are the vertex operators of the string.
* Statements used between the files: `GroundUpper`, `DefectSmall`, `Spread` (the vacuum), `OneStep`, `NearRest` (its kicks evolve as those of a string).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.GravityLaw.FreeString

open MeasureTheory Set UpperHalfPlane Filter RH.BilliardBound RH.GravityLaw.ManyPoints RH.GravityLaw.RootIILimit RH.GravityLaw.CircleTime

open scoped Topology InnerProductSpace NNReal ComplexConjugate Real

/-! ## 1. The closed string of `N` points -/

/-- The frequencies of the closed string of `N` points: `2 sin(πk/N)`. Their squares are the eigenvalues of `u ↦ 2u_i − u_{i+1} − u_{i−1}`. -/
def nu (N k : ℕ) : ℝ := 2 * Real.sin (π * k / N)

/-- The kernel on the circle of `N` points of the function `f` of the frequency. -/
def circ (N : ℕ) (f : ℝ → ℝ) (x : ℝ) : ℝ := (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, f (nu N k) * Real.cos (2 * π * k * x / N)

variable {N : ℕ}

/-- The function `f` of the frequency applied to a vector. -/
def act (f : ℝ → ℝ) (c : Fin N → ℝ) (i : Fin N) : ℝ := ∑ j : Fin N, circ N f ((i : ℝ) - (j : ℝ)) * c j

/-- The form of the function `f` of the frequency. -/
def quad (f : ℝ → ℝ) (c c' : Fin N → ℝ) : ℝ := ∑ i, c i * act f c' i

/-- The kick decays: `e^{−2sν}`. -/
def dampF (s ν : ℝ) : ℝ := Real.exp (-(2 * s * ν))

/-- The energy spent: `∫₀^s e^{−4rν} dr`. -/
def costF (s ν : ℝ) : ℝ := if ν = 0 then s else (1 - Real.exp (-(4 * s * ν))) / (4 * ν)

/-- The Green function of the string without its centre of mass: `1/(2ν)`. -/
def covF (ν : ℝ) : ℝ := if ν = 0 then 0 else 1 / (2 * ν)

/-- The signal of the string: `sin(2σν)/(2ν)`, `σ` at `ν = 0`. At `σ = τN/(2L)`, after the real time `τ`, two kicks commute up to the phase `2 quad (sigF σ) c c'`. -/
def sigF (σ ν : ℝ) : ℝ := if ν = 0 then σ else Real.sin (2 * σ * ν) / (2 * ν)

/-- The real part of the Green function after a real time, without the centre of mass: `cos(2σν)/(2ν)`. -/
def cosF (σ ν : ℝ) : ℝ := if ν = 0 then 0 else Real.cos (2 * σ * ν) / (2 * ν)

/-- **The average over the `2m + 1` points nearest `i`**, as a vector of the string: the number of `l ∈ {−m, …, m}` with `i + l = j` on the circle, over `2m + 1`. -/
def box (m : ℕ) (i j : Fin N) : ℝ :=
  ((2 * m + 1 : ℕ) : ℝ)⁻¹ * ((Finset.range (2 * m + 1)).filter fun l => ((i : ℕ) + l + m * (N - 1)) % N = (j : ℕ) % N).card

/-! ## 2. Kicks -/

/-- The logarithm of the height. -/
def logIm (w : ℂ) : ℝ := Real.log w.im

theorem logIm_contDiffOn : ContDiffOn ℝ 1 logIm upper :=
  Complex.imCLM.contDiff.contDiffOn.log fun _ (hw : 0 < _) => hw.ne'

theorem logIm_slope (z : ℍ) : |z.im * fderiv ℝ logIm z 1| ≤ 1 ∧ |z.im * fderiv ℝ logIm z Complex.I| ≤ 1 := by
  unfold logIm
  rw [fderiv_logIm, fderiv_logIm]
  simp

/-- `∑_j c_j log y_j / g`. -/
def strPhase (g : ℝ) (c : Fin N → ℝ) : C(Fin N → ℍ, ℝ) := phiC logIm_contDiffOn fun j => c j / g

theorem strPhase_apply (g : ℝ) (c : Fin N → ℝ) (z : Fin N → ℍ) : strPhase g c z = ∑ j, c j / g * Real.log (z j).im := rfl

theorem cpl_nonneg (g : ℝ) : 0 ≤ (g ^ 4)⁻¹ := by positivity

section lattice

variable {κ : Type*} (T : WaveSystem κ)

/-- **The vacuum of `N` tables after a kick `c_j` of each table in the direction of its height.** -/
def kick (N : ℕ) [NeZero N] (g : ℝ) (c : Fin N → ℝ) : HN N := phaseOp (strPhase g c) (vac T N (cpl_nonneg g))

/-! ## 3. The statements between the files -/

/-- The energy of the vacuum is at most that of the string, in both directions of the table. -/
def GroundUpper (N : ℕ) [NeZero N] : Prop := ∀ δ : ℝ, 0 < δ → ∃ g₀ : ℝ, 0 < g₀ ∧ ∀ g : ℝ, 0 < g → g < g₀ →
  g ^ 2 * lamN T N 0 (g ^ 4)⁻¹ ≤ 2 * ∑ k ∈ Finset.range N, nu N k + δ

/-- **The vacuum is annihilated by the lowering operators of the string**, up to a small error: `a_j = g y_j ∂_{y_j} + g⁻¹ (K log y)_j`, `K = circ id`. -/
def DefectSmall (N : ℕ) [NeZero N] : Prop := ∀ δ : ℝ, 0 < δ → ∃ g₀ : ℝ, 0 < g₀ ∧ ∀ g : ℝ, 0 < g → g < g₀ →
  ∃ q : QN N, embN N q = vac T N (cpl_nonneg g) ∧ ∃ a : Fin N → HN N,
    (∀ j, (a j : (Fin N → ℍ) → ℂ) =ᵐ[muN N] fun z => (g : ℂ) * (q : GS N) (some (j, false)) z +
      ((g⁻¹ * act id (fun k => Real.log (z k).im) j : ℝ) : ℂ) * embN N q z) ∧ ∑ j, ‖a j‖ ^ 2 ≤ δ

/-- In the vacuum the heights of two tables differ by at most `C_N g` in the mean square. -/
def Spread (N : ℕ) [NeZero N] : Prop := ∃ C g₀ : ℝ, 0 ≤ C ∧ 0 < g₀ ∧ ∀ g : ℝ, 0 < g → g < g₀ → ∀ i j : Fin N, ∃ b : HN N,
  ((b : (Fin N → ℍ) → ℂ) =ᵐ[muN N] fun z => (((Real.log (z i).im - Real.log (z j).im) / g : ℝ) : ℂ) * vac T N (cpl_nonneg g) z) ∧ ‖b‖ ≤ C

/-- **The kicks of the vacuum evolve as those of a free string**, uniformly for bounded kicks and times. -/
def OneStep (N : ℕ) [NeZero N] : Prop := ∀ R δ : ℝ, 0 < δ → ∃ g₀ : ℝ, 0 < g₀ ∧ ∀ g : ℝ, 0 < g → g < g₀ → ∀ c : Fin N → ℝ, (∀ j, |c j| ≤ R) → ∀ s : ℝ≥0, (s : ℝ) ≤ R →
  ‖heat T N (cpl_nonneg g) (Real.toNNReal (g ^ 2)) s (kick T N g c) -
    ((Real.exp (-quad (costF s) c c) : ℝ) : ℂ) • kick T N g (act (dampF s) c)‖ ≤ δ

/-- A small kick without total momentum does little. -/
def NearRest (N : ℕ) [NeZero N] : Prop := ∃ C g₀ : ℝ, 0 ≤ C ∧ 0 < g₀ ∧ ∀ g : ℝ, 0 < g → g < g₀ → ∀ c : Fin N → ℝ, ∑ j, c j = 0 →
  ‖kick T N g c - vac T N (cpl_nonneg g)‖ ≤ C * ∑ j, |c j|

end lattice

end RH.GravityLaw.FreeString
