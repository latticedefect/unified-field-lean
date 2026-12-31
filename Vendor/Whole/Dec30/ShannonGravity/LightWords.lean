import Vendor.Whole.Dec30.ShannonGravity.FlipWords
import Vendor.Whole.Dec29.FractalFabric.Words
import Vendor.Whole.Dec14.LeechLattice.SP.ModularForms.FG.Positivity

/-!
# Light on the code: two copies of `E₈`'s words less one closed string, and the string is the code's other invariant

Tom, 2026-12-30: "so there is cormisc bacgkroudn radaition there is vaccume energy", "I can't beleieve you're not using thte codes and tensors here", "is it or does light use it all perfectly and wave though it togeter".

Light on a closed universe has `2(n² − 1)` modes of the frequency `n√κ` (`RH.RadiationEntropy.light_count`). `FlipWords.lean` put a scalar, `n²` modes, on the sixteen words of `E₈`'s code. Here is light.

* **`light_is_two_less_string`**: the energy of light at the temperature `T` is that of two scalars less that of one closed string, waves that run both ways round a circle, on the great circle of length `2π/√κ`. The `−2` in the count of light's modes is the
  string. **`vacuum_of_light`**: so are the vacuum energies, `(11/120) √κ = 2 · √κ/240 − (−(π/6)/L)`, the last being the string's lowest energy.
* **`string_is_delta`**: the string on the words: `e^{−2πy} e^{−24 zed y} = φ₂₄(E, O)/16`, `φ₂₄ = E⁴O⁴(E⁴ − O⁴)⁴` the tree's `phi24`, `E`, `O` the weights of a cell that is not flipped and of one that is. The left side is one over the partition function of 24 rows of
  waves that run one way, with their lowest energy.
* **`rate_of_phi24`**: the logarithm of `φ₂₄(E, O)` changes with `y` at the rate `−2π E₂(iy)`.
* **`light_on_words`**: light with its vacuum's energy, at the shape `y = √κ/(hT)`, is `(√κ/120) W₈(E, O) − (√κ/24π) (d/dy) log φ₂₄(E, O)`, `W₈` the sum over the sixteen words. `W₈` and `φ₂₄` are Gleason's two invariants, of which the weight count of every doubly even
  code that is its own dual is made (Gleason's theorem, cited). Light uses both.
* **`two_cells`**: a word of `E₈`'s code is two cells of four letters, the cell of `RH.FluxWords`: both gluons (one letter four times, `0000` of spin `+1` or `1111` of spin `−1`) or both scalars. Four words of the first kind, twelve of the second.
  **`words_from_gluons`**, **`light_from_gluons`**: with `a`, `b` the weights of the gluon's two hands, `W₈ = (a + b)² + 12ab` and `φ₂₄ = ab(a − b)⁴`. So light's energy is made of the gluon's two hands and nothing else.
* **`light_flipped`**: the flip `y ↦ 1/y` gives all of it back in the same two pieces but for one `T`, the tree's `light_exact`; **`left_over_is_the_string`**: the `T` comes from the string alone, and it is the energy at the temperature `T` of the one mode that the
  string leaves out, the one of frequency zero.

**What it teaches.** The words of `E₈` are not enough for light: it needs the second invariant too, and takes it with a minus sign. What does not come back under the flip is one `T`, for the wave of frequency zero. On the circle of tables that wave is the one that
survives as light (`RH.GravityLaw.FreeString.light_on_tables`).

**Used by name.** `gasEnergy_eq`, `contHeat_kos`, `contHeat_flip`, `zed_eq_eta`, `disc_at`, `mass_cells`, `spin_cells`, `triple_axis`, `D_Delta_eq_E₂_mul_Delta`, `hasDerivAt_re_resToImagAxis`, `kos_eq_E2`, `light_exact`, `scalar_exact`.

**Triviality check.** `light_is_two_less_string` is `2n² − 2` read as two terms; the content is that the second is the tree's circle, lowest energy included. `φ₂₄ ↦ 16Δ` and `D Δ = E₂ Δ` are classical; the first was cited in `CodeLadder` and is proved here on the axis.

What is not here: that the letters of a cell of the lattice are the two ways of an exchange of real gluons (the weights are one, `RH.ThroatLattice.cosetWeight_eq_word`; that they are one thing is a reading); that the string is a thing that moves on the great circle, and not only a sum of the same terms; Gleason's theorem; the temperature of the real sky; that the zero mode here and the one on the circle of tables are one wave.
-/

set_option autoImplicit false

attribute [-instance] Classical.decEq Classical.propDecidable

noncomputable section

namespace RH.LightWords

open Real RH.FrobeniusAxes RH.FlipWords
open RH.ThroatLattice (cellE cellO cellE_pos cellO_pos codeSum mass_cells spin_cells)
open RH.CodeLadder (hamGen phi24)
open RH.RadiationEntropy (cub gasEnergy gasEnergy_eq light_exact scalar_exact)
open RH.GravityLaw.RootIILimit.Planck (kos zed modY contHeat contHeat_kos contHeat_flip kos_eq_E2 zed_eq_eta axis)
open RH.HoleComplexTime (mY aY dY triple_axis)
open RH.HalphenFlow (iy)

variable {κ T y : ℝ}

/-! ## 1. Two scalars less one string -/

/-- The great circle of a closed universe of curvature `κ`. -/
def greatCircle (κ : ℝ) : ℝ := 2 * π / √κ

theorem greatCircle_pos (hκ : 0 < κ) : 0 < greatCircle κ := div_pos (by positivity) (Real.sqrt_pos.2 hκ)

theorem modY_great (hκ : 0 < κ) (hT : 0 < T) : modY (greatCircle κ) 0 T = √κ / (2 * π * T) := by
  have hs := Real.sqrt_pos.2 hκ
  rw [modY, greatCircle, neg_zero, Real.exp_zero]; field_simp

/-- **Light is two scalars less one closed string on the great circle.** -/
theorem light_is_two_less_string (hκ : 0 < κ) (hT : 0 < T) : gasEnergy 2 2 0 κ T = 2 * gasEnergy 1 0 0 κ T - contHeat (greatCircle κ) 0 T := by
  rw [gasEnergy_eq 2 2 hκ hT, gasEnergy_eq 1 0 hκ hT, contHeat_kos (greatCircle_pos hκ) hT, modY_great hκ hT]
  field_simp; ring

/-- **So are the energies of the vacuum**: the string's lowest energy on the circle `L` is `−(π/6)/L`. -/
theorem vacuum_of_light (hκ : 0 < κ) : 11 / 120 * √κ = 2 * (√κ / 240) - -(π / 6 / greatCircle κ) := by
  have hs := Real.sqrt_pos.2 hκ
  rw [greatCircle]; field_simp; ring

/-! ## 2. The string is the other invariant -/

/-- `Δ` on the cells. -/
theorem disc_words (hy : 0 < y) : ModularForm.discriminant (iy y hy) = ((phi24 (cellE y) (cellO y) / 16 : ℝ) : ℂ) := by
  have hd : dY y ^ 2 = mY y ^ 2 - aY y ^ 2 := by linarith [triple_axis hy]
  have e : (mY y * aY y * dY y) ^ 4 = 16 * phi24 (cellE y) (cellO y) := by
    rw [show (mY y * aY y * dY y) ^ 4 = mY y ^ 4 * aY y ^ 4 * (dY y ^ 2) ^ 2 by ring, hd, mass_cells hy, spin_cells hy, phi24]; ring
  rw [RH.ColourStack.disc_at hy, e]
  congr 1; ring

theorem phi24_pos (hy : 0 < y) : 0 < phi24 (cellE y) (cellO y) := by
  have h := disc_words hy
  have h0 : phi24 (cellE y) (cellO y) ≠ 0 := fun h1 => by
    rw [h1, zero_div, Complex.ofReal_zero] at h
    exact ModularForm.discriminant_ne_zero _ h
  have h2 : 0 ≤ phi24 (cellE y) (cellO y) := by
    have := cellE_pos hy; have := cellO_pos hy
    unfold phi24; positivity
  exact lt_of_le_of_ne h2 h0.symm

/-- **The string on the words.** -/
theorem string_is_delta (hy : 0 < y) : rexp (-(2 * π * y)) * rexp (-(24 * zed y)) = phi24 (cellE y) (cellO y) / 16 := by
  have h := congrArg norm (disc_words hy)
  have h1 : ModularForm.discriminant (iy y hy) = ModularForm.eta (Complex.I * y) ^ 24 := rfl
  rw [h1, norm_pow, zed_eq_eta hy, Complex.norm_real, Real.norm_of_nonneg (div_nonneg (phi24_pos hy).le (by norm_num)), ← Real.exp_nat_mul] at h
  rw [← h, ← Real.exp_add]
  congr 1; push_cast; ring

/-- The port's `E₂` is Mathlib's. -/
theorem port_E₂ (z : UpperHalfPlane) : _root_.E₂ z = EisensteinSeries.E2 z := by
  rw [SPPort.E₂_eq_sigma_qexp, EisensteinSeries.E2_eq_tsum_cexp]
  congr 2
  refine tsum_congr fun n => ?_
  rw [← Complex.exp_nat_mul]
  congr 2
  ring

/-- **The rate of `log φ₂₄` is `−2π E₂`.** -/
theorem rate_of_phi24 (hy : 0 < y) : HasDerivAt (fun t => Real.log (phi24 (cellE t) (cellO t))) (-(2 * π) * (1 - 24 * kos y)) y := by
  have hΔ : ∀ {t : ℝ} (ht : 0 < t), (Function.resToImagAxis (SPPort.Δ : UpperHalfPlane → ℂ) t) = ((phi24 (cellE t) (cellO t) / 16 : ℝ) : ℂ) := fun {t} ht => by
    rw [Function.resToImagAxis_apply, SPPort.ResToImagAxis, dif_pos ht, ← disc_words ht]
    exact RH.ColourStack.port_delta _
  have h := SPPort.hasDerivAt_re_resToImagAxis (SPPort.Δ : UpperHalfPlane → ℂ) SPPort.Delta.holo' y hy
  have hD : (Function.resToImagAxis (SPPort.D (SPPort.Δ : UpperHalfPlane → ℂ)) y).re = (1 - 24 * kos y) * (phi24 (cellE y) (cellO y) / 16) := by
    have h2 : Function.resToImagAxis (SPPort.D (SPPort.Δ : UpperHalfPlane → ℂ)) y = EisensteinSeries.E2 (axis y hy) * Function.resToImagAxis (SPPort.Δ : UpperHalfPlane → ℂ) y := by
      rw [SPPort.D_Delta_eq_E₂_mul_Delta]
      simp only [Function.resToImagAxis_apply, SPPort.ResToImagAxis, dif_pos hy, Pi.mul_apply]
      rw [port_E₂]; rfl
    rw [h2, kos_eq_E2 hy, hΔ hy, ← Complex.ofReal_mul, Complex.ofReal_re]
  change HasDerivAt _ (-2 * π * (Function.resToImagAxis (SPPort.D (SPPort.Δ : UpperHalfPlane → ℂ)) y).re) y at h
  rw [hD] at h
  have h3 : HasDerivAt (fun t => phi24 (cellE t) (cellO t) / 16) (-2 * π * ((1 - 24 * kos y) * (phi24 (cellE y) (cellO y) / 16))) y := by
    refine h.congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds hy] with t ht
    rw [hΔ ht, Complex.ofReal_re]
  have hp := phi24_pos hy
  have h4 := (h3.const_mul 16).log (by positivity)
  refine (h4.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)).congr_deriv ?_
  · show Real.log _ = Real.log (16 * (_ / 16))
    rw [mul_div_cancel₀ _ (by norm_num : (16 : ℝ) ≠ 0)]
  · field_simp

/-! ## 3. Light on the words -/

/-- **Light, with its vacuum's energy, on the code**: the sixteen words of `E₈` and the rate of the code's other invariant. -/
theorem light_on_words (hκ : 0 < κ) (hT : 0 < T) (hy : 0 < √κ / (planckH * T)) :
    gasEnergy 2 2 0 κ T + 11 / 120 * √κ = √κ / 120 * codeSum hamGen (cellE (√κ / (planckH * T))) (cellO (√κ / (planckH * T))) -
      √κ / (24 * π) * deriv (fun t => Real.log (phi24 (cellE t) (cellO t))) (√κ / (planckH * T)) := by
  rw [(rate_of_phi24 hy).deriv, ← radiation_is_words hy, gasEnergy_eq 2 2 hκ hT, planckH]
  have := Real.pi_pos
  field_simp; ring

/-- **The flip of light**: the same two pieces on the other side, and one `T`. The words of `E₈` go to themselves over `y⁴`, the string's part to itself over `−y²`. -/
theorem light_flipped (hκ : 0 < κ) (hT : 0 < T) (hy : 0 < √κ / (planckH * T)) :
    gasEnergy 2 2 0 κ T + 11 / 120 * √κ = √κ / 120 / (√κ / (planckH * T)) ^ 4 * codeSum hamGen (cellE (1 / (√κ / (planckH * T)))) (cellO (1 / (√κ / (planckH * T)))) +
      √κ / (24 * π) / (√κ / (planckH * T)) ^ 2 * deriv (fun t => Real.log (phi24 (cellE t) (cellO t))) (1 / (√κ / (planckH * T))) + T := by
  have hs := Real.sqrt_pos.2 hκ
  have hp := Real.pi_pos
  rw [(rate_of_phi24 (one_div_pos.2 hy)).deriv, ← radiation_is_words (one_div_pos.2 hy), light_exact hκ hT, one_div_div, planckH]
  have hs3 : κ * √κ = √κ ^ 3 := by nth_rewrite 1 [← Real.sq_sqrt hκ.le]; ring
  rw [hs3]
  generalize cub (2 * π * T / √κ) = u
  generalize kos (2 * π * T / √κ) = v
  field_simp; ring

/-- **What is left over is the string's**: two scalars come back whole; the string on the circle `L` keeps `−T`, the tree's `contHeat_flip`, for the mode of frequency zero that it leaves out. -/
theorem left_over_is_the_string (hκ : 0 < κ) (hT : 0 < T) :
    contHeat (greatCircle κ) 0 T + T - π / 6 / greatCircle κ = greatCircle κ * (π / 6 * T ^ 2) * (1 - 24 * kos (2 * π * T / √κ)) := by
  have hs := Real.sqrt_pos.2 hκ
  have hp := Real.pi_pos
  rw [contHeat_flip (greatCircle_pos hκ) hT, modY_great hκ hT, one_div_div, neg_zero, Real.exp_zero, greatCircle]
  generalize kos (2 * π * T / √κ) = v
  field_simp; ring

/-! ## 4. The gluon -/

section gluon
open RH.FluxWords (Word ones)

/-- The first four letters of a word of `E₈`'s code. -/
def left (v : Fin 4 → ZMod 2) : Word := fun i => Matrix.vecMul v hamGen (Fin.castAdd 4 i)

/-- The last four. -/
def right (v : Fin 4 → ZMod 2) : Word := fun i => Matrix.vecMul v hamGen (Fin.natAdd 4 i)

/-- **A word of `E₈`'s code is two cells of four letters**: both are gluons, one letter four times, or both are scalars, two letters each. Four of the sixteen words are pairs of gluons, twelve are pairs of scalars. -/
theorem two_cells : (∀ v, ((left v = 0 ∨ left v = 1) ∧ (right v = 0 ∨ right v = 1)) ∨ (ones (left v) = 2 ∧ ones (right v) = 2)) ∧
    (Finset.univ.filter fun v => (left v = 0 ∨ left v = 1) ∧ (right v = 0 ∨ right v = 1)).card = 4 ∧
    (Finset.univ.filter fun v => ones (left v) = 2 ∧ ones (right v) = 2).card = 12 := by decide +kernel

/-- The weights of the two gluons on a cell of four letters: `0000`, of spin `+1`, and `1111`, of spin `−1` (`RH.FluxWords.level`). -/
def gluonUp (y : ℝ) : ℝ := words 4 y fun _ => 0

/-- The other hand. -/
def gluonDown (y : ℝ) : ℝ := words 4 y fun _ => 1

theorem gluonUp_eq (y : ℝ) : gluonUp y = cellE y ^ 4 := by simp [gluonUp, words]

theorem gluonDown_eq (y : ℝ) : gluonDown y = cellO y ^ 4 := by simp [gluonDown, words]

/-- **Both invariants are made of the two hands of the gluon.** The sixteen words: pairs of gluons, `(a + b)²`, and twelve pairs of scalars, `12 a b`. The string: `a b (a − b)⁴`. -/
theorem words_from_gluons (y : ℝ) : codeSum hamGen (cellE y) (cellO y) = (gluonUp y + gluonDown y) ^ 2 + 12 * (gluonUp y * gluonDown y) ∧
    phi24 (cellE y) (cellO y) = gluonUp y * gluonDown y * (gluonUp y - gluonDown y) ^ 4 := by
  rw [eight_cells, gluonUp_eq, gluonDown_eq, phi24]
  constructor <;> ring

/-- **Light from the gluon's two hands**: `a`, `b` the weights of the two hands on a cell at the shape `y`, light with its vacuum's energy is `(√κ/120) ((a + b)² + 12ab) − (√κ/24π) (d/dy) log (ab (a − b)⁴)`. -/
theorem light_from_gluons (hκ : 0 < κ) (hT : 0 < T) (hy : 0 < √κ / (planckH * T)) :
    gasEnergy 2 2 0 κ T + 11 / 120 * √κ =
      √κ / 120 * ((gluonUp (√κ / (planckH * T)) + gluonDown (√κ / (planckH * T))) ^ 2 + 12 * (gluonUp (√κ / (planckH * T)) * gluonDown (√κ / (planckH * T)))) -
        √κ / (24 * π) * deriv (fun t => Real.log (gluonUp t * gluonDown t * (gluonUp t - gluonDown t) ^ 4)) (√κ / (planckH * T)) := by
  rw [light_on_words hκ hT hy, (words_from_gluons _).1]
  simp only [(words_from_gluons _).2]

end gluon

end RH.LightWords

end
