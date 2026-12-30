import Vendor.Whole.Dec30.WaveSystem.TrackF2.TransRep
import Vendor.Whole.Dec30.WaveSystem.ContinuousSpectrum

/-!
# Wave system, layer L3, Track F2, module 6: automorphic energy data in the translation representation

**Tree hits used by name** (found-table in module 1).
* Track E1: `Hc` (the continuous subspace of `L²(tile)`), **`QcL`** (`P ↦ Ψ_P − c_P·1`), `denseRange_QcL`, **`eisHalf :
  Hc ≃ₗᵢ L2p`**, `eisHalf_pseis_ae`, `norm_sq_Lp`.
* `WaveSystem/ContinuousSpectrum.lean`: **`eisHalf_lap`** (`eisHalf (QcL P.lap) = (¼ + t²) · eisHalf (QcL P)` a.e. on
  `t > 0`), `QcL_eq`, `Qv_lap` (the `H`-vector of `QcL P.lap` is the class of `ΔΨ_P`).
* Module 4: `En`, `wave`, `wave_eq`, `waveFun_fst_ae`, `waveFun_snd_ae`, `integrableOn_sq`; module 5: **`transRep`**,
  **`transRep_wave`**.
* Mathlib: `MeasureTheory.L2.inner_def`, `L2.integrable_inner`, `integral_re`, `LinearIsometryEquiv.inner_map_map`,
  `WithLp.prod_norm_sq_eq_of_L2`.

**Here.** Dense automorphic data `u₀ = Ψ_P − c_P·1`, `v₀ = Ψ_R − c_R·1` in the continuous subspace (`QcL P`, `QcL R`):
* `abs_le_quarter_add_sq`: `|t| ≤ ¼ + t²`; so **`memLp_tEis`**: `t ↦ t · û₀(t)` is in `L²(ℝ₊)` (`|t û₀| ≤ |(¼ + t²) û₀| =
  |eisHalf(QcL P.lap)|`, by `eisHalf_lap`): the dense data has finite energy.
* `specA P = t · eisHalf (QcL P) ∈ L2p`, **`energyData P R = (t û₀, v̂₀) ∈ En`**.
* **`transRep_wave_energy`**: `transRep (wave τ (energyData P R)) = transl τ (transRep (energyData P R))`, with the evolved
  data given by the free wave formula (`wave_energyData_fst`, `wave_energyData_snd`: `t û(τ) = cos(τt) t û₀ + sin(τt) v̂₀`,
  `v̂(τ) = −sin(τt) t û₀ + cos(τt) v̂₀`).
* **`re_inner_lap`**: `Re⟪u₀, Δu₀⟫ = ∫_{t>0} (¼ + t²) |û₀|²`; **`norm_sq_energyData`** (the energy identity):
  `‖energyData P R‖² = Re⟪u₀, Δu₀⟫ − ¼‖u₀‖² + ‖v₀‖²`, i.e. `⟪u₀, (Δ − ¼)u₀⟫ + ‖v₀‖²`, the conserved energy of
  `u'' = −(Δ − ¼)u`; **`norm_sq_transRep_energy`**: the translation representation is unitary for this energy.

**What it teaches.** The energy of the automorphic wave equation on the continuous part is exactly the `L²(ℝ)` norm of one
function, `transRep (u₀, v₀)`, and time evolution is sliding that function along the line. The spectral gap `¼` is where
`|t| ≤ ¼ + t²` comes from: `Δ − ¼ ≥ 0` on the continuous part, with `t²` its symbol, so the energy form is nonnegative and
the dense pseudo-Eisenstein data sit inside the energy space.

**What is not here.** The energy data for all of `Hc` (the closure of `Δ`, open in 2c); the outgoing cusp data (module 7).
-/

set_option autoImplicit false

noncomputable section

namespace RH.WaveSystem.TrackF2

open MeasureTheory Set Filter Complex
open scoped Topology Real ComplexConjugate

open RH.WaveSystem.TrackB (L2R transl)
open RH.WaveSystem.TrackE1 (L2p Hc QcL eisHalf)
open RH.WaveSystem (Profile)

theorem abs_le_quarter_add_sq (t : ℝ) : |t| ≤ 1 / 4 + t ^ 2 := by
  nlinarith [sq_abs t, sq_nonneg (|t| - 1 / 2)]

/-- **Dense data has finite energy**: `t ↦ t · eisHalf(Ψ_P − c_P·1)(t)` is in `L²(ℝ₊)`. -/
theorem memLp_tEis (P : Profile) :
    MemLp (fun t : ℝ => (t : ℂ) * eisHalf (QcL P) t) 2 ((volume : Measure ℝ).restrict (Ioi 0)) := by
  refine (Lp.memLp (eisHalf (QcL P.lap))).of_le
    (Complex.continuous_ofReal.aestronglyMeasurable.mul (Lp.aestronglyMeasurable _)) ?_
  filter_upwards [eisHalf_lap P] with t ht
  rw [ht, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_right (abs_le_quarter_add_sq t) (norm_nonneg _)

/-- `t · û₀` as an element of `L²(ℝ₊)`. -/
def specA (P : Profile) : L2p := (memLp_tEis P).toLp _

theorem specA_ae (P : Profile) :
    (specA P : ℝ → ℂ) =ᵐ[(volume : Measure ℝ).restrict (Ioi 0)] fun t => (t : ℂ) * eisHalf (QcL P) t :=
  (memLp_tEis P).coeFn_toLp

/-- **The automorphic energy data** `(t û₀, v̂₀)` of `u₀ = Ψ_P − c_P·1`, `v₀ = Ψ_R − c_R·1`. -/
def energyData (P R : Profile) : En := WithLp.toLp 2 (specA P, eisHalf (QcL R))

/-- **The automorphic wave group is a translation in the translation representation.** -/
theorem transRep_wave_energy (τ : ℝ) (P R : Profile) :
    transRep (wave τ (energyData P R)) = transl τ (transRep (energyData P R)) :=
  transRep_wave τ _

/-- The evolved position: `t û(τ) = cos(τt) t û₀ + sin(τt) v̂₀`. -/
theorem wave_energyData_fst (τ : ℝ) (P R : Profile) :
    ∀ᵐ t ∂(volume : Measure ℝ).restrict (Ioi 0), (wave τ (energyData P R)).fst t =
      cosM τ t * ((t : ℂ) * eisHalf (QcL P) t) + sinM τ t * eisHalf (QcL R) t := by
  filter_upwards [waveFun_fst_ae τ (energyData P R), specA_ae P] with t h1 h2
  rw [wave_eq, h1]
  change cosM τ t * (specA P : ℝ → ℂ) t + sinM τ t * eisHalf (QcL R) t = _
  rw [h2]

/-- The evolved velocity: `v̂(τ) = −sin(τt) t û₀ + cos(τt) v̂₀`. -/
theorem wave_energyData_snd (τ : ℝ) (P R : Profile) :
    ∀ᵐ t ∂(volume : Measure ℝ).restrict (Ioi 0), (wave τ (energyData P R)).snd t =
      -(sinM τ t * ((t : ℂ) * eisHalf (QcL P) t)) + cosM τ t * eisHalf (QcL R) t := by
  filter_upwards [waveFun_snd_ae τ (energyData P R), specA_ae P] with t h1 h2
  rw [wave_eq, h1]
  change -(sinM τ t * (specA P : ℝ → ℂ) t) + cosM τ t * eisHalf (QcL R) t = _
  rw [h2]

/-! ## The energy identity -/

theorem norm_sq_specA (P : Profile) : ‖specA P‖ ^ 2 = ∫ t in Ioi 0, t ^ 2 * ‖eisHalf (QcL P) t‖ ^ 2 := by
  rw [TrackE1.norm_sq_Lp]
  refine integral_congr_ae ?_
  filter_upwards [specA_ae P] with t ht
  rw [ht, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]

theorem norm_sq_QcL (P : Profile) : ‖QcL P‖ ^ 2 = ∫ t in Ioi 0, ‖eisHalf (QcL P) t‖ ^ 2 := by
  rw [← LinearIsometryEquiv.norm_map eisHalf, TrackE1.norm_sq_Lp]

theorem re_inner_ae (P : Profile) :
    (fun t => RCLike.re (inner ℂ (eisHalf (QcL P) t) (eisHalf (QcL P.lap) t))) =ᵐ[(volume : Measure ℝ).restrict (Ioi 0)]
      fun t => (1 / 4 + t ^ 2) * ‖eisHalf (QcL P) t‖ ^ 2 := by
  filter_upwards [eisHalf_lap P] with t ht
  rw [ht, RCLike.inner_apply, mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq, RCLike.re_to_complex,
    ← Complex.ofReal_mul, Complex.ofReal_re]

/-- **`Re⟪u₀, Δu₀⟫ = ∫_{t>0} (¼ + t²) |û₀(t)|² dt`.** -/
theorem re_inner_lap (P : Profile) :
    (inner ℂ (QcL P) (QcL P.lap)).re = ∫ t in Ioi 0, (1 / 4 + t ^ 2) * ‖eisHalf (QcL P) t‖ ^ 2 := by
  rw [← LinearIsometryEquiv.inner_map_map eisHalf, L2.inner_def, ← RCLike.re_to_complex,
    ← integral_re (L2.integrable_inner _ _)]
  exact integral_congr_ae (re_inner_ae P)

theorem integrableOn_lapw (P : Profile) :
    IntegrableOn (fun t => (1 / 4 + t ^ 2) * ‖eisHalf (QcL P) t‖ ^ 2) (Ioi 0) :=
  ((L2.integrable_inner (eisHalf (QcL P)) (eisHalf (QcL P.lap))).re).congr (re_inner_ae P)

/-- **The energy identity**: `‖(t û₀, v̂₀)‖² = Re⟪u₀, Δu₀⟫ − ¼‖u₀‖² + ‖v₀‖²`. -/
theorem norm_sq_energyData (P R : Profile) :
    ‖energyData P R‖ ^ 2 = (inner ℂ (QcL P) (QcL P.lap)).re - 1 / 4 * ‖QcL P‖ ^ 2 + ‖QcL R‖ ^ 2 := by
  rw [WithLp.prod_norm_sq_eq_of_L2]
  change ‖specA P‖ ^ 2 + ‖eisHalf (QcL R)‖ ^ 2 = _
  rw [LinearIsometryEquiv.norm_map, norm_sq_specA, re_inner_lap, norm_sq_QcL P, ← integral_const_mul,
    ← integral_sub (integrableOn_lapw P) ((integrableOn_sq _).const_mul _)]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  ring

/-- **The translation representation carries the automorphic energy**: `‖transRep (u₀, v₀)‖² = ⟪u₀, (Δ − ¼)u₀⟫ + ‖v₀‖²`. -/
theorem norm_sq_transRep_energy (P R : Profile) :
    ‖transRep (energyData P R)‖ ^ 2 = (inner ℂ (QcL P) (QcL P.lap)).re - 1 / 4 * ‖QcL P‖ ^ 2 + ‖QcL R‖ ^ 2 := by
  rw [LinearIsometryEquiv.norm_map, norm_sq_energyData]

end RH.WaveSystem.TrackF2
