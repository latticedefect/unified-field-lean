import Vendor.Whole.Dec24.GravityLaw.ClassicalLimit.Joins
import Vendor.Whole.Dec24.GravityLaw.ClassicalLimit.Meromorphic
import Vendor.Whole.Dec24.GravityLaw.ClassicalLimit.OrbitClasses
import Vendor.Whole.Dec24.GravityLaw.ClassicalLimit.TraceAdm
import Vendor.Whole.Dec24.GravityLaw.ClassicalLimit.QueMean
import Vendor.Whole.Dec24.GravityLaw.ClassicalLimit.QueLimits
import Vendor.Whole.Dec24.GravityLaw.ClassicalLimit.Poles
import Vendor.Whole.Dec24.GravityLaw.WaveBasis

/-!
# The waves against the classical billiard

* `waves_and_cycles`: Mayer's operator is nuclear and is the tree's `mayer s`; the product of its determinants
  `det (1 − L_s)`, `det (1 + L_s)` is the Selberg zeta function over the primitive hyperbolic classes of the modular group; each is
  `Γ(2s − 1)` times an entire function; `det (1 + L_s)` is holomorphic on `Re s > 0`; and the parameter of every odd Hecke wave is
  a zero of it.
* `odd_trace_formula` (in `TraceAdm.lean`), `exists_odd_trace`: the trace formula of the odd spectrum, `TraceData.Trace` for the
  `TraceData` built from the waves.
* `determinants_not_entire`: neither `det (1 − L_s)` nor `det (1 + L_s)` is entire; the first has a simple pole at `s = ½`, the
  continuation of the second a simple pole at `s = 0`; each is `Γ(2s − 1)` times an entire function.
* `que_of_lindenstrauss_soundararajan`: quantum unique ergodicity follows from the two statements `LimitsAreArea` (Lindenstrauss) and
  `NoEscape` (Soundararajan), by Prokhorov's theorem. `que_iff_limits`: it is also equivalent to `WaveLimitsExist`, the convergence of
  every sequence `∫ f |ψ_j|²`, because the trace formula fixes the value of a limit (`que_of_limit`).

On the proof path: the two theorems join the quantum spectrum of the table with its classical closed orbits.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.ClassicalLimit

open scoped BigOperators Topology Real MatrixGroups
open Filter Set MeasureTheory RH.BilliardBound RH.GravityLaw.WaveBasis

/-- `det (1 + L_s)` has no zero in `Re s > 1`; in particular it is not identically zero. -/
theorem detPlus_ne_zero {s : ℂ} (hs : 1 < s.re) : detPlus s ≠ 0 := fun h => by
  have h1 := det_mul_eq_selbergZeta hs
  rw [h, mul_zero] at h1
  exact selbergZeta_ne_zero hs h1.symm

/-- **Mayer's identity for the modular surface**: the product of the two determinants is the Selberg zeta function
`∏_c ∏_{k ≥ 0} (1 − e^{−(s+k) ℓ(c)})` over the primitive hyperbolic classes of `SL₂(ℤ)`, `Re s > 1`. -/
theorem selbergZeta_classes {s : ℂ} (hs : 1 < s.re) :
    HasProd (fun p : HypClass × ℕ => 1 - Complex.exp (-((s + p.2) * (classLen p.1 : ℝ))))
      (Det (mayerOp s) * Det (-mayerOp s)) := by
  obtain ⟨e, he⟩ := orbitClasses
  rw [← (e.prodCongr (Equiv.refl ℕ)).hasProd_iff]
  refine (hasProd_mayer_selberg hs).congr_fun fun p => ?_
  show 1 - Complex.exp (-((s + p.2) * (classLen (e p.1) : ℝ))) = factor s p
  rw [he, factor]

/-- The parameter of a wave is in the region where the two determinants are defined: `Re s = ½` and `s ≠ ½`. -/
theorem wave_mem_extU {ψ : ℂ → ℂ} {s : ℂ} {lam : ℕ → ℂ} (h : HeckeWave ψ s lam) : s ∈ extU := by
  have h1 := wave_on_half_line (by exact_mod_cast h.smooth 2) h.walls h.finite_energy h.ne
    (fun q hq => h.lap ⟨q.1 + q.2 * Complex.I, mem_upper hq.2.2.1⟩)
  refine ⟨?_, fun h2 => h1.2.1 ?_⟩
  · show 0 < s.re
    rw [h1.1]; norm_num
  · rw [show s = 1 / 2 from h2]; norm_num

/-- **The waves and the cycles.** For `Re s > ½` the operator `mayerOp s` on the holomorphic functions of the disc is `mayer s`
and is nuclear, and `detMinus`, `detPlus` are the determinants of `1 ∓ mayerOp s`. For `Re s > 1` their product is the
convergent product over the primitive hyperbolic classes `c` of `SL₂(ℤ)` and `k ≥ 0` of `1 − e^{−(s+k) ℓ(c)}`. Each is
`Γ(2s − 1)` times an entire function on `Re s > 0`, `s ≠ ½`, and `detPlusC`, equal to `detPlus` there, is holomorphic on all of
`Re s > 0`. The parameter `s` of every odd Hecke wave has `Re s = ½`, `s ≠ ½`; the wave has an eigenfunction of `mayer s` with
eigenvalue `−1`, not zero; and `detPlusC s = 0`. -/
theorem waves_and_cycles :
    (∀ s : ℂ, 1 / 2 < s.re → IsNuclear (mayerOp s) ∧ (∀ (a : W) (z : ℂ), z ∈ disc → fn (mayerOp s a) z = mayer s (fn a) z) ∧
      detMinus s = Det (mayerOp s) ∧ detPlus s = Det (-mayerOp s)) ∧
    (∀ s : ℂ, 1 < s.re → HasProd (fun p : HypClass × ℕ => 1 - Complex.exp (-((s + p.2) * (classLen p.1 : ℝ))))
      (detMinus s * detPlus s) ∧ detMinus s * detPlus s ≠ 0) ∧
    (Differentiable ℂ (detE (-1)) ∧ Differentiable ℂ (detE 1) ∧ ∀ s ∈ extU,
      detMinus s = Complex.Gamma (2 * s - 1) * detE (-1) s ∧ detPlus s = Complex.Gamma (2 * s - 1) * detE 1 s) ∧
    (DifferentiableOn ℂ detPlusC {s | 0 < s.re} ∧ EqOn detPlusC detPlus extU) ∧
    ∀ (ψ : ℂ → ℂ) (s : ℂ) (lam : ℕ → ℂ), HeckeWave ψ s lam → s.re = 1 / 2 ∧ s ≠ 1 / 2 ∧ detPlusC s = 0 ∧
      (∀ z : ℂ, -1 < z.re → mayer s (perW ψ s) z = -perW ψ s z) ∧ ∃ z ∈ Metric.ball (1 : ℂ) (3 / 2), perW ψ s z ≠ 0 := by
  refine ⟨fun s hs => ⟨mayerOp_nuclear hs, fun a z hz => fn_mayerOp hs a hz, detMinus_eq hs, detPlus_eq hs⟩, fun s hs => ?_,
    ⟨differentiable_detE _, differentiable_detE _, fun s hs => ⟨detMinus_eq_Gamma hs, detPlus_eq_Gamma hs⟩⟩,
    ⟨differentiableOn_detPlusC, fun s hs => detPlusC_eq hs⟩, fun ψ s lam h => ⟨h.half, (wave_mem_extU h).2,
      by rw [detPlusC_eq (wave_mem_extU h), detPlus_wave h], fun z hz => mayer_perW h hz, exists_perW_ne_zero h⟩⟩
  refine ⟨?_, by rw [det_mul_eq_selbergZeta hs]; exact selbergZeta_ne_zero hs⟩
  rw [detMinus_eq (by linarith), detPlus_eq (by linarith)]
  exact selbergZeta_classes hs

/-- For a Hilbert basis of Hecke waves, every parameter `s_j` is a zero of `det (1 + L_s)`, continued to `Re s > 0`. -/
theorem basis_zeros {ι : Type} {b : HilbertBasis ι ℂ H} {ψ : ι → ℂ → ℂ} {s : ι → ℂ} {lam : ι → ℕ → ℂ}
    (hb : IsWaveBasis b ψ s lam) (j : ι) : detPlusC (s j) = 0 := by
  rw [detPlusC_eq (wave_mem_extU (hb j).wave), detPlus_wave (hb j).wave]

/-- **The continuation to the whole plane**: `detMinus` and `detPlus` are the restrictions to `Re s > 0`, `s ≠ ½` of functions
meromorphic on `ℂ`. -/
theorem mayer_meromorphicOn :
    ∃ D₁ D₂ : ℂ → ℂ, MeromorphicOn D₁ univ ∧ MeromorphicOn D₂ univ ∧ EqOn D₁ detMinus extU ∧ EqOn D₂ detPlus extU :=
  ⟨fun s => Complex.Gamma (2 * s - 1) * detE (-1) s, fun s => Complex.Gamma (2 * s - 1) * detE 1 s,
    meromorphic_Gamma_two_mul.mul fun s _ => ((differentiable_detE (-1)).analyticAt s).meromorphicAt,
    meromorphic_Gamma_two_mul.mul fun s _ => ((differentiable_detE 1).analyticAt s).meromorphicAt,
    fun _ hs => (detMinus_eq_Gamma hs).symm, fun _ hs => (detPlus_eq_Gamma hs).symm⟩

/-! ## The trace formula of the odd spectrum -/

/-- The class is not empty: `h(r) = 1/(r² + 4)²`. -/
theorem adm_example : Adm fun r => 1 / (r ^ 2 + 4) ^ 2 := by
  have hf : ∀ z : ℂ, |z.im| < 1 / 2 + 1 / 2 → (1 + ‖z‖) / 4 ≤ ‖z + 2 * Complex.I‖ ∧ (1 + ‖z‖) / 4 ≤ ‖z - 2 * Complex.I‖ := by
    intro z hz
    have h0 := abs_lt.1 hz
    have e : ‖(2 : ℂ) * Complex.I‖ = 2 := by simp
    have h1 := (le_abs_self _).trans (Complex.abs_im_le_norm (z + 2 * Complex.I))
    have h2 := (neg_le_abs _).trans (Complex.abs_im_le_norm (z - 2 * Complex.I))
    have h3 := norm_sub_norm_le z (-(2 * Complex.I))
    have h4 := norm_sub_norm_le z (2 * Complex.I)
    rw [norm_neg, sub_neg_eq_add, e] at h3
    rw [e] at h4
    simp at h1 h2
    constructor <;> rcases le_total ‖z‖ 3 with h5 | h5 <;> linarith
  have hfac : ∀ z : ℂ, z ^ 2 + 4 = (z + 2 * Complex.I) * (z - 2 * Complex.I) := fun z => by
    linear_combination 4 * Complex.I_sq
  have hlow : ∀ z : ℂ, |z.im| < 1 / 2 + 1 / 2 → ((1 + ‖z‖) / 4) ^ 2 ≤ ‖z ^ 2 + 4‖ := fun z hz => by
    obtain ⟨h1, h2⟩ := hf z hz
    rw [hfac, norm_mul, sq]
    exact mul_le_mul h1 h2 (by positivity) (norm_nonneg _)
  refine ⟨1 / 2, 256, fun z => 1 / (z ^ 2 + 4) ^ 2, by norm_num, ?_, fun z => by simp, fun r => by push_cast; rfl, ?_⟩
  · refine DifferentiableOn.div (differentiableOn_const _) (by fun_prop) fun z hz => pow_ne_zero 2 ?_
    exact norm_pos_iff.1 (lt_of_lt_of_le (by positivity) (hlow z hz))
  · intro z hz
    have h1 := hlow z hz
    have h2 : 1 ≤ 1 + ‖z‖ := by linarith [norm_nonneg z]
    have h3 : 0 < 1 + ‖z‖ := by linarith
    rw [norm_div, norm_one, norm_pow]
    calc 1 / ‖z ^ 2 + 4‖ ^ 2 ≤ 1 / (((1 + ‖z‖) / 4) ^ 2) ^ 2 := by gcongr
      _ = 256 * (1 + ‖z‖) ^ (-4 : ℝ) := by
          rw [Real.rpow_neg h3.le, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
          field_simp; norm_num
      _ ≤ 256 * (1 + ‖z‖) ^ (-2 - 1 / 2 : ℝ) := by
          gcongr
          norm_num

/-- **The trace formula of the odd spectrum of the table**, for a basis that exists: the tree's `TraceData.Trace` holds for the
`TraceData` built from the waves, on the class `Adm` (`odd_trace_converges`: both sides converge absolutely). -/
theorem exists_odd_trace : ∃ (b : HilbertBasis ℕ ℂ H) (ψ : ℕ → ℂ → ℂ) (s : ℕ → ℂ) (lam : ℕ → ℕ → ℂ), IsWaveBasis b ψ s lam ∧
    (oddTraceData s).Trace Adm := by
  obtain ⟨b, ψ, s, lam, h, -⟩ := exists_waveBasis
  exact ⟨b, ψ, s, lam, h, odd_trace_formula h⟩

/-! ## Quantum unique ergodicity -/

/-- **Quantum unique ergodicity on the table**, a statement: for every Hilbert basis of Hecke waves, `∫ f |ψ_j|²` over the table
tends to the mean of `f`, for every continuous `f` of compact support. -/
def QuantumUniqueErgodicity : Prop :=
  ∀ (b : HilbertBasis ℕ ℂ H) (ψ : ℕ → ℂ → ℂ) (s : ℕ → ℂ) (lam : ℕ → ℕ → ℂ), IsWaveBasis b ψ s lam →
    ∀ f : UpperHalfPlane → ℝ, Continuous f → HasCompactSupport f →
      Tendsto (fun j => ∫ z in tile, f z * ‖ψ j z‖ ^ 2) atTop
        (𝓝 ((volume.real tile)⁻¹ * ∫ z in tile, f z))

/-- **The convergence of the wave densities**, a statement: for every Hilbert basis of Hecke waves and every continuous `f` of compact
support, the sequence `∫ f |ψ_j|²` over the table converges, to whatever limit. -/
def WaveLimitsExist : Prop :=
  ∀ (b : HilbertBasis ℕ ℂ H) (ψ : ℕ → ℂ → ℂ) (s : ℕ → ℂ) (lam : ℕ → ℕ → ℂ), IsWaveBasis b ψ s lam →
    ∀ f : UpperHalfPlane → ℝ, Continuous f → HasCompactSupport f →
      ∃ L : ℝ, Tendsto (fun j => ∫ z in tile, f z * ‖ψ j z‖ ^ 2) atTop (𝓝 L)

/-- **Quantum unique ergodicity is the existence of the limits**: the trace formula shows that a limit of `∫ f |ψ_j|²` can only be the
mean of `f` over the table. -/
theorem que_iff_limits : QuantumUniqueErgodicity ↔ WaveLimitsExist := by
  constructor
  · intro h b ψ s lam hb f hf hfc
    exact ⟨_, h b ψ s lam hb f hf hfc⟩
  · intro h b ψ s lam hb f hf hfc
    obtain ⟨L, hL⟩ := h b ψ s lam hb f hf hfc
    rw [← que_of_limit hb hf hfc hL]
    exact hL

/-- **Quantum unique ergodicity from Lindenstrauss's and Soundararajan's theorems.** -/
theorem que_of_lindenstrauss_soundararajan (hL : LimitsAreArea) (hS : NoEscape) : QuantumUniqueErgodicity :=
  fun _ _ _ _ hb _ hf hfc => que_of_limits_noEscape hL hS hb hf hfc

/-! ## The determinants are not entire -/

/-- **The determinants on the plane.** `det (1 − L_s)` and `det (1 + L_s)` are not entire: no entire function agrees with either on
`Re s > 1`. Each is `Γ(2s − 1)` times an entire function; `det (1 − L_s)` has a simple pole at `s = ½`, and the continuation
`Γ(2s − 1) detE 1 s` of `det (1 + L_s)` a simple pole at `s = 0`. -/
theorem determinants_not_entire :
    (¬ ∃ D : ℂ → ℂ, Differentiable ℂ D ∧ ∀ s : ℂ, 1 < s.re → D s = Det (mayerOp s)) ∧
    (¬ ∃ D : ℂ → ℂ, Differentiable ℂ D ∧ ∀ s : ℂ, 1 < s.re → D s = Det (-mayerOp s)) ∧
    (Differentiable ℂ (detE (-1)) ∧ Differentiable ℂ (detE 1) ∧ ∀ s ∈ extU,
      detMinus s = Complex.Gamma (2 * s - 1) * detE (-1) s ∧ detPlus s = Complex.Gamma (2 * s - 1) * detE 1 s) ∧
    detE (-1) (1 / 2) ≠ 0 ∧ detE 1 0 ≠ 0 ∧
    (∃ r : ℂ, r ≠ 0 ∧ Tendsto (fun s => (s - 1 / 2) * detMinus s) (𝓝[≠] (1 / 2)) (𝓝 r)) ∧
    (∃ r : ℂ, r ≠ 0 ∧ Tendsto (fun s => s * (Complex.Gamma (2 * s - 1) * detE 1 s)) (𝓝[≠] 0) (𝓝 r)) :=
  ⟨detMinus_not_entire, detPlus_not_entire, ⟨differentiable_detE _, differentiable_detE _,
    fun _ hs => ⟨detMinus_eq_Gamma hs, detPlus_eq_Gamma hs⟩⟩, detE_neg_half_ne, detE_pos_zero_ne, detMinus_pole, detPlus_pole⟩

end RH.GravityLaw.ClassicalLimit
