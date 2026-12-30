import Vendor.Whole.Dec22.HartnollAdelic.EisensteinTheta

/-!
# Track A, 1: the lattice theta splits into its constant term and a remainder

Plan `dag/plans/2026-12-30_wave_system.md`, layer L1 (1b–1d). Tom, 2026-12-30: "Build the wave system", "Start the real one".

**Tree hits, read whole and used by name** (searched by `eisStar`, `latTheta`, `latPair`, `latExp`, `eisensteinE_constantTerm`,
`thetaR`, `evenKernel`, the formula `(m x + n)²/y + m² y`, `p.1 * p.2 = 0`, over `Vendor`, `Theorems`, `Definitions`, `Ports`,
`intake`):

| file | name | statement |
|---|---|---|
| `Vendor/Whole/Dec22/HartnollAdelic/EisensteinTheta.lean` | `latQ`, `latQ_eq` | `Q_z(m, n) = (mx + n)²/y + m²y` |
| same | `latTheta`, `latTheta_eq` | `Θ_z(t) = ∑ e^{−πtQ_z} = √(t/y)⁻¹ ∑_m ∑_k e^{latExp z t m k}` (Poisson in `n`) |
| same | `latExp`, `norm_cexp_latExp`, `summable_latExp` | `latExp = −πty m² − π(y/t)k² + 2πi x m k`, its size, summability |
| same | `latTheta_inv`, `continuousOn_latTheta`, `latTheta_sub_one_isBigO` | `Θ_z(1/t) = tΘ_z(t)`, continuity, decay |
| same | `latPair`, `eisStar`, `eisStar_eq`, `differentiableAt_eisStar` | `E* = Λ_z/2`, `= Λ(2s)E` on `Re s > 1`, holomorphic off `0, 1` |
| same | `summable_gauss` | `∑_n e^{−πan²}` converges, `a > 0` |
| `Vendor/Nov01/Scattering.lean` | `eisensteinE_constantTerm_vendored` | `∫₀¹ E(x + iy, s) dx = y^s + φ(s) y^{1−s}`, `Re s > 1` |
| same | `Λ_ne_zero_of_one_le_re`, `phi` | `Λ(w) ≠ 0` for `Re w ≥ 1`; `φ = Λ(2s − 1)/Λ(2s)` |
| `Vendor/Whole/Dec22/HartnollAdelic/RankinTheta.lean` | `thetaR`, `thetaR_eq`, `latThetaR_le` | `θ(a) = ∑ e^{−πan²}`, Poisson, `Θ_z(t) ≤ θ(t/y)θ(ty)` |
| Mathlib `HurwitzZetaEven` | `evenKernel 0`, `hasSum_int_evenKernel`, `continuousOn_evenKernel`, `evenKernel_functional_equation`, `isBigO_atTop_evenKernel_sub` | the same `θ`, with its continuity, Poisson and decay |

Not proved anywhere in the tree (searched by every name above and by `∫ x in (0 : ℝ)..1, eisStar`): the regularity of `eisStar`
in the point, its constant term off `Re s > 1`, its decay in the cusp. `RankinTheta`'s `thetaR` is Mathlib's `evenKernel 0`;
we use Mathlib's, which carries continuity, Poisson and decay (the tree's `thetaR` has Poisson, not continuity).

**Here.** For `t > 0` the Poisson-summed lattice theta `√(t/y)⁻¹ ∑_{m,k} e^{−π(tym² + (y/t)k²)} e^{2πixmk}` splits by modes:
the axes `m k = 0` give the **constant-term theta** `ctTheta y t = √(t/y)⁻¹ (θ(y/t) + θ(ty) − 1)`, which does not see `x`; the
rest is the **remainder** `rTheta z t = √(t/y)⁻¹ rSeries z t`, the modes `m k ≠ 0`.
* `hasSum_axes`: `∑_{mk = 0} e^{latExp} = θ(y/t) + θ(ty) − 1`.
* **`latTheta_split`**: `Θ_z(t) = ctTheta y t + √(t/y)⁻¹ rSeries z t`; **`rTheta_eq`**: so `rTheta z t = Θ_z(t) − ctTheta y t` is
  the series of the off-axis modes.

**What is not here.** The bounds on the remainder (`RemainderDomination`), its average over `x` (`RemainderModes`), the pairs and
the Mellin transforms (`ThetaPairs`), the constant term (`ConstantTerm`), the continuity (`JointContinuity`), the cusp
(`CuspDecay`).
-/

set_option autoImplicit false

noncomputable section

namespace RH.WaveSystem.TrackA

open Complex Real Filter Topology MeasureTheory Set RH.Paths.Scattering HurwitzZeta
open UpperHalfPlane hiding I

/-- `θ(a) = ∑_n e^{−πan²}`, Mathlib's even kernel at `0`. -/
local notation "ϑ" => HurwitzZeta.evenKernel (0 : UnitAddCircle)

/-- The point `x + iy` of the upper half-plane. -/
def pt {y : ℝ} (hy : 0 < y) (x : ℝ) : ℍ := ⟨(x : ℂ) + (y : ℂ) * I, by simpa using hy⟩

@[simp] theorem coe_pt {y : ℝ} (hy : 0 < y) (x : ℝ) : ((pt hy x : ℍ) : ℂ) = (x : ℂ) + (y : ℂ) * I := rfl

@[simp] theorem pt_re {y : ℝ} (hy : 0 < y) (x : ℝ) : (pt hy x).re = x := by
  simp [pt, UpperHalfPlane.re]

@[simp] theorem pt_im {y : ℝ} (hy : 0 < y) (x : ℝ) : (pt hy x).im = y := by
  simp [pt, UpperHalfPlane.im]

/-- `θ(a) = ∑_n e^{−πan²}` for `a > 0`. -/
theorem hasSum_theta {a : ℝ} (ha : 0 < a) : HasSum (fun n : ℤ => rexp (-π * a * (n : ℝ) ^ 2)) (ϑ a) := by
  have h := hasSum_int_evenKernel (0 : ℝ) ha
  rw [QuotientAddGroup.mk_zero] at h
  refine h.congr_fun fun n => ?_
  congr 1
  ring

/-- **The constant-term theta** of height `y`: `√(t/y)⁻¹ (θ(y/t) + θ(ty) − 1)`. -/
def ctTheta (y t : ℝ) : ℂ := (((Real.sqrt (t / y))⁻¹ * (ϑ (y / t) + ϑ (t * y) - 1) : ℝ) : ℂ)

/-- The off-axis modes of the Poisson-summed lattice theta: `∑_{mk ≠ 0} e^{latExp z t m k}`. -/
def rSeries (z : ℍ) (t : ℝ) : ℂ :=
  ∑' p : ℤ × ℤ, if p.1 * p.2 = 0 then 0 else cexp (latExp z t p.1 p.2)

/-- **The remainder theta**: `Θ_z(t) − ctTheta y t`. -/
def rTheta (z : ℍ) (t : ℝ) : ℂ := latTheta z t - ctTheta z.im t

theorem summable_norm_latExp (z : ℍ) {t : ℝ} (ht : 0 < t) :
    Summable fun p : ℤ × ℤ => ‖cexp (latExp z t p.1 p.2)‖ := by
  have hy := z.im_pos
  simp_rw [norm_cexp_latExp]
  exact (summable_gauss (mul_pos ht hy)).mul_of_nonneg (summable_gauss (div_pos hy ht))
    (fun _ => (Real.exp_pos _).le) (fun _ => (Real.exp_pos _).le)

/-- On the axes `m k = 0` the phase `e^{2πixmk}` is `1`. -/
theorem cexp_latExp_axis (z : ℍ) (t : ℝ) {m k : ℤ} (h : m * k = 0) :
    cexp (latExp z t m k) = ((rexp (-(π * t * z.im) * (m : ℝ) ^ 2) * rexp (-π * (z.im / t) * (k : ℝ) ^ 2) : ℝ) : ℂ) := by
  have h' : (z.re * m * k : ℝ) = 0 := by
    have : ((m * k : ℤ) : ℝ) = 0 := by exact_mod_cast h
    push_cast at this
    rw [mul_assoc, this, mul_zero]
  unfold latExp
  rw [h', Complex.ofReal_zero, mul_zero, add_zero, ← Complex.ofReal_exp, ← Real.exp_add]
  congr 2
  ring

/-- **The axes**: `∑_{mk = 0} e^{latExp z t m k} = θ(y/t) + θ(ty) − 1`. -/
theorem hasSum_axes (z : ℍ) {t : ℝ} (ht : 0 < t) :
    HasSum (fun p : ℤ × ℤ => if p.1 * p.2 = 0 then cexp (latExp z t p.1 p.2) else 0)
      (((ϑ (z.im / t) + ϑ (t * z.im) - 1 : ℝ) : ℂ)) := by
  classical
  have hy := z.im_pos
  set g : ℤ × ℤ → ℂ := fun p =>
    ((rexp (-(π * t * z.im) * (p.1 : ℝ) ^ 2) * rexp (-π * (z.im / t) * (p.2 : ℝ) ^ 2) : ℝ) : ℂ) with hg
  -- the axis `m = 0`
  have h1 : HasSum (fun p : ℤ × ℤ => if p.1 = 0 then g p else 0) ((ϑ (z.im / t) : ℝ) : ℂ) := by
    have hinj : Function.Injective (fun k : ℤ => ((0 : ℤ), k)) := fun a b h => by simpa using h
    rw [← hinj.hasSum_iff]
    · have := Complex.hasSum_ofReal.2 (hasSum_theta (div_pos hy ht))
      refine this.congr_fun fun k => ?_
      simp [hg]
    · intro p hp
      have : p.1 ≠ 0 := fun h0 => hp ⟨p.2, by ext <;> simp [h0]⟩
      simp [this]
  -- the axis `k = 0`
  have h2 : HasSum (fun p : ℤ × ℤ => if p.2 = 0 then g p else 0) ((ϑ (t * z.im) : ℝ) : ℂ) := by
    have hinj : Function.Injective (fun m : ℤ => (m, (0 : ℤ))) := fun a b h => by simpa using h
    rw [← hinj.hasSum_iff]
    · have := Complex.hasSum_ofReal.2 (hasSum_theta (mul_pos ht hy))
      refine this.congr_fun fun m => ?_
      simp only [hg, Function.comp_apply, if_true, Int.cast_zero]
      congr 1
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, Real.exp_zero, mul_one]
      congr 1
      ring
    · intro p hp
      have : p.2 ≠ 0 := fun h0 => hp ⟨p.1, by ext <;> simp [h0]⟩
      simp [this]
  have h0 := hasSum_ite_eq (0 : ℤ × ℤ) (1 : ℂ)
  have hsum := (h1.add h2).sub h0
  have hval : ((ϑ (z.im / t) : ℝ) : ℂ) + ((ϑ (t * z.im) : ℝ) : ℂ) - 1 =
      (((ϑ (z.im / t) + ϑ (t * z.im) - 1 : ℝ) : ℂ)) := by push_cast; ring
  rw [hval] at hsum
  refine hsum.congr_fun fun p => ?_
  rcases p with ⟨m, k⟩
  by_cases hm : m = 0 <;> by_cases hk : k = 0
  · subst hm; subst hk
    simp [hg, cexp_latExp_axis]
  · subst hm
    simp [hk, hg, cexp_latExp_axis]
  · subst hk
    simp [hm, hg, cexp_latExp_axis]
  · have hmk : m * k ≠ 0 := mul_ne_zero hm hk
    simp [hm, hk, hmk]

theorem summable_rTerm (z : ℍ) {t : ℝ} (ht : 0 < t) :
    Summable fun p : ℤ × ℤ => if p.1 * p.2 = 0 then (0 : ℂ) else cexp (latExp z t p.1 p.2) := by
  refine Summable.of_norm_bounded (summable_norm_latExp z ht) fun p => ?_
  split_ifs <;> simp

theorem hasSum_rSeries (z : ℍ) {t : ℝ} (ht : 0 < t) :
    HasSum (fun p : ℤ × ℤ => if p.1 * p.2 = 0 then (0 : ℂ) else cexp (latExp z t p.1 p.2)) (rSeries z t) :=
  (summable_rTerm z ht).hasSum

/-- **The split**: `Θ_z(t) = ctTheta y t + √(t/y)⁻¹ ∑_{mk ≠ 0} e^{latExp z t m k}`. -/
theorem latTheta_split (z : ℍ) {t : ℝ} (ht : 0 < t) :
    latTheta z t = ctTheta z.im t + ((Real.sqrt (t / z.im))⁻¹ : ℝ) * rSeries z t := by
  have hs := summable_latExp z ht
  have hall : HasSum (fun p : ℤ × ℤ => cexp (latExp z t p.1 p.2)) (∑' m : ℤ, ∑' k : ℤ, cexp (latExp z t m k)) := by
    rw [← hs.tsum_prod' fun m => hs.prod_factor m]
    exact hs.hasSum
  have hr := hall.sub (hasSum_axes z ht)
  have hr' : HasSum (fun p : ℤ × ℤ => if p.1 * p.2 = 0 then (0 : ℂ) else cexp (latExp z t p.1 p.2))
      ((∑' m : ℤ, ∑' k : ℤ, cexp (latExp z t m k)) - (((ϑ (z.im / t) + ϑ (t * z.im) - 1 : ℝ) : ℂ))) := by
    refine hr.congr_fun fun p => ?_
    split_ifs <;> simp
  rw [latTheta_eq z ht, (hasSum_rSeries z ht).unique hr', ctTheta]
  push_cast
  ring

/-- **The remainder is the series of the off-axis modes**: `rTheta z t = √(t/y)⁻¹ ∑_{mk ≠ 0} e^{latExp z t m k}`. -/
theorem rTheta_eq (z : ℍ) {t : ℝ} (ht : 0 < t) :
    rTheta z t = ((Real.sqrt (t / z.im))⁻¹ : ℝ) * rSeries z t := by
  rw [rTheta, latTheta_split z ht]
  ring

end RH.WaveSystem.TrackA
