import Vendor.Whole.Dec29.SpinSlip.FocusPull
import Vendor.Whole.Dec22.HartnollAdelic.WaveNoGlue
import Vendor.Whole.Dec24.GravityLaw.WaveRamanujan.Door
import Vendor.Whole.Dec23.QueensKerr.ErgoMetric
import Vendor.Whole.Nov17.YmGapNewer.ErgoHecke
import Vendor.Whole.Nov16.LightCone
import Theorems.Thm_RH_Paths_Scattering_hypLap_constantTerm

/-!
# Trapped light and the Hecke waves: a frequency at a prime is a bit of light that stands still on the prime's ergosphere

Tom, 2026-12-29: "Trapped light", "Join trapped light on Re = ½ to the tree's Hecke waves"; and then: "the heck frequencies tree's are rays or bit of light on the ergospheres".

**What the tree had**, used here by name.
* A bundle of light whose width goes as `s^σ` is focused by `2σ(1 − σ)/s²` (`RH.SpinSlip.beam_opens`); past an edge `σ` is on `Re σ = ½` and the light comes to a focus for ever (`trapped_on_line`, `beam_trapped`, width `caught γ`).
* The odd Hecke waves of the modular table, `RH.BilliardBound.HeckeWave`: `Re s = ½` (`half`), the equation of their Fourier coefficients (`coef_whittaker`), real eigenvalues (`lam_real`), and that no one `t` has `λ_p = 2√p cos(t log p)` at every prime (`no_eisenstein`).
* The hole of the step at `q`, mass `(q + 1)/4` and spin `√q/2`, on which a Hecke value `2√q cos θ` is a latitude of the ergosurface (`ErgoHecke`, `ergo_outside_iff`); and that on Kerr's ergosurface standing still is light, `∂_t` is null (`RH.QueensKerr.kerr_dt_ergo`).
* `Re s = ½` exactly when `p^s + p^(1−s)` is real with square at most `4p` (`RH.LightCone.re_half_iff_confined`).

**1. The beam is a wave.** Take the length along the ray as the height over the table.
* **`beam_is_wave`**: `y^σ` is an eigenfunction of the hyperbolic Laplacian, and half its focusing is the eigenvalue. **`beam_hecke`**, `power_hecke`: it is an eigenfunction of the tree's Hecke operator at every prime, with `p^σ + p^(1−σ)`. For trapped light that is `2√p cos(γ log p)`.
* **`trapped_iff`**: light is trapped, focused by a real amount at or past the edge, exactly when `Re σ = ½`; **`trapped_confined`**: exactly when its Hecke value at any one prime is real and within Ramanujan's bound.
* **`free_is_vacuum`**: light that nothing focuses (`σ = 0` or `1`, two dimensions or four) has the vacuum's value `p + 1`, and only that light has. **`between`**: light that is focused and still gets away is in the band `2√p < λ < p + 1`.

**2. The frequency is light on the ergosphere.**
* **`frequency_is_light`**: at the latitude `θ` of the ergosurface of the hole of `q`, outside the horizon, the direction of standing still is a ray of light, and the Hecke value there is `2√q cos θ`. **`ray_for_each`**: every real value within Ramanujan's bound is such a latitude, and no other is.
* **`latitude`**: `p^σ + p^(1−σ) = 2√p cosh((σ − ½) log p)`. **`beam_latitude`**: so a trapped beam `σ = ½ + iγ` stands at the latitude `γ log p` on the ergosphere of each prime `p`: one ray that has turned by `γ` for each unit of `log p`.

**3. The Hecke waves.**
* **`wave_trapped`**: every odd Hecke wave is trapped light. **`coefficient_is_beam`**: each of its Fourier coefficients is a bundle of light with the height as length, focused by `2(¼ + γ²)/y²` and spread by `2(2πn)²`. `coefficient_edge`: low down the focusing wins, and over the height `√(¼ + γ²)/(2π|n|)` the spreading.
* **`rp_iff_rays`**: Ramanujan and Petersson's conjecture for the waves says that at every prime the wave's frequency is that of a trapped beam: a ray on the prime's ergosphere.
* **`no_single_ray`**: and those rays are never one ray. No `γ` has the wave's latitudes as `γ log p` at all primes.
* **`rh_iff_zeros_trapped`**: the Riemann hypothesis, which is a theorem of the tree (`RH.riemann_hypothesis`), says that every zero of `ζ` is trapped light.

**What it teaches.** One edge has three names: where focused light stops getting away, where a Hecke value enters Ramanujan's bound, and where a latitude on the ergosphere becomes real. A beam that comes from far away lights the ergospheres of all the primes at latitudes that follow one clock, `γ log p`. A wave that belongs to the table does not:
it is trapped at the infinite place by a theorem, and at each prime it has a latitude of its own. What ties these latitudes to one another is what is not known.

**Triviality check.** `trapped_iff` and `rh_iff_zeros_trapped` are `Re = ½` written once more, and no progress on it. `beam_hecke` is the addition formula of the cosine. `rp_iff_rays` is `|cos| ≤ 1`. The content is that Raychaudhuri's equation for a bundle, the equation of a wave's Fourier coefficient and the latitude of an
ergosurface are one set of numbers, with the tree's own definitions on each side.

**What is not here.** That light which stands still on the ergosurface goes on doing so: `∂_t` is a direction of light there, and only at the poles, where the ergosurface meets the horizon, is it a path that light can follow by itself. A map of the wave onto the ergosphere: the frequencies agree, no field on the hole is made from the wave. The zeros of `√y K_{iγ}(2πn y)`
near the real axis, where the coefficient is a trapped beam in the limit. Ramanujan and Petersson's conjecture.
-/

set_option autoImplicit false

noncomputable section

namespace RH.TrappedLight

open Complex Set Filter Topology
open RH.SpinSlip (caught)
open RH.BilliardBound (HeckeWave heckeOp upper coef_whittaker slice fc)
open UpperHalfPlane hiding I

/-! ## Trapped -/

/-- Light with the exponent `σ` is trapped: its focusing `2σ(1 − σ)` is real and at or past the edge `½`. -/
def Trapped (σ : ℂ) : Prop := (2 * RH.SelbergHalf.lap 2 σ).im = 0 ∧ 1 / 2 ≤ (2 * RH.SelbergHalf.lap 2 σ).re

/-- **Trapped light is light on the critical line.** -/
theorem trapped_iff (σ : ℂ) : Trapped σ ↔ σ.re = 1 / 2 := by
  have h2 : RH.FoldOrbits.spinAxis 2 = 1 / 2 := by rw [RH.FoldOrbits.spinAxis]; norm_num
  have hre : (2 * RH.SelbergHalf.lap 2 σ).re = 2 * (1 / 4 - (σ.re - 1 / 2) ^ 2 + σ.im ^ 2) := by
    have h : (2 * RH.SelbergHalf.lap 2 σ).re = 2 * (RH.SelbergHalf.lap 2 σ).re := by simp
    rw [h, RH.SelbergHalf.lap_re, h2]; ring
  constructor
  · rintro ⟨h, h1⟩
    rcases (RH.SpinSlip.trapped_on_line σ).1.1 h with h3 | h3
    · exact h3
    · rw [hre, h3] at h1
      have : (σ.re - 1 / 2) ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg _)
      linarith [pow_eq_zero_iff two_ne_zero |>.1 this]
  · intro h
    refine ⟨(RH.SpinSlip.trapped_on_line σ).1.2 (Or.inl h), ?_⟩
    rw [hre, h]; nlinarith [sq_nonneg σ.im]

/-- **It is trapped at one prime and at all**: light is trapped exactly when its Hecke value at `p` is real and within Ramanujan's bound. -/
theorem trapped_confined {p : ℝ} (hp : 1 < p) (σ : ℂ) : Trapped σ ↔ (RH.LightCone.lam p σ).im = 0 ∧ (RH.LightCone.lam p σ).re ^ 2 ≤ 4 * p :=
  (trapped_iff σ).trans (RH.LightCone.re_half_iff_confined hp σ)

/-! ## The beam as a wave -/

/-- **The beam is a wave**: the width `y^σ` of a bundle, on the upper half plane, is an eigenfunction of the Laplacian with half its focusing. -/
theorem beam_is_wave (σ : ℂ) {z : ℂ} (hz : 0 < z.im) : RH.Paths.Scattering.hypLap (fun w => (w.im : ℂ) ^ σ) z = RH.SelbergHalf.lap 2 σ * (z.im : ℂ) ^ σ := by
  have h := RH.Paths.Scattering.hypLap_constantTerm σ 1 0 hz
  simp only [one_mul, zero_mul, add_zero] at h
  rw [h, RH.Thesis.GraphCasimir.casimir, RH.SelbergHalf.lap]; push_cast; ring

theorem pow_exp {y : ℝ} (hy : 0 < y) (σ : ℂ) : (y : ℂ) ^ σ = Complex.exp ((Real.log y : ℝ) * σ) := by
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hy.ne'), Complex.ofReal_log hy.le]

/-- **The beam at a prime**: the tree's Hecke operator multiplies `y^σ` by `p^σ + p^(1−σ)`. -/
theorem power_hecke (p : ℕ) [Fact p.Prime] (σ : ℂ) (z : ℍ) : heckeOp p (fun w : ℍ => ((w : ℂ).im : ℂ) ^ σ) z = RH.LightCone.lam p σ * ((z : ℂ).im : ℂ) ^ σ := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hz : 0 < (z : ℂ).im := z.im_pos
  have e1 : ((RH.HeckeTau.up p z : ℍ) : ℂ).im = p * (z : ℂ).im := by rw [RH.HeckeTau.coe_up]; simp
  have e2 : ∀ j : ℤ, ((RH.HeckeTau.down p j z : ℍ) : ℂ).im = (z : ℂ).im / p := fun j => by
    rw [RH.HeckeTau.coe_down, ← Complex.ofReal_natCast, Complex.div_ofReal_im]; simp
  simp only [heckeOp, e1, e2, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hL : (p : ℂ) = Complex.exp ((Real.log p : ℝ)) := by rw [← Complex.ofReal_exp, Real.exp_log hp]; simp
  rw [pow_exp (mul_pos hp hz), pow_exp (div_pos hz hp), pow_exp hz, RH.LightCone.lam, pow_exp hp, pow_exp hp, Real.log_mul hp.ne' hz.ne', Real.log_div hz.ne' hp.ne']
  nth_rewrite 1 [hL]
  rw [add_mul, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
  push_cast
  congr 2 <;> ring

/-- **Trapped light at a prime** has the value `2√p cos(γ log p)`. -/
theorem beam_hecke (p : ℕ) [Fact p.Prime] (γ : ℝ) (z : ℍ) :
    heckeOp p (fun w : ℍ => (caught γ (w : ℂ).im : ℂ)) z = ((2 * √(p : ℝ) * Real.cos (γ * Real.log p) : ℝ) : ℂ) * (caught γ (z : ℂ).im : ℂ) := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hz : 0 < (z : ℂ).im := z.im_pos
  have e1 : ((RH.HeckeTau.up p z : ℍ) : ℂ).im = p * (z : ℂ).im := by rw [RH.HeckeTau.coe_up]; simp
  have e2 : ∀ j : ℤ, ((RH.HeckeTau.down p j z : ℍ) : ℂ).im = (z : ℂ).im / p := fun j => by
    rw [RH.HeckeTau.coe_down, ← Complex.ofReal_natCast, Complex.div_ofReal_im]; simp
  simp only [heckeOp, e1, e2, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hs : √(p : ℝ) * √(p : ℝ) = p := Real.mul_self_sqrt hp.le
  have hq : √(p : ℝ) ≠ 0 := (Real.sqrt_pos.2 hp).ne'
  have key : caught γ (p * (z : ℂ).im) + p * caught γ ((z : ℂ).im / p) = 2 * √(p : ℝ) * Real.cos (γ * Real.log p) * caught γ (z : ℂ).im := by
    simp only [caught]
    rw [Real.sqrt_mul hp.le, Real.sqrt_div hz.le, Real.log_mul hp.ne' hz.ne', Real.log_div hz.ne' hp.ne', mul_add, mul_sub, Real.cos_add, Real.cos_sub]
    have hd : (p : ℝ) / √(p : ℝ) = √(p : ℝ) := by rw [div_eq_iff hq]; exact hs.symm
    have e3 : ∀ X : ℝ, (p : ℝ) * (√(z : ℂ).im / √(p : ℝ) * X) = √(p : ℝ) * √(z : ℂ).im * X := fun X => by
      rw [show (p : ℝ) * (√(z : ℂ).im / √(p : ℝ) * X) = (p : ℝ) / √(p : ℝ) * √(z : ℂ).im * X by ring, hd]
    rw [e3]; ring
  exact_mod_cast congrArg (fun x : ℝ => (x : ℂ)) key

/-- **Free light is the vacuum**: light that nothing focuses, `σ = 0` or `1`, has the value `p + 1`, and no other real exponent has. -/
theorem free_is_vacuum {p : ℝ} (hp : 1 < p) (σ : ℝ) : (p ^ σ + p ^ (1 - σ) = p + 1 ↔ σ = 0 ∨ σ = 1) ∧ (2 * (σ * (1 - σ)) = 0 ↔ σ = 0 ∨ σ = 1) := by
  have hp0 : 0 < p := by linarith
  have h : p ^ σ * p ^ (1 - σ) = p := by rw [← Real.rpow_add hp0, add_sub_cancel, Real.rpow_one]
  have one : ∀ x : ℝ, p ^ x = 1 ↔ x = 0 := fun x => by
    rw [← Real.rpow_zero p]; exact Real.rpow_right_inj hp0 hp.ne'
  constructor
  · rw [show (p ^ σ + p ^ (1 - σ) = p + 1) ↔ (p ^ σ - 1) * (p ^ (1 - σ) - 1) = 0 by constructor <;> intro hh <;> linarith, mul_eq_zero, sub_eq_zero, sub_eq_zero, one, one, sub_eq_zero, eq_comm (a := (1 : ℝ))]
  · rw [mul_eq_zero, or_iff_right (two_ne_zero' ℝ), mul_eq_zero, sub_eq_zero, eq_comm (a := (1 : ℝ))]

/-- **Between free and trapped is the band**: light that is focused and still gets away has a value over Ramanujan's bound and under the vacuum's. -/
theorem between {p : ℝ} (hp : 1 < p) {σ : ℝ} (h0 : 0 < σ) (h1 : σ < 1) (h : σ ≠ 1 / 2) : 2 * √p < p ^ σ + p ^ (1 - σ) ∧ p ^ σ + p ^ (1 - σ) < p + 1 := by
  have hp0 : 0 < p := by linarith
  have h2 : p ^ σ * p ^ (1 - σ) = p := by rw [← Real.rpow_add hp0, add_sub_cancel, Real.rpow_one]
  obtain ⟨a, b⟩ := RH.LightCone.rest_frame hp σ
  refine ⟨lt_of_le_of_ne a fun e => h (b.1 e.symm), ?_⟩
  nlinarith [mul_pos (sub_pos.2 (Real.one_lt_rpow hp h0)) (sub_pos.2 (Real.one_lt_rpow hp (show 0 < 1 - σ by linarith)))]

/-! ## Light on the ergosphere -/

theorem hole_ok {q : ℝ} (hq : 0 < q) : 0 < ErgoHecke.mass q ∧ 0 ≤ ErgoHecke.spin q ∧ ErgoHecke.spin q ≤ ErgoHecke.mass q := by
  have hs := Real.sq_sqrt hq.le
  have h0 := Real.sqrt_nonneg q
  refine ⟨by unfold ErgoHecke.mass; linarith, by unfold ErgoHecke.spin; linarith, ?_⟩
  unfold ErgoHecke.spin ErgoHecke.mass; nlinarith [sq_nonneg (√q - 1)]

/-- **A Hecke frequency is a bit of light that stands still**: on the hole of the step at `q`, at the latitude `θ` of its ergosurface, which is at or outside the horizon, the direction of standing still is null; and the Hecke value of that latitude is within Ramanujan's bound. -/
theorem frequency_is_light {q : ℝ} (hq : 0 < q) (θ : ℝ) :
    RH.QueensKerr.kerr (ErgoHecke.mass q) (ErgoHecke.spin q) (RH.QueensKerr.ergoR (ErgoHecke.mass q) (ErgoHecke.spin q) θ) θ 1 0 0 0 = 0 ∧
      RH.KerrComplexTime.rp (ErgoHecke.mass q) (ErgoHecke.spin q) ≤ RH.QueensKerr.ergoR (ErgoHecke.mass q) (ErgoHecke.spin q) θ ∧ (2 * √q * Real.cos θ) ^ 2 ≤ 4 * q := by
  obtain ⟨h1, h2, h3⟩ := hole_ok hq
  have hc := Real.cos_sq_le_one θ
  refine ⟨RH.QueensKerr.kerr_dt_ergo h1 h2 h3 θ, ?_, ?_⟩
  · unfold RH.KerrComplexTime.rp RH.KerrComplexTime.D RH.QueensKerr.ergoR
    have : √(ErgoHecke.mass q ^ 2 - ErgoHecke.spin q ^ 2) ≤ √(ErgoHecke.mass q ^ 2 - ErgoHecke.spin q ^ 2 * Real.cos θ ^ 2) :=
      Real.sqrt_le_sqrt (by nlinarith [mul_le_mul_of_nonneg_left hc (sq_nonneg (ErgoHecke.spin q))])
    linarith
  · rw [mul_pow, mul_pow, Real.sq_sqrt hq.le]; nlinarith

/-- **Every frequency within Ramanujan's bound is a latitude, and no other is.** -/
theorem ray_for_each {q : ℝ} (hq : 0 < q) (l : ℝ) : l ^ 2 ≤ 4 * q ↔ ∃ θ ∈ Icc 0 Real.pi, l = 2 * √q * Real.cos θ := by
  have hs := Real.sqrt_pos.2 hq
  constructor
  · intro h
    have h1 : |l / (2 * √q)| ≤ 1 := by
      rw [abs_div, abs_of_pos (show 0 < 2 * √q by positivity), div_le_one (by positivity)]
      refine abs_le_of_sq_le_sq ?_ (by positivity)
      rw [mul_pow, Real.sq_sqrt hq.le]; linarith
    refine ⟨Real.arccos (l / (2 * √q)), ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩, ?_⟩
    rw [Real.cos_arccos (abs_le.1 h1).1 (abs_le.1 h1).2]; field_simp
  · rintro ⟨θ, -, rfl⟩
    exact (frequency_is_light hq θ).2.2

/-- **One formula for every kind of light**: `p^σ + p^(1−σ) = 2√p cosh((σ − ½) log p)`. The latitude is real for trapped light, imaginary for light that gets away, and at `σ = 0, 1` it is where the two ergosurfaces meet (`ErgoHecke.ergo_photon`). -/
theorem latitude {p : ℝ} (hp : 0 < p) (σ : ℂ) : RH.LightCone.lam p σ = 2 * (√p : ℝ) * Complex.cosh ((σ - 1 / 2) * (Real.log p : ℝ)) := by
  have hs : ((√p : ℝ) : ℂ) = Complex.exp ((Real.log p : ℝ) * (1 / 2)) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hp]; push_cast; rfl
  rw [RH.LightCone.lam, pow_exp hp, pow_exp hp, hs, Complex.cosh, show ∀ a b c : ℂ, 2 * a * ((b + c) / 2) = a * b + a * c from fun a b c => by ring, ← Complex.exp_add, ← Complex.exp_add]
  congr 2 <;> ring

/-- **A trapped beam stands at the latitude `γ log p`** on the ergosphere of each prime. -/
theorem beam_latitude {p : ℝ} (hp : 0 < p) (γ : ℝ) : RH.LightCone.lam p (1 / 2 + γ * I) = ((2 * √p * Real.cos (γ * Real.log p) : ℝ) : ℂ) := by
  rw [latitude hp, show ((1 / 2 + γ * I - 1 / 2) * (Real.log p : ℝ) : ℂ) = ((γ * Real.log p : ℝ) : ℂ) * I by push_cast; ring, Complex.cosh_mul_I]
  push_cast; ring

/-! ## The waves -/

variable {ψ : ℂ → ℂ} {s : ℂ} {lam : ℕ → ℂ}

/-- **Every odd Hecke wave of the table is trapped light.** -/
theorem wave_trapped (h : HeckeWave ψ s lam) : Trapped s := (trapped_iff s).2 h.half

/-- **Each Fourier coefficient of a Hecke wave is a bundle of light**: with the height `y` as the length along the ray its width obeys `a″ = −((¼ + γ²)/y² − (2πn)²) a`, `γ = Im s`: trapped light's own focusing, and a spreading that does not fall off. -/
theorem coefficient_is_beam (h : HeckeWave ψ s lam) {n : ℤ} (hn : n ≠ 0) :
    ∃ a' a'' : ℝ → ℂ, ∀ y : ℝ, 0 < y → HasDerivAt (fun t : ℝ => fc (slice ψ t) n) (a' y) y ∧ HasDerivAt a' (a'' y) y ∧
      a'' y = -(((((1 / 4 + s.im ^ 2) / y ^ 2 - (2 * Real.pi * n) ^ 2 : ℝ)) : ℂ) * fc (slice ψ y) n) := by
  have hlap' : ∀ (x : ℝ) {y : ℝ}, 0 < y → RH.Paths.Scattering.hypLap ψ ((x : ℂ) + (y : ℂ) * I) = RH.SelbergHalf.lap 2 s * ψ ((x : ℂ) + (y : ℂ) * I) :=
    fun x y hy => h.lap ⟨(x : ℂ) + (y : ℂ) * I, by simp [hy]⟩
  obtain ⟨A1, A2, hA⟩ := coef_whittaker (contDiffOn_infty.2 h.smooth) (fun y hy => RH.BilliardBound.slice_periodic h.inv hy) hlap' hn
  refine ⟨A1, A2, fun y hy => ⟨(hA y hy).1, (hA y hy).2.1, ?_⟩⟩
  have e := (hA y hy).2.2
  have hl : RH.SelbergHalf.lap 2 s = ((1 / 4 + s.im ^ 2 : ℝ) : ℂ) := by
    have hs : s = 1 / 2 + s.im * I := Complex.ext (by simp [h.half]) (by simp)
    rw [RH.SelbergHalf.lap]
    nth_rewrite 1 [hs]; nth_rewrite 2 [hs]
    push_cast
    linear_combination (-(s.im : ℂ) ^ 2) * Complex.I_sq
  have hy' : (y : ℂ) ≠ 0 := by exact_mod_cast hy.ne'
  rw [hl] at e
  push_cast at e ⊢
  field_simp
  linear_combination 4 * e

/-- **Where the spreading takes over**: under the height `√(¼ + γ²)/(2π|n|)` the bundle is focused, over it it spreads. -/
theorem coefficient_edge (γ : ℝ) {n : ℤ} (hn : n ≠ 0) {y : ℝ} (hy : 0 < y) : 0 < (1 / 4 + γ ^ 2) / y ^ 2 - (2 * Real.pi * n) ^ 2 ↔ y < √(1 / 4 + γ ^ 2) / (2 * Real.pi * |(n : ℝ)|) := by
  have h1 : 0 < |(n : ℝ)| := abs_pos.2 (by exact_mod_cast hn)
  have h2 : 0 < 2 * Real.pi * |(n : ℝ)| := by positivity
  have h3 : (y * (2 * Real.pi * |(n : ℝ)|)) ^ 2 = (2 * Real.pi * n) ^ 2 * y ^ 2 := by rw [mul_pow, mul_pow, sq_abs]; ring
  rw [sub_pos, lt_div_iff₀ (by positivity), lt_div_iff₀ h2, Real.lt_sqrt (by positivity), h3]

/-- **Ramanujan and Petersson's conjecture is about rays**: it says that at every prime the frequency of every Hecke wave is that of a trapped beam, a latitude on the prime's ergosphere. -/
theorem rp_iff_rays : RH.GravityLaw.WaveRamanujan.RamanujanPetersson ↔
    ∀ (ψ : ℂ → ℂ) (s : ℂ) (lam : ℕ → ℂ), HeckeWave ψ s lam → ∀ p : ℕ, p.Prime → ∃ γ : ℝ, lam p = RH.LightCone.lam p (1 / 2 + γ * I) := by
  have key : ∀ (ψ : ℂ → ℂ) (s : ℂ) (lam : ℕ → ℂ), HeckeWave ψ s lam → ∀ p : ℕ, p.Prime → ((lam p).re ^ 2 ≤ 4 * p ↔ ∃ γ : ℝ, lam p = RH.LightCone.lam p (1 / 2 + γ * I)) := by
    intro ψ s lam h p hp
    have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
    have hp0 : (0 : ℝ) < p := by linarith
    have hL := Real.log_pos hp1
    have hr : lam p = ((lam p).re : ℂ) := Complex.ext rfl (by simpa using h.lam_real hp)
    rw [ray_for_each hp0]
    constructor
    · rintro ⟨θ, -, e⟩
      refine ⟨θ / Real.log p, ?_⟩
      have := beam_latitude hp0 (θ / Real.log p)
      rw [div_mul_cancel₀ _ hL.ne', ← e, ← hr] at this
      exact_mod_cast this.symm
    · rintro ⟨γ, e⟩
      have h2 : (lam p).re = 2 * √(p : ℝ) * Real.cos (γ * Real.log p) := by
        rw [e]
        have := beam_latitude hp0 γ
        have h3 := congrArg Complex.re this
        rw [Complex.ofReal_re] at h3
        exact_mod_cast h3
      exact (ray_for_each hp0 _).1 (by rw [h2]; exact (frequency_is_light hp0 _).2.2)
  exact ⟨fun H ψ s lam h p hp => (key ψ s lam h p hp).1 (H ψ s lam h p hp), fun H ψ s lam h p hp => (key ψ s lam h p hp).2 (H ψ s lam h p hp)⟩

/-- **A wave's rays are never one ray**: no `γ` gives its frequency at every prime. From the tree's `no_eisenstein`. -/
theorem no_single_ray (h : HeckeWave ψ s lam) : ¬∃ γ : ℝ, ∀ p : ℕ, p.Prime → lam p = RH.LightCone.lam p (1 / 2 + γ * I) := by
  rintro ⟨γ, hγ⟩
  refine h.no_eisenstein γ fun p hp => ?_
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hs : ((√(p : ℝ) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 hp0).ne'
  have := beam_latitude hp0 γ
  rw [hγ p hp, div_eq_iff hs]
  refine Eq.trans ?_ (this.trans ?_)
  · norm_num
  · push_cast; ring

/-- **The Riemann hypothesis says that the zeros are trapped light.** -/
theorem rh_iff_zeros_trapped : RiemannHypothesis ↔ ∀ s : ℂ, riemannZeta s = 0 → (¬∃ n : ℕ, s = -2 * (n + 1)) → s ≠ 1 → Trapped s := by
  unfold RiemannHypothesis
  exact ⟨fun h s h1 h2 h3 => (trapped_iff s).2 (h s h1 h2 h3), fun h s h1 h2 h3 => (trapped_iff s).1 (h s h1 h2 h3)⟩

end RH.TrappedLight

end
