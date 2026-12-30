import Vendor.Whole.Dec30.WaveSystem.ContinuousSpectrum

/-!
# Layer L3, Track F1, module 1: the profile shift, a free wave line in `log y`

Layer L3 of the wave system (`dag/plans/2026-12-30_wave_system.md`, "L3: the wave group on the continuous part"), steps 1–3:
the profile shift, multiplication operators on `L²(ℝ₊)`, the half-wave group and its cosine and sine families on the
continuous subspace, d'Alembert, the wave equation and the energy for dense data.

## Found table (tree hits, read before any Lean; Track F1 as a whole)

| file | name | statement | how used |
|---|---|---|---|
| `WaveSystem/Profile.lean` | `Profile`, `Profile.lap`, `hhat`, `eisT` | `k` smooth with compact support; `ĥ(s) = ∫ k(u)e^{−su}du`; `eisT P t = ĥ(½+it) + φ(½−it)ĥ(½−it)` | the shift and its transform (module 1) |
| `TrackE1/ProfileSpace.lean` | `Profile.k_injective`, `Module ℂ Profile`, `k_add`, `k_smul` | the vector space of profiles, operations `rfl` on `k` | `shift_add`, the linearity of the shift (module 1) |
| `TrackE1/Constants.lean` | `cconst`, `Qv`, **`shift P a`**, `hhat_shift_one`, `bumpProfile`, `hhat_bump_ne` | `c_P = (3/π)ĥ(1)`; `k ↦ e^{−a}k(· + a)` keeps `ĥ(1)`; a profile with `ĥ(1) ≠ 0` | `cconst_shift`; E1's shift is `e^{−a/2}` times ours (`shiftE1_eq`); `shift_bump_ne` (module 1); `dAlembert_pseis` (module 4) |
| `TrackE1/Transform.lean` | `Hc`, `QcL`, `coe_QcL`, `denseRange_QcL`, `L2` | the continuous subspace and its dense family `Ψ_P − c_P·1` | throughout |
| `TrackE1/HalfLine.lean` | `L2p`, **`norm_sq_Lp`**, **`eisHalf : Hc ≃ₗᵢ[ℂ] L2p`**, **`eisHalf_pseis_ae`** | `‖g‖² = ∫‖g‖²`; `eisHalf (Ψ_P − c_P·1) = (4π)^{−½} eisT P` on `t > 0` | the spectral side of every operator (modules 2–4) |
| `TrackE1/Range.lean` | `eisT_neg` | `eisT P (−t) = φ(½+it) eisT P t` | read (why only `cos` has a profile form) |
| `WaveSystem/ContinuousSpectrum.lean` | `QcL_eq`, **`eisHalf_lap`**, `cconst_lap`, `continuous_spectrum` | `eisHalf (QcL P.lap) = (¼+t²) eisHalf (QcL P)` | `(Δ − ¼)` is multiplication by `t²` (module 4) |
| `TrackE2/Transform.lean` | `eisT_lap`, `hhat_lap_one` | `eisT P.lap = (¼+t²) eisT P` | read; through `eisHalf_lap` |
| `TrackD2/Transform.lean` | `integrable_k`, `continuous_k`, `differentiable_hhat` | `k` integrable; `ĥ` entire | read |
| `TrackD1/Inner.lean`, `TrackD1/Pseis.lean` | `integrable_hhat_integrand`, `oneH`, `pseisH` | `u ↦ k(u)e^{−su}` integrable; the constant `1`; the class of `Ψ_P` | read (the substitution in `hhat_shift` needs no integrability); `oneH`, `pseisH` in `dAlembert_pseis` (module 4) |
| `Vendor/Whole/Dec24/GravityLaw/Evolution/Diagonal.lean` | `mulL2`, `diag`, `flow`, `flow_add`, `flow_zero`, **`continuous_flow`**, `hasDerivAt_flow` | bounded multipliers on `ℓ²`, the unitary group of a diagonal operator, strong continuity, the Schrödinger equation | the shape followed: `mulL`, `mulIso`, `halfWave`, `continuous_halfWave` (modules 2–3) |
| `Vendor/Whole/Dec24/TransferCluster/SlicePair.lean` | `memLp_mul`, **`mulOp`**, `mulOp_ae`, `norm_mulOp_le` | multiplication by a continuous real function on a real `L²(μ)`, by `LinearMap.mkContinuous` | the construction of `mulL` for complex bounded measurable symbols (module 2) |
| `Vendor/Nov02/LPMargin.lean` (docstring) | the cusp picture | `u = y^{½}v(log y, t)` turns `u_tt = −(Δ−¼)u` into `v_tt = v_rr`: the wave group is translation in `log y` | `kappa_shift`: in `κ = k e^{−u/2}` the shift is a translation (module 1) |
| `TrackB/Translation.lean` | `translIso`, `transl` | translation on `L²(ℝ)` (strong continuity not proved there) | read; F2 joins it |
| Mathlib | `integral_add_right_eq_self`, `Complex.cos`, `LinearMap.mkContinuous`, `MemLp.of_le_mul`, `tendsto_integral_filter_of_dominated_convergence`, `hasDerivAt_iff_tendsto_slope_zero`, `Real.abs_cos_sub_cos_le`, `Real.abs_sin_sub_sin_le`, `Real.abs_sin_le_abs`, `indicatorConstLp` | | modules 1–4 |

Searched (`rg --no-ignore` over `Vendor`, `Theorems`, `Definitions`, `Ports`, `intake`, `.lake/ym_gap`, `.lake/alpo`): `halfWave`,
`cosWave`, `sinWave`, `d'Alembert`, `dAlembert`, `wave group`, `waveGroup`, `mulL2p`, `mulOp`, `mulLp`, `multiplication operator`,
`hhat_shift`, `eisT_shift`, `cos_mul_eisT`, `k (u + τ)`, `exp (-τ / 2)`, `hasDerivAt_iff_tendsto_slope`,
`tendsto_integral_filter_of_dominated_convergence`. Hits: the ones above; `wave group` otherwise only in docstrings saying it
is not built (`TrackB/Cusp.lean`, `TrackB/HilbertSum.lean`, `LatticeHP/LatticeGenerator.lean`); `FreeSpeed.lean` has
d'Alembert's formula for the free string, not on the surface. No automorphic wave group, no multiplication operator by a complex
bounded symbol on `L²(ℝ₊)`, no `L²`-valued derivative lemma. The new work is the join.

## Here (module 1)

* **`Profile.shift τ P`**: `k ↦ e^{−τ/2} k(· + τ)`, i.e. `h(y) ↦ e^{−τ/2} h(e^τ y)`. `shift_zero`, **`shift_add`** (a group
  action of `ℝ`), `shift_padd`, `shift_smul` (linear in the profile), `shiftE1_eq` (TrackE1's shift is `e^{−a/2}` times this
  one).
* **`hhat_shift`**: `ĥ_{S_τ P}(s) = e^{τ(s − ½)} ĥ_P(s)`.
* **`eisT_shift`**: `eisT (S_τ P) t = e^{iτt} ĥ(½+it) + φ(½−it) e^{−iτt} ĥ(½−it)`.
* **`cos_mul_eisT`**: `cos(τt) eisT P t = ½(eisT (S_τ P) t + eisT (S_{−τ} P) t)`.
* `cconst_shift`: `c_{S_τ P} = e^{τ/2} c_P`; `shift_bump_ne`: for `τ ≠ 0` the shift moves a profile with `ĥ(1) ≠ 0`.
* **`kappa_shift`**: with `κ_P(u) = k(u) e^{−u/2}` (`= y^{−½} h(y)`), `κ_{S_τ P}(u) = κ_P(u + τ)`.

## What it teaches

In the coordinate `κ = y^{−½}h` on `r = log y` the shift is pure translation, and on the critical line it multiplies the two
cusp waves `y^{½ ± it}` by `e^{±iτt}`. So the cusp is a free wave line: the profile shift is the free wave group in `log y`, and
only the even combination `cos(τt)` is again a shift of the Eisenstein transform, because `eisT` couples `t` and `−t` through
`φ(½ + it)`.

## What is not here

Multiplication operators (module 2); the wave groups on `Hc` (module 3); derivatives and energy (module 4).
-/

set_option autoImplicit false

noncomputable section

namespace RH.WaveSystem.TrackF1

open Complex MeasureTheory Set
open RH.WaveSystem (Profile hhat eisT)
open RH.Paths.Scattering (phi)

namespace Profile

/-- **The profile shift**: `k ↦ e^{−τ/2} k(· + τ)`, i.e. `h(y) ↦ e^{−τ/2} h(e^τ y)`. -/
def shift (τ : ℝ) (P : Profile) : Profile where
  k u := (Real.exp (-τ / 2) : ℂ) * P.k (u + τ)
  smooth := contDiff_const.mul (P.smooth.comp (contDiff_id.add contDiff_const))
  compact := (P.compact.comp_homeomorph (Homeomorph.addRight τ)).mul_left

theorem shift_k (τ : ℝ) (P : Profile) (u : ℝ) : (shift τ P).k u = (Real.exp (-τ / 2) : ℂ) * P.k (u + τ) := rfl

theorem shift_zero (P : Profile) : shift 0 P = P := by
  refine TrackE1.Profile.k_injective (funext fun u => ?_)
  simp [shift_k]

/-- **The shifts form a group action of `ℝ`**: `S_{σ+τ} = S_σ ∘ S_τ`. -/
theorem shift_add (σ τ : ℝ) (P : Profile) : shift (σ + τ) P = shift σ (shift τ P) := by
  refine TrackE1.Profile.k_injective (funext fun u => ?_)
  simp only [shift_k]
  rw [show u + (σ + τ) = u + σ + τ by ring, ← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add]
  congr 3
  ring

theorem shift_padd (τ : ℝ) (P Q : Profile) : shift τ (P + Q) = shift τ P + shift τ Q := by
  refine TrackE1.Profile.k_injective (funext fun u => ?_)
  simp only [shift_k, TrackE1.Profile.k_add, Pi.add_apply]
  ring

theorem shift_smul (τ : ℝ) (c : ℂ) (P : Profile) : shift τ (c • P) = c • shift τ P := by
  refine TrackE1.Profile.k_injective (funext fun u => ?_)
  simp only [shift_k, TrackE1.Profile.k_smul, Pi.smul_apply, smul_eq_mul]
  ring

/-- **TrackE1's push down the cusp is `e^{−a/2}` times the shift.** -/
theorem shiftE1_eq (P : Profile) (a : ℝ) : TrackE1.shift P a = (Real.exp (-a / 2) : ℂ) • shift a P := by
  refine TrackE1.Profile.k_injective (funext fun u => ?_)
  simp only [TrackE1.shift, shift_k, TrackE1.Profile.k_smul, Pi.smul_apply, smul_eq_mul]
  rw [← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add]
  congr 3
  ring

end Profile

open _root_.RH.WaveSystem.TrackF1.Profile

/-! ## 1. The transform of a shifted profile -/

/-- **`ĥ_{S_τ P}(s) = e^{τ(s − ½)} ĥ_P(s)`.** -/
theorem hhat_shift (τ : ℝ) (P : Profile) (s : ℂ) :
    hhat (shift τ P) s = cexp (τ * (s - 1 / 2)) * hhat P s := by
  unfold hhat
  have e : ∀ u : ℝ, (shift τ P).k u * cexp (-(s * u)) =
      cexp (τ * (s - 1 / 2)) * (P.k (u + τ) * cexp (-(s * ((u + τ : ℝ) : ℂ)))) := by
    intro u
    rw [shift_k, Complex.ofReal_exp]
    have h1 : cexp (τ * (s - 1 / 2)) * cexp (-(s * ((u + τ : ℝ) : ℂ))) =
        cexp (((-τ / 2 : ℝ) : ℂ)) * cexp (-(s * u)) := by
      rw [← Complex.exp_add, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    linear_combination (-(P.k (u + τ))) * h1
  simp_rw [e]
  rw [integral_const_mul]
  congr 1
  exact integral_add_right_eq_self (fun v : ℝ => P.k v * cexp (-(s * (v : ℂ)))) τ

/-- **On the critical line the shift multiplies the two cusp waves by `e^{±iτt}`**:
`eisT (S_τ P) t = e^{iτt} ĥ(½ + it) + φ(½ − it) e^{−iτt} ĥ(½ − it)`. -/
theorem eisT_shift (τ : ℝ) (P : Profile) (t : ℝ) :
    eisT (shift τ P) t = cexp (((τ * t : ℝ) : ℂ) * I) * hhat P (1 / 2 + t * I) +
      phi (1 / 2 - t * I) * (cexp (-(((τ * t : ℝ) : ℂ) * I)) * hhat P (1 / 2 - t * I)) := by
  unfold eisT
  rw [hhat_shift, hhat_shift,
    show (τ : ℂ) * (1 / 2 + t * I - 1 / 2) = ((τ * t : ℝ) : ℂ) * I by push_cast; ring,
    show (τ : ℂ) * (1 / 2 - t * I - 1 / 2) = -(((τ * t : ℝ) : ℂ) * I) by push_cast; ring]

/-- **d'Alembert on the line**: `cos(τt) eisT P t = ½ (eisT (S_τ P) t + eisT (S_{−τ} P) t)`. -/
theorem cos_mul_eisT (τ : ℝ) (P : Profile) (t : ℝ) :
    (Real.cos (τ * t) : ℂ) * eisT P t = (1 / 2 : ℂ) * (eisT (shift τ P) t + eisT (shift (-τ) P) t) := by
  rw [eisT_shift, eisT_shift, eisT]
  have hc : (Real.cos (τ * t) : ℂ) = (cexp (((τ * t : ℝ) : ℂ) * I) + cexp (-(((τ * t : ℝ) : ℂ) * I))) / 2 := by
    rw [Complex.ofReal_cos, Complex.cos, neg_mul]
  have e1 : (((-τ) * t : ℝ) : ℂ) = -(((τ * t : ℝ) : ℂ)) := by push_cast; ring
  rw [e1, neg_mul, neg_neg, hc]
  ring

/-- `c_{S_τ P} = e^{τ/2} c_P`. -/
theorem cconst_shift (τ : ℝ) (P : Profile) :
    TrackE1.cconst (shift τ P) = (Real.exp (τ / 2) : ℂ) * TrackE1.cconst P := by
  unfold TrackE1.cconst
  rw [hhat_shift, Complex.ofReal_exp]
  push_cast
  ring_nf

/-- **The shift moves profiles**: for `τ ≠ 0`, `S_τ` changes TrackE1's bump profile (whose `ĥ(1) ≠ 0`), since
`ĥ_{S_τ P}(1) = e^{τ/2} ĥ_P(1)`. So d'Alembert relates different profiles. -/
theorem shift_bump_ne {τ : ℝ} (hτ : τ ≠ 0) : shift τ TrackE1.bumpProfile ≠ TrackE1.bumpProfile := by
  intro h
  have h1 := hhat_shift τ TrackE1.bumpProfile 1
  rw [h] at h1
  have h2 : (cexp (τ * (1 - 1 / 2)) - 1) * hhat TrackE1.bumpProfile 1 = 0 := by linear_combination -h1
  rcases mul_eq_zero.1 h2 with h3 | h3
  · have h4 : cexp (τ * (1 - 1 / 2)) = 1 := sub_eq_zero.1 h3
    rw [show (τ : ℂ) * (1 - 1 / 2) = ((τ / 2 : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_exp] at h4
    have h5 : Real.exp (τ / 2) = 1 := by exact_mod_cast h4
    rw [Real.exp_eq_one_iff] at h5
    exact hτ (by linarith)
  · exact TrackE1.hhat_bump_ne h3

/-! ## 2. The translation picture -/

/-- `κ_P(u) = k(u) e^{−u/2}`, i.e. `y^{−½} h(y)` at `y = e^u`. -/
def kappa (P : Profile) (u : ℝ) : ℂ := P.k u * (Real.exp (-u / 2) : ℂ)

/-- **In `κ` the shift is a translation**: `κ_{S_τ P}(u) = κ_P(u + τ)`. -/
theorem kappa_shift (τ : ℝ) (P : Profile) (u : ℝ) : kappa (shift τ P) u = kappa P (u + τ) := by
  unfold kappa
  rw [shift_k, mul_comm (_ : ℂ) (P.k (u + τ)), mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add]
  congr 3
  ring

end RH.WaveSystem.TrackF1
