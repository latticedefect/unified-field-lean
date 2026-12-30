import Vendor.Whole.Dec30.WaveSystem.TrackF2.Incoming

/-!
# Wave system, layer L5, Track G2, module 1: the incoming and outgoing spaces of the surface

Plan: `dag/plans/2026-12-30_wave_system.md`, section "L5: the Lax–Phillips system of the surface". Tom, 2026-12-30:
"Commit F2, then build D±, K and the Lax–Phillips system of the surface".

## Found-table (searched 2026-12-30)

Searched with `rg --no-ignore` over `Vendor Theorems Definitions Ports intake .lake/ym_gap` by the objects: `LaxPhillips`,
`LaxPhillips En`, `surfaceLP`, `comap outRep`, `comap inRep`, `DmL2ᗮ`, `expL`, `e^{u/2}`, `Ioi 0).indicator`, `D₊`, `D₋`,
`ae_eq_zero_of_integral_contDiff_smul_eq_zero`, `du Bois`, `distributional derivative`, `exists_primitive`, `ContDiffBump`,
`TrackG1`, `scat_orth`.

| file | name | statement | how used |
|---|---|---|---|
| `Definitions/Def_RH_Triangle_Scattering.lean` | **`RH.Paths.Scattering.LaxPhillips`**, `LaxPhillips.K`, `LaxPhillips.Z`, `LaxPhillips.IsEigen`, `LaxPhillips.ModularSpectrum` | unitary group `U : ℝ → H ≃ₗᵢ[ℂ] H`, `U_zero`, `U_add`; `Dp`, `Dm`, `Dp_closed`, `outgoing` (`t ≥ 0`), `incoming` (`t ≤ 0`), `orth : Dp ≤ Dmᗮ`; `K = (Dp ⊔ Dm)ᗮ`; `Z t x = K.starProjection (U t x)` | module 2: the structure filled with `wave`, `Dp`, `Dm` |
| `Vendor/Nov01/Scattering.lean` | **`Z_add_vendored`**, **`norm_Z_le_vendored`**, **`eigen_re_nonpos_vendored`**, `norm_eigenmode_vendored`, `mem_Dp_of_vendored`, **`rh_iff_LP_vertical_vendored`**, `rh_iff_LP_decay_vendored` | the semigroup law on `K`; contraction; `IsEigen μ → Re μ ≤ 0`; given `ModularSpectrum`, RH ⟺ eigenvalues on `Re μ = −¼` | module 2, by name, for the surface system |
| `Vendor/Whole/Dec30/WaveSystem/TrackB/Translation.lean` | `L2R`, **`transl`**, `coeFn_transl`, `transl_add`, `transl_zero`, `ae_comp_sub`, `ae_eq_comp_sub` | `(transl t f)(x) = f(x − t)`, a unitary group | here: invariance, the shift of `expL` |
| `Vendor/Whole/Dec30/WaveSystem/TrackB/HalfLine.lean` | **`DmL2`**, `mem_DmL2`, **`mem_DmL2_orth_iff`**, **`transl_mem_DmL2`** | `DmL2 = {f = 0 on (0, ∞)}`; `DmL2ᗮ = {f = 0 on (−∞, 0)}`; `t ≤ 0` keeps `DmL2` | here: the half-lines of `D±` |
| `Vendor/Whole/Dec30/WaveSystem/TrackB/Abstract.lean` | `ExpSystem.toLP`, `mem_K` | how to fill `LaxPhillips`; `K = Dpᗮ ⊓ Dmᗮ` | module 2 follows its pattern |
| `Vendor/Whole/Dec30/WaveSystem/TrackF2/Energy.lean` | **`En`**, **`wave`**, `wave_add`, `wave_zero`, `continuous_wave`, `gluE`, `reflL`, `reflL_ae` | the energy space `WithLp 2 (L2p × L2p)`; the free wave group; reflection on `L²(ℝ)` | the Hilbert space and the group of the system; module 5 (reflection) |
| `Vendor/Whole/Dec30/WaveSystem/TrackF2/TransRep.lean` | **`inRep`**, **`outRep`**, **`inRep_wave`**, **`outRep_wave`**, **`scat`**, **`outRep_eq_scat`** | `rep (wave τ x) = transl τ (rep x)`; `outRep x = scat (inRep x)` | here: `D±` as preimages and their invariance; module 2: orthogonality |
| `Vendor/Whole/Dec30/WaveSystem/TrackF2/Outgoing.lean` | `velP`, `hhat_velP`, `velP_k_eq_zero`, `tilt_velP`, `kapS`, `coe_kapS`, **`outData`**, **`outRep_outData`**, **`outRep_mem_Dp`**, `transl_support` | outgoing cusp data; `outRep (outData P) = −i κ_{P₁}`; supported in `u ≥ 0` for profiles in `u ≥ 0` | here (`transl_support`), modules 3, 4 |
| `Vendor/Whole/Dec30/WaveSystem/TrackF2/Incoming.lean` | `kapR`, `kapRS`, `coe_kapRS`, **`inData`**, **`inRep_inData`**, **`inRep_mem_Dm`** | incoming cusp data; `inRep (inData P) = i κ_{P₁}(−·)` | modules 3, 5 |
| `Vendor/Whole/Dec30/WaveSystem/TrackD2/Transform.lean` | `tilt`, **`hhat_deriv`** | `tilt Q σ u = k_Q(u) e^{−σu}`; `∫ f′ e^{−su} = s ∫ f e^{−su}` | modules 3, 5 |
| `Vendor/Whole/Dec30/WaveSystem/Profile.lean` | `Profile`, `hhat` | `ĥ_P(s) = ∫ k(u) e^{−su} du` | modules 3–5: the constraint `ĥ_P(1) = 0` |
| `Vendor/Whole/Dec30/WaveSystem/TrackD1/Orthogonal.lean` | **`ofRealProfile`** | a real test function `g` as the profile `k = g` | module 3: `ofKap θ` is it tilted by `e^{u/2}` |
| `Vendor/Whole/Dec30/WaveSystem/TrackE1/ProfileSpace.lean` | `Module ℂ Profile`, `hhat_add`, `hhat_smul` | profiles form a vector space | read; modules 4, 5 take combinations of the real test functions instead |
| `Vendor/Whole/Dec30/WaveSystem/TrackG1/ExpL.lean`, `Decay.lean` (parallel, in progress) | `TrackG1.expFun`, `TrackG1.expL`, `halfT` | the same constraint vector with the same body; `(halfT P).k u = P.k u e^{u/2}` | `TrackG1.expL` and `expL` here agree by unfolding; `halfT` is the tilt of `ofKap` |
| `Vendor/Nov02/BKBoundary.lean` | **`RH.BerryKeating.Boundary.dbr`** (du Bois-Reymond), `fund_lemma`, `exists_primitive`, `integral_restrict_eq` | on an open interval, zero weak derivative ⇒ a.e. constant | modules 4, 5: density of the cusp data |
| `Vendor/Nov02/LPMargin.lean` (docstring) | — | `D±` = data supported high / low in the cusp; `K` = model space of `Θ(w) = φ(½ + w)(w − ½)/(w + ½)`, the factor removing the pole of `φ` at `s = 1` | the picture: the one constraint of `D₋` is that factor |
| `dag/plans/2026-12-30_wave_system.md` (L5) | Track G1's **`scat_orth`** | `f ∈ DmL2ᗮ → g ∈ DmL2 → ⟪expL, g⟫ = 0 → ⟪f, scat g⟫ = 0` | module 2: the hypothesis `ScatOrth`; module 6: discharged by `TrackG1.scat_orth` (`TrackG1/Orth.lean`) |
| Mathlib | `Submodule.comap`, `Submodule.isClosed_orthogonal`, `Submodule.le_orthogonal_orthogonal`, `integrableOn_exp_Iic`, `ContDiffBump`, `memLp_const_iff` | | here and modules 4, 5 |

**Not found anywhere** (all folders, by every name and formula above): `D±` as subspaces of the automorphic energy space, a
`LaxPhillips` instance on `En`, the constraint vector `e^{u/2} 1_{u<0}`, the `[0, ∞)` counterpart of `transl_mem_DmL2`, closedness
of `DmL2`.

## This module

* **`transl_mem_DmL2_orth`**: `transl t` keeps `DmL2ᗮ` (support in `[0, ∞)`) for `t ≥ 0`.
* **`DmL2_eq_orth_orth`**: `DmL2 = DmL2ᗮᗮ`, so `DmL2` is closed (`isClosed_DmL2`).
* `expFun u = e^{u/2} 1_{u<0}`, **`expL`** its class in `L²(ℝ)`; **`inner_expL`**: `⟪expL, g⟫ = ∫_{u<0} e^{u/2} g(u) du`.
* **`shift_expL`**: for `τ ≤ 0`, `transl (−τ) expL − e^{τ/2} expL ∈ DmL2ᗮ`; hence **`inner_expL_transl`**: for `g ∈ DmL2`,
  `⟪expL, transl τ g⟫ = e^{τ/2} ⟪expL, g⟫`: the constraint is kept by incoming translation.
* **`Dp = outRep⁻¹(DmL2ᗮ)`** (outgoing representation supported in `[0, ∞)`), **`Dm = inRep⁻¹(DmL2 ⊓ (ℂ expL)ᗮ)`** (incoming
  representation supported in `(−∞, 0]` and orthogonal to `expL`); `mem_Dp`, `mem_Dm`; **`Dp_closed`**, **`Dm_closed`**.
* **`wave_mem_Dp`** (`τ ≥ 0`), **`wave_mem_Dm`** (`τ ≤ 0`).

## What is not here

The orthogonality `Dp ⊥ Dm` and the Lax–Phillips structure (module 2); the cusp data in `D±` (module 3) and their density
(modules 4, 5); the system with Track G1's `scat_orth` (module 6). Modules: 1 `Spaces`, 2 `System`, 3 `CuspData`, 4 `Dense`,
5 `DenseIn`, 6 `Surface`, and `Axioms`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.WaveSystem.TrackG2

open MeasureTheory Set Filter Complex
open scoped InnerProductSpace ComplexConjugate Topology

open RH.WaveSystem.TrackB (L2R transl coeFn_transl DmL2 mem_DmL2 mem_DmL2_orth_iff)
open RH.WaveSystem.TrackF2 (En wave inRep outRep scat)

/-! ## 1. The two half-lines of `L²(ℝ)` -/

/-- **`[0, ∞)` is outgoing**: `transl t` keeps `DmL2ᗮ` for `t ≥ 0`. -/
theorem transl_mem_DmL2_orth {t : ℝ} (ht : 0 ≤ t) {f : L2R} (hf : f ∈ DmL2ᗮ) : transl t f ∈ DmL2ᗮ := by
  rw [mem_DmL2_orth_iff] at hf ⊢
  filter_upwards [TrackF2.transl_support hf t] with u hu hu0
  exact hu (by linarith)

/-- **`DmL2 = DmL2ᗮᗮ`**: a function orthogonal to every function supported in `[0, ∞)` vanishes on `(0, ∞)`. -/
theorem DmL2_eq_orth_orth : DmL2 = DmL2ᗮᗮ := by
  refine le_antisymm (Submodule.le_orthogonal_orthogonal _) fun f hf => ?_
  have hg : MemLp ((Ioi (0 : ℝ)).indicator (f : ℝ → ℂ)) 2 volume := (Lp.memLp f).indicator measurableSet_Ioi
  have hgD : hg.toLp _ ∈ DmL2ᗮ := by
    rw [mem_DmL2_orth_iff]
    filter_upwards [hg.coeFn_toLp] with x hx hneg
    rw [hx, Set.indicator_of_notMem (show x ∉ Ioi (0 : ℝ) from not_lt.mpr hneg.le)]
  have h0 := Submodule.inner_right_of_mem_orthogonal hgD hf
  rw [L2.inner_def] at h0
  have h1 : (fun x => ⟪(hg.toLp _ : ℝ → ℂ) x, (f : ℝ → ℂ) x⟫_ℂ) =ᵐ[volume]
      fun x => (((Ioi (0 : ℝ)).indicator (fun x => ‖(f : ℝ → ℂ) x‖ ^ 2) x : ℝ) : ℂ) := by
    filter_upwards [hg.coeFn_toLp] with x hx
    rw [hx]
    by_cases hpos : 0 < x
    · rw [Set.indicator_of_mem (show x ∈ Ioi (0 : ℝ) from hpos),
        Set.indicator_of_mem (show x ∈ Ioi (0 : ℝ) from hpos), inner_self_eq_norm_sq_to_K]
      push_cast
      rfl
    · rw [Set.indicator_of_notMem (show x ∉ Ioi (0 : ℝ) from hpos),
        Set.indicator_of_notMem (show x ∉ Ioi (0 : ℝ) from hpos)]
      simp
  rw [integral_congr_ae h1, integral_complex_ofReal] at h0
  have h2 : ∫ x, (Ioi (0 : ℝ)).indicator (fun x => ‖(f : ℝ → ℂ) x‖ ^ 2) x = 0 := by exact_mod_cast h0
  have hint : Integrable ((Ioi (0 : ℝ)).indicator (fun x => ‖(f : ℝ → ℂ) x‖ ^ 2)) volume :=
    ((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable f)).1 (Lp.memLp f)).indicator measurableSet_Ioi
  have h3 := (integral_eq_zero_iff_of_nonneg
    (fun x => Set.indicator_nonneg (fun x _ => sq_nonneg _) x) hint).1 h2
  rw [mem_DmL2]
  filter_upwards [h3] with x hx hpos
  rw [Pi.zero_apply, Set.indicator_of_mem (show x ∈ Ioi (0 : ℝ) from hpos)] at hx
  exact norm_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp hx)

/-- **`DmL2` is closed.** -/
theorem isClosed_DmL2 : IsClosed (DmL2 : Set L2R) := by
  rw [DmL2_eq_orth_orth]
  exact Submodule.isClosed_orthogonal _

/-! ## 2. The constraint vector `e^{u/2} 1_{u<0}` -/

/-- `u ↦ e^{u/2} 1_{u<0}`. -/
def expFun (u : ℝ) : ℂ := (Iio (0 : ℝ)).indicator (fun u => ((Real.exp (u / 2) : ℝ) : ℂ)) u

theorem expFun_of_neg {u : ℝ} (hu : u < 0) : expFun u = ((Real.exp (u / 2) : ℝ) : ℂ) :=
  Set.indicator_of_mem (show u ∈ Iio (0 : ℝ) from hu) _

theorem expFun_of_nonneg {u : ℝ} (hu : 0 ≤ u) : expFun u = 0 :=
  Set.indicator_of_notMem (show u ∉ Iio (0 : ℝ) from not_lt.mpr hu) _

theorem memLp_expFun : MemLp expFun 2 volume := by
  have hmeas : AEStronglyMeasurable expFun volume :=
    (Measurable.indicator (by fun_prop) measurableSet_Iio).aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq_norm hmeas]
  have e : (fun x => ‖expFun x‖ ^ 2) = (Iio (0 : ℝ)).indicator fun x => Real.exp x := by
    funext x
    by_cases hx : x < 0
    · rw [expFun_of_neg hx, Set.indicator_of_mem (show x ∈ Iio (0 : ℝ) from hx), Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), sq, ← Real.exp_add]
      congr 1
      ring
    · rw [expFun_of_nonneg (not_lt.mp hx), Set.indicator_of_notMem (show x ∉ Iio (0 : ℝ) from hx)]
      simp
  rw [e, integrable_indicator_iff measurableSet_Iio]
  exact (integrableOn_exp_Iic 0).mono_set Iio_subset_Iic_self

/-- **The constraint vector** `expL = e^{u/2} 1_{u<0}` in `L²(ℝ)`: pairing with it is the residue of `φ` at `s = 1`. -/
def expL : L2R := memLp_expFun.toLp _

theorem coeFn_expL : (expL : ℝ → ℂ) =ᵐ[volume] expFun := memLp_expFun.coeFn_toLp

/-- **`⟪expL, g⟫ = ∫_{u<0} e^{u/2} g(u) du`.** -/
theorem inner_expL (g : L2R) : ⟪expL, g⟫_ℂ = ∫ u in Iio (0 : ℝ), ((Real.exp (u / 2) : ℝ) : ℂ) * (g : ℝ → ℂ) u := by
  rw [L2.inner_def, ← integral_indicator measurableSet_Iio]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_expL] with u hu
  rw [hu]
  by_cases h : u < 0
  · rw [expFun_of_neg h, Set.indicator_of_mem (show u ∈ Iio (0 : ℝ) from h), RCLike.inner_apply,
      Complex.conj_ofReal]
    exact mul_comm _ _
  · rw [expFun_of_nonneg (not_lt.mp h), Set.indicator_of_notMem (show u ∉ Iio (0 : ℝ) from h), inner_zero_left]

/-- **The shift relation**: for `τ ≤ 0`, `transl (−τ) expL − e^{τ/2} expL ∈ DmL2ᗮ` (on `u < 0` both are
`e^{(u + τ)/2}`). -/
theorem shift_expL {τ : ℝ} (hτ : τ ≤ 0) :
    transl (-τ) expL - ((Real.exp (τ / 2) : ℝ) : ℂ) • expL ∈ DmL2ᗮ := by
  rw [mem_DmL2_orth_iff]
  filter_upwards [Lp.coeFn_sub (transl (-τ) expL) (((Real.exp (τ / 2) : ℝ) : ℂ) • expL),
    coeFn_transl (-τ) expL, TrackB.ae_eq_comp_sub (-τ) coeFn_expL,
    Lp.coeFn_smul (((Real.exp (τ / 2) : ℝ) : ℂ)) expL, coeFn_expL] with u hs h1 h2 hsm he hu
  rw [hs, Pi.sub_apply, h1, h2, hsm, Pi.smul_apply, he, sub_neg_eq_add, expFun_of_neg (by linarith),
    expFun_of_neg hu, smul_eq_mul, ← Complex.ofReal_mul, ← Real.exp_add, sub_eq_zero]
  congr 2
  ring

/-- **The constraint is kept by incoming translation**: for `g ∈ DmL2` and `τ ≤ 0`,
`⟪expL, transl τ g⟫ = e^{τ/2} ⟪expL, g⟫`. -/
theorem inner_expL_transl {τ : ℝ} (hτ : τ ≤ 0) {g : L2R} (hg : g ∈ DmL2) :
    ⟪expL, transl τ g⟫_ℂ = ((Real.exp (τ / 2) : ℝ) : ℂ) * ⟪expL, g⟫_ℂ := by
  have e1 : ⟪expL, transl τ g⟫_ℂ = ⟪transl (-τ) expL, g⟫_ℂ := by
    rw [← LinearIsometryEquiv.inner_map_map (transl (-τ)) expL (transl τ g), ← TrackB.transl_add, neg_add_cancel,
      TrackB.transl_zero]
  have h0 := Submodule.inner_left_of_mem_orthogonal hg (shift_expL hτ)
  rw [inner_sub_left, inner_smul_left, Complex.conj_ofReal, sub_eq_zero] at h0
  rw [e1, h0]

/-! ## 3. `D₊` and `D₋` -/

/-- **The outgoing space**: energy data whose outgoing translation representation is supported in `[0, ∞)`. -/
def Dp : Submodule ℂ En := (DmL2ᗮ).comap outRep.toLinearEquiv.toLinearMap

/-- **The incoming space**: energy data whose incoming translation representation is supported in `(−∞, 0]` and is
orthogonal to `expL`. -/
def Dm : Submodule ℂ En := (DmL2 ⊓ (ℂ ∙ expL)ᗮ).comap inRep.toLinearEquiv.toLinearMap

theorem mem_Dp {x : En} : x ∈ Dp ↔ outRep x ∈ DmL2ᗮ := Iff.rfl

theorem mem_Dm {x : En} : x ∈ Dm ↔ inRep x ∈ DmL2 ∧ ⟪expL, inRep x⟫_ℂ = 0 := by
  rw [Dm, Submodule.mem_comap, Submodule.mem_inf, Submodule.mem_orthogonal_singleton_iff_inner_right]
  rfl

theorem mem_Dp_iff_support {x : En} : x ∈ Dp ↔ ∀ᵐ u ∂(volume : Measure ℝ), u < 0 → (outRep x : ℝ → ℂ) u = 0 :=
  mem_DmL2_orth_iff

/-- **`D₊` is closed.** -/
theorem Dp_closed : IsClosed (Dp : Set En) :=
  (Submodule.isClosed_orthogonal DmL2).preimage outRep.continuous

/-- **`D₋` is closed.** -/
theorem Dm_closed : IsClosed (Dm : Set En) :=
  (isClosed_DmL2.inter (Submodule.isClosed_orthogonal _)).preimage inRep.continuous

/-- **`D₊` is outgoing**: `wave τ` keeps it for `τ ≥ 0`. -/
theorem wave_mem_Dp {τ : ℝ} (hτ : 0 ≤ τ) {x : En} (hx : x ∈ Dp) : wave τ x ∈ Dp := by
  rw [mem_Dp, TrackF2.outRep_wave]
  exact transl_mem_DmL2_orth hτ hx

/-- **`D₋` is incoming**: `wave τ` keeps it for `τ ≤ 0`, the constraint included. -/
theorem wave_mem_Dm {τ : ℝ} (hτ : τ ≤ 0) {x : En} (hx : x ∈ Dm) : wave τ x ∈ Dm := by
  rw [mem_Dm] at hx ⊢
  rw [TrackF2.inRep_wave]
  exact ⟨TrackB.transl_mem_DmL2 hτ hx.1, by rw [inner_expL_transl hτ hx.1, hx.2, mul_zero]⟩

end RH.WaveSystem.TrackG2
