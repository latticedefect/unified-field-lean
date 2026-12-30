import Vendor.Whole.Dec30.WaveSystem.TrackG2.Surface
import Vendor.Whole.Dec30.WaveSystem.TrackG1.Resonance

/-!
# Wave system, layer L5, Track H1, module 1: the compressed wave group is truncated translation

Plan: `dag/plans/2026-12-30_wave_system.md`, section "The ⇒ half", steps 1–2. Tom, 2026-12-30: "Commit, attack ⇒ half".

## Found-table (searched 2026-12-30)

Searched with `rg --no-ignore` over `Vendor Theorems Definitions Ports` by the objects: `LaxPhillips`, `starProjection`,
`U_mem_Dm_orth`, `mem_Dp_of`, `Z_add`, `outRep_wave`, `mem_Dp_orth_iff`, `DmL2`, `transl`, `indicator` with `Iio`/`Ioi` on `Lp`,
`resL`, `resFun`, `shift_resL`, `hardy_zeta`, `riemannZeta (1 / 2 + t * I) = 0`, `ae_ae_comm`, `ae_prod_iff_ae_ae`, `translation invariant`, `a.e. constant`, `du Bois`, `dbr`,
`not_memLp`, `functional equation`, `f (u - τ) =`, `truncated translation`, `outRep_Z`, `eigen_exp`.

| file | name | statement | how used |
|---|---|---|---|
| `Definitions/Def_RH_Triangle_Scattering.lean` | `LaxPhillips`, `K`, `Z`, `IsEigen` | `K = (Dp ⊔ Dm)ᗮ`; `Z t x = K.starProjection (U t x)`; `IsEigen μ := ∃ x ∈ K, x ≠ 0 ∧ ∀ t ≥ 0, Z t x = e^{μt} • x` | the objects of every statement here |
| `Vendor/Nov01/Scattering.lean` | **`U_mem_Dm_orth_vendored`**, **`mem_Dp_of_vendored`** | `x ∈ K → s ≥ 0 → U s x ∈ Dmᗮ`; `p ∈ Kᗮ → p ∈ Dmᗮ → p ∈ Dp` | here: `U(τ)x − Z(τ)x ∈ D₊` (`wave_sub_Z_mem_Dp`) |
| `TrackG2/Surface.lean` | **`surface`**, `surface_U`, `surface_Dp`, **`surface_mem_K_iff`** | the Lax–Phillips system of the surface; `x ∈ K ↔ outRep x ∈ DmL2 ∧ inRep x ∈ (DmL2 ⊓ (ℂ ∙ expL)ᗮ)ᗮ` | the system; `outRep` of `K` lies in `L²(−∞, 0]` |
| `TrackG2/System.lean` | `LP_Z_mem_K`, `mem_Dp`, `mem_Dp_orth_iff` | `Z t x ∈ K`; `x ∈ D₊ ↔ outRep x ∈ DmL2ᗮ`; `x ⊥ D₊ ↔ outRep x ∈ DmL2` | here |
| `TrackF2/TransRep.lean` | **`outRep_wave`**, `outRep_eq_scat`, `scat` | `outRep (wave τ x) = transl τ (outRep x)`; `outRep x = scat (inRep x)` | here; module 3 (`expVec_mem_K_iff`) |
| `TrackB/Translation.lean` | `transl`, **`coeFn_transl`**, **`ae_comp_sub`** | `(transl t f)(u) = f(u − t)` a.e.; a.e. statements pull back along `u ↦ u − t` | here; module 2 |
| `TrackB/HalfLine.lean` | `DmL2`, **`mem_DmL2`**, **`mem_DmL2_orth_iff`**, **`ae_ne_zero`** | `f ∈ DmL2 ↔ f = 0` a.e. on `(0, ∞)`; `f ∈ DmL2ᗮ ↔ f = 0` a.e. on `(−∞, 0)`; `u ≠ 0` a.e. | here; module 3 |
| `TrackG1/ExpRes.lean` | **`resL`**, `resFun`, `resA`, **`coeFn_resL`**, `resFun_of_neg`, `resFun_of_nonneg`, `resL_ne_zero`, `resL_mem_DmL2` | `resL s₀ = 1_{u<0} e^{(s̄₀ − ½)u}` for `Re s₀ > ½`, `resA s₀ = s̄₀ − ½` | module 3: the profile of an eigenvector |
| `TrackG1/Resonance.lean` | **`shift_resL`**, `res_orth_of`, `res_mem_K` | `transl τ (resL s₀) − e^{−resA s₀ τ} resL s₀ ∈ DmL2ᗮ` (`τ ≥ 0`); `⟪resL s₀, scat g⟫ = 0` when `φ(s₀) = 0` | module 3: the converse `Z_of_outRep_eq`; the form of `expVec_mem_K_iff` matches `res_orth_of` |
| `Resonances.lean` | **`Z_resVec`**, `surface_isEigen_of_pole` | `Z(τ) e_ρ = e^{conj(ρ/2 − ½)τ} e_ρ`, its projection steps with `surface.K.HasOrthogonalProjection` supplied locally | template for `wave_sub_Z_mem_Dp` and `Z_of_outRep_eq`; module 4 checks against it (`Z_resVec_of_general`, `expVec_eq_resVec`) |
| `Vendor/Nov05/Hardy.lean` | **`RH.Hardy.hardy_zeta_vendored`** | for every `T` there is `t > T` with `ζ(½ + it) = 0` | module 4: the hypothesis of `eigen_exp` is met (`exists_isEigen_hardy`) |
| `TrackB/Abstract.lean` | `ExpSystem`, `isEigen_imp`, `eq_of_exp_mul_eq` | for profiles complete in `K`, every eigenvalue is a rate | read: the line-model counterpart; not needed (the surface's `K` is not given by a complete family) |
| `Vendor/Nov02/BKBoundary.lean` | **`not_memLp_of_ge_one`**, `dbr`, `adj_eigen_form` | a function of norm `≥ 1` on a set of infinite measure is not in `L²`; zero weak derivative ⇒ a.e. constant | module 2: `Re μ < 0`. `dbr` was the planned route to "translation invariant ⇒ constant"; module 2 uses Fubini instead (no derivative of `τ ↦ ∫ g ψ(· + τ)` needed) |
| Mathlib | `Measure.ae_ae_comm`, `MeasurableSet.imp`, `measurableSet_eq_fun`, `Measure.exists_mem_of_measure_ne_zero_of_ae`, `Measure.measurePreserving_sub_left`, `Lp.stronglyMeasurable`, `Real.volume_Iio`, `Submodule.sub_starProjection_mem_orthogonal` | | modules 1–3 |

**Not found anywhere** (all folders, by every name and formula above): `Z` of the surface written in the outgoing
representation; the a.e. solution of `f(u − τ) = e^{μτ} f(u)` on a half-line; "translation invariant on a half-line ⇒ a.e.
constant" in any form other than BKBoundary's weak-derivative `dbr`.

## This module

* `K_le_Dm_orth`, **`outRep_mem_DmL2`**: on `K` the outgoing representation vanishes on `(0, ∞)`.
* **`wave_sub_Z_mem_Dp`**: for `x ∈ K`, `τ ≥ 0`, `U(τ)x − Z(τ)x ∈ D₊` (from the two vendored lemmas: it lies in `Kᗮ` and in `D₋ᗮ`).
* **`outRep_Z`**: for `x ∈ K`, `τ ≥ 0`, `outRep (Z(τ)x) = 1_{u<0} · (outRep x)(u − τ)` a.e. The compression is translation followed
  by truncation to `u < 0`: `U(τ)` translates, the part pushed into `u ≥ 0` is exactly the `D₊` component, and `P_K` removes it.

## What is not here

The eigenvector equation (modules 2, 3).
-/

set_option autoImplicit false

noncomputable section

namespace RH.WaveSystem.TrackH1

open MeasureTheory Set Filter Complex
open scoped InnerProductSpace ComplexConjugate

open RH.WaveSystem.TrackB (L2R transl DmL2 mem_DmL2 mem_DmL2_orth_iff)
open RH.WaveSystem.TrackF2 (En wave outRep)
open RH.WaveSystem.TrackG2 (surface)

/-- `K ≤ D₋ᗮ`. -/
theorem K_le_Dm_orth : surface.K ≤ surface.Dmᗮ := Submodule.orthogonal_le le_sup_right

/-- **On `K` the outgoing representation vanishes on `(0, ∞)`.** -/
theorem outRep_mem_DmL2 {x : En} (hx : x ∈ surface.K) : outRep x ∈ DmL2 :=
  (TrackG2.surface_mem_K_iff.1 hx).1

/-- **The defect of the compression is outgoing**: for `x ∈ K` and `τ ≥ 0`, `U(τ)x − Z(τ)x ∈ D₊`. -/
theorem wave_sub_Z_mem_Dp {x : En} (hx : x ∈ surface.K) {τ : ℝ} (hτ : 0 ≤ τ) :
    wave τ x - surface.Z τ x ∈ surface.Dp := by
  have hC : CompleteSpace surface.K := (Submodule.isClosed_orthogonal _).completeSpace_coe
  have hP : surface.K.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace surface.K
  have hpK : wave τ x - surface.Z τ x ∈ surface.Kᗮ := by
    show surface.U τ x - surface.K.starProjection (surface.U τ x) ∈ surface.Kᗮ
    exact Submodule.sub_starProjection_mem_orthogonal _
  have hpm : wave τ x - surface.Z τ x ∈ surface.Dmᗮ :=
    Submodule.sub_mem _ (surface.U_mem_Dm_orth_vendored hτ hx) (K_le_Dm_orth (TrackG2.LP_Z_mem_K _ τ x))
  exact surface.mem_Dp_of_vendored hpK hpm

/-- **`Z` is truncated translation**: for `x ∈ K` and `τ ≥ 0`, in the outgoing representation
`Z(τ)x = 1_{u<0} · (outRep x)(u − τ)`. -/
theorem outRep_Z {x : En} (hx : x ∈ surface.K) {τ : ℝ} (hτ : 0 ≤ τ) :
    (outRep (surface.Z τ x) : ℝ → ℂ) =ᵐ[volume]
      fun u => (Iio (0 : ℝ)).indicator (fun u => (outRep x : ℝ → ℂ) (u - τ)) u := by
  have hp : outRep (wave τ x - surface.Z τ x) ∈ DmL2ᗮ := wave_sub_Z_mem_Dp hx hτ
  have hz : outRep (surface.Z τ x) ∈ DmL2 := outRep_mem_DmL2 (TrackG2.LP_Z_mem_K _ τ x)
  rw [mem_DmL2_orth_iff] at hp
  rw [mem_DmL2] at hz
  have e : outRep (surface.Z τ x) = transl τ (outRep x) - outRep (wave τ x - surface.Z τ x) := by
    rw [map_sub, TrackF2.outRep_wave]
    abel
  filter_upwards [hp, hz, TrackB.ae_ne_zero,
    Lp.coeFn_sub (transl τ (outRep x)) (outRep (wave τ x - surface.Z τ x)),
    TrackB.coeFn_transl τ (outRep x)] with u hpu hzu hu0 hsub htr
  by_cases hneg : u < 0
  · rw [Set.indicator_of_mem (show u ∈ Iio (0 : ℝ) from hneg), e, hsub, Pi.sub_apply, htr, hpu hneg, sub_zero]
  · rw [Set.indicator_of_notMem (show u ∉ Iio (0 : ℝ) from hneg),
      hzu (lt_of_le_of_ne (not_lt.mp hneg) (Ne.symm hu0))]

end RH.WaveSystem.TrackH1
