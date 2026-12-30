import Vendor.Whole.Dec30.WaveSystem.Plancherel

/-!
# Layer 2c, Track E1, module 1: profiles form a vector space, and `P ↦ Ψ_P` is linear

Track E1 of layer 2c (`dag/plans/2026-12-30_wave_system.md`, "2c: the Eisenstein transform"): extend the Eisenstein transform
from the pseudo-Eisenstein series to an isometry of the whole even continuous subspace, and identify its range.

## Found table (tree hits, read before any Lean; Track E1 as a whole)

| file | name | statement | how used |
|---|---|---|---|
| `WaveSystem/Profile.lean` | `Profile`, `Profile.h`, `hhat`, `eisT` | `k` smooth with compact support; `ĥ(s) = ∫ k(u)e^{−su}du`; `eisT P t = ĥ(½+it) + φ(½−it)ĥ(½−it)` | the vector space and the linearity here (module 1) |
| `TrackD1/Pseis.lean` | `pseis`, `summable_pseis`, `pseisH`, `pseisH_ae` | `Ψ_P = Σ_W 1_{strip}(gz) h(Im gz)`, absolutely summable; its class in `L²(tile)` | linearity of `Ψ` (module 1) |
| `TrackD1/Inner.lean` | `integrable_hhat_integrand`, `oneH`, `oneH_ae`, **`inner_one_pseis`** | `⟪1, Ψ_P⟫ = ½ ĥ(1)` | linearity of `ĥ`; the projection off the constants (modules 2, 4) |
| `TrackD1/Orthogonal.lean` | `ofRealProfile`, `orthogonal_iff_forall` | a real test function as a profile | the bump with `ĥ(1) > 0` (module 2) |
| `WaveSystem/Plancherel.lean` | **`norm_sq_pseis`**, **`decomp_pseis`**, `cusp`, `plancherel_pseis` | `‖Ψ‖² = (3/2π)‖ĥ(1)‖² + (1/8π)∫‖eisT‖²`; `closure(span Ψ) ⊔ cusp = ⊤` | the isometry (modules 2, 4); the decomposition (module 3) |
| `TrackD2/LineForm.lean` | `integrable_P1`, `P1` | `t ↦ ĥ_h(½+it) conj ĥ_g(½+it)` is integrable | `ĥ(½+i·) ∈ L²` (modules 2, 4) |
| `TrackD2/Parseval.lean` | **`parseval_half`**, **`fourier_tilt`** | `∫ conj k_g k_h e^{−u} = (1/2π)∫ ĥ_h conj ĥ_g` on `½`; `𝓕(k e^{−σ·})(ξ) = ĥ(σ + 2πξ i)` | the constants in the closure (module 2); density of `ĥ(½+i·)` (module 5) |
| `TrackD2/Transform.lean` | `tilt`, `tilt_smooth`, `tilt_compact` | `k(u)e^{−σu}` is smooth with compact support | Schwartz maps (module 5) |
| `TrackD2/PhiStrip.lean` | `phiT`, `phiT_of_ne`, `phiT_differentiableAt`, `norm_phiT_line` | `φ` with `φ(½) := −1`, holomorphic on `Re s ≥ ½` off `1`, modulus one on the line | measurability and modulus of the reflection (modules 4, 6) |
| `Vendor/Nov01/Scattering.lean` | `phi_conj_vendored`, `norm_phi_critical_vendored` | `φ(s̄) = conj φ(s)`, `|φ(½+it)| = 1` | `φ(½+it)φ(½−it) = 1`: the functional equation, `J² = 1` (module 6) |
| `Vendor/Whole/Dec21/BilliardBound/Operator.lean` | `H`, `inner_eq` | `H = L²(tile)`, `⟪f, g⟫ = ∫_tile G conj F` | throughout |
| `Vendor/Whole/Dec24/GravityLaw/WeylLaw/Area.lean` | `area_tile_real` | `vol(tile) = π/6` | `‖1‖² = π/6` (module 2) |
| `TrackB/Translation.lean`, `TrackB/HalfLine.lean` | `L2R`, `mem_DmL2_orth_iff` | `L²(ℝ)`; a.e. support arguments in `L²(ℝ)` | read; the pattern of module 6 |
| `Ports/AlpogeRow0b/GroundTheory/AutomorphicForms/TraceClass.lean`, `.lake/ym_gap/YM/Heat/Imaginary.lean`, `.lake/ym_gap/YM/Hilbert/Kolmogorov.lean` | `LinearMap.extendOfNorm` uses | an isometry extended from a dense range, `DenseRange.induction_on` for the norm | the pattern of module 4 |
| Mathlib | `LinearMap.extendOfNorm`, `extendOfNorm_eq`, `Lp.fourierTransformₗᵢ`, `SchwartzMap.toLp_fourier_eq`, `Lp.inner_fourier_eq`, `ae_eq_zero_of_integral_contDiff_smul_eq_zero`, `Submodule.topologicalClosure_eq_top_iff`, `Submodule.sup_orthogonal_inf_of_hasOrthogonalProjection`, `IsUniformInducing.isComplete_range`, `ContDiffBump.integral_pos` | | modules 2–7 |

Searched (`rg --no-ignore` over `Vendor`, `Theorems`, `Definitions`, `Ports`, `intake`, `.lake/ym_gap`, `.lake/alpo`, and the notes
in `docs`, `dag`): `eisTransform`, `Roelcke`, `Eisenstein transform`, `pseudo-Eisenstein`, `eisTL2`, `instance.*Profile`,
`Profile.add`, `hhat_add`, `pseis_add`, `eisT_add`, `norm_oneH`, `oneH_mem`, `LinearIsometry`, `extendOfNorm`,
`fourierTransformₗᵢ`, `toLp_fourier`, `topologicalClosure_eq_top_iff`, `ContDiffBump`. No linear structure on profiles, no
extension of the transform past the span, no use of the `L²` Fourier transform on the critical line. The new work is the join.

## Here (module 1)

* The vector space `Profile` (`k_add`, `k_smul`, …, all by `rfl`), pulled back along the injective `Profile.k`.
* **`hhat_add`**, **`hhat_smul`**, **`eisT_add`**, **`eisT_smul`**, `h_add`, `h_smul`, **`pseis_add`**, **`pseis_smul'`**,
  **`pseisH_add`**, **`pseisH_smul`**.
* **`pseisL : Profile →ₗ[ℂ] H`** and **`span_range_pseisH`**: `span ℂ (range pseisH) = range pseisL`.

## What is not here

The constants in the closure (module 2), the decomposition (module 3), the transform (module 4), the density on the line
(module 5), the range (module 6), the half line (module 7).
-/

set_option autoImplicit false

noncomputable section

namespace RH.WaveSystem.TrackE1

open Complex MeasureTheory Set
open UpperHalfPlane hiding I
open RH.BilliardBound (W tile H halfStrip)
open RH.WaveSystem (Profile hhat eisT)
open RH.WaveSystem.TrackD1 (pseis pseisH pseisH_ae summable_pseis)
open scoped ComplexConjugate

/-! ## 1. The vector space of profiles -/

namespace Profile

theorem k_injective : Function.Injective RH.WaveSystem.Profile.k := by
  rintro ⟨k₁, s₁, c₁⟩ ⟨k₂, s₂, c₂⟩ h
  cases h
  rfl

instance : Zero Profile := ⟨⟨0, contDiff_const, HasCompactSupport.zero⟩⟩

instance : Add Profile := ⟨fun P Q => ⟨P.k + Q.k, P.smooth.add Q.smooth, P.compact.add Q.compact⟩⟩

instance : Neg Profile := ⟨fun P => ⟨-P.k, P.smooth.neg, P.compact.neg⟩⟩

instance : Sub Profile := ⟨fun P Q => ⟨P.k - Q.k, P.smooth.sub Q.smooth, P.compact.sub Q.compact⟩⟩

instance : SMul ℂ Profile :=
  ⟨fun c P => ⟨fun u => c * P.k u, contDiff_const.mul P.smooth, P.compact.mul_left⟩⟩

instance : SMul ℕ Profile := ⟨fun n P => ((n : ℂ)) • P⟩

instance : SMul ℤ Profile := ⟨fun n P => ((n : ℂ)) • P⟩

@[simp] theorem k_zero : (0 : Profile).k = 0 := rfl
@[simp] theorem k_add (P Q : Profile) : (P + Q).k = P.k + Q.k := rfl
@[simp] theorem k_neg (P : Profile) : (-P).k = -P.k := rfl
@[simp] theorem k_sub (P Q : Profile) : (P - Q).k = P.k - Q.k := rfl
@[simp] theorem k_smul (c : ℂ) (P : Profile) : (c • P).k = c • P.k := rfl

theorem k_nsmul (n : ℕ) (P : Profile) : (n • P).k = n • P.k := by
  change (fun u => (n : ℂ) * P.k u) = n • P.k
  funext u
  simp [nsmul_eq_mul]

theorem k_zsmul (n : ℤ) (P : Profile) : (n • P).k = n • P.k := by
  change (fun u => (n : ℂ) * P.k u) = n • P.k
  funext u
  simp [zsmul_eq_mul]

instance : AddCommGroup Profile :=
  Function.Injective.addCommGroup RH.WaveSystem.Profile.k k_injective rfl (fun _ _ => rfl) (fun _ => rfl)
    (fun _ _ => rfl) (fun P n => k_nsmul n P) (fun P n => k_zsmul n P)

/-- `Profile.k` as an additive map. -/
def kHom : Profile →+ (ℝ → ℂ) where
  toFun := RH.WaveSystem.Profile.k
  map_zero' := rfl
  map_add' _ _ := rfl

instance : Module ℂ Profile := Function.Injective.module ℂ kHom k_injective fun _ _ => rfl

@[simp] theorem h_add (P Q : Profile) (y : ℝ) : (P + Q).h y = P.h y + Q.h y := rfl
@[simp] theorem h_smul (c : ℂ) (P : Profile) (y : ℝ) : (c • P).h y = c * P.h y := rfl

end Profile

/-! ## 2. Linearity of the transform and of the Eisenstein transform -/

theorem hhat_add (P Q : Profile) (s : ℂ) : hhat (P + Q) s = hhat P s + hhat Q s := by
  unfold hhat
  simp only [Profile.k_add, Pi.add_apply, add_mul]
  exact integral_add (TrackD1.integrable_hhat_integrand P s) (TrackD1.integrable_hhat_integrand Q s)

theorem hhat_smul (c : ℂ) (P : Profile) (s : ℂ) : hhat (c • P) s = c * hhat P s := by
  unfold hhat
  simp only [Profile.k_smul, Pi.smul_apply, smul_eq_mul, mul_assoc]
  exact integral_const_mul c _

theorem eisT_add (P Q : Profile) (t : ℝ) : eisT (P + Q) t = eisT P t + eisT Q t := by
  unfold eisT
  rw [hhat_add, hhat_add]
  ring

theorem eisT_smul (c : ℂ) (P : Profile) (t : ℝ) : eisT (c • P) t = c * eisT P t := by
  unfold eisT
  rw [hhat_smul, hhat_smul]
  ring

/-! ## 3. Linearity of the pseudo-Eisenstein series -/

theorem pseis_add (P Q : Profile) (z : ℍ) : pseis (P + Q) z = pseis P z + pseis Q z := by
  unfold pseis
  rw [← (summable_pseis P z).tsum_add (summable_pseis Q z)]
  refine tsum_congr fun g => ?_
  by_cases hg : g • z ∈ halfStrip
  · simp only [indicator_of_mem hg, Profile.h_add]
  · simp only [indicator_of_notMem hg, add_zero]

theorem pseis_smul' (c : ℂ) (P : Profile) (z : ℍ) : pseis (c • P) z = c * pseis P z := by
  unfold pseis
  rw [← tsum_mul_left]
  refine tsum_congr fun g => ?_
  by_cases hg : g • z ∈ halfStrip
  · simp only [indicator_of_mem hg, Profile.h_smul]
  · simp only [indicator_of_notMem hg, mul_zero]

theorem pseisH_add (P Q : Profile) : pseisH (P + Q) = pseisH P + pseisH Q := by
  refine Lp.ext ?_
  filter_upwards [pseisH_ae (P + Q), pseisH_ae P, pseisH_ae Q, Lp.coeFn_add (pseisH P) (pseisH Q)] with z h1 h2 h3 h4
  rw [h1, h4, Pi.add_apply, h2, h3, pseis_add]

theorem pseisH_smul (c : ℂ) (P : Profile) : pseisH (c • P) = c • pseisH P := by
  refine Lp.ext ?_
  filter_upwards [pseisH_ae (c • P), pseisH_ae P, Lp.coeFn_smul c (pseisH P)] with z h1 h2 h3
  rw [h1, h3, Pi.smul_apply, h2, pseis_smul', smul_eq_mul]

/-- **`P ↦ Ψ_P` as a linear map** from profiles to `L²(tile)`. -/
def pseisL : Profile →ₗ[ℂ] H where
  toFun := pseisH
  map_add' := pseisH_add
  map_smul' := pseisH_smul

@[simp] theorem pseisL_apply (P : Profile) : pseisL P = pseisH P := rfl

/-- **The span of the pseudo-Eisenstein series is their range**: `span ℂ (range pseisH) = range pseisL`. -/
theorem span_range_pseisH : Submodule.span ℂ (Set.range pseisH) = LinearMap.range pseisL := by
  have e : Set.range pseisH = (LinearMap.range pseisL : Set H) := by rw [LinearMap.coe_range]; rfl
  rw [e, Submodule.span_eq]

end RH.WaveSystem.TrackE1
