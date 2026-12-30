import Mathlib

/-!
# Wave system, Track B, module 1: the translation group on `L²(ℝ)`

Plan: `dag/plans/2026-12-30_wave_system.md`, layer L4 (the abstract Lax–Phillips theorem in a translation representation).
Tom, 2026-12-30: "Build the wave system", "Start the real one".

## Hits (tree and Mathlib, searched 2026-12-30 by the objects: translation on `Lp`, half-line support, `indicator` with `exp`,
Hardy space, Paley–Wiener, Blaschke, compressed semigroup, `starProjection`)

| file | name | statement |
|---|---|---|
| `Definitions/Def_RH_Triangle_Scattering.lean` | `RH.Paths.Scattering.LaxPhillips` | unitary group `U : ℝ → H ≃ₗᵢ[ℂ] H`, `U_zero`, `U_add`; `Dp`, `Dm`, `Dp_closed`, `outgoing` (`t ≥ 0`), `incoming` (`t ≤ 0`), `orth : Dp ≤ Dmᗮ` |
| same | `LaxPhillips.K`, `Z`, `IsEigen`, `ModularSpectrum` | `K = (Dp ⊔ Dm)ᗮ`; `Z t x = K.starProjection (U t x)`; `IsEigen μ`: `∃ x ∈ K, x ≠ 0 ∧ ∀ t ≥ 0, Z t x = exp(μt) • x`; `ModularSpectrum`: `IsEigen μ ↔ ∃ s, 0 < Re s < ½, IsPole φ s, μ = s − ½` |
| `Vendor/Nov01/Scattering.lean` (Theorems `Thm_RH_Paths_Scattering_LaxPhillips_*`) | `Z_add`, `norm_Z_le`, `eigen_re_nonpos`, `U_mem_Dm_orth`, `mem_Dp_of`, `rh_iff_LP_vertical`, `rh_iff_LP_decay` | the semigroup law on `K`; contraction; `IsEigen μ → Re μ ≤ 0`; given `ModularSpectrum`, RH ⟺ every eigenvalue has `Re = −¼` ⟺ every eigenmode decays like `e^{−t/4}` |
| `Vendor/Whole/Dec30/LatticeHP/LatticeGenerator.lean` | `RH.LatticeGenerator.Res`, `resEquiv`, `res_quarter`, `lp_eigenmode` | resonances = poles of `φ` in `0 < Re s < ½`; `≃` nontrivial zeros of `ζ` halved; `Re = ¼`; a model semigroup on `ℓ²(Res)` |
| `Vendor/Whole/Dec27/SyntheticRR/GenericHP.lean` | `RH.SyntheticRR.Generic.HI`, `gGen`, `gFlow` | `ℓ²(ι, ℂ)`, multiplication generator, its unitary group |
| `Ports/AlpogeRow0b/.../TwistedTraceFormula/RealMetaplecticRepresentation.lean` | `GlobalTheory.RealWeil.rho` | Weyl–Heisenberg translations-with-phase on `L²(ℝˡ)` as `≃ₗᵢ` (a projective representation, `rho_rho` carries a phase; not the plain translation group) |
| `Ports/GrhCompact/Lib/DiscreteSeries/Haar/RegularRepL2.lean` | `rightRegularL2` | right regular representation of `U(p,q)` on `L²` via `DomMulAct` |
| `Vendor/FLT/Definitions/Def_AutomorphicForm_L2AutomorphicCarrier.lean`, `Vendor/Whole/Dec24/GravityLaw/QuantumWalls/Form.lean` | `Lp.compMeasurePreservingₗᵢ` uses | `SL₂(ℝ)` acting on `L²(ℍ)` by composition |
| Mathlib `MeasureTheory/Function/LpSpace/Basic.lean` | `Lp.compMeasurePreservingₗᵢ`, `coeFn_compMeasurePreserving` | composition with a measure-preserving map, a linear isometry of `Lp` |
| Mathlib `Analysis/Fourier/LpSpace.lean` | `MeasureTheory.Lp.fourierTransformₗᵢ`, `norm_fourier_eq` | Plancherel: the Fourier transform on `L²` as `≃ₗᵢ` (agreement with the integral proved only on Schwartz functions) |
| Mathlib `Analysis/Complex/CanonicalDecomposition.lean` | `Complex.canonicalFactor` | finite Blaschke factors on a disc |
| tree and Mathlib | Hardy space, Paley–Wiener, inner function, boundary values (Fatou), Laplace transform on `L²(0,∞)` | **none**: `rg -i` over all folders finds `Hardy` only as Hardy's theorem on zeros (`Vendor/Nov05/Hardy.lean`) and `blaschke` only as disc inequalities (`RH.WeilParity.blaschke_norm_le`, `RH.Ruelle.Proof.blaschke_norm_eq_on_circle`) |

No translation group on `L²(ℝ)` and no Lax–Phillips system instance were found anywhere in the tree; the abstract structure
and its consequences (`Z_add`, `eigen_re_nonpos`, the RH equivalences) are used by name in the later modules.

## This module

`transl t : L²(ℝ) ≃ₗᵢ[ℂ] L²(ℝ)`, `(transl t f)(x) = f(x − t)`, built from Mathlib's `Lp.compMeasurePreservingₗᵢ` and
`measurePreserving_sub_right`; `transl_zero`, `transl_add` (a group), `coeFn_transl`, and the pull-back of almost-everywhere
statements along a translation (`ae_comp_sub`).

## What is not here

Strong continuity of `t ↦ transl t f` (Mathlib's `DomAddAct` continuity would give it; the Lax–Phillips structure of the tree
does not ask for it).
-/

set_option autoImplicit false

noncomputable section

namespace RH.WaveSystem.TrackB

open MeasureTheory

/-- `L²(ℝ, ℂ)`. -/
abbrev L2R : Type := Lp ℂ 2 (volume : Measure ℝ)

/-- Translation by `t`, as a linear isometry: `f ↦ f(· − t)`. -/
def translIso (t : ℝ) : L2R →ₗᵢ[ℂ] L2R :=
  Lp.compMeasurePreservingₗᵢ ℂ (fun x : ℝ => x - t) (measurePreserving_sub_right volume t)

theorem coeFn_translIso (t : ℝ) (f : L2R) : translIso t f =ᵐ[volume] fun x => f (x - t) :=
  Lp.coeFn_compMeasurePreserving f _

/-- An almost-everywhere statement pulls back along a translation. -/
theorem ae_comp_sub (t : ℝ) {p : ℝ → Prop} (h : ∀ᵐ x ∂(volume : Measure ℝ), p x) :
    ∀ᵐ x ∂(volume : Measure ℝ), p (x - t) :=
  (measurePreserving_sub_right volume t).quasiMeasurePreserving.ae h

/-- Almost-everywhere equality pulls back along a translation. -/
theorem ae_eq_comp_sub (t : ℝ) {f g : ℝ → ℂ} (h : f =ᵐ[volume] g) :
    (fun x => f (x - t)) =ᵐ[volume] fun x => g (x - t) := by
  filter_upwards [ae_comp_sub t h] with x hx
  exact hx

theorem translIso_add (t s : ℝ) (f : L2R) : translIso (t + s) f = translIso t (translIso s f) := by
  apply Lp.ext
  have h3 := ae_eq_comp_sub t (coeFn_translIso s f)
  filter_upwards [coeFn_translIso (t + s) f, coeFn_translIso t (translIso s f), h3] with x hx1 hx2 hx3
  rw [hx1, hx2, hx3]
  congr 1
  ring

theorem translIso_zero (f : L2R) : translIso 0 f = f := by
  apply Lp.ext
  filter_upwards [coeFn_translIso 0 f] with x hx
  rw [hx, sub_zero]

/-- **The translation group on `L²(ℝ)`**: `(transl t f)(x) = f(x − t)`, a unitary. -/
def transl (t : ℝ) : L2R ≃ₗᵢ[ℂ] L2R :=
  LinearIsometryEquiv.ofSurjective (translIso t) fun f =>
    ⟨translIso (-t) f, by rw [← translIso_add, add_neg_cancel, translIso_zero]⟩

theorem transl_apply (t : ℝ) (f : L2R) : transl t f = translIso t f := rfl

theorem coeFn_transl (t : ℝ) (f : L2R) : transl t f =ᵐ[volume] fun x => f (x - t) :=
  coeFn_translIso t f

theorem transl_zero (f : L2R) : transl 0 f = f := translIso_zero f

theorem transl_add (t s : ℝ) (f : L2R) : transl (t + s) f = transl t (transl s f) := translIso_add t s f

end RH.WaveSystem.TrackB
