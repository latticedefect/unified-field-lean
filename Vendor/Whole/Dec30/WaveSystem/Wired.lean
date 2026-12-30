import Vendor.Whole.Dec30.WaveSystem.ModularSpectrum
import Vendor.Whole.Dec30.WaveSystem.TrackC2.Realisation
import Vendor.Whole.Dec30.LatticeHP.LatticeGenerator
import Vendor.Whole.Nov07.KerrComplexTime
import Vendor.Nov07.EisensteinRung
import Vendor.Whole.Dec30.WaveSystem.TrackH2.Gram

/-!
# The wave system wired to the tree's waiting statements

Tom, 2026-12-30: "a lot of this is conencting existing not full rebuiilds", "so why are you just wriing it up to what we have
that's better you know".

The surface's Lax–Phillips system (`RH.WaveSystem.surface_modularSpectrum`) and the Maass–Selberg relation at every height
`T ≥ 1` (`RH.WaveSystem.TrackC2.maassSelbergRealisation`) were inputs that earlier modules carried as named hypotheses or
left as "not here". This module feeds them into those statements by name. Every theorem below is a join of two proved theorems.

**Hits used by name.**
* `WaveSystem/ModularSpectrum.lean`: `surface_isEigen_iff_zeta` (the surface's eigenvalues are `ρ/2 − ½`),
  `surface_spectrum_vertical` (`Re μ = −¼`).
* `LatticeHP/LatticeGenerator.lean`: `Res` (the poles of `φ` in `0 < Re s < ½`), `resEquiv` (`Res ≃` the nontrivial zeros, `s ↦ 2s`),
  `lpSemigroup` (`e^{−t/4} e^{itA'}` on `ℓ²` over `Res`), `lp_eigenmode` (each `s` is an eigenmode with eigenvalue `e^{(s − ½)t}`). Its
  header says: "What is not here. Lax and Phillips's own system … The tree keeps that identification as the named property
  `ModularSpectrum`."
* `Vendor/Whole/Nov07/KerrComplexTime.lean`: `rm` (the inner horizon `r₋ = M − √(M² − a²)`), `lp_rate_inner_depth`
  (`(r₋ − M)/2 = −¼` at `M = 1`, `a = √3/2`, "the eigenvalue line of `rh_iff_LP_vertical`"), `rh_iff_resonances_inner_horizon`.
* `Vendor/Nov07/EisensteinRung.lean`: `msKernel_self_re_nonneg_vendored`, which needs `MaassSelbergRealisation T`.
* `WaveSystem/TrackC2/Realisation.lean`: `maassSelbergRealisation` (`∀ T ≥ 1`). C2 already fed `ms_line_nonneg`; the diagonal
  statement is fed here.
* `RH.Physics.rh` (`Vendor/Whole/Dec29/RHPhysics`).

## Here

* **`surface_isEigen_iff_res`**: `surface.IsEigen μ ↔ ∃ r : Res, μ = r − ½`. The lattice generator's resonances are exactly the
  eigenvalues of the surface's own compressed wave group, shifted by `½`.
* **`surface_eigen_lattice_mode`**, `lattice_mode_surface`: every eigenvalue `μ` of the surface's `Z(t)` is the exponent of an
  eigenmode of `lpSemigroup`, `e^{μt}` at every `t`, and every eigenmode of `lpSemigroup` gives an eigenvalue of the surface.
  This closes the "what is not here" of `LatticeGenerator.lean`: the model on `ℓ²(Res)` has the point spectrum of Lax and
  Phillips's own system on the automorphic wave data.
* **`surface_spectrum_inner_depth`**: every eigenvalue of the surface's system has `Re μ = (r₋ − M)/2` for the photon rung's Kerr
  hole (`M = 1`, `a = √3/2`). KerrComplexTime's numerical identity `lp_rate_inner_depth` is now about an actual operator.
* `resonances_inner_horizon`: every modular resonance has `Re 2s = r₋` (the door `rh_iff_resonances_inner_horizon`, with RH).
* **`inner_resVec`**, **`inner_resVec_ne_zero`**: the surface's resonance vectors have Gram matrix
  `⟪e_ρ, e_ρ'⟫ = (1 − ρ/2 − ρ̄'/2)⁻¹`, the Cauchy kernel of the half plane (H2's `inner_resL_resL` carried through the unitary
  `outRep`), and it never vanishes: no two of them are orthogonal.
* **`msKernel_self_re_nonneg`**: on the region `Re s > ½`, `Im s > 0`, the diagonal of the Maass–Selberg kernel has nonnegative
  real part at every height `T ≥ 1`. It holds outright now, because the kernel is `‖Λ^T E(·, s)‖²`.

## What it teaches

The spectrum `ρ/2 − ½` was reached by three roads that the tree held apart:
1. the lattice sum's scattering coefficient (`LatticeGenerator`, a model built on the resonances);
2. Kerr's inner horizon (`KerrComplexTime`, a number);
3. the wave data on `SL₂(ℤ)\ℍ` (`WaveSystem`, the operator).

The joins say they are one spectrum. The model and the number were readings of the operator's eigenvalues. Once the operator
exists, neither needs its own hypothesis.

## What is not here

* Unitary equivalence of `lpSemigroup` with the surface's `Z(t)` on `K`: it is **false** as soon as `ζ` has two nontrivial zeros.
  `lpSemigroup` is normal, so its eigenvectors for distinct eigenvalues are orthogonal. The surface's are never orthogonal
  (`inner_resVec_ne_zero`), so `Z(t)` on `K` is not normal. The lattice model has the right spectrum and the wrong geometry. The
  surface's resonance vectors are the reproducing kernels of a model space, with the Cauchy kernel as Gram matrix (LPMargin's
  `Θ`). What remains open is their completeness in `K`, which would give a similarity, not a unitary equivalence.
* The physics of the Kerr line, beyond the identity of the two numbers.
-/

set_option autoImplicit false

noncomputable section

namespace RH.WaveSystem

open Complex
open RH.WaveSystem.TrackG2 (surface)
open RH.Paths.Scattering (phi IsPole)
open scoped ComplexConjugate InnerProductSpace

/-! ## 1. The lattice generator's model and the surface's system have one spectrum -/

/-- **The surface's eigenvalues are the lattice generator's resonances, shifted by `½`.** -/
theorem surface_isEigen_iff_res (μ : ℂ) :
    surface.IsEigen μ ↔ ∃ r : RH.LatticeGenerator.Res, μ = r.1 - 1 / 2 := by
  rw [surface_isEigen_iff_zeta]
  constructor
  · rintro ⟨ρ, hz, h0, h1, rfl⟩
    exact ⟨RH.LatticeGenerator.resEquiv.symm ⟨ρ, hz, h0, h1⟩, rfl⟩
  · rintro ⟨r, rfl⟩
    obtain ⟨hz, h0, h1⟩ := (RH.LatticeGenerator.resEquiv r).2
    exact ⟨2 * r.1, hz, h0, h1, by ring⟩

/-- **Each eigenvalue of the surface's compressed wave group is an eigenmode of the lattice generator's semigroup**, with the same
exponent `e^{μt}` at every time. -/
theorem surface_eigen_lattice_mode {μ : ℂ} (h : surface.IsEigen μ) :
    ∃ r : RH.LatticeGenerator.Res, μ = r.1 - 1 / 2 ∧ ∀ t : ℝ,
      RH.LatticeGenerator.lpSemigroup t (lp.single 2 r 1) = Complex.exp (μ * t) • lp.single 2 r 1 := by
  obtain ⟨r, rfl⟩ := (surface_isEigen_iff_res μ).1 h
  exact ⟨r, rfl, RH.LatticeGenerator.lp_eigenmode r⟩

/-- **Each eigenmode of the lattice generator's semigroup is an eigenvalue of the surface's system.** -/
theorem lattice_mode_surface (r : RH.LatticeGenerator.Res) : surface.IsEigen (r.1 - 1 / 2) :=
  (surface_isEigen_iff_res _).2 ⟨r, rfl⟩

/-! ## 2. Kerr's inner horizon -/

/-- **The surface's spectrum sits at half the inner-horizon depth of the photon rung's Kerr hole**: `Re μ = (r₋ − M)/2`,
`M = 1`, `a = √3/2`. -/
theorem surface_spectrum_inner_depth {μ : ℂ} (h : surface.IsEigen μ) :
    μ.re = (RH.KerrComplexTime.rm (4 / 4) (Real.sqrt (4 - 1) / 2) - 4 / 4) / 2 := by
  rw [RH.KerrComplexTime.lp_rate_inner_depth]
  exact surface_spectrum_vertical μ h

/-- **Every modular resonance sits on the photon rung's inner horizon**: `Re 2s = r₋`. -/
theorem resonances_inner_horizon :
    ∀ s : ℂ, 0 < s.re → s.re < 1 / 2 → IsPole phi s →
      (2 * s).re = RH.KerrComplexTime.rm (4 / 4) (Real.sqrt (4 - 1) / 2) :=
  RH.KerrComplexTime.rh_iff_resonances_inner_horizon.1 RH.Physics.rh

/-! ## 3. The Maass–Selberg kernel's diagonal -/

/-- **The diagonal of the Maass–Selberg kernel has nonnegative real part at every height `T ≥ 1`**, with no hypothesis left. -/
theorem msKernel_self_re_nonneg {T : ℝ} (hT : 1 ≤ T) {s : ℂ} (hs : 1 / 2 < s.re) (hs' : 0 < s.im) :
    0 ≤ (RH.EisensteinRung.msKernel T s s).re :=
  RH.EisensteinRung.msKernel_self_re_nonneg_vendored (TrackC2.maassSelbergRealisation T hT) hs hs'

/-! ## 4. The geometry of the resonance vectors -/

/-- **The Gram matrix of the surface's resonance vectors is the Cauchy kernel of the half plane**:
`⟪e_ρ, e_ρ'⟫ = (1 − ρ/2 − ρ̄'/2)⁻¹`. -/
theorem inner_resVec {ρ ρ' : ℂ} (h1 : ρ.re < 1) (h1' : ρ'.re < 1) :
    ⟪resVec h1, resVec h1'⟫_ℂ = (1 - ρ / 2 - conj ρ' / 2)⁻¹ := by
  have h2 : (starRingEnd ℂ) (2 : ℂ) = 2 := map_ofNat _ 2
  rw [resVec, resVec, LinearIsometryEquiv.inner_map_map, TrackH2.inner_resL_resL]
  congr 1
  simp only [map_sub, map_div₀, map_one, h2]
  ring

/-- **No two resonance vectors are orthogonal**, so the surface's compressed wave group is not normal on `K`. -/
theorem inner_resVec_ne_zero {ρ ρ' : ℂ} (h1 : ρ.re < 1) (h1' : ρ'.re < 1) : ⟪resVec h1, resVec h1'⟫_ℂ ≠ 0 := by
  rw [inner_resVec]
  refine inv_ne_zero fun h => ?_
  have hre := congrArg Complex.re h
  simp only [Complex.sub_re, Complex.one_re, Complex.div_ofNat_re, Complex.conj_re, Complex.zero_re] at hre
  linarith

end RH.WaveSystem
