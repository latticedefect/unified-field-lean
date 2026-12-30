import Vendor.Whole.Dec30.WaveSystem.TrackE2.Lattice

/-!
# Layer 2c, Track E2: the smooth pseudo-Eisenstein series is `C²` and `Δ Ψ_P = Ψ_{P.lap}` at every point

**Tree hits used by name** (the found table is in `TrackE2/Transform.lean`).
* `RH.GravityLaw.ManyPoints.lap1_W`, `C2_W` (`Vendor/Whole/Dec24/GravityLaw/ManyPoints/Moebius.lean`): `Δ(φ ∘ g) = (Δφ) ∘ g`
  for `g ∈ W` and `φ` of class `C²`; `lap1_sum` (`ManyPoints/Symmetry.lean`): `Δ` of a finite sum of `C²` functions.
* `RH.GravityLaw.WaveBasis.hypLap_smul` (`Vendor/Whole/Dec24/GravityLaw/WaveBasis/Laplacian.lean`): `Δ(cF) = c ΔF`.
* `lap1_congr_nhds`, `C2_of_locally`, `C2_h`, `lap1_h` (`TrackE2/Local.lean`); `pseisS`, `latT`, `exists_W`, `local_sum`
  (`TrackE2/Lattice.lean`).

**Here.**
* `C2_latT`, **`lap1_latT`**: each coset term `h(Im gz)` is `C²` with `Δ h(Im gz) = (P.lap).h(Im gz)` (by `lap1_W` and
  `lap1_h`; `g` of positive determinant through `lap1_GL`, of negative through `lap1_J`, inside `lap1_W`).
* **`C2_pseisS`**: `pseisS P` is `C²` on `ℍ` (near every point a finite sum of `C²` terms).
* **`lap_pseisS`**: `Δ pseisS P = pseisS P.lap` at every point of `ℍ`, walls included.

**What is not here.** The `L²` statement and the transform (`Join.lean`).
-/

set_option autoImplicit false

noncomputable section

namespace RH.WaveSystem.TrackE2

open Filter
open UpperHalfPlane hiding I
open RH.GravityLaw.ManyPoints (lap1 C2 lap1_W C2_W lap1_sum)
open scoped Topology

theorem lap1_const_mul (c : ℂ) (φ : ℍ → ℂ) (z : ℍ) : lap1 (fun w => c * φ w) z = c * lap1 φ z :=
  RH.GravityLaw.WaveBasis.hypLap_smul (f := fun u => φ (ofComplex u)) c z

theorem C2_const_mul (c : ℂ) {φ : ℍ → ℂ} (h : C2 φ) : C2 fun w => c * φ w :=
  contDiffOn_const.mul h

/-- **Each coset term is `C²`.** -/
theorem C2_latT (P : Profile) (v : Cop) : C2 fun z => latT P z v := by
  obtain ⟨g, hg⟩ := exists_W v
  have e : (fun z => latT P z v) = fun z => P.h ((g • z).im) := funext fun z => by rw [latT, hg]
  rw [e]
  exact C2_W (C2_h P) g

/-- **The Laplacian of a coset term**: `Δ h(Im gz) = (P.lap).h(Im gz)`. -/
theorem lap1_latT (P : Profile) (v : Cop) (z : ℍ) : lap1 (fun w => latT P w v) z = latT P.lap z v := by
  obtain ⟨g, hg⟩ := exists_W v
  have e : (fun w => latT P w v) = fun w => P.h ((g • w).im) := funext fun w => by rw [latT, hg]
  rw [e, lap1_W (C2_h P) g z, lap1_h, latT, hg]

theorem C2_sum (P : Profile) (S : Finset Cop) : C2 fun z => (1 / 2 : ℂ) * ∑ v ∈ S, latT P z v :=
  C2_const_mul _ (lap1_sum S (φ := fun v z => latT P z v) (fun v => C2_latT P v) (Classical.arbitrary ℍ)).2

/-- **The smooth pseudo-Eisenstein series is `C²`.** -/
theorem C2_pseisS (P : Profile) : C2 (pseisS P) := by
  refine C2_of_locally fun z₀ => ?_
  obtain ⟨S, hS⟩ := local_sum P z₀
  exact ⟨_, C2_sum P S, hS.mono fun z hz => hz.1⟩

/-- **`Δ Ψ_P = Ψ_{P.lap}` at every point of `ℍ`.** -/
theorem lap_pseisS (P : Profile) (z₀ : ℍ) : lap1 (pseisS P) z₀ = pseisS P.lap z₀ := by
  obtain ⟨S, hS⟩ := local_sum P z₀
  rw [lap1_congr_nhds (hS.mono fun z hz => hz.1), hS.self_of_nhds.2, lap1_const_mul,
    (lap1_sum S (φ := fun v z => latT P z v) (fun v => C2_latT P v) z₀).1]
  simp only [lap1_latT]

end RH.WaveSystem.TrackE2
