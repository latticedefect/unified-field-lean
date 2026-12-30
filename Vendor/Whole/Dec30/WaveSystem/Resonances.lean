import Vendor.Whole.Dec30.WaveSystem.TrackG1.Resonance
import Vendor.Whole.Dec30.WaveSystem.TrackG2.Surface
import Vendor.Whole.Dec30.LatticeHP.LatticeGenerator
import Vendor.Nov01.XiConj

/-!
# Layer L5: every resonance of the space of lattices is an eigenvalue of its Lax–Phillips semigroup

Wave system (`dag/plans/2026-12-30_wave_system.md`), the join of Tracks G1 and G2.

**Tree hits used by name.**
* Track G2 (`RH.WaveSystem.TrackG2`): **`surface : LaxPhillips En`** (the Lax–Phillips system of the surface's continuous part:
  `U = wave`, `D₊ = outRep⁻¹ L²[0, ∞)`, `D₋ = inRep⁻¹(L²(−∞, 0] ∩ expLᗮ)`), `surface_U`, `surface_Dp`, `mem_Dp`,
  **`surface_mem_K_iff`** (`x ∈ K ↔ outRep x ∈ L²(−∞, 0] ∧ inRep x ∈ (L²(−∞, 0] ∩ expLᗮ)ᗮ`), `expL_eq_trackG1`.
* Track G1 (`RH.WaveSystem.TrackG1`): `resL s₀` (the exponential `1_{u<0} e^{(s̄₀ − ½)u}`), `resA`, `half_lt_re`,
  **`res_mem_K`** (for a nontrivial zero `ρ`, the vector with outgoing representation `resL (1 − ρ/2)` meets both conditions of
  `K`, and is nonzero: `φ(1 − ρ/2) = 0` cancels the pole of its transform), **`shift_resL`** (`transl τ e − e^{−aτ} e` lies in
  `L²[0, ∞)` for `τ ≥ 0`), `neg_resA_one_sub_half` (`−a = conj(ρ/2 − ½)`).
* Track F2: `outRep_wave` (the wave group is translation in the outgoing representation).
* `RH.Paths.Scattering.isPole_phi_iff` (the poles of `φ` in `0 < Re s < ½` are the `s` with `ζ(2s) = 0`),
  `rh_iff_resonances_quarter`; `RH.Thesis.Xi.riemannZeta_conj_vendored`; `RH.LatticeGenerator.Res`, `res_quarter` (the tree's RH:
  every resonance has `Re s = ¼`).
* Mathlib: `Submodule.starProjection_eq_self_iff`, `Submodule.starProjection_apply_eq_zero_iff`, `Submodule.le_orthogonal_orthogonal`.

**Here.**
* `resVec`, **`resVec_mem_K`**, `resVec_ne_zero`: the resonance vector of a nontrivial zero lies in `K`.
* **`Z_resVec`**: `Z(τ) e_ρ = e^{conj(ρ/2 − ½) τ} e_ρ` for `τ ≥ 0`: `U(τ) e_ρ − e^{−aτ} e_ρ ∈ D₊ ⊥ K`.
* **`surface_isEigen_of_pole`**: every pole `s` of `φ` in `0 < Re s < ½` gives an eigenvalue `s − ½` of the surface's
  Lax–Phillips semigroup; **`surface_modularSpectrum_mpr`**: the `⇐` half of `ModularSpectrum` for `surface`.
* **`surface_resonance_decay`**: each of these eigenmodes decays at exactly `e^{−τ/4}` (with the tree's RH).
* **`surface_vertical_imp_rh`**: if every eigenvalue of `surface` has real part `−¼`, then RH. This direction needs only the half
  proved here.

**What it teaches.** The resonances are not put into this system: it is built from the cusp waves alone (`D±` are the closed spans
of the waves leaving and entering the cusp), and each zero `ρ` of `ζ` produces in `K` an exponential profile on which the
compressed wave group acts by `e^{(ρ̄/2 − ½)τ}`: the zero cancels the pole of the profile's transform against the scattering
coefficient, `φ(1 − ρ/2) = 0`. The other half of `ModularSpectrum` (no other eigenvalues) is completeness of these vectors in
`K`, the model-space statement for `Θ(w) = φ(½ + w)(w − ½)/(w + ½)`.

**What is not here.** The `⇒` half (every eigenvalue of `surface` is a resonance), hence `surface.ModularSpectrum`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.WaveSystem

open Complex
open scoped ComplexConjugate
open RH.WaveSystem.TrackB (L2R DmL2)
open RH.WaveSystem.TrackF2 (En wave inRep outRep)
open RH.WaveSystem.TrackG2 (surface)
open RH.Paths.Scattering (phi IsPole)

/-- **The resonance vector** of a nontrivial zero `ρ`: the energy data whose outgoing representation is `1_{u<0} e^{(ρ̄/2 − ½)… }`
(G1's `resL (1 − ρ/2)`). -/
def resVec {ρ : ℂ} (h1 : ρ.re < 1) : En := outRep.symm (TrackG1.resL (1 - ρ / 2) (TrackG1.half_lt_re h1))

theorem resVec_mem_K {ρ : ℂ} (hz : riemannZeta ρ = 0) (h0 : 0 < ρ.re) (h1 : ρ.re < 1) : resVec h1 ∈ surface.K := by
  obtain ⟨ha, hb, -⟩ := TrackG1.res_mem_K hz h0 h1
  exact TrackG2.surface_mem_K_iff.2 ⟨ha, hb⟩

theorem resVec_ne_zero {ρ : ℂ} (hz : riemannZeta ρ = 0) (h0 : 0 < ρ.re) (h1 : ρ.re < 1) : resVec h1 ≠ 0 :=
  (TrackG1.res_mem_K hz h0 h1).2.2

/-- `U(τ) e_ρ − e^{−aτ} e_ρ ∈ D₊` for `τ ≥ 0`. -/
theorem wave_resVec_sub_mem_Dp {ρ : ℂ} (h1 : ρ.re < 1) {τ : ℝ} (hτ : 0 ≤ τ) :
    wave τ (resVec h1) - cexp (-(TrackG1.resA (1 - ρ / 2) * τ)) • resVec h1 ∈ surface.Dp := by
  rw [TrackG2.surface_Dp, TrackG2.mem_Dp, map_sub, map_smul, TrackF2.outRep_wave, resVec,
    LinearIsometryEquiv.apply_symm_apply]
  exact TrackG1.shift_resL _ hτ

/-- **The resonance vector is an eigenvector of the Lax–Phillips semigroup**: `Z(τ) e_ρ = e^{conj(ρ/2 − ½) τ} e_ρ`. -/
theorem Z_resVec {ρ : ℂ} (hz : riemannZeta ρ = 0) (h0 : 0 < ρ.re) (h1 : ρ.re < 1) {τ : ℝ} (hτ : 0 ≤ τ) :
    surface.Z τ (resVec h1) = cexp (conj (ρ / 2 - 1 / 2) * τ) • resVec h1 := by
  have hC : CompleteSpace surface.K := (Submodule.isClosed_orthogonal _).completeSpace_coe
  have hP : surface.K.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace surface.K
  set x := resVec h1 with hx
  set c := cexp (-(TrackG1.resA (1 - ρ / 2) * τ)) with hcdef
  have hK : x ∈ surface.K := resVec_mem_K hz h0 h1
  have hd : wave τ x - c • x ∈ surface.Dp := wave_resVec_sub_mem_Dp h1 hτ
  have hDp : surface.Dp ≤ surface.Kᗮ := le_sup_left.trans (Submodule.le_orthogonal_orthogonal _)
  have hc : c = cexp (conj (ρ / 2 - 1 / 2) * τ) := by
    rw [hcdef, ← TrackG1.neg_resA_one_sub_half, neg_mul]
  unfold RH.Paths.Scattering.LaxPhillips.Z
  rw [TrackG2.surface_U]
  have e : wave τ x = c • x + (wave τ x - c • x) := by abel
  rw [e, map_add, map_smul, Submodule.starProjection_eq_self_iff.2 hK,
    (Submodule.starProjection_apply_eq_zero_iff surface.K).2 (hDp hd), add_zero, hc]

/-- **Every resonance is an eigenvalue**: a pole `s` of `φ` in `0 < Re s < ½` gives the eigenvalue `s − ½` of the surface's
Lax–Phillips semigroup. -/
theorem surface_isEigen_of_pole {s : ℂ} (h0 : 0 < s.re) (h1 : s.re < 1 / 2) (hs : IsPole phi s) :
    surface.IsEigen (s - 1 / 2) := by
  have hz2 : riemannZeta (2 * s) = 0 := (RH.Paths.Scattering.isPole_phi_iff h0 h1).1 hs
  set ρ := conj (2 * s) with hρ
  have hz : riemannZeta ρ = 0 := by rw [hρ, RH.Thesis.Xi.riemannZeta_conj_vendored, hz2, map_zero]
  have hre : ρ.re = 2 * s.re := by simp [hρ, Complex.mul_re]
  have hρ0 : 0 < ρ.re := by rw [hre]; linarith
  have hρ1 : ρ.re < 1 := by rw [hre]; linarith
  refine ⟨resVec hρ1, resVec_mem_K hz hρ0 hρ1, resVec_ne_zero hz hρ0 hρ1, fun t ht => ?_⟩
  rw [Z_resVec hz hρ0 hρ1 ht]
  have h2 : (starRingEnd ℂ) (2 : ℂ) = 2 := map_ofNat _ 2
  have e : conj (ρ / 2 - 1 / 2) = s - 1 / 2 := by
    rw [hρ]
    simp only [map_sub, map_div₀, Complex.conj_conj, map_one, h2]
    ring
  rw [e]

/-- **The `⇐` half of `ModularSpectrum` for the surface.** -/
theorem surface_modularSpectrum_mpr (μ : ℂ) :
    (∃ s : ℂ, 0 < s.re ∧ s.re < 1 / 2 ∧ IsPole phi s ∧ μ = s - 1 / 2) → surface.IsEigen μ := by
  rintro ⟨s, h0, h1, hs, rfl⟩
  exact surface_isEigen_of_pole h0 h1 hs

/-- **Each resonance eigenmode decays at exactly `e^{−τ/4}`** (the tree's RH, `res_quarter`). -/
theorem surface_resonance_decay {s : ℂ} (h0 : 0 < s.re) (h1 : s.re < 1 / 2) (hs : IsPole phi s) :
    ∃ x ∈ surface.K, x ≠ 0 ∧ ∀ t : ℝ, 0 ≤ t →
      surface.Z t x = cexp ((s - 1 / 2) * t) • x ∧ ‖surface.Z t x‖ = Real.exp (-t / 4) * ‖x‖ := by
  obtain ⟨x, hxK, hx0, hx⟩ := surface_isEigen_of_pole h0 h1 hs
  have hq : s.re = 1 / 4 := RH.LatticeGenerator.res_quarter ⟨s, h0, h1, hs⟩
  refine ⟨x, hxK, hx0, fun t ht => ⟨hx t ht, ?_⟩⟩
  rw [hx t ht, norm_smul, Complex.norm_exp]
  congr 2
  simp [Complex.mul_re, hq]
  ring

/-- **If every eigenvalue of the surface's Lax–Phillips semigroup has real part `−¼`, RH holds.** Only the half of
`ModularSpectrum` proved here is used. -/
theorem surface_vertical_imp_rh (h : ∀ μ : ℂ, surface.IsEigen μ → μ.re = -1 / 4) : RiemannHypothesis := by
  rw [RH.Paths.Scattering.rh_iff_resonances_quarter]
  intro s h0 h1 hs
  have := h _ (surface_isEigen_of_pole h0 h1 hs)
  simp at this
  linarith

end RH.WaveSystem
