import Mathlib
import Definitions.Def_RH_Triangle_Scattering

/-!
# Wave system, Track J2, module 1: the discrete-time Lax–Phillips system

Plan: `dag/plans/2026-12-30_wave_system.md`, "After L5: chasing Lax–Phillips further", Track J2 (the graph with a cusp).
Tom, 2026-12-30: "shouldnl't we chase lax philips more", "Deploy the cusp forms and the graph with a cusp".

## Found-table (searched 2026-12-30)

Searched with `rg --no-ignore` over `Vendor Theorems Definitions Ports intake Solutions .lake/ym_gap` and with the plan's own
list, by the objects: `LaxPhillips`, `LaxPhillipsZ`, `starProjection`, `U_mem_Dm_orth`, `Blaschke`, `model space`,
`truncated shift`, `compressed shift`, `unilateral shift`, `bilateral shift`, `lp (fun _ : ℤ`, `Memℓp`, `echo`, `Dop`,
`ihara_form`, `secular`, `photon`, `golden_dark`, `rayPhi`, `ray_echo`, `brandt167`, `spec167`, `2 * u ^ 2 - lam * u + 1`,
`det (3 - B - P_c)`, `reflect`, `rootMultiplicity`.

| file | name | statement | how used |
|---|---|---|---|
| `Definitions/Def_RH_Triangle_Scattering.lean` | `RH.Paths.Scattering.LaxPhillips`, `.K`, `.Z`, `.IsEigen` | continuous-time system: `U : ℝ → H ≃ₗᵢ H`, `K = (Dp ⊔ Dm)ᗮ`, `Z t x = P_K U(t) x`, `IsEigen μ` | template of `LaxPhillipsZ` (module 1); `ofLP` samples it at a time `τ ≥ 0`, `ofLP_isEigenZ` |
| `Vendor/Nov01/Scattering.lean` | `U_mem_Dm_orth_vendored`, `mem_Dp_of_vendored` | for the continuous system: `U(s)` keeps `Dmᗮ`; `Kᗮ ∩ Dmᗮ ⊆ Dp` | read; their discrete counterparts for `LaxPhillipsZ` are `U_mem_Dm_orth`, `U_sub_Z_mem_Dp` (another structure) |
| `WaveSystem/TrackH1/Truncate.lean` | `wave_sub_Z_mem_Dp`, `outRep_Z` | `U(τ)x − Z(τ)x ∈ D₊` on `K`; `Z(τ)` is truncated translation in the outgoing representation | mirrored: `U_sub_Z_mem_Dp` (module 1), `Z_apply_neg` (module 3) |
| `WaveSystem/TrackH1/Eigen.lean` | `eigen_exp`, `expVec`, `isEigen_iff` | an eigenvector's profile is `C · resL(½ − μ̄)`, `Re μ < 0` | mirrored: `geo` and `isEigenZ_iff` (module 3): an eigenvector is `C · e_λ`, `|λ| < 1` |
| `WaveSystem/TrackH2/ScatRes.lean` | `inner_resL_scat_eq` | `⟪resL s₀, scat g⟫ = φ(s₀) ⟪resL s₀, g⟫` | mirrored: `pair_opP` (module 3): pairing with `e_λ` evaluates a polynomial of the shift at `λ̄` |
| `WaveSystem/TrackH2/Pole.lean`, `AtOne.lean` | `orth_iff_phiT_eq_zero`, `inner_expL_scat_gT`, `scat_not_keep` | the `K` condition on an exponential is `φ(s₀) = 0`; at the pole `s₀ = 1` the residue survives | mirrored: `geo_mem_K_iff` (module 4), `not_isEigenZ_of_pole`, `constraint_of_pole` |
| `WaveSystem/TrackG2/CuspData.lean` | `inData_mem_Dm_iff` | the one constraint on incoming data is `ĥ_P(1) = 0` | mirrored: `constraint_of_pole`; at 167 `photon_constraint_167` |
| `WaveSystem/TrackB/Abstract.lean`, `FiniteLine.lean` | `ExpSystem`, `isEigen_imp`, `lineLP_isEigen_iff_of_finite` | eigenvalues forced by prescribed exponential profiles; finite Blaschke case in time domain | read; not used: here `D₋` comes from a rational echo, not from prescribed rates |
| `WaveSystem/ModularSpectrum.lean` | `surface_modularSpectrum`, `surface_isEigen_iff_zeta` | the surface's eigenvalues are `ρ/2 − ½` | read; the discrete sampling `ofLP` applies to `surface` |
| `Vendor/Whole/Dec24/GravityLaw/ManyPoints/FreeModel.lean` | **`Mom`**, **`mom_inner`**, **`mom_norm_sq`**, **`mom_mem`** | `Mom = ℓ²(ℤ)`; `⟪u, v⟫ = Σ conj(u k) v k`; `‖u‖² = Σ ‖u k‖²`; square-summable functions lie in `ℓ²` | module 2: the Hilbert space of the model and its three facts |
| `OpenEnd/Echo.lean` | **`Wave`**, **`D`**, **`P`**, **`echo`**, `echo_unit`, **`ihara_form`**, **`Dop`**, **`echo_ihara`**, `photon_bound`, `photon_zero`, `dark_mode`, `dark_zero` | the open network; `b D(z) = −a D(z⁻¹)`; `uⁿ D(tu) = D_op(u)`; `S D_op(u) = −(qu²)ⁿ D_op(1/(qu))` | module 5: the echo is `A/B` with `B = D_op(z/t)`, `A = −z^{2n} D_op(1/(tz))` (`echo_model`) |
| `OpenEnd/Ray.lean` | **`ray_echo`**, `D_ray`, `ray_zeta`, `rayPhi`, `ray_photon` | Serre's ray: `S (1 − qz²) = q − z²` | module 4: `ray_model_echo`, `ray_no_eigen` (no resonance: `ζ` of `𝔽_q(t)` has no zeros) |
| `OpenEnd/RayLight.lean` | `photon_is_vacuum_bound_state`, `serre_tree_bulk` | the ray's photon is TreeTrapping's vacuum bound state | read: the physical meaning of the constraint; not used in proofs |
| `OpenEnd/At167.lean` | **`B`**, **`photon`**, **`golden_dark`**, **`golden_energies`**, `row_sum`, `loops`, `real_entries` | `B₂(167)` over `ℂ`; `D(1/√2) = 0` at `E = 3`; the golden wave is dark at flip-fixed classes | module 6: the pole, the golden points |
| `OpenEnd/Resonances167.lean` | **`resonance_secular`**, **`QC_mul_PC`**, **`B_diag`**, `lamC`, **`cusp_ramanujan`**, **`Pc_eq`**, `leaking167` | a resonance off the closed modes solves `1 + (u − 2u²) Σ U_ci²/(1 + 2u² − uλ_i) = 0` | module 6: every nonzero eigenvalue solves the secular equation (`secular_of_isEigenZ_167`) |
| `Vendor/Nov01/Ramanujan167.lean` | **`ihara_root_on_circle_vendored`** | `λ² ≤ 8`, `2u² − λu + 1 = 0` ⇒ `|u|² = ½` | module 6: closed-mode Ihara roots and golden points lie on `|z| = 1` |
| `Vendor/Whole/Dec14/GapSurvival/GapSurvival.lean` | `spec167`, `ramanujan_two`, `spec167_eigen` | the spectrum of `B₂(167)`; Ramanujan for every non-photon mode | through `cusp_ramanujan` |
| `Definitions/Def_RH_Thesis_Ramanujan167.lean` | `brandt167` | the matrix | through `At167.B`; module 6's determinant certificate |
| `Theorems/Thm_RH_Ruelle_Proof_blaschke_norm_eq_on_circle.lean`, `Vendor/Nov02/LPMargin.lean` | Blaschke factor on the circle; `Θ` and the model space of the surface | read; not needed (no Hardy-space theory is used here) |
| Mathlib | `Submodule.eq_starProjection_of_mem_orthogonal`, `Submodule.starProjection_apply_eq_zero_iff`, `Submodule.inf_orthogonal`, `LinearIsometryEquiv.inner_map_map`, `lp.single`, `lp.inner_single_left/right`, `Equiv.tsum_eq`, `Polynomial.aeval`, `pow_mul_divByMonic_rootMultiplicity_eq`, `eval_divByMonic_pow_rootMultiplicity_ne_zero`, `reflect`, `eval₂_reflect_mul_pow`, `Matrix.det_apply`, `RingHom.map_det` | | modules 1–6 |

**Not found anywhere** (all folders, by every name and formula above): a discrete-time Lax–Phillips structure; the shift on
`ℓ²(ℤ)`; the opened determinant as a polynomial or its degree; a Lax–Phillips system for a graph or for a rational echo.

## This module

A **discrete-time Lax–Phillips system** (`LaxPhillipsZ`): a unitary `U`, a closed outgoing subspace `D₊` with `U D₊ ⊆ D₊`, an
incoming subspace `D₋` with `U⁻¹ D₋ ⊆ D₋`, and `D₊ ⊥ D₋`. Then `K = (D₊ ⊔ D₋)ᗮ`, `Z = P_K U`, `IsEigenZ λ`.
* `U_mem_Dm_orth`: `U` keeps `D₋ᗮ`.
* **`Z_eq`**, **`U_sub_Z_mem_Dp`**: on `K`, `Z = (1 − P_{D₊}) U`, so `Ux − Zx ∈ D₊`.
* **`Z_iterate`**: `Zⁿ = P_K Uⁿ` on `K` (the compressed group is a semigroup).
* `norm_Z_le`, **`norm_le_one`**: `‖Z‖ ≤ 1`, every eigenvalue lies in the closed unit disc.
* `ofLP`, `ofLP_Z`, **`ofLP_isEigenZ`**: the time-`τ` map of a continuous system (the tree's `LaxPhillips`) is a discrete one with
  the same `K`, and an eigenvalue `μ` of the continuous system gives the eigenvalue `e^{μτ}`.

What is not here: the model (modules 2–4) and the network (modules 5–6).
-/

set_option autoImplicit false

noncomputable section

namespace RH.WaveSystem.TrackJ2

open scoped InnerProductSpace

/-- **A discrete-time Lax–Phillips system**: a unitary `U`, an outgoing subspace `D₊` (closed, `U D₊ ⊆ D₊`), an incoming
subspace `D₋` (`U⁻¹ D₋ ⊆ D₋`), orthogonal to each other. -/
structure LaxPhillipsZ (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] where
  U : H ≃ₗᵢ[ℂ] H
  Dp : Submodule ℂ H
  Dm : Submodule ℂ H
  Dp_closed : IsClosed (Dp : Set H)
  outgoing : ∀ x ∈ Dp, U x ∈ Dp
  incoming : ∀ x ∈ Dm, U.symm x ∈ Dm
  orth : Dp ≤ Dmᗮ

namespace LaxPhillipsZ

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (L : LaxPhillipsZ H)

/-- `K = (D₊ ⊔ D₋)ᗮ`, the interaction space. -/
abbrev K : Submodule ℂ H := (L.Dp ⊔ L.Dm)ᗮ

/-- The compressed wave operator `Z = P_K U`. -/
def Z (x : H) : H := L.K.starProjection (L.U x)

/-- `λ` is an eigenvalue of the compressed wave operator: `Z x = λ x` for some nonzero `x ∈ K`. -/
def IsEigenZ (lam : ℂ) : Prop := ∃ x ∈ L.K, x ≠ 0 ∧ L.Z x = lam • x

instance hasProjDp : L.Dp.HasOrthogonalProjection := by
  have : CompleteSpace L.Dp := L.Dp_closed.isComplete.completeSpace_coe
  infer_instance

theorem mem_K {x : H} : x ∈ L.K ↔ x ∈ L.Dpᗮ ∧ x ∈ L.Dmᗮ := by
  rw [K, ← Submodule.inf_orthogonal, Submodule.mem_inf]

theorem K_le_Dm_orth : L.K ≤ L.Dmᗮ := Submodule.orthogonal_le le_sup_right

theorem K_le_Dp_orth : L.K ≤ L.Dpᗮ := Submodule.orthogonal_le le_sup_left

theorem Dp_le_K_orth : L.Dp ≤ L.Kᗮ := le_sup_left.trans (Submodule.le_orthogonal_orthogonal _)

/-- `U⁻¹ = U*`. -/
theorem inner_symm_left (x y : H) : ⟪L.U.symm x, y⟫_ℂ = ⟪x, L.U y⟫_ℂ := by
  have h := L.U.symm.inner_map_map x (L.U y)
  rwa [L.U.symm_apply_apply] at h

/-- `U` keeps `D₋ᗮ`. -/
theorem U_mem_Dm_orth {x : H} (hx : x ∈ L.Dmᗮ) : L.U x ∈ L.Dmᗮ := by
  rw [Submodule.mem_orthogonal] at hx ⊢
  intro d hd
  rw [← L.inner_symm_left]
  exact hx _ (L.incoming d hd)

/-- **On `K`, `Z = (1 − P_{D₊}) U`.** -/
theorem Z_eq {x : H} (hx : x ∈ L.K) : L.Z x = L.U x - L.Dp.starProjection (L.U x) := by
  refine Submodule.eq_starProjection_of_mem_orthogonal ?_ ?_
  · rw [L.mem_K]
    exact ⟨Submodule.sub_starProjection_mem_orthogonal _, Submodule.sub_mem _ (L.U_mem_Dm_orth (L.K_le_Dm_orth hx))
      (L.orth (Submodule.starProjection_apply_mem _ _))⟩
  · rw [sub_sub_cancel]
    exact L.Dp_le_K_orth (Submodule.starProjection_apply_mem _ _)

/-- **`Ux − Zx ∈ D₊`** for `x ∈ K`: what `Z` cuts off has left. -/
theorem U_sub_Z_mem_Dp {x : H} (hx : x ∈ L.K) : L.U x - L.Z x ∈ L.Dp := by
  rw [L.Z_eq hx, sub_sub_cancel]
  exact Submodule.starProjection_apply_mem _ _

theorem Z_mem_K (x : H) : L.Z x ∈ L.K := Submodule.starProjection_apply_mem _ _

theorem iterate_U_mem_Dp (n : ℕ) {d : H} (hd : d ∈ L.Dp) : (⇑L.U)^[n] d ∈ L.Dp := by
  induction n generalizing d with
  | zero => simpa using hd
  | succ n ih => rw [Function.iterate_succ_apply]; exact ih (L.outgoing d hd)

theorem iterate_U_sub (n : ℕ) (a b : H) : (⇑L.U)^[n] (a - b) = (⇑L.U)^[n] a - (⇑L.U)^[n] b := by
  induction n generalizing a b with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply, map_sub, ih]

/-- **The compressed group is a semigroup**: `Zⁿ = P_K Uⁿ` on `K`. -/
theorem Z_iterate (n : ℕ) {x : H} (hx : x ∈ L.K) : L.Z^[n] x = L.K.starProjection ((⇑L.U)^[n] x) := by
  induction n generalizing x with
  | zero => exact (Submodule.starProjection_eq_self_iff.2 hx).symm
  | succ n ih =>
    rw [Function.iterate_succ_apply, ih (L.Z_mem_K x), Function.iterate_succ_apply]
    have hd : (⇑L.U)^[n] (L.U x) - (⇑L.U)^[n] (L.Z x) ∈ L.Kᗮ := by
      rw [← L.iterate_U_sub]
      exact L.Dp_le_K_orth (L.iterate_U_mem_Dp n (L.U_sub_Z_mem_Dp hx))
    have h0 := (Submodule.starProjection_apply_eq_zero_iff (K := L.K)).2 hd
    rw [map_sub, sub_eq_zero] at h0
    exact h0.symm

/-- `‖Z x‖ ≤ ‖x‖`. -/
theorem norm_Z_le (x : H) : ‖L.Z x‖ ≤ ‖x‖ :=
  (L.K.norm_starProjection_apply_le (L.U x)).trans (le_of_eq (L.U.norm_map x))

/-- **Every eigenvalue lies in the closed unit disc.** -/
theorem norm_le_one {lam : ℂ} (h : L.IsEigenZ lam) : ‖lam‖ ≤ 1 := by
  obtain ⟨x, -, hx0, hx⟩ := h
  have h1 := L.norm_Z_le x
  rw [hx, norm_smul] at h1
  exact (mul_le_iff_le_one_left (norm_pos_iff.2 hx0)).1 h1

end LaxPhillipsZ

/-! ## The time-`τ` map of a continuous system -/

section Sample

open RH.Paths.Scattering

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem LP_symm_eq (M : LaxPhillips H) (τ : ℝ) (x : H) : (M.U τ).symm x = M.U (-τ) x := by
  apply (M.U τ).injective
  rw [LinearIsometryEquiv.apply_symm_apply, ← M.U_add, add_neg_cancel, M.U_zero]

/-- **The time-`τ` map of a continuous Lax–Phillips system** is a discrete one, with the same `D₊` and `D₋`. -/
def ofLP (M : LaxPhillips H) (τ : ℝ) (hτ : 0 ≤ τ) : LaxPhillipsZ H where
  U := M.U τ
  Dp := M.Dp
  Dm := M.Dm
  Dp_closed := M.Dp_closed
  outgoing x hx := M.outgoing τ hτ x hx
  incoming x hx := by
    rw [LP_symm_eq]
    exact M.incoming (-τ) (by linarith) x hx
  orth := M.orth

theorem ofLP_K (M : LaxPhillips H) (τ : ℝ) (hτ : 0 ≤ τ) : (ofLP M τ hτ).K = M.K := rfl

theorem ofLP_Z (M : LaxPhillips H) (τ : ℝ) (hτ : 0 ≤ τ) (x : H) : (ofLP M τ hτ).Z x = M.Z τ x := rfl

/-- **An eigenvalue `μ` of the continuous system is the eigenvalue `e^{μτ}` of its time-`τ` map.** -/
theorem ofLP_isEigenZ (M : LaxPhillips H) {τ : ℝ} (hτ : 0 ≤ τ) {μ : ℂ} (h : M.IsEigen μ) :
    (ofLP M τ hτ).IsEigenZ (Complex.exp (μ * τ)) := by
  obtain ⟨x, hxK, hx0, hx⟩ := h
  exact ⟨x, hxK, hx0, hx τ hτ⟩

end Sample

end RH.WaveSystem.TrackJ2
