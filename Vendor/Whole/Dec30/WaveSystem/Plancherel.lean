import Vendor.Whole.Dec30.WaveSystem.TrackD1.InnerLine
import Vendor.Whole.Dec30.WaveSystem.TrackD1.Orthogonal
import Vendor.Whole.Dec30.WaveSystem.TrackD2.LineForm

/-!
# Layer 2c, step 5: Plancherel for the pseudo-Eisenstein series, and `L²_even = closure(span Ψ) ⊕ cusp`

Wave system (`dag/plans/2026-12-30_wave_system.md`), the join of the two halves of 2c.

**Tree hits used by name.**
* Track D1 (`RH.WaveSystem.TrackD1`, the automorphic side): `pseis`, `pseisH` (the pseudo-Eisenstein series `Ψ_P` and its
  class in `H = L²(tile)`), `oneH`, **`inner_pseis`** (`⟪Ψ_g, Ψ_h⟫ = ½ ipLine g h σ` for `σ > 1`), `inner_one_pseis`
  (`⟪1, Ψ_P⟫ = ½ ĥ(1)`), `inner_Es_pseis` (`∫_tile conj E(·, ½ + it) Ψ_P = ½ eisT P t`, `t ≠ 0`), `orthogonal_pseis`
  (`(span Ψ)ᗮ` = the functions whose constant term vanishes a.e.), `ctHalf`.
* Track D2 (`RH.WaveSystem.TrackD2`, the analytic side): **`ipLine_eq`** (`ipLine g h σ = (3/π) ĥ_h(1) conj ĥ_g(1) +
  (1/4π) ∫ eisT_h conj eisT_g`), `ipLine_self`.
* `WaveSystem/Profile.lean`: `Profile`, `hhat`, `ipLine`, `eisT`. TrackC2: `Es`. `RH.BilliardBound`: `H`, `tile`.
* Mathlib: `Submodule.orthogonal_orthogonal_eq_closure` (`Kᗮᗮ = closure K` in a Hilbert space),
  `Submodule.sup_orthogonal_of_hasOrthogonalProjection` (`K ⊔ Kᗮ = ⊤`), `inner_conj_symm`, `inner_self_eq_norm_sq_to_K`.

**Here.**
* **`plancherel_pseis`**: `⟪Ψ_g, Ψ_h⟫ = (3/2π) ĥ_h(1) conj ĥ_g(1) + (1/8π) ∫ eisT_h(t) conj eisT_g(t) dt`.
* **`plancherel_pseis_spectral`**, the same in inner products:
  `⟪Ψ_g, Ψ_h⟫ = ⟪Ψ_g, 1⟫⟪1, Ψ_h⟫ / vol(tile) + (1/2π) ∫ conj ⟪E_t, Ψ_g⟫ ⟪E_t, Ψ_h⟫ dt`, `vol(tile) = π/6`,
  `⟪E_t, Ψ⟫ = ∫_tile conj E(·, ½ + it) Ψ` (`eisCoeff`).
* **`norm_sq_pseis`**: `‖Ψ_h‖² = (3/2π) ‖ĥ(1)‖² + (1/8π) ∫ ‖eisT_h(t)‖² dt`.
* **`decomp_pseis`**: `closure(span Ψ) ⊔ cusp = ⊤` in `L²(tile)`, with **`mem_cusp_iff`**: `f ∈ cusp` iff its constant term
  vanishes for a.e. `y > 0`.

**What it teaches.** The even half of `L²` of the space of lattices splits into the closed span of the pseudo-Eisenstein
series and the functions with no constant term; on the first piece the norm is carried by two spectral pieces only: the constant
function, with weight `1/vol`, and the Eisenstein series on the critical line, with the measure `dt/2π`. Nothing else is on the
continuous side: no residual spectrum but the constants (the only pole of `φ` right of the line is `s = 1`) and no point of the
line missing (`|φ| = 1` there). This is the Roelcke–Selberg decomposition of the even continuous spectrum, read off the cusp.

**What is not here.** The extension of `Ψ ↦ (t ↦ ⟪E_t, Ψ⟫)` to an isometry of the continuous subspace onto `L²(ℝ₊, dt/π)`
(linearity in the profile, the closure, the surjectivity); the Laplacian on `closure(span Ψ)` as multiplication by `¼ + t²`
(D1's `hypLap (pseis P) = pseis P.lap` is open; D2's `hhat_lap` is the transform side).
-/

set_option autoImplicit false

noncomputable section

namespace RH.WaveSystem

open Complex MeasureTheory Set
open scoped ComplexConjugate Real
open RH.BilliardBound (H tile)
open RH.WaveSystem.TrackD1 (pseis pseisH oneH ctHalf)

/-- **Plancherel for pseudo-Eisenstein series**, in transforms. -/
theorem plancherel_pseis (g h : Profile) :
    inner ℂ (pseisH g) (pseisH h) =
      (3 / (2 * π) : ℂ) * hhat h 1 * conj (hhat g 1) + (1 / (8 * π) : ℂ) * ∫ t : ℝ, eisT h t * conj (eisT g t) := by
  rw [TrackD1.inner_pseis g h (σ := 2) (by norm_num), TrackD2.ipLine_eq g h (by norm_num)]
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  field_simp
  ring

/-- **The Eisenstein coefficient** of a pseudo-Eisenstein series: `⟪E(·, ½ + it), Ψ_P⟫` on the tile. -/
def eisCoeff (P : Profile) (t : ℝ) : ℂ :=
  ∫ z in tile, conj (RH.WaveSystem.TrackC2.Es (1 / 2 + t * I) z) * pseis P z

theorem eisCoeff_eq (P : Profile) {t : ℝ} (ht : t ≠ 0) : eisCoeff P t = (1 / 2) * eisT P t :=
  TrackD1.inner_Es_pseis P ht

theorem eisCoeff_ae (P : Profile) : eisCoeff P =ᵐ[volume] fun t => (1 / 2) * eisT P t := by
  have h0 : ∀ᵐ t : ℝ ∂volume, t ≠ 0 := by
    rw [ae_iff]
    simp
  filter_upwards [h0] with t ht using eisCoeff_eq P ht

/-- **Plancherel for pseudo-Eisenstein series, spectrally**:
`⟪Ψ_g, Ψ_h⟫ = ⟪Ψ_g, 1⟫⟪1, Ψ_h⟫/vol(tile) + (1/2π) ∫ conj ⟪E_t, Ψ_g⟫ ⟪E_t, Ψ_h⟫ dt`, `vol(tile) = π/6`. -/
theorem plancherel_pseis_spectral (g h : Profile) :
    inner ℂ (pseisH g) (pseisH h) =
      inner ℂ (pseisH g) oneH * inner ℂ oneH (pseisH h) / (π / 6 : ℂ) +
        (1 / (2 * π) : ℂ) * ∫ t : ℝ, conj (eisCoeff g t) * eisCoeff h t := by
  have hg : inner ℂ (pseisH g) oneH = conj ((1 / 2) * hhat g 1) := by
    rw [← TrackD1.inner_one_pseis g, inner_conj_symm]
  have hint : ∫ t : ℝ, conj (eisCoeff g t) * eisCoeff h t = ∫ t : ℝ, (1 / 4 : ℂ) * (eisT h t * conj (eisT g t)) := by
    refine integral_congr_ae ?_
    filter_upwards [eisCoeff_ae g, eisCoeff_ae h] with t hgt hht
    rw [hgt, hht, map_mul]
    simp only [map_div₀, map_one, map_ofNat]
    ring
  rw [plancherel_pseis, hg, TrackD1.inner_one_pseis h, hint, integral_const_mul]
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  simp only [map_mul, map_div₀, map_one, map_ofNat]
  field_simp
  ring

/-- **The norm**: `‖Ψ_h‖² = (3/2π) ‖ĥ(1)‖² + (1/8π) ∫ ‖eisT_h(t)‖² dt`. -/
theorem norm_sq_pseis (h : Profile) :
    ‖pseisH h‖ ^ 2 = 3 / (2 * π) * ‖hhat h 1‖ ^ 2 + 1 / (8 * π) * ∫ t : ℝ, ‖eisT h t‖ ^ 2 := by
  have e := TrackD1.inner_pseis h h (σ := 2) (by norm_num)
  rw [TrackD2.ipLine_self h (by norm_num)] at e
  have hR : (1 / 2 : ℂ) * ((3 / π : ℂ) * ((‖hhat h 1‖ ^ 2 : ℝ) : ℂ) +
      (1 / (4 * π) : ℂ) * ((∫ t : ℝ, ‖eisT h t‖ ^ 2 : ℝ) : ℂ)) =
      (((1 / 2) * ((3 / π) * ‖hhat h 1‖ ^ 2 + (1 / (4 * π)) * ∫ t : ℝ, ‖eisT h t‖ ^ 2) : ℝ) : ℂ) := by
    push_cast
    ring
  rw [hR] at e
  have hre := inner_self_eq_norm_sq (𝕜 := ℂ) (pseisH h)
  rw [e] at hre
  simp only [RCLike.re_to_complex, Complex.ofReal_re] at hre
  rw [← hre]
  have hπ : π ≠ 0 := Real.pi_ne_zero
  field_simp
  ring

/-! ## The decomposition `L²(tile) = closure(span Ψ) ⊕ cusp` -/

/-- **The cuspidal subspace**: the orthogonal complement of the pseudo-Eisenstein series. -/
def cusp : Submodule ℂ H := (Submodule.span ℂ (Set.range pseisH))ᗮ

/-- **`f` is cuspidal iff its constant term vanishes** for almost every height. -/
theorem mem_cusp_iff (f : H) : f ∈ cusp ↔ ∀ᵐ y ∂((volume : Measure ℝ).restrict (Ioi 0)), ctHalf f y = 0 :=
  TrackD1.orthogonal_pseis f

/-- **`L²(tile) = closure(span Ψ) ⊕ cusp`**: every even function is a limit of pseudo-Eisenstein series plus a function with no
constant term. -/
theorem decomp_pseis : (Submodule.span ℂ (Set.range pseisH)).topologicalClosure ⊔ cusp = ⊤ := by
  rw [cusp, ← Submodule.orthogonal_orthogonal_eq_closure, sup_comm]
  exact Submodule.sup_orthogonal_of_hasOrthogonalProjection

end RH.WaveSystem
