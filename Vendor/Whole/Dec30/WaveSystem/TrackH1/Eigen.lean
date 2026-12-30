import Vendor.Whole.Dec30.WaveSystem.TrackH1.Truncate
import Vendor.Whole.Dec30.WaveSystem.TrackH1.FunEq

/-!
# Wave system, layer L5, Track H1, module 3: every eigenvector of the surface's semigroup is an exponential profile

**Hits used by name** (found-table in module 1).
* Module 1: **`outRep_Z`** (`Z` is truncated translation), **`outRep_mem_DmL2`**. Module 2: **`exists_const_of_shift`**,
  **`re_neg_of_memLp`**.
* Track G2: **`surface`**, `surface_U`, `surface_Dp`, `mem_Dp`, **`surface_mem_K_iff`**, `expL`.
* Track G1: **`resL`**, `resA`, **`coeFn_resL`**, `resFun_of_neg`, `resFun_of_nonneg`, **`resL_ne_zero`**, `resL_mem_DmL2`,
  **`shift_resL`**.
* Track F2: `outRep`, `inRep`, `scat`, **`outRep_wave`**, **`outRep_eq_scat`**. Track B: `DmL2`, `mem_DmL2`, `ae_ne_zero`.
* `Resonances.lean`: **`Z_resVec`** (its projection steps; `Z_of_outRep_eq` is its general form, and `Z_resVec` is the case
  `s₀ = 1 − ρ/2`, `C = 1`: `−resA (1 − ρ/2) = conj (ρ/2 − ½)`, G1's `neg_resA_one_sub_half`).
* Mathlib: `Lp.stronglyMeasurable`, `Lp.eq_zero_iff_ae_eq_zero`, `Submodule.starProjection_eq_self_iff`,
  `Submodule.starProjection_apply_eq_zero_iff`.

## Here

* `half_lt_re_of`: `Re μ < 0 → ½ < Re(½ − μ̄)`; `resA_half_sub_conj`: `resA (½ − μ̄) = −μ`, so `resL (½ − μ̄) = 1_{u<0} e^{−μu}`.
* **`eigen_exp`** (steps 1–2 of the `⇒` half): if `x ∈ K`, `x ≠ 0` and `Z(τ)x = e^{μτ}x` for every `τ ≥ 0`, then `Re μ < 0` and
  `outRep x = C · resL (½ − μ̄)` with `C ≠ 0`: the outgoing representation of an eigenvector is `C 1_{u<0} e^{−μu}`.
* **`Z_of_outRep_eq`** (the converse): if `x ∈ K` and `outRep x = C · resL s₀`, then `Z(τ)x = e^{−resA s₀ τ} x` for `τ ≥ 0`.
* `expVec hμ = outRep⁻¹ (resL (½ − μ̄))`, `outRep_expVec`, `expVec_ne_zero`.
* **`isEigen_iff`**: `surface.IsEigen μ ↔ ∃ hμ : Re μ < 0, expVec hμ ∈ K`. The eigenvalues are the `μ` whose exponential profile
  lies in `K`; nothing else can be an eigenvector.
* **`expVec_mem_K_iff`**: `expVec hμ ∈ K ↔ ⟪resL (½ − μ̄), scat g⟫ = 0` for every `g ∈ L²(−∞, 0]` with `⟪expL, g⟫ = 0`;
  **`isEigen_iff_orth`**: the two together. This is exactly the form of G1's `res_orth_of`: the `⇒` half of `ModularSpectrum`
  is now the statement that `⟪resL s₀, scat g⟫ = 0` for all admissible `g` forces `φ(s₀) = 0` (step 3, Track H2).

## What is not here

Step 3 (`⟪resL s₀, scat g⟫ = φ(s₀)⟪resL s₀, g⟫` and an admissible `g` with `⟪resL s₀, g⟫ ≠ 0`, Track H2) and step 4 (the
zero-to-pole translation); hence `surface.ModularSpectrum` itself (the assembly).
-/

set_option autoImplicit false

noncomputable section

namespace RH.WaveSystem.TrackH1

open MeasureTheory Set Filter Complex
open scoped InnerProductSpace ComplexConjugate

open RH.WaveSystem.TrackB (L2R transl DmL2 mem_DmL2)
open RH.WaveSystem.TrackF2 (En wave outRep inRep scat)
open RH.WaveSystem.TrackG2 (surface)

/-! ## 1. The exponent `s₀ = ½ − μ̄` -/

theorem half_lt_re_of {μ : ℂ} (hμ : μ.re < 0) : 1 / 2 < (1 / 2 - conj μ).re := by
  have h : (1 / 2 - conj μ).re = 1 / 2 - μ.re := by simp
  rw [h]
  linarith

theorem conj_half : conj (1 / 2 : ℂ) = 1 / 2 := by
  rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring, Complex.conj_ofReal]

/-- `resA (½ − μ̄) = −μ`: `resL (½ − μ̄)` is `1_{u<0} e^{−μu}`. -/
theorem resA_half_sub_conj (μ : ℂ) : TrackG1.resA (1 / 2 - conj μ) = -μ := by
  rw [TrackG1.resA, map_sub, Complex.conj_conj, conj_half]
  ring

/-! ## 2. Eigenvectors are exponentials -/

/-- **Every eigenvector of the surface's Lax–Phillips semigroup is an exponential profile**: if `x ∈ K`, `x ≠ 0` and
`Z(τ)x = e^{μτ}x` for every `τ ≥ 0`, then `Re μ < 0` and `outRep x = C · resL (½ − μ̄) = C 1_{u<0} e^{−μu}` with `C ≠ 0`. -/
theorem eigen_exp {μ : ℂ} {x : En} (hK : x ∈ surface.K) (h0 : x ≠ 0)
    (hx : ∀ τ : ℝ, 0 ≤ τ → surface.Z τ x = cexp (μ * τ) • x) :
    ∃ hμ : μ.re < 0, ∃ C : ℂ, C ≠ 0 ∧ outRep x = C • TrackG1.resL (1 / 2 - conj μ) (half_lt_re_of hμ) := by
  have hf0 : ∀ᵐ u ∂(volume : Measure ℝ), 0 < u → (outRep x : ℝ → ℂ) u = 0 := mem_DmL2.1 (outRep_mem_DmL2 hK)
  -- step 1: `f(u − τ) = e^{μτ} f(u)` for a.e. `u < 0`
  have hshift : ∀ τ : ℝ, 0 ≤ τ → ∀ᵐ u ∂(volume : Measure ℝ),
      u < 0 → (outRep x : ℝ → ℂ) (u - τ) = cexp (μ * τ) * (outRep x : ℝ → ℂ) u := by
    intro τ hτ
    have h1 := outRep_Z hK hτ
    rw [hx τ hτ, map_smul] at h1
    filter_upwards [h1, Lp.coeFn_smul (cexp (μ * τ)) (outRep x)] with u hu hsm hneg
    rw [hsm, Pi.smul_apply, smul_eq_mul, Set.indicator_of_mem (show u ∈ Iio (0 : ℝ) from hneg)] at hu
    exact hu.symm
  -- step 2: the functional equation
  obtain ⟨C, hC⟩ := exists_const_of_shift (Lp.stronglyMeasurable (outRep x)).measurable hshift
  have hCne : C ≠ 0 := by
    rintro rfl
    apply h0
    have hf : outRep x = 0 := by
      refine Lp.eq_zero_iff_ae_eq_zero.2 ?_
      filter_upwards [hC, hf0, TrackB.ae_ne_zero] with u hu1 hu2 hu3
      rcases lt_or_gt_of_ne hu3 with h | h
      · rw [hu1 h, zero_mul]
        rfl
      · rw [hu2 h]
        rfl
    rw [← LinearIsometryEquiv.symm_apply_apply outRep x, hf, map_zero]
  have hμ : μ.re < 0 := re_neg_of_memLp (Lp.memLp (outRep x)) hCne hC
  refine ⟨hμ, C, hCne, ?_⟩
  apply Lp.ext
  filter_upwards [Lp.coeFn_smul C (TrackG1.resL (1 / 2 - conj μ) (half_lt_re_of hμ)),
    TrackG1.coeFn_resL (half_lt_re_of hμ), hC, hf0, TrackB.ae_ne_zero] with u hsm hres hu1 hu2 hu3
  rw [hsm, Pi.smul_apply, hres, smul_eq_mul]
  rcases lt_or_gt_of_ne hu3 with h | h
  · rw [hu1 h, TrackG1.resFun_of_neg _ h, resA_half_sub_conj, neg_mul]
  · rw [hu2 h, TrackG1.resFun_of_nonneg _ h.le, mul_zero]

/-! ## 3. The converse -/

/-- **An exponential profile in `K` is an eigenvector**: if `x ∈ K` and `outRep x = C · resL s₀`, then
`Z(τ)x = e^{−resA s₀ · τ} x` for `τ ≥ 0` (`Z_resVec` is the case `s₀ = 1 − ρ/2`, `C = 1`). -/
theorem Z_of_outRep_eq {s₀ : ℂ} (hs : 1 / 2 < s₀.re) {x : En} (hK : x ∈ surface.K) {C : ℂ}
    (hx : outRep x = C • TrackG1.resL s₀ hs) {τ : ℝ} (hτ : 0 ≤ τ) :
    surface.Z τ x = cexp (-(TrackG1.resA s₀ * τ)) • x := by
  have hC : CompleteSpace surface.K := (Submodule.isClosed_orthogonal _).completeSpace_coe
  have hP : surface.K.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace surface.K
  set c := cexp (-(TrackG1.resA s₀ * τ)) with hc
  have hd : wave τ x - c • x ∈ surface.Dp := by
    rw [TrackG2.surface_Dp, TrackG2.mem_Dp, map_sub, map_smul, TrackF2.outRep_wave, hx, map_smul, smul_comm c C,
      ← smul_sub]
    exact Submodule.smul_mem _ C (TrackG1.shift_resL hs hτ)
  have hDp : surface.Dp ≤ surface.Kᗮ := le_sup_left.trans (Submodule.le_orthogonal_orthogonal _)
  unfold RH.Paths.Scattering.LaxPhillips.Z
  rw [TrackG2.surface_U]
  have e : wave τ x = c • x + (wave τ x - c • x) := by abel
  rw [e, map_add, map_smul, Submodule.starProjection_eq_self_iff.2 hK,
    (Submodule.starProjection_apply_eq_zero_iff surface.K).2 (hDp hd), add_zero]

/-! ## 4. The eigenvalues: exponential profiles in `K` -/

/-- **The exponential vector of rate `μ`**: energy data whose outgoing representation is `1_{u<0} e^{−μu}`. -/
def expVec {μ : ℂ} (hμ : μ.re < 0) : En := outRep.symm (TrackG1.resL (1 / 2 - conj μ) (half_lt_re_of hμ))

theorem outRep_expVec {μ : ℂ} (hμ : μ.re < 0) :
    outRep (expVec hμ) = TrackG1.resL (1 / 2 - conj μ) (half_lt_re_of hμ) :=
  LinearIsometryEquiv.apply_symm_apply _ _

theorem expVec_ne_zero {μ : ℂ} (hμ : μ.re < 0) : expVec hμ ≠ 0 := by
  intro h
  apply TrackG1.resL_ne_zero (half_lt_re_of hμ)
  rw [← outRep_expVec hμ, h, map_zero]

/-- If `μ` is an eigenvalue, its exponential vector lies in `K`. -/
theorem expVec_mem_K_of_isEigen {μ : ℂ} (h : surface.IsEigen μ) : ∃ hμ : μ.re < 0, expVec hμ ∈ surface.K := by
  obtain ⟨x, hK, h0, hx⟩ := h
  obtain ⟨hμ, C, hC, he⟩ := eigen_exp hK h0 hx
  refine ⟨hμ, ?_⟩
  have e : expVec hμ = C⁻¹ • x := by
    rw [expVec, LinearIsometryEquiv.symm_apply_eq, map_smul, he, smul_smul, inv_mul_cancel₀ hC, one_smul]
  rw [e]
  exact Submodule.smul_mem _ _ hK

/-- If the exponential vector of rate `μ` lies in `K`, it is an eigenvector with eigenvalue `μ`. -/
theorem isEigen_of_expVec_mem_K {μ : ℂ} (hμ : μ.re < 0) (hK : expVec hμ ∈ surface.K) : surface.IsEigen μ := by
  refine ⟨expVec hμ, hK, expVec_ne_zero hμ, fun t ht => ?_⟩
  have h1 : outRep (expVec hμ) = (1 : ℂ) • TrackG1.resL (1 / 2 - conj μ) (half_lt_re_of hμ) := by
    rw [outRep_expVec, one_smul]
  rw [Z_of_outRep_eq (half_lt_re_of hμ) hK h1 ht, resA_half_sub_conj, neg_mul, neg_neg]

/-- **The eigenvalues of the surface's Lax–Phillips semigroup are the rates whose exponential profile lies in `K`.** -/
theorem isEigen_iff (μ : ℂ) : surface.IsEigen μ ↔ ∃ hμ : μ.re < 0, expVec hμ ∈ surface.K :=
  ⟨expVec_mem_K_of_isEigen, fun ⟨hμ, hK⟩ => isEigen_of_expVec_mem_K hμ hK⟩

/-- **`expVec ∈ K` in the incoming picture**: `resL (½ − μ̄)` is orthogonal to `scat g` for every `g ∈ L²(−∞, 0]` with
`⟪expL, g⟫ = 0`. -/
theorem expVec_mem_K_iff {μ : ℂ} (hμ : μ.re < 0) :
    expVec hμ ∈ surface.K ↔ ∀ g : L2R, g ∈ DmL2 → ⟪TrackG2.expL, g⟫_ℂ = 0 →
      ⟪TrackG1.resL (1 / 2 - conj μ) (half_lt_re_of hμ), scat g⟫_ℂ = 0 := by
  have key : ∀ g : L2R,
      ⟪inRep (expVec hμ), g⟫_ℂ = ⟪TrackG1.resL (1 / 2 - conj μ) (half_lt_re_of hμ), scat g⟫_ℂ := by
    intro g
    rw [← LinearIsometryEquiv.inner_map_map scat, ← TrackF2.outRep_eq_scat, outRep_expVec]
  rw [TrackG2.surface_mem_K_iff]
  constructor
  · rintro ⟨-, h2⟩ g hg hc
    rw [← key]
    refine Submodule.inner_left_of_mem_orthogonal ?_ h2
    exact Submodule.mem_inf.2 ⟨hg, Submodule.mem_orthogonal_singleton_iff_inner_right.2 hc⟩
  · intro h
    refine ⟨by rw [outRep_expVec]; exact TrackG1.resL_mem_DmL2 _, ?_⟩
    rw [Submodule.mem_orthogonal]
    intro g hg
    rw [Submodule.mem_inf, Submodule.mem_orthogonal_singleton_iff_inner_right] at hg
    rw [← inner_conj_symm, key, h g hg.1 hg.2, map_zero]

/-- **The `⇒` half reduced to one orthogonality**: `μ` is an eigenvalue of the surface's semigroup iff `Re μ < 0` and
`resL (½ − μ̄) ⊥ scat g` for every `g ∈ L²(−∞, 0]` with `⟪expL, g⟫ = 0`. -/
theorem isEigen_iff_orth (μ : ℂ) :
    surface.IsEigen μ ↔ ∃ hμ : μ.re < 0, ∀ g : L2R, g ∈ DmL2 → ⟪TrackG2.expL, g⟫_ℂ = 0 →
      ⟪TrackG1.resL (1 / 2 - conj μ) (half_lt_re_of hμ), scat g⟫_ℂ = 0 := by
  rw [isEigen_iff]
  exact ⟨fun ⟨hμ, hK⟩ => ⟨hμ, (expVec_mem_K_iff hμ).1 hK⟩, fun ⟨hμ, h⟩ => ⟨hμ, (expVec_mem_K_iff hμ).2 h⟩⟩

end RH.WaveSystem.TrackH1
