import Vendor.Whole.Dec30.WaveSystem.TrackL2.Pairing
import Vendor.Whole.Dec30.WaveSystem.TrackE1.Range

/-!
# Track L2 (L6b), module 3: the Eisenstein transform of a function of bounded height is its pairing with `E(·, ½ + it)`

The found table for Track L2 is in `TrackL2/Packet.lean`. Used here by name: Track E1's **`eisTransform`**,
`eisTransformCLM_QcL`, `EL`, `QcL`, `coe_QcL`, `Qv`, `cconst`, `kap`, `eisTL2`, `eisTL2_ae`, `mem_Hc`, **`Hc_orth_cusp`**,
`ae_ne_zero`; Track D1's **`orthogonal_iff_forall`** (`f ∈ cusp ↔ ⟪Ψ_P, f⟫ = 0 for all P`), `oneH`; `WaveSystem.cusp`;
module 2's `pairF`, `Bdd`, **`inner_pkH`**, **`inner_pkH_pseis`**, **`continuousOn_pairF`**; module 1's `LineTest`, `pkH`,
`gC`, `contDiff_gC`, `hasCompactSupport_gC`, `continuous_gmul`; Mathlib **`ContinuousLinearMap.adjoint`**,
`ContinuousLinearMap.adjoint_inner_left`, `Submodule.IsOrtho.inner_eq`, `Submodule.coe_inner`, `L2.inner_def`,
**`IsOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero`**, `LocallyIntegrable.integrable_smul_left_of_hasCompactSupport`.

## The argument

`T = eisTransform : Hc → L²(ℝ)` is an isometry; let `T†` be its adjoint. For a test function `g` on the line (vanishing near
`0`), the wave packet `w = (2π)^{−½} W_g` is in `L²(tile)` (module 1), and for every profile `P`
`⟪Ψ_P, w⟫ = (2π)^{−½} ∫ g conj(½ eisT P) = (8π)^{−½} ∫ conj(eisT P) g = ⟪T(Ψ_P − c_P), g⟫ = ⟪Ψ_P, T† g⟫`
(module 2 and `inner_Es_pseis`; `⟪1, T† g⟫ = 0`). So `w − T† g` is orthogonal to every `Ψ_P`: it is a cusp form. For `x ∈ Hc`,
orthogonal to the cusp forms, `⟪w, x⟫ = ⟪T† g, x⟫ = ⟪g, T x⟫`. If `x` is the class of a bounded `f` of bounded height,
`⟪w, x⟫ = (2π)^{−½} ∫ g(t) pairF f t dt` (Fubini, module 2). Hence `∫ g (T x − (2π)^{−½} pairF f) = 0` for every test
function supported off `0`, and the fundamental lemma gives `T x = (2π)^{−½} pairF f` a.e.

## Here

* `cTwoPi = (2π)^{−½}`, `cTwoPi_half`: `(2π)^{−½}/2 = (8π)^{−½} = kap`.
* `gL T`: the class of `g` in `L²(ℝ)`; `Tadj = eisTransform†`.
* `inner_pseisH_Tadj`: `⟪Ψ_P, T† g⟫ = (8π)^{−½} ∫ conj(eisT P) g`.
* **`packet_sub_Tadj_mem_cusp`**: `(2π)^{−½} W_g − T† g ∈ cusp`.
* **`integral_g_eisTransform`**: `∫ g(t) (T x)(t) dt = (2π)^{−½} ∫ g(t) pairF f t dt` for `x ∈ Hc`, `x = [f]`.
* **`eisTransform_ae_pairF`**: **`T x = (2π)^{−½} pairF f` a.e.**, for every `x ∈ Hc` that is the class of a bounded function of
  bounded height.

**What it teaches.** The abstract isometry of the continuous subspace onto the line (built by density from the
pseudo-Eisenstein series) is, on compactly supported functions, the concrete pairing with the Eisenstein series: the
generalised eigenfunctions `E(·, ½ + it)` are the kernel of the transform. What makes it work is that a band-limited packet of
Eisenstein series is square-integrable and differs from `T†` of its band only by a cusp form, which a vector of `Hc` does not
see.
-/

set_option autoImplicit false

noncomputable section

namespace RH.WaveSystem.TrackL2

open Complex MeasureTheory Set Filter Topology
open UpperHalfPlane hiding I
open scoped ComplexConjugate Real ContDiff ENNReal InnerProductSpace
open RH.BilliardBound (tile H inner_eq)
open RH.WaveSystem (Profile eisT hhat cusp)
open RH.WaveSystem.TrackD1 (pseis pseisH oneH)
open RH.WaveSystem.TrackE1 (Hc L2)

/-- **The constant `(2π)^{−½}`** of the transform, as a pairing with `E(·, ½ + it)`. -/
def cTwoPi : ℂ := ((Real.sqrt (2 * π))⁻¹ : ℝ)

theorem conj_cTwoPi : conj cTwoPi = cTwoPi := Complex.conj_ofReal _

theorem sqrt_eight_pi : Real.sqrt (8 * π) = 2 * Real.sqrt (2 * π) := by
  rw [show 8 * π = 2 ^ 2 * (2 * π) by ring, Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]

/-- **`(2π)^{−½}/2 = (8π)^{−½}`.** -/
theorem cTwoPi_half : cTwoPi * (1 / 2) = TrackE1.kap := by
  rw [cTwoPi, TrackE1.kap, sqrt_eight_pi]
  push_cast
  have h : (Real.sqrt (2 * π) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 (by positivity)).ne'
  field_simp

theorem memLp_gC (T : LineTest) : MemLp (gC T) 2 (volume : Measure ℝ) :=
  (contDiff_gC T).continuous.memLp_of_hasCompactSupport (hasCompactSupport_gC T)

/-- The class of the test function in `L²(ℝ)`. -/
def gL (T : LineTest) : L2 := (memLp_gC T).toLp (gC T)

theorem gL_ae (T : LineTest) : (gL T : ℝ → ℂ) =ᵐ[volume] gC T := (memLp_gC T).coeFn_toLp

/-- **The adjoint of the Eisenstein transform.** -/
def Tadj : L2 →L[ℂ] Hc := ContinuousLinearMap.adjoint TrackE1.eisTransform.toContinuousLinearMap

theorem inner_Tadj (y : L2) (x : Hc) : inner ℂ (Tadj y) x = inner ℂ y (TrackE1.eisTransform x) :=
  ContinuousLinearMap.adjoint_inner_left _ x y

theorem inner_gL (T : LineTest) (F : L2) : inner ℂ (gL T) F = ∫ t, (T.g t : ℂ) * F t := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [gL_ae T] with t ht
  rw [ht, RCLike.inner_apply, gC, Complex.conj_ofReal, mul_comm]

theorem inner_L2_gL (T : LineTest) (F : L2) : inner ℂ F (gL T) = ∫ t, conj (F t) * (T.g t : ℂ) := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [gL_ae T] with t ht
  rw [ht, RCLike.inner_apply, gC, mul_comm]

/-- **`⟪Ψ_P, T† g⟫ = (8π)^{−½} ∫ conj(eisT P) g`.** -/
theorem inner_pseisH_Tadj (T : LineTest) (P : Profile) :
    inner ℂ (pseisH P) ((Tadj (gL T) : Hc) : H) = TrackE1.kap * ∫ t, conj (eisT P t) * (T.g t : ℂ) := by
  have hdec : pseisH P = TrackE1.Qv P + TrackE1.cconst P • oneH := by
    rw [TrackE1.Qv, sub_add_cancel]
  have h1 : inner ℂ oneH ((Tadj (gL T) : Hc) : H) = 0 := (TrackE1.mem_Hc.1 (Tadj (gL T)).2).2
  have h2 : inner ℂ (TrackE1.Qv P) ((Tadj (gL T) : Hc) : H) = inner ℂ (TrackE1.QcL P) (Tadj (gL T)) := by
    rw [Submodule.coe_inner, TrackE1.coe_QcL]
  have h3 : inner ℂ (TrackE1.QcL P) (Tadj (gL T)) = inner ℂ (TrackE1.eisTransform (TrackE1.QcL P)) (gL T) := by
    rw [← inner_conj_symm (TrackE1.QcL P) (Tadj (gL T)), inner_Tadj, inner_conj_symm]
  have h4 : TrackE1.eisTransform (TrackE1.QcL P) = TrackE1.kap • TrackE1.eisTL2 P := by
    rw [TrackE1.eisTransform_apply, TrackE1.eisTransformCLM_QcL]
    rfl
  have h5 : inner ℂ (TrackE1.eisTL2 P) (gL T) = ∫ t, conj (eisT P t) * (T.g t : ℂ) := by
    rw [inner_L2_gL]
    refine integral_congr_ae ?_
    filter_upwards [TrackE1.eisTL2_ae P] with t ht
    rw [ht]
  have hk : conj TrackE1.kap = TrackE1.kap := Complex.conj_ofReal _
  rw [hdec, inner_add_left, inner_smul_left, h1, mul_zero, add_zero, h2, h3, h4, inner_smul_left, hk, h5]

/-- **`(2π)^{−½} W_g − T† g` is a cusp form.** -/
theorem packet_sub_Tadj_mem_cusp (T : LineTest) : cTwoPi • pkH T - ((Tadj (gL T) : Hc) : H) ∈ cusp := by
  rw [cusp, RH.WaveSystem.TrackD1.orthogonal_iff_forall]
  intro P
  rw [inner_sub_right, inner_smul_right, inner_pseisH_Tadj, ← inner_conj_symm, inner_pkH_pseis, ← integral_conj,
    ← cTwoPi_half, sub_eq_zero, ← integral_const_mul, ← integral_const_mul]
  congr 1
  funext t
  rw [map_mul, map_mul, Complex.conj_ofReal]
  simp only [map_div₀, map_one, map_ofNat]
  ring

/-- **`∫ g(t) (T x)(t) dt = (2π)^{−½} ∫ g(t) pairF f t dt`** for `x ∈ Hc` the class of a bounded `f` of bounded height. -/
theorem integral_g_eisTransform (T : LineTest) (x : Hc) {f : ℍ → ℂ}
    (hx : ((x : H) : ℍ → ℂ) =ᵐ[(volume : Measure ℍ).restrict tile] f) {C Y : ℝ} (hf : Bdd f C Y) :
    ∫ t, (T.g t : ℂ) * TrackE1.eisTransform x t = cTwoPi * ∫ t, (T.g t : ℂ) * pairF f t := by
  have hcusp := packet_sub_Tadj_mem_cusp T
  have h0 : inner ℂ ((x : Hc) : H) (cTwoPi • pkH T - ((Tadj (gL T) : Hc) : H)) = 0 :=
    TrackE1.Hc_orth_cusp.inner_eq x.2 hcusp
  rw [inner_sub_right, sub_eq_zero] at h0
  have h1 : inner ℂ (cTwoPi • pkH T) (x : H) = inner ℂ ((Tadj (gL T) : Hc) : H) (x : H) := by
    rw [← inner_conj_symm, h0, inner_conj_symm]
  rw [inner_smul_left, conj_cTwoPi, inner_pkH T hx hf, ← Submodule.coe_inner, inner_Tadj, inner_gL] at h1
  exact h1.symm

/-- **The Eisenstein transform of a function of bounded height is its pairing with the Eisenstein series**:
for `x ∈ Hc` the class of a function `f` bounded on the tile and zero high in the cusp,
`(eisTransform x)(t) = (2π)^{−½} ∫_tile conj E(z, ½ + it) f(z) dμ(z)` for almost every `t`. -/
theorem eisTransform_ae_pairF (x : Hc) {f : ℍ → ℂ}
    (hx : ((x : H) : ℍ → ℂ) =ᵐ[(volume : Measure ℍ).restrict tile] f) {C Y : ℝ} (hf : Bdd f C Y) :
    (TrackE1.eisTransform x : ℝ → ℂ) =ᵐ[volume] fun t => cTwoPi * pairF f t := by
  set G : ℝ → ℂ := fun t => (TrackE1.eisTransform x : ℝ → ℂ) t - cTwoPi * pairF f t with hG
  have hU : IsOpen ({t : ℝ | t ≠ 0}) := isOpen_compl_singleton
  have hloc : LocallyIntegrableOn G {t : ℝ | t ≠ 0} volume := by
    have h1 : LocallyIntegrableOn (TrackE1.eisTransform x : ℝ → ℂ) {t : ℝ | t ≠ 0} volume :=
      ((Lp.memLp (TrackE1.eisTransform x)).locallyIntegrable (by norm_num)).locallyIntegrableOn _
    have h2 : LocallyIntegrableOn (fun t => cTwoPi * pairF f t) {t : ℝ | t ≠ 0} volume :=
      (continuousOn_const.mul (continuousOn_pairF hf)).locallyIntegrableOn hU.measurableSet
    exact h1.sub h2
  have h0 : ∀ g : ℝ → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g → tsupport g ⊆ {t : ℝ | t ≠ 0} →
      ∫ t, g t • G t = 0 := by
    intro g hg hc hs
    set T : LineTest := ⟨g, hg, hc, hs⟩
    have key := integral_g_eisTransform T x hx hf
    have i1 : Integrable fun t => (T.g t : ℂ) * TrackE1.eisTransform x t := by
      have := ((Lp.memLp (TrackE1.eisTransform x)).locallyIntegrable (by norm_num)).integrable_smul_left_of_hasCompactSupport
        hg.continuous hc
      refine this.congr (ae_of_all _ fun t => ?_)
      simp only [Complex.real_smul]
      rfl
    have i2 : Integrable fun t => (T.g t : ℂ) * pairF f t := integrable_gmul T (continuousOn_pairF hf)
    have e : ∀ t, g t • G t = (T.g t : ℂ) * TrackE1.eisTransform x t - cTwoPi * ((T.g t : ℂ) * pairF f t) := by
      intro t
      simp only [hG, Complex.real_smul]
      ring
    simp_rw [e]
    rw [integral_sub i1 (i2.const_mul _), integral_const_mul, key, sub_self]
  have h1 := hU.ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc h0
  filter_upwards [h1, TrackE1.ae_ne_zero] with t ht ht0
  exact sub_eq_zero.1 (ht ht0)

end RH.WaveSystem.TrackL2
