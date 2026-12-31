import Vendor.Whole.Dec30.WaveSystem.TrackC2.Realisation
import Vendor.Whole.Dec30.WaveSystem.HalfPoint

/-!
# Track L3, module 1: one bound for the truncated Eisenstein series over a compact set of parameters

Wave plan `dag/plans/2026-12-30_wave_system.md`, section "L6: Selberg's even count", step 3 (L6c). Tom, 2026-12-30: "Build it:
Truncated Laplacian on the even sector, box bracketing, minus φ's winding: infinitely many even cusp forms".

## Found-table (Track L3 as a whole; searched before any Lean)

Searched with `rg --no-ignore` over `Vendor Theorems Definitions Ports intake .lake/ym_gap` by the objects: `truncEis`,
`lamT`, `ms_abstract`, `msKernel`, `MaassSelbergRealisation`, `ms_line_nonneg`, `logDeriv phi`, `logDeriv Lam`,
`deriv phi`, `phi_differentiableAt_line`, `normSq_phi_line`, `msKernel_diag`, `continuousOn_eisStar_all`, `cusp_bound_eis`,
`completedRiemannZeta_residue_one`, `logDeriv riemannZeta (σ + T * I)`, `reZeroSet`, `backlund`, `vertical_two`,
`exists_goodHeight`, `zeta_logDeriv_partial_fraction`, `norm_logDeriv_GammaR_le`, `digamma`, `logDeriv_Lam_eq`,
`logDeriv_Lam_conj`, `Orthonormal.sum_inner_products_le`, `integral_boundary_rect`.

| file | name | statement | how used |
|---|---|---|---|
| `TrackC2/Truncation.lean` | `lamT`, `lamT_of_le`, `lamT_of_lt`, `dens`, `integrableOn_dens`, `integrableOn_inv_sq`, `sqrt_mul_exp_le_one`, `aestronglyMeasurable_lamT` | `Λ^T F = F − a(y)1_{y>T}`; `y⁻² Λ^T F conj Λ^T G` integrable on the table | modules 1, 2 |
| `TrackC2/MSAbstract.lean` | **`ms_abstract`** | `(λ − μ̄) ∫_table y⁻² Λ^T F conj Λ^T G = −½ wr(T)` | module 2: the diagonal off the line |
| `TrackC2/MSKernel.lean` | **`wr_ctE`** | `−½ wr = (s(1−s) − conj(t(1−t)))·½ msKernel T s t` | module 2 |
| `TrackC2/EisWave.lean` | **`wave_Es`**, `ctE`, `ctE'` | `E(·, s)` is a wave of the table off `0, ½, 1` when `Λ(2s) ≠ 0` | modules 1, 2: on and right of the line |
| `TrackC2/Realisation.lean` | `truncC`, `truncC_pt`, `truncC_coe`, **`memLp_truncC`**, `mem_table_of_tile`, `inner_truncEis` | `Λ^T E(·, s) ∈ L²(tile)`; its Gram kernel is `½ msKernel` | module 2 (the vector on the line), module 5 |
| `WaveSystem/HalfPoint.lean` | **`continuousOn_eisStar_all`** | `(z, s) ↦ E*(z, s)` continuous on `ℍ × (ℂ \ {0, 1})`, `s = ½` included | here |
| `WaveSystem/TrackA/CuspDecay.lean` | **`cusp_bound_eis`** | `‖E − y^s − φ y^{1−s}‖ ≤ C √y e^{−2πy}/‖Λ(2s)‖`, `C` uniform on vertical strips | here |
| `WaveSystem/EisensteinLine.lean` | `eisCont`, **`completedZeta_ne_zero_of_one_le_re`** | `E = E*/Λ(2s)`; `Λ(w) ≠ 0` on `Re w ≥ 1` | here |
| `Definitions/Def_RH_Rung_EisensteinRung.lean` | `msKernel` | the Maass–Selberg kernel of `PSL₂(ℤ)` | module 2 |
| `Vendor/Nov07/EisensteinRung.lean` | **`msKernel_diag_vendored`**, **`phi_differentiableAt_line_vendored`**, `normSq_phi_line_vendored`, `ms_line_nonneg_vendored` | the diagonal at `σ + ir`; `φ` holomorphic on the line off `½`; `|φ| = 1` there; the `σ → ½⁺` limit as an inequality | module 2: the same limit as an equality |
| `Theorems/Thm_RH_TriangleGeometric_Scattering_logDeriv_phi_half_eq_re.lean` | **`logDeriv_phi_half_eq_re`** | `φ′/φ(½ + ir) = −4 Re Λ′/Λ(1 + 2ir)` | modules 2, 3 |
| `Theorems/Thm_RH_TriangleGeometric_Scattering_logDeriv_Lam_eq.lean` | **`logDeriv_Lam_eq`** | `Λ′/Λ = Γℝ′/Γℝ + ζ′/ζ` on `Re ≥ 1` off `1` | module 3 |
| `Vendor/Nov03/TriangleGeometricScattering.lean` | `logDeriv_Lam_conj_vendored`, `Lam_conj_vendored`, `differentiableAt_Lam_vendored` | `Λ′/Λ(s̄) = conj Λ′/Λ(s)` | module 4 (evenness in `t`) |
| `Vendor/P2M/Theorems/Thm_Zeta23_WeilEF_norm_logDeriv_GammaR_le.lean` | **`Zeta23.WeilEF.norm_logDeriv_GammaR_le`** | `‖Γℝ′/Γℝ(σ + it)‖ ≤ C log(2 + |t|)`, `½ ≤ σ ≤ 3/2` (digamma growth) | module 3: the Gamma part, `≪ T log T` |
| `Vendor/P2M/Theorems/Thm_Zeta23_RvM_im_integral_logDeriv_le_aux.lean` | **`Zeta23.RvM.im_integral_logDeriv_le_aux`** | `|Im ∫_u^v ζ′/ζ(σ + iT) dσ| ≤ 2π(#zeros of Re ζ in (u, v) + 1)` (Backlund) | module 3: the top edge |
| `Vendor/P2M/Theorems/Thm_Zeta23_RvM_reZeroSet_card_le_of_growth.lean`, `…zeta_growth_right_at.lean` | **`reZeroSet_card_le_of_growth`**, **`zeta_growth_right_at`** | `#{σ ∈ [½, 2] : Re ζ(σ + iT) = 0} ≪ log T` (Jensen) | module 3 |
| `Vendor/P2M/Theorems/Thm_Zeta23_RvM_vertical_two.lean` | **`Zeta23.RvM.vertical_two`** | `|Im ∫ ζ′/ζ(2 + it) i dt| ≤ π` | module 3: the right edge |
| `Vendor/P2M/Theorems/Thm_Zeta23_RvM_exists_goodHeight.lean` | **`Zeta23.RvM.exists_goodHeight`** | a height in every `[a, a + 1]` with no nontrivial zero | module 3 |
| `Vendor/P2M/Theorems/Thm_Zeta23_WeilEF_zeta_logDeriv_partial_fraction.lean` | **`Zeta23.WeilEF.zeta_logDeriv_partial_fraction`** | `ζ′/ζ(s) = Σ_{ρ near} m_ρ/(s − ρ) + O(log t)` near `2 + it` | module 3: `Re ζ′/ζ(1 + it) ≥ −C log t` |
| `Vendor/P2M/Sol/S_Zeta23_RvM_backlund_horizontal_of_count.lean` | `backlund_horizontal` | Backlund on `[½, 2]`, good heights only | read: the segment `[1, 2]` has no zeros, and the good-height step is replaced by the lower bound above |
| Mathlib | `completedRiemannZeta_residue_one`, `differentiableAt_completedZeta`, `integral_boundary_rect_eq_zero_of_differentiableOn`, `tendsto_integral_filter_of_dominated_convergence`, `Orthonormal.sum_inner_products_le`, `riemannZeta_ne_zero_of_one_le_re` | | modules 1 to 5 |

**Not found anywhere** (all folders, by every name and formula above): `‖Λ^T E(·, ½ + it)‖²` on the critical line as an
equality; the vector `Λ^T E(·, ½ + it)` in `L²(tile)` (`truncEis` is `0` on the line); any bound uniform in `s` for `Λ^T E`;
`∫ Re Λ′/Λ(1 + it) dt` or the winding of `φ` along the line; Bessel against truncated Eisenstein series. The new work is the
join.

## Here (module 1)

* `continuousOn_ofComplex_pt`: `p ↦ ofComplex(p₁ + i p₂)` is continuous on `p₂ > 0`.
* `bound_eisStar`: `E*` is bounded on (the box `[0, ½] × [½, a]`) × (any compact set of `s` avoiding `0, 1`).
* `invLam`, **`continuousOn_invLam`**: `s ↦ Λ(2s)⁻¹` (`0` at `½`, where `Λ(2s)` has its pole) is continuous on `Re s ≥ ½`;
  `bound_invLam`.
* `wave_half_le`: `E(·, s)` is a wave of the table for `Re s ≥ ½`, `s ≠ ½, 1`.
* **`uniform_lamT`**: for a compact `S ⊆ {½ ≤ Re s ≤ 1}` with `1 ∉ S` and `a ≥ 1` there is one `B` with
  `‖Λ^a E(·, s)‖ ≤ B` on the table for every `s ∈ S \ {½}`.

**What it teaches.** The only places where the truncated Eisenstein series can blow up in `s` are the poles of `1/Λ(2s)`
and of `E*`; on `Re s ≥ ½` neither occurs, and at the centre `½` the pole of `Λ(2s)` makes `E = E*/Λ(2s)` vanish rather
than blow up. So `Λ^a E(·, s)` is bounded uniformly on compact sets reaching the line, `½` included: the line is not a
boundary for the truncated series.
-/

set_option autoImplicit false

noncomputable section

namespace RH.WaveSystem.TrackL3

open Complex MeasureTheory Set Filter
open UpperHalfPlane hiding I
open scoped Topology Real ComplexConjugate
open RH.BilliardBound (table)
open RH.WaveSystem.TrackC2 (Es ctE ctE' lamT lamT_of_le lamT_of_lt Wave wave_Es fv)
open RH.Paths.Scattering (eisStar)

/-! ## 1. The point `p₁ + i p₂` of the half plane -/

theorem continuousOn_ofComplex_pt :
    ContinuousOn (fun p : ℝ × ℝ => ofComplex ((p.1 : ℂ) + p.2 * I)) {p | 0 < p.2} := by
  rw [continuousOn_iff_continuous_domRestrict, UpperHalfPlane.isOpenEmbedding_coe.isInducing.continuous_iff]
  have e : ∀ q : {p : ℝ × ℝ | 0 < p.2},
      (UpperHalfPlane.coe ∘ ({p : ℝ × ℝ | 0 < p.2}.domRestrict fun p : ℝ × ℝ => ofComplex ((p.1 : ℂ) + p.2 * I))) q =
        (q.1.1 : ℂ) + q.1.2 * I := by
    intro q
    have hq : 0 < q.1.2 := q.2
    simp only [Function.comp_apply, Set.domRestrict_apply]
    rw [ofComplex_apply_of_im_pos (by simpa using hq)]
  rw [funext e]
  fun_prop

theorem ofComplex_pt {p : ℝ × ℝ} (hp : 0 < p.2) :
    ofComplex ((p.1 : ℂ) + p.2 * I) = ⟨(p.1 : ℂ) + p.2 * I, by simpa using hp⟩ :=
  ofComplex_apply_of_im_pos _

/-! ## 2. `E*` on a compact set of points and parameters -/

theorem bound_eisStar {S : Set ℂ} (hS : IsCompact S) (hS01 : S ⊆ ({0, 1} : Set ℂ)ᶜ) (a : ℝ) :
    ∃ M : ℝ, ∀ p ∈ Icc (0 : ℝ) (1 / 2) ×ˢ Icc (1 / 2 : ℝ) a, ∀ s ∈ S,
      ‖eisStar (ofComplex ((p.1 : ℂ) + p.2 * I)) s‖ ≤ M := by
  have hK : IsCompact ((Icc (0 : ℝ) (1 / 2) ×ˢ Icc (1 / 2 : ℝ) a) ×ˢ S) :=
    (isCompact_Icc.prod isCompact_Icc).prod hS
  have hc : ContinuousOn (fun q : (ℝ × ℝ) × ℂ => eisStar (ofComplex ((q.1.1 : ℂ) + q.1.2 * I)) q.2)
      ((Icc (0 : ℝ) (1 / 2) ×ˢ Icc (1 / 2 : ℝ) a) ×ˢ S) := by
    have h1 : ContinuousOn (fun q : (ℝ × ℝ) × ℂ => (ofComplex ((q.1.1 : ℂ) + q.1.2 * I), q.2))
        ((Icc (0 : ℝ) (1 / 2) ×ˢ Icc (1 / 2 : ℝ) a) ×ˢ S) := by
      refine ContinuousOn.prodMk ?_ continuous_snd.continuousOn
      refine continuousOn_ofComplex_pt.comp continuous_fst.continuousOn fun q hq => ?_
      show 0 < q.1.2
      have := hq.1.2.1
      linarith
    have hm : MapsTo (fun q : (ℝ × ℝ) × ℂ => (ofComplex ((q.1.1 : ℂ) + q.1.2 * I), q.2))
        ((Icc (0 : ℝ) (1 / 2) ×ˢ Icc (1 / 2 : ℝ) a) ×ˢ S) (univ ×ˢ ({0, 1} : Set ℂ)ᶜ) :=
      fun q hq => ⟨mem_univ _, hS01 hq.2⟩
    have h2 := RH.WaveSystem.continuousOn_eisStar_all.comp h1 hm
    refine h2.congr fun q _ => ?_
    rfl
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hc
  exact ⟨M, fun p hp s hs => hM (p, s) ⟨hp, hs⟩⟩

/-! ## 3. `Λ(2s)⁻¹` on `Re s ≥ ½` -/

open Classical in
/-- `Λ(2s)⁻¹`, set to its limit `0` at the pole `s = ½`. -/
def invLam (s : ℂ) : ℂ := if s = 1 / 2 then 0 else (completedRiemannZeta (2 * s))⁻¹

theorem two_mul_ne_zero_one {s : ℂ} (hre : 1 / 2 ≤ s.re) (h12 : s ≠ 1 / 2) : 2 * s ≠ 0 ∧ 2 * s ≠ 1 := by
  refine ⟨fun h => ?_, fun h => h12 ?_⟩
  · have := congrArg Complex.re h
    simp at this
    linarith
  · linear_combination h / 2

theorem completedZeta_two_mul_ne_zero {s : ℂ} (hre : 1 / 2 ≤ s.re) : completedRiemannZeta (2 * s) ≠ 0 :=
  RH.WaveSystem.completedZeta_ne_zero_of_one_le_re (by simp; linarith)

theorem tendsto_invLam_half : Tendsto invLam (𝓝[≠] (1 / 2 : ℂ)) (𝓝 0) := by
  have h2 : Tendsto (fun s : ℂ => 2 * s) (𝓝[≠] (1 / 2 : ℂ)) (𝓝[≠] 1) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have : Tendsto (fun s : ℂ => 2 * s) (𝓝 (1 / 2 : ℂ)) (𝓝 (2 * (1 / 2))) :=
        (continuous_const.mul continuous_id).tendsto _
      rw [show (2 : ℂ) * (1 / 2) = 1 by norm_num] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with s hs
      intro h
      have h' : 2 * s = 1 := h
      exact hs (show s = 1 / 2 by linear_combination h' / 2)
  have hres := (completedRiemannZeta_residue_one.comp h2).inv₀ one_ne_zero
  have hlin : Tendsto (fun s : ℂ => 2 * s - 1) (𝓝[≠] (1 / 2 : ℂ)) (𝓝 0) := by
    have : Tendsto (fun s : ℂ => 2 * s - 1) (𝓝 (1 / 2 : ℂ)) (𝓝 (2 * (1 / 2) - 1)) :=
      ((continuous_const.mul continuous_id).sub continuous_const).tendsto _
    rw [show (2 : ℂ) * (1 / 2) - 1 = 0 by norm_num] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hprod := hlin.mul hres
  rw [zero_mul] at hprod
  refine hprod.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs' : s ≠ 1 / 2 := hs
  simp only [Function.comp_apply, invLam, if_neg hs', mul_inv]
  have h0 : 2 * s - 1 ≠ 0 := fun h => hs' (by linear_combination h / 2)
  field_simp

/-- **`s ↦ Λ(2s)⁻¹` is continuous on `Re s ≥ ½`**, through the pole of `Λ(2s)` at `½`. -/
theorem continuousOn_invLam : ContinuousOn invLam {s : ℂ | 1 / 2 ≤ s.re} := by
  intro s hs
  by_cases h : s = 1 / 2
  · subst h
    refine ContinuousAt.continuousWithinAt ?_
    rw [← continuousWithinAt_compl_self, ContinuousWithinAt, show invLam (1 / 2) = 0 by simp [invLam]]
    exact tendsto_invLam_half
  · refine ContinuousAt.continuousWithinAt ?_
    have hs' : 1 / 2 ≤ s.re := hs
    obtain ⟨h0, h1⟩ := two_mul_ne_zero_one hs' h
    have hc : ContinuousAt (fun w : ℂ => (completedRiemannZeta (2 * w))⁻¹) s := by
      refine ContinuousAt.inv₀ ?_ (completedZeta_two_mul_ne_zero hs')
      exact (differentiableAt_completedZeta h0 h1).continuousAt.comp
        (continuous_const.mul continuous_id).continuousAt
    refine hc.congr ?_
    filter_upwards [eventually_ne_nhds h] with w hw
    show _ = invLam w
    rw [invLam, if_neg hw]

theorem bound_invLam {S : Set ℂ} (hS : IsCompact S) (hre : ∀ s ∈ S, 1 / 2 ≤ s.re) :
    ∃ M : ℝ, ∀ s ∈ S, s ≠ 1 / 2 → ‖(completedRiemannZeta (2 * s))⁻¹‖ ≤ M := by
  obtain ⟨M, hM⟩ := hS.exists_bound_of_continuousOn (continuousOn_invLam.mono fun s hs => hre s hs)
  refine ⟨M, fun s hs h => ?_⟩
  have := hM s hs
  rwa [invLam, if_neg h] at this

/-! ## 4. The waves on and right of the line, and the uniform bound -/

/-- **`E(·, s)` is a wave of the table for `Re s ≥ ½`, `s ≠ ½, 1`.** -/
theorem wave_half_le {s : ℂ} (hre : 1 / 2 ≤ s.re) (h12 : s ≠ 1 / 2) (h1 : s ≠ 1) :
    Wave (Es s) (s * (1 - s)) (ctE s) (ctE' s) := by
  refine wave_Es (fun h => ?_) h12 h1 (completedZeta_two_mul_ne_zero hre)
  rw [h, Complex.zero_re] at hre
  linarith

theorem fv_Es (s : ℂ) (p : ℝ × ℝ) :
    fv (Es s) p = eisStar (ofComplex ((p.1 : ℂ) + p.2 * I)) s * (completedRiemannZeta (2 * s))⁻¹ := by
  simp only [fv, Es, RH.WaveSystem.eisCont, div_eq_mul_inv]

theorem mem_box_of_table {p : ℝ × ℝ} (hp : p ∈ table) {a : ℝ} (h : p.2 ≤ a) :
    p ∈ Icc (0 : ℝ) (1 / 2) ×ˢ Icc (1 / 2 : ℝ) a := by
  obtain ⟨h1, h2, h3, h4⟩ := hp
  refine ⟨⟨h1.le, h2.le⟩, ?_, h⟩
  nlinarith

/-- **One bound for `Λ^a E(·, s)` on the table, uniform over a compact set of `s` on and right of the line.** -/
theorem uniform_lamT {S : Set ℂ} (hS : IsCompact S) (hre : ∀ s ∈ S, 1 / 2 ≤ s.re ∧ s.re ≤ 1) (h1 : (1 : ℂ) ∉ S)
    {a : ℝ} (ha : 1 ≤ a) :
    ∃ B : ℝ, ∀ s ∈ S, s ≠ 1 / 2 → ∀ p ∈ table, ‖lamT a (Es s) (ctE s) p‖ ≤ B := by
  have hS01 : S ⊆ ({0, 1} : Set ℂ)ᶜ := by
    intro s hs hmem
    rcases hmem with h | h
    · have := (hre s hs).1
      rw [h, Complex.zero_re] at this
      linarith
    · exact h1 (h ▸ hs)
  obtain ⟨M₁, hM₁⟩ := bound_eisStar hS hS01 a
  obtain ⟨M₂, hM₂⟩ := bound_invLam hS fun s hs => (hre s hs).1
  obtain ⟨C, hC0, hC⟩ := RH.WaveSystem.TrackA.cusp_bound_eis (1 / 2) 1
  refine ⟨max (M₁ * M₂) (C * M₂), fun s hs hs12 p hp => ?_⟩
  have hs0 : s ≠ 0 := fun h => hS01 hs (by simp [h])
  have hs1 : s ≠ 1 := fun h => h1 (h ▸ hs)
  have hΛ := completedZeta_two_mul_ne_zero (hre s hs).1
  have hinv : ‖(completedRiemannZeta (2 * s))⁻¹‖ ≤ M₂ := hM₂ s hs hs12
  have hM₂0 : 0 ≤ M₂ := le_trans (norm_nonneg _) hinv
  have hp2 : 0 < p.2 := hp.2.2.1
  rcases le_or_gt p.2 a with h | h
  · rw [lamT_of_le h, fv_Es, norm_mul]
    have hb := mem_box_of_table hp h
    have hE := hM₁ p hb s hs
    calc _ ≤ M₁ * M₂ := mul_le_mul hE hinv (norm_nonneg _) (le_trans (norm_nonneg _) hE)
      _ ≤ _ := le_max_left _ _
  · rw [lamT_of_lt h]
    have hz := ofComplex_pt hp2
    set z : ℍ := ⟨(p.1 : ℂ) + p.2 * I, by simpa using hp2⟩ with hzdef
    have hzim : z.im = p.2 := by simp [hzdef, UpperHalfPlane.im]
    have hcb := hC z (by rw [hzim]; linarith) s (hre s hs).1 (hre s hs).2 hs0 hs12 hs1 hΛ
    rw [hzim] at hcb
    have e : fv (Es s) p - ctE s p.2 = eisStar z s / completedRiemannZeta (2 * s) -
        ((p.2 : ℂ) ^ s + RH.Paths.Scattering.phi s * (p.2 : ℂ) ^ (1 - s)) := by
      rw [fv_Es, hz, div_eq_mul_inv]
      rfl
    rw [e]
    have hy1 : 1 ≤ p.2 := by linarith
    calc _ ≤ C * Real.sqrt p.2 * Real.exp (-(2 * π) * p.2) / ‖completedRiemannZeta (2 * s)‖ := hcb
      _ = C * (Real.sqrt p.2 * Real.exp (-(2 * π) * p.2)) * ‖(completedRiemannZeta (2 * s))⁻¹‖ := by
          rw [norm_inv]; ring
      _ ≤ C * 1 * M₂ := by
          gcongr
          exact RH.WaveSystem.TrackC2.sqrt_mul_exp_le_one hy1
      _ = C * M₂ := by ring
      _ ≤ _ := le_max_right _ _

end RH.WaveSystem.TrackL3
