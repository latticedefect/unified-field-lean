import Vendor.Whole.Dec30.WaveSystem.TrackH2.ScatRes

/-!
# Wave system, the `⇒` half, Track H2, module 3: the Gram matrix of the exponentials, and `φ(s₀) = 0`

**Tree hits used by name** (found-table in module 1).
* `TrackG1/ExpRes.lean`: `resL`, `resA`, `resFun`, `resFun_of_neg`, `resFun_of_nonneg`, `coeFn_resL`, `resL_mem_DmL2`,
  `conj_resA`, **`integral_exp_Iio`** (`∫_{u<0} e^{bu} du = b⁻¹`, `Re b > 0`).
* `TrackG1/ExpL.lean`: `expL`, `expFun_of_neg`, `expFun_of_nonneg`, `coeFn_expL`, `expL_mem_DmL2`.
* `TrackB/HalfLine.lean`: `DmL2` (a submodule: `sub_mem`, `smul_mem`); `inner_expL2` read (pairing with one exponential;
  the Gram matrix is not in the tree).
* Module 2: **`inner_resL_scat_eq`**.

**Here.**
* **`inner_resL_resL`**: `⟪resL a, resL b⟫ = (a + b̄ − 1)⁻¹` for `Re a, Re b > ½`, a Cauchy matrix.
* **`resL_one`**: `resL 1 = expL`: the constraint vector is the exponential of the pole `s₀ = 1`.
* `gT = resL 2 − ½ expL`: **`gT_mem`** (`gT ∈ L²(−∞, 0]`), **`inner_expL_gT`** (`⟪expL, gT⟫ = ½ − ½ = 0`),
  **`inner_resL_gT`**: `⟪resL s₀, gT⟫ = (s₀ − 1)/(2 s₀ (s₀ + 1))`, nonzero exactly for `s₀ ≠ 1`.
* **`exists_g_ne`**: for `Re s₀ > ½`, `s₀ ≠ 1` there is admissible `g` with `⟪resL s₀, g⟫ ≠ 0`, and one `g` (`gT`) serves every
  `s₀ ≠ 1` at once.
* **`phiT_eq_zero_of_orth`**, `phi_eq_zero_of_orth`: if `⟪resL s₀, scat g⟫ = 0` for every admissible `g` and `s₀ ≠ 1`, then
  `φ(s₀) = 0`; **`orth_iff_phiT_eq_zero`**: for `Re s₀ > ½`, `s₀ ≠ 1`, the orthogonality holds exactly when `φ(s₀) = 0`.

The brief's Hilbert-space route (`resL s₀ ⊥ DmL2 ∩ expLᗮ` forces `resL s₀ ∈ ℂ expL`) is replaced by the explicit vector:
`⟪resL s₀, resL w̄ − w⁻¹ expL⟫ = (s₀ − 1)(w − 1)/(w s₀ (s₀ + w − 1))`, here with `w = 2`.

**What is not here.** The point `s₀ = 1` (module 4).
-/

set_option autoImplicit false

noncomputable section

namespace RH.WaveSystem.TrackH2

open MeasureTheory Set Filter Complex
open scoped Topology Real ComplexConjugate InnerProductSpace

open RH.WaveSystem.TrackB (L2R DmL2)
open RH.WaveSystem.TrackF2 (scat)
open RH.WaveSystem.TrackG1 (resL resA resFun expL expFun)

/-! ## 1. The Gram matrix -/

/-- **The Gram matrix of the resonance exponentials**: `⟪resL a, resL b⟫ = (a + b̄ − 1)⁻¹`. -/
theorem inner_resL_resL {a b : ℂ} (ha : 1 / 2 < a.re) (hb : 1 / 2 < b.re) :
    ⟪resL a ha, resL b hb⟫_ℂ = (a + conj b - 1)⁻¹ := by
  have hre : 0 < (a + conj b - 1).re := by simp; linarith
  rw [L2.inner_def]
  calc ∫ u, ⟪(resL a ha : ℝ → ℂ) u, (resL b hb : ℝ → ℂ) u⟫_ℂ
      = ∫ u, (Iio (0 : ℝ)).indicator (fun u : ℝ => cexp ((a + conj b - 1) * u)) u := by
        refine integral_congr_ae ?_
        filter_upwards [TrackG1.coeFn_resL ha, TrackG1.coeFn_resL hb] with u h1 h2
        rw [RCLike.inner_apply, h1, h2]
        by_cases hu : u < 0
        · rw [TrackG1.resFun_of_neg a hu, TrackG1.resFun_of_neg b hu,
            Set.indicator_of_mem (show u ∈ Iio (0 : ℝ) from hu), ← Complex.exp_conj, ← Complex.exp_add, map_mul,
            Complex.conj_ofReal, TrackG1.conj_resA]
          congr 1
          simp only [resA]
          ring
        · rw [TrackG1.resFun_of_nonneg a (not_lt.mp hu), Set.indicator_of_notMem (show u ∉ Iio (0 : ℝ) from hu),
            map_zero, mul_zero]
    _ = (a + conj b - 1)⁻¹ := by
        rw [integral_indicator measurableSet_Iio, TrackG1.integral_exp_Iio hre]

theorem one_re_gt : (1 / 2 : ℝ) < (1 : ℂ).re := by norm_num

theorem two_re_gt : (1 / 2 : ℝ) < (2 : ℂ).re := by norm_num

/-- **`resL 1 = expL`**: the constraint vector `1_{u<0} e^{u/2}` is the exponential of the pole `s₀ = 1`. -/
theorem resL_one (h : (1 / 2 : ℝ) < (1 : ℂ).re) : resL 1 h = expL := by
  apply Lp.ext
  filter_upwards [TrackG1.coeFn_resL h, TrackG1.coeFn_expL] with u h1 h2
  rw [h1, h2]
  by_cases hu : u < 0
  · rw [TrackG1.resFun_of_neg 1 hu, TrackG1.expFun_of_neg hu, Complex.ofReal_exp]
    congr 1
    simp only [resA, map_one]
    push_cast
    ring
  · rw [TrackG1.resFun_of_nonneg 1 (not_lt.mp hu), TrackG1.expFun_of_nonneg (not_lt.mp hu)]

/-! ## 2. A separating admissible vector -/

/-- `gT = resL 2 − ½ expL`, i.e. `1_{u<0}(e^{3u/2} − ½ e^{u/2})`. -/
def gT : L2R := resL 2 two_re_gt - (1 / 2 : ℂ) • expL

theorem gT_mem : gT ∈ DmL2 :=
  DmL2.sub_mem (TrackG1.resL_mem_DmL2 _) (DmL2.smul_mem _ TrackG1.expL_mem_DmL2)

/-- **`⟪expL, gT⟫ = ½ − ½ = 0`**: `gT` meets the constraint. -/
theorem inner_expL_gT : ⟪expL, gT⟫_ℂ = 0 := by
  rw [gT, inner_sub_right, inner_smul_right, ← resL_one one_re_gt, inner_resL_resL, inner_resL_resL]
  simp only [map_one, map_ofNat]
  norm_num

/-- **`⟪resL s₀, gT⟫ = (s₀ − 1)/(2 s₀ (s₀ + 1))`.** -/
theorem inner_resL_gT {s₀ : ℂ} (hs₀ : 1 / 2 < s₀.re) :
    ⟪resL s₀ hs₀, gT⟫_ℂ = (s₀ - 1) / (2 * s₀ * (s₀ + 1)) := by
  have h0 : s₀ ≠ 0 := by
    intro h
    rw [h, Complex.zero_re] at hs₀
    linarith
  have h1 : s₀ + 1 ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp at this
    linarith
  rw [gT, inner_sub_right, inner_smul_right, ← resL_one one_re_gt, inner_resL_resL, inner_resL_resL]
  simp only [map_one, map_ofNat]
  rw [show s₀ + 2 - 1 = s₀ + 1 by ring, show s₀ + 1 - 1 = s₀ by ring]
  field_simp
  ring

theorem inner_resL_gT_ne {s₀ : ℂ} (hs₀ : 1 / 2 < s₀.re) (hs₀1 : s₀ ≠ 1) : ⟪resL s₀ hs₀, gT⟫_ℂ ≠ 0 := by
  have h0 : s₀ ≠ 0 := by
    intro h
    rw [h, Complex.zero_re] at hs₀
    linarith
  have h1 : s₀ + 1 ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp at this
    linarith
  rw [inner_resL_gT hs₀]
  exact div_ne_zero (sub_ne_zero.mpr hs₀1) (mul_ne_zero (mul_ne_zero two_ne_zero h0) h1)

/-- **Admissible vectors separate `resL s₀` for `s₀ ≠ 1`.** -/
theorem exists_g_ne {s₀ : ℂ} (hs₀ : 1 / 2 < s₀.re) (hs₀1 : s₀ ≠ 1) :
    ∃ g ∈ DmL2, ⟪expL, g⟫_ℂ = 0 ∧ ⟪resL s₀ hs₀, g⟫_ℂ ≠ 0 :=
  ⟨gT, gT_mem, inner_expL_gT, inner_resL_gT_ne hs₀ hs₀1⟩

/-! ## 3. The orthogonality forces `φ(s₀) = 0` -/

/-- **If `resL s₀ ⊥ scat g` for every admissible `g`, and `s₀ ≠ 1`, then `φ(s₀) = 0`.** -/
theorem phiT_eq_zero_of_orth {s₀ : ℂ} (hs₀ : 1 / 2 < s₀.re) (hs₀1 : s₀ ≠ 1)
    (h : ∀ g ∈ DmL2, ⟪expL, g⟫_ℂ = 0 → ⟪resL s₀ hs₀, scat g⟫_ℂ = 0) : TrackD2.phiT s₀ = 0 := by
  have h1 := h gT gT_mem inner_expL_gT
  rw [inner_resL_scat_eq hs₀ hs₀1 gT_mem inner_expL_gT] at h1
  exact (mul_eq_zero.mp h1).resolve_right (inner_resL_gT_ne hs₀ hs₀1)

theorem ne_half_of_re {s₀ : ℂ} (hs₀ : 1 / 2 < s₀.re) : s₀ ≠ 1 / 2 := by
  intro h
  rw [h] at hs₀
  norm_num at hs₀

theorem phi_eq_zero_of_orth {s₀ : ℂ} (hs₀ : 1 / 2 < s₀.re) (hs₀1 : s₀ ≠ 1)
    (h : ∀ g ∈ DmL2, ⟪expL, g⟫_ℂ = 0 → ⟪resL s₀ hs₀, scat g⟫_ℂ = 0) : RH.Paths.Scattering.phi s₀ = 0 := by
  rw [← TrackD2.phiT_of_ne (ne_half_of_re hs₀)]
  exact phiT_eq_zero_of_orth hs₀ hs₀1 h

/-- **For `Re s₀ > ½`, `s₀ ≠ 1`: `resL s₀ ⊥ scat(L²(−∞, 0] ∩ expLᗮ)` exactly when `φ(s₀) = 0`.** -/
theorem orth_iff_phiT_eq_zero {s₀ : ℂ} (hs₀ : 1 / 2 < s₀.re) (hs₀1 : s₀ ≠ 1) :
    (∀ g ∈ DmL2, ⟪expL, g⟫_ℂ = 0 → ⟪resL s₀ hs₀, scat g⟫_ℂ = 0) ↔ TrackD2.phiT s₀ = 0 :=
  ⟨phiT_eq_zero_of_orth hs₀ hs₀1, fun h0 _ hg hc => inner_resL_scat_eq_zero_of_phiT hs₀ hs₀1 h0 hg hc⟩

end RH.WaveSystem.TrackH2
