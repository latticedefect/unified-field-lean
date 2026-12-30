import Vendor.Whole.Dec30.WaveSystem.TrackH2.Gram

/-!
# Wave system, the `⇒` half, Track H2, module 4: the point `s₀ = 1` is excluded — `⟪expL, scat gT⟫ = 3/(4π)`

**Tree hits used by name** (found-table in module 1).
* `TrackD2/PhiStrip.lean`: **`psiOne`** (`(s − 1)φ(s)`, with value `3/π` at `1`), **`psiOne_differentiableAt`** (the residue
  `3/π` of `φ` at `1`, from `eisensteinScattering_residue_one`), `phiT_of_ne`.
* `TrackG1/ExpL.lean`: `expL`. `TrackF2/TransRep.lean`: `scat` (unitary). `TrackG1/Orth.lean`: **`scat_mem_DmL2`**.
* Module 2: **`inner_resL_scat_eq`**. Module 3: **`inner_resL_resL`**, **`resL_one`**, `gT`, `gT_mem`, `inner_expL_gT`,
  **`inner_resL_gT`**, `ne_half_of_re`.

**Here.** `resL 1 = expL`, so the `K` condition at `s₀ = 1` would say `expL ⊥ scat g` for every admissible `g`. It fails:
* **`inner_resL_scat_gT`**: for real `x > 1`, `⟪resL x, scat gT⟫ = φ(x)(x − 1)/(2x(x + 1)) = psiOne(x)/(2x(x + 1))`.
* **`norm_resL_sub_expL_sq`**: `‖resL x − expL‖² = (2x − 1)⁻¹ − 2x⁻¹ + 1 = 2(x − 1)²/(x(2x − 1))` (the Gram matrix), so
  `‖resL x − expL‖ ≤ 2(x − 1)` (`norm_resL_sub_expL_le`).
* **`inner_expL_scat_gT`**: **`⟪expL, scat gT⟫ = 3/(4π)`**. As `x → 1⁺` the left side of the first item tends to
  `⟪expL, scat gT⟫` and the right side to `psiOne(1)/4 = (3/π)/4`. The zero of `⟪resL x, gT⟫` at `x = 1` meets the pole of
  `φ`, and what survives is the residue `3/π` times the derivative `(w − 1)/w²` of the pairing (here `w = 2`).
* **`exists_g_expL`**, **`not_orth_one`**: some admissible `g` has `⟪expL, scat g⟫ ≠ 0`; `scat_not_keep`: `scat gT` lies in
  `L²(−∞, 0]` (G1) but not in `expLᗮ`: scattering keeps incoming data incoming but does not keep the constraint.

**What is not here.** The zero-to-pole translation (module 5).
-/

set_option autoImplicit false

noncomputable section

namespace RH.WaveSystem.TrackH2

open MeasureTheory Set Filter Complex
open scoped Topology Real ComplexConjugate InnerProductSpace

open RH.WaveSystem.TrackB (L2R DmL2)
open RH.WaveSystem.TrackF2 (scat)
open RH.WaveSystem.TrackG1 (resL expL)

theorem ofReal_re_gt {x : ℝ} (hx : 1 < x) : (1 / 2 : ℝ) < (x : ℂ).re := by
  rw [Complex.ofReal_re]
  linarith

/-- **`⟪resL x, scat gT⟫ = psiOne(x)/(2x(x + 1))`** for real `x > 1`. -/
theorem inner_resL_scat_gT {x : ℝ} (hx : 1 < x) :
    ⟪resL x (ofReal_re_gt hx), scat gT⟫_ℂ = TrackD2.psiOne x / (2 * x * (x + 1)) := by
  have hs1 : (x : ℂ) ≠ 1 := by exact_mod_cast hx.ne'
  rw [inner_resL_scat_eq _ hs1 gT_mem inner_expL_gT, inner_resL_gT,
    TrackD2.phiT_of_ne (ne_half_of_re (ofReal_re_gt hx))]
  simp only [TrackD2.psiOne, Function.update_of_ne hs1]
  ring

/-- **`‖resL x − expL‖² = (2x − 1)⁻¹ − 2x⁻¹ + 1`.** -/
theorem norm_resL_sub_expL_sq {x : ℝ} (hx : 1 < x) :
    ‖resL x (ofReal_re_gt hx) - expL‖ ^ 2 = (2 * x - 1)⁻¹ - 2 * x⁻¹ + 1 := by
  rw [← resL_one one_re_gt]
  have h : ⟪resL x (ofReal_re_gt hx) - resL 1 one_re_gt, resL x (ofReal_re_gt hx) - resL 1 one_re_gt⟫_ℂ =
      ((‖resL x (ofReal_re_gt hx) - resL 1 one_re_gt‖ : ℝ) : ℂ) ^ 2 := inner_self_eq_norm_sq_to_K _
  rw [inner_sub_left, inner_sub_right, inner_sub_right, inner_resL_resL, inner_resL_resL, inner_resL_resL,
    inner_resL_resL] at h
  simp only [Complex.conj_ofReal, map_one] at h
  apply Complex.ofReal_injective
  push_cast
  rw [← h]
  ring

theorem gram_le {x : ℝ} (hx : 1 < x) : (2 * x - 1)⁻¹ - 2 * x⁻¹ + 1 ≤ (2 * (x - 1)) ^ 2 := by
  have hx0 : 0 < x := by linarith
  have h2 : 0 < 2 * x - 1 := by linarith
  have e : (2 * x - 1)⁻¹ - 2 * x⁻¹ + 1 = 2 * (x - 1) ^ 2 / (x * (2 * x - 1)) := by
    field_simp
    ring
  have h3 : 0 ≤ 2 * x * (2 * x - 1) - 1 := by nlinarith
  rw [e, div_le_iff₀ (by positivity)]
  nlinarith [mul_nonneg (sq_nonneg (x - 1)) h3]

/-- `‖resL x − expL‖ ≤ 2(x − 1)` for `x > 1`. -/
theorem norm_resL_sub_expL_le {x : ℝ} (hx : 1 < x) : ‖resL x (ofReal_re_gt hx) - expL‖ ≤ 2 * (x - 1) := by
  have h := (norm_resL_sub_expL_sq hx).trans_le (gram_le hx)
  exact (sq_le_sq₀ (norm_nonneg _) (by linarith)).mp h

theorem norm_sub_inner_le {x : ℝ} (hx : 1 < x) :
    ‖TrackD2.psiOne x / (2 * x * (x + 1)) - ⟪expL, scat gT⟫_ℂ‖ ≤ 2 * (x - 1) * ‖gT‖ := by
  rw [← inner_resL_scat_gT hx, ← inner_sub_left]
  calc _ ≤ ‖resL x (ofReal_re_gt hx) - expL‖ * ‖scat gT‖ := norm_inner_le_norm _ _
    _ = ‖resL x (ofReal_re_gt hx) - expL‖ * ‖gT‖ := by rw [LinearIsometryEquiv.norm_map]
    _ ≤ 2 * (x - 1) * ‖gT‖ := mul_le_mul_of_nonneg_right (norm_resL_sub_expL_le hx) (norm_nonneg _)

/-- **`⟪expL, scat gT⟫ = 3/(4π)`**: the residue `3/π` of `φ` at `1`, times `(w − 1)/w²` at `w = 2`. -/
theorem inner_expL_scat_gT : ⟪expL, scat gT⟫_ℂ = 3 / (4 * π) := by
  set L := ⟪expL, scat gT⟫_ℂ with hLdef
  set F : ℝ → ℂ := fun x => TrackD2.psiOne x / (2 * x * (x + 1)) with hFdef
  have hF : Tendsto F (𝓝[>] 1) (𝓝 (3 / (4 * π))) := by
    have hc : ContinuousAt F 1 := by
      refine ContinuousAt.div ?_ (by fun_prop) ?_
      · exact TrackD2.psiOne_differentiableAt.continuousAt.comp_of_eq Complex.continuous_ofReal.continuousAt
          (by simp)
      · norm_num
    have hv : F 1 = 3 / (4 * π) := by
      simp only [hFdef, Complex.ofReal_one, TrackD2.psiOne, Function.update_self]
      ring
    rw [← hv]
    exact hc.tendsto.mono_left nhdsWithin_le_nhds
  have hB : Tendsto (fun x : ℝ => 2 * (x - 1) * ‖gT‖) (𝓝[>] 1) (𝓝 0) := by
    have hc : Continuous (fun x : ℝ => 2 * (x - 1) * ‖gT‖) := by fun_prop
    have h := hc.tendsto 1
    simp only [sub_self, mul_zero, zero_mul] at h
    exact h.mono_left nhdsWithin_le_nhds
  have hL : Tendsto F (𝓝[>] 1) (𝓝 L) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hB
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact norm_sub_inner_le hx
  exact tendsto_nhds_unique hL hF

theorem inner_expL_scat_gT_ne : ⟪expL, scat gT⟫_ℂ ≠ 0 := by
  rw [inner_expL_scat_gT]
  exact div_ne_zero (by norm_num) (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))

/-- **Some admissible `g` has `⟪expL, scat g⟫ ≠ 0`.** -/
theorem exists_g_expL : ∃ g ∈ DmL2, ⟪expL, g⟫_ℂ = 0 ∧ ⟪expL, scat g⟫_ℂ ≠ 0 :=
  ⟨gT, gT_mem, inner_expL_gT, inner_expL_scat_gT_ne⟩

/-- **The `K` condition fails at `s₀ = 1`.** -/
theorem not_orth_one (h : (1 / 2 : ℝ) < (1 : ℂ).re) :
    ¬ ∀ g ∈ DmL2, ⟪expL, g⟫_ℂ = 0 → ⟪resL 1 h, scat g⟫_ℂ = 0 := by
  intro hall
  rw [resL_one h] at hall
  exact inner_expL_scat_gT_ne (hall gT gT_mem inner_expL_gT)

/-- **Scattering keeps incoming data incoming, not the constraint**: `gT ∈ L²(−∞, 0] ∩ expLᗮ`, `scat gT ∈ L²(−∞, 0]`,
`⟪expL, scat gT⟫ ≠ 0`. -/
theorem scat_not_keep : ∃ g ∈ DmL2, ⟪expL, g⟫_ℂ = 0 ∧ scat g ∈ DmL2 ∧ ⟪expL, scat g⟫_ℂ ≠ 0 :=
  ⟨gT, gT_mem, inner_expL_gT, TrackG1.scat_mem_DmL2 gT_mem inner_expL_gT, inner_expL_scat_gT_ne⟩

end RH.WaveSystem.TrackH2
