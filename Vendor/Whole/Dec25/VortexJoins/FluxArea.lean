import Vendor.Whole.Dec24.TorusContinuum.Restate
import Vendor.Whole.Dec24.PenroseProcess.TorusSheet
import Vendor.Whole.Dec24.HeckeCoupling.MassSharp

/-!
# In two dimensions the flux sector of the torus is the torus at four times the area

Everything here is SU(2) Yang–Mills in TWO dimensions. The continuum torus of area `t` is `ymTorus t = ∑_k e^{−k(k+2)t}`
(spin `k/2`), and with one unit of 't Hooft flux `ymTorusTwisted t = ∑_k (−1)^k e^{−k(k+2)t}`. Half their difference keeps the
half-integer spins: it is the sector odd under the centre.

**The identity.** `(genusHeat g t − genusHeatTwisted g t)/2 = 2^{2−2g} genusHeat g (4t)` (`genus_flux_eq`). On the torus the factor
is `1`: `heat_flux_eq`, and with the vacuum at zero energy `(ymTorus t − ymTorusTwisted t)/2 = e^{−3t} ymTorus(4t)` (`torus_flux_eq`).

**What follows.**
* The vortex deficit `Φ(t) = (1 − ymTorusTwisted t/ymTorus t)/2` is `heatTrace(4t)/heatTrace t` (`torus_deficit_eq`) and
  `e^{−3t}/ymTorus t ≤ Φ(t) ≤ e^{−3t}/(1 + e^{−3t}) < 1/2` at every area `t > 0`
  (`le_torus_deficit`, `torus_deficit_le_half`, `torus_deficit_lt_half`). The rate `3` is the first Casimir. `Φ(t) → 1/2` as `t → 0⁺`
  (`tendsto_torus_deficit_zero`), so the upper bound is attained in the limit of
  small area; at large area the two bounds agree, since `ymTorus t → 1` (`tendsto_ymTorus_atTop`). In genus `g`, `Φ_g(t) ≤ 2^{2−2g} e^{−3t}`
  (`genus_deficit_le`).
* The area transform of the flux sector is `4^{−s} Γ(s) ζ(2s)` (`mellin_flux`), and in genus `g` it is
  `2^{−(2s+2g−2)} Γ(s) ζ(2s+2g−2)` (`mellin_genus_flux`): the even `n` in `∑ n^{−2s}`. The sector without flux has the odd `n`,
  `(1 − 2^{−2s}) Γ(s) ζ(2s)` (`mellin_heatTraceSO3`), and the two add up to the whole (`mellin_sectors`).
* **The lattice.** The stiffness of the twist on the Wilson lattice torus, the quantity that `torus_stiffness_le_tension` bounds,
  converges in the continuum limit to `heatTrace(4t)/heatTrace t` (`tendsto_stiffness`; `tendsto_genus_stiffness` in genus `g`). In the
  same limit the exponential of the lattice bound tends to `e^{−3t}` (`tendsto_tension_factor`), the rate found here, while its
  prefactor `s(1)` and so the whole bound exceed every constant (`excited_one_large`, `lattice_bound_large`). So that lattice
  theorem (`torus_stiffness_le_tension`) has the right rate and a bound that diverges in the limit; the continuum bound with
  constant `1` holds there (`stiffness_eventually_lt`). The lattice side is not empty in the limit:
  `RH.PenroseProcess.torus_flux_bounds` (`TorusSheet.lean`) gives stiffness `≤ (Z − 1)/Z` at every coupling, which stays finite
  and has the rate `e^{−3t}` at large area.
* **All scales.** `Φ(t) Φ(4t) ⋯ Φ(4^{K−1}t) = heatTrace(4^K t)/heatTrace t` (`prod_torus_deficit`), and
  `∏_{k<K} e^{−3·4^k t}/Φ(4^k t) → ymTorus t` (`tendsto_prod_torus_deficit`): the deficits at the areas `t, 4t, 16t, …` determine
  the partition function.

**Used by name, not proved here.** `ymTorus`, `ymTorusTwisted`, `tendsto_torus`, `tendsto_torus_twisted`, `tendsto_weight`,
`tendsto_one_of_rate` (`Dec22/YangMillsTheta/ContinuumLimit.lean`); `heatTrace`, `heatTraceTwisted`, `mellin_ymTorus`, `area_duality`
(`AreaTransform.lean`); `ymGenus`, `ymGenusTwisted`, `ymGenus_one`, `ymGenusTwisted_one`, `tendsto_genus`, `tendsto_genus_twisted`
(`GenusGlue.lean`); `genusHeat`, `genusHeatTwisted`, `summable_genus`, `hasSum_genusHeat`, `hasSum_genusHeatTwisted`, `mellin_ymGenus`
(`GenusZeta.lean`); `ymTorusSO3`, `heatTraceSO3`, `hasSum_ymTorusSO3`, `mellin_heatTraceSO3` (`Dec22/HartnollAdelic/SO3Torus.lean`);
`genusHeat_one`, `genusHeatTwisted_one` (`Dec24/TorusContinuum/Restate.lean`); `tendsto_tension` (`Dec24/HeckeCoupling/MassSharp.lean`);
`pairStiff` (`Nov17/YmGapNewer/ErgoStiffness.lean`); `Weights.s` (`Dec18/SethWilsonNotes/TorusTwoD.lean`). The lattice area law itself,
`torus_stiffness_le_tension` (`Dec24/PenroseProcess/TorusSheet.lean`), was already proved at every coupling.

**How thin.** The identity is a reindexing: in `∑ e^{−n²t}` the even `n = 2m` give `e^{−m²·4t}`. Its Mellin form is a corollary of
theorems already in the tree. The bounds are comparisons term by term. What was not stated before is the join with the lattice:
the limit of the lattice stiffness, and that the lattice bound does not survive that limit.

**What it does not say.** Nothing about four dimensions, where the flux sector is not a rescaled torus and the area law of the
vortex deficit (ym_gap's `VortexDecay.VortexArea`) is open. No exact quadrupling on the lattice at finite coupling: its weights are
Bessel ratios, not `e^{−n²t}`. Nothing new about `ζ`: the factor `4^{−s}` has no zeros.
-/

set_option autoImplicit false

noncomputable section

namespace RH.VortexJoins

open Real Filter Topology Set MeasureTheory RH.YangMillsTheta RH.TorusContinuum
open RH.WilsonLoops RH.WilsonTorus
open YangMills.ErgoStiffness (pairStiff)

/-! ## The identity -/

/-- **The flux sector in genus `g` is the theory at four times the area**, times `2^{2−2g}`. -/
theorem genus_flux_eq (g : ℕ) {t : ℝ} (ht : 0 < t) :
    (genusHeat g t - genusHeatTwisted g t) / 2 = 2 ^ (2 - 2 * (g : ℤ)) * genusHeat g (4 * t) := by
  set f : ℕ → ℝ := fun k => (((k : ℝ) + 1) ^ (2 - 2 * (g : ℤ)) * rexp (-((k : ℝ) + 1) ^ 2 * t) -
    (-1) ^ k * ((k : ℝ) + 1) ^ (2 - 2 * (g : ℤ)) * rexp (-((k : ℝ) + 1) ^ 2 * t)) / 2 with hf
  have h : HasSum f ((genusHeat g t - genusHeatTwisted g t) / 2) :=
    ((hasSum_genusHeat g ht).sub (hasSum_genusHeatTwisted g ht)).div_const 2
  have heven : ∀ k, k ∉ Set.range (fun j : ℕ => 2 * j + 1) → f k = 0 := by
    intro k hk
    have hk' : ¬ Odd k := fun ⟨j, hj⟩ => hk ⟨j, hj.symm⟩
    rw [Nat.not_odd_iff_even] at hk'
    simp [hf, hk'.neg_one_pow]
  have hinj : Function.Injective (fun j : ℕ => 2 * j + 1) := fun a b h => by simpa using h
  have h2 := (hinj.hasSum_iff heven).2 h
  refine h2.unique (((hasSum_genusHeat g (by positivity : 0 < 4 * t)).mul_left _).congr_fun fun j => ?_)
  have e1 : ((2 * j + 1 : ℕ) : ℝ) + 1 = 2 * ((j : ℝ) + 1) := by push_cast; ring
  have e2 : ((-1 : ℝ)) ^ (2 * j + 1) = -1 := Odd.neg_one_pow ⟨j, rfl⟩
  have e3 : -(2 * ((j : ℝ) + 1)) ^ 2 * t = -((j : ℝ) + 1) ^ 2 * (4 * t) := by ring
  simp only [hf, Function.comp]
  rw [e1, e2, e3, mul_zpow]
  ring

/-- **The flux sector of the torus is the torus at four times the area**, Casimir `n²`. -/
theorem heat_flux_eq {t : ℝ} (ht : 0 < t) : (heatTrace t - heatTraceTwisted t) / 2 = heatTrace (4 * t) := by
  have h := genus_flux_eq 1 ht
  rw [genusHeat_one, genusHeatTwisted_one] at h
  simpa using h

/-- The genus form with the vacuum at zero energy: the factor `e^{−3t}` is the first Casimir. -/
theorem ymGenus_flux_eq (g : ℕ) {t : ℝ} (ht : 0 < t) :
    (ymGenus g t - ymGenusTwisted g t) / 2 = 2 ^ (2 - 2 * (g : ℤ)) * (rexp (-(3 * t)) * ymGenus g (4 * t)) := by
  have h := genus_flux_eq g ht
  unfold genusHeat genusHeatTwisted at h
  have e : rexp (-(4 * t)) = rexp (-t) * rexp (-(3 * t)) := by rw [← Real.exp_add]; congr 1; ring
  rw [e] at h
  refine mul_left_cancel₀ (Real.exp_pos (-t)).ne' ?_
  linear_combination h

/-- **With the vacuum at zero energy**: `(ymTorus t − ymTorusTwisted t)/2 = e^{−3t} ymTorus(4t)`. -/
theorem torus_flux_eq {t : ℝ} (ht : 0 < t) :
    (ymTorus t - ymTorusTwisted t) / 2 = rexp (-(3 * t)) * ymTorus (4 * t) := by
  have h := ymGenus_flux_eq 1 ht
  rw [ymGenus_one, ymGenusTwisted_one] at h
  simpa using h

/-- The torus is its sector without flux plus the torus at four times the area. -/
theorem heatTrace_split {t : ℝ} (ht : 0 < t) : heatTrace t = heatTraceSO3 t + heatTrace (4 * t) := by
  rw [← heat_flux_eq ht, heatTraceSO3]; ring

theorem ymTorus_split {t : ℝ} (ht : 0 < t) : ymTorus t = ymTorusSO3 t + rexp (-(3 * t)) * ymTorus (4 * t) := by
  rw [← torus_flux_eq ht, ymTorusSO3]; ring

/-! ## Size and monotonicity -/

/-- The vacuum alone gives `1`. -/
theorem one_le_ymGenus (g : ℕ) {t : ℝ} (ht : 0 < t) : 1 ≤ ymGenus g t := by
  have h := le_hasSum (summable_genus g ht).hasSum 0 (fun k _ => by positivity)
  simpa [ymGenus] using h

theorem ymGenus_anti (g : ℕ) {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) : ymGenus g t ≤ ymGenus g s := by
  refine hasSum_le (fun k => ?_) (summable_genus g (hs.trans_le hst)).hasSum (summable_genus g hs).hasSum
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
  have hk : (0 : ℝ) ≤ (k : ℝ) * (k + 2) := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hst hk]

theorem one_le_ymTorus {t : ℝ} (ht : 0 < t) : 1 ≤ ymTorus t := by
  simpa [ymGenus_one] using one_le_ymGenus 1 ht

theorem ymTorus_anti {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) : ymTorus t ≤ ymTorus s := by
  simpa [ymGenus_one] using ymGenus_anti 1 hs hst

theorem ymTorus_pos {t : ℝ} (ht : 0 < t) : 0 < ymTorus t := one_pos.trans_le (one_le_ymTorus ht)

theorem heatTrace_pos {t : ℝ} (ht : 0 < t) : 0 < heatTrace t := mul_pos (Real.exp_pos _) (ymTorus_pos ht)

theorem ymTorus_le_geometric {t : ℝ} (ht : 0 < t) : ymTorus t ≤ (1 - rexp (-t))⁻¹ := by
  have h1 : rexp (-t) < 1 := by rw [Real.exp_lt_one_iff]; linarith
  refine hasSum_le (fun k => ?_) (summable_casimir ht).hasSum (hasSum_geometric_of_lt_one (Real.exp_pos _).le h1)
  rw [← Real.exp_nat_mul, Real.exp_le_exp]
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  nlinarith [mul_nonneg (mul_nonneg hk hk) ht.le, mul_nonneg hk ht.le]

/-- At large area only the vacuum is left. -/
theorem tendsto_ymTorus_atTop : Tendsto ymTorus atTop (𝓝 1) := by
  have h : Tendsto (fun t : ℝ => (1 - rexp (-t))⁻¹) atTop (𝓝 1) := by
    simpa using (tendsto_exp_neg_atTop_nhds_zero.const_sub (1 : ℝ)).inv₀ (by norm_num)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with t ht using one_le_ymTorus ht
  · filter_upwards [eventually_gt_atTop 0] with t ht using ymTorus_le_geometric ht

theorem tendsto_heatTrace_atTop : Tendsto heatTrace atTop (𝓝 0) := by
  have h := tendsto_exp_neg_atTop_nhds_zero.mul tendsto_ymTorus_atTop
  rw [zero_mul] at h
  exact h

/-! ## The vortex deficit -/

/-- **The vortex deficit is a ratio of two tori**, at areas `4t` and `t`. -/
theorem torus_deficit_eq {t : ℝ} (ht : 0 < t) :
    (1 - ymTorusTwisted t / ymTorus t) / 2 = heatTrace (4 * t) / heatTrace t := by
  have h0 := (ymTorus_pos ht).ne'
  have h1 := (Real.exp_pos (-t)).ne'
  rw [← heat_flux_eq ht]
  unfold heatTrace heatTraceTwisted
  field_simp

theorem torus_deficit_eq' {t : ℝ} (ht : 0 < t) :
    (1 - ymTorusTwisted t / ymTorus t) / 2 = rexp (-(3 * t)) * (ymTorus (4 * t) / ymTorus t) := by
  have h0 := (ymTorus_pos ht).ne'
  rw [← mul_div_assoc, ← torus_flux_eq ht]
  field_simp

theorem genus_deficit_eq (g : ℕ) {t : ℝ} (ht : 0 < t) :
    (1 - ymGenusTwisted g t / ymGenus g t) / 2 =
      2 ^ (2 - 2 * (g : ℤ)) * (rexp (-(3 * t)) * (ymGenus g (4 * t) / ymGenus g t)) := by
  have h0 := (one_pos.trans_le (one_le_ymGenus g ht)).ne'
  rw [← mul_div_assoc, ← mul_div_assoc, ← ymGenus_flux_eq g ht]
  field_simp

/-- **The area law of the deficit in genus `g`**, at every area, with constant `2^{2−2g}`. -/
theorem genus_deficit_le (g : ℕ) {t : ℝ} (ht : 0 < t) :
    (1 - ymGenusTwisted g t / ymGenus g t) / 2 ≤ 2 ^ (2 - 2 * (g : ℤ)) * rexp (-(3 * t)) := by
  rw [genus_deficit_eq g ht]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine mul_le_of_le_one_right (Real.exp_pos _).le ?_
  exact (div_le_one (one_pos.trans_le (one_le_ymGenus g ht))).2 (ymGenus_anti g ht (by linarith))

/-- **The area law of the deficit on the torus**, at every area, with constant `1`. -/
theorem torus_deficit_le {t : ℝ} (ht : 0 < t) :
    (1 - ymTorusTwisted t / ymTorus t) / 2 ≤ rexp (-(3 * t)) := by
  have h := genus_deficit_le 1 ht
  rw [ymGenus_one, ymGenusTwisted_one] at h
  simpa using h

/-- The lower bound, with the same rate. -/
theorem le_torus_deficit {t : ℝ} (ht : 0 < t) :
    rexp (-(3 * t)) / ymTorus t ≤ (1 - ymTorusTwisted t / ymTorus t) / 2 := by
  rw [torus_deficit_eq' ht, ← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ (ymTorus_pos ht).le
  exact le_mul_of_one_le_right (Real.exp_pos _).le (one_le_ymTorus (by positivity))

/-- The torus at four times the area is at most the integer-spin half at area `t`. -/
theorem ymTorus_four_le_SO3 {t : ℝ} (ht : 0 < t) : ymTorus (4 * t) ≤ ymTorusSO3 t := by
  refine hasSum_le (fun j => Real.exp_le_exp.2 ?_) (summable_casimir (by positivity : 0 < 4 * t)).hasSum (hasSum_ymTorusSO3 ht)
  have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  nlinarith [mul_nonneg hj ht.le]

/-- **The sharper upper bound**: `Φ(t) ≤ e^{−3t}/(1 + e^{−3t})`. -/
theorem torus_deficit_le_half {t : ℝ} (ht : 0 < t) :
    (1 - ymTorusTwisted t / ymTorus t) / 2 ≤ rexp (-(3 * t)) / (1 + rexp (-(3 * t))) := by
  have hq := Real.exp_pos (-(3 * t))
  rw [torus_deficit_eq' ht, ← mul_div_assoc, div_le_div_iff₀ (ymTorus_pos ht) (by positivity)]
  have h1 := ymTorus_split ht
  have h2 := mul_le_mul_of_nonneg_left (ymTorus_four_le_SO3 ht) hq.le
  nlinarith

/-- The deficit is below its small-area value `1/2` at every area. -/
theorem torus_deficit_lt_half {t : ℝ} (ht : 0 < t) : (1 - ymTorusTwisted t / ymTorus t) / 2 < 1 / 2 := by
  have hq := Real.exp_pos (-(3 * t))
  have h1 : rexp (-(3 * t)) < 1 := by rw [Real.exp_lt_one_iff]; linarith
  refine (torus_deficit_le_half ht).trans_lt ?_
  rw [div_lt_div_iff₀ (by positivity) two_pos]
  linarith

/-- `√t · heatTrace t → √π/2` at small area, from `area_duality`. -/
theorem tendsto_sqrt_mul_heatTrace : Tendsto (fun t => √t * heatTrace t) (𝓝[>] 0) (𝓝 (√π / 2)) := by
  have hid : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have h1 : Tendsto (fun t : ℝ => π ^ 2 / t) (𝓝[>] 0) atTop := by
    simpa [div_eq_mul_inv] using tendsto_inv_nhdsGT_zero.const_mul_atTop (by positivity : (0 : ℝ) < π ^ 2)
  have h2 := tendsto_heatTrace_atTop.comp h1
  have h3 : Tendsto (fun t : ℝ => √t) (𝓝[>] 0) (𝓝 0) := by simpa using hid.sqrt
  have h4 : Tendsto (fun t : ℝ => (√π * (1 + 2 * heatTrace (π ^ 2 / t)) - √t) / 2) (𝓝[>] 0) (𝓝 (√π / 2)) := by
    simpa using ((((h2.const_mul 2).const_add 1).const_mul √π).sub h3).div_const 2
  refine h4.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : (0 : ℝ) < t := ht
  have hs : √t ≠ 0 := (Real.sqrt_pos.2 ht').ne'
  have h := area_duality ht'
  rw [Real.sqrt_div pi_pos.le] at h
  have e : √t * (1 + 2 * heatTrace t) = √π * (1 + 2 * heatTrace (π ^ 2 / t)) := by
    rw [h]; field_simp
  linarith

/-- **At zero area the two sectors weigh the same**: `Φ(t) → 1/2`. -/
theorem tendsto_torus_deficit_zero :
    Tendsto (fun t => (1 - ymTorusTwisted t / ymTorus t) / 2) (𝓝[>] 0) (𝓝 (1 / 2)) := by
  have hπ : √π / 2 ≠ 0 := by positivity
  have h4 : Tendsto (fun t : ℝ => 4 * t) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Tendsto (fun t : ℝ => 4 * t) (𝓝 0) (𝓝 (4 * 0)) := tendsto_id.const_mul 4
      rw [mul_zero] at this
      exact tendsto_nhdsWithin_of_tendsto_nhds this
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact mul_pos four_pos (show (0 : ℝ) < t from ht)
  have h := ((tendsto_sqrt_mul_heatTrace.comp h4).div tendsto_sqrt_mul_heatTrace hπ).div_const 2
  rw [div_self hπ] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : (0 : ℝ) < t := ht
  have hs : √t ≠ 0 := (Real.sqrt_pos.2 ht').ne'
  have hh := (heatTrace_pos ht').ne'
  have e4 : √(4 * t) = 2 * √t := by
    rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [torus_deficit_eq ht']
  simp only [Function.comp, Pi.div_apply]
  rw [e4]
  field_simp

/-! ## The area transform of the flux sector -/

/-- **The area transform of the flux sector in genus `g`**: `2^{−(2s+2g−2)} Γ(s) ζ(2s+2g−2)`, the even `n`. Its companion without
flux is `RH.TorusContinuum.mellin_genusHeatSO3`. -/
theorem mellin_genus_flux (g : ℕ) {s : ℂ} (h0 : 0 < s.re) (hs : 3 / 2 < s.re + g) :
    mellin (fun t => (((genusHeat g t - genusHeatTwisted g t) / 2 : ℝ) : ℂ)) s =
      2 ^ (-(2 * s + 2 * g - 2)) * (Complex.Gamma s * riemannZeta (2 * s + 2 * g - 2)) := by
  have e : mellin (fun t => (((genusHeat g t - genusHeatTwisted g t) / 2 : ℝ) : ℂ)) s =
      mellin (fun t => (2 : ℂ) ^ (2 - 2 * (g : ℤ)) • (fun u : ℝ => (genusHeat g u : ℂ)) (4 * t)) s := by
    unfold mellin
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    have ht' : (0 : ℝ) < t := ht
    simp only [genus_flux_eq g ht', smul_eq_mul]
    push_cast
    rfl
  have h4 : (((4 : ℝ)) : ℂ) ^ (-s) = 2 ^ (-s) * 2 ^ (-s) := by
    rw [show (4 : ℝ) = 2 * 2 by norm_num, Complex.ofReal_mul,
      Complex.mul_cpow_ofReal_nonneg (by norm_num) (by norm_num)]
    norm_num
  rw [e, mellin_const_smul, mellin_comp_mul_left (fun u : ℝ => (genusHeat g u : ℂ)) s (by norm_num : (0 : ℝ) < 4),
    mellin_ymGenus g h0 hs, smul_eq_mul, smul_eq_mul, h4, ← Complex.cpow_intCast, ← mul_assoc, ← Complex.cpow_add _ _ two_ne_zero,
    ← Complex.cpow_add _ _ two_ne_zero]
  congr 2
  push_cast
  ring

/-- **The area transform of the flux sector of the torus is `4^{−s} Γ(s) ζ(2s)`**, for `Re s > 1/2`. -/
theorem mellin_flux {s : ℂ} (hs : 1 / 2 < s.re) :
    mellin (fun t => (((heatTrace t - heatTraceTwisted t) / 2 : ℝ) : ℂ)) s =
      4 ^ (-s) * (Complex.Gamma s * riemannZeta (2 * s)) := by
  have e : mellin (fun t => (((heatTrace t - heatTraceTwisted t) / 2 : ℝ) : ℂ)) s =
      mellin (fun t => (fun u : ℝ => (heatTrace u : ℂ)) (4 * t)) s := by
    unfold mellin
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    have ht' : (0 : ℝ) < t := ht
    simp only [heat_flux_eq ht']
  rw [e, mellin_comp_mul_left (fun u : ℝ => (heatTrace u : ℂ)) s (by norm_num : (0 : ℝ) < 4), mellin_ymTorus hs, smul_eq_mul]
  norm_num

/-- **The two sectors side by side**: without flux the odd `n`, with flux the even `n`, together all of `Γ(s) ζ(2s)`. -/
theorem mellin_sectors {s : ℂ} (hs : 1 / 2 < s.re) :
    mellin (fun t => (heatTraceSO3 t : ℂ)) s + mellin (fun t => (((heatTrace t - heatTraceTwisted t) / 2 : ℝ) : ℂ)) s =
      mellin (fun t => (heatTrace t : ℂ)) s := by
  have h4 : (4 : ℂ) ^ (-s) = 2 ^ (-(2 * s)) := by
    have := Complex.mul_cpow_ofReal_nonneg (a := 2) (b := 2) (by norm_num) (by norm_num) (-s)
    push_cast at this
    rw [show (4 : ℂ) = 2 * 2 by norm_num, this, ← Complex.cpow_add _ _ two_ne_zero]
    congr 1; ring
  rw [mellin_heatTraceSO3 hs, mellin_flux hs, mellin_ymTorus hs, h4]
  ring

/-! ## The lattice area law and its continuum limit -/

/-- The stiffness of a pair of flux sectors does not see a common normalisation. -/
theorem pairStiff_sectors (x y : ℝ) {c : ℝ} (hc : c ≠ 0) :
    pairStiff ((x + y) / 2) ((x - y) / 2) = (x / c - y / c) / 2 / (x / c) := by
  unfold pairStiff
  rw [show (x + y) / 2 + (x - y) / 2 = x by ring, show (x / c - y / c) / 2 = (x - y) / 2 / c by ring,
    div_div_div_cancel_right₀ hc]

/-- **The continuum limit of the lattice stiffness** that `RH.PenroseProcess.torus_stiffness_le_tension` bounds: when `β → ∞` and the
number of plaquettes `A` has `A/(2β) → t > 0`, it converges to `heatTrace(4t)/heatTrace t`. -/
theorem tendsto_stiffness {ι : Type*} {l : Filter ι} {b : ι → ℝ} {m n : ι → ℕ} {t : ℝ} (ht : 0 < t)
    (hb : Tendsto b l atTop) (hA : Tendsto (fun i => (((m i + 1) * (n i + 1) : ℕ) : ℝ) / (2 * b i)) l (𝓝 t)) :
    Tendsto (fun i => pairStiff ((YMCentre.Toy2D.torusZ (m i) (n i) (b i) 0 + YMCentre.Toy2D.torusZ (m i) (n i) (b i) 1) / 2)
      ((YMCentre.Toy2D.torusZ (m i) (n i) (b i) 0 - YMCentre.Toy2D.torusZ (m i) (n i) (b i) 1) / 2)) l
      (𝓝 (heatTrace (4 * t) / heatTrace t)) := by
  have h0 := tendsto_torus ht hb hA
  have h := ((h0.sub (tendsto_torus_twisted ht hb hA)).div_const 2).div h0 (ymTorus_pos ht).ne'
  have e : (ymTorus t - ymTorusTwisted t) / 2 / ymTorus t = heatTrace (4 * t) / heatTrace t := by
    rw [← torus_deficit_eq ht]
    have := (ymTorus_pos ht).ne'
    field_simp
  rw [e] at h
  exact h.congr fun i => (pairStiff_sectors _ _ (pow_ne_zero _ (YMCentre.Toy2D.Zβ_pos (b i)).ne')).symm

/-- The same for the lattice glued on the closed surface of genus `g`. -/
theorem tendsto_genus_stiffness (g : ℕ) {ι : Type*} {l : Filter ι} {b : ι → ℝ} {n : ι → ℕ} {t : ℝ} (ht : 0 < t)
    (hb : Tendsto b l atTop) (hA : Tendsto (fun i => ((n i + 1 : ℕ) : ℝ) / (2 * b i)) l (𝓝 t)) :
    Tendsto (fun i => pairStiff ((genusZ (b i) g (n i) 0 + genusZ (b i) g (n i) 1) / 2)
      ((genusZ (b i) g (n i) 0 - genusZ (b i) g (n i) 1) / 2)) l
      (𝓝 (2 ^ (2 - 2 * (g : ℤ)) * (genusHeat g (4 * t) / genusHeat g t))) := by
  have hZ := (one_pos.trans_le (one_le_ymGenus g ht)).ne'
  have h0 := tendsto_genus g ht hb hA
  have h := ((h0.sub (tendsto_genus_twisted g ht hb hA)).div_const 2).div h0 hZ
  have e : (ymGenus g t - ymGenusTwisted g t) / 2 / ymGenus g t =
      2 ^ (2 - 2 * (g : ℤ)) * (genusHeat g (4 * t) / genusHeat g t) := by
    rw [← mul_div_assoc, ← genus_flux_eq g ht]
    have := (Real.exp_pos (-t)).ne'
    unfold genusHeat genusHeatTwisted
    field_simp
  rw [e] at h
  exact h.congr fun i => (pairStiff_sectors _ _ (pow_ne_zero _ (YMCentre.Toy2D.Zβ_pos (b i)).ne')).symm

/-- **The continuum bound reaches the lattice**: any constant above `e^{−3t}/(1 + e^{−3t})` eventually bounds the lattice stiffness. -/
theorem stiffness_eventually_lt {ι : Type*} {l : Filter ι} {b : ι → ℝ} {m n : ι → ℕ} {t c : ℝ} (ht : 0 < t)
    (hb : Tendsto b l atTop) (hA : Tendsto (fun i => (((m i + 1) * (n i + 1) : ℕ) : ℝ) / (2 * b i)) l (𝓝 t))
    (hc : rexp (-(3 * t)) / (1 + rexp (-(3 * t))) < c) :
    ∀ᶠ i in l, pairStiff ((YMCentre.Toy2D.torusZ (m i) (n i) (b i) 0 + YMCentre.Toy2D.torusZ (m i) (n i) (b i) 1) / 2)
      ((YMCentre.Toy2D.torusZ (m i) (n i) (b i) 0 - YMCentre.Toy2D.torusZ (m i) (n i) (b i) 1) / 2) < c := by
  refine (tendsto_stiffness ht hb hA).eventually_lt_const ?_
  rw [← torus_deficit_eq ht]
  exact (torus_deficit_le_half ht).trans_lt hc

/-- **The exponential of the lattice area law has the continuum rate**: `e^{−σ₁(A−1)} → e^{−3t}`, by `tendsto_tension`. -/
theorem tendsto_tension_factor {ι : Type*} {l : Filter ι} {b : ι → ℝ} {m n : ι → ℕ} {t : ℝ}
    (hb : Tendsto b l atTop) (hA : Tendsto (fun i => (((m i + 1) * (n i + 1) : ℕ) : ℝ) / (2 * b i)) l (𝓝 t)) :
    Tendsto (fun i => rexp (-(tension 1 (b i / 2) * (((m i + 1) * (n i + 1) - 1 : ℕ) : ℝ)))) l (𝓝 (rexp (-(3 * t)))) := by
  have hT := (RH.HeckeCoupling.tendsto_tension 1).comp hb
  have hinv : Tendsto (fun i => (b i)⁻¹) l (𝓝 0) := tendsto_inv_atTop_zero.comp hb
  have h := ((hA.const_mul 2).sub hinv).mul hT
  have e : (2 * t - 0) * (((1 : ℕ) : ℝ) * ((1 : ℕ) + 2) / 2) = 3 * t := by push_cast; ring
  rw [e] at h
  refine (Real.continuous_exp.tendsto _).comp (h.neg.congr' ?_)
  filter_upwards [hb.eventually_gt_atTop 0] with i hi
  have hc : (((m i + 1) * (n i + 1) - 1 : ℕ) : ℝ) = (((m i + 1) * (n i + 1) : ℕ) : ℝ) - 1 := by
    rw [Nat.cast_sub (RH.PenroseProcess.area_pos _ _), Nat.cast_one]
  rw [hc]
  simp only [Function.comp]
  field_simp

/-- **The prefactor of the lattice area law exceeds every constant at weak coupling**: every Wilson ratio tends to `1`. -/
theorem excited_one_large (M : ℝ) :
    ∀ᶠ β : ℝ in atTop, ∀ hβ : 0 < β, M < (wilsonWeights (β / 2) (half_pos hβ)).s 1 := by
  obtain ⟨N, hN⟩ := exists_nat_gt M
  have h : Tendsto (fun β : ℝ => ∑ j ∈ Finset.range N, weight (j + 1) β) atTop (𝓝 (∑ _j ∈ Finset.range N, (1 : ℝ))) :=
    tendsto_finsetSum _ fun j _ => tendsto_one_of_rate (tendsto_weight (j + 1))
  have hN' : M < ∑ _j ∈ Finset.range N, (1 : ℝ) := by simpa using hN
  filter_upwards [h.eventually_const_lt hN'] with β hlt hβ
  refine hlt.trans_le ?_
  have hs := (wilsonWeights (β / 2) (half_pos hβ)).summable_succ_pow le_rfl
  have := hs.sum_le_tsum (Finset.range N) (fun j _ => pow_nonneg ((wilsonWeights (β / 2) (half_pos hβ)).nonneg _) _)
  refine le_trans (le_of_eq ?_) this
  exact Finset.sum_congr rfl fun j _ => (pow_one _).symm

/-- **The lattice bound does not survive the continuum limit**: the right side of `torus_stiffness_le_tension` exceeds every
constant, while the stiffness it bounds stays below `1/2` in the limit. -/
theorem lattice_bound_large {ι : Type*} {l : Filter ι} {b : ι → ℝ} {m n : ι → ℕ} {t : ℝ}
    (hb : Tendsto b l atTop) (hA : Tendsto (fun i => (((m i + 1) * (n i + 1) : ℕ) : ℝ) / (2 * b i)) l (𝓝 t)) (M : ℝ) :
    ∀ᶠ i in l, ∀ hi : 0 < b i, M < rexp (-(tension 1 (b i / 2) * (((m i + 1) * (n i + 1) - 1 : ℕ) : ℝ))) *
      (wilsonWeights (b i / 2) (half_pos hi)).s 1 := by
  have hE := Real.exp_pos (-(3 * t))
  have h1 := (tendsto_tension_factor hb hA).eventually_const_lt (half_lt_self hE)
  filter_upwards [h1, hb.eventually (excited_one_large (|M| / (rexp (-(3 * t)) / 2)))] with i h2 h3 hi
  have h4 := h3 hi
  have h5 : 0 ≤ |M| / (rexp (-(3 * t)) / 2) := by positivity
  calc M ≤ |M| := le_abs_self M
    _ = rexp (-(3 * t)) / 2 * (|M| / (rexp (-(3 * t)) / 2)) := by field_simp
    _ < _ := mul_lt_mul'' h2 h4 (by positivity) h5

/-! ## All scales -/

/-- **The deficits at `t, 4t, 16t, …` telescope.** -/
theorem prod_torus_deficit (K : ℕ) {t : ℝ} (ht : 0 < t) :
    ∏ k ∈ Finset.range K, (1 - ymTorusTwisted (4 ^ k * t) / ymTorus (4 ^ k * t)) / 2 = heatTrace (4 ^ K * t) / heatTrace t := by
  induction K with
  | zero => simp [(heatTrace_pos ht).ne']
  | succ K ih =>
    have hK : 0 < 4 ^ K * t := by positivity
    have h1 := (heatTrace_pos hK).ne'
    have h2 := (heatTrace_pos ht).ne'
    rw [Finset.prod_range_succ, ih, torus_deficit_eq hK, show 4 * (4 ^ K * t) = 4 ^ (K + 1) * t by ring]
    field_simp

/-- **The deficits at all scales determine the torus**: `∏_{k<K} e^{−3·4^k t}/Φ(4^k t) → ymTorus t`. -/
theorem tendsto_prod_torus_deficit {t : ℝ} (ht : 0 < t) :
    Tendsto (fun K : ℕ => ∏ k ∈ Finset.range K,
      rexp (-(3 * (4 ^ k * t))) / ((1 - ymTorusTwisted (4 ^ k * t) / ymTorus (4 ^ k * t)) / 2)) atTop (𝓝 (ymTorus t)) := by
  have hp : ∀ K : ℕ, ∏ k ∈ Finset.range K,
      rexp (-(3 * (4 ^ k * t))) / ((1 - ymTorusTwisted (4 ^ k * t) / ymTorus (4 ^ k * t)) / 2) =
        ymTorus t / ymTorus (4 ^ K * t) := by
    intro K
    induction K with
    | zero => simp [(ymTorus_pos ht).ne']
    | succ K ih =>
      have hK : 0 < 4 ^ K * t := by positivity
      have h1 := (ymTorus_pos hK).ne'
      have h2 := (ymTorus_pos (by positivity : 0 < 4 * (4 ^ K * t))).ne'
      have h3 := (Real.exp_pos (-(3 * (4 ^ K * t)))).ne'
      rw [Finset.prod_range_succ, ih, torus_deficit_eq' hK, show 4 ^ (K + 1) * t = 4 * (4 ^ K * t) by ring]
      field_simp
  simp only [hp]
  have h4 : Tendsto (fun K : ℕ => (4 : ℝ) ^ K * t) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num)).atTop_mul_const ht
  have h := (tendsto_const_nhds (x := ymTorus t)).div (tendsto_ymTorus_atTop.comp h4) one_ne_zero
  rw [div_one] at h
  exact h

end RH.VortexJoins

#print axioms RH.VortexJoins.genus_flux_eq
#print axioms RH.VortexJoins.heat_flux_eq
#print axioms RH.VortexJoins.torus_flux_eq
#print axioms RH.VortexJoins.heatTrace_split
#print axioms RH.VortexJoins.torus_deficit_eq
#print axioms RH.VortexJoins.genus_deficit_le
#print axioms RH.VortexJoins.torus_deficit_le
#print axioms RH.VortexJoins.le_torus_deficit
#print axioms RH.VortexJoins.torus_deficit_le_half
#print axioms RH.VortexJoins.tendsto_torus_deficit_zero
#print axioms RH.VortexJoins.mellin_genus_flux
#print axioms RH.VortexJoins.mellin_flux
#print axioms RH.VortexJoins.mellin_sectors
#print axioms RH.VortexJoins.tendsto_stiffness
#print axioms RH.VortexJoins.tendsto_genus_stiffness
#print axioms RH.VortexJoins.stiffness_eventually_lt
#print axioms RH.VortexJoins.tendsto_tension_factor
#print axioms RH.VortexJoins.excited_one_large
#print axioms RH.VortexJoins.lattice_bound_large
#print axioms RH.VortexJoins.prod_torus_deficit
#print axioms RH.VortexJoins.tendsto_prod_torus_deficit
