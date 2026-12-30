import Vendor.Whole.Dec30.WaveSystem.TrackD1.LatticeSum
import Vendor.Whole.Dec30.WaveSystem.TrackE2.Local

/-!
# Layer 2c, Track E2: the smooth pseudo-Eisenstein series, summed over the cosets `W∞\W`

The cosets `W∞\W` (`W∞`: `z ↦ z + n`, `z ↦ −z̄ + n`, the stabiliser of the cusp) are encoded, as in the tree's Eisenstein
series `RH.Paths.Scattering.eisensteinE = ½ Σ_{(c,d)=1} (y/|cz+d|²)^s`, by the coprime bottom rows `±(c, d)`:
`Ψ_P(z) = Σ_{W∞\W} h(Im gz) = ½ Σ_{(c,d)=1} h(Im z/|cz + d|²)` (`pseisS`). No indicator: every point of `ℍ`, walls included,
sees every coset once.

**Tree hits used by name** (the found table is in `TrackE2/Transform.lean`).
* `RH.BilliardBound.im_rho`, `bezoutMat`, `generic`, `ae_generic`, `bijective_bot`, `botW`, `inStrip`, `rho`, `rep_smul`,
  `wel`, `wel_smul` (`Vendor/Whole/Dec22/HartnollAdelic/ShimuraMellin.lean`, `Vendor/Whole/Dec21/BilliardBound/`): heights
  under `GL₂(ℤ)` and, at a generic point, the bijection `inStrip z × Bool ≃ {(c,d) coprime}` (the coset bijection).
* `RH.WaveSystem.TrackD1.im_div_normSq_botW` (`TrackD1/LatticeSum.lean`); `pseis`, `pseisH`, `pseisH_ae`, `h_low`
  (`TrackD1/Pseis.lean`). `pseisS_eq_pseis` follows D1's `tsum_strip_cpow` with `h` in place of `y^s`.
* `lap_window` (`TrackE2/Local.lean`).
* Mathlib: `EisensteinSeries.mem_gammaSet_one`, `r_mul_max_le`, `r_lower_bound_on_verticalStrip`, `r_pos`,
  `IsCompact.finite_of_discrete`, `summable_of_ne_finset_zero`, `tsum_eq_sum`, `Equiv.tsum_eq`.

**Here.**
* `ht z v = Im z/|cz + d|²`, `latT P z v = h(ht z v)`, **`pseisS P z = ½ Σ_{v coprime} latT P z v`**.
* `ht_eq_im`, `exists_mat`, `exists_W`, `ht_pos`: `ht z v = Im(gz)` for a `g ∈ W` of bottom row `v`.
* **`eventually_ht_lt`** (local finiteness): near every point only finitely many cosets reach height `≥ a > 0`;
  **`local_sum`**: near every point, `Ψ_P` and `Ψ_{P.lap}` are the same finite sums; `summable_latT`.
* **`pseisS_eq_pseis`**: at every generic point the smooth series is D1's `pseis`; **`pseisH_ae_pseisS`**: `pseisH P` is the
  `L²` class of `pseisS P`.
* **`pseisS_rho`**, **`pseisS_smul`**: `pseisS P` is `W`-invariant at every point (reindexing `v ↦ v A`, `copEquiv`).

**What is not here.** Smoothness and the Laplacian (`Smooth.lean`).
-/

set_option autoImplicit false

noncomputable section

namespace RH.WaveSystem.TrackE2

open MeasureTheory Set Filter Complex Matrix
open UpperHalfPlane hiding I
open RH.BilliardBound (W halfStrip botW botW_mem inStrip generic ae_generic bijective_bot rho rep rep_smul im_rho wel
  wel_smul bezoutMat tile)
open RH.WaveSystem.TrackD1 (pseis pseisH pseisH_ae h_low exists_support im_div_normSq_botW)
open scoped Topology

/-- The coprime pairs `(c, d)`: the cosets `W∞\W`, two to a coset (`±`). -/
abbrev Cop : Type := EisensteinSeries.gammaSet 1 1 0

/-- `Im z / |cz + d|²`: the height of `gz` for `g` of bottom row `v = (c, d)`. -/
def ht (z : ℍ) (v : Fin 2 → ℤ) : ℝ := z.im / Complex.normSq (((v 0 : ℤ) : ℂ) * (z : ℂ) + ((v 1 : ℤ) : ℂ))

/-- The term of the pseudo-Eisenstein series at the coset of bottom row `v`: `h(Im z/|cz + d|²)`. -/
def latT (P : Profile) (z : ℍ) (v : Fin 2 → ℤ) : ℂ := P.h (ht z v)

/-- **The smooth pseudo-Eisenstein series**: `Ψ_P(z) = Σ_{W∞\W} h(Im gz) = ½ Σ_{(c,d)=1} h(Im z/|cz + d|²)`. -/
def pseisS (P : Profile) (z : ℍ) : ℂ := (1 / 2) * ∑' v : Cop, latT P z v

/-! ## 1. Heights at a bottom row -/

theorem ht_eq_im {A : GL (Fin 2) ℤ} {v : Fin 2 → ℤ} (h0 : A.val 1 0 = v 0) (h1 : A.val 1 1 = v 1) (z : ℍ) :
    ht z v = (rho A z).im := by
  rw [im_rho, h0, h1, ht]

theorem exists_mat (v : Cop) : ∃ A : GL (Fin 2) ℤ, A.val 1 0 = (v : Fin 2 → ℤ) 0 ∧ A.val 1 1 = (v : Fin 2 → ℤ) 1 := by
  obtain ⟨u, w, huw⟩ := (EisensteinSeries.mem_gammaSet_one (v : Fin 2 → ℤ)).1 v.2
  exact ⟨bezoutMat u w _ _ huw, rfl, rfl⟩

/-- **Every coset term is a function of the height of one image**: `ht z v = Im(g z)` for a `g ∈ W`. -/
theorem exists_W (v : Cop) : ∃ g : W, ∀ z : ℍ, ht z v = (g • z).im := by
  obtain ⟨A, h0, h1⟩ := exists_mat v
  exact ⟨wel A, fun z => by rw [wel_smul, ht_eq_im h0 h1]⟩

theorem ht_pos (v : Cop) (z : ℍ) : 0 < ht z v := by
  obtain ⟨g, hg⟩ := exists_W v
  rw [hg]
  exact (g • z).im_pos

theorem ht_botW (g : W) (b : Bool) (z : ℍ) : ht z (botW g b) = (g • z).im := im_div_normSq_botW g b z

/-! ## 2. Local finiteness -/

/-- **Near every point only finitely many cosets reach a given height**: for `a > 0` there is a finite set `S` of coprime
pairs with `Im z/|cz + d|² < a` for all `v ∉ S` and all `z` near `z₀`. -/
theorem eventually_ht_lt (z₀ : ℍ) {a : ℝ} (ha : 0 < a) :
    ∃ S : Finset Cop, ∀ᶠ z in 𝓝 z₀, ∀ v : Cop, v ∉ S → ht z v < a := by
  set A : ℝ := |z₀.re| + 1 with hA
  set B : ℝ := z₀.im / 2 with hB
  set M : ℝ := 2 * z₀.im with hM
  have hy0 := z₀.im_pos
  have hB0 : 0 < B := by rw [hB]; positivity
  set r₀ : ℝ := EisensteinSeries.r ⟨⟨A, B⟩, hB0⟩ with hr₀
  have hr0 : 0 < r₀ := EisensteinSeries.r_pos _
  set N : ℝ := M / (a * r₀ ^ 2) + 1 with hN
  have hN1 : M / (a * r₀ ^ 2) < N := by rw [hN]; linarith
  have hN0 : 1 ≤ N := by
    have : 0 ≤ M / (a * r₀ ^ 2) := by rw [hM]; positivity
    linarith
  have hfin : (Metric.closedBall (0 : Fin 2 → ℤ) N).Finite := (isCompact_closedBall _ _).finite_of_discrete
  refine ⟨(hfin.preimage Subtype.val_injective.injOn).toFinset, ?_⟩
  have e1 : ∀ᶠ z in 𝓝 z₀, |z.re| < A :=
    ((continuous_abs.comp UpperHalfPlane.continuous_re).tendsto z₀).eventually
      (gt_mem_nhds (by show |z₀.re| < A; rw [hA]; linarith))
  have e2 : ∀ᶠ z in 𝓝 z₀, B < z.im :=
    (UpperHalfPlane.continuous_im.tendsto z₀).eventually (lt_mem_nhds (by rw [hB]; linarith))
  have e3 : ∀ᶠ z in 𝓝 z₀, z.im < M :=
    (UpperHalfPlane.continuous_im.tendsto z₀).eventually (gt_mem_nhds (by rw [hM]; linarith))
  filter_upwards [e1, e2, e3] with z hz1 hz2 hz3
  intro v hv
  have hvN : N < ‖(v : Fin 2 → ℤ)‖ := by
    simp only [Set.Finite.mem_toFinset, mem_preimage, Metric.mem_closedBall, dist_zero_right, not_le] at hv
    exact hv
  have hv0 : (v : Fin 2 → ℤ) ≠ 0 := by
    intro h
    rw [h, norm_zero] at hvN
    linarith
  have hstrip : z ∈ verticalStrip A B := ⟨hz1.le, hz2.le⟩
  have hrz : r₀ ≤ EisensteinSeries.r z := EisensteinSeries.r_lower_bound_on_verticalStrip z hB0 hstrip
  have hlow := EisensteinSeries.r_mul_max_le z hv0
  set c : ℂ := (((v : Fin 2 → ℤ) 0 : ℤ) : ℂ) * (z : ℂ) + (((v : Fin 2 → ℤ) 1 : ℤ) : ℂ) with hc
  have hnv : 0 < ‖(v : Fin 2 → ℤ)‖ := lt_of_lt_of_le zero_lt_one (hN0.trans hvN.le)
  have h1 : r₀ * ‖(v : Fin 2 → ℤ)‖ ≤ ‖c‖ :=
    (mul_le_mul_of_nonneg_right hrz hnv.le).trans hlow
  have h2 : (r₀ * ‖(v : Fin 2 → ℤ)‖) ^ 2 ≤ Complex.normSq c := by
    rw [Complex.normSq_eq_norm_sq]
    exact pow_le_pow_left₀ (by positivity) h1 2
  have hpos : 0 < Complex.normSq c := lt_of_lt_of_le (by positivity) h2
  have h3 : M < a * (r₀ * ‖(v : Fin 2 → ℤ)‖) ^ 2 := by
    have hv1 : N ≤ ‖(v : Fin 2 → ℤ)‖ ^ 2 := by nlinarith
    have : M / (a * r₀ ^ 2) < ‖(v : Fin 2 → ℤ)‖ ^ 2 := lt_of_lt_of_le hN1 hv1
    rw [div_lt_iff₀ (by positivity)] at this
    nlinarith
  rw [ht, div_lt_iff₀ hpos]
  nlinarith

/-- A profile vanishing for `|u| > R` has its coset terms zero wherever the height is below `e^{−R}`. -/
theorem latT_eq_zero (Q : Profile) {R : ℝ} (hR : ∀ u : ℝ, R < |u| → Q.k u = 0) {v : Cop} {z : ℍ}
    (hz : ht z v < Real.exp (-R)) : latT Q z v = 0 :=
  h_low Q hR (ht_pos v z) hz

/-- **Near every point `Ψ_P` and `Ψ_{P.lap}` are finite sums over one finite set of cosets.** -/
theorem local_sum (P : Profile) (z₀ : ℍ) : ∃ S : Finset Cop, ∀ᶠ z in 𝓝 z₀,
    pseisS P z = (1 / 2) * ∑ v ∈ S, latT P z v ∧ pseisS P.lap z = (1 / 2) * ∑ v ∈ S, latT P.lap z v := by
  obtain ⟨R, -, hR⟩ := exists_support P
  have hR' := lap_window P hR
  obtain ⟨S, hS⟩ := eventually_ht_lt z₀ (Real.exp_pos (-R))
  refine ⟨S, hS.mono fun z hz => ⟨?_, ?_⟩⟩
  · rw [pseisS, tsum_eq_sum fun v hv => latT_eq_zero P hR (hz v hv)]
  · rw [pseisS, tsum_eq_sum fun v hv => latT_eq_zero P.lap hR' (hz v hv)]

theorem summable_latT (P : Profile) (z : ℍ) : Summable fun v : Cop => latT P z v := by
  obtain ⟨R, -, hR⟩ := exists_support P
  obtain ⟨S, hS⟩ := eventually_ht_lt z (Real.exp_pos (-R))
  exact summable_of_ne_finset_zero fun v hv => latT_eq_zero P hR (hS.self_of_nhds v hv)

/-! ## 3. The smooth series is D1's `pseis` at every generic point -/

/-- **At every generic point the smooth pseudo-Eisenstein series is D1's `pseis`.** -/
theorem pseisS_eq_pseis (P : Profile) {z : ℍ} (hz : z ∈ generic) : pseisS P z = pseis P z := by
  set Φ := Equiv.ofBijective _ (bijective_bot hz) with hΦ
  set F : Cop → ℂ := fun v => latT P z v with hFdef
  have hsum : Summable F := summable_latT P z
  have h1 : ∑' v, F v = ∑' p : inStrip z × Bool, F (Φ p) := (Φ.tsum_eq F).symm
  have hF : ∀ p : inStrip z × Bool, F (Φ p) = P.h (((p.1 : W) • z).im) := fun p => by
    simp only [hFdef, hΦ, Equiv.ofBijective_apply, latT]
    rw [ht_botW]
  have hsum' : Summable fun p : inStrip z × Bool => F (Φ p) := Φ.summable_iff.2 hsum
  have h2 : ∑' p : inStrip z × Bool, F (Φ p) = 2 * ∑' g : inStrip z, P.h (((g : W) • z).im) := by
    rw [hsum'.tsum_prod' (fun g => (hasSum_fintype _).summable)]
    simp only [hF, tsum_fintype, Fintype.sum_bool]
    rw [← tsum_mul_left]
    exact tsum_congr fun g => by ring
  have h3 : pseis P z = ∑' g : inStrip z, P.h (((g : W) • z).im) := by
    unfold pseis
    rw [tsum_subtype (inStrip z) (fun g : W => P.h ((g • z).im))]
    refine tsum_congr fun g => ?_
    by_cases h : g • z ∈ halfStrip
    · rw [indicator_of_mem h, indicator_of_mem (show g ∈ inStrip z from h)]
    · rw [indicator_of_notMem h, indicator_of_notMem (show g ∉ inStrip z from h)]
  rw [pseisS, h3, h1, h2]
  ring

theorem pseisS_ae_pseis (P : Profile) : pseisS P =ᵐ[(volume : Measure ℍ)] pseis P := by
  filter_upwards [ae_generic] with z hz using pseisS_eq_pseis P hz

/-- **`pseisH P` is the `L²` class of the smooth series.** -/
theorem pseisH_ae_pseisS (P : Profile) :
    (pseisH P : ℍ → ℂ) =ᵐ[(volume : Measure ℍ).restrict tile] pseisS P := by
  filter_upwards [pseisH_ae P, ae_restrict_of_ae (pseisS_ae_pseis P)] with z h1 h2 using h1.trans h2.symm

/-! ## 4. `W`-invariance at every point -/

theorem isCoprime_vecMul {v : Fin 2 → ℤ} (hv : IsCoprime (v 0) (v 1)) (A : GL (Fin 2) ℤ) :
    IsCoprime ((v ᵥ* A.val) 0) ((v ᵥ* A.val) 1) := by
  obtain ⟨p, q, hpq⟩ := hv
  set w := v ᵥ* A.val with hwdef
  set N := (A⁻¹).val with hNdef
  have hw : v = w ᵥ* N := by
    rw [hwdef, hNdef, Matrix.vecMul_vecMul, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.vecMul_one]
  have h0 : v 0 = w 0 * N 0 0 + w 1 * N 1 0 := by
    conv_lhs => rw [hw]
    simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two]
  have h1 : v 1 = w 0 * N 0 1 + w 1 * N 1 1 := by
    conv_lhs => rw [hw]
    simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two]
  refine ⟨p * N 0 0 + q * N 0 1, p * N 1 0 + q * N 1 1, ?_⟩
  rw [h0, h1] at hpq
  linear_combination hpq

theorem vecMul_mem (A : GL (Fin 2) ℤ) (v : Cop) : (v : Fin 2 → ℤ) ᵥ* A.val ∈ EisensteinSeries.gammaSet 1 1 0 :=
  (EisensteinSeries.mem_gammaSet_one _).2
    (isCoprime_vecMul ((EisensteinSeries.mem_gammaSet_one _).1 v.2) A)

/-- The bijection `v ↦ v A` of the coprime pairs. -/
def copEquiv (A : GL (Fin 2) ℤ) : Cop ≃ Cop where
  toFun v := ⟨(v : Fin 2 → ℤ) ᵥ* A.val, vecMul_mem A v⟩
  invFun v := ⟨(v : Fin 2 → ℤ) ᵥ* (A⁻¹).val, vecMul_mem A⁻¹ v⟩
  left_inv v := by
    apply Subtype.ext
    simp only [Matrix.vecMul_vecMul, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.vecMul_one]
  right_inv v := by
    apply Subtype.ext
    simp only [Matrix.vecMul_vecMul, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.vecMul_one]

/-- The height at `v` of the image `Az` is the height at `v A` of `z`. -/
theorem ht_rho (A : GL (Fin 2) ℤ) (v : Cop) (z : ℍ) : ht (rho A z) v = ht z (copEquiv A v) := by
  obtain ⟨B, h0, h1⟩ := exists_mat v
  have hb : ∀ j : Fin 2, (B * A).val 1 j = ((v : Fin 2 → ℤ) ᵥ* A.val) j := fun j => by
    simp [Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two, h0, h1]
  rw [ht_eq_im h0 h1, ← Equiv.Perm.mul_apply, ← map_mul,
    show ((copEquiv A v : Cop) : Fin 2 → ℤ) = (v : Fin 2 → ℤ) ᵥ* A.val from rfl, ht_eq_im (hb 0) (hb 1)]

/-- **`pseisS P` is invariant under `GL₂(ℤ)`**, at every point. -/
theorem pseisS_rho (P : Profile) (A : GL (Fin 2) ℤ) (z : ℍ) : pseisS P (rho A z) = pseisS P z := by
  unfold pseisS latT
  simp only [ht_rho]
  rw [(copEquiv A).tsum_eq (fun v => P.h (ht z v))]

/-- **`pseisS P` is `W`-invariant**, at every point. -/
theorem pseisS_smul (P : Profile) (g : W) (z : ℍ) : pseisS P (g • z) = pseisS P z := by
  rw [← rep_smul]
  exact pseisS_rho P _ z

end RH.WaveSystem.TrackE2
