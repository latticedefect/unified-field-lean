import Vendor.Whole.Dec30.EinsteinLimit.OnlyTime
import Vendor.Whole.Dec30.EinsteinLimit.OnlySlow
import Vendor.Whole.Dec30.EinsteinLimit.OnlyNear
import Vendor.Whole.Dec30.EinsteinLimit.OnlyFloor

/-!
# Root II with the two limits together: the third demand, and the target

* **`onlySolutions_rate`**: what unit states of bounded energy of the lattices follow solves Einstein's field equations for `P` and `P'`.
* **`rootIIJoint`**: `RootIIJoint`, all three demands, no hypothesis.
* `weakLaw_of_follow`: what such states follow obeys the two conservation laws of the lattice, tested. At each `ħ` the fast part of the state is split off (`exists_slow`), the law holds for the rest up to the errors (`weak_step`), the states sit on the path (`concentrate`),
  the whole energy is bounded (`lowest_le`), and the errors tend to `0`: first `ħ → 0`, then the two numbers `ρ` and `k`.

What it does not say: the lattice does not know the momentum constraint. It has the field equations for `P` and `P'`, and the states also follow wave maps with a total momentum round the circle (`follows_nonzero_flux`). The proof on paper is `ONLY.md`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.EinsteinLimit

open Set Filter MeasureTheory UpperHalfPlane RH.BilliardBound RH.GravityLaw.ManyPoints RH.GravityLaw.Root RH.GravityLaw.RootIILimit

open scoped Topology ContDiff InnerProductSpace ComplexConjugate BoundedContinuousFunction

variable {N : ℕ}

/-! ## 1. The part of a state that is far from the path, as a continuous function of the time -/

/-- `1` where some point is `ρ/2` away from `q`, `0` where all points are within `ρ/4`. -/
def awayF (ρ : ℝ) (q : Fin N → ℂ) (z : Fin N → ℍ) : ℝ := min 1 (max 0 (4 / ρ * ‖cz z - q‖ - 1))

theorem awayF_nonneg (ρ : ℝ) (q : Fin N → ℂ) (z : Fin N → ℍ) : 0 ≤ awayF ρ q z := le_min zero_le_one (le_max_left _ _)

theorem awayF_le_one (ρ : ℝ) (q : Fin N → ℂ) (z : Fin N → ℍ) : awayF ρ q z ≤ 1 := min_le_left _ _

theorem abs_clamp_le (a b : ℝ) : |min 1 (max 0 a) - min 1 (max 0 b)| ≤ |a - b| := by
  refine (abs_min_sub_min_le_max 1 _ 1 _).trans ?_
  rw [sub_self, abs_zero, max_eq_right (abs_nonneg _)]
  refine (abs_max_sub_max_le_max 0 _ 0 _).trans ?_
  rw [sub_self, abs_zero, max_eq_right (abs_nonneg _)]

theorem continuous_cz : Continuous fun z : Fin N → ℍ => cz z := continuous_pi fun i => UpperHalfPlane.continuous_coe.comp (continuous_apply i)

def awayB (ρ : ℝ) (q : Fin N → ℂ) : (Fin N → ℍ) →ᵇ ℂ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun z => ((awayF ρ q z : ℝ) : ℂ)) (Complex.continuous_ofReal.comp (continuous_const.min (continuous_const.max ((continuous_const.mul (continuous_cz.sub continuous_const).norm).sub continuous_const)))) 1 fun z => by
    rw [Complex.norm_real, Real.norm_of_nonneg (awayF_nonneg _ _ _)]; exact awayF_le_one _ _ _

theorem away_ae (ρ : ℝ) (q : Fin N → ℂ) (f : HN N) : ∀ᵐ z ∂muN N, ‖(mulOp (awayB ρ q) f : HN N) z‖ = awayF ρ q z * ‖f z‖ := by
  filter_upwards [mulOp_ae (awayB ρ q) f] with z hz
  rw [hz, norm_mul, show awayB ρ q z = ((awayF ρ q z : ℝ) : ℂ) from rfl, Complex.norm_real, Real.norm_of_nonneg (awayF_nonneg _ _ _)]

theorem away_le_norm (ρ : ℝ) (q : Fin N → ℂ) (f : HN N) : ‖mulOp (awayB ρ q) f‖ ≤ ‖f‖ := by
  refine Lp.norm_le_norm_of_ae_le ?_
  filter_upwards [away_ae ρ q f] with z hz
  rw [hz]; exact mul_le_of_le_one_left (norm_nonneg _) (awayF_le_one _ _ _)

theorem ind_ae {A : Set (Fin N → ℍ)} (hA : MeasurableSet A) (f : HN N) : ∀ᵐ z ∂muN N, (z ∈ A → ‖(indV hA f : HN N) z‖ = ‖f z‖) ∧ (z ∉ A → ‖(indV hA f : HN N) z‖ = 0) := by
  filter_upwards [indV_ae hA f] with z hz
  exact ⟨fun h => by rw [hz, indicator_of_mem h], fun h => by rw [hz, indicator_of_notMem h, norm_zero]⟩

theorem far_le_away {ρ : ℝ} (hρ : 0 < ρ) (q : Fin N → ℂ) (f : HN N) : ‖indV (measurableSet_far (ρ / 2) q) f‖ ≤ ‖mulOp (awayB ρ q) f‖ := by
  refine Lp.norm_le_norm_of_ae_le ?_
  filter_upwards [away_ae ρ q f, ind_ae (measurableSet_far (ρ / 2) q) f] with z hz h2
  rw [hz]
  by_cases h : z ∈ far (ρ / 2) q
  · obtain ⟨j, hj⟩ := h
    have h1 : ρ / 2 ≤ ‖cz z - q‖ := hj.trans (norm_le_pi_norm (cz z - q) j)
    have h3 : awayF ρ q z = 1 := by
      refine min_eq_left (le_max_of_le_right ?_)
      have : 4 / ρ * (ρ / 2) ≤ 4 / ρ * ‖cz z - q‖ := mul_le_mul_of_nonneg_left h1 (by positivity)
      have e : 4 / ρ * (ρ / 2) = 2 := by field_simp; norm_num
      linarith
    rw [h2.1 ⟨j, hj⟩, h3, one_mul]
  · rw [h2.2 h]; exact mul_nonneg (awayF_nonneg _ _ _) (norm_nonneg _)

theorem away_le_far {ρ : ℝ} (hρ : 0 < ρ) (q : Fin N → ℂ) (f : HN N) : ‖mulOp (awayB ρ q) f‖ ≤ ‖indV (measurableSet_far (ρ / 4) q) f‖ := by
  refine Lp.norm_le_norm_of_ae_le ?_
  filter_upwards [away_ae ρ q f, ind_ae (measurableSet_far (ρ / 4) q) f] with z hz h2
  rw [hz]
  by_cases h : z ∈ far (ρ / 4) q
  · rw [h2.1 h]; exact mul_le_of_le_one_left (norm_nonneg _) (awayF_le_one _ _ _)
  · have h1 : ‖cz z - q‖ ≤ ρ / 4 := (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j => by
      by_contra hc
      exact h ⟨j, (not_le.1 hc).le⟩
    have h3 : awayF ρ q z = 0 := by
      have : 4 / ρ * ‖cz z - q‖ ≤ 4 / ρ * (ρ / 4) := mul_le_mul_of_nonneg_left h1 (by positivity)
      have e : 4 / ρ * (ρ / 4) = 1 := by field_simp
      rw [awayF, max_eq_left (by linarith)]; exact min_eq_right zero_le_one
    rw [h3, zero_mul]; exact norm_nonneg _

theorem away_diff {ρ : ℝ} (hρ : 0 < ρ) (q q' : Fin N → ℂ) (f f' : HN N) : |‖mulOp (awayB ρ q) f‖ - ‖mulOp (awayB ρ q') f'‖| ≤ ‖f - f'‖ + 4 / ρ * ‖q - q'‖ * ‖f'‖ := by
  have h1 : ‖mulOp (awayB ρ q) f' - mulOp (awayB ρ q') f'‖ ≤ 4 / ρ * ‖q - q'‖ * ‖f'‖ := by
    refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
    filter_upwards [Lp.coeFn_sub (mulOp (awayB ρ q) f') (mulOp (awayB ρ q') f'), mulOp_ae (awayB ρ q) f', mulOp_ae (awayB ρ q') f'] with z a b c
    rw [a, Pi.sub_apply, b, c, ← sub_mul, norm_mul, show awayB ρ q z = ((awayF ρ q z : ℝ) : ℂ) from rfl, show awayB ρ q' z = ((awayF ρ q' z : ℝ) : ℂ) from rfl, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    refine (abs_clamp_le _ _).trans ?_
    rw [show 4 / ρ * ‖cz z - q‖ - 1 - (4 / ρ * ‖cz z - q'‖ - 1) = 4 / ρ * (‖cz z - q‖ - ‖cz z - q'‖) by ring, abs_mul, abs_of_pos (by positivity)]
    refine mul_le_mul_of_nonneg_left ((abs_norm_sub_norm_le _ _).trans (le_of_eq ?_)) (by positivity)
    rw [sub_sub_sub_cancel_left, norm_sub_rev]
  have h2 : ‖mulOp (awayB ρ q) (f - f')‖ ≤ ‖f - f'‖ := away_le_norm _ _ _
  refine (abs_norm_sub_norm_le _ _).trans ?_
  have e : mulOp (awayB ρ q) f - mulOp (awayB ρ q') f' = mulOp (awayB ρ q) (f - f') + (mulOp (awayB ρ q) f' - mulOp (awayB ρ q') f') := by rw [map_sub]; abel
  rw [e]
  exact (norm_add_le _ _).trans (add_le_add h2 h1)

theorem continuous_away {ρ : ℝ} (hρ : 0 < ρ) {σ τ : ℝ} {q : ℝ → Fin N → ℂ} (hq : ContinuousOn q (Icc σ τ)) {Y : ℝ → HN N} (hY : ContinuousOn Y (Icc σ τ)) : ContinuousOn (fun t => ‖mulOp (awayB ρ (q t)) (Y t)‖) (Icc σ τ) := fun t ht => by
  rw [ContinuousWithinAt, tendsto_iff_dist_tendsto_zero]
  have h : Tendsto (fun s => ‖Y s - Y t‖ + 4 / ρ * ‖q s - q t‖ * ‖Y t‖) (𝓝[Icc σ τ] t) (𝓝 (‖Y t - Y t‖ + 4 / ρ * ‖q t - q t‖ * ‖Y t‖)) :=
    ((hY t ht).sub tendsto_const_nhds).norm.add ((((hq t ht).sub tendsto_const_nhds).norm.const_mul _).mul_const _)
  simp only [sub_self, norm_zero, mul_zero, zero_mul, add_zero] at h
  exact squeeze_zero (fun _ => dist_nonneg) (fun s => away_diff hρ _ _ _ _) h

theorem Path.cont_smp {L σ τ : ℝ} {w : ℝ × ℝ → ℂ} (hw : Path L σ τ w) (n : ℕ) : ContinuousOn (smp' L n w) (Icc σ τ) :=
  continuousOn_pi.2 fun j => hw.cont.comp (f := fun t : ℝ => (t, (j : ℝ) * (L / ((n : ℝ) + 1)))) (by fun_prop : Continuous fun t : ℝ => (t, (j : ℝ) * (L / ((n : ℝ) + 1)))).continuousOn fun t ht => ⟨ht, mem_univ _⟩

/-! ## 2. `ħ → 0` -/

theorem ptsN_facts : (Tendsto (fun ħ : ℝ => 1 / ((ptsN ħ : ℝ) + 1)) (𝓝[>] 0) (𝓝 0)) ∧ (Tendsto (fun ħ : ℝ => ħ * ((ptsN ħ : ℝ) + 1) ^ 2) (𝓝[>] 0) (𝓝 0)) ∧ ∀ᶠ ħ in 𝓝[>] (0 : ℝ), 1 ≤ ptsN ħ := by
  refine ⟨tendsto_one_div_add_atTop_nhds_zero_nat.comp tendsto_ptsN, ?_, tendsto_ptsN.eventually_ge_atTop 1⟩
  refine squeeze_zero' ?_ ?_ tendsto_ptsN_small
  · filter_upwards [self_mem_nhdsWithin] with ħ hħ
    have : 0 < ħ := hħ
    positivity
  · filter_upwards [self_mem_nhdsWithin] with ħ hħ
    have hħ : 0 < ħ := hħ
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) (ptsN ħ)]) (by norm_num)) hħ.le

/-- **What states of bounded energy follow obeys the two conservation laws.** -/
theorem weakLaw_of_follow {κ : Type*} (T : WaveSystem κ) {L σ τ : ℝ} (hL : 0 < L) (hστ : σ < τ) {V : ℝ → ∀ n : ℕ, ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1)}
    (hV : ∀ ħ, 0 < ħ → ∀ n, IsLatticeFlow T L (gRen (fun _ _ => 1) ħ) (cCl ħ) n (V ħ n)) {wH : ℝ × ℝ → ℍ} (hw : Path L σ τ fun r => (wH r : ℂ)) {x : ∀ ħ, HN (ptsN ħ + 1)} (hx : ∀ ħ, 0 < ħ → ‖x ħ‖ = 1)
    {E : ℝ} (hE : ∀ᶠ ħ in 𝓝[>] (0 : ℝ), ∀ t ∈ Icc σ τ, EnergyLe T L ħ (ptsN ħ) t E (V ħ (ptsN ħ) t 0 (x ħ)))
    (hf : ∀ t ∈ Icc σ τ, ∀ (v : ℕ) (h : Test L), Tendsto (fun ħ => ⟪x ħ, (latGowdy T L ħ (ptsN ħ) obsO (V ħ (ptsN ħ))).W t v h (x ħ)⟫_ℂ) (𝓝[>] 0)
      (𝓝 (Complex.exp (((∫ θ in (0 : ℝ)..L, h.1 θ * (obsO v).1 (wH (t, θ)) : ℝ) : ℂ) * Complex.I)))) : WeakLaw L σ τ fun r => (wH r : ℂ) := by
  intro α β φ hφ hφs h
  obtain ⟨w, hwd⟩ : ∃ w : ℝ × ℝ → ℂ, w = fun r => (wH r : ℂ) := ⟨_, rfl⟩
  rw [← hwd] at hw ⊢
  -- the cut-off round the path
  have hKc : IsCompact (w '' (Icc σ τ ×ˢ Icc 0 L)) := (isCompact_Icc.prod isCompact_Icc).image_of_continuousOn (hw.cont.mono (prod_mono_right (subset_univ _)))
  obtain ⟨ρ₁, hρ₁, hsub⟩ := hKc.exists_cthickening_subset_open isOpen_tileC (by rintro _ ⟨r, hr, rfl⟩; exact hw.inside r.1 hr.1 r.2)
  obtain ⟨χ, U, hχ, hUK⟩ := exists_cutF hKc.cthickening hsub
  have hU : ∀ t ∈ Icc σ τ, ∀ θ, ∀ z : ℂ, ‖z - w (t, θ)‖ ≤ ρ₁ → z ∈ U := fun t ht θ z hz => by
    obtain ⟨y, hy, hy'⟩ : ∃ y ∈ Ico (0 : ℝ) L, w (t, θ) = w (t, y) := by
      have hp : Function.Periodic (fun θ => w (t, θ)) L := fun θ => hw.periodic t ht θ
      exact hp.exists_mem_Ico₀ hL θ
    refine hUK (Metric.mem_cthickening_of_dist_le z (w (t, y)) ρ₁ _ ⟨(t, y), ⟨ht, Ico_subset_Icc_self hy⟩, rfl⟩ ?_)
    rw [dist_eq_norm, ← hy']; exact hz
  -- the whole energy
  obtain ⟨C₀, c₀, hC₀, hc₀, hfloor⟩ := lowest_le (L := L) (σ := σ) hL
  obtain ⟨E', hE'⟩ : ∃ E' : ℝ, E' = max (E + C₀) 0 := ⟨_, rfl⟩
  have hE'0 : 0 ≤ E' := hE' ▸ le_max_right _ _
  have htot : ∀ᶠ ħ in 𝓝[>] (0 : ℝ), ∀ t ∈ Icc σ τ, ∃ q : QN (ptsN ħ + 1), embN (ptsN ħ + 1) q = V ħ (ptsN ħ) t 0 (x ħ) ∧
      ħ * rate L (gRen (fun _ _ => 1) ħ) (cCl ħ) (ptsN ħ) t * energyN (ptsN ħ + 1) (eps (gRen (fun _ _ => 1) ħ) (ptsN ħ) t) q ≤ E' := by
    filter_upwards [self_mem_nhdsWithin, hE, tendsto_ptsN_small.eventually (gt_mem_nhds hc₀)] with ħ hħ h1 h2 t ht
    have hħ : 0 < ħ := hħ
    obtain ⟨q, a, b⟩ := energy_total T (by rw [LinearIsometryEquiv.norm_map, hx ħ hħ]) (h1 t ht) (hfloor T (ptsN ħ) ħ t hħ (le_of_lt h2) ht.1)
    exact ⟨q, a, b.trans (hE' ▸ le_max_left _ _)⟩
  -- the states sit on the path
  have hconc : ∀ t ∈ Icc σ τ, ∀ ρ : ℝ, 0 < ρ → Tendsto (fun ħ => ‖indV (measurableSet_far ρ (smp' L (ptsN ħ) w t)) (V ħ (ptsN ħ) t 0 (x ħ))‖) (𝓝[>] 0) (𝓝 0) := fun t ht ρ hρ => by
    have hcw : Continuous fun θ => wH (t, θ) := by
      rw [UpperHalfPlane.isOpenEmbedding_coe.isEmbedding.continuous_iff]
      have := hw.cont.comp (f := fun θ : ℝ => (t, θ)) (by fun_prop : Continuous fun θ : ℝ => (t, θ)).continuousOn (s := univ) fun θ _ => ⟨ht, mem_univ _⟩
      rw [hwd] at this
      exact continuousOn_univ.1 this
    have hper : ∀ θ, wH (t, θ + L) = wH (t, θ) := fun θ => UpperHalfPlane.ext (by have := hw.periodic t ht θ; rw [hwd] at this; exact this)
    have hin : ∀ θ, wH (t, θ) ∈ tile := fun θ => coe_mem_tileC.1 (by have := hw.inside t ht θ; rw [hwd] at this; exact this)
    have key := concentrate hL hcw hper hin tendsto_ptsN (y := fun ħ => V ħ (ptsN ħ) t 0 (x ħ)) (E := 2 * L * Real.exp (2 * t) * E')
      (by filter_upwards [self_mem_nhdsWithin] with ħ hħ using by rw [LinearIsometryEquiv.norm_map, hx ħ hħ])
      (by
        filter_upwards [self_mem_nhdsWithin, htot] with ħ hħ h1
        have hħ : 0 < ħ := hħ
        obtain ⟨q, a, b⟩ := h1 t ht
        refine ⟨q, a, ?_⟩
        have hε : eps (gRen (fun _ _ => 1) ħ) (ptsN ħ) t = Real.exp (-2 * t) / ħ ^ 2 := by rw [gRen_eps (ptsN ħ) (by simpa using hħ.le), mul_one]
        have hr : ħ * rate L (gRen (fun _ _ => 1) ħ) (cCl ħ) (ptsN ħ) t = ħ ^ 2 * (((ptsN ħ : ℝ) + 1) / (2 * L)) := by rw [gRen_rate (ptsN ħ) (by simpa using hħ) hL]; ring
        have h2 : eps (gRen (fun _ _ => 1) ħ) (ptsN ħ) t * meanV (V ħ (ptsN ħ) t 0 (x ħ)) ≤ energyN (ptsN ħ + 1) (eps (gRen (fun _ _ => 1) ħ) (ptsN ħ) t) q := by
          rw [← a]
          exact le_add_of_nonneg_left (Finset.sum_nonneg fun i _ => by positivity)
        have h3 := (mul_le_mul_of_nonneg_left h2 (show 0 ≤ ħ * rate L (gRen (fun _ _ => 1) ħ) (cCl ħ) (ptsN ħ) t by rw [hr]; positivity)).trans b
        rw [hr, hε] at h3
        have hexp : Real.exp (2 * t) * Real.exp (-2 * t) = 1 := by rw [← Real.exp_add]; simp
        have e1 : ((ptsN ħ : ℝ) + 1) * meanV (V ħ (ptsN ħ) t 0 (x ħ)) = 2 * L * Real.exp (2 * t) * (ħ ^ 2 * (((ptsN ħ : ℝ) + 1) / (2 * L)) * (Real.exp (-2 * t) / ħ ^ 2 * meanV (V ħ (ptsN ħ) t 0 (x ħ)))) := by
          have e0 : 2 * L * Real.exp (2 * t) * (ħ ^ 2 * (((ptsN ħ : ℝ) + 1) / (2 * L)) * (Real.exp (-2 * t) / ħ ^ 2 * meanV (V ħ (ptsN ħ) t 0 (x ħ)))) =
              ((ptsN ħ : ℝ) + 1) * meanV (V ħ (ptsN ħ) t 0 (x ħ)) * (Real.exp (2 * t) * Real.exp (-2 * t)) := by
            obtain ⟨a₁, ha₁⟩ : ∃ a₁, a₁ = Real.exp (2 * t) := ⟨_, rfl⟩
            obtain ⟨a₂, ha₂⟩ : ∃ a₂, a₂ = Real.exp (-2 * t) := ⟨_, rfl⟩
            rw [← ha₁, ← ha₂]; field_simp
          rw [e0, hexp, mul_one]
        show ((ptsN ħ : ℝ) + 1) * meanV (V ħ (ptsN ħ) t 0 (x ħ)) ≤ _
        rw [e1]
        exact mul_le_mul_of_nonneg_left h3 (by positivity))
      (fun v h => by
        refine (hf t ht v h).congr' ?_
        filter_upwards [self_mem_nhdsWithin] with ħ hħ
        have hflow := hV ħ hħ (ptsN ħ)
        have e2 : V ħ (ptsN ħ) 0 t (V ħ (ptsN ħ) t 0 (x ħ)) = x ħ := by
          have := congrArg (fun S : HN (ptsN ħ + 1) ≃ₗᵢ[ℂ] HN (ptsN ħ + 1) => S (x ħ)) (hflow.comp 0 t 0)
          rw [hflow.refl] at this
          exact this
        have e3 := (V ħ (ptsN ħ) 0 t).inner_map_map (V ħ (ptsN ħ) t 0 (x ħ)) (phaseOp (smear L (fun _ => obsO) (ptsN ħ) v h) (V ħ (ptsN ħ) t 0 (x ħ)))
        rw [e2] at e3
        exact e3) hρ
    subst hwd
    exact key
  -- one value of ħ
  obtain ⟨C, ρ₀, hC, hρ₀, hstep⟩ := weak_step hL hστ hE'0 hw hχ hρ₁ hU α β h hφ hφs
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = |(∫ t in σ..τ, deriv φ t * ∫ θ in (0 : ℝ)..L, h.1 θ * cur α β (w (t, θ)) (dt w (t, θ))) - ∫ t in σ..τ, φ t * Real.exp (-2 * t) * ∫ θ in (0 : ℝ)..L, (Test.D h).1 θ * cur α β (w (t, θ)) (dθ w (t, θ))| := ⟨_, rfl⟩
  rw [← hX] at hstep
  have hlim : ∀ ρ k : ℝ, 0 < ρ → ρ ≤ ρ₀ → 0 < k → k ≤ 1 → X ≤ C * ((τ - σ) * (ρ + √k)) := fun ρ k hρ hρρ hk hk1 => by
    obtain ⟨Λ, hΛ, hslow⟩ := exists_slow hE'0 hk
    obtain ⟨e, he⟩ : ∃ e : ℝ → ℝ → ℝ, e = fun ħ t => ‖mulOp (awayB ρ (smp' L (ptsN ħ) w t)) (V ħ (ptsN ħ) t 0 (x ħ))‖ := ⟨_, rfl⟩
    have he0 : ∀ ħ t, 0 ≤ e ħ t := fun ħ t => he ▸ norm_nonneg _
    have he1 : ∀ ħ, 0 < ħ → ∀ t, e ħ t ≤ 1 := fun ħ hħ t => by
      rw [he]; exact (away_le_norm _ _ _).trans (by rw [LinearIsometryEquiv.norm_map, hx ħ hħ])
    have hec : ∀ ħ, 0 < ħ → ContinuousOn (e ħ) (Icc σ τ) := fun ħ hħ => by
      rw [he]; exact continuous_away hρ (hw.cont_smp _) ((hV ħ hħ (ptsN ħ)).continuous 0 (x ħ)).continuousOn
    have hu : uIcc σ τ = Icc σ τ := uIcc_of_le hστ.le
    -- the mean over the time tends to zero
    have hint : Tendsto (fun ħ => ∫ t in σ..τ, e ħ t) (𝓝[>] 0) (𝓝 0) := by
      have := intervalIntegral.tendsto_integral_filter_of_dominated_convergence (μ := volume) (a := σ) (b := τ) (F := e) (f := fun _ => 0) (l := 𝓝[>] (0 : ℝ)) (fun _ => 1)
        (by
          filter_upwards [self_mem_nhdsWithin] with ħ hħ
          refine ((hec ħ hħ).mono ?_).aestronglyMeasurable measurableSet_uIoc
          rw [uIoc_of_le hστ.le]; exact Ioc_subset_Icc_self)
        (by
          filter_upwards [self_mem_nhdsWithin] with ħ hħ
          exact ae_of_all _ fun t _ => by rw [Real.norm_of_nonneg (he0 ħ t)]; exact he1 ħ hħ t)
        intervalIntegrable_const
        (ae_of_all _ fun t ht => by
          rw [uIoc_of_le hστ.le] at ht
          refine squeeze_zero (fun ħ => he0 ħ t) (fun ħ => ?_) (hconc t (Ioc_subset_Icc_self ht) (ρ / 4) (by positivity))
          rw [he]; exact away_le_far hρ _ _)
      simpa using this
    obtain ⟨p1, p2, p3⟩ := ptsN_facts
    have hħ0 : Tendsto (fun ħ : ℝ => ħ) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    -- the bound at one value
    obtain ⟨R, hR⟩ : ∃ R : ℝ → ℝ, R = fun ħ => C * ((τ - σ) * (ρ + √k + 1 / ((ptsN ħ : ℝ) + 1) + ħ * ((ptsN ħ : ℝ) + 1) ^ 2 / ρ ^ 2 + (1 + √(k * Λ)) * ħ) + (1 + √(k * Λ)) * ∫ t in σ..τ, e ħ t) := ⟨_, rfl⟩
    have hRlim : Tendsto R (𝓝[>] 0) (𝓝 (C * ((τ - σ) * (ρ + √k)))) := by
      have := (((((tendsto_const_nhds (x := ρ + √k)).add p1).add (p2.div_const (ρ ^ 2))).add (hħ0.const_mul (1 + √(k * Λ)))).const_mul (τ - σ)).add (hint.const_mul (1 + √(k * Λ))) |>.const_mul C
      rw [hR]
      simpa using this
    refine ge_of_tendsto hRlim ?_
    filter_upwards [self_mem_nhdsWithin, htot, p3, p2.eventually (gt_mem_nhds one_pos)] with ħ hħ h1 hn hx1
    have hħ : 0 < ħ := hħ
    have hflow := hV ħ hħ (ptsN ħ)
    obtain ⟨q, a, b⟩ := h1 σ (left_mem_Icc.2 hστ.le)
    have hy : ‖embN (ptsN ħ + 1) q‖ = 1 := by rw [a, LinearIsometryEquiv.norm_map, hx ħ hħ]
    obtain ⟨μ, hμ, F, F', hS⟩ := hslow T hL hħ hn hστ.le hflow q hy.le b ħ hħ
    have hcomp : ∀ t, V ħ (ptsN ħ) t σ (embN (ptsN ħ + 1) q) = V ħ (ptsN ħ) t 0 (x ħ) := fun t => by
      rw [a]; exact congrArg (fun S : HN (ptsN ħ + 1) ≃ₗᵢ[ℂ] HN (ptsN ħ + 1) => S (x ħ)) (hflow.comp 0 σ t)
    have h2 := hstep (e := e ħ) hn hħ hx1.le hk hk1 hμ.1 hρ hρρ hS hy (hec ħ hħ) (fun t _ => by rw [hcomp, he]; exact far_le_away hρ _ _) fun t _ => he1 ħ hħ t
    refine h2.trans ?_
    rw [hR]
    refine mul_le_mul_of_nonneg_left ?_ hC
    have ie : IntervalIntegrable (e ħ) volume σ τ := ContinuousOn.intervalIntegrable (hu ▸ hec ħ hħ)
    obtain ⟨c1, hc1⟩ : ∃ c1 : ℝ, c1 = ρ + √k + 1 / ((ptsN ħ : ℝ) + 1) + ħ * ((ptsN ħ : ℝ) + 1) ^ 2 / ρ ^ 2 + (1 + √(k * μ)) * ħ := ⟨_, rfl⟩
    have e1 : ∫ t in σ..τ, errQ ħ (ptsN ħ) k μ ρ (e ħ t) = (τ - σ) * c1 + (1 + √(k * μ)) * ∫ t in σ..τ, e ħ t := by
      have : (fun t => errQ ħ (ptsN ħ) k μ ρ (e ħ t)) = fun t => c1 + (1 + √(k * μ)) * e ħ t := funext fun t => by rw [errQ, hc1]; ring
      rw [this, intervalIntegral.integral_add intervalIntegrable_const (ie.const_mul _), intervalIntegral.integral_const, intervalIntegral.integral_const_mul, smul_eq_mul]
    have hsq : √(k * μ) ≤ √(k * Λ) := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hμ.2 hk.le)
    have hi0 : 0 ≤ ∫ t in σ..τ, e ħ t := intervalIntegral.integral_nonneg hστ.le fun t _ => he0 ħ t
    have hts : 0 ≤ τ - σ := by linarith
    rw [e1, hc1]
    gcongr
  -- the two numbers tend to zero
  have hzero : X ≤ 0 := by
    refine le_of_forall_pos_le_add fun δ hδ => ?_
    rw [zero_add]
    obtain ⟨s, hs⟩ : ∃ s : ℝ, s = min (min ρ₀ 1) (δ / (2 * (C * (τ - σ) + 1))) := ⟨_, rfl⟩
    have hts : 0 < τ - σ := by linarith
    have hs0 : 0 < s := by rw [hs]; positivity
    have hs1 : s ≤ 1 := hs ▸ (min_le_left _ _).trans (min_le_right _ _)
    have h1 := hlim s (s ^ 2) hs0 (hs ▸ (min_le_left _ _).trans (min_le_left _ _)) (by positivity) (pow_le_one₀ hs0.le hs1)
    rw [Real.sqrt_sq hs0.le] at h1
    have h2 : s ≤ δ / (2 * (C * (τ - σ) + 1)) := hs ▸ min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h2
    nlinarith [mul_nonneg hC hts.le]
  have h0 : X = 0 := le_antisymm hzero (hX ▸ abs_nonneg _)
  rw [hX, abs_eq_zero, sub_eq_zero] at h0
  exact h0

/-! ## 3. The third demand, and the target -/

/-- **What is followed solves the field equations for `P` and `P'`.** On `⌈ħ^(−1/49)⌉` points, with the observables `obsO`, for every wave system and every evolution of the lattices: if unit states of bounded energy follow a periodic metric of class `C²` inside the table, then the metric solves
Einstein's field equations for `P` and `P'`. The third demand of `RootIIJoint`. -/
theorem onlySolutions_rate {κ : Type*} (T : WaveSystem κ) {L : ℝ} (hL : 0 < L) (V : ℝ → ∀ n : ℕ, ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1))
    (hV : ∀ ħ, 0 < ħ → ∀ n, IsLatticeFlow T L (gRen (fun _ _ => 1) ħ) (cCl ħ) n (V ħ n)) : OnlySolutions T L obsO V ptsN := by
  intro P P' τ₀ τ₁ x hP hP' pP pP' ⟨g, hg⟩ hF
  refine fieldEquations_of_weakLaw hL hP hP' pP pP' hg fun σ τ h0 h1 h2 => ?_
  obtain ⟨E, hE⟩ := hF.energy
  have hsub : ∀ t ∈ Icc σ τ, t ∈ Icc τ₀ τ₁ := fun t ht => ⟨h0.le.trans ht.1, ht.2.trans h2.le⟩
  refine weakLaw_of_follow T hL h1 hV (wH := fun r => g • gowdyPt P P' (Gowdy.pt r.1 r.2)) (path_of_metric h0 h2 hP hP' pP pP' hg) hF.unit (hE.mono fun ħ h t ht => h t (hsub t ht)) fun t ht v h => ?_
  have hint : (∫ θ in (0 : ℝ)..L, h.1 θ * (obsO v).1 (g • gowdyPt P P' (Gowdy.pt t θ))) = ∫ θ in (0 : ℝ)..L, h.1 θ * (obsO v).1 (gowdyPt P P' (Gowdy.pt t θ)) :=
    intervalIntegral.integral_congr fun θ _ => by show _ * _ = _ * _; rw [(obsO v).2 g]
  simp only [hint]
  exact hF.fields t (hsub t ht) v h

/-- **Root II, with the two limits taken together.** For every wave system and every length of the circle the quantum lattices of tables, with Planck's constant `ħ`, not renormalised, on `⌈ħ^(−1/49)⌉ + 1` points, follow as `ħ → 0`, by states of bounded energy, every Gowdy
solution of Einstein's vacuum equations in the table; and what such states follow solves Einstein's field equations for `P` and `P'`. The equations for `λ`, with the momentum constraint, do not follow (`followed_not_vacuum`). No hypothesis. -/
theorem rootIIJoint : RootIIJoint := fun T L hL => by
  obtain ⟨-, V, -, hV⟩ := exists_obs_flows T hL
  exact ⟨obsO, V, ptsN, obsO_separating, hV, ⟨1 / 49, by norm_num, .of_forall ptsN_ge⟩, everySolution_rate T hL obsO V hV, onlySolutions_rate T hL V hV⟩

end RH.GravityLaw.EinsteinLimit

#print axioms RH.GravityLaw.EinsteinLimit.weakLaw_of_follow
#print axioms RH.GravityLaw.EinsteinLimit.onlySolutions_rate
#print axioms RH.GravityLaw.EinsteinLimit.rootIIJoint
