import Vendor.Whole.Dec24.GravityLaw.QuantumWalls.CutWave
import Vendor.Whole.Dec21.BilliardBound.Gradient

/-!
# The cut-off is removed

`pair_tendsto`: against an `L²` function odd under the relabellings, `(hypLap + κ)` of the cut-off Hecke wave tends to `(λ + κ)` times
the wave, `λ = ¼ + (Im s)²`, over the big table, that is six times over the tile.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.QuantumWalls

open MeasureTheory Set Filter UpperHalfPlane
open scoped Topology
open RH.GravityLaw.BianchiNine RH.BilliardBound
open RH.Paths.Scattering (hypLap)
open scoped ComplexConjugate ContDiff ENNReal

variable {ψ : ℂ → ℂ} {s : ℂ} {lam : ℕ → ℂ} {Y : ℝ}

theorem hypLap_conj (Θ : ℂ → ℂ) (z : ℂ) : hypLap (fun w => conj (Θ w)) z = conj (hypLap Θ z) := by
  have h : ∀ (f : ℝ → ℂ) (x : ℝ), deriv (fun y => conj (f y)) x = conj (deriv f x) := fun f x => deriv.star (f := f) (x := x)
  simp only [hypLap, h, map_mul, map_neg, map_pow, map_add, Complex.conj_ofReal]

/-- The eigenvalue of the wave. -/
def ev (s : ℂ) : ℝ := 1 / 4 + s.im ^ 2

theorem wave_lap (h : HeckeWave ψ s lam) (z : ℍ) : hypLap ψ z = (ev s : ℂ) * ψ z := by
  rw [h.lap z, RH.GravityLaw.WaveBasis.lap_eq h]; rfl

theorem wave_memLp (h : HeckeWave ψ s lam) : MemLp (fun z : ℍ => ψ z) 2 ((volume : Measure ℍ).restrict tile) :=
  memLp_of_sq h.continuous_upper h.lintegral_tile_ne_top

theorem continuous_dy (h : HeckeWave ψ s lam) : Continuous fun z : ℍ => (z.im : ℂ) * py ψ (z.re, z.im) := by
  have h1 : ContDiffOn ℝ 1 ψ upper := by exact_mod_cast h.smooth 1
  refine continuous_im'.mul ?_
  exact (continuousOn_py h1).comp_continuous (UpperHalfPlane.continuous_re.prodMk UpperHalfPlane.continuous_im) fun z => z.im_pos

/-- The wave has finite energy, so `y ∂_y ψ` is square-integrable on the tile. -/
theorem wave_memLp_dy (h : HeckeWave ψ s lam) :
    MemLp (fun z : ℍ => (z.im : ℂ) * py ψ (z.re, z.im)) 2 ((volume : Measure ℍ).restrict tile) := by
  have h1 : ContDiffOn ℝ 1 ψ upper := by exact_mod_cast h.smooth 1
  refine memLp_of_sq (continuous_dy h) ?_
  have e : ∀ z : ℍ, ‖(z.im : ℂ) * py ψ (z.re, z.im)‖ₑ ^ 2 = (ENNReal.ofReal z.im * ‖py ψ (z.re, z.im)‖ₑ) ^ 2 := fun z => by
    rw [enorm_mul]
    congr 2
    rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg z.im_pos.le]
  simp only [e]
  rw [← lintegral_tile_grad (continuousOn_py h1)]
  refine ((lintegral_mono fun p => ?_).trans_lt (lintegral_energy_ne_top h.finite_energy).lt_top).ne
  refine ENNReal.ofReal_le_ofReal ?_
  unfold energy
  linarith [sq_nonneg ‖px ψ p‖]

/-- `(hypLap + κ)` of the conjugate of the cut-off wave. -/
def opw (κ : ℝ) (Y : ℝ) (ψ : ℂ → ℂ) (z : ℍ) : ℂ := hypLap (fun w => conj (cw Y ψ w)) z + (κ : ℂ) * conj (cw Y ψ z)

theorem opw_cont (h : HeckeWave ψ s lam) (hY : 1 ≤ Y) (κ : ℝ) : Continuous (opw κ Y ψ) := by
  have hc := (cut_cw h hY).conj
  have h2 : Continuous fun z : ℍ => hypLap (fun w => conj (cw Y ψ w)) z := by
    simp only [hypLap_second hc]
    have h3 : ∀ v : ℂ, Continuous fun z : ℍ => fderiv ℝ (fun w => fderiv ℝ (fun w => conj (cw Y ψ w)) w v) z v := fun v =>
      (continuousOn_fderiv (hc.smooth_d v) v).comp_continuous UpperHalfPlane.continuous_coe fun z => z.im_pos
    exact ((continuous_im'.pow 2).neg).mul ((h3 1).add (h3 Complex.I))
  exact h2.add (continuous_const.mul hc.cont)

theorem opw_thin (h : HeckeWave ψ s lam) (hY : 1 ≤ Y) (κ : ℝ) {z : ℍ} (hz : ¬ Thick Y z) : opw κ Y ψ z = 0 := by
  have hc := (cut_cw h hY).conj
  have h0 := hc.eventually_zero hz
  have hd : ∀ v : ℂ, fderiv ℝ (fun w => fderiv ℝ (fun w => conj (cw Y ψ w)) w v) z v = 0 := fun v => by
    have : (fun w => fderiv ℝ (fun w => conj (cw Y ψ w)) w v) =ᶠ[𝓝 (z : ℂ)] fun _ => 0 := by
      filter_upwards [h0.eventually_nhds] with w hw
      have hw' : (fun w => conj (cw Y ψ w)) =ᶠ[𝓝 w] fun _ => 0 := hw
      rw [hw'.fderiv_eq]; simp
    rw [this.fderiv_eq]; simp
  rw [opw, hypLap_second hc, hd, hd, hc.thin z hz]
  ring

theorem opw_rel (h : HeckeWave ψ s lam) (hY : 1 ≤ Y) (κ : ℝ) : RelPt (opw κ Y ψ) := fun g hg z => by
  have hc := (cut_cw h hY).conj
  have h1 : RelPt fun z : ℍ => conj (cw Y ψ z) := (relPt_cw h Y).conj
  have h2 := hypLap_rel hc.smooth h1 g hg z
  have h3 := h1 g hg z
  simp only at h2 h3
  rw [opw, h2, h3, opw]
  ring

theorem opw_tile (h : HeckeWave ψ s lam) (hY : 2 ≤ Y) (κ : ℝ) {z : ℍ} (hz : z ∈ tile) : opw κ Y ψ z =
    (((ev s + κ) * kY Y z.im - e1 Y z.im : ℝ) : ℂ) * conj (ψ z) - ((e2 Y z.im : ℝ) : ℂ) * conj ((z.im : ℂ) * py ψ (z.re, z.im)) := by
  rw [opw, hypLap_conj, hypLap_cw h hY hz, wave_lap h]
  show _ + (κ : ℂ) * conj ((chiY Y z : ℂ) * ψ z) = _
  rw [chiY_tile hY hz]
  simp only [map_sub, map_mul, Complex.conj_ofReal]
  push_cast
  ring

/-- **The cut-off is removed.** -/
theorem pair_tendsto (h : HeckeWave ψ s lam) (u : L2) (hu : RelOdd u) (κ : ℝ) :
    Tendsto (fun n : ℕ => ∫ z in bigTable, u z * opw κ n ψ z) atTop
      (𝓝 (6 * (((ev s + κ : ℝ) : ℂ) * ∫ z in tile, u z * conj (ψ z)))) := by
  have hfold : ∀ n : ℕ, 2 ≤ n → ∫ z in bigTable, u z * opw κ n ψ z = 6 * ∫ z in tile, u z * opw κ n ψ z := fun n hn => by
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
    refine fold (fun g hg => ?_) ?_
    · filter_upwards [hu g hg] with z hz
      rw [hz, opw_rel h hn1 κ g hg z]
      have := chi_sq' g
      linear_combination (u z * opw κ n ψ z) * this
    · have h1 : Integrable fun z => u z * bigTable.indicator (opw κ n ψ) z :=
        (Lp.memLp u).integrable_mul (memLp_indicator hn1 (opw_cont h hn1 κ) fun z hz => opw_thin h hn1 κ hz)
      rw [← integrable_indicator_iff isOpen_bigTable.measurableSet]
      refine h1.congr (ae_of_all _ fun z => ?_)
      by_cases hz : z ∈ bigTable
      · simp only [indicator_of_mem hz]
      · simp only [indicator_of_notMem hz, mul_zero]
  obtain ⟨C, hC, hb⟩ := exists_e_bound
  have hut : MemLp (u : ℍ → ℂ) 2 ((volume : Measure ℍ).restrict tile) := (Lp.memLp u).restrict tile
  have hlim : Tendsto (fun n : ℕ => ∫ z in tile, u z * opw κ n ψ z) atTop
      (𝓝 (∫ z in tile, u z * (((ev s + κ : ℝ) : ℂ) * conj (ψ z)))) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun z => (|ev s + κ| + C) * ‖u z * ψ z‖ + C * ‖u z * ((z.im : ℂ) * py ψ (z.re, z.im))‖) ?_ ?_ ?_ ?_
    · filter_upwards [eventually_ge_atTop 2] with n hn
      exact hut.aestronglyMeasurable.mul (opw_cont h (by exact_mod_cast (by omega : 1 ≤ n)) κ).aestronglyMeasurable
    · filter_upwards [eventually_ge_atTop 2] with n hn
      refine (ae_restrict_iff' measurableSet_tile).2 (ae_of_all _ fun z hz => ?_)
      rw [opw_tile h (by exact_mod_cast hn) κ hz, norm_mul, norm_mul, norm_mul]
      obtain ⟨b1, b2⟩ := hb n z.im
      have k0 : 0 ≤ kY n z.im := Real.smoothTransition.nonneg _
      have k1 : kY n z.im ≤ 1 := Real.smoothTransition.le_one _
      have a1 : |(ev s + κ) * kY n z.im - e1 n z.im| ≤ |ev s + κ| + C := by
        have a0 : ∀ x y : ℝ, |x - y| ≤ |x| + |y| := fun x y => by simpa [sub_eq_add_neg] using abs_add_le x (-y)
        refine (a0 _ _).trans (add_le_add ?_ b1)
        rw [abs_mul, abs_of_nonneg k0]
        exact mul_le_of_le_one_right (abs_nonneg _) k1
      have a2 := norm_sub_le ((((ev s + κ) * kY n z.im - e1 n z.im : ℝ) : ℂ) * conj (ψ z))
        (((e2 n z.im : ℝ) : ℂ) * conj ((z.im : ℂ) * py ψ (z.re, z.im)))
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, RCLike.norm_conj, RCLike.norm_conj, Real.norm_eq_abs,
        Real.norm_eq_abs] at a2
      have a3 := mul_le_mul_of_nonneg_right a1 (norm_nonneg (ψ z))
      have a4 := mul_le_mul_of_nonneg_right b2 (norm_nonneg ((z.im : ℂ) * py ψ (z.re, z.im)))
      calc _ ≤ ‖u z‖ * ((|ev s + κ| + C) * ‖ψ z‖ + C * ‖(z.im : ℂ) * py ψ (z.re, z.im)‖) :=
            mul_le_mul_of_nonneg_left (a2.trans (add_le_add a3 a4)) (norm_nonneg _)
        _ = _ := by ring
    · exact ((hut.integrable_mul (wave_memLp h)).norm.const_mul _).add ((hut.integrable_mul (wave_memLp_dy h)).norm.const_mul _)
    · refine (ae_restrict_iff' measurableSet_tile).2 (ae_of_all _ fun z hz => ?_)
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [e_eventually_zero z.im_pos, eventually_ge_atTop 2] with n hn h2
      rw [opw_tile h (by exact_mod_cast h2) κ hz, hn.1, hn.2.1, hn.2.2]
      simp
  have h6 := hlim.const_mul 6
  have e : ∫ z in tile, u z * (((ev s + κ : ℝ) : ℂ) * conj (ψ z)) = ((ev s + κ : ℝ) : ℂ) * ∫ z in tile, u z * conj (ψ z) := by
    rw [← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun z => by ring)
  rw [e] at h6
  refine h6.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn using (hfold n hn).symm

/-- The same for the cut-off wave itself. -/
theorem pair_tendsto_zero (h : HeckeWave ψ s lam) (u : L2) (hu : RelOdd u) :
    Tendsto (fun n : ℕ => ∫ z in bigTable, u z * conj (cw n ψ z)) atTop (𝓝 (6 * ∫ z in tile, u z * conj (ψ z))) := by
  have h1 := (pair_tendsto h u hu 1).sub (pair_tendsto h u hu 0)
  have e : 6 * (((ev s + 1 : ℝ) : ℂ) * ∫ z in tile, u z * conj (ψ z)) - 6 * (((ev s + 0 : ℝ) : ℂ) * ∫ z in tile, u z * conj (ψ z)) =
      6 * ∫ z in tile, u z * conj (ψ z) := by push_cast; ring
  rw [e] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hi : ∀ κ : ℝ, IntegrableOn (fun z => u z * opw κ n ψ z) bigTable := fun κ => by
    have h1 : Integrable fun z => u z * bigTable.indicator (opw κ n ψ) z :=
      (Lp.memLp u).integrable_mul (memLp_indicator hn1 (opw_cont h hn1 κ) fun z hz => opw_thin h hn1 κ hz)
    rw [← integrable_indicator_iff isOpen_bigTable.measurableSet]
    refine h1.congr (ae_of_all _ fun z => ?_)
    by_cases hz : z ∈ bigTable
    · simp only [indicator_of_mem hz]
    · simp only [indicator_of_notMem hz, mul_zero]
  rw [← integral_sub (hi 1) (hi 0)]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  simp only [opw]
  push_cast
  ring

end RH.GravityLaw.QuantumWalls
