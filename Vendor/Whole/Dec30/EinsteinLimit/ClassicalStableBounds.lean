import Vendor.Whole.Dec30.EinsteinLimit.Classical

/-!
# The lattice solution near a Gowdy wave, with bounds that do not depend on the number of points

* `LatticeBounds`: a lattice wave map with heights between `2μ` and `A`, velocities at most `A` in the frame, and neighbours closer than `D/N`, `N = dens L n = (n + 1)/L`.
* **`exists_lattice_bounds`**: the solution of `exists_lattice_near` has these bounds with `μ`, `A`, `D` that depend only on the wave and on the interval of times.

Used by name: `sampled_of_wave`, `Sampled.apriori`, `exists_large`, `exists_in_ball`, `waveMap_of_error`, `slope_eq` (the files `Classical*.lean`).
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.EinsteinLimit

open Set UpperHalfPlane RH.GravityLaw.RootIILimit

variable {L T0 σ τ : ℝ} {Z : ℝ × ℝ → ℂ}

/-- A lattice wave map with bounds: heights in `[2μ, A]`, velocities at most `A`, neighbours closer than `D/N`. -/
structure LatticeBounds (L : ℝ) (n : ℕ) (σ τ μ A D : ℝ) (z : ℝ → Fin (n + 1) → ℍ) (a b : ℝ → Fin (n + 1) → ℝ) : Prop where
  map : IsLatticeWaveMap L n σ τ z a b
  low : ∀ t ∈ Icc σ τ, ∀ j, 2 * μ ≤ (z t j).im
  high : ∀ t ∈ Icc σ τ, ∀ j, (z t j).im ≤ A
  a_le : ∀ t ∈ Icc σ τ, ∀ j, |a t j| ≤ A
  b_le : ∀ t ∈ Icc σ τ, ∀ j, |b t j| ≤ A
  next : ∀ t ∈ Icc σ τ, ∀ j, ‖((z t (finRotate (n + 1) j) : ℍ) : ℂ) - z t j‖ < D / dens L n
  prev : ∀ t ∈ Icc σ τ, ∀ j, ‖((z t ((finRotate (n + 1)).symm j) : ℍ) : ℂ) - z t j‖ < D / dens L n

/-- The wave is bounded on the circle, on a compact interval of times. -/
theorem IsWave.exists_norm_le (hZ : IsWave L T0 Z) (hσ : T0 < σ) (hστ : σ ≤ τ) (hL : 0 < L) : ∃ B : ℝ, 0 ≤ B ∧ ∀ n : ℕ, ∀ t ∈ Icc σ τ, ∀ j : Fin (n + 1), ‖Z (t,
    pt L n j)‖ ≤ B := by
  obtain ⟨B, hB⟩ := ((isCompact_Icc (a := σ) (b := τ)).prod (isCompact_Icc (a := (0 : ℝ)) (b := L))).exists_bound_of_continuousOn (f := Z)
    fun r hr => (hZ.smooth r (hσ.trans_le hr.1.1)).continuousAt.continuousWithinAt
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB (σ, 0) ⟨left_mem_Icc.2 hστ, left_mem_Icc.2 hL.le⟩)
  exact ⟨B, hB0, fun n t ht j => hB (t, pt L n j) ⟨ht, pt_mem hL j⟩⟩

/-- **The lattice solution near a Gowdy wave, with uniform bounds.** -/
theorem exists_lattice_bounds (hL : 0 < L) (hσ : T0 < σ) (hστ : σ < τ) (hZ : IsWave L T0 Z) :
    ∃ μ A D : ℝ, 0 < μ ∧ 1 ≤ A ∧ 1 ≤ D ∧ ∀ η : ℝ, 0 < η → ∃ n₀ : ℕ, ∀ n ≥ n₀, 1 ≤ dens L n ∧ D / dens L n ≤ 1 ∧ D / dens L n ≤ μ / 2 ∧
      ∃ (z : ℝ → Fin (n + 1) → ℍ) (a b : ℝ → Fin (n + 1) → ℝ), LatticeBounds L n σ τ μ A D z a b ∧
        ∀ t ∈ Icc σ τ, ∀ j : Fin (n + 1), ‖((z t j : ℍ) : ℂ) - Z (t, j * (L / (n + 1)))‖ < η := by
  obtain ⟨μ, M, hμ, hM, hs⟩ := sampled_of_wave hZ hL hσ hστ.le
  obtain ⟨B, hB0, hB⟩ := hZ.exists_norm_le hσ hστ.le hL
  have hAμ : 0 ≤ (M + 1) / μ := by positivity
  refine ⟨μ / 2, 1 + B + (M + 1) / μ, M + 3, by positivity, by linarith, by linarith, fun η hη => ?_⟩
  obtain ⟨R, hR⟩ : ∃ R, R = min (min μ 1) η := ⟨_, rfl⟩
  have hR0 : 0 < R := by rw [hR]; exact lt_min (lt_min hμ one_pos) hη
  have hRμ : R ≤ μ := by rw [hR]; exact (min_le_left _ _).trans (min_le_left _ _)
  have hR1 : R ≤ 1 := by rw [hR]; exact (min_le_left _ _).trans (min_le_right _ _)
  have hRη : R ≤ η := by rw [hR]; exact min_le_right _ _
  obtain ⟨n₀, hn₀⟩ := exists_large hL hμ hM hR0 ((1 + Real.exp τ ^ 2) * gap L σ τ μ M)
  obtain ⟨n₁, hn₁⟩ := exists_large (μ := μ / 2) (M := M + 3) hL (by positivity) (by linarith) hR0 0
  refine ⟨max n₀ n₁, fun n hn => ?_⟩
  obtain ⟨c1, c2, c3, c4⟩ := hn₀ n ((le_max_left _ _).trans hn)
  obtain ⟨-, e2, e3, -⟩ := hn₁ n ((le_max_right _ _).trans hn)
  have hN : 0 < dens L n := by linarith
  have e4 : (M + 3) / dens L n ≤ μ / 2 / 2 := (div_le_div_of_nonneg_right (by linarith) hN.le).trans e3
  have hD := hs n c1 c2 c3
  obtain ⟨K, hK, hlip, hc⟩ := hD.exists_Lipschitz hZ hσ hRμ hR1
  obtain ⟨u, hu0, hu⟩ := exists_in_ball hστ.le hR0 hK hlip hc fun T hT u h0 hu hb => (pi_norm_lt_iff hR0).2 fun i => by
    have h1 := hD.apriori hZ hL hσ hRμ hR1 hT h0 hu hb i
    rw [← mul_div_assoc] at h1
    exact lt_of_pow_lt_pow_left₀ 2 hR0.le (h1.trans_lt c4)
  have hlow : ∀ t ∈ Icc σ τ, ∀ j, μ ≤ (Z (t, pt L n j) + u t (Sum.inl j)).im := fun t ht j => hD.im_near ht ((hu t ht).1.le.trans hRμ) j
  have hpos : ∀ t ∈ Icc σ τ, ∀ j, 0 < (Z (t, pt L n j) + u t (Sum.inl j)).im := fun t ht j => hμ.trans_le (hlow t ht j)
  have hco : ∀ t ∈ Icc σ τ, ∀ i, ‖u t i‖ ≤ 1 := fun t ht i => (norm_le_pi_norm (u t) i).trans ((hu t ht).1.le.trans hR1)
  have ec : ∀ t ∈ Icc σ τ, ∀ j, ((ofComplex (Z (t, pt L n j) + u t (Sum.inl j)) : ℍ) : ℂ) = Z (t, pt L n j) + u t (Sum.inl j) := fun t ht j => by
    rw [ofComplex_apply_of_im_pos (hpos t ht j)]
  have ei : ∀ t ∈ Icc σ τ, ∀ j, (ofComplex (Z (t, pt L n j) + u t (Sum.inl j))).im = (Z (t, pt L n j) + u t (Sum.inl j)).im := fun t ht j => by rw [← coe_im, ec t ht j]
  -- the velocity
  have hvel : ∀ t ∈ Icc σ τ, ∀ j, ∀ r : ℝ, |r| ≤ ‖dt Z (t, pt L n j) + u t (Sum.inr (Sum.inl j))‖ → |r / (Z (t, pt L n j) + u t (Sum.inl j)).im| ≤ 1 + B + (M + 1) / μ :=
      fun t ht j r hr => by
    have h1 : ‖dt Z (t, pt L n j) + u t (Sum.inr (Sum.inl j))‖ ≤ M + 1 := (norm_add_le _ _).trans (add_le_add (hD.V t ht j) (hco t ht _))
    rw [abs_div, abs_of_pos (hpos t ht j)]
    exact (div_le_div₀ (by linarith) (hr.trans h1) hμ (hlow t ht j)).trans (by linarith)
  -- the step to the next point
  have hstep : ∀ t ∈ Icc σ τ, ∀ j, ‖(Z (t, pt L n (finRotate (n + 1) j)) + u t (Sum.inl (finRotate (n + 1) j))) - (Z (t, pt L n j) + u t (Sum.inl j))‖ <
      (M + 3) / dens L n := fun t ht j => by
    have hNL : 1 / dens L n = L / (n + 1) := by rw [dens, one_div_div]
    have hNC : (dens L n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hN.ne'
    have e1 : (Z (t, pt L n (finRotate (n + 1) j)) + u t (Sum.inl (finRotate (n + 1) j))) - (Z (t, pt L n j) + u t (Sum.inl j)) =
        (slP Z L n t j + u t (Sum.inr (Sum.inr j))) / (dens L n : ℂ) := by
      rw [slope_eq hu0 (fun t ht => (hu t ht).2) ht, slP, hNL, show Z (t, pt L n (finRotate (n + 1) j)) = Z (t, pt L n j + L / (n + 1)) from hZ.next (hσ.trans_le ht.1) j]
      field_simp
      ring
    rw [e1, norm_div, Complex.norm_real, Real.norm_of_nonneg hN.le]
    refine div_lt_div_of_pos_right (((norm_add_le _ _).trans (add_le_add (hD.DpM ht j) (hco t ht _))).trans_lt (by linarith)) hN
  refine ⟨c1, e2, e4, _, _, _, ⟨waveMap_of_error hZ hL hσ hu0 (fun t ht => (hu t ht).2) hpos, fun t ht j => ?_, fun t ht j => ?_, fun t ht j => hvel t ht j _
      (Complex.abs_re_le_norm _),
    fun t ht j => hvel t ht j _ (Complex.abs_im_le_norm _), fun t ht j => ?_, fun t ht j => ?_⟩, fun t ht j => ?_⟩
  · rw [ei t ht j]; linarith [hlow t ht j]
  · rw [ei t ht j]
    refine (le_abs_self _).trans ((Complex.abs_im_le_norm _).trans ((norm_add_le _ _).trans ?_))
    linarith [hB n t ht j, hco t ht (Sum.inl j)]
  · rw [ec t ht j, ec t ht]
    exact hstep t ht j
  · rw [ec t ht j, ec t ht, norm_sub_rev]
    simpa only [Equiv.apply_symm_apply] using hstep t ht ((finRotate (n + 1)).symm j)
  · rw [ec t ht j]
    show ‖Z (t, pt L n j) + u t (Sum.inl j) - Z (t, pt L n j)‖ < η
    rw [add_sub_cancel_left]
    exact ((norm_le_pi_norm (u t) _).trans_lt (hu t ht).1).trans_le hRη

end RH.GravityLaw.EinsteinLimit
