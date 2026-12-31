import Vendor.Whole.Dec30.EinsteinLimit.VacDefs

/-!
# The classical lattice is near a Gowdy wave in its positions, its velocities and its slopes

* **`exists_lattice_sharp`**: `exists_lattice_stable` with two more conclusions, at every time of `[σ, τ]` and at every point: the velocity `Im z_j · (a_j + i b_j)` is within `η` of `Z_t(t, θ_j)`, and the slope
  `(n + 1)/L · (z_{j+1} − z_j)` is within `η` of `Z_θ(t, θ_j)`. The constant `C` is chosen before `η`.

The error of the lattice solves an equation whose unknowns are the errors of position, velocity and slope (`fld`, `ClassicalField.lean`), and its solution stays in a small ball for the maximum norm; `exists_lattice_bounds` states only what this says about
the positions. `lattice_growth` is the last part of the proof of `exists_lattice_stable`, for any lattice wave map with `LatticeBounds`.

Used by name: `sampled_of_wave`, `Sampled.apriori`, `Sampled.exists_Lipschitz`, `Sampled.im_near`, `exists_large`, `exists_in_ball`, `waveMap_of_error`, `slope_eq` (the files `Classical*.lean`), `LatticeBounds`, `IsWave.exists_norm_le` (`ClassicalStableBounds.lean`),
`sum_le_energy`, `variation_growth`, `energy_le_sum` (`ClassicalStable.lean`).
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.EinsteinLimit

open Set UpperHalfPlane RH.GravityLaw.ManyPoints RH.GravityLaw.RootIILimit

variable {L T0 σ τ : ℝ} {Z : ℝ × ℝ → ℂ}

/-- **The lattice solution near a Gowdy wave, with uniform bounds**, near it also in the velocities and in the slopes. -/
theorem exists_lattice_bounds_sharp (hL : 0 < L) (hσ : T0 < σ) (hστ : σ < τ) (hZ : IsWave L T0 Z) :
    ∃ μ A D : ℝ, 0 < μ ∧ 1 ≤ A ∧ 1 ≤ D ∧ ∀ η : ℝ, 0 < η → ∃ n₀ : ℕ, ∀ n ≥ n₀, 1 ≤ dens L n ∧ D / dens L n ≤ 1 ∧ D / dens L n ≤ μ / 2 ∧
      ∃ (z : ℝ → Fin (n + 1) → ℍ) (a b : ℝ → Fin (n + 1) → ℝ), LatticeBounds L n σ τ μ A D z a b ∧ ∀ t ∈ Icc σ τ, ∀ j : Fin (n + 1),
        ‖((z t j : ℍ) : ℂ) - Z (t, j * (L / (n + 1)))‖ < η ∧ ‖((z t j).im : ℂ) * ((a t j : ℂ) + (b t j : ℂ) * Complex.I) - dt Z (t, j * (L / (n + 1)))‖ < η ∧
          ‖(dens L n : ℂ) * (((z t (finRotate (n + 1) j) : ℍ) : ℂ) - z t j) - dθ Z (t, j * (L / (n + 1)))‖ < η := by
  obtain ⟨μ, M, hμ, hM, hs⟩ := sampled_of_wave hZ hL hσ hστ.le
  obtain ⟨B, hB0, hB⟩ := hZ.exists_norm_le hσ hστ.le hL
  have hAμ : 0 ≤ (M + 1) / μ := by positivity
  refine ⟨μ / 2, 1 + B + (M + 1) / μ, M + 3, by positivity, by linarith, by linarith, fun η hη => ?_⟩
  obtain ⟨R, hR⟩ : ∃ R, R = min (min μ 1) (η / 2) := ⟨_, rfl⟩
  have hR0 : 0 < R := by rw [hR]; exact lt_min (lt_min hμ one_pos) (by positivity)
  have hRμ : R ≤ μ := by rw [hR]; exact (min_le_left _ _).trans (min_le_left _ _)
  have hR1 : R ≤ 1 := by rw [hR]; exact (min_le_left _ _).trans (min_le_right _ _)
  have hRη : R ≤ η / 2 := by rw [hR]; exact min_le_right _ _
  obtain ⟨n₀, hn₀⟩ := exists_large hL hμ hM hR0 ((1 + Real.exp τ ^ 2) * gap L σ τ μ M)
  obtain ⟨n₁, hn₁⟩ := exists_large (μ := μ / 2) (M := M + 3) hL (by positivity) (by linarith) hR0 0
  obtain ⟨n₂, hn₂⟩ := exists_large (μ := η / 2) (M := M) hL (by positivity) hM hR0 0
  refine ⟨max (max n₀ n₁) n₂, fun n hn => ?_⟩
  obtain ⟨c1, c2, c3, c4⟩ := hn₀ n (((le_max_left _ _).trans (le_max_left _ _)).trans hn)
  obtain ⟨-, e2, e3, -⟩ := hn₁ n (((le_max_right _ _).trans (le_max_left _ _)).trans hn)
  obtain ⟨-, -, e5, -⟩ := hn₂ n ((le_max_right _ _).trans hn)
  have hN : 0 < dens L n := by linarith
  have e4 : (M + 3) / dens L n ≤ μ / 2 / 2 := (div_le_div_of_nonneg_right (by linarith) hN.le).trans e3
  have e6 : M / dens L n ≤ η / 2 / 2 := (div_le_div_of_nonneg_right (by linarith) hN.le).trans e5
  have hD := hs n c1 c2 c3
  obtain ⟨K, hK, hlip, hc⟩ := hD.exists_Lipschitz hZ hσ hRμ hR1
  obtain ⟨u, hu0, hu⟩ := exists_in_ball hστ.le hR0 hK hlip hc fun T hT u h0 hu hb => (pi_norm_lt_iff hR0).2 fun i => by
    have h1 := hD.apriori hZ hL hσ hRμ hR1 hT h0 hu hb i
    rw [← mul_div_assoc] at h1
    exact lt_of_pow_lt_pow_left₀ 2 hR0.le (h1.trans_lt c4)
  have hlow : ∀ t ∈ Icc σ τ, ∀ j, μ ≤ (Z (t, pt L n j) + u t (Sum.inl j)).im := fun t ht j => hD.im_near ht ((hu t ht).1.le.trans hRμ) j
  have hpos : ∀ t ∈ Icc σ τ, ∀ j, 0 < (Z (t, pt L n j) + u t (Sum.inl j)).im := fun t ht j => hμ.trans_le (hlow t ht j)
  have hco : ∀ t ∈ Icc σ τ, ∀ i, ‖u t i‖ ≤ 1 := fun t ht i => (norm_le_pi_norm (u t) i).trans ((hu t ht).1.le.trans hR1)
  have hcη : ∀ t ∈ Icc σ τ, ∀ i, ‖u t i‖ < η / 2 := fun t ht i => ((norm_le_pi_norm (u t) i).trans_lt (hu t ht).1).trans_le hRη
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
  have hnext : ∀ t ∈ Icc σ τ, ∀ j, (Z (t, pt L n (finRotate (n + 1) j)) + u t (Sum.inl (finRotate (n + 1) j))) - (Z (t, pt L n j) + u t (Sum.inl j)) =
      (slP Z L n t j + u t (Sum.inr (Sum.inr j))) / (dens L n : ℂ) := fun t ht j => by
    have hNL : 1 / dens L n = L / (n + 1) := by rw [dens, one_div_div]
    have hNC : (dens L n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hN.ne'
    rw [slope_eq hu0 (fun t ht => (hu t ht).2) ht, slP, hNL, show Z (t, pt L n (finRotate (n + 1) j)) = Z (t, pt L n j + L / (n + 1)) from hZ.next (hσ.trans_le ht.1) j]
    field_simp
    ring
  have hstep : ∀ t ∈ Icc σ τ, ∀ j, ‖(Z (t, pt L n (finRotate (n + 1) j)) + u t (Sum.inl (finRotate (n + 1) j))) - (Z (t, pt L n j) + u t (Sum.inl j))‖ <
      (M + 3) / dens L n := fun t ht j => by
    rw [hnext t ht j, norm_div, Complex.norm_real, Real.norm_of_nonneg hN.le]
    refine div_lt_div_of_pos_right (((norm_add_le _ _).trans (add_le_add (hD.DpM ht j) (hco t ht _))).trans_lt (by linarith)) hN
  refine ⟨c1, e2, e4, _, _, _, ⟨waveMap_of_error hZ hL hσ hu0 (fun t ht => (hu t ht).2) hpos, fun t ht j => ?_, fun t ht j => ?_, fun t ht j => hvel t ht j _
      (Complex.abs_re_le_norm _),
    fun t ht j => hvel t ht j _ (Complex.abs_im_le_norm _), fun t ht j => ?_, fun t ht j => ?_⟩, fun t ht j => ⟨?_, ?_, ?_⟩⟩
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
    linarith [hcη t ht (Sum.inl j)]
  · rw [ei t ht j]
    have hy : ((Z (t, pt L n j) + u t (Sum.inl j)).im : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hpos t ht j).ne'
    have e : ((Z (t, pt L n j) + u t (Sum.inl j)).im : ℂ) * ((((dt Z (t, pt L n j) + u t (Sum.inr (Sum.inl j))).re / (Z (t, pt L n j) + u t (Sum.inl j)).im : ℝ) : ℂ) +
        (((dt Z (t, pt L n j) + u t (Sum.inr (Sum.inl j))).im / (Z (t, pt L n j) + u t (Sum.inl j)).im : ℝ) : ℂ) * Complex.I) = dt Z (t, pt L n j) + u t (Sum.inr (Sum.inl j)) := by
      conv_rhs => rw [← Complex.re_add_im (dt Z (t, pt L n j) + u t (Sum.inr (Sum.inl j)))]
      push_cast
      field_simp
    rw [e]
    show ‖dt Z (t, pt L n j) + u t (Sum.inr (Sum.inl j)) - dt Z (t, pt L n j)‖ < η
    rw [add_sub_cancel_left]
    linarith [hcη t ht (Sum.inr (Sum.inl j))]
  · rw [ec t ht j, ec t ht, hnext t ht j, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 hN.ne')]
    show ‖slP Z L n t j + u t (Sum.inr (Sum.inr j)) - dθ Z (t, pt L n j)‖ < η
    rw [show slP Z L n t j + u t (Sum.inr (Sum.inr j)) - dθ Z (t, pt L n j) = (slP Z L n t j - dθ Z (t, pt L n j)) + u t (Sum.inr (Sum.inr j)) by ring]
    exact (norm_add_le _ _).trans_lt (by linarith [hD.Dp t ht j, hcη t ht (Sum.inr (Sum.inr j))])

/-- The variations along a lattice wave map with bounds grow at most like the square of the number of points. -/
theorem lattice_growth {n : ℕ} {μ A D : ℝ} {z : ℝ → Fin (n + 1) → ℍ} {a b : ℝ → Fin (n + 1) → ℝ} (hL : 0 < L) (hστ : σ ≤ τ) (hB : LatticeBounds L n σ τ μ A D z a b) (hμ : 0 < μ) (hA : 0 ≤ A) (hD : 0 ≤ D)
    (c1 : 1 ≤ dens L n) (c2 : D / dens L n ≤ 1) (c3 : D / dens L n ≤ μ / 2) {u π : ℝ → Fin (n + 1) × Bool → ℝ} (hv : IsVariation L n σ τ z a b u π) {t : ℝ} (ht : t ∈ Icc σ τ) :
    ∑ i, (u t i ^ 2 + π t i ^ 2) ≤ lowC μ A * varG σ τ μ A D * highC σ A / L ^ 2 * ((n : ℝ) + 1) ^ 2 * ∑ i, (u σ i ^ 2 + π σ i ^ 2) := by
  have hlow : 0 ≤ lowC μ A := by unfold lowC; positivity
  have hvar : 0 ≤ varG σ τ μ A D := (Real.exp_pos _).le
  have s1 := sum_le_energy (u := u) (v := π) hB hμ c1 ht
  have s2 := mul_le_mul_of_nonneg_left (variation_growth hL hB hμ hA hD c1 c2 c3 hv ht) hlow
  have s3 := mul_le_mul_of_nonneg_left (energy_le_sum (u := u) (v := π) hB c1 (left_mem_Icc.2 hστ)) (mul_nonneg hlow hvar)
  calc ∑ i, (u t i ^ 2 + π t i ^ 2) ≤ lowC μ A * varG σ τ μ A D * (highC σ A * dens L n ^ 2 * ∑ i, (u σ i ^ 2 + π σ i ^ 2)) := by linarith
    _ = _ := by rw [dens]; field_simp

/-- **The classical lattice near a Gowdy wave**: positions, velocities and slopes are near those of the wave, for all large numbers of points; the velocities are bounded, neighbours are at most `C/(n + 1)` apart, and the linearised
    lattice grows at most like `C (n + 1)²`, with a `C` that is chosen before the accuracy. -/
theorem exists_lattice_sharp {L T0 σ τ : ℝ} (hL : 0 < L) (hσ : T0 < σ) (hστ : σ < τ) {Z : ℝ × ℝ → ℂ} (hZ : IsWave L T0 Z) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ η : ℝ, 0 < η → ∃ n₀ : ℕ, ∀ n ≥ n₀, ∃ (z : ℝ → Fin (n + 1) → ℍ) (a b : ℝ → Fin (n + 1) → ℝ), IsLatticeWaveMap L n σ τ z a b ∧
      (∀ t ∈ Icc σ τ, ∀ j : Fin (n + 1), ‖((z t j : ℍ) : ℂ) - Z (t, j * (L / (n + 1)))‖ < η) ∧
      (∀ t ∈ Icc σ τ, ∀ j : Fin (n + 1), ‖((z t j).im : ℂ) * ((a t j : ℂ) + (b t j : ℂ) * Complex.I) - dt Z (t, j * (L / (n + 1)))‖ < η) ∧
      (∀ t ∈ Icc σ τ, ∀ j : Fin (n + 1), ‖(dens L n : ℂ) * (((z t (finRotate (n + 1) j) : ℍ) : ℂ) - z t j) - dθ Z (t, j * (L / (n + 1)))‖ < η) ∧
      (∀ t ∈ Icc σ τ, ∀ j, |a t j| ≤ C ∧ |b t j| ≤ C) ∧
      (∀ t ∈ Icc σ τ, ∀ j, ‖((z t (finRotate (n + 1) j) : ℍ) : ℂ) - z t j‖ ≤ C / ((n : ℝ) + 1)) ∧
      ∀ u π : ℝ → Fin (n + 1) × Bool → ℝ,
        (∀ t ∈ Icc σ τ, ∀ i, HasDerivWithinAt (fun s => u s i)
          (Matrix.mulVec (cK (((n : ℝ) + 1) / (2 * L)) (cz (z t)) (momW (((n : ℝ) + 1) / (2 * L)) (z t) (a t) (b t))) (u t) i +
            Matrix.mulVec (cD (((n : ℝ) + 1) / (2 * L)) (cz (z t))) (π t) i) (Icc σ τ) t) →
        (∀ t ∈ Icc σ τ, ∀ i, HasDerivWithinAt (fun s => π s i)
          (-(Matrix.mulVec (cW (((n : ℝ) + 1) / (2 * L)) (Real.exp (-2 * t)) (cz (z t)) (momW (((n : ℝ) + 1) / (2 * L)) (z t) (a t) (b t))) (u t) i +
            Matrix.mulVec (Matrix.transpose (cK (((n : ℝ) + 1) / (2 * L)) (cz (z t)) (momW (((n : ℝ) + 1) / (2 * L)) (z t) (a t) (b t)))) (π t) i)) (Icc σ τ) t) →
        ∀ t ∈ Icc σ τ, ∑ i, (u t i ^ 2 + π t i ^ 2) ≤ C * ((n : ℝ) + 1) ^ 2 * ∑ i, (u σ i ^ 2 + π σ i ^ 2) := by
  obtain ⟨μ, A, D, hμ, hA, hD, h⟩ := exists_lattice_bounds_sharp hL hσ hστ hZ
  have hA0 : 0 ≤ A := by linarith
  have hD0 : 0 ≤ D := by linarith
  obtain ⟨G, hG⟩ : ∃ G : ℝ, G = lowC μ A * varG σ τ μ A D * highC σ A / L ^ 2 := ⟨_, rfl⟩
  have hG0 : 0 ≤ G := by rw [hG]; unfold lowC varG highC; positivity
  have hDL : 0 ≤ D * L := by positivity
  refine ⟨1 + A + G + D * L, by linarith, fun η hη => ?_⟩
  obtain ⟨n₀, h⟩ := h η hη
  refine ⟨n₀, fun n hn => ?_⟩
  obtain ⟨c1, c2, c3, z, a, b, hB, hnear⟩ := h n hn
  refine ⟨z, a, b, hB.map, fun t ht j => (hnear t ht j).1, fun t ht j => (hnear t ht j).2.1, fun t ht j => (hnear t ht j).2.2,
    fun t ht j => ⟨(hB.a_le t ht j).trans (by linarith), (hB.b_le t ht j).trans (by linarith)⟩, fun t ht j => (hB.next t ht j).le.trans ?_, fun u π hu hπ t ht => ?_⟩
  · rw [dens, div_div_eq_mul_div]; exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  refine (lattice_growth hL hστ.le hB hμ hA0 hD0 c1 c2 c3 ⟨hu, hπ⟩ ht).trans ?_
  rw [← hG]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) (Finset.sum_nonneg fun i _ => by positivity)

end RH.GravityLaw.EinsteinLimit

#print axioms RH.GravityLaw.EinsteinLimit.exists_lattice_sharp
