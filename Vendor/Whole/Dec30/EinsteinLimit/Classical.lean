import Vendor.Whole.Dec30.EinsteinLimit.ClassicalField

/-!
# The classical lattice stays near a Gowdy wave

* **`exists_lattice_near`**: let `Z` be a `C³` solution of the wave map equation of the Gowdy metrics, of period `L`, on the times after `T0`, and let `[σ, τ]` be a compact
  interval of times after `T0`. For every `η > 0` and every large `n` the classical lattice wave map with `n + 1` points has a solution on all of `[σ, τ]` whose points are
  within `η` of `Z(t, jL/(n + 1))`, for all `t` and `j`.

The solution starts at the values and the velocities of `Z`. The error is at most a constant times `1/√(n + 1)` (`Sampled.apriori`). The proof is in the files
`ClassicalForce.lean` (the defect of the lattice equation), `ClassicalTaylor.lean` (the sampled wave), `ClassicalEnergy.lean` (the energy of the error), `ClassicalOde.lean`
(existence on the whole interval), `ClassicalStep.lean` (the complex form of `IsLatticeWaveMap`) and `ClassicalField.lean` (the equation for the error).
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.EinsteinLimit

open Set UpperHalfPlane RH.GravityLaw.RootIILimit

variable {L T0 σ τ μ M R : ℝ} {n : ℕ} {Z : ℝ × ℝ → ℂ}

/-- For large `n` the conditions on the spacing hold. -/
theorem exists_large (hL : 0 < L) (hμ : 0 < μ) (hM : 0 ≤ M) (hR : 0 < R) (B : ℝ) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, 1 ≤ dens L n ∧ M / dens L n ≤ 1 ∧ (M + 2) / dens L n ≤ μ / 2 ∧ B / ((n : ℝ) + 1) < R ^ 2 := by
  obtain ⟨n₀, h₀⟩ := exists_nat_ge (L + M * L + (M + 2) * L * 2 / μ + |B| / R ^ 2)
  refine ⟨n₀, fun n hn => ?_⟩
  have h1 : (n₀ : ℝ) ≤ n := by exact_mod_cast hn
  have p1 : 0 ≤ M * L := by positivity
  have p2 : 0 ≤ (M + 2) * L * 2 / μ := by positivity
  have p3 : 0 ≤ |B| / R ^ 2 := by positivity
  have hn0 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hN : 0 < dens L n := by unfold dens; positivity
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [dens, le_div_iff₀ hL]; linarith
  · rw [div_le_one hN, dens, le_div_iff₀ hL]; linarith
  · rw [div_le_iff₀ hN, dens]
    have h2 : (M + 2) * L * 2 / μ ≤ (n : ℝ) + 1 := by linarith
    rw [div_le_iff₀ hμ] at h2
    rw [show μ / 2 * (((n : ℝ) + 1) / L) = (((n : ℝ) + 1) * μ) / (2 * L) by field_simp, le_div_iff₀ (by positivity)]
    linarith
  · have h2 : |B| / R ^ 2 < (n : ℝ) + 1 := by linarith
    rw [div_lt_iff₀ (by positivity)] at h2
    rw [div_lt_iff₀ hn0]
    linarith [le_abs_self B]

/-- The third unknown is the slope of the first. -/
theorem slope_eq {u : ℝ → Ix n → ℂ} (h0 : u σ = 0) (hu : ∀ t ∈ Icc σ τ, HasDerivWithinAt u (fld Z L n t (u t)) (Icc σ τ) t) {t : ℝ} (ht : t ∈ Icc σ τ) (j : Fin (n + 1)) :
    u t (Sum.inr (Sum.inr j)) = (dens L n : ℂ) * (u t (Sum.inl (finRotate (n + 1) j)) - u t (Sum.inl j)) := by
  have hc := fun t ht i => hasDerivWithinAt_pi.1 (hu t ht) i
  have hd : ∀ t ∈ Icc σ τ, HasDerivWithinAt (fun t => u t (Sum.inr (Sum.inr j)) - (dens L n : ℂ) * (u t (Sum.inl (finRotate (n + 1) j)) - u t (Sum.inl j))) 0
      (Icc σ τ) t := fun t ht =>
    ((hc t ht (Sum.inr (Sum.inr j))).sub (((hc t ht (Sum.inl (finRotate (n + 1) j))).sub (hc t ht (Sum.inl j))).const_mul (dens L n : ℂ))).congr_deriv (sub_self _)
  have h1 := (convex_Icc σ τ).norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0) hd (fun t _ => by rw [norm_zero]) (left_mem_Icc.2 (ht.1.trans ht.2)) ht
  rw [zero_mul, norm_le_zero_iff, h0] at h1
  simp only [Pi.zero_apply, sub_self, mul_zero, sub_zero] at h1
  exact sub_eq_zero.1 h1

/-- **A solution of the equation for the error gives a lattice wave map.** -/
theorem waveMap_of_error (hZ : IsWave L T0 Z) (hL : 0 < L) (hσ : T0 < σ) {u : ℝ → Ix n → ℂ} (h0 : u σ = 0) (hu : ∀ t ∈ Icc σ τ, HasDerivWithinAt u (fld Z L n t (u t)) (Icc σ τ) t)
    (hpos : ∀ t ∈ Icc σ τ, ∀ j, 0 < (Z (t, pt L n j) + u t (Sum.inl j)).im) :
    IsLatticeWaveMap L n σ τ (fun t j => ofComplex (Z (t, pt L n j) + u t (Sum.inl j))) (fun t j => (dt Z (t, pt L n j) + u t (Sum.inr (Sum.inl j))).re / (Z (t,
    pt L n j) + u t (Sum.inl j)).im)
      (fun t j => (dt Z (t, pt L n j) + u t (Sum.inr (Sum.inl j))).im / (Z (t, pt L n j) + u t (Sum.inl j)).im) := by
  have hc := fun t ht i => hasDerivWithinAt_pi.1 (hu t ht) i
  have hN : (dens L n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by unfold dens; positivity)
  have hNL : 1 / dens L n = L / (n + 1) := by rw [dens, one_div_div]
  refine latticeWaveMap_of_complex hpos (fun t ht j => ((hZ.hasDerivAt_t (hσ.trans_le ht.1) _).hasDerivWithinAt).add (hc t ht (Sum.inl j))) fun t ht j => ?_
  have hT : T0 < t := hσ.trans_le ht.1
  have e1 : (slP Z L n t j + u t (Sum.inr (Sum.inr j))) / (dens L n : ℂ) =
      Z (t, pt L n (finRotate (n + 1) j)) + u t (Sum.inl (finRotate (n + 1) j)) - (Z (t, pt L n j) + u t (Sum.inl j)) := by
    rw [slope_eq h0 hu ht, slP, hNL, show Z (t, pt L n (finRotate (n + 1) j)) = Z (t, pt L n j + L / (n + 1)) from hZ.next hT j]
    field_simp
    ring
  have e2 : -(slM Z L n t j + u t (Sum.inr (Sum.inr ((finRotate (n + 1)).symm j)))) / (dens L n : ℂ) =
      Z (t, pt L n ((finRotate (n + 1)).symm j)) + u t (Sum.inl ((finRotate (n + 1)).symm j)) - (Z (t, pt L n j) + u t (Sum.inl j)) := by
    rw [slope_eq h0 hu ht, slM, hNL, show Z (t, pt L n ((finRotate (n + 1)).symm j)) = Z (t, pt L n j + -(L / (n + 1))) from hZ.prev hT j, Equiv.apply_symm_apply]
    field_simp
    ring
  refine (((hZ.hasDerivAt_tt hT _).hasDerivWithinAt).add (hc t ht (Sum.inr (Sum.inl j)))).congr_deriv ?_
  show dt (dt Z) (t, pt L n j) + src Z L n t (u t) j = _
  rw [src, e1, e2, show (((Real.exp (-t) ^ 2 * (((n : ℝ) + 1) / L) ^ 2 : ℝ)) : ℂ) = ((Real.exp (-t) ^ 2 : ℝ) : ℂ) * (dens L n : ℂ) ^ 2 by rw [dens]; push_cast; ring]
  ring

/-- **The classical lattice stays near a Gowdy wave**, on every compact interval of times, for all large numbers of points. -/
theorem exists_lattice_near {L T0 σ τ : ℝ} (hL : 0 < L) (hσ : T0 < σ) (hστ : σ < τ) {Z : ℝ × ℝ → ℂ} (hZ : IsWave L T0 Z) {η : ℝ} (hη : 0 < η) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∃ (z : ℝ → Fin (n + 1) → ℍ) (a b : ℝ → Fin (n + 1) → ℝ), IsLatticeWaveMap L n σ τ z a b ∧
      ∀ t ∈ Icc σ τ, ∀ j : Fin (n + 1), ‖((z t j : ℍ) : ℂ) - Z (t, j * (L / (n + 1)))‖ < η := by
  obtain ⟨μ, M, hμ, hM, hs⟩ := sampled_of_wave hZ hL hσ hστ.le
  obtain ⟨R, hR⟩ : ∃ R, R = min (min μ 1) η := ⟨_, rfl⟩
  have hR0 : 0 < R := by rw [hR]; exact lt_min (lt_min hμ one_pos) hη
  have hRμ : R ≤ μ := by rw [hR]; exact (min_le_left _ _).trans (min_le_left _ _)
  have hR1 : R ≤ 1 := by rw [hR]; exact (min_le_left _ _).trans (min_le_right _ _)
  have hRη : R ≤ η := by rw [hR]; exact min_le_right _ _
  obtain ⟨n₀, hn₀⟩ := exists_large hL hμ hM hR0 ((1 + Real.exp τ ^ 2) * gap L σ τ μ M)
  refine ⟨n₀, fun n hn => ?_⟩
  obtain ⟨c1, c2, c3, c4⟩ := hn₀ n hn
  have hD := hs n c1 c2 c3
  obtain ⟨K, hK, hlip, hc⟩ := hD.exists_Lipschitz hZ hσ hRμ hR1
  obtain ⟨u, hu0, hu⟩ := exists_in_ball hστ.le hR0 hK hlip hc fun T hT u h0 hu hb => (pi_norm_lt_iff hR0).2 fun i => by
    have h1 := hD.apriori hZ hL hσ hRμ hR1 hT h0 hu hb i
    rw [← mul_div_assoc] at h1
    exact lt_of_pow_lt_pow_left₀ 2 hR0.le (h1.trans_lt c4)
  have hpos : ∀ t ∈ Icc σ τ, ∀ j, 0 < (Z (t, pt L n j) + u t (Sum.inl j)).im := fun t ht j => hμ.trans_le (hD.im_near ht ((hu t ht).1.le.trans hRμ) j)
  refine ⟨_, _, _, waveMap_of_error hZ hL hσ hu0 (fun t ht => (hu t ht).2) hpos, fun t ht j => ?_⟩
  rw [ofComplex_apply_of_im_pos (hpos t ht j)]
  show ‖Z (t, pt L n j) + u t (Sum.inl j) - Z (t, pt L n j)‖ < η
  rw [add_sub_cancel_left]
  exact ((norm_le_pi_norm (u t) _).trans_lt (hu t ht).1).trans_le hRη

end RH.GravityLaw.EinsteinLimit

#print axioms RH.GravityLaw.EinsteinLimit.exists_lattice_near
