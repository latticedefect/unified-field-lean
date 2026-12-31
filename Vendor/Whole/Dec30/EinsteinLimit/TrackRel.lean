import Vendor.Whole.Dec30.EinsteinLimit.Track

/-!
# A state whose error is small compared with itself stays near the exact evolution

**`track_rel`**: `φ' = −iρ h + R` with `⟪φ, h⟫` real and `‖R‖ ≤ δ ‖φ‖`, `y` the exact evolution of `φ(t₀)/‖φ(t₀)‖`; then `y(t)` is within `(6 δ (t₁ − t₀))^{1/2}` of a multiple of `φ(t)`. No bound of `‖φ‖` enters; `track` (`Track.lean`) needs one from
above and one from below.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.EinsteinLimit

open Set Filter MeasureTheory RH.GravityLaw.ManyPoints RH.GravityLaw.Root

open scoped Topology InnerProductSpace ComplexConjugate ENNReal

section abstract_track

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- **A state that solves the Schrödinger equation up to a small part of itself stays near the exact evolution.** As `track`, with the error measured against the state at the same time. -/
theorem track_rel {φ φ' h R y : ℝ → H} {ρ l : ℝ → ℝ} {t₀ t₁ δ : ℝ} (hφ : ∀ t ∈ Icc t₀ t₁, HasDerivAt φ (φ' t) t)
    (hR : ∀ t ∈ Icc t₀ t₁, φ' t = -(Complex.I * (ρ t : ℂ)) • h t + R t) (hreal : ∀ t ∈ Icc t₀ t₁, (⟪φ t, h t⟫_ℂ).im = 0)
    (hy : ∀ t ∈ Icc t₀ t₁, HasDerivAt (fun s => ⟪φ s, y s⟫_ℂ) (⟪φ' t, y t⟫_ℂ + -Complex.I * ((ρ t : ℂ) * (⟪h t, y t⟫_ℂ - (l t : ℂ) * ⟪φ t, y t⟫_ℂ))) t)
    (ny : ∀ t, ‖y t‖ = 1) (hδ : 0 ≤ δ) (hε : ∀ t ∈ Icc t₀ t₁, ‖R t‖ ≤ δ * ‖φ t‖) (hne : ∀ t ∈ Icc t₀ t₁, φ t ≠ 0)
    (h0 : y t₀ = ((‖φ t₀‖⁻¹ : ℝ) : ℂ) • φ t₀) {t : ℝ} (ht : t ∈ Icc t₀ t₁) : ∃ α : ℂ, ‖y t - α • φ t‖ ^ 2 ≤ 6 * δ * (t₁ - t₀) := by
  have ht₀ : t₀ ∈ Icc t₀ t₁ := left_mem_Icc.2 (ht.1.trans ht.2)
  have d1 : ∀ s ∈ Icc t₀ t₁, HasDerivAt (fun s => ‖φ s‖ ^ 2) (2 * (⟪φ s, R s⟫_ℂ).re) s := fun s hs => by
    have a := (hφ s hs).inner (𝕜 := ℂ) (hφ s hs)
    have b : HasDerivAt (fun s => (⟪φ s, φ s⟫_ℂ).re) (⟪φ s, φ' s⟫_ℂ + ⟪φ' s, φ s⟫_ℂ).re s := by
      exact (Complex.reCLM.hasFDerivAt (x := ⟪φ s, φ s⟫_ℂ)).comp_hasDerivAt s a
    have e : (fun s => (⟪φ s, φ s⟫_ℂ).re) = fun s => ‖φ s‖ ^ 2 := funext fun s => by rw [inner_self_c, ← Complex.ofReal_pow]; exact Complex.ofReal_re _
    rw [e] at b
    refine b.congr_deriv ?_
    have c : (⟪φ' s, φ s⟫_ℂ).re = (⟪φ s, φ' s⟫_ℂ).re := by rw [← inner_conj_symm, Complex.conj_re]
    rw [Complex.add_re, c, hR s hs, inner_add_right, inner_smul_right, Complex.add_re, show (-(Complex.I * (ρ s : ℂ)) * ⟪φ s, h s⟫_ℂ).re = 0 by simp [Complex.mul_re, hreal s hs]]
    ring
  have d2 : ∀ s ∈ Icc t₀ t₁, HasDerivAt (fun s => ‖⟪φ s, y s⟫_ℂ‖ ^ 2) (2 * (conj ⟪φ s, y s⟫_ℂ * ⟪R s, y s⟫_ℂ).re) s := fun s hs => by
    have a := hy s hs
    set c := ⟪φ s, y s⟫_ℂ with hc
    have e1 : ⟪φ' s, y s⟫_ℂ + -Complex.I * ((ρ s : ℂ) * (⟪h s, y s⟫_ℂ - (l s : ℂ) * c)) = Complex.I * ((ρ s * l s : ℝ) : ℂ) * c + ⟪R s, y s⟫_ℂ := by
      rw [hR s hs, inner_add_left, inner_smul_left, map_neg, map_mul, Complex.conj_I, Complex.conj_ofReal]
      push_cast; ring
    rw [e1] at a
    refine a.norm_sq.congr_deriv ?_
    rw [Complex.inner, ← hc]
    rw [show (Complex.I * ((ρ s * l s : ℝ) : ℂ) * c + ⟪R s, y s⟫_ℂ) * conj c = Complex.I * (((ρ s * l s) * Complex.normSq c : ℝ) : ℂ) + conj c * ⟪R s, y s⟫_ℂ by
      rw [Complex.ofReal_mul (ρ s * l s), Complex.normSq_eq_conj_mul_self]; ring, Complex.add_re]
    simp
  -- the part of `φ` off the line of `y`, relative to `φ`
  set g : ℝ → ℝ := fun s => ‖⟪φ s, y s⟫_ℂ‖ ^ 2 / ‖φ s‖ ^ 2 with hg
  have npos : ∀ s ∈ Icc t₀ t₁, 0 < ‖φ s‖ ^ 2 := fun s hs => pow_pos (norm_pos_iff.2 (hne s hs)) 2
  have d3 : ∀ s ∈ Icc t₀ t₁, HasDerivAt g ((2 * (conj ⟪φ s, y s⟫_ℂ * ⟪R s, y s⟫_ℂ).re * ‖φ s‖ ^ 2 - ‖⟪φ s, y s⟫_ℂ‖ ^ 2 * (2 * (⟪φ s, R s⟫_ℂ).re)) / (‖φ s‖ ^ 2) ^ 2) s := fun s hs =>
    (d2 s hs).div (d1 s hs) (npos s hs).ne'
  have lower : ∀ s ∈ Icc t₀ t₁, -(6 * δ) ≤ (2 * (conj ⟪φ s, y s⟫_ℂ * ⟪R s, y s⟫_ℂ).re * ‖φ s‖ ^ 2 - ‖⟪φ s, y s⟫_ℂ‖ ^ 2 * (2 * (⟪φ s, R s⟫_ℂ).re)) / (‖φ s‖ ^ 2) ^ 2 := fun s hs => by
    set b := ‖φ s‖ with hb
    have hb0 : 0 < b := norm_pos_iff.2 (hne s hs)
    have hRb := hε s hs
    have c1 : ‖⟪φ s, y s⟫_ℂ‖ ≤ b := (norm_inner_le_norm _ _).trans (by rw [ny, mul_one])
    have c2 : ‖⟪R s, y s⟫_ℂ‖ ≤ δ * b := (norm_inner_le_norm _ _).trans (by rw [ny, mul_one]; exact hRb)
    have a1 : |(⟪φ s, R s⟫_ℂ).re| ≤ b * (δ * b) := (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hRb hb0.le))
    have a2 : |(conj ⟪φ s, y s⟫_ℂ * ⟪R s, y s⟫_ℂ).re| ≤ b * (δ * b) := by
      refine (Complex.abs_re_le_norm _).trans ?_
      rw [norm_mul, RCLike.norm_conj]
      exact mul_le_mul c1 c2 (norm_nonneg _) hb0.le
    have a3 : ‖⟪φ s, y s⟫_ℂ‖ ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ (norm_nonneg _) c1 2
    rw [le_div_iff₀ (by positivity)]
    have a4 : ‖⟪φ s, y s⟫_ℂ‖ ^ 2 * (2 * (⟪φ s, R s⟫_ℂ).re) ≤ b ^ 2 * (2 * (b * (δ * b))) :=
      (mul_le_mul_of_nonneg_left (by linarith [(abs_le.1 a1).2]) (sq_nonneg _)).trans (mul_le_mul_of_nonneg_right a3 (by positivity))
    have a5 : -(2 * (b * (δ * b))) * b ^ 2 ≤ 2 * (conj ⟪φ s, y s⟫_ℂ * ⟪R s, y s⟫_ℂ).re * b ^ 2 := mul_le_mul_of_nonneg_right (by linarith [(abs_le.1 a2).1]) (sq_nonneg _)
    have a6 : 0 ≤ δ * b ^ 4 := by positivity
    nlinarith
  have hmono : MonotoneOn (fun s => g s + 6 * δ * s) (Icc t₀ t₁) := by
    have d4 : ∀ s ∈ Icc t₀ t₁, HasDerivAt (fun s => g s + 6 * δ * s) ((2 * (conj ⟪φ s, y s⟫_ℂ * ⟪R s, y s⟫_ℂ).re * ‖φ s‖ ^ 2 - ‖⟪φ s, y s⟫_ℂ‖ ^ 2 * (2 * (⟪φ s, R s⟫_ℂ).re)) / (‖φ s‖ ^ 2) ^ 2 + 6 * δ) s :=
      fun s hs => ((d3 s hs).add ((hasDerivAt_id s).const_mul (6 * δ))).congr_deriv (by ring)
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) (fun s hs => (d4 s hs).continuousAt.continuousWithinAt) (fun s hs => (d4 s (interior_subset hs)).differentiableAt.differentiableWithinAt) fun s hs => ?_
    rw [(d4 s (interior_subset hs)).deriv]
    linarith [lower s (interior_subset hs)]
  have g0 : g t₀ = 1 := by
    have hn : (‖φ t₀‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 (hne t₀ ht₀)
    have : ⟪φ t₀, y t₀⟫_ℂ = (‖φ t₀‖ : ℂ) := by
      rw [h0, inner_smul_right, inner_self_c]
      push_cast
      field_simp
    simp only [hg, this, Complex.norm_real, norm_norm]
    exact div_self (npos t₀ ht₀).ne'
  have a := hmono ht₀ ht ht.1
  simp only [g0] at a
  refine ⟨⟪φ t, y t⟫_ℂ / (‖φ t‖ : ℂ) ^ 2, ?_⟩
  rw [dist_line (hne t ht) (ny t), sub_div, div_self (npos t ht).ne']
  have : 6 * δ * (t - t₀) ≤ 6 * δ * (t₁ - t₀) := mul_le_mul_of_nonneg_left (by linarith [ht.2]) (by positivity)
  have e : g t = ‖⟪φ t, y t⟫_ℂ‖ ^ 2 / ‖φ t‖ ^ 2 := rfl
  rw [← e]
  linarith

end abstract_track

end RH.GravityLaw.EinsteinLimit

#print axioms RH.GravityLaw.EinsteinLimit.track_rel
