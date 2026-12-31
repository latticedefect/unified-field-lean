import Vendor.Whole.Dec30.EinsteinLimit.OnlyFluxBond

/-!
# The sum over the bonds: the flux of the two currents

The field `X = χ (α + β z)` moves all points, the point `j` with the weight `h(θ_j)`, `θ_j = j L/(n + 1)`. What is needed is the derivative of the coupling `V = ∑ d(z_j, z_{j+1})²` along it, times `dens₀ L n = (n + 1)/(2L)`.

* **`flux_near`**: when all points are within `ρ` of a path `w` in the open set `U` where `χ = 1`, the sum is `∫ h' ⟨k(w), w_θ⟩ dθ` up to `C (ρ + 1/(n + 1)) (1 + dens₀ V)`, `k = α + β z`. The points are only near the path, their steps are not near those
  of the path: the difference of the steps is summed by parts. `near_sum` is the same at one time, with an explicit constant `nearC`.
* **`flux_all`**: for all positions of the points the sum is at most `C (1 + dens₀ V)`. The field vanishes near the walls and far up, and it is Lipschitz for the distance of the half plane (`CutF.exists_lip`). The points need not be in the table, and
  one point is allowed (`flux_all'`).

Used by name: `fderiv_cpl_vf`, `fderiv_sqd_fst`, `parts_le`, `riemann_le`, `Path.exists_bounds` (`OnlyFluxBond.lean`), `test_bound` (`RootIILimit/TimesPhase.lean`), `im_tileC`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.EinsteinLimit

open Set Filter MeasureTheory UpperHalfPlane RH.BilliardBound RH.GravityLaw.ManyPoints RH.GravityLaw.Root RH.GravityLaw.RootIILimit

open scoped Topology ContDiff ComplexConjugate

/-! ## 1. Points near the path -/

/-- One bond near the path. -/
theorem near_term {c h' K₁ K₂ B Λ Q : ℝ} {cz cw f Δ : ℂ} (hc : |c| ≤ K₁) (hch : |c - h'| ≤ K₂) (hz : ‖cz‖ ≤ B) (hw : ‖cw‖ ≤ B) (hzw : ‖cz - cw‖ ≤ Λ) (hf : ‖f - Δ‖ ≤ Q * ‖Δ‖ ^ 2) :
    ‖(c : ℂ) * (cz * f) - (h' : ℂ) * cw * Δ‖ ≤ K₁ * B * Q * ‖Δ‖ ^ 2 + (K₁ * Λ + K₂ * B) * ‖Δ‖ := by
  have hK₁ : 0 ≤ K₁ := (abs_nonneg _).trans hc
  have hK₂ : 0 ≤ K₂ := (abs_nonneg _).trans hch
  have hB : 0 ≤ B := (norm_nonneg _).trans hz
  have e : (c : ℂ) * (cz * f) - (h' : ℂ) * cw * Δ = (c : ℂ) * cz * (f - Δ) + ((c : ℂ) * (cz - cw) + ((c - h' : ℝ) : ℂ) * cw) * Δ := by push_cast; ring
  rw [e]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_assoc (K₁ * B)]
    exact mul_le_mul (mul_le_mul hc hz (norm_nonneg _) hK₁) hf (norm_nonneg _) (by positivity)
  · rw [norm_mul]
    refine mul_le_mul_of_nonneg_right ((norm_add_le _ _).trans (add_le_add ?_ ?_)) (norm_nonneg _)
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul hc hzw (norm_nonneg _) hK₁
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul hch hw (norm_nonneg _) hK₂

theorem near_arith {c1 c2 c3 c4 c5 c6 c7 ρ s v : ℝ} (h1 : 0 ≤ c1) (h2 : 0 ≤ c2) (h3 : 0 ≤ c3) (h4 : 0 ≤ c4) (h5 : 0 ≤ c5) (h6 : 0 ≤ c6) (h7 : 0 ≤ c7) (hρ : 0 ≤ ρ) (hs : 0 ≤ s) (hv : 0 ≤ v) :
    c1 * s * v + (c2 * ρ + c3 * s) * (c4 + c5 * v) + c7 * ρ + c6 * s ≤ (c1 + (c2 + c3) * (c4 + c5) + c6 + c7) * (ρ + s) * (1 + v) := by
  have : 0 ≤ (c1 + (c2 + c3) * (c4 + c5) + c6 + c7) * (ρ + s) * (1 + v) - (c1 * s * v + (c2 * ρ + c3 * s) * (c4 + c5 * v) + c7 * ρ + c6 * s) := by
    ring_nf
    positivity
  linarith

/-- The bound for the field as a covector. -/
def covB (α β R : ℝ) : ℝ := 4 * (|α| + |β| * R)

/-- Its Lipschitz constant. -/
def covL (α β R : ℝ) : ℝ := 4 * |β| + 16 * (|α| + |β| * R)

/-- The Lipschitz constant of the field along the path, times the derivative of the test function. -/
def covG (α β R M K₁ K₂ : ℝ) : ℝ := K₂ * covB α β R + K₁ * (covL α β R * M)

/-- The constant of `near_sum`. -/
def nearC (L α β R M K₁ K₂ : ℝ) : ℝ := K₁ * covB α β R * (2 * (2 * R) + 1 + 2 * (2 * R) ^ 2) * (2 * R ^ 2 * (2 * L)) + (K₁ * covL α β R + K₂ * L * covB α β R) * (L / 2 + 2 * R ^ 2) +
  L * covG α β R M K₁ K₂ * M * L + L * covG α β R M K₁ K₂

section near

variable {L α β R M K₁ K₂ ρ : ℝ} {h : Test L} {u u' : ℝ → ℂ} {n : ℕ} {z : Fin (n + 1) → ℍ}

theorem covB_nonneg (hR : 0 ≤ R) : 0 ≤ covB α β R := by unfold covB; positivity

theorem covL_nonneg (hR : 0 ≤ R) : 0 ≤ covL α β R := by unfold covL; positivity

theorem covG_nonneg (hR : 0 ≤ R) (hM : 0 ≤ M) (h1 : 0 ≤ K₁) (h2 : 0 ≤ K₂) : 0 ≤ covG α β R M K₁ K₂ := by
  have := covB_nonneg (α := α) (β := β) hR
  have := covL_nonneg (α := α) (β := β) hR
  unfold covG; positivity

theorem nearC_nonneg (hL : 0 < L) (hR : 0 ≤ R) (hM : 0 ≤ M) (h1 : 0 ≤ K₁) (h2 : 0 ≤ K₂) : 0 ≤ nearC L α β R M K₁ K₂ := by
  have := covB_nonneg (α := α) (β := β) hR
  have := covL_nonneg (α := α) (β := β) hR
  have := covG_nonneg (α := α) (β := β) hR hM h1 h2
  unfold nearC; positivity

/-- The derivative of the test function times the field along the path. -/
def covP (α β : ℝ) (h : Test L) (u : ℝ → ℂ) (θ : ℝ) : ℂ := ((Test.D h).1 θ : ℂ) * covF α β (u θ)

theorem covP_lip (hK₁ : ∀ x, |(Test.D h).1 x| ≤ K₁) (hK₂ : ∀ x, |(Test.D (Test.D h)).1 x| ≤ K₂) (hu : ∀ x, HasDerivAt u (u' x) x) (hi : ∀ x, 1 / 2 ≤ (u x).im) (hR : ∀ x, ‖u x‖ ≤ R)
    (hM : ∀ x, ‖u' x‖ ≤ M) (x y : ℝ) : ‖covP α β h u x - covP α β h u y‖ ≤ covG α β R M K₁ K₂ * |x - y| := by
  have k1 : 0 ≤ K₁ := (abs_nonneg _).trans (hK₁ 0)
  have k2 : 0 ≤ K₂ := (abs_nonneg _).trans (hK₂ 0)
  have kL := covL_nonneg (α := α) (β := β) ((norm_nonneg _).trans (hR 0))
  have a1 : ‖u x - u y‖ ≤ M * |x - y| := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le (f := u) (fun x _ => (hu x).hasDerivWithinAt) (fun x _ => hM x) (mem_univ y) (mem_univ x)
  have a2 : ‖covF α β (u x) - covF α β (u y)‖ ≤ covL α β R * (M * |x - y|) := (covF_lip (hi x) (hi y) (hR y)).trans (mul_le_mul_of_nonneg_left a1 kL)
  have a3 := test_lip (Test.D h) hK₂ y x
  have a4 : ‖covF α β (u x)‖ ≤ covB α β R := norm_covF_le (hi x) (hR x)
  have e : covP α β h u x - covP α β h u y = (((Test.D h).1 x - (Test.D h).1 y : ℝ) : ℂ) * covF α β (u x) + ((Test.D h).1 y : ℂ) * (covF α β (u x) - covF α β (u y)) := by
    rw [covP, covP]; push_cast; ring
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
  have b1 := mul_le_mul a3 a4 (norm_nonneg _) (by positivity)
  have b2 := mul_le_mul (hK₁ y) a2 (norm_nonneg _) k1
  refine (add_le_add b1 b2).trans (le_of_eq ?_)
  rw [covG]; ring

theorem near_int (hu : ∀ x, HasDerivAt u (u' x) x) (hc : Continuous u') (hG : Continuous (covP α β h u)) :
    ∫ θ in (0 : ℝ)..L, (Test.D h).1 θ * cur α β (u θ) (u' θ) = (∫ θ in (0 : ℝ)..L, covP α β h u θ * u' θ).re := by
  have a := Complex.reCLM.intervalIntegral_comp_comm (f := fun θ => covP α β h u θ * u' θ) (μ := volume) ((hG.mul hc).intervalIntegrable 0 L)
  rw [← Complex.reCLM_apply, ← a]
  refine intervalIntegral.integral_congr fun θ _ => ?_
  show _ = (covP α β h u θ * u' θ).re
  rw [cur_eq, covP, mul_assoc, Complex.re_ofReal_mul]

/-- The sum over the bonds with the forces of the neighbours. -/
theorem near_re (hL : 0 < L) (h : Test L) (z : Fin (n + 1) → ℍ) :
    dens₀ L n * ∑ l : Fin (n + 1), (h.1 ((l : ℕ) * (L / ((n : ℝ) + 1))) - h.1 ((finRotate (n + 1) l : ℕ) * (L / ((n : ℝ) + 1)))) * fderiv ℝ sqd ((z l : ℂ), (z (finRotate (n + 1) l) : ℂ)) (motF α β (z l), 0) =
      (∑ l : Fin (n + 1), (((h.1 ((l : ℕ) * (L / ((n : ℝ) + 1)) + L / ((n : ℝ) + 1)) - h.1 ((l : ℕ) * (L / ((n : ℝ) + 1)))) / (L / ((n : ℝ) + 1)) : ℝ) : ℂ) *
        (covF α β (z l) * lf (z l) ((z (finRotate (n + 1) l) : ℂ) - z l))).re := by
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rw [Finset.mul_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [per_next h.2.2 l, fderiv_sqd_fst, Complex.re_ofReal_mul, ← cur_eq, dens₀]
  field_simp
  ring

theorem near_sum (hL : 0 < L) (hK₁ : ∀ x, |(Test.D h).1 x| ≤ K₁) (hK₂ : ∀ x, |(Test.D (Test.D h)).1 x| ≤ K₂) (hu : ∀ x, HasDerivAt u (u' x) x) (hc : Continuous u') (hp : Function.Periodic u L)
    (hi : ∀ x, 1 / 2 ≤ (u x).im) (hR : ∀ x, ‖u x‖ ≤ R) (hM : ∀ x, ‖u' x‖ ≤ M) (hz : ∀ j : Fin (n + 1), ‖(z j : ℂ) - u ((j : ℕ) * (L / ((n : ℝ) + 1)))‖ ≤ ρ) (hzi : ∀ j, 1 / 2 ≤ (z j : ℂ).im)
    (hzR : ∀ j, ‖(z j : ℂ)‖ ≤ R) :
    |dens₀ L n * ∑ l : Fin (n + 1), (h.1 ((l : ℕ) * (L / ((n : ℝ) + 1))) - h.1 ((finRotate (n + 1) l : ℕ) * (L / ((n : ℝ) + 1)))) *
        fderiv ℝ sqd ((z l : ℂ), (z (finRotate (n + 1) l) : ℂ)) (motF α β (z l), 0) - ∫ θ in (0 : ℝ)..L, (Test.D h).1 θ * cur α β (u θ) (u' θ)| ≤
      nearC L α β R M K₁ K₂ * (ρ + 1 / ((n : ℝ) + 1)) * (1 + dens₀ L n * coupling z) := by
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have k1 : 0 ≤ K₁ := (abs_nonneg _).trans (hK₁ 0)
  have k2 : 0 ≤ K₂ := (abs_nonneg _).trans (hK₂ 0)
  have hR0 : 0 ≤ R := (norm_nonneg _).trans (hR 0)
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hρ : 0 ≤ ρ := (norm_nonneg _).trans (hz 0)
  have kB := covB_nonneg (α := α) (β := β) hR0
  have kL := covL_nonneg (α := α) (β := β) hR0
  have kG := covG_nonneg (α := α) (β := β) hR0 hM0 k1 k2
  have Gl := covP_lip (α := α) (β := β) hK₁ hK₂ hu hi hR hM
  have hGc : Continuous (covP α β h u) := (LipschitzWith.of_dist_le_mul (K := ⟨_, kG⟩) fun x y => by rw [dist_eq_norm, Real.dist_eq]; exact Gl x y).continuous
  have hGp : Function.Periodic (covP α β h u) L := fun x => by rw [covP, covP, hp x, (Test.D h).2.2 x]
  have rs := riemann_le hL kG Gl hu hc hM n
  rw [near_re hL h z, near_int hu hc hGc, ← Complex.sub_re]
  refine (Complex.abs_re_le_norm _).trans ?_
  obtain ⟨a, ha⟩ : ∃ a, a = L / ((n : ℝ) + 1) := ⟨_, rfl⟩
  have ha0 : 0 < a := by rw [ha]; positivity
  have hna : ((n : ℝ) + 1) * a = L := by rw [ha]; field_simp
  have nx : ∀ l : Fin (n + 1), u ((finRotate (n + 1) l : ℕ) * a) = u ((l : ℕ) * a + a) := fun l => by rw [ha]; exact per_next hp l
  have ng : ∀ l : Fin (n + 1), covP α β h u ((finRotate (n + 1) l : ℕ) * a) = covP α β h u ((l : ℕ) * a + a) := fun l => by rw [ha]; exact per_next hGp l
  rw [← ha] at rs hz ⊢
  obtain ⟨I, hI⟩ : ∃ I, I = ∫ θ in (0 : ℝ)..L, covP α β h u θ * u' θ := ⟨_, rfl⟩
  rw [← hI] at rs ⊢
  have ps := parts_le (n := n) (fun l => covP α β h u ((l : ℕ) * a)) (fun l => (z l : ℂ) - u ((l : ℕ) * a)) (K := covG α β R M K₁ K₂ * a) (fun l => by
    rw [ng l]
    refine (Gl _ _).trans (le_of_eq ?_)
    rw [show ((l : ℕ) : ℝ) * a - ((l : ℕ) * a + a) = -a by ring, abs_neg, abs_of_pos ha0]) hz
  have ts : ‖∑ l : Fin (n + 1), ((((h.1 ((l : ℕ) * a + a) - h.1 ((l : ℕ) * a)) / a : ℝ) : ℂ) * (covF α β (z l) * lf (z l) ((z (finRotate (n + 1) l) : ℂ) - z l)) -
      covP α β h u ((l : ℕ) * a) * ((z (finRotate (n + 1) l) : ℂ) - z l))‖ ≤
      K₁ * covB α β R * (2 * (2 * R) + 1 + 2 * (2 * R) ^ 2) * ∑ l : Fin (n + 1), ‖(z (finRotate (n + 1) l) : ℂ) - z l‖ ^ 2 +
        (K₁ * (covL α β R * ρ) + K₂ * a * covB α β R) * ∑ l : Fin (n + 1), ‖(z (finRotate (n + 1) l) : ℂ) - z l‖ := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ => ?_)
    refine near_term ?_ (test_step h hK₂ ha0 _) (norm_covF_le (hzi l) (hzR l)) (norm_covF_le (hi _) (hR _)) ((covF_lip (hzi l) (hi _) (hR _)).trans (mul_le_mul_of_nonneg_left (hz l) kL))
      (lf_sub_le (hzi l) (hzi _) ((norm_sub_le _ _).trans (by linarith [hzR l, hzR (finRotate (n + 1) l)])))
    rw [abs_div, abs_of_pos ha0, div_le_iff₀ ha0]
    exact (test_lip h hK₁ _ _).trans (le_of_eq (by rw [add_sub_cancel_left, abs_of_pos ha0]))
  have s2 : ∑ l : Fin (n + 1), ‖(z (finRotate (n + 1) l) : ℂ) - z l‖ ^ 2 ≤ 2 * R ^ 2 * coupling z := by
    rw [coupling, Finset.mul_sum]
    exact Finset.sum_le_sum fun l _ => norm_sq_step_le (hzR l) (hzR _)
  have s1 := sum_le_dens hL n fun l => ‖(z (finRotate (n + 1) l) : ℂ) - z l‖
  have split : ∑ l : Fin (n + 1), (((h.1 ((l : ℕ) * a + a) - h.1 ((l : ℕ) * a)) / a : ℝ) : ℂ) * (covF α β (z l) * lf (z l) ((z (finRotate (n + 1) l) : ℂ) - z l)) - I =
      ∑ l : Fin (n + 1), ((((h.1 ((l : ℕ) * a + a) - h.1 ((l : ℕ) * a)) / a : ℝ) : ℂ) * (covF α β (z l) * lf (z l) ((z (finRotate (n + 1) l) : ℂ) - z l)) -
        covP α β h u ((l : ℕ) * a) * ((z (finRotate (n + 1) l) : ℂ) - z l)) +
      ∑ l : Fin (n + 1), covP α β h u ((l : ℕ) * a) * (((z (finRotate (n + 1) l) : ℂ) - u ((finRotate (n + 1) l : ℕ) * a)) - ((z l : ℂ) - u ((l : ℕ) * a))) +
      (∑ l : Fin (n + 1), covP α β h u ((l : ℕ) * a) * (u ((l : ℕ) * a + a) - u ((l : ℕ) * a)) - I) := by
    rw [← add_sub_assoc, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [nx l]
    ring
  rw [split]
  refine (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans (add_le_add ts ps)) rs).trans ?_)
  obtain ⟨S1, hS1⟩ : ∃ S, S = ∑ l : Fin (n + 1), ‖(z (finRotate (n + 1) l) : ℂ) - z l‖ := ⟨_, rfl⟩
  obtain ⟨S2, hS2⟩ : ∃ S, S = ∑ l : Fin (n + 1), ‖(z (finRotate (n + 1) l) : ℂ) - z l‖ ^ 2 := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v, v = dens₀ L n * coupling z := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s, s = 1 / ((n : ℝ) + 1) := ⟨_, rfl⟩
  have hd := dens₀_nonneg hL n
  have hv0 : 0 ≤ v := by rw [hv]; exact mul_nonneg hd (coupling_nonneg z)
  have hs0 : 0 ≤ s := by rw [hs]; positivity
  have has : a = L * s := by rw [ha, hs]; ring
  have hV : coupling z = 2 * L * s * v := by rw [hv, hs, dens₀]; field_simp
  rw [← hS2] at s1 s2
  have s1 : S1 ≤ L / 2 + dens₀ L n * S2 := by rw [hS1]; exact s1
  have s1' : S1 ≤ L / 2 + 2 * R ^ 2 * v := s1.trans (add_le_add le_rfl ((mul_le_mul_of_nonneg_left s2 hd).trans (le_of_eq (by rw [hv]; ring))))
  rw [hV] at s2
  rw [← hS1, ← hS2, ← hv, ← hs]
  have q0 : 0 ≤ 2 * (2 * R) + 1 + 2 * (2 * R) ^ 2 := by positivity
  have t1 := mul_le_mul_of_nonneg_left s2 (show 0 ≤ K₁ * covB α β R * (2 * (2 * R) + 1 + 2 * (2 * R) ^ 2) by positivity)
  have t2 := mul_le_mul_of_nonneg_left s1' (show 0 ≤ K₁ * (covL α β R * ρ) + K₂ * a * covB α β R by positivity)
  refine (add_le_add (add_le_add (add_le_add t1 t2) le_rfl) le_rfl).trans ?_
  have fin := near_arith (c1 := K₁ * covB α β R * (2 * (2 * R) + 1 + 2 * (2 * R) ^ 2) * (2 * R ^ 2 * (2 * L))) (c2 := K₁ * covL α β R) (c3 := K₂ * L * covB α β R) (c4 := L / 2) (c5 := 2 * R ^ 2)
    (c6 := L * covG α β R M K₁ K₂ * M * L) (c7 := L * covG α β R M K₁ K₂) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) hρ hs0 hv0
  refine le_trans (le_of_eq ?_) fin
  rw [show ((n : ℝ) + 1) * (covG α β R M K₁ K₂ * a * ρ) = covG α β R M K₁ K₂ * ρ * (((n : ℝ) + 1) * a) by ring, hna, has]
  ring

end near

set_option linter.unusedVariables false in
/-- **The flux of the lattice near a path**: the derivative of the coupling along the field, with the weights `h(θ_j)`, is `∫ h' ⟨k(w), w_θ⟩ dθ` up to the distance of the points from the path and the spacing, times `1 + dens₀ V`. The constant is the same
at all times, for all numbers of points and all positions. -/
theorem flux_near {L σ τ : ℝ} (hL : 0 < L) (hστ : σ ≤ τ) {w : ℝ × ℝ → ℂ} (hw : Path L σ τ w) {χ : ℂ → ℝ} {U : Set ℂ} (hχ : CutF χ U) (hU : ∀ t ∈ Icc σ τ, ∀ θ, w (t, θ) ∈ U) (α β : ℝ) (h : Test L) :
    ∃ C ρ₀ : ℝ, 0 ≤ C ∧ 0 < ρ₀ ∧ ∀ t ∈ Icc σ τ, ∀ (n : ℕ) (z : Fin (n + 1) → ℍ) (ρ : ℝ), 1 ≤ n → ρ ≤ ρ₀ → (∀ j : Fin (n + 1), ‖(z j : ℂ) - w (t, j * (L / ((n : ℝ) + 1)))‖ ≤ ρ) →
      |dens₀ L n * fderiv ℝ cpl (cz z) (fun j => h.1 (j * (L / ((n : ℝ) + 1))) • vf χ α β (z j)) - ∫ θ in (0 : ℝ)..L, (Test.D h).1 θ * cur α β (w (t, θ)) (dθ w (t, θ))| ≤
        C * (ρ + 1 / ((n : ℝ) + 1)) * (1 + dens₀ L n * coupling z) := by
  obtain ⟨R, M, ρ₁, hR0, hM0, hρ₁, hb⟩ := hw.exists_bounds hL hχ.isOpen hU
  obtain ⟨K₁, k1, hK₁⟩ := test_bound hL (Test.D h)
  obtain ⟨K₂, k2, hK₂⟩ := test_bound hL (Test.D (Test.D h))
  refine ⟨nearC L α β (R + 1) M K₁ K₂, min ρ₁ (1 / 4), nearC_nonneg hL (by linarith) hM0 k1 k2, lt_min hρ₁ (by norm_num), fun t ht n z ρ _ hρ hz => ?_⟩
  have r1 : ρ ≤ ρ₁ := hρ.trans (min_le_left _ _)
  have r2 : ρ ≤ 1 / 4 := hρ.trans (min_le_right _ _)
  have hχ1 : ∀ j, χ (z j) = 1 := fun j => hχ.one _ ((hb t ht _).2.2 _ ((hz j).trans r1))
  have hu : ∀ x, HasDerivAt (fun x => w (t, x)) (dθ w (t, x)) x := fun x => by
    have a := hasDerivAt_dθ (Z := w) (t := t) (θ := 0) (s := x) ((hw.smooth (t, 0 + x) ht).of_le (by norm_num))
    simpa only [zero_add] using a
  have hc : Continuous fun x => dθ w (t, x) := continuous_iff_continuousAt.2 fun x =>
    (contDiffAt_dθ (m := 1) (hw.smooth (t, x) ht) (by norm_num)).continuousAt.comp (f := fun x : ℝ => (t, x)) (by fun_prop)
  have hi : ∀ x, 3 / 4 ≤ (w (t, x)).im := fun x => im_tileC (hw.inside t ht x)
  have hzi : ∀ j, 1 / 2 ≤ (z j : ℂ).im := fun j => by
    have a := (Complex.abs_im_le_norm _).trans (hz j)
    rw [Complex.sub_im] at a
    linarith [hi ((j : ℕ) * (L / ((n : ℝ) + 1))), (abs_le.1 a).1]
  have hzR : ∀ j, ‖(z j : ℂ)‖ ≤ R + 1 := fun j => by
    have a := norm_add_le ((z j : ℂ) - w (t, (j : ℕ) * (L / ((n : ℝ) + 1)))) (w (t, (j : ℕ) * (L / ((n : ℝ) + 1))))
    rw [sub_add_cancel] at a
    linarith [hz j, (hb t ht ((j : ℕ) * (L / ((n : ℝ) + 1)))).1]
  have key := near_sum (α := α) (β := β) (h := h) hL hK₁ hK₂ hu hc (hw.periodic t ht) (fun x => by linarith [hi x]) (fun x => (hb t ht x).1.trans (by linarith)) (fun x => (hb t ht x).2.1) hz hzi hzR
  rw [fderiv_cpl_vf]
  simp only [hχ1, mul_one]
  exact key

/-! ## 2. All positions -/

/-- **The cut-off is Lipschitz for the distance of the half plane, and the field has bounded length on its support.** -/
theorem CutF.exists_lip {χ : ℂ → ℝ} {U : Set ℂ} (hχ : CutF χ U) (α β : ℝ) :
    ∃ Λ B : ℝ, 0 ≤ Λ ∧ 0 ≤ B ∧ (∀ z w : ℍ, |χ z - χ w| ≤ Λ * dist z w) ∧ ∀ z : ℍ, χ z ≠ 0 → ‖motF α β z‖ / z.im ≤ B := by
  obtain ⟨Λ, hΛ⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hχ.compact hχ.smooth (by simp)
  obtain ⟨A₀, hA₀⟩ := hχ.compact.isCompact.exists_bound_of_continuousOn (f := fun z => z) continuousOn_id
  obtain ⟨A, hA⟩ : ∃ A, A = max A₀ 0 := ⟨_, rfl⟩
  have hA0 : 0 ≤ A := by rw [hA]; exact le_max_right _ _
  have hs : ∀ z : ℍ, χ z ≠ 0 → ‖(z : ℂ)‖ ≤ A ∧ 1 / 2 ≤ z.im := fun z hz => by
    have h1 : (z : ℂ) ∈ tsupport χ := subset_tsupport χ hz
    have h2 : 3 / 4 ≤ z.im := im_tileC (hχ.inside h1)
    exact ⟨(hA₀ _ h1).trans (by rw [hA]; exact le_max_left _ _), by linarith⟩
  have one : ∀ z w : ℍ, χ w ≠ 0 → |χ z - χ w| ≤ (1 + Λ * A * 2) * dist z w := fun z w h => by
    have d0 : 0 ≤ dist z w := dist_nonneg
    rcases le_total 1 (dist z w) with h1 | h1
    · have a : |χ z - χ w| ≤ 1 := by rw [abs_le]; constructor <;> linarith [hχ.nonneg z, hχ.nonneg w, hχ.le_one z, hχ.le_one w]
      have : 0 ≤ Λ * A * 2 * dist z w := by positivity
      linarith
    · have a := hΛ.dist_le_mul (z : ℂ) w
      rw [Real.dist_eq] at a
      have b := dist_coe_le z w
      have c : Real.exp (dist z w) - 1 ≤ 2 * dist z w := by
        have := Real.abs_exp_sub_one_le (x := dist z w) (by rwa [abs_of_nonneg d0])
        rw [abs_of_nonneg d0] at this
        exact (le_abs_self _).trans this
      have e : w.im ≤ A := ((le_abs_self _).trans (Complex.abs_im_le_norm (w : ℂ))).trans (hs w h).1
      have f : dist (z : ℂ) w ≤ A * (2 * dist z w) := b.trans (mul_le_mul e c (by linarith [Real.add_one_le_exp (dist z w)]) hA0)
      have g := mul_le_mul_of_nonneg_left f Λ.coe_nonneg
      linarith
  refine ⟨1 + Λ * A * 2, 2 * (|α| + |β| * A), by positivity, by positivity, fun z w => ?_, fun z hz => ?_⟩
  · by_cases h : χ w = 0
    · by_cases h' : χ z = 0
      · rw [h, h', sub_zero, abs_zero]; positivity
      · rw [abs_sub_comm, dist_comm]; exact one w z h'
    · exact one z w h
  · obtain ⟨a, b⟩ := hs z hz
    rw [div_le_iff₀ z.im_pos]
    have c := norm_motF_le (α := α) (β := β) a
    have d : 0 ≤ |α| + |β| * A := (norm_nonneg _).trans c
    nlinarith

/-- One bond, for any two points. -/
theorem bond_all {χ : ℂ → ℝ} {α β Λ B K₀ e p q : ℝ} (h0 : ∀ z, 0 ≤ χ z) (h1 : ∀ z, χ z ≤ 1) (hB : 0 ≤ B) (hΛ : ∀ z w : ℍ, |χ z - χ w| ≤ Λ * dist z w)
    (hm : ∀ z : ℍ, χ z ≠ 0 → ‖motF α β z‖ / z.im ≤ B) (hq : |q| ≤ K₀) (hpq : |p - q| ≤ e) (z w : ℍ) :
    |(p * χ z - q * χ w) * fderiv ℝ sqd ((z : ℂ), (w : ℂ)) (motF α β z, 0)| ≤ (e + K₀ * (Λ * dist z w)) * (2 * dist z w * B) := by
  have he : 0 ≤ e := (abs_nonneg _).trans hpq
  have hK : 0 ≤ K₀ := (abs_nonneg _).trans hq
  have hd : 0 ≤ dist z w := dist_nonneg
  have hl : 0 ≤ Λ * dist z w := (abs_nonneg _).trans (hΛ z w)
  have a1 : |p * χ z - q * χ w| ≤ e + K₀ * (Λ * dist z w) := by
    rw [show p * χ z - q * χ w = (p - q) * χ z + q * (χ z - χ w) by ring]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_of_nonneg (h0 z)]
      exact (mul_le_mul hpq (h1 z) (h0 z) he).trans (le_of_eq (mul_one e))
    · rw [abs_mul]; exact mul_le_mul hq (hΛ z w) (abs_nonneg _) hK
  by_cases hz : χ z = 0
  · by_cases hw : χ w = 0
    · rw [hz, hw, mul_zero, mul_zero, sub_zero, zero_mul, abs_zero]; positivity
    · have b : fderiv ℝ sqd ((z : ℂ), (w : ℂ)) (motF α β z, 0) + fderiv ℝ sqd ((z : ℂ), (w : ℂ)) (0, motF α β w) = 0 := fderiv_sqd_motion α β (coe_mem_upp z w)
      rw [abs_mul, eq_neg_of_add_eq_zero_left b, abs_neg]
      exact mul_le_mul a1 ((abs_fderiv_snd_le z w _).trans (mul_le_mul_of_nonneg_left (hm w hw) (by positivity))) (abs_nonneg _) (by positivity)
  · rw [abs_mul]
    exact mul_le_mul a1 ((abs_fderiv_fst_le z w _).trans (mul_le_mul_of_nonneg_left (hm z hz) (by positivity))) (abs_nonneg _) (by positivity)

/-- **The flux of the lattice is bounded by the coupling**, for all numbers of points and all positions in the half plane. -/
theorem flux_all' {L : ℝ} (hL : 0 < L) {χ : ℂ → ℝ} {U : Set ℂ} (hχ : CutF χ U) (α β : ℝ) (h : Test L) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (z : Fin (n + 1) → ℍ),
    |dens₀ L n * fderiv ℝ cpl (cz z) (fun j => h.1 (j * (L / ((n : ℝ) + 1))) • vf χ α β (z j))| ≤ C * (1 + dens₀ L n * coupling z) := by
  obtain ⟨Λ, B, hΛ0, hB0, hΛ, hB⟩ := hχ.exists_lip α β
  obtain ⟨K₀, k0, hK₀⟩ := test_bound hL h
  obtain ⟨K₁, k1, hK₁⟩ := test_bound hL (Test.D h)
  refine ⟨2 * B * (K₁ / 2 * (L / 2 + 1) + K₀ * Λ), by positivity, fun n z => ?_⟩
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hd := dens₀_nonneg hL n
  obtain ⟨a, ha⟩ : ∃ a, a = L / ((n : ℝ) + 1) := ⟨_, rfl⟩
  have ha0 : 0 < a := by rw [ha]; positivity
  have hda : dens₀ L n * a = 1 / 2 := by rw [ha, dens₀]; field_simp
  have b1 : ∀ l : Fin (n + 1), |(h.1 ((l : ℕ) * a) * χ (z l) - h.1 ((finRotate (n + 1) l : ℕ) * a) * χ (z (finRotate (n + 1) l))) *
      fderiv ℝ sqd ((z l : ℂ), (z (finRotate (n + 1) l) : ℂ)) (motF α β (z l), 0)| ≤ 2 * B * (K₁ * a * ManyPoints.gap l z + K₀ * Λ * ManyPoints.gap l z ^ 2) := fun l => by
    refine (bond_all hχ.nonneg hχ.le_one hB0 hΛ hB (hK₀ _) (e := K₁ * a) ?_ (z l) (z (finRotate (n + 1) l))).trans (le_of_eq (by rw [ManyPoints.gap]; ring))
    rw [abs_sub_comm, show h.1 ((finRotate (n + 1) l : ℕ) * a) = h.1 ((l : ℕ) * a + a) by rw [ha]; exact per_next h.2.2 l]
    exact (test_lip h hK₁ _ _).trans (le_of_eq (by rw [add_sub_cancel_left, abs_of_pos ha0]))
  rw [fderiv_cpl_vf, ← ha, abs_mul, abs_of_nonneg hd]
  have b2 := (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l (_ : l ∈ Finset.univ) => b1 l)
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at b2
  have s1 := sum_le_dens hL n fun l => ManyPoints.gap l z
  have s1 : ∑ l, ManyPoints.gap l z ≤ L / 2 + dens₀ L n * coupling z := s1
  have hv0 : 0 ≤ dens₀ L n * coupling z := mul_nonneg hd (coupling_nonneg z)
  have b3 := mul_le_mul_of_nonneg_left b2 hd
  refine b3.trans ?_
  rw [show ∑ l, ManyPoints.gap l z ^ 2 = coupling z from rfl]
  obtain ⟨v, hv⟩ : ∃ v, v = dens₀ L n * coupling z := ⟨_, rfl⟩
  rw [← hv] at s1 hv0 ⊢
  calc _ = 2 * B * (K₁ * (dens₀ L n * a) * ∑ l, ManyPoints.gap l z + K₀ * Λ * (dens₀ L n * coupling z)) := by ring
    _ = 2 * B * (K₁ / 2 * ∑ l, ManyPoints.gap l z + K₀ * Λ * v) := by rw [hda, ← hv]; ring
    _ ≤ 2 * B * (K₁ / 2 * (L / 2 + v) + K₀ * Λ * v) := by gcongr
    _ ≤ _ := by
      have : 0 ≤ 2 * B * (K₁ / 2 * (L / 2 + 1) + K₀ * Λ) * (1 + v) - 2 * B * (K₁ / 2 * (L / 2 + v) + K₀ * Λ * v) := by ring_nf; positivity
      linarith

/-- **The flux on the whole table.** -/
theorem flux_all {L : ℝ} (hL : 0 < L) {χ : ℂ → ℝ} {U : Set ℂ} (hχ : CutF χ U) (α β : ℝ) (h : Test L) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (z : Fin (n + 1) → ℍ), 1 ≤ n → (∀ j, z j ∈ tile) →
    |dens₀ L n * fderiv ℝ cpl (cz z) (fun j => h.1 (j * (L / ((n : ℝ) + 1))) • vf χ α β (z j))| ≤ C * (1 + dens₀ L n * coupling z) := by
  obtain ⟨C, hC, H⟩ := flux_all' hL hχ α β h
  exact ⟨C, hC, fun n z _ _ => H n z⟩

end RH.GravityLaw.EinsteinLimit

#print axioms RH.GravityLaw.EinsteinLimit.flux_near
#print axioms RH.GravityLaw.EinsteinLimit.flux_all
