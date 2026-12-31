import Vendor.Whole.Dec30.EinsteinLimit.OnlyVelForm
import Vendor.Whole.Dec30.EinsteinLimit.OnlyLaw

/-!
# The velocity law along a slow curve

`velG` is the mean of `(L/m) ∑_j h_j u(w(t, θ_j), z_j)`, `u(w, z) = χ(z) Re(k̄(w)(z − w))/(Im w)²`. **`velocity_law`**: along a slow curve near the path it is small, and its derivative in the time is the current minus `∫ h ⟨k(w), w_t⟩ dθ`, up to a constant times `errQ`.
`field_term` (from `field_small`): a field that is small near the path moves the state little.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.EinsteinLimit

open Set Filter MeasureTheory UpperHalfPlane RH.BilliardBound RH.GravityLaw.ManyPoints RH.GravityLaw.Root RH.GravityLaw.RootIILimit

open scoped Topology ContDiff InnerProductSpace ComplexConjugate BoundedContinuousFunction

variable {N : ℕ}

/-- The function whose velocity is the current: `(L/m) ∑_j h_j ⟨u(w(t, θ_j), z_j)⟩`. -/
def velG (L : ℝ) (n : ℕ) (χ : ℂ → ℝ) (α β : ℝ) (h : Test L) (w : ℝ × ℝ → ℂ) (F : ℝ → Core (n + 1)) (s : ℝ) : ℝ :=
  ∑ j : Fin (n + 1), L / ((n : ℝ) + 1) * wts L n h j * ∫ z, uF χ α β (w (s, j * (L / ((n : ℝ) + 1)))) (z j) * ‖(F s).1 (cz z)‖ ^ 2 ∂muN (n + 1)

/-- The field `Dv` with weights moves little. -/
theorem field_term {L ħ E ρ f H K : ℝ} {n : ℕ} (hL : 0 < L) (hħ : 0 < ħ) (hE : 0 ≤ E) (hρ : 0 ≤ ρ) (hH : 0 ≤ H) (hK : 0 ≤ K) (F : Core (n + 1)) {D : Fin (n + 1) → ℂ → ℂ} (hD : ∀ j, Continuous (D j)) {A : Set (Fin (n + 1) → ℍ)} (hA : MeasurableSet A)
    (h1 : ∀ (j) (z : ℍ), ‖D j z‖ ≤ z.im * K) (h2 : ∀ z ∉ A, ∀ j, ‖D j (z j)‖ ≤ (z j).im * (K * ρ)) {h : Fin (n + 1) → ℝ} (hh : ∀ j, |h j| ≤ H) (hF : ‖cv none F‖ ≤ 1) (hf : ‖indV hA (cv none F)‖ ≤ f)
    (hkin : ħ ^ 2 * dens₀ L n * ∑ j, ∫ z, grad2 F j z ∂muN (n + 1) ≤ E) :
    ħ * ‖∫ z, conj (F.1 (cz z)) * fderiv ℝ F.1 (cz z) (fun j => h j • D j (z j)) ∂muN (n + 1)‖ ≤ 2 * √(2 * L * E) * (H * K) * (ρ + f) := by
  classical
  obtain ⟨δ, hδ⟩ : ∃ δ : (Fin (n + 1) → ℍ) → ℝ, δ = fun z => H * K * (ρ + A.indicator (fun _ => 1) z) := ⟨_, rfl⟩
  have hi0 : ∀ z, 0 ≤ A.indicator (fun _ => (1 : ℝ)) z := fun z => indicator_nonneg (fun _ _ => zero_le_one) z
  have hi1 : ∀ z, A.indicator (fun _ => (1 : ℝ)) z ≤ 1 := fun z => indicator_le' (fun _ _ => le_rfl) (fun _ _ => zero_le_one) z
  have hf0 : 0 ≤ f := (norm_nonneg _).trans hf
  have hδm : Measurable δ := hδ ▸ measurable_const.mul (measurable_const.add (measurable_const.indicator hA))
  have key := field_small F (fun j z => h j • D j (z j)) δ (fun j => ((hD j).comp (UpperHalfPlane.continuous_coe.comp (continuous_apply j))).measurable.const_smul (h j)) hδm (b := H * K * (ρ + 1)) (fun z => by
      rw [hδ, abs_of_nonneg (mul_nonneg (by positivity) (add_nonneg hρ (hi0 z)))]
      exact mul_le_mul_of_nonneg_left (by linarith [hi1 z]) (by positivity)) fun j z => by
    rw [norm_smul, Real.norm_eq_abs, hδ]
    have hy := (z j).im_pos
    by_cases hz : z ∈ A
    · simp only [indicator_of_mem hz]
      calc _ ≤ H * ((z j).im * K) := mul_le_mul (hh j) (h1 j (z j)) (norm_nonneg _) hH
        _ ≤ (z j).im * (H * K * (ρ + 1)) := by have : 0 ≤ (z j).im * (H * K * ρ) := by positivity
                                               linarith
    · simp only [indicator_of_notMem hz, add_zero]
      calc _ ≤ H * ((z j).im * (K * ρ)) := mul_le_mul (hh j) (h2 z hz j) (norm_nonneg _) hH
        _ = _ := by ring
  -- the mean of the square
  have hsq : √(∫ z, δ z ^ 2 * ‖F.1 (cz z)‖ ^ 2 ∂muN (n + 1)) ≤ √2 * (H * K) * (ρ + f) := by
    have iF := int_F F
    have ig : Integrable (fun z => 2 * (H * K) ^ 2 * (ρ ^ 2 * ‖F.1 (cz z)‖ ^ 2 + A.indicator (fun z => ‖F.1 (cz z)‖ ^ 2) z)) (muN (n + 1)) := ((iF.const_mul _).add (iF.indicator hA)).const_mul _
    have e1 : ∫ z, δ z ^ 2 * ‖F.1 (cz z)‖ ^ 2 ∂muN (n + 1) ≤ 2 * (H * K) ^ 2 * (ρ ^ 2 + f ^ 2) := by
      refine (integral_mono_of_nonneg (ae_of_all _ fun z => by positivity) ig (ae_of_all _ fun z => ?_)).trans ?_
      · have hF0 : 0 ≤ ‖F.1 (cz z)‖ ^ 2 := by positivity
        simp only [hδ]
        by_cases hz : z ∈ A
        · simp only [indicator_of_mem hz]
          have : (ρ + 1) ^ 2 ≤ 2 * (ρ ^ 2 + 1) := by nlinarith [sq_nonneg (ρ - 1)]
          calc _ = (H * K) ^ 2 * (ρ + 1) ^ 2 * ‖F.1 (cz z)‖ ^ 2 := by ring
            _ ≤ (H * K) ^ 2 * (2 * (ρ ^ 2 + 1)) * ‖F.1 (cz z)‖ ^ 2 := by gcongr
            _ = _ := by ring
        · simp only [indicator_of_notMem hz, add_zero]
          have : 0 ≤ (H * K) ^ 2 * ρ ^ 2 * ‖F.1 (cz z)‖ ^ 2 := by positivity
          calc _ = (H * K) ^ 2 * ρ ^ 2 * ‖F.1 (cz z)‖ ^ 2 := by ring
            _ ≤ _ := by linarith
      · rw [integral_const_mul, integral_add (iF.const_mul _) (iF.indicator hA), integral_const_mul, integral_indicator hA, ← norm_F_sq, ← norm_ind_sq hA]
        have a1 : ‖cv none F‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) hF
        have a2 : ‖indV hA (cv none F)‖ ^ 2 ≤ f ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hf 2
        have a3 : ρ ^ 2 * ‖cv none F‖ ^ 2 ≤ ρ ^ 2 := mul_le_of_le_one_right (sq_nonneg _) a1
        exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    refine (Real.sqrt_le_sqrt e1).trans ?_
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    calc _ ≤ 2 * (H * K) ^ 2 * (ρ + f) ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith [mul_nonneg hρ hf0]) (by positivity)
      _ = _ := by rw [show (√2 * (H * K) * (ρ + f)) ^ 2 = √2 ^ 2 * ((H * K) ^ 2 * (ρ + f) ^ 2) by ring, Real.sq_sqrt (by norm_num)]; ring
  obtain ⟨sg, hsg⟩ : ∃ s : ℝ, s = ∑ j, ∫ z, grad2 F j z ∂muN (n + 1) := ⟨_, rfl⟩
  rw [← hsg] at key hkin
  have hs0 : 0 ≤ sg := hsg ▸ sum_grad2_nonneg _
  have hk2 : ħ * (√(2 * ((n + 1 : ℕ) : ℝ)) * √sg) ≤ √2 * √(2 * L * E) := by
    rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by norm_num)]
    conv_lhs => rw [← Real.sqrt_sq hħ.le]
    rw [← Real.sqrt_mul (by positivity)]
    refine Real.sqrt_le_sqrt ?_
    have a1 : ħ ^ 2 * (((n : ℝ) + 1) / (2 * L)) * sg = ħ ^ 2 * ((n : ℝ) + 1) * sg / (2 * L) := by ring
    rw [dens₀, a1, div_le_iff₀ (by positivity)] at hkin
    push_cast
    linarith
  calc _ ≤ ħ * (√(2 * ((n + 1 : ℕ) : ℝ)) * √(∫ z, δ z ^ 2 * ‖F.1 (cz z)‖ ^ 2 ∂muN (n + 1)) * √sg) := mul_le_mul_of_nonneg_left key hħ.le
    _ = ħ * (√(2 * ((n + 1 : ℕ) : ℝ)) * √sg) * √(∫ z, δ z ^ 2 * ‖F.1 (cz z)‖ ^ 2 ∂muN (n + 1)) := by ring
    _ ≤ √2 * √(2 * L * E) * (√2 * (H * K) * (ρ + f)) := mul_le_mul hk2 hsq (Real.sqrt_nonneg _) (by positivity)
    _ = (√2 * √2) * √(2 * L * E) * (H * K) * (ρ + f) := by ring
    _ = _ := by rw [Real.mul_self_sqrt (by norm_num)]

set_option maxHeartbeats 2000000 in
/-- **The velocity law**: along a slow curve near the path the function `velG` is small, and its derivative is the current minus `∫ h ⟨k(w), w_t⟩`, up to the error `errQ`. -/
theorem velocity_law {L σ τ E ρ₁ : ℝ} (hL : 0 < L) (hE : 0 ≤ E) {w : ℝ × ℝ → ℂ} (hw : Path L σ τ w) {χ : ℂ → ℝ} {U : Set ℂ} (hχ : CutF χ U) (hρ₁ : 0 < ρ₁)
    (hU : ∀ t ∈ Icc σ τ, ∀ θ, ∀ z : ℂ, ‖z - w (t, θ)‖ ≤ ρ₁ → z ∈ U) (α β : ℝ) (h : Test L) :
    ∃ C ρ₀ : ℝ, 0 ≤ C ∧ 0 < ρ₀ ∧ ∀ {κ : Type*} {T : WaveSystem κ} {ħ k μ ρ t e : ℝ} {n : ℕ} {V : ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1)} {y : HN (n + 1)} {F F' : ℝ → Core (n + 1)}, t ∈ Icc σ τ → 0 < ħ →
      ħ * ((n : ℝ) + 1) ^ 2 ≤ 1 → 0 < k → k ≤ 1 → 1 ≤ μ → 0 < ρ → ρ ≤ ρ₀ → Slow T L ħ n σ τ V y k μ (slowS L ħ n σ τ) ħ E F F' → ‖y‖ = 1 →
        ‖indV (measurableSet_far (ρ / 2) (smp' L n w t)) (V t σ y)‖ ≤ e → e ≤ 1 →
          |velG L n χ α β h w F t| ≤ C * errQ ħ n k μ ρ e ∧ ∃ G' : ℝ, HasDerivWithinAt (velG L n χ α β h w F) G' (Icc σ τ) t ∧
            |G' - ħ * (⟪cv none (F t), XF hχ α β (wts L n h) (F t)⟫_ℂ).im + ∫ θ in (0 : ℝ)..L, h.1 θ * cur α β (w (t, θ)) (dt w (t, θ))| ≤ C * errQ ħ n k μ ρ e := by
  obtain ⟨H, hH0, hH⟩ := test_bound hL h
  obtain ⟨K, hK, hKb⟩ := vel_bounds hw hχ hU α β
  obtain ⟨Kr, hKr, hKrb⟩ := riemann_path hL hw α β h
  obtain ⟨R, hR⟩ : ∃ R : ℝ, R = 2 * √(2 * L * (E + 1)) * (H * K) := ⟨_, rfl⟩
  have hR0 : 0 ≤ R := by rw [hR]; positivity
  refine ⟨2 * (L * (H * K)) + Kr + 2 * (L * (H * K)) + 2 * R + 2 * (L * (H * K)), min 1 ρ₁, by positivity, by positivity, fun {κ T ħ k μ ρ t e n V y F F'} ht hħ hx hk hk1 hμ hρ hρρ hS hy he he1 => ?_⟩
  have hρ1 : ρ ≤ 1 := hρρ.trans (min_le_left _ _)
  have hρ₁' : ρ ≤ ρ₁ := hρρ.trans (min_le_right _ _)
  have he0 : 0 ≤ e := (norm_nonneg _).trans he
  have hm1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hm0 : (0 : ℝ) < (n : ℝ) + 1 := by linarith
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = errQ ħ n k μ ρ e := ⟨_, rfl⟩
  obtain ⟨q0, q1, q2, q3, q4, -, -, -⟩ := errQ_bounds (L := L) (σ := σ) (τ := τ) hL hħ hx hk hk1 hμ hρ hρ1 he0 he1
  rw [← hQ] at q0 q1 q2 q3 q4 ⊢
  have hsnap := Slow.snap hL hħ hS ht (smp' L n w t) ρ he
  obtain ⟨f, hf⟩ : ∃ f : ℝ, f = e + (√(k / μ) + ħ) := ⟨_, rfl⟩
  have hf0 : 0 ≤ f := by rw [hf]; positivity
  rw [← hf] at hsnap q3
  have hħ1 : ħ ≤ 1 := by
    have : ħ ≤ ħ * ((n : ℝ) + 1) ^ 2 := le_mul_of_one_le_right hħ.le (one_le_pow₀ hm1)
    linarith
  obtain ⟨A, hA⟩ : ∃ A : Set (Fin (n + 1) → ℍ), A = far ρ (smp' L n w t) := ⟨_, rfl⟩
  have hAm : MeasurableSet A := hA ▸ measurableSet_far ρ _
  have hAf : ‖indV hAm (cv none (F t))‖ ^ 2 ≤ f := by subst hA; exact hsnap.far_le hρ
  have hAf' : ‖indV hAm (cv none (F t))‖ ≤ f := by
    refine le_trans (le_of_sq_le_sq ?_ (norm_nonneg _)) hsnap.part
    rw [norm_ind_sq, norm_ind_sq]
    exact setIntegral_mono_set (int_F (F t)).integrableOn (ae_of_all _ fun z => by positivity) (LE.le.eventuallyLE (hA ▸ far_mono (by linarith) _))
  have hnear : ∀ z ∉ A, ∀ j : Fin (n + 1), ‖(z j : ℂ) - w (t, j * (L / ((n : ℝ) + 1)))‖ ≤ ρ := fun z hz j => by
    by_contra hc
    exact hz (hA ▸ ⟨j, (not_le.1 hc).le⟩)
  have hsite : ∀ j : Fin (n + 1), (j : ℝ) * (L / ((n : ℝ) + 1)) ∈ Icc (0 : ℝ) L := fun j => site_mem hL j
  have hHw : ∀ j, |wts L n h j| ≤ H := fun j => hH _
  have hunit : ‖cv none (F t)‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) hsnap.unit
  have hLHK : 0 ≤ L * (H * K) := by positivity
  obtain ⟨W, hW⟩ : ∃ W : Fin (n + 1) → ℂ, W = fun j : Fin (n + 1) => w (t, (j : ℝ) * (L / ((n : ℝ) + 1))) := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v : Fin (n + 1) → ℂ, v = fun j : Fin (n + 1) => dt w (t, (j : ℝ) * (L / ((n : ℝ) + 1))) := ⟨_, rfl⟩
  have wb : ∀ j, |cur α β (W j) (v j)| ≤ K ∧ (∀ z, |uF χ α β (W j) z| ≤ K) ∧ (∀ z ρ, ‖z - W j‖ ≤ ρ → |uF χ α β (W j) z| ≤ K * ρ) ∧ (∀ z, |uF' χ α β (W j) (v j) z + cur α β (W j) (v j)| ≤ K) ∧
      (∀ z ρ, ‖z - W j‖ ≤ ρ → ρ ≤ ρ₁ → |uF' χ α β (W j) (v j) z + cur α β (W j) (v j)| ≤ K * ρ) ∧ (∀ z : ℍ, ‖Dv χ α β (W j) z‖ ≤ z.im * K) ∧ ∀ (z : ℍ) (ρ : ℝ), ‖(z : ℂ) - W j‖ ≤ ρ → ρ ≤ ρ₁ → ‖Dv χ α β (W j) z‖ ≤ z.im * (K * ρ) := fun j => by
    rw [hW, hv]; exact hKb t ht _ (hsite j)
  have hnW : ∀ z ∉ A, ∀ j : Fin (n + 1), ‖(z j : ℂ) - W j‖ ≤ ρ := fun z hz j => by rw [hW]; exact hnear z hz j
  constructor
  · -- the function is small
    have a1 := mean_close hL (F := F t) (Φ := fun j z => wts L n h j * uF χ α β (W j) z) (c := fun _ => 0) (K := H * K) (ρ := ρ) (f := f) (fun j => continuous_const.mul (contDiff_uF hχ α β _).continuous) (fun j => (compact_uF hχ α β _).mul_left) (by positivity) hρ.le hAm
      (fun z hz j => by
        rw [sub_zero, abs_mul, mul_assoc]
        exact mul_le_mul (hHw j) ((wb j).2.2.1 _ ρ (hnW z hz j)) (abs_nonneg _) hH0)
      (fun z j => by rw [sub_zero, abs_mul]; exact mul_le_mul (hHw j) ((wb j).2.1 _) (abs_nonneg _) hH0) hsnap.unit hAf
    have e1 : velG L n χ α β h w F t = ∑ j, L / ((n : ℝ) + 1) * ∫ z, wts L n h j * uF χ α β (W j) (z j) * ‖(F t).1 (cz z)‖ ^ 2 ∂muN (n + 1) := by
      rw [velG, hW]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [mul_assoc, ← integral_const_mul]
      congr 1
      exact integral_congr_ae (ae_of_all _ fun z => by simp only; ring)
    simp only [mul_zero, Finset.sum_const_zero, zero_mul, sub_zero] at a1
    rw [e1]
    have h1m : 0 ≤ 1 / ((n : ℝ) + 1) := by positivity
    calc _ ≤ L * (H * K) * (ρ + f) := a1
      _ ≤ L * (H * K) * (2 * Q) := mul_le_mul_of_nonneg_left (by linarith) hLHK
      _ ≤ _ := by
        have : 0 ≤ (Kr + 2 * (L * (H * K)) + 2 * R + 2 * (L * (H * K))) * Q := by positivity
        linarith
  · -- the derivative
    obtain ⟨g, hg⟩ : ∃ g : HN (n + 1), g = Gv hχ α β (fun j => L / ((n : ℝ) + 1) * wts L n h j) W (F t) := ⟨_, rfl⟩
    have hder := hS.vel_deriv hw hχ α β (fun j => L / ((n : ℝ) + 1) * wts L n h j) (fun j => j * (L / ((n : ℝ) + 1))) ht
    rw [← hW, ← hg] at hder
    refine ⟨_, hder, ?_⟩
    obtain ⟨T1, hT1⟩ : ∃ T1 : ℝ, T1 = ∑ j : Fin (n + 1), L / ((n : ℝ) + 1) * wts L n h j * ∫ z, uF' χ α β (w (t, j * (L / ((n : ℝ) + 1)))) (dt w (t, j * (L / ((n : ℝ) + 1)))) (z j) * ‖(F t).1 (cz z)‖ ^ 2 ∂muN (n + 1) := ⟨_, rfl⟩
    obtain ⟨J, hJ⟩ : ∃ J : ℝ, J = ∫ θ in (0 : ℝ)..L, h.1 θ * cur α β (w (t, θ)) (dt w (t, θ)) := ⟨_, rfl⟩
    rw [← hT1, ← hJ]
    -- the motion of the path
    have p1 : |T1 + J| ≤ (2 * (L * (H * K)) + Kr + 2 * (L * (H * K))) * Q := by
      have a1 := mean_close hL (F := F t) (Φ := fun j z => wts L n h j * uF' χ α β (W j) (v j) z) (c := fun j => -(wts L n h j * cur α β (W j) (v j))) (K := H * K) (ρ := ρ) (f := f) (fun j => continuous_const.mul (continuous_uF' hχ α β _ _)) (fun j => (compact_uF' hχ α β _ _).mul_left)
        (by positivity) hρ.le hAm
        (fun z hz j => by
          rw [sub_neg_eq_add, ← mul_add, abs_mul, mul_assoc]
          exact mul_le_mul (hHw j) ((wb j).2.2.2.2.1 _ ρ (hnW z hz j) hρ₁') (abs_nonneg _) hH0)
        (fun z j => by rw [sub_neg_eq_add, ← mul_add, abs_mul]; exact mul_le_mul (hHw j) ((wb j).2.2.2.1 _) (abs_nonneg _) hH0) hsnap.unit hAf
      obtain ⟨Rn, hRn⟩ : ∃ Rn : ℝ, Rn = ∑ j : Fin (n + 1), L / ((n : ℝ) + 1) * (wts L n h j * cur α β (W j) (v j)) := ⟨_, rfl⟩
      have e1 : ∑ j : Fin (n + 1), L / ((n : ℝ) + 1) * -(wts L n h j * cur α β (W j) (v j)) = -Rn := by rw [hRn, ← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun j _ => by ring
      have e2 : ∑ j : Fin (n + 1), L / ((n : ℝ) + 1) * ∫ z, wts L n h j * uF' χ α β (W j) (v j) (z j) * ‖(F t).1 (cz z)‖ ^ 2 ∂muN (n + 1) = T1 := by
        rw [hT1, hW, hv]
        refine Finset.sum_congr rfl fun j _ => ?_
        have b1 : ∫ z, wts L n h j * uF' χ α β (w (t, (j : ℝ) * (L / ((n : ℝ) + 1)))) (dt w (t, (j : ℝ) * (L / ((n : ℝ) + 1)))) (z j) * ‖(F t).1 (cz z)‖ ^ 2 ∂muN (n + 1) =
            wts L n h j * ∫ z, uF' χ α β (w (t, (j : ℝ) * (L / ((n : ℝ) + 1)))) (dt w (t, (j : ℝ) * (L / ((n : ℝ) + 1)))) (z j) * ‖(F t).1 (cz z)‖ ^ 2 ∂muN (n + 1) := by
          rw [← integral_const_mul]
          exact integral_congr_ae (ae_of_all _ fun z => mul_assoc _ _ _)
        rw [b1, ← mul_assoc]
      rw [e1, e2] at a1
      have a2 : |Rn - J| ≤ Kr / ((n : ℝ) + 1) := by rw [hRn, hJ, hW, hv]; exact hKrb t ht n
      have a3 : |Rn| ≤ L * (H * K) := by
        rw [hRn]
        calc _ ≤ ∑ _j : Fin (n + 1), L / ((n : ℝ) + 1) * (H * K) := by
              refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
              rw [abs_mul, abs_of_pos (show 0 < L / ((n : ℝ) + 1) by positivity), abs_mul]
              exact mul_le_mul_of_nonneg_left (mul_le_mul (hHw j) (wb j).1 (abs_nonneg _) hH0) (by positivity)
          _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; field_simp
      have a4 : 1 - ‖cv none (F t)‖ ^ 2 ≤ 2 * Q := by
        have b1 := hS.near t ht
        have b2 : ‖V t σ y‖ = 1 := by rw [LinearIsometryEquiv.norm_map, hy]
        have b3 := norm_sub_norm_le (V t σ y) (cv none (F t))
        rw [norm_sub_rev, b2] at b3
        have b4 := hsnap.unit
        nlinarith [norm_nonneg (cv none (F t))]
      have e3 : T1 + J = (T1 - -Rn * ‖cv none (F t)‖ ^ 2) - (Rn - J) + Rn * (1 - ‖cv none (F t)‖ ^ 2) := by ring
      have a5 : |Rn * (1 - ‖cv none (F t)‖ ^ 2)| ≤ L * (H * K) * (2 * Q) := by
        rw [abs_mul, abs_of_nonneg (show 0 ≤ 1 - ‖cv none (F t)‖ ^ 2 by linarith)]
        exact mul_le_mul a3 a4 (by linarith) hLHK
      have h1m : 0 ≤ 1 / ((n : ℝ) + 1) := by positivity
      have a6 : Kr / ((n : ℝ) + 1) ≤ Kr * Q := by rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left (by linarith) hKr
      have a7 : L * (H * K) * (ρ + f) ≤ L * (H * K) * (2 * Q) := mul_le_mul_of_nonneg_left (by linarith) hLHK
      rw [e3]
      have b1 := abs_add_le ((T1 - -Rn * ‖cv none (F t)‖ ^ 2) - (Rn - J)) (Rn * (1 - ‖cv none (F t)‖ ^ 2))
      have b2 := abs_sub (T1 - -Rn * ‖cv none (F t)‖ ^ 2) (Rn - J)
      linarith
    -- the equation
    obtain ⟨ev, hev⟩ : ∃ ev : HN (n + 1), ev = cv none (F' t) + (Complex.I * (rate L (gRen (fun _ _ => 1) ħ) (cCl ħ) n t : ℂ)) • (hamF (eps (gRen (fun _ _ => 1) ħ) n t) (F t) - (lamN T (n + 1) 0 (eps (gRen (fun _ _ => 1) ħ) n t) : ℂ) • cv none (F t)) := ⟨_, rfl⟩
    have hevn : ‖ev‖ ≤ ħ := hev ▸ hS.eqn t ht
    have halg := vel_algebra hev (v := g) (by rw [hg]; exact im_F_Gv hχ α β _ W (F t))
    have hr : rate L (gRen (fun _ _ => 1) ħ) (cCl ħ) n t = ħ * (((n : ℝ) + 1) / (2 * L)) := by rw [gRen_rate n (by simpa using hħ) hL]; ring
    have him := im_ham_Gv hχ α β (L / ((n : ℝ) + 1)) (eps (gRen (fun _ _ => 1) ħ) n t) (wts L n h) W (F t)
    rw [← hg] at him
    have hvfb : ∃ K₁ : ℝ, 0 ≤ K₁ ∧ ∀ j (z : ℍ), ‖wts L n h j • vf χ α β z‖ ≤ z.im * K₁ := by
      obtain ⟨C, hC⟩ := (show HasCompactSupport (vf χ α β) from hχ.compact.smul_right).exists_bound_of_continuous (continuous_vf hχ α β)
      have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
      refine ⟨2 * (H * C), by positivity, fun j z => ?_⟩
      have hy := z.im_pos
      by_cases hz : (z : ℂ) ∈ tsupport χ
      · have : 3 / 4 ≤ z.im := im_tileC (hχ.inside hz)
        rw [norm_smul, Real.norm_eq_abs]
        calc _ ≤ H * C := mul_le_mul (hHw j) (hC _) (norm_nonneg _) hH0
          _ ≤ _ := by have : 0 ≤ H * C := by positivity
                      nlinarith
      · rw [vf, image_eq_zero_of_notMem_tsupport hz, zero_smul, smul_zero, norm_zero]; positivity
    obtain ⟨K₁, hK₁, hK₁b⟩ := hvfb
    have iDv : Integrable (fun z => conj ((F t).1 (cz z)) * fderiv ℝ (F t).1 (cz z) (fun j => wts L n h j • Dv χ α β (W j) (z j))) (muN (n + 1)) :=
      int_field (F t) (D := fun j z => wts L n h j • Dv χ α β (W j) z) (fun j => (continuous_Dv hχ α β (W j)).const_smul (wts L n h j)) (K := H * K) (by positivity) fun j z => by
        rw [norm_smul, Real.norm_eq_abs]
        calc _ ≤ H * (z.im * K) := mul_le_mul (hHw j) ((wb j).2.2.2.2.2.1 z) (norm_nonneg _) hH0
          _ = _ := by ring
    have ivf : Integrable (fun z => conj ((F t).1 (cz z)) * fderiv ℝ (F t).1 (cz z) (fun j => wts L n h j • vf χ α β (z j))) (muN (n + 1)) :=
      int_field (F t) (D := fun j z => wts L n h j • vf χ α β z) (fun j => (continuous_vf hχ α β).const_smul (wts L n h j)) hK₁ hK₁b
    have hXF := im_XF hχ α β (wts L n h) (F t) ivf
    obtain ⟨ID, hID⟩ : ∃ I : ℂ, I = ∫ z, conj ((F t).1 (cz z)) * fderiv ℝ (F t).1 (cz z) (fun j => wts L n h j • Dv χ α β (W j) (z j)) ∂muN (n + 1) := ⟨_, rfl⟩
    have hsplit : (∫ z, conj ((F t).1 (cz z)) * fderiv ℝ (F t).1 (cz z) (fun j => wts L n h j • ((((z j).im ^ 2 : ℝ) : ℂ) * gradC₁ (uF χ α β (W j)) (z j))) ∂muN (n + 1)) = ID + ∫ z, conj ((F t).1 (cz z)) * fderiv ℝ (F t).1 (cz z) (fun j => wts L n h j • vf χ α β (z j)) ∂muN (n + 1) := by
      rw [hID, ← integral_add iDv ivf]
      refine integral_congr_ae (ae_of_all _ fun z => ?_)
      simp only
      rw [← mul_add, ← map_add]
      congr 2
      funext j
      rw [Pi.add_apply, ← smul_add, Dv, coe_im, sub_add_cancel]
    rw [hsplit, Complex.add_im, ← hXF] at him
    -- the field term
    have p2 : ħ * |ID.im| ≤ 2 * R * Q := by
      have a1 := field_term (E := E + 1) hL hħ (by positivity) hρ.le hH0 hK (F t) (fun j => continuous_Dv hχ α β (W j)) hAm (fun j z => (wb j).2.2.2.2.2.1 z) (fun z hz j => (wb j).2.2.2.2.2.2 (z j) ρ (hnW z hz j) hρ₁') hHw hsnap.unit hAf'
        (hsnap.kin.trans (by linarith))
      rw [← hID, ← hR] at a1
      have h1m : 0 ≤ 1 / ((n : ℝ) + 1) := by positivity
      calc _ ≤ ħ * ‖ID‖ := mul_le_mul_of_nonneg_left (Complex.abs_im_le_norm _) hħ.le
        _ ≤ R * (ρ + f) := a1
        _ ≤ R * (2 * Q) := mul_le_mul_of_nonneg_left (by linarith) hR0
        _ = _ := by ring
    -- the rest of the equation
    have p3 : |2 * (⟪ev, g⟫_ℂ).re| ≤ 2 * (L * (H * K)) * Q := by
      have a1 : ‖g‖ ≤ L * (H * K) * ‖cv none (F t)‖ := by
        rw [hg]
        refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
        filter_upwards [Gv_ae hχ α β (fun j => L / ((n : ℝ) + 1) * wts L n h j) W (F t), cv_ae none (F t)] with z b1 b2
        rw [b1, b2, norm_mul, Complex.norm_real, Real.norm_eq_abs]
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        calc _ ≤ ∑ _j : Fin (n + 1), L / ((n : ℝ) + 1) * (H * K) := by
              refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
              rw [abs_mul, abs_mul, abs_of_pos (show 0 < L / ((n : ℝ) + 1) by positivity), mul_assoc]
              exact mul_le_mul_of_nonneg_left (mul_le_mul (hHw j) ((wb j).2.1 _) (abs_nonneg _) hH0) (by positivity)
          _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; field_simp
      have a2 : ‖g‖ ≤ L * (H * K) := a1.trans (mul_le_of_le_one_right hLHK hsnap.unit)
      rw [abs_mul, abs_of_pos (two_pos)]
      calc _ ≤ 2 * (ħ * (L * (H * K))) := mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans (mul_le_mul hevn a2 (norm_nonneg _) hħ.le))) two_pos.le
        _ = 2 * (L * (H * K)) * ħ := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left q1 (by positivity)
    have e1 : T1 + 2 * (⟪cv none (F' t), g⟫_ℂ).re - ħ * (⟪cv none (F t), XF hχ α β (wts L n h) (F t)⟫_ℂ).im + J = (T1 + J) + ħ * ID.im + 2 * (⟪ev, g⟫_ℂ).re := by
      rw [halg, him, hr]
      field_simp
      ring
    rw [e1]
    have b1 := abs_add_le ((T1 + J) + ħ * ID.im) (2 * (⟪ev, g⟫_ℂ).re)
    have b2 := abs_add_le (T1 + J) (ħ * ID.im)
    rw [abs_mul ħ, abs_of_pos hħ] at b2
    linarith

end RH.GravityLaw.EinsteinLimit

#print axioms RH.GravityLaw.EinsteinLimit.field_term
#print axioms RH.GravityLaw.EinsteinLimit.velocity_law
