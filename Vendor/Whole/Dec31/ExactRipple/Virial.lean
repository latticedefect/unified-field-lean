import Vendor.Whole.Dec31.ExactRipple.Radial

/-!
# The virial law of the lattice, along a slow curve

For `Light.lean`. `F` is a slow curve of the tree (`Slow`): finite sums of waves that solve the Schrödinger equation of the lattice up to a small error, near an evolution.

* `Slow.Rd_deriv`: the derivative of the current of the field `χ(z)(z − w(t, θ_j))`, whose centres move with the path.
* **`virial_law`**: that current is small, and the part of its derivative from the motion of the state is `2 K − 2 P + e^(−2t) ∮ ⟨w_θ, w_θ⟩`, `K` the energy of the motion, `P` that of the bonds.
* **`Slow.energy_law`**: the energy of a slow curve falls at twice the bonds.
* `energy_split`, `bond_low`, `bonds_op_le`: a state near a slow curve has at least its energy, and at least its bonds.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.EinsteinLimit

open Set Filter MeasureTheory UpperHalfPlane RH.BilliardBound RH.GravityLaw.ManyPoints RH.GravityLaw.Root RH.GravityLaw.RootIILimit

open scoped Topology ContDiff InnerProductSpace ComplexConjugate BoundedContinuousFunction

open Current

/-! ## 1. The derivative of the current -/

section deriv

variable {n : ℕ} {κ : Type*} {T : WaveSystem κ} {L ħ σ τ : ℝ} {V : ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1)} {y : HN (n + 1)} {k μ s η E : ℝ} {F F' : ℝ → Core (n + 1)} {χ : ℂ → ℝ} {U : Set ℂ}

theorem im_XF_sum {N : ℕ} (hχ : CutF χ U) (α β ħ : ℝ) (h : Fin N → ℝ) (F : Core N) (u : HN N) : ħ * (⟪u, XF hχ α β h F⟫_ℂ).im = ∑ j, h j * (ħ * (⟪u, XF hχ α β (Pi.single j 1) F⟫_ℂ).im) := by
  rw [XF_sum, inner_sum, Complex.im_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [inner_smul_right, Complex.im_ofReal_mul]; ring

/-- The derivative of a current with weights that move. -/
theorem Slow.cur_weights (hS : Slow T L ħ n σ τ V y k μ s η E F F') (hχ : CutF χ U) (α β : ℝ) {h : ℝ → Fin (n + 1) → ℝ} {h' : Fin (n + 1) → ℝ} {t : ℝ} (ht : t ∈ Icc σ τ) (hh : ∀ j, HasDerivWithinAt (fun s => h s j) (h' j) (Icc σ τ) t) :
    HasDerivWithinAt (fun s => ħ * (⟪cv none (F s), XF hχ α β (h s) (F s)⟫_ℂ).im) (ħ * (⟪cv none (F t), XF hχ α β h' (F t)⟫_ℂ).im + 2 * ħ * (⟪cv none (F' t), XF hχ α β (h t) (F t)⟫_ℂ).im) (Icc σ τ) t := by
  have h1 := HasDerivWithinAt.fun_sum (u := Finset.univ) fun j _ => (hh j).fun_mul (hS.current_deriv hχ α β (Pi.single j 1) ht)
  refine (h1.congr_deriv ?_).congr (fun s _ => im_XF_sum hχ α β ħ (h s) (F s) (cv none (F s))) (im_XF_sum hχ α β ħ (h t) (F t) (cv none (F t)))
  rw [Finset.sum_add_distrib, im_XF_sum hχ α β ħ h', im_XF_sum hχ α β (2 * ħ) (h t)]

/-- **The derivative of the current of the field that points away from moving points.** -/
theorem Slow.Rd_deriv (hS : Slow T L ħ n σ τ V y k μ s η E F F') (hχ : CutF χ U) {q : ℝ → Fin (n + 1) → ℂ} {v : Fin (n + 1) → ℂ} {t : ℝ} (ht : t ∈ Icc σ τ) (hq : ∀ j, HasDerivWithinAt (fun s => q s j) (v j) (Icc σ τ) t) :
    HasDerivWithinAt (fun s => ħ * (⟪cv none (F s), Rd hχ (q s) (F s)⟫_ℂ).im) (2 * ħ * (⟪cv none (F' t), Rd hχ (q t) (F t)⟫_ℂ).im - ħ * (⟪cv none (F t), Cd hχ v (F t)⟫_ℂ).im) (Icc σ τ) t := by
  have hr : ∀ j, HasDerivWithinAt (fun s => (q s j).re) (v j).re (Icc σ τ) t := fun j => Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt t (hq j)
  have hi : ∀ j, HasDerivWithinAt (fun s => (q s j).im) (v j).im (Icc σ τ) t := fun j => Complex.imCLM.hasFDerivAt.comp_hasDerivWithinAt t (hq j)
  have a1 := hS.current_deriv hχ 0 1 (fun _ => 1) ht
  have a2 := hS.cur_weights hχ 1 0 (h := fun s j => (q s j).re) ht hr
  have a3 := hS.cur_weights (cutA hχ) 0 1 (h := fun s j => (q s j).im) ht hi
  have a4 := hS.cur_weights (cutB hχ) 1 0 (h := fun s j => (q s j).im) ht hi
  have e : ∀ (u : HN (n + 1)) (p : Fin (n + 1) → ℂ) (G : Core (n + 1)), (⟪u, Rd hχ p G⟫_ℂ).im = (⟪u, XF hχ 0 1 (fun _ => 1) G⟫_ℂ).im - (⟪u, XF hχ 1 0 (fun j => (p j).re) G⟫_ℂ).im - (4 / 3 * (⟪u, XF (cutA hχ) 0 1 (fun j => (p j).im) G⟫_ℂ).im - (⟪u, XF (cutB hχ) 1 0 (fun j => (p j).im) G⟫_ℂ).im) := fun u p G => by
    rw [Rd_apply, XV_apply, inner_sub_right, inner_sub_right, inner_sub_right, inner_smul_right]
    simp only [Complex.sub_im, Complex.im_ofReal_mul]
  have e' : ∀ (u : HN (n + 1)) (p : Fin (n + 1) → ℂ) (G : Core (n + 1)), (⟪u, Cd hχ p G⟫_ℂ).im = (⟪u, XF hχ 1 0 (fun j => (p j).re) G⟫_ℂ).im + (4 / 3 * (⟪u, XF (cutA hχ) 0 1 (fun j => (p j).im) G⟫_ℂ).im - (⟪u, XF (cutB hχ) 1 0 (fun j => (p j).im) G⟫_ℂ).im) := fun u p G => by
    rw [Cd_apply, XV_apply, inner_add_right, inner_sub_right, inner_smul_right]
    simp only [Complex.add_im, Complex.sub_im, Complex.im_ofReal_mul]
  refine (((a1.fun_sub a2).fun_sub ((a3.const_mul (4 / 3)).fun_sub a4)).congr_deriv ?_).congr (fun s _ => ?_) ?_
  · rw [e, e']; ring
  · rw [e]; ring
  · rw [e]; ring

end deriv

/-! ## 2. The virial law at one time -/

/-- The mean of a function of the positions that is close to twice the bonds less a number. -/
theorem mean_bonds {L : ℝ} (hL : 0 < L) {n : ℕ} (F : Core (n + 1)) {D : (Fin (n + 1) → ℍ) → ℝ} {A : Set (Fin (n + 1) → ℍ)} (hA : MeasurableSet A) {Y c₁ c₂ : ℝ} (hi : Integrable (fun z => D z * ‖F.1 (cz z)‖ ^ 2) (muN (n + 1)))
    (hpt : ∀ z, |dens₀ L n * D z - 2 * (dens₀ L n * coupling z) + Y| ≤ c₁ * (1 + dens₀ L n * coupling z) + A.indicator (fun z => c₂ * (1 + dens₀ L n * coupling z)) z) :
    |dens₀ L n * (∫ z, D z * ‖F.1 (cz z)‖ ^ 2 ∂muN (n + 1)) - 2 * dens₀ L n * (∫ z, coupling z * ‖F.1 (cz z)‖ ^ 2 ∂muN (n + 1)) + Y * ‖cv none F‖ ^ 2| ≤
      c₁ * (‖cv none F‖ ^ 2 + dens₀ L n * ∫ z, coupling z * ‖F.1 (cz z)‖ ^ 2 ∂muN (n + 1)) + c₂ * (‖indV hA (cv none F)‖ ^ 2 + dens₀ L n * ∫ z in A, coupling z * ‖F.1 (cz z)‖ ^ 2 ∂muN (n + 1)) := by
  have iF := int_F F
  have iV := int_VF F
  have i1 := hi.const_mul (dens₀ L n)
  have i2 := iV.const_mul (2 * dens₀ L n)
  have i3 := iF.const_mul Y
  have e8 : dens₀ L n * (∫ z, D z * ‖F.1 (cz z)‖ ^ 2 ∂muN (n + 1)) - 2 * dens₀ L n * (∫ z, coupling z * ‖F.1 (cz z)‖ ^ 2 ∂muN (n + 1)) + Y * ‖cv none F‖ ^ 2 = ∫ z, (dens₀ L n * D z - 2 * (dens₀ L n * coupling z) + Y) * ‖F.1 (cz z)‖ ^ 2 ∂muN (n + 1) := by
    rw [norm_F_sq, ← integral_const_mul, ← integral_const_mul, ← integral_const_mul, ← integral_sub i1 i2]
    refine (integral_add (i1.sub i2) i3).symm.trans (integral_congr_ae (ae_of_all _ fun z => ?_))
    simp only [Pi.sub_apply]; ring
  have iS : Integrable (fun z => ‖F.1 (cz z)‖ ^ 2 + dens₀ L n * (coupling z * ‖F.1 (cz z)‖ ^ 2)) (muN (n + 1)) := iF.add (iV.const_mul _)
  have ig := (iS.const_mul c₁).add ((iS.const_mul c₂).indicator hA)
  rw [e8, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le ig (ae_of_all _ fun z => ?_)).trans (le_of_eq ?_)
  · have hF0 : 0 ≤ ‖F.1 (cz z)‖ ^ 2 := by positivity
    rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg hF0, Pi.add_apply]
    refine (mul_le_mul_of_nonneg_right (hpt z) hF0).trans (le_of_eq ?_)
    by_cases hz : z ∈ A
    · simp only [indicator_of_mem hz]; ring
    · simp only [indicator_of_notMem hz]; ring
  · have e6 := integral_add iF (iV.const_mul (dens₀ L n))
    have e7 := integral_add (μ := (muN (n + 1)).restrict A) iF.integrableOn (iV.const_mul (dens₀ L n)).integrableOn
    refine (integral_add (iS.const_mul c₁) ((iS.const_mul c₂).indicator hA)).trans ?_
    rw [integral_const_mul, integral_indicator hA, integral_const_mul, e6, e7, integral_const_mul, integral_const_mul, ← norm_F_sq, ← norm_ind_sq hA]

theorem one_sub_sq_le {H : Type*} [NormedAddCommGroup H] {a b : H} {Q c : ℝ} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ = 1) (h : ‖a - b‖ ≤ c) (hc : c ≤ Q) : 1 - ‖a‖ ^ 2 ≤ 2 * Q := by
  have b3 := norm_sub_norm_le b a
  rw [norm_sub_rev, hb] at b3
  have := norm_nonneg a
  nlinarith

set_option maxHeartbeats 4000000 in
/-- **The virial law.** -/
theorem virial_law {L σ τ E ρ₁ : ℝ} (hL : 0 < L) (hστ : σ ≤ τ) (hE : 0 ≤ E) {w : ℝ × ℝ → ℂ} (hw : Path L σ τ w) {χ : ℂ → ℝ} {U : Set ℂ} (hχ : CutF χ U) (hρ₁ : 0 < ρ₁)
    (hU : ∀ t ∈ Icc σ τ, ∀ θ, ∀ z : ℂ, ‖z - w (t, θ)‖ ≤ ρ₁ → z ∈ U) :
    ∃ C ρ₀ : ℝ, 0 ≤ C ∧ 0 < ρ₀ ∧ ∀ {κ : Type*} {T : WaveSystem κ} {ħ k μ ρ t e : ℝ} {n : ℕ} {V : ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1)} {y : HN (n + 1)} {F F' : ℝ → Core (n + 1)}, t ∈ Icc σ τ → 1 ≤ n → 0 < ħ →
      ħ * ((n : ℝ) + 1) ^ 2 ≤ 1 → 0 < k → k ≤ 1 → 1 ≤ μ → 0 < ρ → ρ ≤ ρ₀ → Slow T L ħ n σ τ V y k μ (slowS L ħ n σ τ) ħ E F F' → ‖y‖ = 1 →
        ‖indV (measurableSet_far (ρ / 2) (smp' L n w t)) (V t σ y)‖ ≤ e → e ≤ 1 →
          |ħ * (⟪cv none (F t), Rd hχ (smp' L n w t) (F t)⟫_ℂ).im| ≤ C * errQ ħ n k μ ρ e ∧
            |2 * ħ * (⟪cv none (F' t), Rd hχ (smp' L n w t) (F t)⟫_ℂ).im - (2 * kinE L ħ (F t) - 2 * potE L t (F t) + Real.exp (-2 * t) * ∫ θ in (0 : ℝ)..L, pair (w (t, θ)) (dθ w (t, θ)) (dθ w (t, θ)))| ≤ C * errQ ħ n k μ ρ e := by
  have hU' : ∀ t ∈ Icc σ τ, ∀ θ, w (t, θ) ∈ U := fun t ht θ => hU t ht θ _ (by simp [hρ₁.le])
  obtain ⟨R, M, _, hR0, hM0, _, hR⟩ := hw.exists_bounds hL hχ.isOpen hU'
  have hR1 : 1 ≤ R + 1 := by linarith
  obtain ⟨C₆, ρ₂, hC₆, hρ₂, h6⟩ := Rd_near hL hστ hw hχ hU'
  obtain ⟨C₇, hC₇, h7⟩ := Rd_far hL hχ hR1 hM0
  obtain ⟨C₅, hC₅, h5⟩ := Snap.far_energy (A := R + 1) hR1 hL
  obtain ⟨C₄, hC₄, h4⟩ := Rd_kinetic hχ hR1 hρ₁
  obtain ⟨C₃, hC₃, h3⟩ := Rd_norm_le hχ hR1
  obtain ⟨Y₀, _, hY₀, _, hYb⟩ := fsq_near hL hw hw.along_dθ hχ hU'
  obtain ⟨R', hR'⟩ := hχ.compact.isCompact.isBounded.exists_norm_le
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = Real.exp (-σ) * √(8 * (τ - σ)) / L := ⟨_, rfl⟩
  have hc0 : 0 ≤ c := by rw [hc]; positivity
  obtain ⟨Ce, hCe⟩ : ∃ Ce : ℝ, Ce = 2 * (5 + 3 * c) + C₅ := ⟨_, rfl⟩
  have hCe0 : 0 ≤ Ce := by rw [hCe]; positivity
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = √(2 * L * (E + 1)) := ⟨_, rfl⟩
  have hB0 : 0 ≤ B := hB ▸ Real.sqrt_nonneg _
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = Real.exp (-2 * σ) := ⟨_, rfl⟩
  have hX0 : 0 < X := hX ▸ Real.exp_pos _
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = 2 * (|R'| + R + 1) := ⟨_, rfl⟩
  have hK0 : 0 ≤ K := by rw [hK]; positivity
  obtain ⟨C₈, hC₈⟩ : ∃ C₈ : ℝ, C₈ = C₇ + 2 + Y₀ := ⟨_, rfl⟩
  have hC₈0 : 0 ≤ C₈ := by rw [hC₈]; positivity
  refine ⟨4 * B * (1 * K) + C₄ * ((E + 1) + Ce + 1 / (2 * L)) + 2 * C₃ * (B + 1) + (C₆ * (X + (E + 1)) + C₈ * (X + Ce) + 2 * X * Y₀), min (min 1 (1 / 4)) (min ρ₁ ρ₂), by positivity, by positivity,
    fun {κ T ħ k μ ρ t e n V y F F'} ht hn hħ hx hk hk1 hμ hρ hρρ hS hy he he1 => ?_⟩
  have hρ1 : ρ ≤ 1 := hρρ.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hρ4 : ρ ≤ 1 / 4 := hρρ.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hρ₁' : ρ ≤ ρ₁ := hρρ.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hρ₂' : ρ ≤ ρ₂ := hρρ.trans ((min_le_right _ _).trans (min_le_right _ _))
  have he0 : 0 ≤ e := (norm_nonneg _).trans he
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = (n : ℝ) + 1 := ⟨_, rfl⟩
  have hm1 : 1 ≤ m := by rw [hm]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have e0 : ((n + 1 : ℕ) : ℝ) = m := by rw [hm]; push_cast; ring
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = errQ ħ n k μ ρ e := ⟨_, rfl⟩
  obtain ⟨q0, q1, q2, q3, q4, q5, q6, q7⟩ := errQ_bounds (L := L) (σ := σ) (τ := τ) hL hħ hx hk hk1 hμ hρ hρ1 he0 he1
  rw [← hQ] at q0 q1 q2 q3 q4 q5 q6 q7 ⊢
  rw [← hm] at q4 q5 q6 hx
  rw [← hc] at q7
  have hħ1 : ħ ≤ 1 := by
    have : ħ ≤ ħ * m ^ 2 := le_mul_of_one_le_right hħ.le (one_le_pow₀ hm1)
    linarith
  obtain ⟨q, hq⟩ : ∃ q, q = smp' L n w t := ⟨_, rfl⟩
  have hsnap := Slow.snap hL hħ hS ht (smp' L n w t) ρ he
  rw [← hq] at hsnap ⊢
  have hd := dens₀_pos hL n
  have hdm : dens₀ L n = m / (2 * L) := by rw [dens₀, hm]
  obtain ⟨f, hf⟩ : ∃ f : ℝ, f = e + (√(k / μ) + ħ) := ⟨_, rfl⟩
  have hf0 : 0 ≤ f := by rw [hf]; positivity
  rw [← hf] at hsnap q3 q7
  have hqR : ∀ j, ‖q j‖ ≤ R + 1 := fun j => by rw [hq]; exact (hR t ht _).1.trans (by linarith)
  have hqi : ∀ j, 3 / 4 ≤ (q j).im := fun j => by rw [hq]; exact im_tileC (hw.inside t ht _)
  have hqU : ∀ j, ∀ z : ℂ, ‖z - q j‖ ≤ ρ₁ → z ∈ U := fun j => by rw [hq]; exact hU t ht _
  -- the energies far from the path
  have hfar := h5 hsnap hħ hρ hρ1 hf0 fun j => (Complex.abs_im_le_norm _).trans (hqR j)
  obtain ⟨Kf, hKf⟩ : ∃ v : ℝ, v = ħ ^ 2 * dens₀ L n * ∑ j, ∫ z in far ρ q, grad2 (F t) j z ∂muN (n + 1) := ⟨_, rfl⟩
  obtain ⟨Pf, hPf⟩ : ∃ v : ℝ, v = dens₀ L n * Real.exp (-2 * t) * ∫ z in far ρ q, coupling z * ‖(F t).1 (cz z)‖ ^ 2 ∂muN (n + 1) := ⟨_, rfl⟩
  rw [← hKf, ← hPf, ← hm] at hfar
  have hFm := measurableSet_far ρ q
  have hKf0 : 0 ≤ Kf := hKf ▸ mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ => setIntegral_nonneg hFm fun z _ => g2_nonneg _ j z)
  have hPf0 : 0 ≤ Pf := hPf ▸ mul_nonneg (by positivity) (setIntegral_nonneg hFm fun z _ => VF_nonneg _ z)
  have hħm : ħ ^ 2 * m ^ 2 ≤ ħ * m ^ 2 := by
    calc ħ ^ 2 * m ^ 2 = ħ * (ħ * m ^ 2) := by ring
      _ ≤ 1 * (ħ * m ^ 2) := mul_le_mul_of_nonneg_right hħ1 (by positivity)
      _ = _ := one_mul _
  have hEn : Kf + Pf ≤ Ce * Q := by
    have a1 : ħ ^ 2 * m ^ 2 / ρ ^ 2 ≤ Q := (div_le_div_of_nonneg_right hħm (by positivity)).trans q6
    have a2 := mul_le_mul_of_nonneg_left a1 hC₅
    rw [hCe]; linarith
  have hunit : ‖cv none (F t)‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) hsnap.unit
  have hAf : ‖indV hFm (cv none (F t))‖ ^ 2 ≤ f := hsnap.far_le hρ
  have hAf' : ‖indV hFm (cv none (F t))‖ ≤ f := by
    refine le_trans (le_of_sq_le_sq ?_ (norm_nonneg _)) hsnap.part
    rw [norm_ind_sq, norm_ind_sq]
    exact setIntegral_mono_set (int_F (F t)).integrableOn (ae_of_all _ fun z => by positivity) (far_mono (by linarith) _).eventuallyLE
  have hkinE : kinE L ħ (F t) ≤ E + 1 := hsnap.kin.trans (by linarith)
  have hpotE : potE L t (F t) ≤ E + 1 := hsnap.pot.trans (by linarith)
  have hkin0 := kinE_nonneg hL ħ (F t)
  have hpot0 := potE_nonneg hL t (F t)
  have extra1 : 0 ≤ 4 * B * (1 * K) := by positivity
  have extra2 : 0 ≤ C₄ * ((E + 1) + Ce + 1 / (2 * L)) + 2 * C₃ * (B + 1) + (C₆ * (X + (E + 1)) + C₈ * (X + Ce) + 2 * X * Y₀) := by positivity
  constructor
  · -- the current is small
    have hDc : ∀ j : Fin (n + 1), Continuous fun z : ℂ => χ z • (z - q j) := fun j => hχ.smooth.continuous.smul (continuous_id.sub continuous_const)
    have h1 := field_term (E := E + 1) (A := far ρ q) (h := fun _ => 1) (H := 1) (K := K) (f := f) hL hħ (by positivity) hρ.le zero_le_one hK0 (F t) hDc hFm (fun j z => by
        have hy := z.im_pos
        by_cases hz : (z : ℂ) ∈ tsupport χ
        · have hy4 : 3 / 4 ≤ z.im := im_tileC (hχ.inside hz)
          have b1 : ‖(z : ℂ) - q j‖ ≤ |R'| + R + 1 := (norm_sub_le _ _).trans (by linarith [(hR' _ hz).trans (le_abs_self R'), hqR j])
          rw [norm_smul, Real.norm_of_nonneg (hχ.nonneg _)]
          have b2 : χ z * ‖(z : ℂ) - q j‖ ≤ 1 * (|R'| + R + 1) := mul_le_mul (hχ.le_one _) b1 (norm_nonneg _) zero_le_one
          have b3 : 0 ≤ |R'| + R + 1 := by positivity
          rw [hK]; nlinarith
        · rw [image_eq_zero_of_notMem_tsupport hz, zero_smul, norm_zero]; positivity) (fun z hz j => by
        have hzj : ‖(z j : ℂ) - q j‖ ≤ ρ := by
          by_contra hcon
          exact hz ⟨j, (not_le.1 hcon).le⟩
        have c1 := (Complex.abs_im_le_norm _).trans hzj
        rw [Complex.sub_im, coe_im] at c1
        have hy : 1 / 2 ≤ (z j).im := by linarith [(abs_le.1 c1).1, hqi j]
        rw [norm_smul, Real.norm_of_nonneg (hχ.nonneg _)]
        have b2 : χ (z j) * ‖(z j : ℂ) - q j‖ ≤ 1 * ρ := mul_le_mul (hχ.le_one _) hzj (norm_nonneg _) zero_le_one
        have b3 : 2 ≤ K := by rw [hK]; linarith [abs_nonneg R']
        have b4 : 2 * ρ ≤ K * ρ := mul_le_mul_of_nonneg_right b3 hρ.le
        nlinarith) (fun _ => by rw [abs_one]) hsnap.unit hAf' hkinE
    simp only [one_smul] at h1
    rw [Rd_im, abs_mul, abs_of_pos hħ]
    calc _ ≤ ħ * ‖∫ z, conj ((F t).1 (cz z)) * fderiv ℝ (F t).1 (cz z) (fun j => χ (z j) • ((z j : ℂ) - q j)) ∂muN (n + 1)‖ := mul_le_mul_of_nonneg_left (Complex.abs_im_le_norm _) hħ.le
      _ ≤ 2 * √(2 * L * (E + 1)) * (1 * K) * (ρ + f) := h1
      _ ≤ 2 * B * (1 * K) * (2 * Q) := by
        rw [← hB]
        have h1m : 0 ≤ 1 / m := by positivity
        exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = 4 * B * (1 * K) * Q := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) q0
  -- the derivative
  obtain ⟨ev, hev⟩ : ∃ ev : HN (n + 1), ev = cv none (F' t) + (Complex.I * (rate L (gRen (fun _ _ => 1) ħ) (cCl ħ) n t : ℂ)) • (hamF (eps (gRen (fun _ _ => 1) ħ) n t) (F t) - (lamN T (n + 1) 0 (eps (gRen (fun _ _ => 1) ħ) n t) : ℂ) • cv none (F t)) := ⟨_, rfl⟩
  have hevn : ‖ev‖ ≤ ħ := hev ▸ hS.eqn t ht
  obtain ⟨v, hv⟩ : ∃ v : HN (n + 1), v = Rd hχ q (F t) := ⟨_, rfl⟩
  have halg := law_algebra (ħ := ħ) hev (v := v) (by rw [hv]; exact Rd_re_self hχ q (F t))
  have hε : eps (gRen (fun _ _ => 1) ħ) n t = Real.exp (-2 * t) / ħ ^ 2 := by rw [gRen_eps n (by simpa using hħ.le), mul_one]
  have hr : ħ * rate L (gRen (fun _ _ => 1) ħ) (cCl ħ) n t = ħ ^ 2 * dens₀ L n := by rw [gRen_rate n (by simpa using hħ) hL, dens₀]; ring
  have hrε : ħ * rate L (gRen (fun _ _ => 1) ħ) (cCl ħ) n t * eps (gRen (fun _ _ => 1) ħ) n t = dens₀ L n * Real.exp (-2 * t) := by rw [hr, hε]; field_simp
  rw [hrε, hr] at halg
  obtain ⟨Y, hY⟩ : ∃ Y : ℝ, Y = ∫ θ in (0 : ℝ)..L, pair (w (t, θ)) (dθ w (t, θ)) (dθ w (t, θ)) := ⟨_, rfl⟩
  have hYY : |Y| ≤ Y₀ := by rw [hY]; exact (hYb t ht).1
  obtain ⟨W, hW⟩ : ∃ W : ℝ, W = Real.exp (-2 * t) := ⟨_, rfl⟩
  have hW0 : 0 < W := hW ▸ Real.exp_pos _
  have hWX : W ≤ X := by rw [hW, hX]; exact Real.exp_le_exp.2 (by linarith [ht.1])
  -- the motion
  have hkin : |ħ ^ 2 * dens₀ L n * (2 * (⟪∑ i, lv i (F t), v⟫_ℂ).re) - 2 * kinE L ħ (F t)| ≤ C₄ * ((E + 1) + Ce + 1 / (2 * L)) * Q := by
    have a1 := h4 T (n + 1) q ρ hρ hρ4 hρ₁' (fun j => ⟨hqR j, hqi j, hqU j⟩) (F t) (hS.mem_span t)
    rw [← hv, e0] at a1
    have hA : 0 ≤ ħ ^ 2 * dens₀ L n := by positivity
    have a2 := mul_le_mul_of_nonneg_left a1 hA
    rw [← abs_of_nonneg hA, ← abs_mul, abs_of_nonneg hA] at a2
    have e1 : ħ ^ 2 * dens₀ L n * (2 * (⟪∑ i, lv i (F t), v⟫_ℂ).re - 2 * ∑ j, ∫ z, grad2 (F t) j z ∂muN (n + 1)) = ħ ^ 2 * dens₀ L n * (2 * (⟪∑ i, lv i (F t), v⟫_ℂ).re) - 2 * kinE L ħ (F t) := by rw [kinE]; ring
    rw [e1] at a2
    refine a2.trans ?_
    have a3 : ħ ^ 2 * dens₀ L n * (m / ρ * ‖cv none (F t)‖ ^ 2) ≤ 1 / (2 * L) * Q := by
      calc _ ≤ ħ ^ 2 * dens₀ L n * (m / ρ * 1) := by gcongr
        _ = 1 / (2 * L) * (ħ ^ 2 * m ^ 2 / ρ) := by rw [hdm]; field_simp
        _ ≤ 1 / (2 * L) * (ħ * m ^ 2 / ρ ^ 2) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [div_le_div_iff₀ hρ (by positivity)]
          have b1 : ρ ^ 2 ≤ ρ := by nlinarith
          exact mul_le_mul hħm b1 (by positivity) (by positivity)
        _ ≤ _ := mul_le_mul_of_nonneg_left q6 (by positivity)
    have a4 : ρ * kinE L ħ (F t) ≤ (E + 1) * Q := by
      have h1m : 0 ≤ 1 / m := by positivity
      calc _ ≤ Q * (E + 1) := mul_le_mul (by linarith) hkinE hkin0 q0
        _ = _ := mul_comm _ _
    have a5 : Kf ≤ Ce * Q := by linarith
    calc _ = C₄ * (ρ * kinE L ħ (F t) + Kf + ħ ^ 2 * dens₀ L n * (m / ρ * ‖cv none (F t)‖ ^ 2)) := by rw [hKf, kinE]; ring
      _ ≤ C₄ * ((E + 1) * Q + Ce * Q + 1 / (2 * L) * Q) := mul_le_mul_of_nonneg_left (by linarith) hC₄
      _ = _ := by ring
  -- the rest of the equation
  have hrest : |2 * ħ * (⟪ev, v⟫_ℂ).im| ≤ 2 * C₃ * (B + 1) * Q := by
    have a1 := h3 (n + 1) q hqR (F t)
    rw [← hv, e0] at a1
    obtain ⟨sg, hsg⟩ : ∃ s : ℝ, s = ∑ j, ∫ z, grad2 (F t) j z ∂muN (n + 1) := ⟨_, rfl⟩
    rw [← hsg] at a1
    have a2 : ħ * √sg ≤ B := by
      have b1 : ħ ^ 2 * dens₀ L n * sg ≤ E + 1 := by rw [hsg]; exact hkinE
      rw [hdm] at b1
      have hs0 : 0 ≤ sg := hsg ▸ sum_grad2_nonneg _
      rw [hB, ← Real.sqrt_sq hħ.le, ← Real.sqrt_mul (by positivity)]
      refine Real.sqrt_le_sqrt ?_
      have b2 : ħ ^ 2 * sg ≤ ħ ^ 2 * sg * m := le_mul_of_one_le_right (by positivity) hm1
      have b3 : ħ ^ 2 * (m / (2 * L)) * sg = ħ ^ 2 * sg * m / (2 * L) := by ring
      rw [b3, div_le_iff₀ (by positivity)] at b1
      linarith
    have a3 : |(⟪ev, v⟫_ℂ).im| ≤ ħ * (C₃ * m * (√sg + 1)) := (Complex.abs_im_le_norm _).trans ((norm_inner_le_norm _ _).trans (mul_le_mul hevn (a1.trans (by gcongr; exact hsnap.unit)) (norm_nonneg _) hħ.le))
    rw [abs_mul, abs_of_nonneg (show 0 ≤ 2 * ħ by positivity)]
    calc _ ≤ 2 * ħ * (ħ * (C₃ * m * (√sg + 1))) := mul_le_mul_of_nonneg_left a3 (by positivity)
      _ = 2 * C₃ * (ħ * √sg + ħ) * (ħ * m) := by ring
      _ ≤ 2 * C₃ * (B + 1) * (ħ * m ^ 2) := by gcongr; exact le_self_pow₀ hm1 two_ne_zero
      _ ≤ _ := mul_le_mul_of_nonneg_left q5 (by positivity)
  -- the bonds
  obtain ⟨ib, hbonds⟩ := Rd_bonds hχ q (F t)
  rw [← hv] at hbonds
  obtain ⟨D, hD⟩ : ∃ D : (Fin (n + 1) → ℍ) → ℝ, D = fun z => fderiv ℝ cpl (cz z) (fun j => χ (z j) • ((z j : ℂ) - q j)) := ⟨_, rfl⟩
  have iF := int_F (F t)
  have iV := int_VF (F t)
  have hpt : ∀ z, |dens₀ L n * D z - 2 * (dens₀ L n * coupling z) + Y| ≤ C₆ * (ρ + 1 / m) * (1 + dens₀ L n * coupling z) + (far ρ q).indicator (fun z => C₈ * (1 + dens₀ L n * coupling z)) z := fun z => by
    have hV0 : 0 ≤ dens₀ L n * coupling z := mul_nonneg hd.le (ManyPoints.coupling_nonneg _ z)
    have hn6 : 0 ≤ C₆ * (ρ + 1 / m) * (1 + dens₀ L n * coupling z) := by positivity
    by_cases hz : z ∈ far ρ q
    · rw [indicator_of_mem hz]
      have b1 := h7 n q hqR (fun j => by
        have hper : w (t, (finRotate (n + 1) j : ℕ) * (L / ((n : ℝ) + 1))) = w (t, (j : ℕ) * (L / ((n : ℝ) + 1)) + L / ((n : ℝ) + 1)) := per_next (f := fun x => w (t, x)) (fun x => hw.periodic t ht x) j
        have b2 := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun x => w (t, x)) (fun x _ => ((hw.slice ht).1 x).hasDerivWithinAt) (fun x _ => (hR t ht x).2.1) (mem_univ ((j : ℕ) * (L / ((n : ℝ) + 1)))) (mem_univ ((j : ℕ) * (L / ((n : ℝ) + 1)) + L / ((n : ℝ) + 1)))
        rw [hq, smp', smp', hper]
        refine b2.trans (le_of_eq ?_)
        rw [add_sub_cancel_left, Real.norm_of_nonneg (by positivity)]) z
      have b3 : |dens₀ L n * D z| ≤ C₇ * (1 + dens₀ L n * coupling z) := by rw [hD]; exact b1
      have b4 : 0 ≤ Y₀ * (dens₀ L n * coupling z) := by positivity
      have b5 := abs_le.1 b3
      have b6 := abs_le.1 hYY
      rw [hC₈, abs_le]
      constructor <;> linarith [b5.1, b5.2, b6.1, b6.2]
    · rw [indicator_of_notMem hz, add_zero]
      have b1 := h6 t ht n z ρ hn hρ.le hρ₂' fun j => by
        rw [← hq]
        by_contra hcon
        exact hz ⟨j, (not_le.1 hcon).le⟩
      rw [← hY, ← hq, ← hm] at b1
      rw [hD]; exact b1
  have hint := mean_bonds hL (F t) hFm (by rw [hD]; exact ib) hpt
  have hbond : |dens₀ L n * W * (2 * (⟪∑ j, RootIILimit.bv (F t) j, v⟫_ℂ).re) + 2 * potE L t (F t) - W * Y| ≤ (C₆ * (X + (E + 1)) + C₈ * (X + Ce) + 2 * X * Y₀) * Q := by
    obtain ⟨J, hJ⟩ : ∃ J, J = dens₀ L n * (∫ z, D z * ‖(F t).1 (cz z)‖ ^ 2 ∂muN (n + 1)) - 2 * dens₀ L n * (∫ z, coupling z * ‖(F t).1 (cz z)‖ ^ 2 ∂muN (n + 1)) + Y * ‖cv none (F t)‖ ^ 2 := ⟨_, rfl⟩
    have e9 : dens₀ L n * W * (2 * (⟪∑ j, RootIILimit.bv (F t) j, v⟫_ℂ).re) + 2 * potE L t (F t) - W * Y = -(W * J) - W * Y * (1 - ‖cv none (F t)‖ ^ 2) := by
      rw [hJ, hbonds, potE, ← hW, hD]; ring
    have a1 : 1 - ‖cv none (F t)‖ ^ 2 ≤ 2 * Q := one_sub_sq_le hsnap.unit (by rw [LinearIsometryEquiv.norm_map, hy]) (hS.near t ht) q2
    rw [← hJ] at hint
    have a2 := mul_le_mul_of_nonneg_left hint hW0.le
    rw [← abs_of_pos hW0, ← abs_mul, abs_of_pos hW0] at a2
    have a3 : W * (C₆ * (ρ + 1 / m) * (‖cv none (F t)‖ ^ 2 + dens₀ L n * ∫ z, coupling z * ‖(F t).1 (cz z)‖ ^ 2 ∂muN (n + 1)) + C₈ * (‖indV hFm (cv none (F t))‖ ^ 2 + dens₀ L n * ∫ z in far ρ q, coupling z * ‖(F t).1 (cz z)‖ ^ 2 ∂muN (n + 1))) =
        C₆ * (ρ + 1 / m) * (W * ‖cv none (F t)‖ ^ 2 + potE L t (F t)) + C₈ * (W * ‖indV hFm (cv none (F t))‖ ^ 2 + Pf) := by rw [potE, hPf, ← hW]; ring
    rw [a3] at a2
    have a4 : C₆ * (ρ + 1 / m) * (W * ‖cv none (F t)‖ ^ 2 + potE L t (F t)) ≤ C₆ * (X + (E + 1)) * Q := by
      have b1 : W * ‖cv none (F t)‖ ^ 2 ≤ X := (mul_le_mul hWX hunit (by positivity) hX0.le).trans (le_of_eq (mul_one X))
      calc _ ≤ C₆ * Q * (X + (E + 1)) := by gcongr
        _ = _ := by ring
    have a5 : C₈ * (W * ‖indV hFm (cv none (F t))‖ ^ 2 + Pf) ≤ C₈ * (X + Ce) * Q := by
      have b1 : W * ‖indV hFm (cv none (F t))‖ ^ 2 ≤ X * Q := mul_le_mul hWX (hAf.trans q3) (by positivity) hX0.le
      calc _ ≤ C₈ * (X * Q + Ce * Q) := mul_le_mul_of_nonneg_left (by linarith) hC₈0
        _ = _ := by ring
    have a6 : |W * Y * (1 - ‖cv none (F t)‖ ^ 2)| ≤ 2 * X * Y₀ * Q := by
      rw [abs_mul, abs_mul, abs_of_pos hW0, abs_of_nonneg (show 0 ≤ 1 - ‖cv none (F t)‖ ^ 2 by linarith)]
      calc _ ≤ X * Y₀ * (2 * Q) := by gcongr
        _ = _ := by ring
    rw [e9]
    rw [abs_le] at a2 a6 ⊢
    constructor <;> linarith only [a2.1, a2.2, a6.1, a6.2, a4, a5]
  rw [← hv, ← hY, ← hW, halg, ← hW]
  have fin : (C₄ * ((E + 1) + Ce + 1 / (2 * L)) + 2 * C₃ * (B + 1) + (C₆ * (X + (E + 1)) + C₈ * (X + Ce) + 2 * X * Y₀)) * Q ≤ (4 * B * (1 * K) + C₄ * ((E + 1) + Ce + 1 / (2 * L)) + 2 * C₃ * (B + 1) + (C₆ * (X + (E + 1)) + C₈ * (X + Ce) + 2 * X * Y₀)) * Q := mul_le_mul_of_nonneg_right (by linarith) q0
  refine le_trans ?_ fin
  rw [abs_le] at hkin hrest hbond ⊢
  constructor <;> linarith only [hkin.1, hkin.2, hrest.1, hrest.2, hbond.1, hbond.2]

/-! ## 3. Energy, form and bonds -/

section form

variable {N : ℕ}

theorem coupOp_symm (u v : QN N) : ⟪u, coupOp N v⟫_ℂ = conj ⟪v, coupOp N u⟫_ℂ := by
  rw [inner_coupOp, inner_coupOp, ← integral_conj]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_conj]; ring

/-- The energy of the form domain, by the two products. -/
theorem energyN_form (ε : ℝ) (q : QN N) : energyN N ε q = ‖q‖ ^ 2 - ‖embN N q‖ ^ 2 + ε * (⟪q, coupOp N q⟫_ℂ).re := by
  rw [← re_inner_formM, show formM N ε = pert (coupOp N) ε from rfl, re_inner_pert]; ring

theorem energyN_pos {ε : ℝ} (hε : 0 ≤ ε) (q : QN N) : 0 ≤ energyN N ε q := by
  rw [energyN]
  exact add_nonneg (Finset.sum_nonneg fun i _ => by positivity) (mul_nonneg hε (integral_nonneg fun z => mul_nonneg (ManyPoints.coupling_nonneg N z) (by positivity)))

theorem norm_sub_sq_re' {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (a b : H) : ‖a - b‖ ^ 2 = ‖a‖ ^ 2 - 2 * (⟪a, b⟫_ℂ).re + ‖b‖ ^ 2 := norm_sub_sq (𝕜 := ℂ) a b

theorem mean_split (q : QN N) (F : Core N) : meanV (embN N q) = meanV (embN N (q - toQ F)) + meanV (embN N (toQ F)) + 2 * (⟪embN N q - cv none F, ∑ j, RootIILimit.bv F j⟫_ℂ).re := by
  rw [← re_coup, ← re_coup, ← re_coup, inner_sub_left (embN N q), show cv none F = embN N (toQ F) from rfl, ← inner_coupOp_core, ← inner_coupOp_core, map_sub, inner_sub_left, inner_sub_right, inner_sub_right]
  have h := congrArg Complex.re (coupOp_symm (toQ F) q)
  rw [Complex.conj_re] at h
  simp only [Complex.sub_re, h]; ring

/-- **The energy of a vector of the form domain near a function of the core.** -/
theorem energy_split (ε : ℝ) (q : QN N) (F : Core N) : energyN N ε q = energyN N ε (q - toQ F) + energyN N ε (toQ F) + 2 * (⟪embN N q - cv none F, hamF ε F⟫_ℂ).re := by
  have h1 := mean_split q F
  rw [← re_coup, ← re_coup, ← re_coup] at h1
  have h2 := inner_toQ q F
  have h3 := inner_toQ (toQ F) F
  rw [energyN_form, energyN_form, energyN_form, norm_sub_sq_re' q, map_sub (embN N), norm_sub_sq_re' (embN N q), hamF, inner_add_right, inner_smul_right, Complex.add_re, Complex.re_ofReal_mul, h1]
  have h4 : (⟪toQ F, toQ F⟫_ℂ).re = ‖toQ F‖ ^ 2 := re_inner_self' _
  have h5 : (⟪embN N (toQ F), embN N (toQ F)⟫_ℂ).re = ‖embN N (toQ F)‖ ^ 2 := re_inner_self' _
  have e : cv none F = embN N (toQ F) := rfl
  rw [e] at h2 h3 ⊢
  rw [inner_add_right] at h2 h3
  have h2' := congrArg Complex.re h2
  have h3' := congrArg Complex.re h3
  rw [Complex.add_re] at h2' h3'
  have h6 : (⟪embN N q - embN N (toQ F), ∑ i, lv i F⟫_ℂ).re = (⟪embN N q, ∑ i, lv i F⟫_ℂ).re - (⟪embN N (toQ F), ∑ i, lv i F⟫_ℂ).re := by rw [inner_sub_left, Complex.sub_re]
  rw [h6]
  linarith

theorem energy_low {ε : ℝ} (hε : 0 ≤ ε) (q : QN N) (F : Core N) : energyN N ε (toQ F) - 2 * (‖embN N q - cv none F‖ * ‖hamF ε F‖) ≤ energyN N ε q := by
  have h1 := (abs_le.1 ((Complex.abs_re_le_norm _).trans (norm_inner_le_norm (𝕜 := ℂ) (embN N q - cv none F) (hamF ε F)))).1
  have h2 := energyN_pos hε (q - toQ F)
  rw [energy_split ε q F]; linarith

theorem bond_low (q : QN N) (F : Core N) : meanV (embN N (toQ F)) - 2 * (‖embN N q - cv none F‖ * ‖∑ j, RootIILimit.bv F j‖) ≤ meanV (embN N q) := by
  have h1 := (abs_le.1 ((Complex.abs_re_le_norm _).trans (norm_inner_le_norm (𝕜 := ℂ) (embN N q - cv none F) (∑ j, RootIILimit.bv F j)))).1
  have h2 := meanV_nonneg (embN N (q - toQ F))
  rw [mean_split q F]; linarith

/-- The bonds of a function of the core are bounded by the Hamiltonian on it. -/
theorem bonds_op_le (hN : ∀ j : Fin N, finRotate N j ≠ j) {ε : ℝ} (hε : 0 ≤ ε) (F : Core N) : (ε * ‖∑ j, RootIILimit.bv F j‖) ^ 2 ≤ ‖hamF ε F‖ ^ 2 + 4 * ε * N * ‖cv none F‖ ^ 2 := by
  have h1 := bonds_lower F hN
  have h2 : ‖hamF ε F‖ ^ 2 = ‖∑ i, lv i F‖ ^ 2 + 2 * (ε * (⟪∑ j, RootIILimit.bv F j, ∑ i, lv i F⟫_ℂ).re) + (ε * ‖∑ j, RootIILimit.bv F j‖) ^ 2 := by
    have := norm_add_sq (𝕜 := ℂ) (∑ i, lv i F) ((ε : ℂ) • ∑ j, RootIILimit.bv F j)
    rw [hamF, this, inner_smul_right, norm_smul, Complex.norm_real, Real.norm_of_nonneg hε]
    congr 2
    show 2 * ((ε : ℂ) * _).re = _
    rw [Complex.re_ofReal_mul, re_inner_comm']
  have h3 := mul_le_mul_of_nonneg_left h1 hε
  rw [h2]; nlinarith [sq_nonneg ‖∑ i, lv i F‖]

end form

/-- The energy of a slow curve. -/
theorem energy_eq {L : ℝ} (hL : 0 < L) {ħ : ℝ} (hħ : 0 < ħ) (t : ℝ) {n : ℕ} (F : Core (n + 1)) : totE L ħ t (toQ F) = kinE L ħ F + potE L t F := energy_units hL hħ t F

/-- The bonds of a function of the core, as those of its state. -/
theorem meanV_toQ {N : ℕ} (F : Core N) : meanV (embN N (toQ F)) = ∫ z, coupling z * ‖F.1 (cz z)‖ ^ 2 ∂muN N := by
  refine integral_congr_ae ?_
  filter_upwards [cv_ae none F] with z hz
  show coupling z * ‖cv none F z‖ ^ 2 = _
  rw [hz]; rfl

set_option maxHeartbeats 1000000 in
/-- **The energy of a slow curve falls at twice its bonds**, up to the error of the equation. -/
theorem Slow.energy_law {n : ℕ} {κ : Type*} {T : WaveSystem κ} {L ħ σ τ : ℝ} (hL : 0 < L) (hħ : 0 < ħ) {V : ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1)} {y : HN (n + 1)} {k μ s η E : ℝ} {F F' : ℝ → Core (n + 1)}
    (hS : Slow T L ħ n σ τ V y k μ s η E F F') {t : ℝ} (ht : t ∈ Icc σ τ) : ∃ d : ℝ, HasDerivWithinAt (fun s => kinE L ħ (F s) + potE L s (F s)) d (Icc σ τ) t ∧ |d + 2 * potE L t (F t)| ≤ 2 * (η * (√(k * μ) + s + η)) := by
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = ħ ^ 2 * dens₀ L n := ⟨_, rfl⟩
  have hε : eps (gRen (fun _ _ => 1) ħ) n t = Real.exp (-2 * t) / ħ ^ 2 := by rw [gRen_eps n (by simpa using hħ.le), mul_one]
  have hr : ħ * rate L (gRen (fun _ _ => 1) ħ) (cCl ħ) n t = A := by rw [hA, gRen_rate n (by simpa using hħ) hL, dens₀]; ring
  have hAε : A * (Real.exp (-2 * t) / ħ ^ 2) = dens₀ L n * Real.exp (-2 * t) := by rw [hA]; field_simp
  have hA0 : 0 ≤ A := by rw [hA]; exact mul_nonneg (sq_nonneg _) (dens₀_nonneg hL n)
  have e : ∀ s, kinE L ħ (F s) + potE L s (F s) = A * ((⟪toQ (F s), toQ (F s)⟫_ℂ).re - (⟪cv none (F s), cv none (F s)⟫_ℂ).re) + dens₀ L n * (Real.exp (-2 * s) * (⟪toQ (F s), coupOp (n + 1) (toQ (F s))⟫_ℂ).re) := fun s => by
    have h1 : (⟪toQ (F s), toQ (F s)⟫_ℂ).re = ‖toQ (F s)‖ ^ 2 := re_inner_self' _
    have h2 : (⟪cv none (F s), cv none (F s)⟫_ℂ).re = ‖embN (n + 1) (toQ (F s))‖ ^ 2 := re_inner_self' _
    have h3 := energyN_form 0 (toQ (F s))
    rw [zero_mul, add_zero, energyN_toQ, zero_mul, add_zero] at h3
    rw [h1, h2, ← h3, re_coup, meanV_toQ, kinE, potE, hA]; ring
  have du := (hS.deriv toQ).1 t ht
  have dc := (hS.deriv (cv none)).1 t ht
  have dB : HasDerivWithinAt (fun s => coupOp (n + 1) (toQ (F s))) (coupOp (n + 1) (toQ (F' t))) (Icc σ τ) t := ((coupOp (n + 1)).restrictScalars ℝ).hasFDerivAt.comp_hasDerivWithinAt t du
  have d1 := Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt t (du.inner ℂ du)
  have d2 := Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt t (dc.inner ℂ dc)
  have d3 := Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt t (du.inner ℂ dB)
  have dx : HasDerivWithinAt (fun s : ℝ => Real.exp (-2 * s)) (Real.exp (-2 * t) * -2) (Icc σ τ) t := by simpa using (((hasDerivAt_id t).const_mul (-2)).exp).hasDerivWithinAt
  have dd := ((d1.fun_sub d2).const_mul A).fun_add ((dx.fun_mul d3).const_mul (dens₀ L n))
  refine ⟨_, dd.congr (fun s _ => e s) (e t), ?_⟩
  obtain ⟨H, hH⟩ : ∃ H : HN (n + 1), H = hamF (Real.exp (-2 * t) / ħ ^ 2) (F t) := ⟨_, rfl⟩
  have hnH : A * ‖H‖ ≤ √(k * μ) + s + η := by have := hS.slow t ht; rwa [hε, hr, ← hH] at this
  -- the products with the Hamiltonian
  have p1 : ∀ G : Core (n + 1), A * ((⟪toQ G, toQ (F t)⟫_ℂ) - ⟪cv none G, cv none (F t)⟫_ℂ) + dens₀ L n * (Real.exp (-2 * t) * ⟪toQ G, coupOp (n + 1) (toQ (F t))⟫_ℂ) = A * ⟪cv none G, H⟫_ℂ := fun G => by
    rw [inner_toQ, inner_coupOp_core, hH, hamF, show embN (n + 1) (toQ G) = cv none G from rfl, inner_add_right, inner_add_right, inner_smul_right]
    have : (A : ℂ) * ((Real.exp (-2 * t) / ħ ^ 2 : ℝ) : ℂ) = (dens₀ L n : ℂ) * ((Real.exp (-2 * t) : ℝ) : ℂ) := by exact_mod_cast hAε
    linear_combination -⟪cv none G, ∑ j, RootIILimit.bv (F t) j⟫_ℂ * this
  have im0 : (⟪cv none (F t), H⟫_ℂ).im = 0 ∨ A = 0 := by
    have h1 := congrArg Complex.im (p1 (F t))
    have i1 : (⟪toQ (F t), toQ (F t)⟫_ℂ).im = 0 := inner_self_im (𝕜 := ℂ) (toQ (F t))
    have i2 : (⟪cv none (F t), cv none (F t)⟫_ℂ).im = 0 := inner_self_im (𝕜 := ℂ) (cv none (F t))
    have i3 : (⟪toQ (F t), coupOp (n + 1) (toQ (F t))⟫_ℂ).im = 0 := by
      have := congrArg Complex.im (coupOp_symm (toQ (F t)) (toQ (F t)))
      rw [Complex.conj_im] at this; linarith
    simp only [Complex.add_im, Complex.im_ofReal_mul, Complex.sub_im, i1, i2, i3] at h1
    rcases mul_eq_zero.1 (by linarith : A * (⟪cv none (F t), H⟫_ℂ).im = 0) with h | h
    · exact Or.inr h
    · exact Or.inl h
  obtain ⟨r, hrd⟩ : ∃ r : ℝ, r = rate L (gRen (fun _ _ => 1) ħ) (cCl ħ) n t := ⟨_, rfl⟩
  obtain ⟨l, hl⟩ : ∃ l : ℝ, l = lamN T (n + 1) 0 (eps (gRen (fun _ _ => 1) ħ) n t) := ⟨_, rfl⟩
  have heq := hS.eqn t ht
  rw [← hl, ← hrd, hε, ← hH] at heq
  obtain ⟨ev, hev⟩ : ∃ ev : HN (n + 1), ev = cv none (F' t) + (Complex.I * (r : ℂ)) • (H - (l : ℂ) • cv none (F t)) := ⟨_, rfl⟩
  rw [← hev] at heq
  have p2 : A * (⟪cv none (F' t), H⟫_ℂ).re = A * (⟪ev, H⟫_ℂ).re := by
    rcases im0 with h0 | h0
    · have i1 : (⟪H, H⟫_ℂ).im = 0 := inner_self_im (𝕜 := ℂ) H
      rw [hev, inner_add_left, inner_smul_left, inner_sub_left, inner_smul_left]
      simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, Complex.add_re, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, i1, h0]
      ring
    · rw [h0, zero_mul, zero_mul]
  have p3 := congrArg Complex.re (p1 (F' t))
  simp only [Complex.add_re, Complex.re_ofReal_mul, Complex.sub_re] at p3
  have c1 : (⟪toQ (F t), toQ (F' t)⟫_ℂ).re = (⟪toQ (F' t), toQ (F t)⟫_ℂ).re := re_inner_comm' _ _
  have c2 : (⟪cv none (F t), cv none (F' t)⟫_ℂ).re = (⟪cv none (F' t), cv none (F t)⟫_ℂ).re := re_inner_comm' _ _
  have c3 : (⟪toQ (F t), coupOp (n + 1) (toQ (F' t))⟫_ℂ).re = (⟪toQ (F' t), coupOp (n + 1) (toQ (F t))⟫_ℂ).re := by
    have := congrArg Complex.re (coupOp_symm (toQ (F t)) (toQ (F' t)))
    rwa [Complex.conj_re] at this
  have c4 : potE L t (F t) = dens₀ L n * (Real.exp (-2 * t) * (⟪toQ (F t), coupOp (n + 1) (toQ (F t))⟫_ℂ).re) := by rw [re_coup, meanV_toQ, potE]; ring
  have bd : |A * (⟪ev, H⟫_ℂ).re| ≤ η * (√(k * μ) + s + η) := by
    rw [abs_mul, abs_of_nonneg hA0]
    have hη : 0 ≤ η := (norm_nonneg _).trans heq
    calc _ ≤ A * (‖ev‖ * ‖H‖) := mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans (norm_inner_le_norm _ _)) hA0
      _ = ‖ev‖ * (A * ‖H‖) := by ring
      _ ≤ _ := mul_le_mul heq hnH (by positivity) hη
  simp only [Complex.reCLM_apply, Complex.add_re, c1, c2, c3, Function.comp_apply] at p3 ⊢
  rw [c4]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left bd (by norm_num : (0 : ℝ) ≤ 2))
  rw [← abs_of_pos (by norm_num : (0 : ℝ) < 2), ← abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  congr 1
  linarith

end RH.GravityLaw.EinsteinLimit

#print axioms RH.GravityLaw.EinsteinLimit.Slow.Rd_deriv
#print axioms RH.GravityLaw.EinsteinLimit.virial_law
#print axioms RH.GravityLaw.EinsteinLimit.Slow.energy_law
#print axioms RH.GravityLaw.EinsteinLimit.energy_split
#print axioms RH.GravityLaw.EinsteinLimit.bonds_op_le
