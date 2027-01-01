import Vendor.Whole.Dec31.ExactRipple.Short

/-!
# States that carry the shortest ripples the lattice can have

From the packets of `Short.lean` to states that follow the still universe.

* `ShortAt`: what a state that carries the shortest ripple is: in it the gradient at each point is `i` times the momentum of a wave in which each point moves against its two neighbours, up to `ε`, and it sits within `ε` of the still universe.
* **`short_stiff`**: a function of the core near such a state has at least its energy, less a multiple of its distance.
* **`exists_ripples_short`**, **`ripples_exist_short`**: they exist with every energy `A`, none of it has escaped, and it fades as `e^(−(t − a))`. No hypothesis.

A short ripple is slower than light round the circle. Its energy still falls as that of light, because motion and bonds are equal in the mean for every length.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.EinsteinLimit

open Set Filter MeasureTheory UpperHalfPlane RH.BilliardBound RH.GravityLaw.ManyPoints RH.GravityLaw.Root RH.GravityLaw.RootIILimit

open scoped Topology InnerProductSpace ComplexConjugate

universe u

/-- **A function of the core that carries the shortest ripple**, of the energy `A`, to the accuracy `ε`. -/
structure ShortAt (L A ε ħ : ℝ) {n : ℕ} (F : Core (n + 1)) : Prop where
  amp : ∃ α : ℝ, 0 ≤ α ∧ α ≤ √(4 * A / L) ∧ α ^ 2 * (L / (2 * ((n : ℝ) + 1))) * ∑ j, shortC n j ^ 2 = A ∧
    ((n : ℝ) + 1) / (2 * L) * ∑ j : Fin (n + 1) × Bool, ‖(ħ : ℂ) • cv (some j) F - ((((if j.2 then 0 else α * shortC n j.1 * (L / ((n : ℝ) + 1)) : ℝ)) : ℂ) * Complex.I) • cv none F‖ ^ 2 ≤ ε
  near : ∀ y : Fin (n + 1) → ℍ, F.1 (cz y) ≠ 0 → ∀ j, ‖(y j : ℂ) - still‖ ≤ ε

/-- The velocity of the shortest ripple, as a function on the circle. -/
def shortU (L α : ℝ) (n : ℕ) (r : ℝ × ℝ) : ℂ := ((2 * (α * Real.cos (shortφ n * (r.2 * (((n : ℝ) + 1) / L)))) : ℝ) : ℂ) * Complex.I

theorem shortU_site {L : ℝ} (hL : 0 < L) (α t : ℝ) (n : ℕ) (j : Fin (n + 1)) : shortU L α n (t, j * (L / ((n : ℝ) + 1))) = ((2 * (α * shortC n j) : ℝ) : ℂ) * Complex.I := by
  have hm : ((n : ℝ) + 1) ≠ 0 := by positivity
  rw [shortU, shortC]
  congr 5
  field_simp

theorem short_coeffs (v : ℝ) : fB still (((2 * v : ℝ) : ℂ) * Complex.I) = v ∧ fA still (((2 * v : ℝ) : ℂ) * Complex.I) = -(v / 4) := by
  have h1 : still.im = 2 := by simp [still]
  have h2 : still.re = 1 / 4 := by norm_num [still]
  have h3 : (((2 * v : ℝ) : ℂ) * Complex.I).im = 2 * v := by rw [Complex.im_ofReal_mul, Complex.I_im, mul_one]
  have h4 : (((2 * v : ℝ) : ℂ) * Complex.I).re = 0 := by rw [Complex.re_ofReal_mul, Complex.I_re, mul_zero]
  constructor
  · rw [fB, h1, h3]; ring
  · rw [fA, h1, h2, h3, h4]; ring

theorem int_norm_mul_le {N : ℕ} (u v : HN N) : Integrable (fun z => ‖u z‖ * ‖v z‖) (muN N) ∧ ∫ z, ‖u z‖ * ‖v z‖ ∂muN N ≤ ‖u‖ * ‖v‖ := by
  refine ⟨(Lp.memLp u).norm.integrable_mul (Lp.memLp v).norm, ?_⟩
  have h3 := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := muN N) Real.HolderConjugate.two_two (f := fun z => ‖u z‖) (g := fun z => ‖v z‖) (ae_of_all _ fun _ => norm_nonneg _) (ae_of_all _ fun _ => norm_nonneg _)
    (by simpa using (Lp.memLp u).norm) (by simpa using (Lp.memLp v).norm)
  have h4 : ∀ u : HN N, (∫ z, ‖u z‖ ^ (2 : ℝ) ∂muN N) ^ (1 / (2 : ℝ)) = ‖u‖ := fun u => by
    have : ∫ z, ‖u z‖ ^ (2 : ℝ) ∂muN N = ‖u‖ ^ 2 := by rw [← integral_norm_sq]; exact integral_congr_ae (ae_of_all _ fun z => by simp only; norm_cast)
    rw [this, ← Real.sqrt_eq_rpow, Real.sqrt_sq (norm_nonneg _)]
  rwa [h4, h4] at h3

set_option maxHeartbeats 2000000 in
/-- **The current of the shortest ripple is twice its energy**, for a state that carries it. -/
theorem short_current {L A ε ħ K : ℝ} {n : ℕ} (hL : 0 < L) (hħ : 0 < ħ) {χ : ℂ → ℝ} {U : Set ℂ} (hχ : CutF χ U) (hU : ∀ z : ℂ, ‖z - still‖ ≤ ε → z ∈ U) {F : Core (n + 1)} (hF1 : ‖cv none F‖ = 1) {α : ℝ}
    (hαA : α ^ 2 * (L / (2 * ((n : ℝ) + 1))) * ∑ j, shortC n j ^ 2 = A)
    (hrest : ((n : ℝ) + 1) / (2 * L) * ∑ j : Fin (n + 1) × Bool, ‖(ħ : ℂ) • cv (some j) F - ((((if j.2 then 0 else α * shortC n j.1 * (L / ((n : ℝ) + 1)) : ℝ)) : ℂ) * Complex.I) • cv none F‖ ^ 2 ≤ ε)
    (hnear : ∀ y : Fin (n + 1) → ℍ, F.1 (cz y) ≠ 0 → ∀ j, ‖(y j : ℂ) - still‖ ≤ ε) (hK : 0 ≤ K)
    (hKb : ∀ (z : Fin (n + 1) → ℍ) (j : Fin (n + 1)), ‖siteF L n χ (fun _ => still) (shortU L α n) 0 z j‖ ^ 2 / (z j).im ^ 2 ≤ K) :
    2 * A - √K * √(4 * L * ε) ≤ ħ * (∫ z, conj (F.1 (cz z)) * fderiv ℝ F.1 (cz z) (fun j => siteF L n χ (fun _ => still) (shortU L α n) 0 z j) ∂muN (n + 1)).im := by
  have hm : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  obtain ⟨g, hg⟩ : ∃ g : Fin (n + 1) × Bool → ℝ, g = fun j => if j.2 then 0 else α * shortC n j.1 * (L / ((n : ℝ) + 1)) := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R : Fin (n + 1) × Bool → HN (n + 1), R = fun j => (ħ : ℂ) • cv (some j) F - ((g j : ℂ) * Complex.I) • cv none F := ⟨_, rfl⟩
  have hrest : ((n : ℝ) + 1) / (2 * L) * ∑ j, ‖R j‖ ^ 2 ≤ ε := by rw [hR, hg]; exact hrest
  have cF := IsCore.c1 F.2
  have iS := (im_siteF (L := L) (w := fun _ => still) (u := shortU L α n) hχ 0 F).1
  obtain ⟨s, hs⟩ : ∃ s : (Fin (n + 1) → ℍ) → Fin (n + 1) → ℂ, s = fun z j => siteF L n χ (fun _ => still) (shortU L α n) 0 z j := ⟨_, rfl⟩
  -- the size of the field
  have hsz : ∀ z j, |(s z j).re / (z j).im| ≤ √K ∧ |(s z j).im / (z j).im| ≤ √K := fun z j => by
    have hy := (z j).im_pos
    have h1 := hKb z j
    have h2 : ‖s z j‖ ^ 2 = (s z j).re ^ 2 + (s z j).im ^ 2 := by rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    have h3 : (s z j).re ^ 2 / (z j).im ^ 2 + (s z j).im ^ 2 / (z j).im ^ 2 ≤ K := by rw [← add_div, ← h2, hs]; exact h1
    have p1 : 0 ≤ (s z j).re ^ 2 / (z j).im ^ 2 := by positivity
    have p2 : 0 ≤ (s z j).im ^ 2 / (z j).im ^ 2 := by positivity
    exact ⟨Real.abs_le_sqrt (by rw [div_pow]; linarith), Real.abs_le_sqrt (by rw [div_pow]; linarith)⟩
  -- the field on the support
  have hsv : ∀ z, F.1 (cz z) ≠ 0 → ∀ j, (s z j).im / (z j).im = α * shortC n j := fun z hz j => by
    have h1 := hχ.one _ (hU _ (hnear z hz j))
    obtain ⟨c1, c2⟩ := short_coeffs (α * shortC n j)
    have hy := (z j).im_pos.ne'
    rw [hs]; simp only
    rw [siteF, shortU_site hL, c1, c2, vf, h1, one_smul, Complex.add_im, Complex.ofReal_im, zero_add, Complex.im_ofReal_mul, coe_im]
    field_simp
  have hsum : ∑ j, α * shortC n j * g (j, false) = 2 * A := by
    rw [← hαA, hg, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Bool.false_eq_true, if_false]; field_simp
  -- the pointwise bound
  have hpt : ∀ᵐ z ∂muN (n + 1), 2 * A * ‖(cv none F : HN (n + 1)) z‖ ^ 2 - √K * ∑ j, ‖(cv none F : HN (n + 1)) z‖ * ‖R j z‖ ≤ ħ * (conj (F.1 (cz z)) * fderiv ℝ F.1 (cz z) (fun j => siteF L n χ (fun _ => still) (shortU L α n) 0 z j)).im := by
    have hRz : ∀ᵐ z ∂muN (n + 1), ∀ j, R j z = (ħ : ℂ) * comp F.1 (some j) z - ((g j : ℂ) * Complex.I) * F.1 (cz z) := ae_all_iff.2 fun j => by
      rw [hR]
      filter_upwards [Lp.coeFn_sub ((ħ : ℂ) • cv (some j) F) (((g j : ℂ) * Complex.I) • cv none F), Lp.coeFn_smul (ħ : ℂ) (cv (some j) F), Lp.coeFn_smul ((g j : ℂ) * Complex.I) (cv none F), cv_ae (some j) F, cv_ae none F] with z a1 a2 a3 a4 a5
      rw [a1, Pi.sub_apply, a2, a3, Pi.smul_apply, Pi.smul_apply, a4, a5]; rfl
    filter_upwards [hRz, cv_ae none F] with z h1 h2
    have h2 : (cv none F : HN (n + 1)) z = F.1 (cz z) := h2
    rw [h2]
    obtain ⟨f, hf⟩ : ∃ f, f = F.1 (cz z) := ⟨_, rfl⟩
    -- the gradient by the components
    have e1 : ħ * (conj (F.1 (cz z)) * fderiv ℝ F.1 (cz z) (fun j => siteF L n χ (fun _ => still) (shortU L α n) 0 z j)).im =
        ∑ j, ((s z j).re / (z j).im * (conj f * ((ħ : ℂ) * comp F.1 (some (j, true)) z)).im + (s z j).im / (z j).im * (conj f * ((ħ : ℂ) * comp F.1 (some (j, false)) z)).im) := by
      have e0 : (fun j => siteF L n χ (fun _ => still) (shortU L α n) 0 z j) = s z := by rw [hs]
      rw [e0, Fac.fderiv_split, Finset.mul_sum, Complex.im_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hy : ((z j).im : ℂ) ≠ 0 := by exact_mod_cast (z j).im_pos.ne'
      have hy' := (z j).im_pos.ne'
      have a1 : comp F.1 (some (j, true)) z = ((z j).im : ℂ) * fderiv ℝ F.1 (cz z) (Pi.single j 1) := Dx_eq cF j z
      have a2 : comp F.1 (some (j, false)) z = ((z j).im : ℂ) * fderiv ℝ F.1 (cz z) (Pi.single j Complex.I) := Dy_eq cF j z
      rw [a1, a2, ← hf]
      have b1 : (conj f * ((ħ : ℂ) * (((z j).im : ℂ) * fderiv ℝ F.1 (cz z) (Pi.single j 1)))).im = ħ * (z j).im * (conj f * fderiv ℝ F.1 (cz z) (Pi.single j 1)).im := by
        rw [← Complex.im_ofReal_mul]; congr 1; push_cast; ring
      have b2 : (conj f * ((ħ : ℂ) * (((z j).im : ℂ) * fderiv ℝ F.1 (cz z) (Pi.single j Complex.I)))).im = ħ * (z j).im * (conj f * fderiv ℝ F.1 (cz z) (Pi.single j Complex.I)).im := by
        rw [← Complex.im_ofReal_mul]; congr 1; push_cast; ring
      rw [b1, b2, mul_add, Complex.add_im, Complex.real_smul, Complex.real_smul, mul_left_comm (conj f), mul_left_comm (conj f), Complex.im_ofReal_mul, Complex.im_ofReal_mul]
      field_simp
    have e2 : ∀ j, (conj f * ((ħ : ℂ) * comp F.1 (some j) z)).im = g j * ‖f‖ ^ 2 + (conj f * R j z).im := fun j => by
      rw [h1 j, ← hf]
      have : conj f * ((ħ : ℂ) * comp F.1 (some j) z) = ((g j * ‖f‖ ^ 2 : ℝ) : ℂ) * Complex.I + conj f * ((ħ : ℂ) * comp F.1 (some j) z - ((g j : ℂ) * Complex.I) * f) := by
        have h3 : conj f * f = ((‖f‖ ^ 2 : ℝ) : ℂ) := by rw [Complex.conj_mul']; push_cast; rfl
        push_cast at h3 ⊢
        linear_combination ((g j : ℂ) * Complex.I) * h3
      rw [this, Complex.add_im, Complex.im_ofReal_mul, Complex.I_im, mul_one]
    have gt : ∀ j, g (j, true) = 0 := fun j => by rw [hg]; simp
    rw [e1]
    simp only [e2, gt, zero_mul, zero_add]
    have er : ∀ (c : ℝ) j, |c| ≤ √K → -(√K * (‖f‖ * ‖R j z‖)) ≤ c * (conj f * R j z).im := fun c j hc => by
      have k1 : |c * (conj f * R j z).im| ≤ √K * (‖f‖ * ‖R j z‖) := by
        rw [abs_mul]
        exact mul_le_mul hc ((Complex.abs_im_le_norm _).trans (by rw [norm_mul, RCLike.norm_conj])) (abs_nonneg _) (Real.sqrt_nonneg _)
      exact (abs_le.1 k1).1
    have main : ∑ j, (s z j).im / (z j).im * (g (j, false) * ‖f‖ ^ 2) = 2 * A * ‖f‖ ^ 2 := by
      by_cases h0 : f = 0
      · rw [h0, norm_zero]; simp
      · rw [← hsum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hsv z (by rw [← hf]; exact h0) j]; ring
    have h5 : ∑ j : Fin (n + 1) × Bool, ‖f‖ * ‖R j z‖ = ∑ j : Fin (n + 1), (‖f‖ * ‖R (j, true) z‖ + ‖f‖ * ‖R (j, false) z‖) := by
      rw [Fintype.sum_prod_type]; exact Finset.sum_congr rfl fun j _ => by rw [Fintype.sum_bool]
    rw [← hf, h5, ← main, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    have k1 := er _ (j, true) (hsz z j).1
    have k2 := er _ (j, false) (hsz z j).2
    rw [mul_add, mul_add]
    linarith
  -- the integral
  have i1 : Integrable (fun z => 2 * A * ‖(cv none F : HN (n + 1)) z‖ ^ 2) (muN (n + 1)) := by
    have := (Lp.memLp (cv none F)).integrable_norm_pow (p := 2) two_ne_zero
    exact (by simpa using this : Integrable (fun z => ‖(cv none F : HN (n + 1)) z‖ ^ 2) (muN (n + 1))).const_mul _
  have i2 : Integrable (fun z => √K * ∑ j, ‖(cv none F : HN (n + 1)) z‖ * ‖R j z‖) (muN (n + 1)) := (integrable_finsetSum _ fun j _ => (int_norm_mul_le (cv none F) (R j)).1).const_mul _
  have h6 := integral_mono_ae (i1.sub i2) (iS.im.const_mul ħ) hpt
  have h7 := integral_sub i1 i2
  rw [integral_const_mul, integral_const_mul, integral_norm_sq, hF1, integral_finsetSum _ fun j _ => (int_norm_mul_le (cv none F) (R j)).1] at h7
  have h8 : ∫ z, ħ * (conj (F.1 (cz z)) * fderiv ℝ F.1 (cz z) (fun j => siteF L n χ (fun _ => still) (shortU L α n) 0 z j)).im ∂muN (n + 1) = ħ * (∫ z, conj (F.1 (cz z)) * fderiv ℝ F.1 (cz z) (fun j => siteF L n χ (fun _ => still) (shortU L α n) 0 z j) ∂muN (n + 1)).im := by
    rw [integral_const_mul, im_integral iS]
  have h9 : ∑ j, ∫ z, ‖(cv none F : HN (n + 1)) z‖ * ‖R j z‖ ∂muN (n + 1) ≤ √(4 * L * ε) := by
    have k1 : ∑ j, ∫ z, ‖(cv none F : HN (n + 1)) z‖ * ‖R j z‖ ∂muN (n + 1) ≤ ∑ j, ‖R j‖ := Finset.sum_le_sum fun j _ => by
      have := (int_norm_mul_le (cv none F) (R j)).2
      rwa [hF1, one_mul] at this
    refine k1.trans (Real.le_sqrt_of_sq_le ?_)
    have k2 := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun j => ‖R j‖)
    have hcard : ((Finset.univ : Finset (Fin (n + 1) × Bool)).card : ℝ) = 2 * ((n : ℝ) + 1) := by rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]; push_cast; ring
    rw [hcard] at k2
    have k3 : 2 * ((n : ℝ) + 1) * ∑ j, ‖R j‖ ^ 2 = 4 * L * (((n : ℝ) + 1) / (2 * L) * ∑ j, ‖R j‖ ^ 2) := by field_simp; ring
    rw [k3] at k2
    exact k2.trans (mul_le_mul_of_nonneg_left hrest (by positivity))
  have h10 := mul_le_mul_of_nonneg_left h9 (Real.sqrt_nonneg K)
  rw [← h8]
  refine le_trans ?_ h6
  refine le_trans ?_ (le_of_eq h7.symm)
  linarith

set_option maxHeartbeats 1000000 in
/-- **Stiffness of the shortest ripples**: the constant depends on `L`, `A` and the bound `E₁` only. -/
theorem short_stiff {L A E₁ : ℝ} (hL : 0 < L) (hA : 0 ≤ A) (hE₁ : 0 ≤ E₁) : ∃ C ε₀ : ℝ, 0 ≤ C ∧ 0 < ε₀ ∧ ∀ {ε ħ : ℝ} {n : ℕ} {F : Core (n + 1)}, 0 < ħ → ħ * ((n : ℝ) + 1) ≤ 1 → 0 ≤ ε → ε ≤ ε₀ → ShortAt L A ε ħ F → ‖cv none F‖ = 1 → kinE L ħ F ≤ E₁ →
    ∀ H : Core (n + 1), ‖cv none H‖ ≤ 1 → kinE L ħ H ≤ E₁ → A - kinE L ħ H ≤ C * √ε + C * ‖cv none H - cv none F‖ := by
  have hpath : Path L 0 1 (fun _ : ℝ × ℝ => still) := ⟨fun _ _ => contDiffAt_const, fun _ _ _ => rfl, fun _ _ _ => still_mem⟩
  obtain ⟨χ, U, ρ₁, hχ, hρ₁, hU⟩ := hpath.exists_cut hL
  have hU : ∀ z : ℂ, ‖z - still‖ ≤ ρ₁ → z ∈ U := hU 0 ⟨le_rfl, zero_le_one⟩ 0
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = √(4 * A / L) := ⟨_, rfl⟩
  have hB0 : 0 ≤ B := hB ▸ Real.sqrt_nonneg _
  obtain ⟨C₁, hC₁, H1⟩ := XF_scaled hL hχ 1 0
  obtain ⟨C₂, hC₂, H2⟩ := XF_scaled hL hχ 0 1
  obtain ⟨K, hK, H3⟩ := lsq_le hχ hB0
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = √(2 * L * E₁) + 1 := ⟨_, rfl⟩
  have hQ0 : 0 ≤ Q := by rw [hQ]; positivity
  obtain ⟨Cd', hCd⟩ : ∃ C : ℝ, C = 2 * ((C₁ + C₂) * B * Q) + L * K := ⟨_, rfl⟩
  have hCd0 : 0 ≤ Cd' := by rw [hCd]; positivity
  obtain ⟨Ce, hCe⟩ : ∃ C : ℝ, C = √K * √(4 * L) + A := ⟨_, rfl⟩
  have hCe0 : 0 ≤ Ce := by rw [hCe]; positivity
  refine ⟨Cd' + Ce, min ρ₁ (1 / 4), by positivity, by positivity, fun {ε ħ n F} hħ hħm hε hεε hS hF1 hFE H hH1 hHE => ?_⟩
  have hε1 : ε ≤ ρ₁ := hεε.trans (min_le_left _ _)
  have hε2 : ε ≤ 1 / 4 := hεε.trans (min_le_right _ _)
  obtain ⟨α, hα0, hα1, hαA, hrest⟩ := hS.amp
  have hm : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  obtain ⟨w, hw⟩ : ∃ w : ℝ × ℝ → ℂ, w = fun _ => still := ⟨_, rfl⟩
  have hco : ∀ j : Fin (n + 1), |fA (w (0, j * (L / ((n : ℝ) + 1)))) (shortU L α n (0, j * (L / ((n : ℝ) + 1))))| ≤ B ∧ |fB (w (0, j * (L / ((n : ℝ) + 1)))) (shortU L α n (0, j * (L / ((n : ℝ) + 1))))| ≤ B := fun j => by
    obtain ⟨c1, c2⟩ := short_coeffs (α * shortC n j)
    have h1 : |α * shortC n j| ≤ B := by rw [abs_mul, abs_of_nonneg hα0, hB]; exact (mul_le_of_le_one_right hα0 (shortC_le n j)).trans hα1
    rw [hw, shortU_site hL]; simp only
    rw [c1, c2, abs_neg, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    exact ⟨by linarith [abs_nonneg (α * shortC n j)], h1⟩
  have hKb : ∀ (z : Fin (n + 1) → ℍ) (j : Fin (n + 1)), ‖siteF L n χ w (shortU L α n) 0 z j‖ ^ 2 / (z j).im ^ 2 ≤ K := fun z j => H3 _ _ (hco j).1 (hco j).2 (z j)
  obtain ⟨S, hSd⟩ : ∃ S, S = fsq L n χ w (shortU L α n) 0 := ⟨_, rfl⟩
  have hSb : ∀ z, S z ≤ L * K := fun z => by
    rw [hSd, fsq]
    calc _ ≤ ∑ _j : Fin (n + 1), L / ((n : ℝ) + 1) * K := Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hKb z j) (by positivity)
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; field_simp
  have hS0 : ∀ z, 0 ≤ S z := fun z => by rw [hSd]; exact fsq_nonneg hL 0 z
  have hSc : Continuous S := by rw [hSd]; exact continuous_fsq hχ 0
  -- the square of the field on the state
  have hSF : ∫ z, S z * ‖F.1 (cz z)‖ ^ 2 ∂muN (n + 1) ≤ 2 * A * (1 + ε) := by
    have hle : ∀ z, S z * ‖F.1 (cz z)‖ ^ 2 ≤ 2 * A * (1 + ε) * ‖F.1 (cz z)‖ ^ 2 := fun z => by
      by_cases h0 : F.1 (cz z) = 0
      · rw [h0, norm_zero]; simp
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      rw [hSd, fsq]
      calc _ ≤ ∑ j : Fin (n + 1), L / ((n : ℝ) + 1) * ((α * shortC n j) ^ 2 * (1 + ε)) := Finset.sum_le_sum fun j _ => by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            have hzj := hS.near z h0 j
            have h1 := hχ.one _ (hU _ (hzj.trans hε1))
            obtain ⟨c1, c2⟩ := short_coeffs (α * shortC n j)
            have hr := (Complex.abs_re_le_norm _).trans hzj
            have hi := (Complex.abs_im_le_norm _).trans hzj
            have hs2 : still.im = 2 := by simp [still]
            have hs1 : still.re = 1 / 4 := by norm_num [still]
            rw [Complex.sub_re, hs1, coe_re] at hr
            rw [Complex.sub_im, hs2, coe_im] at hi
            have hy : 1 ≤ (z j).im := by linarith [(abs_le.1 hi).1]
            rw [siteF, hw, shortU_site hL]; simp only
            rw [c1, c2, vf, h1, one_smul, div_le_iff₀ (by positivity), ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
            simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofReal_mul, Complex.im_ofReal_mul, coe_re, coe_im]
            have h2 : ((z j).re - 1 / 4) ^ 2 ≤ ε * (z j).im ^ 2 := by
              have k1 : ((z j).re - 1 / 4) ^ 2 ≤ ε ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hr 2
              have k2 : ε ^ 2 ≤ ε := by nlinarith
              have k3 : ε ≤ ε * (z j).im ^ 2 := le_mul_of_one_le_right hε (one_le_pow₀ hy)
              linarith
            have h3 := mul_le_mul_of_nonneg_left h2 (sq_nonneg (α * shortC n j))
            nlinarith
        _ = _ := by rw [← hαA, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ => by field_simp
    have h1 := integral_mono ((int_F F).bdd_mul (c := L * K) hSc.aestronglyMeasurable (ae_of_all _ fun z => by rw [Real.norm_of_nonneg (hS0 z)]; exact hSb z)) ((int_F F).const_mul (2 * A * (1 + ε))) hle
    rw [integral_const_mul, ← norm_F_sq, hF1, one_pow, mul_one] at h1
    exact h1
  obtain ⟨Jf, hJf⟩ : ∃ Jf : Core (n + 1) → ℝ, Jf = fun G => ħ * (∫ z, conj (G.1 (cz z)) * fderiv ℝ G.1 (cz z) (fun j => siteF L n χ w (shortU L α n) 0 z j) ∂muN (n + 1)).im := ⟨_, rfl⟩
  have hJF : 2 * A - √K * √(4 * L * ε) ≤ Jf F := by rw [hJf, hw]; exact short_current hL hħ hχ (fun z hz => hU z (hz.trans hε1)) hF1 hαA hrest hS.near hK (by rw [hw] at hKb; exact hKb)
  obtain ⟨d, hd⟩ : ∃ d, d = ‖cv none H - cv none F‖ := ⟨_, rfl⟩
  have hd0 : 0 ≤ d := hd ▸ norm_nonneg _
  have sz : ∀ J : Core (n + 1), ‖cv none J‖ ≤ 1 → kinE L ħ J ≤ E₁ → ħ * ‖XF hχ 1 0 (fun j : Fin (n + 1) => fA (w (0, j * (L / ((n : ℝ) + 1)))) (shortU L α n (0, j * (L / ((n : ℝ) + 1))))) J‖ ≤ C₁ * B * Q ∧
      ħ * ‖XF hχ 0 1 (fun j : Fin (n + 1) => fB (w (0, j * (L / ((n : ℝ) + 1)))) (shortU L α n (0, j * (L / ((n : ℝ) + 1))))) J‖ ≤ C₂ * B * Q := fun J j1 j2 =>
    ⟨(H1 n ħ B E₁ _ J hħ hħm (fun j => (hco j).1) j2).trans (mul_le_mul_of_nonneg_left (by rw [hQ]; linarith) (by positivity)),
      (H2 n ħ B E₁ _ J hħ hħm (fun j => (hco j).2) j2).trans (mul_le_mul_of_nonneg_left (by rw [hQ]; linarith) (by positivity))⟩
  have jd : Jf F - Jf H ≤ 2 * ((C₁ + C₂) * B * Q) * d := by
    obtain ⟨a1, a2⟩ := sz H hH1 hHE
    obtain ⟨a3, a4⟩ := sz F hF1.le hFE
    have b1 := (Complex.abs_im_le_norm _).trans (current_diff hχ 1 0 (fun j : Fin (n + 1) => fA (w (0, j * (L / ((n : ℝ) + 1)))) (shortU L α n (0, j * (L / ((n : ℝ) + 1))))) F H)
    have b2 := (Complex.abs_im_le_norm _).trans (current_diff hχ 0 1 (fun j : Fin (n + 1) => fB (w (0, j * (L / ((n : ℝ) + 1)))) (shortU L α n (0, j * (L / ((n : ℝ) + 1))))) F H)
    rw [norm_sub_rev, ← hd] at b1 b2
    have b3 := mul_le_mul_of_nonneg_left ((le_abs_self _).trans b1) hħ.le
    have b4 := mul_le_mul_of_nonneg_left ((le_abs_self _).trans b2) hħ.le
    have c1 := mul_le_mul_of_nonneg_left (add_le_add a3 a1) hd0
    have c2 := mul_le_mul_of_nonneg_left (add_le_add a4 a2) hd0
    rw [hJf]
    simp only [(im_siteF (L := L) (w := w) (u := shortU L α n) hχ 0 _).2]
    rw [Complex.sub_im] at b3 b4
    linarith
  have sd := mean_diff F H hSc hS0 hSb
  rw [← hd, hF1] at sd
  have sd' : L * K * (d * (‖cv none H‖ + 1)) ≤ L * K * (d * 2) := by
    have : ‖cv none H‖ + 1 ≤ 2 := by linarith
    gcongr
  have b2 := kin_ge (w := w) (u := shortU L α n) hL hχ 0 (C := L * K) (fun z => by rw [hSd] at hSb; exact hSb z) H hħ
  have b4 : Jf H ≤ kinE L ħ H + (∫ z, S z * ‖H.1 (cz z)‖ ^ 2 ∂muN (n + 1)) / 2 := by rw [hJf, hSd]; exact b2
  have hsq : ε ≤ √ε := by
    have h1 : √ε ≤ 1 := Real.sqrt_le_one.2 (by linarith)
    have h2 := Real.mul_self_sqrt hε
    nlinarith [Real.sqrt_nonneg ε]
  have e1 : √K * √(4 * L * ε) = √K * √(4 * L) * √ε := by rw [Real.sqrt_mul (by positivity), mul_assoc]
  have e2 := mul_le_mul_of_nonneg_left hsq hA
  have e3 : 0 ≤ Cd' * √ε := by positivity
  have e4 : 0 ≤ Ce * d := by positivity
  have e5 : (Cd' + Ce) * √ε + (Cd' + Ce) * d = Cd' * √ε + (√K * √(4 * L) * √ε + A * √ε) + (2 * ((C₁ + C₂) * B * Q) * d + L * K * d) + Ce * d := by rw [hCd, hCe]; ring
  rw [← hd, e5]
  rw [e1] at hJF
  linarith

/-! ## The states -/

variable {κ : Type u} {L : ℝ} {V : ℝ → ∀ n : ℕ, ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1)}

/-- **The shortest ripples exist as states of the quantum lattice.** They follow the still universe, have the energy `A` beyond it in the shortest wave the lattice can carry, and none of it has escaped. -/
theorem exists_ripples_short (T : WaveSystem κ) (hL : 0 < L) (hV : ∀ ħ, 0 < ħ → ∀ n, IsLatticeFlow T L (gRen (fun _ _ => 1) ħ) (cCl ħ) n (V ħ n)) {a b A : ℝ} (hab : a < b) (hA : 0 ≤ A) :
    ∃ (x : ∀ ħ, HN (ptsN ħ + 1)) (q : ∀ ħ, ℝ → QN (ptsN ħ + 1)) (E : ℝ) (ε : ℝ → ℝ), Fw T L a b V (fun _ => stillH) x E ∧ (∀ᶠ ħ in 𝓝[>] (0 : ℝ), ∀ t, embN (ptsN ħ + 1) (q ħ t) = V ħ (ptsN ħ) t 0 (x ħ)) ∧
      Tendsto ε (𝓝[>] 0) (𝓝 0) ∧ (∀ᶠ ħ in 𝓝[>] (0 : ℝ), ∃ F : Core (ptsN ħ + 1), q ħ a = toQ F ∧ ShortAt L A (ε ħ) ħ F) ∧ (Tight L a fun ħ => q ħ a) ∧
        Tendsto (fun ħ => exE L ħ (cw fun _ => stillH) a (q ħ a)) (𝓝[>] 0) (𝓝 A) := by
  obtain ⟨hcW, hcE⟩ := isWave_const (L := L) (c := still) still_mem.2.2.2 (a - 1)
  have ha1 : a - 1 < a := by linarith
  obtain ⟨m, hm, hmP⟩ := diagonal_nat (P := fun _ k ħ => ∃ x : HN (ptsN ħ + 1), ‖x‖ = 1 ∧ (∀ t ∈ Icc a b, ‖indV (measurableSet_far (1 / ((k : ℝ) + 1)) (smp L (ptsN ħ) (fun _ => still) t)) (V ħ (ptsN ħ) t 0 x)‖ ≤ 1 / ((k : ℝ) + 1)) ∧
      ∃ F : Core (ptsN ħ + 1), cv none F = V ħ (ptsN ħ) a 0 x ∧ totE L ħ a (toQ F) ≤ A + 1 / ((k : ℝ) + 1) ∧ ShortAt L A (1 / ((k : ℝ) + 1)) ħ F) fun _ => ⟨0, fun k _ => by
    obtain ⟨c, hc, n₀, H⟩ := fol_short.{u} hL hab.le hA (show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity)
    filter_upwards [self_mem_nhdsWithin, tendsto_ptsN.eventually_ge_atTop n₀, tendsto_ptsN_small.eventually (gt_mem_nhds hc)] with ħ hħ h1 h2
    obtain ⟨x, α, F, x1, x2, x3, x4, x5, x6, x7, x8, x9⟩ := (H (ptsN ħ) h1).2 ħ hħ h2.le T (V ħ (ptsN ħ)) (hV ħ hħ _)
    exact ⟨x, x1, x6, F, x2, x7, ⟨⟨α, x3, x4, x5, x9⟩, x8⟩⟩⟩
  have hmP := hmP 0
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ → ℝ, ε = fun ħ => 1 / ((m ħ : ℝ) + 1) := ⟨_, rfl⟩
  have hm0 : Tendsto ε (𝓝[>] 0) (𝓝 0) := by rw [hε]; exact tendsto_one_div_add_atTop_nhds_zero_nat.comp hm
  have hε0 : ∀ ħ, 0 ≤ ε ħ := fun ħ => by rw [hε]; positivity
  obtain ⟨x, q, hFw, hq, hgood⟩ := follow_family T hL hV (wH := fun _ => stillH) (E := A + 1) hcW ha1 (fun _ _ _ => still_mem)
    (fun ħ q => ∃ F : Core (ptsN ħ + 1), q = toQ F ∧ totE L ħ a (toQ F) ≤ A + ε ħ ∧ ShortAt L A (ε ħ) ħ F)
    (by filter_upwards [hm0.eventually (gt_mem_nhds one_pos)] with ħ h1 q h2; obtain ⟨F, e, h3, -⟩ := h2; rw [e]; linarith) fun η hη => by
      filter_upwards [hmP, hm0.eventually (gt_mem_nhds hη)] with ħ h1 h2
      obtain ⟨x, x1, x2, F, x3, x4, x5⟩ := h1
      rw [hε] at h2 ⊢
      exact ⟨x, x1, fun t ht => ((norm_indV_mono _ (measurableSet_far _ _) (far_mono h2.le _) _).trans (x2 t ht)).trans h2.le, toQ F, x3, F, rfl, x4, x5⟩
  obtain ⟨C, ε₀, hC, hε₀, hst⟩ := short_stiff hL hA (show 0 ≤ A + 2 by linarith)
  obtain ⟨-, p2, -⟩ := ptsN_facts
  have hsq : Tendsto (fun ħ => ε ħ + C * √(ε ħ)) (𝓝[>] 0) (𝓝 0) := by simpa using hm0.add (hm0.sqrt.const_mul C)
  have hstE : ∀ᶠ ħ in 𝓝[>] (0 : ℝ), |totE L ħ a (q ħ a) - A| ≤ ε ħ + C * √(ε ħ) ∧ ∀ H : Core (ptsN ħ + 1), ‖cv none H‖ ≤ 1 → kinE L ħ H ≤ A + 2 → totE L ħ a (q ħ a) - kinE L ħ H ≤ (ε ħ + C * √(ε ħ)) + C * ‖cv none H - embN (ptsN ħ + 1) (q ħ a)‖ := by
    filter_upwards [self_mem_nhdsWithin, hq, hgood, p2.eventually (gt_mem_nhds one_pos), hm0.eventually (gt_mem_nhds hε₀), hm0.eventually (gt_mem_nhds one_pos)] with ħ hħ h1 h2 h3 h4 h5
    have hħ : 0 < ħ := hħ
    obtain ⟨F, e, h6, h7⟩ := h2
    have hF1 : ‖cv none F‖ = 1 := by
      have : cv none F = embN (ptsN ħ + 1) (q ħ a) := by rw [e]; rfl
      rw [this, h1, LinearIsometryEquiv.norm_map, hFw.unit ħ hħ]
    have h8 : kinE L ħ F + potE L a F ≤ A + ε ħ := by rw [← energy_eq hL hħ]; exact h6
    have h9 := potE_nonneg hL a F
    have h10 := hst hħ (ptsN_mul_le hħ h3.le) (hε0 ħ) h4.le h7 hF1 (by linarith)
    have h11 := h10 F hF1.le (by linarith)
    rw [sub_self, norm_zero, mul_zero, add_zero] at h11
    have h12 : kinE L ħ F + potE L a F = totE L ħ a (toQ F) := (energy_eq hL hħ a F).symm
    rw [e]
    have h13 : 0 ≤ C * √(ε ħ) := by positivity
    refine ⟨abs_le.2 ⟨by linarith [hε0 ħ], by linarith⟩, fun H k1 k2 => ?_⟩
    have := h10 H k1 k2
    rw [show embN (ptsN ħ + 1) (toQ F) = cv none F from rfl]
    linarith
  refine ⟨x, q, A + 1, ε, hFw, hq, hm0, hgood.mono fun ħ ⟨F, e, _, h7⟩ => ⟨F, e, h7⟩, ?_, ?_⟩
  · refine tight_of_stiff hL hV hC (show 0 ≤ A + 2 by linarith) hsq ?_ (hstE.mono fun ħ h => h.2)
    filter_upwards [self_mem_nhdsWithin, hq, hstE, hsq.eventually (gt_mem_nhds one_pos)] with ħ hħ h1 h2 h3
    exact ⟨by rw [h1, LinearIsometryEquiv.norm_map, hFw.unit ħ hħ], by linarith [(abs_le.1 h2.1).2]⟩
  · refine Metric.tendsto_nhds.2 fun η hη => ?_
    filter_upwards [hstE, hsq.eventually (gt_mem_nhds hη)] with ħ h1 h2
    have e1 : waveE L (cw fun _ => stillH) a = 0 := hcE a
    rw [Real.dist_eq, exE, e1, sub_zero]
    exact h1.1.trans_lt h2

/-- **The shortest ripples exist, and they too fade as light does.** No hypothesis. -/
theorem ripples_exist_short (hL : 0 < L) {a b A : ℝ} (hab : a < b) (hA : 0 ≤ A) : ∃ (T : WaveSystem ℕ) (V : ℝ → ∀ n : ℕ, ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1)) (x : ∀ ħ, HN (ptsN ħ + 1)) (q : ∀ ħ, ℝ → QN (ptsN ħ + 1)) (E : ℝ) (ε : ℝ → ℝ),
    Fw T L a b V (fun _ => stillH) x E ∧ (∀ᶠ ħ in 𝓝[>] (0 : ℝ), ∀ t, embN (ptsN ħ + 1) (q ħ t) = V ħ (ptsN ħ) t 0 (x ħ)) ∧ Tendsto ε (𝓝[>] 0) (𝓝 0) ∧
      (∀ᶠ ħ in 𝓝[>] (0 : ℝ), ∃ F : Core (ptsN ħ + 1), q ħ a = toQ F ∧ ShortAt L A (ε ħ) ħ F) ∧ (Tight L a fun ħ => q ħ a) ∧
        ∀ t ∈ Icc a b, Tendsto (fun ħ => exE L ħ (cw fun _ => stillH) t (q ħ t)) (𝓝[>] 0) (𝓝 (Real.exp (-(t - a)) * A)) := by
  obtain ⟨T, V, hV⟩ := exists_lattices hL
  obtain ⟨x, q, E, ε, hFw, hq, h1, h2, hT, hlim⟩ := exists_ripples_short T hL hV hab hA
  have hcW := (isWave_const (L := L) (c := still) still_mem.2.2.2 (a - 1)).1
  exact ⟨T, V, x, q, E, ε, hFw, hq, h1, h2, hT, fun t ht => hFw.ripple_light_limit hL hab hcW (by linarith) hq hT hlim ht⟩

end RH.GravityLaw.EinsteinLimit

#print axioms RH.GravityLaw.EinsteinLimit.short_current
#print axioms RH.GravityLaw.EinsteinLimit.short_stiff
#print axioms RH.GravityLaw.EinsteinLimit.exists_ripples_short
#print axioms RH.GravityLaw.EinsteinLimit.ripples_exist_short
