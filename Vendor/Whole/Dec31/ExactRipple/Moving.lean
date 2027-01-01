import Vendor.Whole.Dec31.ExactRipple.Polarized
import Mathlib.Analysis.Fourier.RiemannLebesgueLemma

/-!
# Ripples on a universe that moves

`Exist.lean` has ripples on a universe that stands still. Here the universe moves: its points stay on one line of the table, and on it `P_tt = e^(−2t) P_θθ`, with any dependence on the place and the time.

* `stiff_motion`, `stiff_bonds`: a function of the core near states that follow a wave has at least the energy of its motion and of its slope, less a multiple of its distance. The multiple does not depend on how fast the wave ripples.
* **`moving_wave`**: on every such universe there are exact ripples of any energy `A`, as low as we like, that start with no height. The energy of both together is the sum, up to the overlap of their speeds, which tends to zero (Riemann and Lebesgue).
* **`exists_ripples_moving`**, **`ripples_exist_moving`**: so there are states of the lattice that follow the moving universe, with the energy `A` beyond it, from which none has escaped; and it fades as `e^(−(t − a))`.

**Not here.** Universes whose points leave the line, with both fields `P`, `P'` moving: their equation is not linear, and the tree has no theorem that gives its solutions from their start.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.EinsteinLimit

open Set Filter MeasureTheory UpperHalfPlane RH.BilliardBound RH.GravityLaw.ManyPoints RH.GravityLaw.Root RH.GravityLaw.RootIILimit

open scoped Topology ContDiff InnerProductSpace ComplexConjugate BoundedContinuousFunction

universe u

variable {κ : Type u} {L : ℝ} {V : ℝ → ∀ n : ℕ, ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1)}

/-! ## 1. Stiffness -/

set_option maxHeartbeats 1000000 in
/-- **Stiffness of the motion**, for a wave that moves. The constant is fixed by the cut-off, the size `R` of the positions, the greatest speed `G` and the energy. -/
theorem stiff_motion (hL : 0 < L) {χ : ℂ → ℝ} {U : Set ℂ} (hχ : CutF χ U) {R G E₁ : ℝ} (hR : 0 ≤ R) (hG : 0 ≤ G) (hE₁ : 0 ≤ E₁) : ∃ C : ℝ, 0 ≤ C ∧ ∀ {T : WaveSystem κ} {wH : ℝ × ℝ → ℍ} {x : ∀ ħ, HN (ptsN ħ + 1)} {q : ∀ ħ, QN (ptsN ħ + 1)} {a b E ρ₁ : ℝ}, Fw T L a b V wH x E → a < b → 0 < ρ₁ →
    (∀ t ∈ Icc a b, ∀ θ, ∀ z : ℂ, ‖z - cw wH (t, θ)‖ ≤ ρ₁ → z ∈ U) → (∀ θ, ‖cw wH (a, θ)‖ ≤ R) → (∀ θ, ‖dt (cw wH) (a, θ)‖ ≤ G) → (∀ᶠ ħ in 𝓝[>] (0 : ℝ), embN (ptsN ħ + 1) (q ħ) = V ħ (ptsN ħ) a 0 (x ħ)) →
      (∀ᶠ ħ in 𝓝[>] (0 : ℝ), totE L ħ a (q ħ) ≤ E₁) → ∀ η : ℝ, 0 < η → ∀ᶠ ħ in 𝓝[>] (0 : ℝ), ∀ H : Core (ptsN ħ + 1), ‖cv none H‖ ≤ 1 → kinE L ħ H ≤ E₁ →
        1 / 2 * (∫ θ in (0 : ℝ)..L, pair (cw wH (a, θ)) (dt (cw wH) (a, θ)) (dt (cw wH) (a, θ))) - kinE L ħ H ≤ η + C * ‖cv none H - embN (ptsN ħ + 1) (q ħ)‖ := by
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = G + 2 * G * R := ⟨_, rfl⟩
  have hB0 : 0 ≤ B := by rw [hB]; positivity
  obtain ⟨C₁, hC₁, H1⟩ := XF_scaled hL hχ 1 0
  obtain ⟨C₂, hC₂, H2⟩ := XF_scaled hL hχ 0 1
  obtain ⟨K, hK, H3⟩ := lsq_le hχ hB0
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = √(2 * L * (E₁ + 1)) + 2 := ⟨_, rfl⟩
  have hQ0 : 0 ≤ Q := by rw [hQ]; positivity
  obtain ⟨C, hC⟩ : ∃ C : ℝ, C = 2 * ((C₁ + C₂) * B * Q) + L * K * 3 := ⟨_, rfl⟩
  have hC0 : 0 ≤ C := by rw [hC]; positivity
  refine ⟨C, hC0, fun {T wH x q a b E ρ₁} h hab hρ₁ hU hwa hv hq hE η hη => ?_⟩
  have mσ : a ∈ Icc a b := left_mem_Icc.2 hab.le
  have hw := h.path
  have hU' : ∀ t ∈ Icc a b, ∀ θ, cw wH (t, θ) ∈ U := fun t ht θ => hU t ht θ _ (by rw [sub_self, norm_zero]; exact hρ₁.le)
  obtain ⟨D, r₂, hD, hr₂, H4⟩ := fsq_near hL hw (hw.along_dt hab) hχ hU'
  obtain ⟨-, -, -, hfar⟩ := follow_prelim T hL h.flow hw h.unit h.energy h.fields
  obtain ⟨p1, p2, -⟩ := ptsN_facts
  obtain ⟨X, hX⟩ : ∃ X, X = ∫ θ in (0 : ℝ)..L, pair (cw wH (a, θ)) (dt (cw wH) (a, θ)) (dt (cw wH) (a, θ)) := ⟨_, rfl⟩
  -- functions of the core near the states
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ → ℝ, δ = fun ħ => if 0 < ħ then ħ else 1 := ⟨_, rfl⟩
  have hδ0 : ∀ ħ, 0 < δ ħ := fun ħ => by
    rw [hδ]; by_cases hh : 0 < ħ
    · simp only [if_pos hh]; exact hh
    · simp only [if_neg hh]; exact one_pos
  have hδlim : Tendsto δ (𝓝[>] 0) (𝓝 0) := by
    refine (tendsto_id.mono_left nhdsWithin_le_nhds : Tendsto (fun ħ : ℝ => ħ) (𝓝[>] 0) (𝓝 0)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ħ hħ
    rw [hδ]; exact (if_pos hħ).symm
  choose F f1 f2 f3 using fun ħ => exists_core_near (q ħ) 0 (ħ ^ 2 * dens₀ L (ptsN ħ)) 0 (hδ0 ħ)
  have eK : ∀ ħ, ħ ^ 2 * dens₀ L (ptsN ħ) * energyN (ptsN ħ + 1) 0 (toQ (F ħ)) = kinE L ħ (F ħ) := fun ħ => by rw [energyN_toQ, zero_mul, add_zero, kinE]
  have hF : Tendsto (fun ħ => ‖cv none (F ħ) - V ħ (ptsN ħ) a 0 (x ħ)‖) (𝓝[>] 0) (𝓝 0) := by
    refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) (hq.mono fun ħ hh => ?_) hδlim
    rw [← hh]; exact f1 ħ
  have hFE : ∀ᶠ ħ in 𝓝[>] (0 : ℝ), kinE L ħ (F ħ) ≤ E₁ + 1 := by
    filter_upwards [self_mem_nhdsWithin, hE, hδlim.eventually (gt_mem_nhds one_pos)] with ħ hħ h1 h4
    have hħ : 0 < ħ := hħ
    rw [totE_split hL hħ] at h1
    have b' := bonE_nonneg hL a (embN (ptsN ħ + 1) (q ħ))
    have h3 := (abs_le.1 (f2 ħ)).2
    rw [eK] at h3
    have e3 : ħ ^ 2 * dens₀ L (ptsN ħ) * energyN (ptsN ħ + 1) 0 (q ħ) = motE L ħ (q ħ) := rfl
    rw [e3] at h3; linarith
  have hJ := h.current hL hab hχ hρ₁ hU (hw.along_dt hab) hF hFE
  obtain ⟨Jf, hJf⟩ : ∃ Jf : ∀ ħ, Core (ptsN ħ + 1) → ℝ, Jf = fun ħ H => ħ * (∫ z, conj (H.1 (cz z)) * fderiv ℝ H.1 (cz z) (fun j => siteF L (ptsN ħ) χ (cw wH) (dt (cw wH)) a z j) ∂muN (ptsN ħ + 1)).im := ⟨_, rfl⟩
  have hJ : Tendsto (fun ħ => Jf ħ (F ħ)) (𝓝[>] 0) (𝓝 X) := by rw [hJf, hX]; exact hJ
  -- the square of the field on the states
  obtain ⟨r, hr0, hrlim, hfr⟩ := exists_radius (g := fun ρ ħ => if 0 < ρ then ‖indV (measurableSet_far ρ (smp' L (ptsN ħ) (cw wH) a)) (V ħ (ptsN ħ) a 0 (x ħ))‖ else 0) fun ρ hρ => by
    simp only [if_pos hρ]; exact hfar a mσ ρ hρ
  simp only [if_pos (hr0 _)] at hfr
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ → ℝ, ε = fun ħ => r ħ + 1 / ((ptsN ħ : ℝ) + 1) := ⟨_, rfl⟩
  have hεlim : Tendsto ε (𝓝[>] 0) (𝓝 0) := by rw [hε]; simpa using hrlim.add p1
  obtain ⟨f, hf⟩ : ∃ f : ℝ → ℝ, f = fun ħ => ‖indV (measurableSet_far (r ħ) (smp' L (ptsN ħ) (cw wH) a)) (cv none (F ħ))‖ := ⟨_, rfl⟩
  have hflim : Tendsto f (𝓝[>] 0) (𝓝 0) := by
    rw [hf]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun ħ => norm_indV_sub _ _ (V ħ (ptsN ħ) a 0 (x ħ))) ?_
    simpa using hF.add hfr
  obtain ⟨s, hs⟩ : ∃ s : ℝ → ℝ, s = fun ħ => ‖cv none (F ħ)‖ ^ 2 := ⟨_, rfl⟩
  have hnF : Tendsto (fun ħ => ‖cv none (F ħ)‖) (𝓝[>] 0) (𝓝 1) := by
    refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ hF)
    filter_upwards [self_mem_nhdsWithin] with ħ hħ
    rw [Real.dist_eq, ← h.unit ħ hħ, ← (V ħ (ptsN ħ) a 0).norm_map (x ħ)]
    exact abs_norm_sub_norm_le _ _
  have hslim : Tendsto s (𝓝[>] 0) (𝓝 1) := by rw [hs]; simpa using hnF.pow 2
  have hlow : Tendsto (fun ħ => 1 / 2 * X - Jf ħ (F ħ) + ((X + D * ε ħ) * s ħ + 2 * D * f ħ ^ 2) / 2 + C * δ ħ) (𝓝[>] 0) (𝓝 0) := by
    have l := ((((tendsto_const_nhds (x := 1 / 2 * X)).sub hJ)).add ((((hεlim.const_mul D).const_add X).mul hslim |>.add ((hflim.pow 2).const_mul (2 * D))).div_const 2)).add (hδlim.const_mul C)
    have e : 1 / 2 * X - X + ((X + D * 0) * 1 + 2 * D * 0 ^ 2) / 2 + C * 0 = 0 := by ring
    rwa [e] at l
  filter_upwards [self_mem_nhdsWithin, hlow.eventually (gt_mem_nhds hη), hrlim.eventually (gt_mem_nhds hr₂), hFE, p2.eventually (gt_mem_nhds one_pos), hnF.eventually (gt_mem_nhds (show (1 : ℝ) < 2 by norm_num))] with ħ hħ h1 h2 h3 h4 h5 H hH1 hHE
  have hħ : 0 < ħ := hħ
  have hħm := ptsN_mul_le hħ h4.le
  have hm : (0 : ℝ) ≤ 1 / ((ptsN ħ : ℝ) + 1) := by positivity
  have hε0 : 0 ≤ ε ħ := by rw [hε]; exact add_nonneg (hr0 ħ).le hm
  have hεe : r ħ + 1 / ((ptsN ħ : ℝ) + 1) = ε ħ := by rw [hε]
  obtain ⟨S, hS⟩ : ∃ S, S = fsq L (ptsN ħ) χ (cw wH) (dt (cw wH)) a := ⟨_, rfl⟩
  have hco : ∀ j : Fin (ptsN ħ + 1), |fA (cw wH (a, j * (L / ((ptsN ħ : ℝ) + 1)))) (dt (cw wH) (a, j * (L / ((ptsN ħ : ℝ) + 1))))| ≤ B ∧ |fB (cw wH (a, j * (L / ((ptsN ħ : ℝ) + 1)))) (dt (cw wH) (a, j * (L / ((ptsN ħ : ℝ) + 1))))| ≤ B := fun j => by
    have h6 := speed_coeffs (hw.inside a mσ (j * (L / ((ptsN ħ : ℝ) + 1)))) (hv (j * (L / ((ptsN ħ : ℝ) + 1))))
    have h7 : G + 2 * G * ‖cw wH (a, j * (L / ((ptsN ħ : ℝ) + 1)))‖ ≤ B := by rw [hB]; have := hwa (j * (L / ((ptsN ħ : ℝ) + 1))); gcongr
    exact ⟨h6.1.trans h7, h6.2.trans h7⟩
  have hSb : ∀ z, S z ≤ L * K := fun z => by
    rw [hS, fsq]
    calc _ ≤ ∑ _j : Fin (ptsN ħ + 1), L / ((ptsN ħ : ℝ) + 1) * K := Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (H3 _ _ (hco j).1 (hco j).2 (z j)) (by positivity)
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; field_simp
  have hS0 : ∀ z, 0 ≤ S z := fun z => by rw [hS]; exact fsq_nonneg hL a z
  have hSc : Continuous S := by rw [hS]; exact continuous_fsq hχ a
  have hdist : ‖cv none H - cv none (F ħ)‖ ≤ ‖cv none H - embN (ptsN ħ + 1) (q ħ)‖ + δ ħ := by
    have := norm_sub_le_norm_sub_add_norm_sub (cv none H) (embN (ptsN ħ + 1) (q ħ)) (cv none (F ħ))
    rw [norm_sub_rev (embN (ptsN ħ + 1) (q ħ))] at this
    linarith [f1 ħ]
  obtain ⟨d, hd⟩ : ∃ d, d = ‖cv none H - cv none (F ħ)‖ := ⟨_, rfl⟩
  have hd0 : 0 ≤ d := hd ▸ norm_nonneg _
  rw [← hd] at hdist
  -- the current of `H` and that of the states
  have sz : ∀ J : Core (ptsN ħ + 1), ‖cv none J‖ ≤ 2 → kinE L ħ J ≤ E₁ + 1 →
      ħ * ‖XF hχ 1 0 (fun j : Fin (ptsN ħ + 1) => fA (cw wH (a, j * (L / ((ptsN ħ : ℝ) + 1)))) (dt (cw wH) (a, j * (L / ((ptsN ħ : ℝ) + 1))))) J‖ ≤ C₁ * B * Q ∧
        ħ * ‖XF hχ 0 1 (fun j : Fin (ptsN ħ + 1) => fB (cw wH (a, j * (L / ((ptsN ħ : ℝ) + 1)))) (dt (cw wH) (a, j * (L / ((ptsN ħ : ℝ) + 1))))) J‖ ≤ C₂ * B * Q := fun J j1 j2 => by
    constructor
    · exact (H1 (ptsN ħ) ħ B (E₁ + 1) _ J hħ hħm (fun j => (hco j).1) j2).trans (mul_le_mul_of_nonneg_left (by rw [hQ]; linarith) (by positivity))
    · exact (H2 (ptsN ħ) ħ B (E₁ + 1) _ J hħ hħm (fun j => (hco j).2) j2).trans (mul_le_mul_of_nonneg_left (by rw [hQ]; linarith) (by positivity))
  have jd : Jf ħ (F ħ) - Jf ħ H ≤ 2 * ((C₁ + C₂) * B * Q) * d := by
    obtain ⟨a1, a2⟩ := sz H (by linarith) (by linarith)
    obtain ⟨a3, a4⟩ := sz (F ħ) h5.le h3
    have b1 := (Complex.abs_im_le_norm _).trans (current_diff hχ 1 0 (fun j : Fin (ptsN ħ + 1) => fA (cw wH (a, j * (L / ((ptsN ħ : ℝ) + 1)))) (dt (cw wH) (a, j * (L / ((ptsN ħ : ℝ) + 1))))) (F ħ) H)
    have b2 := (Complex.abs_im_le_norm _).trans (current_diff hχ 0 1 (fun j : Fin (ptsN ħ + 1) => fB (cw wH (a, j * (L / ((ptsN ħ : ℝ) + 1)))) (dt (cw wH) (a, j * (L / ((ptsN ħ : ℝ) + 1))))) (F ħ) H)
    rw [norm_sub_rev, ← hd] at b1 b2
    have b3 := mul_le_mul_of_nonneg_left ((le_abs_self _).trans b1) hħ.le
    have b4 := mul_le_mul_of_nonneg_left ((le_abs_self _).trans b2) hħ.le
    have c1 := mul_le_mul_of_nonneg_left (add_le_add a3 a1) hd0
    have c2 := mul_le_mul_of_nonneg_left (add_le_add a4 a2) hd0
    rw [hJf]
    simp only [(im_siteF (L := L) (w := cw wH) (u := dt (cw wH)) hχ a _).2]
    rw [Complex.sub_im] at b3 b4
    linarith
  have sd := mean_diff (F ħ) H hSc hS0 hSb
  rw [← hd] at sd
  have sd' : L * K * (d * (‖cv none H‖ + ‖cv none (F ħ)‖)) ≤ L * K * (d * 3) := by
    have : ‖cv none H‖ + ‖cv none (F ħ)‖ ≤ 3 := by linarith
    gcongr
  have b2 := kin_ge (u := dt (cw wH)) hL hχ a (C := L * K) (fun z => by rw [hS] at hSb; exact hSb z) H hħ
  have b3 := int_point_le (F ħ) (measurableSet_far (r ħ) (smp' L (ptsN ħ) (cw wH) a)) (φ := S) (a := X + D * ε ħ) (b := 0) (c := 2 * D) (by rw [hS]; exact int_fsq hL hχ a (fun z => ((H4 a mσ).2 _ z).1) (F ħ)) fun z => by
    rw [zero_mul, add_zero, hS]
    by_cases hz : z ∈ far (r ħ) (smp' L (ptsN ħ) (cw wH) a)
    · rw [indicator_of_mem hz]
      have a1 := ((H4 a mσ).2 _ z).1
      have a2 := (abs_le.1 (H4 a mσ).1).1
      rw [← hX] at a2
      have : 0 ≤ D * ε ħ := by positivity
      linarith
    · rw [indicator_of_notMem hz]
      have a1 := (abs_le.1 (((H4 a mσ).2 _ z).2 (r ħ) (hr0 ħ).le h2.le fun j => by
        by_contra hcon
        exact hz ⟨j, (not_le.1 hcon).le⟩)).2
      rw [← hX, hεe] at a1
      linarith
  have es : ‖cv none (F ħ)‖ ^ 2 = s ħ := by rw [hs]
  have ef : ‖indV (measurableSet_far (r ħ) (smp' L (ptsN ħ) (cw wH) a)) (cv none (F ħ))‖ = f ħ := by rw [hf]
  rw [es, ef, zero_mul, add_zero] at b3
  have b4 : Jf ħ H ≤ kinE L ħ H + (∫ z, S z * ‖H.1 (cz z)‖ ^ 2 ∂muN (ptsN ħ + 1)) / 2 := by rw [hJf, hS]; exact b2
  have e1 : C * d = 2 * ((C₁ + C₂) * B * Q) * d + L * K * (d * 3) := by rw [hC]; ring
  have e2 := mul_le_mul_of_nonneg_left hdist hC0
  have e3 : 0 ≤ L * K * (d * 3) := by positivity
  rw [← hX]
  linarith

/-- **Stiffness of the bonds.** `w` is the universe; the wave `wH` has the same positions at the time `a`. -/
theorem stiff_bonds (hL : 0 < L) {χ : ℂ → ℝ} {U : Set ℂ} (hχ : CutF χ U) {w : ℝ × ℝ → ℂ} {a b E₁ : ℝ} (hab : a < b) (hw : Path L a b w) (hUw : ∀ t ∈ Icc a b, ∀ θ, w (t, θ) ∈ U) (hE₁ : 0 ≤ E₁) : ∃ C : ℝ, 0 ≤ C ∧ ∀ {T : WaveSystem κ} {wH : ℝ × ℝ → ℍ} {x : ∀ ħ, HN (ptsN ħ + 1)}
    {q : ∀ ħ, QN (ptsN ħ + 1)} {E : ℝ}, Fw T L a b V wH x E → (∀ θ, cw wH (a, θ) = w (a, θ)) → (∀ᶠ ħ in 𝓝[>] (0 : ℝ), embN (ptsN ħ + 1) (q ħ) = V ħ (ptsN ħ) a 0 (x ħ)) → ∀ η : ℝ, 0 < η → ∀ᶠ ħ in 𝓝[>] (0 : ℝ), ∀ H : Core (ptsN ħ + 1), ‖cv none H‖ ≤ 1 → potE L a H ≤ E₁ →
      1 / 2 * (Real.exp (-2 * a) * ∫ θ in (0 : ℝ)..L, pair (w (a, θ)) (dθ w (a, θ)) (dθ w (a, θ))) - potE L a H ≤ η + C * ‖cv none H - embN (ptsN ħ + 1) (q ħ)‖ := by
  have aI : a ∈ Icc a b := left_mem_Icc.2 hab.le
  obtain ⟨C, r₁, hC, hr₁, H1⟩ := bond_square hL hab.le hw hχ hUw
  obtain ⟨W, hW⟩ : ∃ W, W = Real.exp (-2 * a) := ⟨_, rfl⟩
  have hW0 : 0 < W := by rw [hW]; exact Real.exp_pos _
  obtain ⟨Y, hY⟩ : ∃ Y, Y = ∫ θ in (0 : ℝ)..L, pair (w (a, θ)) (dθ w (a, θ)) (dθ w (a, θ)) := ⟨_, rfl⟩
  refine ⟨W * |Y| + 1 / 2 * W * C, by positivity, fun {T wH x q E} h hwa hq η hη => ?_⟩
  obtain ⟨-, -, -, hfar⟩ := follow_prelim T hL h.flow h.path h.unit h.energy h.fields
  obtain ⟨p1, -, p3⟩ := ptsN_facts
  obtain ⟨r, hr0, hrlim, hfr⟩ := exists_radius (g := fun ρ ħ => if 0 < ρ then ‖indV (measurableSet_far ρ (smp' L (ptsN ħ) (cw wH) a)) (V ħ (ptsN ħ) a 0 (x ħ))‖ else 0) fun ρ hρ => by
    simp only [if_pos hρ]; exact hfar a aI ρ hρ
  simp only [if_pos (hr0 _)] at hfr
  have esm : ∀ n : ℕ, smp' L n (cw wH) a = smp' L n w a := fun n => funext fun j => hwa _
  simp only [esm] at hfr
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ → ℝ, ε = fun ħ => r ħ + 1 / ((ptsN ħ : ℝ) + 1) := ⟨_, rfl⟩
  have hεlim : Tendsto ε (𝓝[>] 0) (𝓝 0) := by rw [hε]; simpa using hrlim.add p1
  have hlim : Tendsto (fun ħ => 1 / 2 * W * C * ε ħ + 1 / 2 * C * E₁ * ε ħ + 1 / 2 * W * C * ‖indV (measurableSet_far (r ħ) (smp' L (ptsN ħ) w a)) (V ħ (ptsN ħ) a 0 (x ħ))‖) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((hεlim.const_mul (1 / 2 * W * C)).add (hεlim.const_mul (1 / 2 * C * E₁))).add (hfr.const_mul (1 / 2 * W * C))
  filter_upwards [self_mem_nhdsWithin, hq, p3, hrlim.eventually (gt_mem_nhds hr₁), hlim.eventually (gt_mem_nhds hη)] with ħ hħ h1 hn h2 h3 H hH1 hHE
  have hħ : 0 < ħ := hħ
  have hε0 : 0 ≤ ε ħ := by rw [hε]; exact add_nonneg (hr0 ħ).le (by positivity)
  obtain ⟨d, hd⟩ : ∃ d, d = ‖cv none H - embN (ptsN ħ + 1) (q ħ)‖ := ⟨_, rfl⟩
  have hAm := measurableSet_far (r ħ) (smp' L (ptsN ħ) w a)
  have b1 := int_point_le H hAm (φ := fun _ => Y) (a := C * ε ħ) (b := 2 * dens₀ L (ptsN ħ) + C * ε ħ * dens₀ L (ptsN ħ)) (c := C) ((int_F H).const_mul Y) fun z => by
    have a1 := H1 a aI (ptsN ħ) z (r ħ) hn (hr0 ħ).le h2.le
    have a2 := bsq_nonneg (χ := χ) (w := w) hL (ptsN ħ) a z
    rw [← hY, show r ħ + 1 / ((ptsN ħ : ℝ) + 1) = ε ħ by rw [hε]] at a1
    refine le_trans ?_ (le_of_eq (by ring : 2 * (dens₀ L (ptsN ħ) * coupling z) + C * ε ħ * (1 + dens₀ L (ptsN ħ) * coupling z) + C * (far (r ħ) (smp' L (ptsN ħ) w a)).indicator (fun _ => 1) z = _))
    linarith
  rw [integral_const_mul, ← norm_F_sq] at b1
  have hu : ‖embN (ptsN ħ + 1) (q ħ)‖ = 1 := by rw [h1, LinearIsometryEquiv.norm_map, h.unit ħ hħ]
  have b2 : 1 - ‖cv none H‖ ^ 2 ≤ 2 * d := one_sub_sq_le hH1 hu (by rw [hd]) le_rfl
  have b3 : ‖cv none H‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) hH1
  have b4 : ‖indV hAm (cv none H)‖ ^ 2 ≤ d + ‖indV hAm (V ħ (ptsN ħ) a 0 (x ħ))‖ := by
    have c1 := norm_indV_sub hAm (cv none H) (V ħ (ptsN ħ) a 0 (x ħ))
    rw [← h1, ← hd] at c1
    have c2 := (norm_ind_le hAm (cv none H)).trans hH1
    rw [← h1]
    nlinarith [norm_nonneg (indV hAm (cv none H))]
  have b5 : potE L a H = W * (dens₀ L (ptsN ħ) * ∫ z, coupling z * ‖H.1 (cz z)‖ ^ 2 ∂muN (ptsN ħ + 1)) := by rw [potE, hW]; ring
  have b6 := mul_le_mul_of_nonneg_left b1 (show 0 ≤ 1 / 2 * W by positivity)
  have b7 : 1 / 2 * W * (C * ε ħ * ‖cv none H‖ ^ 2) ≤ 1 / 2 * W * C * ε ħ := by
    have := mul_le_mul_of_nonneg_left b3 (show 0 ≤ 1 / 2 * W * (C * ε ħ) by positivity)
    linarith
  have b8 : 1 / 2 * C * ε ħ * potE L a H ≤ 1 / 2 * C * E₁ * ε ħ := by
    have := mul_le_mul_of_nonneg_left hHE (show 0 ≤ 1 / 2 * C * ε ħ by positivity)
    linarith
  have b9 := mul_le_mul_of_nonneg_left b4 (show 0 ≤ 1 / 2 * W * C by positivity)
  have b10 : 1 / 2 * W * Y * (1 - ‖cv none H‖ ^ 2) ≤ W * |Y| * d := by
    have c1 : Y * (1 - ‖cv none H‖ ^ 2) ≤ |Y| * (2 * d) := mul_le_mul (le_abs_self Y) b2 (by linarith) (abs_nonneg Y)
    have := mul_le_mul_of_nonneg_left c1 (show 0 ≤ 1 / 2 * W by positivity)
    linarith
  have e1 : 1 / 2 * W * (C * ε ħ * ‖cv none H‖ ^ 2 + (2 * dens₀ L (ptsN ħ) + C * ε ħ * dens₀ L (ptsN ħ)) * (∫ z, coupling z * ‖H.1 (cz z)‖ ^ 2 ∂muN (ptsN ħ + 1)) + C * ‖indV hAm (cv none H)‖ ^ 2) =
      1 / 2 * W * (C * ε ħ * ‖cv none H‖ ^ 2) + potE L a H + 1 / 2 * C * ε ħ * potE L a H + 1 / 2 * W * C * ‖indV hAm (cv none H)‖ ^ 2 := by rw [b5]; ring
  rw [e1] at b6
  rw [← hY, ← hW, ← hd]
  linarith

/-- States for which every near function of the core has nearly their energy lose none: with the bonds. -/
theorem tight_of_stiff_bonds (hL : 0 < L) {T : WaveSystem κ} (hV : ∀ ħ, 0 < ħ → ∀ n, IsLatticeFlow T L (gRen (fun _ _ => 1) ħ) (cCl ħ) n (V ħ n)) {q : ∀ ħ, QN (ptsN ħ + 1)} {a C E₁ : ℝ} (hC : 0 ≤ C) (hE₁ : 0 ≤ E₁) {ε : ℝ → ℝ} (hε : Tendsto ε (𝓝[>] 0) (𝓝 0))
    (hq : ∀ᶠ ħ in 𝓝[>] (0 : ℝ), ‖embN (ptsN ħ + 1) (q ħ)‖ = 1 ∧ totE L ħ a (q ħ) + 1 ≤ E₁)
    (hs : ∀ᶠ ħ in 𝓝[>] (0 : ℝ), ∀ H : Core (ptsN ħ + 1), ‖cv none H‖ ≤ 1 → kinE L ħ H + potE L a H ≤ E₁ → totE L ħ a (q ħ) - (kinE L ħ H + potE L a H) ≤ ε ħ + C * ‖cv none H - embN (ptsN ħ + 1) (q ħ)‖) : Tight L a q := by
  intro δ hδ
  obtain ⟨c, hc0, hc1, hcδ⟩ : ∃ c : ℝ, 0 < c ∧ c ≤ 1 / 2 ∧ c * (C + 2) ≤ δ / 2 := by
    refine ⟨min (1 / 2) (δ / (2 * (C + 2))), by positivity, min_le_left _ _, ?_⟩
    calc _ ≤ δ / (2 * (C + 2)) * (C + 2) := mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
      _ = _ := by field_simp
  have hk : 0 < c ^ 2 := by positivity
  have hsk : √(c ^ 2) = c := Real.sqrt_sq hc0.le
  obtain ⟨Λ, hΛ, hslow⟩ := exists_slow.{u} hE₁ hk
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = √(c ^ 2 * Λ) := ⟨_, rfl⟩
  have hP0 : 0 ≤ P := hP ▸ Real.sqrt_nonneg _
  obtain ⟨-, -, p3⟩ := ptsN_facts
  have hħ0 : Tendsto (fun ħ : ℝ => ħ) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hlim : Tendsto (fun ħ => ε ħ + C * (c + ħ) + 2 * (c ^ 2 + ħ * (P + 2) + ħ)) (𝓝[>] 0) (𝓝 (0 + C * (c + 0) + 2 * (c ^ 2 + 0 * (P + 2) + 0))) :=
    (hε.add ((hħ0.const_add c).const_mul C)).add ((((hħ0.mul_const (P + 2)).const_add (c ^ 2)).add hħ0).const_mul 2)
  have hlt : 0 + C * (c + 0) + 2 * (c ^ 2 + 0 * (P + 2) + 0) < δ := by nlinarith
  refine ⟨P + 2, by positivity, ?_⟩
  have hsm : Tendsto (fun ħ => ħ * (P + 2) + ħ) (𝓝[>] 0) (𝓝 0) := by simpa using (hħ0.mul_const (P + 2)).add hħ0
  filter_upwards [self_mem_nhdsWithin, hq, hs, p3, hlim.eventually (gt_mem_nhds hlt), hħ0.eventually (gt_mem_nhds one_pos), hsm.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 4 by norm_num))] with ħ hħ hq hs hn hf hħ1 hsm1
  have hħ : 0 < ħ := hħ
  -- a slow curve that starts here, over no time
  obtain ⟨μ, hμ, F, F', hS⟩ := hslow T hL hħ hn (le_refl a) (hV ħ hħ (ptsN ħ)) (q ħ) hq.1.le (by have := hq.2; rw [totE] at this; linarith) ħ hħ
  have mA : a ∈ Icc a a := ⟨le_rfl, le_rfl⟩
  rw [sub_self, mul_zero, Real.sqrt_zero, mul_zero, mul_zero] at hS
  have hμ0 : 0 < μ := by linarith [hμ.1]
  have hnear := hS.near a mA
  rw [(hV ħ hħ (ptsN ħ)).refl] at hnear
  have hnear : ‖cv none (F a) - embN (ptsN ħ + 1) (q ħ)‖ ≤ √(c ^ 2 / μ) + ħ := hnear
  have hham := (hS.snap hL hħ mA (fun _ => 0) 1 le_rfl).ham
  have hkin := (hS.snap hL hħ mA (fun _ => 0) 1 le_rfl).kin
  have b1 : √(c ^ 2 / μ) ≤ c := by rw [← hsk]; exact Real.sqrt_le_sqrt (by rw [hsk]; exact div_le_self hk.le hμ.1)
  have b2 : √(c ^ 2 * μ) ≤ P := by rw [hP]; exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hμ.2 hk.le)
  have b3 : √(c ^ 2 / μ) * √(c ^ 2 * μ) = c ^ 2 := by
    rw [← Real.sqrt_mul (by positivity), show c ^ 2 / μ * (c ^ 2 * μ) = c ^ 2 * c ^ 2 by field_simp, Real.sqrt_mul_self hk.le]
  have b4 := Real.sqrt_nonneg (c ^ 2 / μ)
  have b5 := Real.sqrt_nonneg (c ^ 2 * μ)
  refine ⟨F a, hham.trans (by linarith), ?_⟩
  have last := rest_le hL hħ a (q ħ) (F a) hham hnear
  have hpot := potE_nonneg hL a (F a)
  have h3 : (√(c ^ 2 / μ) + ħ) * (√(c ^ 2 * μ) + 0 + ħ) ≤ c ^ 2 + ħ * (P + 2) + ħ := by
    have e1 : (√(c ^ 2 / μ) + ħ) * (√(c ^ 2 * μ) + 0 + ħ) = √(c ^ 2 / μ) * √(c ^ 2 * μ) + ħ * √(c ^ 2 * μ) + (√(c ^ 2 / μ) + ħ) * ħ := by ring
    have a1 := mul_le_mul_of_nonneg_left b2 hħ.le
    have a2 : (√(c ^ 2 / μ) + ħ) * ħ ≤ 2 * ħ := mul_le_mul_of_nonneg_right (by linarith) hħ.le
    rw [e1, b3]; linarith
  have hkin' : kinE L ħ (F a) + potE L a (F a) ≤ E₁ := by
    have h1 := (hS.compare hL hħ hn le_rfl hħ.le mA (q := q ħ) (by rw [(hV ħ hħ (ptsN ħ)).refl]; rfl)).1
    have hc2 : c ^ 2 ≤ 1 / 4 := by nlinarith
    linarith [hq.2]
  have h2 := hs (F a) (hS.unit a mA) hkin'
  have h4 := mul_le_mul_of_nonneg_left (hnear.trans (add_le_add_left b1 ħ)) hC
  linarith

/-! ## 2. Exact ripples on a moving universe -/

/-- The overlap of a fixed speed with a fast wave tends to zero. -/
theorem overlap {L : ℝ} (hL : 0 < L) {u : ℝ → ℝ} (hu : Continuous u) : Tendsto (fun k : ℕ => ∫ θ in (0 : ℝ)..L, u θ * Real.cos (2 * Real.pi * (k + 1 : ℕ) / L * θ)) atTop (𝓝 0) := by
  have h1 := Real.tendsto_integral_exp_smul_cocompact (E := ℂ) ((Ioc 0 L).indicator fun θ => (u θ : ℂ))
  have h2 : Tendsto (fun k : ℕ => ((k + 1 : ℕ) : ℝ) / L) atTop (cocompact ℝ) := by
    refine Tendsto.mono_right ?_ atTop_le_cocompact
    exact (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)).atTop_div_const hL
  have h3 := (Complex.continuous_re.tendsto _).comp (h1.comp h2)
  rw [Complex.zero_re] at h3
  refine h3.congr fun k => ?_
  simp only [Function.comp_apply]
  have e1 : ∀ v : ℝ, Real.fourierChar (-(v * (((k + 1 : ℕ) : ℝ) / L))) • (Ioc 0 L).indicator (fun θ => (u θ : ℂ)) v = (Ioc 0 L).indicator (fun v => Complex.exp (((-(2 * Real.pi * (k + 1 : ℕ) / L * v) : ℝ) : ℂ) * Complex.I) * (u v : ℂ)) v := fun v => by
    by_cases hv : v ∈ Ioc 0 L
    · rw [indicator_of_mem hv, indicator_of_mem hv, Circle.smul_def, Real.fourierChar_apply, smul_eq_mul]
      congr 2; push_cast; ring
    · rw [indicator_of_notMem hv, indicator_of_notMem hv, smul_zero]
  have ci : Continuous fun v : ℝ => Complex.exp (((-(2 * Real.pi * (k + 1 : ℕ) / L * v) : ℝ) : ℂ) * Complex.I) * (u v : ℂ) := by fun_prop
  rw [integral_congr_ae (ae_of_all _ e1), integral_indicator measurableSet_Ioc, ← intervalIntegral.integral_of_le hL.le]
  have h4 := Complex.reCLM.intervalIntegral_comp_comm (μ := volume) (ci.intervalIntegrable 0 L)
  rw [← Complex.reCLM_apply, ← h4]
  refine intervalIntegral.integral_congr fun v _ => ?_
  show (Complex.exp _ * (u v : ℂ)).re = _
  rw [Complex.re_mul_ofReal, Complex.exp_ofReal_mul_I_re, Real.cos_neg]; ring

theorem Pol.cont_t {L T0 : ℝ} {P Pt Ph Ptt Phh : ℝ → ℝ → ℝ} (h : Pol L T0 P Pt Ph Ptt Phh) {t : ℝ} (ht : T0 < t) : Continuous (Pt t) := by
  have h1 : Continuous fun θ => fderiv ℝ (fun r : ℝ × ℝ => P r.1 r.2) (t, θ) (1, 0) := continuous_iff_continuousAt.2 fun θ =>
    (((h.smooth (t, θ) ht).fderiv_right (m := 2) (by norm_num)).clm_apply contDiffAt_const).continuousAt.comp (f := fun θ : ℝ => (t, θ)) (by fun_prop)
  refine h1.congr fun θ => ?_
  have a : HasDerivAt (fun s : ℝ => (s, θ)) ((1 : ℝ), (0 : ℝ)) t := (hasDerivAt_id t).prodMk (hasDerivAt_const t θ)
  have b : HasFDerivAt (fun r : ℝ × ℝ => P r.1 r.2) (fderiv ℝ (fun r : ℝ × ℝ => P r.1 r.2) (t, θ)) (t, θ) := ((h.smooth (t, θ) ht).differentiableAt (by norm_num)).hasFDerivAt
  have c : HasDerivAt (fun s => P s θ) (fderiv ℝ (fun r : ℝ × ℝ => P r.1 r.2) (t, θ) (1, 0)) t := HasFDerivAt.comp_hasDerivAt (f := fun s : ℝ => (s, θ)) t b a
  exact c.unique (h.d1 t θ ht)

theorem Pol.cont_h {L T0 : ℝ} {P Pt Ph Ptt Phh : ℝ → ℝ → ℝ} (h : Pol L T0 P Pt Ph Ptt Phh) {t : ℝ} (ht : T0 < t) : Continuous (Ph t) :=
  continuous_iff_continuousAt.2 fun θ => (h.h2 t θ ht).continuousAt

/-- **Exact ripples of a given energy, as low as we like, on a moving universe.** -/
theorem moving_wave {L T0 : ℝ} (hL : 0 < L) {P Pt Ph Ptt Phh : ℝ → ℝ → ℝ} (h : Pol L T0 P Pt Ph Ptt Phh) {a b R A η : ℝ} (h0 : T0 < a) (hab : a ≤ b) (hR : 0 ≤ R) (hP : ∀ t ∈ Icc a b, ∀ θ, Real.exp (P t θ) ≤ R) (hA : 0 ≤ A) (hη : 0 < η) :
    ∃ Q : ℝ → ℝ → ℝ, IsWave L (max T0 (a - 1)) (pol Q) ∧ (∀ t ∈ Icc a b, ∀ θ, ‖pol Q (t, θ) - pol P (t, θ)‖ ≤ η) ∧ |waveE L (pol Q) a - (waveE L (pol P) a + A)| ≤ η ∧ (∀ θ, pol Q (a, θ) = pol P (a, θ)) ∧
      (∀ θ, ‖dt (pol Q) (a, θ)‖ ≤ ‖dt (pol P) (a, θ)‖ + R * √(4 * A / L)) ∧
        waveE L (pol Q) a = 1 / 2 * (∫ θ in (0 : ℝ)..L, pair (pol Q (a, θ)) (dt (pol Q) (a, θ)) (dt (pol Q) (a, θ))) + 1 / 2 * (Real.exp (-2 * a) * ∫ θ in (0 : ℝ)..L, pair (pol P (a, θ)) (dθ (pol P) (a, θ)) (dθ (pol P) (a, θ))) := by
  obtain ⟨α, hα⟩ : ∃ α : ℝ, α = √(4 * A / L) := ⟨_, rfl⟩
  have hα0 : 0 ≤ α := hα ▸ Real.sqrt_nonneg _
  have hα2 : α ^ 2 = 4 * A / L := by rw [hα]; exact Real.sq_sqrt (by positivity)
  obtain ⟨ε, hε0, hε1, hεη⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ R * (2 * ε) ≤ η := by
    refine ⟨min 1 (η / (2 * (R + 1))), by positivity, min_le_left _ _, ?_⟩
    have h1 : R * (2 * (η / (2 * (R + 1)))) = η * (R / (R + 1)) := by field_simp
    have h2 : R / (R + 1) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
    calc _ ≤ R * (2 * (η / (2 * (R + 1)))) := by gcongr; exact min_le_right _ _
      _ ≤ η := by rw [h1]; exact mul_le_of_le_one_right hη.le h2
  have hpi := Real.pi_pos
  obtain ⟨k₀, hk₀⟩ := exists_nat_ge (α * Real.exp b * L / (2 * Real.pi * ε))
  have hov := ((overlap hL (h.cont_t h0)).const_mul α).abs
  rw [mul_zero, abs_zero] at hov
  obtain ⟨k, hk, hkη⟩ := ((eventually_ge_atTop k₀).and (hov.eventually (gt_mem_nhds hη))).exists
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = 2 * Real.pi * (k + 1 : ℕ) / L := ⟨_, rfl⟩
  have hκ0 : 0 < κ := by rw [hκ]; positivity
  have hsmall : α * Real.exp b / κ ≤ ε := by
    have hk' : (k₀ : ℝ) ≤ k := by exact_mod_cast hk
    rw [div_le_iff₀ (by positivity)] at hk₀
    rw [div_le_iff₀ hκ0, hκ, mul_div_assoc', le_div_iff₀ hL]
    push_cast
    have h1 : 0 < ε * (2 * Real.pi) := by positivity
    nlinarith
  obtain ⟨f, g, f0, g0, hf⟩ := exists_mode κ a α
  have hQ := h.ripple (k := k + 1) hL hκ hf
  have hT : max T0 (a - 1) < a := max_lt h0 (by linarith)
  have hat : ∀ θ, pol (fun t θ => P t θ + f t * Real.cos (κ * θ)) (a, θ) = pol P (a, θ) := fun θ => by simp [pol, f0]
  have hpp : ∀ θ, pair (pol (fun t θ => P t θ + f t * Real.cos (κ * θ)) (a, θ)) (dt (pol fun t θ => P t θ + f t * Real.cos (κ * θ)) (a, θ)) (dt (pol fun t θ => P t θ + f t * Real.cos (κ * θ)) (a, θ)) = (Pt a θ + α * Real.cos (κ * θ)) ^ 2 := fun θ => by rw [(hQ.pairs hT θ).1, g0]
  have cPt := h.cont_t h0
  have cPh := h.cont_h h0
  have cc : Continuous fun θ => Real.cos (κ * θ) := by fun_prop
  have i1 : IntervalIntegrable (fun θ => (Pt a θ + α * Real.cos (κ * θ)) ^ 2) volume 0 L := ((cPt.add (continuous_const.mul cc)).pow 2).intervalIntegrable _ _
  have i2 : IntervalIntegrable (fun θ => Real.exp (-2 * a) * Ph a θ ^ 2) volume 0 L := (continuous_const.mul (cPh.pow 2)).intervalIntegrable _ _
  have eE : waveE L (pol fun t θ => P t θ + f t * Real.cos (κ * θ)) a = 1 / 2 * (∫ θ in (0 : ℝ)..L, (Pt a θ + α * Real.cos (κ * θ)) ^ 2) + 1 / 2 * ∫ θ in (0 : ℝ)..L, Real.exp (-2 * a) * Ph a θ ^ 2 := by
    rw [hQ.energy hT, ← mul_add, ← intervalIntegral.integral_add i1 i2]
    congr 1
    refine intervalIntegral.integral_congr fun θ _ => ?_
    simp only [f0, g0, zero_mul, add_zero]
  refine ⟨fun t θ => P t θ + f t * Real.cos (κ * θ), hQ.wave, fun t ht θ => ?_, ?_, hat, fun θ => ?_, ?_⟩
  · have h1 := mode_small hf hκ0 f0 g0 ht.1
    rw [abs_of_nonneg hα0] at h1
    have h2 : |f t * Real.cos (κ * θ)| ≤ ε := by
      rw [abs_mul]
      calc _ ≤ α * Real.exp t / κ * 1 := mul_le_mul h1 (Real.abs_cos_le_one _) (abs_nonneg _) (by positivity)
        _ ≤ α * Real.exp b / κ := by rw [mul_one]; exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ht.2) hα0) hκ0.le
        _ ≤ ε := hsmall
    have h3 := Real.abs_exp_sub_one_le (h2.trans hε1)
    have e : pol (fun t θ => P t θ + f t * Real.cos (κ * θ)) (t, θ) - pol P (t, θ) = ((Real.exp (P t θ) * (Real.exp (f t * Real.cos (κ * θ)) - 1) : ℝ) : ℂ) * Complex.I := by
      simp only [pol, Real.exp_add]; push_cast; ring
    rw [e, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact (mul_le_mul (hP t ht θ) (h3.trans (mul_le_mul_of_nonneg_left h2 two_pos.le)) (abs_nonneg _) hR).trans hεη
  · have i3 : IntervalIntegrable (fun θ => Pt a θ ^ 2) volume 0 L := (cPt.pow 2).intervalIntegrable _ _
    have i4 : IntervalIntegrable (fun θ => 2 * α * (Pt a θ * Real.cos (κ * θ))) volume 0 L := (continuous_const.mul (cPt.mul cc)).intervalIntegrable _ _
    have i5 : IntervalIntegrable (fun θ => α ^ 2 * Real.cos (κ * θ) ^ 2) volume 0 L := (continuous_const.mul (cc.pow 2)).intervalIntegrable _ _
    have e1 : (∫ θ in (0 : ℝ)..L, (Pt a θ + α * Real.cos (κ * θ)) ^ 2) = (∫ θ in (0 : ℝ)..L, Pt a θ ^ 2) + 2 * α * (∫ θ in (0 : ℝ)..L, Pt a θ * Real.cos (κ * θ)) + α ^ 2 * (L / 2) := by
      rw [← int_cos_sq hL k, ← hκ, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add i3 i4, ← intervalIntegral.integral_add (i3.add i4) i5]
      exact intervalIntegral.integral_congr fun θ _ => by ring
    have e2 : waveE L (pol P) a = 1 / 2 * (∫ θ in (0 : ℝ)..L, Pt a θ ^ 2) + 1 / 2 * ∫ θ in (0 : ℝ)..L, Real.exp (-2 * a) * Ph a θ ^ 2 := by
      rw [h.energy h0, ← mul_add, ← intervalIntegral.integral_add i3 i2]
    have e3 : α ^ 2 * (L / 2) = 2 * A := by rw [hα2]; field_simp; ring
    rw [eE, e1, e2, e3]
    refine le_trans (le_of_eq ?_) hkη.le
    rw [hκ]; congr 1; ring
  · have e : dt (pol fun t θ => P t θ + f t * Real.cos (κ * θ)) (a, θ) = dt (pol P) (a, θ) + ((Real.exp (P a θ) * (α * Real.cos (κ * θ)) : ℝ) : ℂ) * Complex.I := by
      rw [hQ.dtZ hT, h.dtZ h0, f0, g0, zero_mul, add_zero]; push_cast; ring
    rw [e, ← hα]
    refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), abs_mul, abs_of_nonneg hα0]
    exact mul_le_mul (hP a (left_mem_Icc.2 hab) θ) (mul_le_of_le_one_right hα0 (Real.abs_cos_le_one _)) (by positivity) hR
  · rw [eE, intervalIntegral.integral_const_mul]
    congr 2
    · exact (intervalIntegral.integral_congr fun θ _ => hpp θ).symm
    · congr 1
      exact (intervalIntegral.integral_congr fun θ _ => (h.pairs h0 θ).2).symm

/-! ## 3. Ripples exist on it -/

set_option maxHeartbeats 1000000 in
/-- **Ripples on a moving universe**, as states of the quantum lattice from which no energy has escaped. -/
theorem exists_ripples_moving (T : WaveSystem κ) (hL : 0 < L) (hV : ∀ ħ, 0 < ħ → ∀ n, IsLatticeFlow T L (gRen (fun _ _ => 1) ħ) (cCl ħ) n (V ħ n)) {T0 : ℝ} {P Pt Ph Ptt Phh : ℝ → ℝ → ℝ} (hP : Pol L T0 P Pt Ph Ptt Phh) {a b A : ℝ} (h0 : T0 < a) (hab : a < b)
    (hin : ∀ t ∈ Icc a b, ∀ θ, 0 < P t θ) (hA : 0 ≤ A) :
    ∃ (x : ∀ ħ, HN (ptsN ħ + 1)) (q : ∀ ħ, ℝ → QN (ptsN ħ + 1)) (E : ℝ), Fw T L a b V (polH P) x E ∧ (∀ᶠ ħ in 𝓝[>] (0 : ℝ), ∀ t, embN (ptsN ħ + 1) (q ħ t) = V ħ (ptsN ħ) t 0 (x ħ)) ∧ (Tight L a fun ħ => q ħ a) ∧
      Tendsto (fun ħ => exE L ħ (cw (polH P)) a (q ħ a)) (𝓝[>] 0) (𝓝 A) := by
  have hW : IsWave L T0 (cw (polH P)) := hP.wave
  have mσ : a ∈ Icc a b := left_mem_Icc.2 hab.le
  have hinT : ∀ t ∈ Icc a b, ∀ θ, cw (polH P) (t, θ) ∈ tileC := fun t ht θ => pol_mem (hin t ht θ)
  have hpath : Path L a b (cw (polH P)) := ⟨fun r hr => (hW.smooth r (h0.trans_le hr.1)).of_le (by norm_num), fun t ht θ => hW.per t θ (h0.trans_le ht.1), hinT⟩
  obtain ⟨χ, U, ρ₁, hχ, hρ₁, hU⟩ := hpath.exists_cut hL
  have hUw : ∀ t ∈ Icc a b, ∀ θ, cw (polH P) (t, θ) ∈ U := fun t ht θ => hU t ht θ _ (by rw [sub_self, norm_zero]; exact hρ₁.le)
  obtain ⟨R, M, ρ₂, hR0, -, hρ₂, hR⟩ := hpath.exists_bounds hL isOpen_tileC hinT
  obtain ⟨G₀, hG₀, hb⟩ := Along.bounds hL hpath (hpath.along_dt hab) (hpath.along_dt hab)
  have hPR : ∀ t ∈ Icc a b, ∀ θ, Real.exp (P t θ) ≤ R := fun t ht θ => by
    have h1 := (le_abs_self _).trans (Complex.abs_im_le_norm (cw (polH P) (t, θ)))
    have h2 : (cw (polH P) (t, θ)).im = Real.exp (P t θ) := pol_im P (t, θ)
    rw [h2] at h1
    exact h1.trans (hR t ht θ).1
  obtain ⟨G, hG⟩ : ∃ G : ℝ, G = (G₀ + G₀ * R) + R * √(4 * A / L) := ⟨_, rfl⟩
  have hG0 : 0 ≤ G := by rw [hG]; positivity
  have hdt : ∀ θ, ‖dt (pol P) (a, θ)‖ ≤ G₀ + G₀ * R := fun θ => by
    have h1 : ((fA (cw (polH P) (a, θ)) (dt (cw (polH P)) (a, θ)) : ℝ) : ℂ) + ((fB (cw (polH P) (a, θ)) (dt (cw (polH P)) (a, θ)) : ℝ) : ℂ) * cw (polH P) (a, θ) = dt (cw (polH P)) (a, θ) := motF_fld (hpath.im_pos mσ θ).ne' _
    show ‖dt (cw (polH P)) (a, θ)‖ ≤ _
    rw [← h1]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_real, Complex.norm_real]
    exact add_le_add ((hb a mσ).1.1 θ) (mul_le_mul ((hb a mσ).2.1.1 θ) (hR a mσ θ).1 (norm_nonneg _) hG₀)
  obtain ⟨E₀, hE₀⟩ : ∃ E₀ : ℝ, E₀ = waveE L (cw (polH P)) a := ⟨_, rfl⟩
  have hE₀0 : 0 ≤ E₀ := by
    rw [hE₀, show waveE L (cw (polH P)) a = waveE L (pol P) a from rfl, hP.energy h0]
    exact mul_nonneg (by norm_num) (intervalIntegral.integral_nonneg hL.le fun θ _ => by positivity)
  obtain ⟨C₁, hC₁, hst₁⟩ := stiff_motion (V := V) hL hχ hR0 hG0 (show 0 ≤ E₀ + A + 3 by linarith)
  obtain ⟨C₂, hC₂, hst₂⟩ := stiff_bonds (V := V) hL hχ hab hpath hUw (show 0 ≤ E₀ + A + 3 by linarith)
  -- states for each accuracy
  obtain ⟨m, hm, hmP⟩ := diagonal_nat (P := fun _ k ħ => ∃ x : HN (ptsN ħ + 1), ‖x‖ = 1 ∧ (∀ t ∈ Icc a b, ‖indV (measurableSet_far (1 / ((k : ℝ) + 1)) (smp L (ptsN ħ) (cw (polH P)) t)) (V ħ (ptsN ħ) t 0 x)‖ ≤ 1 / ((k : ℝ) + 1)) ∧
      ∃ q : QN (ptsN ħ + 1), embN (ptsN ħ + 1) q = V ħ (ptsN ħ) a 0 x ∧ |totE L ħ a q - (E₀ + A)| ≤ 1 / ((k : ℝ) + 1) ∧ ∀ H : Core (ptsN ħ + 1), ‖cv none H‖ ≤ 1 → kinE L ħ H + potE L a H ≤ E₀ + A + 3 →
        totE L ħ a q - (kinE L ħ H + potE L a H) ≤ 1 / ((k : ℝ) + 1) + (C₁ + C₂) * ‖cv none H - embN (ptsN ħ + 1) q‖) fun _ => ⟨0, fun k _ => by
    obtain ⟨e, he⟩ : ∃ e : ℝ, e = 1 / ((k : ℝ) + 1) := ⟨_, rfl⟩
    have he0 : 0 < e := by rw [he]; positivity
    have he1 : e ≤ 1 := by rw [he]; exact (div_le_one (by positivity)).2 (by linarith [Nat.cast_nonneg (α := ℝ) k])
    rw [← he]
    obtain ⟨Q, hZ, hnear, hZE, hZa, hZv, hZs⟩ := moving_wave hL hP h0 hab.le hR0 hPR hA (show 0 < min (ρ₁ / 2) (min ρ₂ (e / 2)) by positivity)
    have hZE' : |waveE L (pol Q) a - (E₀ + A)| ≤ e / 2 := by rw [hE₀]; exact hZE.trans ((min_le_right _ _).trans (min_le_right _ _))
    have hT' : max T0 (a - 1) < a := max_lt h0 (by linarith)
    have hinZ : ∀ t ∈ Icc a b, ∀ θ, cw (polH Q) (t, θ) ∈ tileC := fun t ht θ => (hR t ht θ).2.2 _ ((hnear t ht θ).trans ((min_le_right _ _).trans (min_le_left _ _)))
    obtain ⟨x, q, hFw, hq, hlim, hfar⟩ := wave_states T hL hV (wH := polH Q) hZ hT' hab hinZ
    have hlim : Tendsto (fun ħ => totE L ħ a (q ħ a)) (𝓝[>] 0) (𝓝 (waveE L (pol Q) a)) := hlim
    have hqa : ∀ᶠ ħ in 𝓝[>] (0 : ℝ), embN (ptsN ħ + 1) (q ħ a) = V ħ (ptsN ħ) a 0 (x ħ) := hq.mono fun ħ h => h a
    have hs₁ := hst₁ (q := fun ħ => q ħ a) (ρ₁ := ρ₁ / 2) hFw hab (by positivity) (fun t ht θ z hz => hU t ht θ z (by
      have h1 := norm_sub_le_norm_sub_add_norm_sub z (cw (polH Q) (t, θ)) (cw (polH P) (t, θ))
      have h2 : ‖cw (polH Q) (t, θ) - cw (polH P) (t, θ)‖ ≤ ρ₁ / 2 := (hnear t ht θ).trans (min_le_left _ _)
      linarith)) (fun θ => by rw [show cw (polH Q) (a, θ) = cw (polH P) (a, θ) from hZa θ]; exact (hR a mσ θ).1) (fun θ => (hZv θ).trans (by rw [hG]; linarith [hdt θ])) hqa
      (by filter_upwards [hlim.eventually (gt_mem_nhds (show waveE L (pol Q) a < E₀ + A + 3 by linarith [(abs_le.1 hZE').2]))] with ħ h1 using h1.le) (e / 8) (by positivity)
    have hs₂ := hst₂ (q := fun ħ => q ħ a) hFw hZa hqa (e / 8) (by positivity)
    filter_upwards [self_mem_nhdsWithin, hq, hs₁, hs₂, hfar (e / 2) (by positivity), hlim.eventually (Metric.ball_mem_nhds _ (show 0 < e / 4 by positivity))] with ħ hħ h1 h2 h2' h3 h4
    have h4 : |totE L ħ a (q ħ a) - waveE L (pol Q) a| < e / 4 := h4
    refine ⟨x ħ, hFw.unit ħ hħ, fun t ht => ?_, q ħ a, h1 a, ?_, fun H hH1 hHE => ?_⟩
    · refine ((norm_indV_mono _ (measurableSet_far (e / 2) (smp L (ptsN ħ) (cw (polH Q)) t)) ?_ _).trans (h3 t ht)).trans (by linarith)
      rintro z ⟨j, hj⟩
      refine ⟨j, ?_⟩
      have h5 := (hnear t ht (j * (L / ((ptsN ħ : ℝ) + 1)))).trans ((min_le_right _ _).trans (min_le_right _ _))
      have h6 := norm_sub_le_norm_sub_add_norm_sub (z j : ℂ) (pol Q (t, j * (L / ((ptsN ħ : ℝ) + 1)))) (pol P (t, j * (L / ((ptsN ħ : ℝ) + 1))))
      have hj' : e ≤ ‖(z j : ℂ) - pol P (t, j * (L / ((ptsN ħ : ℝ) + 1)))‖ := hj
      show e / 2 ≤ ‖(z j : ℂ) - pol Q (t, j * (L / ((ptsN ħ : ℝ) + 1)))‖
      linarith
    · rw [abs_le] at hZE' ⊢
      have := abs_lt.1 h4
      constructor <;> linarith [hZE'.1, hZE'.2, this.1, this.2]
    · have k1 := h2 H hH1 (by linarith [potE_nonneg hL a H])
      have k2 := h2' H hH1 (by linarith [kinE_nonneg hL ħ H])
      have k3 : waveE L (pol Q) a = 1 / 2 * (∫ θ in (0 : ℝ)..L, pair (cw (polH Q) (a, θ)) (dt (cw (polH Q)) (a, θ)) (dt (cw (polH Q)) (a, θ))) + 1 / 2 * (Real.exp (-2 * a) * ∫ θ in (0 : ℝ)..L, pair (cw (polH P) (a, θ)) (dθ (cw (polH P)) (a, θ)) (dθ (cw (polH P)) (a, θ))) := hZs
      have := (abs_lt.1 h4).2
      have e9 : (C₁ + C₂) * ‖cv none H - embN (ptsN ħ + 1) (q ħ a)‖ = C₁ * ‖cv none H - embN (ptsN ħ + 1) (q ħ a)‖ + C₂ * ‖cv none H - embN (ptsN ħ + 1) (q ħ a)‖ := by ring
      rw [e9]
      linarith⟩
  have hmP := hmP 0
  have hm0 : Tendsto (fun ħ => 1 / ((m ħ : ℝ) + 1)) (𝓝[>] 0) (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat.comp hm
  obtain ⟨x, q, hFw, hq, hgood⟩ := follow_family T hL hV (wH := polH P) (E := E₀ + A + 1) hW h0 hinT
    (fun ħ q => |totE L ħ a q - (E₀ + A)| ≤ 1 / ((m ħ : ℝ) + 1) ∧ ∀ H : Core (ptsN ħ + 1), ‖cv none H‖ ≤ 1 → kinE L ħ H + potE L a H ≤ E₀ + A + 3 → totE L ħ a q - (kinE L ħ H + potE L a H) ≤ 1 / ((m ħ : ℝ) + 1) + (C₁ + C₂) * ‖cv none H - embN (ptsN ħ + 1) q‖)
    (by filter_upwards [hm0.eventually (gt_mem_nhds one_pos)] with ħ h1 q h2; linarith [(abs_le.1 h2.1).2]) fun η hη => by
      filter_upwards [hmP, hm0.eventually (gt_mem_nhds hη)] with ħ h1 h2
      obtain ⟨x, x1, x2, q, q1, q2, q3⟩ := h1
      exact ⟨x, x1, fun t ht => ((norm_indV_mono _ (measurableSet_far _ _) (far_mono h2.le _) _).trans (x2 t ht)).trans h2.le, q, q1, q2, q3⟩
  refine ⟨x, q, E₀ + A + 1, hFw, hq, ?_, ?_⟩
  · refine tight_of_stiff_bonds hL hV (show 0 ≤ C₁ + C₂ by positivity) (show 0 ≤ E₀ + A + 3 by linarith) hm0 ?_ (hgood.mono fun ħ h => h.2)
    filter_upwards [self_mem_nhdsWithin, hq, hgood, hm0.eventually (gt_mem_nhds one_pos)] with ħ hħ h1 h2 h3
    exact ⟨by rw [h1, LinearIsometryEquiv.norm_map, hFw.unit ħ hħ], by linarith [(abs_le.1 h2.1).2]⟩
  · refine Metric.tendsto_nhds.2 fun η hη => ?_
    filter_upwards [hgood, hm0.eventually (gt_mem_nhds hη)] with ħ h1 h2
    rw [Real.dist_eq, exE, ← hE₀, show totE L ħ a (q ħ a) - E₀ - A = totE L ħ a (q ħ a) - (E₀ + A) by ring]
    exact h1.1.trans_lt h2

/-- **Ripples on every moving universe of this kind, and they fade as light does.** No hypothesis on the theory: `P` is any solution whose points stay in the table. -/
theorem ripples_exist_moving (hL : 0 < L) {T0 : ℝ} {P Pt Ph Ptt Phh : ℝ → ℝ → ℝ} (hP : Pol L T0 P Pt Ph Ptt Phh) {a b A : ℝ} (h0 : T0 < a) (hab : a < b) (hin : ∀ t ∈ Icc a b, ∀ θ, 0 < P t θ) (hA : 0 ≤ A) :
    ∃ (T : WaveSystem ℕ) (V : ℝ → ∀ n : ℕ, ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1)) (x : ∀ ħ, HN (ptsN ħ + 1)) (q : ∀ ħ, ℝ → QN (ptsN ħ + 1)) (E : ℝ), Fw T L a b V (polH P) x E ∧
      (∀ᶠ ħ in 𝓝[>] (0 : ℝ), ∀ t, embN (ptsN ħ + 1) (q ħ t) = V ħ (ptsN ħ) t 0 (x ħ)) ∧ (Tight L a fun ħ => q ħ a) ∧
        ∀ t ∈ Icc a b, Tendsto (fun ħ => exE L ħ (cw (polH P)) t (q ħ t)) (𝓝[>] 0) (𝓝 (Real.exp (-(t - a)) * A)) := by
  classical
  obtain ⟨T⟩ := exists_waveSystem
  have key : ∀ (ħ : ℝ) (n : ℕ), ∃ W : ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1), 0 < ħ → IsLatticeFlow T L (gRen (fun _ _ => 1) ħ) (cCl ħ) n W := fun ħ n => by
    by_cases hħ : 0 < ħ
    · obtain ⟨W, hW⟩ := exists_gowdyFlow T (Z := fun _ _ => 1) (ħ := ħ) (L := L) n (by simpa using hħ) hL
      exact ⟨W, fun _ => hW⟩
    · exact ⟨fun _ _ => 1, fun h => absurd h hħ⟩
  choose V hV using key
  obtain ⟨x, q, E, hFw, hq, hT, hlim⟩ := exists_ripples_moving T hL (fun ħ h n => hV ħ n h) hP h0 hab hin hA
  exact ⟨T, V, x, q, E, hFw, hq, hT, fun t ht => hFw.ripple_light_limit hL hab hP.wave h0 hq hT hlim ht⟩

end RH.GravityLaw.EinsteinLimit

#print axioms RH.GravityLaw.EinsteinLimit.stiff_motion
#print axioms RH.GravityLaw.EinsteinLimit.stiff_bonds
#print axioms RH.GravityLaw.EinsteinLimit.moving_wave
#print axioms RH.GravityLaw.EinsteinLimit.exists_ripples_moving
#print axioms RH.GravityLaw.EinsteinLimit.ripples_exist_moving
