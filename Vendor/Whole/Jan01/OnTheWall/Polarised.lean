import Vendor.Whole.Jan01.OnTheWall.AllWalls

/-!
# The first half of Root II for universes that lie on a wall

A packet on a wall cancels against its mirror image. But `P' = a + s`, with `P` as it was, is again a wave, off the wall for small `s`, and it is a translate of the first. The classical lattice and the growth of its variations do not see a translation along `Re`. So the translates are followed with one bound on the energy for all `s`, and `s` may tend to `0` with `ħ`: the centre moves to the wall more slowly than the width tends to `0`.

* `stable_shift`: `exists_lattice_stable` for all the translates, with one constant.
* **`fol_shift`**: `UnfoldedLimit.fol_U` for all the translates, with one bound on the energy. Its proof is that of `fol_U`; the constants of the energy are chosen before the translate.
* `follow_of_fol`: the last part of the proof of `UnfoldedLimit.exists_follow`, from `FolU` at every accuracy.
* `line_two`: on a line `Re = a`, `2a` not an integer, no relabelling but `1` fixes two points.
* **`polarised_followed`**: every polarised Gowdy vacuum metric, `P' = a`, that at no time of `[τ₀, τ₁]` is the same at all points of the circle, is followed by unit states of bounded energy.
* **`polarised_both`**, `wavy_on_wall`: both halves for one universe that lies on the wall `Re = 0` at all times.
-/

set_option autoImplicit false
set_option linter.unusedVariables false

noncomputable section

namespace RH.GravityLaw.OnTheWall

open Set Filter MeasureTheory UpperHalfPlane RH.BilliardBound RH.GravityLaw RH.GravityLaw.ManyPoints RH.GravityLaw.Root RH.GravityLaw.UnfoldedLattice RH.GravityLaw.UnfoldedLimit
open RH.GravityLaw.EinsteinLimit hiding packet_ge err_rel ratio_le Cut
open RH.GravityLaw.EinsteinLimit (Cut)
open RH.GravityLaw.Gowdy (late mode wavyP wavyL FieldEquations)
open RH.GravityLaw.UnfoldedOnly (Falls kap en epl start_energy energy_later exists_falling)
open RH.GravityLaw.RootIILimit (sqd cc gx gy IsLatticeWaveMap)

open scoped Topology InnerProductSpace ENNReal

/-! ## 1. Translations -/

theorem sqd_shift (s : ℝ) (p : ℂ × ℂ) : sqd (p + ((s : ℂ), (s : ℂ))) = sqd p := by simp [sqd, cc]

theorem dsqd_shift (s : ℝ) (p : ℂ × ℂ) : fderiv ℝ sqd (p + ((s : ℂ), (s : ℂ))) = fderiv ℝ sqd p := by
  have h := fderiv_comp_add_right (𝕜 := ℝ) (f := sqd) (x := p) ((s : ℂ), (s : ℂ))
  rw [← h]; congr 1; exact funext (sqd_shift s)

theorem gx_shift (s : ℝ) (z w : ℍ) : RootIILimit.gx (s +ᵥ z) (s +ᵥ w) = RootIILimit.gx z w ∧ gy (s +ᵥ z) (s +ᵥ w) = gy z w := by
  have e : (((s +ᵥ z : ℍ) : ℂ), ((s +ᵥ w : ℍ) : ℂ)) = ((z : ℂ), (w : ℂ)) + ((s : ℂ), (s : ℂ)) := by
    rw [UpperHalfPlane.coe_vadd, UpperHalfPlane.coe_vadd]; ext1 <;> exact add_comm _ _
  constructor
  · rw [RootIILimit.gx, RootIILimit.gx, e, dsqd_shift, UpperHalfPlane.vadd_im]
  · rw [gy, gy, e, dsqd_shift, UpperHalfPlane.vadd_im]

/-- The configuration translated. -/
def tr {N : ℕ} (s : ℝ) (z : Fin N → ℍ) : Fin N → ℍ := fun j => s +ᵥ z j

theorem cz_tr {N : ℕ} (s : ℝ) (z : Fin N → ℍ) : cz (tr s z) = cz z + fun _ => (s : ℂ) := funext fun j => by
  show ((s +ᵥ z j : ℍ) : ℂ) = (z j : ℂ) + s
  rw [UpperHalfPlane.coe_vadd, add_comm]

theorem ddcpl_shift {N : ℕ} (s : ℝ) (q : Fin N → ℂ) : fderiv ℝ (fderiv ℝ (cpl (N := N))) (q + fun _ => (s : ℂ)) = fderiv ℝ (fderiv ℝ cpl) q := by
  have e0 : (fun q : Fin N → ℂ => cpl (q + fun _ => (s : ℂ))) = cpl := funext fun q => Finset.sum_congr rfl fun i _ => sqd_shift s (q i, q (finRotate N i))
  have e1 : (fun q : Fin N → ℂ => fderiv ℝ cpl (q + fun _ => (s : ℂ))) = fderiv ℝ cpl := funext fun q => by
    have h := fderiv_comp_add_right (𝕜 := ℝ) (f := cpl (N := N)) (x := q) (fun _ => (s : ℂ))
    rw [e0] at h; exact h.symm
  have h := fderiv_comp_add_right (𝕜 := ℝ) (f := fderiv ℝ (cpl (N := N))) (x := q) (fun _ => (s : ℂ))
  rw [e1] at h; exact h.symm

theorem im_shift {N : ℕ} (s : ℝ) (q : Fin N → ℂ) (j : Fin N) : ((q + fun _ : Fin N => (s : ℂ)) j).im = (q j).im := by simp

theorem coef_shift {N : ℕ} (s c₀ w : ℝ) (z : Fin N → ℍ) (a b : Fin N → ℝ) : momW c₀ (tr s z) a b = momW c₀ z a b ∧ (∀ p, cK c₀ (cz (tr s z)) p = cK c₀ (cz z) p) ∧ cD c₀ (cz (tr s z)) = cD c₀ (cz z) ∧ ∀ p, cW c₀ w (cz (tr s z)) p = cW c₀ w (cz z) p := by
  refine ⟨funext fun j => ?_, fun p => ?_, ?_, fun p => ?_⟩
  · rw [momW, momW]; show _ / (2 * c₀ * (s +ᵥ z j.1 : ℍ).im) = _; rw [UpperHalfPlane.vadd_im]
  · rw [cz_tr]; ext j k
    simp only [cK, Matrix.of_apply]
    by_cases hk : k = (j.1, false)
    · rw [if_pos hk, if_pos hk, im_shift]
    · rw [if_neg hk, if_neg hk]
  · rw [cz_tr, cD, cD]; simp only [im_shift]
  · rw [cz_tr, EinsteinLimit.cW, EinsteinLimit.cW, ddcpl_shift]

/-- **The linearised classical lattice near a wave and all its translates**, with one constant. -/
theorem stable_shift {L T0 σ τ : ℝ} (hL : 0 < L) (hσ : T0 < σ) (hστ : σ < τ) {Z : ℝ × ℝ → ℍ} (hZ : IsWave L T0 fun r => (Z r : ℂ)) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ s : ℝ, ∀ η : ℝ, 0 < η → ∃ n₀ : ℕ, ∀ n ≥ n₀, ∃ (z : ℝ → Fin (n + 1) → ℍ) (a b : ℝ → Fin (n + 1) → ℝ), IsLatticeWaveMap L n σ τ z a b ∧
      (∀ t ∈ Icc σ τ, ∀ j : Fin (n + 1), ‖((z t j : ℍ) : ℂ) - ((s +ᵥ Z (t, j * (L / (n + 1))) : ℍ) : ℂ)‖ < η) ∧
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
  obtain ⟨C, hC, h⟩ := exists_lattice_stable hL hσ hστ hZ
  refine ⟨C, hC, fun s η hη => ?_⟩
  obtain ⟨n₀, h⟩ := h η hη
  refine ⟨n₀, fun n hn => ?_⟩
  obtain ⟨z, a, b, h1, h2, h3, h4, h5⟩ := h n hn
  have dif : ∀ v w : ℍ, ((s +ᵥ v : ℍ) : ℂ) - ((s +ᵥ w : ℍ) : ℂ) = (v : ℂ) - w := fun v w => by rw [UpperHalfPlane.coe_vadd, UpperHalfPlane.coe_vadd]; ring
  refine ⟨fun t => tr s (z t), a, b, ⟨fun t ht j => ?_, fun t ht j => ?_, fun t ht j => ?_, fun t ht j => ?_⟩, fun t ht j => ?_, h3, fun t ht j => ?_, ?_⟩
  · simp only [tr, UpperHalfPlane.vadd_re, UpperHalfPlane.vadd_im]; exact (h1.dx t ht j).const_add s
  · simp only [tr, UpperHalfPlane.vadd_im]; exact h1.dy t ht j
  · simp only [tr, (gx_shift s _ _).1]; exact h1.da t ht j
  · simp only [tr, (gx_shift s _ _).2]; exact h1.db t ht j
  · show ‖((s +ᵥ z t j : ℍ) : ℂ) - _‖ < η
    rw [dif]; exact h2 t ht j
  · show ‖((s +ᵥ z t _ : ℍ) : ℂ) - ((s +ᵥ z t j : ℍ) : ℂ)‖ ≤ _
    rw [dif]; exact h4 t ht j
  · intro u π
    have e1 : ∀ t, momW (((n : ℝ) + 1) / (2 * L)) (tr s (z t)) (a t) (b t) = momW (((n : ℝ) + 1) / (2 * L)) (z t) (a t) (b t) := fun t => (coef_shift s _ 0 _ _ _).1
    have e2 : ∀ t p, cK (((n : ℝ) + 1) / (2 * L)) (cz (tr s (z t))) p = cK (((n : ℝ) + 1) / (2 * L)) (cz (z t)) p := fun t => (coef_shift s _ 0 _ (a t) (b t)).2.1
    have e3 : ∀ t, cD (((n : ℝ) + 1) / (2 * L)) (cz (tr s (z t))) = cD (((n : ℝ) + 1) / (2 * L)) (cz (z t)) := fun t => (coef_shift s _ 0 _ (a t) (b t)).2.2.1
    have e4 : ∀ t p, cW (((n : ℝ) + 1) / (2 * L)) (Real.exp (-2 * t)) (cz (tr s (z t))) p = cW (((n : ℝ) + 1) / (2 * L)) (Real.exp (-2 * t)) (cz (z t)) p := fun t => (coef_shift s _ _ _ (a t) (b t)).2.2.2
    simp only [e1, e2, e3, e4]
    exact h5 u π

/-- A translate of a wave is a wave. -/
theorem wave_shift {L T0 : ℝ} {w : ℝ × ℝ → ℍ} (h : IsWave L T0 fun r => (w r : ℂ)) (s : ℝ) : IsWave L T0 fun r => ((s +ᵥ w r : ℍ) : ℂ) := by
  have h1 := isWave_moebius h (α := 1) (β := s) (γ := 0) (δ := 1) (by norm_num)
  have e : (fun r => ((s +ᵥ w r : ℍ) : ℂ)) = fun r => (((1 : ℝ) : ℂ) * (w r : ℂ) + (s : ℂ)) / (((0 : ℝ) : ℂ) * (w r : ℂ) + ((1 : ℝ) : ℂ)) := funext fun r => by rw [UpperHalfPlane.coe_vadd]; simp; ring
  rw [e]; exact h1

/-! ## 2. The translates are followed -/

set_option maxHeartbeats 1000000 in
/-- **All the translates of a wave that no relabelling fixes are followed, with one bound on the energy.** -/
theorem fol_shift {L T0 a b : ℝ} (hL : 0 < L) {w : ℝ × ℝ → ℍ} (hZ0 : IsWave L T0 fun r => (w r : ℂ)) (ha : T0 < a) (hab : a ≤ b) :
    ∃ E : ℝ, ∀ s : ℝ, Moves (fun r => s +ᵥ w r) a b → ∀ η : ℝ, 0 < η → ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ ħ : ℝ, 0 < ħ → ħ * ((n : ℝ) + 1) ^ 48 ≤ c → FolU L n ħ a b (fun r => s +ᵥ w r) E η := by
  obtain ⟨δ, hδ, hδ0⟩ : ∃ δ : ℝ, 0 < δ ∧ T0 < a - δ := ⟨(a - T0) / 2, by linarith, by linarith⟩
  -- a compact part of the half-plane round the universe
  obtain ⟨K, hK⟩ : ∃ K : Set (ℝ × ℝ), K = Icc (a - δ) (b + δ) ×ˢ Icc 0 L := ⟨_, rfl⟩
  obtain ⟨H, hH0, hHm⟩ : ∃ H : ℝ, 0 < H ∧ ∀ r ∈ K, H ≤ (w r).im := by
    have hKc : IsCompact ((fun r => (w r : ℂ)) '' K) := by
      rw [hK]; exact (isCompact_Icc.prod isCompact_Icc).image_of_continuousOn ((continuousOn_wave hZ0).mono fun r hr => hδ0.trans_le hr.1.1)
    have hKne : ((fun r => (w r : ℂ)) '' K).Nonempty := by rw [hK]; exact ⟨_, (a, 0), ⟨⟨by linarith, by linarith⟩, ⟨le_rfl, hL.le⟩⟩, rfl⟩
    obtain ⟨w₀, hw₀, hmin⟩ := hKc.exists_isMinOn hKne Complex.continuous_im.continuousOn
    obtain ⟨r, -, rfl⟩ := hw₀
    exact ⟨(w r).im, (w r).im_pos, fun s hs => hmin ⟨s, hs, rfl⟩⟩
  obtain ⟨h₀, hh₀⟩ : ∃ h₀ : ℝ, h₀ = H / 2 := ⟨_, rfl⟩
  have hh0 : 0 < h₀ := by rw [hh₀]; positivity
  obtain ⟨C, hC1, hst0⟩ := stable_shift hL hδ0 (show a - δ < b + δ by linarith) hZ0
  refine ⟨4 * Real.exp 1 * C ^ 2 * L + 2 * Real.exp (-2 * a) * (C + 2) ^ 2 / (L * h₀ ^ 2) + 1, fun s hm η hη => ?_⟩
  -- the translate
  obtain ⟨v, hv⟩ : ∃ v : ℝ × ℝ → ℍ, v = fun r => s +ᵥ w r := ⟨_, rfl⟩
  rw [← hv] at hm ⊢
  have hvi : ∀ r, (v r).im = (w r).im := fun r => by rw [hv]; exact UpperHalfPlane.vadd_im _ _
  have hZ : IsWave L T0 fun r => (v r : ℂ) := by rw [hv]; exact wave_shift hZ0 s
  have ev : ∀ r, s +ᵥ w r = v r := fun r => by rw [hv]
  have hst0 := hst0 s
  simp only [ev] at hst0
  set Z : ℝ × ℝ → ℂ := fun r => (v r : ℂ) with hZdef
  obtain ⟨ρN, hρN, nN, hnr⟩ := no_return hL hZ ha hm
  have hKc : IsCompact (Z '' K) := by
    rw [hK]; exact (isCompact_Icc.prod isCompact_Icc).image_of_continuousOn ((continuousOn_wave hZ).mono fun r hr => hδ0.trans_le hr.1.1)
  have hmin : ∀ y ∈ Z '' K, H ≤ y.im := by
    rintro _ ⟨r, hr, rfl⟩
    show H ≤ (v r).im
    rw [hvi]; exact hHm r hr
  obtain ⟨ρ, hρe⟩ : ∃ ρ : ℝ, ρ = H / 2 := ⟨_, rfl⟩
  have hρ : 0 < ρ := by rw [hρe]; positivity
  obtain ⟨K₁, hK₁⟩ : ∃ K₁ : Set ℂ, K₁ = Metric.cthickening ρ (Z '' K) := ⟨_, rfl⟩
  have hK₁c : IsCompact K₁ := hK₁ ▸ hKc.cthickening
  have hK₁h : ∀ y ∈ K₁, h₀ ≤ y.im := fun y hy => by
    rw [hK₁, hKc.cthickening_eq_biUnion_closedBall hρ.le, mem_iUnion₂] at hy
    obtain ⟨y', hy', hd⟩ := hy
    have h1 : H ≤ y'.im := hmin _ hy'
    rw [Metric.mem_closedBall, dist_eq_norm] at hd
    have h2 := (abs_le.1 ((Complex.abs_im_le_norm (y - y')).trans hd)).1
    rw [Complex.sub_im] at h2
    rw [hh₀]; linarith
  obtain ⟨r₁, hr₁, C₃, hC₃, hrem⟩ := rem3_le hK₁c fun y hy => hh0.trans_le (hK₁h y hy)
  obtain ⟨A₀, hA₀0, hA₀b⟩ : ∃ A₀ : ℝ, 0 ≤ A₀ ∧ ∀ y ∈ K₁, ‖y‖ ≤ A₀ := by
    obtain ⟨A, hA⟩ := hK₁c.exists_bound_of_continuousOn (f := fun y : ℂ => y) continuousOn_id
    exact ⟨max A 0, le_max_right _ _, fun y hy => (hA y hy).trans (le_max_left _ _)⟩
  obtain ⟨b₀, hb₀, hcut⟩ := exists_cutoff_poly
  obtain ⟨R, hR0, hRN, hRh⟩ : ∃ R : ℝ, 0 < R ∧ R ≤ ρN ∧ R < h₀ := ⟨min ρN (h₀ / 2), by positivity, min_le_left _ _, (min_le_right _ _).trans_lt (by linarith)⟩
  obtain ⟨ρ₁, hρ₁0, hρ₁1, hρ₁r, hρ₁ρ, hρ₁η, hρ₁R, hρ₁h⟩ : ∃ ρ₁ : ℝ, 0 < ρ₁ ∧ ρ₁ ≤ 1 / 8 ∧ ρ₁ ≤ r₁ ∧ ρ₁ ≤ ρ / 2 ∧ ρ₁ ≤ η / 2 ∧ ρ₁ < R ∧ 8 * ρ₁ ≤ h₀ := by
    refine ⟨min (1 / 8) (min r₁ (min (ρ / 2) (min (η / 2) (min (R / 2) (h₀ / 8))))), by positivity, min_le_left _ _, (min_le_right _ _).trans (min_le_left _ _), ?_, ?_, ?_, ?_⟩
    · exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    · exact (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    · exact ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))).trans_lt (by linarith)
    · have := (min_le_right (1 / 8) _).trans ((min_le_right r₁ _).trans ((min_le_right (ρ / 2) _).trans ((min_le_right (η / 2) _).trans (min_le_right (R / 2) (h₀ / 8)))))
      linarith
  obtain ⟨n₁, hst⟩ := hst0 (min (min (ρ / 2) (η / 2)) ρN) (by positivity)
  have hC0 : 0 < C := by linarith
  -- the constants
  obtain ⟨A₁, hA₁⟩ : ∃ A₁ : ℝ, A₁ = 1 + A₀ + C * L / h₀ + 2 * (A₀ * C) + 4 * C := ⟨_, rfl⟩
  have hA₁1 : 1 ≤ A₁ := by
    have : 0 ≤ C * L / h₀ := by positivity
    have : 0 ≤ 2 * (A₀ * C) := by positivity
    linarith
  obtain ⟨W₀, hW₀⟩ : ∃ W₀ : ℝ, W₀ = Real.exp (-2 * a) := ⟨_, rfl⟩
  have hW₀0 : 0 ≤ W₀ := hW₀ ▸ (Real.exp_pos _).le
  obtain ⟨b₁, hb₁⟩ : ∃ b₁ : ℝ, b₁ = b₀ / ρ₁ ^ 5 := ⟨_, rfl⟩
  have hb₁0 : 0 ≤ b₁ := by rw [hb₁]; positivity
  obtain ⟨CK, hCK⟩ : ∃ CK : ℝ, CK = b₁ * A₁ + 2 * (1 / (2 * L)) * (A₁ + 1) ^ 2 * b₁ + 12 * (1 / (2 * L)) * (A₁ + 1) ^ 2 * b₁ * A₁ + 2 * (1 / (2 * L)) * (8 * A₁ ^ 3 + 8 * A₁ ^ 2) +
      (1 / (2 * L)) * W₀ * C₃ + 2 * (1 / (2 * L)) * (2 * A₁ + 1) * A₁ := ⟨_, rfl⟩
  obtain ⟨CE, hCE⟩ : ∃ CE : ℝ, CE = 4 * Real.exp 1 ^ 2 * CK ^ 2 * (3072 * C ^ 3 + 8 * C) := ⟨_, rfl⟩
  have hCE0 : 0 ≤ CE := by rw [hCE]; positivity
  have hba : 0 ≤ b - a := by linarith
  obtain ⟨δe, hδe⟩ : ∃ δe : ℝ, δe = η ^ 2 / (6 * (b - a + 1)) := ⟨_, rfl⟩
  have hδe0 : 0 < δe := by rw [hδe]; positivity
  obtain ⟨CV, hCV⟩ : ∃ CV : ℝ, CV = 32 * Real.exp 1 ^ 2 * C / L * (A₁ + 4 * A₁ ^ 2 + 2 * A₁ * b₁) ^ 2 := ⟨_, rfl⟩
  have hCV0 : 0 ≤ CV := by rw [hCV]; positivity
  refine ⟨min (min 1 (min (δe ^ 2 / (CE + 1)) (ρ₁ ^ 2 / (64 * Real.exp 1 * C)))) (1 / (CV + 1)), by positivity, max n₁ nN, fun n hn ħ hħ hsmall' => ?_⟩
  have hsmall := hsmall'.trans (min_le_left _ _)
  have hsV : CV * (ħ * ((n : ℝ) + 1) ^ 48) ≤ 1 := by
    have h1 := hsmall'.trans (min_le_right _ _)
    rw [le_div_iff₀ (by linarith)] at h1
    have h2 : 0 ≤ ħ * ((n : ℝ) + 1) ^ 48 := by positivity
    linarith
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = (n : ℝ) + 1 := ⟨_, rfl⟩
  rw [← hm] at hsmall
  have hm1 : 1 ≤ m := by rw [hm]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hm0 : 0 < m := by linarith
  have e0 : ((n + 1 : ℕ) : ℝ) = m := by rw [hm]; push_cast; ring
  obtain ⟨hħ1, hsE, -, hħr⟩ := small_conditions hC0 hρ₁0 hρ₁1 hCE0 hm1 hħ hsmall
  -- the classical lattice, its variations, the width
  obtain ⟨z, p, q, hw, hnear, hvel, hslope, hvar⟩ := hst n ((le_max_left _ _).trans hn)
  obtain ⟨c1, c2, c3, c4, c5⟩ := width_coeffs hL hw
  have hR1 : 1 ≤ C * ((n : ℝ) + 1) ^ 2 := by
    rw [← hm]; exact one_le_mul_of_one_le_of_one_le hC1 (one_le_pow₀ hm1)
  obtain ⟨M, dM, sM, bM, posM⟩ := exists_riccati_bound (show a - δ ≤ b + δ by linarith) hR1 c1 c2 c3 c4 c5 hvar
  have hΛ : 2 * ((Fintype.card (Fin (n + 1) × Bool) : ℕ) : ℝ) * (C * ((n : ℝ) + 1) ^ 2) = 4 * C * m ^ 3 := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, hm]; push_cast; ring
  rw [hΛ] at bM posM
  obtain ⟨u, hray, hdat⟩ := exists_rayPath_of_width hL hw (t₀ := a) (t₁ := b) (by linarith) hab (by linarith) dM sM
  have hI : ∀ t ∈ Icc a b, t ∈ Icc (a - δ) (b + δ) := fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
  -- the points of the lattice lie near the universe
  have hball : ∀ t ∈ Icc a b, ∀ j, ∀ y : ℂ, ‖y - z t j‖ ≤ ρ / 2 → y ∈ K₁ := fun t ht j y hy => by
    obtain ⟨θ', hθ', e⟩ := per_all hL hZ (hδ0.trans_le (hI t ht).1) (j * (L / (n + 1)))
    have hd : ‖(z t j : ℂ) - Z (t, θ')‖ ≤ ρ / 2 := by rw [← e]; exact (hnear t (hI t ht) j).le.trans ((min_le_left _ _).trans (min_le_left _ _))
    rw [hK₁]
    refine Metric.mem_cthickening_of_dist_le y (Z (t, θ')) ρ _ ⟨(t, θ'), by rw [hK]; exact ⟨hI t ht, hθ'⟩, rfl⟩ ?_
    rw [dist_eq_norm]
    calc ‖y - Z (t, θ')‖ = ‖(y - z t j) + ((z t j : ℂ) - Z (t, θ'))‖ := by congr 1; ring
      _ ≤ _ := (norm_add_le _ _).trans (by linarith)
  have hstay : ∀ t ∈ Icc a b, NoReturn (ballH (cz (z t)) R) := fun t ht =>
    (hnr n ((le_max_right _ _).trans hn) t ht (cz (z t)) fun j => (hnear t (hI t ht) j).le.trans (min_le_right _ _)).mono (ballH_mono hRN)
  -- the cut-off
  have hr0 : 0 < ρ₁ / m := by positivity
  have hrρ : ρ₁ / m ≤ ρ₁ := div_le_self hρ₁0.le hm1
  have hr1 : ρ₁ / m ≤ 1 := by linarith
  have hrN : 8 * m * (ρ₁ / m) ≤ h₀ := by
    have : 8 * m * (ρ₁ / m) = 8 * ρ₁ := by field_simp
    rw [this]; exact hρ₁h
  obtain ⟨χ, hχ'⟩ := hcut (n + 1) (ρ₁ / m) (Nat.le_add_left 1 n) hr0 hr1
  have eB : b₀ * ((n + 1 : ℕ) : ℝ) / (ρ₁ / m) ^ 5 = b₁ * m ^ 6 := by rw [e0, hb₁]; field_simp
  rw [eB] at hχ'
  have hdb : ∀ t ∈ Icc a b, ∃ u' : EinsteinLimit.Data (n + 1), HasDerivAt u u' t ∧
      Ray (((n : ℝ) + 1) / (2 * L)) (Real.exp (-2 * t)) (u t).2.2.2.2 u'.2.2.2.2 (u t).2.2.1 u'.2.2.1 (u t).2.2.2.1 u'.2.2.2.1 u'.1 u'.2.1 ∧
      DataU (A₁ * m ^ 3) (4 * C * m ^ 3)⁻¹ (ρ₁ / m) R h₀ (C₃ * m) (u t) u' ∧ Real.exp (-2 * t) ≤ W₀ := fun t ht => by
    obtain ⟨u', hu', hr'⟩ := hray t ht
    obtain ⟨d1, d2, d3, d4⟩ := hdat t
    exact ⟨u', hu', hr', dataU_of hL hh0 hC1 hA₀0 hm hm1 hA₁ hK₁h hA₀b hrem (hrρ.trans hρ₁r) (fun j y hy => hball t ht j y (hy.trans (hrρ.trans hρ₁ρ))) hr0.le (fun j => hvel t (hI t ht) j)
      (bM t (hI t ht)) (posM t (hI t ht)) hr' d1 d2 d3 d4 (hstay t ht), by rw [hW₀]; exact Real.exp_le_exp.2 (by linarith [ht.1])⟩
  have hδE := relE_small (n := n) (L := L) (C := C) (A₁ := A₁) (W₀ := W₀) (C₃ := C₃) (b₁ := b₁) (m := m) (ħ := ħ) (δe := δe) hL hC1 (by linarith) hW₀0 hC₃ hb₁0 hm hm1 hħ hCK (by rw [← hCE]; exact hsE)
  have hAm : 1 ≤ A₁ * m ^ 3 := one_le_mul_of_one_le_of_one_le hA₁1 (one_le_pow₀ hm1)
  have hCm : 0 ≤ C₃ * m := by positivity
  have hcm : 0 < (4 * C * m ^ 3)⁻¹ := by positivity
  intro V hV
  obtain ⟨x, hx1, ⟨hx3, hx4⟩, hx2⟩ := follow_U hL hab hħ hħ1 hχ' hr0 hr1 (hrρ.trans_lt hρ₁R) hRh hV hAm hW₀0 hCm hcm hdb (by rw [e0]; exact hħr) (by rw [e0]; exact hrN) hδe0.le hδE
  refine ⟨x, hx1, fun t ht => ?_, fun hF t ht => ?_⟩
  swap
  · -- the energy
    have haI : a ∈ Icc a b := left_mem_Icc.2 hab
    obtain ⟨u', -, hr', hb, -⟩ := hdb a haI
    obtain ⟨-, d2, -, d4⟩ := hdat a
    refine energy_later hL hħ hV hF hx3 hx4 ?_ ht.1
    refine start_energy hL hC1 hA₁1 hb₁0 hm hm1 hħ hħ1 hχ' hr0 hr1 (div_le_div_of_nonneg_right (by linarith) hm0.le) (hrρ.trans hρ₁R.le) hRh (by rw [e0]; exact hħr) (by rw [e0]; exact hrN) hb hr'.sym (fun j => ?_) (fun i => ?_) (by rw [← hCV, hm]; exact hsV)
    · rw [d2, d4]; exact momW_height hL hm (hvel a (hI a haI)) j
    · rw [d4, hm]; exact hslope a (hI a haI) i
  obtain ⟨α, hα⟩ := hx2 t ht
  refine ⟨_, le_of_sq_le_sq (hα.trans ?_) hη.le, ?_⟩
  · have h3 : 6 * δe * (b - a + 1) = η ^ 2 := by rw [hδe]; field_simp
    have h4 : 0 ≤ 6 * δe := by positivity
    linarith
  · obtain ⟨u', -, -, hb, -⟩ := hdb t ht
    have h4 := (hdat t).2.2.2
    have hae := gS_ae (hb.stay.mono (ballH_mono (hrρ.trans_lt hρ₁R).le)) (isCompact_ballH fun i => by linarith [hb.high i]) (continuous_pC (ħ := ħ) hχ' (u t)) (pC_off hχ' (u t))
    filter_upwards [Lp.coeFn_smul α (pS ħ χ (ρ₁ / m) (u t)), hae] with y a1 a2 hy
    rw [a1, Pi.smul_apply, show pS ħ χ (ρ₁ / m) (u t) y = _ from a2] at hy
    by_contra hcon
    refine hy ?_
    rw [glue_of_not, smul_zero]
    rintro ⟨g, hg⟩
    refine hcon ⟨g, fun j => ?_⟩
    have g1 : dist (cz (g • y)) (u t).2.2.2.2 ≤ ρ₁ / m := hg
    rw [h4] at g1
    have g2 : ‖((g • y j : ℍ) : ℂ) - z t j‖ ≤ η / 2 := by
      rw [← dist_eq_norm]; exact ((dist_le_pi_dist (cz (g • y)) (cz (z t)) j).trans g1).trans (hrρ.trans hρ₁η)
    have g3 : ‖(z t j : ℂ) - Z (t, j * (L / (n + 1)))‖ < η / 2 := (hnear t (hI t ht) j).trans_le ((min_le_left _ _).trans (min_le_right _ _))
    calc _ = ‖(((g • y j : ℍ) : ℂ) - z t j) + ((z t j : ℂ) - Z (t, j * (L / (n + 1))))‖ := by congr 1; simp only [smp]; ring
      _ < _ := (norm_add_le _ _).trans_lt (by linarith)

/-- **From every accuracy to states that follow.** -/
theorem follow_of_fol {L : ℝ} (hL : 0 < L) (f : ℕ → Obs) (V : ℝ → ∀ n : ℕ, ℝ → ℝ → HU n ≃ₗᵢ[ℂ] HU n)
    (hV : ∀ ħ, 0 < ħ → ∀ n, IsUnfoldedFlow L (gRen (fun _ _ => 1) ħ) (cCl ħ) n (V ħ n)) {T0 τ₀ τ₁ E : ℝ} {w : ℝ × ℝ → ℍ} (hW : IsWave L T0 fun r => (w r : ℂ)) (h0 : T0 < τ₀)
    (hall : ∀ η : ℝ, 0 < η → ∀ᶠ ħ in 𝓝[>] (0 : ℝ), FolU L (ptsN ħ) ħ τ₀ τ₁ w E η) :
    ∃ x : ∀ ħ, HU (ptsN ħ), (∀ᶠ ħ in 𝓝[>] (0 : ℝ), ‖x ħ‖ = 1) ∧
      ((∀ ħ, 0 < ħ → ∀ n, Falls ħ n (V ħ n)) → ∃ E : ℝ, ∀ᶠ ħ in 𝓝[>] (0 : ℝ), ∀ τ ∈ Icc τ₀ τ₁, ∃ q : QU (ptsN ħ) 1, embU (ptsN ħ) 1 q = V ħ (ptsN ħ) τ 0 (x ħ) ∧ kap L ħ (ptsN ħ) * en (epl ħ τ) q ≤ E) ∧
      ∀ τ ∈ Icc τ₀ τ₁, ∀ (v : ℕ) (h : Test L),
        Tendsto (fun ħ => ⟪x ħ, latFieldU (ptsN ħ) (fun _ _ => f) (V ħ (ptsN ħ)) (τ, v, h) (x ħ)⟫_ℂ) (𝓝[>] 0)
          (𝓝 (Complex.exp (((∫ θ in (0 : ℝ)..L, h.1 θ * (f v).1 (w (τ, θ)) : ℝ) : ℂ) * Complex.I))) := by
  classical
  obtain ⟨m, hm, hmF⟩ := diagonal_nat (P := fun _ k ħ => 0 < ħ ∧ FolU L (ptsN ħ) ħ τ₀ τ₁ w E (1 / ((k : ℝ) + 1))) fun _ => ⟨0, fun k _ => by
    filter_upwards [self_mem_nhdsWithin, hall (1 / ((k : ℝ) + 1)) (by positivity)] with ħ hħ hF using ⟨hħ, hF⟩⟩
  have hmF := hmF 0
  have pick : ∀ ħ : ℝ, ∃ x : HU (ptsN ħ), (0 < ħ ∧ FolU L (ptsN ħ) ħ τ₀ τ₁ w E (1 / ((m ħ : ℝ) + 1))) → ‖x‖ = 1 ∧
      (∀ t ∈ Icc τ₀ τ₁, ∃ ψ : HU (ptsN ħ), ‖V ħ (ptsN ħ) t 0 x - ψ‖ ≤ 1 / ((m ħ : ℝ) + 1) ∧ LivesNear (1 / ((m ħ : ℝ) + 1)) (smp L (ptsN ħ) (fun r => (w r : ℂ)) t) ψ) ∧
      (Falls ħ (ptsN ħ) (V ħ (ptsN ħ)) → ∀ t ∈ Icc τ₀ τ₁, ∃ q : QU (ptsN ħ) 1, embU (ptsN ħ) 1 q = V ħ (ptsN ħ) t 0 x ∧ kap L ħ (ptsN ħ) * en (epl ħ t) q ≤ E) := fun ħ => by
    by_cases hh : 0 < ħ ∧ FolU L (ptsN ħ) ħ τ₀ τ₁ w E (1 / ((m ħ : ℝ) + 1))
    · obtain ⟨x, hx⟩ := hh.2 (V ħ (ptsN ħ)) (hV ħ hh.1 _)
      exact ⟨x, fun _ => hx⟩
    · exact ⟨0, fun h => absurd h hh⟩
  choose x hx using pick
  refine ⟨x, hmF.mono fun ħ hh => (hx ħ hh).1, fun hF => ⟨E, hmF.mono fun ħ hh => (hx ħ hh).2.2 (hF ħ hh.1 _)⟩, fun τ hτ v h => ?_⟩
  have hτ0 : T0 < τ := h0.trans_le hτ.1
  have hwc : Continuous fun θ => w (τ, θ) := continuous_iff_continuousAt.2 fun θ => (continuousAt_shape hW (r := (τ, θ)) hτ0).comp (f := fun θ : ℝ => (τ, θ)) (by fun_prop)
  have hhc : Continuous h.1 := h.2.1.continuous
  set Φ : ℕ → ℝ := fun n => ∑ j : Fin (n + 1), L / ((n : ℝ) + 1) * (h.1 (j * (L / (n + 1))) * (f v).1 (w (τ, j * (L / (n + 1))))) with hΦ
  have hΦlim : Tendsto (fun ħ => Φ (ptsN ħ)) (𝓝[>] 0) (𝓝 (∫ θ in (0 : ℝ)..L, h.1 θ * (f v).1 (w (τ, θ)))) :=
    (tendsto_riemann hL (hhc.mul ((f v).1.continuous.comp hwc))).comp tendsto_ptsN
  have hexp : Tendsto (fun ħ => Complex.exp ((Φ (ptsN ħ) : ℂ) * Complex.I)) (𝓝[>] 0)
      (𝓝 (Complex.exp (((∫ θ in (0 : ℝ)..L, h.1 θ * (f v).1 (w (τ, θ)) : ℝ) : ℂ) * Complex.I))) :=
    ((Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)).tendsto _).comp hΦlim
  obtain ⟨H, hH⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := L)).exists_bound_of_continuousOn hhc.continuousOn
  have hH0 : 0 ≤ H := (norm_nonneg _).trans (hH 0 ⟨le_rfl, hL.le⟩)
  have hdiff : Tendsto (fun ħ => ⟪x ħ, latFieldU (ptsN ħ) (fun _ _ => f) (V ħ (ptsN ħ)) (τ, v, h) (x ħ)⟫_ℂ - Complex.exp ((Φ (ptsN ħ) : ℂ) * Complex.I)) (𝓝[>] 0) (𝓝 0) := by
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    obtain ⟨η₀, hη₀, hmod⟩ := modulus (f v).1.continuous ((isCompact_Icc (a := (0 : ℝ)) (b := L)).image hwc) (show 0 < ε / (8 * (L * H + 1)) by positivity)
    have hmη : ∀ᶠ ħ in 𝓝[>] (0 : ℝ), 1 / ((m ħ : ℝ) + 1) < min η₀ (min 1 (ε / 8)) :=
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp hm).eventually (gt_mem_nhds (show 0 < min η₀ (min 1 (ε / 8)) by positivity))
    filter_upwards [hmF, hmη] with ħ hF hsmall
    obtain ⟨nx, hfol, -⟩ := hx ħ hF
    obtain ⟨ψ, hψ1, hψ2⟩ := hfol τ hτ
    have hflow := hV ħ hF.1 (ptsN ħ)
    have e1 : ⟪x ħ, latFieldU (ptsN ħ) (fun _ _ => f) (V ħ (ptsN ħ)) (τ, v, h) (x ħ)⟫_ℂ =
        ⟪V ħ (ptsN ħ) τ 0 (x ħ), UnfoldedLattice.phaseU (smear L (fun _ => f) (ptsN ħ) v h) (V ħ (ptsN ħ) τ 0 (x ħ))⟫_ℂ := by
      have e2 : V ħ (ptsN ħ) 0 τ (V ħ (ptsN ħ) τ 0 (x ħ)) = x ħ := by
        have := congrArg (fun S : HU (ptsN ħ) ≃ₗᵢ[ℂ] HU (ptsN ħ) => S (x ħ)) (hflow.comp 0 τ 0)
        rw [hflow.refl] at this
        exact this
      have e3 := (V ħ (ptsN ħ) 0 τ).inner_map_map (V ħ (ptsN ħ) τ 0 (x ħ)) (UnfoldedLattice.phaseU (smear L (fun _ => f) (ptsN ħ) v h) (V ħ (ptsN ħ) τ 0 (x ħ)))
      rw [e2] at e3
      exact e3
    have hk : (0 : ℝ) < 1 / ((m ħ : ℝ) + 1) := by positivity
    have h3 := expect_U (y := V ħ (ptsN ħ) τ 0 (x ħ)) (by rw [LinearIsometryEquiv.norm_map, nx]) (ε := L * H * (ε / (8 * (L * H + 1)))) (Φ := Φ (ptsN ħ)) (by positivity) hψ1 hψ2
      (s := smear L (fun _ => f) (ptsN ħ) v h) (fun g z => by
        rw [smear_apply, smear_apply]
        exact Finset.sum_congr rfl fun j _ => by rw [show (g • z) j = g • z j from rfl, (f v).2 g]) (fun z hz => by
        rw [smear_apply, hΦ, ← Finset.sum_sub_distrib]
        have hj : ∀ j : Fin (ptsN ħ + 1), |L / ((ptsN ħ : ℝ) + 1) * h.1 (j * (L / (ptsN ħ + 1))) * (f v).1 (z j) - L / ((ptsN ħ : ℝ) + 1) * (h.1 (j * (L / (ptsN ħ + 1))) * (f v).1 (w (τ, j * (L / (ptsN ħ + 1)))))| ≤
            L / ((ptsN ħ : ℝ) + 1) * (H * (ε / (8 * (L * H + 1)))) := fun j => by
          have h1 : ‖(z j : ℂ) - w (τ, j * (L / (ptsN ħ + 1)))‖ < η₀ := (hz j).trans (hsmall.trans_le (min_le_left _ _))
          rw [show L / ((ptsN ħ : ℝ) + 1) * h.1 (j * (L / (ptsN ħ + 1))) * (f v).1 (z j) - L / ((ptsN ħ : ℝ) + 1) * (h.1 (j * (L / (ptsN ħ + 1))) * (f v).1 (w (τ, j * (L / (ptsN ħ + 1))))) =
            L / ((ptsN ħ : ℝ) + 1) * (h.1 (j * (L / (ptsN ħ + 1))) * ((f v).1 (z j) - (f v).1 (w (τ, j * (L / (ptsN ħ + 1)))))) by ring, abs_mul, abs_mul, abs_of_nonneg (by positivity)]
          exact mul_le_mul_of_nonneg_left (mul_le_mul (hH _ (site_mem hL j)) (hmod _ ⟨_, site_mem hL j, rfl⟩ _ h1).le (abs_nonneg _) hH0) (by positivity)
        refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun j _ => hj j).trans (le_of_eq ?_))
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast; field_simp)
    rw [dist_zero_right, e1]
    refine h3.trans_lt ?_
    have h4 : L * H * (ε / (8 * (L * H + 1))) ≤ ε / 8 := by
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_nonneg hL.le hH0]
    have h5 := hsmall.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have h6 := hsmall.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    have h7 : L * H * (ε / (8 * (L * H + 1))) * (1 + 1 / ((m ħ : ℝ) + 1)) ≤ ε / 8 * 2 := mul_le_mul h4 (by linarith) (by positivity) (by positivity)
    linarith
  have h6 := hdiff.add hexp
  rw [zero_add] at h6
  exact h6.congr fun ħ => sub_add_cancel _ _

/-! ## 3. Lines off the walls -/

/-- **On a line `Re = a`, `2a` not an integer, no relabelling but `1` fixes two points.** -/
theorem line_two {a : ℝ} (ha : ∀ k : ℤ, 2 * a ≠ k) {g : W} {z v : ℍ} (hz : z.re = a) (hv : v.re = a) (hne : z ≠ v) (fz : g • z = z) (fv : g • v = v) : g = 1 := by
  obtain ⟨s, h | h⟩ := W_cases g
  · exact fix_two h.1 hne fz fv
  exfalso
  obtain ⟨p, q, c, d, hp, hq, hc, hd⟩ : ∃ p q c d : ℤ, p = s 0 0 ∧ q = s 0 1 ∧ c = s 1 0 ∧ d = s 1 1 := ⟨_, _, _, _, rfl, rfl, rfl, rfl⟩
  have hdet : p * d - q * c = 1 := by
    have := s.2
    rw [Matrix.det_fin_two] at this
    rw [hp, hq, hc, hd]; exact this
  have key : ∀ x : ℍ, x.re = a → g • x = x → (p : ℝ) = d ∧ 2 * p * a + q + c * (a ^ 2 + x.im ^ 2) = 0 := fun x hx hf => by
    have h1 : ((s • x : ℍ) : ℂ) = ((p : ℝ) * x + (q : ℝ)) / ((c : ℝ) * x + (d : ℝ)) := by
      rw [UpperHalfPlane.coe_specialLinearGroup_apply, hp, hq, hc, hd]; simp
    have h2 : (x : ℂ) = -(starRingEnd ℂ) ((s • x : ℍ) : ℂ) := by
      conv_lhs => rw [← hf, h.2, UpperHalfPlane.coe_J_smul]
    have hden : ((c : ℝ) : ℂ) * x + ((d : ℝ) : ℂ) ≠ 0 := moebius_ne (α := p) (β := q) (by exact_mod_cast hdet) x.im_pos
    have h3 : (starRingEnd ℂ) (x : ℂ) * (((c : ℝ) : ℂ) * x + ((d : ℝ) : ℂ)) = -(((p : ℝ) : ℂ) * x + ((q : ℝ) : ℂ)) := by
      have h4 : (starRingEnd ℂ) (x : ℂ) = -((((p : ℝ) : ℂ) * x + ((q : ℝ) : ℂ)) / (((c : ℝ) : ℂ) * x + ((d : ℝ) : ℂ))) := by
        rw [← h1, h2, map_neg, Complex.conj_conj]
      rw [h4, neg_mul, div_mul_cancel₀ _ hden]
    have hr : (x : ℂ).re = a := hx
    have hi : (x : ℂ).im = x.im := rfl
    have e1 := congrArg Complex.re h3
    have e2 := congrArg Complex.im h3
    simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.neg_re, Complex.neg_im, Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im, hr, hi] at e1 e2
    have hy := x.im_pos
    have e3 : (p : ℝ) = d := mul_right_cancel₀ hy.ne' (by linarith)
    exact ⟨e3, by rw [← e3] at e1; linarith⟩
  obtain ⟨k1, k2⟩ := key z hz fz
  obtain ⟨-, k3⟩ := key v hv fv
  have hc0 : (c : ℝ) = 0 := by
    by_contra hn
    have r2 : z.im ^ 2 = v.im ^ 2 := by
      have := mul_left_cancel₀ hn (show (c : ℝ) * (a ^ 2 + z.im ^ 2) = c * (a ^ 2 + v.im ^ 2) by linarith)
      linarith
    exact hne (UpperHalfPlane.ext (Complex.ext (hz.trans hv.symm) ((pow_left_inj₀ z.im_pos.le v.im_pos.le two_ne_zero).1 r2)))
  have i1 : p = d := by exact_mod_cast k1
  have i2 : c = 0 := by exact_mod_cast hc0
  have i3 : p * p = 1 := by rw [i2, mul_zero, sub_zero, ← i1] at hdet; exact hdet
  rw [hc0, zero_mul, add_zero] at k2
  rcases mul_self_eq_one_iff.1 i3 with e | e
  · rw [e] at k2; exact ha (-q) (by push_cast at k2 ⊢; linarith)
  · rw [e] at k2; exact ha q (by push_cast at k2 ⊢; linarith)

/-- Small numbers `s > 0` with `2 (a + s)` not an integer. -/
theorem exists_off (a : ℝ) {η : ℝ} (hη : 0 < η) : ∃ s : ℝ, 0 < s ∧ s < η ∧ ∀ k : ℤ, 2 * (a + s) ≠ k := by
  have hc : (range fun k : ℤ => (k : ℝ) / 2 - a).Countable := countable_range _
  obtain ⟨s, hs, h1⟩ := (hc.dense_compl ℝ).exists_mem_open isOpen_Ioo (nonempty_Ioo.2 hη)
  refine ⟨s, h1.1, h1.2, fun k hk => hs ⟨k, ?_⟩⟩
  show (k : ℝ) / 2 - a = s
  rw [← hk]; ring

/-! ## 4. Polarised universes -/

/-- **Every polarised Gowdy vacuum metric that is at no time the same round the circle is followed by unit states of bounded energy**, on a wall or not. -/
theorem polarised_followed {L : ℝ} (hL : 0 < L) (f : ℕ → Obs) (V : ℝ → ∀ n : ℕ, ℝ → ℝ → HU n ≃ₗᵢ[ℂ] HU n)
    (hV : ∀ ħ, 0 < ħ → ∀ n, IsUnfoldedFlow L (gRen (fun _ _ => 1) ħ) (cCl ħ) n (V ħ n)) (hF : ∀ ħ, 0 < ħ → ∀ n, Falls ħ n (V ħ n)) {P lam : Coord 2 → ℝ} {a T0 τ₀ τ₁ : ℝ}
    (hP : ∀ r ∈ late T0, ContDiffAt ℝ 3 P r) (hl : ∀ r ∈ late T0, ContDiffAt ℝ 2 lam r) (pP : ∀ t x, T0 < t → P (Gowdy.pt t (x + L)) = P (Gowdy.pt t x))
    (hvac : IsVacuum (Gowdy.gowdy P (fun _ => a) lam) (Gowdy.base ⁻¹' late T0)) (h0 : T0 < τ₀) (h01 : τ₀ ≤ τ₁) (hne : ∀ t ∈ Icc τ₀ τ₁, ∃ θ θ', P (Gowdy.pt t θ) ≠ P (Gowdy.pt t θ')) :
    ∃ x, FollowsU L f V ptsN x P (fun _ => a) τ₀ τ₁ := by
  obtain ⟨w, hw⟩ : ∃ w : ℝ × ℝ → ℍ, w = fun r => gowdyPt P (fun _ => a) (Gowdy.pt r.1 r.2) := ⟨_, rfl⟩
  have hW : IsWave L T0 fun r => (w r : ℂ) := by rw [hw]; exact isWave_of_vacuum hP (fun _ _ => contDiffAt_const) hl pP (fun _ _ _ => rfl) hvac
  have wre : ∀ r, (w r).re = a := fun r => by rw [hw]; rfl
  have wim : ∀ r, (w r).im = Real.exp (-P (Gowdy.pt r.1 r.2)) := fun r => by rw [hw]; rfl
  obtain ⟨E, hE⟩ := fol_shift hL hW h0 h01
  have hall : ∀ η : ℝ, 0 < η → ∀ᶠ ħ in 𝓝[>] (0 : ℝ), FolU L (ptsN ħ) ħ τ₀ τ₁ w E η := fun η hη => by
    obtain ⟨s, s0, s1, hs⟩ := exists_off a (show 0 < η / 2 by positivity)
    have mv : Moves (fun r => s +ᵥ w r) τ₀ τ₁ := fun t ht g hg => by
      by_contra hcon
      push Not at hcon
      obtain ⟨θ, θ', h1⟩ := hne t ht
      refine hg (line_two hs (z := s +ᵥ w (t, θ)) (v := s +ᵥ w (t, θ')) (by rw [UpperHalfPlane.vadd_re, wre, add_comm]) (by rw [UpperHalfPlane.vadd_re, wre, add_comm]) (fun e => h1 ?_) (hcon θ) (hcon θ'))
      have h2 := congrArg UpperHalfPlane.im e
      rw [UpperHalfPlane.vadd_im, UpperHalfPlane.vadd_im, wim, wim] at h2
      exact neg_injective (Real.exp_injective h2)
    obtain ⟨c, hc, n₀, h⟩ := hE s mv (η / 2) (by positivity)
    filter_upwards [self_mem_nhdsWithin, tendsto_ptsN.eventually_ge_atTop n₀, tendsto_ptsN_small.eventually (gt_mem_nhds hc)] with ħ hħ h1 h2
    intro U hU
    obtain ⟨x, x1, x2, x3⟩ := h _ h1 ħ hħ (le_of_lt h2) U hU
    refine ⟨x, x1, fun t ht => ?_, x3⟩
    obtain ⟨ψ, p1, p2⟩ := x2 t ht
    refine ⟨ψ, p1.trans (by linarith), p2.mono fun z hz h0 => ?_⟩
    obtain ⟨g, hg⟩ := hz h0
    refine ⟨g, fun j => ?_⟩
    have e1 := hg j
    have e2 : smp L (ptsN ħ) (fun r => ((s +ᵥ w r : ℍ) : ℂ)) t j = smp L (ptsN ħ) (fun r => (w r : ℂ)) t j + s := by
      show ((s +ᵥ w _ : ℍ) : ℂ) = (w _ : ℂ) + s
      rw [UpperHalfPlane.coe_vadd, add_comm]
    rw [e2] at e1
    have e3 : ((g • z j : ℍ) : ℂ) - smp L (ptsN ħ) (fun r => (w r : ℂ)) t j = (((g • z j : ℍ) : ℂ) - (smp L (ptsN ħ) (fun r => (w r : ℂ)) t j + s)) + s := by ring
    rw [e3]
    refine (norm_add_le _ _).trans_lt ?_
    rw [Complex.norm_real, Real.norm_of_nonneg s0.le]; linarith
  obtain ⟨x, h1, h2, h3⟩ := follow_of_fol hL f V hV hW h0 hall
  refine ⟨x, h1, h2 hF, fun τ hτ v h => ?_⟩
  have := h3 τ hτ v h
  rw [hw] at this
  exact this

/-- **Both halves on a wall**: on one lattice, every polarised Gowdy vacuum metric that is at no time the same round the circle is followed by unit states of bounded energy, and every polarised metric of class `C²` that such states follow obeys `P_tt = e^{−2t} P_θθ`. -/
theorem polarised_both {L : ℝ} (hL : 0 < L) : ∃ V : ℝ → ∀ n : ℕ, ℝ → ℝ → HU n ≃ₗᵢ[ℂ] HU n, (∀ ħ, 0 < ħ → ∀ n, IsUnfoldedFlow L (gRen (fun _ _ => 1) ħ) (cCl ħ) n (V ħ n)) ∧
    (∀ (P lam : Coord 2 → ℝ) (a T0 τ₀ τ₁ : ℝ), (∀ r ∈ late T0, ContDiffAt ℝ 3 P r) → (∀ r ∈ late T0, ContDiffAt ℝ 2 lam r) → (∀ t x, T0 < t → P (Gowdy.pt t (x + L)) = P (Gowdy.pt t x)) →
      IsVacuum (Gowdy.gowdy P (fun _ => a) lam) (Gowdy.base ⁻¹' late T0) → T0 < τ₀ → τ₀ ≤ τ₁ → (∀ t ∈ Icc τ₀ τ₁, ∃ θ θ', P (Gowdy.pt t θ) ≠ P (Gowdy.pt t θ')) → ∃ x, FollowsU L obsO V ptsN x P (fun _ => a) τ₀ τ₁) ∧
    ∀ (P : Coord 2 → ℝ) (a τ₀ τ₁ : ℝ) (x : ∀ ħ, HU (ptsN ħ)), (∀ r : Coord 2, r 0 ∈ Ioo τ₀ τ₁ → ContDiffAt ℝ 2 P r) → (∀ t x, P (Gowdy.pt t (x + L)) = P (Gowdy.pt t x)) → FollowsU L obsO V ptsN x P (fun _ => a) τ₀ τ₁ →
      ∀ r : Coord 2, r 0 ∈ Ioo τ₀ τ₁ → coordPartial 0 (coordPartial 0 P) r = Real.exp (-2 * r 0) * coordPartial 1 (coordPartial 1 P) r := by
  obtain ⟨V, hV, hF⟩ := exists_falling hL
  exact ⟨V, hV, fun P lam a T0 τ₀ τ₁ h1 h2 h3 h4 h5 h6 h7 => polarised_followed hL obsO V hV hF h1 h2 h3 h4 h5 h6 h7, fun P a τ₀ τ₁ x h1 h2 h3 r hr => polarised_wave hL V hV h1 h2 h3 hr⟩

/-- The vacuum equations do not see which constant `P'` is. -/
theorem vacuum_const {P lam : Coord 2 → ℝ} {T0 : ℝ} (a b : ℝ) (hP : ∀ r ∈ late T0, ContDiffAt ℝ 2 P r) (hl : ∀ r ∈ late T0, ContDiffAt ℝ 2 lam r) (h : IsVacuum (Gowdy.gowdy P (fun _ => a) lam) (Gowdy.base ⁻¹' late T0)) :
    IsVacuum (Gowdy.gowdy P (fun _ => b) lam) (Gowdy.base ⁻¹' late T0) := by
  have e : ∀ (d : ℝ) (i : Fin 2), coordPartial i (fun _ : Coord 2 => d) = fun _ => 0 := fun d i => by funext p; simp [coordPartial]
  obtain ⟨h1, h2⟩ := (Gowdy.gowdy_isVacuum_iff (Gowdy.isOpen_late T0) hP (fun _ _ => contDiffAt_const) hl).1 h
  refine (Gowdy.gowdy_isVacuum_iff (Gowdy.isOpen_late T0) hP (fun _ _ => contDiffAt_const) hl).2 ⟨fun r hr => ?_, fun r hr => ?_⟩
  · have := h1 r hr
    simp only [Gowdy.waveP, Gowdy.waveQ, e] at this ⊢; exact this
  · have := h2 r hr
    simp only [Gowdy.density, Gowdy.flux, e] at this ⊢; exact this

/-- **A vacuum universe that lies on the wall `Re = 0` at all times is followed**: one swap fixes it as a whole, it does not meet the condition of the old second half, and unit states of bounded energy follow it. -/
theorem wavy_on_wall (f : ℕ → Obs) (V : ℝ → ∀ n : ℕ, ℝ → ℝ → HU n ≃ₗᵢ[ℂ] HU n)
    (hV : ∀ ħ, 0 < ħ → ∀ n, IsUnfoldedFlow (2 * Real.pi) (gRen (fun _ _ => 1) ħ) (cCl ħ) n (V ħ n)) (hF : ∀ ħ, 0 < ħ → ∀ n, Falls ħ n (V ħ n)) {τ₀ τ₁ : ℝ} (h0 : 0 ≤ τ₀) (h1 : τ₀ < τ₁) :
    (∃ g : W, chi g = -1 ∧ ∀ r, g • gowdyPt (wavyP (-1)) (fun _ => 0) r = gowdyPt (wavyP (-1)) (fun _ => 0) r) ∧ ¬UnfoldedOnly.OffWalls (wavyP (-1)) (fun _ => 0) τ₀ τ₁ ∧ ∃ x, FollowsU (2 * Real.pi) f V ptsN x (wavyP (-1)) (fun _ => 0) τ₀ τ₁ := by
  obtain ⟨a1, -, a3, a4, -, a6, -⟩ := wavy_vacuum_in_table (-1) (2 * Real.pi + 1) (2 * Real.pi + 1) (by linarith)
  obtain ⟨g, g1, g2⟩ := exists_refl.1
  have fx : ∀ r, g • gowdyPt (wavyP (-1)) (fun _ => 0) r = gowdyPt (wavyP (-1)) (fun _ => 0) r := fun r => UpperHalfPlane.ext (by
    rw [g2]
    have hre : (gowdyPt (wavyP (-1)) (fun _ => 0) r).re = 0 := rfl
    exact Complex.ext (by simp [hre]) (by simp))
  refine ⟨⟨g, g1, fx⟩, fun hoff => ?_, polarised_followed Real.two_pi_pos f V hV hF a1 a3 a4 (vacuum_const _ 0 (fun r hr => (a1 r hr).of_le (by norm_num)) a3 a6) (by linarith) h1.le fun t ht => ⟨0, Real.pi, fun e => ?_⟩⟩
  · obtain ⟨t, ht⟩ := exists_between h1
    have h2 := hoff (t, 0) ht
    have h3 : {s : ℝ × ℝ | ∃ g : W, g • gowdyPt (wavyP (-1)) (fun _ => 0) (Gowdy.pt s.1 s.2) ∈ tile} = ∅ := by
      refine eq_empty_of_forall_notMem fun s ⟨k, hk⟩ => ?_
      exact (RH.GravityLaw.WallCrossing.noCopy_iff_swap _).2 ⟨g, g1, fx _⟩ k hk
    rw [h3, closure_empty] at h2; exact h2
  · have hm := three_lt_mode (h0.trans ht.1)
    simp only [wavyP, Gowdy.pt_zero, Gowdy.pt_one, Real.cos_zero, Real.cos_pi] at e
    linarith

end RH.GravityLaw.OnTheWall

#print axioms RH.GravityLaw.OnTheWall.wavy_on_wall
#print axioms RH.GravityLaw.OnTheWall.fol_shift
#print axioms RH.GravityLaw.OnTheWall.polarised_followed
#print axioms RH.GravityLaw.OnTheWall.polarised_both
