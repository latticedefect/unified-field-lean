import Vendor.Whole.Dec31.CurvatureGap.RegionLaws

/-!
# Mixing of every `SU(N)` in every region of spatial links, up to every `B₀ < N²/40`

`RH.GapToStrip.Mix` says: in every region `J` of spatial links, with any boundary, one held link `a ∉ J` moves the mean of a function of
size `≤ 1` of the links at distance `≥ n` from `a` by at most `C κⁿ`. The tree had it for `SU(2)`, `β ≤ 11/25`, from the losses of
plaquettes (`mix_su2`). Here it comes from the curvature of the group, `lipInfl_wilson`, for every `N`.

* `em_tower`: a mean over a region is the mean of the mean over a part of it. `em_turn`: the mean with a turned link is a quotient of means
  without.
* **`mix_of_near`**: the change of the mean of `ψ` is a covariance of `ψ` with the factor of the turned link; average the links nearer than `n`
  first, `ψ` does not see them.
* **`mix_of_lipInfl`**: `Mix` with the rate `1/s` where `14 τ s < 1` (`region_decay`), and the constant `mixK N s x`.
* **`mix_curvature`**: one `C` and one `κ < 1` for every torus, every region, every boundary and every `0 ≤ β ≤ B₀`, for every `B₀ < N²/40`.

Not here: what follows from the mixing for the zeros of the partition function (`MixStrip.lean`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.CurvatureGap

open MeasureTheory StatementsV3 Function Finset RH.GapToStrip RH.GapStrip RH.OneBox RH.SpectralWeight RH.TransferOperator RH.HurwitzGauge

attribute [-instance] Classical.decEq Classical.propDecidable
attribute [local instance 10000] instDecidableEqFin

/-! ## A mean and a turned link -/

section assembly

variable {E P G : Type*} [Fintype E] [DecidableEq E] [Fintype P] [TopologicalSpace G] [T2Space G] [CompactSpace G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] (ν : Measure G) [IsProbabilityMeasure ν] {lk : P → Finset E} {f : P → (E → G) → ℝ} (hf : Act lk f)

omit [Fintype E] [TopologicalSpace G] [T2Space G] [CompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
/-- What does not see each link of `S` does not see `S`. -/
theorem blind_ov {β : Type*} {ψ : (E → G) → β} {S : Finset E} (h : ∀ j ∈ S, ∀ ω u, ψ (update ω j u) = ψ ω) (σ η : E → G) :
    ψ (ov S σ η) = ψ σ := by
  induction S using Finset.induction_on with
  | empty => exact congrArg ψ (funext fun i => by simp [ov])
  | insert a S _ ih =>
    have e : ov (insert a S) σ η = update (ov S σ η) a (η a) := by
      funext i
      unfold ov
      by_cases h : i = a
      · subst h; simp
      · simp [h]
    rw [e, h a (mem_insert_self _ _), ih fun j hj => h j (mem_insert_of_mem hj)]

include hf

theorem cont_em (J : Finset E) (x : ℝ) {F : (E → G) → ℂ} (hF : Continuous F) : Continuous fun η => GapToStrip.em ν f J η x F := by
  have cE : Continuous fun η : E → G => (Real.exp (x * Sf f η) : ℂ) :=
    Complex.continuous_ofReal.comp (Real.continuous_exp.comp (continuous_const.mul (cont_Sf hf)))
  have hc : Continuous (uncurry fun (η ω : E → G) => F (ov J η ω) * (Real.exp (x * Sf f (ov J η ω)) : ℂ)) := (hF.mul cE).comp (cont_ov2 J)
  have h1 : Continuous fun η => ∫ ω, F (ov J η ω) * (Real.exp (x * Sf f (ov J η ω)) : ℂ) ∂(RH.PatchGap.pr ν E) := by
    simpa using continuous_parametric_integral_of_continuous (μ := RH.PatchGap.pr ν E) hc isCompact_univ
  have h2 : Continuous fun η => (Zr ν f J η x : ℂ) := by simp only [← Zf_real]; exact cont_Zf ν hf J _
  exact h1.div h2 fun η => Complex.ofReal_ne_zero.2 (Zr_pos ν hf J η x).ne'

/-- **A mean over a region is the mean of the mean over a part of it.** -/
theorem em_tower {J' J : Finset E} (h : J' ⊆ J) (σ : E → G) (x : ℝ) {F : (E → G) → ℂ} (hF : Continuous F) :
    GapToStrip.em ν f J σ x F = GapToStrip.em ν f J σ x fun η => GapToStrip.em ν f J' η x F := by
  have cE : Continuous fun η : E → G => (Real.exp (x * Sf f η) : ℂ) :=
    Complex.continuous_ofReal.comp (Real.continuous_exp.comp (continuous_const.mul (cont_Sf hf)))
  have t1 := tower ν h σ (F := fun η => F η * (Real.exp (x * Sf f η) : ℂ)) (hF.mul cE)
  have t2 := tower ν h σ (F := fun η => GapToStrip.em ν f J' η x F * (Real.exp (x * Sf f η) : ℂ)) ((cont_em ν hf J' x hF).mul cE)
  have e1 : ∀ η ω', GapToStrip.em ν f J' (ov J' η ω') x F = GapToStrip.em ν f J' η x F := fun η ω' => by unfold GapToStrip.em Zr; simp only [ov_same]
  have e2 : ∀ η, ∫ ω', GapToStrip.em ν f J' (ov J' η ω') x F * (Real.exp (x * Sf f (ov J' η ω')) : ℂ) ∂(RH.PatchGap.pr ν E) =
      ∫ ω', F (ov J' η ω') * (Real.exp (x * Sf f (ov J' η ω')) : ℂ) ∂(RH.PatchGap.pr ν E) := fun η => by
    simp only [e1]
    rw [integral_const_mul]
    have e3 : ∫ ω', (Real.exp (x * Sf f (ov J' η ω')) : ℂ) ∂(RH.PatchGap.pr ν E) = Zr ν f J' η x := integral_ofReal
    rw [e3]
    exact div_mul_cancel₀ _ (Complex.ofReal_ne_zero.2 (Zr_pos ν hf J' _ _).ne')
  simp only [e2] at t2
  exact congrArg (· / (Zr ν f J σ x : ℂ)) (t1.trans t2.symm)

/-- **The mean with a turned link is a quotient of means without.** -/
theorem em_turn {J : Finset E} {a : E} (ha : a ∉ J) (σ : E → G) (v : G) (x : ℝ) {ψ : (E → G) → ℂ} (hψ : ∀ ω u, ψ (update ω a u) = ψ ω) :
    GapToStrip.em ν f J (update σ a v) x ψ = GapToStrip.em ν f J σ x (fun ω => ψ ω * (turnW f x a v ω : ℂ)) / GapToStrip.em ν f J σ x fun ω => (turnW f x a v ω : ℂ) := by
  have hZ : (Zr ν f J σ x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Zr_pos ν hf J σ x).ne'
  have e1 : ∀ ω, ψ (ov J (update σ a v) ω) * (Real.exp (x * Sf f (ov J (update σ a v) ω)) : ℂ) =
      ψ (ov J σ ω) * (turnW f x a v (ov J σ ω) : ℂ) * (Real.exp (x * Sf f (ov J σ ω)) : ℂ) := fun ω => by
    rw [ov_turn ha, hψ, mul_assoc, ← Complex.ofReal_mul]
    congr 2
    unfold turnW
    rw [← Real.exp_add]; congr 1; ring
  rw [q_mean ν ha]
  unfold qT GapToStrip.em
  rw [Complex.ofReal_div, div_div_div_cancel_right₀ hZ]
  simp only [e1]

/-- **Mixing from the decay of one factor.** If the mean of the factor of `a` over the part `J'` of the region moves by at most `δ` with the
rest of the region, one held link moves the mean of what does not see `a` and `J'` by at most `K δ`. -/
theorem mix_of_near {J' J : Finset E} (h : J' ⊆ J) {a : E} (ha : a ∉ J) (σ : E → G) (v : G) {x K δ : ℝ} (hK : 0 < K)
    (hlo : ∀ ω, K⁻¹ ≤ turnW f x a v ω)
    (hδ : ∀ ω ω', ‖GapToStrip.em ν f J' (ov J σ ω) x (fun η => (turnW f x a v η : ℂ)) - GapToStrip.em ν f J' (ov J σ ω') x fun η => (turnW f x a v η : ℂ)‖ ≤ δ)
    {ψ : (E → G) → ℂ} (cψ : Continuous ψ) (bψ : ∀ ω, ‖ψ ω‖ ≤ 1) (hψa : ∀ ω u, ψ (update ω a u) = ψ ω)
    (hψJ : ∀ j ∈ J', ∀ ω u, ψ (update ω j u) = ψ ω) :
    ‖GapToStrip.em ν f J (update σ a v) x ψ - GapToStrip.em ν f J σ x ψ‖ ≤ K * δ := by
  have cS := cont_Sf hf
  have ct : Continuous fun ω => (turnW f x a v ω : ℂ) := Complex.continuous_ofReal.comp
    (Real.continuous_exp.comp (continuous_const.mul ((cS.comp (continuous_id.update a continuous_const)).sub cS)))
  set t : (E → G) → ℂ := fun ω => (turnW f x a v ω : ℂ) with ht
  set H : (E → G) → ℂ := fun η => GapToStrip.em ν f J' η x t with hH
  have cH : Continuous H := cont_em ν hf J' x ct
  have c1 : Continuous fun ω => ψ ω * t ω := cψ.mul ct
  have c2 : Continuous fun ω => ψ ω * H ω := cψ.mul cH
  set m := GapToStrip.em ν f J σ x t with hm
  have c3 : Continuous fun ω => m * ψ ω := continuous_const.mul cψ
  have hmH : m = GapToStrip.em ν f J σ x H := em_tower ν hf h σ x ct
  -- the mean is not small
  have hm0 : K⁻¹ ≤ ‖m‖ := by
    have hZ := Zr_pos ν hf J σ x
    have hZ' := Zr_pos ν hf J (update σ a v) x
    have e1 : m = (qT ν f J x a v σ : ℂ) := q_mean ν ha x v σ
    rw [e1, Complex.norm_real]
    refine le_trans ?_ (le_abs_self _)
    unfold qT
    rw [le_div_iff₀ hZ]
    unfold Zr
    rw [← integral_const_mul]
    have cE : ∀ σ : E → G, Continuous fun ω => Real.exp (x * Sf f (ov J σ ω)) := fun σ =>
      Real.continuous_exp.comp (continuous_const.mul (cS.comp (continuous_ov J σ)))
    refine integral_mono (integrable_cont _ (continuous_const.mul (cE σ))) (integrable_cont _ (cE _)) fun ω => ?_
    have h1 := hlo (ov J σ ω)
    have e2 : Real.exp (x * Sf f (ov J (update σ a v) ω)) = turnW f x a v (ov J σ ω) * Real.exp (x * Sf f (ov J σ ω)) := by
      rw [ov_turn ha]; unfold turnW; rw [← Real.exp_add]; congr 1; ring
    show K⁻¹ * _ ≤ Real.exp _
    rw [e2]
    exact mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
  have hm1 : m ≠ 0 := norm_pos_iff.1 ((inv_pos.2 hK).trans_le hm0)
  -- average the near links first
  have e1 : GapToStrip.em ν f J σ x (fun ω => ψ ω * t ω) = GapToStrip.em ν f J σ x fun ω => ψ ω * H ω := by
    rw [em_tower ν hf h σ x c1]
    congr 1; funext η
    have : ∀ ω', ψ (ov J' η ω') = ψ η := fun ω' => blind_ov hψJ η ω'
    show GapToStrip.em ν f J' η x (fun ω => ψ ω * t ω) = ψ η * GapToStrip.em ν f J' η x t
    rw [← em_mul]
    unfold GapToStrip.em
    simp only [this]
  have e2 : GapToStrip.em ν f J (update σ a v) x ψ - GapToStrip.em ν f J σ x ψ = GapToStrip.em ν f J σ x (fun ω => ψ ω * H ω - m * ψ ω) / m := by
    have e3 : GapToStrip.em ν f J (update σ a v) x ψ = GapToStrip.em ν f J σ x (fun ω => ψ ω * t ω) / m := em_turn ν hf ha σ v x hψa
    rw [e3, em_sub ν hf c2 c3, em_mul, ← e1, sub_div, mul_div_cancel_left₀ _ hm1]
  have h2 : ‖GapToStrip.em ν f J σ x (fun ω => ψ ω * H ω - m * ψ ω) - 0‖ ≤ δ :=
    em_near ν hf (h := fun ω => ψ ω * H ω - m * ψ ω) (c2.sub c3) fun ω => by
      have h3 : ‖m - H (ov J σ ω)‖ ≤ δ := by
        rw [hmH]; exact em_near ν hf cH fun ω' => hδ ω' ω
      rw [sub_zero, mul_comm m, ← mul_sub, norm_mul, norm_sub_rev]
      calc _ ≤ 1 * ‖m - H (ov J σ ω)‖ := mul_le_mul_of_nonneg_right (bψ _) (norm_nonneg _)
        _ ≤ δ := by rw [one_mul]; exact h3
  rw [sub_zero] at h2
  have hδ0 : 0 ≤ δ := (norm_nonneg _).trans h2
  rw [e2, norm_div, div_le_iff₀ (norm_pos_iff.2 hm1)]
  refine h2.trans ?_
  have h4 : 1 ≤ K * ‖m‖ := by rwa [← inv_le_iff_one_le_mul₀' hK]
  nlinarith

omit hf in
/-- The mean of a real function, in the two notations. -/
theorem em_ofReal {N : ℕ} {f : P → (E → SUN N) → ℝ} (J : Finset E) (η : E → SUN N) (x : ℝ) (φ : (E → SUN N) → ℝ) :
    GapToStrip.em (sunHaar N) f J η x (fun ω => (φ ω : ℂ)) = (endMean (fun η => Real.exp (x * Sf f η)) J η φ : ℂ) := by
  unfold GapToStrip.em endMean mean Zr
  rw [Complex.ofReal_div]
  congr 1
  refine Eq.trans ?_ (integral_ofReal (𝕜 := ℂ) (μ := RH.PatchGap.pr (sunHaar N) E) (f := fun ω => φ (ov J η ω) * Real.exp (x * Sf f (ov J η ω))))
  congr 1; funext ω; exact (Complex.ofReal_mul _ _).symm

end assembly

/-! ## The mixing -/

/-- The constant of the mixing. -/
def mixK (N : ℕ) (s x : ℝ) : ℝ := Real.exp (12 * x) * (2 * (2 * Real.sqrt N) * (24 * (s * slopeK x)))

theorem mixK_mono {N : ℕ} {s x y : ℝ} (hs : 0 ≤ s) (hx : 0 ≤ x) (h : x ≤ y) : mixK N s x ≤ mixK N s y := by
  have h1 : Real.exp (12 * x) ≤ Real.exp (12 * y) := Real.exp_le_exp.2 (by linarith)
  have h2 : slopeK x ≤ slopeK y := mul_le_mul h1 (by linarith) (by linarith) (Real.exp_pos _).le
  have h3 := slopeK_nonneg hx
  unfold mixK
  gcongr

section torus

variable {N : ℕ} {X : Type} [AddCommGroup X] [Fintype X] [DecidableEq X] {e : Fin 4 → X} {T : ℕ}

/-- **Mixing from the influence of one plaquette**: `14 τ s < 1` gives the rate `1/s`. -/
theorem mix_of_lipInfl (hN : 1 ≤ N) (hT : Tor X e T) {x : ℝ} (hx : 0 ≤ x) {τ s : ℝ} (hτ : LipInfl (wilson N hx) τ) (hs : 1 ≤ s)
    (hα : τ * (14 * s) < 1) : Mix (sunHaar N) (trS (shA e) N) (spat X) (GapToStrip.far e) x (mixK N s x) s⁻¹ := by
  intro J hJ a ha σ v n hn ψ cψ bψ hψ
  refine (mix_of_near (sunHaar N) (act_trS (e := e) N) (J' := nearJ e J a n) (filter_subset _ _) ha σ v (Real.exp_pos (12 * x))
    (fun ω => (turnW_bounds hx a v ω).1) (δ := 2 * (2 * Real.sqrt N) * (24 * (s * slopeK x) / s ^ n)) (fun ω ω' => ?_) cψ bψ
    (hψ a (by rw [far_self]; omega)) fun j hj => hψ j (mem_filter.1 hj).2).trans (le_of_eq ?_)
  · rw [em_ofReal, em_ofReal, ← Complex.ofReal_sub, Complex.norm_real]
    exact region_decay hN hT hx hτ hs hα hJ ha σ v n ω ω'
  · unfold mixK; rw [inv_pow]; ring

/-- `τ = κ/(N/2 − 6κ)`, `κ = β/N`, grows with `β`. -/
theorem tau_mono {κ κ' m : ℝ} (h0 : 0 ≤ κ) (h : κ ≤ κ') (h6 : 6 * κ' < m) : κ / (m - 6 * κ) ≤ κ' / (m - 6 * κ') :=
  div_le_div₀ (h0.trans h) h (by linarith) (by linarith)

end torus

/-- **The mixing with one constant and one rate**: on every torus, in every region of spatial links, with any boundary, at `0 ≤ β ≤ B₀`. -/
def MixTo (N : ℕ) (B₀ C κ : ℝ) : Prop := ∀ (X : Type) [AddCommGroup X] [Fintype X] [DecidableEq X] (e : Fin 4 → X) (T : ℕ), Tor X e T →
  ∀ β : ℝ, 0 ≤ β → β ≤ B₀ → Mix (sunHaar N) (trS (shA e) N) (spat X) (GapToStrip.far e) β C κ

/-- **Every `SU(N)` mixes in every region of spatial links**, with any boundary, on every torus, for `0 ≤ β ≤ B₀`, for every `B₀ < N²/40`. -/
theorem mix_curvature {N : ℕ} (hN : 1 ≤ N) {B₀ : ℝ} (hB0 : 0 ≤ B₀) (hB : B₀ < (N : ℝ) ^ 2 / 40) :
    ∃ C κ : ℝ, 0 < C ∧ 0 < κ ∧ κ < 1 ∧ MixTo N B₀ C κ := by
  obtain ⟨h6, h14⟩ := range_facts hN hB0 hB
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  set τ₀ := B₀ / N / (N / 2 - 6 * (B₀ / N)) with hτ₀
  have hτ0 : 0 ≤ τ₀ := div_nonneg (by positivity) (by linarith)
  -- room for a rate
  set s := 2 / (1 + 14 * τ₀) with hs
  have hd : 0 < 1 + 14 * τ₀ := by positivity
  have hs1 : 1 < s := by rw [hs, lt_div_iff₀ hd]; linarith
  have hs0 : 0 < s := by linarith
  have hα : τ₀ * (14 * s) < 1 := by
    rw [hs, show τ₀ * (14 * (2 / (1 + 14 * τ₀))) = 28 * τ₀ / (1 + 14 * τ₀) by ring, div_lt_one hd]; linarith
  have hK0 : 0 ≤ mixK N s B₀ := by
    have := slopeK_nonneg hB0
    unfold mixK; positivity
  refine ⟨mixK N s B₀ + 1, s⁻¹, by linarith, inv_pos.2 hs0, inv_lt_one_of_one_lt₀ hs1, fun X _ _ _ e T hT β hβ hβ2 => ?_⟩
  have h1 := lipInfl_wilson (by omega : N ≠ 0) hβ (range_facts hN hβ (hβ2.trans_lt hB)).1
  have h2 : β / N / (N / 2 - 6 * (β / N)) ≤ τ₀ := tau_mono (by positivity) (by gcongr) h6
  have h3 : β / N / (N / 2 - 6 * (β / N)) * (14 * s) < 1 := (mul_le_mul_of_nonneg_right h2 (by positivity)).trans_lt hα
  intro J hJ a ha σ v n hn ψ cψ bψ hψ
  refine (mix_of_lipInfl hN hT hβ h1 hs1.le h3 J hJ a ha σ v n hn ψ cψ bψ hψ).trans ?_
  exact mul_le_mul_of_nonneg_right ((mixK_mono hs0.le hβ hβ2).trans (by linarith)) (by positivity)

end RH.CurvatureGap

end

#print axioms RH.CurvatureGap.mix_curvature
