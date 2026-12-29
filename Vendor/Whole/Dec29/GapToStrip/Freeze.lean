import Vendor.Whole.Dec25.PatchGap.PatchDecay
import Mathlib.Logic.Function.DependsOn

/-!
# Regions with a held boundary, at a complex coupling

A finite system of links `E` and plaquettes `P`, each a real function `|f p| ≤ 1` of the links `lk p` (`Act`). A region `J` is live and the links off it are held at `σ` (`ov`, `HeatBath.lean`). `Zf J σ z = ∫ e^{z S}`, and `DD J σ = Zf J σ (x + iy) / Zf J σ x` compares the complex coupling with the real one below it.

* `tower`, **`DD_tower`**: `DD` of a region is the mean, in the real theory, of `DD` of a part of it.
* **`DD_free`**: links that share no plaquette with the live region turn `DD` by a phase `e^{iyΔ}`, `|Δ| ≤ 2d` for each.
* `Mix`: mixing at a real coupling, for every region and every boundary. The induction that uses it is `Region.lean`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.GapToStrip

open MeasureTheory Function Finset RH.SpectralWeight RH.PatchGap

section basics

variable {E P G : Type*} [Fintype E] [DecidableEq E] [Fintype P] [TopologicalSpace G] [T2Space G] [CompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] (ν : Measure G) [IsProbabilityMeasure ν]

/-- Plaquette functions. -/
structure Act (lk : P → Finset E) (f : P → (E → G) → ℝ) : Prop where
  cont : ∀ p, Continuous (f p)
  le : ∀ p ω, |f p ω| ≤ 1
  dep : ∀ p, DependsOn (f p) (↑(lk p) : Set E)

/-- The action. -/
def Sf (f : P → (E → G) → ℝ) (ω : E → G) : ℝ := ∑ p, f p ω

/-- **The partition function of the live region `J`**, the rest held at `σ`. -/
def Zf (f : P → (E → G) → ℝ) (J : Finset E) (σ : E → G) (z : ℂ) : ℂ := ∫ ω, Complex.exp (z * Sf f (ov J σ ω)) ∂pr ν E

/-- The same at a real coupling. -/
def Zr (f : P → (E → G) → ℝ) (J : Finset E) (σ : E → G) (x : ℝ) : ℝ := ∫ ω, Real.exp (x * Sf f (ov J σ ω)) ∂pr ν E

/-- The mean in the region at a real coupling. -/
def em (f : P → (E → G) → ℝ) (J : Finset E) (σ : E → G) (x : ℝ) (h : (E → G) → ℂ) : ℂ := (∫ ω, h (ov J σ ω) * (Real.exp (x * Sf f (ov J σ ω)) : ℂ) ∂pr ν E) / Zr ν f J σ x

/-- **The complex coupling against the real one below it.** -/
def DD (f : P → (E → G) → ℝ) (β : ℂ) (J : Finset E) (σ : E → G) : ℂ := Zf ν f J σ β / Zr ν f J σ β.re

/-! ## Overwriting -/

omit [Fintype E] [TopologicalSpace G] [T2Space G] [CompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
theorem ov_ov {J' J : Finset E} (h : J' ⊆ J) (σ ω ω' : E → G) : ov J σ (ov J' ω ω') = ov J' (ov J σ ω) ω' := by
  funext i
  unfold ov
  by_cases h1 : i ∈ J'
  · simp [h1, h h1]
  · simp [h1]

omit [Fintype E] [TopologicalSpace G] [T2Space G] [CompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
theorem ov_same (J : Finset E) (σ ω ω' : E → G) : ov J (ov J σ ω) ω' = ov J σ ω' := by
  funext i; unfold ov; by_cases h : i ∈ J <;> simp [h]

omit [Fintype E] [TopologicalSpace G] [T2Space G] [CompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
theorem ov_congr {J : Finset E} {σ σ' : E → G} (h : ∀ i, i ∉ J → σ i = σ' i) (ω : E → G) : ov J σ ω = ov J σ' ω := by
  funext i; unfold ov; by_cases hi : i ∈ J <;> simp [hi, h i]

omit [Fintype E] [TopologicalSpace G] [T2Space G] [CompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
theorem ov_turn {J : Finset E} {a : E} (ha : a ∉ J) (σ ω : E → G) (v : G) : ov J (update σ a v) ω = update (ov J σ ω) a v := by
  funext i
  unfold ov
  by_cases h : i = a
  · subst h; simp [ha]
  · simp [h]

omit [Fintype E] [T2Space G] [CompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
theorem cont_ov2 (J : Finset E) : Continuous fun p : (E → G) × (E → G) => ov J p.1 p.2 := by
  refine continuous_pi fun i => ?_
  unfold ov
  by_cases h : i ∈ J
  · simp only [h, if_true]; exact (continuous_apply i).comp continuous_snd
  · simp only [h, if_false]; exact (continuous_apply i).comp continuous_fst

/-- **Drawing the links of `J` anew does not change the product measure.** -/
theorem resample_preserving (J : Finset E) : MeasurePreserving (fun p : (E → G) × (E → G) => ov J p.1 p.2) ((pr ν E).prod (pr ν E)) (pr ν E) := by
  have hm : Measurable fun p : (E → G) × (E → G) => ov J p.1 p.2 := (cont_ov2 J).measurable
  refine ⟨hm, (Measure.pi_eq fun s hs => ?_).symm⟩
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs)]
  have e : (fun p : (E → G) × (E → G) => ov J p.1 p.2) ⁻¹' Set.univ.pi s = (Set.univ.pi fun i => if i ∈ J then Set.univ else s i) ×ˢ (Set.univ.pi fun i => if i ∈ J then s i else Set.univ) := by
    ext p
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_prod, ov]
    rw [← forall_and]
    refine forall_congr' fun i => ?_
    by_cases h : i ∈ J <;> simp [h]
  rw [e, Measure.prod_prod, Measure.pi_pi, Measure.pi_pi, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  by_cases h : i ∈ J <;> simp [h]

theorem intC {F : (E → G) → ℂ} (hF : Continuous F) : Integrable F (pr ν E) := hF.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- **The tower**: a mean over `J` is a mean over `J` of the mean over a part `J'` of it. -/
theorem tower {J' J : Finset E} (h : J' ⊆ J) (σ : E → G) {F : (E → G) → ℂ} (hF : Continuous F) :
    ∫ ω, F (ov J σ ω) ∂pr ν E = ∫ ω, ∫ ω', F (ov J' (ov J σ ω) ω') ∂pr ν E ∂pr ν E := by
  have hp := resample_preserving ν J' (E := E)
  have c1 : Continuous fun ω => F (ov J σ ω) := hF.comp (continuous_ov J σ)
  have c2 : Continuous fun p : (E → G) × (E → G) => F (ov J σ (ov J' p.1 p.2)) := c1.comp (cont_ov2 J')
  have e := integral_map (μ := (pr ν E).prod (pr ν E)) hp.measurable.aemeasurable (f := fun ω => F (ov J σ ω)) c1.aestronglyMeasurable
  rw [hp.map_eq] at e
  rw [e, integral_prod _ (c2.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
  simp only [ov_ov h]

variable {lk : P → Finset E} {f : P → (E → G) → ℝ} (hf : Act lk f)
include hf

omit [Fintype E] [DecidableEq E] [T2Space G] [CompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
theorem cont_Sf : Continuous (Sf f) := continuous_finsetSum _ fun p _ => hf.cont p

theorem Zr_pos (J : Finset E) (σ : E → G) (x : ℝ) : 0 < Zr ν f J σ x :=
  int_pos _ (Real.continuous_exp.comp (continuous_const.mul ((cont_Sf hf).comp (continuous_ov J σ)))) fun _ => Real.exp_pos _

omit hf in
theorem Zf_real (J : Finset E) (σ : E → G) (x : ℝ) : Zf ν f J σ x = Zr ν f J σ x := by
  unfold Zf Zr
  refine Eq.trans ?_ (integral_ofReal (𝕜 := ℂ) (μ := pr ν E) (f := fun ω => Real.exp (x * Sf f (ov J σ ω))))
  congr 1; funext ω; simp

theorem cont_Zf (J : Finset E) (z : ℂ) : Continuous fun σ => Zf ν f J σ z := by
  have hc : Continuous (uncurry fun (σ ω : E → G) => Complex.exp (z * Sf f (ov J σ ω))) :=
    (continuous_const.mul (Complex.continuous_ofReal.comp ((cont_Sf hf).comp (cont_ov2 J)))).cexp
  show Continuous fun σ => ∫ ω, Complex.exp (z * Sf f (ov J σ ω)) ∂pr ν E
  simpa using continuous_parametric_integral_of_continuous (μ := pr ν E) hc isCompact_univ

theorem cont_DD (β : ℂ) (J : Finset E) : Continuous fun σ => DD ν f β J σ := by
  unfold DD
  refine (cont_Zf ν hf J β).div ?_ fun σ => Complex.ofReal_ne_zero.2 (Zr_pos ν hf J σ _).ne'
  simp only [← Zf_real]
  exact cont_Zf ν hf J _

omit hf in
theorem DD_congr {β : ℂ} {J : Finset E} {σ σ' : E → G} (h : ∀ i, i ∉ J → σ i = σ' i) : DD ν f β J σ = DD ν f β J σ' := by
  unfold DD Zf Zr
  simp only [ov_congr h]

/-- **`D` of a region is the real mean of `D` of a part of it.** -/
theorem DD_tower {β : ℂ} {J' J : Finset E} (h : J' ⊆ J) (σ : E → G) : DD ν f β J σ = em ν f J σ β.re (DD ν f β J') := by
  have cS := cont_Sf hf
  have cE : Continuous fun η : E → G => (Real.exp (β.re * Sf f η) : ℂ) := Complex.continuous_ofReal.comp (Real.continuous_exp.comp (continuous_const.mul cS))
  have cD := cont_DD ν hf β J'
  unfold em
  rw [tower ν h σ (F := fun η => DD ν f β J' η * (Real.exp (β.re * Sf f η) : ℂ)) (cD.mul cE)]
  have e : ∀ ω, ∫ ω', DD ν f β J' (ov J' (ov J σ ω) ω') * (Real.exp (β.re * Sf f (ov J' (ov J σ ω) ω')) : ℂ) ∂pr ν E = Zf ν f J' (ov J σ ω) β := fun ω => by
    have e1 : ∀ ω', DD ν f β J' (ov J' (ov J σ ω) ω') = DD ν f β J' (ov J σ ω) := fun ω' => DD_congr ν fun i hi => by unfold ov; simp [hi]
    simp only [e1]
    rw [integral_const_mul]
    have e2 : ∫ ω', (Real.exp (β.re * Sf f (ov J' (ov J σ ω) ω')) : ℂ) ∂pr ν E = Zr ν f J' (ov J σ ω) β.re := integral_ofReal
    rw [e2]
    exact div_mul_cancel₀ _ (Complex.ofReal_ne_zero.2 (Zr_pos ν hf J' _ _).ne')
  simp only [e]
  unfold DD
  congr 1
  unfold Zf
  exact tower ν h σ (F := fun η => Complex.exp (β * Sf f η)) (continuous_const.mul (Complex.continuous_ofReal.comp cS)).cexp

/-- A mean is near `c` where the function is. -/
theorem em_near {J : Finset E} {σ : E → G} {x : ℝ} {h : (E → G) → ℂ} (hh : Continuous h) {c : ℂ} {m : ℝ} (hm : ∀ ω, ‖h (ov J σ ω) - c‖ ≤ m) : ‖em ν f J σ x h - c‖ ≤ m := by
  have cE : Continuous fun ω => Real.exp (x * Sf f (ov J σ ω)) := Real.continuous_exp.comp (continuous_const.mul ((cont_Sf hf).comp (continuous_ov J σ)))
  have hZ := Zr_pos ν hf J σ x
  have hZ' : (Zr ν f J σ x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hZ.ne'
  have ch : Continuous fun ω => h (ov J σ ω) := hh.comp (continuous_ov J σ)
  have cEc : Continuous fun ω => (Real.exp (x * Sf f (ov J σ ω)) : ℂ) := Complex.continuous_ofReal.comp cE
  have e2 : ∫ ω, (Real.exp (x * Sf f (ov J σ ω)) : ℂ) ∂pr ν E = Zr ν f J σ x := integral_ofReal
  have e : em ν f J σ x h - c = (∫ ω, (h (ov J σ ω) - c) * (Real.exp (x * Sf f (ov J σ ω)) : ℂ) ∂pr ν E) / Zr ν f J σ x := by
    unfold em
    have i1 : Integrable (fun ω => h (ov J σ ω) * (Real.exp (x * Sf f (ov J σ ω)) : ℂ)) (pr ν E) := intC ν (ch.mul cEc)
    have i2 : Integrable (fun ω => c * (Real.exp (x * Sf f (ov J σ ω)) : ℂ)) (pr ν E) := intC ν (continuous_const.mul cEc)
    simp only [sub_mul]
    rw [integral_sub i1 i2, integral_const_mul, e2, sub_div, mul_div_cancel_right₀ _ hZ']
  rw [e, norm_div, Complex.norm_real, Real.norm_of_nonneg hZ.le, div_le_iff₀ hZ]
  calc _ ≤ ∫ ω, m * Real.exp (x * Sf f (ov J σ ω)) ∂pr ν E := norm_integral_le_of_norm_le (integrable_cont _ (continuous_const.mul cE)) (Filter.Eventually.of_forall fun ω => by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
        exact mul_le_mul_of_nonneg_right (hm ω) (Real.exp_pos _).le)
    _ = _ := integral_const_mul _ _

theorem em_sub {J : Finset E} {σ : E → G} {x : ℝ} {h k : (E → G) → ℂ} (hh : Continuous h) (hk : Continuous k) : em ν f J σ x (fun η => h η - k η) = em ν f J σ x h - em ν f J σ x k := by
  have cE : Continuous fun ω => (Real.exp (x * Sf f (ov J σ ω)) : ℂ) := Complex.continuous_ofReal.comp (Real.continuous_exp.comp (continuous_const.mul ((cont_Sf hf).comp (continuous_ov J σ))))
  have i1 : Integrable (fun ω => h (ov J σ ω) * (Real.exp (x * Sf f (ov J σ ω)) : ℂ)) (pr ν E) := intC ν ((hh.comp (continuous_ov J σ)).mul cE)
  have i2 : Integrable (fun ω => k (ov J σ ω) * (Real.exp (x * Sf f (ov J σ ω)) : ℂ)) (pr ν E) := intC ν ((hk.comp (continuous_ov J σ)).mul cE)
  unfold em
  simp only [sub_mul]
  rw [integral_sub i1 i2, sub_div]

omit hf in
theorem em_mul {J : Finset E} {σ : E → G} {x : ℝ} (c : ℂ) (h : (E → G) → ℂ) : em ν f J σ x (fun η => c * h η) = c * em ν f J σ x h := by
  unfold em
  simp only [mul_assoc]
  rw [integral_const_mul, mul_div_assoc]

/-! ## Turning links that the live region does not see -/

/-- **Links that share no plaquette with the live region turn `D` by a phase.** -/
theorem DD_free {β : ℂ} {J T : Finset E} {σ σ' : E → G} (hT : ∀ i, i ∉ T → σ i = σ' i) (hs : ∀ p, ∀ i ∈ lk p, i ∈ T → ∀ j ∈ lk p, j ∉ J) {d : ℕ} (hd : ∀ a, (univ.filter fun p => a ∈ lk p).card ≤ d) :
    ‖DD ν f β J σ' - DD ν f β J σ‖ ≤ |β.im| * (2 * d * T.card) * ‖DD ν f β J σ‖ := by
  classical
  set B := T.biUnion fun a => univ.filter fun p => a ∈ lk p with hB
  set Δ : ℝ := ∑ p ∈ B, (f p σ' - f p σ) with hΔ
  have hS : ∀ ω, Sf f (ov J σ' ω) = Δ + Sf f (ov J σ ω) := fun ω => by
    rw [← sub_eq_iff_eq_add, hΔ]
    unfold Sf
    rw [← sum_sub_distrib]
    symm
    refine sum_subset_zero_on_sdiff (subset_univ B) (fun p hp => ?_) fun p hp => ?_
    · have hp' : ∀ i ∈ lk p, i ∉ T := fun i hi hiT => (mem_sdiff.1 hp).2 (mem_biUnion.2 ⟨i, hiT, mem_filter.2 ⟨mem_univ _, hi⟩⟩)
      rw [hf.dep p (x := ov J σ' ω) (y := ov J σ ω) fun i hi => by unfold ov; rw [hT i (hp' i hi)], sub_self]
    · obtain ⟨a, ha, hp⟩ := mem_biUnion.1 hp
      have hj := hs p a (mem_filter.1 hp).2 ha
      rw [hf.dep p (x := ov J σ' ω) (y := σ') fun j h => by unfold ov; rw [if_neg (hj j h)], hf.dep p (x := ov J σ ω) (y := σ) fun j h => by unfold ov; rw [if_neg (hj j h)]]
  have hB1 : (B.card : ℝ) ≤ d * T.card := by
    have h1 : B.card ≤ T.card * d := card_biUnion_le_card_mul _ _ _ fun a _ => hd a
    calc (B.card : ℝ) ≤ ((T.card * d : ℕ) : ℝ) := by exact_mod_cast h1
      _ = _ := by push_cast; ring
  have hΔ1 : |Δ| ≤ 2 * d * T.card := by
    calc |Δ| ≤ ∑ p ∈ B, |f p σ' - f p σ| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _p ∈ B, (2 : ℝ) := sum_le_sum fun p _ => by
          have h1 := abs_le.1 (hf.le p σ'); have h2 := abs_le.1 (hf.le p σ)
          rw [abs_le]; constructor <;> linarith
      _ = B.card * 2 := by rw [sum_const, nsmul_eq_mul]
      _ ≤ _ := by linarith
  have z1 : Zf ν f J σ' β = Complex.exp (β * Δ) * Zf ν f J σ β := by
    unfold Zf
    rw [← integral_const_mul]
    congr 1; funext ω
    rw [hS, ← Complex.exp_add]; congr 1; push_cast; ring
  have z2 : Zr ν f J σ' β.re = Real.exp (β.re * Δ) * Zr ν f J σ β.re := by
    unfold Zr
    rw [← integral_const_mul]
    congr 1; funext ω
    rw [hS, ← Real.exp_add]; congr 1; ring
  have e : DD ν f β J σ' = Complex.exp (Complex.I * (β.im * Δ : ℝ)) * DD ν f β J σ := by
    unfold DD
    rw [z1, z2]
    have h0 : (Zr ν f J σ β.re : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Zr_pos ν hf J σ _).ne'
    have h1 : (Real.exp (β.re * Δ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne'
    have h2 : Complex.exp (β * Δ) = Complex.exp (Complex.I * (β.im * Δ : ℝ)) * (Real.exp (β.re * Δ) : ℂ) := by
      rw [Complex.ofReal_exp, ← Complex.exp_add]; congr 1
      conv_lhs => rw [← Complex.re_add_im β]
      push_cast; ring
    rw [h2]
    push_cast at h0 h1 ⊢
    field_simp
  rw [e, ← sub_one_mul, norm_mul]
  refine mul_le_mul_of_nonneg_right ((Real.norm_exp_I_mul_ofReal_sub_one_le).trans ?_) (norm_nonneg _)
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul_of_nonneg_left hΔ1 (abs_nonneg _)

end basics

/-- **Mixing at the coupling `x`**, for every region in `Λ` and every boundary: one held link moves the mean of what lies at the distance `n` by at most `C κⁿ`. -/
def Mix {E P G : Type*} [Fintype E] [DecidableEq E] [Fintype P] [TopologicalSpace G] [MeasurableSpace G] (ν : Measure G) (f : P → (E → G) → ℝ) (Λ : Finset E) (t : E → E → ℕ) (x C κ : ℝ) : Prop :=
  ∀ J ⊆ Λ, ∀ a, a ∉ J → ∀ (σ : E → G) (v : G) (n : ℕ), 1 ≤ n → ∀ ψ : (E → G) → ℂ, Continuous ψ → (∀ ω, ‖ψ ω‖ ≤ 1) → (∀ j, t a j < n → ∀ ω u, ψ (update ω j u) = ψ ω) →
    ‖em ν f J (update σ a v) x ψ - em ν f J σ x ψ‖ ≤ C * κ ^ n

end RH.GapToStrip

end
