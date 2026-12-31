import Vendor.Whole.Dec29.TwistedTorus.Squares

/-!
# Fixing the gauge exactly by a frame that turns with the field

Tom, 2026-12-31: "Widen the window".

In the tree gauge a link of the twisted box is the sum of the faces on its way to the tree, so it fluctuates more the larger the box. A gauge in which every link fluctuates like `1/√β` needs a frame at each site that is read off the field itself. Such a frame costs a determinant
if it is found from an equation for the links (Faddeev and Popov). It costs nothing if it turns with the field.

* **`frame_lintegral`**: let `Γ u` be an element of the gauge group with `Γ (k·u) = k Γ u`. Then for every weight `W` on the gauge group and every invariant `φ`, `∫ φ(u) W(Γ u) du = (∫ W) ∫ φ`, exactly. Only `W` has to see the turning, and only where `φ` is not zero: a frame known up
  to a sign will do for an even `W`.
* `waveE u ψ = ∑ |u_μ T_μ ψ − ψ|²`, the energy of a wave `ψ` of quaternions in the field `u`. **`waveE_gact`**: it does not change when the field is turned by `g` and the wave by `g`. `waveE_one`: at `ψ = 1` it is `∑ |u_μ − 1|²`.
* **`low_gact`**, `exists_low`: so the wave of least energy turns with the field: its directions are such a frame. On the flat field it is the constant `1`.
* **`box_frame`**: the identity for the twisted box and the fields of action below `s`.

**What it is for.** With `W` a Gaussian in the second differences of the frame, the exponent on the left is near the flat field `½ ∑ ⟨h, Δ h⟩`, one lattice wave operator for each colour and direction, and no determinant is left over. The paper argument is `BETTER_GAUGE.md`.

**What it is not.** Nothing here says that the lowest wave is unique, or how far it is from `1`; the window of proved boxes has not moved.

**Triviality check.** `frame_lintegral` is Fubini and the invariance of Haar measure under right translations. The content is the choice of the frame, after Vink and Wiese's Laplacian gauge.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.BetterGauge

open MeasureTheory StatementsV3 RH.TwistedTorus
open scoped Quaternion ENNReal

/-! ## The identity -/

section identity

variable {U K : Type*} [Group K] [MeasurableSpace U] [MeasurableSpace K] [MeasurableMul₂ K] {μ : Measure U} {ν : Measure K} [SFinite μ] [IsProbabilityMeasure ν] {act : K → U → U}

/-- **A frame that turns with the field fixes the gauge exactly.** -/
theorem frame_lintegral (hmp : ∀ k, MeasurePreserving (act k) μ μ) (hr : ∀ c : K, MeasurePreserving (fun k => k * c) ν ν)
    {φ : U → ℝ≥0∞} (hφ : Measurable φ) (hinv : ∀ k u, φ (act k u) = φ u) {Γ : U → K} (hΓ : Measurable Γ) {W : K → ℝ≥0∞} (hW : Measurable W)
    (hturn : ∀ k u, φ u ≠ 0 → W (Γ (act k u)) = W (k * Γ u)) :
    ∫⁻ u, φ u * W (Γ u) ∂μ = (∫⁻ k, W k ∂ν) * ∫⁻ u, φ u ∂μ := by
  have hm : Measurable fun u => φ u * W (Γ u) := hφ.mul (hW.comp hΓ)
  have h1 : ∀ k, ∫⁻ u, φ u * W (Γ u) ∂μ = ∫⁻ u, φ u * W (k * Γ u) ∂μ := fun k => by
    have h := (hmp k).lintegral_comp hm
    rw [← h]
    refine lintegral_congr fun u => ?_
    rw [hinv]
    by_cases h0 : φ u = 0
    · rw [h0, zero_mul, zero_mul]
    · rw [hturn k u h0]
  have hm2 : Measurable fun p : K × U => φ p.2 * W (p.1 * Γ p.2) :=
    (hφ.comp measurable_snd).mul (hW.comp (measurable_fst.mul (hΓ.comp measurable_snd)))
  calc ∫⁻ u, φ u * W (Γ u) ∂μ = ∫⁻ _k : K, ∫⁻ u, φ u * W (Γ u) ∂μ ∂ν := by rw [lintegral_const, measure_univ, mul_one]
    _ = ∫⁻ k, ∫⁻ u, φ u * W (k * Γ u) ∂μ ∂ν := lintegral_congr fun k => h1 k
    _ = ∫⁻ u, ∫⁻ k, φ u * W (k * Γ u) ∂ν ∂μ := lintegral_lintegral_swap hm2.aemeasurable
    _ = ∫⁻ u, (∫⁻ k, W k ∂ν) * φ u ∂μ := by
        refine lintegral_congr fun u => ?_
        have hk : Measurable fun k : K => W (k * Γ u) := hW.comp (measurable_id.mul_const _)
        rw [lintegral_const_mul _ hk, (hr (Γ u)).lintegral_comp hW, mul_comm]
    _ = _ := lintegral_const_mul _ hφ

end identity

/-! ## The wave that turns with the field -/

section wave

variable {X : Type} (B : Bg X)

/-- A field of quaternions turned by a gauge transformation. -/
def turn (g : X → SUN 2) (ψ : QS X) : QS X := fun x => qu (g x) * ψ x

/-- The covariant difference of a wave along a link. -/
def dif (u : Lk X) (ψ : QS X) (x : X) (μ : Fin 4) : ℍ[ℝ] := qu (u x μ) * B.Tq μ ψ x - ψ x

theorem Tq_turn (g : X → SUN 2) (ψ : QS X) (μ : Fin 4) (x : X) : B.Tq μ (turn g ψ) x = qu (B.T μ g x) * B.Tq μ ψ x := by
  have h : star (qu (B.b μ x)) * qu (B.b μ x) = 1 := by rw [← qu_inv, ← qu_mul, inv_mul_cancel, qu_one]
  show qu (B.b μ x) * (qu (g (B.τ μ x)) * ψ (B.τ μ x)) * star (qu (B.b μ x)) = qu (B.b μ x * g (B.τ μ x) * (B.b μ x)⁻¹) * (qu (B.b μ x) * ψ (B.τ μ x) * star (qu (B.b μ x)))
  rw [qu_mul, qu_mul, qu_inv]
  calc _ = qu (B.b μ x) * qu (g (B.τ μ x)) * 1 * ψ (B.τ μ x) * star (qu (B.b μ x)) := by noncomm_ring
    _ = _ := by rw [← h]; noncomm_ring

/-- **The covariant difference turns with the field.** -/
theorem dif_gact (g : X → SUN 2) (u : Lk X) (ψ : QS X) (x : X) (μ : Fin 4) : dif B (B.gact g u) (turn g ψ) x μ = qu (g x) * dif B u ψ x μ := by
  have h : star (qu (B.T μ g x)) * qu (B.T μ g x) = 1 := by rw [← qu_inv, ← qu_mul, inv_mul_cancel, qu_one]
  unfold dif
  rw [Tq_turn]
  show qu (g x * u x μ * (B.T μ g x)⁻¹) * (qu (B.T μ g x) * B.Tq μ ψ x) - qu (g x) * ψ x = _
  rw [qu_mul, qu_mul, qu_inv]
  calc _ = qu (g x) * qu (u x μ) * (star (qu (B.T μ g x)) * qu (B.T μ g x)) * B.Tq μ ψ x - qu (g x) * ψ x := by noncomm_ring
    _ = _ := by rw [h]; noncomm_ring

variable [Fintype X]

/-- The energy of a wave in the field `u`. -/
def waveE (u : Lk X) (ψ : QS X) : ℝ := ∑ x, ∑ μ, ‖dif B u ψ x μ‖ ^ 2

/-- **The energy does not change when the field and the wave are turned together.** -/
theorem waveE_gact (g : X → SUN 2) (u : Lk X) (ψ : QS X) : waveE B (B.gact g u) (turn g ψ) = waveE B u ψ := by
  unfold waveE
  simp only [dif_gact, norm_mul, norm_qu, one_mul]

/-- The energy of the constant wave is the distance of the links from `1`. -/
theorem waveE_one (u : Lk X) : waveE B u (fun _ => 1) = ∑ x, ∑ μ, ‖qu (u x μ) - 1‖ ^ 2 := by
  have h : ∀ μ x, B.Tq μ (fun _ => (1 : ℍ[ℝ])) x = 1 := fun μ x => by
    show qu (B.b μ x) * 1 * star (qu (B.b μ x)) = 1
    rw [mul_one, ← qu_inv, ← qu_mul, mul_inv_cancel, qu_one]
  unfold waveE dif
  simp only [h, mul_one]

/-- The size of a wave. -/
def size (ψ : QS X) : ℝ := ∑ x, ‖ψ x‖ ^ 2

theorem size_turn (g : X → SUN 2) (ψ : QS X) : size (turn g ψ) = size ψ := by
  unfold size turn
  simp only [norm_mul, norm_qu, one_mul]

/-- `ψ` has the least energy among the waves of the size of the constant `1`. -/
def IsLow (u : Lk X) (ψ : QS X) : Prop := size ψ = Fintype.card X ∧ ∀ χ : QS X, size χ = Fintype.card X → waveE B u ψ ≤ waveE B u χ

theorem turn_inv (g : X → SUN 2) (ψ : QS X) : turn g (turn (fun x => (g x)⁻¹) ψ) = ψ := by
  funext x
  show qu (g x) * (qu (g x)⁻¹ * ψ x) = ψ x
  rw [← mul_assoc, ← qu_mul, mul_inv_cancel, qu_one, one_mul]

/-- **The lowest wave turns with the field.** -/
theorem low_gact {u : Lk X} {ψ : QS X} (h : IsLow B u ψ) (g : X → SUN 2) : IsLow B (B.gact g u) (turn g ψ) := by
  refine ⟨by rw [size_turn, h.1], fun χ hχ => ?_⟩
  rw [waveE_gact, ← turn_inv g χ, waveE_gact]
  exact h.2 _ (by rw [size_turn, hχ])

/-- There is a lowest wave in every field. -/
theorem exists_low [Nonempty X] (u : Lk X) : ∃ ψ, IsLow B u ψ := by
  have hc1 : Continuous (size : QS X → ℝ) := by unfold size; fun_prop
  have hc2 : Continuous (waveE B u) := by unfold waveE dif Bg.Tq; fun_prop
  have hcl : IsClosed {ψ : QS X | size ψ = Fintype.card X} := isClosed_eq hc1 continuous_const
  have hbd : Bornology.IsBounded {ψ : QS X | size ψ = Fintype.card X} := by
    refine (Metric.isBounded_closedBall (x := (0 : QS X)) (r := Fintype.card X)).subset fun ψ hψ => ?_
    rw [mem_closedBall_zero_iff]
    have hn : (1 : ℝ) ≤ Fintype.card X := by exact_mod_cast Fintype.card_pos
    refine (pi_norm_le_iff_of_nonneg (by linarith)).2 fun x => ?_
    have h1 : ‖ψ x‖ ^ 2 ≤ Fintype.card X := by
      rw [← (show size ψ = Fintype.card X from hψ)]
      exact Finset.single_le_sum (f := fun x => ‖ψ x‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ x)
    nlinarith [norm_nonneg (ψ x)]
  have hne : {ψ : QS X | size ψ = Fintype.card X}.Nonempty := ⟨fun _ => 1, by simp [size]⟩
  obtain ⟨ψ, h1, h2⟩ := (Metric.isCompact_of_isClosed_isBounded hcl hbd).exists_isMinOn hne hc2.continuousOn
  exact ⟨ψ, h1, fun χ hχ => h2 hχ⟩

/-! ## The twisted box -/

/-- **The fields of action below `s`, with the gauge fixed by a frame that turns with the field**: no determinant. -/
theorem box_frame (β s : ℝ) {Γ : Lk X → X → SUN 2} (hΓ : Measurable Γ) {W : (X → SUN 2) → ℝ≥0∞} (hW : Measurable W)
    (hturn : ∀ g u, B.act u < s → W (Γ (B.gact g u)) = W (fun x => g x * Γ u x)) :
    ∫⁻ u in {u | B.act u < s}, ENNReal.ofReal (Real.exp (-(β * B.act u))) * W (Γ u) ∂lkHaar X =
      (∫⁻ g, W g ∂siteHaar X) * ∫⁻ u in {u | B.act u < s}, ENNReal.ofReal (Real.exp (-(β * B.act u))) ∂lkHaar X := by
  have hs : MeasurableSet {u : Lk X | B.act u < s} := measurableSet_lt B.continuous_act.measurable measurable_const
  set φ : Lk X → ℝ≥0∞ := {u : Lk X | B.act u < s}.indicator fun u => ENNReal.ofReal (Real.exp (-(β * B.act u))) with hφd
  have hφ : Measurable φ := by
    refine Measurable.indicator ?_ hs
    have := B.continuous_act.measurable
    fun_prop
  have hc : ∀ c : X → SUN 2, MeasurePreserving (fun k => k * c) (siteHaar X) (siteHaar X) := fun c =>
    measurePreserving_pi (fun _ : X => sunHaar 2) (fun _ : X => sunHaar 2) fun x => measurePreserving_mul_right (sunHaar 2) (c x)
  have hi : ∀ (g : X → SUN 2) (u : Lk X), φ (B.gact g u) = φ u := fun g u => by
    by_cases hu : B.act u < s
    · rw [hφd, Set.indicator_of_mem (show B.gact g u ∈ {u : Lk X | B.act u < s} from by rw [Set.mem_ofPred_eq, B.act_gact]; exact hu), Set.indicator_of_mem (show u ∈ {u : Lk X | B.act u < s} from hu), B.act_gact]
    · rw [hφd, Set.indicator_of_notMem (show B.gact g u ∉ {u : Lk X | B.act u < s} from by rw [Set.mem_ofPred_eq, B.act_gact]; exact hu), Set.indicator_of_notMem (show u ∉ {u : Lk X | B.act u < s} from hu)]
  have hφt : ∀ (g : X → SUN 2) (u : Lk X), φ u ≠ 0 → W (Γ (B.gact g u)) = W (g * Γ u) := fun g u h0 => by
    refine hturn g u ?_
    by_contra hcon
    exact h0 (Set.indicator_of_notMem (show u ∉ {u : Lk X | B.act u < s} from hcon) _)
  have h := frame_lintegral (μ := lkHaar X) (ν := siteHaar X) (act := B.gact) (fun g => B.mp_gact g)
    hc hφ hi hΓ hW hφt
  rw [← lintegral_indicator hs, ← lintegral_indicator hs, ← h]
  refine lintegral_congr fun u => ?_
  by_cases hu : B.act u < s
  · rw [Set.indicator_of_mem (show u ∈ {u : Lk X | B.act u < s} from hu), hφd, Set.indicator_of_mem (show u ∈ {u : Lk X | B.act u < s} from hu)]
  · rw [Set.indicator_of_notMem (show u ∉ {u : Lk X | B.act u < s} from hu), hφd, Set.indicator_of_notMem (show u ∉ {u : Lk X | B.act u < s} from hu), zero_mul]

end wave

end RH.BetterGauge

end

#print axioms RH.BetterGauge.frame_lintegral
#print axioms RH.BetterGauge.waveE_gact
#print axioms RH.BetterGauge.low_gact
#print axioms RH.BetterGauge.exists_low
#print axioms RH.BetterGauge.box_frame
