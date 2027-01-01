import Vendor.Whole.Dec30.EinsteinLimit.Vacuum
import Vendor.Whole.Dec31.ExactRipple.StandingWave
import Vendor.Whole.Dec31.ExactRipple.Transmission

/-!
# Ripples exist: states of the quantum lattice that follow a still universe and carry energy the fields do not see

Tom, 2026-12-31: "Prove they exist". `Fw.ripple_light` and `Fw.transmission` are about the energy `exE` that states have beyond the solution they follow, when none has escaped (`Tight`). Here are such states, with any energy.

* `wave_states`: for every wave map in the table, states that follow it with its energy.
* **`stiff`**: a function of the core near such states has at least their energy, less a multiple of its distance from them. The multiple depends on the greatest speed of the wave and not on how fast it ripples. That is why no energy can escape: what has little norm has little energy.
* **`exists_ripples`**: for every `A ≥ 0` there are unit states that follow the universe that stands still, have the energy `A` beyond it, and from which none has escaped. They follow exact classical ripples that get faster and lower as `ħ → 0`.
* **`ripples_exist`**: so there are lattices, evolutions and states for which the energy of the ripples is `e^(−(t − a)) A` in the limit at every time `t`. No hypothesis.

**Elsewhere.** Ripples on a universe that moves: `Moving.lean`. These ripples are long next to the spacing of the lattice; the shortest ones are in `ShortExist.lean`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.EinsteinLimit

open Set Filter MeasureTheory UpperHalfPlane RH.BilliardBound RH.GravityLaw.ManyPoints RH.GravityLaw.Root RH.GravityLaw.RootIILimit

open scoped Topology ContDiff InnerProductSpace ComplexConjugate BoundedContinuousFunction

universe u

variable {κ : Type u} {L : ℝ} {V : ℝ → ∀ n : ℕ, ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1)}

/-! ## 1. States that follow a wave with its energy -/

/-- From states near a wave at every accuracy, with a property: states that follow it. -/
theorem follow_family (T : WaveSystem κ) (hL : 0 < L) (hV : ∀ ħ, 0 < ħ → ∀ n, IsLatticeFlow T L (gRen (fun _ _ => 1) ħ) (cCl ħ) n (V ħ n)) {wH : ℝ × ℝ → ℍ} {T0 a b E : ℝ} (hW : IsWave L T0 (cw wH)) (h0 : T0 < a)
    (hin : ∀ t ∈ Icc a b, ∀ θ, cw wH (t, θ) ∈ tileC) (Good : ∀ ħ, QN (ptsN ħ + 1) → Prop) (hG : ∀ᶠ ħ in 𝓝[>] (0 : ℝ), ∀ q, Good ħ q → totE L ħ a q ≤ E)
    (hall : ∀ η : ℝ, 0 < η → ∀ᶠ ħ in 𝓝[>] (0 : ℝ), ∃ x : HN (ptsN ħ + 1), ‖x‖ = 1 ∧ (∀ t ∈ Icc a b, ‖indV (measurableSet_far η (smp L (ptsN ħ) (cw wH) t)) (V ħ (ptsN ħ) t 0 x)‖ ≤ η) ∧ ∃ q : QN (ptsN ħ + 1), embN (ptsN ħ + 1) q = V ħ (ptsN ħ) a 0 x ∧ Good ħ q) :
    ∃ (x : ∀ ħ, HN (ptsN ħ + 1)) (q : ∀ ħ, ℝ → QN (ptsN ħ + 1)), Fw T L a b V wH x E ∧ (∀ᶠ ħ in 𝓝[>] (0 : ℝ), ∀ t, embN (ptsN ħ + 1) (q ħ t) = V ħ (ptsN ħ) t 0 (x ħ)) ∧ ∀ᶠ ħ in 𝓝[>] (0 : ℝ), Good ħ (q ħ a) := by
  obtain ⟨x, hx, hgood, hfields⟩ := states_of_follow hL tendsto_ptsN T obsO V hV (w := wH) hW h0 (τ₁ := b) (fun ħ x => ∃ q : QN (ptsN ħ + 1), embN (ptsN ħ + 1) q = V ħ (ptsN ħ) a 0 x ∧ Good ħ q) hall
  obtain ⟨q, hq⟩ := exists_fun_of_eventually (α := fun ħ => ℝ → QN (ptsN ħ + 1)) (Q := fun ħ p => (∀ t, embN (ptsN ħ + 1) (p t) = V ħ (ptsN ħ) t 0 (x ħ)) ∧ Good ħ (p a)) (by
    filter_upwards [self_mem_nhdsWithin, hgood] with ħ hħ h1
    have hħ : 0 < ħ := hħ
    obtain ⟨q₀, e1, e2⟩ := h1
    obtain ⟨p, hp⟩ := gowdy_path T (Z := fun _ _ => 1) (ħ := ħ) (n := ptsN ħ) (by simpa using hħ) hL (hV ħ hħ _) a q₀
    have hp' : ∀ t, embN (ptsN ħ + 1) (p t) = V ħ (ptsN ħ) t 0 (x ħ) := fun t => by
      rw [hp, e1]
      exact congrArg (fun S : HN (ptsN ħ + 1) ≃ₗᵢ[ℂ] HN (ptsN ħ + 1) => S (x ħ)) ((hV ħ hħ (ptsN ħ)).comp 0 a t)
    refine ⟨p, hp', ?_⟩
    rw [show p a = q₀ from embN_injective ((hp' a).trans e1.symm)]
    exact e2)
  refine ⟨x, q, ⟨hV, ⟨fun r hr => (hW.smooth r (h0.trans_le hr.1)).of_le (by norm_num), fun t ht θ => hW.per t θ (h0.trans_le ht.1), hin⟩, fun ħ _ => hx ħ, ?_, fun t ht v k => hfields t ht v k⟩, hq.mono fun _ h => h.1, hq.mono fun _ h => h.2⟩
  filter_upwards [self_mem_nhdsWithin, hq, hG] with ħ hħ h1 h2 t ht
  exact later_energy T hL hħ (hV ħ hħ _) (hx ħ) h1.1 (h2 _ h1.2) ht.1

/-- **States that follow a wave in the table with its energy**, and sit on it uniformly in the time. -/
theorem wave_states (T : WaveSystem κ) (hL : 0 < L) (hV : ∀ ħ, 0 < ħ → ∀ n, IsLatticeFlow T L (gRen (fun _ _ => 1) ħ) (cCl ħ) n (V ħ n)) {wH : ℝ × ℝ → ℍ} {T0 a b : ℝ} (hW : IsWave L T0 (cw wH)) (h0 : T0 < a) (hab : a < b)
    (hin : ∀ t ∈ Icc a b, ∀ θ, cw wH (t, θ) ∈ tileC) :
    ∃ (x : ∀ ħ, HN (ptsN ħ + 1)) (q : ∀ ħ, ℝ → QN (ptsN ħ + 1)), Fw T L a b V wH x (waveE L (cw wH) a + 1) ∧ (∀ᶠ ħ in 𝓝[>] (0 : ℝ), ∀ t, embN (ptsN ħ + 1) (q ħ t) = V ħ (ptsN ħ) t 0 (x ħ)) ∧
      Tendsto (fun ħ => totE L ħ a (q ħ a)) (𝓝[>] 0) (𝓝 (waveE L (cw wH) a)) ∧
        ∀ η : ℝ, 0 < η → ∀ᶠ ħ in 𝓝[>] (0 : ℝ), ∀ t ∈ Icc a b, ‖indV (measurableSet_far η (smp L (ptsN ħ) (cw wH) t)) (V ħ (ptsN ħ) t 0 (x ħ))‖ ≤ η := by
  have aI : a ∈ Icc a b := left_mem_Icc.2 hab.le
  obtain ⟨m, hm, hmP⟩ := diagonal_nat (P := fun _ k ħ => ∃ x : HN (ptsN ħ + 1), ‖x‖ = 1 ∧ (∀ t ∈ Icc a b, ‖indV (measurableSet_far (1 / ((k : ℝ) + 1)) (smp L (ptsN ħ) (cw wH) t)) (V ħ (ptsN ħ) t 0 x)‖ ≤ 1 / ((k : ℝ) + 1)) ∧
      ∃ q : QN (ptsN ħ + 1), embN (ptsN ħ + 1) q = V ħ (ptsN ħ) a 0 x ∧ totE L ħ a q ≤ waveE L (cw wH) a + 1 / ((k : ℝ) + 1)) fun _ => ⟨0, fun k _ => by
    obtain ⟨c, hc, n₀, H⟩ := fol_sharp.{u} hL hW h0 hab.le hin (show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity)
    filter_upwards [self_mem_nhdsWithin, tendsto_ptsN.eventually_ge_atTop n₀, tendsto_ptsN_small.eventually (gt_mem_nhds hc)] with ħ hħ h1 h2
    exact H (ptsN ħ) h1 ħ hħ h2.le T (V ħ (ptsN ħ)) (hV ħ hħ _)⟩
  have hmP := hmP 0
  have hm0 : Tendsto (fun ħ => 1 / ((m ħ : ℝ) + 1)) (𝓝[>] 0) (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat.comp hm
  obtain ⟨x, q, hFw, hq, hgood⟩ := follow_family T hL hV (E := waveE L (cw wH) a + 1) hW h0 hin
    (fun ħ q => totE L ħ a q ≤ waveE L (cw wH) a + 1 / ((m ħ : ℝ) + 1) ∧ ∀ t ∈ Icc a b, ‖indV (measurableSet_far (1 / ((m ħ : ℝ) + 1)) (smp L (ptsN ħ) (cw wH) t)) (V ħ (ptsN ħ) t a (embN (ptsN ħ + 1) q))‖ ≤ 1 / ((m ħ : ℝ) + 1))
    (by filter_upwards [hm0.eventually (gt_mem_nhds one_pos)] with ħ h1 q h2; linarith [h2.1]) fun η hη => by
      filter_upwards [self_mem_nhdsWithin, hmP, hm0.eventually (gt_mem_nhds hη)] with ħ hħ h1 h2
      obtain ⟨x, x1, x2, q, q1, q2⟩ := h1
      refine ⟨x, x1, fun t ht => ((norm_indV_mono _ (measurableSet_far _ _) (far_mono h2.le _) _).trans (x2 t ht)).trans h2.le, q, q1, q2, fun t ht => ?_⟩
      rw [q1, show V ħ (ptsN ħ) t a (V ħ (ptsN ħ) a 0 x) = V ħ (ptsN ħ) t 0 x from congrArg (fun S : HN (ptsN ħ + 1) ≃ₗᵢ[ℂ] HN (ptsN ħ + 1) => S x) ((hV ħ hħ (ptsN ħ)).comp 0 a t)]
      exact x2 t ht
  refine ⟨x, q, hFw, hq, ?_, fun η hη => ?_⟩
  · have h1 := (hFw.form_limit hL hab (q := fun ħ => q ħ a) (hq.mono fun ħ h => h a)).1
    refine Metric.tendsto_nhds.2 fun η hη => ?_
    filter_upwards [h1 (η / 2) (by positivity), hgood, hm0.eventually (gt_mem_nhds (show 0 < η / 2 by positivity))] with ħ k1 k2 k3
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [k2.1]
  · filter_upwards [self_mem_nhdsWithin, hq, hgood, hm0.eventually (gt_mem_nhds hη)] with ħ hħ k1 k2 k3 t ht
    have h2 := k2.2 t ht
    rw [k1, show V ħ (ptsN ħ) t a (V ħ (ptsN ħ) a 0 (x ħ)) = V ħ (ptsN ħ) t 0 (x ħ) from congrArg (fun S : HN (ptsN ħ + 1) ≃ₗᵢ[ℂ] HN (ptsN ħ + 1) => S (x ħ)) ((hV ħ hħ (ptsN ħ)).comp 0 a t)] at h2
    exact ((norm_indV_mono _ (measurableSet_far _ _) (far_mono k3.le _) _).trans h2).trans k3.le

/-! ## 2. Stiffness -/

/-- The mean of a bounded function of the positions changes little between near functions of the core. -/
theorem mean_diff {N : ℕ} (F G : Core N) {φ : (Fin N → ℍ) → ℝ} {D : ℝ} (hφ : Continuous φ) (h0 : ∀ z, 0 ≤ φ z) (hD : ∀ z, φ z ≤ D) :
    ∫ z, φ z * ‖G.1 (cz z)‖ ^ 2 ∂muN N ≤ ∫ z, φ z * ‖F.1 (cz z)‖ ^ 2 ∂muN N + D * (‖cv none G - cv none F‖ * (‖cv none G‖ + ‖cv none F‖)) := by
  have hi : ∀ H : Core N, Integrable (fun z => φ z * ‖H.1 (cz z)‖ ^ 2) (muN N) := fun H => (int_F H).bdd_mul (c := D) hφ.aestronglyMeasurable (ae_of_all _ fun z => by rw [Real.norm_of_nonneg (h0 z)]; exact hD z)
  have hD0 : 0 ≤ D := (h0 fun _ => UpperHalfPlane.I).trans (hD _)
  -- the two norms
  have mF := Lp.memLp (cv none F)
  have mG := Lp.memLp (cv none G)
  have mn : MemLp (fun z => ‖(cv none G - cv none F : HN N) z‖) 2 (muN N) := (Lp.memLp (cv none G - cv none F)).norm
  have ms : MemLp (fun z => ‖(cv none G : HN N) z‖ + ‖(cv none F : HN N) z‖) 2 (muN N) := mG.norm.add mF.norm
  have hpt : ∀ᵐ z ∂muN N, φ z * ‖G.1 (cz z)‖ ^ 2 - φ z * ‖F.1 (cz z)‖ ^ 2 ≤ D * (‖(cv none G - cv none F : HN N) z‖ * (‖(cv none G : HN N) z‖ + ‖(cv none F : HN N) z‖)) := by
    have aF : (cv none F : (Fin N → ℍ) → ℂ) =ᵐ[muN N] fun z => F.1 (cz z) := cv_ae none F
    have aG : (cv none G : (Fin N → ℍ) → ℂ) =ᵐ[muN N] fun z => G.1 (cz z) := cv_ae none G
    filter_upwards [aF, aG, Lp.coeFn_sub (cv none G) (cv none F)] with z a b c
    rw [c, Pi.sub_apply, a, b]
    have h1 := abs_norm_sub_norm_le (G.1 (cz z)) (F.1 (cz z))
    have h2 := (le_abs_self _).trans h1
    have h3 : 0 ≤ ‖G.1 (cz z)‖ + ‖F.1 (cz z)‖ := by positivity
    have h4 := mul_le_mul_of_nonneg_right h2 h3
    have h5 : φ z * (‖G.1 (cz z) - F.1 (cz z)‖ * (‖G.1 (cz z)‖ + ‖F.1 (cz z)‖)) ≤ D * (‖G.1 (cz z) - F.1 (cz z)‖ * (‖G.1 (cz z)‖ + ‖F.1 (cz z)‖)) := mul_le_mul_of_nonneg_right (hD z) (by positivity)
    have h6 := mul_le_mul_of_nonneg_left h4 (h0 z)
    nlinarith
  have ip : Integrable (fun z => ‖(cv none G - cv none F : HN N) z‖ * (‖(cv none G : HN N) z‖ + ‖(cv none F : HN N) z‖)) (muN N) := mn.integrable_mul ms
  have h1 := integral_mono_ae ((hi G).sub (hi F)) (ip.const_mul D) hpt
  rw [integral_const_mul] at h1
  have e1 := integral_sub (hi G) (hi F)
  have h2 : ∫ z, ‖(cv none G - cv none F : HN N) z‖ * (‖(cv none G : HN N) z‖ + ‖(cv none F : HN N) z‖) ∂muN N ≤ ‖cv none G - cv none F‖ * (‖cv none G‖ + ‖cv none F‖) := by
    have i1 : Integrable (fun z => ‖(cv none G - cv none F : HN N) z‖ * ‖(cv none G : HN N) z‖) (muN N) := mn.integrable_mul mG.norm
    have i2 : Integrable (fun z => ‖(cv none G - cv none F : HN N) z‖ * ‖(cv none F : HN N) z‖) (muN N) := mn.integrable_mul mF.norm
    have hs : ∀ u v : HN N, ∫ z, ‖u z‖ * ‖v z‖ ∂muN N ≤ ‖u‖ * ‖v‖ := fun u v => by
      have h3 := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := muN N) Real.HolderConjugate.two_two (f := fun z => ‖u z‖) (g := fun z => ‖v z‖) (ae_of_all _ fun _ => norm_nonneg _) (ae_of_all _ fun _ => norm_nonneg _)
        (by simpa using (Lp.memLp u).norm) (by simpa using (Lp.memLp v).norm)
      have h4 : ∀ u : HN N, (∫ z, ‖u z‖ ^ (2 : ℝ) ∂muN N) ^ (1 / (2 : ℝ)) = ‖u‖ := fun u => by
        have : ∫ z, ‖u z‖ ^ (2 : ℝ) ∂muN N = ‖u‖ ^ 2 := by rw [← integral_norm_sq]; exact integral_congr_ae (ae_of_all _ fun z => by simp only; norm_cast)
        rw [this, ← Real.sqrt_eq_rpow, Real.sqrt_sq (norm_nonneg _)]
      rwa [h4, h4] at h3
    have e2 : ∫ z, ‖(cv none G - cv none F : HN N) z‖ * (‖(cv none G : HN N) z‖ + ‖(cv none F : HN N) z‖) ∂muN N = ∫ z, ‖(cv none G - cv none F : HN N) z‖ * ‖(cv none G : HN N) z‖ ∂muN N + ∫ z, ‖(cv none G - cv none F : HN N) z‖ * ‖(cv none F : HN N) z‖ ∂muN N := by
      rw [← integral_add i1 i2]; exact integral_congr_ae (ae_of_all _ fun z => mul_add _ _ _)
    rw [e2, mul_add]
    exact add_le_add (hs _ _) (hs _ _)
  have h3 := mul_le_mul_of_nonneg_left h2 hD0
  have e3 : ∫ z, (φ z * ‖G.1 (cz z)‖ ^ 2 - φ z * ‖F.1 (cz z)‖ ^ 2) ∂muN N ≤ D * (‖cv none G - cv none F‖ * (‖cv none G‖ + ‖cv none F‖)) := h1.trans h3
  rw [e1] at e3
  linarith

/-- The size of the current of the velocity of a wave that is at one point `c` at the time `a`, by its greatest speed. -/
theorem speed_coeffs {c v : ℂ} (hc : c ∈ tileC) {G : ℝ} (hv : ‖v‖ ≤ G) : |fA c v| ≤ G + 2 * G * ‖c‖ ∧ |fB c v| ≤ G + 2 * G * ‖c‖ := by
  have hi := im_tileC hc
  have hG : 0 ≤ G := (norm_nonneg _).trans hv
  have h1 := (Complex.abs_re_le_norm v).trans hv
  have h2 := (Complex.abs_im_le_norm v).trans hv
  have hB : |fB c v| ≤ 2 * G := by
    rw [fB, abs_div, abs_of_pos (by linarith : 0 < c.im), div_le_iff₀ (by linarith)]; nlinarith
  have hr := Complex.abs_re_le_norm c
  have hcn : 3 / 4 ≤ ‖c‖ := hi.trans ((le_abs_self _).trans (Complex.abs_im_le_norm c))
  constructor
  · have h3 := mul_le_mul hB hr (abs_nonneg _) (by positivity)
    have h4 : fA c v = v.re - fB c v * c.re := rfl
    rw [h4]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul]; linarith
  · refine hB.trans ?_
    nlinarith

set_option maxHeartbeats 1000000 in
/-- **Stiffness.** The constant `C` is fixed by the cut-off, the point `c`, the greatest speed `G` and the energy; it is the same for all waves. -/
theorem stiff (hL : 0 < L) {χ : ℂ → ℝ} {U : Set ℂ} (hχ : CutF χ U) {c : ℂ} (hc : c ∈ tileC) {G E₁ : ℝ} (hG : 0 ≤ G) (hE₁ : 0 ≤ E₁) : ∃ C : ℝ, 0 ≤ C ∧ ∀ {T : WaveSystem κ} {wH : ℝ × ℝ → ℍ} {x : ∀ ħ, HN (ptsN ħ + 1)} {q : ∀ ħ, QN (ptsN ħ + 1)} {a b E ρ₁ : ℝ}, Fw T L a b V wH x E → a < b → 0 < ρ₁ →
    (∀ t ∈ Icc a b, ∀ θ, ∀ z : ℂ, ‖z - cw wH (t, θ)‖ ≤ ρ₁ → z ∈ U) → (∀ θ, cw wH (a, θ) = c) → (∀ θ, ‖dt (cw wH) (a, θ)‖ ≤ G) → (∀ᶠ ħ in 𝓝[>] (0 : ℝ), embN (ptsN ħ + 1) (q ħ) = V ħ (ptsN ħ) a 0 (x ħ)) →
      Tendsto (fun ħ => totE L ħ a (q ħ)) (𝓝[>] 0) (𝓝 (waveE L (cw wH) a)) → waveE L (cw wH) a + 1 ≤ E₁ → ∀ η : ℝ, 0 < η → ∀ᶠ ħ in 𝓝[>] (0 : ℝ), ∀ H : Core (ptsN ħ + 1), ‖cv none H‖ ≤ 1 → kinE L ħ H ≤ E₁ →
        totE L ħ a (q ħ) - kinE L ħ H ≤ η + C * ‖cv none H - embN (ptsN ħ + 1) (q ħ)‖ := by
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = G + 2 * G * ‖c‖ := ⟨_, rfl⟩
  have hB0 : 0 ≤ B := by rw [hB]; positivity
  obtain ⟨C₁, hC₁, H1⟩ := XF_scaled hL hχ 1 0
  obtain ⟨C₂, hC₂, H2⟩ := XF_scaled hL hχ 0 1
  obtain ⟨K, hK, H3⟩ := lsq_le hχ hB0
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = √(2 * L * (E₁ + 1)) + 2 := ⟨_, rfl⟩
  have hQ0 : 0 ≤ Q := by rw [hQ]; positivity
  obtain ⟨C, hC⟩ : ∃ C : ℝ, C = 2 * ((C₁ + C₂) * B * Q) + L * K * 3 := ⟨_, rfl⟩
  have hC0 : 0 ≤ C := by rw [hC]; positivity
  refine ⟨C, hC0, fun {T wH x q a b E ρ₁} h hab hρ₁ hU hwa hv hq hE hE₁' η hη => ?_⟩
  have mσ : a ∈ Icc a b := left_mem_Icc.2 hab.le
  have hw := h.path
  have hU' : ∀ t ∈ Icc a b, ∀ θ, cw wH (t, θ) ∈ U := fun t ht θ => hU t ht θ _ (by rw [sub_self, norm_zero]; exact hρ₁.le)
  obtain ⟨D, r₂, hD, hr₂, H4⟩ := fsq_near hL hw (hw.along_dt hab) hχ hU'
  obtain ⟨-, -, -, hfar⟩ := follow_prelim T hL h.flow hw h.unit h.energy h.fields
  obtain ⟨p1, p2, -⟩ := ptsN_facts
  obtain ⟨X, hX⟩ : ∃ X, X = ∫ θ in (0 : ℝ)..L, pair (cw wH (a, θ)) (dt (cw wH) (a, θ)) (dt (cw wH) (a, θ)) := ⟨_, rfl⟩
  -- at the time `a` the wave has no slope
  have hXE : waveE L (cw wH) a = 1 / 2 * X := by
    have hsl : ∀ θ, dθ (cw wH) (a, θ) = 0 := fun θ => by
      refine dθ_of_slice ((hw.smooth (a, θ) mσ).differentiableAt (by norm_num)) ?_
      rw [show (fun s => cw wH (a, s)) = fun _ => c from funext hwa]; exact hasDerivAt_const _ _
    rw [waveE_split hw hab mσ, hX]
    have : (∫ θ in (0 : ℝ)..L, pair (cw wH (a, θ)) (dθ (cw wH) (a, θ)) (dθ (cw wH) (a, θ))) = 0 := by
      rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun θ _ => by simp only [hsl, pair]; simp]; simp
    rw [this]; ring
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
    filter_upwards [self_mem_nhdsWithin, hE.eventually (gt_mem_nhds (show waveE L (cw wH) a < waveE L (cw wH) a + 1 by linarith)), hδlim.eventually (gt_mem_nhds one_pos)] with ħ hħ h1 h4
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
  have hlow : Tendsto (fun ħ => totE L ħ a (q ħ) - Jf ħ (F ħ) + ((X + D * ε ħ) * s ħ + 2 * D * f ħ ^ 2) / 2 + C * δ ħ) (𝓝[>] 0) (𝓝 0) := by
    have l := ((hE.sub hJ).add ((((hεlim.const_mul D).const_add X).mul hslim |>.add ((hflim.pow 2).const_mul (2 * D))).div_const 2)).add (hδlim.const_mul C)
    have e : waveE L (cw wH) a - X + ((X + D * 0) * 1 + 2 * D * 0 ^ 2) / 2 + C * 0 = 0 := by rw [hXE]; ring
    rwa [e] at l
  filter_upwards [self_mem_nhdsWithin, hlow.eventually (gt_mem_nhds hη), hrlim.eventually (gt_mem_nhds hr₂), hFE, p2.eventually (gt_mem_nhds one_pos), hnF.eventually (gt_mem_nhds (show (1 : ℝ) < 2 by norm_num))] with ħ hħ h1 h2 h3 h4 h5 H hH1 hHE
  have hħ : 0 < ħ := hħ
  have hħm := ptsN_mul_le hħ h4.le
  have hm : (0 : ℝ) ≤ 1 / ((ptsN ħ : ℝ) + 1) := by positivity
  have hε0 : 0 ≤ ε ħ := by rw [hε]; exact add_nonneg (hr0 ħ).le hm
  have hεe : r ħ + 1 / ((ptsN ħ : ℝ) + 1) = ε ħ := by rw [hε]
  obtain ⟨S, hS⟩ : ∃ S, S = fsq L (ptsN ħ) χ (cw wH) (dt (cw wH)) a := ⟨_, rfl⟩
  have hco : ∀ j : Fin (ptsN ħ + 1), |fA (cw wH (a, j * (L / ((ptsN ħ : ℝ) + 1)))) (dt (cw wH) (a, j * (L / ((ptsN ħ : ℝ) + 1))))| ≤ B ∧ |fB (cw wH (a, j * (L / ((ptsN ħ : ℝ) + 1)))) (dt (cw wH) (a, j * (L / ((ptsN ħ : ℝ) + 1))))| ≤ B := fun j => by
    rw [hwa, hB]; exact speed_coeffs hc (hv _)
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
  linarith

/-! ## 3. No energy escapes -/

/-- **States for which every near function of the core has nearly their energy lose none.** -/
theorem tight_of_stiff (hL : 0 < L) {T : WaveSystem κ} (hV : ∀ ħ, 0 < ħ → ∀ n, IsLatticeFlow T L (gRen (fun _ _ => 1) ħ) (cCl ħ) n (V ħ n)) {q : ∀ ħ, QN (ptsN ħ + 1)} {a C E₁ : ℝ} (hC : 0 ≤ C) (hE₁ : 0 ≤ E₁) {ε : ℝ → ℝ} (hε : Tendsto ε (𝓝[>] 0) (𝓝 0))
    (hq : ∀ᶠ ħ in 𝓝[>] (0 : ℝ), ‖embN (ptsN ħ + 1) (q ħ)‖ = 1 ∧ totE L ħ a (q ħ) + 1 ≤ E₁)
    (hs : ∀ᶠ ħ in 𝓝[>] (0 : ℝ), ∀ H : Core (ptsN ħ + 1), ‖cv none H‖ ≤ 1 → kinE L ħ H ≤ E₁ → totE L ħ a (q ħ) - kinE L ħ H ≤ ε ħ + C * ‖cv none H - embN (ptsN ħ + 1) (q ħ)‖) : Tight L a q := by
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
  have hkin' : kinE L ħ (F a) ≤ E₁ := by
    have h1 := (hS.compare hL hħ hn le_rfl hħ.le mA (q := q ħ) (by rw [(hV ħ hħ (ptsN ħ)).refl]; rfl)).1
    have hc2 : c ^ 2 ≤ 1 / 4 := by nlinarith
    linarith [hq.2]
  have h2 := hs (F a) (hS.unit a mA) hkin'
  have h4 := mul_le_mul_of_nonneg_left (hnear.trans (add_le_add_left b1 ħ)) hC
  linarith

/-! ## 4. Ripples exist -/

/-- The point that does not move, in the half plane. -/
def stillH : ℍ := ⟨still, by simp [still]⟩

/-- **Ripples exist.** Unit states that follow the universe that stands still, with the energy `A` beyond it, from which no energy has escaped. -/
theorem exists_ripples (T : WaveSystem κ) (hL : 0 < L) (hV : ∀ ħ, 0 < ħ → ∀ n, IsLatticeFlow T L (gRen (fun _ _ => 1) ħ) (cCl ħ) n (V ħ n)) {a b A : ℝ} (hab : a < b) (hA : 0 ≤ A) :
    ∃ (x : ∀ ħ, HN (ptsN ħ + 1)) (q : ∀ ħ, ℝ → QN (ptsN ħ + 1)) (E : ℝ), Fw T L a b V (fun _ => stillH) x E ∧ (∀ᶠ ħ in 𝓝[>] (0 : ℝ), ∀ t, embN (ptsN ħ + 1) (q ħ t) = V ħ (ptsN ħ) t 0 (x ħ)) ∧ (Tight L a fun ħ => q ħ a) ∧
      Tendsto (fun ħ => exE L ħ (cw fun _ => stillH) a (q ħ a)) (𝓝[>] 0) (𝓝 A) := by
  obtain ⟨hcW, hcE⟩ := isWave_const (L := L) (c := still) still_mem.2.2.2 (a - 1)
  have ha1 : a - 1 < a := by linarith
  have mσ : a ∈ Icc a b := left_mem_Icc.2 hab.le
  have hpath : Path L a b (fun _ : ℝ × ℝ => still) := ⟨fun _ _ => contDiffAt_const, fun _ _ _ => rfl, fun _ _ _ => still_mem⟩
  obtain ⟨χ, U, ρ₁, hχ, hρ₁, hU⟩ := hpath.exists_cut hL
  have hU : ∀ z : ℂ, ‖z - still‖ ≤ ρ₁ → z ∈ U := hU a mσ 0
  obtain ⟨ρ₂, hρ₂, hball⟩ := Metric.isOpen_iff.1 isOpen_tileC still still_mem
  obtain ⟨C, hC, hst⟩ := stiff (V := V) hL hχ still_mem (show 0 ≤ 2 * √(4 * A / L) by positivity) (show 0 ≤ A + 2 by linarith)
  -- states for each accuracy
  obtain ⟨m, hm, hmP⟩ := diagonal_nat (P := fun _ k ħ => ∃ x : HN (ptsN ħ + 1), ‖x‖ = 1 ∧ (∀ t ∈ Icc a b, ‖indV (measurableSet_far (1 / ((k : ℝ) + 1)) (smp L (ptsN ħ) (fun _ => still) t)) (V ħ (ptsN ħ) t 0 x)‖ ≤ 1 / ((k : ℝ) + 1)) ∧
      ∃ q : QN (ptsN ħ + 1), embN (ptsN ħ + 1) q = V ħ (ptsN ħ) a 0 x ∧ |totE L ħ a q - A| ≤ 1 / ((k : ℝ) + 1) ∧ ∀ H : Core (ptsN ħ + 1), ‖cv none H‖ ≤ 1 → kinE L ħ H ≤ A + 2 →
        totE L ħ a q - kinE L ħ H ≤ 1 / ((k : ℝ) + 1) + C * ‖cv none H - embN (ptsN ħ + 1) q‖) fun _ => ⟨0, fun k _ => by
    obtain ⟨e, he⟩ : ∃ e : ℝ, e = 1 / ((k : ℝ) + 1) := ⟨_, rfl⟩
    have he0 : 0 < e := by rw [he]; positivity
    rw [← he]
    obtain ⟨Z, hZ, him, hnear, hZE, hZa, hZv⟩ := standing_wave hL a b hA (show 0 < min (ρ₁ / 2) (min (ρ₂ / 2) (e / 2)) by positivity)
    obtain ⟨wH, hwH⟩ : ∃ wH : ℝ × ℝ → ℍ, cw wH = Z := ⟨fun r => ⟨Z r, him r⟩, rfl⟩
    rw [← hwH] at hZ hnear hZE hZa hZv
    have hin : ∀ t ∈ Icc a b, ∀ θ, cw wH (t, θ) ∈ tileC := fun t ht θ => hball (by
      rw [Metric.mem_ball, dist_eq_norm]
      have := (hnear t ht θ).trans ((min_le_right _ _).trans (min_le_left _ _))
      linarith)
    obtain ⟨x, q, hFw, hq, hlim, hfar⟩ := wave_states T hL hV hZ ha1 hab hin
    have hs := hst (q := fun ħ => q ħ a) (ρ₁ := ρ₁ / 2) hFw hab (by positivity) (fun t ht θ z hz => hU z (by
      have h1 := norm_sub_le_norm_sub_add_norm_sub z (cw wH (t, θ)) still
      have h2 := (hnear t ht θ).trans (min_le_left _ _)
      linarith)) hZa hZv (hq.mono fun ħ h => h a) hlim (by rw [hZE]; linarith) e he0
    rw [hZE] at hlim
    filter_upwards [self_mem_nhdsWithin, hq, hs, hfar (e / 2) (by positivity), hlim.eventually (Metric.ball_mem_nhds A he0)] with ħ hħ h1 h2 h3 h4
    refine ⟨x ħ, hFw.unit ħ hħ, fun t ht => ?_, q ħ a, h1 a, by rw [← Real.dist_eq]; exact (show dist (totE L ħ a (q ħ a)) A < e from h4).le, h2⟩
    refine ((norm_indV_mono _ (measurableSet_far (e / 2) (smp L (ptsN ħ) (cw wH) t)) ?_ _).trans (h3 t ht)).trans (by linarith)
    rintro z ⟨j, hj⟩
    refine ⟨j, ?_⟩
    have h5 := (hnear t ht (j * (L / ((ptsN ħ : ℝ) + 1)))).trans ((min_le_right _ _).trans (min_le_right _ _))
    have h6 := norm_sub_le_norm_sub_add_norm_sub (z j : ℂ) (cw wH (t, j * (L / ((ptsN ħ : ℝ) + 1)))) still
    have hj' : e ≤ ‖(z j : ℂ) - still‖ := hj
    show e / 2 ≤ ‖(z j : ℂ) - cw wH (t, j * (L / ((ptsN ħ : ℝ) + 1)))‖
    linarith⟩
  have hmP := hmP 0
  have hm0 : Tendsto (fun ħ => 1 / ((m ħ : ℝ) + 1)) (𝓝[>] 0) (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat.comp hm
  obtain ⟨x, q, hFw, hq, hgood⟩ := follow_family T hL hV (wH := fun _ => stillH) (E := A + 1) hcW ha1 (fun _ _ _ => still_mem)
    (fun ħ q => |totE L ħ a q - A| ≤ 1 / ((m ħ : ℝ) + 1) ∧ ∀ H : Core (ptsN ħ + 1), ‖cv none H‖ ≤ 1 → kinE L ħ H ≤ A + 2 → totE L ħ a q - kinE L ħ H ≤ 1 / ((m ħ : ℝ) + 1) + C * ‖cv none H - embN (ptsN ħ + 1) q‖)
    (by filter_upwards [hm0.eventually (gt_mem_nhds one_pos)] with ħ h1 q h2; linarith [(abs_le.1 h2.1).2]) fun η hη => by
      filter_upwards [hmP, hm0.eventually (gt_mem_nhds hη)] with ħ h1 h2
      obtain ⟨x, x1, x2, q, q1, q2, q3⟩ := h1
      exact ⟨x, x1, fun t ht => ((norm_indV_mono _ (measurableSet_far _ _) (far_mono h2.le _) _).trans (x2 t ht)).trans h2.le, q, q1, q2, q3⟩
  refine ⟨x, q, A + 1, hFw, hq, ?_, ?_⟩
  · refine tight_of_stiff hL hV hC (show 0 ≤ A + 2 by linarith) hm0 ?_ (hgood.mono fun ħ h => h.2)
    filter_upwards [self_mem_nhdsWithin, hq, hgood, hm0.eventually (gt_mem_nhds one_pos)] with ħ hħ h1 h2 h3
    exact ⟨by rw [h1, LinearIsometryEquiv.norm_map, hFw.unit ħ hħ], by linarith [(abs_le.1 h2.1).2]⟩
  · refine Metric.tendsto_nhds.2 fun η hη => ?_
    filter_upwards [hgood, hm0.eventually (gt_mem_nhds hη)] with ħ h1 h2
    have e1 : waveE L (cw fun _ => stillH) a = 0 := hcE a
    rw [Real.dist_eq, exE, e1, sub_zero]
    exact h1.1.trans_lt h2

/-- **Ripples exist, and they fade as light does.** For every length, every energy `A` and every interval of times there are lattices of tables, their evolutions and states that follow the universe that stands still, whose energy beyond it is `e^(−(t − a)) A` at every time `t`, in the limit `ħ → 0`. No hypothesis. -/
theorem ripples_exist (hL : 0 < L) {a b A : ℝ} (hab : a < b) (hA : 0 ≤ A) : ∃ (T : WaveSystem ℕ) (V : ℝ → ∀ n : ℕ, ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1)) (x : ∀ ħ, HN (ptsN ħ + 1)) (q : ∀ ħ, ℝ → QN (ptsN ħ + 1)) (E : ℝ),
    Fw T L a b V (fun _ => stillH) x E ∧ (∀ᶠ ħ in 𝓝[>] (0 : ℝ), ∀ t, embN (ptsN ħ + 1) (q ħ t) = V ħ (ptsN ħ) t 0 (x ħ)) ∧ (∀ t ∈ Icc a b, Tight L t fun ħ => q ħ t) ∧
      ∀ t ∈ Icc a b, Tendsto (fun ħ => exE L ħ (cw fun _ => stillH) t (q ħ t)) (𝓝[>] 0) (𝓝 (Real.exp (-(t - a)) * A)) := by
  classical
  obtain ⟨T⟩ := exists_waveSystem
  have key : ∀ (ħ : ℝ) (n : ℕ), ∃ W : ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1), 0 < ħ → IsLatticeFlow T L (gRen (fun _ _ => 1) ħ) (cCl ħ) n W := fun ħ n => by
    by_cases hħ : 0 < ħ
    · obtain ⟨W, hW⟩ := exists_gowdyFlow T (Z := fun _ _ => 1) (ħ := ħ) (L := L) n (by simpa using hħ) hL
      exact ⟨W, fun _ => hW⟩
    · exact ⟨fun _ _ => 1, fun h => absurd h hħ⟩
  choose V hV using key
  have hV : ∀ ħ, 0 < ħ → ∀ n, IsLatticeFlow T L (gRen (fun _ _ => 1) ħ) (cCl ħ) n (V ħ n) := fun ħ h n => hV ħ n h
  obtain ⟨x, q, E, hFw, hq, hT, hlim⟩ := exists_ripples T hL hV hab hA
  have hcW := (isWave_const (L := L) (c := still) still_mem.2.2.2 (a - 1)).1
  refine ⟨T, V, x, q, E, hFw, hq, fun t ht => ?_, fun t ht => hFw.ripple_light_limit hL hab hcW (by linarith) hq hT hlim ht⟩
  rcases eq_or_lt_of_le ht.1 with h | h
  · rw [← h]; exact hT
  · exact (hFw.transmission hL hcW (by linarith) hq hT le_rfl h ht.2).2.1

end RH.GravityLaw.EinsteinLimit

#print axioms RH.GravityLaw.EinsteinLimit.wave_states
#print axioms RH.GravityLaw.EinsteinLimit.stiff
#print axioms RH.GravityLaw.EinsteinLimit.exists_ripples
#print axioms RH.GravityLaw.EinsteinLimit.ripples_exist
