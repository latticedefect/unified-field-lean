import Vendor.Whole.Jan01.UnfoldedMomentum.OnlyVac
import Vendor.Whole.Jan01.UnfoldedSharp.FollowSharp

/-!
# Every vacuum metric is followed without ripples and with momentum zero, across walls

Tenth file. The states start with the energy of the two waves (`exists_follow_sharp`). Afterwards

* `squeeze_energy`: the first law takes from the energy twice that of the bonds, which is at least what the waves lose (`lower_full` for the slope alone); and the energy is at least that of the waves over every stretch of time (`lower_mom`). As it falls, it tends to that of the waves at every time.
* **`everyVacuumU`**: so every Gowdy vacuum metric that no relabelling fixes as a whole and that meets the walls in a null set of space and time is followed by states without ripples and with momentum zero.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.GravityLaw.UnfoldedOnly

open MeasureTheory Set Filter UpperHalfPlane RH.BilliardBound RH.GravityLaw RH.GravityLaw.ManyPoints RH.GravityLaw.Root RH.GravityLaw.UnfoldedLattice RH.GravityLaw.UnfoldedFlow
open RH.GravityLaw.UnfoldedLimit (FollowsU Moves exists_follow_sharp)
open RH.GravityLaw.EinsteinLimit (dens₀ obsO ptsN pair dt dθ waveE isWave_of_vacuum IsWave waveE_deriv exists_fun_of_eventually)
open RH.GravityLaw.Gowdy (late)

open scoped Topology InnerProductSpace ComplexConjugate ContDiff

/-- **An energy that starts as `W`, loses at least what `W` loses, and is at least `W` in the mean, tends to `W` at every time.** -/
theorem squeeze_energy {τ₀ τ₁ E : ℝ} (h01 : τ₀ < τ₁) {W D : ℝ → ℝ} (cW : ContinuousOn W (Icc τ₀ τ₁)) (hWD : ∀ s t, τ₀ ≤ s → s ≤ t → t ≤ τ₁ → W s - W t = ∫ r in s..t, D r) {e b : ℝ → ℝ → ℝ}
    (first : ∀ᶠ ħ in 𝓝[>] (0 : ℝ), ∀ s t, τ₀ ≤ s → s ≤ t → t ≤ τ₁ → IntervalIntegrable (b ħ) volume s t ∧ e ħ t + ∫ r in s..t, b ħ r = e ħ s)
    (hb : ∀ᶠ ħ in 𝓝[>] (0 : ℝ), ∀ r ∈ Icc τ₀ τ₁, 0 ≤ b ħ r ∧ b ħ r ≤ 2 * e ħ r ∧ 0 ≤ e ħ r ∧ e ħ r ≤ E)
    (start : ∀ ε > 0, ∀ᶠ ħ in 𝓝[>] (0 : ℝ), e ħ τ₀ ≤ W τ₀ + ε)
    (lowb : ∀ s t, τ₀ < s → s ≤ t → t < τ₁ → ∀ ε > 0, ∀ᶠ ħ in 𝓝[>] (0 : ℝ), (∫ r in s..t, D r) - ε ≤ ∫ r in s..t, b ħ r)
    (lowe : ∀ s t, τ₀ < s → s ≤ t → t < τ₁ → ∀ ε > 0, ∀ᶠ ħ in 𝓝[>] (0 : ℝ), (∫ r in s..t, Real.exp r * W r) - ε ≤ ∫ r in s..t, Real.exp r * e ħ r) :
    ∀ t ∈ Icc τ₀ τ₁, Tendsto (fun ħ => e ħ t) (𝓝[>] 0) (𝓝 (W t)) := by
  -- the energy falls
  have anti : ∀ᶠ ħ in 𝓝[>] (0 : ℝ), ∀ s t, τ₀ ≤ s → s ≤ t → t ≤ τ₁ → e ħ t ≤ e ħ s := by
    filter_upwards [first, hb] with ħ h1 h2 s t hs hst ht
    have h3 := (h1 s t hs hst ht).2
    have h4 : 0 ≤ ∫ r in s..t, b ħ r := intervalIntegral.integral_nonneg hst fun r hr => (h2 r ⟨hs.trans hr.1, hr.2.trans ht⟩).1
    linarith
  have near : ∀ t ∈ Icc τ₀ τ₁, ∀ ε > 0, ∃ δ > 0, ∀ r ∈ Icc τ₀ τ₁, |r - t| < δ → |W r - W t| < ε := fun t ht ε hε => by
    obtain ⟨δ, hδ, h⟩ := Metric.continuousWithinAt_iff.1 (cW t ht) ε hε
    exact ⟨δ, hδ, fun r hr hd => by have := h hr (by rwa [Real.dist_eq]); rwa [Real.dist_eq] at this⟩
  have up : ∀ t ∈ Icc τ₀ τ₁, ∀ ε > 0, ∀ᶠ ħ in 𝓝[>] (0 : ℝ), e ħ t ≤ W t + ε := fun t ht ε hε => by
    rcases ht.1.eq_or_lt with h | h
    · rw [← h]; exact start ε hε
    obtain ⟨δ₁, hδ₁, n1⟩ := near τ₀ ⟨le_rfl, h01.le⟩ (ε / 4) (by positivity)
    obtain ⟨δ₂, hδ₂, n2⟩ := near t ht (ε / 4) (by positivity)
    obtain ⟨d, hd, d1, d2, d3⟩ : ∃ d : ℝ, 0 < d ∧ d < δ₁ ∧ d < δ₂ ∧ d < (t - τ₀) / 2 := by
      have p : 0 < t - τ₀ := by linarith
      refine ⟨min (δ₁ / 2) (min (δ₂ / 2) ((t - τ₀) / 4)), by positivity, ?_, ?_, ?_⟩
      · linarith [min_le_left (δ₁ / 2) (min (δ₂ / 2) ((t - τ₀) / 4))]
      · linarith [(min_le_right (δ₁ / 2) (min (δ₂ / 2) ((t - τ₀) / 4))).trans (min_le_left _ _)]
      · linarith [(min_le_right (δ₁ / 2) (min (δ₂ / 2) ((t - τ₀) / 4))).trans (min_le_right _ _)]
    have w1 := n1 (τ₀ + d) ⟨by linarith, by linarith [ht.2]⟩ (by rw [add_sub_cancel_left, abs_of_pos hd]; exact d1)
    have w2 := n2 (t - d) ⟨by linarith, by linarith [ht.2]⟩ (by rw [show t - d - t = -d by ring, abs_neg, abs_of_pos hd]; exact d2)
    have w3 := hWD (τ₀ + d) (t - d) (by linarith) (by linarith) (by linarith [ht.2])
    filter_upwards [anti, first, start (ε / 4) (by positivity), lowb (τ₀ + d) (t - d) (by linarith) (by linarith) (by linarith [ht.2]) (ε / 4) (by positivity)] with ħ a f s l
    have a1 := a (t - d) t (by linarith) (by linarith) ht.2
    have a2 := a τ₀ (τ₀ + d) le_rfl (by linarith) (by linarith [ht.2])
    have a3 := (f (τ₀ + d) (t - d) (by linarith) (by linarith) (by linarith [ht.2])).2
    rw [abs_lt] at w1 w2
    linarith [w1.1, w1.2, w2.1, w2.2]
  have lowI : ∀ t ∈ Icc τ₀ τ₁, t < τ₁ → ∀ ε > 0, ∀ᶠ ħ in 𝓝[>] (0 : ℝ), W t - ε ≤ e ħ t := fun t ht ht1 ε hε => by
    obtain ⟨δ, hδ, n1⟩ := near t ht (ε / 2) (by positivity)
    obtain ⟨d, hd, d1, d2⟩ : ∃ d : ℝ, 0 < d ∧ 2 * d < δ ∧ 2 * d < τ₁ - t := by
      have p : 0 < τ₁ - t := by linarith
      exact ⟨min (δ / 4) ((τ₁ - t) / 4), by positivity, by linarith [min_le_left (δ / 4) ((τ₁ - t) / 4)], by linarith [min_le_right (δ / 4) ((τ₁ - t) / 4)]⟩
    obtain ⟨I, hI⟩ : ∃ I, I = ∫ r in (t + d)..(t + 2 * d), Real.exp r := ⟨_, rfl⟩
    have hI0 : 0 < I := by
      rw [hI, integral_exp, sub_pos]; exact Real.exp_lt_exp.2 (by linarith)
    have hsub : ∀ r ∈ Icc (t + d) (t + 2 * d), r ∈ Icc τ₀ τ₁ := fun r hr => ⟨by linarith [ht.1, hr.1], by linarith [hr.2]⟩
    have i0 : IntervalIntegrable Real.exp volume (t + d) (t + 2 * d) := Real.continuous_exp.intervalIntegrable _ _
    have i1 : IntervalIntegrable (fun r => Real.exp r * W r) volume (t + d) (t + 2 * d) := (Real.continuous_exp.continuousOn.mul (cW.mono fun r hr => hsub r (by rwa [uIcc_of_le (by linarith)] at hr))).intervalIntegrable
    have l1 : (W t - ε / 2) * I ≤ ∫ r in (t + d)..(t + 2 * d), Real.exp r * W r := by
      rw [hI, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on (by linarith) (i0.const_mul _) i1 fun r hr => ?_
      have := n1 r (hsub r hr) (by rw [abs_of_pos (by linarith [hr.1])]; linarith [hr.2])
      rw [mul_comm]; exact mul_le_mul_of_nonneg_left (by linarith [(abs_lt.1 this).1]) (Real.exp_pos r).le
    filter_upwards [anti, lowe (t + d) (t + 2 * d) (by linarith [ht.1]) (by linarith) (by linarith) (ε / 2 * I) (by positivity)] with ħ a l
    have i2 : IntervalIntegrable (fun r => Real.exp r * e ħ r) volume (t + d) (t + 2 * d) := by
      have h1 : AntitoneOn (e ħ) (uIcc (t + d) (t + 2 * d)) := fun x hx y hy hxy => by
        rw [uIcc_of_le (by linarith)] at hx hy
        exact a x y (hsub x hx).1 hxy (hsub y hy).2
      exact h1.intervalIntegrable.continuousOn_mul Real.continuous_exp.continuousOn
    have l2 : ∫ r in (t + d)..(t + 2 * d), Real.exp r * e ħ r ≤ e ħ t * I := by
      rw [hI, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on (by linarith) i2 (i0.const_mul _) fun r hr => ?_
      rw [mul_comm (e ħ t)]; exact mul_le_mul_of_nonneg_left (a t r ht.1 (by linarith [hr.1]) (hsub r hr).2) (Real.exp_pos r).le
    have l3 : (W t - ε) * I ≤ e ħ t * I := by linarith
    exact le_of_mul_le_mul_right l3 hI0
  have low : ∀ t ∈ Icc τ₀ τ₁, ∀ ε > 0, ∀ᶠ ħ in 𝓝[>] (0 : ℝ), W t - ε ≤ e ħ t := fun t ht ε hε => by
    rcases ht.2.eq_or_lt with h | h
    swap
    · exact lowI t ht h ε hε
    obtain ⟨δ, hδ, n1⟩ := near t ht (ε / 4) (by positivity)
    obtain ⟨d, hd, d1, d2, d3⟩ : ∃ d : ℝ, 0 < d ∧ d < δ ∧ d < t - τ₀ ∧ 2 * d * |E| ≤ ε / 4 := by
      have p : 0 < t - τ₀ := by linarith
      refine ⟨min (δ / 2) (min ((t - τ₀) / 2) (ε / (8 * (|E| + 1)))), by positivity, ?_, ?_, ?_⟩
      · linarith [min_le_left (δ / 2) (min ((t - τ₀) / 2) (ε / (8 * (|E| + 1))))]
      · linarith [(min_le_right (δ / 2) (min ((t - τ₀) / 2) (ε / (8 * (|E| + 1))))).trans (min_le_left _ _)]
      · have h1 := (min_le_right (δ / 2) (min ((t - τ₀) / 2) (ε / (8 * (|E| + 1))))).trans (min_le_right _ _)
        rw [le_div_iff₀ (by positivity)] at h1
        nlinarith [abs_nonneg E, (show 0 < min (δ / 2) (min ((t - τ₀) / 2) (ε / (8 * (|E| + 1)))) by positivity)]
    have hs : t - d ∈ Icc τ₀ τ₁ := ⟨by linarith, by linarith⟩
    have w1 := n1 (t - d) hs (by rw [show t - d - t = -d by ring, abs_neg, abs_of_pos hd]; exact d1)
    filter_upwards [first, hb, lowI (t - d) hs (by linarith) (ε / 4) (by positivity)] with ħ f b' l
    obtain ⟨i, f⟩ := f (t - d) t hs.1 (by linarith) ht.2
    have l1 : ∫ r in (t - d)..t, b ħ r ≤ ∫ _r in (t - d)..t, 2 * |E| := intervalIntegral.integral_mono_on (by linarith) i intervalIntegrable_const fun r hr => by
      have := b' r ⟨hs.1.trans hr.1, hr.2.trans ht.2⟩
      linarith [this.2.1, this.2.2.2, le_abs_self E]
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_sub_cancel] at l1
    linarith [(abs_lt.1 w1).1]
  intro t ht
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  filter_upwards [up t ht (ε / 2) (by positivity), low t ht (ε / 2) (by positivity)] with ħ a b
  rw [Real.dist_eq, abs_lt]; constructor <;> linarith

/-- **Every vacuum metric is followed without ripples and with momentum zero**, if no relabelling fixes it as a whole and it meets the walls in a null set of space and time. -/
def EveryVacuumU (L : ℝ) (f : ℕ → Obs) (V : ℝ → ∀ n : ℕ, ℝ → ℝ → HU n ≃ₗᵢ[ℂ] HU n) (N : ℝ → ℕ) : Prop := ∀ (P P' lam : Coord 2 → ℝ) (T0 τ₀ τ₁ : ℝ),
  (∀ r ∈ late T0, ContDiffAt ℝ 3 P r) → (∀ r ∈ late T0, ContDiffAt ℝ 3 P' r) → (∀ r ∈ late T0, ContDiffAt ℝ 2 lam r) →
  (∀ t x, T0 < t → P (Gowdy.pt t (x + L)) = P (Gowdy.pt t x)) → (∀ t x, T0 < t → P' (Gowdy.pt t (x + L)) = P' (Gowdy.pt t x)) →
  (∀ t x, T0 < t → lam (Gowdy.pt t (x + L)) = lam (Gowdy.pt t x)) →
  IsVacuum (Gowdy.gowdy P P' lam) (Gowdy.base ⁻¹' late T0) → T0 < τ₀ → τ₀ < τ₁ → Moves (uni P P') τ₀ τ₁ → ThinWalls P P' τ₀ τ₁ →
  ∃ x, FollowsVacuumU L f V N x P P' τ₀ τ₁

open Classical in
/-- A function after `T0`, and zero before. -/
def aft (T0 : ℝ) (P : Coord 2 → ℝ) (r : Coord 2) : ℝ := if T0 < r 0 then P r else 0

theorem aft_of {T0 : ℝ} {P : Coord 2 → ℝ} {r : Coord 2} (h : T0 < r 0) : aft T0 P r = P r := if_pos h

theorem aft_near {T0 : ℝ} {P : Coord 2 → ℝ} {r : Coord 2} (h : T0 < r 0) : aft T0 P =ᶠ[𝓝 r] P := by
  filter_upwards [(Gowdy.isOpen_late T0).mem_nhds (show r ∈ late T0 from h)] with x hx using aft_of hx

theorem aft_per {T0 L : ℝ} {P : Coord 2 → ℝ} (h : ∀ t x, T0 < t → P (Gowdy.pt t (x + L)) = P (Gowdy.pt t x)) (t x : ℝ) : aft T0 P (Gowdy.pt t (x + L)) = aft T0 P (Gowdy.pt t x) := by
  by_cases ht : T0 < t
  · rw [aft_of (show T0 < Gowdy.pt t (x + L) 0 from ht), aft_of (show T0 < Gowdy.pt t x 0 from ht), h t x ht]
  · rw [aft, aft, if_neg (show ¬T0 < Gowdy.pt t (x + L) 0 from ht), if_neg (show ¬T0 < Gowdy.pt t x 0 from ht)]

theorem aft_uni {T0 : ℝ} {P P' : Coord 2 → ℝ} {r : ℝ × ℝ} (h : T0 < r.1) : uni (aft T0 P) (aft T0 P') r = uni P P' r := by
  have a : aft T0 P (Gowdy.pt r.1 r.2) = P (Gowdy.pt r.1 r.2) := aft_of (show T0 < Gowdy.pt r.1 r.2 0 from h)
  have b : aft T0 P' (Gowdy.pt r.1 r.2) = P' (Gowdy.pt r.1 r.2) := aft_of (show T0 < Gowdy.pt r.1 r.2 0 from h)
  simp only [uni, gowdyPt, a, b]

theorem aft_energy {T0 L : ℝ} {P P' : Coord 2 → ℝ} {t : ℝ} (h : T0 < t) : Gowdy.energy (aft T0 P) (aft T0 P') L t = Gowdy.energy P P' L t := by
  rw [Gowdy.energy, Gowdy.energy]
  congr 1
  refine intervalIntegral.integral_congr fun θ _ => ?_
  have h' : T0 < Gowdy.pt t θ 0 := h
  simp only [Gowdy.density, coordPartial, (aft_near (P := P) h').fderiv_eq, (aft_near (P := P') h').fderiv_eq, aft_of (P := P) h']

/-- Every vacuum metric that is periodic at all times is followed without ripples. -/
theorem every_aux {L : ℝ} (hL : 0 < L) (V : ℝ → ∀ n : ℕ, ℝ → ℝ → HU n ≃ₗᵢ[ℂ] HU n)
    (hV : ∀ ħ, 0 < ħ → ∀ n, IsUnfoldedFlow L (gRen (fun _ _ => 1) ħ) (cCl ħ) n (V ħ n)) (hF : ∀ ħ, 0 < ħ → ∀ n, FirstLaw ħ n (V ħ n)) {P P' lam : Coord 2 → ℝ} {T0 τ₀ τ₁ : ℝ}
    (hP : ∀ r ∈ late T0, ContDiffAt ℝ 3 P r) (hP' : ∀ r ∈ late T0, ContDiffAt ℝ 3 P' r) (hl : ∀ r ∈ late T0, ContDiffAt ℝ 2 lam r)
    (pP : ∀ t x, T0 < t → P (Gowdy.pt t (x + L)) = P (Gowdy.pt t x)) (pP' : ∀ t x, T0 < t → P' (Gowdy.pt t (x + L)) = P' (Gowdy.pt t x)) (pl : ∀ t x, T0 < t → lam (Gowdy.pt t (x + L)) = lam (Gowdy.pt t x))
    (hvac : IsVacuum (Gowdy.gowdy P P' lam) (Gowdy.base ⁻¹' late T0)) (h0 : T0 < τ₀) (h01 : τ₀ < τ₁) (hm : Moves (uni P P') τ₀ τ₁) (hW : ThinWalls P P' τ₀ τ₁) : ∃ x, FollowsVacuumU L obsO V ptsN x P P' τ₀ τ₁ := by
  classical
  obtain ⟨x, hx, hfields, hstart⟩ := exists_follow_sharp hL obsO V hV hP hP' hl pP pP' hvac h0 h01.le hm
  have hZ : IsWave L T0 fun r => (uni P P' r : ℂ) := isWave_of_vacuum hP hP' hl pP pP' hvac
  obtain ⟨W, hWd⟩ : ∃ W : ℝ → ℝ, W = waveE L fun r => (uni P P' r : ℂ) := ⟨_, rfl⟩
  have hT : ∀ t ∈ Icc τ₀ τ₁, T0 < t := fun t ht => h0.trans_le ht.1
  have cW : ∀ t, T0 < t → HasDerivAt W (-(Real.exp (-2 * t) * slpI L (uni P P') t)) t := fun t ht => by rw [hWd]; exact waveE_deriv hL hZ ht
  have hen : ∀ t, T0 < t → W t = Gowdy.energy P P' L t := fun t ht => by
    rw [hWd]
    exact (metric_ints (τ₀ := T0) (τ₁ := t + 1) (fun r hr => (hP r hr.1).of_le (by norm_num)) (fun r hr => (hP' r hr.1).of_le (by norm_num)) ⟨ht, by linarith⟩).1
  -- the vectors of the form domain
  obtain ⟨q, hq⟩ := exists_fun_of_eventually (α := fun ħ => ℝ → QU (ptsN ħ) 1) (Q := fun ħ p => (∀ t, embU (ptsN ħ) 1 (p t) = V ħ (ptsN ħ) t 0 (x ħ)) ∧
      ∀ s t, s ≤ t → IntervalIntegrable (fun r => 2 * epl ħ r * ∑ i, ‖gapC (ptsN ħ) i (p r)‖ ^ 2) volume s t ∧ en (epl ħ t) (p t) + ∫ r in s..t, 2 * epl ħ r * ∑ i, ‖gapC (ptsN ħ) i (p r)‖ ^ 2 = en (epl ħ s) (p s)) (by
    filter_upwards [self_mem_nhdsWithin, hstart 1 one_pos] with ħ hħ ⟨q₀, a, _⟩
    have hħ : 0 < ħ := hħ
    obtain ⟨p, p1, p2⟩ := hF ħ hħ (ptsN ħ) τ₀ q₀
    refine ⟨p, fun t => ?_, p2⟩
    rw [p1, a]
    exact congrArg (fun S : HU (ptsN ħ) ≃ₗᵢ[ℂ] HU (ptsN ħ) => S (x ħ)) ((hV ħ hħ (ptsN ħ)).comp 0 τ₀ t))
  obtain ⟨e, he⟩ : ∃ e : ℝ → ℝ → ℝ, e = fun ħ t => kap L ħ (ptsN ħ) * en (epl ħ t) (q ħ t) := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : ℝ → ℝ → ℝ, b = fun ħ r => 2 * (Real.exp (-2 * r) * bndU L (q ħ r)) := ⟨_, rfl⟩
  have bform : ∀ ħ, 0 < ħ → ∀ r, kap L ħ (ptsN ħ) * (2 * epl ħ r * ∑ i, ‖gapC (ptsN ħ) i (q ħ r)‖ ^ 2) = b ħ r := fun ħ hħ r => by
    rw [hb]; simp only
    rw [bndU]; linear_combination (2 * ∑ i, ‖gapC (ptsN ħ) i (q ħ r)‖ ^ 2) * kap_epl hħ L (ptsN ħ) r
  have first : ∀ᶠ ħ in 𝓝[>] (0 : ℝ), ∀ s t, s ≤ t → IntervalIntegrable (b ħ) volume s t ∧ e ħ t + ∫ r in s..t, b ħ r = e ħ s := by
    filter_upwards [self_mem_nhdsWithin, hq] with ħ hħ h s t hst
    have hħ : 0 < ħ := hħ
    obtain ⟨i, h1⟩ := h.2 s t hst
    have e1 : b ħ = fun r => kap L ħ (ptsN ħ) * (2 * epl ħ r * ∑ i, ‖gapC (ptsN ħ) i (q ħ r)‖ ^ 2) := funext fun r => (bform ħ hħ r).symm
    rw [e1]
    refine ⟨i.const_mul _, ?_⟩
    rw [intervalIntegral.integral_const_mul, he]; simp only
    rw [← mul_add, h1]
  have pos : ∀ ħ, 0 < ħ → ∀ r, 0 ≤ b ħ r ∧ b ħ r ≤ 2 * e ħ r ∧ 0 ≤ e ħ r := fun ħ hħ r => by
    have h1 := kinU_nonneg hL ħ (q ħ r)
    have h2 := mul_nonneg (Real.exp_pos (-2 * r)).le (bndU_nonneg hL (q ħ r))
    have h3 := en_split (L := L) hħ r (q ħ r)
    rw [hb, he]; simp only
    rw [h3]
    exact ⟨by linarith, by linarith, by linarith⟩
  have start : ∀ ε > 0, ∀ᶠ ħ in 𝓝[>] (0 : ℝ), e ħ τ₀ ≤ W τ₀ + ε := fun ε hε => by
    filter_upwards [hstart ε hε, hq] with ħ ⟨q₀, a, c⟩ h
    have : q ħ τ₀ = q₀ := UnfoldedLattice.embU_injective _ 1 ((h.1 τ₀).trans a.symm)
    rw [he, hWd]; simp only
    rw [this]; exact c
  have bdd : ∀ᶠ ħ in 𝓝[>] (0 : ℝ), ∀ r ∈ Icc τ₀ τ₁, 0 ≤ b ħ r ∧ b ħ r ≤ 2 * e ħ r ∧ 0 ≤ e ħ r ∧ e ħ r ≤ W τ₀ + 1 := by
    filter_upwards [self_mem_nhdsWithin, first, start 1 one_pos] with ħ hħ f s r hr
    obtain ⟨a, c, d⟩ := pos ħ hħ r
    have h1 := (f τ₀ r hr.1).2
    have h2 : 0 ≤ ∫ y in τ₀..r, b ħ y := intervalIntegral.integral_nonneg hr.1 fun y _ => (pos ħ hħ y).1
    exact ⟨a, c, d, by linarith⟩
  have hFo : FollowsU L obsO V ptsN x P P' τ₀ τ₁ := ⟨hx, ⟨W τ₀ + 1, by
    filter_upwards [hq, bdd] with ħ h1 h2 τ hτ
    exact ⟨q ħ τ, h1.1 τ, by have := (h2 τ hτ).2.2.2; rwa [he] at this⟩⟩, hfields⟩
  -- continued periodically to all times
  have hloc : ∀ r : Coord 2, r 0 ∈ Ioo τ₀ τ₁ → T0 < r 0 := fun r hr => h0.trans hr.1
  have sA : ∀ r : Coord 2, r 0 ∈ Ioo τ₀ τ₁ → ContDiffAt ℝ 2 (aft T0 P) r := fun r hr => ((hP r (hloc r hr)).of_le (by norm_num)).congr_of_eventuallyEq (aft_near (hloc r hr))
  have sA' : ∀ r : Coord 2, r 0 ∈ Ioo τ₀ τ₁ → ContDiffAt ℝ 2 (aft T0 P') r := fun r hr => ((hP' r (hloc r hr)).of_le (by norm_num)).congr_of_eventuallyEq (aft_near (hloc r hr))
  have hFa : FollowsU L obsO V ptsN x (aft T0 P) (aft T0 P') τ₀ τ₁ := ⟨hFo.unit, hFo.energy, fun t ht v k => by
    have h1 := hFo.fields t ht v k
    have h2 : ∀ θ, gowdyPt (aft T0 P) (aft T0 P') (Gowdy.pt t θ) = gowdyPt P P' (Gowdy.pt t θ) := fun θ => aft_uni (r := (t, θ)) (hT t ht)
    simp only [h2]; exact h1⟩
  have hWa : ThinWalls (aft T0 P) (aft T0 P') τ₀ τ₁ := by
    unfold ThinWalls at hW ⊢
    filter_upwards [hW] with r h hr
    obtain ⟨g, hg⟩ := h hr
    exact ⟨g, by rw [aft_uni (h0.trans hr.1)]; exact hg⟩
  obtain ⟨q', c, E', hc, hq', H⟩ := fl_of_follows hL hV sA sA' (aft_per pP) (aft_per pP') hFa
  have same : ∀ᶠ ħ in 𝓝[>] (0 : ℝ), ∀ t ∈ Icc τ₀ τ₁, q' ħ t = c ħ t • q ħ t := by
    filter_upwards [hq, hq'] with ħ a b t ht
    exact UnfoldedLattice.embU_injective _ 1 (by rw [b t ht, map_smul, a.1 t])
  have uEq : ∀ r : ℝ × ℝ, r.1 ∈ Ioo τ₀ τ₁ → (fun r => (uni (aft T0 P) (aft T0 P') r : ℂ)) =ᶠ[𝓝 r] fun r => (uni P P' r : ℂ) := fun r hr => by
    filter_upwards [(isOpen_lt continuous_const continuous_fst).mem_nhds (show T0 < r.1 from h0.trans hr.1)] with s hs
    rw [aft_uni hs]
  have slpE : ∀ t ∈ Ioo τ₀ τ₁, slpI L (uni (aft T0 P) (aft T0 P')) t = slpI L (uni P P') t := fun t ht => by
    rw [slpI, slpI]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    simp only [dθ]
    rw [(uEq (t, θ) ht).fderiv_eq, aft_uni (r := (t, θ)) (h0.trans ht.1)]
  have wavE : ∀ t ∈ Ioo τ₀ τ₁, waveE L (fun r => (uni (aft T0 P) (aft T0 P') r : ℂ)) t = W t := fun t ht => by
    rw [(metric_ints sA sA' ht).1, aft_energy (h0.trans ht.1), hen t (h0.trans ht.1)]
  have bndP : ∀ {ħ : ℝ} (c : ℂ) (_ : ‖c‖ = 1) (v : QU (ptsN ħ) 1), bndU L (c • v) = bndU L v := fun c hc v => by simp only [bndU, map_smul, norm_smul, hc, one_mul]
  have cS : ContinuousOn (fun t => Real.exp (-2 * t) * slpI L (uni P P') t) (Icc τ₀ τ₁) := by
    have := cont_slpI (L := L) (u := uni P P') (τ₀ := T0) (τ₁ := τ₁ + 1) fun r hr => (hZ.smooth r hr.1).of_le (by norm_num)
    exact (by fun_prop : Continuous fun t : ℝ => Real.exp (-2 * t)).continuousOn.mul (this.mono fun t ht => ⟨hT t ht, by linarith [ht.2]⟩)
  have hWD : ∀ s t, τ₀ ≤ s → s ≤ t → t ≤ τ₁ → W s - W t = ∫ r in s..t, Real.exp (-2 * r) * slpI L (uni P P') r := fun s t hs hst ht => by
    have hsub : uIcc s t ⊆ Icc τ₀ τ₁ := by rw [uIcc_of_le hst]; exact Icc_subset_Icc hs ht
    have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := W) (fun r hr => cW r (hT r (hsub hr))) ((cS.mono hsub).neg.intervalIntegrable)
    rw [intervalIntegral.integral_neg] at h1
    linarith
  have lim := squeeze_energy (E := W τ₀ + 1) h01 (fun t ht => (cW t (hT t ht)).continuousAt.continuousWithinAt) hWD (e := e) (b := b) (first.mono fun ħ h s t _ hst _ => h s t hst) bdd start (fun s t hs hst ht ε hε => by
      have hI : ∀ r ∈ Icc s t, r ∈ Ioo τ₀ τ₁ := fun r hr => ⟨hs.trans_le hr.1, hr.2.trans_lt ht⟩
      have key := lower_full H hWa (lam := fun _ => 0) (lam' := fun _ => 0) (μ := fun r => Real.exp (-r)) contDiff_const (fun r => hasDerivAt_const r 0) continuous_const (by fun_prop) hs hst ht (show 0 < ε / 2 by positivity)
      filter_upwards [key, same] with ħ k sm
      have e1 : ∫ r in s..t, 1 / 2 * ((0 : ℝ) ^ 2 * velI L (uni (aft T0 P) (aft T0 P')) r + Real.exp (-r) ^ 2 * slpI L (uni (aft T0 P) (aft T0 P')) r + 2 * 0 * Real.exp (-r) * flxI L (uni (aft T0 P) (aft T0 P')) r) = 1 / 2 * ∫ r in s..t, Real.exp (-2 * r) * slpI L (uni P P') r := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun r hr => ?_
        rw [uIcc_of_le hst] at hr
        rw [slpE r (hI r hr), ← Real.exp_nat_mul, show ((2 : ℕ) : ℝ) * -r = -2 * r by push_cast; ring]; ring
      have e2 : ∫ r in s..t, ((0 : ℝ) ^ 2 * kinU L ħ (q' ħ r) + Real.exp (-r) ^ 2 * bndU L (q' ħ r) + 0 * Real.exp (-r) * momL L ħ (q' ħ r)) = 1 / 2 * ∫ r in s..t, b ħ r := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun r hr => ?_
        rw [uIcc_of_le hst] at hr
        rw [sm r (Ioo_subset_Icc_self (hI r hr)), bndP _ (hc ħ r), hb, ← Real.exp_nat_mul, show ((2 : ℕ) : ℝ) * -r = -2 * r by push_cast; ring]; ring
      rw [e1, e2] at k
      linarith) (fun s t hs hst ht ε hε => by
      have hI : ∀ r ∈ Icc s t, r ∈ Ioo τ₀ τ₁ := fun r hr => ⟨hs.trans_le hr.1, hr.2.trans_lt ht⟩
      have k1 := lower_mom H hWa (σ := 1) (by norm_num) hs hst ht (show 0 < ε by positivity)
      have k2 := lower_mom H hWa (σ := -1) (by norm_num) hs hst ht (show 0 < ε by positivity)
      have iW : IntervalIntegrable (fun r => Real.exp r * waveE L (fun r => (uni (aft T0 P) (aft T0 P') r : ℂ)) r) volume s t := ((Real.continuous_exp.continuousOn.mul (cont_waveE H.smooth)).mono fun r hr => hI r (by rwa [uIcc_of_le hst] at hr)).intervalIntegrable
      have iF : IntervalIntegrable (flxI L (uni (aft T0 P) (aft T0 P'))) volume s t := ((cont_flxI H.smooth).mono fun r hr => hI r (by rwa [uIcc_of_le hst] at hr)).intervalIntegrable
      filter_upwards [k1, k2, same, H.intEP hs hst ht] with ħ a d sm ⟨i1, i2⟩
      have i1 := i1 _ Real.continuous_exp
      rw [intervalIntegral.integral_add iW (iF.const_mul _), intervalIntegral.integral_add i1 (i2.const_mul _), intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at a d
      have e1 : ∫ r in s..t, Real.exp r * waveE L (fun r => (uni (aft T0 P) (aft T0 P') r : ℂ)) r = ∫ r in s..t, Real.exp r * W r := intervalIntegral.integral_congr fun r hr => by
        rw [uIcc_of_le hst] at hr
        rw [wavE r (hI r hr)]
      have e2 : ∫ r in s..t, Real.exp r * (kap L ħ (ptsN ħ) * en (epl ħ r) (q' ħ r)) = ∫ r in s..t, Real.exp r * e ħ r := intervalIntegral.integral_congr fun r hr => by
        rw [uIcc_of_le hst] at hr
        rw [sm r (Ioo_subset_Icc_self (hI r hr)), en_phase _ (hc ħ r), he]
      rw [e1, e2] at a d
      linarith)
  refine ⟨x, hFo, q, hq.mono fun ħ h t _ => h.1 t, fun t ht => by rw [← hen t (hT t ht)]; have := lim t ht; rwa [he] at this, fun s t hs hst ht => ?_⟩
  have m1 := mom_of_follows hL hV sA sA' (aft_per pP) (aft_per pP') hWa hFa (q := q) (hq.mono fun ħ h t _ => h.1 t) (fun t ht => by
    rw [aft_energy (h0.trans ht.1), ← hen t (h0.trans ht.1)]; have := lim t (Ioo_subset_Icc_self ht); rwa [he] at this) hs hst ht
  have hfl := ((Gowdy.gowdy_isVacuum_iff (Gowdy.isOpen_late T0) (fun r hr => (hP r hr).of_le (by norm_num)) (fun r hr => (hP' r hr).of_le (by norm_num)) hl).1 hvac).2
  have z : ∫ r in s..t, flxI L (uni (aft T0 P) (aft T0 P')) r = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => 0) fun r hr => ?_, intervalIntegral.integral_zero]
    rw [uIcc_of_le hst] at hr
    have hr' : r ∈ Ioo τ₀ τ₁ := ⟨hs.trans_le hr.1, hr.2.trans_lt ht⟩
    have h1 := (metric_ints (L := L) sA sA' hr').2
    have h2 : ∫ θ in (0 : ℝ)..L, Gowdy.flux (aft T0 P) (aft T0 P') (Gowdy.pt r θ) = ∫ θ in (0 : ℝ)..L, Gowdy.flux P P' (Gowdy.pt r θ) := intervalIntegral.integral_congr fun θ _ => by
      have h' : T0 < Gowdy.pt r θ 0 := h0.trans hr'.1
      simp only [Gowdy.flux, coordPartial, (aft_near (P := P) h').fderiv_eq, (aft_near (P := P') h').fderiv_eq, aft_of (P := P) h']
    rw [h2, total_flux_zero hl pl hfl (h0.trans hr'.1)] at h1
    simp only; linarith
  rwa [z] at m1

theorem everyVacuumU {L : ℝ} (hL : 0 < L) (V : ℝ → ∀ n : ℕ, ℝ → ℝ → HU n ≃ₗᵢ[ℂ] HU n)
    (hV : ∀ ħ, 0 < ħ → ∀ n, IsUnfoldedFlow L (gRen (fun _ _ => 1) ħ) (cCl ħ) n (V ħ n)) (hF : ∀ ħ, 0 < ħ → ∀ n, FirstLaw ħ n (V ħ n)) : EveryVacuumU L obsO V ptsN := by
  intro P P' lam T0 τ₀ τ₁ hP hP' hl pP pP' pl hvac h0 h01 hm hW
  exact every_aux hL V hV hF hP hP' hl pP pP' pl hvac h0 h01 hm hW

end RH.GravityLaw.UnfoldedOnly

#print axioms RH.GravityLaw.UnfoldedOnly.everyVacuumU
