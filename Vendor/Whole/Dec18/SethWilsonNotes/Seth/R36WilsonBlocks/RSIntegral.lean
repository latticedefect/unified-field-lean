import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R36WilsonBlocks.RSToggle

-- PORT: the next two options are the build options of the source project (its lakefile).
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000

set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory Filter StatementsV3 R35.Spokes R35.Cut R35.Block YMIRBasin.ConcreteLink
noncomputable section
namespace R35.Twist

variable {L : ℕ} [NeZero L]
local notation "Ω" => LatticeConfig 2 L
local notation "H" => latticeHaar 2 L

def floorRatio (β : ℝ) : ℝ := Real.exp (-(32 * |β|))

def tilt (β : ℝ) : ℝ := (2 + floorRatio β) / (1 + floorRatio β)

def level (β : ℝ) : ℝ := (2 + tilt β) / 2

def rate (β : ℝ) : ℝ := tilt β / level β

theorem tilt_bounds (β : ℝ) : 0 < tilt β ∧ tilt β < 2 := by
  have hq : 0 < floorRatio β := Real.exp_pos _
  unfold tilt
  exact ⟨by positivity, (div_lt_iff₀ (by positivity)).mpr (by linarith)⟩

theorem level_bounds (β : ℝ) : 0 < level β ∧ level β < 2 := by
  unfold level
  obtain ⟨h,h'⟩ := tilt_bounds β
  constructor <;> linarith

theorem rate_bounds (β : ℝ) : 0 < rate β ∧ rate β < 1 := by
  obtain ⟨ht,hu⟩ := tilt_bounds β
  have h := (level_bounds β).1
  exact ⟨div_pos ht h, (div_lt_iff₀ h).mpr (by unfold level; linarith)⟩

/-- The factor F lies in [1,2]. A single Haar flip bounds its weighted
integral even in the presence of an arbitrary nonnegative invariant G. -/
theorem one_factor (S : Finset (Link L)) (β : ℝ) (x : Ω) (e : Link L) (he : e ∈ S)
    (F G : C(Ω, ℝ)) (hF : ∀ u, 1 ≤ F u)
    (hpair : ∀ u, F u + F (toggle e u) ≤ 3)
    (hG : ∀ u, 0 ≤ G u) (hfixed : ∀ u, G (toggle e u) = G u) :
    refresh S (F*G*mass β) x ≤ tilt β * refresh S (G*mass β) x := by
  let W (u : Ω) := splice S x u
  let R (u : Ω) := (G*mass β : C(Ω, ℝ)) (W u)
  let P (u : Ω) := (F*G*mass β : C(Ω, ℝ)) (W u)
  let T := toggleEquiv e
  have hp := toggle_measure e
  have hi (J : C(Ω, ℝ)) : Integrable (fun u => J (W u)) H :=
    (pin S x J).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hr : Integrable R H := hi _
  have hf : Integrable P H := hi _
  have hi' : Integrable (fun u => 2 * R (T u) - P (T u)) H :=
    hp.integrable_comp_of_integrable ((hr.const_mul 2).sub hf)
  have hw : Integrable (fun u => floorRatio β * (P u - R u)) H :=
    (hf.sub hr).const_mul _
  have hle (u : Ω) : floorRatio β * (P u - R u) ≤ 2 * R (T u) - P (T u) := by
    have heq : W (T u) = toggle e (W u) := toggle_splice S x e he u
    simp only [P, R, heq, ContinuousMap.mul_apply, hfixed]
    have h₁ := mul_le_mul_of_nonneg_left (toggle_mass β e (W u))
      (mul_nonneg (sub_nonneg.mpr (hF (W u))) (hG (W u)))
    have h₂ := mul_le_mul_of_nonneg_right (hpair (W u))
      (mul_nonneg (hG (W u)) (show 0 ≤ mass β (toggle e (W u)) from (Real.exp_pos _).le))
    unfold floorRatio
    linarith only [h₁,h₂]
  have ha := integral_mono hw hi' hle
  have ht : (∫ u, 2 * R (T u) - P (T u) ∂H) = ∫ u, 2 * R u - P u ∂H :=
    hp.integral_comp' (f := T) (fun u => 2*R u - P u)
  rw [ht, integral_const_mul, integral_sub hf hr, integral_sub (hr.const_mul 2) hf,
    integral_const_mul] at ha
  change (∫ u, P u ∂H) ≤ tilt β * (∫ u, R u ∂H)
  have hq : 0 < floorRatio β := Real.exp_pos _
  rw [tilt, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  linarith only [ha]

theorem all_factors {ι : Type} (S : Finset (Link L)) (β : ℝ) (x : Ω)
    (e : ι → Link L) (he : ∀ i, e i ∈ S)
    (F : ι → C(Ω, ℝ)) (hf : ∀ i u, 1 ≤ F i u)
    (hp : ∀ i u, F i u + F i (toggle (e i) u) ≤ 3)
    (hs : ∀ i j, j ≠ i → ∀ u, F j (toggle (e i) u) = F j u)
    (s : Finset ι) :
    refresh S ((∏ i ∈ s, F i) * mass β) x ≤ tilt β ^ s.card * refresh S (mass β) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hg (u : Ω) : 0 ≤ (∏ j ∈ s, F j) u := by
      rw [ContinuousMap.prod_apply]
      exact Finset.prod_nonneg fun j _ => zero_le_one.trans (hf j u)
    have hfix (u : Ω) : (∏ j ∈ s, F j) (toggle (e i) u) = (∏ j ∈ s, F j) u := by
      rw [ContinuousMap.prod_apply, ContinuousMap.prod_apply]
      exact Finset.prod_congr rfl fun j hj => hs i j (fun h => hi (h ▸ hj)) u
    rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, pow_succ', mul_assoc (tilt β)]
    exact (one_factor S β x (e i) (he i) _ _ (hf i) (hp i) hg hfix).trans
      (mul_le_mul_of_nonneg_left ih (tilt_bounds _).1.le)

theorem bounded_sector {ι : Type} (S : Finset (Link L)) (β : ℝ) (x : Ω)
    (e : ι → Link L) (he : ∀ i, e i ∈ S)
    (F : ι → C(Ω, ℝ)) (hf : ∀ i u, 1 ≤ F i u)
    (hp : ∀ i u, F i u + F i (toggle (e i) u) ≤ 3)
    (hs : ∀ i j, j ≠ i → ∀ u, F j (toggle (e i) u) = F j u)
    (s : Finset ι) (B : C(Ω, ℝ))
    (hb : ∀ u, B u * level β ^ s.card ≤ ∏ i ∈ s, F i u) :
    conditionalMean β S B x ≤ rate β ^ s.card := by
  have hi (J : C(Ω, ℝ)) : Integrable (fun u => J (splice S x u)) H :=
    (pin S x J).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h : level β ^ s.card * refresh S (B*mass β) x ≤
      refresh S ((∏ i ∈ s, F i) * mass β) x := by
    change _ * (∫ u, (B*mass β : C(Ω, ℝ)) (splice S x u) ∂H) ≤ _
    rw [← integral_const_mul]
    refine integral_mono ((hi (B*mass β)).const_mul _) (hi ((∏ i ∈ s, F i)*mass β)) ?_
    intro u
    simp only [ContinuousMap.mul_apply, ContinuousMap.prod_apply]
    rw [← mul_assoc, mul_comm (level β ^ s.card)]
    exact mul_le_mul_of_nonneg_right (hb _) (Real.exp_pos _).le
  have hl := h.trans (all_factors S β x e he F hf hp hs s)
  rw [mean_fiber β S B, pull S _ _ (mean_outside β S B), ContinuousMap.mul_apply,
    ← mul_assoc] at hl
  have hu := le_of_mul_le_mul_right hl (pinned_mass_pos β S x)
  rw [rate, div_pow, le_div_iff₀ (pow_pos (level_bounds β).1 _), mul_comm]
  exact hu

end R35.Twist
