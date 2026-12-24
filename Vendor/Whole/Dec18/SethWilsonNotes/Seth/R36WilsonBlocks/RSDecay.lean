import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R36WilsonBlocks.RSPair

-- PORT: the next two options are the build options of the source project (its lakefile).
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000

set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory Filter R35.Block.Reflected StatementsV3 R35.Spokes R35.Cut R35.Block YMIRBasin.ConcreteLink
open YMCentre.Twist.ElectricRP
noncomputable section
namespace R35.Twist

variable {n h : ℕ} [NeZero (n*h)]
local notation "Y" => LatticeConfig 2 (n*h)
local notation "A" => mask (h:=h) 0

/-- Remaining spatial hypothesis. The pattern may depend on the block pair
and cutoff but is fixed before the boundary and both probes are chosen. -/
def Residual (β : ℝ) (n h : ℕ) [NeZero (n*h)] : Prop :=
  ∀ i j : Fin n, i ≠ j → ¬ Apart i j →
    ∃ a : Fin 3 → (ZMod (n*h) × ZMod (n*h)) → ℝ, ∀ x : LatticeConfig 2 (n*h),
    (∀ d : Fin 3, score (a d) (mid h (rescue i j)) (mid h (rescue j i))
        (axisConfig (view d) x) < level β ^ (n*h*(n*h))) →
    ∀ U V : C(LatticeConfig 2 (n*h), ℝ),
    Supports (spatialRim 0 (mask (h:=h) 0 i) (mask (h:=h) 0 j)) U →
    Supports (spatialRim 0 (mask (h:=h) 0 j) (mask (h:=h) 0 i)) V →
    Quiet (mask (h:=h) 0 j) U → Quiet (mask (h:=h) 0 i) V →
    let S := mask (h:=h) 0 i ∪ mask (h:=h) 0 j
    conditionalMean β S U (onCollar S x) = 0 →
    conditionalMean β S V (onCollar S x) = 0 →
    signedPair β S (15/34) U V (onCollar S x) ≤ 0

theorem rescue_from_residual (β : ℝ) (hn : 8 ≤ n) (hh : 2 ≤ h)
    (hq : 3 * rate β ^ (n*h*(n*h)) ≤ 1/76) (hg : Residual β n h) :
    RareSpatial 0 β n h (8/17) (1/34) := by
  intro i j hij ha
  obtain ⟨a,hgood⟩ := hg i j hij ha
  let t := mid h (rescue i j)
  let s := mid h (rescue j i)
  have hm := three_axes hn hh hij β a
  refine ⟨keep β a t s, exceptional β a t s, keep_support hn hh hij ha β a,
    (fun x => (cover_bounds β a t s x).1), cover_sq β a t s, ?_, ?_, ?_⟩
  · intro x hx
    rw [show (8/17:ℝ)-1/34 = 15/34 by norm_num]
    exact hgood x (cover_active β a t s x hx)
  · intro x
    rw [quota_value]
    exact (hm.1 x).trans hq
  · intro x
    rw [quota_value]
    exact (hm.2 x).trans hq

theorem volume_quota (β : ℝ) (h : ℕ) (hh : 2 ≤ h)
    (M n : ℕ → ℕ) (hvol : Tendsto M atTop atTop) (hL : ∀ v, 2*M v = n v*h) :
    ∀ᶠ v in atTop, 8 ≤ n v ∧ 3 * rate β ^ (n v*h*(n v*h)) ≤ 1/76 := by
  have hr := rate_bounds β
  have hz := tendsto_pow_atTop_nhds_zero_of_lt_one hr.1.le hr.2
  obtain ⟨N,hN⟩ := eventually_atTop.1
    (hz.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/228)))
  filter_upwards [hvol.eventually (eventually_ge_atTop (8*h+N))] with v hv
  have he := hL v
  have hn : 8 ≤ n v := by
    by_contra! hlt
    have hp := Nat.mul_le_mul_right h hlt.le
    omega
  have hN' : N ≤ n v*h*(n v*h) :=
    le_trans (by omega : N ≤ n v*h) (Nat.le_mul_of_pos_left _ (by omega))
  exact ⟨hn, by linarith only [hN _ hN']⟩

/-- Actual Wilson decay, conditional only on the remaining spatial test
and the observable bounds of rare_decay, with volume first. -/
theorem residual_decay (M n : ℕ → ℕ → ℕ) (H s : ℕ → ℕ)
    [∀ k v, NeZero (M k v)] [∀ k v, NeZero (n k v*H k)]
    (β : ℕ → ℝ)
    (F : ∀ k v, C(LatticeConfig 2 (2*M k v), ℝ))
    (hh : ∀ k, 2 ≤ H k) (hvol : ∀ k, Tendsto (M k) atTop atTop)
    (hL : ∀ k v, 2*M k v = n k v*H k)
    (ht : ∀ᶠ k in atTop, ∀ᶠ v in atTop,
      Residual (β k) (n k v) (H k))
    (hF : ∀ᶠ k in atTop, ∀ᶠ v in atTop, InTimes 0 (fun p => p < s k*H k) (F k v))
    (hC : ∀ᶠ k in atTop, ∃ C : ℝ, ∀ᶠ v in atTop, sigmaW (β k) (F k v) ≤ C)
    {B : ℝ} (hB : ∀ᶠ k in atTop,
      limsup (fun v => connected (β k) (F k v) (H k) 0) atTop ≤ B) (m : ℕ) :
    let G := fun j k => limsup (fun v => connected (β k) (F k v) (H k) j) atTop
    0 ≤ limsup (G m) atTop ∧
      limsup (G m) atTop ≤ (16/25:ℝ)^m * limsup (G 0) atTop := by
  refine rare_decay M n H s β F hh hvol hL ?_ hF hC hB m
  filter_upwards [ht] with k hk
  filter_upwards [hk, volume_quota (β k) (H k) (hh k) (M k) (n k) (hvol k) (hL k)] with v hv hq
  exact rescue_from_residual (β k) hq.1 (hh k) hq.2 hv

section
variable {L : ℕ} [NeZero L]

/-- One integer per coupling suffices for every size and orientation. -/
theorem tolerance (β : ℝ) :
    ∃ m : ℕ, 0 < m ∧ (level β / 2) ^ m ≤ (1/2:ℝ) := by
  obtain ⟨hp,hu⟩ := level_bounds β
  have hz := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by positivity : 0 ≤ level β / 2) (by linarith)
  obtain ⟨m,hm,h⟩ := ((eventually_gt_atTop (0:ℕ)).and
    (hz.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2)))).exists
  exact ⟨m,hm,h.le⟩

theorem score_large (β : ℝ) (a : ZMod L × ZMod L → ℝ) (t s : ZMod L)
    (u : LatticeConfig 2 L) {m : ℕ} (hm : (level β/2)^m ≤ 1/2)
    (bad : Finset (ZMod L × ZMod L)) (hc : m * bad.card ≤ L*L)
    (halign : ∀ p, p ∉ bad → 1 ≤ a p * (wire t p u * wire s p u)) :
    level β ^ (L*L) ≤ score a t s u := by
  have hi : (2:ℝ) ^ (L*L) ≤ 2 ^ bad.card * score a t s u := by
    have he : (∏ _p : ZMod L × ZMod L, (2:ℝ)) ≤
        ∏ p, ((if p ∈ bad then (2:ℝ) else 1) * response a t s p u) := by
      refine Finset.prod_le_prod (fun _ _ => by norm_num) (fun p _ => ?_)
      split
      · next _ =>
          exact le_mul_of_one_le_right (by norm_num) (bump_one _)
      · next hp =>
          have hl := (halign p hp).trans (le_max_right (0:ℝ) _)
          simp only [response, ContinuousMap.coe_mk, bump, min_eq_left hl, one_mul]
          norm_num
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_prod, ZMod.card,
      Finset.prod_mul_distrib, ← Finset.prod_filter] at he
    simpa [score, ContinuousMap.prod_apply] using he
  obtain ⟨hp,hupper⟩ := level_bounds β
  have hw := pow_le_pow_of_le_one (by positivity : 0 ≤ level β / 2) (by linarith : level β / 2 ≤ 1) hc
  rw [pow_mul _ m bad.card] at hw
  have hw' := hw.trans (pow_le_pow_left₀ (by positivity) hm bad.card)
  rw [div_pow, div_pow, one_pow, div_le_div_iff₀ (by positivity) (by positivity), one_mul] at hw'
  exact le_of_mul_le_mul_right ((hw'.trans hi).trans_eq (mul_comm _ _)) (by positivity)

theorem defects_covered (β : ℝ) (a : Fin 3 → ZMod L × ZMod L → ℝ) (t s : ZMod L)
    (u : LatticeConfig 2 L) {m : ℕ} (hm : (level β/2)^m ≤ 1/2)
    (bad : Finset (ZMod L × ZMod L)) (hc : m * bad.card ≤ L*L) (d : Fin 3)
    (halign : ∀ p, p ∉ bad → 1 ≤ a d p *
      (wire t p (axisConfig (view d) u) * wire s p (axisConfig (view d) u))) :
    exceptional β a t s u = 1 := by
  have he : keep β a t s u = 0 := by
    by_contra h
    exact (cover_active β a t s u h d).not_ge (score_large β _ _ _ _ hm bad hc halign)
  simpa only [he, zero_pow (by decide : 2 ≠ 0), zero_add] using cover_sq β a t s u

end

section

/-- The remaining two transverse labels do not enter the horizontal
boundary link. This handles all permutations fixing the time direction. -/
theorem wire_permuted {L : ℕ} (σ : Equiv.Perm (Fin 4)) (hσ : σ 0 = 0)
    (d : Fin 3) (hd : σ d.succ = 1) (N : ℕ) (t : ZMod L) (p : ZMod L × ZMod L) :
    wire t p (axisConfig (view d) (axisConfig σ (boundary N))) = wire t p (boundary N) := by
  have hd' : σ (view d 1) = 1 := by simp [view, hd]
  have h0 : σ (view d 0) = 0 := by rw [view_time, hσ]
  have hlink (v : LatticeSite L) :
      axisConfig (view d) (axisConfig σ (boundary N)) v 1 = boundary N v 1 := by
    have he (a : Fin 4) (ha : σ (view d a) = a) :
        axisSite σ (axisSite (view d) v) a = v a := by
      have h := axisSite_apply_perm σ (axisSite (view d) v) (view d a)
      rw [ha, axisSite_apply_perm] at h
      exact h
    simp only [axisConfig, hd', boundary, boundaryAngle, if_true, clock, he 0 h0, he 1 hd']
  have loop_eq (k : ℕ) :
      horizontal (axisConfig (view d) (axisConfig σ (boundary N))) (anchor t p) 0 k =
      horizontal (boundary N) (anchor t p) 0 k := by
    induction k with
    | zero => rfl
    | succ k ih => rw [horizontal, horizontal, ih, hlink]
  exact congrArg YMCentre.Compactified.halfReTr (loop_eq L)

theorem permuted_twist (hn : 8 ≤ n) (hh : 2 ≤ h)
    (i j : Fin n) (hi : i.val = 0) (hj : j.val = 1)
    (β : ℝ) (σ : Equiv.Perm (Fin 4)) (hσ : σ 0 = 0) :
    let t := mid h (rescue i j)
    let s := mid h (rescue j i)
    ∀ᶠ u in nhds (axisConfig σ (boundary (L:=n*h) (3*h))),
      exceptional β (fun _ _ => -2) t s u = 1 := by
  intro t s
  obtain ⟨d,hd⟩ : ∃ d : Fin 3, σ d.succ = 1 := by
    have he := σ.apply_symm_apply 1
    generalize σ.symm 1 = v at he
    fin_cases v
    · exact False.elim ((by decide : (0:Fin 4) ≠ 1) (hσ.symm.trans he))
    · exact ⟨0,he⟩
    · exact ⟨1,he⟩
    · exact ⟨2,he⟩
  let x := axisConfig σ (boundary (L:=n*h) (3*h))
  let a : Fin 3 → (ZMod (n*h) × ZMod (n*h)) → ℝ := fun _ _ => -2
  let F : C(Y, ℝ) := relabel (view d) (score (a d) t s)
  have hsize := Nat.mul_le_mul_right h hn
  have hline (p) : response (a d) t s p (axisConfig (view d) x) = 2 := by
    have hx := wire_boundary (N:=3*h) (L:=n*h) (by omega) (by omega) p
    obtain ⟨ht,hs⟩ := mid_pair hn hh i j hi hj
    unfold t s x
    rw [ht,hs]
    simp only [response, ContinuousMap.coe_mk, wire_permuted σ hσ d hd, hx.1, hx.2]
    norm_num [a, bump]
  have hbig : level β ^ (n*h*(n*h)) < F x := by
    change _ < score (a d) t s (axisConfig (view d) x)
    rw [score, ContinuousMap.prod_apply]
    simp only [hline, Finset.prod_const, Finset.card_univ, Fintype.card_prod, ZMod.card]
    exact pow_lt_pow_left₀ (level_bounds β).2 (level_bounds β).1.le
      (Nat.ne_of_gt (by positivity))
  filter_upwards [F.continuous.continuousAt.eventually (lt_mem_nhds hbig)] with u hu
  have he : keep β a t s u = 0 := by
    by_contra h
    exact (cover_active β a t s u h d).not_ge (le_of_lt hu)
  simpa only [he, zero_pow (by decide : 2 ≠ 0), zero_add] using cover_sq β a t s u

end

/-- Uniform over all pairs, patterns, block widths and exterior values at
a fixed coupling. The required side length can depend on that coupling. -/
theorem suppression (β : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ L₀ : ℕ, ∀ (n h : ℕ) [NeZero (n*h)], 8 ≤ n → 2 ≤ h → L₀ ≤ n*h →
      ∀ i j : Fin n, i ≠ j →
      ∀ a : Fin 3 → (ZMod (n*h) × ZMod (n*h)) → ℝ,
      let B := exceptional β a (mid h (rescue i j)) (mid h (rescue j i))
      ∀ x, conditionalMean β (mask (h:=h) 0 (rescue i j)) B x < ε ∧
           conditionalMean β (mask (h:=h) 0 (rescue j i)) B x < ε := by
  have hr := rate_bounds β
  have hz := tendsto_pow_atTop_nhds_zero_of_lt_one hr.1.le hr.2
  obtain ⟨N,hN⟩ := eventually_atTop.1 (hz.eventually (gt_mem_nhds
    (show (0:ℝ) < ε/3 by positivity)))
  refine ⟨N,?_⟩
  intro n h _ hn hh hL i j hij a B x
  have hb : N ≤ n*h*(n*h) := hL.trans (Nat.le_mul_of_pos_left _ (by positivity))
  have hl : 3 * rate β ^ (n*h*(n*h)) < ε := by linarith only [hN _ hb]
  have ht := three_axes hn hh hij β a
  exact ⟨(ht.1 x).trans_lt hl, (ht.2 x).trans_lt hl⟩

theorem rate_exact (β : ℝ) :
    rate β = 1 - Real.exp (-(32 * |β|)) / (4 + 3 * Real.exp (-(32 * |β|))) := by
  unfold rate level tilt floorRatio
  field_simp
  ring

end R35.Twist
