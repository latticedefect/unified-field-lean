import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R36WilsonBlocks.RSIndex
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R36WilsonBlocks.RSLayer
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R36WilsonBlocks.RCBinary

-- PORT: the next two options are the build options of the source project (its lakefile).
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000

set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory Filter StatementsV3 R35.Spokes R35.Cut R35.Block YMIRBasin.ConcreteLink
noncomputable section
namespace R35.Twist

section
variable {n h : ℕ} [NeZero (n*h)]
local notation "Y" => LatticeConfig 2 (n*h)
local notation "A" => mask (h:=h) 0

theorem rescue_distinct (hn : 8 ≤ n) {i j : Fin n} (hne : i ≠ j) :
    rescue i j ≠ rescue j i := by
  have hv : i.val ≠ j.val := fun h => hne (Fin.ext h)
  intro he
  have h := congrArg Fin.val he
  simp only [rescue] at h
  split_ifs at h <;> omega

theorem mid_distinct (hn : 8 ≤ n) (hh : 2 ≤ h) {i j : Fin n} (hne : i ≠ j) :
    mid h i ≠ mid h j := by
  intro he
  have hx := (mid_hit hn hh i i).mpr rfl
  rw [he] at hx
  exact hne ((mid_hit hn hh i j).mp hx)

theorem rescue_outside (hn : 8 ≤ n) (hh : 2 ≤ h) {i j : Fin n}
    (hne : i ≠ j) (ha : ¬ Apart i j) (v : LatticeSite (n*h)) (d : Fin 4)
    (hv : v 0 = mid h (rescue i j)) : (v,d) ∈ (A i ∪ A j)ᶜ := by
  obtain ⟨hi,hj⟩ := rescue_ne hn hne ha
  simp only [Finset.mem_compl, Finset.mem_union, mem_mask, hv, mid_hit hn hh]
  exact fun h => h.elim hi.symm hj.symm

theorem match_support (hn : 8 ≤ n) (hh : 2 ≤ h) {i j : Fin n}
    (hne : i ≠ j) (ha : ¬ Apart i j) (β : ℝ) (a : (ZMod (n*h) × ZMod (n*h)) → ℝ) :
    Supports (A i ∪ A j)ᶜ
      (outsideHood β a (mid h (rescue i j)) (mid h (rescue j i))) := by
  refine hood_support _ _ _ _ _
    (fun v hv => rescue_outside hn hh hne ha v 1 hv) ?_
  intro v hv
  rw [Finset.union_comm]
  exact rescue_outside hn hh hne.symm (fun h => ha h.symm) v 1 hv

theorem match_mean (hn : 8 ≤ n) (hh : 2 ≤ h) {i j : Fin n}
    (hne : i ≠ j) (β : ℝ) (a : (ZMod (n*h) × ZMod (n*h)) → ℝ) (x : Y) :
    conditionalMean β (A i) (hood β a (mid h i) (mid h j)) x ≤ rate β ^ (n*h*(n*h)) := by
  apply hood_mean β a _ _ (mid_distinct hn hh hne)
  intro p
  apply (mem_mask _ _ _).mpr
  exact (mid_hit hn hh i i).mpr rfl

theorem two_updates (hn : 8 ≤ n) (hh : 2 ≤ h) {i j : Fin n}
    (hne : i ≠ j) (β : ℝ) (a : (ZMod (n*h) × ZMod (n*h)) → ℝ) :
    let B := hood β a (mid h (rescue i j)) (mid h (rescue j i))
    (∀ x, conditionalMean β (A (rescue i j)) B x ≤ rate β ^ (n*h*(n*h))) ∧
    (∀ x, conditionalMean β (A (rescue j i)) B x ≤ rate β ^ (n*h*(n*h))) := by
  intro B
  have he := rescue_distinct hn hne
  refine ⟨match_mean hn hh he β a, ?_⟩
  unfold B
  rw [hood_flip]
  exact match_mean hn hh he.symm β a

/-- The exceptional sector includes an open neighborhood of the explicit
twisted exterior, with a strict margin at every finite coupling. -/
theorem actual_twist (hn : 8 ≤ n) (hh : 2 ≤ h)
    (i j : Fin n) (hi : i.val = 0) (hj : j.val = 1) (β : ℝ) :
    let t := mid h (rescue i j)
    let s := mid h (rescue j i)
    ∀ᶠ u in nhds (boundary (L:=n*h) (3*h)),
      hood β (fun _ => -2) t s u = 1 ∧ outsideHood β (fun _ => -2) t s u = 0 := by
  intro t s
  let a : (ZMod (n*h) × ZMod (n*h)) → ℝ := fun _ => -2
  have hsize := Nat.mul_le_mul_right h hn
  have he (p) : response a t s p (boundary (3*h)) = 2 := by
    have hx := wire_boundary (N:=3*h) (L:=n*h) (by omega) (by omega) p
    obtain ⟨ht,hs⟩ := mid_pair hn hh i j hi hj
    unfold t s
    rw [ht,hs]
    simp only [response, ContinuousMap.coe_mk, hx.1, hx.2]
    norm_num [a, bump]
  have hbig : level β ^ (n*h*(n*h)) < score a t s (boundary (3*h)) := by
    rw [score, ContinuousMap.prod_apply]
    simp only [he, Finset.prod_const, Finset.card_univ, Fintype.card_prod, ZMod.card]
    exact pow_lt_pow_left₀ (level_bounds β).2 (level_bounds β).1.le
      (Nat.ne_of_gt (by positivity))
  filter_upwards [(score a t s).continuous.continuousAt.eventually
    (lt_mem_nhds hbig)] with u hu
  exact hood_full β a t s u (le_of_lt hu)

end

section
open YMCentre.Twist.ElectricRP

def relabel {L : ℕ} (σ : Equiv.Perm (Fin 4)) (F : C(LatticeConfig 2 L, ℝ)) :
    C(LatticeConfig 2 L, ℝ) :=
  ⟨fun x => F (axisConfig σ x), F.continuous.comp (continuous_axis σ)⟩

variable {n h : ℕ} [NeZero (n*h)]

private theorem relabel_mask (σ : Equiv.Perm (Fin 4)) (hs : σ 0 = 0) (i : Fin n)
    (v : LatticeSite (n*h)) (d : Fin 4) :
    (axisSite σ v, σ d) ∈ mask (h:=h) 0 i ↔ (v,d) ∈ mask (h:=h) 0 i := by
  have ht := axisSite_apply_perm σ v 0
  rw [hs] at ht
  simp only [mem_mask, ht]

theorem relabel_mean (σ : Equiv.Perm (Fin 4)) (hs : σ 0 = 0) (β : ℝ) (i : Fin n)
    (F : C(LatticeConfig 2 (n*h), ℝ)) (x : LatticeConfig 2 (n*h)) :
    conditionalMean β (mask (h:=h) 0 i) (relabel σ F) x =
      conditionalMean β (mask (h:=h) 0 i) F (axisConfig σ x) := by
  let S := mask (h:=h) 0 i
  have hsp (u : LatticeConfig 2 (n*h)) :
      splice S (axisConfig σ x) (axisConfig σ u) = axisConfig σ (splice S x u) := by
    funext v d
    simp only [splice, axisConfig, S, relabel_mask σ hs]
  have hcov (G : C(LatticeConfig 2 (n*h), ℝ)) :
      refresh S (relabel σ G) x = refresh S G (axisConfig σ x) := by
    have he := integral_axisConfig 2 (n*h) σ (fun u => G (splice S (axisConfig σ x) u))
      (pin S (axisConfig σ x) G).continuous
    simp only [hsp] at he
    exact he
  have hm : relabel σ (mass (L:=n*h) β) = mass β := by
    ext u
    change Real.exp (-wilsonAction 2 (n*h) β (axisConfig σ u)) =
      Real.exp (-wilsonAction 2 (n*h) β u)
    rw [action_axis]
  have hmul : relabel σ F * mass β = relabel σ (F * mass β) := by
    exact congrArg (fun J => relabel σ F * J) hm.symm
  have ratio (G : C(LatticeConfig 2 (n*h), ℝ)) (u : LatticeConfig 2 (n*h)) :
      conditionalMean β S G u = refresh S (G * mass β) u / refresh S (mass β) u := by
    apply (eq_div_iff (pinned_mass_pos β S u).ne').mpr
    rw [mean_fiber β S G, pull S _ _ (mean_outside β S G), ContinuousMap.mul_apply]
  have hden := hcov (mass β)
  rw [hm] at hden
  rw [ratio, ratio, hmul, hcov, hden]

theorem relabel_support (σ : Equiv.Perm (Fin 4)) (hs : σ 0 = 0) (i j : Fin n)
    (F : C(LatticeConfig 2 (n*h), ℝ)) (hf : Supports (mask (h:=h) 0 i ∪ mask (h:=h) 0 j)ᶜ F) :
    Supports (mask (h:=h) 0 i ∪ mask (h:=h) 0 j)ᶜ (relabel σ F) := by
  intro x y he
  apply hf (axisConfig σ x) (axisConfig σ y)
  rintro ⟨v,d⟩ hk
  apply he (axisSite σ v, σ d)
  simpa only [Finset.mem_compl, Finset.mem_union, relabel_mask σ hs] using hk

end


section
variable {L : ℕ} [NeZero L]
local notation "Ω" => LatticeConfig 2 L
local notation "H" => latticeHaar 2 L

theorem mean_union (β : ℝ) (S : Finset (Link L)) (B U V W : C(Ω, ℝ))
    (hb : ∀ x, B x ≤ U x + V x + W x) (x : Ω) :
    conditionalMean β S B x ≤ conditionalMean β S U x + conditionalMean β S V x +
      conditionalMean β S W x := by
  let w := piece β (nearFaces S)
  have hw : 0 < refresh S w x := denom_pos β S x
  have hi (G : C(Ω, ℝ)) : Integrable (fun z => G (splice S x z)) H :=
    (pin S x G).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  change refresh S (B*w) x / refresh S w x ≤ refresh S (U*w) x / refresh S w x +
    refresh S (V*w) x / refresh S w x + refresh S (W*w) x / refresh S w x
  rw [← add_div, ← add_div]
  refine div_le_div_of_nonneg_right ?_ hw.le
  change (∫ z, (B*w) (splice S x z) ∂H) ≤ (∫ z, (U*w) (splice S x z) ∂H) +
    (∫ z, (V*w) (splice S x z) ∂H) + (∫ z, (W*w) (splice S x z) ∂H)
  have huv : Integrable (fun z => (U*w) (splice S x z) + (V*w) (splice S x z)) H :=
    (hi (U*w)).add (hi (V*w))
  rw [← integral_add (hi (U*w)) (hi (V*w)), ← integral_add huv (hi (W*w))]
  refine integral_mono (hi (B*w)) (huv.add (hi (W*w))) ?_
  intro z
  simpa only [Pi.add_apply, ContinuousMap.mul_apply, add_mul] using
    mul_le_mul_of_nonneg_right (hb (splice S x z))
      (show 0 ≤ w (splice S x z) from (Real.exp_pos _).le)

end

theorem union_three (a b c u v w : ℝ) (ha : a^2+u=1) (hb : b^2+v=1) (hc : c^2+w=1)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w) :
    0 ≤ 1 - (a*b*c)^2 ∧ 1 - (a*b*c)^2 ≤ u+v+w := by
  have ha' : a^2 ≤ 1 := by linarith only [ha, hu]
  have hb' : b^2 ≤ 1 := by linarith only [hb, hv]
  have hab : (a*b)^2 ≤ 1 := by
    rw [mul_pow]
    exact (mul_le_mul ha' hb' (sq_nonneg _) zero_le_one).trans_eq (one_mul _)
  have ht : 1 - (a*b*c)^2 = u + a^2*v + (a*b)^2*w := by
    linear_combination -ha - a^2 * hb - (a*b)^2 * hc
  rw [ht]
  exact ⟨add_nonneg (add_nonneg hu (mul_nonneg (sq_nonneg _) hv)) (mul_nonneg (sq_nonneg _) hw),
    add_le_add (add_le_add le_rfl (mul_le_of_le_one_left hv ha')) (mul_le_of_le_one_left hw hab)⟩

open YMCentre.Twist.ElectricRP
section

def view (d : Fin 3) : Equiv.Perm (Fin 4) := Equiv.swap 1 d.succ

theorem view_time (d : Fin 3) : view d 0 = 0 := by
  fin_cases d <;> decide

variable {L : ℕ} [NeZero L]
local notation "Ω" => LatticeConfig 2 L

omit [NeZero L] in
theorem view_twice (d : Fin 3) (u : Ω) :
    axisConfig (view d) (axisConfig (view d) u) = u := by
  have he (v : LatticeSite L) : axisSite (view d) (axisSite (view d) v) = v := by
    funext i
    simp [axisSite_apply, view]
  funext v i
  simp only [axisConfig, he]
  simp [view]

variable (β : ℝ) (a : Fin 3 → (ZMod L × ZMod L) → ℝ) (t s : ZMod L)

def gate (d : Fin 3) : C(Ω, ℝ) := relabel (view d) (outsideHood β (a d) t s)
def costAxis (d : Fin 3) : C(Ω, ℝ) := relabel (view d) (hood β (a d) t s)
def keep : C(Ω, ℝ) := gate β a t s 0 * gate β a t s 1 * gate β a t s 2
def exceptional : C(Ω, ℝ) := 1 - keep β a t s * keep β a t s

theorem cover_sq (u : Ω) : (keep β a t s u)^2 + exceptional β a t s u = 1 := by
  simp [exceptional, sq]

theorem cover_bounds (u : Ω) : 0 ≤ exceptional β a t s u ∧
    exceptional β a t s u ≤ costAxis β a t s 0 u + costAxis β a t s 1 u + costAxis β a t s 2 u := by
  have he (d : Fin 3) := hood_sq β (a d) t s (axisConfig (view d) u)
  have hb (d : Fin 3) := (hood_bounds β (a d) t s (axisConfig (view d) u)).1
  simpa only [exceptional, keep, ContinuousMap.sub_apply, ContinuousMap.one_apply,
    ContinuousMap.mul_apply, sq, gate, costAxis, relabel, ContinuousMap.coe_mk]
    using union_three _ _ _ _ _ _ (he 0) (he 1) (he 2) (hb 0) (hb 1) (hb 2)

theorem gate_active (u : Ω) (hu : keep β a t s u ≠ 0) (d : Fin 3) :
    gate β a t s d u ≠ 0 := by
  simp only [keep, ContinuousMap.mul_apply, ne_eq, mul_eq_zero, not_or] at hu
  fin_cases d
  · exact hu.1.1
  · exact hu.1.2
  · exact hu.2

theorem cover_active (u : Ω) (hu : keep β a t s u ≠ 0) (d : Fin 3) :
    score (a d) t s (axisConfig (view d) u) < level β ^ (L*L) :=
  lt_of_not_ge fun h => gate_active β a t s u hu d
    (hood_full β (a d) t s (axisConfig (view d) u) h).2

end

section
variable {n h : ℕ} [NeZero (n*h)]
local notation "Y" => LatticeConfig 2 (n*h)
local notation "A" => mask (h:=h) 0

theorem keep_support (hn : 8 ≤ n) (hh : 2 ≤ h) {i j : Fin n}
    (hne : i ≠ j) (ha : ¬ Apart i j) (β : ℝ)
    (a : Fin 3 → (ZMod (n*h) × ZMod (n*h)) → ℝ) :
    Supports (A i ∪ A j)ᶜ (keep β a (mid h (rescue i j)) (mid h (rescue j i))) := by
  intro u v h
  have he (d : Fin 3) := relabel_support (view d) (view_time d) i j _
    (match_support hn hh hne ha β (a d)) u v h
  simp only [keep, gate, ContinuousMap.mul_apply, he]

theorem cost_refresh (β : ℝ) (a : Fin 3 → (ZMod (n*h) × ZMod (n*h)) → ℝ)
    (t s : ZMod (n*h)) (k : Fin n)
    (hm : ∀ d x, conditionalMean β (A k) (hood β (a d) t s) x ≤ rate β ^ (n*h*(n*h)))
    (x : Y) :
    conditionalMean β (A k) (exceptional β a t s) x ≤ 3 * rate β ^ (n*h*(n*h)) := by
  have he (d : Fin 3) :
      conditionalMean β (A k) (costAxis β a t s d) x ≤ rate β ^ (n*h*(n*h)) := by
    rw [costAxis, relabel_mean (view d) (view_time d)]
    exact hm d _
  refine (mean_union β (A k) _ (costAxis β a t s 0) (costAxis β a t s 1)
    (costAxis β a t s 2) (fun u => (cover_bounds β a t s u).2) x).trans ?_
  linarith only [he 0,he 1,he 2]

theorem three_axes (hn : 8 ≤ n) (hh : 2 ≤ h) {i j : Fin n} (hne : i ≠ j)
    (β : ℝ) (a : Fin 3 → (ZMod (n*h) × ZMod (n*h)) → ℝ) :
    let B := exceptional β a (mid h (rescue i j)) (mid h (rescue j i))
    (∀ x, conditionalMean β (A (rescue i j)) B x ≤ 3 * rate β ^ (n*h*(n*h))) ∧
    (∀ x, conditionalMean β (A (rescue j i)) B x ≤ 3 * rate β ^ (n*h*(n*h))) := by
  intro B
  exact ⟨cost_refresh β a _ _ _ (fun d => (two_updates hn hh hne β (a d)).1),
    cost_refresh β a _ _ _ (fun d => (two_updates hn hh hne β (a d)).2)⟩

theorem rotated_twist (hn : 8 ≤ n) (hh : 2 ≤ h)
    (i j : Fin n) (hi : i.val = 0) (hj : j.val = 1) (β : ℝ) (d : Fin 3) :
    let t := mid h (rescue i j)
    let s := mid h (rescue j i)
    ∀ᶠ u in nhds (axisConfig (view d) (boundary (L:=n*h) (3*h))),
      exceptional β (fun _ _ => -2) t s u = 1 ∧ keep β (fun _ _ => -2) t s u = 0 := by
  intro t s
  let a : Fin 3 → (ZMod (n*h) × ZMod (n*h)) → ℝ := fun _ _ => -2
  have ht : Tendsto (axisConfig (N:=2) (view d))
      (nhds (axisConfig (view d) (boundary (L:=n*h) (3*h)))) (nhds (boundary (3*h))) := by
    have he := (continuous_axis (view d)).continuousAt
      (x := axisConfig (view d) (boundary (L:=n*h) (3*h)))
    rw [ContinuousAt, view_twice] at he
    exact he
  filter_upwards [ht.eventually (actual_twist hn hh i j hi hj β)] with u hu
  have he : keep β a t s u = 0 :=
    Classical.byContradiction fun h => gate_active β a t s u h d hu.2
  exact ⟨by simpa only [he, zero_pow (by decide : 2 ≠ 0), zero_add] using
    cover_sq β a t s u, he⟩

end

end R35.Twist
