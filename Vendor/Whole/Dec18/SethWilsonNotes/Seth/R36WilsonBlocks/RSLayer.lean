import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R36WilsonBlocks.RSIntegral
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R36WilsonBlocks.RSWind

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


/-- Each line may have its own signed scale. -/
def bump (x : ℝ) : ℝ := 1 + min 1 (max 0 x)

theorem bump_one (x : ℝ) : 1 ≤ bump x :=
  le_add_of_nonneg_right (le_min zero_le_one (le_max_left _ _))

theorem bump_pair (x : ℝ) : bump x + bump (-x) ≤ 3 := by
  rcases le_total 0 x with h | h
  · unfold bump
    rw [max_eq_left (neg_nonpos.mpr h), min_eq_right zero_le_one]
    linarith [min_le_left (1:ℝ) (max 0 x)]
  · unfold bump
    rw [max_eq_left h, min_eq_right zero_le_one]
    linarith [min_le_left (1:ℝ) (max 0 (-x))]

def response (a : (ZMod L × ZMod L) → ℝ) (t s : ZMod L) (p : ZMod L × ZMod L) :
    C(Ω, ℝ) :=
  ⟨fun u => bump (a p * (wire t p u * wire s p u)), by
    unfold bump
    exact continuous_const.add (continuous_const.min (continuous_const.max
      (continuous_const.mul ((wire t p).continuous.mul (wire s p).continuous))))⟩

def score (a : (ZMod L × ZMod L) → ℝ) (t s : ZMod L) : C(Ω, ℝ) :=
  ∏ p, response a t s p

def hood (β : ℝ) (a : (ZMod L × ZMod L) → ℝ) (t s : ZMod L) : C(Ω, ℝ) :=
  ⟨fun u => min 1 (score a t s u / level β ^ (L*L)),
    continuous_const.min ((score a t s).continuous.div_const _)⟩

def outsideHood (β : ℝ) (a : (ZMod L × ZMod L) → ℝ) (t s : ZMod L) : C(Ω, ℝ) :=
  ⟨fun u => Real.sqrt (1 - hood β a t s u), (continuous_const.sub (hood β a t s).continuous).sqrt⟩

variable (β : ℝ) (a : (ZMod L × ZMod L) → ℝ) (t s : ZMod L)

theorem hood_bounds (u : Ω) : 0 ≤ hood β a t s u ∧ hood β a t s u ≤ 1 := by
  refine ⟨le_min zero_le_one (div_nonneg ?_ (pow_nonneg (level_bounds β).1.le _)), min_le_left _ _⟩
  rw [score, ContinuousMap.prod_apply]
  exact Finset.prod_nonneg fun _ _ => zero_le_one.trans (bump_one _)

theorem hood_sq (u : Ω) : (outsideHood β a t s u)^2 + hood β a t s u = 1 := by
  change (Real.sqrt (1 - hood β a t s u))^2 + _ = _
  rw [Real.sq_sqrt (sub_nonneg.mpr (hood_bounds β a t s u).2), sub_add_cancel]

theorem hood_full (u : Ω) (h : level β ^ (L*L) ≤ score a t s u) :
    hood β a t s u = 1 ∧ outsideHood β a t s u = 0 := by
  have he : hood β a t s u = 1 :=
    min_eq_left ((one_le_div (pow_pos (level_bounds β).1 _)).mpr h)
  exact ⟨he, by simp [outsideHood, he]⟩

theorem hood_flip : hood β a t s = hood β a s t := by
  have he : response a t s = response a s t := by
    funext p
    ext u
    simp only [response, ContinuousMap.coe_mk, mul_comm (wire t p u)]
  ext u
  simp [hood, score, he]

theorem hood_support (S : Finset (Link L))
    (ht : ∀ v : LatticeSite L, v 0 = t → (v,(1:Fin 4)) ∈ S)
    (hs : ∀ v : LatticeSite L, v 0 = s → (v,(1:Fin 4)) ∈ S) :
    Supports S (outsideHood β a t s) := by
  intro u v h
  have he : score a t s u = score a t s v := by
    rw [score, ContinuousMap.prod_apply, ContinuousMap.prod_apply]
    refine Finset.prod_congr rfl fun p _ => ?_
    simp only [response, ContinuousMap.coe_mk, wire_support t p S ht u v h,
      wire_support s p S hs u v h]
  simp [outsideHood, hood, he]

theorem untouched (hne : t ≠ s) (p q : ZMod L × ZMod L) (u : Ω) :
    wire s q (toggle (anchor t p, 1) u) = wire s q u := by
  let S := Finset.univ.filter (fun k : Link L => k.1 0 = s)
  apply wire_support s q S (fun v h => Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
  rintro ⟨v,d⟩ hk
  have h : (v,d) ≠ (anchor t p,(1:Fin 4)) := by
    intro he
    have hx := (Finset.mem_filter.mp hk).2
    rw [he] at hx
    exact hne hx
  exact if_neg h

theorem hood_mean (hne : t ≠ s) (S : Finset (Link L))
    (ht : ∀ p, (anchor t p, (1:Fin 4)) ∈ S) (x : Ω) :
    conditionalMean β S (hood β a t s) x ≤ rate β ^ (L*L) := by
  have hp (p) (u : Ω) :
      response a t s p u + response a t s p (toggle (anchor t p, 1) u) ≤ 3 := by
    simp only [response, ContinuousMap.coe_mk, wire_toggle, if_true,
      untouched t s hne, neg_mul, mul_neg]
    exact bump_pair _
  have hs (p q) (h : q ≠ p) (u : Ω) :
      response a t s q (toggle (anchor t p, 1) u) = response a t s q u := by
    simp only [response, ContinuousMap.coe_mk, wire_toggle, if_neg h, untouched t s hne]
  have hc : (Finset.univ : Finset (ZMod L × ZMod L)).card = L*L := by
    rw [Finset.card_univ, Fintype.card_prod, ZMod.card]
  rw [← hc]
  refine bounded_sector S β x (fun p => (anchor t p, 1)) ht (response a t s)
    (fun _ _ => bump_one _) hp hs Finset.univ _ ?_
  intro u
  rw [hc, ← ContinuousMap.prod_apply, ← score, ← le_div_iff₀ (pow_pos (level_bounds β).1 _)]
  exact min_le_right _ _

end R35.Twist
