import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35CenteredWilson.CenterProjection
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35CenteredWilson.CutTriple

set_option autoImplicit false
set_option maxHeartbeats 220000

open StatementsV3 R35.Cut

noncomputable section
namespace R35.Spokes

variable {L : ℕ}
local notation "Ω" => LatticeConfig 2 L
local notation "T" => (Pair L × Ω)
local notation "E" => wilsonExpectation 2 L

def cycleSum (f : Pair L → ℝ) (q : T) : ℝ :=
  f q.1 + f (turn q).1 + f (turn (turn q)).1

theorem cycle_turn (f : Pair L → ℝ) (q : T) : cycleSum f (turn q) = cycleSum f q := by
  have ht : turn (turn (turn q)) = q := rfl
  rw [cycleSum, ht, cycleSum]
  ring

theorem cycle_cont {f : Pair L → ℝ} (hf : Continuous f) : Continuous (cycleSum f) := by
  have ha : Continuous (fun q : T => f q.1) := hf.comp continuous_fst
  have hb : Continuous (fun q : T => f (turn q).1) := ha.comp continuous_turn
  exact (ha.add hb).add (hb.comp continuous_turn)

variable [NeZero L] (β : ℝ) {f : Pair L → ℝ} (hf : Continuous f)
    (ho : ∀ p : Pair L, f p.swap = -f p)
include hf ho

theorem remainder_cycle (p : Pair L) :
    E β (fun z => cycleSum f (p,z)) = remainder β f p := by
  have hu : Continuous (fun z : Ω => f (p.1,z)) := hf.comp (continuous_const.prodMk continuous_id)
  have hv : Continuous (fun z : Ω => f (p.2,z)) := hf.comp (continuous_const.prodMk continuous_id)
  have hc : Continuous (fun _ : Ω => f p) := continuous_const
  have he (z : Ω) : cycleSum f (p,z) = (f p + f (p.2,z)) - f (p.1,z) := by
    change f p + f (p.2,z) + f (p.1,z).swap = _
    rw [ho, sub_eq_add_neg]
  simp_rw [he]
  erw [expect_sub β (hc.add hv) hu, expect_add β hc hv, wilsonExpectation_const]
  unfold remainder diff marginal
  ring

private theorem cycle_cross :
    triple β (fun q => f q.1 * cycleSum f q) = loss β f := by
  simp only [triple, expect_const_mul, remainder_cycle β hf ho]
  exact loss_cross β hf ho

/-- Triple and average both include the factor 1/2. Thus the lost
squared norm is one sixth of the ordinary three-copy cycle moment. -/
theorem cycle_loss : triple β (fun q => cycleSum f q ^ 2) = 3 * loss β f := by
  let a := fun q : T => f q.1 * cycleSum f q
  let b := fun q : T => a (turn q)
  let c := fun q : T => b (turn q)
  have ha : Continuous a := (hf.comp continuous_fst).mul (cycle_cont hf)
  have hb : Continuous b := ha.comp continuous_turn
  have hc : Continuous c := hb.comp continuous_turn
  have he : (fun q => cycleSum f q ^ 2) = fun q => (a q + b q) + c q := by
    funext q
    simp only [a,b,c,cycle_turn]
    rw [cycleSum]
    ring
  have h₁ : triple β b = triple β a := triple_turn β ha
  have h₂ : triple β c = triple β b := triple_turn β hb
  have h₀ : triple β a = loss β f := cycle_cross β hf ho
  rw [he, triple_add β (f := fun q => a q + b q) (ha.add hb) hc,
    triple_add β ha hb, h₂, h₁, h₀]
  ring

end R35.Spokes
