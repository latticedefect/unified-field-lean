import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35VisibleWilson.VisibleCut
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35CenteredWilson.CenterPair

set_option autoImplicit false
set_option maxHeartbeats 240000

open StatementsV3 YMIRBasin.ConcreteLink

noncomputable section
namespace R35.Cut

variable {L : ℕ}
local notation "Ω" => LatticeConfig 2 L

/-- The change of one observable after replacing the links of A from a
second whole configuration. It need not be supported on A. -/
def jump (A : Finset (Link L)) (F : Ω → ℝ) (p : Pair L) : ℝ :=
  F p.1 - F (exchange A p).1

def returnJump (A : Finset (Link L)) (F : Ω → ℝ) (p : Pair L) : ℝ :=
  F (exchange A p).2 - F p.2

variable [NeZero L] (β : ℝ) (A : Finset (Link L))

def jumpDiag (F : Ω → ℝ) (p : Pair L) : ℝ :=
  (1 - contrast β A p ^ 2) * jump A F p ^ 2

def jumpCross (F : Ω → ℝ) (p : Pair L) : ℝ :=
  (1 - contrast β A p) * (jump A F p * returnJump A F p)

omit [NeZero L] in
theorem jump_cont {F : Ω → ℝ} (hf : Continuous F) :
    Continuous (jump A F) :=
  (hf.comp continuous_fst).sub (hf.comp (exchange_cont A).fst)

omit [NeZero L] in
theorem returnJump_cont {F : Ω → ℝ} (hf : Continuous F) :
    Continuous (returnJump A F) :=
  (hf.comp (exchange_cont A).snd).sub (hf.comp continuous_snd)

theorem jumpDiag_cont {F : Ω → ℝ} (hf : Continuous F) :
    Continuous (jumpDiag β A F) :=
  (continuous_const.sub ((continuous_contrast β A).pow 2)).mul ((jump_cont A hf).pow 2)

theorem jumpCross_cont {F : Ω → ℝ} (hf : Continuous F) :
    Continuous (jumpCross β A F) :=
  (continuous_const.sub (continuous_contrast β A)).mul
    ((jump_cont A hf).mul (returnJump_cont A hf))

theorem jumpDiag_swap (F : Ω → ℝ) (p : Pair L) :
    jumpDiag β A F p.swap = (1 - contrast β A p ^ 2) * returnJump A F p ^ 2 := by
  have hr : contrast β A p.swap = contrast β A p := by
    rw [contrast, field, exponent_swap, show exchange A p.swap = (exchange A p).swap from rfl,
      exponent_swap]
    rfl
  have hj : jump A F p.swap = -returnJump A F p := (neg_sub _ _).symm
  rw [jumpDiag, hr, hj, neg_sq]

/-- Only the mixed term is rewritten. Its signed product of changes is
exchange-invariant, so multiplying it by one contrast gives an odd mark. -/
theorem jumpCross_symm {F : Ω → ℝ} (hf : Continuous F) :
    average β (fun p => (1 - contrast β A p ^ 2) * (jump A F p * returnJump A F p)) =
      average β (jumpCross β A F) := by
  let c := fun p => jump A F p * returnJump A F p
  let k := fun p => contrast β A p * c p
  have hc : Continuous c := (jump_cont A hf).mul (returnJump_cont A hf)
  have hk : Continuous k := (continuous_contrast β A).mul hc
  have ho (p) : k (exchange A p) = -k p := by
    simp only [k, c, jump, returnJump, exchange_inv A p, contrast_odd]
    ring
  have hh : Continuous (fun p => k p * contrast β A p) := hk.mul (continuous_contrast β A)
  have h₁ (p) : (1 - contrast β A p ^ 2) * (jump A F p * returnJump A F p) =
      c p - k p * contrast β A p := by unfold k c; ring
  have h₂ (p) : jumpCross β A F p = c p - k p := by unfold jumpCross k c; ring
  rw [funext h₁, funext h₂, average_sub β hc hh, average_sub β hc hk,
    ← exchange_factor β A hk ho]

/-- Exact paid amount in the original two-copy law. Each average already
carries half the expectation. This includes changes outside the source support. -/
theorem patchLoss_split {F : Ω → ℝ} (hf : Continuous F) :
    patchLoss β A (diff F) =
      (average β (jumpDiag β A F) + average β (jumpCross β A F)) / 2 := by
  let c := fun p => (1 - contrast β A p ^ 2) * (jump A F p * returnJump A F p)
  have hc : Continuous c := (continuous_const.sub ((continuous_contrast β A).pow 2)).mul
    ((jump_cont A hf).mul (returnJump_cont A hf))
  have hd := jumpDiag_cont β A hf
  have hs : Continuous (fun p : Pair L => jumpDiag β A F p.swap) := hd.comp continuous_swap
  have he (p) :
      (1 - contrast β A p ^ 2) * (diff F p - diff F (exchange A p)) ^ 2 =
        (jumpDiag β A F p + jumpDiag β A F p.swap) + (c p + c p) := by
    rw [jumpDiag_swap]
    unfold c jumpDiag jump returnJump diff
    ring
  have ha : Continuous (fun p => jumpDiag β A F p + jumpDiag β A F p.swap) := hd.add hs
  have hb : Continuous (fun p => c p + c p) := hc.add hc
  have hx : average β c = average β (jumpCross β A F) := jumpCross_symm β A hf
  rw [patchLoss, funext he, average_add β ha hb, average_add β hd hs, average_add β hc hc,
    Spokes.average_swap β (jumpDiag β A F), hx]
  ring

end R35.Cut
