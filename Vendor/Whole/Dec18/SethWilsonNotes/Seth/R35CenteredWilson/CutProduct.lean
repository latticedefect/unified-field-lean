import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35CenteredWilson.CutBoundary
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35CenteredWilson.CutOdd

set_option autoImplicit false
set_option maxHeartbeats 240000

open MeasureTheory StatementsV3 YMIRBasin.ConcreteLink

noncomputable section
namespace R35.Cut

variable {L : ℕ} {n : ℕ}

def diff (F : LatticeConfig 2 L → ℝ) (p : Pair L) : ℝ := F p.1 - F p.2

theorem diff_cont {F : LatticeConfig 2 L → ℝ} (hf : Continuous F) : Continuous (diff F) :=
  (hf.comp continuous_fst).sub (hf.comp continuous_snd)

theorem diff_odd {A : Finset (Link L)} {F : LatticeConfig 2 L → ℝ}
    (hF : Supports A F) (p : Pair L) : diff F (exchange A p) = -diff F p := by
  rw [diff, diff, neg_sub]
  exact congrArg₂ (· - ·) (hF _ _ fun _ h => if_pos h) (hF _ _ fun _ h => if_pos h)

variable [NeZero L]

theorem diff_even {A : Finset (Link L)} {J : LatticeConfig 2 L → ℝ}
    (hJ : Supports Aᶜ J) (p : Pair L) : diff J (exchange A p) = diff J p := by
  rw [diff, diff]
  exact congrArg₂ (· - ·) (hJ _ _ fun _ h => if_neg (Finset.mem_compl.mp h))
    (hJ _ _ fun _ h => if_neg (Finset.mem_compl.mp h))

/-- Half the normalized two-replica expectation. The factor 1/2 accounts
for differencing both marks. -/
def average (β : ℝ) (h : Pair L → ℝ) : ℝ :=
  (∫ p, Real.exp (exponent β p) * h p ∂pairHaar L) / (2 * wilsonPartitionFunction 2 L β ^ 2)

def product (β : ℝ) (A : Fin n → Finset (Link L)) (p : Pair L) : ℝ :=
  ∏ i, contrast β (A i) p

def retained (β : ℝ) (A : Fin n → Finset (Link L)) (F : LatticeConfig 2 L → ℝ) : ℝ :=
  average β (fun p => (product β A p * diff F p)^2)

theorem continuous_product (β : ℝ) (A : Fin n → Finset (Link L)) :
    Continuous (product β A) :=
  continuous_finsetProd _ fun i _ => continuous_contrast β (A i)

theorem exchange_factor (β : ℝ) (A : Finset (Link L)) {f : Pair L → ℝ} (hf : Continuous f)
    (ho : ∀ p, f (exchange A p) = -f p) :
    average β f = average β (fun p => f p * contrast β A p) := by
  unfold average
  refine congrArg (· / (2 * wilsonPartitionFunction 2 L β ^ 2)) ?_
  have h := odd_suppression (pairHaar L) (exchange A) (exchange_cont A)
    (exchange_inv A) (exchange_integral A) (exponent β) f (continuous_exponent β) hf ho
  simp only [contrast, field, mul_assoc] at h ⊢
  exact h

theorem insert_factors (β : ℝ) (A : Fin n → Finset (Link L))
    (hd : ∀ i j, i ≠ j → Disjoint (boundary (A i)) (boundary (A j)))
    {f : Pair L → ℝ} (hf : Continuous f) (ho : ∀ i p, f (exchange (A i) p) = -f p)
    (s : Finset (Fin n)) :
    average β f = average β (fun p => f p * ∏ i ∈ s, contrast β (A i) p) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    let g := fun p => f p * ∏ j ∈ s, contrast β (A j) p
    have hg : Continuous g := hf.mul
      (continuous_finsetProd s fun _ _ => continuous_contrast _ _)
    have hodd (p : Pair L) : g (exchange (A i) p) = -g p := by
      unfold g
      rw [ho, neg_mul]
      have he := Finset.prod_congr (s₁ := s) (s₂ := s) rfl
        (fun j hj => contrast_invariant β (hd j i (by rintro rfl; contradiction)) p)
      rw [he]
    rw [ih, exchange_factor β (A i) hg hodd]
    refine congrArg (average β) (funext fun p => ?_)
    simp only [g, Finset.prod_insert hi]
    ring

theorem weighted_difference (β : ℝ) (A : Fin n → Finset (Link L))
    (hd : ∀ i j, i ≠ j → Disjoint (boundary (A i)) (boundary (A j)))
    {F J : LatticeConfig 2 L → ℝ} (hf : Continuous F) (hj : Continuous J)
    (hF : ∀ i, Supports (A i) F) (hJ : ∀ i, Supports (A i)ᶜ J) :
    average β (fun p => diff F p * diff J p) =
      average β (fun p => product β A p * diff F p * diff J p) := by
  have hc : Continuous (fun p => diff F p * diff J p) := (diff_cont hf).mul (diff_cont hj)
  rw [insert_factors β A hd hc (by
    intro i p
    simp only [diff_odd (hF i), diff_even (hJ i), neg_mul]) Finset.univ]
  refine congrArg (average β) (funext fun p => ?_)
  rw [product]
  ring

end R35.Cut
