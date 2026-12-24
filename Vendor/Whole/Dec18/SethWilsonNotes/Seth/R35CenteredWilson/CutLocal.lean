import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35CenteredWilson.CutVolume
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35CenteredWilson.CutSlab
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35CenteredWilson.CutEstimate

set_option autoImplicit false
set_option maxHeartbeats 260000

open StatementsV3 R35.Spokes YMIRBasin.ConcreteLink

noncomputable section
namespace R35.Cut

variable {L n m : ℕ} [NeZero L]
local notation "E" => wilsonExpectation 2 L

/-- A bound for every volume, with a separate charge for each distance. -/
def localCap (β : ℝ) (m n : ℕ) : ℝ :=
  ∏ i : Fin n, Real.tanh (2 * |β| * (collarCost m i.val : ℝ))

theorem localCap_nonneg (β : ℝ) (m n : ℕ) : 0 ≤ localCap β m n :=
  Finset.prod_nonneg fun _ _ => tanh_nonneg (by positivity)

/-- Retain the first factor and bound the remaining factors above by one. -/
theorem localCap_first (β : ℝ) (m : ℕ) (hn : 0 < n) :
    localCap β m n ≤ Real.tanh (12 * |β| * m) := by
  let f := fun i : Fin n => Real.tanh (2 * |β| * (collarCost m i.val : ℝ))
  let j : Fin n := ⟨0,hn⟩
  have hf (i : Fin n) : 0 ≤ f i := tanh_nonneg (by positivity)
  have ht : (∏ i ∈ Finset.univ.erase j, f i) ≤ 1 := by
    simpa only [Finset.prod_const_one] using
      (Finset.prod_le_prod (s := Finset.univ.erase j) (f := f) (g := fun _ => (1:ℝ))
        (fun i _ => hf i) (fun _ _ => (Real.tanh_lt_one _).le))
  change (∏ i, f i) ≤ _
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ j)]
  apply (mul_le_of_le_one_left (hf j) ht).trans_eq
  unfold f j
  apply congrArg Real.tanh
  simp [collarCost]
  ring

theorem localCap_lt (β : ℝ) (m : ℕ) (hn : 0 < n) :
    localCap β m n < 1 := (localCap_first β m hn).trans_lt (Real.tanh_lt_one _)

variable {F J : LatticeConfig 2 L → ℝ}

omit [NeZero L] in
theorem enlarge {A B : Finset (Link L)} (h : A ⊆ B) (hf : Supports A F) : Supports B F :=
  fun U V hw => hf U V fun k hk => hw k (h hk)

/-- One exact support cut, with no hypothesis on the exterior observable
except continuity, support and centering under the same Wilson law. -/
theorem one_cut (β : ℝ) (A : Finset (Link L)) (hf : Continuous F) (hj : Continuous J)
    (hF : Supports A F) (hJ : Supports Aᶜ J) (hzF : E β F = 0) (hzJ : E β J = 0) :
    |E β (fun U => F U * J U)| ≤ Real.tanh (2 * |β| * ((6 * min A.card Aᶜ.card : ℕ) : ℝ)) *
      Real.sqrt (E β (fun U => F U ^ 2)) * Real.sqrt (E β (fun U => J U ^ 2)) := by
  simpa only [pow_one] using centered β (fun _ : Fin 1 => A)
    (fun i j h => False.elim (h (Subsingleton.elim i j))) (fun _ => boundary_min A)
    hf hj (fun _ => hF) (fun _ => hJ) hzF hzJ

theorem collar_away (A : Finset (Link L)) (hJ : Supports (collar A (n-1))ᶜ J) (i : Fin n) :
    Supports (collar A i.val)ᶜ J := by
  refine enlarge ?_ hJ
  intro k hk
  apply Finset.mem_compl.mpr
  exact fun hm => Finset.mem_compl.mp hk (collar_mono A (by omega : i.val ≤ n-1) hm)

theorem collar_signed (β : ℝ) (n : ℕ) (A : Finset (Link L))
    (hf : Continuous F) (hj : Continuous J)
    (hF : Supports A F) (hJ : Supports (collar A (n-1))ᶜ J) :
    E β (fun U => F U * J U) - E β F * E β J =
      average β (fun p => product β (fun i : Fin n => collar A i.val) p * diff F p * diff J p) :=
  signed_product β (fun i : Fin n => collar A i.val)
    (fun _ _ h => collar_disjoint A (fun e => h (Fin.ext e)))
    hf hj (fun i => enlarge (source_sub A i.val) hF) (collar_away A hJ)

theorem local_centered (β : ℝ) (n : ℕ) (A : Finset (Link L)) (hm : A.card ≤ m)
    (hf : Continuous F) (hj : Continuous J)
    (hF : Supports A F) (hJ : Supports (collar A (n-1))ᶜ J)
    (hzF : E β F = 0) (hzJ : E β J = 0) :
    |E β (fun U => F U * J U)| ≤ localCap β m n *
      Real.sqrt (E β (fun U => F U ^ 2)) * Real.sqrt (E β (fun U => J U ^ 2)) :=
  centered_product (M := fun i : Fin n => collarCost m i.val) β
    (fun i : Fin n => collar A i.val)
    (fun _ _ h => collar_disjoint A (fun e => h (Fin.ext e)))
    (fun i => collar_boundary A hm i.val) hf hj (fun i => enlarge (source_sub A i.val) hF)
    (collar_away A hJ) hzF hzJ

/-- Arbitrary source links on row s against the entire spatial row t. -/
theorem patch_row (β : ℝ) (s t : ZMod L) (A : Finset (Link L)) (hm : A.card ≤ m)
    (ha : ∀ k ∈ A, k.1 0 = s) (hf : Continuous F) (hF : Supports A F)
    (K : C(Slice 0 t, ℝ)) (hzF : E β F = 0) (hzK : E β (probe K) = 0) :
    |E β (fun U => F U * probe K U)| ≤ localCap β m (lag s t) *
      Real.sqrt (E β (fun U => F U ^ 2)) * Real.sqrt (E β (fun U => probe K U ^ 2)) := by
  refine centered_product (M := fun i : Fin (lag s t) => collarCost m i.val) β
    (fun i : Fin (lag s t) => collar A i.val)
    (fun _ _ h => collar_disjoint A (fun e => h (Fin.ext e)))
    (fun i => collar_boundary A hm i.val) hf (probe K).continuous
    (fun i => enlarge (source_sub A i.val) hF) ?_ hzF hzK
  intro i
  refine enlarge ?_ (slab_target s t i K)
  intro k hk
  exact Finset.mem_compl.mpr fun he => Finset.mem_compl.mp hk
    ((mem_slab s t i k).mpr (collar_time ha he))

end R35.Cut
