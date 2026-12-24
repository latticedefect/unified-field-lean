import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35CenteredWilson.CutExchange

set_option autoImplicit false
set_option maxHeartbeats 260000

open MeasureTheory StatementsV3 R35.Spokes YMIRBasin.ConcreteLink

noncomputable section
namespace R35.Cut

variable {L : ℕ}

def localPair (p : Pair L) (q : FaceId L) : ℝ :=
  contribution p.1 q + contribution p.2 q

theorem contribution_congr {U W : LatticeConfig 2 L} {q : FaceId L}
    (h : ∀ k ∈ plaqLinks q.1 q.2.1 q.2.2, U k.1 k.2 = W k.1 k.2) :
    contribution U q = contribution W q := by
  rcases q with ⟨x,i,j⟩
  have h₁ : U x i = W x i := h (x,i) (by simp [plaqLinks])
  have h₂ : U x j = W x j := h (x,j) (by simp [plaqLinks])
  have h₃ : U (latticeShift x i) j = W (latticeShift x i) j :=
    h (latticeShift x i,j) (by simp [plaqLinks])
  have h₄ : U (latticeShift x j) i = W (latticeShift x j) i :=
    h (latticeShift x j,i) (by simp [plaqLinks])
  simp only [contribution, hol, plaquetteHolonomy, h₁, h₂, h₃, h₄]

private theorem localPair_cap (p : Pair L) (q : FaceId L) :
    0 ≤ localPair p q ∧ localPair p q ≤ 4 := by
  have h₁ := abs_le.mp (YMCentre.Toy2D.abs_halfReTr_le (hol p.1 q))
  have h₂ := abs_le.mp (YMCentre.Toy2D.abs_halfReTr_le (hol p.2 q))
  unfold localPair contribution
  constructor <;> linarith

variable [NeZero L]

theorem exchange_away (A : Finset (Link L)) (p : Pair L) {q : FaceId L}
    (hq : q ∈ faces L) (hb : q ∉ boundary A) : localPair (exchange A p) q = localPair p q := by
  by_cases h : plaqLinks q.1 q.2.1 q.2.2 ⊆ A
  · rw [localPair, localPair, add_comm (contribution p.1 q)]
    exact congrArg₂ (· + ·) (contribution_congr fun k hk => if_pos (h hk))
      (contribution_congr fun k hk => if_pos (h hk))
  have ho : plaqLinks q.1 q.2.1 q.2.2 ⊆ Aᶜ := by
    by_contra hn
    exact hb (Finset.mem_filter.mpr ⟨hq, h, hn⟩)
  rw [localPair, localPair]
  exact congrArg₂ (· + ·) (contribution_congr fun k hk => if_neg (Finset.mem_compl.mp (ho hk)))
    (contribution_congr fun k hk => if_neg (Finset.mem_compl.mp (ho hk)))

def exponent (β : ℝ) (p : Pair L) : ℝ :=
  -wilsonAction 2 L β p.1 + -wilsonAction 2 L β p.2

def field (β : ℝ) (A : Finset (Link L)) (p : Pair L) : ℝ :=
  (exponent β p - exponent β (exchange A p)) / 2

def contrast (β : ℝ) (A : Finset (Link L)) (p : Pair L) : ℝ :=
  Real.tanh (field β A p)

theorem continuous_exponent (β : ℝ) : Continuous (exponent (L := L) β) :=
  ((wilsonAction_continuous 2 L β).comp continuous_fst).neg.add
    ((wilsonAction_continuous 2 L β).comp continuous_snd).neg

theorem continuous_contrast (β : ℝ) (A : Finset (Link L)) : Continuous (contrast β A) := by
  have hc := continuous_exponent (L := L) β
  have ht : Continuous (field β A) := (hc.sub (hc.comp (exchange_cont A))).div_const _
  unfold contrast
  simp_rw [Real.tanh_eq]
  exact ((Real.continuous_exp.comp ht).sub (Real.continuous_exp.comp ht.neg)).div
    ((Real.continuous_exp.comp ht).add (Real.continuous_exp.comp ht.neg))
    (fun _ => (add_pos (Real.exp_pos _) (Real.exp_pos _)).ne')

private theorem exponent_sum (β : ℝ) (p : Pair L) :
    exponent β p = -β * ∑ q ∈ faces L, localPair p q := by
  rw [exponent, action_faces, action_faces]
  simp only [localPair, Finset.sum_add_distrib]
  ring

/-- Only the faces cut by A survive in the pair action difference. -/
theorem field_boundary (β : ℝ) (A : Finset (Link L)) (p : Pair L) :
    field β A p = β / 2 *
      ∑ q ∈ boundary A, (localPair (exchange A p) q - localPair p q) := by
  rw [field, exponent_sum, exponent_sum,
    Finset.sum_subset (show boundary A ⊆ faces L from Finset.filter_subset _ _)
      (fun q hq hn => sub_eq_zero.mpr (exchange_away A p hq hn)), Finset.sum_sub_distrib]
  ring

/-- Crossings need not be independent. No face may straddle both cuts. -/
theorem contrast_invariant (β : ℝ) {A B : Finset (Link L)}
    (hd : Disjoint (boundary A) (boundary B)) (p : Pair L) :
    contrast β A (exchange B p) = contrast β A p := by
  rw [contrast, contrast, field_boundary, field_boundary]
  refine congrArg Real.tanh (congrArg (β / 2 * ·) ?_)
  refine Finset.sum_congr rfl fun q hq => ?_
  have hm := (Finset.mem_filter.mp hq).1
  have hn := Finset.disjoint_left.mp hd hq
  rw [exchange_comm, exchange_away B _ hm hn, exchange_away B _ hm hn]

theorem field_cap (β : ℝ) (A : Finset (Link L)) (p : Pair L) :
    |field β A p| ≤ 2 * |β| * (boundary A).card := by
  have hs (q : FaceId L) (_ : q ∈ boundary A) :
      |localPair (exchange A p) q - localPair p q| ≤ 4 := by
    have h₁ := localPair_cap (exchange A p) q
    have h₂ := localPair_cap p q
    rw [abs_le]
    constructor <;> linarith
  rw [field_boundary, abs_mul, abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  apply (mul_le_mul_of_nonneg_left
    ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hs)) (by positivity)).trans
  rw [Finset.sum_const, nsmul_eq_mul]
  exact le_of_eq (by ring)

end R35.Cut
