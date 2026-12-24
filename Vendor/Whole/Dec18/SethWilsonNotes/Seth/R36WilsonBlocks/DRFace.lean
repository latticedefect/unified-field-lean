import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R36WilsonBlocks.DRMix
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R36WilsonBlocks.PMMean

-- PORT: the next two options are the build options of the source project (its lakefile).
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000

set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory Filter StatementsV3 R35.Spokes R35.Cut R35.Block YMIRBasin.ConcreteLink
open YMCentre.Compactified (halfReTr)
noncomputable section
namespace R35.Twist

variable {L : ℕ} [NeZero L]
local notation "Ω" => LatticeConfig 2 L

private theorem touched {s : Finset (Link L)} {q : FaceId L} (hq : q ∈ nearFaces s) :
    ∃ e ∈ s, e ∈ plaqLinks q.1 q.2.1 q.2.2 := by
  by_contra hn
  apply (Finset.mem_filter.mp hq).2
  intro e he
  exact Finset.mem_compl.mpr fun hs => hn ⟨e, hs, he⟩

private theorem touched_count (s : Finset (Link L)) :
    ((nearFaces s).card : ℝ) ≤ 16 * (s.card : ℝ) := by
  have hi : nearFaces s ⊆ s.biUnion (fun e => nearFaces {e}) := by
    intro q hq
    obtain ⟨e,he,hm⟩ := touched hq
    refine Finset.mem_biUnion.mpr ⟨e,he,Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hq).1,?_⟩⟩
    exact fun h => Finset.mem_compl.mp (h hm) (Finset.mem_singleton_self _)
  have hb := (Finset.card_le_card hi).trans
    (Finset.card_biUnion_le_card_mul s (fun e => nearFaces {e}) 16 (fun e _ => single_count e))
  rw [mul_comm]
  exact_mod_cast hb

/-- On a touched face exactly one of the four occurrences can vary. -/
private theorem mix_face {p a : ℝ} {s : Finset (Link L)} (hL : 2 ≤ L)
    (hd : ∀ e ∈ s, ∀ f ∈ s, e ≠ f → ¬ coface e f)
    {U V W : Ω}
    (hm : ∀ e ∈ s, Mix p a (U e.1 e.2) (V e.1 e.2) (W e.1 e.2))
    (hf : ∀ e : Link L, e ∉ s → U e.1 e.2 = W e.1 e.2 ∧ V e.1 e.2 = W e.1 e.2)
    (q : FaceId L) (hq : q ∈ nearFaces s) :
    Mix p a (hol U q) (hol V q) (hol W q) := by
  obtain ⟨x,i,j⟩ := q
  have hq' : (x,i,j) ∈ faces L := (Finset.mem_filter.mp hq).1
  have hij : i < j := (faces_mem _).mp hq'
  obtain ⟨e,he,hp⟩ := touched hq
  have fixed (y : LatticeSite L) (d : Fin 4) (hy : (y,d) ∈ plaqLinks x i j)
      (hne : (y,d) ≠ e) : U y d = W y d ∧ V y d = W y d :=
    hf (y,d) fun h => hd (y,d) h e he hne ⟨(x,i,j), hq', hy, hp⟩
  have h₁ : (x,i) ∈ plaqLinks x i j := base_mem_plaqLinks _ _ _
  have h₂ : (latticeShift x i,j) ∈ plaqLinks x i j := by simp [plaqLinks]
  have h₃ : (latticeShift x j,i) ∈ plaqLinks x i j := by simp [plaqLinks]
  have h₄ : (x,j) ∈ plaqLinks x i j := by simp [plaqLinks]
  have n₁₂ : (x,i) ≠ (latticeShift x i,j) := fun h => hij.ne (Prod.ext_iff.mp h).2
  have n₁₃ : (x,i) ≠ (latticeShift x j,i) :=
    fun h => latticeShift_ne_self hL x j (Prod.ext_iff.mp h).1.symm
  have n₁₄ : (x,i) ≠ (x,j) := fun h => hij.ne (Prod.ext_iff.mp h).2
  have n₂₃ : (latticeShift x i,j) ≠ (latticeShift x j,i) :=
    fun h => hij.ne (Prod.ext_iff.mp h).2.symm
  have n₂₄ : (latticeShift x i,j) ≠ (x,j) :=
    fun h => latticeShift_ne_self hL x i (Prod.ext_iff.mp h).1
  have n₃₄ : (latticeShift x j,i) ≠ (x,j) := fun h => hij.ne (Prod.ext_iff.mp h).2
  change Mix p a (plaquetteHolonomy U x i j) (plaquetteHolonomy V x i j)
    (plaquetteHolonomy W x i j)
  unfold plaquetteHolonomy
  change e ∈ plaqLinks x i j at hp
  simp only [plaqLinks, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · obtain ⟨b,b'⟩ := fixed _ _ h₂ n₁₂.symm
    obtain ⟨c,c'⟩ := fixed _ _ h₃ n₁₃.symm
    obtain ⟨d,d'⟩ := fixed _ _ h₄ n₁₄.symm
    rw [b,b',c,c',d,d']
    exact (((hm _ he).right _).right _).right _
  · obtain ⟨b,b'⟩ := fixed _ _ h₁ n₁₂
    obtain ⟨c,c'⟩ := fixed _ _ h₃ n₂₃.symm
    obtain ⟨d,d'⟩ := fixed _ _ h₄ n₂₄.symm
    rw [b,b',c,c',d,d']
    exact (((hm _ he).left _).right _).right _
  · obtain ⟨b,b'⟩ := fixed _ _ h₁ n₁₃
    obtain ⟨c,c'⟩ := fixed _ _ h₂ n₂₃
    obtain ⟨d,d'⟩ := fixed _ _ h₄ n₃₄.symm
    rw [b,b',c,c',d,d']
    exact ((hm _ he).inv.left _).right _
  · obtain ⟨b,b'⟩ := fixed _ _ h₁ n₁₄
    obtain ⟨c,c'⟩ := fixed _ _ h₂ n₂₄
    obtain ⟨d,d'⟩ := fixed _ _ h₃ n₃₄
    rw [b,b',c,c',d,d']
    exact (hm _ he).inv.left _

private theorem exp_pair (p x y : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1) :
    Real.exp (p*x + (1-p)*y) ≤ p * Real.exp x + (1-p) * Real.exp y := by
  let z := p*x + (1-p)*y
  have ht (r : ℝ) : (r-z+1) * Real.exp z ≤ Real.exp r := by
    have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (r-z)) (Real.exp_pos z).le
    rwa [← Real.exp_add, sub_add_cancel] at h
  have h₁ := mul_le_mul_of_nonneg_left (ht x) hp
  have h₂ := mul_le_mul_of_nonneg_left (ht y) (sub_nonneg.mpr hp')
  unfold z at h₁ h₂
  linarith only [h₁,h₂]

theorem spread_mass (β p a : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1) (ha : a ≤ 1)
    (s : Finset (Link L)) (hL : 2 ≤ L)
    (hd : ∀ e ∈ s, ∀ f ∈ s, e ≠ f → ¬ coface e f) (U V W : Ω)
    (hm : ∀ e ∈ s, Mix p a (U e.1 e.2) (V e.1 e.2) (W e.1 e.2))
    (hf : ∀ e : Link L, e ∉ s → U e.1 e.2 = W e.1 e.2 ∧ V e.1 e.2 = W e.1 e.2) :
    Real.exp (-(16*(s.card:ℝ)*|β| * (1-a))) * mass β W ≤ p * mass β U + (1-p) * mass β V := by
  let A := fun X : Ω => ∑ q ∈ nearFaces s, contribution X q
  have hq (q : FaceId L) (hq : q ∈ nearFaces s) :
      |p * contribution U q + (1-p) * contribution V q - contribution W q| ≤ 1-a := by
    have he := (mix_face hL hd hm hf q hq).trace
    have ht : p * contribution U q + (1-p) * contribution V q - contribution W q =
        (1-a) * halfReTr (hol W q) := by
      unfold contribution
      linarith only [he]
    rw [ht, abs_mul, abs_of_nonneg (sub_nonneg.mpr ha)]
    exact mul_le_of_le_one_right (sub_nonneg.mpr ha) (YMCentre.Toy2D.abs_halfReTr_le _)
  have hs : |p * A U + (1-p) * A V - A W| ≤ 16 * (s.card : ℝ) * (1-a) := by
    unfold A
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hq).trans ?_)
    rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (touched_count s) (sub_nonneg.mpr ha)
  have hb : β * (p * A U + (1-p) * A V - A W) ≤ 16 * (s.card : ℝ) * |β| * (1-a) := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left hs (abs_nonneg β)).trans_eq (by ring)
  let w := piece β (nearFaces s)
  let R := piece β (faces L \ nearFaces s)
  have hw : Real.exp (-(16*(s.card:ℝ)*|β| * (1-a))) * w W ≤ p * w U + (1-p) * w V := by
    change Real.exp _ * Real.exp (-β * A W) ≤ p * Real.exp (-β * A U) + (1-p) * Real.exp (-β * A V)
    rw [← Real.exp_add]
    refine (Real.exp_le_exp.mpr ?_).trans (exp_pair p _ _ hp hp')
    linarith only [hb]
  have hu : R U = R W := far_support β s U W fun e h => (hf e (Finset.mem_compl.mp h)).1
  have hv : R V = R W := far_support β s V W fun e h => (hf e (Finset.mem_compl.mp h)).2
  have hr : 0 < R W := Real.exp_pos _
  rw [mass_split β s]
  change Real.exp (-(16*(s.card:ℝ)*|β| * (1-a))) * (R W * w W) ≤
    p * (R U * w U) + (1-p) * (R V * w V)
  rw [hu,hv]
  linarith only [mul_le_mul_of_nonneg_left hw hr.le]

end R35.Twist
