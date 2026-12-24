import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R36WilsonBlocks.VCLocal
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R36WilsonBlocks.VCEnergy
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R36WilsonBlocks.VCTime
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R36WilsonBlocks.VCSpatial

-- PORT: the next two options are the build options of the source project (its lakefile).
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000

set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory Filter StatementsV3 R35.Spokes R35.Cut R35.Block YMIRBasin.ConcreteLink
noncomputable section
namespace R35.Twist
open R35.Twist.FrontBase

variable {L : ℕ} [NeZero L]
local notation "Ω" => LatticeConfig 2 L


theorem pin_total_vc (β : ℝ) (S : Finset (Link L)) (x : Ω) (F : C(Ω,ℝ)) :
    total β S x (pin S x F) = total β S x F :=
  fiber_congr β S x (pin_same S x F)

theorem pin_mul_vc (β : ℝ) (S : Finset (Link L)) (x : Ω) (F G : C(Ω,ℝ)) :
    total β S x (pin S x F * pin S x G) = total β S x (F*G) :=
  pin_total_vc β S x (F*G)

theorem pin_zero_vc (β : ℝ) (S : Finset (Link L)) (x : Ω) (F : C(Ω,ℝ))
    (hz : conditionalMean β S F x = 0) : conditionalMean β S (pin S x F) x = 0 := by
  have h := pin_total_vc β S x F
  rw [total_eq, total_eq, hz, zero_mul] at h
  exact (mul_eq_zero.mp h).resolve_right (pinned_mass_pos β S x).ne'

/-- Predict the earlier probe from the not yet refreshed layers, at this exterior. -/
def rowPred (β : ℝ) (S F : Finset (Link L)) (x : Ω) (X : C(Ω,ℝ)) (k : ℕ) : C(Ω,ℝ) :=
  pin S x (conditionalMean β (frontBand S F k) X)

theorem row_cov (β : ℝ) (S F : Finset (Link L)) (x : Ω) (X : C(Ω,ℝ))
    {k l : ℕ} (hkl : k ≤ l) :
    let Q := rowPred β S F x X
    total β S x (Q k * Q l) = total β S x (Q l * Q l) := by
  let D := frontBand S F
  let q := conditionalMean β (D l) X
  have hs : Supports (D k)ᶜ q := by
    intro u v huv
    exact mean_outside β (D l) X u v fun e he => huv e (Finset.mem_compl.mpr
      (fun h => Finset.mem_compl.mp he (front_mono S F hkl h)))
  intro Q
  unfold Q rowPred
  rw [pin_mul_vc,pin_mul_vc]
  exact (sub_cross β S (D k) x (front_sub S F k) X q hs).symm.trans
    (sub_cross β S (D l) x (front_sub S F l) X q (mean_outside β (D l) X))

theorem row_ceiling (β : ℝ) (S F : Finset (Link L)) (x : Ω) (X : C(Ω,ℝ)) (k : ℕ) :
    let Q := rowPred β S F x X
    total β S x (Q k * Q k) ≤ total β S x (X*X) := by
  intro Q
  unfold Q rowPred
  rw [pin_mul_vc]
  exact pred_le β S _ x (front_sub S F k) X

variable {n h : ℕ} [NeZero (n*h)]
local notation "Λ" => LatticeConfig 2 (n*h)

def cutTime {n : ℕ} (h : ℕ) (j : Fin n) (k : ℕ) : ZMod (n*h) :=
  ((j.val*h+(h+k) : ℕ) : ZMod (n*h))

theorem pred_row (β : ℝ) (hn : 8 ≤ n) (hh : 2 ≤ h) (i j : Fin n)
    (ha : j.val.succ = i.val ∨ j.val.succ = n + i.val)
    (x : Λ) (X : C(Λ,ℝ)) (k : ℕ) (hk : k+2 < h) :
    let A := mask (h:=h) 0 i
    let B := mask (h:=h) 0 j
    let S := A ∪ B
    let Q := rowPred β S (B \ A) x X k
    Supports (spatialRim 0 A B) X → Quiet B X → conditionalMean β S X x = 0 →
    Supports (spatialRow (cutTime h j k)) Q ∧ Quiet B Q ∧ conditionalMean β S Q x = 0 := by
  intro A B S Q hx hq hz
  let F := B \ A
  let D := frontBand S F k
  let q := conditionalMean β D X
  have hf : F ⊆ S := fun _ he => Finset.mem_union_right _ (Finset.mem_sdiff.mp he).1
  have hb : B ⊆ S := Finset.subset_union_right
  have hs : Supports F X := by
    intro u v huv
    refine hx u v fun e he => huv e ?_
    obtain ⟨hr,hS⟩ := Finset.mem_inter.mp (Finset.mem_filter.mp he).1
    have ho : e ∉ A := Finset.mem_compl.mp (rim_out A B hr)
    exact Finset.mem_sdiff.mpr ⟨(Finset.mem_union.mp hS).resolve_left ho, ho⟩
  have hquiet : Quiet B q := quiet_mean β D B X hq
  have ht : Hits h j (cutTime h j k) := ⟨h+k, by omega, rfl⟩
  have hu : Hits h j (cutTime h j k+1) := by
    refine ⟨h+k+1,by omega,?_⟩
    rw [← Nat.add_assoc,Nat.cast_add,Nat.cast_one]
    rfl
  have hr : Supports (Sᶜ ∪ spatialRow (cutTime h j k)) q := by
    refine one_row hh j S hb _ ht hu q ?_ hquiet
    intro u v huv
    apply front_local β S F k X hs hf u v
    intro e he
    apply huv
    rcases Finset.mem_union.mp he with ho | hin
    · exact Finset.mem_union.mpr (Or.inl ho)
    exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,front_row hn hh i j ha k (by omega) e hin⟩))
  refine ⟨?_,quiet_pin S B x q hb hquiet,pin_zero_vc β S x q
    (pred_zero β S D x (front_sub S F k) X hz)⟩
  intro u v huv
  apply pin_support S _ x q hr u v
  intro e he
  obtain ⟨ha',hb'⟩ := Finset.mem_inter.mp he
  exact huv e ((Finset.mem_union.mp ha').resolve_left
    (fun ho => Finset.mem_compl.mp ho hb'))

theorem row_floor (β : ℝ) (hn : 8 ≤ n) (hh : 2 ≤ h) (i j : Fin n)
    (ha : ¬ Apart i j) (x : Λ) (X Y : C(Λ,ℝ)) (k : ℕ) (hk : k < h) :
    let A := mask (h:=h) 0 i
    let B := mask (h:=h) 0 j
    let S := A ∪ B
    let Q := rowPred β S (B \ A) x X k
    Supports (spatialRim 0 B A) Y → 0 < signedPair β S (15/34) X Y x →
    (15/34:ℝ)^2 * total β S x (X*X) < total β S x (Q*Q) := by
  intro A B S Q hy hbad
  let F := B \ A
  have hi : frontBand S F k ⊆ interiorOf A B := by
    intro e he
    obtain ⟨f,hf,hb⟩ := Finset.mem_biUnion.mp he
    obtain ⟨hB,hA⟩ := Finset.mem_sdiff.mp hf
    exact band_inside hn hh i j ha (f.1 0) ((mem_mask 0 j f).mp hB)
      (fun h' => hA ((mem_mask 0 i f).mpr h')) (band_mono S _ (show k ≤ h-1 by omega) hb)
  have hv : Supports (frontBand S F k)ᶜ Y := by
    intro u v huv
    exact hy u v fun e he => huv e (Finset.mem_compl.mpr
      (fun hd => (Finset.mem_sdiff.mp (hi hd)).2 he))
  unfold Q rowPred
  rw [pin_mul_vc]
  exact pred_high β S _ x (front_sub S F k) X Y hv hbad

end R35.Twist
