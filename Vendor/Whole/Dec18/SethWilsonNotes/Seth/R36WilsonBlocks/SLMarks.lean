import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R36WilsonBlocks.SLWilson

-- PORT: the next two options are the build options of the source project (its lakefile).
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000

set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory Filter R35.Block.Reflected StatementsV3 R35.Spokes R35.Cut R35.Block YMIRBasin.ConcreteLink
open YMCentre.Twist.ElectricRP
noncomputable section
namespace R35.Twist
namespace Short
open YMCentre.Compactified (halfReTr)

variable {L : ℕ} [NeZero L]
local notation "Ω" => LatticeConfig 2 L
local notation "H" => latticeHaar 2 L

theorem preserve (β : ℝ) (e b : Link L) (hd : ¬ coface e b)
    (X : C(Ω,ℝ)) (hx : Supports ({b} : Finset (Link L))ᶜ X) :
    Supports ({b} : Finset (Link L))ᶜ (conditionalMean β {e} X) := by
  intro u v huv
  refine mean_rim β {e} {b} X hx u v fun c hc => huv c (Finset.mem_compl.mpr ?_)
  intro hcb
  have h' := Finset.mem_singleton.mp hcb
  subst c
  rcases Finset.mem_union.mp hc with hext | hi
  · exact Finset.mem_compl.mp hext (Finset.mem_union_right _ (Finset.mem_singleton_self _))
  obtain ⟨q,hq,hb⟩ := Finset.mem_biUnion.mp (Finset.mem_inter.mp hi).2
  apply (Finset.mem_filter.mp hq).2
  intro d hq'
  refine Finset.mem_compl.mpr fun he => hd ⟨q,(Finset.mem_filter.mp hq).1,?_,hb⟩
  exact (Finset.mem_singleton.mp he) ▸ hq'

/-- Conditioning the marked term separates an exact square. -/
theorem remove_one (β : ℝ) (S : Finset (Link L)) (x : Ω) (e : Link L) (he : e ∈ S)
    (X Y : C(Ω,ℝ)) (hy : Supports ({e} : Finset (Link L))ᶜ Y) :
    let P := conditionalMean β {e} X
    total β S x ((X+Y)*(X+Y)) = total β S x ((X-P)*(X-P)) +
      total β S x ((P+Y)*(P+Y)) := by
  intro P
  have hp : Supports ({e} : Finset (Link L))ᶜ (P+Y : C(Ω,ℝ)) := by
    intro u v huv
    exact congrArg₂ (· + ·) (mean_outside β {e} X u v huv) (hy u v huv)
  have h := FrontBase.sub_cross β S {e} x (Finset.singleton_subset_iff.mpr he) X (P+Y) hp
  have h₀ : total β S x ((X-P)*(P+Y)) = 0 := by
    rw [sub_mul,map_sub,sub_eq_zero]
    exact h
  rw [show (X+Y)*(X+Y) = (X-P)*(X-P) + (P+Y)*(P+Y) +
       ((X-P)*(P+Y) + (X-P)*(P+Y)) by ring, map_add, map_add, map_add, h₀, add_zero, add_zero]

/-- Group loops sharing a mark before applying this inequality. The free
marks do not share any valid plaquette. The estimate on summed energies
has no cardinality factor and allows all coefficients to use unmarked links. -/
theorem marked (β : ℝ) (hL : 2 ≤ L) (S : Finset (Link L)) (x : Ω)
    (s : Finset (Link L)) (hs : s ⊆ S)
    (hd : ∀ e ∈ s, ∀ b ∈ s, e ≠ b → ¬ coface e b)
    (F : Link L → C(Ω,ℝ)) (hf : ∀ e ∈ s, LinearAt e (F e))
    (ho : ∀ e ∈ s, ∀ b ∈ s, e ≠ b → Supports ({b} : Finset (Link L))ᶜ (F e))
    (Z : C(Ω,ℝ)) (hz : ∀ e ∈ s, Supports ({e} : Finset (Link L))ᶜ Z) :
    let W := (∑ e ∈ s, F e) + Z
    ∑ e ∈ s, total β S x (F e * F e) ≤ cost β * total β S x (W*W) := by
  induction s using Finset.induction_on generalizing Z with
  | empty =>
    simp only [Finset.sum_empty, zero_add]
    exact mul_nonneg (cost_pos β).le (total_nonneg β S x _ fun _ => mul_self_nonneg _)
  | @insert e s he ih =>
    let P := conditionalMean β {e} (F e)
    let Y := (∑ b ∈ s, F b) + Z
    have hi := Finset.mem_insert_self e s
    have hj : s ⊆ insert e s := Finset.subset_insert _ _
    have hn (b : Link L) (hb : b ∈ s) : e ≠ b := fun h => he (h.symm ▸ hb)
    have hy : Supports ({e} : Finset (Link L))ᶜ Y := by
      intro u v huv
      simp only [Y, ContinuousMap.add_apply, ContinuousMap.sum_apply, hz e hi u v huv]
      exact congrArg (· + Z v) (Finset.sum_congr rfl fun b hb =>
        ho b (hj hb) e hi (hn b hb).symm u v huv)
    have ht (b : Link L) (hb : b ∈ s) : Supports ({b} : Finset (Link L))ᶜ (P+Z : C(Ω,ℝ)) := by
      intro u v huv
      have hp := preserve β e b (hd e hi b (hj hb) (hn b hb)) (F e)
        (ho e hi b (hj hb) (hn b hb))
      exact congrArg₂ (· + ·) (hp u v huv) (hz b (hj hb) u v huv)
    have hh := ih (hj.trans hs) (fun b hb c hc => hd b (hj hb) c (hj hc))
      (fun b hb => hf b (hj hb)) (fun b hb c hc => ho b (hj hb) c (hj hc)) (P+Z) ht
    have h₁ := single β hL S x e (hs hi) (F e) P (hf e hi) (mean_outside β {e} (F e))
    have h₂ := remove_one β S x e (hs hi) (F e) Y hy
    dsimp only at hh h₂ ⊢
    rw [Finset.sum_insert he, Finset.sum_insert he, add_assoc (F e)]
    rw [show (∑ b ∈ s, F b) + (P+Z) = P+Y by unfold Y; abel] at hh
    change _ ≤ cost β * total β S x ((F e+Y)*(F e+Y))
    rw [h₂,mul_add]
    exact add_le_add h₁ hh

theorem coherent (β : ℝ) (S : Finset (Link L)) (x : Ω)
    (s : Finset (Link L)) (F : Link L → C(Ω,ℝ)) :
    let W := ∑ e ∈ s, F e
    total β S x (W*W) ≤ (s.card:ℝ) * ∑ e ∈ s, total β S x (F e * F e) := by
  intro W
  have he : ∑ e ∈ s, total β S x (F e * F e) = total β S x (∑ e ∈ s, F e * F e) :=
    (map_sum (total β S x) _ _).symm
  rw [he, ← smul_eq_mul (s.card:ℝ), ← map_smul]
  apply total_mono
  intro u
  simpa only [sq, W, ContinuousMap.sum_apply, ContinuousMap.mul_apply, ContinuousMap.smul_apply,
    smul_eq_mul] using sq_sum_le_card_mul_sum_sq (s:=s) (f:=fun e => F e u)

end Short
end R35.Twist
