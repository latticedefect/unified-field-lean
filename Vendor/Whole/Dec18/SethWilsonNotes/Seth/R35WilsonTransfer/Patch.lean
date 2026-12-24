import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35Crossings.CrossJointTransfer

set_option autoImplicit false
set_option maxHeartbeats 240000

open MeasureTheory StatementsV3

noncomputable section
namespace R35.Cross

local notation "G" => SUN 2

/-- A subgraph of the octahedral neighborhood. The crossing set and the real
multiplier on each centered Wilson density can be chosen independently. -/
structure Patch where
  edges : Finset E
  crossings : Finset E
  coeff : E → ℝ
  valid : edges ⊆ oct
  sub : crossings ⊆ edges
  bound : ∀ e, |coeff e| ≤ 50/41

namespace Patch

def full : Patch :=
  ⟨oct, ∅, fun _ => 1, Finset.Subset.refl _, Finset.empty_subset _, fun _ => by norm_num⟩

def ofPattern (Q : Pattern) : Patch :=
  ⟨Q.edges, Q.io, fun e => (41/50 : ℝ) ^ Q.labels e, Q.edges_sub, Q.io_sub, by
    intro e
    rcases Q.labels_range e with h | h | h <;> rw [h] <;> norm_num⟩

variable (P : Patch)

def ordinary : Finset E := P.edges \ P.crossings

def masks : Finset (Finset E) := P.crossings.powerset

def edge (β : ℝ) (z : E → G) (g : V → G) (e : E) : ℝ :=
  P.coeff e * (Triangle.D β (g (left e) * z e * (g (right e))⁻¹) - 1)

def product (β : ℝ) (S : Finset E) (z : E → G) (g : V → G) : ℝ :=
  (∏ e ∈ P.ordinary, (1 + P.edge β z g e)) * ∏ e ∈ S, P.edge β z g e

def kernel (β : ℝ) (S : Finset E) (z : E → G) : ℝ :=
  (∫ g, P.product β S z g ∂vertexHaar) - (if S = ∅ then 1 else 0)

theorem ofPattern_kernel (Q : Pattern) (β : ℝ) (S : Finset E) (z : E → G) :
    (ofPattern Q).kernel β S z = Cross.kernel β (41/50) Q S z := rfl

theorem full_product (β : ℝ) (z : E → G) (g : V → G) :
    full.product β ∅ z g =
      ∏ e ∈ oct, Triangle.D β (g (left e) * z e * (g (right e))⁻¹) := by
  simp [product, full, ordinary, edge]

theorem continuous_edge (β : ℝ) (e : E) :
    Continuous (fun t : (E → G) × (V → G) => P.edge β t.1 t.2 e) :=
  continuous_const.mul (((Triangle.continuous_D β).comp
    (((continuous_apply (left e)).comp continuous_snd |>.mul
      ((continuous_apply e).comp continuous_fst)).mul
        ((continuous_apply (right e)).comp continuous_snd).inv)).sub continuous_const)

theorem continuous_product (β : ℝ) (S : Finset E) :
    Continuous (Function.uncurry (P.product β S)) := by
  unfold Function.uncurry product
  apply Continuous.mul
  · exact continuous_finsetProd _ (fun e _ => continuous_const.add (P.continuous_edge β e))
  · exact continuous_finsetProd _ (fun e _ => P.continuous_edge β e)

theorem continuous_kernel (β : ℝ) (S : Finset E) :
    Continuous (P.kernel β S) := by
  unfold kernel
  apply Continuous.sub _ continuous_const
  simpa only [Measure.restrict_univ] using
    (continuous_parametric_integral_of_continuous (μ := vertexHaar)
      (P.continuous_product β S) isCompact_univ)

theorem continuous_term (β : ℝ) (z : E → G) (s : Finset E) :
    Continuous (fun g => ∏ e ∈ s, P.edge β z g e) :=
  by
    have hc : Continuous (fun g : V → G => (z,g)) := continuous_const.prodMk continuous_id
    refine continuous_finsetProd _ fun e _ => ?_
    simpa only [Function.comp_def] using (P.continuous_edge β e).comp hc

end Patch
end R35.Cross
