import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35WilsonTransfer.SpokeMixed

set_option autoImplicit false
set_option maxHeartbeats 180000

open StatementsV3 MeasureTheory R35.Cross YMCentre.Toy2D
open YMCentre.Compactified (halfReTr)

noncomputable section
namespace R35.Spokes

local notation "G" => SUN 2

/-- Each fixed time orientation gives six distinct Haar coordinates. -/
def temporalCharacter (q : V → G) (g : V → G) : ℝ :=
  ∑ v : V, chiK 1 (g v * q v)

private theorem one_cont (q : V → G) (v : V) :
    Continuous (fun g : V → G => chiK 1 (g v * q v)) :=
  (continuous_chiK 1).comp ((continuous_apply v).mul continuous_const)

private theorem temporal_cont (q : V → G) : Continuous (temporalCharacter q) :=
  continuous_finsetSum _ fun v _ => one_cont q v

private theorem iH {f : (V → G) → ℝ} (hf : Continuous f) : Integrable f vertexHaar :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem temporal_sq (q : V → G) :
    (∫ g, temporalCharacter q g ^ 2 ∂vertexHaar) = 6 := by
  have entry (v w : V) :
      (∫ g, chiK 1 (g v * q v) * chiK 1 (g w * q w) ∂vertexHaar) =
        if v = w then (1:ℝ) else 0 := by
    by_cases h : v = w
    · subst w
      rw [if_pos rfl]
      simpa only [sq] using chi_sq v (q v)
    · rw [if_neg h]
      exact chi_pair h _ _
  have row (v : V) :
      (∫ g, ∑ w : V, chiK 1 (g v * q v) * chiK 1 (g w * q w) ∂vertexHaar) = 1 := by
    rw [integral_finsetSum _ (f := fun w (g : V → G) => chiK 1 (g v * q v) * chiK 1 (g w * q w))
      (fun w _ => iH ((one_cont q v).mul (one_cont q w)))]
    simp [entry]
  simp only [temporalCharacter, sq, Finset.sum_mul_sum]
  rw [integral_finsetSum _ (f := fun v (g : V → G) =>
    ∑ w : V, chiK 1 (g v * q v) * chiK 1 (g w * q w)) (fun v _ => iH
    (continuous_finsetSum _ fun w _ => (one_cont q v).mul (one_cont q w)))]
  simp [row, V, Axis]

variable {L : ℕ}

def timeField (x : LatticeSite L) (U : LatticeConfig 2 L) (t : Bool) (v : V) : G :=
  mixedTail x U v t

theorem temporal_sum (hL : 2 ≤ L) (x : LatticeSite L) (U : LatticeConfig 2 L)
    (g : V → G) :
    mixedTrace x U g =
      (temporalCharacter (timeField x U true) g +
        temporalCharacter (timeField x U false) g) / 2 := by
  have hc (u : G) : chiK 1 u = 2 * halfReTr u := by
    simp [chiK, Polynomial.Chebyshev.U_one]
  rw [mixedTrace_sum hL, Finset.sum_comm, Fintype.sum_bool]
  simp only [temporalCharacter, timeField, hc, ← Finset.mul_sum]
  ring

/-- The two time orientations share each spatial spoke. Their cross term is
bounded pointwise without assuming their independence. -/
theorem mixedTrace_sq (hL : 2 ≤ L) (x : LatticeSite L) (U : LatticeConfig 2 L) :
    (∫ g, mixedTrace x U g ^ 2 ∂vertexHaar) ≤ 6 := by
  let a := timeField x U true
  let b := timeField x U false
  have ha : Integrable (fun g => temporalCharacter a g ^ 2) vertexHaar := iH ((temporal_cont a).pow 2)
  have hb : Integrable (fun g => temporalCharacter b g ^ 2) vertexHaar := iH ((temporal_cont b).pow 2)
  have h (g : V → G) : mixedTrace x U g ^ 2 ≤
      (temporalCharacter a g ^ 2 + temporalCharacter b g ^ 2) / 2 := by
    rw [temporal_sum hL]
    change ((temporalCharacter a g + temporalCharacter b g) / 2)^2 ≤ _
    nlinarith only [sq_nonneg (temporalCharacter a g - temporalCharacter b g)]
  apply (integral_mono (iH ((continuous_mixedTrace x U).pow 2)) ((ha.add hb).div_const 2) h).trans
  erw [integral_div, integral_add ha hb]
  simp only [temporal_sq]
  norm_num

end R35.Spokes
