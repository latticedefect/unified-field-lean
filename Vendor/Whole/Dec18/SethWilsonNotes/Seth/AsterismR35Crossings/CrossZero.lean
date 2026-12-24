import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35Crossings.CrossFactor

set_option autoImplicit false
set_option maxHeartbeats 180000

open MeasureTheory StatementsV3 YMCentre.Toy2D

noncomputable section
namespace R35.Cross

local notation "G" => SUN 2
local notation "H" => sunHaar 2

theorem continuous_term (β α : ℝ) (P : Pattern) (z : E → G) (s : Finset E) :
    Continuous (fun g => ∏ f ∈ s, edge β α P z g f) :=
  by
    have hc : Continuous (fun g : V → G => (z,g)) := continuous_const.prodMk continuous_id
    refine continuous_finsetProd _ fun f _ => ?_
    simpa only [Function.comp_def] using (continuous_edge β α P f).comp hc

/-- Average a single vertex coordinate by Haar invariance of the product law. -/
theorem average_vertex (F : (V → G) → ℝ) (hF : Continuous F) (a : V) :
    (∫ g, F g ∂vertexHaar) = ∫ g, ∫ t, F (Pi.mulSingle a t * g) ∂H ∂vertexHaar := by
  have ht : Continuous (fun t : G => (Pi.mulSingle a t : V → G)) := continuous_mulSingle (A := fun _ : V => G) a
  have hc : Continuous (Function.uncurry (fun (g : V → G) (t : G) =>
      F (Pi.mulSingle a t * g))) :=
    hF.comp ((ht.comp continuous_snd).mul continuous_fst)
  rw [integral_integral_swap (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
  simp_rw [integral_mul_left_eq_self (μ := vertexHaar) F]
  rw [integral_const, probReal_univ, one_smul]

private theorem centered (β : ℝ) :
    (∫ x, (Triangle.D β x - 1) ∂H) = 0 := by
  rw [integral_sub (integrable_sunHaar (Triangle.continuous_D β)) (integrable_const _),
    Triangle.normalized_D, integral_const, probReal_univ, one_smul, sub_self]

theorem integrate_edge (β α : ℝ) (P : Pattern) (z : E → G) (g : V → G)
    {e : E} {a : V} (hl : left e ≠ right e) (ha : left e = a ∨ right e = a) :
    (∫ t, edge β α P z (Pi.mulSingle a t * g) e ∂H) = 0 := by
  unfold edge
  rw [integral_const_mul]
  let c := g (left e) * z e * (g (right e))⁻¹
  apply mul_eq_zero_of_right
  rcases ha with rfl | rfl
  · simp only [Pi.mul_apply, Pi.mulSingle_eq_same, Pi.mulSingle_eq_of_ne hl.symm, one_mul, mul_assoc]
    exact (integral_mul_right_eq_self (μ := H) (fun x => Triangle.D β x - 1)
      (g (left e) * (z e * (g (right e))⁻¹))).trans (centered β)
  · simp only [Pi.mul_apply, Pi.mulSingle_eq_same, Pi.mulSingle_eq_of_ne hl, one_mul, mul_inv_rev,
      ← mul_assoc]
    exact (integral_inv_eq_self (fun t => Triangle.D β (c * t) - 1) H).trans
      ((integral_mul_left_eq_self (μ := H) (fun x => Triangle.D β x - 1) c).trans (centered β))

/-- Every centered product with a degree-one vertex integrates to zero.
The edge coordinates are arbitrary and fixed throughout this averaging. -/
theorem leaf_zero (β α : ℝ) (P : Pattern) (z : E → G) {s : Finset E} {e : E} {a : V}
    (he : e ∈ s) (hl : left e ≠ right e) (ha : left e = a ∨ right e = a)
    (h : ∀ f ∈ s, f ≠ e → left f ≠ a ∧ right f ≠ a) :
    (∫ g, ∏ f ∈ s, edge β α P z g f ∂vertexHaar) = 0 := by
  rw [average_vertex _ (continuous_term β α P z s) a]
  have hx (g : V → G) (t : G) :
      (∏ f ∈ s, edge β α P z (Pi.mulSingle a t * g) f) =
        edge β α P z (Pi.mulSingle a t * g) e * ∏ f ∈ s.erase e, edge β α P z g f := by
    rw [← Finset.mul_prod_erase s _ he]
    congr 1
    refine Finset.prod_congr rfl fun f hf => ?_
    obtain ⟨hne, hs⟩ := Finset.mem_erase.mp hf
    obtain ⟨h1,h2⟩ := h f hs hne
    simp only [edge, Pi.mul_apply, Pi.mulSingle_eq_of_ne h1, Pi.mulSingle_eq_of_ne h2, one_mul]
  simp_rw [hx, integral_mul_const, integrate_edge β α P z _ hl ha, zero_mul, integral_zero]

end R35.Cross
