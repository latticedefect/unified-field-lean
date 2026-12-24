import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35P1ConditionalMean.CondMean

/-!
# Lattice Markov property of the conditional mean (lane P1, T7)

For a source supported on `A`, the conditional mean given the links outside `A` reads only the
links of the faces crossing `A` that are not in `A`. Exact factorization of the Wilson weight.
-/

set_option autoImplicit false
set_option maxHeartbeats 400000

open MeasureTheory StatementsV3 R35.Cut R35.Spokes YMIRBasin.ConcreteLink

noncomputable section
namespace R35.P1

variable {L : ℕ}
local notation "Ω" => LatticeConfig 2 L
local notation "H" => latticeHaar 2 L

theorem weight_congr (β : ℝ) {s : Finset (FaceId L)} {W W' : Ω}
    (h : ∀ q ∈ s, contribution W q = contribution W' q) : weight β s W = weight β s W' := by
  unfold weight
  rw [Finset.sum_congr rfl h]

theorem source_splice (A : Finset (Link L)) {F : Ω → ℝ} (hs : Supports A F) (U U' V : Ω) :
    F (splice A U V) = F (splice A U' V) :=
  hs _ _ fun k hk => (splice_in A U V (x := k.1) (d := k.2) hk).trans
    (splice_in A U' V (x := k.1) (d := k.2) hk).symm

variable [NeZero L]

/-- Faces none of whose links lie in `A`. -/
def exterior (A : Finset (Link L)) : Finset (FaceId L) :=
  (faces L).filter fun q => plaqLinks q.1 q.2.1 q.2.2 ⊆ Aᶜ

/-- Links of the faces crossing `A` that are not in `A`. -/
def collarLinks (A : Finset (Link L)) : Finset (Link L) :=
  ((Cut.boundary A).biUnion fun q => plaqLinks q.1 q.2.1 q.2.2) \ A

theorem exterior_sub (A : Finset (Link L)) : exterior A ⊆ faces L := Finset.filter_subset _ _

variable (β : ℝ)

theorem exterior_weight (A : Finset (Link L)) (W V : Ω) :
    weight β (exterior A) (splice A W V) = weight β (exterior A) W :=
  weight_congr β fun _ hq => contribution_congr fun _ hk =>
    splice_out A W V (Finset.mem_compl.mp ((Finset.mem_filter.mp hq).2 hk))

theorem interior_weight (A : Finset (Link L)) {U U' : Ω}
    (h : ∀ k ∈ collarLinks A, U k.1 k.2 = U' k.1 k.2) (V : Ω) :
    weight β (faces L \ exterior A) (splice A U V) =
      weight β (faces L \ exterior A) (splice A U' V) := by
  refine weight_congr β fun q hq => contribution_congr fun k hk => ?_
  obtain ⟨hf, hne⟩ := Finset.mem_sdiff.mp hq
  by_cases ha : (k.1, k.2) ∈ A
  · rw [splice_in A U V ha, splice_in A U' V ha]
  · rw [splice_out A U V ha, splice_out A U' V ha]
    have hb : q ∈ Cut.boundary A := Finset.mem_filter.mpr
      ⟨hf, fun hA => ha (hA hk), fun hE => hne (Finset.mem_filter.mpr ⟨hf, hE⟩)⟩
    exact h k (Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨q, hb, hk⟩, ha⟩)

theorem boltzmann_splice (A : Finset (Link L)) (W V : Ω) :
    Real.exp (-wilsonAction 2 L β (splice A W V)) =
      weight β (faces L \ exterior A) (splice A W V) * weight β (exterior A) W := by
  rw [boltzmann_faces, split_weight β _ (exterior_sub A), exterior_weight β A W V]

/-- T7. Markov property: the conditional mean of a source supported on `A` is supported on the
links of the crossing faces outside `A`. -/
theorem condMean_markov (A : Finset (Link L)) {F : Ω → ℝ} (hs : Supports A F) :
    Supports (collarLinks A) (condMean β A F) := by
  intro U U' h
  have hn (W : Ω) : fiber A (fun X => F X * Real.exp (-wilsonAction 2 L β X)) W =
      (∫ V, F (splice A W V) * weight β (faces L \ exterior A) (splice A W V) ∂H) *
        weight β (exterior A) W := by
    change (∫ V, F (splice A W V) * Real.exp (-wilsonAction 2 L β (splice A W V)) ∂H) = _
    rw [← integral_mul_const]
    exact integral_fun_congr fun V =>
      (congrArg (fun t => F (splice A W V) * t) (boltzmann_splice β A W V)).trans
        (mul_assoc _ _ _).symm
  have hm (W : Ω) : fiber A (fun X => Real.exp (-wilsonAction 2 L β X)) W =
      (∫ V, weight β (faces L \ exterior A) (splice A W V) ∂H) * weight β (exterior A) W := by
    change (∫ V, Real.exp (-wilsonAction 2 L β (splice A W V)) ∂H) = _
    rw [← integral_mul_const]
    exact integral_fun_congr fun V => boltzmann_splice β A W V
  have e1 : (∫ V, F (splice A U V) * weight β (faces L \ exterior A) (splice A U V) ∂H) =
      ∫ V, F (splice A U' V) * weight β (faces L \ exterior A) (splice A U' V) ∂H :=
    integral_fun_congr fun V =>
      congrArg₂ (· * ·) (source_splice A hs U U' V) (interior_weight β A h V)
  have e2 : (∫ V, weight β (faces L \ exterior A) (splice A U V) ∂H) =
      ∫ V, weight β (faces L \ exterior A) (splice A U' V) ∂H :=
    integral_fun_congr fun V => interior_weight β A h V
  change fiber A (fun X => F X * Real.exp (-wilsonAction 2 L β X)) U /
      fiber A (fun X => Real.exp (-wilsonAction 2 L β X)) U =
    fiber A (fun X => F X * Real.exp (-wilsonAction 2 L β X)) U' /
      fiber A (fun X => Real.exp (-wilsonAction 2 L β X)) U'
  rw [hn U, hm U, hn U', hm U', e1, e2, mul_div_mul_right _ _ (weight_pos β _ U).ne',
    mul_div_mul_right _ _ (weight_pos β _ U').ne']

end R35.P1
