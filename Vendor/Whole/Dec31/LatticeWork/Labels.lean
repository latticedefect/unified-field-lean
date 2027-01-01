import Vendor.Whole.Dec31.LatticeWork.HeckeForced

/-!
# Gravity has one set of labels for the whole of space

Tom, 2026-12-31: "Commit it and keep going".

**In plain words.** `HeckeForced.lean`: a rule that does not depend on how the torus over space is labelled has to add up the `p + 1` covers alike, when the labels are changed at all the points together. Could gravity change them at each point separately? No. The axes of the torus are not marks made at each
point. They are the two directions along which the whole universe can be moved without a change, and if their mixture changed from place to place the universe would no longer be unchanged along them.

**What the tree had**, used by name. `IsKilling`, `gowdy`; `UnfoldedLattice.lean` takes one relabelling for the whole space-time as the setting, in words; `hecke_forced_many` (join 684).

* **`axes_fixed`**: let `a`, `b` be functions of the time and the place on the circle, differentiable on a connected open set. If `a ∂_σ + b ∂_δ` is a symmetry of a Gowdy metric there (a Killing field), then `a` and `b` are constant. Nothing is asked of the metric, not even Einstein's equations.
* `labels_fixed`: so a change of labels, an element of `SL₂(ℤ)` at every time and place whose new axes are continuous, is one and the same everywhere.
* **`space_forces_hecke`**: on a Gowdy universe a rule on the `p + 1` covers that no change of labels allowed by space can see is a multiple of `T_p`, at any number of points, `log p` later.

**What it teaches.** The case left open by 684, labels at each point separately, is not gravity's. The lattice whose points are relabelled together is the one that has gravity's own symmetry, and on it Hecke's operators commute with the evolution. The lattice of tables, where each point is folded by itself,
forgets more than gravity does, and that is why Hecke's operators fail on it (`heckeAll_never_commutes`).

**Triviality check.** `axes_fixed` is `L_{fX} g = f L_X g + df ⊗ X♭ + X♭ ⊗ df` and that the torus has an area. `labels_fixed` is that a continuous whole number on a connected space is constant.

**What it is not.** A statement on the quantum lattice of tables, or on the theorem of Root II, which is about it and asks that the points stay in one copy of the table. That question for the lattice relabelled together is a named proposition (`UnfoldedLimitClause`), not proved.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.LatticeWork

open Set UpperHalfPlane RH.BilliardBound RH.GravityLaw RH.GravityLaw.ManyPoints RH.GravityLaw.Root
open RH.GravityLaw.Gowdy (gowdy base)
open RH.GravityLaw.HoleLattice (zoom)
open scoped MatrixGroups

/-- The direction on the torus with the parts `a`, `b`, which may depend on the time and the place. -/
def axis (a b : Coord 2 → ℝ) : Coord 4 → Coord 4 := fun q => ![0, 0, a (base q), b (base q)]

theorem base_lin (q : Coord 4) : base q = (ContinuousLinearMap.pi ![ContinuousLinearMap.proj 0, ContinuousLinearMap.proj 1] : Coord 4 →L[ℝ] Coord 2) q := by
  ext i; fin_cases i <;> rfl

/-- A function of the time and the place, differentiated in the four coordinates. -/
theorem partial_base {f : Coord 2 → ℝ} {p : Coord 4} (hf : DifferentiableAt ℝ f (base p)) :
    coordPartial 0 (fun q => f (base q)) p = coordPartial 0 f (base p) ∧ coordPartial 1 (fun q => f (base q)) p = coordPartial 1 f (base p) := by
  have hb : HasFDerivAt base (ContinuousLinearMap.pi ![ContinuousLinearMap.proj 0, ContinuousLinearMap.proj 1] : Coord 4 →L[ℝ] Coord 2) p :=
    (ContinuousLinearMap.hasFDerivAt _).congr_of_eventuallyEq (Filter.Eventually.of_forall base_lin)
  have h := (hf.hasFDerivAt.comp p hb).fderiv
  have e : ∀ i : Fin 4, coordPartial i (fun q => f (base q)) p =
      fderiv ℝ f (base p) ((ContinuousLinearMap.pi ![ContinuousLinearMap.proj 0, ContinuousLinearMap.proj 1] : Coord 4 →L[ℝ] Coord 2) (Pi.single i 1)) := fun i => by
    rw [coordPartial]
    change fderiv ℝ (f ∘ base) p _ = _
    rw [h]; rfl
  refine ⟨?_, ?_⟩ <;> rw [e, coordPartial] <;> congr 1 <;> ext i <;> fin_cases i <;> simp

/-- **The axes of the torus are the same over the whole of space.** If a direction on the torus, mixed in parts that may depend on the time and the place, is a symmetry of a Gowdy metric on a connected open set, its parts are constant there. -/
theorem axes_fixed {P Q lam a b : Coord 2 → ℝ} {V : Set (Coord 2)} (hV : IsOpen V) (hc : IsPreconnected V) (ha : DifferentiableOn ℝ a V) (hb : DifferentiableOn ℝ b V)
    (h : IsKilling (gowdy P Q lam) (axis a b) (base ⁻¹' V)) : ∀ r ∈ V, ∀ s ∈ V, a r = a s ∧ b r = b s := by
  have key : ∀ r ∈ V, ∀ i : Fin 2, coordPartial i a r = 0 ∧ coordPartial i b r = 0 := fun r hr => by
    set p : Coord 4 := ![r 0, r 1, 0, 0] with hp
    have hpr : base p = r := by ext i; fin_cases i <;> rfl
    have hpV : p ∈ base ⁻¹' V := by rw [mem_preimage, hpr]; exact hr
    have da : DifferentiableAt ℝ a (base p) := by rw [hpr]; exact (ha r hr).differentiableAt (hV.mem_nhds hr)
    have db : DifferentiableAt ℝ b (base p) := by rw [hpr]; exact (hb r hr).differentiableAt (hV.mem_nhds hr)
    obtain ⟨a0, a1⟩ := partial_base da
    obtain ⟨b0, b1⟩ := partial_base db
    have z : ∀ (i : Fin 4) (c : ℝ), coordPartial i (fun _ : Coord 4 => c) p = 0 := fun i c => by simp [coordPartial]
    have solve : ∀ x y : ℝ, Real.exp (-p 0) * Real.exp (P (base p)) * x + Real.exp (-p 0) * (Real.exp (P (base p)) * Q (base p)) * y = 0 →
        Real.exp (-p 0) * (Real.exp (P (base p)) * Q (base p)) * x + Real.exp (-p 0) * (Real.exp (P (base p)) * Q (base p) ^ 2 + Real.exp (-P (base p))) * y = 0 → x = 0 ∧ y = 0 := fun x y h1 h2 => by
      have e1 := Real.exp_pos (-p 0)
      have e2 := Real.exp_pos (P (base p))
      have e3 := Real.exp_pos (-P (base p))
      have h1' : x + Q (base p) * y = 0 := by
        have : Real.exp (-p 0) * Real.exp (P (base p)) * (x + Q (base p) * y) = 0 := by linear_combination h1
        exact (mul_eq_zero.1 this).resolve_left (by positivity)
      have hy : y = 0 := by
        have : Real.exp (-p 0) * Real.exp (-P (base p)) * y = 0 := by linear_combination h2 - Q (base p) * h1
        exact (mul_eq_zero.1 this).resolve_left (by positivity)
      exact ⟨by rw [hy] at h1'; linarith, hy⟩
    have e02 := h p hpV 0 2
    have e03 := h p hpV 0 3
    have e12 := h p hpV 1 2
    have e13 := h p hpV 1 3
    simp [lieMetric, axis, gowdy, Fin.sum_univ_four, z, a0, a1, b0, b1] at e02 e03 e12 e13
    intro i
    rw [← hpr]
    fin_cases i
    · exact solve _ _ e02 e03
    · exact solve _ _ e12 e13
  have con : ∀ f : Coord 2 → ℝ, DifferentiableOn ℝ f V → (∀ r ∈ V, ∀ i : Fin 2, coordPartial i f r = 0) → ∀ r ∈ V, ∀ s ∈ V, f r = f s := fun f hf h0 r hr s hs => by
    refine hV.is_const_of_fderiv_eq_zero hc hf (fun q hq => ?_) hr hs
    refine ContinuousLinearMap.ext fun v => ?_
    have ev : v = v 0 • (Pi.single 0 1 : Coord 2) + v 1 • Pi.single 1 1 := by ext i; fin_cases i <;> simp
    have h1 := h0 q hq 0
    have h2 := h0 q hq 1
    rw [coordPartial] at h1 h2
    rw [ev, map_add, map_smul, map_smul, h1, h2]; simp
  exact fun r hr s hs => ⟨con a ha (fun q hq i => (key q hq i).1) r hr s hs, con b hb (fun q hq i => (key q hq i).2) r hr s hs⟩

/-- A change of labels at every time and place that space allows: the new axes are continuous. -/
def Allowed (V : Set (Coord 2)) (γ : Coord 2 → SL(2, ℤ)) : Prop := ∀ i j, ContinuousOn (fun r => ((γ r i j : ℤ) : ℝ)) V

/-- **A change of labels that space allows is one and the same everywhere.** -/
theorem labels_fixed {V : Set (Coord 2)} (hc : IsPreconnected V) {γ : Coord 2 → SL(2, ℤ)} (h : Allowed V γ) : ∀ r ∈ V, ∀ s ∈ V, γ r = γ s := fun r hr s hs => by
  ext i j
  have h1 : ContinuousOn (fun r => (γ r i j : ℤ)) V := Int.isClosedEmbedding_coe_real.isEmbedding.continuousOn_iff.2 (h i j)
  exact hc.constant h1 hr hs

/-- **Space forces Hecke's sum.** On a Gowdy universe whose points `r i` lie in a connected region of time and place: a rule on the `p + 1` covers that keeps every function of the shapes which no allowed change of labels can see gives a multiple of `T_p`, at the universe `log p` later. -/
theorem space_forces_hecke {p : ℕ} [Fact p.Prime] {M : ℕ} (hM : 0 < M) {V : Set (Coord 2)} (hc : IsPreconnected V) {r : Fin M → Coord 2} (hr : ∀ i, r i ∈ V) {c : ℕ → ℂ}
    (h : ∀ G : (Fin M → ℍ) → ℂ, (∀ γ, Allowed V γ → ∀ z : Fin M → ℍ, G (fun i => γ (r i) • z i) = G z) →
      ∀ γ, Allowed V γ → ∀ z : Fin M → ℍ, ∑ k ∈ Finset.range (p + 1), c k * G (fun i => rgen p k (γ (r i) • z i)) = ∑ k ∈ Finset.range (p + 1), c k * G fun i => rgen p k (z i))
    (G : (Fin M → ℍ) → ℂ) (P Q : Coord 2 → ℝ) :
    ∑ k ∈ Finset.range (p + 1), c k * G (fun i => gowdyPt (wayP p P k) (wayQ p Q k) (r i)) = c 0 * heckeDiag p G fun i => gowdyPt P Q (zoom (Real.log p) (r i)) := by
  simp only [shape_way]
  refine hecke_forced_many hM (fun G hG γ z => ?_) G _
  refine h G (fun δ hδ w => ?_) (fun _ => γ) (fun i j => continuousOn_const) z
  have e : ∀ i, δ (r i) = δ (r ⟨0, hM⟩) := fun i => labels_fixed hc hδ _ (hr i) _ (hr _)
  simp only [e]
  exact hG _ w

end RH.LatticeWork

#print axioms RH.LatticeWork.axes_fixed
#print axioms RH.LatticeWork.labels_fixed
#print axioms RH.LatticeWork.space_forces_hecke
