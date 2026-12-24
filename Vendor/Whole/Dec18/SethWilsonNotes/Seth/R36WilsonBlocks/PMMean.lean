import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R36WilsonBlocks.PMBias

-- PORT: the next two options are the build options of the source project (its lakefile).
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000

set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory Filter StatementsV3 R35.Spokes R35.Cut R35.Block YMIRBasin.ConcreteLink
noncomputable section
namespace R35.Twist

variable {L : ℕ} [NeZero L]
local notation "Ω" => LatticeConfig 2 L
local notation "H" => latticeHaar 2 L

/-- Unnormalized Wilson expectation on a fiber. -/
def total (β : ℝ) (S : Finset (Link L)) (x : Ω) : C(Ω, ℝ) →ₗ[ℝ] ℝ where
  toFun F := refresh S (F * mass β) x
  map_add' F G := by
    have hi (J : C(Ω, ℝ)) : Integrable (fun u => J (splice S x u)) H :=
      (pin S x J).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    rw [add_mul]
    exact integral_add (hi (F * mass β)) (hi (G * mass β))
  map_smul' a F := by
    rw [smul_mul_assoc]
    change (∫ u, a • ((F * mass β : C(Ω, ℝ)) (splice S x u)) ∂H) =
      a • (∫ u, (F * mass β : C(Ω, ℝ)) (splice S x u) ∂H)
    exact integral_smul _ _

theorem total_eq (β : ℝ) (S : Finset (Link L)) (x : Ω) (F : C(Ω, ℝ)) :
    total β S x F = conditionalMean β S F x * refresh S (mass β) x := by
  change refresh S (F * mass β) x = _
  rw [mean_fiber β S F, pull S _ _ (mean_outside β S F), ContinuousMap.mul_apply]

theorem total_const (β : ℝ) (S : Finset (Link L)) (x : Ω) (a : ℝ) :
    total β S x (ContinuousMap.const Ω a) = a * refresh S (mass β) x := by
  change (∫ u, a * mass β (splice S x u) ∂H) = a * ∫ u, mass β (splice S x u) ∂H
  exact integral_const_mul _ _

theorem total_nonneg (β : ℝ) (S : Finset (Link L)) (x : Ω) (F : C(Ω, ℝ))
    (hf : ∀ u, 0 ≤ F u) : 0 ≤ total β S x F :=
  integral_nonneg (fun u => mul_nonneg (hf (splice S x u)) (Real.exp_pos _).le)

theorem total_mono (β : ℝ) (S : Finset (Link L)) (x : Ω) {F G : C(Ω, ℝ)}
    (h : ∀ u, F u ≤ G u) : total β S x F ≤ total β S x G := by
  have hm := total_nonneg β S x (G-F) (fun u => sub_nonneg.mpr (h u))
  rwa [map_sub, sub_nonneg] at hm

/-- The change of variables is for Haar measure. The bias corrects the
Wilson density exactly, including every face through the chosen edge. -/
theorem total_odd (β : ℝ) (S : Finset (Link L)) (x : Ω) (e : Link L)
    (he : e ∈ S) (F : C(Ω, ℝ)) (hf : ∀ u, F (toggle e u) = - F u) :
    total β S x F = total β S x (bias β e * F) := by
  let f := fun u => ((F - bias β e * F) * mass β : C(Ω, ℝ)) (splice S x u)
  have ht : (fun u => f (toggleEquiv e u)) = fun u => -f u := by
    funext u
    change f (toggle e u) = -f u
    simp only [f, ContinuousMap.mul_apply, ContinuousMap.sub_apply, toggle_splice S x e he, hf]
    linarith only [congrArg (fun a => a * F (splice S x u)) (bias_weight β e (splice S x u))]
  have h := (toggle_measure e).integral_comp' (f := toggleEquiv e) f
  rw [ht, integral_neg] at h
  rw [← sub_eq_zero, ← map_sub]
  change (∫ u, f u ∂H) = 0
  linarith only [h]

/-- No independence between different strands is needed. Within a strand
each previously inserted bias is fixed by every subsequent flip. -/
theorem total_many (β : ℝ) (S : Finset (Link L)) (x : Ω) (s : Finset (Link L))
    (hs : s ⊆ S) (hd : ∀ e ∈ s, ∀ f ∈ s, e ≠ f → ¬ coface e f)
    (F : C(Ω, ℝ)) (hf : ∀ e ∈ s, ∀ u, F (toggle e u) = -F u) :
    ∃ J : C(Ω, ℝ), total β S x F = total β S x J ∧
      ∀ u, |J u| ≤ damp β ^ s.card * |F u| := by
  induction s using Finset.induction_on generalizing F with
  | empty => exact ⟨F,rfl,by simp⟩
  | @insert e s he ih =>
    have hi := Finset.mem_insert_self e s
    have hj : s ⊆ insert e s := Finset.subset_insert _ _
    have hf' : ∀ f ∈ s, ∀ u, (bias β e * F) (toggle f u) = -(bias β e * F) u := by
      intro f h u
      have hn : e ≠ f := fun a => he (a ▸ h)
      rw [ContinuousMap.mul_apply, bias_fixed β e f (hd e hi f (hj h) hn),
        hf f (hj h), mul_neg, ContinuousMap.mul_apply]
    obtain ⟨J,hJ,hb⟩ := ih (hj.trans hs) (fun a ha b hb => hd a (hj ha) b (hj hb))
      (bias β e * F) hf'
    refine ⟨J,(total_odd β S x e (hs hi) F (hf e hi)).trans hJ,fun u => (hb u).trans ?_⟩
    rw [Finset.card_insert_of_notMem he, pow_succ, mul_assoc, ContinuousMap.mul_apply, abs_mul]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (bias_abs β e u) (abs_nonneg _))
      (pow_nonneg (damp_bounds β).1 _)

theorem total_swap (β : ℝ) (S : Finset (Link L)) (x : Ω) (s : Finset (Link L))
    (hs : s ⊆ S) (hd : ∀ e ∈ s, ∀ f ∈ s, e ≠ f → ¬ coface e f)
    (F G : C(Ω, ℝ)) (hf : ∀ u, 0 ≤ F u) (hg : ∀ u, 0 ≤ G u)
    (hswap : ∀ e ∈ s, ∀ u, F (toggle e u) = G u) :
    (1 - damp β ^ s.card) * total β S x G ≤ (1 + damp β ^ s.card) * total β S x F := by
  have ho : ∀ e ∈ s, ∀ u, (G-F) (toggle e u) = -(G-F) u := by
    intro e he u
    have ht := hswap e he (toggle e u)
    rw [toggle_twice] at ht
    rw [ContinuousMap.sub_apply, hswap e he, ← ht, ContinuousMap.sub_apply, neg_sub]
  obtain ⟨J,hJ,hb⟩ := total_many β S x s hs hd (G-F) ho
  have hm : total β S x J ≤ total β S x ((damp β ^ s.card) • (G+F)) := by
    apply total_mono
    intro u
    refine (le_abs_self _).trans ((hb u).trans ?_)
    change _ * |G u - F u| ≤ _ * (G u + F u)
    exact mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith [hg u], by linarith [hf u]⟩)
      (pow_nonneg (damp_bounds β).1 _)
  rw [← hJ, map_sub, map_smul, map_add, smul_eq_mul] at hm
  linarith only [hm]

end R35.Twist
