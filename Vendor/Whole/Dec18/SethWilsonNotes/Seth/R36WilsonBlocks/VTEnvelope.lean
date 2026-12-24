import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R36WilsonBlocks.LCScale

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
local notation "ν" => sunHaar 2

theorem hat_total (β : ℝ) (S : Finset (Link L)) (x : Ω) (hL : 2 ≤ L)
    (z : LatticeSite L) (hs : (z,(1:Fin 4)) ∈ S) (N : ℕ) (i : Fin (N+1)) :
    let w := ∫ p, hat N i p ∂ν
    let q := conditionalMean β S (phaseProbes z N i) x
    Real.exp (-(16*|β| * Real.pi))*w ≤ q ∧ q ≤ Real.exp (16*|β| * Real.pi)*w := by
  intro w q
  let K := 16*|β| * Real.pi
  let X := phaseProbes z N i
  let T := refresh {(z,1)} (X * mass β)
  have he (u v : Ω) (h : ∀ j : Link L, j ≠ (z,1) → u j.1 j.2 = v j.1 j.2) :
      Real.exp (-K) * mass β u ≤ mass β v := by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
      (edge_log β hL (z,1) u v h)
    exact Real.exp_le_exp.mpr (neg_le_neg
      (mul_le_mul_of_nonneg_left (Real.arccos_le_pi _) (by positivity)))
  have hT (u : Ω) :
      Real.exp (-K)*w * mass β u ≤ T u ∧ T u ≤ Real.exp K*w * mass β u := by
    let W := (mass β).comp (fill z u)
    have ht : T u = ∫ p, hat N i p * W p ∂ν := by
      unfold T
      rw [refresh_fill]
      simp only [X, phaseProbes, W, ContinuousMap.mul_apply, ContinuousMap.comp_apply,
        face_fill hL]
    have hi : Integrable (hat N i) ν :=
      (hat N i).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hj : Integrable (fun p => hat N i p * W p) ν :=
      ((hat N i).continuous.mul W.continuous).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hr (r : ℝ) : Real.exp r*w * mass β u =
        ∫ p, hat N i p * (Real.exp r * mass β u) ∂ν := by
      rw [integral_mul_const, mul_comm (Real.exp r) w, mul_assoc]
    rw [ht, hr, hr]
    constructor
    · refine integral_mono (hi.mul_const _) hj fun p => ?_
      exact mul_le_mul_of_nonneg_left (he u (fill z u p)
        (fun j h => (fill_off z u p j h).symm)) (hat_nonneg N i p)
    · refine integral_mono hj (hi.mul_const _) fun p => ?_
      apply mul_le_mul_of_nonneg_left _ (hat_nonneg N i p)
      have hu := he (fill z u p) u (fill_off z u p)
      rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos K)] at hu
      exact hu
  have hu : S ∪ {(z,(1:Fin 4))} = S :=
    Finset.union_eq_left.mpr (Finset.singleton_subset_iff.mpr hs)
  have ht : refresh S T x = q * refresh S (mass β) x := by
    unfold T
    rw [haar_union, hu]
    exact total_eq β S x X
  have hi (F : C(Ω,ℝ)) : Integrable (fun u => F (splice S x u)) H :=
    (pin S x F).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hl := integral_mono ((hi (mass β)).const_mul (Real.exp (-K)*w)) (hi T)
    (fun u => (hT (splice S x u)).1)
  have hh := integral_mono (hi T) ((hi (mass β)).const_mul (Real.exp K*w))
    (fun u => (hT (splice S x u)).2)
  rw [integral_const_mul] at hl hh
  exact ⟨le_of_mul_le_mul_right (hl.trans_eq ht) (pinned_mass_pos β S x),
    le_of_mul_le_mul_right (ht.symm.trans_le hh) (pinned_mass_pos β S x)⟩

end R35.Twist
