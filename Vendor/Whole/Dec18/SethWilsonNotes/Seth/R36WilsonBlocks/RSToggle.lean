import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R36WilsonBlocks.TWDeficit
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R36WilsonBlocks.SCDegree

-- PORT: the next two options are the build options of the source project (its lakefile).
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000

set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory StatementsV3 R35.Spokes R35.Cut R35.Block YMIRBasin.ConcreteLink
noncomputable section
namespace R35.Twist

def toggle {L : ℕ} [NeZero L] (e : Link L) (U : LatticeConfig 2 L) : LatticeConfig 2 L :=
  fun v d => if (v,d) = e then negI * U v d else U v d

variable {L : ℕ} [NeZero L]
local notation "Ω" => LatticeConfig 2 L
local notation "H" => latticeHaar 2 L

theorem toggle_twice (e : Link L) (u : Ω) : toggle e (toggle e u) = u := by
  funext v d
  by_cases h : (v,d) = e
  · simp only [toggle, if_pos h, ← mul_assoc, negI_mul_self, one_mul]
  · simp only [toggle, if_neg h]

private theorem toggle_preserving (e : Link L) : MeasurePreserving (toggle e) H H := by
  have hlink (v : LatticeSite L) (d : Fin 4) : MeasurePreserving
      (fun u : SUN 2 => if (v,d) = e then negI * u else u) (sunHaar 2) (sunHaar 2) := by
    by_cases h : (v,d) = e
    · simp only [if_pos h]
      exact measurePreserving_mul_left (sunHaar 2) negI
    · simp only [if_neg h]
      exact MeasurePreserving.id _
  have hsite (v : LatticeSite L) : MeasurePreserving
      (fun u : Fin 4 → SUN 2 => fun d => if (v,d) = e then negI * u d else u d)
      (Measure.pi fun _ : Fin 4 => sunHaar 2) (Measure.pi fun _ : Fin 4 => sunHaar 2) :=
    measurePreserving_pi (fun _ => sunHaar 2) (fun _ => sunHaar 2) (hlink v)
  exact measurePreserving_pi _ _ hsite

def toggleEquiv (e : Link L) : Ω ≃ᵐ Ω where
  toFun := toggle e
  invFun := toggle e
  left_inv := toggle_twice e
  right_inv := toggle_twice e
  measurable_toFun := (toggle_preserving e).measurable
  measurable_invFun := (toggle_preserving e).measurable

theorem toggle_measure (e : Link L) : MeasurePreserving (toggleEquiv e) H H :=
  toggle_preserving e

theorem toggle_splice (S : Finset (Link L)) (x : Ω) (e : Link L) (he : e ∈ S) (u : Ω) :
    splice S x (toggle e u) = toggle e (splice S x u) := by
  funext v d
  by_cases h : (v,d) ∈ S
  · simp only [splice, toggle, if_pos h]
  · have hn : (v,d) ≠ e := fun eq => h (eq.symm ▸ he)
    simp only [splice, toggle, if_neg h, if_neg hn]

/-- The single-link change costs at most two units per incident face. -/
theorem toggle_mass (β : ℝ) (e : Link L) (u : Ω) :
    Real.exp (-(32 * |β|)) * mass β u ≤ mass β (toggle e u) := by
  let s := nearFaces {e}
  have hfar : piece β (faces L \ s) (toggle e u) = piece β (faces L \ s) u := by
    refine far_support β {e} (toggle e u) u ?_
    rintro ⟨v,d⟩ hk
    have hn : (v,d) ≠ e := fun he => Finset.mem_compl.mp hk (Finset.mem_singleton.mpr he)
    exact if_neg hn
  have ht (p : FaceId L) : |contribution (toggle e u) p - contribution u p| ≤ 2 := by
    unfold contribution
    obtain ⟨h₁,h₂⟩ := abs_le.mp (YMCentre.Toy2D.abs_halfReTr_le (hol (toggle e u) p))
    obtain ⟨h₃,h₄⟩ := abs_le.mp (YMCentre.Toy2D.abs_halfReTr_le (hol u p))
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  let A := fun x : Ω => ∑ p ∈ s, contribution x p
  have hs : |A (toggle e u) - A u| ≤ 32 := by
    unfold A
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    apply (Finset.sum_le_sum (s := s) (fun p _ => ht p)).trans
    rw [Finset.sum_const, nsmul_eq_mul]
    have hc : (s.card : ℝ) ≤ 16 := by exact_mod_cast single_count e
    linarith
  have hb : β * (A (toggle e u) - A u) ≤ 32 * |β| := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul, mul_comm 32]
    exact mul_le_mul_of_nonneg_left hs (abs_nonneg _)
  rw [mass_split β {e}, ContinuousMap.mul_apply, ContinuousMap.mul_apply, hfar,
    mul_left_comm (Real.exp _)]
  have hp : 0 ≤ piece β (faces L \ s) u := by
    change 0 ≤ Real.exp (-β * ∑ p ∈ faces L \ s, contribution u p)
    exact (Real.exp_pos _).le
  apply mul_le_mul_of_nonneg_left _ hp
  change Real.exp _ * Real.exp (-β * A u) ≤ Real.exp (-β * A (toggle e u))
  rw [← Real.exp_add, Real.exp_le_exp]
  linarith only [hb]

end R35.Twist
