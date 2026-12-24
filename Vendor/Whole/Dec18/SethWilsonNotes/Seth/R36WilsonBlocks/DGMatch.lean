import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R36WilsonBlocks.WTLimit
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.YMCentre.Reflection.MultiPointConnectedRP

-- PORT: the next two options are the build options of the source project (its lakefile).
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Filter StatementsV3 YMSpec YMCentre.Reflection YMCentre.OSGapConverter
noncomputable section
namespace R35.Block.Reflected

def gramProbe (E : EvenContinuumSchwingerData 2) (k : ℕ) {r : ℕ}
    (ops : Fin r → E.Obs) (xs : Fin r → Spacetime4D) :
    C(LatticeConfig 2 (2 * E.M_k k), ℝ) :=
  ⟨E.stageStateObs k ops xs, YMCentre.Reflection.continuous_multiPointLatObs
    (latObsSite := E.latObs k) (ops := ops)
    (ys := fun i => continuumToLattice (2 * E.M_k k) (E.a_k k) (xs i))
    (fun i => E.latObs_continuous k (ops i) _)⟩

/-- At an eventually aligned physical lag the discrepancy between the two
reflections tends to zero by the even schedule's reflection-shift hypothesis. -/
theorem matched_grid (E : EvenContinuumSchwingerData 2) (hN : IsNonAbelianSUN 2)
    (R : OSHilbertReconstruction 2 (E.toContinuumSchwingerData.toEuclideanOSPackage hN))
    {r : ℕ} (ops : Fin r → E.Obs) (xs : Fin r → Spacetime4D)
    (hi : Function.Injective xs) (hp : ∀ i, 0 < xs i 0)
    (W : ℕ → ℕ) {τ : ℝ} (hτ : 0 < τ)
    (hal : ∀ᶠ k in atTop, 2 * (W k : ℝ) * E.a_k k = τ) (m : ℕ) :
    Tendsto (fun k => @connected (E.M_k k) ⟨(E.M_pos k).ne'⟩ (E.β_k k)
      (gramProbe E k ops xs) (W k) m) atTop
      (nhds (connectedGram R (R.osState r ops xs) (((m : ℝ)+1)*τ))) := by
  let t := ((m : ℝ)+1)*τ
  let ys := fun i => xs i + euclideanTimePoint t
  have ht : 0 ≤ t := by unfold t; positivity
  have hy : Function.Injective ys := fun _ _ h => hi (add_right_cancel h)
  have hpy : ∀ i, 0 < ys i 0 := by
    intro i
    simp only [ys, Pi.add_apply, euclideanTimePoint, Pi.single_eq_same]
    exact add_pos_of_pos_of_nonneg (hp i) ht
  have herr := E.lat_reflect_shift_zero r r ops ops xs ys
    (YMSpec.V3Content.append_reflect_injective xs ys hi hp hy hpy)
  have hlat := YMCentre.OSGapSchedule.tendsto_latConnected R ops xs hi hp ht
  have hlim := hlat.sub herr
  rw [sub_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [hal] with k hk
  have he := E.latGram_sub_latOne_sq_eq hN k ops xs (2*(m+1)*W k)
  dsimp only at he
  have halign : ((2*(m+1)*W k : ℕ) : ℝ) * E.a_k k = t := by
    unfold t
    rw [← hk]
    push_cast
    ring
  rw [halign] at he
  have flip {a b c : ℝ} (h : a - b = c) : a - c = b := by linarith only [h]
  exact flip he

end R35.Block.Reflected
