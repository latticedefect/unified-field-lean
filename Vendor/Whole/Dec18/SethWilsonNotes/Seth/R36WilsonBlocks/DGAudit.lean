import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R36WilsonBlocks.DGTransfer

-- PORT: the next two options are the build options of the source project (its lakefile).
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000

set_option autoImplicit false
set_option relaxedAutoImplicit false
open Filter StatementsV3 YMSpec YMCentre.Reflection YMCentre.OSGapConverter YMCentre.OSGapSchedule
open YMCentre.Literature R35.Block R35.Block.Reflected

#print axioms R35.Block.Reflected.finite_envelope
#print axioms R35.Block.Reflected.gramProbe
#print axioms R35.Block.Reflected.matched_grid
#print axioms R35.Block.Reflected.grid_support
#print axioms R35.Block.Reflected.horizon
#print axioms R35.Block.Reflected.horizon_grows
#print axioms R35.Block.Reflected.horizon_room
#print axioms R35.Block.Reflected.SubexpCost
#print axioms R35.Block.Reflected.wordCost
#print axioms R35.Block.Reflected.samples
#print axioms R35.Block.Reflected.diagonal_raw
#print axioms R35.Block.Reflected.diagonal_ratio
#print axioms R35.Block.Reflected.diagonal_word
#print axioms R35.Block.Reflected.cost_single
#print axioms R35.Block.Reflected.schedule_of_pins
#print axioms R35.Block.Reflected.gap_of_pins
#print axioms R35.Block.Reflected.gap_of_site
#print axioms R35.Block.Reflected.conditional_su2
#print axioms R35.Block.grid_schedule
#print axioms ge_of_tendsto
#print axioms le_of_tendsto_of_frequently
#print axioms Real.exp_nat_mul
#print axioms YMCentre.OSGapSchedule.semigroup_mass_gap_of_schedule

example {u : ℕ → ℝ} {x b : ℝ} (hx : Tendsto u atTop (nhds x))
    (hf : ∃ᶠ k in atTop, u k ≤ b) : x ≤ b :=
  le_of_tendsto_of_frequently hx hf

example (M n H r : ℕ → ℕ) [∀ k, NeZero (M k)] [∀ k, NeZero (n k*H k)]
    (β : ℕ → ℝ) {a : ℝ} (ha : 0 < a) (hh : ∀ k, 2 ≤ H k)
    (hl : ∀ k, 2*M k = n k*H k)
    (F : ∀ k, C(LatticeConfig 2 (2*M k), ℝ)) {S : ℕ}
    (hs : ∀ᶠ k in atTop, InTimes 0 (fun j => j < S*(2^(r k)*H k)) (F k))
    (hg : Tendsto (fun k => horizon (M k) (2^(r k)*H k)) atTop atTop)
    (hj : ∀ c : ℝ, 1 < c → ∃ᶠ k in atTop,
      PinnedTest 0 (β k) (n k) (H k) (stepC (a^2/4^(r k))) ∧
      (sigmaW (β k) (F k))^2 ≤ c^(horizon (M k) (2^(r k)*H k)))
    {G : ℕ → ℝ}
    (hlim : ∀ m, Tendsto (fun k => connected (β k) (F k) (2^(r k)*H k) m) atTop (nhds (G m))) (j m : ℕ) :
    0 ≤ G (j+m) ∧ G (j+m) ≤ G j * ((1+a)⁻¹ ^ 2)^m := by
  have h := diagonal_ratio M n H r β ha hh hl F hs hg hj hlim
  exact ⟨(h (j+m) 0).1, (h j m).2⟩

example {n h M : ℕ} [NeZero M] [NeZero (n*h)] (β : ℝ)
    (hL : 2*M = n*h) (hn : 8 ≤ n) (hh : 2 ≤ h) {a : ℝ} (ha : 0 < a)
    (r s ℓ : ℕ) (htest : PinnedTest 0 β n h (stepC (a^2/4^r)))
    (F : C(LatticeConfig 2 (2*M), ℝ)) (hF : InTimes 0 (fun p => p < s*h) F)
    (hhalf : (ℓ+1)*(2^r*h)+s*h ≤ M)
    (hroom : 2*(ℓ+1)*(2^r*h)+s*h+s*h ≤ (n-(s+2^r*(2*ℓ)))*h)
    {q B : ℝ} (hq : 0 < q) (hb : connected β F (2^r*h) 0 ≤ B)
    (he : (Real.sqrt 2 * (sigmaW β F)^2) * ((1+a)⁻¹ ^ 2)^ℓ ≤ B*q^ℓ)
    (m : ℕ) (hm : m ≤ ℓ) :
    connected β F (2^r*h) m ≤ B*q^m :=
  finite_envelope β hL hn hh ha r s ℓ htest F hF hhalf hroom hq hb he m hm

example (E : EvenContinuumSchwingerData 2)
    (n H r : ℕ → ℕ) [∀ k, NeZero (n k*H k)] {τ a : ℝ}
    (hτ : 0 < τ) (ha : 0 < a) (hh : ∀ k, 2 ≤ H k)
    (hl : ∀ k, 2*E.M_k k = n k*H k)
    (hal : ∀ᶠ k in atTop, 2*((2^(r k)*H k : ℕ) : ℝ)*E.a_k k = τ)
    (ht : ∃ᶠ k in atTop, PinnedTest 0 (E.β_k k) (n k) (H k) (stepC (a^2/4^(r k))))
    (hc : ∀ (p : ℕ) (ops : Fin p → E.Obs) (xs : Fin p → Spacetime4D),
      Function.Injective xs → (∀ i, 0 < xs i 0) →
      SubexpCost (fun k => horizon (E.M_k k) (2^(r k)*H k)) (wordCost E ops xs))
    (R : OSHilbertReconstruction 2 (E.toContinuumSchwingerData.toEuclideanOSPackage isNonAbelianSU2))
    {Δ : ℝ} (hd : 0 < Δ) (hr : Δ * τ ≤ 2 * Real.log (1+a)) :
    ScheduleOneSidedRPDecay (E.toContinuumSchwingerData.toEuclideanOSPackage isNonAbelianSU2) Δ :=
  schedule_of_pins E n H r hτ ha hh hl hal ht hc R hd hr

example (E : EvenContinuumSchwingerData 2)
    (n H r : ℕ → ℕ) [∀ k, NeZero (n k*H k)] {τ a : ℝ}
    (hτ : 0 < τ) (ha : 0 < a) (hh : ∀ k, 2 ≤ H k)
    (hl : ∀ k, 2*E.M_k k = n k*H k)
    (hal : ∀ᶠ k in atTop, 2*((2^(r k)*H k : ℕ) : ℝ)*E.a_k k = τ)
    (ht : ∃ᶠ k in atTop, PinnedTest 0 (E.β_k k) (n k) (H k) (stepC (a^2/4^(r k))))
    (hs : ∀ O : E.Obs, ∀ c : ℝ, 1 < c → ∀ᶠ k in atTop, ∀ U,
      |E.latObs k O 0 U| ≤ c^(horizon (E.M_k k) (2^(r k)*H k)))
    (R : OSHilbertReconstruction 2 (E.toContinuumSchwingerData.toEuclideanOSPackage isNonAbelianSU2)) :
    0 < 2 * Real.log (1+a) / τ ∧
    ∀ (t : ℝ) (ψ : R.HilbertState), 0 ≤ t → inner ℝ R.vacuum ψ = 0 →
      ‖R.T t ψ‖ ≤ Real.exp (-(2 * Real.log (1+a) / τ) * t) * ‖ψ‖ :=
  gap_of_site E n H r hτ ha hh hl hal ht hs R

example (E : EvenContinuumSchwingerData 2)
    (n H r : ℕ → ℕ) [∀ k, NeZero (n k*H k)] {τ a : ℝ}
    (hτ : 0 < τ) (ha : 0 < a) (hh : ∀ k, 2 ≤ H k)
    (hl : ∀ k, 2*E.M_k k = n k*H k)
    (hal : ∀ᶠ k in atTop, 2*((2^(r k)*H k : ℕ) : ℝ)*E.a_k k = τ)
    (ht : ∃ᶠ k in atTop, PinnedTest 0 (E.β_k k) (n k) (H k) (stepC (a^2/4^(r k))))
    (hc : ∀ (p : ℕ) (ops : Fin p → E.Obs) (xs : Fin p → Spacetime4D),
      Function.Injective xs → (∀ i, 0 < xs i 0) →
      SubexpCost (fun k => horizon (E.M_k k) (2^(r k)*H k)) (wordCost E ops xs))
    (hr : E.Δ * τ ≤ 2 * Real.log (1+a))
    (hCompat : OSReflectRotateCompatible (E.toContinuumSchwingerData.toEuclideanOSPackage isNonAbelianSU2))
    (hReg : OSRegular (E.toContinuumSchwingerData.toEuclideanOSPackage isNonAbelianSU2))
    (lit : OpenLiteratureStatements) : ClayYangMillsSU2 :=
  conditional_su2 E n H r hτ ha hh hl hal ht hc hr hCompat hReg lit
