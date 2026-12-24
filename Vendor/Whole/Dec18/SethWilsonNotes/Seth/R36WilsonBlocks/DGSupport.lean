import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R36WilsonBlocks.DGMatch

-- PORT: the next two options are the build options of the source project (its lakefile).
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Filter StatementsV3 YMSpec YMCentre.Reflection YMCentre.OSGapConverter YMCentre.OSGapSchedule
noncomputable section
namespace R35.Block.Reflected

/-- If a stencil fits inside the indicated physical time band, every
link it uses has a representative in the required discrete time band. -/
private theorem stencil_in {L : ℕ} {x : Spacetime4D} {a : ℝ} {R b : ℕ}
    (ha : 0 < a) (hl : ((R:ℝ)+1)*a ≤ x 0) (hu : x 0 + (R:ℝ)*a < (b:ℝ)*a)
    {z : LatticeSite L} (hz : WithinLatticeStencil R (continuumToLattice L a x) z) :
    ∃ p : ℕ, p < b ∧ z 0 = (p : ZMod L) := by
  obtain ⟨δ, hδ, rfl⟩ := hz
  let n : ℤ := Int.floor (x 0/a)
  have hn : (R:ℤ)+1 ≤ n :=
    Int.le_floor.mpr (by rw [le_div_iff₀ ha]; push_cast; exact hl)
  have hm : n + (R:ℤ) < (b:ℤ) := by
    rw [← lt_sub_iff_add_lt, Int.floor_lt, div_lt_iff₀ ha]
    push_cast
    rw [sub_mul]
    linarith
  obtain ⟨hd, he⟩ := abs_le.mp (hδ 0)
  let p := (n + δ 0).toNat
  have hq : (p:ℤ) = n + δ 0 := Int.toNat_of_nonneg (by omega)
  refine ⟨p, by omega, ?_⟩
  change ((n : ZMod L) + (δ 0 : ZMod L)) = (p : ZMod L)
  rw [← Int.cast_add, ← hq, Int.cast_natCast]

/-- Every fixed finite positive-time word fits in a fixed number of physical
steps. The discrete stencil may grow because its physical radius vanishes. -/
theorem grid_support (E : EvenContinuumSchwingerData 2)
    {r : ℕ} (ops : Fin r → E.Obs) (xs : Fin r → Spacetime4D)
    (hp : ∀ i, 0 < xs i 0) (W : ℕ → ℕ) {τ : ℝ} (hτ : 0 < τ)
    (hal : ∀ᶠ k in atTop, 2*(W k : ℝ)*E.a_k k = τ) :
    ∃ S : ℕ, ∀ᶠ k in atTop, InTimes 0 (fun p => p < S*W k) (gramProbe E k ops xs) := by
  have hm : ∀ᶠ S : ℕ in atTop, ∀ i, xs i 0 + 1 < (S:ℝ)*(τ/2) := by
    apply eventually_all.mpr
    intro i
    exact (tendsto_natCast_atTop_atTop.atTop_mul_const
      (by positivity : 0 < τ/2)).eventually (eventually_gt_atTop _)
  obtain ⟨S,hS⟩ := hm.exists
  have hb : ∀ᶠ k in atTop, ∀ i, ((E.stencilRadius k (ops i):ℝ)+1)*E.a_k k ≤ xs i 0 ∧
      xs i 0 + (E.stencilRadius k (ops i):ℝ)*E.a_k k < ((S * W k : ℕ):ℝ)*E.a_k k := by
    apply eventually_all.mpr
    intro i
    have hv := E.stencil_phys_zero (ops i)
    have hl := (hv.add E.a_tendsto_zero).eventually (gt_mem_nhds
      (by linarith [hp i] : (0:ℝ)+0 < xs i 0))
    filter_upwards [hal, hl, hv.eventually (gt_mem_nhds zero_lt_one)] with k hk hlo hr
    refine ⟨by rw [add_one_mul]; exact hlo.le, ?_⟩
    rw [Nat.cast_mul, mul_assoc, show (W k:ℝ)*E.a_k k = τ/2 by linarith only [hk]]
    exact (add_lt_add_right hr _).trans (hS i)
  refine ⟨S, ?_⟩
  filter_upwards [hb] with k hk
  intro X Y hag
  change (∏ i : Fin r, E.latObs k (ops i)
    (continuumToLattice (2*E.M_k k) (E.a_k k) (xs i)) X) =
    ∏ i : Fin r, E.latObs k (ops i) (continuumToLattice (2*E.M_k k) (E.a_k k) (xs i)) Y
  refine Finset.prod_congr rfl ?_
  intro i _
  apply E.latObs_local k (ops i) _ X Y
  intro z μ hz
  obtain ⟨p, hlt, he⟩ := stencil_in (E.a_pos k) (hk i).1 (hk i).2 hz
  exact congrFun (hag z p hlt he) μ

end R35.Block.Reflected
