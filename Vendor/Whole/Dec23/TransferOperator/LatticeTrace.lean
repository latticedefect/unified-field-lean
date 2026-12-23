import Vendor.Whole.Dec23.TransferOperator.SliceKernel
import Vendor.Whole.Dec23.TransferOperator.KernelTrace

/-!
# The partition function of the 4D Wilson lattice is the trace of the transfer operator

* `slices`: a configuration of the 4D lattice is its time links and its slices, a measurable equivalence, and it
  preserves product Haar measure (`measurePreserving_slices`).
* `wilsonAction_slices`: the Wilson action is `β ∑_t (sliceAction U_t + timeAction U_t W_t U_{t+1})`.
* `partition_eq_cyclic`: `wilsonPartitionFunction N L β = ∫ ∏_{t ∈ ℤ/L} K(U_t, U_{t+1})`, `K` the transfer kernel.
* `transfer N L β`: the time transfer operator on the real `L²` of a slice; symmetric (`transfer_symm`) and compact
  (`transfer_compact`).
* `transfer_spectrum`: for `L ≥ 2`, a countable Hilbert basis of eigenvectors of `transfer N L β` with eigenvalues `λ_i`
  has `∑ λ_i ^ L = wilsonPartitionFunction N L β`.

Why it is here: it makes `transfer` the transfer operator of the 4D lattice of `Statements.lean`, so a bound on its
spectral ratio, uniform in `L`, is the lattice mass gap at the coupling `β`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RH.TransferOperator

open MeasureTheory StatementsV3

/-! ## A function on the lattice as a function of time and space -/

section split

variable {L : ℕ} [NeZero L] {α : Type*} [MeasurableSpace α]

/-- A function on `(ℤ/L)⁴` as a function of the time and the slice site. -/
def splitTime (L : ℕ) (α : Type*) [MeasurableSpace α] : (LatticeSite L → α) ≃ᵐ (ZMod L → SliceSite L → α) where
  toFun f t x := f (Fin.cons t x)
  invFun f y := f (y 0) (Fin.tail y)
  left_inv f := by funext y; simp only [Fin.cons_self_tail]
  right_inv f := by funext t x; simp only [Fin.cons_zero, Fin.tail_cons]
  measurable_toFun := measurable_pi_lambda _ fun t => measurable_pi_lambda _ fun x => measurable_pi_apply _
  measurable_invFun := by
    refine measurable_pi_lambda _ fun y => ?_
    exact (measurable_pi_apply (Fin.tail y : SliceSite L)).comp (measurable_pi_apply (y 0))

theorem splitTime_symm_apply (f : ZMod L → SliceSite L → α) (y : LatticeSite L) :
    (splitTime L α).symm f y = f (y 0) (Fin.tail y) := rfl

theorem measurePreserving_splitTime (ν : Measure α) [IsProbabilityMeasure ν] :
    MeasurePreserving (splitTime L α) (Measure.pi fun _ => ν) (Measure.pi fun _ => Measure.pi fun _ => ν) := by
  refine MeasurePreserving.symm (splitTime L α).symm ⟨(splitTime L α).symm.measurable, ?_⟩
  refine (Measure.pi_eq fun s hs => ?_).symm
  rw [MeasurableEquiv.map_apply]
  have h : (splitTime L α).symm ⁻¹' Set.univ.pi s =
      Set.univ.pi fun t => Set.univ.pi fun x => s (Fin.cons t x) := by
    ext f
    simp only [Set.mem_preimage, Set.mem_univ_pi]
    constructor
    · intro hf t x
      have := hf (Fin.cons t x)
      rwa [splitTime_symm_apply, Fin.cons_zero, Fin.tail_cons] at this
    · intro hf y
      have := hf (y 0) (Fin.tail y)
      rw [Fin.cons_self_tail] at this
      rwa [splitTime_symm_apply]
  rw [h, Measure.pi_pi]
  simp only [Measure.pi_pi]
  rw [← Fintype.prod_prod_type']
  exact Fintype.prod_equiv (Fin.consEquiv fun _ : Fin 4 => ZMod L) _ _ fun p => rfl

end split

/-! ## A configuration as its slices -/

variable {N L : ℕ} [NeZero L]

/-- The time links and the slices of a configuration. -/
noncomputable def slices (N L : ℕ) [NeZero L] :
    LatticeConfig N L ≃ᵐ (ZMod L → SliceGauge N L) × (ZMod L → SliceConfig N L) :=
  ((MeasurableEquiv.piCongrRight fun _ : LatticeSite L => MeasurableEquiv.piFinSuccAbove (fun _ : Fin 4 => SUN N) 0).trans
    (MeasurableEquiv.arrowProdEquivProdArrow (SUN N) (Fin 3 → SUN N) (LatticeSite L))).trans
    (MeasurableEquiv.prodCongr (splitTime L (SUN N)) (splitTime L (Fin 3 → SUN N)))

theorem slices_fst (U : LatticeConfig N L) (t : ZMod L) (x : SliceSite L) :
    (slices N L U).1 t x = U (Fin.cons t x) 0 := rfl

theorem slices_snd (U : LatticeConfig N L) (t : ZMod L) (x : SliceSite L) (i : Fin 3) :
    (slices N L U).2 t x i = U (Fin.cons t x) i.succ := rfl

/-- **Cutting the lattice into slices preserves product Haar measure.** -/
theorem measurePreserving_slices (N L : ℕ) [NeZero L] :
    MeasurePreserving (slices N L) (latticeHaar N L)
      ((Measure.pi fun _ : ZMod L => gaugeHaar N L).prod (Measure.pi fun _ : ZMod L => sliceHaar N L)) := by
  have h1 : MeasurePreserving
      (MeasurableEquiv.piCongrRight fun _ : LatticeSite L => MeasurableEquiv.piFinSuccAbove (fun _ : Fin 4 => SUN N) 0)
      (latticeHaar N L)
      (Measure.pi fun _ : LatticeSite L => (sunHaar N).prod (Measure.pi fun _ : Fin 3 => sunHaar N)) :=
    measurePreserving_pi _ _ fun _ => measurePreserving_piFinSuccAbove (fun _ : Fin 4 => sunHaar N) 0
  have h2 := measurePreserving_arrowProdEquivProdArrow (SUN N) (Fin 3 → SUN N) (LatticeSite L)
    (fun _ => sunHaar N) (fun _ => Measure.pi fun _ : Fin 3 => sunHaar N)
  have h3 := (measurePreserving_splitTime (L := L) (sunHaar N)).prod
    (measurePreserving_splitTime (L := L) (Measure.pi fun _ : Fin 3 => sunHaar N))
  exact (h3.comp h2).comp h1

/-! ## The action -/

theorem latticeShift_zero (t : ZMod L) (x : SliceSite L) :
    latticeShift (Fin.cons t x : LatticeSite L) 0 = Fin.cons (t + 1) x := by
  funext k
  refine Fin.cases ?_ (fun j => ?_) k
  · simp [latticeShift]
  · simp [latticeShift, Fin.succ_ne_zero]

theorem latticeShift_succ (t : ZMod L) (x : SliceSite L) (i : Fin 3) :
    latticeShift (Fin.cons t x : LatticeSite L) i.succ = Fin.cons t (sliceShift x i) := by
  funext k
  refine Fin.cases ?_ (fun j => ?_) k
  · simp [latticeShift, (Fin.succ_ne_zero i).symm]
  · simp [latticeShift, sliceShift, Pi.single_apply]

theorem density_slices (U : LatticeConfig N L) (t : ZMod L) (x : SliceSite L) :
    localWilsonDensity N L U (Fin.cons t x) =
      (∑ i : Fin 3, plaq N (timePlaquette ((slices N L U).2 t) ((slices N L U).1 t) ((slices N L U).2 (t + 1)) x i)) +
        ∑ i : Fin 3, ∑ j ∈ Finset.univ.filter (fun j : Fin 3 => i < j), plaq N (slicePlaquette ((slices N L U).2 t) x i j) := by
  have hT : ∀ i : Fin 3, plaquetteHolonomy U (Fin.cons t x) 0 i.succ =
      timePlaquette ((slices N L U).2 t) ((slices N L U).1 t) ((slices N L U).2 (t + 1)) x i := fun i => by
    simp only [plaquetteHolonomy, timePlaquette, slices_fst, slices_snd, latticeShift_zero, latticeShift_succ]
  have hS : ∀ i j : Fin 3, plaquetteHolonomy U (Fin.cons t x) i.succ j.succ =
      slicePlaquette ((slices N L U).2 t) x i j := fun i j => by
    simp only [plaquetteHolonomy, slicePlaquette, slices_snd, latticeShift_succ]
  unfold localWilsonDensity
  rw [Fin.sum_univ_succ (n := 3)]
  refine congrArg₂ (· + ·) ?_ ?_
  · rw [Finset.sum_filter, Fin.sum_univ_succ (n := 3)]
    simp only [lt_irrefl, if_false, zero_add, Fin.succ_pos, if_true]
    exact Finset.sum_congr rfl fun i _ => by rw [hT i]; rfl
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_filter, Finset.sum_filter, Fin.sum_univ_succ (n := 3)]
    simp only [Fin.not_lt_zero, if_false, zero_add, Fin.succ_lt_succ_iff]
    exact Finset.sum_congr rfl fun j _ => by rw [hS i j]; rfl

/-- **The Wilson action in slices.** -/
theorem wilsonAction_slices (β : ℝ) (U : LatticeConfig N L) :
    wilsonAction N L β U = β * ∑ t : ZMod L, (sliceAction ((slices N L U).2 t) +
      timeAction ((slices N L U).2 t) ((slices N L U).1 t) ((slices N L U).2 (t + 1))) := by
  unfold wilsonAction
  congr 1
  rw [← Fintype.sum_equiv (Fin.consEquiv fun _ : Fin 4 => ZMod L)
    (fun p => localWilsonDensity N L U (Fin.cons p.1 p.2)) _ fun p => rfl, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun t _ => ?_
  simp only [density_slices, Finset.sum_add_distrib]
  rw [add_comm]
  rfl

/-! ## The partition function -/

/-- **The partition function of the 4D Wilson lattice is the cyclic integral of the transfer kernel.** -/
theorem partition_eq_cyclic (N L : ℕ) [NeZero L] (β : ℝ) :
    wilsonPartitionFunction N L β = cyclic (sliceHaar N L) (transferKernel N L β) L := by
  let F : (ZMod L → SliceGauge N L) × (ZMod L → SliceConfig N L) → ℝ := fun p =>
    Real.exp (-(β * ∑ t : ZMod L, (sliceAction (p.2 t) + timeAction (p.2 t) (p.1 t) (p.2 (t + 1)))))
  have h1 : wilsonPartitionFunction N L β =
      ∫ p, F p ∂((Measure.pi fun _ : ZMod L => gaugeHaar N L).prod (Measure.pi fun _ : ZMod L => sliceHaar N L)) := by
    rw [← (measurePreserving_slices N L).integral_comp' (f := slices N L)]
    unfold wilsonPartitionFunction
    refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
    simp only [F, wilsonAction_slices]
  have hc : Continuous F := by
    refine Real.continuous_exp.comp (continuous_const.mul (continuous_finsetSum _ fun t _ => ?_)).neg
    refine (continuous_sliceAction.comp (by fun_prop)).add ?_
    exact continuous_timeAction.comp
      (f := fun p : (ZMod L → SliceGauge N L) × (ZMod L → SliceConfig N L) => ((p.2 t, p.2 (t + 1)), p.1 t)) (by fun_prop)
  rw [h1, integral_prod_symm _ (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
  unfold cyclic
  refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
  show ∫ W, F (W, U) ∂(Measure.pi fun _ : ZMod L => gaugeHaar N L) = ∏ t, transferKernel N L β (U t, U (t + 1))
  have hF : ∀ W : ZMod L → SliceGauge N L, F (W, U) =
      (∏ t, Real.exp (-(β * sliceAction (U t)))) * ∏ t, Real.exp (-(β * timeAction (U t) (W t) (U (t + 1)))) := fun W => by
    rw [← Real.exp_sum, ← Real.exp_sum, ← Real.exp_add]
    refine congrArg Real.exp ?_
    show -(β * ∑ t : ZMod L, (sliceAction (U t) + timeAction (U t) (W t) (U (t + 1)))) = _
    rw [Finset.sum_add_distrib, Finset.sum_neg_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    ring
  simp only [hF]
  rw [integral_const_mul, integral_fintype_prod_eq_prod
    (f := fun t (W : SliceGauge N L) => Real.exp (-(β * timeAction (U t) W (U (t + 1)))))]
  have hsq : ∏ t, Real.exp (-(β * sliceAction (U t))) =
      (∏ t, Real.exp (-(β / 2 * sliceAction (U t)))) * ∏ t, Real.exp (-(β / 2 * sliceAction (U (t + 1)))) := by
    have hr : ∏ t, Real.exp (-(β / 2 * sliceAction (U (t + 1)))) = ∏ t, Real.exp (-(β / 2 * sliceAction (U t))) :=
      Equiv.prod_comp (Equiv.addRight (1 : ZMod L)) fun t => Real.exp (-(β / 2 * sliceAction (U t)))
    rw [hr, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun t _ => ?_
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hsq, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun t _ => ?_
  rw [transferKernel_apply]
  unfold linkKernel
  ring

/-! ## The operator -/

/-- **The time transfer operator of the 4D Wilson lattice**, on the real `L²` of the spatial links of a slice. -/
noncomputable def transfer (N L : ℕ) [NeZero L] (β : ℝ) : L2 (sliceHaar N L) →L[ℝ] L2 (sliceHaar N L) :=
  kerOp (sliceHaar N L) (transferKernel N L β)

/-- **The transfer operator is symmetric.** -/
theorem transfer_symm (N L : ℕ) [NeZero L] (β : ℝ) :
    ((transfer N L β : L2 (sliceHaar N L) →L[ℝ] L2 (sliceHaar N L)) :
      L2 (sliceHaar N L) →ₗ[ℝ] L2 (sliceHaar N L)).IsSymmetric :=
  kerOp_symm _ (transferKernel_symm β)

/-- **The transfer operator is compact.** -/
theorem transfer_compact (N L : ℕ) [NeZero L] (β : ℝ) : IsCompactOperator (transfer N L β) := kerOp_compact _ _

/-- **The spectrum of the transfer operator computes the 4D partition function.** For `L ≥ 2` there is a countable
Hilbert basis of eigenvectors, `transfer e_i = λ_i e_i`, with `∑ λ_i ^ L = wilsonPartitionFunction N L β`. -/
theorem transfer_spectrum (N L : ℕ) [NeZero L] (hL : 2 ≤ L) (β : ℝ) :
    ∃ (ι : Type) (_ : Countable ι) (e : HilbertBasis ι ℝ (L2 (sliceHaar N L))) (lam : ι → ℝ),
      (∀ i, transfer N L β (e i) = lam i • e i) ∧ HasSum (fun i => lam i ^ L) (wilsonPartitionFunction N L β) := by
  obtain ⟨ι, hι, e, lam, he, hs⟩ := hasSum_eigenvalues (sliceHaar N L) (K := transferKernel N L β) (transferKernel_symm β)
  refine ⟨ι, hι, e, lam, he, ?_⟩
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hL
  rw [partition_eq_cyclic]
  exact hs n

end RH.TransferOperator
