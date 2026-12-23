import Vendor.Whole.Dec23.TransferOperator.SliceKernel
import Vendor.Whole.Dec23.TransferOperator.KernelChain
import Vendor.Whole.Dec23.TransferOperator.SwapExpansion

/-!
# The time slab of the 4D Wilson lattice, link by link

The slab of `n` time steps over the slice `(ℤ/L)³` has the links `SLink n L` (the spatial links of the slices `0, …, n` and the
time links of the steps) and the cells `SCell n L`: at each step and site the three time plaquettes, and the three spatial
plaquettes of each of the two slices of the step, at half weight.

* `slabWeight_local`: for `β ≥ 0` the weights of the cells lie in `[e^{-2β}, 1]` and depend on the four links of the cell.
* `card_cells_le`: a cell shares a link with at most `40` cells.
* `level_cell`: the times of the links of a cell differ by at most one.
* `slab_integral`: `∫ a(U_0) b(U_n) ∏_cells weight` over all links is `chainZ` of the transfer kernel, that is, `n` steps of
  the transfer operator between `a` and `b`.

Why it is here: it puts `n` steps of the transfer operator in the form the swap bound needs, with a cell count that does not
depend on `L`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RH.TransferOperator

open MeasureTheory StatementsV3 Filter

/-! ## Links and cells -/

/-- The links of the slab: spatial links `(t, x, i)`, `t ≤ n`, and time links `(t, x)`, `t < n`. -/
abbrev SLink (n L : ℕ) : Type := (Fin (n + 1) × SliceSite L × Fin 3) ⊕ (Fin n × SliceSite L)

/-- The kinds of cells at a step and a site: a time plaquette in the direction `i`, or a spatial plaquette of the lower or
upper slice in one of the three planes. -/
abbrev Kind : Type := Fin 3 ⊕ (Bool × Fin 3)

/-- The cells of the slab. -/
abbrev SCell (n L : ℕ) : Type := Fin n × SliceSite L × Kind

/-- The first direction of a plane. -/
def pl1 : Fin 3 → Fin 3 := ![0, 0, 1]

/-- The second direction of a plane. -/
def pl2 : Fin 3 → Fin 3 := ![1, 2, 2]

variable {N n L : ℕ}

/-- The lower or upper slice of a step. -/
def endOf (t : Fin n) (b : Bool) : Fin (n + 1) := if b then t.succ else t.castSucc

/-- The four links of a cell, in the order of its holonomy. -/
def edge (p : SCell n L) (k : Fin 4) : SLink n L :=
  match p.2.2 with
  | Sum.inl i => (![Sum.inr (p.1, p.2.1), Sum.inl (p.1.succ, p.2.1, i), Sum.inr (p.1, sliceShift p.2.1 i),
      Sum.inl (p.1.castSucc, p.2.1, i)] : Fin 4 → SLink n L) k
  | Sum.inr (b, j) => (![Sum.inl (endOf p.1 b, p.2.1, pl1 j), Sum.inl (endOf p.1 b, sliceShift p.2.1 (pl1 j), pl2 j),
      Sum.inl (endOf p.1 b, sliceShift p.2.1 (pl2 j), pl1 j), Sum.inl (endOf p.1 b, p.2.1, pl2 j)] : Fin 4 → SLink n L) k

/-- The set of links of a cell. -/
def cellSites [NeZero L] (p : SCell n L) : Finset (SLink n L) := Finset.univ.image (edge p)

theorem edge_mem [NeZero L] (p : SCell n L) (k : Fin 4) : edge p k ∈ cellSites p :=
  Finset.mem_image_of_mem _ (Finset.mem_univ k)

/-- The time of a link. -/
def level : SLink n L → ℕ
  | Sum.inl a => a.1.val
  | Sum.inr a => a.1.val

theorem level_edge (p : SCell n L) (k : Fin 4) : p.1.val ≤ level (edge p k) ∧ level (edge p k) ≤ p.1.val + 1 := by
  obtain ⟨t, x, c⟩ := p
  rcases c with i | ⟨b, j⟩
  · fin_cases k <;> simp [edge, level]
  · have h : t.val ≤ (endOf t b).val ∧ (endOf t b).val ≤ t.val + 1 := by cases b <;> simp [endOf]
    fin_cases k <;> simpa [edge, level] using h

theorem level_cell [NeZero L] (p : SCell n L) : ∀ i ∈ cellSites p, ∀ j ∈ cellSites p, level j ≤ level i + 1 := by
  intro i hi j hj
  obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hi
  obtain ⟨m, -, rfl⟩ := Finset.mem_image.1 hj
  have h1 := level_edge p k
  have h2 := level_edge p m
  omega

/-! ## The count of neighbouring cells -/

/-- The direction of a link: `none` for a time link. -/
def dirLink : SLink n L → Option (Fin 3)
  | Sum.inl a => some a.2.2
  | Sum.inr _ => none

/-- The direction of the `k`-th link of a cell of the kind `c`. -/
def dirKind (c : Kind) (k : Fin 4) : Option (Fin 3) :=
  match c with
  | Sum.inl i => (![none, some i, none, some i] : Fin 4 → Option (Fin 3)) k
  | Sum.inr (_, j) => (![some (pl1 j), some (pl2 j), some (pl1 j), some (pl2 j)] : Fin 4 → Option (Fin 3)) k

theorem dirLink_edge (p : SCell n L) (k : Fin 4) : dirLink (edge p k) = dirKind p.2.2 k := by
  obtain ⟨t, x, c⟩ := p
  rcases c with i | ⟨b, j⟩ <;> fin_cases k <;> rfl

theorem card_dirKind (d : Option (Fin 3)) :
    (Finset.univ.filter fun a : Kind × Fin 4 => dirKind a.1 a.2 = d).card ≤ 10 := by
  revert d; decide

theorem sliceShift_injective (i : Fin 3) : Function.Injective fun x : SliceSite L => sliceShift x i :=
  fun _ _ h => add_right_cancel h

theorem endOf_injective (b : Bool) : Function.Injective fun t : Fin n => endOf t b := by
  cases b
  · exact Fin.castSucc_injective n
  · exact Fin.succ_injective n

/-- The step and the site of a cell are read off its kind and one of its links. -/
theorem edge_injective (c : Kind) (k : Fin 4) {t t' : Fin n} {x x' : SliceSite L}
    (h : edge (t, x, c) k = edge (t', x', c) k) : t = t' ∧ x = x' := by
  rcases c with i | ⟨b, j⟩
  · fin_cases k
    · have h' : (Sum.inr (t, x) : SLink n L) = Sum.inr (t', x') := h
      simpa using h'
    · have h' : (Sum.inl (t.succ, x, i) : SLink n L) = Sum.inl (t'.succ, x', i) := h
      simpa using h'
    · have h' : (Sum.inr (t, sliceShift x i) : SLink n L) = Sum.inr (t', sliceShift x' i) := h
      simp only [Sum.inr.injEq, Prod.mk.injEq] at h'
      exact ⟨h'.1, sliceShift_injective i h'.2⟩
    · have h' : (Sum.inl (t.castSucc, x, i) : SLink n L) = Sum.inl (t'.castSucc, x', i) := h
      simpa using h'
  · fin_cases k
    · have h' : (Sum.inl (endOf t b, x, pl1 j) : SLink n L) = Sum.inl (endOf t' b, x', pl1 j) := h
      simp only [Sum.inl.injEq, Prod.mk.injEq] at h'
      exact ⟨endOf_injective b h'.1, h'.2.1⟩
    · have h' : (Sum.inl (endOf t b, sliceShift x (pl1 j), pl2 j) : SLink n L) =
        Sum.inl (endOf t' b, sliceShift x' (pl1 j), pl2 j) := h
      simp only [Sum.inl.injEq, Prod.mk.injEq] at h'
      exact ⟨endOf_injective b h'.1, sliceShift_injective _ h'.2.1⟩
    · have h' : (Sum.inl (endOf t b, sliceShift x (pl2 j), pl1 j) : SLink n L) =
        Sum.inl (endOf t' b, sliceShift x' (pl2 j), pl1 j) := h
      simp only [Sum.inl.injEq, Prod.mk.injEq] at h'
      exact ⟨endOf_injective b h'.1, sliceShift_injective _ h'.2.1⟩
    · have h' : (Sum.inl (endOf t b, x, pl2 j) : SLink n L) = Sum.inl (endOf t' b, x', pl2 j) := h
      simp only [Sum.inl.injEq, Prod.mk.injEq] at h'
      exact ⟨endOf_injective b h'.1, h'.2.1⟩

variable [NeZero L]

instance instDecidableMemCell (e : SLink n L) : DecidablePred fun p : SCell n L => e ∈ cellSites p :=
  fun p => Finset.decidableMem e (cellSites p)

/-- At most `10` cells contain a given link. -/
theorem card_cells_link (e : SLink n L) : (Finset.univ.filter fun p : SCell n L => e ∈ cellSites p).card ≤ 10 := by
  classical
  have h : (Finset.univ.filter fun p : SCell n L => e ∈ cellSites p) ⊆
      (Finset.univ.filter fun a : Kind × Fin 4 => dirKind a.1 a.2 = dirLink e).biUnion fun a =>
        Finset.univ.filter fun p : SCell n L => p.2.2 = a.1 ∧ edge p a.2 = e := by
    intro p hp
    obtain ⟨k, -, hk⟩ := Finset.mem_image.1 (Finset.mem_filter.1 hp).2
    refine Finset.mem_biUnion.2 ⟨(p.2.2, k), Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩,
      Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl, hk⟩⟩
    rw [← hk, dirLink_edge]
  refine (Finset.card_le_card h).trans ((Finset.card_biUnion_le_card_mul _ _ 1 fun a _ => ?_).trans
    (by simpa using card_dirKind (dirLink e)))
  refine Finset.card_le_one.2 fun p hp q hq => ?_
  obtain ⟨-, h1, h2⟩ := Finset.mem_filter.1 hp
  obtain ⟨-, h3, h4⟩ := Finset.mem_filter.1 hq
  obtain ⟨t, x, c⟩ := p
  obtain ⟨t', x', c'⟩ := q
  simp only at h1 h3
  subst h1
  subst h3
  obtain ⟨rfl, rfl⟩ := edge_injective _ _ (h2.trans h4.symm)
  rfl

/-- **A cell shares a link with at most `40` cells.** -/
theorem card_cells_le (q : SCell n L) :
    (Finset.univ.filter fun p : SCell n L => (cellSites p ∩ cellSites q).Nonempty).card ≤ 40 := by
  classical
  have h : (Finset.univ.filter fun p : SCell n L => (cellSites p ∩ cellSites q).Nonempty) ⊆
      (Finset.univ : Finset (Fin 4)).biUnion fun k => Finset.univ.filter fun p : SCell n L => edge q k ∈ cellSites p := by
    intro p hp
    obtain ⟨e, he⟩ := (Finset.mem_filter.1 hp).2
    obtain ⟨he1, he2⟩ := Finset.mem_inter.1 he
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 he2
    exact Finset.mem_biUnion.2 ⟨k, Finset.mem_univ k, Finset.mem_filter.2 ⟨Finset.mem_univ p, he1⟩⟩
  exact (Finset.card_le_card h).trans ((Finset.card_biUnion_le_card_mul _ _ 10 fun k _ => card_cells_link (edge q k)).trans (by simp))

/-! ## The weights -/

/-- The holonomy of a cell. -/
def hol (p : SCell n L) (x : SLink n L → SUN N) : SUN N :=
  x (edge p 0) * x (edge p 1) * (x (edge p 2))⁻¹ * (x (edge p 3))⁻¹

/-- The coupling of a cell: `β` for a time plaquette, `β/2` for a spatial plaquette of one end of a step. -/
noncomputable def coup (β : ℝ) : Kind → ℝ
  | Sum.inl _ => β
  | Sum.inr _ => β / 2

/-- The weight of a cell. -/
noncomputable def slabWeight (N : ℕ) (β : ℝ) (p : SCell n L) (x : SLink n L → SUN N) : ℝ :=
  Real.exp (-(coup β p.2.2 * plaq N (hol p x)))

theorem plaq_le_two (N : ℕ) (g : SUN N) : plaq N g ≤ 2 := by
  have h := (abs_le.1 (abs_re_trace_le g)).1
  have : -1 ≤ (Matrix.trace (g : Matrix (Fin N) (Fin N) ℂ)).re / (N : ℝ) := by
    rcases (Nat.cast_nonneg (α := ℝ) N).eq_or_lt with h0 | h0
    · rw [← h0, div_zero]; norm_num
    · rw [le_div_iff₀ h0]; linarith
  unfold plaq
  linarith

theorem continuous_slabWeight (β : ℝ) (p : SCell n L) : Continuous (slabWeight N β p) := by
  unfold slabWeight hol
  exact Real.continuous_exp.comp (continuous_const.mul ((continuous_plaq N).comp (by fun_prop))).neg

theorem slabWeight_local (N : ℕ) {β : ℝ} (hβ : 0 ≤ β) :
    LocalWeight (cellSites (n := n) (L := L)) (slabWeight N β) (Real.exp (-(2 * β))) where
  meas p := (continuous_slabWeight β p).measurable
  dep p x y h := by
    unfold slabWeight hol
    rw [h _ (edge_mem p 0), h _ (edge_mem p 1), h _ (edge_mem p 2), h _ (edge_mem p 3)]
  pos := Real.exp_pos _
  lo p x := by
    have h1 : coup β p.2.2 ≤ β := by rcases p.2.2 with i | a <;> simp only [coup] <;> linarith
    have h0 : 0 ≤ coup β p.2.2 := by rcases p.2.2 with i | a <;> simp only [coup] <;> linarith
    refine Real.exp_le_exp.2 (neg_le_neg ?_)
    nlinarith [plaq_le_two N (hol p x), plaq_nonneg N (hol p x)]
  hi p x := by
    have h0 : 0 ≤ coup β p.2.2 := by rcases p.2.2 with i | a <;> simp only [coup] <;> linarith
    exact Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg h0 (plaq_nonneg N _)))

/-! ## The slab in slices -/

/-- The slice at the time `t`. -/
def slabSlice (x : SLink n L → SUN N) (t : Fin (n + 1)) : SliceConfig N L := fun y i => x (Sum.inl (t, y, i))

/-- The time links of the step `t`. -/
def slabRung (x : SLink n L → SUN N) (t : Fin n) : SliceGauge N L := fun y => x (Sum.inr (t, y))

theorem sum_planes (f : Fin 3 → Fin 3 → ℝ) :
    ∑ i : Fin 3, ∑ j ∈ Finset.univ.filter (fun j : Fin 3 => i < j), f i j = ∑ j : Fin 3, f (pl1 j) (pl2 j) := by
  simp only [Finset.sum_filter, Fin.sum_univ_three]
  simp [pl1, pl2]

theorem prod_slabWeight (β : ℝ) (x : SLink n L → SUN N) :
    ∏ p, slabWeight N β p x = ∏ t : Fin n, (Real.exp (-(β / 2 * sliceAction (slabSlice x t.castSucc))) *
      Real.exp (-(β * timeAction (slabSlice x t.castSucc) (slabRung x t) (slabSlice x t.succ))) *
        Real.exp (-(β / 2 * sliceAction (slabSlice x t.succ)))) := by
  rw [Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun t _ => ?_
  have hS : ∀ b : Bool, sliceAction (slabSlice x (endOf t b)) =
      ∑ y : SliceSite L, ∑ j : Fin 3, plaq N (hol (t, y, Sum.inr (b, j)) x) := fun b =>
    Finset.sum_congr rfl fun y _ => sum_planes fun i j => plaq N (slicePlaquette (slabSlice x (endOf t b)) y i j)
  have hT : timeAction (slabSlice x t.castSucc) (slabRung x t) (slabSlice x t.succ) =
      ∑ y : SliceSite L, ∑ i : Fin 3, plaq N (hol (t, y, Sum.inl i) x) := rfl
  have h0 : sliceAction (slabSlice x t.castSucc) = _ := hS false
  have h1 : sliceAction (slabSlice x t.succ) = _ := hS true
  rw [h0, h1, hT, ← Real.exp_add, ← Real.exp_add]
  unfold slabWeight
  rw [← Real.exp_sum]
  refine congrArg Real.exp ?_
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_bool, coup, Finset.sum_neg_distrib,
    ← Finset.mul_sum, Finset.sum_add_distrib]
  ring

/-! ## Integration over the links -/

/-- Currying a function on a product of finite types preserves product measure. -/
theorem measurePreserving_curry {ι κ α : Type*} [Fintype ι] [Fintype κ] [MeasurableSpace α] (ν : Measure α)
    [IsProbabilityMeasure ν] :
    MeasurePreserving (MeasurableEquiv.curry ι κ α) (Measure.pi fun _ : ι × κ => ν)
      (Measure.pi fun _ : ι => Measure.pi fun _ : κ => ν) := by
  refine MeasurePreserving.symm (MeasurableEquiv.curry ι κ α).symm ⟨(MeasurableEquiv.curry ι κ α).symm.measurable, ?_⟩
  refine (Measure.pi_eq fun s hs => ?_).symm
  rw [MeasurableEquiv.map_apply]
  have h : (MeasurableEquiv.curry ι κ α).symm ⁻¹' Set.univ.pi s = Set.univ.pi fun i => Set.univ.pi fun k => s (i, k) := by
    ext f
    simp only [Set.mem_preimage, Set.mem_univ_pi]
    exact ⟨fun hf i k => hf (i, k), fun hf p => hf p.1 p.2⟩
  rw [h, Measure.pi_pi]
  simp only [Measure.pi_pi]
  rw [← Fintype.prod_prod_type']

/-- The links of the slab as its slices and its rungs. -/
noncomputable def slabCut (N n L : ℕ) [NeZero L] :
    (SLink n L → SUN N) ≃ᵐ (Fin (n + 1) → SliceConfig N L) × (Fin n → SliceGauge N L) :=
  (MeasurableEquiv.sumPiEquivProdPi fun _ : SLink n L => SUN N).trans
    (MeasurableEquiv.prodCongr
      ((MeasurableEquiv.curry (Fin (n + 1)) (SliceSite L × Fin 3) (SUN N)).trans
        (MeasurableEquiv.piCongrRight fun _ => MeasurableEquiv.curry (SliceSite L) (Fin 3) (SUN N)))
      (MeasurableEquiv.curry (Fin n) (SliceSite L) (SUN N)))

theorem slabCut_fst (x : SLink n L → SUN N) (t : Fin (n + 1)) : (slabCut N n L x).1 t = slabSlice x t := rfl

theorem slabCut_snd (x : SLink n L → SUN N) (t : Fin n) : (slabCut N n L x).2 t = slabRung x t := rfl

theorem measurePreserving_slabCut (N n L : ℕ) [NeZero L] :
    MeasurePreserving (slabCut N n L) (Measure.pi fun _ : SLink n L => sunHaar N)
      ((Measure.pi fun _ : Fin (n + 1) => sliceHaar N L).prod (Measure.pi fun _ : Fin n => gaugeHaar N L)) := by
  have h1 := measurePreserving_sumPiEquivProdPi fun _ : SLink n L => sunHaar N
  have h2 : MeasurePreserving (MeasurableEquiv.piCongrRight fun _ : Fin (n + 1) =>
      MeasurableEquiv.curry (SliceSite L) (Fin 3) (SUN N))
      (Measure.pi fun _ => Measure.pi fun _ : SliceSite L × Fin 3 => sunHaar N)
      (Measure.pi fun _ => sliceHaar N L) := measurePreserving_pi _ _ fun _ => measurePreserving_curry (sunHaar N)
  have h3 := h2.comp (measurePreserving_curry (ι := Fin (n + 1)) (κ := SliceSite L × Fin 3) (sunHaar N))
  have h4 := measurePreserving_curry (ι := Fin n) (κ := SliceSite L) (sunHaar N)
  exact (h3.prod h4).comp h1

/-- **`n` steps of the transfer operator as an integral over the links of the slab.** -/
theorem slab_integral (β : ℝ) (a b : C(SliceConfig N L, ℝ)) :
    ∫ x, a (slabSlice x 0) * b (slabSlice x (Fin.last n)) * ∏ p, slabWeight N β p x ∂(Measure.pi fun _ : SLink n L => sunHaar N) =
      chainZ (sliceHaar N L) (transferKernel N L β) n a b := by
  let F : (Fin (n + 1) → SliceConfig N L) × (Fin n → SliceGauge N L) → ℝ := fun q =>
    a (q.1 0) * b (q.1 (Fin.last n)) * ∏ t : Fin n, (Real.exp (-(β / 2 * sliceAction (q.1 t.castSucc))) *
      Real.exp (-(β * timeAction (q.1 t.castSucc) (q.2 t) (q.1 t.succ))) * Real.exp (-(β / 2 * sliceAction (q.1 t.succ))))
  have h1 : ∫ x, a (slabSlice x 0) * b (slabSlice x (Fin.last n)) * ∏ p, slabWeight N β p x
      ∂(Measure.pi fun _ : SLink n L => sunHaar N) =
      ∫ q, F q ∂((Measure.pi fun _ : Fin (n + 1) => sliceHaar N L).prod (Measure.pi fun _ : Fin n => gaugeHaar N L)) := by
    rw [← (measurePreserving_slabCut N n L).integral_comp' (f := slabCut N n L)]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only
    rw [prod_slabWeight]
    rfl
  have hc : Continuous F := by
    refine ((a.continuous.comp (by fun_prop)).mul (b.continuous.comp (by fun_prop))).mul (continuous_finsetProd _ fun t _ => ?_)
    refine Continuous.mul (Continuous.mul ?_ ?_) ?_
    · exact Real.continuous_exp.comp (continuous_const.mul (continuous_sliceAction.comp (by fun_prop))).neg
    · exact (continuous_linkIntegrand β).comp
        (f := fun q : (Fin (n + 1) → SliceConfig N L) × (Fin n → SliceGauge N L) => ((q.1 t.castSucc, q.1 t.succ), q.2 t))
        (by fun_prop)
    · exact Real.continuous_exp.comp (continuous_const.mul (continuous_sliceAction.comp (by fun_prop))).neg
  rw [h1, integral_prod _ (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
  unfold chainZ
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  show ∫ W, F (u, W) ∂(Measure.pi fun _ : Fin n => gaugeHaar N L) = _
  simp only [F]
  rw [integral_const_mul]
  congr 1
  rw [integral_fintype_prod_eq_prod (f := fun (t : Fin n) (W : SliceGauge N L) =>
    Real.exp (-(β / 2 * sliceAction (u t.castSucc))) * Real.exp (-(β * timeAction (u t.castSucc) W (u t.succ))) *
      Real.exp (-(β / 2 * sliceAction (u t.succ))))]
  refine Finset.prod_congr rfl fun t _ => ?_
  rw [integral_mul_const, integral_const_mul, transferKernel_apply]
  rfl

end RH.TransferOperator
