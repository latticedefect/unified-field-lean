import Vendor.Whole.Jan01.CrystalStep.Flat
import Vendor.Whole.Jan01.CrystalStep.Traces

/-!
# The quantum step of the smallest crystal, and its traces as integrals over layers

* **`stepT b`**: one step forward and one step back. The kernel between the links `U` and `U'` of two layers: the weight `e^{−b st}` of the faces to the next layer and back, integrated over that layer, and
  averaged over the changes of axes there. `stepT_symm`, `stepT_nonneg`.
* `Kap m`, `SS k`: `m + 1` such steps closed into a circle, up to a turn of the first link by the centre, `k` times: the fields and their cost.
* **`trace_eq`**: the trace of the power `m + 1`, with the turn in it, is `∫ e^{−b SS k}`.
* **`SS_zero`**: with `k = 0` the cost is zero exactly on the changes of axes of nine fields; with `k ≠ 0` it is never zero (`SS_pos`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.CrystalStep

open MeasureTheory StatementsV3 Real Filter Topology RH.TransferOperator RH.OneBox

abbrev hQ (κ : Type) [Fintype κ] : Measure (κ → SUN 3) := Measure.pi fun _ : κ => sunHaar 3

/-! ## Continuity and measure -/

theorem continuous_ent : Continuous ent := continuous_subtype_val

theorem continuous_nsq : Continuous nsq := by unfold nsq; fun_prop

theorem continuous_ta (i : Fin 4) : Continuous (ta i) := by unfold ta; fun_prop

theorem continuous_ex (i : Fin 4) : Continuous fun u : Q3 => ex u i := by
  refine Fin.cases ?_ (fun j => ?_) i
  · exact continuous_const
  · exact continuous_apply j

theorem continuous_sQ : Continuous fun p : Q3 × Q3 => sQ p.1 p.2 := by
  have h1 := fun i => continuous_ex i
  have h2 := fun i => continuous_ta i
  have h3 := continuous_ent
  have h4 := continuous_nsq
  unfold sQ fc
  refine continuous_const.mul (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => h4.comp ?_)
  exact (h3.comp (((h1 i).comp continuous_fst).mul ((h2 i).comp ((h1 j).comp continuous_snd)))).sub (h3.comp (((h1 j).comp continuous_fst).mul ((h2 j).comp ((h1 i).comp continuous_snd))))

theorem continuous_uX : Continuous uX := by unfold uX; fun_prop
theorem continuous_uY : Continuous uY := by unfold uY; fun_prop

attribute [local irreducible] sQ uX uY in
theorem continuous_st : Continuous fun p : Lay × Lay => st p.1 p.2 := by
  simp only [st_eq]
  exact continuous_sQ.comp ((continuous_uX.comp continuous_fst).prodMk (continuous_uY.comp continuous_snd))

theorem mp_both (g h : SUN 3) : MeasurePreserving (fun v => g * v * h) (sunHaar 3) (sunHaar 3) :=
  (measurePreserving_mul_right (sunHaar 3) h).comp (measurePreserving_mul_left (sunHaar 3) g)

/-- A map from the four links that for each first link multiplies the others from both sides keeps the measure. -/
theorem mp_rel {a b : SUN 3 → Fin 3 → SUN 3} (ha : Continuous a) (hb : Continuous b) :
    MeasurePreserving (fun U : Lay => fun j : Fin 3 => a (U 0) j * U j.succ * b (U 0) j) (hQ (Fin 4)) (hQ (Fin 3)) := by
  have h1 := measurePreserving_piFinSuccAbove (fun _ : Fin 4 => sunHaar 3) 0
  have h2 : MeasurePreserving (fun p : SUN 3 × Q3 => (p.1, fun j => a p.1 j * p.2 j * b p.1 j)) ((sunHaar 3).prod (hQ (Fin 3))) ((sunHaar 3).prod (hQ (Fin 3))) := by
    refine MeasurePreserving.skew_product (g := fun (x : SUN 3) (u : Q3) => fun j => a x j * u j * b x j) (MeasurePreserving.id _) ?_ (Eventually.of_forall fun x => ?_)
    · exact (by fun_prop : Continuous fun p : SUN 3 × Q3 => fun j => a p.1 j * p.2 j * b p.1 j).measurable
    · exact (measurePreserving_pi _ _ fun j => mp_both (a x j) (b x j)).map_eq
  exact measurePreserving_snd.comp (h2.comp h1)

theorem mp_uX : MeasurePreserving uX (hQ (Fin 4)) (hQ (Fin 3)) :=
  mp_rel (a := fun x _ => x⁻¹) (b := fun _ j => (Ar j.succ)⁻¹) (by fun_prop) (by fun_prop)

theorem mp_uY : MeasurePreserving uY (hQ (Fin 4)) (hQ (Fin 3)) := by
  have h := mp_rel (a := fun _ j => zz 0 j.succ) (b := fun x j => x⁻¹ * (Ar j.succ)⁻¹) (by fun_prop) (by fun_prop)
  have e : (fun U : Lay => fun j : Fin 3 => zz 0 j.succ * U j.succ * ((U 0)⁻¹ * (Ar j.succ)⁻¹)) = uY := by funext U j; unfold uY; group
  rwa [e] at h

/-! ## The step -/

/-- The weight of the faces between two layers. -/
def wK (b : ℝ) : C(Lay × Lay, ℝ) := ⟨fun p => exp (-(b * st p.1 p.2)), by have := continuous_st; fun_prop⟩
/-- The same in the relative elements. -/
def wQ (b : ℝ) : C(Q3 × Q3, ℝ) := ⟨fun p => exp (-(b * sQ p.1 p.2)), by have := continuous_sQ; fun_prop⟩

/-- A change of axes at the far end of a layer. -/
def far : Act (hQ (Fin 4)) (SUN 3) where
  act g U := fun i => U i * g⁻¹
  cont := by fun_prop
  mp g := measurePreserving_pi _ _ fun _ => measurePreserving_mul_right (sunHaar 3) g⁻¹
  mul g h U := by funext i; group
  one U := by funext i; group

/-- The same on the relative elements. -/
def farQ : Act (hQ (Fin 3)) (SUN 3) where
  act := ga
  cont := by unfold ga; have := fun j : Fin 3 => continuous_ta j.succ; fun_prop
  mp g := measurePreserving_pi _ _ fun _ => mp_both g _
  mul g h u := ga_ga g h u
  one u := ga_one u

theorem continuous_ga : Continuous fun p : SUN 3 × Q3 => ga p.1 p.2 := farQ.cont

theorem uX_far (g : SUN 3) (U : Lay) : uX (far.act g U) = ga g (uX U) := by funext j; show (U 0 * g⁻¹)⁻¹ * (U j.succ * g⁻¹) * (Ar j.succ)⁻¹ = g * ((U 0)⁻¹ * U j.succ * (Ar j.succ)⁻¹) * (ta j.succ g)⁻¹; unfold ta; group

/-- A step forward and a step back, before the average. -/
def s0 (b : ℝ) : C(Lay × Lay, ℝ) := comp (hQ (Fin 4)) (wK b) (swapKer (wK b))
def s0Q (b : ℝ) : C(Q3 × Q3, ℝ) := comp (hQ (Fin 3)) (wQ b) (swapKer (wQ b))

/-- **One step forward and one step back.** -/
def stepT (b : ℝ) : C(Lay × Lay, ℝ) := avK far (sunHaar 3) (s0 b)

theorem wK_eq (b : ℝ) (U V : Lay) : wK b (U, V) = wQ b (uX U, uY V) := by show exp (-(b * st U V)) = exp (-(b * sQ (uX U) (uY V))); rw [st_eq]

theorem s0_eq (b : ℝ) (U U' : Lay) : s0 b (U, U') = s0Q b (uX U, uX U') := by
  show ∫ V, wK b (U, V) * wK b (U', V) ∂hQ (Fin 4) = ∫ v, wQ b (uX U, v) * wQ b (uX U', v) ∂hQ (Fin 3)
  simp only [wK_eq]
  exact int_pull mp_uY (f := fun v => wQ b (uX U, v) * wQ b (uX U', v)) (((wQ b).continuous.comp (by fun_prop)).mul ((wQ b).continuous.comp (by fun_prop)))

theorem s0Q_ga (b : ℝ) (g : SUN 3) (u u' : Q3) : s0Q b (ga g u, ga g u') = s0Q b (u, u') := by
  show ∫ v, wQ b (ga g u, v) * wQ b (ga g u', v) ∂hQ (Fin 3) = ∫ v, wQ b (u, v) * wQ b (u', v) ∂hQ (Fin 3)
  rw [← int_pull (farQ.mp g) (f := fun v => wQ b (ga g u, v) * wQ b (ga g u', v)) (((wQ b).continuous.comp (by fun_prop)).mul ((wQ b).continuous.comp (by fun_prop)))]
  refine integral_congr_ae (Eventually.of_forall fun v => ?_)
  show exp (-(b * sQ (ga g u) (ga g v))) * exp (-(b * sQ (ga g u') (ga g v))) = exp (-(b * sQ u v)) * exp (-(b * sQ u' v))
  rw [sQ_ga, sQ_ga]

theorem s0_far (b : ℝ) (g : SUN 3) (U U' : Lay) : s0 b (far.act g U, far.act g U') = s0 b (U, U') := by rw [s0_eq, s0_eq, uX_far, uX_far, s0Q_ga]

/-- The turn of one link by the centre. -/
def tL (k : ZMod 3) (U : Lay) : Lay := fun i => ce ((![0, k, 0, 0] : Fin 4 → ZMod 3) i) * U i

theorem uX_tL (k : ZMod 3) (U : Lay) : uX (tL k U) = trn ![k, 0, 0] (uX U) := by
  funext j
  have h0 : tL k U 0 = U 0 := by show ce 0 * U 0 = _; rw [ce_zero, one_mul]
  have h1 : (![0, k, 0, 0] : Fin 4 → ZMod 3) j.succ = (![k, 0, 0] : Fin 3 → ZMod 3) j := rfl
  show (tL k U 0)⁻¹ * (ce ((![0, k, 0, 0] : Fin 4 → ZMod 3) j.succ) * U j.succ) * (Ar j.succ)⁻¹ = ce ((![k, 0, 0] : Fin 3 → ZMod 3) j) * ((U 0)⁻¹ * U j.succ * (Ar j.succ)⁻¹)
  rw [h0, h1, ← mul_assoc ((U 0)⁻¹), ← ce_comm]; group

theorem s0Q_trn (b : ℝ) (z : Fin 3 → ZMod 3) (u u' : Q3) : s0Q b (trn z u, trn z u') = s0Q b (u, u') := by
  show ∫ v, wQ b (trn z u, v) * wQ b (trn z u', v) ∂hQ (Fin 3) = ∫ v, wQ b (u, v) * wQ b (u', v) ∂hQ (Fin 3)
  have hmp : MeasurePreserving (trn z) (hQ (Fin 3)) (hQ (Fin 3)) := measurePreserving_pi _ _ fun _ => measurePreserving_mul_left (sunHaar 3) _
  rw [← int_pull hmp (f := fun v => wQ b (trn z u, v) * wQ b (trn z u', v)) (((wQ b).continuous.comp (by fun_prop)).mul ((wQ b).continuous.comp (by fun_prop)))]
  refine integral_congr_ae (Eventually.of_forall fun v => ?_)
  show exp (-(b * sQ (trn z u) (trn z v))) * exp (-(b * sQ (trn z u') (trn z v))) = exp (-(b * sQ u v)) * exp (-(b * sQ u' v))
  rw [sQ_trn, sQ_trn]

theorem tL_far (k : ZMod 3) (g : SUN 3) (U : Lay) : tL k (far.act g U) = far.act g (tL k U) := by funext i; show ce _ * (U i * g⁻¹) = ce _ * U i * g⁻¹; group

/-- **The turn of the first link by the centre is a symmetry of the step, of order three.** -/
def turn (b : ℝ) : Turn3 (hQ (Fin 4)) (stepT b) where
  t := tL
  cont k := by unfold tL; fun_prop
  mp k := measurePreserving_pi _ _ fun _ => measurePreserving_mul_left (sunHaar 3) _
  add k l U := by
    funext i
    show ce _ * (ce _ * U i) = ce _ * U i
    rw [← mul_assoc, ← ce_add]
    congr 2
    fin_cases i <;> simp
  zero U := by funext i; show ce _ * U i = U i; rw [show (![0, 0, 0, 0] : Fin 4 → ZMod 3) i = 0 by fin_cases i <;> rfl, ce_zero, one_mul]
  inv k U U' := by
    show ∫ g, s0 b (tL k U, far.act g (tL k U')) ∂sunHaar 3 = ∫ g, s0 b (U, far.act g U') ∂sunHaar 3
    refine integral_congr_ae (Eventually.of_forall fun g => ?_)
    simp only
    rw [← tL_far, s0_eq, s0_eq, uX_tL, uX_tL, s0Q_trn]

/-! ## The traces -/

/-- The places of `m + 1` steps: one change of axes, and three relative elements for each layer of either kind. -/
abbrev Kap (m : ℕ) := Unit ⊕ ((Fin (m + 1) ⊕ Fin (m + 1)) × Fin 3)

variable {m : ℕ}

abbrev Cfg (m : ℕ) := Kap m → SUN 3

def cX (w : Cfg m) (t : Fin (m + 1)) : Q3 := fun j => w (Sum.inr (Sum.inl t, j))
def cY (w : Cfg m) (t : Fin (m + 1)) : Q3 := fun j => w (Sum.inr (Sum.inr t, j))
def cc (w : Cfg m) : SUN 3 := w (Sum.inl ())

/-- The layers after one step: the next, and after the last the first, in other axes and turned `k` times. -/
def nx (k : ZMod 3) (w : Cfg m) : Fin (m + 1) → Q3 := Fin.snoc (Fin.tail (cX w)) (ga (cc w) (trn ![k, 0, 0] (cX w 0)))

/-- The cost of the closed chain. -/
def SS (k : ZMod 3) (w : Cfg m) : ℝ := ∑ t, (sQ (cX w t) (cY w t) + sQ (nx k w t) (cY w t))

theorem SS_nonneg (k : ZMod 3) (w : Cfg m) : 0 ≤ SS k w := Finset.sum_nonneg fun _ _ => add_nonneg (sQ_nonneg _ _) (sQ_nonneg _ _)

theorem continuous_trn (z : Fin 3 → ZMod 3) : Continuous (trn z) := by unfold trn; fun_prop

attribute [local irreducible] ga trn in
theorem continuous_nx (k : ZMod 3) (t : Fin (m + 1)) : Continuous fun w : Cfg m => nx k w t := by
  unfold nx
  refine Fin.lastCases ?_ (fun i => ?_) t
  · simp only [Fin.snoc_last]
    have h1 : Continuous fun w : Cfg m => cc w := by unfold cc; fun_prop
    have h2 : Continuous fun w : Cfg m => cX w 0 := by unfold cX; fun_prop
    have h3 : Continuous fun w : Cfg m => trn ![k, 0, 0] (cX w 0) := (continuous_trn _).comp h2
    exact continuous_ga.comp (h1.prodMk h3)
  · simp only [Fin.snoc_castSucc]; unfold Fin.tail cX; fun_prop

attribute [local irreducible] sQ nx in
theorem continuous_SS (k : ZMod 3) : Continuous fun w : Cfg m => SS k w := by
  unfold SS
  refine continuous_finsetSum _ fun t _ => ?_
  have hX : Continuous fun w : Cfg m => cX w t := by unfold cX; fun_prop
  have hY : Continuous fun w : Cfg m => cY w t := by unfold cY; fun_prop
  have h1 : Continuous fun w : Cfg m => sQ (cX w t) (cY w t) := continuous_sQ.comp (hX.prodMk hY)
  have h2 : Continuous fun w : Cfg m => sQ (nx k w t) (cY w t) := continuous_sQ.comp ((continuous_nx k t).prodMk hY)
  exact h1.add h2

theorem measMul_prod (G H : Type) [Mul G] [Mul H] [MeasurableSpace G] [MeasurableSpace H] [MeasurableMul G] [MeasurableMul H] : MeasurableMul (G × H) :=
  ⟨fun c => ((measurable_const_mul c.1).comp measurable_fst).prodMk ((measurable_const_mul c.2).comp measurable_snd),
    fun c => ((measurable_mul_const c.1).comp measurable_fst).prodMk ((measurable_mul_const c.2).comp measurable_snd)⟩

/-- Three integrals as one. -/
theorem tri_int {A B C : Type} [TopologicalSpace A] [CompactSpace A] [SecondCountableTopology A] [MeasurableSpace A] [BorelSpace A] [TopologicalSpace B] [CompactSpace B] [SecondCountableTopology B]
    [MeasurableSpace B] [BorelSpace B] [TopologicalSpace C] [CompactSpace C] [SecondCountableTopology C] [MeasurableSpace C] [BorelSpace C] {μ : Measure A} {ν : Measure B} {ρ : Measure C}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] [IsFiniteMeasure ρ] {f : A × (B × C) → ℝ} (hf : Continuous f) : ∫ a, ∫ b, ∫ c, f (a, (b, c)) ∂ρ ∂ν ∂μ = ∫ p, f p ∂μ.prod (ν.prod ρ) := by
  rw [integral_prod f (ci hf)]
  refine integral_congr_ae (Eventually.of_forall fun a => ?_)
  exact (integral_prod (fun q : B × C => f (a, q)) (ci (hf.comp (Continuous.prodMk_right a)))).symm

/-- Haar measure on the fields, layer by layer. -/
theorem mp_cfg : MeasurePreserving (fun w : Cfg m => (cc w, cX w, cY w)) (hQ (Kap m))
    ((sunHaar 3).prod ((Measure.pi fun _ : Fin (m + 1) => hQ (Fin 3)).prod (Measure.pi fun _ : Fin (m + 1) => hQ (Fin 3)))) := by
  let f : Cfg m →* SUN 3 × ((Fin (m + 1) → Q3) × (Fin (m + 1) → Q3)) := { toFun := fun w => (cc w, cX w, cY w), map_one' := rfl, map_mul' := fun _ _ => rfl }
  have hc : Continuous f := by show Continuous fun w : Cfg m => (cc w, cX w, cY w); unfold cc cX cY; fun_prop
  have hs : Function.Surjective f := fun p => ⟨Sum.elim (fun _ => p.1) fun q => Sum.elim (fun t => p.2.1 t q.2) (fun t => p.2.2 t q.2) q.1, rfl⟩
  have hp1 : IsProbabilityMeasure ((hQ (Kap m)).map f) := Measure.isProbabilityMeasure_map hc.measurable.aemeasurable
  have hh : ((hQ (Kap m)).map f).IsHaarMeasure := Measure.isHaarMeasure_map_of_isFiniteMeasure (hQ (Kap m)) f hc hs
  have i0 : (hQ (Fin 3)).IsHaarMeasure := inferInstance
  have i1 : (Measure.pi fun _ : Fin (m + 1) => hQ (Fin 3)).IsHaarMeasure := inferInstance
  have i2 : ((Measure.pi fun _ : Fin (m + 1) => hQ (Fin 3)).prod (Measure.pi fun _ : Fin (m + 1) => hQ (Fin 3))).IsHaarMeasure := Measure.prod.instIsHaarMeasure _ _
  have j1 := measMul_prod (Fin (m + 1) → Q3) (Fin (m + 1) → Q3)
  have i3 : ((sunHaar 3).prod ((Measure.pi fun _ : Fin (m + 1) => hQ (Fin 3)).prod (Measure.pi fun _ : Fin (m + 1) => hQ (Fin 3)))).IsHaarMeasure := Measure.prod.instIsHaarMeasure _ _
  exact ⟨hc.measurable, Measure.isHaarMeasure_eq_of_isProbabilityMeasure _ _⟩

set_option maxHeartbeats 1000000 in
attribute [local irreducible] ga trn uX in
/-- **The trace of `m + 1` steps with a turn in it is the integral over the closed chain.** -/
theorem trace_eq (b : ℝ) (k : ZMod 3) (m : ℕ) : ∫ U, iter (hQ (Fin 4)) (stepT b) m (U, tL k U) ∂hQ (Fin 4) = ∫ w : Cfg m, exp (-(b * SS k w)) ∂hQ (Kap m) := by
  have h1 : ∀ U, iter (hQ (Fin 4)) (stepT b) m (U, tL k U) = ∫ g, iter (hQ (Fin 3)) (s0Q b) m (uX U, ga g (trn ![k, 0, 0] (uX U))) ∂sunHaar 3 := fun U => by
    unfold stepT
    rw [iter_avK far (s0_far b)]
    refine integral_congr_ae (Eventually.of_forall fun g => ?_)
    simp only
    rw [iter_pull mp_uX (s0_eq b), uX_far, uX_tL]
  simp only [h1]
  have hIc := (iter (hQ (Fin 3)) (s0Q b) m).continuous
  have hac := continuous_ga
  have hc0 : Continuous fun p : Q3 × SUN 3 => iter (hQ (Fin 3)) (s0Q b) m (p.1, ga p.2 (trn ![k, 0, 0] p.1)) :=
    hIc.comp (continuous_fst.prodMk (hac.comp (continuous_snd.prodMk ((continuous_trn _).comp continuous_fst))))
  rw [int_pull mp_uX (f := fun u => ∫ g, iter (hQ (Fin 3)) (s0Q b) m (u, ga g (trn ![k, 0, 0] u)) ∂sunHaar 3) (continuous_int hc0), integral_integral_swap (ci hc0)]
  -- the path integral
  set Pt := Measure.pi fun _ : Fin m => hQ (Fin 3) with hPt
  set Pv := Measure.pi fun _ : Fin (m + 1) => hQ (Fin 3) with hPv
  set Φ : SUN 3 → (Fin (m + 1) → Q3) → (Fin (m + 1) → Q3) → ℝ := fun g X V => ∏ t, (wQ b (X t, V t) * wQ b ((Fin.snoc (Fin.tail X) (ga g (trn ![k, 0, 0] (X 0))) : Fin (m + 1) → Q3) t, V t)) with hΦ
  have hsn : ∀ t, Continuous fun p : SUN 3 × (Fin (m + 1) → Q3) => (Fin.snoc (Fin.tail p.2) (ga p.1 (trn ![k, 0, 0] (p.2 0))) : Fin (m + 1) → Q3) t := fun t => by
    refine Fin.lastCases ?_ (fun i => ?_) t
    · simp only [Fin.snoc_last]; exact hac.comp (continuous_fst.prodMk ((continuous_trn _).comp (by fun_prop)))
    · simp only [Fin.snoc_castSucc]; unfold Fin.tail; fun_prop
  have hΦc : Continuous fun p : SUN 3 × ((Fin (m + 1) → Q3) × (Fin (m + 1) → Q3)) => Φ p.1 p.2.1 p.2.2 := by
    refine continuous_finsetProd _ fun t _ => ?_
    exact ((wQ b).continuous.comp (by fun_prop)).mul ((wQ b).continuous.comp (((hsn t).comp (f := fun p : SUN 3 × ((Fin (m + 1) → Q3) × (Fin (m + 1) → Q3)) => (p.1, p.2.1)) (by fun_prop)).prodMk (by fun_prop)))
  have h2 : ∀ g, ∫ u, iter (hQ (Fin 3)) (s0Q b) m (u, ga g (trn ![k, 0, 0] u)) ∂hQ (Fin 3) = ∫ X, ∫ V, Φ g X V ∂Pv ∂Pv := fun g => by
    have hmp := (measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => hQ (Fin 3)) 0).symm
    rw [hPv, ← hmp.integral_comp' (f := (MeasurableEquiv.piFinSuccAbove (fun _ => Q3) 0).symm)]
    have hv : ∀ p : Q3 × (Fin m → Q3), ∫ V, Φ g ((MeasurableEquiv.piFinSuccAbove (fun _ => Q3) 0).symm p) V ∂Pv =
        ∫ V, ∏ t, (wQ b ((Fin.cons p.1 p.2 : Fin (m + 1) → Q3) t, V t) * wQ b ((Fin.snoc p.2 (ga g (trn ![k, 0, 0] p.1)) : Fin (m + 1) → Q3) t, V t)) ∂Pv := fun p => by
      have e : ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => Q3) 0).symm p : Fin (m + 1) → Q3) = Fin.cons p.1 p.2 := Fin.insertNth_zero' p.1 p.2
      simp only [hΦ, e, Fin.cons_zero, Fin.tail_cons]
    rw [show (fun p : Q3 × (Fin m → Q3) => ∫ V, Φ g ((MeasurableEquiv.piFinSuccAbove (fun _ => Q3) 0).symm p) V ∂Measure.pi fun _ : Fin (m + 1) => hQ (Fin 3)) = _ from funext hv]
    have hcs : ∀ t, Continuous fun q : Q3 × (Fin m → Q3) => (Fin.cons q.1 q.2 : Fin (m + 1) → Q3) t := fun t => by
      refine Fin.cases ?_ (fun i => ?_) t
      · exact continuous_fst
      · exact (continuous_apply i).comp continuous_snd
    have hcs2 : ∀ t, Continuous fun q : Q3 × (Fin m → Q3) => (Fin.snoc q.2 (ga g (trn ![k, 0, 0] q.1)) : Fin (m + 1) → Q3) t := fun t => by
      refine Fin.lastCases ?_ (fun i => ?_) t
      · simp only [Fin.snoc_last]; exact hac.comp (continuous_const.prodMk ((continuous_trn _).comp continuous_fst))
      · simp only [Fin.snoc_castSucc]; exact (continuous_apply i).comp continuous_snd
    have hcc : Continuous fun p : (Q3 × (Fin m → Q3)) × (Fin (m + 1) → Q3) => ∏ t, (wQ b ((Fin.cons p.1.1 p.1.2 : Fin (m + 1) → Q3) t, p.2 t) * wQ b ((Fin.snoc p.1.2 (ga g (trn ![k, 0, 0] p.1.1)) : Fin (m + 1) → Q3) t, p.2 t)) := by
      refine continuous_finsetProd _ fun t _ => ?_
      exact ((wQ b).continuous.comp (((hcs t).comp continuous_fst).prodMk (by fun_prop))).mul ((wQ b).continuous.comp (((hcs2 t).comp continuous_fst).prodMk (by fun_prop)))
    rw [integral_prod _ (ci (continuous_int hcc))]
    refine integral_congr_ae (Eventually.of_forall fun u => ?_)
    exact iter_comp_path (wQ b) m u _
  simp only [h2]
  have h3 : ∫ g, ∫ X, ∫ V, Φ g X V ∂Pv ∂Pv ∂sunHaar 3 = ∫ p : SUN 3 × ((Fin (m + 1) → Q3) × (Fin (m + 1) → Q3)), Φ p.1 p.2.1 p.2.2 ∂(sunHaar 3).prod (Pv.prod Pv) :=
    tri_int (f := fun p : SUN 3 × ((Fin (m + 1) → Q3) × (Fin (m + 1) → Q3)) => Φ p.1 p.2.1 p.2.2) hΦc
  have h4 := int_pull mp_cfg (f := fun p : SUN 3 × ((Fin (m + 1) → Q3) × (Fin (m + 1) → Q3)) => Φ p.1 p.2.1 p.2.2) hΦc
  rw [h3, ← h4]
  refine integral_congr_ae (Eventually.of_forall fun w => ?_)
  show ∏ t, (exp (-(b * sQ (cX w t) (cY w t))) * exp (-(b * sQ (nx k w t) (cY w t)))) = exp (-(b * SS k w))
  simp only [← exp_add]
  rw [← exp_sum]
  congr 1
  unfold SS
  rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun t _ => by ring

/-! ## Symmetries and zeros -/

/-- A change of axes of the whole chain. -/
def gA (g : SUN 3) (w : Cfg m) : Cfg m := Sum.elim (fun _ => g * cc w * g⁻¹) fun p => g * w (Sum.inr p) * (ta p.2.succ g)⁻¹

/-- A turn of the first link everywhere, and of the change of axes that closes the chain. -/
def fA (p : ZMod 3 × ZMod 3) (w : Cfg m) : Cfg m := Sum.elim (fun _ => ce p.2 * cc w) fun q => ce ((![p.1, 0, 0] : Fin 3 → ZMod 3) q.2) * w (Sum.inr q)

theorem cX_gA (g : SUN 3) (w : Cfg m) (t : Fin (m + 1)) : cX (gA g w) t = ga g (cX w t) := rfl
theorem cY_gA (g : SUN 3) (w : Cfg m) (t : Fin (m + 1)) : cY (gA g w) t = ga g (cY w t) := rfl
theorem cX_fA (p : ZMod 3 × ZMod 3) (w : Cfg m) (t : Fin (m + 1)) : cX (fA p w) t = trn ![p.1, 0, 0] (cX w t) := rfl
theorem cY_fA (p : ZMod 3 × ZMod 3) (w : Cfg m) (t : Fin (m + 1)) : cY (fA p w) t = trn ![p.1, 0, 0] (cY w t) := rfl

theorem nx_gA (k : ZMod 3) (g : SUN 3) (w : Cfg m) (t : Fin (m + 1)) : nx k (gA g w) t = ga g (nx k w t) := by
  unfold nx
  refine Fin.lastCases ?_ (fun i => ?_) t
  · rw [Fin.snoc_last, Fin.snoc_last, cX_gA, trn_ga, ga_ga, ga_ga]
    congr 1
    show g * cc w * g⁻¹ * g = g * cc w; group
  · rw [Fin.snoc_castSucc, Fin.snoc_castSucc]; rfl

theorem trn_trn (y z : Fin 3 → ZMod 3) (u : Q3) : trn y (trn z u) = trn z (trn y u) := by funext j; unfold trn; rw [← mul_assoc, ← mul_assoc, ce_comm]

theorem nx_fA (k : ZMod 3) (p : ZMod 3 × ZMod 3) (w : Cfg m) (t : Fin (m + 1)) : nx k (fA p w) t = trn ![p.1, 0, 0] (nx k w t) := by
  unfold nx
  refine Fin.lastCases ?_ (fun i => ?_) t
  · rw [Fin.snoc_last, Fin.snoc_last, cX_fA, trn_trn, ← trn_ga]
    congr 1
    show ga (ce p.2 * cc w) _ = _
    rw [← ga_ga, ga_ce]
  · rw [Fin.snoc_castSucc, Fin.snoc_castSucc]; rfl

theorem SS_gA (k : ZMod 3) (g : SUN 3) (w : Cfg m) : SS k (gA g w) = SS k w := by
  unfold SS; simp only [cX_gA, cY_gA, nx_gA, sQ_ga]

theorem SS_fA (k : ZMod 3) (p : ZMod 3 × ZMod 3) (w : Cfg m) : SS k (fA p w) = SS k w := by
  unfold SS; simp only [cX_fA, cY_fA, nx_fA, sQ_trn]

/-- On a field of no cost all layers are the first one, which is flat and closes. -/
theorem SS_flat {k : ZMod 3} {w : Cfg m} (h : SS k w = 0) : Flat (cX w 0) ∧ (∀ t, cX w t = cX w 0 ∧ cY w t = cX w 0) ∧ ga (cc w) (trn ![k, 0, 0] (cX w 0)) = cX w 0 := by
  have h1 : ∀ t, sQ (cX w t) (cY w t) = 0 ∧ sQ (nx k w t) (cY w t) = 0 := fun t => by
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun t _ => add_nonneg (sQ_nonneg (cX w t) (cY w t)) (sQ_nonneg (nx k w t) (cY w t))).1 h t (Finset.mem_univ t)
    exact ⟨by linarith [sQ_nonneg (cX w t) (cY w t), sQ_nonneg (nx k w t) (cY w t)], by linarith [sQ_nonneg (cX w t) (cY w t), sQ_nonneg (nx k w t) (cY w t)]⟩
  have hY : ∀ t, cY w t = cX w t := fun t => (sQ_zero (h1 t).1).1
  have hN : ∀ t, nx k w t = cX w t := fun t => by rw [← hY]; exact ((sQ_zero (h1 t).2).1).symm
  have hX : ∀ t, cX w t = cX w 0 := by
    intro t
    induction t using Fin.induction with
    | zero => rfl
    | succ i ih =>
      have h3 := hN i.castSucc
      unfold nx at h3
      rw [Fin.snoc_castSucc] at h3
      exact h3.trans ih
  refine ⟨(sQ_zero (h1 0).1).2, fun t => ⟨hX t, (hY t).trans (hX t)⟩, ?_⟩
  have h3 := hN (Fin.last m)
  unfold nx at h3
  rw [Fin.snoc_last] at h3
  exact h3.trans (hX _)

theorem trn_add (k l : ZMod 3) (u : Q3) : trn ![k, 0, 0] (trn ![l, 0, 0] u) = trn ![k + l, 0, 0] u := by
  funext j; show ce _ * (ce _ * u j) = ce _ * u j; rw [← mul_assoc, ← ce_add]; congr 2; fin_cases j <;> simp

theorem trn_zero (u : Q3) : trn ![0, 0, 0] u = u := by
  funext j; show ce _ * u j = u j; rw [show (![0, 0, 0] : Fin 3 → ZMod 3) j = 0 by fin_cases j <;> rfl, ce_zero, one_mul]

/-- **With a turn in it the chain always costs something.** -/
theorem SS_pos {k : ZMod 3} (hk : k ≠ 0) (w : Cfg m) : 0 < SS k w := by
  refine lt_of_le_of_ne (SS_nonneg k w) fun h => hk ?_
  obtain ⟨hf, -, hc⟩ := SS_flat h.symm
  obtain ⟨l, g, hg⟩ := flat_orbit hf
  rw [hg, trn_add, ← trn_ga, ga_ga] at hc
  refine flat_apart (k := k) (g := g⁻¹ * (cc w * g)) ?_
  have h2 := congrArg (trn ![-l, 0, 0]) hc
  rw [trn_add, trn_add, neg_add_cancel, trn_zero, show -l + (k + l) = k by ring] at h2
  rw [← ga_ga, trn_ga, h2, ga_ga, inv_mul_cancel, ga_one]

/-- **The zeros of the cost**: nine fields, each in all axes. -/
theorem SS_zero {w : Cfg m} (h : SS 0 w = 0) : ∃ (p : ZMod 3 × ZMod 3) (g : SUN 3), w = fA p (gA g 1) := by
  obtain ⟨hf, hX, hc⟩ := SS_flat h
  obtain ⟨k, g, hg⟩ := flat_orbit hf
  rw [trn_zero, hg, ← trn_ga, ga_ga] at hc
  have h2 : ga (g⁻¹ * (cc w * g)) 1 = 1 := by
    have h3 := congrArg (trn ![-k, 0, 0]) hc
    rw [trn_add, trn_add, neg_add_cancel, trn_zero, trn_zero] at h3
    rw [← ga_ga, h3, ga_ga, inv_mul_cancel, ga_one]
  obtain ⟨l, hl⟩ := fix_centre h2
  refine ⟨(k, l), g, ?_⟩
  funext q
  rcases q with q | ⟨t | t, j⟩
  · show cc w = ce l * (g * 1 * g⁻¹)
    have : cc w = g * ce l * g⁻¹ := by rw [← hl]; group
    rw [this, ← ce_comm]; group
  · exact congrFun ((hX t).1.trans hg) j
  · exact congrFun ((hX t).2.trans hg) j

/-- The nine fields are in different orbits. -/
theorem fA_apart {p : ZMod 3 × ZMod 3} {g : SUN 3} (h : fA p (gA g (1 : Cfg m)) = 1) : p = 0 := by
  have h1 : trn ![p.1, 0, 0] (ga g 1) = 1 := congrArg (fun w => cX w 0) h
  have h2 : ce p.2 * (g * 1 * g⁻¹) = 1 := congrFun h (Sum.inl ())
  refine Prod.ext (flat_apart h1) (ce_inj ?_)
  rwa [mul_one, mul_inv_cancel, mul_one] at h2

end RH.CrystalStep
