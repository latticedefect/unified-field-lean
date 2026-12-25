import Vendor.Whole.Dec25.CircleBox.SpaceKernel

/-!
# Loops with `2^n` points, folded in half

`Lev n` is the set of the `2^n` points of a cycle, `Lev (n + 1) = Lev n × Bool` with a new point `(i, true)` between `(i, false)` and the
next old point; `lsucc n` is the step along the cycle.

* `fold`: integrating out the new points of a loop composes the two kernels on each step, with any weight on the old points beside it.
* `fold_iter`: doing it `r` times squares the kernel `r` times, `sqk^[r]`.
* `cyc ν n K = ∫ ∏_i K(ω_i, ω_{i+1})` over loops of `2^n` points: `cyc_trace`: it is `∑ ‖A^{2^{n-1}} e_i‖²`, the trace of `A^{2^n}`, for the
  operator `A` of a symmetric kernel.
* `ncyc ν N K`: the same over cycles of `N` points, any `N`: `exists_eigen_ncyc`: for a symmetric square-integrable kernel there is one list
  of real numbers with `∑ a_i^N = ncyc ν N K` for every `N ≥ 2`.
* `ae_pair`: a statement that holds for almost every pair of points holds at two different points of almost every loop.

Nonnegative kernels throughout, so Tonelli's theorem needs no integrability. The analogue for continuous kernels on a compact space is
`Vendor/Whole/Dec23/TransferOperator/KernelTrace.lean`, whose recursion along a path is followed here. The proof of `lint_pi` is that of
`lintegral_pi_prod` (`Ports/GrhCompact/Lib/DiscreteSeries/Bruhat/BigCell.lean`), whose imports are not wanted here.
Used by name: `ManyPoints.exists_eigenbasis`, `ManyPoints.countable_of_orthonormal`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.GravityLaw.CircleBox

open MeasureTheory Filter Set Function

open scoped Topology ENNReal ComplexConjugate InnerProductSpace

/-! ## 1. The cycle of `2^n` points -/

/-- The `2^n` points of a cycle. -/
def Lev : ℕ → Type
  | 0 => Unit
  | n + 1 => Lev n × Bool

instance instFintypeLev : ∀ n, Fintype (Lev n)
  | 0 => inferInstanceAs (Fintype Unit)
  | n + 1 => haveI := instFintypeLev n; inferInstanceAs (Fintype (Lev n × Bool))

instance instDecidableEqLev : ∀ n, DecidableEq (Lev n)
  | 0 => inferInstanceAs (DecidableEq Unit)
  | n + 1 => haveI := instDecidableEqLev n; inferInstanceAs (DecidableEq (Lev n × Bool))

theorem card_lev : ∀ n, Fintype.card (Lev n) = 2 ^ n
  | 0 => rfl
  | n + 1 => by
    have h : Fintype.card (Lev (n + 1)) = Fintype.card (Lev n) * Fintype.card Bool := Fintype.card_prod (Lev n) Bool
    rw [h, card_lev n, Fintype.card_bool, pow_succ]

/-- The step to the next point when a new point is put after each old one. -/
def dbl {I : Type} (σ : Equiv.Perm I) : Equiv.Perm (I × Bool) where
  toFun p := if p.2 then (σ p.1, false) else (p.1, true)
  invFun p := if p.2 then (p.1, false) else (σ.symm p.1, true)
  left_inv p := by rcases p with ⟨i, _ | _⟩ <;> simp
  right_inv p := by rcases p with ⟨i, _ | _⟩ <;> simp

/-- The step along the cycle of `2^n` points. -/
def lsucc : ∀ n, Equiv.Perm (Lev n)
  | 0 => 1
  | n + 1 => dbl (lsucc n)

theorem lsucc_false (n : ℕ) (i : Lev n) : lsucc (n + 1) (i, false) = (i, true) := rfl

theorem lsucc_true (n : ℕ) (i : Lev n) : lsucc (n + 1) (i, true) = (lsucc n i, false) := rfl

theorem lsucc_ne : ∀ (n : ℕ) (i : Lev (n + 1)), i ≠ lsucc (n + 1) i
  | n, (i, false) => by rw [lsucc_false]; exact fun h => Bool.noConfusion (congrArg Prod.snd h)
  | n, (i, true) => by rw [lsucc_true]; exact fun h => Bool.noConfusion (congrArg Prod.snd h)

variable {Y : Type} [MeasurableSpace Y] (ν : Measure Y) [SigmaFinite ν]

/-! ## 2. Folding -/

/-- Tonelli's theorem for a product of functions of the coordinates. -/
theorem lint_pi {I : Type} [Fintype I] {f : I → Y → ℝ≥0∞} (hf : ∀ i, Measurable (f i)) :
    ∫⁻ x, ∏ i, f i (x i) ∂Measure.pi (fun _ : I => ν) = ∏ i, ∫⁻ x, f i x ∂ν := by
  classical
  rcases isEmpty_or_nonempty Y with h | h
  · rcases isEmpty_or_nonempty I with h' | h'
    · simp
    · have : IsEmpty (I → Y) := ⟨fun x => h.false (x h'.some)⟩
      rw [Measure.eq_zero_of_isEmpty (Measure.pi fun _ : I => ν), lintegral_zero_measure, Measure.eq_zero_of_isEmpty ν]
      simp
  · exact (lintegral_eq_lmarginal_univ (Classical.arbitrary (I → Y))).trans (Finset.univ.induction (by simp)
      (by simp +contextual (disch := first | fun_prop | grind) [↓lmarginal_insert', lmarginal, lintegral_mul_const]))

/-- The loop with the old points `p.1` and the new points `p.2`. -/
def join {I Y : Type} (p : (I → Y) × (I → Y)) : I × Bool → Y := fun q => if q.2 then p.2 q.1 else p.1 q.1

theorem measurable_join {I : Type} : Measurable (join : (I → Y) × (I → Y) → I × Bool → Y) := by
  refine measurable_pi_lambda _ fun q => ?_
  rcases q with ⟨i, _ | _⟩
  · exact (measurable_pi_apply i).comp measurable_fst
  · exact (measurable_pi_apply i).comp measurable_snd

theorem measurePreserving_join {I : Type} [Fintype I] : MeasurePreserving (join : (I → Y) × (I → Y) → I × Bool → Y)
    ((Measure.pi fun _ : I => ν).prod (Measure.pi fun _ : I => ν)) (Measure.pi fun _ : I × Bool => ν) := by
  refine ⟨measurable_join, (Measure.pi_eq fun s hs => ?_).symm⟩
  rw [Measure.map_apply measurable_join (MeasurableSet.univ_pi hs)]
  have : (join : (I → Y) × (I → Y) → I × Bool → Y) ⁻¹' (Set.pi univ s) =
      (Set.pi univ fun i => s (i, false)) ×ˢ (Set.pi univ fun i => s (i, true)) := by
    ext p
    simp only [mem_preimage, Set.mem_pi, mem_univ, true_implies, mem_prod, Prod.forall, Bool.forall_bool]
    exact ⟨fun h => ⟨fun i => (h i).1, fun i => (h i).2⟩, fun h i => ⟨h.1 i, h.2 i⟩⟩
  rw [this, Measure.prod_prod, Measure.pi_pi, Measure.pi_pi, Fintype.prod_prod_type, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Fintype.prod_bool, mul_comm]

variable {ν} in
theorem meas_pair {I : Type} {K : Y → Y → ℝ≥0∞} (hK : Measurable (uncurry K)) (i j : I) : Measurable fun ω : I → Y => K (ω i) (ω j) :=
  hK.comp (g := uncurry K) (f := fun ω : I → Y => (ω i, ω j)) ((measurable_pi_apply i).prodMk (measurable_pi_apply j))

theorem lint_mp {α β : Type} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} {μ' : Measure β} {f : α → β}
    (h : MeasurePreserving f μ μ') {g : β → ℝ≥0∞} (hg : Measurable g) : ∫⁻ b, g b ∂μ' = ∫⁻ a, g (f a) ∂μ := (h.lintegral_comp hg).symm

theorem lint_mp2 {α β γ : Type} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ] {μ : Measure α} {μ' : Measure β} [SFinite μ']
    {ρ : Measure γ} {f : α × β → γ} (h : MeasurePreserving f (μ.prod μ') ρ) {g : γ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ b, g b ∂ρ = ∫⁻ x, ∫⁻ y, g (f (x, y)) ∂μ' ∂μ :=
  (lint_mp h hg).trans (lintegral_prod _ (hg.comp h.measurable).aemeasurable)

/-- **Folding a loop**: the new points integrated out. -/
theorem fold {I : Type} [Fintype I] (σ : Equiv.Perm I) {F : (I → Y) → ℝ≥0∞} (hF : Measurable F) {K L : Y → Y → ℝ≥0∞}
    (hK : Measurable (uncurry K)) (hL : Measurable (uncurry L)) :
    ∫⁻ ω, F (fun i => ω (i, false)) * ∏ i, (K (ω (i, false)) (ω (i, true)) * L (ω (i, true)) (ω (σ i, false)))
      ∂Measure.pi (fun _ : I × Bool => ν) = ∫⁻ ω, F ω * ∏ i, kc ν K L (ω i) (ω (σ i)) ∂Measure.pi fun _ : I => ν := by
  have hm : Measurable fun ω : I × Bool → Y =>
      F (fun i => ω (i, false)) * ∏ i, (K (ω (i, false)) (ω (i, true)) * L (ω (i, true)) (ω (σ i, false))) := by
    refine (hF.comp (measurable_pi_lambda _ fun i => measurable_pi_apply _)).mul (Finset.measurable_fun_prod _ fun i _ => ?_)
    exact (meas_pair hK _ _).mul (meas_pair hL _ _)
  rw [lint_mp2 (measurePreserving_join ν) hm]
  refine lintegral_congr fun ω => ?_
  have hr : ∀ i, Measurable fun z => K (ω i) z * L z (ω (σ i)) := fun i => hK.of_uncurry_left.mul hL.of_uncurry_right
  have h1 : ∫⁻ τ, ∏ i, (K (ω i) (τ i) * L (τ i) (ω (σ i))) ∂Measure.pi (fun _ : I => ν) = ∏ i, kc ν K L (ω i) (ω (σ i)) :=
    lint_pi ν hr
  have hmp : Measurable fun τ : I → Y => ∏ i, (K (ω i) (τ i) * L (τ i) (ω (σ i))) :=
    Finset.measurable_fun_prod _ fun i _ => (hr i).comp (measurable_pi_apply i)
  rw [← h1]
  refine Eq.trans (lintegral_congr fun τ => ?_) (lintegral_const_mul (F ω) hmp)
  rfl

/-- The square of a kernel. -/
def sqk (K : Y → Y → ℝ≥0∞) : Y → Y → ℝ≥0∞ := kc ν K K

variable {ν} in
theorem measurable_sqk {K : Y → Y → ℝ≥0∞} (hK : Measurable (uncurry K)) (r : ℕ) : Measurable (uncurry ((sqk ν)^[r] K)) := by
  induction r with
  | zero => exact hK
  | succ r ih => rw [iterate_succ_apply']; exact measurable_kc ih ih

variable {ν} in
theorem sqk_symm {K : Y → Y → ℝ≥0∞} (hs : ∀ x y, K x y = K y x) (r : ℕ) : ∀ x y, (sqk ν)^[r] K x y = (sqk ν)^[r] K y x := by
  induction r with
  | zero => exact hs
  | succ r ih =>
    intro x y
    rw [iterate_succ_apply']
    exact lintegral_congr fun z => by rw [ih x z, ih z y, mul_comm]

/-- An old point of the cycle seen after `r` doublings. -/
def emb (n : ℕ) : ∀ r, Lev n → Lev (n + r)
  | 0, i => i
  | r + 1, i => (emb n r i, false)

theorem prod_lev_succ {M : Type*} [CommMonoid M] (n : ℕ) (f : Lev (n + 1) → M) :
    ∏ i, f i = ∏ i : Lev n, (f (i, false) * f (i, true)) := by
  refine (Fintype.prod_prod_type (α₁ := Lev n) (α₂ := Bool) (fun p => f p)).trans ?_
  exact Finset.prod_congr rfl fun i _ => (Fintype.prod_bool _).trans (mul_comm _ _)

/-- **Folding `r` times.** -/
theorem fold_iter (n r : ℕ) {F : (Lev n → Y) → ℝ≥0∞} (hF : Measurable F) {K : Y → Y → ℝ≥0∞} (hK : Measurable (uncurry K)) :
    ∫⁻ ω, F (fun i => ω (emb n r i)) * ∏ i, K (ω i) (ω (lsucc (n + r) i)) ∂Measure.pi (fun _ : Lev (n + r) => ν) =
      ∫⁻ ω, F ω * ∏ i, (sqk ν)^[r] K (ω i) (ω (lsucc n i)) ∂Measure.pi fun _ : Lev n => ν := by
  induction r generalizing K with
  | zero => rfl
  | succ r ih =>
    rw [iterate_succ_apply, ← ih (K := sqk ν K) (measurable_kc hK hK)]
    have h := fold ν (lsucc (n + r)) (F := fun ω : Lev (n + r) → Y => F fun i => ω (emb n r i))
      (hF.comp (measurable_pi_lambda _ fun i => measurable_pi_apply _)) hK hK
    refine Eq.trans ?_ h
    refine lintegral_congr fun ω => ?_
    have h2 := prod_lev_succ (n + r) fun i => K (ω i) (ω (lsucc (n + r + 1) i))
    exact congrArg (F (fun i => ω (emb n r i, false)) * ·) h2

/-- **The integral over the loops of `2^n` points.** -/
def cyc (n : ℕ) (K : Y → Y → ℝ≥0∞) : ℝ≥0∞ := ∫⁻ ω, ∏ i, K (ω i) (ω (lsucc n i)) ∂Measure.pi fun _ : Lev n => ν

theorem cyc_fold (n r : ℕ) {K : Y → Y → ℝ≥0∞} (hK : Measurable (uncurry K)) : cyc ν (n + r) K = cyc ν n ((sqk ν)^[r] K) := by
  have h := fold_iter ν n r (F := fun _ => 1) measurable_const hK
  simp only [one_mul] at h
  exact h

theorem cyc_zero {K : Y → Y → ℝ≥0∞} : cyc ν 0 K = ∫⁻ x, K x x ∂ν :=
  (measurePreserving_funUnique ν Unit).lintegral_comp_emb (MeasurableEquiv.funUnique Unit Y).measurableEmbedding (fun x => K x x) ▸ by
    unfold cyc
    refine lintegral_congr fun ω => ?_
    have h : ∏ i : Lev 0, K (ω i) (ω (lsucc 0 i)) = ∏ i : Unit, K (ω i) (ω (lsucc 0 i)) := rfl
    rw [h, Fintype.prod_unique]
    rfl

theorem cyc_succ_eq (n : ℕ) {K : Y → Y → ℝ≥0∞} (hK : Measurable (uncurry K)) (hs : ∀ x y, K x y = K y x) :
    cyc ν (n + 1) K = hsq ν ((sqk ν)^[n] K) := by
  have h := cyc_fold ν 0 (n + 1) hK
  rw [zero_add] at h
  rw [h, cyc_zero, iterate_succ_apply']
  exact lintegral_congr fun x => lintegral_congr fun z => by rw [sqk_symm hs n z x, sq]

theorem cyc_mono (n : ℕ) {K L : Y → Y → ℝ≥0∞} (h : ∀ x y, K x y ≤ L x y) : cyc ν n K ≤ cyc ν n L :=
  lintegral_mono fun _ => Finset.prod_le_prod' fun _ _ => h _ _

variable {ν} in
theorem HasK.pow_two {A : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν} {K : Y → Y → ℝ≥0∞} (h : HasK ν A K) (r : ℕ) :
    HasK ν (A ^ 2 ^ r) ((sqk ν)^[r] K) := by
  induction r with
  | zero => simpa using h
  | succ r ih =>
    rw [iterate_succ_apply', pow_succ 2 r, mul_two, pow_add]
    exact ih.comp ih

variable {ν} in
/-- **The integral over loops is a trace.** -/
theorem cyc_trace {A : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν} {K : Y → Y → ℝ≥0∞} (h : HasK ν A K) (hs : ∀ x y, K x y = K y x) (n : ℕ)
    {ι : Type*} [Countable ι] (e : HilbertBasis ι ℂ (Lp ℂ 2 ν)) :
    cyc ν (n + 1) K ≠ ∞ ∧ HasSum (fun i => ‖(A ^ 2 ^ n) (e i)‖ ^ 2) (cyc ν (n + 1) K).toReal := by
  rw [cyc_succ_eq ν n h.meas hs]
  exact ⟨(h.pow_two n).fin, (h.pow_two n).hasSum e⟩

/-! ## 3. Two points of a loop -/

theorem quasi_prodMap {α β γ δ : Type} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ] [MeasurableSpace δ] {μ : Measure α}
    {μ' : Measure β} {ρ : Measure γ} {ρ' : Measure δ} [SFinite μ'] [SFinite ρ] [SFinite ρ'] {f : α → γ} {g : β → δ}
    (hf : Measure.QuasiMeasurePreserving f μ ρ) (hg : Measure.QuasiMeasurePreserving g μ' ρ') :
    Measure.QuasiMeasurePreserving (Prod.map f g) (μ.prod μ') (ρ.prod ρ') := by
  refine ⟨hf.measurable.prodMap hg.measurable, Measure.AbsolutelyContinuous.mk fun s hs h0 => ?_⟩
  rw [Measure.map_apply (hf.measurable.prodMap hg.measurable) hs, Measure.measure_prod_null (hf.measurable.prodMap hg.measurable hs)]
  rw [Measure.measure_prod_null hs] at h0
  filter_upwards [hf.ae h0] with x hx
  exact hg.preimage_null hx

/-- **A null set of pairs is not seen at two different points of a loop.** -/
theorem quasi_pair {I : Type} [Fintype I] {i j : I} (hij : i ≠ j) :
    Measure.QuasiMeasurePreserving (fun ω : I → Y => (ω i, ω j)) (Measure.pi fun _ : I => ν) (ν.prod ν) := by
  classical
  have h1 : MeasurePreserving (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : I => Y) (fun k => k = i)) (Measure.pi fun _ : I => ν)
      ((Measure.pi fun _ : {k // k = i} => ν).prod (Measure.pi fun _ : {k // ¬k = i} => ν)) := by
    convert measurePreserving_piEquivPiSubtypeProd (fun _ : I => ν) (fun k => k = i)
  have h2 : Measure.QuasiMeasurePreserving (Prod.map (fun u : {k // k = i} → Y => u ⟨i, rfl⟩) (fun u : {k // ¬k = i} → Y => u ⟨j, hij.symm⟩))
      ((Measure.pi fun _ : {k // k = i} => ν).prod (Measure.pi fun _ : {k // ¬k = i} => ν)) (ν.prod ν) :=
    quasi_prodMap (Measure.quasiMeasurePreserving_eval (μ := fun _ : {k // k = i} => ν) ⟨i, rfl⟩)
      (Measure.quasiMeasurePreserving_eval (μ := fun _ : {k // ¬k = i} => ν) ⟨j, hij.symm⟩)
  exact h2.comp h1.quasiMeasurePreserving

theorem ae_pair {I : Type} [Fintype I] {i j : I} (hij : i ≠ j) {P : Y → Y → Prop} (h : ∀ᵐ p ∂ν.prod ν, P p.1 p.2) :
    ∀ᵐ ω ∂Measure.pi (fun _ : I => ν), P (ω i) (ω j) := (quasi_pair ν hij).ae h

/-! ## 4. Cycles of any length -/

/-- `∫ ∏_j K(ω_j, ω_{j+1})` over the cycles of `N` points. -/
def ncyc (N : ℕ) (K : Y → Y → ℝ≥0∞) : ℝ≥0∞ := ∫⁻ ω, ∏ j, K (ω j) (ω (finRotate N j)) ∂Measure.pi fun _ : Fin N => ν

/-- The iterated kernel, `n + 1` factors. -/
def itk (K : Y → Y → ℝ≥0∞) : ℕ → Y → Y → ℝ≥0∞
  | 0 => K
  | n + 1 => kc ν K (itk K n)

variable {ν} in
theorem measurable_itk {K : Y → Y → ℝ≥0∞} (hK : Measurable (uncurry K)) : ∀ n, Measurable (uncurry (itk ν K n))
  | 0 => hK
  | n + 1 => measurable_kc hK (measurable_itk hK n)

/-- The weight of the open path from `x` to `y` through `z`. -/
def wpath (K : Y → Y → ℝ≥0∞) : (n : ℕ) → Y → Y → (Fin n → Y) → ℝ≥0∞
  | 0, x, y, _ => K x y
  | n + 1, x, y, z => K x (z 0) * wpath K n (z 0) y (Fin.tail z)

theorem wpath_eq (K : Y → Y → ℝ≥0∞) (n : ℕ) (x y : Y) (z : Fin n → Y) :
    wpath K n x y z = ∏ t : Fin (n + 1), K ((Fin.cons x z : Fin (n + 1) → Y) t) ((Fin.snoc z y : Fin (n + 1) → Y) t) := by
  induction n generalizing x with
  | zero => simp [wpath, Fin.snoc]
  | succ n ih =>
    rw [wpath, ih]
    have h0 : (Fin.snoc z y : Fin (n + 2) → Y) 0 = z 0 := Fin.snoc_castSucc (α := fun _ => Y) y z 0
    have h1 := Fin.prod_univ_succ fun t : Fin (n + 2) => K ((Fin.cons x z : Fin (n + 2) → Y) t) ((Fin.snoc z y : Fin (n + 2) → Y) t)
    rw [h1, Fin.cons_zero, h0]
    congr 1
    refine Finset.prod_congr rfl fun t _ => ?_
    rw [Fin.cons_succ, Fin.cons_self_tail]
    congr 1
    refine Fin.lastCases ?_ (fun i => ?_) t
    · rw [Fin.snoc_last, Fin.succ_last, Fin.snoc_last]
    · rw [Fin.snoc_castSucc, Fin.succ_castSucc, Fin.snoc_castSucc]; rfl

theorem measurable_wpath {K : Y → Y → ℝ≥0∞} (hK : Measurable (uncurry K)) (n : ℕ) :
    Measurable fun p : Y × Y × (Fin n → Y) => wpath K n p.1 p.2.1 p.2.2 := by
  induction n with
  | zero => exact hK.comp (measurable_fst.prodMk measurable_snd.fst)
  | succ n ih =>
    have h0 : Measurable fun p : Y × Y × (Fin (n + 1) → Y) => p.2.2 0 := (measurable_pi_apply 0).comp measurable_snd.snd
    refine (hK.comp (measurable_fst.prodMk h0)).mul (ih.comp (h0.prodMk (measurable_snd.fst.prodMk ?_)))
    exact measurable_pi_lambda _ fun i => (measurable_pi_apply i.succ).comp measurable_snd.snd

theorem lint_cons {n : ℕ} {f : (Fin (n + 1) → Y) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ ω, f ω ∂Measure.pi (fun _ : Fin (n + 1) => ν) = ∫⁻ x, ∫⁻ z, f (Fin.cons x z) ∂Measure.pi (fun _ : Fin n => ν) ∂ν := by
  have hmp := (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => ν) 0).symm
  rw [lint_mp2 hmp hf]
  refine lintegral_congr fun x => lintegral_congr fun z => ?_
  exact congrArg f (Fin.insertNth_zero' x z)

theorem lint_wpath {K : Y → Y → ℝ≥0∞} (hK : Measurable (uncurry K)) (n : ℕ) (x y : Y) :
    ∫⁻ z, wpath K n x y z ∂Measure.pi (fun _ : Fin n => ν) = itk ν K n x y := by
  induction n generalizing x with
  | zero =>
    simp only [wpath, itk]
    rw [Measure.pi_of_empty (fun _ : Fin 0 => ν) default, lintegral_dirac]
  | succ n ih =>
    have hm : Measurable fun z : Fin (n + 1) → Y => wpath K (n + 1) x y z :=
      (measurable_wpath hK (n + 1)).comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
    rw [lint_cons ν hm]
    refine lintegral_congr fun z => ?_
    simp only [wpath, Fin.cons_zero, Fin.tail_cons]
    rw [lintegral_const_mul, ih z]
    exact (measurable_wpath hK n).comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))

theorem ncyc_eq {K : Y → Y → ℝ≥0∞} (hK : Measurable (uncurry K)) (n : ℕ) : ncyc ν (n + 1) K = ∫⁻ x, itk ν K n x x ∂ν := by
  unfold ncyc
  rw [lint_cons]
  · refine lintegral_congr fun x => ?_
    rw [← lint_wpath ν hK]
    refine lintegral_congr fun z => ?_
    rw [wpath_eq]
    refine Finset.prod_congr rfl fun t _ => ?_
    congr 1
    exact (congrFun (Fin.snoc_eq_cons_rotate (α := Y) z x) t).symm
  · exact Finset.measurable_fun_prod _ fun j _ => meas_pair hK _ _

variable {ν} in
theorem itk_symm_aux {K : Y → Y → ℝ≥0∞} (hK : Measurable (uncurry K)) (hs : ∀ x y, K x y = K y x) (n : ℕ) (x y : Y) :
    itk ν K n x y = itk ν K n y x := by
  rw [← lint_wpath ν hK, ← lint_wpath ν hK]
  have hr : MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _ : Fin n => Y) Fin.revPerm)
      (Measure.pi fun _ : Fin n => ν) (Measure.pi fun _ : Fin n => ν) := measurePreserving_piCongrLeft (fun _ : Fin n => ν) Fin.revPerm
  have hm : Measurable fun z => wpath K n x y z :=
    (measurable_wpath hK n).comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
  rw [lint_mp hr hm]
  refine lintegral_congr fun z => ?_
  have hv : ∀ i, (MeasurableEquiv.piCongrLeft (fun _ : Fin n => Y) Fin.revPerm) z i = z i.rev := fun i => by
    have := MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : Fin n => Y) Fin.revPerm z i.rev
    simpa using this
  rw [wpath_eq, wpath_eq, ← Equiv.prod_comp Fin.revPerm]
  refine Finset.prod_congr rfl fun t _ => ?_
  rw [hs]
  simp only [Fin.revPerm_apply]
  congr 1
  · refine Fin.cases ?_ (fun i => ?_) t
    · rw [Fin.rev_zero, Fin.snoc_last, Fin.cons_zero]
    · rw [Fin.rev_succ, Fin.snoc_castSucc, Fin.cons_succ, hv, Fin.rev_rev]
  · refine Fin.lastCases ?_ (fun i => ?_) t
    · rw [Fin.rev_last, Fin.snoc_last, Fin.cons_zero]
    · rw [Fin.rev_castSucc, Fin.snoc_castSucc, Fin.cons_succ, hv, Fin.rev_rev]

variable {ν} in
theorem HasK.iter {A : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν} {K : Y → Y → ℝ≥0∞} (h : HasK ν A K) : ∀ n, HasK ν (A ^ (n + 1)) (itk ν K n)
  | 0 => by rw [zero_add, pow_one]; exact h
  | n + 1 => by rw [pow_succ']; exact h.comp (h.iter n)

variable {ν} in
/-- The transposed kernel gives the adjoint. -/
theorem HasK.adj {A' A : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν} {K : Y → Y → ℝ≥0∞} (h : HasK ν A K) (h' : HasK ν A' fun x y => K y x)
    (f g : Lp ℂ 2 ν) : ⟪A' f, g⟫_ℂ = ⟪f, A g⟫_ℂ := by
  have hmf := Lp.aestronglyMeasurable f
  have hmg := Lp.aestronglyMeasurable g
  have hm : AEStronglyMeasurable (uncurry fun x y => conj (f x) * (((K x y).toReal : ℂ) * g y)) (ν.prod ν) := by
    refine (Complex.continuous_conj.comp_aestronglyMeasurable hmf.comp_fst).mul (AEStronglyMeasurable.mul ?_ hmg.comp_snd)
    exact (Complex.measurable_ofReal.comp h.meas.ennreal_toReal).aestronglyMeasurable
  have hint : Integrable (uncurry fun x y => conj (f x) * (((K x y).toReal : ℂ) * g y)) (ν.prod ν) := by
    refine ⟨hm, ?_⟩
    rw [HasFiniteIntegral, lintegral_prod _ hm.enorm]
    have hle : ∫⁻ x, ∫⁻ y, ‖conj (f x) * (((K x y).toReal : ℂ) * g y)‖ₑ ∂ν ∂ν ≤ ∫⁻ x, ‖f x‖ₑ * ∫⁻ y, K x y * ‖g y‖ₑ ∂ν ∂ν := by
      refine lintegral_mono fun x => ?_
      have hmy : AEMeasurable (fun y => K x y * ‖g y‖ₑ) ν := h.meas.of_uncurry_left.aemeasurable.mul hmg.enorm
      rw [← lintegral_const_mul'' _ hmy]
      refine lintegral_mono fun y => ?_
      simp only [enorm_mul, RCLike.enorm_conj]
      gcongr
      exact enorm_toReal_le _
    refine hle.trans_lt ?_
    have hmr : AEMeasurable (fun x => ∫⁻ y, K x y * ‖g y‖ₑ ∂ν) ν :=
      (h.meas.aemeasurable.mul (hmg.comp_snd).enorm : AEMeasurable (uncurry fun x y => K x y * ‖g y‖ₑ) (ν.prod ν)).lintegral_prod_right'
    have h1 := lint_cs hmf.enorm hmr
    have h2 : ∫⁻ x, (∫⁻ y, K x y * ‖g y‖ₑ ∂ν) ^ 2 ∂ν ≤ hsq ν K * ∫⁻ y, ‖g y‖ₑ ^ 2 ∂ν := by
      rw [hsq, ← lintegral_mul_const _ (measurable_row h.meas)]
      exact lintegral_mono fun x => lint_cs h.meas.of_uncurry_left.aemeasurable hmg.enorm
    have h3 := h1.trans_lt (ENNReal.mul_lt_top (lt_top_iff_ne_top.2 (enormsq_ne_top f))
      (h2.trans_lt (ENNReal.mul_lt_top (lt_top_iff_ne_top.2 h.fin) (lt_top_iff_ne_top.2 (enormsq_ne_top g)))))
    exact (ENNReal.pow_lt_top_iff.1 h3).resolve_right two_ne_zero
  have e1 : ⟪f, A g⟫_ℂ = ∫ x, ∫ y, conj (f x) * (((K x y).toReal : ℂ) * g y) ∂ν ∂ν := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [h.ae g] with x hx
    rw [hx, RCLike.inner_apply, integral_const_mul, mul_comm]
  have e2 : ⟪A' f, g⟫_ℂ = ∫ y, ∫ x, conj (f x) * (((K x y).toReal : ℂ) * g y) ∂ν ∂ν := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [h'.ae f] with y hy
    rw [hy, RCLike.inner_apply, ← integral_conj, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [map_mul, Complex.conj_ofReal]
    ring
  rw [e1, e2, integral_integral_swap hint]

variable {ν} in
/-- A symmetric kernel gives a symmetric operator. -/
theorem HasK.symm {A : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν} {K : Y → Y → ℝ≥0∞} (h : HasK ν A K) (hs : ∀ x y, K x y = K y x) (f g : Lp ℂ 2 ν) :
    ⟪A f, g⟫_ℂ = ⟪f, A g⟫_ℂ := by
  have e : (fun x y => K y x) = K := funext fun x => funext fun y => hs y x
  exact h.adj (by rw [e]; exact h) f g

variable {ν} in
/-- **One list of real numbers for the cycles of every length `N ≥ 2`**: the eigenvalues of the operator of a symmetric kernel. -/
theorem exists_eigen_ncyc [TopologicalSpace.SeparableSpace (Lp ℂ 2 ν)] {K : Y → Y → ℝ≥0∞} (hK : Measurable (uncurry K))
    (hs : ∀ x y, K x y = K y x) (hfin : hsq ν K ≠ ∞) :
    ∃ (ι : Type) (a : ι → ℝ), ∀ N, 2 ≤ N → HasSum (fun i => a i ^ N) (ncyc ν N K).toReal := by
  obtain ⟨A, hA⟩ := exists_hasK hK hfin
  obtain ⟨ι, e, lam, he⟩ := ManyPoints.exists_eigenbasis hA.compact fun f g => hA.symm hs f g
  have : Countable ι := ManyPoints.countable_of_orthonormal e.orthonormal
  have hself : ∀ i, ⟪e i, e i⟫_ℂ = 1 := fun i => by
    have := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (e i)
    rw [e.orthonormal.1 i] at this
    simpa using this
  have hreal : ∀ i, lam i = ((lam i).re : ℂ) := fun i => by
    have h1 := hA.symm hs (e i) (e i)
    rw [he, inner_smul_left, inner_smul_right, hself, mul_one, mul_one] at h1
    exact (Complex.conj_eq_iff_re.1 h1).symm
  have hp : ∀ (m : ℕ) i, (A ^ m) (e i) = lam i ^ m • e i := fun m i => by
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ', mul_apply_eq_comp, ih, map_smul, he i, smul_smul, pow_succ]
  refine ⟨ι, fun i => (lam i).re, fun N hN => ?_⟩
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 2 := ⟨N - 2, by omega⟩
  have h := hA.hasSum_inner (hA.iter n) e
  have hv : ncyc ν (n + 2) K = ∫⁻ x, ∫⁻ y, K x y * itk ν K n x y ∂ν ∂ν := by
    rw [ncyc_eq ν hK (n + 1)]
    exact lintegral_congr fun x => lintegral_congr fun z => by rw [itk_symm_aux hK hs n x z]
  rw [hv]
  refine h.congr_fun fun i => ?_
  rw [hp, he, inner_smul_left, inner_smul_right, hself, mul_one, hreal i, Complex.conj_ofReal, ← Complex.ofReal_pow, ← Complex.ofReal_mul,
    Complex.ofReal_re]
  ring

end RH.GravityLaw.CircleBox

#print axioms RH.GravityLaw.CircleBox.fold_iter
#print axioms RH.GravityLaw.CircleBox.cyc_trace
#print axioms RH.GravityLaw.CircleBox.ae_pair
#print axioms RH.GravityLaw.CircleBox.exists_eigen_ncyc
