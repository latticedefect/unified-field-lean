import Vendor.Whole.Dec25.YmChainJoins.LoopCut
import Vendor.Whole.Dec25.YmChainJoins.TwistTrace

/-!
# The second moment of a Polyakov loop on a box, in two cuts

On the box `n × a × b × c` let `P` be the product of the links along the closed line of length `a` in the second direction,
and `f(P) = Re tr P / N`.

* `loop_moment_ge`: for `a` even, `⟨f(P)²⟩ ≥ 1/d` at every coupling, `d` the number of coordinates of a unit vector `v(g)` with
  `f(g⁻¹h) = ⟨v(g), v(h)⟩` (`d = 4` for `SU(2)`). Cut across the line: the loop is two copies of its half (`loop_sq_ge`).
* `loop_moment_slice`: the same average is `∫ f(P(x))² K^n(x, x)` over one slice. Cut along the line.

Used by name: `siteZ`, `act4`, `cut`, `act4_cut`, `measurePreserving_cutLinks`, `boxSh`, `timeSh`, `sliceSh`, `siteKernel`
(`Vendor/Whole/Dec23/OneBox/`). New: the two cuts with the loop inserted.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 800000

noncomputable section

namespace RH.YmChainJoins

open MeasureTheory StatementsV3 Filter RH.TransferOperator RH.OneBox

/-- The product of `k` links in the direction `μ` from the site `x`. -/
def line4 {N : ℕ} {X : Type} (sh : Fin 4 → X → X) (U : X → Fin 4 → SUN N) (μ : Fin 4) : ℕ → X → SUN N
  | 0, _ => 1
  | k + 1, x => U x μ * line4 sh U μ k (sh μ x)

/-- The product of `k` links of a slice in the direction `i` from the site `x`. -/
def sline {N : ℕ} {S : Type} (sh : Fin 3 → S → S) (U : Links N S) (i : Fin 3) : ℕ → S → SUN N
  | 0, _ => 1
  | k + 1, x => U x i * sline sh U i k (sh i x)

theorem continuous_line4 {N : ℕ} {X : Type} (sh : Fin 4 → X → X) (μ : Fin 4) (k : ℕ) (x : X) :
    Continuous fun U : X → Fin 4 → SUN N => line4 sh U μ k x := by
  induction k generalizing x with
  | zero => exact continuous_const
  | succ k ih =>
    have h := ih (sh μ x)
    exact (show Continuous fun U : X → Fin 4 → SUN N => U x μ from (continuous_apply μ).comp (continuous_apply x)).mul h

theorem continuous_sline {N : ℕ} {S : Type} (sh : Fin 3 → S → S) (i : Fin 3) (k : ℕ) (x : S) :
    Continuous fun U : Links N S => sline sh U i k x := by
  induction k generalizing x with
  | zero => exact continuous_const
  | succ k ih =>
    have h := ih (sh i x)
    exact (show Continuous fun U : Links N S => U x i from (continuous_apply i).comp (continuous_apply x)).mul h

/-- The Haar measure on the configurations. -/
abbrev confM (N : ℕ) (X : Type) [Fintype X] : Measure (X → Fin 4 → SUN N) :=
  Measure.pi fun _ : X => Measure.pi fun _ : Fin 4 => sunHaar N

/-- **Relabelling the sites and the directions, with an observable.** -/
theorem obs_congr {N : ℕ} {X Y : Type} [Fintype X] [Fintype Y] (sh : Fin 4 → X → X) (shY : Fin 4 → Y → Y) (e : X ≃ Y)
    (σ : Equiv.Perm (Fin 4)) (h : ∀ μ x, e (sh μ x) = shY (σ μ) (e x)) (β : ℝ) (O : (X → Fin 4 → SUN N) → ℝ) :
    ∫ U, O U * Real.exp (-(β * act4 sh U)) ∂confM N X =
      ∫ V, O (fun x μ => V (e x) (σ μ)) * Real.exp (-(β * act4 shY V)) ∂confM N Y := by
  have m1 : MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _ : Y => Fin 4 → SUN N) e).symm (confM N Y) (confM N X) :=
    (measurePreserving_piCongrLeft (fun _ : Y => Measure.pi fun _ : Fin 4 => sunHaar N) e).symm _
  have m2 : MeasurePreserving
      (MeasurableEquiv.piCongrRight fun _ : X => (MeasurableEquiv.piCongrLeft (fun _ : Fin 4 => SUN N) σ).symm)
      (confM N X) (confM N X) :=
    measurePreserving_pi _ _ fun _ => (measurePreserving_piCongrLeft (fun _ : Fin 4 => sunHaar N) σ).symm _
  have m := m2.comp m1
  rw [← m.integral_comp' (f := (MeasurableEquiv.piCongrLeft (fun _ : Y => Fin 4 → SUN N) e).symm.trans
    (MeasurableEquiv.piCongrRight fun _ : X => (MeasurableEquiv.piCongrLeft (fun _ : Fin 4 => SUN N) σ).symm))]
  refine integral_congr_ae (Eventually.of_forall fun V => ?_)
  show O (fun x μ => V (e x) (σ μ)) * Real.exp (-(β * act4 sh fun x μ => V (e x) (σ μ))) = _
  congr 4
  unfold act4
  rw [← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← planes_perm (fun μ ν => plaq N (plaq4 shY V (e x) μ ν)) (fun μ ν => plaq4_swap shY V (e x) μ ν) σ]
  refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => ?_
  simp only [plaq4, h]

theorem line4_congr {N : ℕ} {X Y : Type} (sh : Fin 4 → X → X) (shY : Fin 4 → Y → Y) (e : X ≃ Y)
    (σ : Equiv.Perm (Fin 4)) (h : ∀ μ x, e (sh μ x) = shY (σ μ) (e x)) (V : Y → Fin 4 → SUN N) (μ : Fin 4) (k : ℕ) (x : X) :
    line4 sh (fun x μ => V (e x) (σ μ)) μ k x = line4 shY V (σ μ) k (e x) := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih => rw [line4, line4, ih, h]

section time

variable {N : ℕ} {S : Type} [Fintype S] (sh : Fin 3 → S → S) (β : ℝ)

theorem exp_eq_prod {n : ℕ} [NeZero n] (W : ZMod n → Rungs N S) (u : ZMod n → Links N S) :
    Real.exp (-(β * ∑ t : ZMod n, (sAct sh (u t) + tAct sh (u t) (W t) (u (t + 1))))) =
      ∏ t, stepW sh β (u t) (W t) (u (t + 1)) := by
  have hr : ∑ t, sAct sh (u (t + 1)) = ∑ t, sAct sh (u t) := Equiv.sum_comp (Equiv.addRight (1 : ZMod n)) fun t => sAct sh (u t)
  unfold stepW
  simp only [← Real.exp_add]
  rw [← Real.exp_sum]
  congr 1
  simp only [Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum]
  rw [hr]
  ring

theorem continuous_prodW {n : ℕ} [NeZero n] :
    Continuous fun p : (ZMod n → Links N S) × (ZMod n → Rungs N S) => ∏ t, stepW sh β (p.1 t) (p.2 t) (p.1 (t + 1)) :=
  continuous_finsetProd _ fun t _ => (continuous_stepW sh β).comp
    (f := fun p : (ZMod n → Links N S) × (ZMod n → Rungs N S) => (p.1 t, p.2 t, p.1 (t + 1)))
    (((continuous_apply t).comp continuous_fst).prodMk (((continuous_apply t).comp continuous_snd).prodMk
      ((continuous_apply (t + 1)).comp continuous_fst)))

/-- **The configurations in slices and rungs, with an observable.** -/
theorem obs_cut {n : ℕ} [NeZero n] {Ψ : (ZMod n → Rungs N S) → (ZMod n → Links N S) → ℝ}
    (hΨ : Continuous fun p : (ZMod n → Links N S) × (ZMod n → Rungs N S) => Ψ p.2 p.1) :
    ∫ U, Ψ (cut N n S U).1 (cut N n S U).2 * Real.exp (-(β * act4 (timeSh n sh) U)) ∂confM N (ZMod n × S) =
      ∫ u, ∫ W, Ψ W u * ∏ t, stepW sh β (u t) (W t) (u (t + 1)) ∂(Measure.pi fun _ : ZMod n => rungHaar N S)
        ∂(Measure.pi fun _ : ZMod n => linkHaar N S) := by
  let F : (ZMod n → Rungs N S) × (ZMod n → Links N S) → ℝ := fun p =>
    Ψ p.1 p.2 * ∏ t, stepW sh β (p.2 t) (p.1 t) (p.2 (t + 1))
  have h1 : ∫ U, Ψ (cut N n S U).1 (cut N n S U).2 * Real.exp (-(β * act4 (timeSh n sh) U)) ∂confM N (ZMod n × S) =
      ∫ p, F p ∂((Measure.pi fun _ : ZMod n => rungHaar N S).prod (Measure.pi fun _ : ZMod n => linkHaar N S)) := by
    rw [← (measurePreserving_cutLinks (N := N) (n := n) (S := S)).integral_comp' (f := cut N n S)]
    refine integral_congr_ae (Eventually.of_forall fun U => ?_)
    simp only [F, act4_cut, exp_eq_prod]
  have hc : Continuous fun p : (ZMod n → Links N S) × (ZMod n → Rungs N S) => F p.swap := hΨ.mul (continuous_prodW sh β)
  have hc' : Continuous F := hc.comp (f := Prod.swap) continuous_swap
  rw [h1, integral_prod_symm _ (hc'.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]

/-- **Cut along the line**: an observable of one slice. -/
theorem obs_slice (k : ℕ) {G : Links N S → ℝ} (hG : Continuous G) :
    ∫ U, G ((cut N (k + 1) S U).2 0) * Real.exp (-(β * act4 (timeSh (k + 1) sh) U)) ∂confM N (ZMod (k + 1) × S) =
      ∫ x, G x * iter (linkHaar N S) (siteKernel N sh β) k (x, x) ∂linkHaar N S := by
  rw [obs_cut sh β (Ψ := fun _ u => G (u 0)) (hG.comp ((continuous_apply 0).comp continuous_fst))]
  refine Eq.trans ?_ (integral_insert (μ := linkHaar N S) (siteKernel N sh β) hG k)
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  show ∫ W, G (u 0) * ∏ t, stepW sh β (u t) (W t) (u (t + 1)) ∂(Measure.pi fun _ : ZMod (k + 1) => rungHaar N S) =
    G (u 0) * ∏ t : ZMod (k + 1), siteKernel N sh β (u t, u (t + 1))
  rw [integral_const_mul, integral_fintype_prod_eq_prod (f := fun t (W : Rungs N S) => stepW sh β (u t) W (u (t + 1)))]
  congr 1
  refine Finset.prod_congr rfl fun t _ => ?_
  unfold stepW
  rw [siteKernel_apply, integral_mul_const, integral_const_mul]
  rfl

theorem chainW_eq_prod (k : ℕ) (U V : Links N S) (W : Fin (k + 1) → Rungs N S) (z : Fin k → Links N S) :
    chainW sh β k U V W z = ∏ t : Fin (k + 1),
      stepW sh β ((Fin.cons U z : Fin (k + 1) → Links N S) t) (W t) ((Fin.snoc z V : Fin (k + 1) → Links N S) t) := by
  induction k generalizing U with
  | zero => simp [chainW, Fin.snoc]
  | succ k ih =>
    rw [chainW, ih, Fin.prod_univ_succ (n := k + 1)]
    refine congrArg₂ (fun a b : ℝ => a * b) ?_ (Finset.prod_congr rfl fun t _ => ?_)
    · rw [Fin.cons_zero]
      congr 1
    · rw [Fin.cons_succ]
      have h1 : (Fin.cons (z 0) (Fin.tail z) : Fin (k + 1) → Links N S) = z := Fin.cons_self_tail z
      have h2 : (Fin.snoc (Fin.tail z) V : Fin (k + 1) → Links N S) t = (Fin.snoc z V : Fin (k + 2) → Links N S) t.succ := by
        refine Fin.lastCases ?_ (fun i => ?_) t
        · rw [Fin.snoc_last, Fin.succ_last, Fin.snoc_last]
        · rw [Fin.snoc_castSucc, Fin.succ_castSucc, Fin.snoc_castSucc]; rfl
      rw [h1, h2]
      rfl

theorem prod_chain (k : ℕ) (u : Fin (k + 1) → Links N S) (W : Fin (k + 1) → Rungs N S) :
    ∏ t : Fin (k + 1), stepW sh β (u t) (W t) (u (t + 1)) = chainW sh β k (u 0) (u 0) W (Fin.tail u) := by
  rw [chainW_eq_prod, Fin.cons_self_tail]
  refine Finset.prod_congr rfl fun t _ => ?_
  congr 1
  refine Fin.lastCases ?_ (fun i => ?_) t
  · rw [Fin.last_add_one, Fin.snoc_last]
  · rw [Fin.coeSucc_eq_succ, Fin.snoc_castSucc]; rfl

/-- **Cut across the line**: an observable of the product of the rungs. -/
theorem obs_loop (k : ℕ) {Φ : Rungs N S → ℝ} (hΦ : Continuous Φ) :
    ∫ U, Φ (chainP k (cut N (k + 1) S U).1) * Real.exp (-(β * act4 (timeSh (k + 1) sh) U)) ∂confM N (ZMod (k + 1) × S) =
      loopZ sh β k Φ := by
  have hP : Continuous fun W : ZMod (k + 1) → Rungs N S => Φ (chainP k W) := hΦ.comp (continuous_chainP k)
  refine (obs_cut (n := k + 1) sh β (Ψ := fun (W : Fin (k + 1) → Rungs N S) _ => Φ (chainP k W))
    (hP.comp continuous_snd)).trans ?_
  have hc : Continuous fun p : (Fin (k + 1) → Links N S) × (Fin (k + 1) → Rungs N S) =>
      Φ (chainP k p.2) * ∏ t : Fin (k + 1), stepW sh β (p.1 t) (p.2 t) (p.1 (t + 1)) :=
    (hP.comp continuous_snd).mul (continuous_prodW (n := k + 1) sh β)
  have h0 := integral_cons (linkHaar N S) k (F := fun u => ∫ W, Φ (chainP k W) *
    ∏ t : Fin (k + 1), stepW sh β (u t) (W t) (u (t + 1)) ∂(Measure.pi fun _ : Fin (k + 1) => rungHaar N S)) (contF _ hc)
  refine h0.trans ?_
  unfold loopZ
  refine integral_congr_ae (Eventually.of_forall fun U => ?_)
  simp only
  rw [← integral_chain sh β k hΦ U U]
  have h1 : ∀ (z : Fin k → Links N S) (W : Fin (k + 1) → Rungs N S),
      ∏ t : Fin (k + 1), stepW sh β ((Fin.cons U z : Fin (k + 1) → Links N S) t) (W t)
        ((Fin.cons U z : Fin (k + 1) → Links N S) (t + 1)) = chainW sh β k U U W z := fun z W => by
    rw [prod_chain, Fin.cons_zero, Fin.tail_cons]
  simp only [h1]
  refine swapF _ _ (f := fun (z : Fin k → Links N S) (W : Fin (k + 1) → Rungs N S) => Φ (chainP k W) * chainW sh β k U U W z) ?_
  exact (hP.comp continuous_snd).mul ((continuous_chainW sh β k).comp
    (f := fun p : (Fin k → Links N S) × (Fin (k + 1) → Rungs N S) => (U, U, p.2, p.1))
    (continuous_const.prodMk (continuous_const.prodMk (continuous_snd.prodMk continuous_fst))))

/-- The closed line in time is the product of the rungs. -/
theorem line4_time (n : ℕ) (U : ZMod (n + 1) × S → Fin 4 → SUN N) (p : S) (j i : ℕ) :
    line4 (timeSh (n + 1) sh) U 0 (j + 1) ((i : ZMod (n + 1)), p) =
      chainP j (fun l : Fin (j + 1) => (cut N (n + 1) S U).1 ((i + (l : ℕ) : ℕ) : ZMod (n + 1))) p := by
  induction j generalizing i with
  | zero => simp [line4, chainP, cut_fst]
  | succ j ih =>
    have h1 : timeSh (n + 1) sh 0 ((i : ZMod (n + 1)), p) = (((i + 1 : ℕ) : ZMod (n + 1)), p) := by
      show ((i : ZMod (n + 1)) + 1, p) = _
      push_cast; rfl
    rw [line4, h1, ih]
    refine congrArg₂ (fun a b : SUN N => a * b) ?_ (congrArg (fun g => chainP j g p) (funext fun l => ?_))
    · simp [cut_fst]
    · show _ = (cut N (n + 1) S U).1 ((i + ((l.succ : Fin (j + 2)) : ℕ) : ℕ) : ZMod (n + 1))
      rw [Fin.val_succ, show i + 1 + (l : ℕ) = i + ((l : ℕ) + 1) by ring]

theorem line4_loop (k : ℕ) (U : ZMod (k + 1) × S → Fin 4 → SUN N) (p : S) :
    line4 (timeSh (k + 1) sh) U 0 (k + 1) (0, p) = chainP k (cut N (k + 1) S U).1 p := by
  have h := line4_time sh k U p k 0
  rw [Nat.cast_zero] at h
  rw [h]
  have e : (fun l : Fin (k + 1) => (cut N (k + 1) S U).1 ((0 + (l : ℕ) : ℕ) : ZMod (k + 1))) = (cut N (k + 1) S U).1 := by
    funext l
    refine congrArg (cut N (k + 1) S U).1 ?_
    rw [zero_add]
    exact ZMod.natCast_zmod_val (n := k + 1) l
  rw [e]

/-- A line in a direction of the slice stays in the slice. -/
theorem line4_slice (n : ℕ) [NeZero n] (U : ZMod n × S → Fin 4 → SUN N) (i : Fin 3) (k : ℕ) (t : ZMod n) (p : S) :
    line4 (timeSh n sh) U i.succ k (t, p) = sline sh ((cut N n S U).2 t) i k p := by
  induction k generalizing p with
  | zero => rfl
  | succ k ih =>
    have h1 : timeSh n sh i.succ (t, p) = (t, sh i p) := rfl
    rw [line4, sline, h1, ih]
    rfl

end time

/-! ## On a box -/

section box

variable {N : ℕ} (β : ℝ) {f : SUN N → ℝ}

/-- The second moment of the loop of length `a` in the second direction, times the partition function. -/
def loopMoment (N : ℕ) (β : ℝ) (f : SUN N → ℝ) (n a b c : ℕ) (x : Fin n × Fin a × Fin b × Fin c) : ℝ :=
  ∫ U, f (line4 (boxSh n a b c) U 1 a x) ^ 2 * Real.exp (-(β * act4 (boxSh n a b c) U)) ∂confM N (Fin n × Fin a × Fin b × Fin c)

/-- **Cut along the line**: the moment is an average over one slice. -/
theorem loop_moment_slice (hf : Continuous f) (k a b c : ℕ) (p : Fin a × Fin b × Fin c) :
    loopMoment N β f (k + 1) a b c (0, p) =
      ∫ x, f (sline (sliceSh a b c) x 0 a p) ^ 2 * iter (linkHaar N _) (siteKernel N (sliceSh a b c) β) k (x, x)
        ∂linkHaar N (Fin a × Fin b × Fin c) := by
  unfold loopMoment
  let e : Fin (k + 1) × Fin a × Fin b × Fin c ≃ ZMod (k + 1) × Fin a × Fin b × Fin c :=
    Equiv.refl (Fin (k + 1) × Fin a × Fin b × Fin c)
  have h : ∀ (μ : Fin 4) (x : Fin (k + 1) × Fin a × Fin b × Fin c),
      e (boxSh (k + 1) a b c μ x) = timeSh (k + 1) (sliceSh a b c) ((Equiv.refl _ : Equiv.Perm (Fin 4)) μ) (e x) :=
    fun μ x => by
    refine Fin.cases ?_ (fun i => ?_) μ
    · exact Prod.ext (finRotate_apply x.1) rfl
    · rfl
  rw [obs_congr (boxSh (k + 1) a b c) (timeSh (k + 1) (sliceSh a b c)) e (Equiv.refl _) h β]
  simp only [line4_congr (boxSh (k + 1) a b c) (timeSh (k + 1) (sliceSh a b c)) e (Equiv.refl _) h]
  rw [← obs_slice (sliceSh a b c) β k (G := fun x => f (sline (sliceSh a b c) x 0 a p) ^ 2)
    ((hf.comp (continuous_sline _ _ _ _)).pow 2)]
  refine integral_congr_ae (Eventually.of_forall fun U => ?_)
  simp only
  congr 3
  exact line4_slice (sliceSh a b c) (k + 1) U 0 a 0 p

/-- **Cut across the line**: `⟨f(P)²⟩ ≥ 1/d` on a line of even length, at every coupling. -/
theorem loop_moment_ge {ι : Type} [Fintype ι] {v : ι → SUN N → ℝ} (hv : ∀ j, Continuous (v j))
    (h1 : ∀ g, ∑ j, v j g * v j g = 1) (hf : ∀ g h, f (g⁻¹ * h) = ∑ j, v j g * v j h) (hfc : Continuous f)
    (n m b c : ℕ) (t : Fin n) (y : Fin b) (w : Fin c) :
    boxZ N β n (m + m + 2) b c ≤ Fintype.card ι * loopMoment N β f n (m + m + 2) b c (t, 0, y, w) := by
  set k := m + m + 1 with hk
  set e : Fin n × Fin (k + 1) × Fin b × Fin c ≃ ZMod (k + 1) × Fin n × Fin b × Fin c :=
    ⟨fun p => (p.2.1, p.1, p.2.2), fun p => (p.2.1, p.1, p.2.2), fun _ => rfl, fun _ => rfl⟩ with he
  have h : ∀ (μ : Fin 4) (x : Fin n × Fin (k + 1) × Fin b × Fin c),
      e (boxSh n (k + 1) b c μ x) = timeSh (k + 1) (sliceSh n b c) (Equiv.swap 0 1 μ) (e x) := fun μ x => by
    fin_cases μ
    · rfl
    · exact Prod.ext (finRotate_apply x.2.1) rfl
    · rfl
    · rfl
  have hZ : boxZ N β n (k + 1) b c = loopZ (N := N) (sliceSh n b c) β k fun _ => 1 := by
    rw [← obs_loop (sliceSh n b c) β k continuous_const]
    have := obs_congr (N := N) _ (timeSh (k + 1) (sliceSh n b c)) e (Equiv.swap 0 1) h β fun _ => 1
    refine Eq.trans ?_ this
    unfold boxZ siteZ
    simp only [one_mul]
  have hM : loopMoment N β f n (k + 1) b c (t, 0, y, w) =
      loopZ (sliceSh n b c) β k fun h => f (h (t, y, w)) ^ 2 := by
    rw [← obs_loop (sliceSh n b c) β k (Φ := fun h => f (h (t, y, w)) ^ 2) ((hfc.comp (f := fun h : Rungs N _ => h (t, y, w)) (continuous_apply (t, y, w))).pow 2)]
    unfold loopMoment
    rw [obs_congr _ (timeSh (k + 1) (sliceSh n b c)) e (Equiv.swap 0 1) h β]
    simp only [line4_congr _ (timeSh (k + 1) (sliceSh n b c)) e (Equiv.swap 0 1) h]
    refine integral_congr_ae (Eventually.of_forall fun U => ?_)
    simp only
    congr 3
    exact line4_loop (sliceSh n b c) k U (t, y, w)
  show boxZ N β n (k + 1) b c ≤ _ * loopMoment N β f n (k + 1) b c (t, 0, y, w)
  rw [hZ, hM]
  exact loop_sq_ge (sliceSh n b c) β hv h1 hf hfc m (t, y, w)

end box

end RH.YmChainJoins

#print axioms RH.YmChainJoins.loop_moment_slice
#print axioms RH.YmChainJoins.loop_moment_ge
