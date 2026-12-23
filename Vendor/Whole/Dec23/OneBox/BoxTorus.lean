import Vendor.Whole.Dec23.OneBox.SiteKernel
import Vendor.Whole.Dec23.OneBox.Doubling
import Mathlib.Logic.Equiv.Fin.Rotate

/-!
# The 4D Wilson partition function on a box with four sides

* `siteZ N sh β`: the Wilson partition function on a finite set of sites `X` with four shifts `sh μ : X → X`. On `(ℤ/L)⁴`
  it is `wilsonPartitionFunction N L β` (`siteZ_wilson`).
* `siteZ_congr`: it is unchanged by a relabelling of the sites and an exchange of the four directions.
* `siteZ_time`: on `ℤ/n × S` it is the cyclic integral of the transfer kernel of the slice `S`.
* `boxZ N β t a b c`: the partition function on the periodic box `t × a × b × c`.
* `box_boxZ`: for `β ≥ 0`, `boxZ N β` satisfies `RH.OneBox.Box`.
* `boxZ_cube`: the cyclic integral of `transferKernel N L β` over `n` slices is `boxZ N β n L L L`.

Why it is here: these are the hypotheses of `Box.purity_cube` for the lattice of `Statements.lean`, so one box of it
controls every larger cube.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RH.OneBox

open MeasureTheory StatementsV3 Filter RH.TransferOperator

/-! ## Any finite set of sites -/

section sites

variable {N : ℕ} {X : Type} (sh : Fin 4 → X → X)

/-- The holonomy of the plaquette at `x` in the directions `μ`, `ν`. -/
def plaq4 (U : X → Fin 4 → SUN N) (x : X) (μ ν : Fin 4) : SUN N :=
  U x μ * U (sh μ x) ν * (U (sh ν x) μ)⁻¹ * (U x ν)⁻¹

theorem plaq4_swap (U : X → Fin 4 → SUN N) (x : X) (μ ν : Fin 4) :
    plaq N (plaq4 sh U x μ ν) = plaq N (plaq4 sh U x ν μ) := by
  rw [← plaq_inv]
  congr 1
  unfold plaq4
  group

theorem continuous_plaq4 (x : X) (μ ν : Fin 4) : Continuous fun U : X → Fin 4 → SUN N => plaq N (plaq4 sh U x μ ν) := by
  unfold plaq4
  exact (continuous_plaq N).comp (by fun_prop)

variable [Fintype X]

/-- The action density summed over the sites and the six planes. -/
noncomputable def act4 (U : X → Fin 4 → SUN N) : ℝ :=
  ∑ x : X, ∑ μ : Fin 4, ∑ ν ∈ Finset.univ.filter (fun ν : Fin 4 => μ < ν), plaq N (plaq4 sh U x μ ν)

theorem continuous_act4 : Continuous (act4 (N := N) sh) :=
  continuous_finsetSum _ fun x _ => continuous_finsetSum _ fun μ _ => continuous_finsetSum _ fun ν _ =>
    continuous_plaq4 sh x μ ν

/-- **The Wilson partition function** on the sites `X` with the shifts `sh`. -/
noncomputable def siteZ (N : ℕ) (sh : Fin 4 → X → X) (β : ℝ) : ℝ :=
  ∫ U : X → Fin 4 → SUN N, Real.exp (-(β * act4 sh U)) ∂Measure.pi fun _ : X => Measure.pi fun _ : Fin 4 => sunHaar N

/-- On `(ℤ/L)⁴` it is the partition function of `Statements.lean`. -/
theorem siteZ_wilson (N L : ℕ) [NeZero L] (β : ℝ) :
    siteZ N (fun μ (x : LatticeSite L) => latticeShift x μ) β = wilsonPartitionFunction N L β := rfl

theorem siteZ_pos (β : ℝ) : 0 < siteZ N sh β :=
  integral_exp_pos (((Real.continuous_exp.comp (continuous_const.mul (continuous_act4 sh)).neg)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _))

/-- A sum over the six planes does not see an exchange of the directions. -/
theorem planes_perm (f : Fin 4 → Fin 4 → ℝ) (hf : ∀ μ ν, f μ ν = f ν μ) (σ : Equiv.Perm (Fin 4)) :
    ∑ μ : Fin 4, ∑ ν ∈ Finset.univ.filter (fun ν : Fin 4 => μ < ν), f (σ μ) (σ ν) =
      ∑ μ : Fin 4, ∑ ν ∈ Finset.univ.filter (fun ν : Fin 4 => μ < ν), f μ ν := by
  have key : ∀ g : Fin 4 → Fin 4 → ℝ, (∀ μ ν, g μ ν = g ν μ) →
      2 * ∑ μ : Fin 4, ∑ ν ∈ Finset.univ.filter (fun ν : Fin 4 => μ < ν), g μ ν =
        ∑ μ : Fin 4, ∑ ν : Fin 4, g μ ν - ∑ μ : Fin 4, g μ μ := fun g hg => by
    simp only [Finset.sum_filter, Fin.sum_univ_four]
    simp [hg 1 0, hg 2 0, hg 3 0, hg 2 1, hg 3 1, hg 3 2]
    ring
  have h1 := key (fun μ ν => f (σ μ) (σ ν)) fun _ _ => hf _ _
  have h2 := key f hf
  have h3 : ∑ μ : Fin 4, ∑ ν : Fin 4, f (σ μ) (σ ν) = ∑ μ : Fin 4, ∑ ν : Fin 4, f μ ν := by
    rw [Equiv.sum_comp σ fun μ => ∑ ν, f μ (σ ν)]
    exact Finset.sum_congr rfl fun μ _ => Equiv.sum_comp σ (f μ)
  have h4 : ∑ μ : Fin 4, f (σ μ) (σ μ) = ∑ μ : Fin 4, f μ μ := Equiv.sum_comp σ fun μ => f μ μ
  linarith

/-- **Relabelling the sites and exchanging the directions.** -/
theorem siteZ_congr {Y : Type} [Fintype Y] (shY : Fin 4 → Y → Y) (e : X ≃ Y) (σ : Equiv.Perm (Fin 4))
    (h : ∀ μ x, e (sh μ x) = shY (σ μ) (e x)) (β : ℝ) : siteZ N sh β = siteZ N shY β := by
  have m1 : MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _ : Y => Fin 4 → SUN N) e).symm
      (Measure.pi fun _ : Y => Measure.pi fun _ : Fin 4 => sunHaar N)
      (Measure.pi fun _ : X => Measure.pi fun _ : Fin 4 => sunHaar N) :=
    (measurePreserving_piCongrLeft (fun _ : Y => Measure.pi fun _ : Fin 4 => sunHaar N) e).symm _
  have m2 : MeasurePreserving
      (MeasurableEquiv.piCongrRight fun _ : X => (MeasurableEquiv.piCongrLeft (fun _ : Fin 4 => SUN N) σ).symm)
      (Measure.pi fun _ : X => Measure.pi fun _ : Fin 4 => sunHaar N)
      (Measure.pi fun _ : X => Measure.pi fun _ : Fin 4 => sunHaar N) :=
    measurePreserving_pi _ _ fun _ => (measurePreserving_piCongrLeft (fun _ : Fin 4 => sunHaar N) σ).symm _
  have m := m2.comp m1
  unfold siteZ
  rw [← m.integral_comp' (f := (MeasurableEquiv.piCongrLeft (fun _ : Y => Fin 4 → SUN N) e).symm.trans
    (MeasurableEquiv.piCongrRight fun _ : X => (MeasurableEquiv.piCongrLeft (fun _ : Fin 4 => SUN N) σ).symm))]
  refine integral_congr_ae (Eventually.of_forall fun V => ?_)
  show Real.exp (-(β * act4 sh fun x μ => V (e x) (σ μ))) = Real.exp (-(β * act4 shY V))
  congr 3
  unfold act4
  rw [← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← planes_perm (fun μ ν => plaq N (plaq4 shY V (e x) μ ν)) (fun μ ν => plaq4_swap shY V (e x) μ ν) σ]
  refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => ?_
  simp only [plaq4, h]

end sites

/-! ## Time and a slice -/

section time

variable {N n : ℕ} {S : Type} (sh : Fin 3 → S → S)

/-- The shifts of the sites `ℤ/n × S`: the direction `0` is time. -/
def timeSh (n : ℕ) (sh : Fin 3 → S → S) : Fin 4 → ZMod n × S → ZMod n × S :=
  Fin.cases (fun p => (p.1 + 1, p.2)) fun i p => (p.1, sh i p.2)

variable [Fintype S] [NeZero n]

/-- Cutting a function on `ℤ/n × S` into slices preserves the product measure. -/
theorem measurePreserving_cut {α : Type*} [MeasurableSpace α] (ν : Measure α) [IsProbabilityMeasure ν] :
    MeasurePreserving (MeasurableEquiv.curry (ZMod n) S α) (Measure.pi fun _ => ν)
      (Measure.pi fun _ => Measure.pi fun _ => ν) := by
  refine MeasurePreserving.symm (MeasurableEquiv.curry (ZMod n) S α).symm
    ⟨(MeasurableEquiv.curry (ZMod n) S α).symm.measurable, ?_⟩
  refine (Measure.pi_eq fun s hs => ?_).symm
  rw [MeasurableEquiv.map_apply]
  have h : (MeasurableEquiv.curry (ZMod n) S α).symm ⁻¹' Set.univ.pi s =
      Set.univ.pi fun t => Set.univ.pi fun x => s (t, x) := by
    ext f
    simp only [Set.mem_preimage, Set.mem_univ_pi]
    exact ⟨fun hf t x => hf (t, x), fun hf y => hf y.1 y.2⟩
  rw [h, Measure.pi_pi]
  simp only [Measure.pi_pi]
  rw [← Fintype.prod_prod_type']

/-- The time links and the slices of a configuration on `ℤ/n × S`. -/
noncomputable def cut (N n : ℕ) (S : Type) [Fintype S] [NeZero n] :
    (ZMod n × S → Fin 4 → SUN N) ≃ᵐ (ZMod n → Rungs N S) × (ZMod n → Links N S) :=
  ((MeasurableEquiv.piCongrRight fun _ : ZMod n × S => MeasurableEquiv.piFinSuccAbove (fun _ : Fin 4 => SUN N) 0).trans
    (MeasurableEquiv.arrowProdEquivProdArrow (SUN N) (Fin 3 → SUN N) (ZMod n × S))).trans
    (MeasurableEquiv.prodCongr (MeasurableEquiv.curry (ZMod n) S (SUN N)) (MeasurableEquiv.curry (ZMod n) S (Fin 3 → SUN N)))

theorem cut_fst (U : ZMod n × S → Fin 4 → SUN N) (t : ZMod n) (x : S) : (cut N n S U).1 t x = U (t, x) 0 := rfl

theorem cut_snd (U : ZMod n × S → Fin 4 → SUN N) (t : ZMod n) (x : S) (i : Fin 3) :
    (cut N n S U).2 t x i = U (t, x) i.succ := rfl

theorem measurePreserving_cutLinks : MeasurePreserving (cut N n S)
    (Measure.pi fun _ : ZMod n × S => Measure.pi fun _ : Fin 4 => sunHaar N)
    ((Measure.pi fun _ : ZMod n => rungHaar N S).prod (Measure.pi fun _ : ZMod n => linkHaar N S)) := by
  have h1 : MeasurePreserving
      (MeasurableEquiv.piCongrRight fun _ : ZMod n × S => MeasurableEquiv.piFinSuccAbove (fun _ : Fin 4 => SUN N) 0)
      (Measure.pi fun _ : ZMod n × S => Measure.pi fun _ : Fin 4 => sunHaar N)
      (Measure.pi fun _ : ZMod n × S => (sunHaar N).prod (Measure.pi fun _ : Fin 3 => sunHaar N)) :=
    measurePreserving_pi _ _ fun _ => measurePreserving_piFinSuccAbove (fun _ : Fin 4 => sunHaar N) 0
  have h2 := measurePreserving_arrowProdEquivProdArrow (SUN N) (Fin 3 → SUN N) (ZMod n × S)
    (fun _ => sunHaar N) (fun _ => Measure.pi fun _ : Fin 3 => sunHaar N)
  have h3 := (measurePreserving_cut (n := n) (S := S) (sunHaar N)).prod
    (measurePreserving_cut (n := n) (S := S) (Measure.pi fun _ : Fin 3 => sunHaar N))
  exact (h3.comp h2).comp h1

/-- **The action in slices.** -/
theorem act4_cut (U : ZMod n × S → Fin 4 → SUN N) :
    act4 (timeSh n sh) U =
      ∑ t : ZMod n, (sAct sh ((cut N n S U).2 t) + tAct sh ((cut N n S U).2 t) ((cut N n S U).1 t) ((cut N n S U).2 (t + 1))) := by
  unfold act4
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun t _ => ?_
  unfold sAct tAct
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Fin.sum_univ_succ (n := 3), add_comm]
  refine congrArg₂ (· + ·) ?_ ?_
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_filter, Finset.sum_filter, Fin.sum_univ_succ (n := 3)]
    simp only [Fin.not_lt_zero, if_false, zero_add, Fin.succ_lt_succ_iff]
    exact Finset.sum_congr rfl fun j _ => rfl
  · rw [Finset.sum_filter, Fin.sum_univ_succ (n := 3)]
    simp only [lt_irrefl, if_false, zero_add, Fin.succ_pos, if_true]
    exact Finset.sum_congr rfl fun i _ => rfl

/-- **On `ℤ/n × S` the partition function is the cyclic integral of the transfer kernel of `S`.** -/
theorem siteZ_time (β : ℝ) : siteZ N (timeSh n sh) β = cyclic (linkHaar N S) (siteKernel N sh β) n := by
  let F : (ZMod n → Rungs N S) × (ZMod n → Links N S) → ℝ := fun p =>
    Real.exp (-(β * ∑ t : ZMod n, (sAct sh (p.2 t) + tAct sh (p.2 t) (p.1 t) (p.2 (t + 1)))))
  have h1 : siteZ N (timeSh n sh) β =
      ∫ p, F p ∂((Measure.pi fun _ : ZMod n => rungHaar N S).prod (Measure.pi fun _ : ZMod n => linkHaar N S)) := by
    rw [← (measurePreserving_cutLinks (N := N) (n := n) (S := S)).integral_comp' (f := cut N n S)]
    unfold siteZ
    refine integral_congr_ae (Eventually.of_forall fun U => ?_)
    simp only [F, act4_cut]
  have hc : Continuous F := by
    refine Real.continuous_exp.comp (continuous_const.mul (continuous_finsetSum _ fun t _ => ?_)).neg
    refine ((continuous_sAct sh).comp (by fun_prop)).add ?_
    exact (continuous_tAct sh).comp
      (f := fun p : (ZMod n → Rungs N S) × (ZMod n → Links N S) => ((p.2 t, p.2 (t + 1)), p.1 t)) (by fun_prop)
  rw [h1, integral_prod_symm _ (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
  unfold cyclic
  refine integral_congr_ae (Eventually.of_forall fun U => ?_)
  show ∫ W, F (W, U) ∂(Measure.pi fun _ : ZMod n => rungHaar N S) = ∏ t, siteKernel N sh β (U t, U (t + 1))
  have hF : ∀ W : ZMod n → Rungs N S, F (W, U) =
      (∏ t, Real.exp (-(β * sAct sh (U t)))) * ∏ t, Real.exp (-(β * tAct sh (U t) (W t) (U (t + 1)))) := fun W => by
    rw [← Real.exp_sum, ← Real.exp_sum, ← Real.exp_add]
    refine congrArg Real.exp ?_
    show -(β * ∑ t : ZMod n, (sAct sh (U t) + tAct sh (U t) (W t) (U (t + 1)))) = _
    rw [Finset.sum_add_distrib, Finset.sum_neg_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    ring
  simp only [hF]
  rw [integral_const_mul, integral_fintype_prod_eq_prod
    (f := fun t (W : Rungs N S) => Real.exp (-(β * tAct sh (U t) W (U (t + 1)))))]
  have hsq : ∏ t, Real.exp (-(β * sAct sh (U t))) =
      (∏ t, Real.exp (-(β / 2 * sAct sh (U t)))) * ∏ t, Real.exp (-(β / 2 * sAct sh (U (t + 1)))) := by
    have hr : ∏ t, Real.exp (-(β / 2 * sAct sh (U (t + 1)))) = ∏ t, Real.exp (-(β / 2 * sAct sh (U t))) :=
      Equiv.prod_comp (Equiv.addRight (1 : ZMod n)) fun t => Real.exp (-(β / 2 * sAct sh (U t)))
    rw [hr, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun t _ => ?_
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hsq, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun t _ => ?_
  rw [siteKernel_apply]
  unfold stepKernel
  ring

/-- For `β ≥ 0` the partition functions on `n` slices are the sums of the powers of eigenvalues `λ_i ≥ 0`. -/
theorem spectral_time {β : ℝ} (hβ : 0 ≤ β) {z : ℕ → ℝ}
    (hz : ∀ n [NeZero n], z n = siteZ N (timeSh n sh) β) : Spectral z := by
  obtain ⟨ι, -, e, lam, he, hs⟩ := hasSum_eigenvalues (linkHaar N S) (K := siteKernel N sh β) (siteKernel_symm sh β)
  refine ⟨ι, lam, fun i => ?_, fun n hn => ?_⟩
  · have h := siteKernel_nonneg sh hβ (e i)
    rw [he, inner_smul_right, real_inner_self_eq_norm_sq, e.orthonormal.1 i] at h
    simpa using h
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    rw [hz (m + 2), siteZ_time]
    exact hs m

end time

/-! ## Boxes -/

/-- The three shifts of the slice `a × b × c`. -/
def sliceSh (a b c : ℕ) : Fin 3 → Fin a × Fin b × Fin c → Fin a × Fin b × Fin c :=
  ![fun p => (finRotate a p.1, p.2), fun p => (p.1, finRotate b p.2.1, p.2.2), fun p => (p.1, p.2.1, finRotate c p.2.2)]

/-- The four shifts of the box `t × a × b × c`. -/
def boxSh (t a b c : ℕ) : Fin 4 → Fin t × Fin a × Fin b × Fin c → Fin t × Fin a × Fin b × Fin c :=
  Fin.cases (fun p => (finRotate t p.1, p.2)) fun i p => (p.1, sliceSh a b c i p.2)

/-- **The Wilson partition function on the periodic box `t × a × b × c`.** -/
noncomputable def boxZ (N : ℕ) (β : ℝ) (t a b c : ℕ) : ℝ := siteZ N (boxSh t a b c) β

theorem boxZ_time (N : ℕ) (β : ℝ) (n a b c : ℕ) [NeZero n] :
    boxZ N β n a b c = siteZ N (timeSh n (sliceSh a b c)) β := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  refine siteZ_congr _ _ (Equiv.refl (Fin (m + 1) × Fin a × Fin b × Fin c)) (Equiv.refl _) (fun μ x => ?_) β
  refine Fin.cases ?_ (fun i => ?_) μ
  · exact Prod.ext (finRotate_apply x.1) rfl
  · rfl

/-- **The partition function on boxes satisfies the hypotheses of the doubling criterion.** -/
theorem box_boxZ (N : ℕ) {β : ℝ} (hβ : 0 ≤ β) : Box (boxZ N β) where
  pos _ _ _ _ := siteZ_pos _ β
  spec a b c := spectral_time (sliceSh a b c) hβ fun n _ => boxZ_time N β n a b c
  swap₁ t a b c := by
    refine siteZ_congr _ _ ⟨fun p => (p.2.1, p.1, p.2.2), fun p => (p.2.1, p.1, p.2.2), fun _ => rfl, fun _ => rfl⟩
      (Equiv.swap 0 1) (fun μ x => ?_) β
    fin_cases μ <;> rfl
  swap₂ t a b c := by
    refine siteZ_congr _ _
      ⟨fun p => (p.1, p.2.2.1, p.2.1, p.2.2.2), fun p => (p.1, p.2.2.1, p.2.1, p.2.2.2), fun _ => rfl, fun _ => rfl⟩
      (Equiv.swap 1 2) (fun μ x => ?_) β
    fin_cases μ <;> rfl
  swap₃ t a b c := by
    refine siteZ_congr _ _
      ⟨fun p => (p.1, p.2.1, p.2.2.2, p.2.2.1), fun p => (p.1, p.2.1, p.2.2.2, p.2.2.1), fun _ => rfl, fun _ => rfl⟩
      (Equiv.swap 2 3) (fun μ x => ?_) β
    fin_cases μ <;> rfl

/-- The sites `(ℤ/L)³` as a box. -/
def cubeSites (l : ℕ) : SliceSite (l + 1) ≃ Fin (l + 1) × Fin (l + 1) × Fin (l + 1) where
  toFun x := (x 0, x 1, x 2)
  invFun p := ![p.1, p.2.1, p.2.2]
  left_inv x := by funext i; fin_cases i <;> rfl
  right_inv _ := rfl

theorem cubeSites_shift (l : ℕ) (i : Fin 3) (x : SliceSite (l + 1)) :
    cubeSites l (sliceShift x i) = sliceSh (l + 1) (l + 1) (l + 1) i (cubeSites l x) := by
  have same : ∀ i : Fin 3, (sliceShift x i) i = finRotate (l + 1) (x i) := fun i => by
    show x i + (Pi.single i 1 : SliceSite (l + 1)) i = _
    rw [Pi.single_eq_same]
    exact (finRotate_apply _).symm
  have ne : ∀ i j : Fin 3, j ≠ i → (sliceShift x i) j = x j := fun i j h => by
    show x j + (Pi.single i 1 : SliceSite (l + 1)) j = _
    rw [Pi.single_eq_of_ne h, add_zero]
  fin_cases i
  · exact Prod.ext (same 0) (Prod.ext (ne 0 1 (by decide)) (ne 0 2 (by decide)))
  · exact Prod.ext (ne 1 0 (by decide)) (Prod.ext (same 1) (ne 1 2 (by decide)))
  · exact Prod.ext (ne 2 0 (by decide)) (Prod.ext (ne 2 1 (by decide)) (same 2))

/-- **`n` slices of the cubic lattice are the box `n × L × L × L`.** -/
theorem boxZ_cube (N L : ℕ) [NeZero L] (β : ℝ) (n : ℕ) [NeZero n] :
    cyclic (sliceHaar N L) (transferKernel N L β) n = boxZ N β n L L L := by
  have h : cyclic (sliceHaar N L) (transferKernel N L β) n =
      siteZ N (timeSh n fun i (x : SliceSite L) => sliceShift x i) β :=
    (siteZ_time (n := n) (fun i (x : SliceSite L) => sliceShift x i) β).symm
  rw [h, boxZ_time]
  obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne L)
  refine siteZ_congr _ _ (Equiv.prodCongr (Equiv.refl (ZMod n)) (cubeSites l)) (Equiv.refl _) (fun μ x => ?_) β
  refine Fin.cases rfl (fun i => ?_) μ
  exact Prod.ext rfl (cubeSites_shift l i x.2)

/-- **The box `L × L × L × L` is the lattice of `Statements.lean`.** -/
theorem boxZ_wilson (N L : ℕ) [NeZero L] (β : ℝ) : boxZ N β L L L L = wilsonPartitionFunction N L β := by
  rw [partition_eq_cyclic, boxZ_cube]

end RH.OneBox
