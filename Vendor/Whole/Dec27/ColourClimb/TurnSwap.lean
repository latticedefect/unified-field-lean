import Vendor.Whole.Dec25.ToricCode.FluxSwap
import Vendor.Whole.Dec24.CentreFlux.CentreSectors

/-!
# A twist of any order: read the other way round it is its inverse

Tom, 2026-12-27: "it climbs it twists and grows and make the SU3 know and keep going".

`RH.ToricCode.tw_swap` exchanges the two sides of the plane of a twist `z` with `z² = 1`, so for `SU(2)`. A twist by the centre of `SU(3)` has order three. A face read with its two directions exchanged has the inverse holonomy, so the factor on it has to be inverted too.

* `FaceTurn`: central factors on the faces, inverted when the directions are exchanged. `sigZ_turn`: the partition function with such factors does not see a relabelling of the sites with an exchange of directions.
* `CentralTwist`: a central factor on each link of a slice. `tw_eq_sigZ`: the trace twisted by it is the partition function with one twisted time step.
* **`twZ_swap`**, every `SU(N)`, every central `z`, every `β`: the trace over `t` steps on the slice `a × b × c` twisted by `z` is the trace over `a` steps on `t × b × c` twisted by `z⁻¹`.

The proofs are those of `FluxSwap.lean`, with the inverse in place of `z² = 1`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.ColourClimb

open MeasureTheory StatementsV3 Filter RH.TransferOperator RH.OneBox RH.CentreFlux
open RH.ToricCode (sigAct sigZ sigZ_one)

/-! ## The partition function with central factors on the faces -/

section sites

variable {N : ℕ} {X : Type} (sh : Fin 4 → X → X) (s : X → Fin 4 → Fin 4 → SUN N)

/-- Factors on the faces that are central and are inverted when the two directions are exchanged. -/
structure FaceTurn : Prop where
  turn : ∀ x μ ν, s x ν μ = (s x μ ν)⁻¹
  central : ∀ x μ ν g, s x μ ν * g = g * s x μ ν

variable {s} in
theorem plaq_turn_swap (hs : FaceTurn s) (U : X → Fin 4 → SUN N) (x : X) (μ ν : Fin 4) :
    plaq N (s x μ ν * plaq4 sh U x μ ν) = plaq N (s x ν μ * plaq4 sh U x ν μ) := by
  rw [← plaq_inv N (s x μ ν * plaq4 sh U x μ ν), hs.central, mul_inv_rev, hs.turn x μ ν]
  congr 2
  unfold plaq4
  group

variable [Fintype X]

variable {s} in
/-- **Relabelling the sites and exchanging the directions, with factors on the faces.** -/
theorem sigZ_turn {Y : Type} [Fintype Y] (shY : Fin 4 → Y → Y) {sY : Y → Fin 4 → Fin 4 → SUN N} (hY : FaceTurn sY)
    (e : X ≃ Y) (σ : Equiv.Perm (Fin 4)) (h : ∀ μ x, e (sh μ x) = shY (σ μ) (e x))
    (hs : ∀ x μ ν, s x μ ν = sY (e x) (σ μ) (σ ν)) (β : ℝ) : sigZ sh s β = sigZ shY sY β := by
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
  unfold sigZ
  rw [← m.integral_comp' (f := (MeasurableEquiv.piCongrLeft (fun _ : Y => Fin 4 → SUN N) e).symm.trans
    (MeasurableEquiv.piCongrRight fun _ : X => (MeasurableEquiv.piCongrLeft (fun _ : Fin 4 => SUN N) σ).symm))]
  refine integral_congr_ae (Eventually.of_forall fun V => ?_)
  show Real.exp (-(β * sigAct sh s fun x μ => V (e x) (σ μ))) = Real.exp (-(β * sigAct shY sY V))
  congr 3
  unfold sigAct
  rw [← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← planes_perm (fun μ ν => plaq N (sY (e x) μ ν * plaq4 shY V (e x) μ ν))
    (fun μ ν => plaq_turn_swap shY hY V (e x) μ ν) σ]
  refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => ?_
  simp only [plaq4, h, hs]

end sites

/-! ## The twisted trace of any slice -/

section time

variable {N n : ℕ} {S : Type} {sh : Fin 3 → S → S} {c : S → Fin 3 → SUN N}

/-- A central factor on each link of a slice that does not change along the other directions. -/
structure CentralTwist (sh : Fin 3 → S → S) (c : S → Fin 3 → SUN N) : Prop where
  central : ∀ q k g, c q k * g = g * c q k
  shift : ∀ p i j, j ≠ i → c (sh j p) i = c p i

theorem sAct_central [Fintype S] (hc : CentralTwist sh c) (U : Links N S) : sAct sh (twistLinks c U) = sAct sh U := by
  unfold sAct
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j hj => ?_
  rw [sPlaq_twist' hc.central hc.shift U p (ne_of_lt (Finset.mem_filter.1 hj).2)]

/-- The factors `c` of the links of a slice, on the time faces of the step into the time `0`, inverted when the face is read the other way. -/
def timeTurn (n : ℕ) (c : S → Fin 3 → SUN N) (x : ZMod n × S) (μ ν : Fin 4) : SUN N :=
  if x.1 + 1 = 0 then
    Fin.cases (motive := fun _ => SUN N) (Fin.cases (motive := fun _ => SUN N) 1 (c x.2) ν)
      (fun i => Fin.cases (motive := fun _ => SUN N) (c x.2 i)⁻¹ (fun _ => 1) ν) μ
  else 1

theorem timeTurn_zero_succ (x : ZMod n × S) (i : Fin 3) :
    timeTurn n c x 0 i.succ = if x.1 + 1 = 0 then c x.2 i else 1 := rfl

theorem timeTurn_succ_zero (x : ZMod n × S) (i : Fin 3) :
    timeTurn n c x i.succ 0 = if x.1 + 1 = 0 then (c x.2 i)⁻¹ else 1 := rfl

theorem timeTurn_succ_succ (x : ZMod n × S) (i j : Fin 3) : timeTurn n c x i.succ j.succ = 1 := by
  unfold timeTurn
  split_ifs <;> rfl

theorem faceTurn_timeTurn (hc : CentralTwist sh c) : FaceTurn (timeTurn n c) where
  turn x μ ν := by
    unfold timeTurn
    split_ifs
    · refine Fin.cases ?_ (fun i => ?_) μ <;> refine Fin.cases ?_ (fun j => ?_) ν <;> simp
    · simp
  central x μ ν g := by
    have h1 : (1 : SUN N) * g = g * 1 := by rw [one_mul, mul_one]
    have h2 : ∀ q k, (c q k)⁻¹ * g = g * (c q k)⁻¹ := fun q k => by
      rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, hc.central, mul_inv_cancel_right]
    unfold timeTurn
    split_ifs
    · refine Fin.cases ?_ (fun i => ?_) μ <;> refine Fin.cases ?_ (fun j => ?_) ν <;>
        first | exact h1 | exact hc.central _ _ g | exact h2 _ _
    · exact h1

/-- The slice after the step `t`, twisted when the step runs into the time `0`. -/
def seamStep (c : S → Fin 3 → SUN N) (t : ZMod n) (V : Links N S) : Links N S := if t + 1 = 0 then twistLinks c V else V

theorem tPlaq_seamStep (hc : CentralTwist sh c) (t : ZMod n) (U : Links N S) (W : Rungs N S) (V : Links N S) (x : S)
    (i : Fin 3) : timeTurn n c (t, x) 0 i.succ * tPlaq sh U W V x i = tPlaq sh U W (seamStep c t V) x i := by
  rw [timeTurn_zero_succ]
  unfold seamStep
  split_ifs
  · show c x i * (W x * V x i * (W (sh i x))⁻¹ * (U x i)⁻¹) = W x * (c x i * V x i) * (W (sh i x))⁻¹ * (U x i)⁻¹
    rw [← mul_assoc (W x), ← hc.central x i (W x)]
    simp only [mul_assoc]
  · rw [one_mul]

variable [Fintype S]

theorem continuous_seamStep (t : ZMod n) : Continuous (seamStep c t) := by
  unfold seamStep
  split_ifs
  · exact continuous_twistLinks
  · exact continuous_id

theorem sAct_seamStep (hc : CentralTwist sh c) (t : ZMod n) (V : Links N S) : sAct sh (seamStep c t V) = sAct sh V := by
  unfold seamStep
  split_ifs
  · exact sAct_central hc V
  · rfl

variable [NeZero n]

/-- **The action with a twisted time step, in slices.** -/
theorem sigAct_cut (hc : CentralTwist sh c) (U : ZMod n × S → Fin 4 → SUN N) :
    sigAct (timeSh n sh) (timeTurn n c) U =
      ∑ t : ZMod n, (sAct sh ((cut N n S U).2 t) +
        tAct sh ((cut N n S U).2 t) ((cut N n S U).1 t) (seamStep c t ((cut N n S U).2 (t + 1)))) := by
  unfold sigAct
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun t _ => ?_
  unfold sAct tAct
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Fin.sum_univ_succ (n := 3), add_comm]
  refine congrArg₂ (· + ·) ?_ ?_
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_filter, Finset.sum_filter, Fin.sum_univ_succ (n := 3)]
    simp only [Fin.not_lt_zero, if_false, zero_add, Fin.succ_lt_succ_iff, timeTurn_succ_succ, one_mul]
    exact Finset.sum_congr rfl fun j _ => rfl
  · rw [Finset.sum_filter, Fin.sum_univ_succ (n := 3)]
    simp only [lt_irrefl, if_false, zero_add, Fin.succ_pos, if_true]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← tPlaq_seamStep hc]
    rfl

/-- **With a twisted time step the partition function is the cyclic integral of the transfer kernel with that step twisted.** -/
theorem sigZ_time (hc : CentralTwist sh c) (β : ℝ) :
    sigZ (timeSh n sh) (timeTurn n c) β = ∫ u, ∏ t : ZMod n, siteKernel N sh β (u t, seamStep c t (u (t + 1)))
      ∂(Measure.pi fun _ : ZMod n => linkHaar N S) := by
  let F : (ZMod n → Rungs N S) × (ZMod n → Links N S) → ℝ := fun p =>
    Real.exp (-(β * ∑ t : ZMod n, (sAct sh (p.2 t) + tAct sh (p.2 t) (p.1 t) (seamStep c t (p.2 (t + 1))))))
  have h1 : sigZ (timeSh n sh) (timeTurn n c) β =
      ∫ p, F p ∂((Measure.pi fun _ : ZMod n => rungHaar N S).prod (Measure.pi fun _ : ZMod n => linkHaar N S)) := by
    rw [← (measurePreserving_cutLinks (N := N) (n := n) (S := S)).integral_comp' (f := cut N n S)]
    unfold sigZ
    refine integral_congr_ae (Eventually.of_forall fun U => ?_)
    simp only [F, sigAct_cut hc]
  have hF0 : Continuous F := by
    refine Real.continuous_exp.comp (continuous_const.mul (continuous_finsetSum _ fun t _ => ?_)).neg
    refine ((continuous_sAct sh).comp (by fun_prop)).add ?_
    exact (continuous_tAct sh).comp
      (f := fun p : (ZMod n → Rungs N S) × (ZMod n → Links N S) => ((p.2 t, seamStep c t (p.2 (t + 1))), p.1 t))
      (((continuous_apply t).comp continuous_snd).prodMk
        ((continuous_seamStep t).comp ((continuous_apply (t + 1)).comp continuous_snd)) |>.prodMk
          ((continuous_apply t).comp continuous_fst))
  rw [h1, integral_prod_symm _ (hF0.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
  refine integral_congr_ae (Eventually.of_forall fun U => ?_)
  show ∫ W, F (W, U) ∂(Measure.pi fun _ : ZMod n => rungHaar N S) =
    ∏ t, siteKernel N sh β (U t, seamStep c t (U (t + 1)))
  have hF : ∀ W : ZMod n → Rungs N S, F (W, U) =
      (∏ t, Real.exp (-(β * sAct sh (U t)))) *
        ∏ t, Real.exp (-(β * tAct sh (U t) (W t) (seamStep c t (U (t + 1))))) := fun W => by
    rw [← Real.exp_sum, ← Real.exp_sum, ← Real.exp_add]
    refine congrArg Real.exp ?_
    show -(β * ∑ t : ZMod n, (sAct sh (U t) + tAct sh (U t) (W t) (seamStep c t (U (t + 1))))) = _
    rw [Finset.sum_add_distrib, Finset.sum_neg_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    ring
  simp only [hF]
  rw [integral_const_mul, integral_fintype_prod_eq_prod
    (f := fun t (W : Rungs N S) => Real.exp (-(β * tAct sh (U t) W (seamStep c t (U (t + 1))))))]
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
  rw [siteKernel_apply, sAct_seamStep hc]
  unfold stepKernel
  ring

omit [NeZero n] in
/-- **The twisted trace of the transfer kernel of any slice is the partition function with one twisted time step.** -/
theorem tw_eq_sigZ (hc : CentralTwist sh c) (β : ℝ) (m : ℕ) :
    ∫ U, iter (linkHaar N S) (siteKernel N sh β) m (U, twistLinks c U) ∂linkHaar N S = sigZ (timeSh (m + 1) sh) (timeTurn (m + 1) c) β := by
  rw [sigZ_time hc]
  exact (twisted_eq_iter (linkHaar N S) (siteKernel N sh β) (continuous_twistLinks (c := c)) m).symm

end time

/-! ## Boxes -/

section box

variable {N : ℕ} {z : SUN N}

theorem centralTwist_flip (hz : ∀ g, z * g = g * z) (a b c : ℕ) : CentralTwist (sliceSh a b c) (RH.OneBox.flip z a b c) where
  central q k g := by unfold RH.OneBox.flip; split_ifs <;> simp [hz]
  shift p i j hji := by
    unfold RH.OneBox.flip
    by_cases hi : i = 0
    · subst hi; rw [sliceSh_fst a b c hji]
    · simp [hi]

/-- `z` on the faces of the plane `(0, 1)` over the place `(t₀, a₀)`, and `z⁻¹` when the face is read the other way. -/
def seamTurn (z : SUN N) {t a : ℕ} {R : Type} (t₀ : ZMod (t + 1)) (a₀ : Fin (a + 1)) (x : ZMod (t + 1) × Fin (a + 1) × R)
    (μ ν : Fin 4) : SUN N :=
  if x.1 = t₀ ∧ x.2.1 = a₀ then (if μ = 0 ∧ ν = 1 then z else if μ = 1 ∧ ν = 0 then z⁻¹ else 1) else 1

theorem faceTurn_seamTurn (hz : ∀ g, z * g = g * z) {t a : ℕ} {R : Type} (t₀ : ZMod (t + 1)) (a₀ : Fin (a + 1)) :
    FaceTurn (seamTurn (R := R) z t₀ a₀) where
  turn x μ ν := by
    unfold seamTurn
    by_cases h : x.1 = t₀ ∧ x.2.1 = a₀
    · simp only [if_pos h]
      fin_cases μ <;> fin_cases ν <;> simp
    · simp only [if_neg h, inv_one]
  central x μ ν g := by
    have h2 : z⁻¹ * g = g * z⁻¹ := by rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, hz, mul_inv_cancel_right]
    unfold seamTurn; split_ifs <;> simp [hz, h2]

/-- The trace of `t` steps with the twist `z` through the plane of the first side. -/
def twZ (N : ℕ) (β : ℝ) (z : SUN N) (t a b c : ℕ) : ℝ :=
  ∫ U, iter (linkHaar N (Fin a × Fin b × Fin c)) (siteKernel N (sliceSh a b c) β) (t - 1) (U, twistLinks (RH.OneBox.flip z a b c) U) ∂linkHaar N (Fin a × Fin b × Fin c)

/-- **The twisted trace is the partition function with a seam, at any place of the twist plane.** -/
theorem twZ_eq_seam (hz : ∀ g, z * g = g * z) (β : ℝ) (t a b c : ℕ) (t₀ : ZMod (t + 1)) (a₀ : Fin (a + 1)) :
    twZ N β z (t + 1) (a + 1) b c = sigZ (timeSh (t + 1) (sliceSh (a + 1) b c)) (seamTurn z t₀ a₀) β := by
  refine (tw_eq_sigZ (centralTwist_flip hz (a + 1) b c) β t).trans ?_
  refine sigZ_turn _ _ (faceTurn_seamTurn hz t₀ a₀)
    ((Equiv.addRight (t₀ + 1)).prodCongr ((Equiv.addRight a₀).prodCongr (Equiv.refl _))) (Equiv.refl _)
    (fun μ x => ?_) (fun x μ ν => ?_) β
  · refine Fin.cases ?_ (fun i => ?_) μ
    · exact Prod.ext (add_right_comm x.1 1 (t₀ + 1)) rfl
    · fin_cases i
      · refine Prod.ext rfl (Prod.ext ?_ rfl)
        show finRotate (a + 1) x.2.1 + a₀ = finRotate (a + 1) (x.2.1 + a₀)
        rw [finRotate_apply, finRotate_apply, add_right_comm]
      · rfl
      · rfl
  · have h1 : x.1 + (t₀ + 1) = t₀ ↔ x.1 + 1 = 0 := by
      rw [show x.1 + (t₀ + 1) = (x.1 + 1) + t₀ by ring, add_eq_right]
    have h2 : x.2.1 + a₀ = a₀ ↔ (x.2.1 : ℕ) = 0 := by rw [add_eq_right, Fin.ext_iff]; rfl
    show timeTurn (t + 1) (RH.OneBox.flip z (a + 1) b c) x μ ν =
      if x.1 + (t₀ + 1) = t₀ ∧ x.2.1 + a₀ = a₀ then (if μ = 0 ∧ ν = 1 then z else if μ = 1 ∧ ν = 0 then z⁻¹ else 1) else 1
    simp only [h1, h2]
    refine Fin.cases ?_ (fun i => ?_) μ <;> refine Fin.cases ?_ (fun j => ?_) ν
    · simp [timeTurn]
    · rw [timeTurn_zero_succ]
      by_cases h : x.1 + 1 = 0 <;> fin_cases j <;> simp [h, RH.OneBox.flip]
    · rw [timeTurn_succ_zero]
      by_cases h : x.1 + 1 = 0 <;> fin_cases i <;> simp [h, RH.OneBox.flip]
      split_ifs <;> simp
    · rw [timeTurn_succ_succ]
      simp

/-- **Exchanging the two sides of the twist plane inverts the twist.** -/
theorem twZ_swap (hz : ∀ g, z * g = g * z) (β : ℝ) {t a : ℕ} (ht : 1 ≤ t) (ha : 1 ≤ a) (b c : ℕ) : twZ N β z t a b c = twZ N β z⁻¹ a t b c := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le' ht
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le' ha
  have hz' : ∀ g, z⁻¹ * g = g * z⁻¹ := fun g => by rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, hz, mul_inv_cancel_right]
  rw [twZ_eq_seam hz β t a b c 0 0, twZ_eq_seam hz' β a t b c 0 0]
  refine sigZ_turn _ _ (faceTurn_seamTurn hz' _ _)
    (⟨fun p => (p.2.1, p.1, p.2.2), fun p => (p.2.1, p.1, p.2.2), fun _ => rfl, fun _ => rfl⟩ :
      ZMod (t + 1) × Fin (a + 1) × Fin b × Fin c ≃ ZMod (a + 1) × Fin (t + 1) × Fin b × Fin c)
    (Equiv.swap 0 1) (fun μ x => ?_) (fun x μ ν => ?_) β
  · fin_cases μ
    · exact Prod.ext rfl (Prod.ext (finRotate_apply (n := t + 1) x.1).symm rfl)
    · exact Prod.ext (finRotate_apply (n := a + 1) x.2.1) rfl
    · rfl
    · rfl
  · have e : (x.1 = 0 ∧ x.2.1 = 0) ↔ (x.2.1 = 0 ∧ x.1 = 0) := and_comm
    unfold seamTurn
    refine if_congr e ?_ rfl
    fin_cases μ <;> fin_cases ν <;> simp [Equiv.swap_apply_def]

end box

end RH.ColourClimb

end
