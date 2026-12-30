import Vendor.Whole.Dec29.ColourMorph.HeldStep
import Vendor.Whole.Dec29.ColourMorph.Lattice

/-!
# The boxes with one colour held satisfy the doubling criterion

Tom, 2026-12-29: "Prove reflection positivity with the colour held, turning one box into a true gap".

* `heldZ`: the partition function with the weight `e^{κ hold}` on every link, not normalised. `morphZ_eq`: `morphZ` is this over the same with `β = 0`, and that is one factor for each link (`links_weight`).
* `heldZ_congr`: it does not see a relabelling of the sites with an exchange of the directions; the held colour is the same in all four.
* **`heldZ_time`**: in time it is the cyclic integral of `heldKernel`. **`box_held`**: so for `β, κ ≥ 0` it satisfies `RH.OneBox.Box`: reflection positivity in every direction and the symmetry of the axes.
* **`morphDefect_eq`**: the box defect of `Lattice.lean` is the one of `heldZ`, because the factors of the links cancel.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RH.ColourMorph

open MeasureTheory StatementsV3 Filter Topology RH.TransferOperator RH.OneBox

attribute [-instance] Classical.decEq Classical.propDecidable

section sites

variable {N : ℕ} {X : Type} [Fintype X] (sh : Fin 4 → X → X)

/-- The partition function with one colour held, not normalised. -/
noncomputable def heldZ (N : ℕ) (sh : Fin 4 → X → X) (β κ : ℝ) : ℝ := ∫ U, Real.exp (-(β * act4 sh U)) * Real.exp (κ * holdAll U) ∂links (N + 1) X

theorem continuous_heldInt (β κ : ℝ) : Continuous fun U : X → Fin 4 → SUN (N + 1) => Real.exp (-(β * act4 sh U)) * Real.exp (κ * holdAll U) :=
  (Real.continuous_exp.comp (continuous_const.mul (continuous_act4 sh)).neg).mul (Real.continuous_exp.comp (continuous_const.mul continuous_holdAll))

theorem heldZ_pos (β κ : ℝ) : 0 < heldZ N sh β κ := by
  have h : heldZ N sh β κ = ∫ U, Real.exp (-(β * act4 sh U) + κ * holdAll U) ∂links (N + 1) X := by unfold heldZ; simp only [Real.exp_add]
  rw [h]
  refine integral_exp_pos (Continuous.integrable_of_hasCompactSupport ?_ (HasCompactSupport.of_compactSpace _))
  simp only [Real.exp_add]; exact continuous_heldInt sh β κ

/-- The weight of the held colour on one link. -/
noncomputable def one (N : ℕ) (κ : ℝ) : ℝ := ∫ g, Real.exp (κ * hold g) ∂sunHaar (N + 1)

theorem one_pos (N : ℕ) (κ : ℝ) : 0 < one N κ :=
  integral_exp_pos ((Real.continuous_exp.comp (continuous_const.mul continuous_hold)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))

/-- With no plaquettes there is one factor for each link. -/
theorem links_weight (κ : ℝ) : ∫ U : X → Fin 4 → SUN (N + 1), Real.exp (κ * holdAll U) ∂links (N + 1) X = one N κ ^ (4 * Fintype.card X) := by
  have h1 : ∀ U : X → Fin 4 → SUN (N + 1), Real.exp (κ * holdAll U) = ∏ x, ∏ μ, Real.exp (κ * hold (U x μ)) := fun U => by
    unfold holdAll
    rw [Finset.mul_sum, Real.exp_sum]
    exact Finset.prod_congr rfl fun x _ => by rw [Finset.mul_sum, Real.exp_sum]
  simp only [h1]
  rw [integral_fintype_prod_eq_prod (f := fun (_ : X) (u : Fin 4 → SUN (N + 1)) => ∏ μ, Real.exp (κ * hold (u μ)))]
  have h2 : ∫ u : Fin 4 → SUN (N + 1), ∏ μ, Real.exp (κ * hold (u μ)) ∂(Measure.pi fun _ : Fin 4 => sunHaar (N + 1)) = one N κ ^ 4 := by
    rw [integral_fintype_prod_eq_prod (f := fun (_ : Fin 4) (g : SUN (N + 1)) => Real.exp (κ * hold g))]
    simp [one]
  simp only [h2]
  rw [Finset.prod_const, Finset.card_univ, ← pow_mul]

theorem morphZ_eq (β κ : ℝ) : morphZ N sh β κ = heldZ N sh β κ / one N κ ^ (4 * Fintype.card X) := by
  unfold morphZ heldZ; rw [links_weight]

/-- **Relabelling the sites and exchanging the directions.** -/
theorem heldZ_congr {Y : Type} [Fintype Y] (shY : Fin 4 → Y → Y) (e : X ≃ Y) (σ : Equiv.Perm (Fin 4)) (h : ∀ μ x, e (sh μ x) = shY (σ μ) (e x)) (β κ : ℝ) :
    heldZ N sh β κ = heldZ N shY β κ := by
  have m1 : MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _ : Y => Fin 4 → SUN (N + 1)) e).symm
      (Measure.pi fun _ : Y => Measure.pi fun _ : Fin 4 => sunHaar (N + 1)) (Measure.pi fun _ : X => Measure.pi fun _ : Fin 4 => sunHaar (N + 1)) :=
    (measurePreserving_piCongrLeft (fun _ : Y => Measure.pi fun _ : Fin 4 => sunHaar (N + 1)) e).symm _
  have m2 : MeasurePreserving (MeasurableEquiv.piCongrRight fun _ : X => (MeasurableEquiv.piCongrLeft (fun _ : Fin 4 => SUN (N + 1)) σ).symm)
      (Measure.pi fun _ : X => Measure.pi fun _ : Fin 4 => sunHaar (N + 1)) (Measure.pi fun _ : X => Measure.pi fun _ : Fin 4 => sunHaar (N + 1)) :=
    measurePreserving_pi _ _ fun _ => (measurePreserving_piCongrLeft (fun _ : Fin 4 => sunHaar (N + 1)) σ).symm _
  have m := m2.comp m1
  unfold heldZ
  rw [← m.integral_comp' (f := (MeasurableEquiv.piCongrLeft (fun _ : Y => Fin 4 → SUN (N + 1)) e).symm.trans
    (MeasurableEquiv.piCongrRight fun _ : X => (MeasurableEquiv.piCongrLeft (fun _ : Fin 4 => SUN (N + 1)) σ).symm))]
  refine integral_congr_ae (Eventually.of_forall fun V => ?_)
  show Real.exp (-(β * act4 sh fun x μ => V (e x) (σ μ))) * Real.exp (κ * holdAll fun x μ => V (e x) (σ μ)) = Real.exp (-(β * act4 shY V)) * Real.exp (κ * holdAll V)
  have ea : (act4 sh fun x μ => V (e x) (σ μ)) = act4 shY V := by
    unfold act4
    rw [← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← planes_perm (fun μ ν => plaq (N + 1) (plaq4 shY V (e x) μ ν)) (fun μ ν => plaq4_swap shY V (e x) μ ν) σ]
    refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => ?_
    simp only [plaq4, h]
  have eh : (holdAll fun x μ => V (e x) (σ μ)) = holdAll V := by
    unfold holdAll
    rw [← Equiv.sum_comp e]
    exact Finset.sum_congr rfl fun x _ => Equiv.sum_comp σ fun μ => hold (V (e x) μ)
  rw [ea, eh]

end sites

/-! ## Time and a slice -/

section time

variable {N n : ℕ} {S : Type} (sh : Fin 3 → S → S) [Fintype S] [NeZero n]

theorem holdAll_cut (U : ZMod n × S → Fin 4 → SUN (N + 1)) : holdAll U = ∑ t : ZMod n, (holdT ((cut (N + 1) n S U).1 t) + holdS ((cut (N + 1) n S U).2 t)) := by
  unfold holdAll holdT holdS
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun x _ => Fin.sum_univ_succ (n := 3) _

/-- **On `ℤ/n × S` it is the cyclic integral of the held step.** -/
theorem heldZ_time (β κ : ℝ) : heldZ N (timeSh n sh) β κ = cyclic (linkHaar (N + 1) S) (heldKernel N sh β κ) n := by
  let F : (ZMod n → Rungs (N + 1) S) × (ZMod n → Links (N + 1) S) → ℝ := fun p =>
    Real.exp (-(β * ∑ t : ZMod n, (sAct sh (p.2 t) + tAct sh (p.2 t) (p.1 t) (p.2 (t + 1))))) * Real.exp (κ * ∑ t : ZMod n, (holdT (p.1 t) + holdS (p.2 t)))
  have h1 : heldZ N (timeSh n sh) β κ = ∫ p, F p ∂((Measure.pi fun _ : ZMod n => rungHaar (N + 1) S).prod (Measure.pi fun _ : ZMod n => linkHaar (N + 1) S)) := by
    rw [← (measurePreserving_cutLinks (N := N + 1) (n := n) (S := S)).integral_comp' (f := cut (N + 1) n S)]
    unfold heldZ
    refine integral_congr_ae (Eventually.of_forall fun U => ?_)
    simp only [F, act4_cut, holdAll_cut]
  have hc : Continuous F := by
    refine (Real.continuous_exp.comp (continuous_const.mul (continuous_finsetSum _ fun t _ => ?_)).neg).mul (Real.continuous_exp.comp (continuous_const.mul (continuous_finsetSum _ fun t _ => ?_)))
    · refine ((continuous_sAct sh).comp (by fun_prop)).add ?_
      exact (continuous_tAct sh).comp (f := fun p : (ZMod n → Rungs (N + 1) S) × (ZMod n → Links (N + 1) S) => ((p.2 t, p.2 (t + 1)), p.1 t)) (by fun_prop)
    · exact (continuous_holdT.comp (by fun_prop)).add (continuous_holdS.comp (by fun_prop))
  rw [h1, integral_prod_symm _ (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
  unfold cyclic
  refine integral_congr_ae (Eventually.of_forall fun U => ?_)
  show ∫ W, F (W, U) ∂(Measure.pi fun _ : ZMod n => rungHaar (N + 1) S) = ∏ t, heldKernel N sh β κ (U t, U (t + 1))
  have hF : ∀ W : ZMod n → Rungs (N + 1) S, F (W, U) = (∏ t, Real.exp (-(β * sAct sh (U t)) + κ * holdS (U t))) * ∏ t, stepW sh β κ (U t) (U (t + 1)) (W t) := fun W => by
    unfold stepW
    simp only [← Real.exp_add]
    rw [← Real.exp_sum, ← Real.exp_sum, ← Real.exp_add]
    show Real.exp (-(β * ∑ t : ZMod n, (sAct sh (U t) + tAct sh (U t) (W t) (U (t + 1))))) * Real.exp (κ * ∑ t : ZMod n, (holdT (W t) + holdS (U t))) = _
    rw [← Real.exp_add]
    refine congrArg Real.exp ?_
    simp only [Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum]
    ring
  simp only [hF]
  rw [integral_const_mul, integral_fintype_prod_eq_prod (f := fun t (W : Rungs (N + 1) S) => stepW sh β κ (U t) (U (t + 1)) W)]
  have hsq : ∏ t, Real.exp (-(β * sAct sh (U t)) + κ * holdS (U t)) =
      (∏ t, Real.exp (-(β / 2 * sAct sh (U t)) + κ / 2 * holdS (U t))) * ∏ t, Real.exp (-(β / 2 * sAct sh (U (t + 1))) + κ / 2 * holdS (U (t + 1))) := by
    have hr : ∏ t, Real.exp (-(β / 2 * sAct sh (U (t + 1))) + κ / 2 * holdS (U (t + 1))) = ∏ t, Real.exp (-(β / 2 * sAct sh (U t)) + κ / 2 * holdS (U t)) :=
      Equiv.prod_comp (Equiv.addRight (1 : ZMod n)) fun t => Real.exp (-(β / 2 * sAct sh (U t)) + κ / 2 * holdS (U t))
    rw [hr, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun t _ => ?_
    rw [← Real.exp_add]; congr 1; ring
  rw [hsq, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun t _ => ?_
  rw [heldKernel_apply]
  unfold heldStep
  ring

theorem spectral_held {β κ : ℝ} (hβ : 0 ≤ β) (hκ : 0 ≤ κ) {z : ℕ → ℝ} (hz : ∀ n [NeZero n], z n = heldZ N (timeSh n sh) β κ) : Spectral z := by
  obtain ⟨ι, -, e, lam, he, hs⟩ := hasSum_eigenvalues (linkHaar (N + 1) S) (K := heldKernel N sh β κ) (heldKernel_symm sh β κ)
  refine ⟨ι, lam, fun i => ?_, fun n hn => ?_⟩
  · have h := heldKernel_nonneg sh hβ hκ (e i)
    rw [he, inner_smul_right, real_inner_self_eq_norm_sq, e.orthonormal.1 i] at h
    simpa using h
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    rw [hz (m + 2), heldZ_time]
    exact hs m

end time

/-! ## Boxes -/

/-- The partition function on the periodic box `t × a × b × c` with one colour held. -/
noncomputable def heldBox (N : ℕ) (β κ : ℝ) (t a b c : ℕ) : ℝ := heldZ N (boxSh t a b c) β κ

theorem heldBox_time (N : ℕ) (β κ : ℝ) (n a b c : ℕ) [NeZero n] : heldBox N β κ n a b c = heldZ N (timeSh n (sliceSh a b c)) β κ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  refine heldZ_congr _ _ (Equiv.refl (Fin (m + 1) × Fin a × Fin b × Fin c)) (Equiv.refl _) (fun μ x => ?_) β κ
  refine Fin.cases ?_ (fun i => ?_) μ
  · exact Prod.ext (finRotate_apply x.1) rfl
  · rfl

/-- **The boxes with one colour held satisfy the hypotheses of the doubling criterion.** -/
theorem box_held (N : ℕ) {β κ : ℝ} (hβ : 0 ≤ β) (hκ : 0 ≤ κ) : Box (heldBox N β κ) where
  pos _ _ _ _ := heldZ_pos _ β κ
  spec a b c := spectral_held (sliceSh a b c) hβ hκ fun n _ => heldBox_time N β κ n a b c
  swap₁ t a b c := by
    refine heldZ_congr _ _ ⟨fun p => (p.2.1, p.1, p.2.2), fun p => (p.2.1, p.1, p.2.2), fun _ => rfl, fun _ => rfl⟩ (Equiv.swap 0 1) (fun μ x => ?_) β κ
    fin_cases μ <;> rfl
  swap₂ t a b c := by
    refine heldZ_congr _ _ ⟨fun p => (p.1, p.2.2.1, p.2.1, p.2.2.2), fun p => (p.1, p.2.2.1, p.2.1, p.2.2.2), fun _ => rfl, fun _ => rfl⟩ (Equiv.swap 1 2) (fun μ x => ?_) β κ
    fin_cases μ <;> rfl
  swap₃ t a b c := by
    refine heldZ_congr _ _ ⟨fun p => (p.1, p.2.1, p.2.2.2, p.2.2.1), fun p => (p.1, p.2.1, p.2.2.2, p.2.2.1), fun _ => rfl, fun _ => rfl⟩ (Equiv.swap 2 3) (fun μ x => ?_) β κ
    fin_cases μ <;> rfl

/-- **The factors of the links cancel from the defect.** -/
theorem morphDefect_eq (N : ℕ) (β κ : ℝ) (L : ℕ) : morphDefect N β κ L = 1 - heldBox N β κ (2 * L) (2 * L) (2 * L) (2 * L) / heldBox N β κ L (2 * L) (2 * L) (2 * L) ^ 2 := by
  unfold morphDefect heldBox
  rw [morphZ_eq, morphZ_eq]
  have h1 := (one_pos N κ).ne'
  have h2 := (heldZ_pos (N := N) (boxSh L (2 * L) (2 * L) (2 * L)) β κ).ne'
  have e : 4 * Fintype.card (Fin (2 * L) × Fin (2 * L) × Fin (2 * L) × Fin (2 * L)) = 4 * Fintype.card (Fin L × Fin (2 * L) × Fin (2 * L) × Fin (2 * L)) * 2 := by
    simp only [Fintype.card_prod, Fintype.card_fin]; ring
  rw [e, div_pow, ← pow_mul]
  congr 1
  field_simp

/-- `n` slices of the cubic lattice are the box `n × L × L × L`. -/
theorem heldBox_cube (N L : ℕ) [NeZero L] (β κ : ℝ) (n : ℕ) [NeZero n] :
    cyclic (linkHaar (N + 1) (SliceSite L)) (heldKernel N (fun i (x : SliceSite L) => sliceShift x i) β κ) n = heldBox N β κ n L L L := by
  rw [← heldZ_time (n := n), heldBox_time]
  obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne L)
  refine heldZ_congr _ _ (Equiv.prodCongr (Equiv.refl (ZMod n)) (cubeSites l)) (Equiv.refl _) (fun μ x => ?_) β κ
  refine Fin.cases rfl (fun i => ?_) μ
  exact Prod.ext rfl (cubeSites_shift l i x.2)

end RH.ColourMorph

#print axioms RH.ColourMorph.box_held
#print axioms RH.ColourMorph.morphDefect_eq
