import Vendor.Whole.Dec23.RotorLeeYang.StrongField

/-!
# Decay of correlations of rotors in a strong real field

`strong_decay`: for every number of components and every bound `K` on the row sums of the couplings there is `h₀` such that in a uniform
real field `h ≥ h₀` the covariance of a component of the spin at `x` and one of the spin at `y` is at most `4 · 2^{-d}`, for every integer
`d` up to the distance of `x` and `y`, whatever the finite set of sites.

Averaging an observable over the spin at `v`, given the others (`avg`), does not change its covariance with a function of the spin at `y`
(`ev_avg`), removes its oscillation at `v` and passes at most half of it, in all, to the neighbours of `v` (`avg_osc`). Weighted by
`2^{-distance to y}` the total oscillation does not grow, and away from `y` it tends to zero (`exists_small`).

Why it is here: with the uniform bound at complex fields it gives the decay at every field with positive real part.
-/

set_option autoImplicit false

namespace RH.RotorLeeYang

open Filter Topology MeasureTheory

variable {m : ℕ} {V : Type} [Fintype V] [DecidableEq V]

theorem dotR_comm (s t : Rotor m) : dotR s t = dotR t s := by
  simp only [dotR]; exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

/-- The energy of the pairs. -/
noncomputable def pairE (J : V → V → ℝ) (s : V → Rotor m) : ℝ := ∑ x, ∑ y, if x = y then 0 else J x y / 2 * dotR (s x) (s y)

/-- The energy in the uniform real field `h` along the first component. -/
noncomputable def totE (J : V → V → ℝ) (h : ℝ) (s : V → Rotor m) : ℝ := pairE J s + h * ∑ x, fst (s x)

/-- The part of the energy that depends on the spin at `v`. -/
noncomputable def siteE (J : V → V → ℝ) (h : ℝ) (v : V) (s : V → Rotor m) (t : Rotor m) : ℝ :=
  h * fst t + ∑ w ∈ Finset.univ.erase v, J v w * dotR t (s w)

/-- The rest of the energy. -/
noncomputable def restE (J : V → V → ℝ) (h : ℝ) (v : V) (s : V → Rotor m) : ℝ :=
  (∑ x ∈ Finset.univ.erase v, ∑ y ∈ Finset.univ.erase v, if x = y then 0 else J x y / 2 * dotR (s x) (s y))
    + h * ∑ x ∈ Finset.univ.erase v, fst (s x)

theorem totE_update {J : V → V → ℝ} (hJs : ∀ x y, J x y = J y x) (h : ℝ) (v : V) (s : V → Rotor m) (t : Rotor m) :
    totE J h (Function.update s v t) = restE J h v s + siteE J h v s t := by
  have hne : ∀ x ∈ Finset.univ.erase v, Function.update s v t x = s x := fun x hx => Function.update_of_ne (Finset.ne_of_mem_erase hx) _ _
  have h1 : pairE J (Function.update s v t) = (∑ x ∈ Finset.univ.erase v, ∑ y ∈ Finset.univ.erase v, if x = y then 0 else J x y / 2 * dotR (s x) (s y))
      + ∑ w ∈ Finset.univ.erase v, J v w * dotR t (s w) := by
    rw [pairE, ← Finset.add_sum_erase _ _ (Finset.mem_univ v), ← Finset.add_sum_erase _ _ (Finset.mem_univ v), if_pos rfl, zero_add,
      Function.update_self]
    have e1 : ∑ y ∈ Finset.univ.erase v, (if v = y then 0 else J v y / 2 * dotR t (Function.update s v t y))
        = ∑ y ∈ Finset.univ.erase v, J v y / 2 * dotR t (s y) :=
      Finset.sum_congr rfl fun y hy => by rw [if_neg (Finset.ne_of_mem_erase hy).symm, hne y hy]
    have e2 : ∑ x ∈ Finset.univ.erase v, ∑ y, (if x = y then 0 else J x y / 2 * dotR (Function.update s v t x) (Function.update s v t y))
        = ∑ x ∈ Finset.univ.erase v, J v x / 2 * dotR t (s x)
          + ∑ x ∈ Finset.univ.erase v, ∑ y ∈ Finset.univ.erase v, if x = y then 0 else J x y / 2 * dotR (s x) (s y) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v), if_neg (Finset.ne_of_mem_erase hx), Function.update_self, hne x hx,
        hJs x v, dotR_comm (s x) t]
      congr 1
      exact Finset.sum_congr rfl fun y hy => by rw [hne y hy]
    rw [e1, e2, ← add_assoc, add_comm, ← Finset.sum_add_distrib]
    congr 1
    exact Finset.sum_congr rfl fun y _ => by ring
  have h2 : ∑ x, fst (Function.update s v t x) = fst t + ∑ x ∈ Finset.univ.erase v, fst (s x) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v), Function.update_self]
    congr 1
    exact Finset.sum_congr rfl fun x hx => by rw [hne x hx]
  rw [totE, h1, h2, restE, siteE]; ring

theorem siteE_update_self (J : V → V → ℝ) (h : ℝ) (v : V) (s : V → Rotor m) (t' t : Rotor m) :
    siteE J h v (Function.update s v t') t = siteE J h v s t := by
  unfold siteE
  congr 1
  exact Finset.sum_congr rfl fun w hw => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hw)]

theorem siteE_update_ne (J : V → V → ℝ) (h : ℝ) {v w : V} (hw : w ≠ v) (s : V → Rotor m) (t' t : Rotor m) :
    siteE J h v (Function.update s w t') t = siteE J h v s t + J v w * (dotR t t' - dotR t (s w)) := by
  have hmem : w ∈ Finset.univ.erase v := Finset.mem_erase.2 ⟨hw, Finset.mem_univ w⟩
  unfold siteE
  rw [← Finset.add_sum_erase _ _ hmem, ← Finset.add_sum_erase _ (fun w => J v w * dotR t (s w)) hmem, Function.update_self]
  have : ∑ x ∈ (Finset.univ.erase v).erase w, J v x * dotR t (Function.update s w t' x) = ∑ x ∈ (Finset.univ.erase v).erase w, J v x * dotR t (s x) :=
    Finset.sum_congr rfl fun x hx => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hx)]
  rw [this]; ring

theorem continuous_dotR2 {X : Type*} [TopologicalSpace X] {a b : X → Rotor m} (ha : Continuous a) (hb : Continuous b) :
    Continuous fun p => dotR (a p) (b p) := by
  simp only [dotR_eq_inner]
  exact (continuous_subtype_val.comp ha).inner (continuous_subtype_val.comp hb)

theorem continuous_totE (J : V → V → ℝ) (h : ℝ) : Continuous (totE (m := m) J h) := by
  refine Continuous.add ?_ (continuous_const.mul (continuous_finset_sum _ fun x _ => continuous_fst' x))
  refine continuous_finset_sum _ fun x _ => continuous_finset_sum _ fun y _ => ?_
  by_cases hxy : x = y
  · simp only [if_pos hxy]; exact continuous_const
  · simp only [if_neg hxy]; exact continuous_const.mul (continuous_dotR x y)

theorem continuous_siteE (J : V → V → ℝ) (h : ℝ) (v : V) : Continuous fun p : (V → Rotor m) × Rotor m => siteE J h v p.1 p.2 := by
  refine (continuous_const.mul (continuous_fst0.comp continuous_snd)).add (continuous_finset_sum _ fun w _ => continuous_const.mul ?_)
  exact continuous_dotR2 continuous_snd ((continuous_apply w).comp continuous_fst)

theorem continuous_siteE_right (J : V → V → ℝ) (h : ℝ) (v : V) (s : V → Rotor m) : Continuous (siteE J h v s) :=
  (continuous_siteE J h v).comp (continuous_const.prodMk continuous_id)

/-- The unnormalised expectation in the real field `h`. -/
noncomputable def ev (J : V → V → ℝ) (h : ℝ) (F : (V → Rotor m) → ℝ) : ℝ := ∫ s, F s * Real.exp (totE J h s) ∂spins V m

theorem integrable_spinsR {f : (V → Rotor m) → ℝ} (hf : Continuous f) : Integrable f (spins V m) :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

theorem int_splitS (c : ℝ) {f φ ψ : (V → Rotor m) → ℝ} (hφ : Continuous φ) (hψ : Continuous ψ) (h : ∀ s, f s = ψ s + c * φ s) :
    ∫ s, f s ∂spins V m = ∫ s, ψ s ∂spins V m + c * ∫ s, φ s ∂spins V m := by
  simp only [h]
  rw [integral_add (integrable_spinsR hψ) ((integrable_spinsR hφ).const_mul c), integral_const_mul]

theorem continuous_expE (J : V → V → ℝ) (h : ℝ) : Continuous fun s : V → Rotor m => Real.exp (totE J h s) :=
  Real.continuous_exp.comp (continuous_totE J h)

/-- The average over the spin at `v`, given the others. -/
noncomputable def avg (J : V → V → ℝ) (h : ℝ) (v : V) (F : (V → Rotor m) → ℝ) (s : V → Rotor m) : ℝ :=
  siteMean (siteE J h v s) fun t => F (Function.update s v t)

theorem continuous_update_pair (v : V) : Continuous fun p : (V → Rotor m) × Rotor m => Function.update p.1 v p.2 :=
  continuous_fst.update v continuous_snd

theorem continuous_param {Φ : (V → Rotor m) → Rotor m → ℝ} (hΦ : Continuous (Function.uncurry Φ)) :
    Continuous fun s => ∫ t, Φ s t ∂rotorMeasure m := by
  have := continuous_parametric_integral_of_continuous (μ := rotorMeasure m) hΦ isCompact_univ
  simpa using this

theorem continuous_avg (J : V → V → ℝ) (h : ℝ) (v : V) {F : (V → Rotor m) → ℝ} (hF : Continuous F) : Continuous (avg J h v F) := by
  have hE : Continuous fun p : (V → Rotor m) × Rotor m => Real.exp (siteE J h v p.1 p.2) := Real.continuous_exp.comp (continuous_siteE J h v)
  refine Continuous.div ?_ (continuous_param hE) fun s => (exp_int_pos (continuous_siteE_right J h v s)).ne'
  exact continuous_param (Φ := fun s t => F (Function.update s v t) * Real.exp (siteE J h v s t)) ((hF.comp (continuous_update_pair v)).mul hE)

theorem avg_update_self (J : V → V → ℝ) (h : ℝ) (v : V) (F : (V → Rotor m) → ℝ) (s : V → Rotor m) (t : Rotor m) :
    avg J h v F (Function.update s v t) = avg J h v F s := by
  have h1 : siteE J h v (Function.update s v t) = siteE J h v s := funext fun t' => siteE_update_self J h v s t t'
  simp only [avg, h1, Function.update_idem]

/-- Integrating over the spin at `v` first. -/
theorem integral_update' {f : (V → Rotor m) → ℝ} (hf : Continuous f) (v : V) :
    ∫ s, f s ∂spins V m = ∫ s, ∫ t, f (Function.update s v t) ∂rotorMeasure m ∂spins V m := by
  haveI h1 : IsFiniteMeasure (spins V m) := IsZeroOrProbabilityMeasure.toIsFiniteMeasure _
  haveI h2 : SigmaFinite (spins V m) := IsFiniteMeasure.toSigmaFinite _
  haveI : SFinite (spins V m) := inferInstance
  rw [integral_update hf v]
  refine integral_integral_swap (f := fun (t : Rotor m) (s : V → Rotor m) => f (Function.update s v t)) ?_
  have : Continuous fun p : Rotor m × (V → Rotor m) => f (Function.update p.2 v p.1) := hf.comp (continuous_snd.update v continuous_fst)
  exact this.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- **Averaging over the spin at `v` does not change the expectation against a function of the others.** -/
theorem ev_avg {J : V → V → ℝ} (hJs : ∀ x y, J x y = J y x) (h : ℝ) (v : V) {F G : (V → Rotor m) → ℝ} (hF : Continuous F) (hG : Continuous G)
    (hGv : ∀ s t, G (Function.update s v t) = G s) : ev J h (fun s => avg J h v F s * G s) = ev J h fun s => F s * G s := by
  have c1 : Continuous fun s => avg J h v F s * G s * Real.exp (totE J h s) := ((continuous_avg J h v hF).mul hG).mul (continuous_expE J h)
  have c2 : Continuous fun s => F s * G s * Real.exp (totE J h s) := (hF.mul hG).mul (continuous_expE J h)
  unfold ev
  simp only
  rw [integral_update' c1 v, integral_update' c2 v]
  refine integral_congr_ae (Eventually.of_forall fun s => ?_)
  simp only [avg_update_self, hGv, totE_update hJs, Real.exp_add]
  have hD := exp_int_pos (continuous_siteE_right J h v s)
  have e1 : ∀ t, avg J h v F s * G s * (Real.exp (restE J h v s) * Real.exp (siteE J h v s t))
      = avg J h v F s * G s * Real.exp (restE J h v s) * Real.exp (siteE J h v s t) := fun t => by ring
  have e2 : ∀ t, F (Function.update s v t) * G s * (Real.exp (restE J h v s) * Real.exp (siteE J h v s t))
      = G s * Real.exp (restE J h v s) * (F (Function.update s v t) * Real.exp (siteE J h v s t)) := fun t => by ring
  simp only [e1, e2]
  rw [integral_const_mul, integral_const_mul, avg, siteMean]
  field_simp

/-- `δ w` bounds the change of `F` when the spin at `w` changes. -/
def OscB (F : (V → Rotor m) → ℝ) (δ : V → ℝ) : Prop := ∀ w s t, |F (Function.update s w t) - F s| ≤ δ w

theorem OscB.nonneg {F : (V → Rotor m) → ℝ} {δ : V → ℝ} (hF : OscB F δ) (w : V) : 0 ≤ δ w :=
  (abs_nonneg _).trans (hF w (fun _ => north) north)

theorem OscB.total {F : (V → Rotor m) → ℝ} {δ : V → ℝ} (hF : OscB F δ) (s s' : V → Rotor m) : |F s - F s'| ≤ ∑ w, δ w := by
  have key : ∀ A : Finset V, |F (fun x => if x ∈ A then s x else s' x) - F s'| ≤ ∑ w ∈ A, δ w := by
    intro A
    induction A using Finset.induction_on with
    | empty => simp
    | insert w A hw ih =>
      have e : (fun x => if x ∈ insert w A then s x else s' x) = Function.update (fun x => if x ∈ A then s x else s' x) w (s w) := by
        funext x
        by_cases hx : x = w
        · subst hx; simp
        · simp [Function.update_of_ne hx, hx]
      rw [e, Finset.sum_insert hw]
      exact (abs_sub_le _ (F fun x => if x ∈ A then s x else s' x) _).trans (add_le_add (hF w _ _) ih)
  simpa using key Finset.univ

section Contraction

variable {J : V → V → ℝ} (hJs : ∀ x y, J x y = J y x) (hJ0 : ∀ x y, 0 ≤ J x y) {K : ℝ}
  (hK : ∀ x, ∑ y ∈ Finset.univ.erase x, J x y ≤ K) {h η : ℝ}
  (hconc : ∫ t : Rotor m, gap t * Real.exp (h * fst t) ∂rotorMeasure m ≤ η * ∫ t : Rotor m, Real.exp (h * fst t) ∂rotorMeasure m)

include hJ0 hK

theorem J_le {v w : V} (hw : w ≠ v) : J v w ≤ K :=
  (Finset.single_le_sum (f := fun w => J v w) (fun w _ => hJ0 v w) (Finset.mem_erase.2 ⟨hw, Finset.mem_univ w⟩)).trans (hK v)

include hconc

/-- The spin at `v`, given the others, is concentrated in the direction of the field. -/
theorem site_concentration (v : V) (s : V → Rotor m) :
    ∫ t, gap t * Real.exp (siteE J h v s t) ∂rotorMeasure m ≤ Real.exp (2 * K) * η * ∫ t, Real.exp (siteE J h v s t) ∂rotorMeasure m := by
  have hr : ∀ t, |∑ w ∈ Finset.univ.erase v, J v w * dotR t (s w)| ≤ K := fun t => by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun w _ => ?_).trans (hK v))
    rw [abs_mul, abs_of_nonneg (hJ0 v w)]
    exact mul_le_of_le_one_right (hJ0 v w) (abs_dotR_le _ _)
  have hE := Real.continuous_exp.comp (continuous_siteE_right J h v s)
  have hE0 : Continuous fun t : Rotor m => Real.exp (h * fst t) := Real.continuous_exp.comp (continuous_const.mul continuous_fst0)
  have h1 : ∫ t, gap t * Real.exp (siteE J h v s t) ∂rotorMeasure m ≤ Real.exp K * ∫ t : Rotor m, gap t * Real.exp (h * fst t) ∂rotorMeasure m := by
    rw [← integral_const_mul]
    refine integral_mono (integrableR (continuous_gap.mul hE)) ((integrableR (continuous_gap.mul hE0)).const_mul _) fun t => ?_
    have h2 : Real.exp (siteE J h v s t) ≤ Real.exp K * Real.exp (h * fst t) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by have := (abs_le.1 (hr t)).2; unfold siteE; linarith)
    have := mul_le_mul_of_nonneg_left h2 (gap_nonneg t)
    simp only [Function.comp]; linarith
  have h3 : ∫ t : Rotor m, Real.exp (h * fst t) ∂rotorMeasure m ≤ Real.exp K * ∫ t, Real.exp (siteE J h v s t) ∂rotorMeasure m := by
    rw [← integral_const_mul]
    refine integral_mono (integrableR hE0) ((integrableR hE).const_mul _) fun t => ?_
    simp only [Function.comp]
    rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by have := (abs_le.1 (hr t)).1; unfold siteE; linarith)
  have hZ0 : 0 < ∫ t : Rotor m, Real.exp (h * fst t) ∂rotorMeasure m := exp_int_pos (continuous_const.mul continuous_fst0)
  have hη : 0 ≤ η := by
    have h4 : 0 ≤ ∫ t : Rotor m, gap t * Real.exp (h * fst t) ∂rotorMeasure m :=
      integral_nonneg fun t => mul_nonneg (gap_nonneg t) (Real.exp_nonneg _)
    exact nonneg_of_mul_nonneg_left (h4.trans hconc) hZ0
  calc _ ≤ Real.exp K * (η * ∫ t : Rotor m, Real.exp (h * fst t) ∂rotorMeasure m) := h1.trans (mul_le_mul_of_nonneg_left hconc (Real.exp_nonneg _))
    _ ≤ Real.exp K * (η * (Real.exp K * ∫ t, Real.exp (siteE J h v s t) ∂rotorMeasure m)) := by gcongr
    _ = _ := by rw [show 2 * K = K + K by ring, Real.exp_add]; ring

/-- **Averaging over the spin at `v`** removes the oscillation there and passes a small part of it to the neighbours. -/
theorem avg_osc (v : V) {F : (V → Rotor m) → ℝ} (hF : Continuous F) {δ : V → ℝ} (hδ : OscB F δ) :
    OscB (avg J h v F) fun w => if w = v then 0 else δ w + 4 * Real.exp (10 * K) * η * J v w * δ v := by
  intro w s t'
  by_cases hw : w = v
  · subst hw; simp only [if_true, avg_update_self, sub_self, abs_zero, le_refl]
  · simp only [if_neg hw]
    have e1 : siteE J h v (Function.update s w t') = fun t => siteE J h v s t + J v w * (dotR t t' - dotR t (s w)) :=
      funext fun t => siteE_update_ne J h hw s t' t
    have hupd : ∀ t, Function.update (Function.update s w t') v t = Function.update (Function.update s v t) w t' := fun t =>
      Function.update_comm hw _ _ _
    have hcs : ∀ s : V → Rotor m, Continuous fun t : Rotor m => F (Function.update s v t) := fun s =>
      hF.comp ((continuous_update_pair v).comp (continuous_const.prodMk continuous_id))
    have h1 := site_compare (e := siteE J h v s) (κ := fun t => J v w * (dotR t t' - dotR t (s w))) (f := fun t => F (Function.update s v t))
      (f' := fun t => F (Function.update (Function.update s w t') v t)) (a := δ w) (b := δ v) (c := 2 * J v w) (K := K)
      (ρ := Real.exp (2 * K) * η) (continuous_siteE_right J h v s)
      (continuous_const.mul ((continuous_dotR_left t').sub (continuous_dotR_left (s w)))) (hcs s) (hcs _)
      (by have := hJ0 v w; linarith) (by have := J_le hJ0 hK hw; linarith) (fun t => by rw [hupd]; exact hδ w _ _)
      (fun t => by
        have := hδ v (Function.update s v north) t
        rwa [Function.update_idem] at this)
      (fun t => by
        rw [← mul_sub, abs_mul, abs_of_nonneg (hJ0 v w)]
        have := mul_le_mul_of_nonneg_left (dotR_sub_le t (s w) t') (hJ0 v w)
        linarith)
      (site_concentration hJ0 hK hconc v s)
    unfold avg
    rw [e1]
    refine h1.trans (le_of_eq ?_)
    rw [show 10 * K = 8 * K + 2 * K by ring, Real.exp_add]; ring

include hJs

/-- One averaging step on the observable. -/
theorem average_step (hη : 4 * Real.exp (10 * K) * η * K ≤ 1 / 2) (hη0 : 0 ≤ η) {k : V → ℕ} (hk : ∀ v w, w ≠ v → 0 < J v w → k v ≤ k w + 1)
    (v : V) {F : (V → Rotor m) → ℝ} (hF : Continuous F) {δ : V → ℝ} (hδ : OscB F δ) :
    ∃ F' δ', Continuous F' ∧ OscB F' δ' ∧ ∑ w, δ' w * (1 / 2) ^ k w ≤ ∑ w, δ w * (1 / 2) ^ k w ∧
      (∀ A : Finset V, v ∈ A → ∑ w ∈ A, δ' w ≤ ∑ w ∈ A, δ w - δ v / 2) ∧
      ∀ G : (V → Rotor m) → ℝ, Continuous G → (∀ s t, G (Function.update s v t) = G s) →
        ev J h (fun s => F' s * G s) = ev J h fun s => F s * G s := by
  set θ := 4 * Real.exp (10 * K) * η with hθ
  have hθ0 : 0 ≤ θ := by positivity
  have hδv := hδ.nonneg v
  have hK0 : 0 ≤ K := (Finset.sum_nonneg fun w _ => hJ0 v w).trans (hK v)
  refine ⟨avg J h v F, fun w => if w = v then 0 else δ w + θ * J v w * δ v, continuous_avg J h v hF, avg_osc hJ0 hK hconc v hF hδ, ?_, ?_,
    fun G hG hGv => ev_avg hJs h v hF hG hGv⟩
  · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v), ← Finset.add_sum_erase _ (fun w => δ w * (1 / 2) ^ k w) (Finset.mem_univ v)]
    simp only [if_true, zero_mul, zero_add]
    have h1 : ∑ w ∈ Finset.univ.erase v, (if w = v then 0 else δ w + θ * J v w * δ v) * (1 / 2 : ℝ) ^ k w
        ≤ ∑ w ∈ Finset.univ.erase v, (δ w * (1 / 2) ^ k w + θ * δ v * (2 * (1 / 2) ^ k v) * J v w) := by
      refine Finset.sum_le_sum fun w hw => ?_
      have hwv := Finset.ne_of_mem_erase hw
      rw [if_neg hwv, add_mul]
      refine add_le_add le_rfl ?_
      rcases eq_or_lt_of_le (hJ0 v w) with h0 | h0
      · rw [← h0]; simp
      · have h2 : (1 / 2 : ℝ) ^ k w ≤ 2 * (1 / 2) ^ k v := by
          have h3 : (1 / 2 : ℝ) ^ (k w + 1) ≤ (1 / 2) ^ k v := pow_le_pow_of_le_one (by norm_num) (by norm_num) (hk v w hwv h0)
          rw [pow_succ] at h3; linarith
        have h4 : 0 ≤ θ * J v w * δ v := by positivity
        calc θ * J v w * δ v * (1 / 2) ^ k w ≤ θ * J v w * δ v * (2 * (1 / 2) ^ k v) := mul_le_mul_of_nonneg_left h2 h4
          _ = _ := by ring
    rw [Finset.sum_add_distrib, ← Finset.mul_sum] at h1
    have h5 : θ * δ v * (2 * (1 / 2) ^ k v) * ∑ w ∈ Finset.univ.erase v, J v w ≤ δ v * (1 / 2) ^ k v := by
      have h6 : θ * δ v * (2 * (1 / 2) ^ k v) * ∑ w ∈ Finset.univ.erase v, J v w ≤ θ * δ v * (2 * (1 / 2) ^ k v) * K :=
        mul_le_mul_of_nonneg_left (hK v) (by positivity)
      have h7 : 0 ≤ δ v * (1 / 2 : ℝ) ^ k v := by positivity
      have h8 : θ * δ v * (2 * (1 / 2) ^ k v) * K = 2 * (θ * K) * (δ v * (1 / 2) ^ k v) := by ring
      rw [h8] at h6
      nlinarith
    linarith
  · intro A hA
    rw [← Finset.add_sum_erase _ _ hA, ← Finset.add_sum_erase _ δ hA]
    simp only [if_true, zero_add]
    have h1 : ∑ w ∈ A.erase v, (if w = v then 0 else δ w + θ * J v w * δ v) = ∑ w ∈ A.erase v, δ w + θ * δ v * ∑ w ∈ A.erase v, J v w := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun w hw => by rw [if_neg (Finset.ne_of_mem_erase hw)]; ring
    have h2 : ∑ w ∈ A.erase v, J v w ≤ K :=
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset_erase v (Finset.subset_univ A)) fun w _ _ => hJ0 v w).trans (hK v)
    have h3 : θ * δ v * ∑ w ∈ A.erase v, J v w ≤ θ * δ v * K := mul_le_mul_of_nonneg_left h2 (by positivity)
    rw [h1]
    nlinarith

/-- **The oscillation away from `y` can be made as small as one likes**, with no growth of the weighted total. -/
theorem exists_small (hη : 4 * Real.exp (10 * K) * η * K ≤ 1 / 2) (hη0 : 0 ≤ η) {k : V → ℕ} (hk : ∀ v w, w ≠ v → 0 < J v w → k v ≤ k w + 1)
    (y : V) {F : (V → Rotor m) → ℝ} (hF : Continuous F) {δ : V → ℝ} (hδ : OscB F δ) {ε : ℝ} (hε : 0 < ε) :
    ∃ F' δ', Continuous F' ∧ OscB F' δ' ∧ ∑ w, δ' w * (1 / 2) ^ k w ≤ ∑ w, δ w * (1 / 2) ^ k w ∧ ∑ w ∈ Finset.univ.erase y, δ' w ≤ ε ∧
      ∀ G : (V → Rotor m) → ℝ, Continuous G → (∀ v, v ≠ y → ∀ s t, G (Function.update s v t) = G s) →
        ev J h (fun s => F' s * G s) = ev J h fun s => F s * G s := by
  set n : ℝ := (Fintype.card V : ℝ) with hn
  have hn1 : 1 ≤ n := by
    have : 1 ≤ Fintype.card V := Fintype.card_pos_iff.2 ⟨y⟩
    rw [hn]; exact_mod_cast this
  set q : ℝ := 1 - 1 / (2 * n) with hq
  have hq0 : 0 ≤ q := by
    have : 1 / (2 * n) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
    linarith
  have hq1 : q < 1 := by have : 0 < 1 / (2 * n) := by positivity
                         linarith
  have key : ∀ N : ℕ, ∃ F' δ', Continuous F' ∧ OscB F' δ' ∧ ∑ w, δ' w * (1 / 2) ^ k w ≤ ∑ w, δ w * (1 / 2) ^ k w ∧
      ∑ w ∈ Finset.univ.erase y, δ' w ≤ q ^ N * ∑ w ∈ Finset.univ.erase y, δ w ∧
      ∀ G : (V → Rotor m) → ℝ, Continuous G → (∀ v, v ≠ y → ∀ s t, G (Function.update s v t) = G s) →
        ev J h (fun s => F' s * G s) = ev J h fun s => F s * G s := by
    intro N
    induction N with
    | zero => exact ⟨F, δ, hF, hδ, le_rfl, by simp, fun _ _ _ => rfl⟩
    | succ N ih =>
      obtain ⟨F₁, δ₁, h1, h2, h3, h4, h5⟩ := ih
      set S := ∑ w ∈ Finset.univ.erase y, δ₁ w with hS
      have hS0 : 0 ≤ S := Finset.sum_nonneg fun w _ => h2.nonneg w
      rcases (Finset.univ.erase y).eq_empty_or_nonempty with he | hne
      · refine ⟨F₁, δ₁, h1, h2, h3, ?_, h5⟩
        rw [he]; simp
      · -- a site with at least the average oscillation
        obtain ⟨v, hv, hvS⟩ : ∃ v ∈ Finset.univ.erase y, S / n ≤ δ₁ v := by
          refine Finset.exists_le_of_sum_le hne ?_
          rw [Finset.sum_const, nsmul_eq_mul]
          have h6 : ((Finset.univ.erase y).card : ℝ) ≤ n := by rw [hn]; exact_mod_cast Finset.card_le_univ (Finset.univ.erase y)
          calc ((Finset.univ.erase y).card : ℝ) * (S / n) ≤ n * (S / n) := by gcongr
            _ = S := by field_simp
        obtain ⟨F₂, δ₂, k1, k2, k3, k4, k5⟩ := average_step hJs hJ0 hK hconc hη hη0 hk v h1 h2
        refine ⟨F₂, δ₂, k1, k2, k3.trans h3, ?_, fun G hG hGy => (k5 G hG (hGy v (Finset.ne_of_mem_erase hv))).trans (h5 G hG hGy)⟩
        calc ∑ w ∈ Finset.univ.erase y, δ₂ w ≤ S - δ₁ v / 2 := k4 _ hv
          _ ≤ S - S / n / 2 := by linarith
          _ = q * S := by rw [hq]; field_simp
          _ ≤ q * (q ^ N * ∑ w ∈ Finset.univ.erase y, δ w) := mul_le_mul_of_nonneg_left h4 hq0
          _ = _ := by rw [pow_succ]; ring
  have hlim : Tendsto (fun N : ℕ => q ^ N * ∑ w ∈ Finset.univ.erase y, δ w) atTop (𝓝 (0 * ∑ w ∈ Finset.univ.erase y, δ w)) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).mul_const _
  rw [zero_mul] at hlim
  obtain ⟨N, hN⟩ := (hlim.eventually_lt_const hε).exists
  obtain ⟨F', δ', h1, h2, h3, h4, h5⟩ := key N
  exact ⟨F', δ', h1, h2, h3, h4.trans hN.le, h5⟩

end Contraction

/-! ## The covariance -/

/-- The covariance of `F` and `G` in the real field `h`. -/
noncomputable def covR (J : V → V → ℝ) (h : ℝ) (F G : (V → Rotor m) → ℝ) : ℝ :=
  ev J h (fun s => F s * G s) / ev (m := m) J h (fun _ => 1) - ev J h F / ev (m := m) J h (fun _ => 1) * (ev J h G / ev (m := m) J h (fun _ => 1))

theorem ev_one_pos (J : V → V → ℝ) (h : ℝ) : 0 < ev (m := m) J h fun _ => 1 := by
  unfold ev
  simp only [one_mul]
  refine (integral_pos_iff_support_of_nonneg (fun s => Real.exp_nonneg _) (integrable_spinsR (continuous_expE J h))).2 ?_
  have : Function.support (fun s : V → Rotor m => Real.exp (totE J h s)) = Set.univ := Set.eq_univ_of_forall fun s => (Real.exp_pos _).ne'
  rw [this, measure_univ]; exact one_pos

/-- The covariance with a function bounded by one is at most twice the oscillation. -/
theorem abs_covR_le (J : V → V → ℝ) (h : ℝ) {F G : (V → Rotor m) → ℝ} (hF : Continuous F) (hG : Continuous G) (hG1 : ∀ s, |G s| ≤ 1) {O : ℝ}
    (hO : ∀ s s', |F s - F s'| ≤ O) : |covR J h F G| ≤ 2 * O := by
  have hE := continuous_expE (m := m) J h
  set Z := ev (m := m) J h fun _ => 1 with hZ
  have hZpos : 0 < Z := ev_one_pos J h
  set c := F fun _ => north with hc
  have hO0 : 0 ≤ O := (abs_nonneg _).trans (hO (fun _ => north) fun _ => north)
  have hle : ∀ H : (V → Rotor m) → ℝ, Continuous H → ∀ B, (∀ s, |H s| ≤ B) → |ev J h H / Z| ≤ B := by
    intro H hH B hB
    rw [abs_div, abs_of_pos hZpos, div_le_iff₀ hZpos, hZ]
    unfold ev
    rw [← integral_const_mul]
    refine abs_integral_le_integral_abs.trans (integral_mono (integrable_spinsR (hH.mul hE).abs)
      ((integrable_spinsR (continuous_const.mul hE)).const_mul _) fun s => ?_)
    simp only [abs_mul, abs_of_nonneg (Real.exp_nonneg _), one_mul]
    exact mul_le_mul_of_nonneg_right (hB s) (Real.exp_nonneg _)
  have hlin : ∀ H : (V → Rotor m) → ℝ, Continuous H → ev J h (fun s => F s * H s) = ev J h (fun s => (F s - c) * H s) + c * ev J h H := by
    intro H hH
    unfold ev
    exact int_splitS c (hH.mul hE) (((hF.sub continuous_const).mul hH).mul hE) fun s => by ring
  have e1 := hlin G hG
  have e2 : ev J h F = ev J h (fun s => (F s - c) * 1) + c * Z := by
    have := hlin (fun _ => 1) continuous_const
    simpa using this
  have e3 : covR J h F G = ev J h (fun s => (F s - c) * G s) / Z - ev J h (fun s => (F s - c) * 1) / Z * (ev J h G / Z) := by
    rw [covR, ← hZ, e1, e2]; field_simp; ring
  have h1 := hle (fun s => (F s - c) * G s) ((hF.sub continuous_const).mul hG) O (fun s => by
    rw [abs_mul]; exact (mul_le_mul (hO s _) (hG1 s) (abs_nonneg _) hO0).trans (by rw [mul_one]))
  have h2 := hle (fun s => (F s - c) * 1) ((hF.sub continuous_const).mul continuous_const) O (fun s => by rw [mul_one]; exact hO s _)
  have h3 := hle G hG 1 hG1
  rw [e3]
  calc _ ≤ |ev J h (fun s => (F s - c) * G s) / Z| + |ev J h (fun s => (F s - c) * 1) / Z * (ev J h G / Z)| := abs_sub _ _
    _ ≤ O + O * 1 := add_le_add h1 (by rw [abs_mul]; exact mul_le_mul h2 h3 (abs_nonneg _) hO0)
    _ = 2 * O := by ring

/-- A component of a spin. -/
noncomputable def comp (i : Fin (m + 2)) (t : Rotor m) : ℝ := (t : EuclideanSpace ℝ (Fin (m + 2))) i

theorem abs_comp_le (i : Fin (m + 2)) (t : Rotor m) : |comp i t| ≤ 1 := by
  have h := EuclideanSpace.norm_sq_eq (𝕜 := ℝ) (t : EuclideanSpace ℝ (Fin (m + 2)))
  rw [mem_sphere_zero_iff_norm.1 t.2] at h
  have h1 : comp i t ^ 2 ≤ 1 := by
    have h2 := Finset.single_le_sum (f := fun j => ‖(t : EuclideanSpace ℝ (Fin (m + 2))) j‖ ^ 2) (fun _ _ => by positivity)
      (Finset.mem_univ i)
    simp only [Real.norm_eq_abs, sq_abs] at h2 h
    rw [one_pow] at h; rw [h]; exact h2
  exact abs_le_one_iff_mul_self_le_one.2 (by nlinarith)

theorem continuous_comp (i : Fin (m + 2)) : Continuous (comp i : Rotor m → ℝ) :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp continuous_subtype_val

/-- **Decay in a strong real field, uniformly in the volume.** -/
theorem strong_decay (m : ℕ) {K : ℝ} (hK0 : 0 ≤ K) : ∃ h₀ : ℝ, ∀ (V : Type) [Fintype V] [DecidableEq V] (J : V → V → ℝ),
    (∀ x y, J x y = J y x) → (∀ x y, 0 ≤ J x y) → (∀ x, ∑ y ∈ Finset.univ.erase x, J x y ≤ K) → ∀ h, h₀ ≤ h →
      ∀ (x y : V) (i j : Fin (m + 2)) (d : ℕ), (d : ℕ∞) ≤ (SimpleGraph.fromRel fun x y => 0 < J x y).edist x y →
        |covR (m := m) J h (fun s => comp i (s x)) fun s => comp j (s y)| ≤ 4 * (1 / 2) ^ d := by
  set η : ℝ := 1 / (8 * Real.exp (10 * K) * (K + 1)) with hη
  have hηpos : 0 < η := by positivity
  obtain ⟨h₀, -, hconc⟩ := concentration (m := m) hηpos
  refine ⟨h₀, fun V _ _ J hJs hJ0 hK h hh x y i j d hd => ?_⟩
  have hsmall : 4 * Real.exp (10 * K) * η * K ≤ 1 / 2 := by
    have e : 4 * Real.exp (10 * K) * η * K = K / (K + 1) / 2 := by rw [hη]; field_simp; ring
    have : K / (K + 1) ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
    rw [e]; linarith
  -- the distance to `y`, cut at `d`
  set 𝒢 := SimpleGraph.fromRel fun x y => 0 < J x y
  let k : V → ℕ := fun w => (min (d : ℕ∞) (𝒢.edist w y)).toNat
  have hfin : ∀ w, min (d : ℕ∞) (𝒢.edist w y) ≠ ⊤ := fun w => ne_top_of_le_ne_top (ENat.coe_ne_top d) (min_le_left _ _)
  have hkc : ∀ w, ((k w : ℕ) : ℕ∞) = min (d : ℕ∞) (𝒢.edist w y) := fun w => ENat.coe_toNat (hfin w)
  have hk : ∀ v w, w ≠ v → 0 < J v w → k v ≤ k w + 1 := by
    intro v w hwv hJ
    have hadj : 𝒢.Adj v w := (SimpleGraph.fromRel_adj _ _ _).2 ⟨hwv.symm, Or.inl hJ⟩
    have h1 : 𝒢.edist v y ≤ 1 + 𝒢.edist w y := by
      have h2 := 𝒢.edist_triangle (u := v) (v := w) (w := y)
      rwa [SimpleGraph.edist_eq_one_iff_adj.2 hadj] at h2
    have h3 : ((k v : ℕ) : ℕ∞) ≤ ((k w + 1 : ℕ) : ℕ∞) := by
      push_cast
      rw [hkc, hkc, ← min_add_add_right]
      exact min_le_min le_self_add (h1.trans (le_of_eq (add_comm _ _)))
    exact_mod_cast h3
  have hky : k y = 0 := by simp [k]
  have hkx : k x = d := by
    have : ((k x : ℕ) : ℕ∞) = (d : ℕ∞) := by rw [hkc]; exact min_eq_left hd
    exact_mod_cast this
  -- the observable
  have hF : Continuous fun s : V → Rotor m => comp i (s x) := (continuous_comp i).comp (continuous_apply x)
  have hG : Continuous fun s : V → Rotor m => comp j (s y) := (continuous_comp j).comp (continuous_apply y)
  have hδ : OscB (fun s : V → Rotor m => comp i (s x)) fun w => if w = x then 2 else 0 := by
    intro w s t
    by_cases hw : w = x
    · subst hw
      simp only [Function.update_self, if_true]
      calc _ ≤ |comp i t| + |comp i (s w)| := abs_sub _ _
        _ ≤ 1 + 1 := add_le_add (abs_comp_le _ _) (abs_comp_le _ _)
        _ = 2 := by norm_num
    · simp only [Function.update_of_ne (Ne.symm hw), sub_self, abs_zero, if_neg hw, le_refl]
  have hw0 : ∑ w, (if w = x then (2 : ℝ) else 0) * (1 / 2) ^ k w = 2 * (1 / 2) ^ d := by
    rw [Finset.sum_eq_single x] <;> simp +contextual [hkx]
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨F', δ', h1, h2, h3, h4, h5⟩ := exists_small hJs hJ0 hK (hconc h hh) hsmall hηpos.le hk y hF hδ (half_pos hε)
  rw [hw0] at h3
  -- the covariance is that of the averaged observable
  have hcov : covR J h (fun s => comp i (s x)) (fun s => comp j (s y)) = covR J h F' fun s => comp j (s y) := by
    have e1 := h5 (fun s => comp j (s y)) hG (fun v hv s t => by simp only [Function.update_of_ne (Ne.symm hv)])
    have e2 := h5 (fun _ => 1) continuous_const (fun _ _ _ _ => rfl)
    simp only [mul_one] at e2
    simp only [covR, e1, e2]
  -- its oscillation
  have hosc : ∑ w, δ' w ≤ 2 * (1 / 2) ^ d + ε / 2 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ y)]
    refine add_le_add (le_trans ?_ h3) h4
    have h6 := Finset.single_le_sum (f := fun w => δ' w * (1 / 2 : ℝ) ^ k w) (fun w _ => mul_nonneg (h2.nonneg w) (by positivity)) (Finset.mem_univ y)
    simpa [hky] using h6
  rw [hcov]
  refine (abs_covR_le J h h1 hG (fun s => abs_comp_le _ _) fun s s' => (h2.total s s').trans hosc).trans (le_of_eq ?_)
  ring

end RH.RotorLeeYang
