import Vendor.Whole.Jan02.ColourPoint.Vacuum

/-!
# Colour at one point of space has a gap at every coupling, and light has none

Tom, 2027-01-02: "should we build up from the basics", "Colour at one point".

`SU(2)` fields constant in space, `H_g = −(g²/2) Δ + (1/2g²) Σ |A_i × A_j|²` on `L²(ℝ⁹)`.

* `gap g = λ₁(g) − λ₀(g)`; **`gap_pos`**, **`gap_scaling`**: `gap g = g^(2/3) gap 1 > 0`, at every `g > 0`, however weak.
* **`vacuum_colourless`**: the vacuum is one, positive almost everywhere, and the same after the colours are turned by any rotation: Gauss's law holds in it.
* **`colour_at_one_point`**: all of it in one statement, with light beside it.

**What it teaches.** Classically colour and light are both free to run away: fields that line up cost nothing (`flat`). In the quantum theory the field at right angles to
`A` is an oscillator of rate `|A|`, so lining up costs `|A|`, and the field is held. What does not commute makes the gap. For one colour nothing is at right angles, and
there are states of any small energy.

**What it does not say.** This is one point of space. There is no lattice here and no volume, so it says nothing of `SmallBox` at large `β`, nor of the gap on `ℝ⁴`.

**Triviality check.** That the spectrum is discrete is Simon's theorem of 1983, and the scaling is Symanzik's. New here is the Lean, from Rellich's theorem up.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.ColourPoint

open MeasureTheory Filter Topology Complex Set RH.GravityLaw.ManyPoints
open scoped InnerProductSpace ContDiff ComplexConjugate Matrix

/-! ## 1. The gap -/

/-- The distance from the vacuum to the next level. -/
def gap (g : ℝ) : ℝ := level g 1 - level g 0

theorem colour_s {g : ℝ} (hg : 0 < g) : (colour g).s ≠ 0 := (div_pos hg (Real.sqrt_pos.2 zero_lt_two)).ne'

/-- **The gap is there at every coupling.** -/
theorem gap_pos {g : ℝ} (hg : 0 < g) : 0 < gap g := by
  obtain ⟨S⟩ := exists_levels hg
  have h := first_lt_second (colour g) (colour_s hg) S
  rw [level_eq hg S, level_eq hg S] at h
  exact sub_pos.2 h

/-- **The gap scales exactly.** -/
theorem gap_scaling {g : ℝ} (hg : 0 < g) : gap g = g ^ (2 / 3 : ℝ) * gap 1 := by
  rw [gap, gap, level_scaling hg, level_scaling hg 0]; ring

/-! ## 2. Turning the colours -/

/-- The colours of all three fields turned by `R`. -/
def turn (R : Matrix (Fin 3) (Fin 3) ℝ) : (Nine → ℝ) →ₗ[ℝ] (Nine → ℝ) where
  toFun x p := (R *ᵥ fun b => x (p.1, b)) p.2
  map_add' x y := funext fun p => congrFun (R.mulVec_add (fun b => x (p.1, b)) (fun b => y (p.1, b))) p.2
  map_smul' c x := funext fun p => congrFun (R.mulVec_smul c (fun b => x (p.1, b))) p.2

theorem turn_apply (R : Matrix (Fin 3) (Fin 3) ℝ) (x : Nine → ℝ) (i : Fin 3) : (fun b => turn R x (i, b)) = R *ᵥ fun b => x (i, b) := rfl

theorem turn_turn (R T : Matrix (Fin 3) (Fin 3) ℝ) (x : Nine → ℝ) : turn R (turn T x) = turn (R * T) x := by
  funext p
  show (R *ᵥ (T *ᵥ fun b => x (p.1, b))) p.2 = ((R * T) *ᵥ fun b => x (p.1, b)) p.2
  rw [Matrix.mulVec_mulVec]

theorem turn_one (x : Nine → ℝ) : turn 1 x = x := by
  funext p
  show ((1 : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ fun b => x (p.1, b)) p.2 = _
  rw [Matrix.one_mulVec]

section rotation

variable {R : Matrix (Fin 3) (Fin 3) ℝ} (hR : R * Rᵀ = 1)

include hR in
theorem hR' : Rᵀ * R = 1 := mul_eq_one_comm.1 hR

include hR in
theorem dot_turn (u v : Fin 3 → ℝ) : (R *ᵥ u) ⬝ᵥ (R *ᵥ v) = u ⬝ᵥ v := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, hR' hR, Matrix.one_mulVec]

/-- The turning of the fields, both ways. -/
def turnE : (Nine → ℝ) ≃L[ℝ] (Nine → ℝ) :=
  (LinearEquiv.ofLinear (turn R) (turn Rᵀ) (LinearMap.ext fun x => by show turn R (turn Rᵀ x) = x; rw [turn_turn, hR, turn_one])
    (LinearMap.ext fun x => by show turn Rᵀ (turn R x) = x; rw [turn_turn, hR' hR, turn_one])).toContinuousLinearEquiv

theorem turnE_apply (x : Nine → ℝ) : turnE hR x = turn R x := rfl

include hR in
theorem dt_turn (j : Fin 3) (x : Nine → ℝ) : dt j (turn R x) = dt j x := dot_turn hR (fun b => x (j, b)) fun b => x (j + 1, b)

include hR in
theorem nn_turn (j : Fin 3) (x : Nine → ℝ) : nn j (turn R x) = nn j x := by
  have h := dot_turn hR (fun b => x (j, b)) fun b => x (j, b)
  simp only [dotProduct, ← pow_two] at h
  exact h

/-- Lagrange's identity. -/
theorem cr_sq (j : Fin 3) (x : Nine → ℝ) : ∑ c, cr (j, c) x ^ 2 = nn (j + 1) x * nn j x - dt j x ^ 2 := by
  simp only [nn, dt, cr, Fin.sum_univ_three, Fin.isValue, zero_add, show (1 : Fin 3) + 1 = 2 from rfl, show (2 : Fin 3) + 1 = 0 from rfl,
    show (1 : Fin 3) + 2 = 0 from rfl, show (2 : Fin 3) + 2 = 1 from rfl]
  ring

include hR in
theorem cr_turn (x : Nine → ℝ) : ∑ p, cr p (turn R x) ^ 2 = ∑ p, cr p x ^ 2 := by
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [cr_sq, cr_sq, nn_turn hR, nn_turn hR, dt_turn hR]

include hR in
/-- Turning keeps the volume. -/
theorem turn_volume : MeasurePreserving (turn R) (volume : Measure (Nine → ℝ)) volume := by
  have h1 : turn R ∘ₗ turn Rᵀ = LinearMap.id := LinearMap.ext fun x => by show turn R (turn Rᵀ x) = x; rw [turn_turn, hR, turn_one]
  have h2 : LinearMap.det (turn R) * LinearMap.det (turn Rᵀ) = 1 := by rw [← LinearMap.det_comp, h1, LinearMap.det_id]
  have h0 : LinearMap.det (turn R) ≠ 0 := left_ne_zero_of_mul_eq_one h2
  -- a ball of the length goes to itself
  let B : Set (Nine → ℝ) := {x | ∑ j, nn j x ≤ 1}
  have cB : Continuous fun x : Nine → ℝ => ∑ j, nn j x := continuous_finset_sum _ fun j _ => (smooth_nn j).continuous
  have hB : MeasurableSet B := (isClosed_le cB continuous_const).measurableSet
  have hpre : turn R ⁻¹' B = B := by ext x; simp only [B, mem_preimage, mem_setOf_eq, nn_turn hR]
  have hle : ∀ x ∈ B, ∀ p, |x p| ≤ 1 := fun x hx p => by
    have a : x p ^ 2 ≤ nn p.1 x := Finset.single_le_sum (f := fun c => x (p.1, c) ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ p.2)
    have b : nn p.1 x ≤ ∑ j, nn j x := Finset.single_le_sum (f := fun j => nn j x) (fun j _ => nn_nonneg j x) (Finset.mem_univ p.1)
    exact abs_le_of_sq_le_sq (by have c : ∑ j, nn j x ≤ 1 := hx; linarith) zero_le_one
  have fin : volume B ≠ ⊤ := by
    refine ne_top_of_le_ne_top (measure_closedBall_lt_top (x := (0 : Nine → ℝ)) (r := 1)).ne (measure_mono fun x hx => ?_)
    rw [mem_closedBall_zero_iff]
    exact (pi_norm_le_iff_of_nonneg zero_le_one).2 (hle x hx)
  have pos : volume B ≠ 0 := by
    have o : IsOpen {x : Nine → ℝ | ∑ j, nn j x < 1} := isOpen_lt cB continuous_const
    refine fun h => (o.measure_pos volume ⟨0, by simp [nn]⟩).ne' (measure_mono_null (t := B) (fun x (hx : ∑ j, nn j x < 1) => hx.le) h)
  have h3 := Measure.addHaar_preimage_linearMap volume h0 B
  rw [hpre] at h3
  have h4 : ENNReal.ofReal |(LinearMap.det (turn R))⁻¹| = 1 := by
    have := (ENNReal.mul_eq_right pos fin).1 h3.symm
    exact this
  refine ⟨(turnE hR).continuous.measurable, ?_⟩
  rw [Measure.map_linearMap_addHaar_eq_smul_addHaar volume h0, h4, one_smul]

/-- A test function of the turned fields. -/
def turnT : Test Nine →ₗ[ℂ] Test Nine where
  toFun f := ⟨fun x => f.1 (turnE hR x), (smooth f).comp (turnE hR).contDiff, (cpt f).comp_homeomorph (turnE hR).toHomeomorph⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem integral_turn (φ : (Nine → ℝ) → ℝ) : ∫ x, φ (turnE hR x) = ∫ x, φ x :=
  (turn_volume hR).integral_comp (turnE hR).toHomeomorph.measurableEmbedding φ

theorem turnT_norm (f : Test Nine) : ‖toSt (turnT hR f)‖ = ‖toSt f‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [norm_toSt, norm_toSt]
  exact integral_turn hR fun x => ‖f.1 x‖ ^ 2

theorem turn_single (i a : Fin 3) : turn R (Pi.single (i, a) 1) = ∑ b, R b a • (Pi.single (i, b) 1 : Nine → ℝ) := by
  funext p
  obtain ⟨j, c⟩ := p
  rw [Finset.sum_apply]
  show ∑ b, R c b * (Pi.single (i, a) 1 : Nine → ℝ) (j, b) = _
  simp only [Pi.smul_apply, Pi.single_apply, Prod.mk.injEq, smul_eq_mul, mul_ite, mul_one, mul_zero]
  by_cases h : j = i <;> simp [h]

theorem pd_turn (i a : Fin 3) (f : Test Nine) (x : Nine → ℝ) : (pd (i, a) (turnT hR f)).1 x = ∑ b, (R b a : ℂ) * (pd (i, b) f).1 (turnE hR x) := by
  have h := ((diff f (turnE hR x)).hasFDerivAt.comp x (turnE hR).hasFDerivAt).fderiv
  show fderiv ℝ (f.1 ∘ turnE hR) x (Pi.single (i, a) 1) = _
  rw [h, ContinuousLinearMap.comp_apply]
  have e : ((turnE hR : (Nine → ℝ) →L[ℝ] Nine → ℝ) (Pi.single (i, a) 1)) = ∑ b, R b a • (Pi.single (i, b) 1 : Nine → ℝ) := turn_single i a
  rw [e, map_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [map_smul, real_smul]; rfl

include hR in
theorem sum_sq_turn (v : Fin 3 → ℂ) : ∑ a, ‖∑ b, (R b a : ℂ) * v b‖ ^ 2 = ∑ b, ‖v b‖ ^ 2 := by
  have hT : Rᵀ * Rᵀᵀ = 1 := by rw [Matrix.transpose_transpose]; exact hR' hR
  have key : ∀ u : Fin 3 → ℝ, ∑ a, (∑ b, R b a * u b) ^ 2 = ∑ b, u b ^ 2 := fun u => by
    have h := dot_turn hT u u
    simp only [dotProduct, ← pow_two] at h
    exact h
  have e : ∀ z : ℂ, ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := fun z => by rw [← normSq_eq_norm_sq, normSq_apply]; ring
  simp only [e, re_sum, im_sum, re_ofReal_mul, im_ofReal_mul, Finset.sum_add_distrib, key]

theorem grad_turn (f : Test Nine) : grad (turnT hR f) = grad f := by
  have h : ∀ f : Test Nine, grad f = ∫ x, ∑ i, ∑ a, ‖(pd (i, a) f).1 x‖ ^ 2 := fun f => by
    rw [grad, Fintype.sum_prod_type, integral_finset_sum _ fun i _ => integrable_finset_sum _ fun a _ => integrable_sq _]
    exact Finset.sum_congr rfl fun i _ => (integral_finset_sum _ fun a _ => integrable_sq _).symm
  rw [h, h f, ← integral_turn hR fun x => ∑ i, ∑ a, ‖(pd (i, a) f).1 x‖ ^ 2]
  refine integral_congr_ae (.of_forall fun x => Finset.sum_congr rfl fun i _ => ?_)
  simp only [pd_turn]
  exact sum_sq_turn hR fun b => (pd (i, b) f).1 (turnE hR x)

theorem comm_turn (f : Test Nine) : comm (turnT hR f) = comm f := by
  have h : ∀ f : Test Nine, comm f = ∫ x, (∑ p, cr p x ^ 2) * ‖f.1 x‖ ^ 2 := fun f => by
    rw [comm, ← integral_finset_sum _ fun p _ => integrable_dens (w := fun x => cr p x ^ 2) ((smooth_cr p).continuous.pow 2) f]
    exact integral_congr_ae (.of_forall fun x => (Finset.sum_mul _ _ _).symm)
  rw [h, h f, ← integral_turn hR fun x => (∑ p, cr p x ^ 2) * ‖f.1 x‖ ^ 2]
  refine integral_congr_ae (.of_forall fun x => ?_)
  show (∑ p, cr p x ^ 2) * ‖f.1 (turnE hR x)‖ ^ 2 = (∑ p, cr p (turnE hR x) ^ 2) * ‖f.1 (turnE hR x)‖ ^ 2
  rw [turnE_apply, cr_turn hR]

theorem turnT_energy (g : ℝ) (f : Test Nine) : energy (colour g) (ofTest (colour g) (turnT hR f)) = 1 * energy (colour g) (ofTest (colour g) f) := by
  rw [colour_energy, colour_energy, grad_turn, comm_turn, one_mul]

theorem turnT_surj : Function.Surjective (turnT hR) := fun f => by
  have hT : Rᵀ * Rᵀᵀ = 1 := by rw [Matrix.transpose_transpose]; exact hR' hR
  refine ⟨turnT hT f, Subtype.ext (funext fun x => ?_)⟩
  show f.1 (turn Rᵀ (turn R x)) = f.1 x
  rw [turn_turn, hR' hR, turn_one]

/-- On the states the turning is the turning of the fields. -/
theorem onSt_turn (x : St Nine) : ∀ᵐ y, onSt (turnT hR) x y = x (turn R y) := by
  have e : onSt (turnT hR) x = Lp.compMeasurePreservingₗᵢ ℂ (turn R) (turn_volume hR) x := by
    refine (dense_toSt (ι := Nine)).induction_on (p := fun x => onSt (turnT hR) x = Lp.compMeasurePreservingₗᵢ ℂ (turn R) (turn_volume hR) x) x
      (isClosed_eq (by fun_prop) (LinearIsometry.continuous _)) fun f => ?_
    rw [onSt_toSt _ (turnT_norm hR)]
    refine Lp.ext ((toSt_ae _).trans ?_)
    refine EventuallyEq.trans ?_ (Lp.coeFn_compMeasurePreserving (toSt f) (turn_volume hR)).symm
    filter_upwards [(turn_volume hR).quasiMeasurePreserving.ae (toSt_ae f)] with y a
    exact a.symm
  rw [e]; exact Lp.coeFn_compMeasurePreserving x (turn_volume hR)

/-- A symmetry of the energy is one of the resolvent. -/
theorem eig_turn {g c : ℝ} {w : St Nine} (hw : Eig (colour g) c w) : Eig (colour g) c (onSt (turnT hR) w) := by
  have h1 := turnT_norm hR
  have h2 := turnT_energy hR g
  have hd : DenseRange (onDom (turnT hR) (colour g) (colour g)) := (dense_ofTest (colour g)).mono (by
    rintro _ ⟨f, rfl⟩
    obtain ⟨k, rfl⟩ := turnT_surj hR f
    exact ⟨ofTest _ k, onDom_ofTest _ h1 h2 zero_le_one k⟩)
  have hb : back (colour g) (onSt (turnT hR) w) = onDom (turnT hR) (colour g) (colour g) (back (colour g) w) := by
    refine hd.eq_of_inner_right ℂ fun v => ?_
    rw [inner_back, onDom_emb _ h1 h2 zero_le_one, onDom_inner _ h1 h2 zero_le_one, inner_back]
    have a := (unit (turnT hR) h1 (turnT_surj hR)).inner_map_map ((form (colour g)).emb v) w
    simp only [unit_apply] at a
    rw [a]; simp
  show (c : ℂ) • (form (colour g)).emb (back (colour g) (onSt (turnT hR) w)) = _
  rw [hb, onDom_emb _ h1 h2 zero_le_one, ← map_smul]
  exact congrArg _ hw

end rotation

/-! ## 3. The vacuum -/

/-- **The vacuum has no colour**: at every coupling there is one lowest state, positive almost everywhere, and turning the colours of the fields by any rotation does not
change it. -/
theorem vacuum_colourless {g : ℝ} (hg : 0 < g) : ∃ w : St Nine, ‖w‖ = 1 ∧ NN w ∧ (∀ᵐ y, w y ≠ 0) ∧ Eig (colour g) (1 + level g 0) w ∧
    (∀ x, Eig (colour g) (1 + level g 0) x → ∃ a : ℂ, x = a • w) ∧ ∀ R : Matrix (Fin 3) (Fin 3) ℝ, R * Rᵀ = 1 → ∀ᵐ y, w (turn R y) = w y := by
  obtain ⟨S⟩ := exists_levels hg
  have h0 : Eig (colour g) (1 + level g 0) (S.e 0) := by rw [← level_eq hg S]; exact spectral_eig S 0
  have hf : ∀ u : Dom (colour g), (1 + level g 0) * ‖(form (colour g)).emb u‖ ^ 2 ≤ ‖u‖ ^ 2 := by rw [← level_eq hg S]; exact spectral_floor S
  have hc : (1 + level g 0 : ℝ) ≠ 0 := by have := level_pos hg 0; positivity
  obtain ⟨w, h1, h2, h3, h4, h5⟩ := vacuum (colour g) (colour_s hg) hc hf h0 (S.e.orthonormal.ne_zero 0)
  refine ⟨w, h1, h2, h3, h4, h5, fun R hR => ?_⟩
  obtain ⟨a, ha⟩ := h5 _ (eig_turn hR h4)
  have t := onSt_turn hR w
  have n : ‖a‖ = 1 := by
    have b := onSt_norm _ (turnT_norm hR) w
    rwa [ha, norm_smul, h1, mul_one] at b
  rw [ha] at t
  have a1 : a = 1 := by
    have hp : ∀ᵐ y, w (turn R y) = ((‖w (turn R y)‖ : ℝ) : ℂ) := (turn_volume hR).quasiMeasurePreserving.ae h2
    obtain ⟨y, k1, k2, k3, k4, k5⟩ := (t.and (hp.and (h2.and (h3.and (smul_ae a w))))).exists
    rw [k5] at k1
    have k6 : ‖w (turn R y)‖ = ‖w y‖ := by rw [← k1, norm_mul, n, one_mul]
    rw [k2, k6, ← k3] at k1
    exact mul_right_cancel₀ k4 (k1.trans (one_mul _).symm)
  filter_upwards [t, smul_ae a w] with y k1 k2
  rw [← k1, k2, a1, one_mul]

/-- **Colour at one point of space, and light beside it.**
1. Classically nothing holds the field: fields of every size that line up have no potential energy.
2. At every coupling the quantum states have a list of levels going to infinity, all above zero.
3. The first two are apart, and the gap is exactly `g^(2/3)` times the gap at `g = 1`.
4. For light, at every rate of motion `s` and every `ε > 0`, there are infinitely many orthonormal states of energy at most `ε`, and there is no list of levels. -/
theorem colour_at_one_point :
    (∀ (v n : Fin 3 → ℝ) (t : ℝ) (p : Nine), cr p (fun q => t * v q.1 * n q.2) = 0) ∧
    (∀ g : ℝ, 0 < g → Nonempty (Spectral (form (colour g)) 1) ∧ Monotone (level g) ∧ Tendsto (level g) atTop atTop ∧ (∀ n, 0 < level g n) ∧
      0 < gap g ∧ gap g = g ^ (2 / 3 : ℝ) * gap 1) ∧
    (∀ s ε : ℝ, 0 < ε → ∃ u : ℕ → Dom (light (Fin 3) s), Orthonormal ℂ (fun m => (form (light (Fin 3) s)).emb (u m)) ∧ ∀ m, energy (light (Fin 3) s) (u m) ≤ ε) ∧
    ∀ s : ℝ, IsEmpty (Spectral (form (light (Fin 3) s)) 1) :=
  ⟨flat, fun _ hg => ⟨exists_levels hg, level_mono hg, level_tendsto hg, level_pos hg, gap_pos hg, gap_scaling hg⟩,
    fun s _ hε => light_low s hε, fun s => light_no_levels s⟩

end RH.ColourPoint

end

#print axioms RH.ColourPoint.colour_at_one_point
#print axioms RH.ColourPoint.vacuum_colourless
#print axioms RH.ColourPoint.compact_form
