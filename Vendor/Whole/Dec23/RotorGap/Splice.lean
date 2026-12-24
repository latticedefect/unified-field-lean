import Vendor.Whole.Dec23.RotorLeeYang.StrongDecay

/-!
# Rotors with some spins held fixed, and rotations of the others

* `splice M p s`: the configuration `s` on `M` and `p` off `M`. `integral_splice`: integrating over `s` and then over `p` is integrating
  once, so a bound for every fixed `p` averages.
* `turn i j t s`: the rotation of one spin by the angle `t` in the plane of the coordinates `i`, `j`; `twist i j a t s`: the rotation of
  each spin `s x` by the angle `t · a x`. The integral over the spins of `M` does not change under `twist` when `a = 0` off `M`.
* `ibp`: hence the integral of the derivative of a function along such a rotation vanishes.

Why it is here: these are the integrations by parts from which the stiffness of an annulus of rotors is bounded.
-/

set_option autoImplicit false

namespace RH.RotorGap

open Filter Topology MeasureTheory RH.RotorLeeYang

variable {m : ℕ} {V : Type} [Fintype V] [DecidableEq V]

instance : IsFiniteMeasure (spins V m) := IsZeroOrProbabilityMeasure.toIsFiniteMeasure _

instance : SigmaFinite (spins V m) := IsFiniteMeasure.toSigmaFinite _

instance : SFinite (spins V m) := inferInstance

/-! ## Holding spins fixed -/

/-- The configuration `s` on `M` and `p` off `M`. -/
def splice (M : Finset V) (p s : V → Rotor m) : V → Rotor m := fun v => if v ∈ M then s v else p v

theorem continuous_splice (M : Finset V) : Continuous fun q : (V → Rotor m) × (V → Rotor m) => splice M q.1 q.2 := by
  refine continuous_pi fun v => ?_
  by_cases hv : v ∈ M
  · simp only [splice, if_pos hv]; exact (continuous_apply v).comp continuous_snd
  · simp only [splice, if_neg hv]; exact (continuous_apply v).comp continuous_fst

theorem continuous_splice_right (M : Finset V) (p : V → Rotor m) : Continuous (splice M p) :=
  (continuous_splice M).comp (continuous_const.prodMk continuous_id)

theorem splice_splice (M : Finset V) (p s s' : V → Rotor m) : splice M (splice M p s) s' = splice M p s' := by
  funext v; by_cases hv : v ∈ M <;> simp [splice, hv]

theorem map_splice (M : Finset V) :
    ((spins V m).prod (spins V m)).map (fun q => splice M q.1 q.2) = spins V m := by
  symm
  refine Measure.pi_eq fun E hE => ?_
  rw [Measure.map_apply (continuous_splice M).measurable (MeasurableSet.univ_pi hE)]
  have hset : (fun q : (V → Rotor m) × (V → Rotor m) => splice M q.1 q.2) ⁻¹' (Set.univ.pi E)
      = (Set.univ.pi fun v => if v ∈ M then Set.univ else E v) ×ˢ (Set.univ.pi fun v => if v ∈ M then E v else Set.univ) := by
    ext ⟨p, s⟩
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_prod, splice]
    constructor
    · intro h
      refine ⟨fun v => ?_, fun v => ?_⟩ <;> by_cases hv : v ∈ M
      · simp [hv]
      · simpa [hv] using h v
      · simpa [hv] using h v
      · simp [hv]
    · rintro ⟨h1, h2⟩ v
      by_cases hv : v ∈ M
      · simpa [hv] using h2 v
      · simpa [hv] using h1 v
  rw [hset, Measure.prod_prod, spins, Measure.pi_pi, Measure.pi_pi, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun v _ => ?_
  by_cases hv : v ∈ M <;> simp [hv]

/-- **Integrating in two steps**: over the spins of `M` with the others held fixed, then over the others. -/
theorem integral_splice {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [SecondCountableTopology E] {f : (V → Rotor m) → E}
    (hf : Continuous f) (M : Finset V) : ∫ p, ∫ s, f (splice M p s) ∂spins V m ∂spins V m = ∫ s, f s ∂spins V m := by
  have hc : Continuous fun q : (V → Rotor m) × (V → Rotor m) => f (splice M q.1 q.2) := hf.comp (continuous_splice M)
  conv_rhs => rw [← map_splice M]
  rw [integral_map (continuous_splice M).measurable.aemeasurable hf.aestronglyMeasurable]
  exact (integral_prod (fun q : (V → Rotor m) × (V → Rotor m) => f (splice M q.1 q.2))
    (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))).symm

theorem continuous_integral_splice {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : (V → Rotor m) → E}
    (hf : Continuous f) (M : Finset V) : Continuous fun p => ∫ s, f (splice M p s) ∂spins V m := by
  have := continuous_parametric_integral_of_continuous (μ := spins V m) (f := fun p s => f (splice M p s))
    (hf.comp (continuous_splice M)) isCompact_univ
  simpa using this

/-! ## Rotations in a coordinate plane -/

/-- The rotation of a spin by the angle `t` in the plane of the coordinates `i ≠ j`. -/
noncomputable def turn {i j : Fin (m + 2)} (hij : i ≠ j) (t : ℝ) : Rotor m → Rotor m :=
  sphereMap (Classical.choose (exists_rotation hij (Real.cos_sq_add_sin_sq t)))

theorem comp_turn {i j : Fin (m + 2)} (hij : i ≠ j) (t : ℝ) (s : Rotor m) (k : Fin (m + 2)) :
    comp k (turn hij t s) = comp k s + (if k = i then (Real.cos t - 1) * comp i s - Real.sin t * comp j s else 0)
      + (if k = j then Real.sin t * comp i s + (Real.cos t - 1) * comp j s else 0) :=
  Classical.choose_spec (exists_rotation hij (Real.cos_sq_add_sin_sq t)) s k

theorem measurePreserving_turn {i j : Fin (m + 2)} (hij : i ≠ j) (t : ℝ) :
    MeasurePreserving (turn hij t) (rotorMeasure m) (rotorMeasure m) :=
  ⟨(continuous_sphereMap _).measurable, map_sphereMap _⟩

attribute [irreducible] turn

theorem rotor_ext {s t : Rotor m} (h : ∀ k, comp k s = comp k t) : s = t :=
  Subtype.ext (PiLp.ext h)

theorem continuous_turn {i j : Fin (m + 2)} (hij : i ≠ j) : Continuous fun q : ℝ × Rotor m => turn hij q.1 q.2 := by
  have h : ∀ k, Continuous fun q : ℝ × Rotor m => comp k (turn hij q.1 q.2) := by
    intro k
    simp only [comp_turn]
    have hc : ∀ k, Continuous fun q : ℝ × Rotor m => comp k q.2 := fun k => (continuous_comp k).comp continuous_snd
    have h1 : Continuous fun q : ℝ × Rotor m => Real.cos q.1 := Real.continuous_cos.comp continuous_fst
    have h2 : Continuous fun q : ℝ × Rotor m => Real.sin q.1 := Real.continuous_sin.comp continuous_fst
    refine ((hc k).add ?_).add ?_
    · split_ifs
      · exact ((h1.sub continuous_const).mul (hc i)).sub (h2.mul (hc j))
      · exact continuous_const
    · split_ifs
      · exact (h2.mul (hc i)).add ((h1.sub continuous_const).mul (hc j))
      · exact continuous_const
  refine Continuous.subtype_mk (f := fun q : ℝ × Rotor m => ((turn hij q.1 q.2 : Rotor m) : EuclideanSpace ℝ (Fin (m + 2)))) ?_ _
  exact (PiLp.continuous_toLp 2 _).comp (continuous_pi h)

/-- The rotation of the spin at `x` by the angle `t · a x`. -/
noncomputable def twist {i j : Fin (m + 2)} (hij : i ≠ j) (a : V → ℝ) (t : ℝ) (s : V → Rotor m) : V → Rotor m :=
  fun x => turn hij (t * a x) (s x)

theorem turn_zero {i j : Fin (m + 2)} (hij : i ≠ j) (s : Rotor m) : turn hij 0 s = s :=
  rotor_ext fun k => by rw [comp_turn]; simp

theorem twist_zero {i j : Fin (m + 2)} (hij : i ≠ j) (a : V → ℝ) (s : V → Rotor m) : twist hij a 0 s = s := by
  funext x; simp only [twist, zero_mul, turn_zero]

theorem continuous_twist {i j : Fin (m + 2)} (hij : i ≠ j) (a : V → ℝ) :
    Continuous fun q : ℝ × (V → Rotor m) => twist hij a q.1 q.2 :=
  continuous_pi fun x => (continuous_turn hij).comp ((continuous_fst.mul continuous_const).prodMk ((continuous_apply x).comp continuous_snd))

theorem measurePreserving_twist {i j : Fin (m + 2)} (hij : i ≠ j) (a : V → ℝ) (t : ℝ) :
    MeasurePreserving (twist (m := m) hij a t) (spins V m) (spins V m) := by
  have h : ∀ x : V, MeasurePreserving (turn hij (t * a x)) (rotorMeasure m) (rotorMeasure m) := fun x => measurePreserving_turn hij _
  exact measurePreserving_pi (fun _ : V => rotorMeasure m) (fun _ : V => rotorMeasure m) h

theorem integral_twist {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {i j : Fin (m + 2)} (hij : i ≠ j) (a : V → ℝ) (t : ℝ)
    {f : (V → Rotor m) → E} (hf : Continuous f) : ∫ s, f (twist hij a t s) ∂spins V m = ∫ s, f s ∂spins V m := by
  have hmp := measurePreserving_twist (m := m) hij a t
  conv_rhs => rw [← hmp.map_eq]
  rw [integral_map hmp.measurable.aemeasurable hf.aestronglyMeasurable]

theorem splice_twist {i j : Fin (m + 2)} (hij : i ≠ j) {M : Finset V} {a : V → ℝ} (ha : ∀ v ∉ M, a v = 0) (t : ℝ) (p s : V → Rotor m) :
    splice M p (twist hij a t s) = twist hij a t (splice M p s) := by
  funext v
  by_cases hv : v ∈ M
  · simp [splice, twist, hv]
  · simp only [splice, twist, if_neg hv, ha v hv, mul_zero, turn_zero]

/-- The derivative of a component along a rotation. -/
theorem hasDerivAt_comp_turn {i j : Fin (m + 2)} (hij : i ≠ j) (a t : ℝ) (s : Rotor m) (k : Fin (m + 2)) :
    HasDerivAt (fun t : ℝ => comp k (turn hij (t * a) s))
      (a * ((if k = j then comp i (turn hij (t * a) s) else 0) - (if k = i then comp j (turn hij (t * a) s) else 0))) t := by
  have h0 : HasDerivAt (fun t : ℝ => t * a) a t := by simpa using (hasDerivAt_id t).mul_const a
  have hc := h0.cos
  have hs := h0.sin
  simp only [comp_turn, if_true, if_neg hij, if_neg hij.symm, add_zero]
  by_cases hki : k = i
  · subst hki
    simp only [if_true, if_neg hij, add_zero]
    exact ((((hc.sub_const 1).mul_const (comp k s)).sub (hs.mul_const (comp j s))).const_add (comp k s)).congr_deriv (by ring)
  · by_cases hkj : k = j
    · subst hkj
      simp only [if_true, if_neg hki, add_zero]
      exact (((hs.mul_const (comp i s)).add ((hc.sub_const 1).mul_const (comp k s))).const_add (comp k s)).congr_deriv (by ring)
    · simp only [if_neg hki, if_neg hkj, add_zero, sub_zero, mul_zero]
      exact hasDerivAt_const _ _

/-! ## Integration by parts -/

/-- **Integration by parts**: with the spins off `M` held fixed, the integral over the spins of `M` of the derivative of a function along a
rotation of the spins of `M` vanishes. -/
theorem ibp {i j : Fin (m + 2)} (hij : i ≠ j) {M : Finset V} {a : V → ℝ} (ha : ∀ v ∉ M, a v = 0) {F F' : (V → Rotor m) → ℂ}
    (hF : Continuous F) (hF' : Continuous F') (hd : ∀ s t, HasDerivAt (fun t => F (twist hij a t s)) (F' (twist hij a t s)) t)
    (p : V → Rotor m) : ∫ s, F' (splice M p s) ∂spins V m = 0 := by
  obtain ⟨C, hC⟩ : ∃ C, ∀ s, ‖F' s‖ ≤ C := by
    obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hF'.continuousOn
    exact ⟨C, fun s => hC s (Set.mem_univ s)⟩
  have hsp : ∀ t, Continuous fun s => twist hij a t (splice M p s) := fun t =>
    ((continuous_twist hij a).comp (continuous_const.prodMk (continuous_splice_right M p)))
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := spins V m) (F := fun t s => F (twist hij a t (splice M p s)))
    (F' := fun t s => F' (twist hij a t (splice M p s))) (x₀ := (0 : ℝ)) (bound := fun _ => C) (s := Set.univ) Filter.univ_mem
    (Eventually.of_forall fun t => (hF.comp (hsp t)).aestronglyMeasurable)
    ((hF.comp (hsp 0)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (hF'.comp (hsp 0)).aestronglyMeasurable (Eventually.of_forall fun s t _ => hC _) (integrable_const C)
    (Eventually.of_forall fun s t _ => hd _ t)
  have h1 : (fun t => ∫ s, F (twist hij a t (splice M p s)) ∂spins V m) = fun _ => ∫ s, F (splice M p s) ∂spins V m := by
    funext t
    simp only [← splice_twist hij ha]
    exact integral_twist hij a t (hF.comp (continuous_splice_right M p))
  have h2 := h.2
  rw [h1] at h2
  have h3 := h2.unique (hasDerivAt_const _ _)
  simpa only [twist_zero] using h3

end RH.RotorGap
