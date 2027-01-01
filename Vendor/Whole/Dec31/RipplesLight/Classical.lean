import Vendor.Whole.Dec30.EinsteinLimit.VacClass

/-!
# Gowdy metrics with light in them

`gowdy_isVacuum_iff` is Einstein's equations with nothing in space. Here two streams of light run round the circle, one each way: null dust, the source `e^τ/8 (u k₊k₊ + v k₋k₋)` with `k± = ± e^{−τ} dτ + dθ`.

* **`gowdy_light_iff`**: the metric solves Einstein's equations with this source exactly when `P`, `Q` solve the same two field equations as in the vacuum, `λ_τ = density + e^{−τ}(u + v)/2`, `λ_θ = flux + (u − v)/2`, and each stream is carried along
  its null rays, `u_τ = e^{−τ} u_θ`, `v_τ = −e^{−τ} v_θ`. That light moves on the rays is a consequence.
* **`light_of_field`**: every periodic solution of the field equations, whatever its momentum, has a periodic `λ` with one uniform stream, `u v = 0`.
* **`light_momentum`**, **`light_least`**: the light carries minus the momentum of the metric's waves, so the metric and the light together have none; and no light does it with less than that one stream.
-/

set_option autoImplicit false

noncomputable section

namespace RH.RipplesLight

open Set RH.GravityLaw RH.GravityLaw.Calculus RH.GravityLaw.Gowdy
open RH.GravityLaw.EinsteinLimit hiding pt
open scoped Topology

variable {P Q lam u v : Coord 2 → ℝ} {V : Set (Coord 2)}

/-- The null covector `± e^{−τ} dτ + dθ`, `s = ±1`. -/
def ray (s : ℝ) (p : Coord 4) : Fin 4 → ℝ := ![s * Real.exp (-p 0), 1, 0, 0]

/-- Two streams of light round the circle. -/
def beams (u v : Coord 2 → ℝ) (p : Coord 4) : Matrix (Fin 4) (Fin 4) ℝ := fun k j =>
  Real.exp (p 0) / 8 * (u (base p) * (ray 1 p k * ray 1 p j) + v (base p) * (ray (-1) p k * ray (-1) p j))

/-- The covectors are null for every Gowdy metric. -/
theorem ray_null (P Q lam : Coord 2 → ℝ) (p : Coord 4) {s : ℝ} (hs : s ^ 2 = 1) :
    ∑ k, ∑ j, inverseMetric (gowdy P Q lam) p k j * (ray s p k * ray s p j) = 0 := by
  rw [inverseMetric_gowdy]
  have hS := jt_S_ne P Q lam p
  have e : Real.exp (-p 0) = (jt P Q lam p).S := rfl
  simp only [ray, e]
  generalize jt P Q lam p = t at *
  simp [gmInv, Fin.sum_univ_four]
  field_simp
  linear_combination (-t.W⁻¹) * hs

theorem beams_trace (P Q lam u v : Coord 2 → ℝ) (p : Coord 4) : ∑ k, ∑ j, inverseMetric (gowdy P Q lam) p k j * beams u v p k j = 0 := by
  have h1 := ray_null P Q lam p (s := 1) (by norm_num)
  have h2 := ray_null P Q lam p (s := -1) (by norm_num)
  have : ∑ k, ∑ j, inverseMetric (gowdy P Q lam) p k j * beams u v p k j =
      Real.exp (p 0) / 8 * (u (base p) * ∑ k, ∑ j, inverseMetric (gowdy P Q lam) p k j * (ray 1 p k * ray 1 p j) +
        v (base p) * ∑ k, ∑ j, inverseMetric (gowdy P Q lam) p k j * (ray (-1) p k * ray (-1) p j)) := by
    simp only [beams, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => by ring
  rw [this, h1, h2]; ring

theorem inverse_trace (P Q lam : Coord 2 → ℝ) (p : Coord 4) : ∑ k, ∑ j, inverseMetric (gowdy P Q lam) p k j * gowdy P Q lam p k j = 4 := by
  rw [inverseMetric_gowdy, gowdy_eq]
  have hE := jt_E_ne P Q lam p
  have hS := jt_S_ne P Q lam p
  have hW := jt_W_ne P Q lam p
  generalize jt P Q lam p = t at *
  simp [gmInv, gm, Fin.sum_univ_four]
  field_simp
  ring

/-- Light has no trace: Einstein's equations say that the Ricci tensor is the source. -/
theorem einstein_iff_ricci (U : Set (Coord 4)) : EinsteinEquation (gowdy P Q lam) 0 1 (beams u v) U ↔ ∀ p ∈ U, ∀ k j, ricci (gowdy P Q lam) k j p = beams u v p k j := by
  refine forall₂_congr fun p _ => ⟨fun h k j => ?_, fun h k j => ?_⟩
  · have hR : scalarCurvature (gowdy P Q lam) p = 0 := by
      have e : ∀ k j, ricci (gowdy P Q lam) k j p = beams u v p k j + 1 / 2 * scalarCurvature (gowdy P Q lam) p * gowdy P Q lam p k j := fun k j => by
        have := h k j; rw [einsteinTensor] at this; linarith
      have h1 : scalarCurvature (gowdy P Q lam) p = ∑ k, ∑ j, inverseMetric (gowdy P Q lam) p k j * beams u v p k j +
          1 / 2 * scalarCurvature (gowdy P Q lam) p * ∑ k, ∑ j, inverseMetric (gowdy P Q lam) p k j * gowdy P Q lam p k j := by
        conv_lhs => rw [scalarCurvature]
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => by rw [e]; ring
      rw [beams_trace, inverse_trace] at h1
      linarith
    have := h k j; rw [einsteinTensor, hR] at this; linarith
  · have hR : scalarCurvature (gowdy P Q lam) p = 0 := by
      rw [scalarCurvature, ← beams_trace P Q lam u v p]
      exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => by rw [h]
    rw [einsteinTensor, hR, h]; ring

/-- The equations for `λ` with the light in them. -/
def LightLambda (P Q lam u v : Coord 2 → ℝ) (V : Set (Coord 2)) : Prop := ∀ r ∈ V,
  coordPartial 0 lam r = density P Q r + Real.exp (-r 0) * ((u r + v r) / 2) ∧ coordPartial 1 lam r = flux P Q r + (u r - v r) / 2

/-- Each stream is carried along its null rays. -/
def OnRays (u v : Coord 2 → ℝ) (V : Set (Coord 2)) : Prop := ∀ r ∈ V,
  coordPartial 0 u r = Real.exp (-r 0) * coordPartial 1 u r ∧ coordPartial 0 v r = -(Real.exp (-r 0) * coordPartial 1 v r)

theorem density_wave {r : Coord 2} (hP : ContDiffAt ℝ 2 P r) (hQ : ContDiffAt ℝ 2 Q r) (hF : waveP P Q r = 0 ∧ waveQ P Q r = 0) :
    coordPartial 0 (density P Q) r - Real.exp (-2 * r 0) * coordPartial 1 (flux P Q) r =
      -2 * Real.exp (-2 * r 0) * (coordPartial 1 P r ^ 2 + Real.exp (2 * P r) * coordPartial 1 Q r ^ 2) := by
  obtain ⟨h1, h2⟩ := hF
  rw [coordPartial_density hP hQ, coordPartial_flux hP hQ, coordPartial_comm hP 1 0, coordPartial_comm hQ 1 0]
  simp only [waveP, waveQ, if_true] at h1 h2 ⊢
  linear_combination 2 * coordPartial 0 P r * h1 + 2 * Real.exp (2 * P r) * coordPartial 0 Q r * h2

/-- The derivatives of the two added terms. -/
theorem partial_add_light {D : Coord 2 → ℝ} {r : Coord 2} (hD : DifferentiableAt ℝ D r) (hu : DifferentiableAt ℝ u r) (hv : DifferentiableAt ℝ v r) (i : Fin 2) :
    coordPartial i (fun q => D q + Real.exp (-q 0) * ((u q + v q) / 2)) r = coordPartial i D r + ((if i = 0 then -Real.exp (-r 0) else 0) * ((u r + v r) / 2) + Real.exp (-r 0) * ((coordPartial i u r + coordPartial i v r) / 2)) ∧
    coordPartial i (fun q => D q + (u q - v q) / 2) r = coordPartial i D r + (coordPartial i u r - coordPartial i v r) / 2 := by
  have e0 : DifferentiableAt ℝ (fun q : Coord 2 => Real.exp (-q 0)) r := by fun_prop
  have d : coordPartial i (fun q : Coord 2 => Real.exp (-q 0)) r = if i = 0 then -Real.exp (-r 0) else 0 := by
    rw [coordPartial_coord_fun (fun t => Real.exp (-t)) i 0 r]
    have h : HasDerivAt (fun t : ℝ => Real.exp (-t)) (-Real.exp (-r 0)) (r 0) := by simpa using (hasDerivAt_neg (r 0)).exp
    rw [h.deriv]
  constructor
  · have e : (fun q => D q + Real.exp (-q 0) * ((u q + v q) / 2)) = fun q => D q + Real.exp (-q 0) * ((1 / 2 : ℝ) * (u q + v q)) := by funext q; ring
    rw [e, coordPartial_add hD (e0.fun_mul ((hu.fun_add hv).const_mul _)), coordPartial_mul e0 ((hu.fun_add hv).const_mul _), coordPartial_const_mul, coordPartial_add hu hv, d]
    ring
  · have e : (fun q => D q + (u q - v q) / 2) = fun q => D q + (1 / 2 : ℝ) * (u q - v q) := by funext q; ring
    rw [e, coordPartial_add hD ((hu.fun_sub hv).const_mul _), coordPartial_const_mul, coordPartial_sub hu hv]
    ring

/-- **Einstein's equations of the Gowdy metric with two streams of light.** -/
theorem gowdy_light_iff (hV : IsOpen V) (hP : ∀ r ∈ V, ContDiffAt ℝ 2 P r) (hQ : ∀ r ∈ V, ContDiffAt ℝ 2 Q r) (hL : ∀ r ∈ V, ContDiffAt ℝ 2 lam r)
    (hu : ∀ r ∈ V, DifferentiableAt ℝ u r) (hv : ∀ r ∈ V, DifferentiableAt ℝ v r) :
    EinsteinEquation (gowdy P Q lam) 0 1 (beams u v) (base ⁻¹' V) ↔ FieldEquations P Q V ∧ LightLambda P Q lam u v V ∧ OnRays u v V := by
  rw [einstein_iff_ricci]
  -- the second derivatives of `λ`, once its first ones are known
  have second : FieldEquations P Q V → LightLambda P Q lam u v V → ∀ r ∈ V,
      coordPartial 0 (coordPartial 0 lam) r - Real.exp (-2 * r 0) * coordPartial 1 (coordPartial 1 lam) r =
        -2 * Real.exp (-2 * r 0) * (coordPartial 1 P r ^ 2 + Real.exp (2 * P r) * coordPartial 1 Q r ^ 2) + (-Real.exp (-r 0) * ((u r + v r) / 2) +
          Real.exp (-r 0) * ((coordPartial 0 u r + coordPartial 0 v r) / 2)) - Real.exp (-2 * r 0) * ((coordPartial 1 u r - coordPartial 1 v r) / 2) ∧
      (coordPartial 0 u r - coordPartial 0 v r) / 2 = Real.exp (-r 0) * ((coordPartial 1 u r + coordPartial 1 v r) / 2) := by
    intro hF hLam r hr
    have cD := contDiffAt_density (hP r hr) (hQ r hr)
    have dD := cD.1.differentiableAt one_ne_zero
    have dF := cD.2.differentiableAt one_ne_zero
    have l0 := fun i => coordPartial_congr_of_isOpen hV (fun q hq => (hLam q hq).1) hr i
    have l1 := fun i => coordPartial_congr_of_isOpen hV (fun q hq => (hLam q hq).2) hr i
    have w := density_wave (hP r hr) (hQ r hr) (hF r hr)
    have c := flux_eq_density (hP r hr) (hQ r hr) (hF r hr)
    have s := coordPartial_comm (hL r hr) 1 0
    have p0 := partial_add_light dD (hu r hr) (hv r hr)
    have p1 := partial_add_light dF (hu r hr) (hv r hr)
    constructor
    · rw [l0, l1, (p0 0).1, (p1 1).2, if_pos rfl]
      linear_combination w
    · rw [l0, l1, (p0 1).1, (p1 0).2, if_neg (by decide : ¬(1 : Fin 2) = 0)] at s
      linarith
  have key : ∀ p : Coord 4, base p ∈ V → ∀ k j, ricci (gowdy P Q lam) k j p = ric (jt P Q lam p) k j := fun p hp => ricci_gowdy (hP _ hp) (hQ _ hp) (hL _ hp)
  have two : ∀ t : ℝ, Real.exp (-2 * t) = Real.exp (-t) ^ 2 := exp_neg_two
  constructor
  · intro h
    have h' : ∀ r ∈ V, ∃ p : Coord 4, base p = r ∧ p 0 = r 0 ∧ ∀ k j, ric (jt P Q lam p) k j = beams u v p k j := by
      intro r hr
      have e : base ![r 0, r 1, 0, 0] = r := by ext i; fin_cases i <;> rfl
      exact ⟨![r 0, r 1, 0, 0], e, rfl, fun k j => by rw [← key _ (by rw [e]; exact hr)]; exact h _ (by show base _ ∈ V; rw [e]; exact hr) k j⟩
    have hF : FieldEquations P Q V := fun r hr => by
      obtain ⟨p, rfl, -, hp⟩ := h' r hr
      have hE := jt_E_ne P Q lam p
      have hS := jt_S_ne P Q lam p
      have hW := jt_W_ne P Q lam p
      have h22 : (jt P Q lam p).E * (jt P Q lam p).S⁻¹ * (jt P Q lam p).W⁻¹ / 2 * wP (jt P Q lam p) = 0 := (hp 2 2).trans (by simp [beams, ray])
      have h23 : (jt P Q lam p).E * (jt P Q lam p).S⁻¹ * (jt P Q lam p).W⁻¹ / 2 * ((jt P Q lam p).Q * wP (jt P Q lam p) + wQ (jt P Q lam p)) = 0 := (hp 2 3).trans (by simp [beams, ray])
      have hc : (jt P Q lam p).E * (jt P Q lam p).S⁻¹ * (jt P Q lam p).W⁻¹ / 2 ≠ 0 := by positivity
      have e1 := (mul_eq_zero.1 h22).resolve_left hc
      have e2 := (mul_eq_zero.1 h23).resolve_left hc
      rw [e1, mul_zero, zero_add] at e2
      exact ⟨by rw [← wP_jt P Q lam]; exact e1, by rw [← wQ_jt P Q lam]; exact e2⟩
    -- the `00`, `01`, `11` entries
    have ent : ∀ r ∈ V, (2 * coordPartial 0 lam r + coordPartial 0 (coordPartial 0 lam) r - Real.exp (-r 0) ^ 2 * coordPartial 1 (coordPartial 1 lam) r) / 4 -
          (coordPartial 0 P r ^ 2 + Real.exp (P r) ^ 2 * coordPartial 0 Q r ^ 2) / 2 = Real.exp (-r 0) * (u r + v r) / 8 ∧
        (coordPartial 1 lam r - 2 * (coordPartial 1 P r * coordPartial 0 P r + Real.exp (P r) ^ 2 * (coordPartial 1 Q r * coordPartial 0 Q r))) / 4 = (u r - v r) / 8 ∧
        Real.exp (-r 0) ^ 2 * (coordPartial 1 (coordPartial 1 lam) r) / 4 - coordPartial 0 (coordPartial 0 lam) r / 4 -
          Real.exp (-r 0) ^ 2 * (coordPartial 1 P r ^ 2 + Real.exp (P r) ^ 2 * coordPartial 1 Q r ^ 2) / 2 = Real.exp (-r 0) * (u r + v r) / 8 := by
      intro r hr
      obtain ⟨p, rfl, h0, hp⟩ := h' r hr
      have hx : Real.exp (p 0) * Real.exp (-p 0) = 1 := by rw [← Real.exp_add]; simp
      have hS : Real.exp (-p 0) ≠ 0 := Real.exp_ne_zero _
      have a : (2 * (jt P Q lam p).L0 + (jt P Q lam p).L00 - (jt P Q lam p).S ^ 2 * (jt P Q lam p).L11) / 4 - ((jt P Q lam p).P0 ^ 2 + (jt P Q lam p).E ^ 2 * (jt P Q lam p).Q0 ^ 2) / 2 = _ := hp 0 0
      have b : ((jt P Q lam p).L1 - 2 * ((jt P Q lam p).P1 * (jt P Q lam p).P0 + (jt P Q lam p).E ^ 2 * ((jt P Q lam p).Q1 * (jt P Q lam p).Q0))) / 4 = _ := hp 0 1
      have c : ((jt P Q lam p).L11 - (jt P Q lam p).S⁻¹ ^ 2 * (jt P Q lam p).L00) / 4 - ((jt P Q lam p).P1 ^ 2 + (jt P Q lam p).E ^ 2 * (jt P Q lam p).Q1 ^ 2) / 2 = _ := hp 1 1
      simp only [jt, beams, ray, Matrix.cons_val_zero, Matrix.cons_val_one] at a b c
      rw [← h0]
      generalize Real.exp (-p 0) = S at *
      have hi : S ^ 2 * S⁻¹ ^ 2 = 1 := by field_simp
      refine ⟨?_, ?_, ?_⟩
      · linear_combination a + S * (u (base p) + v (base p)) / 8 * hx
      · linear_combination b + (u (base p) - v (base p)) / 8 * hx
      · linear_combination S ^ 2 * c + S * (u (base p) + v (base p)) / 8 * hx + coordPartial 0 (coordPartial 0 lam) (base p) / 4 * hi
    have hLam : LightLambda P Q lam u v V := fun r hr => by
      obtain ⟨a, b, c⟩ := ent r hr
      simp only [density, flux, two, exp_two]
      exact ⟨by linear_combination 2 * a + 2 * c, by linear_combination 4 * b⟩
    refine ⟨hF, hLam, fun r hr => ?_⟩
    obtain ⟨a, -, c⟩ := ent r hr
    obtain ⟨s1, s2⟩ := second hF hLam r hr
    have hS : Real.exp (-r 0) ≠ 0 := Real.exp_ne_zero _
    simp only [two, exp_two] at s1
    have s3 : coordPartial 0 u r + coordPartial 0 v r = Real.exp (-r 0) * (coordPartial 1 u r - coordPartial 1 v r) := by
      refine mul_left_cancel₀ hS ?_
      linear_combination -2 * s1 - 8 * c
    exact ⟨by linear_combination s3 / 2 + s2, by linear_combination s3 / 2 - s2⟩
  · rintro ⟨hF, hLam, hR⟩ p hp k j
    have hp' : base p ∈ V := hp
    rw [key p hp']
    have hS := jt_S_ne P Q lam p
    have e1 : wP (jt P Q lam p) = 0 := by rw [wP_jt]; exact (hF _ hp').1
    have e2 : wQ (jt P Q lam p) = 0 := by rw [wQ_jt]; exact (hF _ hp').2
    have h0 : base p 0 = p 0 := rfl
    obtain ⟨l0, l1⟩ := hLam _ hp'
    obtain ⟨r0, r1⟩ := hR _ hp'
    obtain ⟨s1, -⟩ := second hF hLam _ hp'
    have hx : Real.exp (p 0) * Real.exp (-p 0) = 1 := by rw [← Real.exp_add]; simp
    have e3 : (jt P Q lam p).L0 = (jt P Q lam p).P0 ^ 2 + (jt P Q lam p).S ^ 2 * (jt P Q lam p).P1 ^ 2 + (jt P Q lam p).E ^ 2 * ((jt P Q lam p).Q0 ^ 2 + (jt P Q lam p).S ^ 2 * (jt P Q lam p).Q1 ^ 2) +
        (jt P Q lam p).S * ((u (base p) + v (base p)) / 2) := by simpa only [density, jt, exp_two, two, h0] using l0
    have e4 : (jt P Q lam p).L1 = 2 * ((jt P Q lam p).P1 * (jt P Q lam p).P0 + (jt P Q lam p).E ^ 2 * ((jt P Q lam p).Q1 * (jt P Q lam p).Q0)) + (u (base p) - v (base p)) / 2 := by
      simpa only [flux, jt, exp_two] using l1
    have e5 : (jt P Q lam p).L00 - (jt P Q lam p).S ^ 2 * (jt P Q lam p).L11 = -2 * (jt P Q lam p).S ^ 2 * ((jt P Q lam p).P1 ^ 2 + (jt P Q lam p).E ^ 2 * (jt P Q lam p).Q1 ^ 2) -
        (jt P Q lam p).S * ((u (base p) + v (base p)) / 2) := by
      rw [r0, r1] at s1
      simp only [exp_two, two, h0] at s1
      simp only [jt]
      linear_combination s1
    have hS' : Real.exp (-p 0) = (jt P Q lam p).S := rfl
    have hs : (jt P Q lam p).S ^ 2 * (jt P Q lam p).S⁻¹ ^ 2 = 1 := by field_simp
    have hxi : Real.exp (p 0) = (jt P Q lam p).S⁻¹ := by rw [← hS', ← Real.exp_neg, neg_neg]
    have hs1 : (jt P Q lam p).S * (jt P Q lam p).S⁻¹ = 1 := by field_simp
    simp only [beams, ray, hS', hxi]
    clear hx hxi hS' key second s1
    generalize jt P Q lam p = t at *
    generalize u (base p) = a at *
    generalize v (base p) = b at *
    fin_cases k <;> fin_cases j <;> simp [ric, e1, e2]
    · linear_combination e3 / 2 + e5 / 4 - t.S * (a + b) / 8 * hs1
    · linear_combination e4 / 4 - (a - b) / 8 * hs1
    · linear_combination e4 / 4 - (a - b) / 8 * hs1
    · linear_combination (-(t.S⁻¹ ^ 2) / 4) * e5 + (-(t.L11) / 4 + (t.P1 ^ 2 + t.E ^ 2 * t.Q1 ^ 2) / 2) * hs + t.S⁻¹ * (a + b) / 8 * hs1

/-! ## The light that a metric needs -/

/-- A closed periodic form on a slab whose integral round the circle is zero at one time has a periodic primitive. -/
theorem exists_periodic_primitive {L a b : ℝ} {d₀ d₁ : Coord 2 → ℝ} (h₀ : ∀ r : Coord 2, r 0 ∈ Ioo a b → ContDiffAt ℝ 1 d₀ r) (h₁ : ∀ r : Coord 2, r 0 ∈ Ioo a b → ContDiffAt ℝ 1 d₁ r)
    (h : ∀ r : Coord 2, r 0 ∈ Ioo a b → coordPartial 0 d₁ r = coordPartial 1 d₀ r) (per : ∀ r, d₀ (r + pt 0 L) = d₀ r ∧ d₁ (r + pt 0 L) = d₁ r)
    {t₁ : ℝ} (ht₁ : t₁ ∈ Ioo a b) (h0 : ∫ θ in (0 : ℝ)..L, d₁ (pt t₁ θ) = 0) :
    ∃ f : Coord 2 → ℝ, (∀ r : Coord 2, r 0 ∈ Ioo a b → ContDiffAt ℝ 2 f r ∧ coordPartial 0 f r = d₀ r ∧ coordPartial 1 f r = d₁ r) ∧ ∀ t x, t ∈ Ioo a b → f (pt t (x + L)) = f (pt t x) := by
  obtain ⟨f, hf, hs⟩ := exists_primitive (isOpen_slab a b) (convex_slab a b) h₀ h₁ h
  have hE : ∀ r : Coord 2, r 0 ∈ Ioo a b → coordPartial 0 f r = d₀ r ∧ coordPartial 1 f r = d₁ r := fun r hr => by
    constructor <;> rw [coordPartial, (hf r hr).fderiv, form2_apply] <;> simp
  refine ⟨f, fun r hr => ⟨hs r hr, hE r hr⟩, fun t x ht => ?_⟩
  have hv0 : ∀ r : Coord 2, (r + pt 0 L) 0 = r 0 := fun r => by simp
  have hg : ∀ r ∈ {r : Coord 2 | r 0 ∈ Ioo a b}, HasFDerivAt (fun r => f (r + pt 0 L) - f r) (0 : Coord 2 →L[ℝ] ℝ) r := fun r hr => by
    have hr' : r + pt 0 L ∈ {r : Coord 2 | r 0 ∈ Ioo a b} := by show (r + pt 0 L) 0 ∈ Ioo a b; rw [hv0]; exact hr
    refine (((hasFDerivAt_comp_add_right (pt 0 L)).2 (hf _ hr')).fun_sub (hf r hr)).congr_fderiv ?_
    ext x
    show form2 _ _ (r + pt 0 L) x - form2 _ _ r x = 0
    rw [form2_apply, form2_apply, (per r).1, (per r).2, sub_self]
  have hc := (isOpen_slab a b).is_const_of_fderiv_eq_zero (convex_slab a b).isPreconnected (fun r hr => (hg r hr).differentiableAt.differentiableWithinAt) (fun r hr => (hg r hr).fderiv) (show pt t x ∈ {r : Coord 2 | r 0 ∈ Ioo a b} from ht)
    (show pt t₁ 0 ∈ {r : Coord 2 | r 0 ∈ Ioo a b} from ht₁)
  have h1 : ∫ θ in (0 : ℝ)..L, d₁ (pt t₁ θ) = f (pt t₁ L) - f (pt t₁ 0) := by
    have hm : ∀ θ, (pt t₁ θ : Coord 2) 0 ∈ Ioo a b := fun _ => ht₁
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun θ => f (pt t₁ θ)) (fun θ _ => ?_) ((continuous_theta fun θ => (h₁ _ (hm θ)).continuousAt).intervalIntegrable _ _)
    exact (hasDerivAt_theta (hf _ (hm θ)).differentiableAt).congr_deriv (hE _ (hm θ)).2
  rw [h0] at h1
  simp only [pt_add, pt_zero, pt_one, zero_add] at hc
  rw [← h1] at hc
  exact sub_eq_zero.1 hc

/-- **The metric solves Einstein's equations with streams of light round the circle**: some periodic `λ` and some periodic densities `u, v ≥ 0` of the two streams do it, on `S`. -/
def SolvesWithLight (L : ℝ) (P P' : Coord 2 → ℝ) (S : Set (Coord 2)) : Prop := ∃ lam u v : Coord 2 → ℝ,
  (∀ r ∈ S, ContDiffAt ℝ 2 lam r ∧ ContDiffAt ℝ 1 u r ∧ ContDiffAt ℝ 1 v r ∧ 0 ≤ u r ∧ 0 ≤ v r) ∧
  (∀ t x, pt t x ∈ S → lam (pt t (x + L)) = lam (pt t x) ∧ u (pt t (x + L)) = u (pt t x) ∧ v (pt t (x + L)) = v (pt t x)) ∧
  EinsteinEquation (gowdy P P' lam) 0 1 (beams u v) (base ⁻¹' S)

theorem SolvesWithLight.field {L : ℝ} {P P' : Coord 2 → ℝ} {S : Set (Coord 2)} (hS : IsOpen S) (hP : ∀ r ∈ S, ContDiffAt ℝ 2 P r) (hP' : ∀ r ∈ S, ContDiffAt ℝ 2 P' r) (h : SolvesWithLight L P P' S) : FieldEquations P P' S := by
  obtain ⟨lam, u, v, h1, -, h3⟩ := h
  exact ((gowdy_light_iff hS hP hP' (fun r hr => (h1 r hr).1) (fun r hr => (h1 r hr).2.1.differentiableAt one_ne_zero) fun r hr => (h1 r hr).2.2.1.differentiableAt one_ne_zero).1 h3).1

/-- **Every periodic solution of the field equations solves Einstein's equations with one uniform stream of light**, which has the momentum that the metric lacks. -/
theorem light_of_field {P P' : Coord 2 → ℝ} {L a b : ℝ} (hL : 0 < L) (hP : ∀ r : Coord 2, r 0 ∈ Ioo a b → ContDiffAt ℝ 2 P r) (hP' : ∀ r : Coord 2, r 0 ∈ Ioo a b → ContDiffAt ℝ 2 P' r)
    (pP : ∀ t x, P (pt t (x + L)) = P (pt t x)) (pP' : ∀ t x, P' (pt t (x + L)) = P' (pt t x)) (hF : FieldEquations P P' {r | r 0 ∈ Ioo a b}) {t₁ : ℝ} (ht₁ : t₁ ∈ Ioo a b) :
    ∃ (lam : Coord 2 → ℝ) (c d : ℝ), 0 ≤ c ∧ 0 ≤ d ∧ c * d = 0 ∧ L * ((c - d) / 2) = -∫ θ in (0 : ℝ)..L, flux P P' (pt t₁ θ) ∧ (∀ r : Coord 2, r 0 ∈ Ioo a b → ContDiffAt ℝ 2 lam r) ∧
      (∀ t x, t ∈ Ioo a b → lam (pt t (x + L)) = lam (pt t x)) ∧ EinsteinEquation (gowdy P P' lam) 0 1 (beams (fun _ => c) fun _ => d) (base ⁻¹' {r | r 0 ∈ Ioo a b}) := by
  set M := ∫ θ in (0 : ℝ)..L, flux P P' (pt t₁ θ) with hM
  obtain ⟨c, d, hc, hd, hcd, hm⟩ : ∃ c d : ℝ, 0 ≤ c ∧ 0 ≤ d ∧ c * d = 0 ∧ L * ((c - d) / 2) = -M := by
    rcases le_total M 0 with h | h
    · exact ⟨-(2 * M / L), 0, neg_nonneg.2 (div_nonpos_of_nonpos_of_nonneg (by linarith) hL.le), le_rfl, mul_zero _, by field_simp; ring⟩
    · exact ⟨0, 2 * M / L, le_rfl, by positivity, zero_mul _, by field_simp; ring⟩
  have cD := fun r hr => contDiffAt_density (hP r hr) (hP' r hr)
  have hper : ∀ r : Coord 2, density P P' (r + pt 0 L) = density P P' r ∧ flux P P' (r + pt 0 L) = flux P P' r := fun r => by
    have e : P (r + pt 0 L) = P r := by rw [pt_add, pP, pt_eta]
    have hv0 : (r + pt 0 L) 0 = r 0 := by simp
    constructor <;> simp only [density, flux, coordPartial_add_period pP, coordPartial_add_period pP', e, hv0]
  have hmem : ∀ θ, (pt t₁ θ : Coord 2) 0 ∈ Ioo a b := fun _ => ht₁
  have cF := continuous_theta fun θ => (cD _ (hmem θ)).2.continuousAt
  have zero : ∀ (k : ℝ) (i : Fin 2) (r : Coord 2), coordPartial i (fun _ : Coord 2 => k) r = 0 := fun k i r => by simp [coordPartial]
  have rays : OnRays (fun _ => c) (fun _ => d) {r | r 0 ∈ Ioo a b} := fun r _ => by simp [zero]
  obtain ⟨lam, h1, h2⟩ := exists_periodic_primitive (L := L) (a := a) (b := b) (d₀ := fun r => density P P' r + Real.exp (-r 0) * ((c + d) / 2)) (d₁ := fun r => flux P P' r + (c - d) / 2)
    (fun r hr => (cD r hr).1.add ((by fun_prop : ContDiffAt ℝ 1 (fun r : Coord 2 => Real.exp (-r 0)) r).mul contDiffAt_const)) (fun r hr => (cD r hr).2.add contDiffAt_const)
    (fun r hr => by
      have k0 := (partial_add_light (u := fun _ => c) (v := fun _ => d) ((cD r hr).1.differentiableAt one_ne_zero) (differentiableAt_const _) (differentiableAt_const _) 1).1
      have k1 := (partial_add_light (u := fun _ => c) (v := fun _ => d) ((cD r hr).2.differentiableAt one_ne_zero) (differentiableAt_const _) (differentiableAt_const _) 0).2
      rw [k0, k1, flux_eq_density (hP r hr) (hP' r hr) (hF r hr)]; simp [zero])
    (fun r => by
      have hv0 : (r + pt 0 L) 0 = r 0 := by simp
      simp only [(hper r).1, (hper r).2, hv0, and_self]) ht₁
    (by rw [intervalIntegral.integral_add (cF.intervalIntegrable _ _) intervalIntegrable_const, intervalIntegral.integral_const, ← hM, smul_eq_mul, sub_zero, hm]; ring)
  refine ⟨lam, c, d, hc, hd, hcd, hm, fun r hr => (h1 r hr).1, h2, ?_⟩
  exact (gowdy_light_iff (isOpen_slab a b) hP hP' (fun r hr => (h1 r hr).1) (fun _ _ => differentiableAt_const _) fun _ _ => differentiableAt_const _).2 ⟨hF, fun r hr => (h1 r hr).2, rays⟩

/-- **The light carries minus the momentum of the metric's waves**, at every time. -/
theorem light_momentum {P P' lam u v : Coord 2 → ℝ} {L t : ℝ} {S : Set (Coord 2)} (ht : ∀ θ, pt t θ ∈ S) (hP : ∀ r ∈ S, ContDiffAt ℝ 2 P r) (hP' : ∀ r ∈ S, ContDiffAt ℝ 2 P' r) (hl : ∀ r ∈ S, ContDiffAt ℝ 2 lam r)
    (hu : ∀ r ∈ S, ContinuousAt u r) (hv : ∀ r ∈ S, ContinuousAt v r) (per : lam (pt t (0 + L)) = lam (pt t 0)) (h : LightLambda P P' lam u v S) :
    ∫ θ in (0 : ℝ)..L, (u (pt t θ) - v (pt t θ)) / 2 = -∫ θ in (0 : ℝ)..L, flux P P' (pt t θ) := by
  have cF := continuous_theta fun θ => (contDiffAt_density (hP _ (ht θ)) (hP' _ (ht θ))).2.continuousAt
  have cu := continuous_theta fun θ => hu _ (ht θ)
  have cv := continuous_theta fun θ => hv _ (ht θ)
  have c2 : Continuous fun θ => (u (pt t θ) - v (pt t θ)) / 2 := (cu.sub cv).div_const 2
  have k : ∫ θ in (0 : ℝ)..L, (flux P P' (pt t θ) + (u (pt t θ) - v (pt t θ)) / 2) = lam (pt t L) - lam (pt t 0) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun θ => lam (pt t θ)) (fun θ _ => (hasDerivAt_theta ((hl _ (ht θ)).differentiableAt two_ne_zero)).congr_deriv (h _ (ht θ)).2) ((cF.add c2).intervalIntegrable _ _)
  rw [zero_add] at per
  rw [intervalIntegral.integral_add (cF.intervalIntegrable _ _) (c2.intervalIntegrable _ _), per, sub_self] at k
  linarith

/-- **No light does it with less**: the energy of the two streams is at least the size of the momentum that the metric lacks. The one stream of `light_of_field` has exactly that. -/
theorem light_least {u v : Coord 2 → ℝ} {L t M : ℝ} (hL : 0 < L) (cu : Continuous fun θ => u (pt t θ)) (cv : Continuous fun θ => v (pt t θ)) (hu : ∀ θ, 0 ≤ u (pt t θ)) (hv : ∀ θ, 0 ≤ v (pt t θ))
    (h : ∫ θ in (0 : ℝ)..L, (u (pt t θ) - v (pt t θ)) / 2 = -M) : |M| ≤ ∫ θ in (0 : ℝ)..L, (u (pt t θ) + v (pt t θ)) / 2 := by
  rw [← abs_neg, ← h]
  refine (intervalIntegral.abs_integral_le_integral_abs hL.le).trans ?_
  refine intervalIntegral.integral_mono_on hL.le (((cu.sub cv).div_const 2).abs.intervalIntegrable _ _) (((cu.add cv).div_const 2).intervalIntegrable _ _) fun θ _ => ?_
  rw [abs_le]
  constructor <;> linarith [hu θ, hv θ]

end RH.RipplesLight

#print axioms RH.RipplesLight.gowdy_light_iff
#print axioms RH.RipplesLight.light_of_field
#print axioms RH.RipplesLight.light_momentum
#print axioms RH.RipplesLight.light_least
