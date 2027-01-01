import Vendor.Whole.Dec29.TorsionBounce.TorsionBounce
import Vendor.Whole.Dec24.GravityLaw.Friedmann.Equation

/-!
# The torsion bounce is a solution of Einstein's equations, with shear or without

`TorsionBounce.lean` has the volume of the bounce, its rate and a curvature written as a formula in the rate. Here they are read off one metric,
`sheared G M S β = diag(−1, V^{2/3} e^{2βᵢ})`, with the tree's Ricci tensor (`RH.GravityLaw.ricci`) and its perfect fluid (`Friedmann.perfectFluid`).

* `rate_scale`: `a'/a = rate` for the scale factor `a = V^{1/3}`. `deriv_rate`: `H' = 4πG M/V − 3H²`.
* `ricci_time`: the Ricci tensor of a diagonal metric that depends on the time only.
* **`sheared_einstein`**: for shear rates `sᵢ/V` with `∑ βᵢ = 0`, the metric solves `G_{μν} = 8πG T_{μν}` at every point, `T` the perfect fluid at rest with
  density `M/V − S₀/V²` and pressure `−S₀/V²`: dust and a stiff fluid of negative density. **`shear_takes`**: `S₀ = S + ∑ sᵢ²/(16πG)`, so the shear is paid
  out of the torsion term, and what is left, `S`, turns the volume (`claims_3.md`, 3.41, a claim conditional there). `friedmann_shear` is the first of these
  equations, at `s2 = ½ ∑ sᵢ²`.
* **`metric_scalar`**: without shear the scalar curvature of the metric is `scalar`; `scalarCurvature_sheared`: with shear `∑ sᵢ²/V²` is added.
  `abs_scalar_le`: so it is at most `9/Δ` in absolute value.
* `exists_shear`: every traceless `s` has such `βᵢ`. `static_solves`: the constant volume `S/M` solves the first-order equation too, so `vol` is a solution of
  it, the one that turns, and not the only one.

**Not here.** That the fluid of negative density is the spin of the dust: here it is put in, and in `Jan01/TorsionForms` it is proved (`RH.TorsionForms.torsion_is_fluid`, `spin_bounce`). With Popławski's coefficient the number density at the turn is
`4m/(πG)`, and there the Fermi momentum of spin-½ particles is `(12π)^{1/3} (m_P/m)^{2/3}` times `m` (a hand estimate), about `7` at `0.31` Planck masses and
more below: cold dust is not a good description of the turn unless `m` is well above Planck's mass.
-/

set_option autoImplicit false

noncomputable section

namespace RH.TorsionBounce

open Real Filter Topology RH.GravityLaw RH.GravityLaw.Calculus RH.FreeBoundary

variable {G M S : ℝ}

/-! ## 1. The scale factor -/

/-- The scale factor `a = V^{1/3}`. -/
def scale (G M S t : ℝ) : ℝ := exp (log (vol G M S t) / 3)

theorem scale_cube (hG : 0 < G) (hM : 0 < M) (hS : 0 < S) (t : ℝ) : scale G M S t ^ 3 = vol G M S t := by
  rw [scale, ← exp_nat_mul]
  push_cast
  rw [mul_div_cancel₀ _ (by norm_num : (3 : ℝ) ≠ 0), exp_log (vol_pos hG hM hS t)]

theorem hasDerivAt_logScale (hG : 0 < G) (hM : 0 < M) (hS : 0 < S) (t : ℝ) :
    HasDerivAt (fun t => log (vol G M S t) / 3) (rate G M S t) t := by
  refine (((hasDerivAt_vol G M S t).log (vol_pos hG hM hS t).ne').div_const 3).congr_deriv ?_
  rw [rate, (hasDerivAt_vol G M S t).deriv, div_div, mul_comm (vol G M S t)]

/-- **`rate` is the Hubble rate `a'/a`** of the scale factor `V^{1/3}`. -/
theorem rate_scale (hG : 0 < G) (hM : 0 < M) (hS : 0 < S) (t : ℝ) : deriv (scale G M S) t / scale G M S t = rate G M S t := by
  have h : HasDerivAt (scale G M S) (exp (log (vol G M S t) / 3) * rate G M S t) t := (hasDerivAt_logScale hG hM hS t).exp
  rw [h.deriv, scale, mul_div_cancel_left₀ _ (exp_pos _).ne']

/-- The rate of the rate: `H' = 4πG M/V − 3H²`. -/
theorem hasDerivAt_rate (hG : 0 < G) (hM : 0 < M) (hS : 0 < S) (t : ℝ) :
    HasDerivAt (rate G M S) (4 * π * G * M / vol G M S t - 3 * rate G M S t ^ 2) t := by
  have hV := vol_pos hG hM hS t
  have e : rate G M S = fun t => 12 * π * G * M * t / (3 * vol G M S t) := funext fun t => by rw [rate, (hasDerivAt_vol G M S t).deriv]
  have h1 : HasDerivAt (fun t => 12 * π * G * M * t / (3 * vol G M S t)) _ t :=
    ((hasDerivAt_id t).const_mul (12 * π * G * M)).div ((hasDerivAt_vol G M S t).const_mul 3) (by positivity)
  rw [e]
  refine h1.congr_deriv ?_
  simp only [id, mul_one]
  field_simp; ring

/-! ## 2. The Ricci tensor of a metric that depends on the time only -/

/-- A function of the time as a function of the point. -/
theorem coordPartial_time {g g' : ℝ → ℝ} (h : ∀ t, HasDerivAt g (g' t) t) (j : Fin 4) (p : Coord 4) :
    coordPartial j (fun q : Coord 4 => g (q 0)) p = if j = 0 then g' (p 0) else 0 := by
  have h1 : HasFDerivAt (fun q : Coord 4 => q 0) (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 0) p :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 0).hasFDerivAt
  have h2 := (h (p 0)).comp_hasFDerivAt p h1
  rw [coordPartial, show (fun q : Coord 4 => g (q 0)) = g ∘ fun q : Coord 4 => q 0 from rfl, h2.fderiv]
  fin_cases j <;> simp

theorem contDiff_two {g g' g'' : ℝ → ℝ} (h : ∀ t, HasDerivAt g (g' t) t) (h' : ∀ t, HasDerivAt g' (g'' t) t) (hc : Continuous g'') :
    ContDiff ℝ 2 g := by
  have e1 : deriv g = g' := funext fun t => (h t).deriv
  have e2 : deriv g' = g'' := funext fun t => (h' t).deriv
  rw [show (2 : WithTop ℕ∞) = 1 + 1 by norm_num, contDiff_succ_iff_deriv]
  refine ⟨fun t => (h t).differentiableAt, by simp, ?_⟩
  rw [e1, contDiff_one_iff_deriv, e2]
  exact ⟨fun t => (h' t).differentiableAt, hc⟩

/-- **The Ricci tensor of `diag(−1, e^{2e₁}, e^{2e₂}, e^{2e₃})`**, `eᵢ` functions of the time with rates `hᵢ`: `R₀₀ = −∑ (h' + h²)`,
`Rᵢᵢ = gᵢᵢ (hᵢ' + hᵢ ∑ h)`, and nothing off the diagonal. -/
theorem ricci_time {e h h' : Fin 4 → ℝ → ℝ} (h0 : h 0 = 0) (h0' : h' 0 = 0) (d1 : ∀ i t, HasDerivAt (e i) (h i t) t)
    (d2 : ∀ i t, HasDerivAt (h i) (h' i t) t) (hc : ∀ i, Continuous (h' i)) (k j : Fin 4) (p : Coord 4) :
    ricci (diagExp Friedmann.sgn fun i q => e i (q 0)) k j p = if k = j then
      (if k = 0 then -∑ l, (h' l (p 0) + h l (p 0) ^ 2)
        else exp (2 * e k (p 0) - 2 * e 0 (p 0)) * (h' k (p 0) + h k (p 0) * ∑ l, h l (p 0))) else 0 := by
  have c1 : ∀ i l : Fin 4, coordPartial l (fun q : Coord 4 => e i (q 0)) = fun q => if l = 0 then h i (q 0) else 0 := fun i l =>
    funext fun q => coordPartial_time (d1 i) l q
  have c2 : ∀ i m : Fin 4, coordPartial m (fun q : Coord 4 => h i (q 0)) p = if m = 0 then h' i (p 0) else 0 := fun i m => coordPartial_time (d2 i) m p
  have hf : ∀ i, ContDiffAt ℝ 2 (fun q : Coord 4 => e i (q 0)) p := fun i =>
    ((contDiff_two (d1 i) (d2 i) (hc i)).comp (contDiff_apply ℝ ℝ (0 : Fin 4))).contDiffAt
  have z : h 0 (p 0) = 0 := by rw [h0]; rfl
  have z' : h' 0 (p 0) = 0 := by rw [h0']; rfl
  rw [ricci_diagExp Friedmann.sgn_or hf]
  simp only [c1, Fin.sum_univ_four, ratio, z, z']
  fin_cases k <;> fin_cases j <;> simp [Friedmann.sgn, c2, z, z']
  all_goals try ring

/-! ## 3. Einstein's equations -/

/-- The torsion term with the shear put back: `S₀ = S + ∑ sᵢ²/(16πG)`. -/
def full (G S : ℝ) (s : Fin 3 → ℝ) : ℝ := S + (∑ i, s i ^ 2) / (16 * π * G)

/-- **The shear is paid out of the torsion term**: `S = S₀ − σ²/(8πG)` with `σ² = ½ ∑ sᵢ²`, the hypothesis of `friedmann_shear`. -/
theorem shear_takes (hG : 0 < G) (s : Fin 3 → ℝ) : S = full G S s - (∑ i, s i ^ 2) / 2 / (8 * π * G) := by
  have := pi_pos
  unfold full; field_simp; ring

/-- The covector `−dt` of matter at rest. -/
def rest (_ : Coord 4) : Coord 4 := fun i => if i = 0 then -1 else 0

section sheared

variable {β : Fin 3 → ℝ → ℝ} {s : Fin 3 → ℝ}

theorem sheared_eq (β : Fin 3 → ℝ → ℝ) : sheared G M S β = diagExp Friedmann.sgn fun i q =>
    (Fin.cons (fun _ => 0) (fun i t => log (vol G M S t) / 3 + β i t) : Fin 4 → ℝ → ℝ) i (q 0) := by
  funext p
  unfold sheared diagExp
  congr 1
  funext i
  refine Fin.cases ?_ (fun i => ?_) i <;> simp [Friedmann.sgn]

/-- The Ricci tensor of the sheared bounce: `Rᵢᵢ = gᵢᵢ 4πG M/V`, and `R₀₀ = 4πG (ρ + 3P)`. -/
theorem ricci_sheared (hG : 0 < G) (hM : 0 < M) (hS : 0 < S) (h0 : ∀ t, ∑ i, β i t = 0)
    (hβ : ∀ i t, HasDerivAt (β i) (s i / vol G M S t) t) (k j : Fin 4) (p : Coord 4) :
    ricci (sheared G M S β) k j p = if k = j then
      (if k = 0 then 4 * π * G * (M / vol G M S (p 0) - 4 * full G S s / vol G M S (p 0) ^ 2)
        else sheared G M S β p k k * (4 * π * G * M / vol G M S (p 0))) else 0 := by
  have hπ := pi_pos
  have hs : s 0 + s 1 + s 2 = 0 := by
    have h1 : HasDerivAt (fun t => ∑ i, β i t) (∑ i, s i / vol G M S 0) 0 := HasDerivAt.fun_sum fun i _ => hβ i 0
    have h2 : HasDerivAt (fun t => ∑ i, β i t) 0 0 := by simp only [h0]; exact hasDerivAt_const _ _
    have h3 := h1.unique h2
    rw [← Finset.sum_div, div_eq_zero_iff, Fin.sum_univ_three] at h3
    exact h3.resolve_right (vol_pos hG hM hS 0).ne'
  have hV := fun t => vol_pos hG hM hS t
  have cV : Continuous (vol G M S) := by unfold vol; fun_prop
  have cR : Continuous (rate G M S) := continuous_iff_continuousAt.2 fun t => (hasDerivAt_rate hG hM hS t).continuousAt
  have dq : ∀ i t, HasDerivAt (fun t => s i / vol G M S t) (-(3 * rate G M S t * (s i / vol G M S t))) t := fun i t => by
    refine ((hasDerivAt_const t (s i)).div (hasDerivAt_vol G M S t) (hV t).ne').congr_deriv ?_
    rw [rate, (hasDerivAt_vol G M S t).deriv]
    have := (hV t).ne'
    field_simp; ring
  have key := ricci_time (e := Fin.cons (fun _ => 0) fun i t => log (vol G M S t) / 3 + β i t)
    (h := Fin.cons 0 fun i t => rate G M S t + s i / vol G M S t)
    (h' := Fin.cons 0 fun i t => 4 * π * G * M / vol G M S t - 3 * rate G M S t ^ 2 + -(3 * rate G M S t * (s i / vol G M S t))) rfl rfl
    (fun i => Fin.cases (fun t => hasDerivAt_const t (0 : ℝ)) (fun i t => (hasDerivAt_logScale hG hM hS t).add (hβ i t)) i)
    (fun i => Fin.cases (fun t => hasDerivAt_const t (0 : ℝ)) (fun i t => (hasDerivAt_rate hG hM hS t).add (dq i t)) i)
    (fun i => Fin.cases continuous_const (fun i => ((continuous_const.div cV fun t => (hV t).ne').sub (continuous_const.mul (cR.pow 2))).add
      ((continuous_const.mul cR).mul (continuous_const.div cV fun t => (hV t).ne')).neg) i) k j p
  rw [← sheared_eq] at key
  rw [key]
  have hF := friedmann_torsion hG hM hS (p 0)
  have hv := (hV (p 0)).ne'
  by_cases hkj : k = j
  · rw [if_pos hkj, if_pos hkj]
    refine Fin.cases ?_ (fun i => ?_) k
    · rw [if_pos rfl, if_pos rfl]
      simp only [Fin.sum_univ_four, Fin.cons_zero, show (1 : Fin 4) = Fin.succ 0 from rfl, show (2 : Fin 4) = Fin.succ 1 from rfl,
        show (3 : Fin 4) = Fin.succ 2 from rfl, Fin.cons_succ, Pi.zero_apply]
      have e2 : s 2 = -(s 0 + s 1) := by linarith
      rw [full, Fin.sum_univ_three, e2]
      generalize rate G M S (p 0) = H at hF ⊢
      generalize vol G M S (p 0) = V at hF hv ⊢
      field_simp at hF ⊢
      linear_combination 32 * hF
    · rw [if_neg (Fin.succ_ne_zero i), if_neg (Fin.succ_ne_zero i)]
      simp only [Fin.sum_univ_four, Fin.cons_zero, show (1 : Fin 4) = Fin.succ 0 from rfl, show (2 : Fin 4) = Fin.succ 1 from rfl,
        show (3 : Fin 4) = Fin.succ 2 from rfl, Fin.cons_succ, Pi.zero_apply]
      have e3 : sheared G M S β p i.succ i.succ = exp (2 * (log (vol G M S (p 0)) / 3 + β i (p 0)) - 2 * 0) := by simp [sheared]
      rw [e3]
      congr 1
      have e2 : s 2 = -(s 0 + s 1) := by linarith
      rw [e2]
      ring
  · rw [if_neg hkj, if_neg hkj]

theorem sheared_diag (p : Coord 4) (k j : Fin 4) : sheared G M S β p k j = if k = j then sheared G M S β p k k else 0 := by
  by_cases h : k = j
  · rw [if_pos h, h]
  · rw [if_neg h]; exact Matrix.diagonal_apply_ne _ h

theorem inverse_sheared (p : Coord 4) (k j : Fin 4) : inverseMetric (sheared G M S β) p k j = if k = j then (sheared G M S β p k k)⁻¹ else 0 := by
  rw [sheared_eq]
  have h := inverseMetric_diagonal_apply (p := p)
    (d := fun (q : Coord 4) i => Friedmann.sgn i * exp (2 * (Fin.cons (fun _ => 0) (fun i t => log (vol G M S t) / 3 + β i t) : Fin 4 → ℝ → ℝ) i (q 0)))
    (fun i => mul_ne_zero (by by_cases h : i = 0 <;> simp [Friedmann.sgn, h]) (exp_pos _).ne') k j
  refine h.trans ?_
  simp [diagExp]

theorem sheared_ne (p : Coord 4) (k : Fin 4) : sheared G M S β p k k ≠ 0 := by
  refine Fin.cases ?_ (fun i => ?_) k
  · simp [sheared]
  · simp [sheared, (exp_pos _).ne']

theorem sheared_zero_zero (p : Coord 4) : sheared G M S β p 0 0 = -1 := by simp [sheared]

/-- **The scalar curvature of the sheared bounce**: `8πG M/V + 16πG S₀/V²`, that is `8πG (ρ − 3P)`. -/
theorem scalarCurvature_eq (hG : 0 < G) (hM : 0 < M) (hS : 0 < S) (h0 : ∀ t, ∑ i, β i t = 0)
    (hβ : ∀ i t, HasDerivAt (β i) (s i / vol G M S t) t) (p : Coord 4) :
    scalarCurvature (sheared G M S β) p = 8 * π * G * (M / vol G M S (p 0) + 2 * full G S s / vol G M S (p 0) ^ 2) := by
  have hn := fun k => sheared_ne (G := G) (M := M) (S := S) (β := β) p k
  rw [scalarCurvature]
  simp only [inverse_sheared, ricci_sheared hG hM hS h0 hβ, Fin.sum_univ_four]
  have h1 := hn 1; have h2 := hn 2; have h3 := hn 3
  simp only [sheared_zero_zero, Fin.isValue, if_true, if_false, zero_mul, add_zero, zero_add, Fin.reduceEq, ← mul_assoc,
    inv_mul_cancel₀ h1, inv_mul_cancel₀ h2, inv_mul_cancel₀ h3, one_mul]
  have hv := (vol_pos hG hM hS (p 0)).ne'
  field_simp; ring

/-- **The bounce solves Einstein's equations**, with shear or without: `G_{μν} = 8πG T_{μν}` everywhere, `T` the perfect fluid at rest with density
`M/V − S₀/V²` and pressure `−S₀/V²`, dust and the torsion term. -/
theorem sheared_einstein (hG : 0 < G) (hM : 0 < M) (hS : 0 < S) (h0 : ∀ t, ∑ i, β i t = 0)
    (hβ : ∀ i t, HasDerivAt (β i) (s i / vol G M S t) t) (p : Coord 4) (k j : Fin 4) :
    einsteinTensor (sheared G M S β) k j p = 8 * π * G *
      Friedmann.perfectFluid (sheared G M S β) (fun q => M / vol G M S (q 0) - full G S s / vol G M S (q 0) ^ 2)
        (fun q => -(full G S s / vol G M S (q 0) ^ 2)) rest p k j := by
  have hv := (vol_pos hG hM hS (p 0)).ne'
  rw [einsteinTensor, scalarCurvature_eq hG hM hS h0 hβ, ricci_sheared hG hM hS h0 hβ, Friedmann.perfectFluid, Matrix.of_apply, sheared_diag p k j]
  by_cases hkj : k = j
  · subst hkj
    by_cases hk : k = 0
    · subst hk
      simp only [if_true, sheared_zero_zero, rest]
      field_simp; ring
    · simp only [if_true, if_neg hk, rest]
      field_simp; ring
  · simp only [if_neg hkj, rest]
    by_cases hk : k = 0
    · have hj : j ≠ 0 := fun h => hkj (hk.trans h.symm)
      simp [hj]
    · simp [hk]

end sheared

/-! ## 4. The curvature of the round bounce -/

theorem scalar_fluid (hG : 0 < G) (hM : 0 < M) (hS : 0 < S) (t : ℝ) :
    scalar G M S t = 8 * π * G * (M / vol G M S t + 2 * S / vol G M S t ^ 2) := by
  have hv := (vol_pos hG hM hS t).ne'
  have hF := friedmann_torsion hG hM hS t
  rw [scalar, (hasDerivAt_rate hG hM hS t).deriv]
  linear_combination -6 * hF

/-- **`scalar` is the scalar curvature of the metric** of the round bounce. -/
theorem metric_scalar (hG : 0 < G) (hM : 0 < M) (hS : 0 < S) (p : Coord 4) :
    scalarCurvature (sheared G M S fun _ _ => 0) p = scalar G M S (p 0) := by
  rw [scalarCurvature_eq (s := 0) hG hM hS (by simp) (fun i t => by simpa using hasDerivAt_const t (0 : ℝ)), scalar_fluid hG hM hS]
  simp [full]

/-- With shear the scalar curvature is `∑ sᵢ²/V²` more. -/
theorem scalarCurvature_sheared {β : Fin 3 → ℝ → ℝ} {s : Fin 3 → ℝ} (hG : 0 < G) (hM : 0 < M) (hS : 0 < S) (h0 : ∀ t, ∑ i, β i t = 0)
    (hβ : ∀ i t, HasDerivAt (β i) (s i / vol G M S t) t) (p : Coord 4) :
    scalarCurvature (sheared G M S β) p = scalar G M S (p 0) + (∑ i, s i ^ 2) / vol G M S (p 0) ^ 2 := by
  have := pi_pos
  have hv := (vol_pos hG hM hS (p 0)).ne'
  rw [scalarCurvature_eq hG hM hS h0 hβ, scalar_fluid hG hM hS, full]
  field_simp; ring

/-- **The curvature is bounded**: `0 ≤ R ≤ 9/Δ` through the whole history. -/
theorem abs_scalar_le (hG : 0 < G) (hM : 0 < M) (hS : 0 < S) (t : ℝ) : |scalar G M S t| ≤ 9 / cell G M S := by
  have h1 := cell_pos hG hM hS
  rw [abs_of_nonneg (by rw [scalar_eq hG hM hS]; positivity)]
  exact scalar_le hG hM hS t

/-! ## 5. Two remarks -/

/-- **Every traceless shear occurs.** -/
theorem exists_shear (hG : 0 < G) (hM : 0 < M) (hS : 0 < S) (s : Fin 3 → ℝ) (hs : ∑ i, s i = 0) :
    ∃ β : Fin 3 → ℝ → ℝ, (∀ t, ∑ i, β i t = 0) ∧ ∀ i t, HasDerivAt (β i) (s i / vol G M S t) t := by
  have hc : Continuous fun t => 1 / vol G M S t := continuous_const.div (by unfold vol; fun_prop) fun t => (vol_pos hG hM hS t).ne'
  refine ⟨fun i t => s i * ∫ x in (0 : ℝ)..t, 1 / vol G M S x, fun t => ?_, fun i t => ?_⟩
  · rw [← Finset.sum_mul, hs, zero_mul]
  · exact ((intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 t) (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt).const_mul
      (s i)).congr_deriv (by ring)

/-- The constant volume `S/M` solves the first-order equation as well: the turn is where the two solutions touch. -/
theorem static_solves (hS : 0 < S) (t : ℝ) :
    (deriv (fun _ : ℝ => S / M) t / (3 * (S / M))) ^ 2 = 8 * π * G / 3 * (M / (S / M) - S / (S / M) ^ 2) := by
  have e : M / (S / M) - S / (S / M) ^ 2 = 0 := by field_simp; ring
  rw [e]; simp

end RH.TorsionBounce

#print axioms RH.TorsionBounce.rate_scale
#print axioms RH.TorsionBounce.sheared_einstein
#print axioms RH.TorsionBounce.metric_scalar
#print axioms RH.TorsionBounce.scalarCurvature_sheared
#print axioms RH.TorsionBounce.abs_scalar_le
#print axioms RH.TorsionBounce.exists_shear
