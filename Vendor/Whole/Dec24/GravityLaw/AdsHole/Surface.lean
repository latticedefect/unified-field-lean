import Vendor.Whole.Dec24.GravityLaw.AdsHole.Einstein
import Vendor.Whole.Dec14.HorizonHecke.HorizonHecke
import Mathlib.Analysis.Calculus.LHopital
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# The horizon of the anti-de Sitter hole: surface gravity, temperature, and the Hecke factor

For the metric `stat (−1) k F` and a simple zero `r₊` of `F`:

* `isKilling_dt`: `∂_t` is a Killing field; `quad_dt_horizon`: it is null at `r₊`.
* `tendsto_kappaSq`: `|∇N|²/(4N)`, `N = −g(∂_t, ∂_t)`, tends to `(F'(r₊)/2)²` at `r₊`; in ingoing coordinates, where the metric
  is regular across the horizon (`ingoing_mul_inv`, `pullback_ingoing`), `∂_a g(χ, χ) = −2κ χ_a` with `κ = F'(r₊)/2`
  (`ingoing_gradient_iff`).
* `isTemperature_iff`: the Euclidean section with period `1/T` closes at `r₊` without a conical defect, circumference over
  proper radius tending to `2π`, exactly when `T = F'(r₊)/(4π)`.
* `temperature_heat`: for the spherical hole, `4πLT = heat (d − 1) (r₊/L)` with the tree's `RH.HorizonHecke.heat` and `d = n + 3`
  the spacetime dimension: the tree's argument is the dimension `n + 2` of the boundary.
* `isTemperature_iff_hecke`: `T` is the temperature of the hole of horizon radius `r₊` exactly when `ρ = r₊/L` is a root of the
  Hecke factor `1 − λρ + qρ²`, `λ = 4πLT/(d − 3)`, `q = (d − 1)/(d − 3)`.

On the proof path: `RH.HorizonHecke.horizon_is_hecke_factor` becomes a statement about a solution of Einstein's equations.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false

noncomputable section

namespace RH.GravityLaw.AdsHole

open scoped BigOperators Topology Matrix
open Filter Matrix MeasureTheory
open RH.GravityLaw.Calculus

variable {n : ℕ}

/-! ## The Killing field -/

/-- The vector `∂_t`. -/
def dt (n : ℕ) : Coord (n + 3) := Pi.single 0 1

@[simp] theorem dt_zero : dt n 0 = 1 := by simp [dt]
@[simp] theorem dt_one : dt n 1 = 0 := by simp [dt, zero_ne_one']
@[simp] theorem dt_ss (i : Fin (n + 1)) : dt n i.succ.succ = 0 := by simp [dt]

/-- A function that does not change along the `i`-th coordinate line has vanishing `i`-th partial. -/
theorem coordPartial_eq_zero_of_update {m : ℕ} {f : Coord m → ℝ} {i : Fin m}
    (h : ∀ q s, f (Function.update q i s) = f q) (p : Coord m) : coordPartial i f p = 0 := by
  by_cases hf : DifferentiableAt ℝ f p
  · rw [coordPartial_eq_deriv_update hf]; simp [h]
  · simp [coordPartial, fderiv_zero_of_not_differentiableAt hf]

theorem conf_update_zero (k : ℝ) (q : Coord (n + 3)) (s : ℝ) : conf k (Function.update q 0 s) = conf k q := by
  simp [conf]

theorem stat_update_zero (ε k : ℝ) (F : ℝ → ℝ) (q : Coord (n + 3)) (s : ℝ) :
    stat ε k F (Function.update q 0 s) = stat ε k F q := by
  have h1 : (Function.update q 0 s) 1 = q 1 := Function.update_of_ne zero_ne_one'.symm _ _
  simp only [stat, statDiag, h1, conf_update_zero]

/-- **`∂_t` is a Killing field** of the static metric, for every `F`, on all of the chart. -/
theorem isKilling_dt (ε k : ℝ) (F : ℝ → ℝ) (U : Set (Coord (n + 3))) :
    IsKilling (stat ε k F) (fun _ => dt n) U := by
  intro p _ i j
  refine Finset.sum_eq_zero fun a _ => ?_
  simp only [coordPartial_const, mul_zero, add_zero]
  by_cases ha : a = 0
  · subst ha
    rw [coordPartial_eq_zero_of_update (fun q s => by rw [stat_update_zero]), mul_zero]
  · simp [dt, ha]

/-- `g(∂_t, ∂_t) = ε F(r)`. -/
theorem quad_dt (ε k : ℝ) (F : ℝ → ℝ) (p : Coord (n + 3)) : quad (stat ε k F) p (dt n) = ε * F (p 1) := by
  rw [quad, dt, Matrix.mulVec_single_one, single_one_dotProduct]
  simp [stat]

/-- **`∂_t` is null at a zero of `F`.** -/
theorem quad_dt_horizon {ε k : ℝ} {F : ℝ → ℝ} {p : Coord (n + 3)} (h : F (p 1) = 0) :
    quad (stat ε k F) p (dt n) = 0 := by rw [quad_dt, h, mul_zero]

/-! ## The surface gravity as a limit -/

/-- `|∇N|²/(4N)` for `N = −g(χ, χ)`: its limit at a Killing horizon is the square of the surface gravity of `χ`. For a metric whose
`N` depends on `r` alone it is `g^{rr}(∂_r N)²/(4N)`. -/
def kappaSq {m : ℕ} (g : MetricField m) (χ : Coord m) (p : Coord m) : ℝ :=
  (∑ i, ∑ j, inverseMetric g p i j * (coordPartial i (fun q => -quad g q χ) p * coordPartial j (fun q => -quad g q χ) p)) /
    (4 * -quad g p χ)

theorem inverseMetric_stat {ε k : ℝ} {F : ℝ → ℝ} {p : Coord (n + 3)} (hε : ε ≠ 0) (hF : F (p 1) ≠ 0) (hr : p 1 ≠ 0)
    (hc : conf k p ≠ 0) (i j : Fin (n + 3)) :
    inverseMetric (stat ε k F) p i j = if i = j then (statDiag ε k F p i)⁻¹ else 0 :=
  inverseMetric_diagonal_apply (d := statDiag ε k F) (statDiag_ne_zero hε hF hr hc) i j

/-- Off the horizon `|∇N|²/(4N) = (F'/2)²`. -/
theorem kappaSq_stat {k : ℝ} {F : ℝ → ℝ} {p : Coord (n + 3)} (hF : F (p 1) ≠ 0) (hr : p 1 ≠ 0) (hc : conf k p ≠ 0) :
    kappaSq (stat (-1) k F) (dt n) p = (deriv F (p 1) / 2) ^ 2 := by
  have hN : (fun q : Coord (n + 3) => -quad (stat (-1) k F) q (dt n)) = fun q => F (q 1) := by
    funext q; rw [quad_dt]; ring
  have hN' : -quad (stat (-1) k F) p (dt n) = F (p 1) := congrFun hN p
  rw [kappaSq, hN, hN']
  simp only [coordPartial_r_fun F]
  simp only [inverseMetric_stat (ε := -1) (by norm_num) hF hr hc, ite_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, if_true, statDiag_one, inv_inv]
  field_simp
  ring

/-- **The surface gravity of the horizon by the limit formula**: at a simple zero `r₊ > 0` of `F`, `|∇N|²/(4N)` tends to
`(F'(r₊)/2)²` from both sides, at every point of the horizon. -/
theorem tendsto_kappaSq {k : ℝ} {F : ℝ → ℝ} {rp : ℝ} (hrp : 0 < rp) (hF : ContDiffAt ℝ 2 F rp) (_h0 : F rp = 0)
    (h1 : deriv F rp ≠ 0) (t : ℝ) {x : Fin (n + 1) → ℝ} (hx : 1 + k / 4 * ∑ i, x i ^ 2 ≠ 0) :
    Tendsto (fun r => kappaSq (stat (-1) k F) (dt n) (pt t r x)) (𝓝[≠] rp) (𝓝 ((deriv F rp / 2) ^ 2)) := by
  have hd := (hF.differentiableAt (by norm_num)).hasDerivAt
  have e1 : ∀ᶠ r in 𝓝[≠] rp, F r ≠ 0 := by
    have := hd.eventually_ne h1 (c := 0)
    simpa using this
  have e2 : ∀ᶠ r in 𝓝[≠] rp, r ≠ 0 := nhdsWithin_le_nhds (isOpen_ne.mem_nhds hrp.ne')
  have hc : Tendsto (fun r => (deriv F r / 2) ^ 2) (𝓝[≠] rp) (𝓝 ((deriv F rp / 2) ^ 2)) :=
    (((differentiableAt_deriv hF).continuousAt.div_const 2).pow 2).tendsto.mono_left nhdsWithin_le_nhds
  refine hc.congr' ?_
  filter_upwards [e1, e2] with r h2 h3
  exact (kappaSq_stat (p := pt t r x) h2 h3 (by rw [conf_pt]; exact hx)).symm

/-! ## The surface gravity in coordinates regular at the horizon -/

/-- The metric `−F dv² + 2 dv dr + r² dΣ²` in ingoing coordinates `(v, r, x)`. -/
def ingoing (n : ℕ) (k : ℝ) (F : ℝ → ℝ) : MetricField (n + 3) := fun q => Matrix.of fun a b =>
  if a = 0 then if b = 0 then -F (q 1) else if b = 1 then 1 else 0
  else if a = 1 then if b = 0 then 1 else 0
  else if a = b then (q 1 / conf k q) ^ 2 else 0

/-- The inverse of `ingoing`. -/
def ingoingInv (n : ℕ) (k : ℝ) (F : ℝ → ℝ) (q : Coord (n + 3)) : Matrix (Fin (n + 3)) (Fin (n + 3)) ℝ :=
  Matrix.of fun a b =>
  if a = 0 then if b = 1 then 1 else 0
  else if a = 1 then if b = 0 then 1 else if b = 1 then F (q 1) else 0
  else if a = b then ((q 1 / conf k q) ^ 2)⁻¹ else 0

/-- **The ingoing metric is regular across the horizon**: it is invertible wherever `r ≠ 0`, zeros of `F` included. -/
theorem ingoing_mul_inv {k : ℝ} (F : ℝ → ℝ) {q : Coord (n + 3)} (hr : q 1 ≠ 0) (hc : conf k q ≠ 0) :
    ingoing n k F q * ingoingInv n k F q = 1 := by
  have n01 : (0 : Fin (n + 3)) ≠ 1 := zero_ne_one'
  have n10 : (1 : Fin (n + 3)) ≠ 0 := zero_ne_one'.symm
  have hq : (q 1 / conf k q) ^ 2 ≠ 0 := pow_ne_zero 2 (div_ne_zero hr hc)
  ext a b
  rw [Matrix.mul_apply, sum_index]
  revert a b
  refine forall_index (forall_index ?_ ?_ fun j => ?_) (forall_index ?_ ?_ fun j => ?_) fun i =>
    forall_index ?_ ?_ fun j => ?_
  all_goals simp [ingoing, ingoingInv, n01, n10]
  by_cases h : i = j
  · subst h; simp [hq]
  · simp [h, Matrix.one_apply]

/-- The change of coordinates `v = t + σ(r)`. -/
def toIngoing (σ : ℝ → ℝ) (q : Coord (n + 3)) : Coord (n + 3) := fun i => q i + if i = 0 then σ (q 1) else 0

theorem jacobian_toIngoing {σ : ℝ → ℝ} {σ' : ℝ} {p : Coord (n + 3)} (h : HasDerivAt σ σ' (p 1)) (a i : Fin (n + 3)) :
    jacobian (toIngoing σ) p a i = (if i = a then 1 else 0) + if a = 0 then if i = 1 then σ' else 0 else 0 := by
  have h2 : DifferentiableAt ℝ (fun q : Coord (n + 3) => σ (q 1)) p :=
    DifferentiableAt.comp (f := fun q : Coord (n + 3) => q 1) p h.differentiableAt (differentiableAt_apply 1 p)
  show coordPartial i (fun q => q a + if a = 0 then σ (q 1) else 0) p = _
  by_cases ha : a = 0
  · simp only [ha, if_true]
    rw [coordPartial_add (differentiableAt_apply _ p) h2, coordPartial_coord, coordPartial_coord_fun, h.deriv]
  · simp only [ha, if_false, add_zero]
    rw [coordPartial_coord]

/-- **The static metric is the ingoing one off the horizon**: with `σ' = 1/F` it is the pullback under `v = t + σ(r)`. -/
theorem pullback_ingoing {k : ℝ} {F σ : ℝ → ℝ} {p : Coord (n + 3)} (hF : F (p 1) ≠ 0)
    (h : HasDerivAt σ (1 / F (p 1)) (p 1)) : pullback (toIngoing σ) (ingoing n k F) p = stat (-1) k F p := by
  have n01 : (0 : Fin (n + 3)) ≠ 1 := zero_ne_one'
  have n10 : (1 : Fin (n + 3)) ≠ 0 := zero_ne_one'.symm
  have e1 : toIngoing σ p 1 = p 1 := by simp [toIngoing, n10]
  have e2 : conf k (toIngoing σ p) = conf k p := by simp [conf, toIngoing]
  ext a b
  rw [pullback, Matrix.mul_apply, sum_index]
  simp only [Matrix.mul_apply, sum_index, Matrix.transpose_apply, jacobian_toIngoing h, stat_apply, ingoing, Matrix.of_apply,
    e1, e2]
  revert a b
  refine forall_index (forall_index ?_ ?_ fun j => ?_) (forall_index ?_ ?_ fun j => ?_) fun i =>
    forall_index ?_ ?_ fun j => ?_
  all_goals simp [n01, n10, hF]

theorem quad_ingoing (k : ℝ) (F : ℝ → ℝ) (p : Coord (n + 3)) : quad (ingoing n k F) p (dt n) = -F (p 1) := by
  rw [quad, dt, Matrix.mulVec_single_one, single_one_dotProduct]
  simp [ingoing]

/-- **The surface gravity with its sign**: at a zero of `F`, a number `κ` satisfies `∂_a g(χ, χ) = −2κ χ_a` for `χ = ∂_v` exactly
when `κ = F'(r₊)/2`. -/
theorem ingoing_gradient_iff {k : ℝ} {F : ℝ → ℝ} {p : Coord (n + 3)} (h0 : F (p 1) = 0) (κ : ℝ) :
    (∀ a, coordPartial a (fun q => quad (ingoing n k F) q (dt n)) p = -2 * κ * (ingoing n k F p *ᵥ dt n) a) ↔
      κ = deriv F (p 1) / 2 := by
  have n10 : (1 : Fin (n + 3)) ≠ 0 := zero_ne_one'.symm
  have e : (fun q : Coord (n + 3) => quad (ingoing n k F) q (dt n)) = fun q => -F (q 1) :=
    funext fun q => quad_ingoing k F q
  have e3 : ∀ a, coordPartial a (fun q : Coord (n + 3) => -F (q 1)) p = if a = 1 then -deriv F (p 1) else 0 := by
    intro a
    have := coordPartial_coord_fun (fun r => -F r) a 1 p
    rwa [show deriv (fun r => -F r) (p 1) = -deriv F (p 1) from deriv.fun_neg] at this
  have e2 : ∀ a, (ingoing n k F p *ᵥ dt n) a = if a = 1 then 1 else 0 := by
    intro a
    rw [dt, Matrix.mulVec_single_one]
    revert a
    refine forall_index ?_ ?_ fun i => ?_ <;> simp [ingoing, h0, n10, zero_ne_one']
  simp only [e, e2, e3]
  constructor
  · intro h
    have := h 1
    simp only [if_true] at this
    linarith
  · rintro rfl a
    by_cases ha : a = 1
    · simp only [ha, if_true]; ring
    · simp [ha]

/-! ## The temperature -/

/-- `T` is the temperature of the Euclidean metric `g` at the horizon `r₊`: with `τ` of period `1/T`, the circumference
`T⁻¹ √g_ττ` of the thermal circle over its proper distance `∫_{r₊}^r √g_rr` from the horizon tends to `2π`, as around a point
of a smooth surface; there is no conical defect. The condition is along every point `x` of the horizon's chart. -/
def IsTemperature (g : MetricField (n + 3)) (k rp T : ℝ) : Prop :=
  0 < T ∧ ∀ x : Fin (n + 1) → ℝ, 1 + k / 4 * ∑ i, x i ^ 2 ≠ 0 →
    Tendsto (fun r => T⁻¹ * √(g (pt 0 r x) 0 0) / ∫ s in rp..r, √(g (pt 0 s x) 1 1)) (𝓝[>] rp) (𝓝 (2 * Real.pi))

section Cone

variable {F : ℝ → ℝ} {rp : ℝ}

theorem eventually_lapse_ge (hF : ContDiffAt ℝ 2 F rp) (h0 : F rp = 0) (h1 : 0 < deriv F rp) :
    ∀ᶠ r in 𝓝[>] rp, deriv F rp / 2 * (r - rp) ≤ F r := by
  have hd := (hF.differentiableAt (by norm_num)).hasDerivAt
  have h2 := (hasDerivAt_iff_tendsto_slope.1 hd).mono_left (nhdsWithin_mono rp fun x (hx : rp < x) => hx.ne')
  filter_upwards [h2.eventually (lt_mem_nhds (half_lt_self h1)), self_mem_nhdsWithin] with r h3 h4
  have h5 : 0 < r - rp := sub_pos.2 h4
  rw [slope_def_field, h0, sub_zero, lt_div_iff₀ h5] at h3
  exact h3.le

/-- Near a simple zero of `F` the proper distance `∫ dr/√F` from the horizon is finite: one interval on which `F > 0` is `C²` and
`1/√F` is integrable. -/
theorem exists_integrable (hF : ContDiffAt ℝ 2 F rp) (h0 : F rp = 0) (h1 : 0 < deriv F rp) :
    ∃ b > rp, (∀ r ∈ Set.Ioc rp b, 0 < F r ∧ ContDiffAt ℝ 2 F r) ∧
      IntervalIntegrable (fun s => √((F s)⁻¹)) volume rp b := by
  have h2 := (eventually_lapse_ge hF h0 h1).and (nhdsWithin_le_nhds (hF.eventually (by simp)))
  obtain ⟨u, hu, hsub⟩ := (mem_nhdsGT_iff_exists_Ioc_subset).1 h2
  have hu' : rp < u := hu
  set c := deriv F rp / 2 with hc
  have hc0 : 0 < c := by positivity
  have hpos : ∀ r ∈ Set.Ioc rp u, 0 < F r := fun r hr =>
    lt_of_lt_of_le (mul_pos hc0 (sub_pos.2 hr.1)) (hsub hr).1
  refine ⟨u, hu', fun r hr => ⟨hpos r hr, (hsub hr).2⟩, ?_⟩
  have hg : IntervalIntegrable (fun s => √(c⁻¹) * (s - rp) ^ (-(1 / 2) : ℝ)) volume rp u := by
    have h3 : IntervalIntegrable (fun x : ℝ => x ^ (-(1 / 2) : ℝ)) volume 0 (u - rp) :=
      intervalIntegral.intervalIntegrable_rpow' (by norm_num)
    have h4 := (h3.comp_sub_right rp).const_mul (√(c⁻¹))
    simpa using h4
  refine hg.mono_fun ?_ ?_
  · rw [Set.uIoc_of_le hu'.le]
    refine ContinuousOn.aestronglyMeasurable (fun r hr => ?_) measurableSet_Ioc
    exact (((hsub hr).2.continuousAt.inv₀ (hpos r hr).ne').sqrt).continuousWithinAt
  · rw [Set.uIoc_of_le hu'.le]
    refine (ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun r hr => ?_)
    have h5 : 0 < r - rp := sub_pos.2 hr.1
    have h6 : (r - rp) ^ (-(1 / 2) : ℝ) = √((r - rp)⁻¹) := by
      rw [Real.sqrt_eq_rpow, Real.inv_rpow h5.le, Real.rpow_neg h5.le]
    show ‖√((F r)⁻¹)‖ ≤ ‖√(c⁻¹) * (r - rp) ^ (-(1 / 2) : ℝ)‖
    rw [h6, ← Real.sqrt_mul (by positivity), Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    refine Real.sqrt_le_sqrt ?_
    rw [← mul_inv]
    exact inv_anti₀ (mul_pos hc0 h5) (hsub hr).1

/-- **The circumference of the thermal circle over its proper radius** tends to `β F'(r₊)/2`. -/
theorem tendsto_cone (hF : ContDiffAt ℝ 2 F rp) (h0 : F rp = 0) (h1 : 0 < deriv F rp) (β : ℝ) :
    Tendsto (fun r => β * √(F r) / ∫ s in rp..r, √((F s)⁻¹)) (𝓝[>] rp) (𝓝 (β * deriv F rp / 2)) := by
  obtain ⟨b, hb, hpos, hint⟩ := exists_integrable hF h0 h1
  have hmem : ∀ᶠ r in 𝓝[>] rp, r ∈ Set.Ioo rp b := Ioo_mem_nhdsGT hb
  refine HasDerivAt.lhopital_zero_nhdsGT (f' := fun r => β * (deriv F r / (2 * √(F r))))
    (g' := fun r => √((F r)⁻¹)) ?_ ?_ ?_ ?_ ?_ ?_
  · filter_upwards [hmem] with r hr
    have h2 := hpos r (Set.Ioo_subset_Ioc_self hr)
    exact ((h2.2.differentiableAt (by norm_num)).hasDerivAt.sqrt h2.1.ne').const_mul β
  · filter_upwards [hmem] with r hr
    have h2 := hpos r (Set.Ioo_subset_Ioc_self hr)
    have hcont : ∀ s ∈ Set.Ioo rp b, ContinuousAt (fun s => √((F s)⁻¹)) s := fun s hs =>
      ((hpos s (Set.Ioo_subset_Ioc_self hs)).2.continuousAt.inv₀ (hpos s (Set.Ioo_subset_Ioc_self hs)).1.ne').sqrt
    refine intervalIntegral.integral_hasDerivAt_right (hint.mono_set ?_) ?_ (hcont r hr)
    · rw [Set.uIcc_of_le hr.1.le, Set.uIcc_of_le hb.le]; exact Set.Icc_subset_Icc_right hr.2.le
    · exact ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo (fun s hs => (hcont s hs).continuousWithinAt) r hr
  · filter_upwards [hmem] with r hr
    exact (Real.sqrt_pos.2 (inv_pos.2 (hpos r (Set.Ioo_subset_Ioc_self hr)).1)).ne'
  · have h2 : ContinuousAt (fun r => β * √(F r)) rp := (hF.continuousAt.sqrt).const_mul β
    have h3 := h2.tendsto
    rw [h0, Real.sqrt_zero, mul_zero] at h3
    exact h3.mono_left nhdsWithin_le_nhds
  · have h2 := intervalIntegral.continuousOn_primitive_interval' hint Set.left_mem_uIcc rp Set.left_mem_uIcc
    have h3 := h2.tendsto
    rw [intervalIntegral.integral_same, Set.uIcc_of_le hb.le] at h3
    exact h3.mono_left (nhdsWithin_le_iff.2 (Icc_mem_nhdsGT hb))
  · have h2 : Tendsto (fun r => β * deriv F r / 2) (𝓝[>] rp) (𝓝 (β * deriv F rp / 2)) :=
      (((differentiableAt_deriv hF).continuousAt.const_mul β).div_const 2).tendsto.mono_left nhdsWithin_le_nhds
    refine h2.congr' ?_
    filter_upwards [hmem] with r hr
    have h3 := (hpos r (Set.Ioo_subset_Ioc_self hr)).1
    have h4 : √(F r) ≠ 0 := (Real.sqrt_pos.2 h3).ne'
    rw [Real.sqrt_inv]
    field_simp

/-- **The temperature of the horizon is `F'(r₊)/(4π)`, and no other number**. -/
theorem isTemperature_iff {k : ℝ} (hF : ContDiffAt ℝ 2 F rp) (h0 : F rp = 0) (h1 : 0 < deriv F rp) (T : ℝ) :
    IsTemperature (stat (n := n) 1 k F) k rp T ↔ T = deriv F rp / (4 * Real.pi) := by
  have hpi := Real.pi_pos
  have e : ∀ x : Fin (n + 1) → ℝ, (fun r => T⁻¹ * √(stat 1 k F (pt 0 r x) 0 0) / ∫ s in rp..r, √(stat 1 k F (pt 0 s x) 1 1)) =
      fun r => T⁻¹ * √(F r) / ∫ s in rp..r, √((F s)⁻¹) := by
    intro x; funext r; simp [stat]
  have key := tendsto_cone hF h0 h1 T⁻¹
  constructor
  · rintro ⟨hT, h⟩
    have h2 := h 0 (by simp)
    rw [e] at h2
    have h3 := tendsto_nhds_unique key h2
    field_simp at h3 ⊢
    linarith
  · intro hT
    have hT0 : 0 < T := by rw [hT]; positivity
    refine ⟨hT0, fun x _ => ?_⟩
    rw [e]
    have h3 : T⁻¹ * deriv F rp / 2 = 2 * Real.pi := by
      rw [hT]; field_simp; ring
    rwa [h3] at key

end Cone

/-- **The temperature is the surface gravity over `2π`**: the number `κ` of `ingoing_gradient_iff` and the period without a conical
defect determine each other. -/
theorem temperature_eq_kappa {k rp T κ : ℝ} {F : ℝ → ℝ} (hF : ContDiffAt ℝ 2 F rp) (h0 : F rp = 0) (h1 : 0 < deriv F rp)
    (hT : IsTemperature (stat (n := n) 1 k F) k rp T)
    (hκ : ∀ a, coordPartial a (fun q => quad (ingoing n k F) q (dt n)) (pt 0 rp 0) =
      -2 * κ * (ingoing n k F (pt 0 rp 0) *ᵥ dt n) a) : T = κ / (2 * Real.pi) := by
  rw [isTemperature_iff hF h0 h1] at hT
  rw [ingoing_gradient_iff (by simpa using h0)] at hκ
  rw [hT, hκ, pt_one]
  field_simp
  ring

/-! ## The Hecke factor -/

open RH.HorizonHecke in
/-- `L f'(r₊) = heat (n + 2) (r₊/L)` for the spherical hole. -/
theorem deriv_lapse_heat {μ L rp : ℝ} (hL : 0 < L) (h : 0 < rp) (h0 : lapse n 1 μ L rp = 0) :
    L * deriv (lapse n 1 μ L) rp = heat (n + 2) (rp / L) := by
  rw [deriv_lapse_horizon h.ne' h0, heat]
  field_simp
  ring

/-- For any curvature `k` of the horizon `L f'(r₊) = (n + 2)ρ + nk/ρ`, `ρ = r₊/L`: at the planar horizon the temperature is linear
in the radius, at the hyperbolic one the second term changes sign. -/
theorem deriv_lapse_curv {k μ L rp : ℝ} (hL : 0 < L) (h : 0 < rp) (h0 : lapse n k μ L rp = 0) :
    L * deriv (lapse n k μ L) rp = (n + 2) * (rp / L) + n * k / (rp / L) := by
  rw [deriv_lapse_horizon h.ne' h0]
  field_simp
  ring

theorem deriv_lapse_pos {k μ L rp : ℝ} (hk : 0 ≤ k) (hL : 0 < L) (h : 0 < rp) (h0 : lapse n k μ L rp = 0) :
    0 < deriv (lapse n k μ L) rp := by
  rw [deriv_lapse_horizon h.ne' h0]; positivity

open RH.HorizonHecke in
/-- **The tree's `heat` is the temperature of a solution of Einstein's equations**: the hole in spacetime dimension `n + 3` with a
spherical horizon at `r₊` has temperature `T` exactly when `4πLT = heat (n + 2) (r₊/L)`. The argument of `heat` is the
dimension `n + 2` of the boundary, one less than that of the spacetime. -/
theorem temperature_heat {μ L rp : ℝ} (hL : 0 < L) (h : 0 < rp) (h0 : lapse n 1 μ L rp = 0) (T : ℝ) :
    IsTemperature (euclid n 1 μ L) 1 rp T ↔ 4 * Real.pi * L * T = heat (n + 2) (rp / L) := by
  have hpi := Real.pi_pos
  rw [euclid, isTemperature_iff (contDiffAt_lapse 1 μ L h.ne') h0 (deriv_lapse_pos zero_le_one hL h h0),
    ← deriv_lapse_heat hL h h0]
  constructor
  · rintro rfl; field_simp
  · intro e
    rw [eq_div_iff (by positivity)]
    have : L * (T * (4 * Real.pi)) = L * deriv (lapse n 1 μ L) rp := by linear_combination e
    exact mul_left_cancel₀ hL.ne' this

open RH.HorizonHecke in
/-- **The horizon of the anti-de Sitter hole is the root of a Hecke factor.** For `n ≥ 1` and `L, r₊ > 0` the metric `hole n 1 μ L`
with `μ = r₊ⁿ(1 + r₊²/L²)` satisfies Einstein's equations `R_{ab} = −((n + 2)/L²) g_{ab}`, its horizon is at `r₊`, and `T` is its
temperature exactly when `ρ = r₊/L` satisfies `1 − λρ + qρ² = 0` with `λ = 4πLT/n` and `q = degree (n + 2) = (n + 2)/n`. -/
theorem isTemperature_iff_hecke (hn : 1 ≤ n) {L rp : ℝ} (hL : 0 < L) (h : 0 < rp) (T : ℝ) :
    IsEinstein (hole n 1 (massOf n 1 L rp) L) (-(((n + 3 : ℕ) : ℝ) - 1) / L ^ 2) (holeDomain n 1 (massOf n 1 L rp) L) ∧
    lapse n 1 (massOf n 1 L rp) L rp = 0 ∧
    (IsTemperature (euclid n 1 (massOf n 1 L rp) L) 1 rp T ↔
      1 - 4 * Real.pi * L * T / n * (rp / L) + degree (n + 2) * (rp / L) ^ 2 = 0) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h0 : lapse n 1 (massOf n 1 L rp) L rp = 0 := (lapse_eq_zero_iff h.ne').2 rfl
  refine ⟨isEinstein_hole n 1 _ hL.ne', h0, ?_⟩
  rw [temperature_heat hL h h0, eq_comm, horizon_iff_root (by linarith) (div_pos h hL).ne']
  simp

open RH.HorizonHecke in
/-- **No anti-de Sitter hole is colder than the Ramanujan bound**: `4πLT/n ≥ 2√q` for the temperature of the metric. -/
theorem ramanujan_le_temperature (hn : 1 ≤ n) {μ L rp T : ℝ} (hL : 0 < L) (h : 0 < rp) (h0 : lapse n 1 μ L rp = 0)
    (hT : IsTemperature (euclid n 1 μ L) 1 rp T) : 2 * √(degree (n + 2)) ≤ 4 * Real.pi * L * T / n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 := ramanujan_le_hecke (d := n + 2) (by linarith) (div_pos h hL)
  rw [temperature_heat hL h h0] at hT
  rw [hecke, ← hT] at h1
  simpa using h1

end RH.GravityLaw.AdsHole
