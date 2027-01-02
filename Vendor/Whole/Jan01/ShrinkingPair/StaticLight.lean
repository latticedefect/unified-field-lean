import Vendor.Whole.Jan01.ShrinkingPair.Weyl
import Vendor.Whole.Dec31.GaugeUniverse.Coupled

/-!
# A charge at rest: light is one colour of the tree's gauge field, and what Einstein's equations ask of it

Tom, 2027-01-01: "Add charge next". The tree has an `SU(2)` field on any metric, its equations and its stress (`RH.GaugeUniverse.IsYangMillsOn`, `gaugeStress`), used there for a closed universe. With one of the three colours on and the other two off nothing turns against anything, and it is Maxwell's light.

* `electric Φ`: the field with the potential `Φ` in one colour and along the time. `strength_electric`: its field strength is the slope of `Φ`.
* `IsElectric g Φ V`: Einstein's equations with the stress of this field as their source, and the field's own equations, on `V`.
* **`light_stress`**: the stress on a diagonal metric, `load`. `load_trace`: it has no trace, so the curvature scalar is zero.
* **`electric_iff`**: on a diagonal metric at rest both equations together are: the Ricci tensor is twice the stress, and one divergence is zero.

**Triviality check.** Bookkeeping for the two files that use it, `ChargedHoles.lean` and `Balanced.lean`. The coupling is `κ = 2` at `e = 1`, which is `8πG` in units where two unit charges at the distance `d` push with `1/d²`.

**Not here.** Magnetic fields, and fields that change in time.
-/

set_option autoImplicit false

noncomputable section

namespace RH.ShrinkingPair.StaticLight

open Filter Topology RH.GravityLaw RH.GravityLaw.Calculus RH.GaugeUniverse RH.ShrinkingPair.Weyl

local notation "pd" => coordPartial

/-! ## 1. Fields that do not change in time -/

/-- The same at every time. -/
def Static (F : Coord 4 → ℝ) : Prop := ∀ (q : Coord 4) (t : ℝ), F (q + t • Pi.single 0 1) = F q

theorem Static.pd_zero {F : Coord 4 → ℝ} (h : Static F) (q : Coord 4) : pd 0 F q = 0 := by
  by_cases hd : DifferentiableAt ℝ F q
  · have h1 : HasDerivAt (fun t : ℝ => q + t • (Pi.single 0 1 : Coord 4)) (Pi.single 0 1) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single 0 1 : Coord 4)).const_add q
    have h2 : HasFDerivAt F (fderiv ℝ F q) (q + (0 : ℝ) • (Pi.single 0 1 : Coord 4)) := by rw [zero_smul, add_zero]; exact hd.hasFDerivAt
    have h3 : HasDerivAt (F ∘ fun t : ℝ => q + t • (Pi.single 0 1 : Coord 4)) (fderiv ℝ F q (Pi.single 0 1)) 0 := h2.comp_hasDerivAt (0 : ℝ) h1
    have e : (F ∘ fun t : ℝ => q + t • (Pi.single 0 1 : Coord 4)) = fun _ => F q := funext fun t => h q t
    rw [e] at h3
    exact h3.unique (hasDerivAt_const _ _)
  · rw [coordPartial, fderiv_zero_of_not_differentiableAt hd]; rfl

theorem Static.pd {F : Coord 4 → ℝ} (h : Static F) (i : Fin 4) : Static (pd i F) := fun q t => by
  have e : (fun x => F (x + t • Pi.single 0 1)) = F := funext fun x => h x t
  rw [coordPartial, coordPartial, ← fderiv_comp_add_right (𝕜 := ℝ) (f := F) (t • (Pi.single 0 1 : Coord 4)), e]

/-! ## 2. Light as one colour -/

/-- The field with the potential `Φ` along the time, in the first of three colours. -/
def electric (Φ : Coord 4 → ℝ) : Triplet := fun i μ => if i = 0 ∧ μ = 0 then Φ else fun _ => 0

variable {Φ : Coord 4 → ℝ}

/-- The field strength of the one colour. -/
def slope (Φ : Coord 4 → ℝ) (p : Coord 4) (μ ν : Fin 4) : ℝ := (if ν = 0 then pd μ Φ p else 0) - if μ = 0 then pd ν Φ p else 0

theorem pd_electric (i : Fin 3) (μ ν : Fin 4) (p : Coord 4) : pd μ (electric Φ i ν) p = if i = 0 ∧ ν = 0 then pd μ Φ p else 0 := by
  unfold electric
  split_ifs
  · rfl
  · exact coordPartial_const _ _ _

/-- **With one colour nothing turns**: the field strength is the slope of the potential. -/
theorem strength_electric (i : Fin 3) (μ ν : Fin 4) (p : Coord 4) : strength (electric Φ) i μ ν p = if i = 0 then slope Φ p μ ν else 0 := by
  have hc : cross (fun a => electric Φ a μ p) (fun a => electric Φ a ν p) i = 0 := by
    have h1 : ∀ μ, electric Φ 1 μ p = 0 := fun μ => by simp [electric]
    have h2 : ∀ μ, electric Φ 2 μ p = 0 := fun μ => by simp [electric]
    fin_cases i <;> simp [cross, h1, h2]
  rw [strength, hc, pd_electric, pd_electric, add_zero]
  by_cases hi : i = 0
  · simp only [hi, true_and, if_true, slope]
  · simp only [hi, false_and, if_false, sub_zero]

/-! ## 3. On a diagonal metric -/

section diag
variable {f : Fin 4 → Coord 4 → ℝ} {p : Coord 4}

/-- The entries of the inverse metric. -/
def up (f : Fin 4 → Coord 4 → ℝ) (p : Coord 4) (i : Fin 4) : ℝ := sgn i * Real.exp (-(2 * f i p))

theorem up_mul (i : Fin 4) : up f p i * (sgn i * Real.exp (2 * f i p)) = 1 := by
  have h1 : sgn i * sgn i = 1 := sign_mul_self sgn_sq i
  rw [up, Real.exp_neg]
  have h2 := Real.exp_ne_zero (2 * f i p)
  field_simp
  rw [sq]; exact h1

theorem inverse_up (i j : Fin 4) : inverseMetric (diagExp sgn f) p i j = if i = j then up f p i else 0 := inverseMetric_diagExp sgn_sq i j

/-- The square of the slope of `Φ`, by the metric. -/
def steep (f : Fin 4 → Coord 4 → ℝ) (Φ : Coord 4 → ℝ) (p : Coord 4) : ℝ := ∑ l, up f p l * pd l Φ p ^ 2

/-- The stress of a charge's field at rest. -/
def load (f : Fin 4 → Coord 4 → ℝ) (Φ : Coord 4 → ℝ) (p : Coord 4) (μ ν : Fin 4) : ℝ :=
  (if μ = 0 ∧ ν = 0 then steep f Φ p else 0) + up f p 0 * pd μ Φ p * pd ν Φ p - 1 / 2 * diagExp sgn f p μ ν * (up f p 0 * steep f Φ p)

/-- **The stress tensor of the field at rest** on a diagonal metric. -/
theorem light_stress (h0 : pd 0 Φ p = 0) (μ ν : Fin 4) : gaugeStress 1 (diagExp sgn f) (electric Φ) p μ ν = load f Φ p μ ν := by
  have e1 : ∀ a b c d : Fin 4, ∑ i : Fin 3, strength (electric Φ) i a b p * strength (electric Φ) i c d p = slope Φ p a b * slope Φ p c d := fun a b c d => by
    simp only [strength_electric, Fin.sum_univ_three]; simp
  have s1 : ∑ α, ∑ β, inverseMetric (diagExp sgn f) p α β * (slope Φ p μ α * slope Φ p ν β) = ∑ α, up f p α * (slope Φ p μ α * slope Φ p ν α) := by
    simp only [inverse_up, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  have s2 : ∑ α, ∑ β, ∑ γ, ∑ δ, inverseMetric (diagExp sgn f) p α γ * inverseMetric (diagExp sgn f) p β δ * (slope Φ p α β * slope Φ p γ δ) = ∑ α, ∑ β, up f p α * up f p β * (slope Φ p α β * slope Φ p α β) := by
    refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
    simp only [inverse_up, mul_ite, ite_mul, zero_mul, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  have s3 : ∑ α, ∑ β, up f p α * up f p β * (slope Φ p α β * slope Φ p α β) = 2 * (up f p 0 * steep f Φ p) := by
    simp only [steep, slope, Fin.sum_univ_four]
    simp [h0]; ring
  rw [gaugeStress, Matrix.of_apply]
  simp only [e1]
  rw [s1, s2, s3, load]
  have s4 : ∑ α, up f p α * (slope Φ p μ α * slope Φ p ν α) = (if μ = 0 ∧ ν = 0 then steep f Φ p else 0) + up f p 0 * pd μ Φ p * pd ν Φ p := by
    simp only [steep, slope, Fin.sum_univ_four]
    by_cases hμ : μ = 0 <;> by_cases hν : ν = 0 <;> simp [hμ, hν, h0] <;> ring
  rw [s4]; ring

/-- **It has no trace.** -/
theorem load_trace (h0 : pd 0 Φ p = 0) : ∑ k, ∑ j, inverseMetric (diagExp sgn f) p k j * load f Φ p k j = 0 := by
  have e : ∀ k, ∑ j, inverseMetric (diagExp sgn f) p k j * load f Φ p k j = up f p k * load f Φ p k k := fun k => by
    simp only [inverse_up, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  have h1 : ∀ k, up f p k * load f Φ p k k = (if k = 0 then up f p 0 * steep f Φ p else 0) + up f p 0 * (up f p k * pd k Φ p ^ 2) - 1 / 2 * (up f p 0 * steep f Φ p) := fun k => by
    rw [load, diagExp_apply, if_pos rfl]
    have := up_mul (f := f) (p := p) k
    by_cases hk : k = 0
    · subst hk; simp only [and_self, if_true]; linear_combination (-(1 / 2) * (up f p 0 * steep f Φ p)) * this
    · simp only [hk, and_self, if_false]; linear_combination (-(1 / 2) * (up f p 0 * steep f Φ p)) * this
  simp only [e, h1, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [show ∑ k, up f p k * pd k Φ p ^ 2 = steep f Φ p from rfl]
  simp; ring

/-- Einstein's equations with a source that has no trace: the Ricci tensor is the source. -/
theorem einstein_iff_ricci {T : Matrix (Fin 4) (Fin 4) ℝ} (hT : ∑ k, ∑ j, inverseMetric (diagExp sgn f) p k j * T k j = 0) :
    (∀ k j, einsteinTensor (diagExp sgn f) k j p + 0 * diagExp sgn f p k j = 2 * T k j) ↔ ∀ k j, ricci (diagExp sgn f) k j p = 2 * T k j := by
  have hg : ∑ k, ∑ j, inverseMetric (diagExp sgn f) p k j * diagExp sgn f p k j = 4 := by
    have e : ∀ k, ∑ j, inverseMetric (diagExp sgn f) p k j * diagExp sgn f p k j = 1 := fun k => by
      simp only [inverse_up, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
      rw [diagExp_apply, if_pos rfl]; exact up_mul k
    simp [e]
  constructor
  · intro h
    have h1 : ∑ k, ∑ j, inverseMetric (diagExp sgn f) p k j * (einsteinTensor (diagExp sgn f) k j p + 0 * diagExp sgn f p k j) = 0 := by
      simp only [h]
      have : ∀ k j, inverseMetric (diagExp sgn f) p k j * (2 * T k j) = 2 * (inverseMetric (diagExp sgn f) p k j * T k j) := fun k j => by ring
      simp only [this, ← Finset.mul_sum, hT, mul_zero]
    have h2 : ∑ k, ∑ j, inverseMetric (diagExp sgn f) p k j * (einsteinTensor (diagExp sgn f) k j p + 0 * diagExp sgn f p k j) = -scalarCurvature (diagExp sgn f) p := by
      have : ∀ k j, inverseMetric (diagExp sgn f) p k j * (einsteinTensor (diagExp sgn f) k j p + 0 * diagExp sgn f p k j) =
          inverseMetric (diagExp sgn f) p k j * ricci (diagExp sgn f) k j p - 1 / 2 * scalarCurvature (diagExp sgn f) p * (inverseMetric (diagExp sgn f) p k j * diagExp sgn f p k j) := fun k j => by rw [einsteinTensor]; ring
      simp only [this, Finset.sum_sub_distrib, ← Finset.mul_sum, hg]
      rw [show ∑ k, ∑ j, inverseMetric (diagExp sgn f) p k j * ricci (diagExp sgn f) k j p = scalarCurvature (diagExp sgn f) p from rfl]; ring
    have h3 : scalarCurvature (diagExp sgn f) p = 0 := by linarith
    intro k j
    have h4 := h k j
    rw [einsteinTensor, h3] at h4; linarith
  · intro h k j
    have h3 : scalarCurvature (diagExp sgn f) p = 0 := by
      have : ∀ k j, inverseMetric (diagExp sgn f) p k j * ricci (diagExp sgn f) k j p = 2 * (inverseMetric (diagExp sgn f) p k j * T k j) := fun k j => by rw [h]; ring
      rw [scalarCurvature]
      simp only [this, ← Finset.mul_sum, hT, mul_zero]
    rw [einsteinTensor, h3, h]; ring

/-! ## 4. The field's own equation -/

theorem root_det (q : Coord 4) : √|(diagExp sgn f q).det| = Real.exp (∑ i, f i q) := by
  have e : |(diagExp sgn f q).det| = Real.exp (∑ i, f i q) ^ 2 := by
    rw [diagExp, Matrix.det_diagonal, ← Real.exp_nat_mul]
    simp only [Fin.prod_univ_four, Fin.sum_univ_four]
    have : sgn 0 * Real.exp (2 * f 0 q) * (sgn 1 * Real.exp (2 * f 1 q)) * (sgn 2 * Real.exp (2 * f 2 q)) * (sgn 3 * Real.exp (2 * f 3 q)) = -Real.exp (((2 : ℕ) : ℝ) * (f 0 q + f 1 q + f 2 q + f 3 q)) := by
      have h1 : Real.exp (((2 : ℕ) : ℝ) * (f 0 q + f 1 q + f 2 q + f 3 q)) = Real.exp (2 * f 0 q) * Real.exp (2 * f 1 q) * Real.exp (2 * f 2 q) * Real.exp (2 * f 3 q) := by
        rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; push_cast; ring
      rw [h1]; simp [sgn]
    rw [this, abs_neg, abs_of_pos (Real.exp_pos _)]
  rw [e, Real.sqrt_sq (Real.exp_pos _).le]

theorem raised_electric (i : Fin 3) (μ ν : Fin 4) (q : Coord 4) :
    raised (diagExp sgn f) (electric Φ) i μ ν q = if i = 0 then Real.exp (∑ i, f i q) * (up f q μ * up f q ν * slope Φ q μ ν) else 0 := by
  rw [raised, root_det]
  have e : ∑ α, ∑ β, inverseMetric (diagExp sgn f) q μ α * inverseMetric (diagExp sgn f) q ν β * strength (electric Φ) i α β q = up f q μ * up f q ν * strength (electric Φ) i μ ν q := by
    simp only [inverse_up, mul_ite, ite_mul, zero_mul, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rw [e, strength_electric]
  split_ifs
  · rfl
  · ring

/-- What flows out of a place along the direction `l`. -/
def flow (f : Fin 4 → Coord 4 → ℝ) (Φ : Coord 4 → ℝ) (l : Fin 3) (q : Coord 4) : ℝ := Real.exp (∑ m, f m q - 2 * f l.succ q - 2 * f 0 q) * pd l.succ Φ q

/-- **Maxwell's equations for a field at rest are one divergence.** -/
theorem maxwell_iff (hf : ∀ i, Static (f i)) (hΦ : Static Φ) :
    (∀ i ν, ∑ μ, (pd μ (raised (diagExp sgn f) (electric Φ) i μ ν) p + cross (fun a => electric Φ a μ p) (fun a => raised (diagExp sgn f) (electric Φ) a μ ν p) i) = 0) ↔ ∑ l, pd l.succ (flow f Φ l) p = 0 := by
  have hc : ∀ i μ ν, cross (fun a => electric Φ a μ p) (fun a => raised (diagExp sgn f) (electric Φ) a μ ν p) i = 0 := fun i μ ν => by
    have h1 : ∀ μ, electric Φ 1 μ p = 0 := fun μ => by simp [electric]
    have h2 : ∀ μ, electric Φ 2 μ p = 0 := fun μ => by simp [electric]
    have h3 : raised (diagExp sgn f) (electric Φ) 1 μ ν p = 0 := by rw [raised_electric]; simp
    have h4 : raised (diagExp sgn f) (electric Φ) 2 μ ν p = 0 := by rw [raised_electric]; simp
    fin_cases i <;> simp [cross, h1, h2, h3, h4]
  simp only [hc, add_zero]
  have off : ∀ i : Fin 3, i ≠ 0 → ∀ μ ν, raised (diagExp sgn f) (electric Φ) i μ ν = fun _ => 0 := fun i hi μ ν => funext fun q => by rw [raised_electric, if_neg hi]
  have z0 : raised (diagExp sgn f) (electric Φ) 0 0 0 = fun _ => 0 := funext fun q => by rw [raised_electric, if_pos rfl, slope]; simp
  have zl : ∀ l : Fin 3, raised (diagExp sgn f) (electric Φ) 0 l.succ 0 = fun q => -flow f Φ l q := fun l => funext fun q => by
    rw [raised_electric, if_pos rfl, slope, if_pos rfl, if_neg (Fin.succ_ne_zero l), sub_zero, flow, up, up]
    have hs : sgn l.succ * sgn 0 = -1 := by fin_cases l <;> simp [sgn]
    have he : Real.exp (∑ m, f m q - 2 * f l.succ q - 2 * f 0 q) = Real.exp (∑ m, f m q) * Real.exp (-(2 * f l.succ q)) * Real.exp (-(2 * f 0 q)) := by rw [← Real.exp_add, ← Real.exp_add]; congr 1
    rw [he]
    linear_combination (Real.exp (∑ m, f m q) * Real.exp (-(2 * f l.succ q)) * Real.exp (-(2 * f 0 q)) * pd l.succ Φ q) * hs
  have first : ∑ μ, pd μ (raised (diagExp sgn f) (electric Φ) 0 μ 0) p = -∑ l, pd l.succ (flow f Φ l) p := by
    rw [Fin.sum_univ_succ, z0, coordPartial_const, zero_add, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun l _ => by rw [zl, coordPartial_neg]
  have rest : ∀ ν : Fin 4, ν ≠ 0 → ∑ μ, pd μ (raised (diagExp sgn f) (electric Φ) 0 μ ν) p = 0 := fun ν hν => by
    refine Finset.sum_eq_zero fun μ _ => ?_
    by_cases hμ : μ = 0
    · subst hμ
      refine Static.pd_zero (fun q t => ?_) p
      have hs := hΦ.pd ν q t
      simp only [raised_electric, if_true, slope, up, hν, if_false, hs, fun i => hf i q t]
    · have : raised (diagExp sgn f) (electric Φ) 0 μ ν = fun _ => 0 := funext fun q => by rw [raised_electric, if_pos rfl, slope, if_neg hν, if_neg hμ]; ring
      rw [this, coordPartial_const]
  constructor
  · intro h
    have h1 := h 0 0
    rw [first] at h1; linarith
  · intro h i ν
    by_cases hi : i = 0
    · subst hi
      by_cases hν : ν = 0
      · subst hν; rw [first, h, neg_zero]
      · exact rest ν hν
    · simp only [off i hi, coordPartial_const, Finset.sum_const_zero]

end diag

/-- **Einstein's equations with the field of a charge as their source, and Maxwell's for the field**, on `V`. -/
def IsElectric (g : MetricField 4) (Φ : Coord 4 → ℝ) (V : Set (Coord 4)) : Prop := EinsteinEquation g 0 2 (gaugeStress 1 g (electric Φ)) V ∧ IsYangMillsOn g (electric Φ) V

/-- **For a diagonal metric and a potential at rest**: the Ricci tensor is twice the stress, and one divergence is zero. -/
theorem electric_iff {f : Fin 4 → Coord 4 → ℝ} (hf : ∀ i, Static (f i)) (hΦ : Static Φ) {V : Set (Coord 4)} :
    IsElectric (diagExp sgn f) Φ V ↔ ∀ p ∈ V, (∀ k j, ricci (diagExp sgn f) k j p = 2 * load f Φ p k j) ∧ ∑ l, pd l.succ (flow f Φ l) p = 0 := by
  have h1 : ∀ p, (∀ k j, einsteinTensor (diagExp sgn f) k j p + 0 * diagExp sgn f p k j = 2 * gaugeStress 1 (diagExp sgn f) (electric Φ) p k j) ↔ ∀ k j, ricci (diagExp sgn f) k j p = 2 * load f Φ p k j := fun p => by
    have e : gaugeStress 1 (diagExp sgn f) (electric Φ) p = Matrix.of (load f Φ p) := by ext k j; exact light_stress (hΦ.pd_zero p) k j
    rw [e]
    exact einstein_iff_ricci (T := Matrix.of (load f Φ p)) (load_trace (hΦ.pd_zero p))
  constructor
  · rintro ⟨h, h'⟩ p hp
    exact ⟨(h1 p).1 (h p hp), (maxwell_iff hf hΦ).1 (h' p hp)⟩
  · intro h
    exact ⟨fun p hp => (h1 p).2 (h p hp).1, fun p hp => (maxwell_iff hf hΦ).2 (h p hp).2⟩

end RH.ShrinkingPair.StaticLight

end

#print axioms RH.ShrinkingPair.StaticLight.light_stress
#print axioms RH.ShrinkingPair.StaticLight.electric_iff
