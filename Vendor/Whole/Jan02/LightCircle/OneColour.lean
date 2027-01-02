import Vendor.Whole.Dec31.GaugeUniverse.Coupled

/-!
# Light as one colour of the gauge field, on any metric

What `Dictionary.lean` needs of light in general. The same definitions and lemmas, word for word, are at the head of `Jan01/ShrinkingPair/TurningCharge.lean` (the hole that turns
and has a charge, join 1118), in the namespace `RH.ShrinkingPair.TurningCharge`.

* `one A`: light with the potential `A`, in the first of the three colours; `curl`: its field.
* `stress_one`, `raised_one`, `maxwell_one`: its stress and its equations on any metric.
* `IsLit g Λ A V`: Einstein's equations with `Λ` and with light as their source, and light's own, on `V`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.LightCircle

open Filter Topology Matrix RH.GravityLaw RH.GravityLaw.Calculus RH.GaugeUniverse

/-- Light with the potential `A`, in the first of three colours. -/
def one (A : Fin 4 → Coord 4 → ℝ) : Triplet := fun i μ => if i = 0 then A μ else fun _ => 0

/-- The field of a potential. -/
def curl (A : Fin 4 → Coord 4 → ℝ) (p : Coord 4) : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun μ ν => coordPartial μ (A ν) p - coordPartial ν (A μ) p

theorem strength_one (A : Fin 4 → Coord 4 → ℝ) (i : Fin 3) (μ ν : Fin 4) (p : Coord 4) : strength (one A) i μ ν p = if i = 0 then curl A p μ ν else 0 := by
  have c : cross (fun a => one A a μ p) (fun a => one A a ν p) i = 0 := by fin_cases i <;> simp [cross, one]
  rw [strength, c, add_zero]
  by_cases h : i = 0
  · simp [one, curl, h]
  · simp [one, h]

/-- The stress of light on any metric. -/
theorem stress_one (g : MetricField 4) (A : Fin 4 → Coord 4 → ℝ) (p : Coord 4) (μ ν : Fin 4) : gaugeStress 1 g (one A) p μ ν =
    (curl A p * inverseMetric g p * (curl A p)ᵀ) μ ν - 1 / 4 * g p μ ν * ∑ α, ∑ γ, inverseMetric g p α γ * (curl A p * inverseMetric g p * (curl A p)ᵀ) α γ := by
  have e1 : ∀ a b c d : Fin 4, ∑ i : Fin 3, strength (one A) i a b p * strength (one A) i c d p = curl A p a b * curl A p c d := fun a b c d => by
    simp only [strength_one, Fin.sum_univ_three]; simp
  have e2 : ∀ m n : Fin 4, ∑ α, ∑ β, inverseMetric g p α β * (curl A p m α * curl A p n β) = (curl A p * inverseMetric g p * (curl A p)ᵀ) m n := fun m n => by
    rw [Matrix.mul_apply, Finset.sum_comm]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [Matrix.mul_apply, Finset.sum_mul]
    exact Finset.sum_congr rfl fun α _ => by rw [Matrix.transpose_apply]; ring
  rw [gaugeStress, Matrix.of_apply]
  simp only [e1]
  rw [e2]
  have e3 : ∑ α, ∑ β, ∑ γ, ∑ δ, inverseMetric g p α γ * inverseMetric g p β δ * (curl A p α β * curl A p γ δ) = ∑ α, ∑ γ, inverseMetric g p α γ * (curl A p * inverseMetric g p * (curl A p)ᵀ) α γ := by
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun γ _ => ?_
    rw [← e2, Finset.mul_sum]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun δ _ => by ring
  rw [e3]; ring

theorem raised_one (g : MetricField 4) (A : Fin 4 → Coord 4 → ℝ) (i : Fin 3) (μ ν : Fin 4) (p : Coord 4) :
    raised g (one A) i μ ν p = if i = 0 then √|(g p).det| * (inverseMetric g p * curl A p * (inverseMetric g p)ᵀ) μ ν else 0 := by
  rw [raised]
  simp only [strength_one]
  split_ifs with h
  · congr 1
    rw [Matrix.mul_apply, Finset.sum_comm]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [Matrix.mul_apply, Finset.sum_mul]
    exact Finset.sum_congr rfl fun α _ => by rw [Matrix.transpose_apply]; ring
  · simp

/-- **Light's own equations on any metric**: what flows out of each place is nothing. -/
theorem maxwell_one {g : MetricField 4} {A : Fin 4 → Coord 4 → ℝ} {V : Set (Coord 4)}
    (h : ∀ p ∈ V, ∀ ν, ∑ μ, coordPartial μ (fun q => √|(g q).det| * (inverseMetric g q * curl A q * (inverseMetric g q)ᵀ) μ ν) p = 0) : IsYangMillsOn g (one A) V := by
  intro p hp i ν
  have hc : ∀ μ, cross (fun a => one A a μ p) (fun a => raised g (one A) a μ ν p) i = 0 := fun μ => by
    fin_cases i <;> simp [cross, one, raised_one]
  simp only [hc, add_zero]
  by_cases hi : i = 0
  · subst hi
    refine (Finset.sum_congr rfl fun μ _ => ?_).trans (h p hp ν)
    congr 1
    funext q
    rw [raised_one, if_pos rfl]
  · refine Finset.sum_eq_zero fun μ _ => ?_
    have : raised g (one A) i μ ν = fun _ => 0 := funext fun q => by rw [raised_one, if_neg hi]
    rw [this, coordPartial_const]

/-- **Einstein's equations with `Λ` and with light as their source, and light's own**, on `V`. -/
def IsLit (g : MetricField 4) (Λ : ℝ) (A : Fin 4 → Coord 4 → ℝ) (V : Set (Coord 4)) : Prop := EinsteinEquation g Λ 2 (gaugeStress 1 g (one A)) V ∧ IsYangMillsOn g (one A) V

end RH.LightCircle

end
