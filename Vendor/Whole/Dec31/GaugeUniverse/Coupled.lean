import Vendor.Whole.Dec31.GaugeUniverse.Field

/-!
# The radiation of a closed universe is an `SU(2)` field: Yang–Mills on a metric that moves with it

`Friedmann.lean` has the closed universes with radiation `ρ₀/a⁴`; what radiates is not named there. Here it is a field.

* `gaugeStress e g A`: the stress tensor of an `SU(2)` potential on any metric, at the coupling `e`.
* **`stress_is_radiation`**: the stress of `breathing φ` is the tree's `radiation a 1 ρ₀` with `ρ₀ = 3/(2e²) · (φ'² + (φ² − 1)²)`, the energy of the ball in the double well. `energy_const`: it does not change.
* **`isGaugeUniverse_iff`**: Yang–Mills on the metric together with Einstein's equations with the field as the source are three ordinary equations, for `φ` and for `a`.
* **`gauge_of_universe`**, **`universe_of_gauge`**: a closed universe with radiation and a field with the energy `ρ₀ = 3E/(2e²)` solve the coupled equations, and every such solution is a universe with radiation.
* **`field_is_universe`**: the equation of the field is Friedmann's own, with `Λ = −3`, `K = −2` and the radiation `3(E − 1)`: the field is the scale factor of another universe.
* **`every_universe_has_a_field`**: so by the tree's `exists_turning_universe`, near every moment of every closed universe with radiation `ρ₀ ≥ 0`, at every coupling, there is a field that is its radiation.
* **`static_iff`**: the field at rest on top of the hill, `φ = 0`, holds up a universe at rest exactly if `Λ > 0` and `2Λκ = 3e²`. By `static_universe_iff_extremal` that is the extremal hole.
* **`pulse_*`**: `φ = √2/cosh(√2 t)` leaves the hill and comes back; it has the same energy, so it holds up the same universe.

**What is not here.** This is the classical field, with one function of the time. It says nothing of the quantum theory or of its gap. That the static universe is unstable is not proved. For `every_universe_has_a_field` the time is short.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GaugeUniverse

open scoped BigOperators Topology
open Filter Set RH.GravityLaw RH.GravityLaw.Calculus RH.GravityLaw.Friedmann

variable {φ a : ℝ → ℝ} {p : Coord 4} {I : Set ℝ}

/-- The stress tensor of an `SU(2)` potential on the metric `g`: `e^{−2} ∑_i (F^i_{μα} F^i_{νβ} g^{αβ} − ¼ g_{μν} F²)`. -/
def gaugeStress (e : ℝ) (g : MetricField 4) (A : Triplet) (p : Coord 4) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun μ ν => 1 / e ^ 2 * (∑ α, ∑ β, inverseMetric g p α β * (∑ i, strength A i μ α p * strength A i ν β p) -
    1 / 4 * g p μ ν * ∑ α, ∑ β, ∑ γ, ∑ δ, inverseMetric g p α γ * inverseMetric g p β δ * ∑ i, strength A i α β p * strength A i γ δ p)

/-- The energy of the ball in the double well. -/
def energy (φ : ℝ → ℝ) (t : ℝ) : ℝ := deriv φ t ^ 2 + (φ t ^ 2 - 1) ^ 2

/-- **The stress of the field is the radiation of the universe.** -/
theorem stress_is_radiation (e : ℝ) (ha : a (p 0) ≠ 0) (h : DifferentiableAt ℝ φ (p 0)) :
    gaugeStress e (flrw a 1) (breathing φ) p = radiation a 1 (3 / (2 * e ^ 2) * energy φ (p 0)) p := by
  have n := chart_ne p
  have g : ∀ μ α ν β, ∑ i, strength (breathing φ) i μ α p * strength (breathing φ) i ν β p =
      size (deriv φ (p 0)) ((φ (p 0) ^ 2 - 1) / chart 1 p) μ α * size (deriv φ (p 0)) ((φ (p 0) ^ 2 - 1) / chart 1 p) ν β * if pick μ α = pick ν β then 1 / chart 1 p ^ 2 else 0 := fun μ α ν β => by
    rw [← frame_orth _ _ (pick_ne μ α) (pick_ne ν β) p, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [strength_breathing h, strength_breathing h]; ring
  have o : ∀ f : Fin 4 → Fin 4 → ℝ, ∑ α, ∑ β, inverseMetric (flrw a 1) p α β * f α β = -(1 / a (p 0) ^ 2) * f 0 0 + chart 1 p ^ 2 / a (p 0) ^ 2 * (f 1 1 + f 2 2 + f 3 3) := fun f => by
    simp only [inverseMetric_flrw ha n, Fin.sum_univ_four]; simp; ring
  have o2 : ∀ f : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ, ∑ α, ∑ β, ∑ γ, ∑ δ, inverseMetric (flrw a 1) p α γ * inverseMetric (flrw a 1) p β δ * f α β γ δ =
      ∑ α, ∑ γ, inverseMetric (flrw a 1) p α γ * ∑ β, ∑ δ, inverseMetric (flrw a 1) p β δ * f α β γ δ := fun f => by
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun γ _ => ?_
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun δ _ => by ring
  ext μ ν
  rw [radiation_apply _ ha, gaugeStress, Matrix.of_apply, o2]
  simp only [o, g, flrw_apply, energy]
  generalize deriv φ (p 0) = E
  generalize φ (p 0) = f
  generalize a (p 0) = A at ha ⊢
  generalize chart 1 p = w at n ⊢
  by_cases he : e = 0
  · subst he; fin_cases μ <;> fin_cases ν <;> simp
  fin_cases μ <;> fin_cases ν <;> simp [size, pick] <;> field_simp <;> ring

/-! ## The energy is kept -/

theorem energy_hasDerivAt {t : ℝ} (h : ContDiffAt ℝ 2 φ t) : HasDerivAt (energy φ) (2 * deriv φ t * (deriv (deriv φ) t + 2 * φ t * (φ t ^ 2 - 1))) t := by
  have h1 : HasDerivAt φ (deriv φ t) t := (h.differentiableAt (by norm_num)).hasDerivAt
  have h2 : HasDerivAt (deriv φ) (deriv (deriv φ) t) t := ((contDiffAt_deriv h).differentiableAt (by norm_num)).hasDerivAt
  exact ((h2.fun_pow 2).fun_add (((h1.fun_pow 2).sub_const 1).fun_pow 2)).congr_deriv (by push_cast; ring)

/-- **The field keeps its energy**, so its radiation keeps its constant. -/
theorem energy_const (hI : IsOpen I) (hc : IsPreconnected I) (hφ : ContDiffOn ℝ 2 φ I) (h : ∀ t ∈ I, deriv (deriv φ) t = -2 * φ t * (φ t ^ 2 - 1)) {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I) :
    energy φ s = energy φ t := by
  have d : ∀ r ∈ I, HasDerivAt (energy φ) 0 r := fun r hr => (energy_hasDerivAt (hφ.contDiffAt (hI.mem_nhds hr))).congr_deriv (by rw [h r hr]; ring)
  exact hI.is_const_of_deriv_eq_zero hc (fun r hr => (d r hr).differentiableAt.differentiableWithinAt) (fun r hr => (d r hr).deriv) hs ht

/-! ## The coupled equations -/

/-- **A closed universe held up by an `SU(2)` field**: the Yang–Mills equations on the metric, and Einstein's equations with the stress of the field. -/
structure IsGaugeUniverse (Λ κ e : ℝ) (a φ : ℝ → ℝ) (I : Set ℝ) : Prop where
  scale : IsScale a I
  field : ContDiffOn ℝ 2 φ I
  yangMills : IsYangMillsOn (flrw a 1) (breathing φ) (slab I 1)
  einstein : EinsteinEquation (flrw a 1) Λ κ (gaugeStress e (flrw a 1) (breathing φ)) (slab I 1)

/-- **The coupled equations are three ordinary ones.** -/
theorem isGaugeUniverse_iff {Λ κ e : ℝ} : IsGaugeUniverse Λ κ e a φ I ↔ IsScale a I ∧ ContDiffOn ℝ 2 φ I ∧ ∀ t ∈ I, deriv (deriv φ) t = -2 * φ t * (φ t ^ 2 - 1) ∧
    Constraint Λ 1 (κ * (3 / (2 * e ^ 2) * energy φ t)) a t ∧ SecondOrder Λ 1 a t := by
  have key : ∀ (_ : IsScale a I) (_ : ContDiffOn ℝ 2 φ I), EinsteinEquation (flrw a 1) Λ κ (gaugeStress e (flrw a 1) (breathing φ)) (slab I 1) ↔
      ∀ t ∈ I, Constraint Λ 1 (κ * (3 / (2 * e ^ 2) * energy φ t)) a t ∧ SecondOrder Λ 1 a t := fun hs hf => by
    have at_p : ∀ p ∈ slab I 1, (∀ k j, einsteinTensor (flrw a 1) k j p + Λ * flrw a 1 p k j = κ * gaugeStress e (flrw a 1) (breathing φ) p k j) ↔
        Constraint Λ 1 (κ * (3 / (2 * e ^ 2) * energy φ (p 0))) a (p 0) ∧ SecondOrder Λ 1 a (p 0) := fun p hp => by
      rw [stress_is_radiation e (hs.ne_zero _ hp.1) ((hf.contDiffAt (hs.isOpen.mem_nhds hp.1)).differentiableAt (by norm_num))]
      exact einstein_at_iff (hs.at hp.1) (hs.ne_zero _ hp.1) hp.2
    exact ⟨fun h t ht => by simpa using (at_p _ (slab_origin ht 1)).1 (h _ (slab_origin ht 1)), fun h p hp => (at_p p hp).2 (h _ hp.1)⟩
  constructor
  · rintro ⟨hs, hf, hy, he⟩
    exact ⟨hs, hf, fun t ht => ⟨(yangMills_iff hs.isOpen hs.ne_zero hf).1 hy t ht, (key hs hf).1 he t ht⟩⟩
  · rintro ⟨hs, hf, h⟩
    exact ⟨hs, hf, (yangMills_iff hs.isOpen hs.ne_zero hf).2 fun t ht => (h t ht).1, (key hs hf).2 fun t ht => (h t ht).2⟩

/-- **A closed universe with radiation, and a field with that energy, solve Yang–Mills and Einstein together.** -/
theorem gauge_of_universe {Λ G ρ₀ e : ℝ} (h : IsUniverse Λ 1 G ρ₀ a I) (hf : ContDiffOn ℝ 2 φ I) (hy : ∀ t ∈ I, deriv (deriv φ) t = -2 * φ t * (φ t ^ 2 - 1))
    (hE : ∀ t ∈ I, 3 / (2 * e ^ 2) * energy φ t = ρ₀) : IsGaugeUniverse Λ (8 * Real.pi * G) e a φ I :=
  isGaugeUniverse_iff.2 ⟨h.scale, hf, fun t ht => ⟨hy t ht, by rw [hE t ht]; exact (isUniverse_iff.1 h).2 t ht⟩⟩

/-- **And every such solution is a universe with radiation**, whose constant is the energy of the field at any one moment. -/
theorem universe_of_gauge {Λ G e : ℝ} (hc : IsPreconnected I) (h : IsGaugeUniverse Λ (8 * Real.pi * G) e a φ I) {s : ℝ} (hs : s ∈ I) :
    IsUniverse Λ 1 G (3 / (2 * e ^ 2) * energy φ s) a I := by
  obtain ⟨h1, h2, h3⟩ := isGaugeUniverse_iff.1 h
  exact isUniverse_iff.2 ⟨h1, fun t ht => by rw [energy_const h1.isOpen hc h2 (fun r hr => (h3 r hr).1) hs ht]; exact (h3 t ht).2⟩

/-! ## The field is itself a universe -/

/-- **The field is the scale factor of another universe**: its equation and its energy are Friedmann's two equations at `Λ = −3`, `K = −2`, with the radiation `3(E − 1)`. -/
theorem field_is_universe (φ : ℝ → ℝ) (E t : ℝ) :
    (deriv (deriv φ) t = -2 * φ t * (φ t ^ 2 - 1) ↔ SecondOrder (-3) (-2) φ t) ∧ (energy φ t = E ↔ Constraint (-3) (-2) (3 * (E - 1)) φ t) := by
  unfold SecondOrder Constraint energy
  exact ⟨⟨fun h => by rw [h]; ring, fun h => by rw [h]; ring⟩, ⟨fun h => by rw [← h]; ring, fun h => by rw [h]; ring⟩⟩

/-- For every energy there is a field near a given moment. -/
theorem exists_field {E : ℝ} (hE : 0 ≤ E) (t₀ : ℝ) : ∃ φ : ℝ → ℝ, ∃ ε > 0, ContDiffOn ℝ 2 φ (Ioo (t₀ - ε) (t₀ + ε)) ∧
    ∀ t ∈ Ioo (t₀ - ε) (t₀ + ε), deriv (deriv φ) t = -2 * φ t * (φ t ^ 2 - 1) ∧ energy φ t = E := by
  have hr : radConst (1 / (8 * Real.pi)) (3 * (E - 1)) = 3 * (E - 1) := by unfold radConst; have := Real.pi_ne_zero; field_simp
  have hA : 0 < 1 + √E := by positivity
  have h0 : RH.SheetSwap.turning (-3) (-2) (radConst (1 / (8 * Real.pi)) (3 * (E - 1))) (1 + √E) = 0 := by
    rw [hr]; unfold RH.SheetSwap.turning; linear_combination (-3 : ℝ) * Real.sq_sqrt hE
  obtain ⟨ψ, ε, he, hU, -⟩ := exists_turning_universe hA h0
  obtain ⟨hs, hc⟩ := isUniverse_iff.1 hU
  have mem : ∀ t ∈ Ioo (t₀ - ε) (t₀ + ε), t - t₀ ∈ Ioo (-ε) ε := fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have s1 : deriv (fun t => ψ (t - t₀)) = fun t => deriv ψ (t - t₀) := funext fun t => deriv_comp_sub_const _ _ _
  have s2 : deriv (deriv fun t => ψ (t - t₀)) = fun t => deriv (deriv ψ) (t - t₀) := by rw [s1]; exact funext fun t => deriv_comp_sub_const _ _ _
  refine ⟨fun t => ψ (t - t₀), ε, he, hs.contDiff.comp (by fun_prop) mem, fun t ht => ?_⟩
  obtain ⟨c1, c2⟩ := hc _ (mem t ht)
  have f := field_is_universe ψ E (t - t₀)
  refine ⟨by rw [s2]; exact f.1.2 c2, ?_⟩
  have e : energy (fun t => ψ (t - t₀)) t = energy ψ (t - t₀) := by unfold energy; rw [s1]
  rw [e, f.2]
  rwa [show 8 * Real.pi * (1 / (8 * Real.pi)) * (3 * (E - 1)) = 3 * (E - 1) from hr] at c1

/-- **The radiation of every closed universe is an `SU(2)` field**: at every coupling `e ≠ 0`, near every moment. -/
theorem every_universe_has_a_field {Λ G ρ₀ e : ℝ} (h : IsUniverse Λ 1 G ρ₀ a I) (hρ : 0 ≤ ρ₀) (he : e ≠ 0) {t₀ : ℝ} (ht : t₀ ∈ I) :
    ∃ φ : ℝ → ℝ, ∃ ε > 0, IsGaugeUniverse Λ (8 * Real.pi * G) e a φ (Ioo (t₀ - ε) (t₀ + ε)) := by
  obtain ⟨φ, ε, hε, hf, hφ⟩ := exists_field (E := 2 * e ^ 2 * ρ₀ / 3) (by positivity) t₀
  obtain ⟨δ, hδ, hsub⟩ := Metric.isOpen_iff.1 h.scale.isOpen t₀ ht
  rw [Real.ball_eq_Ioo] at hsub
  have hm := min_le_left ε δ
  have hm' := min_le_right ε δ
  have i1 : Ioo (t₀ - min ε δ) (t₀ + min ε δ) ⊆ Ioo (t₀ - ε) (t₀ + ε) := Ioo_subset_Ioo (by linarith) (by linarith)
  have i2 : Ioo (t₀ - min ε δ) (t₀ + min ε δ) ⊆ I := (Ioo_subset_Ioo (by linarith) (by linarith)).trans hsub
  obtain ⟨h1, h2⟩ := isUniverse_iff.1 h
  exact ⟨φ, min ε δ, lt_min hε hδ, gauge_of_universe (isUniverse_iff.2 ⟨h1.mono isOpen_Ioo i2, fun t ht => h2 t (i2 ht)⟩) (hf.mono i1) (fun t ht => (hφ t (i1 ht)).1)
    fun t ht => by rw [(hφ t (i1 ht)).2]; field_simp⟩

/-! ## The field on top of the hill, and the universe at rest -/

theorem energy_rest (t : ℝ) : energy (fun _ => 0) t = 1 := by simp [energy]

/-- **A field at rest holds up a universe at rest** exactly if `Λ > 0` and `2 Λ κ = 3 e²`. -/
theorem static_iff {Λ κ e : ℝ} (he : e ≠ 0) : (∃ c : ℝ, c ≠ 0 ∧ IsGaugeUniverse Λ κ e (fun _ => c) (fun _ => 0) univ) ↔ 0 < Λ ∧ 2 * Λ * κ = 3 * e ^ 2 := by
  have q : ∀ c : ℝ, c ≠ 0 → (IsGaugeUniverse Λ κ e (fun _ => c) (fun _ => 0) univ ↔
      EinsteinEquation (flrw (fun _ => c) 1) Λ κ (radiation (fun _ => c) 1 (3 / (2 * e ^ 2))) (slab univ 1)) := fun c hc => by
    rw [einstein_iff (isScale_const hc), isGaugeUniverse_iff]
    simp only [energy_rest, mul_one]
    exact ⟨fun h t ht => (h.2.2 t ht).2, fun h => ⟨isScale_const hc, contDiffOn_const, fun t ht => ⟨by simp, h t ht⟩⟩⟩
  rw [exists_congr fun c => and_congr_right (q c), exists_static_iff]
  have e2 : e ^ 2 ≠ 0 := pow_ne_zero 2 he
  have r : (3 * (1 : ℝ)) ^ 2 = 4 * Λ * (κ * (3 / (2 * e ^ 2))) ↔ 2 * Λ * κ = 3 * e ^ 2 := by
    constructor
    · intro h; field_simp at h; linarith
    · intro h; field_simp; linarith
  rw [r]
  constructor
  · rintro ⟨h1, h2 | h2⟩
    · exact ⟨by simpa using h2, h1⟩
    · exact absurd h2.2.1 one_ne_zero
  · rintro ⟨h1, h2⟩; exact ⟨h2, Or.inl (by simpa using h1)⟩

/-- The pulse: the field that leaves the top of the hill and comes back. -/
def pulse (t : ℝ) : ℝ := √2 / Real.cosh (√2 * t)

theorem pulse_hasDerivAt (t : ℝ) : HasDerivAt pulse (-2 * Real.sinh (√2 * t) / Real.cosh (√2 * t) ^ 2) t := by
  have n := (Real.cosh_pos (√2 * t)).ne'
  have d := ((hasDerivAt_id' t).const_mul √2).cosh
  refine ((hasDerivAt_const t √2).fun_div d n).congr_deriv ?_
  have s := Real.mul_self_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  congr 1; linear_combination -Real.sinh (√2 * t) * s

theorem pulse_equation (t : ℝ) : deriv (deriv pulse) t = -2 * pulse t * (pulse t ^ 2 - 1) := by
  have n := (Real.cosh_pos (√2 * t)).ne'
  have d := (hasDerivAt_id' t).const_mul √2
  have s : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have c := Real.cosh_sq (√2 * t)
  rw [show deriv pulse = fun t => -2 * Real.sinh (√2 * t) / Real.cosh (√2 * t) ^ 2 from funext fun t => (pulse_hasDerivAt t).deriv,
    ((d.sinh.const_mul (-2)).fun_div (d.cosh.fun_pow 2) (pow_ne_zero 2 n)).deriv, pulse]
  field_simp
  push_cast
  ring_nf
  have s3 : √2 ^ 3 = 2 * √2 := by linear_combination √2 * s
  have sh : Real.sinh (√2 * t) ^ 2 = Real.cosh (√2 * t) ^ 2 - 1 := by linarith
  simp only [s3, sh, s]
  ring

/-- **The pulse has the energy of the field at rest**: two fields, one radiation. -/
theorem pulse_energy (t : ℝ) : energy pulse t = 1 := by
  have n := (Real.cosh_pos (√2 * t)).ne'
  have s : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have c := Real.cosh_sq (√2 * t)
  have sh : Real.sinh (√2 * t) ^ 2 = Real.cosh (√2 * t) ^ 2 - 1 := by linarith
  rw [energy, (pulse_hasDerivAt t).deriv, pulse, div_pow, div_pow, s, mul_pow, sh]
  field_simp
  ring

theorem contDiff_pulse {m : WithTop ℕ∞} : ContDiff ℝ m pulse :=
  contDiff_const.div (Real.contDiff_cosh.comp (contDiff_const.mul contDiff_id)) fun t => (Real.cosh_pos _).ne'

/-- **The universe cannot tell the pulse from the field at rest**: whatever universe one of them holds up, the other holds up too. -/
theorem pulse_same_universe {Λ κ e : ℝ} : IsGaugeUniverse Λ κ e a pulse I ↔ IsGaugeUniverse Λ κ e a (fun _ => 0) I := by
  rw [isGaugeUniverse_iff, isGaugeUniverse_iff]
  simp only [pulse_energy, energy_rest]
  exact ⟨fun h => ⟨h.1, contDiffOn_const, fun t ht => ⟨by simp, (h.2.2 t ht).2⟩⟩, fun h => ⟨h.1, contDiff_pulse.contDiffOn, fun t ht => ⟨pulse_equation t, (h.2.2 t ht).2⟩⟩⟩

end RH.GaugeUniverse
