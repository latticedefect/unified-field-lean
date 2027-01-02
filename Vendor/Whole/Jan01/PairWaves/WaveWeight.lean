import Vendor.Whole.Jan01.PairWaves.EnergyLoss
import Vendor.Whole.Dec31.ExactRipple.ExactRipple
import Vendor.Whole.Dec24.GravityLaw.Identities.Bianchi
import Vendor.Whole.Dec30.WaysJoins.LongWaveLoad

/-!
# The energy of the wave is what it bends space by

`EnergyLoss.lean` counts what the two bodies lose. That count rests on two things, and both are in Einstein's exact equations.

* **`stress_in_field`**: for every metric and every symmetric stress the covariant divergence is the plain one, with the change of the volume, less `½ T^{ab} ∂_j g_{ab}`. So a stress that is kept loses energy at the rate `−½ T^{ab} ∂_t g_{ab}`: this is the law that `given` uses.
* **`wave_weighs`**: a plane wave of any strength, `a² (e^{2w} dx² + e^{−2w} dy²)`, is a solution of the vacuum equations exactly when its ground `a² (dx² + dy²)`, with the wave taken away, solves them with a stream of light along it of the energy `(32π)⁻¹ lam(∂h)`, `h = 2w` the wave. At every instant, with no mean and no small number.
* **`crossing_arrives`**: and that is what the pair's wave has: far away `R²` times `(32π)⁻¹ lam(∂_t H)` tends to the `(2π)⁻¹ lam` of `given_sky`. So what crosses the sky is counted with the weight by which a strong wave bends its ground.
* **`lattice_weight`**: in the mean, `8π` times it is `⅛ (h·h̄) ω²`, the number that `RH.WaysJoins.mean_ground` has for a long wave on the lattice, from Regge's equation at the second order.

**What was there.** `RH.ExactRipple.ricci_rosen` and the ripples that become light, for one family of waves in the limit of short ones; `RH.GravityLaw.Identities.covDiv`, `source_conserved`; the load of a long wave on the lattice.

**What it teaches.** A wave of gravity has no stress of its own in Einstein's equations. It is the ground that has to bend as if light went by, and the light has just the energy that the bodies lost.

**Triviality check.** Known: Rosen's metric focuses by `a'' = −w'² a`, and Isaacson's stress is the mean. The work is in putting the three constants side by side.
-/

set_option autoImplicit false

noncomputable section

namespace RH.PairWaves

open Filter Topology MeasureTheory Set RH.GravityLaw RH.GravityLaw.Linearised RH.GravityLaw.Covariance RH.GravityLaw.Identities RH.ExactRipple
open scoped Matrix
attribute [-instance] Classical.decEq Classical.propDecidable

/-! ## 1. A stress in a field that changes -/

section field
variable {n : ℕ} {g : MetricField n} {V : Set (Coord n)} {p : Coord n}

theorem partial_symm (hV : IsOpen V) (hg : IsMetricOn g V) (hp : p ∈ V) (i a b : Fin n) : coordPartial i (fun q => g q a b) p = coordPartial i (fun q => g q b a) p := by
  have e : (fun q => g q a b) =ᶠ[𝓝 p] fun q => g q b a := eventually_of_mem (hV.mem_nhds hp) fun q hq => (hg.symm q hq).apply b a
  rw [coordPartial, coordPartial, e.fderiv_eq]

/-- **What a stress gives to a field that changes**: exact, in every metric. -/
theorem stress_in_field (hV : IsOpen V) (hg : IsMetricOn g V) (hp : p ∈ V) {T : MetricField n} (hT : DiffM T p) (hs : (T p).IsSymm) (j : Fin n) :
    covDiv g T j p = ∑ i, coordPartial i (fun q => ((g q)⁻¹ * T q) i j) p + ∑ i, ∑ s, christoffel g i i s p * ((g p)⁻¹ * T p) s j
      - (1 / 2) * ∑ a, ∑ b, ((g p)⁻¹ * T p * (g p)⁻¹) a b * coordPartial j (fun q => g q a b) p := by
  have open1 : mixedDiv g (fun q => (g q)⁻¹ * T q) j p = ∑ i, coordPartial i (fun q => ((g q)⁻¹ * T q) i j) p + ∑ i, ∑ s, christoffel g i i s p * ((g p)⁻¹ * T p) s j - ∑ i, ∑ s, ((g p)⁻¹ * T p) i s * christoffel g s i j p := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]; rfl
  rw [covDiv_eq_mixedDiv hV hg hp hT, open1]
  congr 1
  set S := (g p)⁻¹ * T p * (g p)⁻¹ with hS
  have sg' : ((g p)⁻¹)ᵀ = (g p)⁻¹ := by rw [Matrix.transpose_nonsing_inv, (hg.symm p hp).eq]
  have sS : ∀ a b, S a b = S b a := fun a b => by
    have : Sᵀ = S := by rw [hS, Matrix.transpose_mul, Matrix.transpose_mul, sg', hs.eq, Matrix.mul_assoc]
    exact (congrFun (congrFun this b) a)
  have one : ∀ i, ∑ s, ((g p)⁻¹ * T p) i s * christoffel g s i j p = (1 / 2) * ∑ l, S i l * (coordPartial i (fun q => g q j l) p + coordPartial j (fun q => g q i l) p - coordPartial l (fun q => g q i j) p) := fun i => by
    simp only [christoffel, inverseMetric, hS, Matrix.mul_apply (M := (g p)⁻¹ * T p), Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun s _ => by ring
  simp only [one, ← Finset.mul_sum]
  congr 1
  have sw : ∑ i, ∑ l, S i l * coordPartial i (fun q => g q j l) p = ∑ i, ∑ l, S i l * coordPartial l (fun q => g q i j) p := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i _ => by rw [sS, partial_symm hV hg hp i j l]
  simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [sw]; ring
end field

/-! ## 2. A wave of any strength -/

/-- One side of the wave: the ground `a`, stretched by the wave. -/
def crest (s : ℝ) (a w : ℝ → ℝ) (u : ℝ) : ℝ := a u * Real.exp (s * w u)
def crest₁ (s : ℝ) (a a₁ w w₁ : ℝ → ℝ) (u : ℝ) : ℝ := (a₁ u + a u * (s * w₁ u)) * Real.exp (s * w u)

section strong
variable {a a₁ a₂ w w₁ w₂ : ℝ → ℝ}

theorem crest_d (s : ℝ) {u : ℝ} (h : HasDerivAt a (a₁ u) u) (hw : HasDerivAt w (w₁ u) u) : HasDerivAt (crest s a w) (crest₁ s a a₁ w w₁ u) u :=
  (h.fun_mul (hw.const_mul s).exp).congr_deriv (by rw [crest₁]; ring)

theorem crest₁_d (s : ℝ) {u : ℝ} (h : HasDerivAt a (a₁ u) u) (h₁ : HasDerivAt a₁ (a₂ u) u) (hw : HasDerivAt w (w₁ u) u) (hw₁ : HasDerivAt w₁ (w₂ u) u) :
    HasDerivAt (crest₁ s a a₁ w w₁) ((a₂ u + 2 * a₁ u * (s * w₁ u) + a u * (s * w₂ u) + a u * (s * w₁ u) ^ 2) * Real.exp (s * w u)) u :=
  ((h₁.fun_add (h.fun_mul (hw₁.const_mul s))).fun_mul (hw.const_mul s).exp).congr_deriv (by ring)

/-- **The curvature of a wave of any strength**: what its ground bends, against the square of the wave's slope. -/
theorem ricci_strong {I : Set ℝ} (hI : IsOpen I) (h : ∀ u ∈ I, HasDerivAt a (a₁ u) u) (h₁ : ∀ u ∈ I, HasDerivAt a₁ (a₂ u) u) (hw : ∀ u ∈ I, HasDerivAt w (w₁ u) u) (hw₁ : ∀ u ∈ I, HasDerivAt w₁ (w₂ u) u) (h0 : ∀ u ∈ I, a u ≠ 0)
    {p : Coord 4} (hp : p 0 ∈ I) (k j : Fin 4) : ricci (rosen (crest 1 a w) (crest (-1) a w)) k j p = if k = 0 ∧ j = 0 then -2 * (a₂ (p 0) / a (p 0) + w₁ (p 0) ^ 2) else 0 := by
  have e := fun s : ℝ => Real.exp_ne_zero (s * w (p 0))
  have ev : ∀ s : ℝ, ∀ᶠ u in 𝓝 (p 0), HasDerivAt (crest s a w) (crest₁ s a a₁ w w₁ u) u := fun s => eventually_of_mem (hI.mem_nhds hp) fun u hu => crest_d s (h u hu) (hw u hu)
  rw [ricci_rosen (ev 1) (ev (-1)) (crest₁_d 1 (h _ hp) (h₁ _ hp) (hw _ hp) (hw₁ _ hp)) (crest₁_d (-1) (h _ hp) (h₁ _ hp) (hw _ hp) (hw₁ _ hp)) (mul_ne_zero (h0 _ hp) (e 1)) (mul_ne_zero (h0 _ hp) (e (-1)))]
  congr 1
  have q := fun X s : ℝ => mul_div_mul_right X (a (p 0)) (e s)
  have a0 := h0 _ hp
  rw [crest, crest, q, q]
  field_simp; ring

theorem lam_mul (c : ℝ) (n : Coord 3) (M : Fin 3 → Fin 3 → ℝ) : lam n (fun i j => c * M i j) = c ^ 2 * lam n M := by simp only [lam, Fin.sum_univ_three]; ring

/-- The third axis. -/
def axis3 : Coord 3 := ![0, 0, 1]

theorem lam_axis : lam axis3 half1 = 2 := by simp [lam, axis3, half1, Fin.sum_univ_three]; norm_num

/-- **The energy of a wave for each unit of area**, from its rate of change `M`. -/
def weight (n : Coord 3) (M : Fin 3 → Fin 3 → ℝ) : ℝ := (32 * Real.pi)⁻¹ * lam n M

/-- **A wave bends its ground as a stream of light with the wave's energy does.** The wave stretches one side by `e^w` and the other by `e^{−w}`, so `h = 2w` in the shape `+`. The vacuum equations for the wave are Einstein's equations for the ground without it, with the energy `weight` in a stream along it. -/
theorem wave_weighs {I : Set ℝ} (hI : IsOpen I) (h : ∀ u ∈ I, HasDerivAt a (a₁ u) u) (h₁ : ∀ u ∈ I, HasDerivAt a₁ (a₂ u) u) (hw : ∀ u ∈ I, HasDerivAt w (w₁ u) u) (hw₁ : ∀ u ∈ I, HasDerivAt w₁ (w₂ u) u) (h0 : ∀ u ∈ I, a u ≠ 0) :
    IsVacuum (rosen (crest 1 a w) (crest (-1) a w)) {p | p 0 ∈ I} ↔ EinsteinEquation (rosen a a) 0 (8 * Real.pi) (fun p => stream (weight axis3 fun i j => 2 * w₁ (p 0) * half1 i j) p) {p | p 0 ∈ I} := by
  have pi0 := Real.pi_pos.ne'
  have ground : ∀ p : Coord 4, p 0 ∈ I → ∀ k j, ricci (rosen a a) k j p = if k = 0 ∧ j = 0 then -(a₂ (p 0) / a (p 0) + a₂ (p 0) / a (p 0)) else 0 := fun p hp =>
    ricci_rosen (eventually_of_mem (hI.mem_nhds hp) h) (eventually_of_mem (hI.mem_nhds hp) h) (h₁ _ hp) (h₁ _ hp) (h0 _ hp) (h0 _ hp)
  have wt : ∀ u, 8 * Real.pi * weight axis3 (fun i j => 2 * w₁ u * half1 i j) = 2 * w₁ u ^ 2 := fun u => by rw [weight, lam_mul, lam_axis]; field_simp; ring
  constructor
  · intro hv p hp k j
    have v := hv p hp 0 0
    rw [ricci_strong hI h h₁ hw hw₁ h0 hp, if_pos ⟨rfl, rfl⟩] at v
    have b : a₂ (p 0) / a (p 0) = -w₁ (p 0) ^ 2 := by linarith
    rw [einstein_stream (h0 _ hp) (h0 _ hp) (ground p hp), one_mul]
    simp only [stream, mul_ite, mul_zero, wt, b]
    congr 1; ring
  · intro hE p hp k j
    have v := hE p hp 0 0
    rw [einstein_stream (h0 _ hp) (h0 _ hp) (ground p hp), one_mul] at v
    simp only [stream, and_self, if_true, wt] at v
    rw [ricci_strong hI h h₁ hw hw₁ h0 hp]
    split_ifs
    · linarith
    · rfl
end strong

/-! ## 3. The pair's wave has this energy -/

section far
variable {T : MetricField 4}

/-- **What crosses a unit of area far away, times the square of the distance**, tends to what `given_sky` adds up. -/
theorem crossing_arrives (hT : Stress T) {n : Coord 3} (hn : Unit3 n) (t : ℝ) :
    Tendsto (fun R : ℝ => R ^ 2 * weight n fun i j => coordPartial 0 (fun q => sent T q i.succ j.succ) (ev (t + R) (R • n))) atTop (𝓝 ((2 * Real.pi)⁻¹ * lam n fun i j => signal T n t i.succ j.succ)) := by
  have l : ∀ i j : Fin 3, Tendsto (fun R : ℝ => R * coordPartial 0 (fun q => sent T q i.succ j.succ) (ev (t + R) (R • n))) atTop (𝓝 (4 * signal T n t i.succ j.succ)) := fun i j => by
    refine ((far_field ((hT.src i.succ j.succ).d 0) hn t).const_mul 4).congr fun R => ?_
    rw [sent_d hT]; ring
  have c : Continuous fun M : Fin 3 → Fin 3 → ℝ => lam n M := by unfold lam; fun_prop
  have h := (c.tendsto _).comp (tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => l i j)
  have h2 := h.const_mul (32 * Real.pi)⁻¹
  rw [lam_mul] at h2
  have e : (32 * Real.pi)⁻¹ * (4 ^ 2 * lam n fun i j => signal T n t i.succ j.succ) = (2 * Real.pi)⁻¹ * lam n fun i j => signal T n t i.succ j.succ := by rw [mul_inv, mul_inv]; ring
  rw [e] at h2
  refine h2.congr fun R => ?_
  show (32 * Real.pi)⁻¹ * lam n (fun i j => R * coordPartial 0 (fun q => sent T q i.succ j.succ) (ev (t + R) (R • n))) = _
  rw [lam_mul, weight]; ring
end far

/-! ## 4. The same number on the lattice -/

/-- What turns twice in a turn has no mean. -/
theorem beat_mean {ω : ℝ} (hω : 0 < ω) (A B C : ℝ) : ω / (2 * Real.pi) * ∫ t in (0 : ℝ)..2 * Real.pi / ω, (A + B * Real.cos (2 * ω * t) + C * Real.sin (2 * ω * t)) = A := by
  have hl : ∀ t, HasDerivAt (fun t : ℝ => 2 * ω * t) (2 * ω) t := fun t => by simpa using (hasDerivAt_id t).const_mul (2 * ω)
  have d : ∀ t : ℝ, HasDerivAt (fun t => A * t + B * (Real.sin (2 * ω * t) / (2 * ω)) + C * (-Real.cos (2 * ω * t) / (2 * ω))) (A + B * Real.cos (2 * ω * t) + C * Real.sin (2 * ω * t)) t := fun t => by
    refine (((((hasDerivAt_id t).const_mul A).fun_add (((hl t).sin.div_const (2 * ω)).const_mul B))).fun_add (((hl t).cos.fun_neg.div_const (2 * ω)).const_mul C)).congr_deriv ?_
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => d t) (Continuous.intervalIntegrable (by fun_prop) _ _)]
  have f1 : 2 * ω * (2 * Real.pi / ω) = (2 : ℕ) * (2 * Real.pi) := by push_cast; field_simp
  have s1 : Real.sin (2 * ω * (2 * Real.pi / ω)) = 0 := by rw [f1]; simpa using Real.sin_nat_mul_two_pi_sub 0 2
  have c1 : Real.cos (2 * ω * (2 * Real.pi / ω)) = 1 := by rw [f1, Real.cos_nat_mul_two_pi]
  have pi0 := Real.pi_pos.ne'
  rw [s1, c1]; simp only [mul_zero, Real.sin_zero, Real.cos_zero, zero_div, add_zero, zero_add]; field_simp; ring

/-- **The weight of a wave in the mean is the lattice's**: for the real wave `Re(h e^{−iωt})`, `8π (32π)⁻¹ Σ (∂_t h_ab)²` is in the mean `⅛ (h·h̄) ω²`, the number that carries a long wave on the lattice (`RH.WaysJoins.mean_ground`). -/
theorem lattice_weight (h : Fin 4 → Fin 4 → ℂ) {ω : ℝ} (hω : 0 < ω) :
    ω / (2 * Real.pi) * ∫ t in (0 : ℝ)..2 * Real.pi / ω, 8 * Real.pi * ((32 * Real.pi)⁻¹ * ∑ a, ∑ b, deriv (fun t : ℝ => (h a b * Complex.exp (-(ω * t : ℝ) * Complex.I)).re) t ^ 2) =
      (RH.WaysJoins.pair4 h (fun a b => (starRingEnd ℂ) (h a b)) / 8).re * ω ^ 2 := by
  have pi0 := Real.pi_pos.ne'
  have f : ∀ a b, (fun t : ℝ => (h a b * Complex.exp (-(ω * t : ℝ) * Complex.I)).re) = fun t => (h a b).re * Real.cos (ω * t) + (h a b).im * Real.sin (ω * t) := fun a b => funext fun t => by
    rw [show (-((ω * t : ℝ) : ℂ) * Complex.I) = ((-(ω * t) : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.mul_re, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Real.cos_neg, Real.sin_neg]; ring
  have hl : ∀ t, HasDerivAt (fun t : ℝ => ω * t) ω t := fun t => by simpa using (hasDerivAt_id t).const_mul ω
  have d : ∀ a b t, deriv (fun t : ℝ => (h a b * Complex.exp (-(ω * t : ℝ) * Complex.I)).re) t = ω * (-(h a b).re * Real.sin (ω * t) + (h a b).im * Real.cos (ω * t)) := fun a b t => by
    rw [f]; exact ((((hl t).cos.const_mul _).fun_add ((hl t).sin.const_mul _)).deriv).trans (by ring)
  have e : ∀ t, 8 * Real.pi * ((32 * Real.pi)⁻¹ * ∑ a, ∑ b, deriv (fun t : ℝ => (h a b * Complex.exp (-(ω * t : ℝ) * Complex.I)).re) t ^ 2) =
      (∑ a, ∑ b, ω ^ 2 / 8 * ((h a b).re ^ 2 + (h a b).im ^ 2)) + (∑ a, ∑ b, ω ^ 2 / 8 * ((h a b).im ^ 2 - (h a b).re ^ 2)) * Real.cos (2 * ω * t) + (∑ a, ∑ b, -(ω ^ 2 / 4 * ((h a b).re * (h a b).im))) * Real.sin (2 * ω * t) := fun t => by
    have c2 : Real.cos (2 * ω * t) = Real.cos (ω * t) ^ 2 - Real.sin (ω * t) ^ 2 := by rw [show 2 * ω * t = 2 * (ω * t) by ring, Real.cos_two_mul']
    have s2 : Real.sin (2 * ω * t) = 2 * Real.sin (ω * t) * Real.cos (ω * t) := by rw [show 2 * ω * t = 2 * (ω * t) by ring, Real.sin_two_mul]
    have one := Real.sin_sq_add_cos_sq (ω * t)
    simp only [d, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [c2, s2]; field_simp
    linear_combination (128 * ((h a b).re ^ 2 + (h a b).im ^ 2)) * one
  simp only [e]
  rw [beat_mean hω, RH.WaysJoins.pair4]
  simp only [Complex.mul_conj, ← Complex.ofReal_sum]
  rw [show (8 : ℂ) = ((8 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_div, Complex.ofReal_re, Finset.sum_div, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_div, Finset.sum_mul]
  exact Finset.sum_congr rfl fun b _ => by rw [Complex.normSq_apply]; ring

end RH.PairWaves

end

#print axioms RH.PairWaves.stress_in_field
#print axioms RH.PairWaves.wave_weighs
#print axioms RH.PairWaves.crossing_arrives
#print axioms RH.PairWaves.lattice_weight
