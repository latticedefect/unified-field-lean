import Vendor.Whole.Dec24.GravityLaw.Linearised.Variation

/-!
# Gauge invariance of the linearised equations

A field of the form `h_{ab} = ∂_a ξ_b + ∂_b ξ_a` is the Lie derivative of the flat metric along `ξ`; its first-order Ricci
tensor vanishes, and so does its first-order Riemann tensor.

On the proof path: the polarisations of a gravitational wave are counted modulo these fields.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.Linearised

open scoped BigOperators Topology Matrix
open Filter Calculus

variable {n : ℕ}

/-- The pure gauge field `∂_a ξ_b + ∂_b ξ_a` of a covector field `ξ`. -/
def symGrad (ξ : Coord n → Coord n) : MetricField n :=
  fun q => Matrix.of fun a b => coordPartial a (fun x => ξ x b) q + coordPartial b (fun x => ξ x a) q

theorem symGrad_isSymm (ξ : Coord n → Coord n) (q : Coord n) : (symGrad ξ q).IsSymm := by
  ext a b; simp [symGrad, add_comm]

/-- The Lie derivative of a constant metric `E` along the vector field `ξ` is the pure gauge field of the covector field
`ξ_b = E_{cb} ξ^c`. -/
theorem lieMetric_const {E : Matrix (Fin n) (Fin n) ℝ} (hE : E.IsSymm) {ξ : Coord n → Coord n} {p : Coord n}
    (hξ : ∀ a, DifferentiableAt ℝ (fun q => ξ q a) p) (a b : Fin n) :
    lieMetric (fun _ => E) ξ a b p = symGrad (fun q c => ∑ d, E d c * ξ q d) p a b := by
  have h : ∀ i c, coordPartial i (fun q => ∑ d, E d c * ξ q d) p =
      ∑ d, E d c * coordPartial i (fun q => ξ q d) p := by
    intro i c
    rw [coordPartial_sum (F := fun d q => E d c * ξ q d) Finset.univ fun d _ => (hξ d).const_mul _]
    exact Finset.sum_congr rfl fun d _ => coordPartial_const_mul _ _ _ _
  simp only [lieMetric, symGrad, Matrix.of_apply, h, coordPartial_const, mul_zero, zero_add, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun d _ => by rw [hE.apply d a]

section Third

variable {ξ : Coord n → Coord n} {p : Coord n}

/-- The third derivative `∂_a ∂_b ∂_c ξ_d`. -/
def third (ξ : Coord n → Coord n) (a b c d : Fin n) (p : Coord n) : ℝ :=
  coordPartial a (coordPartial b (coordPartial c fun q => ξ q d)) p

theorem third_swap_left (hξ : ∀ a, ContDiffAt ℝ 3 (fun q => ξ q a) p) (a b c d : Fin n) :
    third ξ a b c d p = third ξ b a c d p :=
  coordPartial_comm (contDiffAt_coordPartial (hξ d) (by norm_num) c) a b

theorem third_swap_right (hξ : ∀ a, ContDiffAt ℝ 3 (fun q => ξ q a) p) (a b c d : Fin n) :
    third ξ a b c d p = third ξ a c b d p := by
  refine coordPartial_congr ?_ a
  exact ((hξ d).eventually (by simp)).mono fun q hq => coordPartial_comm (hq.of_le (by norm_num)) b c

theorem contDiffAt_symGrad (hξ : ∀ a, ContDiffAt ℝ 3 (fun q => ξ q a) p) (a b : Fin n) :
    ContDiffAt ℝ 2 (fun q => symGrad ξ q a b) p :=
  (contDiffAt_coordPartial (hξ b) (by norm_num) a).add (contDiffAt_coordPartial (hξ a) (by norm_num) b)

theorem coordPartial_two_symGrad (hξ : ∀ a, ContDiffAt ℝ 3 (fun q => ξ q a) p) (a k b j : Fin n) :
    coordPartial a (coordPartial k fun q => symGrad ξ q b j) p = third ξ a k b j p + third ξ a k j b p := by
  have hc : ∀ b j, ContDiffAt ℝ 2 (coordPartial b fun q => ξ q j) p := fun b j =>
    contDiffAt_coordPartial (hξ j) (by norm_num) b
  have e : coordPartial k (fun q => symGrad ξ q b j) =ᶠ[𝓝 p] fun q =>
      coordPartial k (coordPartial b fun q => ξ q j) q + coordPartial k (coordPartial j fun q => ξ q b) q := by
    filter_upwards [eventually_differentiableAt (hc b j), eventually_differentiableAt (hc j b)] with q h1 h2
    exact coordPartial_add h1 h2 k
  rw [coordPartial_congr e, coordPartial_add (differentiableAt_coordPartial (hc b j) k)
    (differentiableAt_coordPartial (hc j b) k)]
  rfl

/-- **Gauge invariance**: the first-order Ricci tensor of `∂_a ξ_b + ∂_b ξ_a` vanishes. -/
theorem linRicci_symGrad {E : Matrix (Fin n) (Fin n) ℝ} (hE : E.IsSymm)
    (hξ : ∀ a, ContDiffAt ℝ 3 (fun q => ξ q a) p) (k j : Fin n) : linRicci E (symGrad ξ) k j p = 0 := by
  have hEi : ∀ a b, E⁻¹ a b = E⁻¹ b a := fun a b => (hE.inv).apply b a
  have h1 : linRicci E (symGrad ξ) k j p =
      (1 / 2 : ℝ) * (∑ a, ∑ b, E⁻¹ a b * third ξ k j a b p - ∑ a, ∑ b, E⁻¹ a b * third ξ k j b a p) := by
    rw [linRicci, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [coordPartial_two_symGrad hξ]
    rw [third_swap_right hξ a k b j, third_swap_right hξ a j b k, third_swap_right hξ a j k b,
      third_swap_left hξ a k j b, third_swap_right hξ k a j b]
    ring
  rw [h1, Finset.sum_comm (f := fun a b => E⁻¹ a b * third ξ k j b a p)]
  simp only [hEi, sub_self, mul_zero]

/-- The first-order Riemann tensor of a pure gauge field vanishes:
`∂_b∂_c h_{ad} + ∂_a∂_d h_{bc} − ∂_a∂_c h_{bd} − ∂_b∂_d h_{ac} = 0`. -/
theorem linRiemann_symGrad (hξ : ∀ a, ContDiffAt ℝ 3 (fun q => ξ q a) p) (a b c d : Fin n) :
    coordPartial b (coordPartial c fun q => symGrad ξ q a d) p +
      coordPartial a (coordPartial d fun q => symGrad ξ q b c) p -
      coordPartial a (coordPartial c fun q => symGrad ξ q b d) p -
      coordPartial b (coordPartial d fun q => symGrad ξ q a c) p = 0 := by
  simp only [coordPartial_two_symGrad hξ]
  rw [third_swap_right hξ b c a d, third_swap_left hξ b a c d, third_swap_right hξ a b c d,
    third_swap_right hξ b c d a, third_swap_right hξ a d b c, third_swap_left hξ a b d c,
    third_swap_right hξ b a d c, third_swap_right hξ a d c b]
  ring

/-- The derivative at `ε = 0` of the Ricci tensor of `E + ε (∂ξ + (∂ξ)ᵀ)` is zero. -/
theorem hasDerivAt_ricci_symGrad {E : Matrix (Fin n) (Fin n) ℝ} (hd : E.det ≠ 0) (hE : E.IsSymm)
    (hξ : ∀ a, ContDiffAt ℝ 3 (fun q => ξ q a) p) (k j : Fin n) :
    HasDerivAt (fun ε => ricci (perturb E (symGrad ξ) ε) k j p) 0 0 := by
  have := hasDerivAt_ricci hd hE (symGrad_isSymm ξ) (contDiffAt_symGrad hξ) k j
  rwa [linRicci_symGrad hE hξ] at this

end Third

/-- The first-order Ricci tensor is additive in the field. -/
theorem linRicci_add (E : Matrix (Fin n) (Fin n) ℝ) {h h' : MetricField n} {p : Coord n}
    (hh : ∀ a b, ContDiffAt ℝ 2 (fun q => h q a b) p) (hh' : ∀ a b, ContDiffAt ℝ 2 (fun q => h' q a b) p)
    (k j : Fin n) : linRicci E (fun q => h q + h' q) k j p = linRicci E h k j p + linRicci E h' k j p := by
  have e : ∀ a i b j, coordPartial a (coordPartial i fun q => (h q + h' q) b j) p =
      coordPartial a (coordPartial i fun q => h q b j) p + coordPartial a (coordPartial i fun q => h' q b j) p := by
    intro a i b j
    have e1 : coordPartial i (fun q => (h q + h' q) b j) =ᶠ[𝓝 p] fun q =>
        coordPartial i (fun q => h q b j) q + coordPartial i (fun q => h' q b j) q := by
      filter_upwards [eventually_differentiableAt (hh b j), eventually_differentiableAt (hh' b j)] with q h1 h2
      exact coordPartial_add h1 h2 i
    rw [coordPartial_congr e1, coordPartial_add (differentiableAt_coordPartial (hh b j) i)
      (differentiableAt_coordPartial (hh' b j) i)]
  simp only [linRicci, e, ← mul_add, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring

/-- Two fields that differ by a gauge transformation have the same first-order Ricci tensor. -/
theorem linRicci_add_symGrad {E : Matrix (Fin n) (Fin n) ℝ} (hE : E.IsSymm) {h : MetricField n}
    {ξ : Coord n → Coord n} {p : Coord n} (hh : ∀ a b, ContDiffAt ℝ 2 (fun q => h q a b) p)
    (hξ : ∀ a, ContDiffAt ℝ 3 (fun q => ξ q a) p) (k j : Fin n) :
    linRicci E (fun q => h q + symGrad ξ q) k j p = linRicci E h k j p := by
  rw [linRicci_add E hh (contDiffAt_symGrad hξ), linRicci_symGrad hE hξ, add_zero]

/-- **Gauge invariance, for the flat metric and its Lie derivative along a vector field.** -/
theorem hasDerivAt_ricci_lieMetric [NeZero n] {ξ : Coord n → Coord n} {p : Coord n}
    (hξ : ∀ q a, ContDiffAt ℝ 3 (fun q => ξ q a) q) (k j : Fin n) :
    HasDerivAt (fun ε : ℝ => ricci
      (fun q => minkowski n q + ε • Matrix.of fun a b => lieMetric (minkowski n) ξ a b q) k j p) 0 0 := by
  have e : (fun q => Matrix.of fun a b => lieMetric (minkowski n) ξ a b q) =
      symGrad fun q c => ∑ d, eta n d c * ξ q d := by
    funext q; ext a b
    exact lieMetric_const eta_isSymm (fun a => (hξ q a).differentiableAt (by norm_num)) a b
  have := hasDerivAt_ricci_symGrad (E := eta n) (ξ := fun q c => ∑ d, eta n d c * ξ q d) (p := p) eta_det_ne eta_isSymm
    (fun a => ContDiffAt.sum fun d _ => contDiffAt_const.mul (hξ p d)) k j
  rw [← e] at this
  exact this

end RH.GravityLaw.Linearised
