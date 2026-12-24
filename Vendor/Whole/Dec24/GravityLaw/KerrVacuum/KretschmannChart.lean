import Vendor.Whole.Dec24.GravityLaw.KerrVacuum.BoyerLindquist
import Vendor.Whole.Dec24.GravityLaw.KerrVacuum.KerrKretschmann

/-!
# The Kretschmann scalar does not depend on the coordinates

Under a `C³` change of coordinates the Kretschmann scalar is the same function (`kretschmann_pullback`), so Kerr's is
`48 M² (r⁶ - 15 r⁴a²cos²θ + 15 r²a⁴cos⁴θ - a⁶cos⁶θ)/Σ⁶` in Boyer–Lindquist coordinates too (`kretschmann_kerrBL`), and
Schwarzschild's is `48 M²/r⁶` (`kretschmann_schwarzschild`) at every point of its chart.

On the proof path: the invariant is a statement about the record's metric `RH.QueensKerr.kerr`, not about the chart it is computed in.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.KerrVacuum

open RH.GravityLaw.Calculus RH.GravityLaw.Covariance Filter Real
open scoped Topology Matrix

variable {n : ℕ}

theorem swapPairs (F : Fin n → Fin n → Fin n → Fin n → ℝ) :
    ∑ a, ∑ b, ∑ c, ∑ d, F a b c d = ∑ b, ∑ d, ∑ a, ∑ c, F a b c d := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  have : ∀ a, ∑ c, ∑ d, F a b c d = ∑ d, ∑ c, F a b c d := fun a => Finset.sum_comm
  simp only [this]
  exact Finset.sum_comm

variable {φ : Coord n → Coord n} {U V : Set (Coord n)} {g : MetricField n} {p : Coord n}

/-- **The Kretschmann scalar is an invariant.** -/
theorem kretschmann_pullback (hφ : IsLocalChange φ U V) (hg : IsMetricOn g V) (hp : p ∈ U)
    (ha : ∀ a b, (g (φ p) * riemPlane g (φ p) a b)ᵀ = -(g (φ p) * riemPlane g (φ p) a b)) :
    kretschmann (pullback φ g) p = kretschmann g (φ p) := by
  have hq := hφ.mapsTo hp
  have hu := hφ.isUnit hp
  have hg' := hg.pullback hφ
  set J := jacobian φ p with hJ
  let X : Fin n → Fin n → Matrix (Fin n) (Fin n) ℝ := fun i j => ∑ a, ∑ b, (J a i * J b j) • riemPlane g (φ p) a b
  have hX : ∀ i j, J * riemPlane (pullback φ g) p i j = X i j * J := fun i j => jac_mul_riemM hφ hg hp i j
  have hP : ∀ i j, riemPlane (pullback φ g) p i j = J⁻¹ * (X i j * J) := fun i j => by
    rw [← hX, Matrix.nonsing_inv_mul_cancel_left _ _ hu]
  have hXa : ∀ i j, (g (φ p) * X i j)ᵀ = -(g (φ p) * X i j) := fun i j => by
    simp only [X, Finset.mul_sum, Matrix.mul_smul, Matrix.transpose_sum, Matrix.transpose_smul, ha, smul_neg,
      Finset.sum_neg_distrib]
  have ha' : ∀ i j, (pullback φ g p * riemPlane (pullback φ g) p i j)ᵀ =
      -(pullback φ g p * riemPlane (pullback φ g) p i j) := fun i j => by
    have e : pullback φ g p * riemPlane (pullback φ g) p i j = Jᵀ * (g (φ p) * X i j) * J := by
      change Jᵀ * g (φ p) * J * _ = _
      rw [Matrix.mul_assoc, hX]; simp only [Matrix.mul_assoc]
    rw [e, Matrix.transpose_mul, Matrix.transpose_mul, hXa, Matrix.transpose_transpose]
    simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
  let T : Fin n → Fin n → Fin n → Fin n → ℝ := fun a b c d => (riemPlane g (φ p) a b * riemPlane g (φ p) c d).trace
  have tr1 : ∀ i j i' j', (riemPlane (pullback φ g) p i j * riemPlane (pullback φ g) p i' j').trace =
      (X i j * X i' j').trace := fun i j i' j' => by
    rw [hP, hP, Matrix.mul_assoc, Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
    rw [Matrix.mul_nonsing_inv_cancel_left _ _ hu, Matrix.mul_nonsing_inv _ hu, Matrix.mul_one]
  have tr2 : ∀ i j i' j', (X i j * X i' j').trace =
      ∑ b, ∑ d, (J b j * J d j') * ∑ a, ∑ c, (J a i * J c i') * T a b c d := fun i j i' j' => by
    rw [Matrix.trace_mul_comm]
    simp only [X, Finset.sum_mul, Finset.mul_sum, Matrix.trace_sum, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
    rw [swapPairs]
    exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun a _ =>
      Finset.sum_congr rfl fun c _ => by
        change _ = _ * (_ * (riemPlane g (φ p) a b * riemPlane g (φ p) c d).trace)
        rw [Matrix.trace_mul_comm (riemPlane g (φ p) a b)]; ring
  rw [kretschmann_eq_trace (hg'.symm p hp) (hg'.nondeg p hp) ha', kretschmann_eq_trace (hg.symm _ hq) (hg.nondeg _ hq) ha]
  congr 1
  have C := fun Y : Fin n → Fin n → ℝ => contract_congr (E := ℝ) (g (φ p)) hu Y
  simp only [smul_eq_mul] at C
  change ∑ i, ∑ j, ∑ i', ∑ j', (Jᵀ * g (φ p) * J)⁻¹ i i' * (Jᵀ * g (φ p) * J)⁻¹ j j' *
    (riemPlane (pullback φ g) p i j * riemPlane (pullback φ g) p i' j').trace = _
  simp only [tr1, tr2]
  set H := (Jᵀ * g (φ p) * J)⁻¹
  have s1 : ∀ i, ∑ j, ∑ i', ∑ j', H i i' * H j j' * ∑ b, ∑ d, (J b j * J d j') * ∑ a, ∑ c, (J a i * J c i') * T a b c d =
      ∑ i', ∑ b, ∑ d, (g (φ p))⁻¹ b d * (H i i' * ∑ a, ∑ c, (J a i * J c i') * T a b c d) := fun i => by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i' _ => ?_
    rw [← C fun b d => H i i' * ∑ a, ∑ c, (J a i * J c i') * T a b c d]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun j' _ => ?_
    rw [mul_comm (H i i'), mul_assoc, Finset.mul_sum (a := H i i')]
    congr 1
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun d _ => by ring
  simp only [s1]
  rw [swap22]
  have s2 : ∀ b d, ∑ i, ∑ i', (g (φ p))⁻¹ b d * (H i i' * ∑ a, ∑ c, (J a i * J c i') * T a b c d) =
      ∑ a, ∑ c, (g (φ p))⁻¹ a c * (g (φ p))⁻¹ b d * T a b c d := fun b d => by
    simp only [← Finset.mul_sum]
    rw [C fun a c => T a b c d]
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => by ring
  simp only [s2]
  exact (swapPairs fun a b c d => (g (φ p))⁻¹ a c * (g (φ p))⁻¹ b d * T a b c d).symm

theorem kretschmann_congr {g h : MetricField n} (e : g =ᶠ[𝓝 p] h) : kretschmann g p = kretschmann h p := by
  simp only [kretschmann, inverseMetric, e.eq_of_nhds, riemann_congr e]

/-- **Kerr's Kretschmann scalar in Boyer–Lindquist coordinates.** -/
theorem kretschmann_kerrBL (M a : ℝ) {p : Coord 4} (hp : p ∈ Horizon.kerrDomain M a) :
    kretschmann (kerrBL M a) p = 48 * M ^ 2 *
      (p 1 ^ 6 - 15 * p 1 ^ 4 * a ^ 2 * cos (p 2) ^ 2 + 15 * p 1 ^ 2 * a ^ 4 * cos (p 2) ^ 4 - a ^ 6 * cos (p 2) ^ 6) /
        (p 1 ^ 2 + a ^ 2 * cos (p 2) ^ 2) ^ 6 := by
  have hφ := cosChart_isLocalChange M a
  have hg : IsMetricOn (kerrCos M a) (ansatzDomain a (kerrH M)) := kerrAnsatz_isMetricOn (contDiff_const.mul contDiff_id) a
  have e : kerrBL M a =ᶠ[𝓝 p] pullback cosChart (kerrCos M a) :=
    eventually_of_mem ((isOpen_kerrDomain M a).mem_nhds hp) fun q hq => kerrBL_eq_pullback M a hq.2.2
  rw [kretschmann_congr e, kretschmann_pullback hφ hg hp (riemPlane_anti_kerr M a (hφ.mapsTo hp)),
    kretschmann_kerr M a (hφ.mapsTo hp)]
  rfl

/-- **Schwarzschild's Kretschmann scalar is `48 M²/r⁶`.** -/
theorem kretschmann_schwarzschild (M : ℝ) {p : Coord 4} (hp : p ∈ schwarzschildDomain M) :
    kretschmann (schwarzschild M) p = 48 * M ^ 2 / p 1 ^ 6 := by
  have hr := hp.1
  have e : schwarzschild M =ᶠ[𝓝 p] kerrBL M 0 :=
    eventually_of_mem ((isOpen_schwarzschildDomain M).mem_nhds hp) fun q hq => (kerrBL_zero M hq.1).symm
  rw [kretschmann_congr e, kretschmann_kerrBL M 0 (schwarzschildDomain_subset hp)]
  field_simp
  ring

end RH.GravityLaw.KerrVacuum
