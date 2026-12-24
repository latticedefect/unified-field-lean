import Vendor.Whole.Dec24.GravityLaw.Calculus
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Geodesics of a metric field: the momentum form and the conserved quantities

`IsGeodesicAt` and `IsGeodesicOn` are the equation of `RH.GravityLaw.IsGeodesic` at one parameter and on a set of parameters
(`isGeodesic_iff`). Where the metric is symmetric, differentiable and nondegenerate, a twice differentiable curve is a geodesic at `t`
exactly when its momentum `p_l = g_{lk} γ̇^k` satisfies `ṗ_l = ½ ∂_l g_{ij} γ̇^i γ̇^j` (`isGeodesicAt_iff_momentum`). Along a geodesic the
contraction of the momentum with a Killing field is constant (`charge_const`), and so is `g(γ̇, γ̇)` (`speed_const`).

On the proof path: the orbits of the rotating hole are found from these equations, with no Christoffel symbol computed.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.KerrGeodesic

open Matrix Filter Topology RH.GravityLaw.Calculus
open scoped BigOperators

variable {n : ℕ}

/-- The velocity `γ̇`. -/
def vel (γ : ℝ → Coord n) (t : ℝ) : Coord n := fun i => deriv (fun u => γ u i) t

/-- The coordinate acceleration `γ̈`. -/
def acc (γ : ℝ → Coord n) (t : ℝ) : Coord n := fun i => deriv (fun u => vel γ u i) t

/-- The geodesic equation at the parameter `t`: the equation of `IsGeodesic` there. -/
def IsGeodesicAt (g : MetricField n) (γ : ℝ → Coord n) (t : ℝ) : Prop :=
  ∀ k : Fin n, deriv (fun u => deriv (fun v => γ v k) u) t +
    ∑ i, ∑ j, christoffel g k i j (γ t) * deriv (fun v => γ v i) t * deriv (fun v => γ v j) t = 0

/-- The geodesic equation at every parameter of `S`. -/
def IsGeodesicOn (g : MetricField n) (γ : ℝ → Coord n) (S : Set ℝ) : Prop := ∀ t ∈ S, IsGeodesicAt g γ t

/-- A geodesic of the folder's definition is one on all of `ℝ`. -/
theorem isGeodesic_iff (g : MetricField n) (γ : ℝ → Coord n) : IsGeodesic g γ ↔ IsGeodesicOn g γ Set.univ :=
  ⟨fun h t _ => h t, fun h t => h t trivial⟩

/-- The curve and its velocity are differentiable at `t`. -/
def TwiceDiffAt (γ : ℝ → Coord n) (t : ℝ) : Prop :=
  (∀ i, DifferentiableAt ℝ (fun u => γ u i) t) ∧ ∀ i, DifferentiableAt ℝ (fun u => vel γ u i) t

/-- The momentum `p_l = g_{lk} γ̇^k`. -/
def mom (g : MetricField n) (γ : ℝ → Coord n) (t : ℝ) : Coord n := g (γ t) *ᵥ vel γ t

/-- The contraction `ξ^l g_{lk} γ̇^k` of the momentum with a vector field. -/
def charge (g : MetricField n) (ξ : Coord n → Coord n) (γ : ℝ → Coord n) (t : ℝ) : ℝ := ξ (γ t) ⬝ᵥ mom g γ t

/-- The metric is symmetric everywhere, and differentiable and nondegenerate at `p`. -/
structure RegularAt (g : MetricField n) (p : Coord n) : Prop where
  symm : ∀ q, (g q).IsSymm
  det : (g p).det ≠ 0
  diff : ∀ i j, DifferentiableAt ℝ (fun q => g q i j) p

/-- The derivative of a function along a curve. -/
theorem hasDerivAt_along {f : Coord n → ℝ} {γ : ℝ → Coord n} {t : ℝ} (hf : DifferentiableAt ℝ f (γ t))
    (hγ : ∀ i, DifferentiableAt ℝ (fun u => γ u i) t) :
    HasDerivAt (fun u => f (γ u)) (∑ i, coordPartial i f (γ t) * vel γ t i) t := by
  have h1 : HasDerivAt γ (vel γ t) t := hasDerivAt_pi.2 fun i => (hγ i).hasDerivAt
  refine (hf.hasFDerivAt.comp_hasDerivAt t h1).congr_deriv ?_
  conv_lhs => rw [pi_eq_sum_univ' (vel γ t)]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, smul_eq_mul, mul_comm]
  rfl

/-- The partials of `q ↦ g_q(v, v)`. -/
theorem coordPartial_quad {g : MetricField n} {p : Coord n} (hd : ∀ i j, DifferentiableAt ℝ (fun q => g q i j) p)
    (v : Coord n) (l : Fin n) :
    coordPartial l (fun q => quad g q v) p = ∑ i, ∑ j, coordPartial l (fun q => g q i j) p * v i * v j := by
  have e : (fun q => quad g q v) = fun q => ∑ i, ∑ j, v i * v j * g q i j := by
    funext q
    simp only [quad, dotProduct, mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [e, coordPartial_sum _ fun i _ => DifferentiableAt.fun_sum fun j _ => (hd i j).const_mul _]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [coordPartial_sum _ fun j _ => (hd i j).const_mul _]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [coordPartial_const_mul]; ring

/-- Lowering the index of the Christoffel symbols. -/
theorem lower_christoffel {g : MetricField n} {p : Coord n} (hd : (g p).det ≠ 0) (l i j : Fin n) :
    ∑ k, g p l k * christoffel g k i j p = (1 / 2 : ℝ) *
      (coordPartial i (fun q => g q j l) p + coordPartial j (fun q => g q i l) p - coordPartial l (fun q => g q i j) p) := by
  set F : Fin n → ℝ := fun m =>
    coordPartial i (fun q => g q j m) p + coordPartial j (fun q => g q i m) p - coordPartial m (fun q => g q i j) p with hF
  have h1 : (fun k => christoffel g k i j p) = (1 / 2 : ℝ) • ((g p)⁻¹ *ᵥ F) := by
    funext k; simp [christoffel, inverseMetric, mulVec, dotProduct, hF]
  have h2 : g p *ᵥ (fun k => christoffel g k i j p) = (1 / 2 : ℝ) • F := by
    rw [h1, mulVec_smul, mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hd), one_mulVec]
  exact congrFun h2 l

section Momentum

variable {g : MetricField n} {γ : ℝ → Coord n} {t : ℝ}

/-- The derivative of the momentum along any curve. -/
theorem hasDerivAt_mom (hg : RegularAt g (γ t)) (h : TwiceDiffAt γ t) (l : Fin n) :
    HasDerivAt (fun u => mom g γ u l)
      (∑ i, ∑ j, coordPartial i (fun q => g q l j) (γ t) * vel γ t i * vel γ t j + (g (γ t) *ᵥ acc γ t) l) t := by
  have h1 : HasDerivAt (fun u => ∑ k, g (γ u) l k * vel γ u k)
      (∑ k, ((∑ i, coordPartial i (fun q => g q l k) (γ t) * vel γ t i) * vel γ t k + g (γ t) l k * acc γ t k)) t :=
    HasDerivAt.fun_sum fun k _ => (hasDerivAt_along (hg.diff l k) h.1).mul (h.2 k).hasDerivAt
  refine h1.congr_deriv ?_
  rw [Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_mul _ _ _

/-- **The geodesic equation in momentum form**: `ṗ_l = ½ ∂_l g_{ij} γ̇^i γ̇^j`. -/
theorem isGeodesicAt_iff_momentum (hg : RegularAt g (γ t)) (h : TwiceDiffAt γ t) :
    IsGeodesicAt g γ t ↔
      ∀ l, HasDerivAt (fun u => mom g γ u l) (1 / 2 * coordPartial l (fun q => quad g q (vel γ t)) (γ t)) t := by
  set v := vel γ t with hv
  set p := γ t with hp
  set G : Coord n := fun k => acc γ t k + ∑ i, ∑ j, christoffel g k i j p * v i * v j with hG
  have h0 : IsGeodesicAt g γ t ↔ G = 0 := ⟨fun H => funext H, fun H k => congrFun H k⟩
  have h1 : G = 0 ↔ g p *ᵥ G = 0 := by
    refine ⟨fun H => by rw [H, mulVec_zero], fun H => ?_⟩
    have := congrArg ((g p)⁻¹ *ᵥ ·) H
    simpa [mulVec_mulVec, nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hg.det)] using this
  have h2 : ∀ l, (g p *ᵥ G) l = (∑ i, ∑ j, coordPartial i (fun q => g q l j) p * v i * v j + (g p *ᵥ acc γ t) l) -
      1 / 2 * coordPartial l (fun q => quad g q v) p := by
    intro l
    have e1 : (g p *ᵥ G) l = (g p *ᵥ acc γ t) l + ∑ i, ∑ j, (∑ k, g p l k * christoffel g k i j p) * v i * v j := by
      simp only [hG, mulVec, dotProduct, mul_add, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
    have hsy : ∀ i j m, coordPartial i (fun q => g q j m) p = coordPartial i (fun q => g q m j) p := fun i j m => by
      congr 1; funext q; exact (hg.symm q).apply m j
    have e2 : ∑ i, ∑ j, coordPartial j (fun q => g q i l) p * v i * v j =
        ∑ i, ∑ j, coordPartial i (fun q => g q l j) p * v i * v j := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hsy i j l]; ring
    have e3 : ∑ i, ∑ j, coordPartial i (fun q => g q j l) p * v i * v j =
        ∑ i, ∑ j, coordPartial i (fun q => g q l j) p * v i * v j :=
      Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hsy i j l]
    have e4 : ∑ i, ∑ j, (∑ k, g p l k * christoffel g k i j p) * v i * v j = 1 / 2 *
        (∑ i, ∑ j, coordPartial i (fun q => g q j l) p * v i * v j +
          ∑ i, ∑ j, coordPartial j (fun q => g q i l) p * v i * v j -
          ∑ i, ∑ j, coordPartial l (fun q => g q i j) p * v i * v j) := by
      simp only [lower_christoffel hg.det, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [e1, e4, e2, e3, coordPartial_quad hg.diff]
    ring
  rw [h0, h1, funext_iff]
  refine forall_congr' fun l => ?_
  rw [h2 l, Pi.zero_apply, sub_eq_zero]
  have h3 := hasDerivAt_mom hg h l
  exact ⟨fun H => h3.congr_deriv H, fun H => h3.unique H⟩

/-- **Along a geodesic the charge of a Killing field has zero derivative.** -/
theorem hasDerivAt_charge {ξ : Coord n → Coord n} (hg : RegularAt g (γ t)) (h : TwiceDiffAt γ t) (hγ : IsGeodesicAt g γ t)
    (hξ : ∀ k, DifferentiableAt ℝ (fun q => ξ q k) (γ t)) (hK : ∀ i j, lieMetric g ξ i j (γ t) = 0) :
    HasDerivAt (charge g ξ γ) 0 t := by
  have hm := (isGeodesicAt_iff_momentum hg h).1 hγ
  have h1 : HasDerivAt (fun u => ∑ l, ξ (γ u) l * mom g γ u l)
      (∑ l, ((∑ i, coordPartial i (fun q => ξ q l) (γ t) * vel γ t i) * mom g γ t l +
        ξ (γ t) l * (1 / 2 * coordPartial l (fun q => quad g q (vel γ t)) (γ t)))) t :=
    HasDerivAt.fun_sum fun l _ => (hasDerivAt_along (hξ l) h.1).mul (hm l)
  refine h1.congr_deriv ?_
  set v := vel γ t
  set p := γ t
  have hz : ∑ i, ∑ j, lieMetric g ξ i j p * v i * v j = 0 := by simp [hK]
  have e1 : ∑ i, ∑ j, (∑ k, ξ p k * coordPartial k (fun q => g q i j) p) * v i * v j =
      ∑ l, ξ p l * coordPartial l (fun q => quad g q v) p := by
    simp only [coordPartial_quad hg.diff, Finset.mul_sum, Finset.sum_mul]
    calc _ = ∑ i, ∑ k, ∑ j, ξ p k * coordPartial k (fun q => g q i j) p * v i * v j :=
          Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = ∑ k, ∑ i, ∑ j, ξ p k * coordPartial k (fun q => g q i j) p * v i * v j := Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have e2 : ∑ i, ∑ j, (∑ k, g p k j * coordPartial i (fun q => ξ q k) p) * v i * v j =
      ∑ l, (∑ i, coordPartial i (fun q => ξ q l) p * v i) * mom g γ t l := by
    simp only [mom, mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul]
    calc _ = ∑ i, ∑ k, ∑ j, g p k j * coordPartial i (fun q => ξ q k) p * v i * v j :=
          Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = ∑ k, ∑ i, ∑ j, g p k j * coordPartial i (fun q => ξ q k) p * v i * v j := Finset.sum_comm
      _ = ∑ k, ∑ j, ∑ i, g p k j * coordPartial i (fun q => ξ q k) p * v i * v j :=
          Finset.sum_congr rfl fun k _ => Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have e3 : ∑ i, ∑ j, (∑ k, g p i k * coordPartial j (fun q => ξ q k) p) * v i * v j =
      ∑ i, ∑ j, (∑ k, g p k j * coordPartial i (fun q => ξ q k) p) * v i * v j := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have : ∑ k, g p j k * coordPartial i (fun q => ξ q k) p = ∑ k, g p k j * coordPartial i (fun q => ξ q k) p :=
      Finset.sum_congr rfl fun k _ => by rw [(hg.symm p).apply k j]
    rw [this]; ring
  have e4 : ∑ i, ∑ j, lieMetric g ξ i j p * v i * v j =
      ∑ i, ∑ j, (∑ k, ξ p k * coordPartial k (fun q => g q i j) p) * v i * v j +
      ∑ i, ∑ j, (∑ k, g p k j * coordPartial i (fun q => ξ q k) p) * v i * v j +
      ∑ i, ∑ j, (∑ k, g p i k * coordPartial j (fun q => ξ q k) p) * v i * v j := by
    simp only [lieMetric, Finset.sum_add_distrib, add_mul]
  rw [e4, e3, e2, e1] at hz
  rw [Finset.sum_add_distrib]
  have e5 : ∑ l, ξ p l * (1 / 2 * coordPartial l (fun q => quad g q v) p) =
      1 / 2 * ∑ l, ξ p l * coordPartial l (fun q => quad g q v) p := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ => by ring
  rw [e5]; linarith

/-- **Along a geodesic `g(γ̇, γ̇)` has zero derivative.** -/
theorem hasDerivAt_speed (hg : RegularAt g (γ t)) (h : TwiceDiffAt γ t) (hγ : IsGeodesicAt g γ t) :
    HasDerivAt (fun u => quad g (γ u) (vel γ u)) 0 t := by
  have hm := (isGeodesicAt_iff_momentum hg h).1 hγ
  have h1 : HasDerivAt (fun u => ∑ l, vel γ u l * mom g γ u l)
      (∑ l, (acc γ t l * mom g γ t l + vel γ t l * (1 / 2 * coordPartial l (fun q => quad g q (vel γ t)) (γ t)))) t :=
    HasDerivAt.fun_sum fun l _ => (h.2 l).hasDerivAt.mul (hm l)
  refine h1.congr_deriv ?_
  set v := vel γ t
  set p := γ t
  have k1 : ∀ l, _ = _ := fun l => (hasDerivAt_mom hg h l).unique (hm l)
  have k2 : ∑ l, v l * coordPartial l (fun q => quad g q v) p =
      ∑ l, v l * ∑ i, ∑ j, coordPartial i (fun q => g q l j) p * v i * v j := by
    simp only [coordPartial_quad hg.diff, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun j _ => by ring
  have k3 : ∑ l, acc γ t l * mom g γ t l = ∑ l, v l * (g p *ᵥ acc γ t) l := by
    have := dotProduct_mulVec v (g p) (acc γ t)
    have h2 : v ᵥ* g p = g p *ᵥ v := by rw [← mulVec_transpose, (hg.symm p).eq]
    rw [h2, dotProduct_comm (g p *ᵥ v)] at this
    exact this.symm
  have k4 : ∑ l, v l * (g p *ᵥ acc γ t) l = ∑ l, v l * (1 / 2 * coordPartial l (fun q => quad g q v) p) -
      ∑ l, v l * ∑ i, ∑ j, coordPartial i (fun q => g q l j) p * v i * v j := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← k1 l]; ring
  have k5 : ∑ l, v l * (1 / 2 * coordPartial l (fun q => quad g q v) p) =
      1 / 2 * ∑ l, v l * coordPartial l (fun q => quad g q v) p := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ => by ring
  rw [Finset.sum_add_distrib, k3, k4, k5, ← k2]; ring

end Momentum

/-- A function with zero derivative on an open interval is constant there. -/
theorem const_of_hasDerivAt {f : ℝ → ℝ} {S : Set ℝ} (hS : IsOpen S) (hc : IsPreconnected S)
    (h : ∀ t ∈ S, HasDerivAt f 0 t) {s t : ℝ} (hs : s ∈ S) (ht : t ∈ S) : f s = f t :=
  hS.is_const_of_deriv_eq_zero hc (fun u hu => (h u hu).differentiableAt.differentiableWithinAt)
    (fun u hu => (h u hu).deriv) hs ht

section Constants

variable {g : MetricField n} {γ : ℝ → Coord n} {S : Set ℝ}

/-- **The charge of a Killing field is constant along a geodesic.** -/
theorem charge_const {ξ : Coord n → Coord n} {U : Set (Coord n)} (hS : IsOpen S) (hc : IsPreconnected S)
    (hU : ∀ t ∈ S, γ t ∈ U) (hg : ∀ p ∈ U, RegularAt g p) (h : ∀ t ∈ S, TwiceDiffAt γ t) (hγ : IsGeodesicOn g γ S)
    (hξ : ∀ p ∈ U, ∀ k, DifferentiableAt ℝ (fun q => ξ q k) p) (hK : IsKilling g ξ U) {s t : ℝ} (hs : s ∈ S) (ht : t ∈ S) :
    charge g ξ γ s = charge g ξ γ t :=
  const_of_hasDerivAt hS hc (fun u hu => hasDerivAt_charge (hg _ (hU u hu)) (h u hu) (hγ u hu) (hξ _ (hU u hu))
    (hK _ (hU u hu))) hs ht

/-- **The norm of the velocity is constant along a geodesic.** -/
theorem speed_const {U : Set (Coord n)} (hS : IsOpen S) (hc : IsPreconnected S)
    (hU : ∀ t ∈ S, γ t ∈ U) (hg : ∀ p ∈ U, RegularAt g p) (h : ∀ t ∈ S, TwiceDiffAt γ t) (hγ : IsGeodesicOn g γ S)
    {s t : ℝ} (hs : s ∈ S) (ht : t ∈ S) : quad g (γ s) (vel γ s) = quad g (γ t) (vel γ t) :=
  const_of_hasDerivAt hS hc (fun u hu => hasDerivAt_speed (hg _ (hU u hu)) (h u hu) (hγ u hu)) hs ht

end Constants

end RH.GravityLaw.KerrGeodesic
