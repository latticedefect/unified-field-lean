import Vendor.Whole.Dec24.GravityLaw.Identities.Riemann

/-!
# The second Bianchi identity and the conservation law

For a `C³` metric the cyclic sum of the covariant derivatives of the Riemann tensor vanishes. Contracting it twice gives
`∂_m R = 2 ∇^i R_{im}`, so the covariant divergence of the Einstein tensor vanishes, and the source of Einstein's equations
is conserved.

On the proof path: this is the statement that ties the matter side of Einstein's equations to a conservation law, and it
is what makes the factor of an Einstein metric constant in dimension at least 3.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.Identities

open scoped BigOperators Matrix Topology ContDiff
open RH.GravityLaw.Covariance

variable {n : ℕ}

/-- The covariant derivative of the Riemann tensor,
`∇_m R^l_{kij} = ∂_m R^l_{kij} + Γ^l_{ms} R^s_{kij} − Γ^s_{mk} R^l_{sij} − Γ^s_{mi} R^l_{ksj} − Γ^s_{mj} R^l_{kis}`. -/
def covRiemann (g : MetricField n) (m l k i j : Fin n) (p : Coord n) : ℝ :=
  coordPartial m (riemann g l k i j) p + ∑ s, christoffel g l m s p * riemann g s k i j p -
    ∑ s, christoffel g s m k p * riemann g l s i j p - ∑ s, christoffel g s m i p * riemann g l k s j p -
    ∑ s, christoffel g s m j p * riemann g l k i s p

/-- The covariant divergence `g^{ik} ∇_i T_{kj}` of a field with two lower indices. -/
def covDiv (g : MetricField n) (T : Coord n → Matrix (Fin n) (Fin n) ℝ) (j : Fin n) (p : Coord n) : ℝ :=
  ∑ i, ∑ k, inverseMetric g p i k * covDeriv g T i k j p

/-- The covariant divergence `∂_i P^i_j + Γ^i_{is} P^s_j − Γ^s_{ij} P^i_s` of a field with one upper and one lower
index. -/
def mixedDiv (g : MetricField n) (P : MetricField n) (j : Fin n) (p : Coord n) : ℝ :=
  ∑ i, (dM i P p + gammaM g i p * P p - P p * gammaM g i p) i j

/-- The Ricci tensor with its first index raised. -/
def ricciMixed (g : MetricField n) : MetricField n := fun q => (g q)⁻¹ * ricM g q

theorem dM_add {F G : MetricField n} {p : Coord n} (j : Fin n) (hF : DiffM F p) (hG : DiffM G p) :
    dM j (fun q => F q + G q) p = dM j F p + dM j G p := by
  ext a b
  exact Calculus.coordPartial_add (hF a b) (hG a b) j

theorem DiffM.add {F G : MetricField n} {p : Coord n} (hF : DiffM F p) (hG : DiffM G p) :
    DiffM (fun q => F q + G q) p := fun a b => (hF a b).add (hG a b)

theorem DiffM.sub {F G : MetricField n} {p : Coord n} (hF : DiffM F p) (hG : DiffM G p) :
    DiffM (fun q => F q - G q) p := fun a b => (hF a b).sub (hG a b)

section OnOpen

variable {g : MetricField n} {V : Set (Coord n)} {p : Coord n}

/-- The Christoffel symbols of a `C³` metric are `C²`. -/
theorem smooth_gammaM_two (hg : IsMetricOn g V) (hp : p ∈ V) (h3 : SmoothM 3 g p) (i : Fin n) :
    SmoothM 2 (gammaM g i) p := by
  have h : gammaM g i = fun q => (g q)⁻¹ * lowerM g i q := funext fun q => gammaM_eq g i q
  rw [h]
  refine ((h3.inv (hg.nondeg p hp)).of_le (by norm_num)).mul fun l j => ?_
  have d := fun a => h3.dM (m := 2) (by norm_num) a
  exact contDiffAt_const.mul (((d i j l).add (d j i l)).sub (d l i j))

/-- The Riemann tensor of a `C³` metric is differentiable. -/
theorem diffM_riemM (hg : IsMetricOn g V) (hp : p ∈ V) (h3 : SmoothM 3 g p) (i j : Fin n) :
    DiffM (riemM g i j) p := by
  have hΓ := smooth_gammaM_two hg hp h3
  have h1 : ∀ i, DiffM (gammaM g i) p := fun i => (hΓ i).diffM (by norm_num)
  have h2 : ∀ i j, DiffM (dM i (gammaM g j)) p := fun i j => ((hΓ j).dM (m := 1) (by norm_num) i).diffM le_rfl
  have e : riemM g i j = fun q => (dM i (gammaM g j) q - dM j (gammaM g i) q) +
      (gammaM g i q * gammaM g j q - gammaM g j q * gammaM g i q) := funext fun q => riemM_eq g i j q
  rw [e]
  exact DiffM.add (DiffM.sub (h2 i j) (h2 j i)) (DiffM.sub ((h1 i).mul (h1 j)) ((h1 j).mul (h1 i)))

/-- The derivative of the Riemann tensor as a matrix. -/
theorem dM_riemM (hg : IsMetricOn g V) (hp : p ∈ V) (h3 : SmoothM 3 g p) (m i j : Fin n) :
    dM m (riemM g i j) p = dM m (dM i (gammaM g j)) p - dM m (dM j (gammaM g i)) p +
      ((dM m (gammaM g i) p * gammaM g j p + gammaM g i p * dM m (gammaM g j) p) -
        (dM m (gammaM g j) p * gammaM g i p + gammaM g j p * dM m (gammaM g i) p)) := by
  have hΓ := smooth_gammaM_two hg hp h3
  have h1 : ∀ i, DiffM (gammaM g i) p := fun i => (hΓ i).diffM (by norm_num)
  have h2 : ∀ i j, DiffM (dM i (gammaM g j)) p := fun i j => ((hΓ j).dM (m := 1) (by norm_num) i).diffM le_rfl
  have e : riemM g i j = fun q => (dM i (gammaM g j) q - dM j (gammaM g i) q) +
      (gammaM g i q * gammaM g j q - gammaM g j q * gammaM g i q) := funext fun q => riemM_eq g i j q
  rw [e, dM_add (F := fun q => dM i (gammaM g j) q - dM j (gammaM g i) q)
      (G := fun q => gammaM g i q * gammaM g j q - gammaM g j q * gammaM g i q) m
      (DiffM.sub (h2 i j) (h2 j i)) (DiffM.sub ((h1 i).mul (h1 j)) ((h1 j).mul (h1 i))),
    dM_sub m (h2 i j) (h2 j i), dM_sub (F := fun q => gammaM g i q * gammaM g j q)
      (G := fun q => gammaM g j q * gammaM g i q) m ((h1 i).mul (h1 j)) ((h1 j).mul (h1 i)),
    dM_mul m (h1 i) (h1 j), dM_mul m (h1 j) (h1 i)]

/-- The second Bianchi identity as matrices: the cyclic sum of `∂_m R_{ij} + [Γ_m, R_{ij}]` vanishes. -/
theorem bianchi_matrix (hg : IsMetricOn g V) (hp : p ∈ V) (h3 : SmoothM 3 g p) (m i j : Fin n) :
    (dM m (riemM g i j) p + gammaM g m p * riemM g i j p - riemM g i j p * gammaM g m p) +
      (dM i (riemM g j m) p + gammaM g i p * riemM g j m p - riemM g j m p * gammaM g i p) +
      (dM j (riemM g m i) p + gammaM g j p * riemM g m i p - riemM g m i p * gammaM g j p) = 0 := by
  have hΓ := smooth_gammaM_two hg hp h3
  simp only [dM_riemM hg hp h3, riemM_eq]
  rw [dM_dM_comm (hΓ j) m i, dM_dM_comm (hΓ i) m j, dM_dM_comm (hΓ m) i j]
  noncomm_ring

/-- **The second Bianchi identity**: `∇_m R^l_{kij} + ∇_i R^l_{kjm} + ∇_j R^l_{kmi} = 0`. -/
theorem riemann_bianchi_second (hV : IsOpen V) (hg : IsMetricOn g V) (hp : p ∈ V) (h3 : SmoothM 3 g p)
    (l k m i j : Fin n) :
    covRiemann g m l k i j p + covRiemann g i l k j m p + covRiemann g j l k m i p = 0 := by
  have h := congrFun (congrFun (bianchi_matrix hg hp h3 m i j) l) k
  have cov : ∀ m i j, (dM m (riemM g i j) p + gammaM g m p * riemM g i j p - riemM g i j p * gammaM g m p) l k =
      coordPartial m (riemann g l k i j) p + ∑ s, christoffel g l m s p * riemann g s k i j p -
        ∑ s, christoffel g s m k p * riemann g l s i j p := fun m i j => by
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.mul_apply, dM, riemM, gammaM, Matrix.of_apply]
    congr 1
    exact Finset.sum_congr rfl fun s _ => mul_comm _ _
  rw [Matrix.add_apply, Matrix.add_apply, cov, cov, cov, Matrix.zero_apply] at h
  have a : ∀ a b c, ∑ s, christoffel g s a b p * riemann g l k c s p =
      -∑ s, christoffel g s b a p * riemann g l k s c p := fun a b c => by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun s _ => by
      rw [gammaM_comm hV hg hp s a b, riemann_antisymm g l k c s]; ring
  simp only [covRiemann]
  rw [a m j i, a i m j, a j i m]
  linarith

/-- The inverse metric is covariantly constant: `∂_m g⁻¹ = −Γ_m g⁻¹ − g⁻¹ Γ_mᵀ`. -/
theorem dM_inv (hV : IsOpen V) (hg : IsMetricOn g V) (hp : p ∈ V) (m : Fin n) :
    dM m (fun q => (g q)⁻¹) p = -(gammaM g m p * (g p)⁻¹) - (g p)⁻¹ * (gammaM g m p)ᵀ := by
  have hu : IsUnit (g p).det := isUnit_iff_ne_zero.2 (hg.nondeg p hp)
  have hG : DiffM g p := (hg.smooth p hp).diffM (by norm_num)
  have hH : DiffM (fun q => (g q)⁻¹) p := ((hg.smooth p hp).inv (hg.nondeg p hp)).diffM (by norm_num)
  have e : (fun q => g q * (g q)⁻¹) =ᶠ[𝓝 p] fun _ => 1 :=
    Filter.eventually_of_mem (hV.mem_nhds hp) fun q hq =>
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 (hg.nondeg q hq))
  have h := dM_congr m e
  have z : dM m (fun _ : Coord n => (1 : Matrix (Fin n) (Fin n) ℝ)) p = 0 := by
    ext a b; exact Calculus.coordPartial_const m _ p
  rw [dM_mul (G := fun q => (g q)⁻¹) m hG hH, z, dM_metric hV hg hp] at h
  have h2 := congrArg (fun M => (g p)⁻¹ * M) h
  simp only [mul_add, add_mul, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hu, Matrix.mul_one, mul_zero,
    Matrix.nonsing_inv_mul_cancel_left _ _ hu] at h2
  rw [← sub_eq_zero, ← h2]
  noncomm_ring

/-- The divergence of a field with two lower indices is the divergence of the field with the first index raised. -/
theorem covDiv_eq_mixedDiv (hV : IsOpen V) (hg : IsMetricOn g V) (hp : p ∈ V)
    {T : Coord n → Matrix (Fin n) (Fin n) ℝ} (hT : DiffM T p) (j : Fin n) :
    covDiv g T j p = mixedDiv g (fun q => (g q)⁻¹ * T q) j p := by
  have hH : DiffM (fun q => (g q)⁻¹) p := ((hg.smooth p hp).inv (hg.nondeg p hp)).diffM (by norm_num)
  have c : ∀ i, (Matrix.of fun k j => covDeriv g T i k j p) =
      dM i T p - (gammaM g i p)ᵀ * T p - T p * gammaM g i p := fun i => by
    ext k j
    simp only [covDeriv, dM, gammaM, Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply]
    congr 1
    exact Finset.sum_congr rfl fun s _ => mul_comm _ _
  refine Finset.sum_congr rfl fun i _ => ?_
  have e : ∑ k, inverseMetric g p i k * covDeriv g T i k j p =
      ((g p)⁻¹ * Matrix.of fun k j => covDeriv g T i k j p) i j := by
    rw [Matrix.mul_apply]; rfl
  rw [e, c, dM_mul (F := fun q => (g q)⁻¹) i hH hT, dM_inv hV hg hp]
  noncomm_ring

/-- The Riemann tensor with both indices of the first pair raised, `R^{lk}_{ij}`. -/
def riemUp (g : MetricField n) (i j : Fin n) : MetricField n := fun q => riemM g i j q * (g q)⁻¹

theorem riemUp_antisymm (hV : IsOpen V) (hg : IsMetricOn g V) (hp : p ∈ V) (i j l k : Fin n) :
    riemUp g i j p l k = -riemUp g i j p k l := by
  have hu : IsUnit (g p).det := isUnit_iff_ne_zero.2 (hg.nondeg p hp)
  have hs : ((g p)⁻¹)ᵀ = (g p)⁻¹ := by rw [Matrix.transpose_nonsing_inv, hg.symm p hp]
  have h := congrArg (fun M => (g p)⁻¹ * M * (g p)⁻¹) (metric_mul_riemM hV hg hp i j)
  simp only [mul_add, add_mul, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hu, Matrix.mul_one, mul_zero, zero_mul,
    Matrix.nonsing_inv_mul_cancel_left _ _ hu] at h
  have e : (g p)⁻¹ * (riemM g i j p)ᵀ = (riemUp g i j p)ᵀ := by rw [riemUp, Matrix.transpose_mul, hs]
  rw [e] at h
  have := congrFun (congrFun h l) k
  simp only [Matrix.add_apply, Matrix.transpose_apply, Matrix.zero_apply] at this
  have e2 : riemUp g i j p l k = (riemM g i j p * (g p)⁻¹) l k := rfl
  linarith

theorem riemUp_antisymm_right (g : MetricField n) (i j l k : Fin n) (p : Coord n) :
    riemUp g i j p l k = -riemUp g j i p l k := by
  rw [riemUp, riemM_antisymm, Matrix.neg_mul]; rfl

/-- `R^k_j = ∑_l R^{lk}_{lj}`. -/
theorem ricciMixed_apply (hg : IsMetricOn g V) (hp : p ∈ V) (k j : Fin n) :
    ricciMixed g p k j = ∑ l, riemUp g l j p l k := by
  simp only [ricciMixed, riemUp, Matrix.mul_apply, ricM, riemM, Matrix.of_apply, ricci, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun s _ => ?_
  rw [show (g p)⁻¹ k s = (g p)⁻¹ s k from inverseMetric_symm hg hp k s, mul_comm]

theorem scalarCurvature_eq_trace (hg : IsMetricOn g V) (hp : p ∈ V) :
    scalarCurvature g p = ∑ j, ricciMixed g p j j := by
  simp only [scalarCurvature, ricciMixed, Matrix.mul_apply, ricM, Matrix.of_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  rw [inverseMetric_symm hg hp k j]; rfl

theorem diffM_riemUp (hg : IsMetricOn g V) (hp : p ∈ V) (h3 : SmoothM 3 g p) (i j : Fin n) :
    DiffM (riemUp g i j) p :=
  (diffM_riemM hg hp h3 i j).mul (((hg.smooth p hp).inv (hg.nondeg p hp)).diffM (by norm_num))

theorem diffM_ricciMixed (hV : IsOpen V) (hg : IsMetricOn g V) (hp : p ∈ V) (h3 : SmoothM 3 g p) :
    DiffM (ricciMixed g) p := fun k j => by
  have e : (fun q => ricciMixed g q k j) =ᶠ[𝓝 p] fun q => ∑ l, riemUp g l j q l k :=
    Filter.eventually_of_mem (hV.mem_nhds hp) fun q hq => ricciMixed_apply hg hq k j
  exact (DifferentiableAt.fun_sum fun l _ => diffM_riemUp hg hp h3 l j l k).congr_of_eventuallyEq e

theorem diffM_ricM (hg : IsMetricOn g V) (hp : p ∈ V) (h3 : SmoothM 3 g p) : DiffM (ricM g) p := fun k j => by
  change DifferentiableAt ℝ (fun q => ∑ l, riemann g l k l j q) p
  exact DifferentiableAt.fun_sum fun l _ => diffM_riemM hg hp h3 l j l k

theorem differentiableAt_scalarCurvature (hV : IsOpen V) (hg : IsMetricOn g V) (hp : p ∈ V) (h3 : SmoothM 3 g p) :
    DifferentiableAt ℝ (scalarCurvature g) p := by
  have e : scalarCurvature g =ᶠ[𝓝 p] fun q => ∑ j, ricciMixed g q j j :=
    Filter.eventually_of_mem (hV.mem_nhds hp) fun q hq => scalarCurvature_eq_trace hg hq
  exact (DifferentiableAt.fun_sum fun j _ => diffM_ricciMixed hV hg hp h3 j j).congr_of_eventuallyEq e

/-- The second Bianchi identity with both indices of the first pair raised. -/
theorem bianchi_up (hV : IsOpen V) (hg : IsMetricOn g V) (hp : p ∈ V) (h3 : SmoothM 3 g p) (m i j : Fin n) :
    (dM m (riemUp g i j) p + gammaM g m p * riemUp g i j p + riemUp g i j p * (gammaM g m p)ᵀ) +
      (dM i (riemUp g j m) p + gammaM g i p * riemUp g j m p + riemUp g j m p * (gammaM g i p)ᵀ) +
      (dM j (riemUp g m i) p + gammaM g j p * riemUp g m i p + riemUp g m i p * (gammaM g j p)ᵀ) = 0 := by
  have hH : DiffM (fun q => (g q)⁻¹) p := ((hg.smooth p hp).inv (hg.nondeg p hp)).diffM (by norm_num)
  have e : ∀ m i j, dM m (riemUp g i j) p = dM m (riemM g i j) p * (g p)⁻¹ +
      riemM g i j p * (-(gammaM g m p * (g p)⁻¹) - (g p)⁻¹ * (gammaM g m p)ᵀ) := fun m i j => by
    rw [← dM_inv hV hg hp m]
    exact dM_mul (G := fun q => (g q)⁻¹) m (diffM_riemM hg hp h3 i j) hH
  have h := congrArg (fun M => M * (g p)⁻¹) (bianchi_matrix hg hp h3 m i j)
  simp only [zero_mul] at h
  rw [e, e, e, ← h]
  simp only [riemUp]
  noncomm_ring

/-- **The contracted Bianchi identity**: `∂_m R = 2 ∇_i R^i_m`. -/
theorem contracted_bianchi (hV : IsOpen V) (hg : IsMetricOn g V) (hp : p ∈ V) (h3 : SmoothM 3 g p) (m : Fin n) :
    coordPartial m (scalarCurvature g) p = 2 * mixedDiv g (ricciMixed g) m p := by
  have hb := diffM_riemUp hg hp h3
  have A := fun i j l k => riemUp_antisymm hV hg hp i j l k
  have B := fun i j l k => riemUp_antisymm_right g i j l k p
  have hP := fun k j => ricciMixed_apply hg hp k j
  have G : ∀ k i j, gammaM g i p k j = gammaM g j p k i := fun k i j => gammaM_comm hV hg hp k i j
  -- the derivatives of the contractions
  have dP : ∀ a k j, coordPartial a (fun q => ricciMixed g q k j) p =
      ∑ l, dM a (riemUp g l j) p l k := fun a k j => by
    rw [Calculus.coordPartial_congr (Filter.eventually_of_mem (hV.mem_nhds hp) fun q hq => ricciMixed_apply hg hq k j),
      Calculus.coordPartial_sum Finset.univ (F := fun l q => riemUp g l j q l k) fun l _ => hb l j l k]
    rfl
  have dS : coordPartial m (scalarCurvature g) p = ∑ i, ∑ j, dM m (riemUp g i j) p i j := by
    rw [Calculus.coordPartial_congr
        (Filter.eventually_of_mem (hV.mem_nhds hp) fun q hq => scalarCurvature_eq_trace hg hq),
      Calculus.coordPartial_sum Finset.univ (F := fun j q => ricciMixed g q j j)
        fun j _ => diffM_ricciMixed hV hg hp h3 j j]
    simp only [dP]
    rw [Finset.sum_comm]
  have dA : ∀ a i j l k, dM a (riemUp g i j) p l k = -dM a (riemUp g i j) p k l := fun a i j l k => by
    simp only [dM, Matrix.of_apply]
    rw [Calculus.coordPartial_congr
      (Filter.eventually_of_mem (hV.mem_nhds hp) fun q hq => riemUp_antisymm hV hg hq i j l k),
      Calculus.coordPartial_neg]
  have dB : ∀ a i j l k, dM a (riemUp g i j) p l k = -dM a (riemUp g j i) p l k := fun a i j l k => by
    simp only [dM, Matrix.of_apply]
    rw [Calculus.coordPartial_congr (Filter.Eventually.of_forall fun q => riemUp_antisymm_right g i j l k q),
      Calculus.coordPartial_neg]
  -- the nine sums of the doubly contracted identity
  have s2 : ∑ i, ∑ j, dM i (riemUp g j m) p i j = -∑ i, dM i (ricciMixed g) p i m := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show dM i (ricciMixed g) p i m = coordPartial i (fun q => ricciMixed g q i m) p from rfl, dP,
      ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ => dA i j m i j
  have s3 : ∑ i, ∑ j, dM j (riemUp g m i) p i j = -∑ i, dM i (ricciMixed g) p i m := by
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [show dM j (ricciMixed g) p j m = coordPartial j (fun q => ricciMixed g q j m) p from rfl, dP,
      ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => dB j m i i j
  have t1 : ∑ i, ∑ j, (gammaM g m p * riemUp g i j p) i j = ∑ i, (ricciMixed g p * gammaM g m p) i i := by
    simp only [Matrix.mul_apply, hP]
    calc ∑ i, ∑ j, ∑ s, gammaM g m p i s * riemUp g i j p s j
        = ∑ i, ∑ s, ∑ j, riemUp g j i p j s * gammaM g m p i s := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun j _ => by
            rw [A i j s j, B i j j s]; ring
      _ = _ := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun i _ => by rw [Finset.sum_mul]
  have t2 : ∑ i, ∑ j, (riemUp g i j p * (gammaM g m p)ᵀ) i j = ∑ i, (ricciMixed g p * gammaM g m p) i i := by
    simp only [Matrix.mul_apply, hP, Matrix.transpose_apply, Finset.sum_mul]
    calc ∑ i, ∑ j, ∑ s, riemUp g i j p i s * gammaM g m p j s
        = ∑ j, ∑ s, ∑ i, riemUp g i j p i s * gammaM g m p j s := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun j _ => Finset.sum_comm
      _ = _ := Finset.sum_comm
  have t3 : ∑ i, ∑ j, (gammaM g i p * riemUp g j m p) i j = -∑ i, (gammaM g i p * ricciMixed g p) i m := by
    simp only [Matrix.mul_apply, hP, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun j _ => by rw [A j m s j]; ring
  have t6 : ∑ i, ∑ j, (riemUp g m i p * (gammaM g j p)ᵀ) i j = -∑ i, (gammaM g i p * ricciMixed g p) i m := by
    simp only [Matrix.mul_apply, hP, Finset.mul_sum, ← Finset.sum_neg_distrib, Matrix.transpose_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun i _ => by rw [B m i i s]; ring
  have anti : ∀ F : Fin n → Fin n → ℝ, (∀ a b, F a b = -F b a) → ∑ a, ∑ b, F a b = 0 := fun F hF => by
    have h : ∑ a, ∑ b, F a b = -∑ a, ∑ b, F a b := by
      conv_lhs => rw [Finset.sum_comm]
      simp only [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => hF b a
    linarith
  have t4 : ∑ i, ∑ j, (riemUp g j m p * (gammaM g i p)ᵀ) i j = 0 := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j _ => anti _ fun i s => ?_
    rw [A j m i s, G j i s]; ring
  have t5 : ∑ i, ∑ j, (gammaM g j p * riemUp g m i p) i j = 0 := by
    simp only [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun i _ => anti _ fun j s => ?_
    rw [A m i s j, G i j s]; ring
  have h : ∑ i, ∑ j, ((dM m (riemUp g i j) p + gammaM g m p * riemUp g i j p + riemUp g i j p * (gammaM g m p)ᵀ) +
      (dM i (riemUp g j m) p + gammaM g i p * riemUp g j m p + riemUp g j m p * (gammaM g i p)ᵀ) +
      (dM j (riemUp g m i) p + gammaM g j p * riemUp g m i p + riemUp g m i p * (gammaM g j p)ᵀ)) i j = 0 :=
    Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => by
      rw [bianchi_up hV hg hp h3 m i j]; rfl
  simp only [Matrix.add_apply, Finset.sum_add_distrib] at h
  rw [s2, s3, t1, t2, t3, t4, t5, t6, ← dS] at h
  have r : ∑ i, (ricciMixed g p * gammaM g i p) i m = ∑ i, (ricciMixed g p * gammaM g m p) i i := by
    simp only [Matrix.mul_apply]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun s _ => by rw [G s i m]
  simp only [mixedDiv, Matrix.add_apply, Matrix.sub_apply, Finset.sum_add_distrib, Finset.sum_sub_distrib, r]
  linarith

/-- The divergence of `f` times the identity is the derivative of `f`. -/
theorem mixedDiv_smul_one (g : MetricField n) (p : Coord n) (f : Coord n → ℝ) (j : Fin n) :
    mixedDiv g (fun q => f q • (1 : Matrix (Fin n) (Fin n) ℝ)) j p = coordPartial j f p := by
  have e : ∀ i, (dM i (fun q => f q • (1 : Matrix (Fin n) (Fin n) ℝ)) p +
      gammaM g i p * (f p • (1 : Matrix (Fin n) (Fin n) ℝ)) -
      (f p • (1 : Matrix (Fin n) (Fin n) ℝ)) * gammaM g i p) i j = if i = j then coordPartial i f p else 0 := by
    intro i
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul, add_sub_cancel_right, dM,
      Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, Calculus.coordPartial_mul_const, Matrix.one_apply]
    split_ifs <;> simp
  simp only [mixedDiv, e, Finset.sum_ite_eq', Finset.mem_univ, if_true]

theorem mixedDiv_congr {P Q : MetricField n} (h : P =ᶠ[𝓝 p] Q) (j : Fin n) :
    mixedDiv g P j p = mixedDiv g Q j p := by
  simp only [mixedDiv, dM_congr _ h, h.eq_of_nhds]

theorem mixedDiv_sub {P Q : MetricField n} (hP : DiffM P p) (hQ : DiffM Q p) (j : Fin n) :
    mixedDiv g (fun q => P q - Q q) j p = mixedDiv g P j p - mixedDiv g Q j p := by
  simp only [mixedDiv, dM_sub _ hP hQ, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.add_apply, Matrix.sub_apply]
  ring

/-- The Einstein tensor as a matrix field. -/
def einsteinM (g : MetricField n) : MetricField n := fun p => Matrix.of fun k j => einsteinTensor g k j p

theorem einsteinM_eq (g : MetricField n) (p : Coord n) :
    einsteinM g p = ricM g p - ((1 / 2 : ℝ) * scalarCurvature g p) • g p := by
  ext k j; simp [einsteinM, einsteinTensor, ricM]

theorem diffM_einsteinM (hV : IsOpen V) (hg : IsMetricOn g V) (hp : p ∈ V) (h3 : SmoothM 3 g p) :
    DiffM (einsteinM g) p := fun k j => by
  change DifferentiableAt ℝ (fun q => ricM g q k j - (1 / 2 : ℝ) * scalarCurvature g q * g q k j) p
  exact (diffM_ricM hg hp h3 k j).sub (((differentiableAt_const _).mul
    (differentiableAt_scalarCurvature hV hg hp h3)).mul ((hg.smooth p hp).diffM (by norm_num) k j))

/-- **The Einstein tensor is conserved**: `g^{ik} ∇_i G_{kj} = 0` for a `C³` metric. -/
theorem covDiv_einstein (hV : IsOpen V) (hg : IsMetricOn g V) (hp : p ∈ V) (h3 : SmoothM 3 g p) (j : Fin n) :
    covDiv g (einsteinM g) j p = 0 := by
  have hS := differentiableAt_scalarCurvature hV hg hp h3
  rw [covDiv_eq_mixedDiv hV hg hp (diffM_einsteinM hV hg hp h3)]
  have e : (fun q => (g q)⁻¹ * einsteinM g q) =ᶠ[𝓝 p] fun q => ricciMixed g q -
      ((1 / 2 : ℝ) * scalarCurvature g q) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
    filter_upwards [hV.mem_nhds hp] with q hq
    rw [einsteinM_eq, Matrix.mul_sub, Matrix.mul_smul,
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 (hg.nondeg q hq))]
    rfl
  have hD : DiffM (fun q => ((1 / 2 : ℝ) * scalarCurvature g q) • (1 : Matrix (Fin n) (Fin n) ℝ)) p := fun a b =>
    ((differentiableAt_const _).mul hS).mul (differentiableAt_const _)
  rw [mixedDiv_congr e, mixedDiv_sub (Q := fun q => ((1 / 2 : ℝ) * scalarCurvature g q) •
      (1 : Matrix (Fin n) (Fin n) ℝ)) (diffM_ricciMixed hV hg hp h3) hD,
    mixedDiv_smul_one g p (fun q => (1 / 2 : ℝ) * scalarCurvature g q), Calculus.coordPartial_const_mul,
    contracted_bianchi hV hg hp h3]
  ring

/-- **The source of Einstein's equations is conserved**: if `G + Λ g = κ T` on an open set with `κ ≠ 0` and the metric is
`C³`, then `g^{ik} ∇_i T_{kj} = 0`. -/
theorem source_conserved (hV : IsOpen V) (hg : IsMetricOn g V) (h3 : ∀ q ∈ V, SmoothM 3 g q) {Λ κ : ℝ} (hκ : κ ≠ 0)
    {T : Coord n → Matrix (Fin n) (Fin n) ℝ} (hE : EinsteinEquation g Λ κ T V) (hp : p ∈ V) (j : Fin n) :
    covDiv g T j p = 0 := by
  have hG : DiffM g p := (hg.smooth p hp).diffM (by norm_num)
  have hGE := diffM_einsteinM hV hg hp (h3 p hp)
  have eT : ∀ k j, (fun q => T q k j) =ᶠ[𝓝 p] fun q => κ⁻¹ * (einsteinM g q k j + Λ * g q k j) := fun k j => by
    filter_upwards [hV.mem_nhds hp] with q hq
    have := hE q hq k j
    rw [show einsteinM g q k j = einsteinTensor g k j q from rfl, this, inv_mul_cancel_left₀ hκ]
  have c : ∀ i k, covDeriv g T i k j p =
      κ⁻¹ * (covDeriv g (einsteinM g) i k j p + Λ * covDeriv g g i k j p) := fun i k => by
    have v : ∀ a b, T p a b = κ⁻¹ * (einsteinM g p a b + Λ * g p a b) := fun a b => (eT a b).eq_of_nhds
    simp only [covDeriv]
    rw [Calculus.coordPartial_congr (eT k j), Calculus.coordPartial_const_mul,
      Calculus.coordPartial_add (h := fun q => Λ * g q k j) (hGE k j) ((hG k j).const_mul Λ),
      Calculus.coordPartial_const_mul]
    have lin : ∀ F X Y : Fin n → ℝ, ∑ s, F s * (κ⁻¹ * (X s + Λ * Y s)) =
        κ⁻¹ * (∑ s, F s * X s + Λ * ∑ s, F s * Y s) := fun F X Y => by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun s _ => by ring
    simp only [v]
    rw [lin (fun s => christoffel g s i k p) (fun s => einsteinM g p s j) (fun s => g p s j),
      lin (fun s => christoffel g s i j p) (fun s => einsteinM g p k s) (fun s => g p k s)]
    ring
  have h := covDiv_einstein hV hg hp (h3 p hp) j
  calc covDiv g T j p = κ⁻¹ * covDiv g (einsteinM g) j p := by
        simp only [covDiv, c, covDeriv_metric hV hg hp, mul_zero, add_zero, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring
    _ = 0 := by rw [h, mul_zero]

end OnOpen

end RH.GravityLaw.Identities
