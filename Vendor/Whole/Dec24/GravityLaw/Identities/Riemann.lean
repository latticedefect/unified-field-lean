import Vendor.Whole.Dec24.GravityLaw.Calculus
import Vendor.Whole.Dec24.GravityLaw.Covariance.Curvature

/-!
# Metric compatibility and the algebraic symmetries of the curvature

The covariant derivative of the metric built from its Christoffel symbols vanishes, and they are the only symmetric symbols
with that property. The Riemann tensor is antisymmetric in its last two indices; lowered, it is antisymmetric in its first
two and symmetric under exchange of the pairs; its cyclic sum vanishes; the Ricci tensor is symmetric.

On the proof path: these are the identities behind the conservation law of Einstein's equations and behind every count of
independent curvature components.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.Identities

open scoped BigOperators Matrix Topology ContDiff
open RH.GravityLaw.Covariance

variable {n : ℕ}

/-- The covariant derivative `∇_m T_{kj} = ∂_m T_{kj} − Γ^s_{mk} T_{sj} − Γ^s_{mj} T_{ks}` of a field with two lower
indices. -/
def covDeriv (g : MetricField n) (T : Coord n → Matrix (Fin n) (Fin n) ℝ) (m k j : Fin n) (p : Coord n) : ℝ :=
  coordPartial m (fun q => T q k j) p - ∑ s, christoffel g s m k p * T p s j - ∑ s, christoffel g s m j p * T p k s

/-- The lowered Riemann tensor `R_{lkij} = g_{lm} R^m_{kij}`. -/
def riemannLow (g : MetricField n) (l k i j : Fin n) (p : Coord n) : ℝ := ∑ m, g p l m * riemann g m k i j p

/-- A matrix field that is `C²` at `p`, symmetric near `p` and nondegenerate at `p` is a metric on an open set around
`p`: a theorem on open sets applies at such a point. -/
theorem exists_isMetricOn {g : MetricField n} {p : Coord n} (hs : SmoothM 2 g p)
    (hsymm : ∀ᶠ q in 𝓝 p, (g q).IsSymm) (hd : (g p).det ≠ 0) :
    ∃ V : Set (Coord n), IsOpen V ∧ p ∈ V ∧ IsMetricOn g V := by
  have h1 : ∀ᶠ q in 𝓝 p, SmoothM 2 g q :=
    Filter.eventually_all.2 fun a => Filter.eventually_all.2 fun b => (hs a b).eventually (by simp)
  have h2 : ∀ᶠ q in 𝓝 p, (g q).det ≠ 0 := (smooth_det hs).continuousAt.eventually_ne hd
  obtain ⟨V, hV, hVo, hp⟩ := eventually_nhds_iff.1 (h1.and (hsymm.and h2))
  exact ⟨V, hVo, hp, fun q hq => (hV q hq).1, fun q hq => (hV q hq).2.1, fun q hq => (hV q hq).2.2⟩

/-- The Riemann tensor is antisymmetric in its last two indices, for every matrix field. -/
theorem riemann_antisymm (g : MetricField n) (l k i j : Fin n) (p : Coord n) :
    riemann g l k i j p = -riemann g l k j i p := by
  simp only [riemann, neg_add, ← Finset.sum_neg_distrib, neg_sub]

theorem riemM_antisymm (g : MetricField n) (i j : Fin n) (p : Coord n) : riemM g i j p = -riemM g j i p := by
  ext l k; exact riemann_antisymm g l k i j p

theorem riemannLow_eq (g : MetricField n) (l k i j : Fin n) (p : Coord n) :
    riemannLow g l k i j p = (g p * riemM g i j p) l k := by
  simp only [riemannLow, Matrix.mul_apply, riemM, Matrix.of_apply]

section OnOpen

variable {g : MetricField n} {V : Set (Coord n)} {p : Coord n}

theorem gammaM_comm (hV : IsOpen V) (hg : IsMetricOn g V) (hp : p ∈ V) (k i j : Fin n) :
    christoffel g k i j p = christoffel g k j i p :=
  gammaM_symm (fun i a b => hg.dM_symm hV hp i a b) i j k

/-- `∂_i g = g Γ_i + Γ_iᵀ g`. -/
theorem dM_metric (hV : IsOpen V) (hg : IsMetricOn g V) (hp : p ∈ V) (i : Fin n) :
    dM i g p = g p * gammaM g i p + (gammaM g i p)ᵀ * g p := by
  rw [dM_eq_gammaM (hg.nondeg p hp) (fun i a b => hg.dM_symm hV hp i a b) i, Matrix.transpose_mul, hg.symm p hp]

/-- **Metric compatibility**: `∇_m g_{ij} = 0`. -/
theorem covDeriv_metric (hV : IsOpen V) (hg : IsMetricOn g V) (hp : p ∈ V) (m i j : Fin n) :
    covDeriv g g m i j p = 0 := by
  have h := congrFun (congrFun (dM_metric hV hg hp m) i) j
  simp only [dM, gammaM, Matrix.of_apply, Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply] at h
  rw [covDeriv, h]
  simp only [fun s => mul_comm (christoffel g s m j p) (g p i s)]
  ring

/-- **The Levi-Civita connection in coordinates**: symbols `K^k_{ij}` are symmetric in `i, j` and have
`∂_m g_{ij} − K^s_{mi} g_{sj} − K^s_{mj} g_{is} = 0` exactly when they are the Christoffel symbols. -/
theorem levi_civita (hV : IsOpen V) (hg : IsMetricOn g V) (hp : p ∈ V) (K : Fin n → Fin n → Fin n → ℝ) :
    ((∀ k i j, K k i j = K k j i) ∧ ∀ m i j, coordPartial m (fun q => g q i j) p - ∑ s, K s m i * g p s j -
      ∑ s, K s m j * g p i s = 0) ↔ ∀ k i j, K k i j = christoffel g k i j p := by
  constructor
  · rintro ⟨h1, h2⟩ k i j
    have key := gammaM_unique (hg.nondeg p hp) (fun i => Matrix.of fun k j => K k i j) ?_
      (fun i j k => h1 k i j) i
    · exact congrFun (congrFun key k) j
    · intro m
      ext a b
      have hs : ∀ a b, g p a b = g p b a := fun a b => (hg.symm p hp).apply b a
      simp only [dM, Matrix.of_apply, Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply]
      have := h2 m a b
      have e : ∑ s, g p b s * K s m a = ∑ s, K s m a * g p s b :=
        Finset.sum_congr rfl fun s _ => by rw [hs b s, mul_comm]
      have e' : ∑ s, g p a s * K s m b = ∑ s, K s m b * g p a s :=
        Finset.sum_congr rfl fun s _ => by rw [mul_comm]
      rw [e, e']; linarith
  · intro h
    refine ⟨fun k i j => by rw [h, h, gammaM_comm hV hg hp], fun m i j => ?_⟩
    simp only [h]
    exact covDeriv_metric hV hg hp m i j

/-- The lowered Riemann tensor is antisymmetric in its first two indices: as matrices, `g R_{ij} + (g R_{ij})ᵀ = 0`. -/
theorem metric_mul_riemM (hV : IsOpen V) (hg : IsMetricOn g V) (hp : p ∈ V) (i j : Fin n) :
    g p * riemM g i j p + (riemM g i j p)ᵀ * g p = 0 := by
  have hG : DiffM g p := (hg.smooth p hp).diffM (by norm_num)
  have hΓ : ∀ i, DiffM (gammaM g i) p := fun i => (hg.smooth_gammaM hp i).diffM le_rfl
  have law := fun i q (hq : q ∈ V) => dM_metric hV hg hq i
  have second : ∀ i j, dM j (dM i g) p =
      dM j g p * gammaM g i p + g p * dM j (gammaM g i) p +
        ((dM j (gammaM g i) p)ᵀ * g p + (gammaM g i p)ᵀ * dM j g p) := fun i j => by
    have hadd : ∀ {F G : MetricField n}, DiffM F p → DiffM G p →
        dM j (fun q => F q + G q) p = dM j F p + dM j G p := by
      intro F G hF hG
      ext a b
      exact Calculus.coordPartial_add (hF a b) (hG a b) j
    rw [dM_congr j (Filter.eventually_of_mem (hV.mem_nhds hp) (law i)),
      hadd (hG.mul (hΓ i)) ((hΓ i).transpose.mul hG), dM_mul j hG (hΓ i),
      dM_mul (F := fun q => (gammaM g i q)ᵀ) j (hΓ i).transpose hG, dM_transpose]
  have comm := dM_dM_comm (hg.smooth p hp) i j
  rw [second j i, second i j, law i p hp, law j p hp] at comm
  rw [riemM_eq]
  simp only [Matrix.transpose_add, Matrix.transpose_sub, Matrix.transpose_mul]
  rw [← sub_eq_zero] at comm
  rw [← comm]
  noncomm_ring

/-- **Antisymmetry in the first pair**: `R_{lkij} = −R_{klij}`. -/
theorem riemannLow_antisymm_left (hV : IsOpen V) (hg : IsMetricOn g V) (hp : p ∈ V) (l k i j : Fin n) :
    riemannLow g l k i j p = -riemannLow g k l i j p := by
  have h := congrFun (congrFun (metric_mul_riemM hV hg hp i j) l) k
  have e : ((riemM g i j p)ᵀ * g p) l k = (g p * riemM g i j p) k l := by
    conv_lhs => rw [← hg.symm p hp, ← Matrix.transpose_mul]
    rfl
  rw [Matrix.add_apply, e, Matrix.zero_apply] at h
  rw [riemannLow_eq, riemannLow_eq]; linarith

/-- Antisymmetry in the last pair: `R_{lkij} = −R_{lkji}`. -/
theorem riemannLow_antisymm_right (g : MetricField n) (l k i j : Fin n) (p : Coord n) :
    riemannLow g l k i j p = -riemannLow g l k j i p := by
  simp only [riemannLow, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun m _ => by rw [riemann_antisymm g m k i j]; ring

/-- **The first Bianchi identity**: `R^l_{kij} + R^l_{ijk} + R^l_{jki} = 0`. -/
theorem riemann_bianchi_first (hV : IsOpen V) (hg : IsMetricOn g V) (hp : p ∈ V) (l k i j : Fin n) :
    riemann g l k i j p + riemann g l i j k p + riemann g l j k i p = 0 := by
  have hc : ∀ a b c, christoffel g a b c p = christoffel g a c b p := fun a b c => gammaM_comm hV hg hp a b c
  have hd : ∀ m a b c, coordPartial m (christoffel g a b c) p = coordPartial m (christoffel g a c b) p :=
    fun m a b c => Calculus.coordPartial_congr
      (Filter.eventually_of_mem (hV.mem_nhds hp) fun q hq => gammaM_comm hV hg hq a b c) m
  simp only [riemann, Finset.sum_sub_distrib]
  rw [hd i l k j, hd j l k i, hd k l j i]
  simp only [fun m => hc m k j, fun m => hc m k i, fun m => hc m j i]
  ring

/-- The first Bianchi identity for the lowered tensor. -/
theorem riemannLow_bianchi_first (hV : IsOpen V) (hg : IsMetricOn g V) (hp : p ∈ V) (l k i j : Fin n) :
    riemannLow g l k i j p + riemannLow g l i j k p + riemannLow g l j k i p = 0 := by
  simp only [riemannLow, ← Finset.sum_add_distrib, ← mul_add, riemann_bianchi_first hV hg hp, mul_zero,
    Finset.sum_const_zero]

/-- **Exchange of the pairs**: `R_{lkij} = R_{ijlk}`. -/
theorem riemannLow_pair (hV : IsOpen V) (hg : IsMetricOn g V) (hp : p ∈ V) (l k i j : Fin n) :
    riemannLow g l k i j p = riemannLow g i j l k p := by
  have A := fun a b c d => riemannLow_antisymm_left hV hg hp a b c d
  have B := fun a b c d => riemannLow_antisymm_right g a b c d p
  have C := fun a b c d => riemannLow_bianchi_first hV hg hp a b c d
  linarith [C l k i j, C k i j l, C i j l k, C j l k i, A l k i j, A k i j l, A i j l k, A j l k i, A k l i j,
    A k j l i, A i l k j, A j k i l, A l i j k, A l j k i, A i k j l, A j i l k,
    B l k i j, B k i j l, B i j l k, B j l k i, B k l i j, B k j l i, B i l k j, B j k i l, B l i j k, B l j k i,
    B i k j l, B j i l k]

theorem riemann_eq_low (hg : IsMetricOn g V) (hp : p ∈ V) (l k i j : Fin n) :
    riemann g l k i j p = ∑ m, inverseMetric g p l m * riemannLow g m k i j p := by
  have h : riemM g i j p = (g p)⁻¹ * (g p * riemM g i j p) := by
    rw [Matrix.nonsing_inv_mul_cancel_left _ _ (isUnit_iff_ne_zero.2 (hg.nondeg p hp))]
  have := congrFun (congrFun h l) k
  rw [Matrix.mul_apply] at this
  simp only [riemannLow_eq]
  exact this

theorem inverseMetric_symm (hg : IsMetricOn g V) (hp : p ∈ V) (i j : Fin n) :
    inverseMetric g p i j = inverseMetric g p j i := by
  have : ((g p)⁻¹)ᵀ = (g p)⁻¹ := by rw [Matrix.transpose_nonsing_inv, hg.symm p hp]
  exact (congrFun (congrFun this j) i)

/-- **The Ricci tensor is symmetric.** -/
theorem ricci_symm (hV : IsOpen V) (hg : IsMetricOn g V) (hp : p ∈ V) (k j : Fin n) :
    ricci g k j p = ricci g j k p := by
  simp only [ricci, riemann_eq_low hg hp]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [inverseMetric_symm hg hp b a, riemannLow_pair hV hg hp]

end OnOpen

end RH.GravityLaw.Identities
