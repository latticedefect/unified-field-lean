import Vendor.Whole.Dec24.GravityLaw.Linearised.Variation
import Vendor.Whole.Dec24.GravityLaw.Covariance.Fields
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# The Newtonian limit

For a static potential `U` on space, the metric `η − 2 ε U (dt² + dx² + dy² + dz²)`: its first-order Ricci tensor is
`ΔU` times the identity, its first-order Einstein tensor is `2 ΔU` in the `tt` component and zero in the others, so Einstein's
equations with dust at rest are, to first order, Poisson's equation; a slow geodesic has acceleration `−ε grad U` to first
order; and for `U = −M/r` this is the inverse-square law, with `ΔU = 0` away from the mass.

On the proof path: this fixes the coupling of the field equations of the folder to Newton's law of gravitation.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.Linearised

open scoped BigOperators Topology Matrix
open Filter Calculus

/-! ## Static fields -/

/-- The space part `(x, y, z)` of a point `(t, x, y, z)`. -/
def space : Coord 4 →L[ℝ] Coord 3 := ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj i.succ

@[simp] theorem space_apply (q : Coord 4) (i : Fin 3) : space q i = q i.succ := rfl

/-- The static field on spacetime with the values of `U`. -/
def static (U : Coord 3 → ℝ) (q : Coord 4) : ℝ := U (space q)

/-- The Laplacian on `ℝ³`. -/
def laplacian (U : Coord 3 → ℝ) (x : Coord 3) : ℝ := ∑ i, coordPartial i (coordPartial i U) x

theorem coordPartial_static {U : Coord 3 → ℝ} {p : Coord 4} (hU : DifferentiableAt ℝ U (space p)) (a : Fin 4) :
    coordPartial a (static U) p = fderiv ℝ U (space p) (space (Pi.single a 1)) := by
  have h : HasFDerivAt (static U) ((fderiv ℝ U (space p)).comp space) p :=
    hU.hasFDerivAt.comp p space.hasFDerivAt
  rw [coordPartial, h.fderiv]; rfl

theorem coordPartial_static_succ {U : Coord 3 → ℝ} {p : Coord 4} (hU : DifferentiableAt ℝ U (space p)) (i : Fin 3) :
    coordPartial i.succ (static U) p = coordPartial i U (space p) := by
  rw [coordPartial_static hU, coordPartial]
  congr 1
  funext j
  simp [Pi.single_apply]

theorem coordPartial_static_zero {U : Coord 3 → ℝ} {p : Coord 4} (hU : DifferentiableAt ℝ U (space p)) :
    coordPartial 0 (static U) p = 0 := by
  rw [coordPartial_static hU]
  have : space (Pi.single 0 1 : Coord 4) = 0 := by funext j; simp
  rw [this, map_zero]

section Static

variable {U : Coord 3 → ℝ} {p : Coord 4}

theorem eventually_static (hU : ContDiffAt ℝ 2 U (space p)) : ∀ᶠ q in 𝓝 p, DifferentiableAt ℝ U (space q) :=
  space.continuous.continuousAt.eventually (eventually_differentiableAt hU)

theorem contDiffAt_static (hU : ContDiffAt ℝ 2 U (space p)) : ContDiffAt ℝ 2 (static U) p :=
  ContDiffAt.comp p hU space.contDiff.contDiffAt

theorem coordPartial_two_static_succ (hU : ContDiffAt ℝ 2 U (space p)) (i j : Fin 3) :
    coordPartial i.succ (coordPartial j.succ (static U)) p = coordPartial i (coordPartial j U) (space p) := by
  rw [coordPartial_congr (h := static (coordPartial j U))
    ((eventually_static hU).mono fun q hq => coordPartial_static_succ hq j),
    coordPartial_static_succ (differentiableAt_coordPartial hU j)]

theorem coordPartial_two_static_zero (hU : ContDiffAt ℝ 2 U (space p)) (a : Fin 4) :
    coordPartial a (coordPartial 0 (static U)) p = 0 := by
  rw [coordPartial_congr (h := fun _ => (0 : ℝ))
    ((eventually_static hU).mono fun q hq => coordPartial_static_zero hq), coordPartial_const]

theorem coordPartial_zero_two_static (hU : ContDiffAt ℝ 2 U (space p)) (a : Fin 4) :
    coordPartial 0 (coordPartial a (static U)) p = 0 := by
  rw [coordPartial_comm (contDiffAt_static hU), coordPartial_two_static_zero hU]

end Static

/-! ## The metric -/

/-- The field `−2 U (dt² + dx² + dy² + dz²)`. -/
def newtonField (U : Coord 3 → ℝ) : MetricField 4 := fun q => (-2 * static U q) • (1 : Matrix (Fin 4) (Fin 4) ℝ)

/-- The metric `η − 2 ε U (dt² + dx² + dy² + dz²)`. -/
def newtonMetric (U : Coord 3 → ℝ) (ε : ℝ) : MetricField 4 := perturb (eta 4) (newtonField U) ε

theorem newtonMetric_eq (U : Coord 3 → ℝ) (ε : ℝ) (q : Coord 4) : newtonMetric U ε q =
    Matrix.diagonal fun i => if i = 0 then -(1 + 2 * ε * static U q) else 1 - 2 * ε * static U q := by
  ext i j
  by_cases hij : i = j
  · subst hij
    simp only [newtonMetric, perturb, newtonField, eta, Matrix.add_apply, Matrix.smul_apply, Matrix.diagonal_apply_eq,
      Matrix.one_apply_eq, smul_eq_mul]
    split_ifs <;> ring
  · simp [newtonMetric, perturb, newtonField, eta, hij]

/-- Where `|2 ε U| < 1` the metric is Lorentzian. -/
theorem newtonMetric_isLorentzianAt {U : Coord 3 → ℝ} {ε : ℝ} {q : Coord 4} (h : |2 * ε * static U q| < 1) :
    IsLorentzianAt (newtonMetric U ε) q := by
  obtain ⟨h1, h2⟩ := abs_lt.1 h
  have p1 : 0 < 1 + 2 * ε * static U q := by linarith
  have p2 : 0 < 1 - 2 * ε * static U q := by linarith
  have s1 : √(1 + 2 * ε * static U q) ≠ 0 := (Real.sqrt_pos.2 p1).ne'
  have s2 : √(1 - 2 * ε * static U q) ≠ 0 := (Real.sqrt_pos.2 p2).ne'
  have r1 := Real.sq_sqrt p1.le
  have r2 := Real.sq_sqrt p2.le
  refine ⟨by rw [newtonMetric_eq]; exact Matrix.isSymm_diagonal _,
    Matrix.diagonal fun i => if i = 0 then (√(1 + 2 * ε * static U q))⁻¹ else (√(1 - 2 * ε * static U q))⁻¹, 0, ?_, ?_⟩
  · rw [Matrix.det_diagonal, isUnit_iff_ne_zero]
    exact Finset.prod_ne_zero_iff.2 fun i _ => by split_ifs <;> exact inv_ne_zero (by assumption)
  · rw [newtonMetric_eq, Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    split_ifs
    · field_simp; linarith
    · field_simp; linarith

section Curvature

variable {U : Coord 3 → ℝ} {p : Coord 4}

theorem newtonField_isSymm (q : Coord 4) : (newtonField U q).IsSymm := by
  unfold newtonField; exact Matrix.isSymm_one.smul _

theorem newtonField_apply (a b : Fin 4) :
    (fun q => newtonField U q a b) = fun q => (if a = b then (-2 : ℝ) else 0) * static U q := by
  funext q
  by_cases h : a = b <;> simp [newtonField, h]

theorem contDiffAt_newtonField (hU : ContDiffAt ℝ 2 U (space p)) (a b : Fin 4) :
    ContDiffAt ℝ 2 (fun q => newtonField U q a b) p := by
  rw [newtonField_apply]; exact contDiffAt_const.mul (contDiffAt_static hU)

theorem coordPartial_newtonField (i a b : Fin 4) (q : Coord 4) :
    coordPartial i (fun q => newtonField U q a b) q = (if a = b then (-2 : ℝ) else 0) * coordPartial i (static U) q := by
  rw [newtonField_apply, coordPartial_const_mul]

theorem coordPartial_two_newtonField (i j a b : Fin 4) (q : Coord 4) :
    coordPartial i (coordPartial j fun q => newtonField U q a b) q =
      (if a = b then (-2 : ℝ) else 0) * coordPartial i (coordPartial j (static U)) q := by
  rw [show coordPartial j (fun q => newtonField U q a b) =
    fun q => (if a = b then (-2 : ℝ) else 0) * coordPartial j (static U) q from
    funext (coordPartial_newtonField j a b), coordPartial_const_mul]

/-- **The first-order Ricci tensor of a static potential** is `ΔU` times the identity. -/
theorem linRicci_newton (hU : ContDiffAt ℝ 2 U (space p)) (k j : Fin 4) :
    linRicci (eta 4) (newtonField U) k j p = if k = j then laplacian U (space p) else 0 := by
  have h1 := coordPartial_two_static_zero hU
  have h2 := coordPartial_zero_two_static hU
  have h3 : ∀ a b, coordPartial a (coordPartial b (static U)) p = coordPartial b (coordPartial a (static U)) p :=
    fun a b => coordPartial_comm (contDiffAt_static hU) a b
  have hL : laplacian U (space p) = coordPartial 1 (coordPartial 1 (static U)) p +
      coordPartial 2 (coordPartial 2 (static U)) p + coordPartial 3 (coordPartial 3 (static U)) p := by
    rw [laplacian, Fin.sum_univ_three, ← coordPartial_two_static_succ hU, ← coordPartial_two_static_succ hU,
      ← coordPartial_two_static_succ hU]
    rfl
  rw [hL, linRicci, eta_inv]
  simp only [coordPartial_two_newtonField]
  fin_cases k <;> fin_cases j <;>
    simp [eta, Matrix.diagonal_apply, Fin.sum_univ_four, h1, h2] <;>
    first
      | ring1
      | (rw [h3 2 1]; ring1)
      | (rw [h3 3 1]; ring1)
      | (rw [h3 3 2]; ring1)

/-- **`R_tt = ΔU` to first order**: the derivative at `ε = 0` of the `tt` component of the Ricci tensor of
`η − 2 ε U (dt² + dx² + dy² + dz²)` is the Laplacian of `U`. -/
theorem hasDerivAt_ricci_tt (hU : ContDiffAt ℝ 2 U (space p)) :
    HasDerivAt (fun ε => ricci (newtonMetric U ε) 0 0 p) (laplacian U (space p)) 0 := by
  have := hasDerivAt_ricci (E := eta 4) eta_det_ne eta_isSymm newtonField_isSymm (contDiffAt_newtonField hU) 0 0
  rwa [linRicci_newton hU, if_pos rfl] at this

/-- **The first-order Einstein tensor of a static potential**: `2 ΔU` in the `tt` component, zero in the others. -/
theorem hasDerivAt_einstein_newton (hU : ContDiffAt ℝ 2 U (space p)) (k j : Fin 4) :
    HasDerivAt (fun ε => einsteinTensor (newtonMetric U ε) k j p)
      (if k = 0 ∧ j = 0 then 2 * laplacian U (space p) else 0) 0 := by
  have := hasDerivAt_einsteinTensor (E := eta 4) eta_det_ne eta_isSymm newtonField_isSymm
    (contDiffAt_newtonField hU) k j
  simp only [linRicci_newton hU, eta_inv] at this
  have e : (if k = 0 ∧ j = 0 then 2 * laplacian U (space p) else 0) =
      (if k = j then laplacian U (space p) else 0) - 1 / 2 *
        (∑ a, ∑ b, eta 4 a b * if a = b then laplacian U (space p) else 0) * eta 4 k j := by
    fin_cases k <;> fin_cases j <;> simp [eta, Matrix.diagonal_apply, Fin.sum_univ_four] <;> ring
  rw [e]
  exact this

end Curvature

/-! ## Dust and Poisson's equation -/

/-- The covector of a particle at rest, `u_t = −√(−g_tt)`. -/
def restCovector (U : Coord 3 → ℝ) (ε : ℝ) (q : Coord 4) (a : Fin 4) : ℝ :=
  if a = 0 then -√(-newtonMetric U ε q 0 0) else 0

/-- The covector at rest has square `−1`. -/
theorem restCovector_unit {U : Coord 3 → ℝ} {ε : ℝ} {q : Coord 4} (h : |2 * ε * static U q| < 1) :
    ∑ a, ∑ b, inverseMetric (newtonMetric U ε) q a b * restCovector U ε q a * restCovector U ε q b = -1 := by
  obtain ⟨h1, h2⟩ := abs_lt.1 h
  have p1 : 0 < 1 + 2 * ε * static U q := by linarith
  have hd : ∀ i : Fin 4, (if i = 0 then -(1 + 2 * ε * static U q) else 1 - 2 * ε * static U q) ≠ 0 := by
    intro i; split_ifs
    · exact neg_ne_zero.2 p1.ne'
    · linarith
  have hinv := inverseMetric_diagonal
    (d := fun q i => if i = 0 then -(1 + 2 * ε * static U q) else 1 - 2 * ε * static U q) (p := q) hd
  rw [show (fun q => Matrix.diagonal fun i : Fin 4 =>
    if i = 0 then -(1 + 2 * ε * static U q) else 1 - 2 * ε * static U q) = newtonMetric U ε from
    funext fun q => (newtonMetric_eq U ε q).symm] at hinv
  rw [hinv]
  have hs := Real.mul_self_sqrt p1.le
  simp only [restCovector, newtonMetric_eq, Matrix.diagonal_apply, Fin.sum_univ_four]
  simp
  rw [mul_assoc]
  have h' : √(1 + 2 * ε * static U q) * √(1 + 2 * ε * static U q) = 1 + 2 * ε * static U q := hs
  rw [h', inv_mul_eq_div, div_eq_iff (by linarith)]
  ring

/-- The stress tensor `ε ρ u_a u_b` of dust at rest with density `ε ρ`. -/
def dust (U ρ : Coord 3 → ℝ) (ε : ℝ) (q : Coord 4) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun a b => ε * (ρ (space q) * (restCovector U ε q a * restCovector U ε q b))

theorem hasDerivAt_dust (U ρ : Coord 3 → ℝ) (p : Coord 4) (a b : Fin 4) :
    HasDerivAt (fun ε => dust U ρ ε p a b) (if a = 0 ∧ b = 0 then ρ (space p) else 0) 0 := by
  have hc : ∀ a, ContinuousAt (fun ε => restCovector U ε p a) 0 := by
    intro a
    unfold restCovector
    split_ifs
    · refine (Real.continuous_sqrt.comp ?_).neg.continuousAt
      simp only [newtonMetric, perturb, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      fun_prop
    · exact continuousAt_const
  have := hasDerivAt_id_mul (f := fun ε => ρ (space p) * (restCovector U ε p a * restCovector U ε p b))
    (continuousAt_const.mul ((hc a).mul (hc b)))
  refine HasDerivAt.congr_deriv (f := fun ε => dust U ρ ε p a b) this ?_
  by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> simp [restCovector, newtonMetric_eq, ha, hb]

/-- **Einstein's equations with dust are Poisson's equation to first order.** For `U` of class `C²` at the point, all ten
components of `G_{ab} = κ T_{ab}` hold to first order in `ε`, for the metric `η − 2 ε U (dt² + dx² + dy² + dz²)` and dust at
rest of density `ε ρ`, exactly when `ΔU = (κ/2) ρ`. -/
theorem einstein_dust_iff_poisson {U : Coord 3 → ℝ} {p : Coord 4} (hU : ContDiffAt ℝ 2 U (space p))
    (ρ : Coord 3 → ℝ) (κ : ℝ) :
    (∀ a b, HasDerivAt (fun ε => einsteinTensor (newtonMetric U ε) a b p - κ * dust U ρ ε p a b) 0 0) ↔
      laplacian U (space p) = κ / 2 * ρ (space p) := by
  have h : ∀ a b, HasDerivAt (fun ε => einsteinTensor (newtonMetric U ε) a b p - κ * dust U ρ ε p a b)
      (if a = 0 ∧ b = 0 then 2 * laplacian U (space p) - κ * ρ (space p) else 0) 0 := by
    intro a b
    have := (hasDerivAt_einstein_newton hU a b).fun_sub ((hasDerivAt_dust U ρ p a b).const_mul κ)
    refine this.congr_deriv ?_
    split_ifs <;> ring
  constructor
  · intro h0
    have := (h 0 0).unique (h0 0 0)
    simp at this
    linarith
  · intro hP a b
    have := h a b
    rwa [show (if a = 0 ∧ b = 0 then 2 * laplacian U (space p) - κ * ρ (space p) else 0) = 0 by
      split_ifs
      · rw [hP]; ring
      · rfl] at this

/-- With `κ = 8πG` the first-order equation is Poisson's equation `ΔU = 4πG ρ`. -/
theorem poisson {U : Coord 3 → ℝ} {p : Coord 4} (hU : ContDiffAt ℝ 2 U (space p)) (ρ : Coord 3 → ℝ) (G : ℝ) :
    (∀ a b, HasDerivAt
      (fun ε => einsteinTensor (newtonMetric U ε) a b p - 8 * Real.pi * G * dust U ρ ε p a b) 0 0) ↔
      laplacian U (space p) = 4 * Real.pi * G * ρ (space p) := by
  rw [einstein_dust_iff_poisson hU]
  constructor <;> intro h <;> rw [h] <;> ring

/-! ## Slow geodesics -/

section Geodesic

variable {n : ℕ} {E : Matrix (Fin n) (Fin n) ℝ} {h : MetricField n} {x : Coord n}

theorem tendsto_symC (hE : E.det ≠ 0) (hh : ∀ a b, ContDiffAt ℝ 2 (fun q => h q a b) x) (k i j : Fin n) :
    ContinuousAt (fun q : ℝ × Coord n => symC E h q.1 k i j q.2) (0, x) := by
  have hhc : ContinuousAt h x := by
    refine continuousAt_pi.2 fun a => continuousAt_pi.2 fun b => (hh a b).continuousAt
  have hg : ContinuousAt (fun q : ℝ × Coord n => perturb E h q.1 q.2) (0, x) := by
    unfold perturb
    exact continuousAt_const.add (continuousAt_fst.smul (ContinuousAt.comp (f := Prod.snd) hhc continuousAt_snd))
  have hd : (perturb E h 0 x).det ≠ 0 := by simpa [perturb] using hE
  have hi : ContinuousAt (fun q : ℝ × Coord n => (perturb E h q.1 q.2)⁻¹) (0, x) := by
    have he : (fun q : ℝ × Coord n => (perturb E h q.1 q.2)⁻¹) =
        fun q => ((perturb E h q.1 q.2).det)⁻¹ • (perturb E h q.1 q.2).adjugate := by
      funext q; rw [Matrix.inv_def, Ring.inverse_eq_inv']
    rw [he]
    have c1 : Continuous fun M : Matrix (Fin n) (Fin n) ℝ => M.det := Continuous.matrix_det continuous_id
    have c2 : Continuous fun M : Matrix (Fin n) (Fin n) ℝ => M.adjugate := Continuous.matrix_adjugate continuous_id
    exact ((c1.continuousAt.comp hg).inv₀ hd).smul (c2.continuousAt.comp hg)
  unfold symC
  refine continuousAt_const.mul (tendsto_finsetSum _ fun l _ => ?_)
  exact ((continuous_id.matrix_elem k l).continuousAt.comp hi).mul
    (ContinuousAt.comp (f := Prod.snd) (g := lowered h l i j) (x := ((0 : ℝ), x))
      (differentiableAt_lowered hh l i j).continuousAt continuousAt_snd)

/-- **Geodesics of a weak field.** Let `γ_ε` satisfy the geodesic equation of `E + ε h` at the parameter `t`, with position
tending to `x` and velocity tending to `v` as `ε → 0`. Then its acceleration divided by `ε` tends to `−Γ¹^k_{ij}(x) v^i v^j`,
with `Γ¹` the first-order Christoffel symbols. -/
theorem geodesic_first_order (hE : E.det ≠ 0) (hh : ∀ a b, ContDiffAt ℝ 2 (fun q => h q a b) x)
    {γ : ℝ → ℝ → Coord n} {t : ℝ} {v : Coord n}
    (hγ : ∀ᶠ ε in 𝓝[≠] (0 : ℝ), ∀ k, Covariance.geodesicResidual (perturb E h ε) (γ ε) t k = 0)
    (hx : Tendsto (fun ε => γ ε t) (𝓝[≠] 0) (𝓝 x))
    (hv : ∀ i, Tendsto (fun ε => deriv (fun s => γ ε s i) t) (𝓝[≠] 0) (𝓝 (v i))) (k : Fin n) :
    Tendsto (fun ε => deriv (fun u => deriv (fun s => γ ε s k) u) t / ε) (𝓝[≠] 0)
      (𝓝 (-∑ i, ∑ j, linChristoffel E h k i j x * v i * v j)) := by
  have hp : Tendsto (fun ε : ℝ => (ε, γ ε t)) (𝓝[≠] 0) (𝓝 (0, x)) :=
    (tendsto_id.mono_left nhdsWithin_le_nhds).prodMk_nhds hx
  have h0 : ∀ i j, symC E h 0 k i j x = linChristoffel E h k i j x := fun i j => by
    simp only [symC, linChristoffel, inv_perturb_zero]
  have hlim : Tendsto (fun ε => -∑ i, ∑ j, symC E h ε k i j (γ ε t) * deriv (fun s => γ ε s i) t *
      deriv (fun s => γ ε s j) t) (𝓝[≠] 0) (𝓝 (-∑ i, ∑ j, linChristoffel E h k i j x * v i * v j)) := by
    refine (tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => ?_).neg
    rw [← h0]
    exact (((tendsto_symC hE hh k i j).tendsto.comp hp).mul (hv i)).mul (hv j)
  refine hlim.congr' ?_
  filter_upwards [hγ, self_mem_nhdsWithin] with ε hε hne
  have hne' : ε ≠ 0 := hne
  have h1 := hε k
  simp only [Covariance.geodesicResidual, christoffel_perturb] at h1
  rw [eq_div_iff hne', neg_mul, Finset.sum_mul, eq_comm, ← sub_eq_zero, sub_neg_eq_add, ← h1]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- Through every point, with every velocity, there is for each `ε` a curve that satisfies the geodesic equation of
`E + ε h` at parameter `0`. -/
theorem exists_geodesic_at (g : MetricField n) (x v : Coord n) :
    ∃ γ : ℝ → Coord n, γ 0 = x ∧ (∀ i, deriv (fun s => γ s i) 0 = v i) ∧
      ∀ k, Covariance.geodesicResidual g γ 0 k = 0 := by
  let a : Coord n := fun k => -∑ i, ∑ j, christoffel g k i j x * v i * v j
  have hd : ∀ k s, HasDerivAt (fun s : ℝ => x k + s * v k + s ^ 2 / 2 * a k) (v k + s * a k) s := by
    intro k s
    have h1 := ((hasDerivAt_id s).mul_const (v k)).const_add (x k)
    have h2 := (((hasDerivAt_pow 2 s).div_const 2).mul_const (a k))
    refine (h1.add h2).congr_deriv ?_
    push_cast
    ring
  have hd2 : ∀ k s, deriv (fun s : ℝ => x k + s * v k + s ^ 2 / 2 * a k) s = v k + s * a k := fun k s => (hd k s).deriv
  refine ⟨fun s k => x k + s * v k + s ^ 2 / 2 * a k, by funext k; simp, fun i => by rw [hd2]; simp, fun k => ?_⟩
  have h3 : deriv (fun s : ℝ => v k + s * a k) 0 = a k := by
    have := (((hasDerivAt_id (0 : ℝ)).mul_const (a k)).const_add (v k)).deriv
    exact this.trans (one_mul _)
  simp only [Covariance.geodesicResidual, hd2, h3, zero_mul, add_zero]
  simp [a]

end Geodesic

/-- The velocity of a particle at rest. -/
def atRest : Coord 4 := ![1, 0, 0, 0]

theorem linChristoffel_newton {U : Coord 3 → ℝ} {x : Coord 4} (hU : DifferentiableAt ℝ U (space x)) (i : Fin 3) :
    linChristoffel (eta 4) (newtonField U) i.succ 0 0 x = coordPartial i U (space x) := by
  have h0 := coordPartial_static_zero hU
  have h1 := coordPartial_static_succ hU
  rw [linChristoffel, eta_inv, ← h1]
  simp only [lowered, coordPartial_newtonField, h0]
  fin_cases i <;> simp [eta, Matrix.diagonal_apply]

/-- **Newton's equation of motion.** Let `γ_ε` satisfy the geodesic equation of `η − 2 ε U (dt² + dx² + dy² + dz²)` at the
parameter `t`, with position tending to `x` and velocity tending to that of a particle at rest as `ε → 0`. Then the space
part of its acceleration divided by `ε` tends to `−grad U`. -/
theorem newton_acceleration {U : Coord 3 → ℝ} {x : Coord 4} (hU : ContDiffAt ℝ 2 U (space x))
    {γ : ℝ → ℝ → Coord 4} {t : ℝ}
    (hγ : ∀ᶠ ε in 𝓝[≠] (0 : ℝ), ∀ k, Covariance.geodesicResidual (newtonMetric U ε) (γ ε) t k = 0)
    (hx : Tendsto (fun ε => γ ε t) (𝓝[≠] 0) (𝓝 x))
    (hv : ∀ i, Tendsto (fun ε => deriv (fun s => γ ε s i) t) (𝓝[≠] 0) (𝓝 (atRest i))) (i : Fin 3) :
    Tendsto (fun ε => deriv (fun u => deriv (fun s => γ ε s i.succ) u) t / ε) (𝓝[≠] 0)
      (𝓝 (-coordPartial i U (space x))) := by
  have := geodesic_first_order eta_det_ne (contDiffAt_newtonField hU) hγ hx hv i.succ
  convert this using 2
  rw [← linChristoffel_newton (hU.differentiableAt (by norm_num)) i]
  simp [atRest, Fin.sum_univ_four]

/-- Newton's equation of motion for families of geodesics. -/
theorem newton_of_isGeodesic {U : Coord 3 → ℝ} {x : Coord 4} (hU : ContDiffAt ℝ 2 U (space x))
    {γ : ℝ → ℝ → Coord 4} {t : ℝ} (hγ : ∀ᶠ ε in 𝓝[≠] (0 : ℝ), IsGeodesic (newtonMetric U ε) (γ ε))
    (hx : Tendsto (fun ε => γ ε t) (𝓝[≠] 0) (𝓝 x))
    (hv : ∀ i, Tendsto (fun ε => deriv (fun s => γ ε s i) t) (𝓝[≠] 0) (𝓝 (atRest i))) (i : Fin 3) :
    Tendsto (fun ε => deriv (fun u => deriv (fun s => γ ε s i.succ) u) t / ε) (𝓝[≠] 0)
      (𝓝 (-coordPartial i U (space x))) :=
  newton_acceleration hU (hγ.mono fun _ h => h t) hx hv i

/-- The hypotheses of `newton_acceleration` are met at every point by curves through it that start at rest. -/
theorem exists_newton_family (U : Coord 3 → ℝ) (x : Coord 4) :
    ∃ γ : ℝ → ℝ → Coord 4, (∀ ε k, Covariance.geodesicResidual (newtonMetric U ε) (γ ε) 0 k = 0) ∧
      (∀ ε, γ ε 0 = x) ∧ ∀ ε i, deriv (fun s => γ ε s i) 0 = atRest i := by
  choose γ h1 h2 h3 using fun ε => exists_geodesic_at (newtonMetric U ε) x atRest
  exact ⟨γ, h3, h1, h2⟩

/-! ## The inverse-square law -/

/-- The distance to the origin. -/
def radius (x : Coord 3) : ℝ := √(x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2)

/-- The potential `−M/r` of a mass at the origin. -/
def pointMass (M : ℝ) (x : Coord 3) : ℝ := -M / radius x

section PointMass

variable {x : Coord 3} (hx : x ≠ 0)

include hx

theorem radius_sq_pos : 0 < x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
  by_contra h
  apply hx
  have h0 : x 0 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]
  have h1 : x 1 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]
  have h2 : x 2 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]
  funext i; fin_cases i <;> simp [h0, h1, h2]

theorem radius_ne : radius x ≠ 0 := (Real.sqrt_pos.2 (radius_sq_pos hx)).ne'

theorem contDiffAt_radius : ContDiffAt ℝ 2 radius x :=
  ContDiffAt.sqrt (by fun_prop) (radius_sq_pos hx).ne'

theorem coordPartial_radius (i : Fin 3) : coordPartial i radius x = x i / radius x := by
  have hd : DifferentiableAt ℝ (fun x : Coord 3 => x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) x := by fun_prop
  have hc : ∀ j : Fin 3, DifferentiableAt ℝ (fun x : Coord 3 => x j) x := fun j => by fun_prop
  have hq : coordPartial i (fun x : Coord 3 => x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) x = 2 * x i := by
    rw [coordPartial_add ((hc 0).fun_pow 2 |>.fun_add ((hc 1).fun_pow 2)) ((hc 2).fun_pow 2),
      coordPartial_add ((hc 0).fun_pow 2) ((hc 1).fun_pow 2), coordPartial_pow (hc 0), coordPartial_pow (hc 1),
      coordPartial_pow (hc 2)]
    fin_cases i <;> simp
  have hs := Real.hasDerivAt_sqrt (radius_sq_pos hx).ne'
  change coordPartial i (fun y => √(y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2)) x = _
  rw [coordPartial_real_comp hs.differentiableAt hd, hs.deriv, hq]
  have := radius_ne hx
  rw [radius] at this ⊢
  field_simp

theorem contDiffAt_pointMass (M : ℝ) : ContDiffAt ℝ 2 (pointMass M) x :=
  contDiffAt_const.div (contDiffAt_radius hx) (radius_ne hx)

/-- The gradient of `−M/r` is `M x/r³`. -/
theorem coordPartial_pointMass (M : ℝ) (i : Fin 3) : coordPartial i (pointMass M) x = M * x i / radius x ^ 3 := by
  have h0 := radius_ne hx
  have hr := (contDiffAt_radius hx).differentiableAt (by norm_num)
  change coordPartial i (fun y => -M / radius y) x = _
  rw [coordPartial_div (differentiableAt_const _) hr h0, coordPartial_const, coordPartial_radius hx]
  field_simp
  ring

/-- **The potential of a point mass is harmonic away from the mass**: the vacuum equations hold to first order. -/
theorem laplacian_pointMass (M : ℝ) : laplacian (pointMass M) x = 0 := by
  have h0 := radius_ne hx
  have hr := (contDiffAt_radius hx).differentiableAt (by norm_num)
  have hsq : radius x ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := Real.sq_sqrt (radius_sq_pos hx).le
  have h : ∀ i, coordPartial i (coordPartial i (pointMass M)) x =
      M / radius x ^ 3 - 3 * M * x i ^ 2 / radius x ^ 5 := by
    intro i
    have hev : coordPartial i (pointMass M) =ᶠ[𝓝 x] fun y => M * y i / radius y ^ 3 := by
      filter_upwards [isOpen_ne.mem_nhds hx] with y hy using coordPartial_pointMass hy M i
    rw [coordPartial_congr hev, coordPartial_div (by fun_prop) (hr.fun_pow 3) (pow_ne_zero 3 h0), coordPartial_pow hr,
      coordPartial_const_mul, coordPartial_coord, coordPartial_radius hx]
    simp
    field_simp
  simp only [laplacian, h, Fin.sum_univ_three]
  field_simp
  linear_combination 3 * M * hsq

end PointMass

/-- **Newton's law of gravitation**: slow geodesics of `η + (2 ε M/r)(dt² + dx² + dy² + dz²)` near `x` have acceleration
`−ε M x/r³` to first order in `ε`. -/
theorem inverse_square_law (M : ℝ) {x : Coord 4} (hx0 : space x ≠ 0) {γ : ℝ → ℝ → Coord 4} {t : ℝ}
    (hγ : ∀ᶠ ε in 𝓝[≠] (0 : ℝ), ∀ k, Covariance.geodesicResidual (newtonMetric (pointMass M) ε) (γ ε) t k = 0)
    (hx : Tendsto (fun ε => γ ε t) (𝓝[≠] 0) (𝓝 x))
    (hv : ∀ i, Tendsto (fun ε => deriv (fun s => γ ε s i) t) (𝓝[≠] 0) (𝓝 (atRest i))) (i : Fin 3) :
    Tendsto (fun ε => deriv (fun u => deriv (fun s => γ ε s i.succ) u) t / ε) (𝓝[≠] 0)
      (𝓝 (-(M * space x i / radius (space x) ^ 3))) := by
  rw [← coordPartial_pointMass hx0]
  exact newton_acceleration (contDiffAt_pointMass hx0 M) hγ hx hv i

end RH.GravityLaw.Linearised
