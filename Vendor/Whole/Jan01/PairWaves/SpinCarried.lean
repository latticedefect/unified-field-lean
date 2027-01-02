import Vendor.Whole.Jan01.PairWaves.SpinKept
import Vendor.Whole.Dec24.GravityLaw.Covariance.Fields

/-!
# The spin of a falling body, in all coordinates and along its whole path

Tom, 2027-01-02: "Derive the spin".

* `carry g γ A`: how a vector `A` changes along a path, as one who falls freely sees it. **`carry_pullback`**: it is a vector itself. `carry_clock`: a change of the clock changes it by the rate of the clock.
* **`pair_d`**: the product of two vectors by the metric changes only by what each of them changes. So lengths and angles are kept by what is carried.
* `spin4`: the spin as a vector of space and time at right angles to the velocity. `spin_level`: in coordinates of free fall it changes only along the path, by the push on the body times the spin.
* `Spins G γ A T`: at the time `T` the path `γ` with the vector `A` is that of a small body with the spin `A`. **`spin_carried`**: then in all coordinates the spin changes only along the path, and is at right angles to it.

**What it teaches.** That is the rule of Fermi and Walker for what does not turn. Here it is no rule for a gyroscope that is put in; it is what `spin_kept` says in any coordinates.

**Triviality check.** The two general facts, `carry_pullback` and `pair_d`, are in every book on the subject; the tree had them for geodesics and for the metric alone.
-/

set_option autoImplicit false

noncomputable section

namespace RH.PairWaves

open Filter Topology Set RH.GravityLaw RH.GravityLaw.Calculus RH.GravityLaw.Linearised
open scoped ContDiff Matrix

/-! ## 1. How a vector changes along a path -/

section carry
variable {n : ℕ} {g : MetricField n} {φ : Coord n → Coord n} {U V : Set (Coord n)} {γ A B : ℝ → Coord n} {t : ℝ}

/-- **The change of the vector `A` along the path `γ`**, as one who falls freely sees it: nought if it is carried in parallel. -/
def carry (g : MetricField n) (γ A : ℝ → Coord n) (t : ℝ) (k : Fin n) : ℝ := deriv (fun u => A u k) t + ∑ i, ∑ j, christoffel g k i j (γ t) * deriv (fun v => γ v i) t * A t j

/-- **It is a vector**: in other coordinates it goes over as `A` does. -/
theorem carry_pullback (hφ : Covariance.IsLocalChange φ U V) (hg : Covariance.IsMetricOn g V) (hγ : DifferentiableAt ℝ γ t) (hA : DifferentiableAt ℝ A t) (ht : γ t ∈ U) :
    carry g (fun u => φ (γ u)) (fun u => jacobian φ (γ u) *ᵥ A u) t = jacobian φ (γ t) *ᵥ carry (pullback φ g) γ A t := by
  have hJ : Covariance.DiffM (jacobian φ) (γ t) := (hφ.smooth_jac ht).diffM (by norm_num)
  obtain ⟨v, hv⟩ : ∃ v : Fin n → ℝ, v = fun i => deriv (fun w => γ w i) t := ⟨_, rfl⟩
  have hv' : ∀ i, deriv (fun w => γ w i) t = v i := fun i => by rw [hv]
  have hAd := fun i => differentiableAt_pi.1 hA i
  have first : ∀ a, deriv (fun w => φ (γ w) a) t = ∑ i, v i * jacobian φ (γ t) a i := fun a => by
    have := (Covariance.hasDerivAt_along (f := fun q => φ q a) (differentiableAt_pi.1 (hφ.differentiableAt ht) a) hγ).deriv
    simp only [hv'] at this; exact this
  have second : ∀ c, deriv (fun u => ∑ k, jacobian φ (γ u) c k * A u k) t = ∑ k, ((∑ i, v i * Covariance.dM i (jacobian φ) (γ t) c k) * A t k + jacobian φ (γ t) c k * deriv (fun u => A u k) t) := fun c => by
    have := HasDerivAt.fun_sum (u := Finset.univ) fun k (_ : k ∈ Finset.univ) => (Covariance.hasDerivAt_along (f := fun q => jacobian φ q c k) (hJ c k) hγ).fun_mul (hAd k).hasDerivAt
    simp only [hv'] at this; exact this.deriv
  ext c
  simp only [carry, first, hv', Matrix.mulVec, dotProduct]
  rw [show deriv (fun u => ∑ k, jacobian φ (γ u) c k * A u k) t = _ from second c]
  have L : ∑ a, ∑ b, christoffel g c a b (φ (γ t)) * (∑ i, v i * jacobian φ (γ t) a i) * (∑ j, jacobian φ (γ t) b j * A t j) =
      ∑ i, ∑ j, v i * A t j * ∑ a, ∑ b, jacobian φ (γ t) a i * jacobian φ (γ t) b j * christoffel g c a b (φ (γ t)) := by
    simp only [Finset.mul_sum, Finset.sum_mul]
    calc _ = ∑ a, ∑ b, ∑ i, ∑ j, christoffel g c a b (φ (γ t)) * (v i * jacobian φ (γ t) a i) * (jacobian φ (γ t) b j * A t j) := Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => Finset.sum_comm
      _ = ∑ a, ∑ i, ∑ b, ∑ j, christoffel g c a b (φ (γ t)) * (v i * jacobian φ (γ t) a i) * (jacobian φ (γ t) b j * A t j) := Finset.sum_congr rfl fun a _ => Finset.sum_comm
      _ = ∑ i, ∑ a, ∑ b, ∑ j, christoffel g c a b (φ (γ t)) * (v i * jacobian φ (γ t) a i) * (jacobian φ (γ t) b j * A t j) := Finset.sum_comm
      _ = ∑ i, ∑ a, ∑ j, ∑ b, christoffel g c a b (φ (γ t)) * (v i * jacobian φ (γ t) a i) * (jacobian φ (γ t) b j * A t j) := Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ => Finset.sum_comm
      _ = ∑ i, ∑ j, ∑ a, ∑ b, christoffel g c a b (φ (γ t)) * (v i * jacobian φ (γ t) a i) * (jacobian φ (γ t) b j * A t j) := Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  have R : ∑ k, jacobian φ (γ t) c k * ∑ i, ∑ j, christoffel (pullback φ g) k i j (γ t) * v i * A t j = ∑ i, ∑ j, v i * A t j * ∑ k, jacobian φ (γ t) c k * christoffel (pullback φ g) k i j (γ t) := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
  have S : ∑ k, (∑ i, v i * Covariance.dM i (jacobian φ) (γ t) c k) * A t k = ∑ i, ∑ j, v i * A t j * coordPartial i (coordPartial j (fun q => φ q c)) (γ t) := by
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    change _ = v i * A t j * Covariance.dM i (jacobian φ) (γ t) c j
    ring
  rw [L]
  simp only [mul_add, Finset.sum_add_distrib]
  rw [R, S]
  simp only [Covariance.christoffel_pullback hφ hg ht, mul_add, Finset.sum_add_distrib]
  ring

/-- A change of the clock changes it by the rate of the clock. -/
theorem carry_clock {θ : ℝ → ℝ} (hγ : DifferentiableAt ℝ γ (θ t)) (hA : DifferentiableAt ℝ A (θ t)) (hθ : DifferentiableAt ℝ θ t) : carry g (fun u => γ (θ u)) (fun u => A (θ u)) t = deriv θ t • carry g γ A (θ t) := by
  have d : ∀ {C : ℝ → Coord n}, DifferentiableAt ℝ C (θ t) → ∀ k, deriv (fun u => C (θ u) k) t = deriv (fun u => C u k) (θ t) * deriv θ t := fun {C} hC k => ((differentiableAt_pi.1 hC k).hasDerivAt.comp t hθ.hasDerivAt).deriv
  funext k
  simp only [carry, d hγ, d hA, Pi.smul_apply, smul_eq_mul, mul_add, Finset.mul_sum]
  congr 1
  · ring
  · exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem carry_congr {γ' A' : ℝ → Coord n} (h1 : γ =ᶠ[𝓝 t] γ') (h2 : A =ᶠ[𝓝 t] A') : carry g γ A t = carry g γ' A' t := by
  funext k
  have e1 : ∀ k, (fun u => γ u k) =ᶠ[𝓝 t] fun u => γ' u k := fun k => h1.mono fun u hu => congrFun hu k
  have e2 : ∀ k, (fun u => A u k) =ᶠ[𝓝 t] fun u => A' u k := fun k => h2.mono fun u hu => congrFun hu k
  simp only [carry, fun k => (e1 k).deriv_eq, fun k => (e2 k).deriv_eq, h1.self_of_nhds, h2.self_of_nhds]

/-- The product of two vectors by the metric. -/
def pair (g : MetricField n) (p A B : Coord n) : ℝ := A ⬝ᵥ (g p *ᵥ B)

theorem pair_add (p A B C : Coord n) : pair g p A (B + C) = pair g p A B + pair g p A C ∧ pair g p (A + B) C = pair g p A C + pair g p B C := ⟨by rw [pair, Matrix.mulVec_add, dotProduct_add]; rfl, by rw [pair, add_dotProduct]; rfl⟩
theorem pair_smul (p A B : Coord n) (c : ℝ) : pair g p A (c • B) = c * pair g p A B ∧ pair g p (c • A) B = c * pair g p A B := ⟨by rw [pair, Matrix.mulVec_smul, dotProduct_smul]; rfl, by rw [pair, smul_dotProduct]; rfl⟩
theorem pair_comm {p : Coord n} (h : (g p).IsSymm) (A B : Coord n) : pair g p A B = pair g p B A := by
  rw [pair, pair, Matrix.dotProduct_mulVec, dotProduct_comm, ← Matrix.mulVec_transpose, h.eq]

/-- **The metric is the same all along**: the product of two vectors changes only by what each of them changes. -/
theorem pair_d (hg : Covariance.IsMetricOn g V) (hV : IsOpen V) (hγ : DifferentiableAt ℝ γ t) (hA : DifferentiableAt ℝ A t) (hB : DifferentiableAt ℝ B t) (ht : γ t ∈ V) :
    HasDerivAt (fun u => pair g (γ u) (A u) (B u)) (pair g (γ t) (carry g γ A t) (B t) + pair g (γ t) (A t) (carry g γ B t)) t := by
  have hA' := fun i => (differentiableAt_pi.1 hA i).hasDerivAt
  have hB' := fun i => (differentiableAt_pi.1 hB i).hasDerivAt
  have hG := fun i j => Covariance.hasDerivAt_along (f := fun q => g q i j) ((hg.smooth _ ht i j).differentiableAt (by norm_num)) hγ
  have e : (fun u => pair g (γ u) (A u) (B u)) = fun u => ∑ i, ∑ j, A u i * (g (γ u) i j * B u j) := funext fun u => by simp only [pair, dotProduct, Matrix.mulVec, Finset.mul_sum]
  rw [e]
  refine (HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ => (hA' i).fun_mul ((hG i j).fun_mul (hB' j))).congr_deriv ?_
  -- what the metric changes by is what the symbols give
  have low : ∀ m i j, ∑ k, g (γ t) m k * christoffel g k i j (γ t) = (1 / 2 : ℝ) * lowered g m i j (γ t) := fun m i j => by
    have inv : g (γ t) * (g (γ t))⁻¹ = 1 := Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 (hg.nondeg _ ht))
    have : ∀ k, g (γ t) m k * christoffel g k i j (γ t) = (1 / 2 : ℝ) * ∑ l, g (γ t) m k * (g (γ t))⁻¹ k l * lowered g l i j (γ t) := fun k => by
      change g (γ t) m k * ((1 / 2 : ℝ) * ∑ l, (g (γ t))⁻¹ k l * lowered g l i j (γ t)) = _
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ => by ring
    rw [Finset.sum_congr rfl fun k _ => this k, ← Finset.mul_sum, Finset.sum_comm]
    congr 1
    have h2 : ∀ l, ∑ k, g (γ t) m k * (g (γ t))⁻¹ k l * lowered g l i j (γ t) = (1 : Matrix (Fin n) (Fin n) ℝ) m l * lowered g l i j (γ t) := fun l => by rw [← Finset.sum_mul, ← inv, Matrix.mul_apply]
    rw [Finset.sum_congr rfl fun l _ => h2 l]; simp [Matrix.one_apply]
  have sy : ∀ i j, g (γ t) i j = g (γ t) j i := fun i j => (hg.symm _ ht).apply j i
  have syd : ∀ k i j, coordPartial k (fun q => g q i j) (γ t) = coordPartial k (fun q => g q j i) (γ t) := fun k i j => Covariance.coordPartial_congr k (by filter_upwards [hV.mem_nhds ht] with q hq using (hg.symm _ hq).apply j i)
  obtain ⟨v, hv⟩ : ∃ v : Fin n → ℝ, v = fun i => deriv (fun w => γ w i) t := ⟨_, rfl⟩
  have hv' : ∀ i, deriv (fun w => γ w i) t = v i := fun i => by rw [hv]
  have half : ∀ C D : Coord n, ∑ i, D i * ∑ k, g (γ t) i k * ∑ x, ∑ j, christoffel g k x j (γ t) * v x * C j = ∑ x, ∑ i, ∑ j, v x * (D i * C j * ((1 / 2 : ℝ) * lowered g i x j (γ t))) := fun C D => by
    have h1 : ∀ i, ∑ k, g (γ t) i k * ∑ x, ∑ j, christoffel g k x j (γ t) * v x * C j = ∑ x, ∑ j, v x * C j * ((1 / 2 : ℝ) * lowered g i x j (γ t)) := fun i => by
      simp only [← low, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
    rw [Finset.sum_congr rfl fun i _ => by rw [h1 i]]
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have p1 : pair g (γ t) (A t) (carry g γ B t) = (∑ i, ∑ j, A t i * (g (γ t) i j * deriv (fun u => B u j) t)) + ∑ x, ∑ i, ∑ j, v x * (A t i * B t j * ((1 / 2 : ℝ) * lowered g i x j (γ t))) := by
    rw [← half (B t) (A t)]
    simp only [pair, dotProduct, Matrix.mulVec, carry, hv', mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  have p2 : pair g (γ t) (carry g γ A t) (B t) = (∑ i, ∑ j, B t i * (g (γ t) i j * deriv (fun u => A u j) t)) + ∑ x, ∑ i, ∑ j, v x * (B t i * A t j * ((1 / 2 : ℝ) * lowered g i x j (γ t))) := by
    rw [pair_comm (hg.symm _ ht), ← half (A t) (B t)]
    simp only [pair, dotProduct, Matrix.mulVec, carry, hv', mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  have sw1 : ∑ i, ∑ j, B t i * (g (γ t) i j * deriv (fun u => A u j) t) = ∑ i, ∑ j, deriv (fun u => A u i) t * (g (γ t) i j * B t j) := by
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [sy j i]; ring
  have sw2 : ∑ x, ∑ i, ∑ j, v x * (B t i * A t j * ((1 / 2 : ℝ) * lowered g i x j (γ t))) = ∑ x, ∑ i, ∑ j, v x * (A t i * B t j * ((1 / 2 : ℝ) * lowered g j x i (γ t))) := Finset.sum_congr rfl fun x _ => by
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have sum : ∑ i, ∑ j, A t i * ((∑ x, v x * coordPartial x (fun q => g q i j) (γ t)) * B t j) = ∑ x, ∑ i, ∑ j, (v x * (A t i * B t j * ((1 / 2 : ℝ) * lowered g j x i (γ t))) + v x * (A t i * B t j * ((1 / 2 : ℝ) * lowered g i x j (γ t)))) := by
    simp only [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_congr rfl fun i _ => Finset.sum_comm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [lowered]
    rw [syd x j i, syd i x j, syd j x i]; ring
  rw [p1, p2, sw1, sw2]
  simp only [Finset.sum_add_distrib] at sum
  simp only [hv', mul_add, Finset.sum_add_distrib]
  rw [sum]; ring
end carry

/-! ## 2. The spin as a vector of space and time -/

section spin
variable {G h : MetricField 4} {z S : ℝ → Coord 3}

/-- The spin as a vector of space and time: at right angles to the velocity. -/
def spin4 (z S : ℝ → Coord 3) (t : ℝ) : Coord 4 := ev (∑ i : Fin 3, deriv (fun t => z t i) t * S t i) (S t)

theorem spin4_smooth (hz : ContDiff ℝ ∞ z) (hS : ContDiff ℝ ∞ S) : ContDiff ℝ ∞ (spin4 z S) := by
  have c : ContDiff ℝ ∞ fun t => ∑ i : Fin 3, deriv (fun t => z t i) t * S t i := ContDiff.sum fun i _ => (contDiff_infty_iff_deriv.1 (comp_smooth hz i)).2.mul (comp_smooth hS i)
  exact (c.smul contDiff_const).add (inc.contDiff.comp hS)

theorem line_d (hz : ContDiff ℝ ∞ z) (t : ℝ) : deriv (fun u => worldline z u 0) t = 1 ∧ ∀ i : Fin 3, deriv (fun u => worldline z u i.succ) t = deriv (fun u => z u i) t := by
  refine ⟨?_, fun i => by simp only [worldline, ev_succ]⟩
  have : (fun v => worldline z v 0) = fun v => v := funext fun v => ev_zero v (z v)
  rw [this]; simp

/-- **In the coordinates of free fall the spin changes only along the path**, by the push on the body times the spin. -/
theorem spin_level {g : MetricField 4} (b : SpinningBody g h z S) : carry g (worldline z) (spin4 z S) 0 = (∑ i : Fin 3, deriv (deriv fun t => z t i) 0 * S 0 i) • fun k => deriv (fun u => worldline z u k) 0 := by
  have w0 : worldline z 0 = 0 := by rw [worldline, b.here]; simp [ev]
  have ch : ∀ k i j, christoffel g k i j (worldline z 0) = 0 := fun k i j => by rw [w0, christoffel]; simp [b.normal.still]
  have v := line_d b.path 0
  funext k
  simp only [carry, ch, zero_mul, Finset.sum_const_zero, add_zero, Pi.smul_apply, smul_eq_mul]
  refine Fin.cases ?_ (fun i => ?_) k
  · rw [v.1, mul_one]
    have e : (fun u => spin4 z S u 0) = fun t => ∑ i : Fin 3, deriv (fun t => z t i) t * S t i := funext fun u => ev_zero _ _
    rw [e]
    refine (HasDerivAt.fun_sum fun (i : Fin 3) _ => (((contDiff_infty_iff_deriv.1 (comp_smooth b.path i)).2.differentiable (by simp) 0).hasDerivAt.fun_mul ((comp_smooth b.spin i).differentiable (by simp) 0).hasDerivAt)).deriv.trans ?_
    exact Finset.sum_congr rfl fun i _ => by rw [b.rest i, zero_mul, add_zero]
  · rw [v.2, b.rest, mul_zero]
    have e : (fun u => spin4 z S u i.succ) = fun t => S t i := funext fun u => ev_succ _ _ i
    rw [e]; exact spin_kept b i

/-- **The path `γ` with the vector `A` is at the time `T` that of a small body with the spin `A`** in the metric `G` of the others: in the coordinates `φ` of one who falls freely there it is a `SpinningBody`, with a clock `θ` of its own. -/
def Spins (G : MetricField 4) (γ A : ℝ → Coord 4) (T : ℝ) : Prop :=
  ∃ (φ : Coord 4 → Coord 4) (U V : Set (Coord 4)) (h : MetricField 4) (z S : ℝ → Coord 3) (θ : ℝ → ℝ), Covariance.IsLocalChange φ U V ∧ Covariance.IsMetricOn G V ∧ (0 : Coord 4) ∈ U ∧ SpinningBody (pullback φ G) h z S ∧ DifferentiableAt ℝ θ T ∧ θ T = 0 ∧
    γ =ᶠ[𝓝 T] (fun u => φ (worldline z (θ u))) ∧ A =ᶠ[𝓝 T] fun u => jacobian φ (worldline z (θ u)) *ᵥ spin4 z S (θ u)

/-- **The spin of a falling body is carried along**: in all coordinates it changes only along the path, it is at right angles to the velocity, and both are smooth enough to go on with. -/
theorem spin_carried {γ A : ℝ → Coord 4} {T : ℝ} (s : Spins G γ A T) : DifferentiableAt ℝ γ T ∧ DifferentiableAt ℝ A T ∧ (∃ c : ℝ, carry G γ A T = c • fun k => deriv (fun u => γ u k) T) ∧ pair G (γ T) (A T) (fun k => deriv (fun u => γ u k) T) = 0 := by
  obtain ⟨φ, U, V, h, z, S, θ, hφ, hG, h0, b, hθ, θ0, e1, e2⟩ := s
  have w0 : worldline z 0 = 0 := by rw [worldline, b.here]; simp [ev]
  have wd : DifferentiableAt ℝ (worldline z) (θ T) := (worldline_smooth b.path).differentiable (by simp) _
  have sd : DifferentiableAt ℝ (spin4 z S) (θ T) := (spin4_smooth b.path b.spin).differentiable (by simp) _
  have mem : worldline z (θ T) ∈ U := by rw [θ0, w0]; exact h0
  have jd : Covariance.DiffM (jacobian φ) (worldline z (θ T)) := (hφ.smooth_jac mem).diffM (by norm_num)
  have g1 : DifferentiableAt ℝ (fun u => φ (worldline z u)) (θ T) := (hφ.differentiableAt mem).comp _ wd
  have a1 : DifferentiableAt ℝ (fun u => jacobian φ (worldline z u) *ᵥ spin4 z S u) (θ T) := by
    refine differentiableAt_pi.2 fun c => ?_
    simp only [Matrix.mulVec, dotProduct]
    exact DifferentiableAt.fun_sum fun k _ => (DifferentiableAt.comp (g := fun q => jacobian φ q c k) _ (jd c k) wd).fun_mul (differentiableAt_pi.1 sd k)
  have vel : (fun k => deriv (fun u => γ u k) T) = deriv θ T • (jacobian φ 0 *ᵥ fun k => deriv (fun u => worldline z u k) 0) := by
    funext c
    have e : (fun u => γ u c) =ᶠ[𝓝 T] fun u => φ (worldline z (θ u)) c := e1.mono fun u hu => congrFun hu c
    have dc : deriv (fun u => φ (worldline z (θ u)) c) T = deriv (fun x => φ (worldline z x) c) (θ T) * deriv θ T := ((differentiableAt_pi.1 g1 c).hasDerivAt.comp T hθ.hasDerivAt).deriv
    rw [e.deriv_eq, dc]
    have := (Covariance.hasDerivAt_along (f := fun q => φ q c) (differentiableAt_pi.1 (hφ.differentiableAt mem) c) wd).deriv
    rw [this, θ0, w0]; simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct]
    rw [mul_comm]; congr 1; exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  refine ⟨(g1.comp T hθ).congr_of_eventuallyEq e1, (a1.comp T hθ).congr_of_eventuallyEq e2, ⟨∑ i : Fin 3, deriv (deriv fun t => z t i) 0 * S 0 i, ?_⟩, ?_⟩
  · rw [carry_congr e1 e2, carry_clock (γ := fun u => φ (worldline z u)) (A := fun u => jacobian φ (worldline z u) *ᵥ spin4 z S u) g1 a1 hθ, carry_pullback hφ hG wd sd mem, θ0, spin_level b, w0, vel, Matrix.mulVec_smul, smul_comm]
  · have at0 : γ T = φ 0 ∧ A T = jacobian φ 0 *ᵥ spin4 z S 0 := ⟨e1.self_of_nhds.trans (by show φ (worldline z (θ T)) = φ 0; rw [θ0, w0]), e2.self_of_nhds.trans (by show jacobian φ (worldline z (θ T)) *ᵥ spin4 z S (θ T) = _; rw [θ0, w0])⟩
    have pb : ∀ X Y : Coord 4, pair G (φ 0) (jacobian φ 0 *ᵥ X) (jacobian φ 0 *ᵥ Y) = pair (pullback φ G) 0 X Y := fun X Y => by
      simp only [pair, pullback]
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec X, Matrix.vecMul_transpose]
    rw [at0.1, at0.2, vel, (pair_smul _ _ _ _).1, pb, pair, b.normal.flat]
    have v := line_d b.path 0
    have v1 : deriv (fun u => worldline z u 1) 0 = 0 := (v.2 0).trans (b.rest 0)
    have v2 : deriv (fun u => worldline z u 2) 0 = 0 := (v.2 1).trans (b.rest 1)
    have v3 : deriv (fun u => worldline z u 3) 0 = 0 := (v.2 2).trans (b.rest 2)
    have s0 : spin4 z S 0 0 = 0 := by rw [spin4, ev_zero]; exact Finset.sum_eq_zero fun i _ => by rw [b.rest i, zero_mul]
    simp [dotProduct, Matrix.mulVec, Fin.sum_univ_four, eta, Matrix.diagonal_apply, v.1, v1, v2, v3, s0]
end spin

end RH.PairWaves

end

#print axioms RH.PairWaves.carry_pullback
#print axioms RH.PairWaves.pair_d
#print axioms RH.PairWaves.spin_level
#print axioms RH.PairWaves.spin_carried
