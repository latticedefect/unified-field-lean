import Vendor.Whole.Dec24.GravityLaw.KerrGeodesic.General
import Vendor.Whole.Jan01.OneConstant.Split
import Vendor.Whole.Jan01.OneThread.Thread

/-!
# Matter falls freely because Einstein's equation holds

**In plain words.** Einstein's equation has two sides. The left side is kept by itself, whatever the metric. So the matter on the right must be kept too, and for matter without pressure that says how it moves: each grain goes along a geodesic, and no grain is lost. The law of motion is not put in beside the law of gravity; it is in it. The same holds for light: a stream of it goes along light rays. With pressure the push is the slope of the pressure. And two kinds of matter that trade energy must weigh alike.

* `speed g u i`: the change `∇_i u` of a velocity field. `pull g u`: its acceleration `∇_u u`. `spread g W u`: what is gained, `∇·(W u)`. `stream g W P u`: the stress `W u u + P g`.
* **`stream_div`**: `∇·(W u u + P g) = (∇·(W u)) u + W ∇_u u + ∂P`, in any dimension, for any metric.
* **`dust_falls`**: under Einstein's equation with the source `ρ u u`, `g(u, u) = c ≠ 0` a constant, `∇·(ρ u) = 0` and `ρ ∇_u u = 0`. **`grain_geodesic`**: so each grain's path is a geodesic.
* **`light_goes_straight`**: with `g(k, k) = 0`: `ρ ∇_k k = −(∇·(ρ k)) k`, along `k`: a light ray.
* **`pressure_pushes`**: with pressure and `g(u, u) = −1`: `(ρ + P) ∇_u u = −∂P − (u·∂P) u`.
* **`weigh_alike`**: two kinds of matter trade energy or momentum somewhere. If both stand in Einstein's equation with a constant `Λ`, their strengths are one.
* **`law_falls`**: the same from any law of gravity that is a form, turns with the frame and reads the curvature (`RH.OneThread.Number`).

**What it teaches.** That all bodies fall alike is here twice: the path of a grain does not ask what it is made of, and what trades energy weighs alike. Both are Bianchi's identity.

**What it is not.** The matter is a smooth stream with a velocity at each place, not a single body, and it must not cross itself. The metric has three derivatives. That a small body of any make follows a geodesic is a deeper theorem and is not here. The result is classical (Einstein and Grommer 1927). Before this the tree had free fall from Einstein's equation to first order only (`RH.ShrinkingPair.einstein_gives_the_pull`).

Lead: `DustMotion`, `CommonCoupling` of github.com/emad-ii/physics, pull request 10, in four dimensions and in frames.
-/

set_option autoImplicit false

noncomputable section

namespace RH.MatterFalls

open Matrix Filter Topology RH.GravityLaw RH.GravityLaw.Calculus RH.GravityLaw.Covariance RH.GravityLaw.Identities RH.GravityLaw.KerrGeodesic

variable {n : ℕ} {g : MetricField n} {V : Set (Coord n)} {p : Coord n} {W P : Coord n → ℝ} {u : Coord n → Coord n}

/-- The velocity with its index down. -/
def low (g : MetricField n) (u : Coord n → Coord n) (q : Coord n) : Coord n := g q *ᵥ u q

/-- The change of the velocity in the direction `i`, `∇_i u`. -/
def speed (g : MetricField n) (u : Coord n → Coord n) (p : Coord n) (i : Fin n) : Coord n := fun a => coordPartial i (fun q => u q a) p + ∑ b, christoffel g a i b p * u p b

/-- **The acceleration of the stream**, `∇_u u`. -/
def pull (g : MetricField n) (u : Coord n → Coord n) (p : Coord n) : Coord n := fun a => ∑ i, u p i * speed g u p i a

/-- What is gained at a place, `∇·(W u)`. -/
def spread (g : MetricField n) (W : Coord n → ℝ) (u : Coord n → Coord n) (p : Coord n) : ℝ := ∑ i, (coordPartial i W p * u p i + W p * speed g u p i i)

/-- **The stress of a stream**: `W u u + P g`. -/
def stream (g : MetricField n) (W P : Coord n → ℝ) (u : Coord n → Coord n) : MetricField n := fun q => Matrix.of fun k j => W q * (low g u q k * low g u q j) + P q * g q k j

theorem low_apply (q : Coord n) (j : Fin n) : low g u q j = ∑ a, g q j a * u q a := rfl

/-- The change of the velocity with its index down. -/
theorem low_change (hV : IsOpen V) (hg : IsMetricOn g V) (hp : p ∈ V) (hu : ∀ a, DifferentiableAt ℝ (fun q => u q a) p) (i j : Fin n) :
    coordPartial i (fun q => low g u q j) p - ∑ s, christoffel g s i j p * low g u p s = (g p *ᵥ speed g u p i) j := by
  have hd : DiffM g p := (hg.smooth p hp).diffM (by norm_num)
  have e1 : coordPartial i (fun q => low g u q j) p = ∑ a, (coordPartial i (fun q => g q j a) p * u p a + g p j a * coordPartial i (fun q => u q a) p) := by
    rw [show (fun q => low g u q j) = fun q => ∑ a, g q j a * u q a from rfl, coordPartial_sum _ fun a _ => (hd j a).fun_mul (hu a)]
    exact Finset.sum_congr rfl fun a _ => coordPartial_mul (hd j a) (hu a) i
  have m : ∀ a, coordPartial i (fun q => g q j a) p = ∑ s, christoffel g s i j p * g p s a + ∑ s, g p j s * christoffel g s i a p := fun a => by
    have h := covDeriv_metric hV hg hp i j a
    rw [covDeriv] at h
    have c : ∑ s, christoffel g s i a p * g p j s = ∑ s, g p j s * christoffel g s i a p := Finset.sum_congr rfl fun _ _ => mul_comm _ _
    linarith
  have r1 : ∑ a, (∑ s, christoffel g s i j p * g p s a) * u p a = ∑ s, christoffel g s i j p * low g u p s := by
    simp only [low_apply, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have r2 : ∑ a, (∑ s, g p j s * christoffel g s i a p) * u p a = ∑ s, g p j s * ∑ b, christoffel g s i b p * u p b := by
    simp only [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have r3 : (g p *ᵥ speed g u p i) j = ∑ a, g p j a * coordPartial i (fun q => u q a) p + ∑ s, g p j s * ∑ b, christoffel g s i b p * u p b := by
    simp only [Matrix.mulVec, dotProduct, speed, mul_add, Finset.sum_add_distrib]
  rw [e1, Finset.sum_add_distrib, r3, ← r2, Finset.sum_congr rfl fun a _ => by rw [m a, add_mul], Finset.sum_add_distrib, r1]
  ring

theorem diff_low (hg : IsMetricOn g V) (hp : p ∈ V) (hu : ∀ a, DifferentiableAt ℝ (fun q => u q a) p) (j : Fin n) : DifferentiableAt ℝ (fun q => low g u q j) p := by
  have hd : DiffM g p := (hg.smooth p hp).diffM (by norm_num)
  show DifferentiableAt ℝ (fun q => ∑ a, g q j a * u q a) p
  exact DifferentiableAt.fun_sum fun a _ => (hd j a).fun_mul (hu a)

/-- Raising an index. -/
theorem raise (hg : IsMetricOn g V) (hp : p ∈ V) (v : Coord n) (i : Fin n) : ∑ k, inverseMetric g p i k * (g p *ᵥ v) k = v i := by
  have h : ((g p)⁻¹ *ᵥ (g p *ᵥ v)) i = v i := by rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 (hg.nondeg p hp)), Matrix.one_mulVec]
  exact h

/-- **The divergence of a stream's stress**: what is gained times the velocity, the acceleration times the density, and the slope of the pressure. -/
theorem stream_div (hV : IsOpen V) (hg : IsMetricOn g V) (hp : p ∈ V) (hW : DifferentiableAt ℝ W p) (hP : DifferentiableAt ℝ P p) (hu : ∀ a, DifferentiableAt ℝ (fun q => u q a) p) (j : Fin n) :
    covDiv g (stream g W P u) j p = spread g W u p * low g u p j + W p * (g p *ᵥ pull g u p) j + coordPartial j P p := by
  have hd : DiffM g p := (hg.smooth p hp).diffM (by norm_num)
  have hl := diff_low hg hp hu
  have c : ∀ i k, covDeriv g (stream g W P u) i k j p = coordPartial i W p * (low g u p k * low g u p j) + W p * ((g p *ᵥ speed g u p i) k * low g u p j + low g u p k * (g p *ᵥ speed g u p i) j) + coordPartial i P p * g p k j := fun i k => by
    have e : coordPartial i (fun q => stream g W P u q k j) p = coordPartial i W p * (low g u p k * low g u p j) + W p * (coordPartial i (fun q => low g u q k) p * low g u p j + low g u p k * coordPartial i (fun q => low g u q j) p) + (coordPartial i P p * g p k j + P p * coordPartial i (fun q => g q k j) p) := by
      rw [show (fun q => stream g W P u q k j) = fun q => W q * (low g u q k * low g u q j) + P q * g q k j from rfl,
        coordPartial_add (hW.fun_mul ((hl k).fun_mul (hl j))) (hP.fun_mul (hd k j)), coordPartial_mul hW ((hl k).fun_mul (hl j)), coordPartial_mul (hl k) (hl j), coordPartial_mul hP (hd k j)]
    have m := covDeriv_metric hV hg hp i k j
    rw [covDeriv] at m
    have s1 : ∑ s, christoffel g s i k p * stream g W P u p s j = W p * low g u p j * ∑ s, christoffel g s i k p * low g u p s + P p * ∑ s, christoffel g s i k p * g p s j := by
      simp only [stream, Matrix.of_apply, Finset.mul_sum, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
    have s2 : ∑ s, christoffel g s i j p * stream g W P u p k s = W p * low g u p k * ∑ s, christoffel g s i j p * low g u p s + P p * ∑ s, christoffel g s i j p * g p k s := by
      simp only [stream, Matrix.of_apply, Finset.mul_sum, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
    rw [covDeriv, e, s1, s2, ← low_change hV hg hp hu i k, ← low_change hV hg hp hu i j]
    linear_combination P p * m
  have inv : ∀ i, ∑ k, inverseMetric g p i k * g p k j = if i = j then 1 else 0 := fun i => by
    have h : ((g p)⁻¹ * g p) i j = (1 : Matrix (Fin n) (Fin n) ℝ) i j := by rw [Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 (hg.nondeg p hp))]
    rw [Matrix.one_apply] at h; exact h
  have row : ∀ i, ∑ k, inverseMetric g p i k * covDeriv g (stream g W P u) i k j p = coordPartial i W p * u p i * low g u p j + W p * (speed g u p i i * low g u p j + u p i * (g p *ᵥ speed g u p i) j) + coordPartial i P p * (if i = j then 1 else 0) := fun i => by
    have a1 := raise hg hp (u p) i
    have a2 := raise hg hp (speed g u p i) i
    rw [← inv i, ← a2]
    conv_rhs => rw [← a1]
    simp only [c, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by simp only [low]; ring
  have pl : (g p *ᵥ pull g u p) j = ∑ i, u p i * (g p *ᵥ speed g u p i) j := by
    simp only [Matrix.mulVec, dotProduct, pull, Finset.mul_sum]
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [covDiv, Finset.sum_congr rfl fun i _ => row i, pl, spread, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
  rw [show ∑ i, coordPartial i P p * (if i = j then (1 : ℝ) else 0) = coordPartial j P p by simp]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- **The acceleration is across the velocity**, where the size of the velocity is the same at every place. -/
theorem pull_across (hV : IsOpen V) (hg : IsMetricOn g V) (hp : p ∈ V) (hu : ∀ a, DifferentiableAt ℝ (fun q => u q a) p) {c : ℝ} (size : ∀ q ∈ V, u q ⬝ᵥ low g u q = c) :
    u p ⬝ᵥ (g p *ᵥ pull g u p) = 0 := by
  have hl := diff_low hg hp hu
  have sw : ∀ v : Coord n, v ⬝ᵥ low g u p = u p ⬝ᵥ (g p *ᵥ v) := fun v => by
    rw [low, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hg.symm p hp, dotProduct_comm]
  have one : ∀ i, u p ⬝ᵥ (g p *ᵥ speed g u p i) = 0 := fun i => by
    have z : coordPartial i (fun q => u q ⬝ᵥ low g u q) p = 0 := by
      rw [coordPartial_congr (eventually_of_mem (hV.mem_nhds hp) size) i, coordPartial_const]
    have e : coordPartial i (fun q => u q ⬝ᵥ low g u q) p = ∑ a, (coordPartial i (fun q => u q a) p * low g u p a + u p a * coordPartial i (fun q => low g u q a) p) := by
      rw [show (fun q => u q ⬝ᵥ low g u q) = fun q => ∑ a, u q a * low g u q a from rfl, coordPartial_sum _ fun a _ => (hu a).fun_mul (hl a)]
      exact Finset.sum_congr rfl fun a _ => coordPartial_mul (hu a) (hl a) i
    have t1 : ∑ a, coordPartial i (fun q => u q a) p * low g u p a = u p ⬝ᵥ (g p *ᵥ speed g u p i) - ∑ a, (∑ b, christoffel g a i b p * u p b) * low g u p a := by
      rw [← sw, dotProduct, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun a _ => by rw [speed]; ring
    have t2 : ∑ a, u p a * coordPartial i (fun q => low g u q a) p = u p ⬝ᵥ (g p *ᵥ speed g u p i) + ∑ a, u p a * ∑ s, christoffel g s i a p * low g u p s := by
      rw [dotProduct, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun a _ => by rw [← low_change hV hg hp hu i a]; ring
    have t3 : ∑ a, (∑ b, christoffel g a i b p * u p b) * low g u p a = ∑ a, u p a * ∑ s, christoffel g s i a p * low g u p s := by
      simp only [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    rw [e, Finset.sum_add_distrib, t1, t2, t3] at z
    linarith
  have pl : g p *ᵥ pull g u p = ∑ i, u p i • (g p *ᵥ speed g u p i) := by
    funext j
    simp only [Matrix.mulVec, dotProduct, pull, Finset.mul_sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [pl, dotProduct_sum]
  exact Finset.sum_eq_zero fun i _ => by rw [dotProduct_smul, one i, smul_zero]

theorem unlower (hg : IsMetricOn g V) (hp : p ∈ V) {v w : Coord n} (h : ∀ j, (g p *ᵥ v) j = (g p *ᵥ w) j) : v = w := by
  funext i; rw [← raise hg hp v i, ← raise hg hp w i]; exact Finset.sum_congr rfl fun k _ => by rw [h k]

/-! ## Under Einstein's equation -/

section Einstein
variable {Λ κ : ℝ} (hV : IsOpen V) (hg : IsMetricOn g V) (h3 : ∀ q ∈ V, SmoothM 3 g q) (hκ : κ ≠ 0)
include hV hg h3 hκ

/-- **Dust falls freely, and no grain is lost.** -/
theorem dust_falls {ρ : Coord n → ℝ} (hE : EinsteinEquation g Λ κ (stream g ρ 0 u) V) (hp : p ∈ V) (hρ : DifferentiableAt ℝ ρ p) (hu : ∀ a, DifferentiableAt ℝ (fun q => u q a) p)
    {c : ℝ} (hc : c ≠ 0) (size : ∀ q ∈ V, u q ⬝ᵥ low g u q = c) : spread g ρ u p = 0 ∧ ρ p • pull g u p = 0 := by
  have k : ∀ j, spread g ρ u p * low g u p j + ρ p * (g p *ᵥ pull g u p) j = 0 := fun j => by
    have h := stream_div (P := 0) hV hg hp hρ (differentiableAt_const (0 : ℝ)) hu j
    rw [source_conserved hV hg h3 hκ hE hp j, show coordPartial j (0 : Coord n → ℝ) p = 0 from coordPartial_const j (0 : ℝ) p, add_zero] at h
    exact h.symm
  have s0 : spread g ρ u p = 0 := by
    have t : ∑ j, u p j * (spread g ρ u p * low g u p j + ρ p * (g p *ᵥ pull g u p) j) = 0 := Finset.sum_eq_zero fun j _ => by rw [k j, mul_zero]
    have e : ∑ j, u p j * (spread g ρ u p * low g u p j + ρ p * (g p *ᵥ pull g u p) j) = spread g ρ u p * (u p ⬝ᵥ low g u p) + ρ p * (u p ⬝ᵥ (g p *ᵥ pull g u p)) := by
      simp only [dotProduct, Finset.mul_sum, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
    rw [e, size p hp, pull_across hV hg hp hu size, mul_zero, add_zero] at t
    exact (mul_eq_zero.1 t).resolve_right hc
  refine ⟨s0, unlower hg hp fun j => ?_⟩
  have := k j
  rw [s0, zero_mul, zero_add] at this
  rw [Matrix.mulVec_smul, Matrix.mulVec_zero, Pi.smul_apply, smul_eq_mul, this]; rfl

/-- **Light goes along light rays**: its acceleration is along itself. -/
theorem light_goes_straight {ρ : Coord n → ℝ} (hE : EinsteinEquation g Λ κ (stream g ρ 0 u) V) (hp : p ∈ V) (hρ : DifferentiableAt ℝ ρ p) (hu : ∀ a, DifferentiableAt ℝ (fun q => u q a) p) :
    ρ p • pull g u p = -spread g ρ u p • u p := by
  refine unlower hg hp fun j => ?_
  have h := stream_div (P := 0) hV hg hp hρ (differentiableAt_const (0 : ℝ)) hu j
  rw [source_conserved hV hg h3 hκ hE hp j, show coordPartial j (0 : Coord n → ℝ) p = 0 from coordPartial_const j (0 : ℝ) p, add_zero] at h
  rw [Matrix.mulVec_smul, Matrix.mulVec_smul, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, show (g p *ᵥ u p) j = low g u p j from rfl]
  linarith

/-- **With pressure the push is its slope across the stream** (Euler's equation): `(ρ + P) ∇_u u = −∂P − (u·∂P) u`, all with the index down. -/
theorem pressure_pushes {ρ : Coord n → ℝ} (hE : EinsteinEquation g Λ κ (stream g (fun q => ρ q + P q) P u) V) (hp : p ∈ V) (hρ : DifferentiableAt ℝ ρ p) (hP : DifferentiableAt ℝ P p) (hu : ∀ a, DifferentiableAt ℝ (fun q => u q a) p)
    (size : ∀ q ∈ V, u q ⬝ᵥ low g u q = -1) (j : Fin n) :
    (ρ p + P p) * (g p *ᵥ pull g u p) j = -coordPartial j P p - (∑ i, u p i * coordPartial i P p) * low g u p j := by
  have k : ∀ j, spread g (fun q => ρ q + P q) u p * low g u p j + (ρ p + P p) * (g p *ᵥ pull g u p) j + coordPartial j P p = 0 := fun j => by
    have h := stream_div (W := fun q => ρ q + P q) hV hg hp (hρ.fun_add hP) hP hu j
    rw [source_conserved hV hg h3 hκ hE hp j] at h; exact h.symm
  have t : ∑ j, u p j * (spread g (fun q => ρ q + P q) u p * low g u p j + (ρ p + P p) * (g p *ᵥ pull g u p) j + coordPartial j P p) = 0 := Finset.sum_eq_zero fun j _ => by rw [k j, mul_zero]
  have e : ∑ j, u p j * (spread g (fun q => ρ q + P q) u p * low g u p j + (ρ p + P p) * (g p *ᵥ pull g u p) j + coordPartial j P p) =
      spread g (fun q => ρ q + P q) u p * (u p ⬝ᵥ low g u p) + (ρ p + P p) * (u p ⬝ᵥ (g p *ᵥ pull g u p)) + ∑ i, u p i * coordPartial i P p := by
    simp only [dotProduct, Finset.mul_sum, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
  rw [e, size p hp, pull_across hV hg hp hu size, mul_zero, add_zero] at t
  have := k j
  rw [show spread g (fun q => ρ q + P q) u p = ∑ i, u p i * coordPartial i P p by linarith] at this
  linarith

/-- **What trades energy weighs alike.** Two kinds of matter that are kept together and not each alone at some place, both in Einstein's equation with a constant `Λ`, have one strength. -/
theorem weigh_alike {A B : MetricField n} {a b : ℝ} (hA : DiffM A p) (hB : DiffM B p) (hp : p ∈ V) {j : Fin n} (trade : covDiv g A j p ≠ 0) (both : covDiv g A j p + covDiv g B j p = 0)
    (hE : EinsteinEquation g Λ κ (fun q => a • A q + b • B q) V) : a = b := by
  have h := source_conserved hV hg h3 hκ hE hp j
  have lin : covDiv g (fun q => a • A q + b • B q) j p = a * covDiv g A j p + b * covDiv g B j p := by
    simp only [covDiv, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
    have e : coordPartial i (fun q => (a • A q + b • B q) k j) p = a * coordPartial i (fun q => A q k j) p + b * coordPartial i (fun q => B q k j) p := by
      rw [show (fun q => (a • A q + b • B q) k j) = fun q => a * A q k j + b * B q k j from rfl, coordPartial_add ((hA k j).const_mul a) ((hB k j).const_mul b), coordPartial_const_mul, coordPartial_const_mul]
    have s1 : ∑ s, christoffel g s i k p * (a • A p + b • B p) s j = a * ∑ s, christoffel g s i k p * A p s j + b * ∑ s, christoffel g s i k p * B p s j := by
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
    have s2 : ∑ s, christoffel g s i j p * (a • A p + b • B p) k s = a * ∑ s, christoffel g s i j p * A p k s + b * ∑ s, christoffel g s i j p * B p k s := by
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
    rw [covDeriv, covDeriv, covDeriv, e, s1, s2]; ring
  rw [lin, show covDiv g B j p = -covDiv g A j p by linarith] at h
  have : (a - b) * covDiv g A j p = 0 := by linarith
  exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right trade)

end Einstein

/-- **A grain's path is a geodesic**: where the stream does not accelerate, a curve that goes with it is one. -/
theorem path_geodesic (hu : ∀ a, DifferentiableAt ℝ (fun q => u q a) p) (h0 : pull g u p = 0) {γ : ℝ → Coord n} {t : ℝ} (hp : γ t = p) (go : ∀ᶠ s in 𝓝 t, ∀ k, HasDerivAt (fun v => γ v k) (u (γ s) k) s) : IsGeodesicAt g γ t := by
  subst hp
  intro k
  have d : ∀ᶠ s in 𝓝 t, ∀ k, deriv (fun v => γ v k) s = u (γ s) k := go.mono fun s h k => (h k).deriv
  have d0 := d.self_of_nhds
  have hγ : ∀ i, DifferentiableAt ℝ (fun v => γ v i) t := fun i => (go.self_of_nhds i).differentiableAt
  have e : deriv (fun s => deriv (fun v => γ v k) s) t = ∑ i, coordPartial i (fun q => u q k) (γ t) * u (γ t) i := by
    rw [(show (fun s => deriv (fun v => γ v k) s) =ᶠ[𝓝 t] fun s => u (γ s) k from d.mono fun s h => h k).deriv_eq, (hasDerivAt_along (hu k) hγ).deriv]
    exact Finset.sum_congr rfl fun i _ => by rw [vel, d0 i]
  rw [e]
  simp only [d0]
  have q := congrFun h0 k
  simp only [pull, speed, Pi.zero_apply, mul_add, Finset.sum_add_distrib, Finset.mul_sum] at q
  rw [← q]
  congr 1
  · exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  · exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- **Each grain of dust falls freely, by Einstein's equation alone.** -/
theorem grain_geodesic (hV : IsOpen V) (hg : IsMetricOn g V) (h3 : ∀ q ∈ V, SmoothM 3 g q) {Λ κ : ℝ} (hκ : κ ≠ 0) {ρ : Coord n → ℝ} (hE : EinsteinEquation g Λ κ (stream g ρ 0 u) V)
    (hρ : ∀ q ∈ V, DifferentiableAt ℝ ρ q) (hu : ∀ q ∈ V, ∀ a, DifferentiableAt ℝ (fun q => u q a) q) {c : ℝ} (hc : c ≠ 0) (size : ∀ q ∈ V, u q ⬝ᵥ low g u q = c)
    {γ : ℝ → Coord n} {S : Set ℝ} (hS : IsOpen S) (inside : ∀ t ∈ S, γ t ∈ V ∧ ρ (γ t) ≠ 0) (go : ∀ t ∈ S, ∀ k, HasDerivAt (fun v => γ v k) (u (γ t) k) t) : IsGeodesicOn g γ S := fun t ht =>
  path_geodesic (hu _ (inside t ht).1) ((smul_eq_zero.1 (dust_falls hV hg h3 hκ hE (inside t ht).1 (hρ _ (inside t ht).1) (hu _ (inside t ht).1) hc size).2).resolve_left (inside t ht).2) rfl (eventually_of_mem (hS.mem_nhds ht) go)

/-- **Dust falls freely by any law of gravity** that is a form, turns with the frame and reads the curvature, if the law reads its stress. -/
theorem law_falls {i₀ : Fin 4} {Φ : RH.FromSymmetry.Flux} {N Λ : ℝ} (h : RH.OneThread.Number i₀ Φ N Λ) {g : MetricField 4} {V : Set (Coord 4)} {u : Coord 4 → Coord 4} (hV : IsOpen V) (hg : IsMetricOn g V) (h3 : ∀ q ∈ V, SmoothM 3 g q) (hL : ∀ q ∈ V, IsLorentzianAt g q)
    {ν : ℝ} (hν : ν ≠ 0) {ρ : Coord 4 → ℝ} (law : RH.OneThread.Obeys i₀ Φ ν g (stream g ρ 0 u) V) (hρ : ∀ q ∈ V, DifferentiableAt ℝ ρ q) (hu : ∀ q ∈ V, ∀ a, DifferentiableAt ℝ (fun q => u q a) q)
    (size : ∀ q ∈ V, u q ⬝ᵥ low g u q = -1) {γ : ℝ → Coord 4} {S : Set ℝ} (hS : IsOpen S) (inside : ∀ t ∈ S, γ t ∈ V ∧ ρ (γ t) ≠ 0) (go : ∀ t ∈ S, ∀ k, HasDerivAt (fun v => γ v k) (u (γ t) k) t) : IsGeodesicOn g γ S := by
  have e := (h.reads g (stream g ρ 0 u) V (ν / N) hV hg hL).1 (by rwa [mul_div_cancel₀ _ h.ne])
  exact grain_geodesic hV hg h3 (div_ne_zero hν h.ne) e hρ hu (by norm_num) size hS inside go

end RH.MatterFalls
