import Vendor.Whole.Dec25.HalphenFlow.ModularUniverse

/-!
# The Ricci flow of a closed universe is Einstein's equations in imaginary time

Tom, 2026-12-25: "there should be ricci flow here", "and then chase this there is a lot here".

`ClosedUniverse.lean`: one force, `wallForce`, is the acceleration of the sides in Einstein's vacuum equations and their velocity in the Ricci
flow. The two laws are one.

* `MixmasterAt k`: the equations `b'' = k · wallForce b`, `dewitt(b') + k · wallPot b = 0`. At `k = 1` they are the tree's `IsMixmaster`, which is
  Einstein's vacuum equations for the closed universe (`mixmasterAt_one_iff`, `bianchiNine_gauge_isVacuum_iff`). `mixmasterAt_sq`: running the
  time at the rate `l` turns `k = 1` into `k = l²`. So a negative `k` is an imaginary rate.
* **`flow_mixmasterAt`**: if the sides `e^{cᵢ}` move by the Ricci flow, `cᵢ' = wallForce c i`, the squares of the sides, `b = 2c`, satisfy
  `MixmasterAt (−4)`, the constraint included: Einstein's equations at the rate `l = 2i`.
* **`modular_instanton`**: the universe of `ModularUniverse.lean`, made of `E₂` and the theta functions, gives a solution for all large times.

Solutions of Einstein's equations in imaginary time are gravitational instantons; that the self-dual ones on a homogeneous space are Ricci
flows is known (F. Bourliot, J. Estes, P. M. Petropoulos, Ph. Spindel, arXiv:0906.4558). In real time the same equations are the chaotic
billiard.

**Triviality check.** `flow_mixmasterAt` is an identity of polynomials in `e^{bᵢ}` after one more derivative; it is not a consequence of the shared
force alone, since a first-order law `c' = F(c)` has `c'' = DF · F`, and that this is `−4F` at `2c` is special to this force.

What is not here: the metric with `+N² dt²` and its Ricci tensor; "imaginary time" is the sign of `k`, by `mixmasterAt_sq`. The converse is
false: a first-order law picks out some of the solutions of the second-order one. No claim about quantum gravity.
-/

set_option autoImplicit false

noncomputable section

namespace RH.HalphenFlow

open RH.GravityLaw.BianchiNine Filter
open RH.GravityLaw.DeWittWave (dewitt dewitt_eq)
open Real (exp)

/-- The mixmaster equations with the force and the potential multiplied by `k`. -/
def MixmasterAt (k : ℝ) (b : Fin 3 → ℝ → ℝ) (I : Set ℝ) : Prop :=
  ∀ t ∈ I, dewitt (fun i => deriv (b i) t) + k * wallPot (fun j => b j t) = 0 ∧
    ∀ i, deriv (deriv (b i)) t = k * wallForce (fun j => b j t) i

/-- At `k = 1` they are Einstein's vacuum equations for the closed universe, in the gauge of the billiard. -/
theorem mixmasterAt_one_iff (b : Fin 3 → ℝ → ℝ) (I : Set ℝ) : MixmasterAt 1 b I ↔ IsMixmaster b I := by
  simp only [MixmasterAt, IsMixmaster, one_mul]

/-- **Time at the rate `l` multiplies the force by `l²`.** -/
theorem mixmasterAt_sq {b : Fin 3 → ℝ → ℝ} {k : ℝ} (l : ℝ) (h : MixmasterAt k b Set.univ) :
    MixmasterAt (l ^ 2 * k) (fun i t => b i (l * t)) Set.univ := by
  intro t _
  obtain ⟨h1, h2⟩ := h (l * t) trivial
  have d1 : ∀ i, deriv (fun t => b i (l * t)) = fun t => l * deriv (b i) (l * t) := fun i => by
    funext s
    simpa using deriv_comp_mul_left l (b i) s
  have d2 : ∀ i, deriv (fun t => l * deriv (b i) (l * t)) t = l * (l * deriv (deriv (b i)) (l * t)) := fun i => by
    rw [deriv_const_mul_field]
    simpa using congrArg (l * ·) (deriv_comp_mul_left l (deriv (b i)) t)
  constructor
  · simp only [d1]
    rw [dewitt_eq] at h1 ⊢
    linear_combination l ^ 2 * h1
  · intro i
    rw [d1, d2, h2]
    ring

theorem exp_double (a : ℝ) : exp (2 * (2 * a)) = exp (2 * a) ^ 2 := by
  rw [← Real.exp_nat_mul]; congr 1

/-- The force along the flow moves by minus twice the force of the squared sides. -/
theorem force_rate {c : ℝ → Fin 3 → ℝ} {t : ℝ} (h : ∀ i, HasDerivAt (fun s => c s i) (wallForce (c t) i) t) (i : Fin 3) :
    HasDerivAt (fun s => 2 * wallForce (c s) i) (-4 * wallForce (fun k => 2 * c t k) i) t := by
  have hA : ∀ i, HasDerivAt (fun s => exp (2 * c s i)) (exp (2 * c t i) * (2 * wallForce (c t) i)) t := fun i =>
    ((h i).const_mul 2).exp
  fin_cases i
  · show HasDerivAt (fun s => 2 * wallForce (c s) 0) (-4 * wallForce (fun k => 2 * c t k) 0) t
    simp only [wallForce_zero, exp_double]
    refine (((((hA 1).fun_sub (hA 2)).fun_pow 2).fun_sub ((hA 0).fun_pow 2)).const_mul (1 / 2) |>.const_mul 2).congr_deriv ?_
    rw [wallForce_zero, wallForce_one, wallForce_two]
    push_cast
    ring
  · show HasDerivAt (fun s => 2 * wallForce (c s) 1) (-4 * wallForce (fun k => 2 * c t k) 1) t
    simp only [wallForce_one, exp_double]
    refine (((((hA 2).fun_sub (hA 0)).fun_pow 2).fun_sub ((hA 1).fun_pow 2)).const_mul (1 / 2) |>.const_mul 2).congr_deriv ?_
    rw [wallForce_zero, wallForce_one, wallForce_two]
    push_cast
    ring
  · show HasDerivAt (fun s => 2 * wallForce (c s) 2) (-4 * wallForce (fun k => 2 * c t k) 2) t
    simp only [wallForce_two, exp_double]
    refine (((((hA 0).fun_sub (hA 1)).fun_pow 2).fun_sub ((hA 2).fun_pow 2)).const_mul (1 / 2) |>.const_mul 2).congr_deriv ?_
    rw [wallForce_zero, wallForce_one, wallForce_two]
    push_cast
    ring

/-- **The Ricci flow of a closed universe is Einstein's equations in imaginary time**: if `cᵢ' = wallForce c i` on an open set of times, the
squared sides `b = 2c` satisfy `b'' = −4 wallForce b` and `dewitt(b') − 4 wallPot b = 0`. -/
theorem flow_mixmasterAt {c : ℝ → Fin 3 → ℝ} {I : Set ℝ} (hI : IsOpen I)
    (h : ∀ t ∈ I, ∀ i, HasDerivAt (fun s => c s i) (wallForce (c t) i) t) : MixmasterAt (-4) (fun i t => 2 * c t i) I := by
  intro t ht
  have d1 : ∀ s ∈ I, ∀ i, deriv (fun s => 2 * c s i) s = 2 * wallForce (c s) i := fun s hs i => ((h s hs i).const_mul 2).deriv
  constructor
  · simp only [d1 t ht]
    rw [dewitt_eq, wallPot_eq]
    simp only [exp_double, wallForce_zero, wallForce_one, wallForce_two]
    ring
  · intro i
    have e : deriv (fun s => 2 * c s i) =ᶠ[nhds t] fun s => 2 * wallForce (c s) i := by
      filter_upwards [hI.mem_nhds ht] with s hs
      exact d1 s hs i
    rw [e.deriv_eq]
    exact (force_rate (h t ht) i).deriv

/-- **An instanton made of modular forms**: the squared sides of the universe of `E₂` and the theta functions solve Einstein's equations in
imaginary time, for all large times. -/
theorem modular_instanton {u₀ m : ℝ} (hu : u₀ < 0) (hm : 0 < m) :
    ∃ T₀ : ℝ, MixmasterAt (-4) (fun i T => 2 * uni u₀ m T i) (Set.Ioi T₀) := by
  obtain ⟨c0, c1, c2⟩ := theta_halphen hu
  have h : ∀ᶠ T in atTop, 0 < uniFace th0 u₀ m T ∧ 0 < uniFace th1 u₀ m T ∧ 0 < uniFace th2 u₀ m T ∧ 0 < T := by
    filter_upwards [uniFace_pos (m := m) c0.continuousAt, uniFace_pos (m := m) c1.continuousAt, uniFace_pos (m := m) c2.continuousAt,
      eventually_gt_atTop 0] with T h0 h1 h2 hT
    exact ⟨h0, h1, h2, hT⟩
  obtain ⟨T₀, h0⟩ := eventually_atTop.1 h
  refine ⟨T₀, flow_mixmasterAt isOpen_Ioi fun T hT i => ?_⟩
  obtain ⟨p0, p1, p2, hT0⟩ := h0 T (le_of_lt hT)
  exact force_of_halphen p0 p1 p2 (uni_halphen hu hm hT0) i

end RH.HalphenFlow

#print axioms RH.HalphenFlow.mixmasterAt_one_iff
#print axioms RH.HalphenFlow.mixmasterAt_sq
#print axioms RH.HalphenFlow.flow_mixmasterAt
#print axioms RH.HalphenFlow.modular_instanton
