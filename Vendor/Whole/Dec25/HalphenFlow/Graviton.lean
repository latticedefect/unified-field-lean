import Vendor.Whole.Dec25.HalphenFlow.Instanton

/-!
# The life of a closed universe is one of Penrose's nonlinear gravitons

Tom, 2026-12-25: "proving penroses wacky ideas", "Push, keep chasing".

**Penrose** (*Nonlinear gravitons and curved twistor theory*, 1976): a vacuum in four dimensions whose curvature has only one of its two handed halves is a graviton of one handedness, not a small wave on a
flat space but the space itself, and it is what a curved twistor space gives. `Instanton.lean` has the vacuum: the Ricci flow `cᵢ' = wallForce c i` of a closed universe, with the time of the flow as a fourth
direction, is Ricci-flat. It left the handedness open ("self-duality is not proved here"). Here it is.

Below `xᵢ = e^{2cᵢ}` are the sides of the four-dimensional metric `N² dt² + Σ xᵢ² (σⁱ)²`, `N = 2x₀x₁x₂`, and `curv c d` is the curvature of its connection in the frame `(dt, σ¹, σ², σ³)`
(`RH.GravityLaw.BianchiNine.frameCurv`; `curv_omega` says that this is the curvature in coordinates).

* **`self_dual`**: `curv 0 i / (N xᵢ) = curv j k / (xⱼ xₖ)`: the curvature is its own mirror image under the exchange of a pair of directions with the other pair. The half of the other hand is zero.
* `quiet_half`: the reason. The connection has two halves, `xᵢ'/N ± (xⱼ² + xₖ² − xᵢ²)/(2xⱼxₖ)`, and along the flow one of them is the constant `−1`, which has no curvature.
* **`strength`**: the other half has the three strengths `Bⱼ Bₖ − Bᵢ`, `Bᵢ = (xⱼ² + xₖ² − xᵢ²)/(xⱼxₖ) − 1`; `strength_sum`: over the areas they add to zero, which is Ricci-flatness.
* **`flat_iff_round`**: there is no curvature exactly when the three sides are equal. So in this space the Weyl curvature, which is all the curvature there is, measures how uneven the universe is.
* **`modular_graviton`**: the universe of `E₂` and the theta functions is such a graviton.

**Triviality check.** `self_dual` is a computation with content: twelve entries of the derivative of the connection along the flow. That these spaces are self-dual is known (Atiyah and Hitchin; Gibbons and Pope;
arXiv:0906.4558 for the Ricci flow); it is new in the tree. `flat_iff_round` uses that the sides are positive: the equations for no curvature have other solutions, with a side equal to the difference of the others.

What is not here: the twistor space and Penrose's construction from it; his gravitons are complex or of signature `(2, 2)`, this one is real with four directions alike; completeness; that a graviton of
physics is this; his hypothesis on the Weyl curvature at the big bang, about which this says nothing, since the flow has no direction of time of its own.
-/

set_option autoImplicit false

noncomputable section

namespace RH.HalphenFlow

open RH.GravityLaw RH.GravityLaw.Calculus RH.GravityLaw.BianchiNine
open Real (exp)
open scoped BigOperators Topology Matrix
open Filter

/-! ## 1. The connection along the flow, in the sides -/

/-- The rate of the side `i` along the flow, over the side: `(xⱼ − xₖ)² − xᵢ²`. -/
def rate (u v w : ℝ) : ℝ := (v - w) ^ 2 - u ^ 2

/-- The three shapes of the connection matrices of the directions of the universe. -/
def mA (A B C D : ℝ) : Matrix (Fin 4) (Fin 4) ℝ := !![0, -A, 0, 0; B, 0, 0, 0; 0, 0, 0, C; 0, 0, -D, 0]
def mB (A B C D : ℝ) : Matrix (Fin 4) (Fin 4) ℝ := !![0, 0, -A, 0; 0, 0, 0, -D; B, 0, 0, 0; 0, C, 0, 0]
def mC (A B C D : ℝ) : Matrix (Fin 4) (Fin 4) ℝ := !![0, 0, 0, -A; 0, 0, C, 0; 0, -D, 0, 0; B, 0, 0, 0]

def lift (u v w : ℝ) : ℝ := rate u v w / (4 * v ^ 2 * w ^ 2)
def turn (u v w : ℝ) : ℝ := (u ^ 2 - v ^ 2 - w ^ 2) / (2 * v ^ 2)

/-- The connection in the sides `u, v, w`. -/
def sideConn (u v w : ℝ) : Fin 4 → Matrix (Fin 4) (Fin 4) ℝ :=
  ![!![rate u v w + rate v w u + rate w u v, 0, 0, 0; 0, rate u v w, 0, 0; 0, 0, rate v w u, 0; 0, 0, 0, rate w u v], mA (lift u v w) (rate u v w) (turn u v w) (turn u w v),
    mB (lift v w u) (rate v w u) (turn v w u) (turn v u w), mC (lift w u v) (rate w u v) (turn w u v) (turn w v u)]

/-- The rate of `rate` along the flow. -/
def rateD (u v w : ℝ) : ℝ := 2 * (v - w) * (v * rate v w u - w * rate w u v) - 2 * u ^ 2 * rate u v w

/-- The rate of `rate/(4v²w²)`. -/
def liftD (u v w : ℝ) : ℝ := (rateD u v w - 2 * rate u v w * (rate v w u + rate w u v)) / (4 * v ^ 2 * w ^ 2)

/-- The rate of `(u² − v² − w²)/(2v²)`. -/
def turnD (u v w : ℝ) : ℝ := (u ^ 2 * (rate u v w - rate v w u) - w ^ 2 * (rate w u v - rate v w u)) / v ^ 2

/-- The derivative of the connection along the flow, for the three directions of the universe. -/
def sideConnD (u v w : ℝ) : Fin 3 → Matrix (Fin 4) (Fin 4) ℝ :=
  ![mA (liftD u v w) (rateD u v w) (turnD u v w) (turnD u w v), mB (liftD v w u) (rateD v w u) (turnD v w u) (turnD v u w),
    mC (liftD w u v) (rateD w u v) (turnD w u v) (turnD w v u)]

section Shapes

variable {A B C D : ℝ → ℝ} {A' B' C' D' t : ℝ}

theorem mA_hasDerivAt (hA : HasDerivAt A A' t) (hB : HasDerivAt B B' t) (hC : HasDerivAt C C' t) (hD : HasDerivAt D D' t) (a e : Fin 4) :
    HasDerivAt (fun s => mA (A s) (B s) (C s) (D s) a e) (mA A' B' C' D' a e) t := by
  have hA' := hA.fun_neg
  have hD' := hD.fun_neg
  have z := hasDerivAt_const t (0 : ℝ)
  fin_cases a <;> fin_cases e <;> assumption

theorem mB_hasDerivAt (hA : HasDerivAt A A' t) (hB : HasDerivAt B B' t) (hC : HasDerivAt C C' t) (hD : HasDerivAt D D' t) (a e : Fin 4) :
    HasDerivAt (fun s => mB (A s) (B s) (C s) (D s) a e) (mB A' B' C' D' a e) t := by
  have hA' := hA.fun_neg
  have hD' := hD.fun_neg
  have z := hasDerivAt_const t (0 : ℝ)
  fin_cases a <;> fin_cases e <;> assumption

theorem mC_hasDerivAt (hA : HasDerivAt A A' t) (hB : HasDerivAt B B' t) (hC : HasDerivAt C C' t) (hD : HasDerivAt D D' t) (a e : Fin 4) :
    HasDerivAt (fun s => mC (A s) (B s) (C s) (D s) a e) (mC A' B' C' D' a e) t := by
  have hA' := hA.fun_neg
  have hD' := hD.fun_neg
  have z := hasDerivAt_const t (0 : ℝ)
  fin_cases a <;> fin_cases e <;> assumption

end Shapes

section Rates

variable {u v w : ℝ → ℝ} {t : ℝ}

theorem rate_symm (u v w : ℝ) : rate u v w = rate u w v := by unfold rate; ring

theorem rate_hasDerivAt (hu : HasDerivAt u (u t * rate (u t) (v t) (w t)) t) (hv : HasDerivAt v (v t * rate (v t) (w t) (u t)) t)
    (hw : HasDerivAt w (w t * rate (w t) (u t) (v t)) t) : HasDerivAt (fun s => rate (u s) (v s) (w s)) (rateD (u t) (v t) (w t)) t := by
  refine (((hv.fun_sub hw).fun_pow 2).fun_sub (hu.fun_pow 2)).congr_deriv ?_
  unfold rateD
  push_cast
  ring

theorem lift_hasDerivAt (hu : HasDerivAt u (u t * rate (u t) (v t) (w t)) t) (hv : HasDerivAt v (v t * rate (v t) (w t) (u t)) t)
    (hw : HasDerivAt w (w t * rate (w t) (u t) (v t)) t) (hv0 : v t ≠ 0) (hw0 : w t ≠ 0) :
    HasDerivAt (fun s => lift (u s) (v s) (w s)) (liftD (u t) (v t) (w t)) t := by
  refine ((rate_hasDerivAt hu hv hw).fun_div (((hv.fun_pow 2).const_mul 4).fun_mul (hw.fun_pow 2)) (by positivity)).congr_deriv ?_
  unfold liftD
  push_cast
  field_simp

theorem turn_hasDerivAt (hu : HasDerivAt u (u t * rate (u t) (v t) (w t)) t) (hv : HasDerivAt v (v t * rate (v t) (w t) (u t)) t)
    (hw : HasDerivAt w (w t * rate (w t) (u t) (v t)) t) (hv0 : v t ≠ 0) :
    HasDerivAt (fun s => turn (u s) (v s) (w s)) (turnD (u t) (v t) (w t)) t := by
  refine ((((hu.fun_pow 2).fun_sub (hv.fun_pow 2)).fun_sub (hw.fun_pow 2)).fun_div ((hv.fun_pow 2).const_mul 2) (by positivity)).congr_deriv ?_
  unfold turnD
  push_cast
  field_simp
  ring

/-- The derivative of the connection, entry by entry, for any three functions with these rates. -/
theorem conn_hasDerivAt (s0 : HasDerivAt u (u t * rate (u t) (v t) (w t)) t) (s1 : HasDerivAt v (v t * rate (v t) (w t) (u t)) t)
    (s2 : HasDerivAt w (w t * rate (w t) (u t) (v t)) t) (p0 : u t ≠ 0) (p1 : v t ≠ 0) (p2 : w t ≠ 0) (i : Fin 3) (a e : Fin 4) :
    HasDerivAt (fun s => sideConn (u s) (v s) (w s) i.succ a e) (sideConnD (u t) (v t) (w t) i a e) t := by
  have s0' : HasDerivAt u (u t * rate (u t) (w t) (v t)) t := by rw [rate_symm]; exact s0
  have s1' : HasDerivAt v (v t * rate (v t) (u t) (w t)) t := by rw [rate_symm]; exact s1
  have s2' : HasDerivAt w (w t * rate (w t) (v t) (u t)) t := by rw [rate_symm]; exact s2
  match i with
  | 0 => exact mA_hasDerivAt (lift_hasDerivAt s0 s1 s2 p1 p2) (rate_hasDerivAt s0 s1 s2) (turn_hasDerivAt s0 s1 s2 p1) (turn_hasDerivAt s0' s2' s1' p2) a e
  | 1 => exact mB_hasDerivAt (lift_hasDerivAt s1 s2 s0 p2 p0) (rate_hasDerivAt s1 s2 s0) (turn_hasDerivAt s1 s2 s0 p2) (turn_hasDerivAt s1' s0' s2' p0) a e
  | 2 => exact mC_hasDerivAt (lift_hasDerivAt s2 s0 s1 p0 p1) (rate_hasDerivAt s2 s0 s1) (turn_hasDerivAt s2 s0 s1 p0) (turn_hasDerivAt s2' s1' s0' p1) a e

end Rates

variable {c : ℝ → Fin 3 → ℝ} {I : Set ℝ}

/-- The sides of the four-dimensional metric. -/
def side (c : ℝ → Fin 3 → ℝ) (t : ℝ) (i : Fin 3) : ℝ := exp (2 * c t i)

theorem side_pos (c : ℝ → Fin 3 → ℝ) (t : ℝ) (i : Fin 3) : 0 < side c t i := Real.exp_pos _

theorem two_force (b : Fin 3 → ℝ) : 2 * wallForce b 0 = rate (exp (2 * b 0)) (exp (2 * b 1)) (exp (2 * b 2)) ∧
    2 * wallForce b 1 = rate (exp (2 * b 1)) (exp (2 * b 2)) (exp (2 * b 0)) ∧ 2 * wallForce b 2 = rate (exp (2 * b 2)) (exp (2 * b 0)) (exp (2 * b 1)) := by
  rw [wallForce_zero, wallForce_one, wallForce_two]
  unfold rate
  refine ⟨?_, ?_, ?_⟩ <;> ring

theorem side_hasDerivAt {t : ℝ} (h : ∀ i, HasDerivAt (fun s => c s i) (wallForce (c t) i) t) :
    HasDerivAt (fun s => side c s 0) (side c t 0 * rate (side c t 0) (side c t 1) (side c t 2)) t ∧
      HasDerivAt (fun s => side c s 1) (side c t 1 * rate (side c t 1) (side c t 2) (side c t 0)) t ∧
        HasDerivAt (fun s => side c s 2) (side c t 2 * rate (side c t 2) (side c t 0) (side c t 1)) t := by
  obtain ⟨e0, e1, e2⟩ := two_force (c t)
  exact ⟨(((h 0).const_mul 2).exp).congr_deriv (by rw [e0]; rfl), (((h 1).const_mul 2).exp).congr_deriv (by rw [e1]; rfl), (((h 2).const_mul 2).exp).congr_deriv (by rw [e2]; rfl)⟩

/-- The lapse of the instanton. -/
def lapse (c : ℝ → Fin 3 → ℝ) (t : ℝ) : ℝ := 2 * exp (∑ k, 2 * c t k)

theorem lapse_eq (c : ℝ → Fin 3 → ℝ) (t : ℝ) : lapse c t = 2 * side c t 0 * side c t 1 * side c t 2 := by
  rw [lapse, Fin.sum_univ_three, Real.exp_add, Real.exp_add]
  unfold side
  ring

/-- Along the flow the tree's connection is `sideConn`. -/
theorem connE_flow (h : ∀ t ∈ I, ∀ i, HasDerivAt (fun s => c s i) (wallForce (c t) i) t) {t : ℝ} (ht : t ∈ I) :
    connE (lapse c) (fun i t => 2 * c t i) t = sideConn (side c t 0) (side c t 1) (side c t 2) := by
  obtain ⟨s0, s1, s2⟩ := side_hasDerivAt (h t ht)
  obtain ⟨e0, e1, e2⟩ := two_force (c t)
  have p0 := side_pos c t 0
  have p1 := side_pos c t 1
  have p2 := side_pos c t 2
  have b0 : deriv (fun t => 2 * c t 0) t = rate (side c t 0) (side c t 1) (side c t 2) := by rw [((h t ht 0).const_mul 2).deriv, e0]; rfl
  have b1 : deriv (fun t => 2 * c t 1) t = rate (side c t 1) (side c t 2) (side c t 0) := by rw [((h t ht 1).const_mul 2).deriv, e1]; rfl
  have b2 : deriv (fun t => 2 * c t 2) t = rate (side c t 2) (side c t 0) (side c t 1) := by rw [((h t ht 2).const_mul 2).deriv, e2]; rfl
  have q : ∀ i, exp (2 * (2 * c t i)) = side c t i ^ 2 := fun i => by rw [side, ← Real.exp_nat_mul]; congr 1
  have hN : lapse c t ≠ 0 := by unfold lapse; positivity
  have dN : deriv (lapse c) t / lapse c t =
      rate (side c t 0) (side c t 1) (side c t 2) + rate (side c t 1) (side c t 2) (side c t 0) + rate (side c t 2) (side c t 0) (side c t 1) := by
    have k : HasDerivAt (lapse c) (lapse c t * (rate (side c t 0) (side c t 1) (side c t 2) + rate (side c t 1) (side c t 2) (side c t 0) +
        rate (side c t 2) (side c t 0) (side c t 1))) t := by
      have e : lapse c = fun s => 2 * side c s 0 * side c s 1 * side c s 2 := funext (lapse_eq c)
      rw [e]
      refine (((s0.const_mul 2).fun_mul s1).fun_mul s2).congr_deriv ?_
      ring
    rw [k.deriv, mul_div_cancel_left₀ _ hN]
  have hL := lapse_eq c t
  ext d a e
  fin_cases d <;> fin_cases a <;> fin_cases e <;> simp [connE, sideConn, mA, mB, mC, lift, turn, b0, b1, b2, q, dN] <;> (try rw [hL]) <;> field_simp <;> (try ring)

section Sealed

attribute [local irreducible] side lapse connE sideConn sideConnD

/-- The derivative of the tree's connection along the flow, entry by entry. -/
theorem connE_deriv (hI : IsOpen I) (h : ∀ t ∈ I, ∀ i, HasDerivAt (fun s => c s i) (wallForce (c t) i) t) {t : ℝ} (ht : t ∈ I) (i : Fin 3) (a e : Fin 4) :
    deriv (fun s => connE (lapse c) (fun i t => 2 * c t i) s i.succ a e) t = sideConnD (side c t 0) (side c t 1) (side c t 2) i a e := by
  have near : (fun s => connE (lapse c) (fun i t => 2 * c t i) s i.succ a e) =ᶠ[𝓝 t] fun s => sideConn (side c s 0) (side c s 1) (side c s 2) i.succ a e := by
    filter_upwards [hI.mem_nhds ht] with s hs
    exact congrFun (congrFun (congrFun (connE_flow h hs) i.succ) a) e
  have hs := side_hasDerivAt (h t ht)
  have k := conn_hasDerivAt (u := fun s => side c s 0) (v := fun s => side c s 1) (w := fun s => side c s 2) hs.1 hs.2.1 hs.2.2 (side_pos c t 0).ne' (side_pos c t 1).ne'
    (side_pos c t 2).ne' i a e
  exact near.deriv_eq.trans k.deriv

theorem connDE_flow (hI : IsOpen I) (h : ∀ t ∈ I, ∀ i, HasDerivAt (fun s => c s i) (wallForce (c t) i) t) {t : ℝ} (ht : t ∈ I) (i : Fin 3) :
    connDE (lapse c) (fun i t => 2 * c t i) t 0 i.succ = sideConnD (side c t 0) (side c t 1) (side c t 2) i := by
  ext a e
  rw [connDE, Matrix.of_apply, if_pos rfl]
  exact connE_deriv hI h ht i a e

end Sealed

/-! ## 2. The curvature -/

/-- The curvature of the instanton in the frame `(dt, σ¹, σ², σ³)`. -/
def curv (c : ℝ → Fin 3 → ℝ) (t : ℝ) (d e : Fin 4) : Matrix (Fin 4) (Fin 4) ℝ :=
  frameCurv (fun d => connE (lapse c) (fun i t => 2 * c t i) t d) (connDE (lapse c) (fun i t => 2 * c t i) t) su2 d e

theorem connDE_zero {N : ℝ → ℝ} {b : Fin 3 → ℝ → ℝ} {t : ℝ} {d : Fin 4} (hd : d ≠ 0) (e : Fin 4) : connDE N b t d e = 0 := by
  ext a k
  simp [connDE, hd]

theorem su2_symm (a d e : Fin 4) : su2 a d e = -su2 a e d := by
  fin_cases a <;> fin_cases d <;> fin_cases e <;> simp [su2]

theorem curv_symm (c : ℝ → Fin 3 → ℝ) (t : ℝ) (d e : Fin 4) : curv c t d e = -curv c t e d := by
  unfold curv frameCurv
  have : ∑ a, su2 a d e • connE (lapse c) (fun i t => 2 * c t i) t a = -∑ a, su2 a e d • connE (lapse c) (fun i t => 2 * c t i) t a := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun a _ => by rw [su2_symm a d e, neg_smul]
  rw [this]
  abel

/-- How a side bends in the plane of the other two: `(v² + w² − u²)/(vw) − 1`. -/
def bend (u v w : ℝ) : ℝ := (v ^ 2 + w ^ 2 - u ^ 2) / (v * w) - 1

/-- The strength of the curvature. -/
def strength (u v w : ℝ) : ℝ := bend v w u * bend w u v - bend u v w

/-- The unit of one handedness, in the frame, for each direction. -/
def unitA (v w : ℝ) : Matrix (Fin 4) (Fin 4) ℝ := mA (1 / (4 * v * w)) (v * w) (-(w / (2 * v))) (-(v / (2 * w)))
def unitB (v w : ℝ) : Matrix (Fin 4) (Fin 4) ℝ := mB (1 / (4 * v * w)) (v * w) (-(w / (2 * v))) (-(v / (2 * w)))
def unitC (v w : ℝ) : Matrix (Fin 4) (Fin 4) ℝ := mC (1 / (4 * v * w)) (v * w) (-(w / (2 * v))) (-(v / (2 * w)))

section Algebra

variable {u v w : ℝ}

theorem space_A (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0) :
    -sideConn u v w 1 + (sideConn u v w 2 * sideConn u v w 3 - sideConn u v w 3 * sideConn u v w 2) = strength u v w • unitA v w := by
  ext a e
  fin_cases a <;> fin_cases e <;>
    simp [sideConn, mA, mB, mC, unitA, lift, turn, rate, strength, bend] <;> field_simp <;> ring

theorem space_B (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0) :
    -sideConn u v w 2 + (sideConn u v w 3 * sideConn u v w 1 - sideConn u v w 1 * sideConn u v w 3) = strength v w u • unitB w u := by
  ext a e
  fin_cases a <;> fin_cases e <;>
    simp [sideConn, mA, mB, mC, unitB, lift, turn, rate, strength, bend] <;> field_simp <;> ring

theorem space_C (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0) :
    -sideConn u v w 3 + (sideConn u v w 1 * sideConn u v w 2 - sideConn u v w 2 * sideConn u v w 1) = strength w u v • unitC u v := by
  ext a e
  fin_cases a <;> fin_cases e <;>
    simp [sideConn, mA, mB, mC, unitC, lift, turn, rate, strength, bend] <;> field_simp <;> ring

theorem time_A (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0) :
    sideConnD u v w 0 + (sideConn u v w 0 * sideConn u v w 1 - sideConn u v w 1 * sideConn u v w 0) = (2 * u ^ 2 * strength u v w) • unitA v w := by
  ext a e
  fin_cases a <;> fin_cases e <;>
    simp [sideConn, sideConnD, mA, unitA, lift, turn, liftD, rateD, turnD, rate, strength, bend] <;> field_simp <;> ring

theorem time_B (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0) :
    sideConnD u v w 1 + (sideConn u v w 0 * sideConn u v w 2 - sideConn u v w 2 * sideConn u v w 0) = (2 * v ^ 2 * strength v w u) • unitB w u := by
  ext a e
  fin_cases a <;> fin_cases e <;>
    simp [sideConn, sideConnD, mB, unitB, lift, turn, liftD, rateD, turnD, rate, strength, bend] <;> field_simp <;> ring

theorem time_C (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0) :
    sideConnD u v w 2 + (sideConn u v w 0 * sideConn u v w 3 - sideConn u v w 3 * sideConn u v w 0) = (2 * w ^ 2 * strength w u v) • unitC u v := by
  ext a e
  fin_cases a <;> fin_cases e <;>
    simp [sideConn, sideConnD, mC, unitC, lift, turn, liftD, rateD, turnD, rate, strength, bend] <;> field_simp <;> ring

/-- **The quiet half of the connection**: along the flow `u'/N − (v² + w² − u²)/(2vw) = −1`, with `u' = u · rate` and `N = 2uvw`. -/
theorem quiet_half (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0) : u * rate u v w / (2 * u * v * w) - (v ^ 2 + w ^ 2 - u ^ 2) / (2 * v * w) = -1 := by
  unfold rate
  field_simp
  ring

/-- The strengths over the areas add to zero. -/
theorem strength_sum (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0) : strength u v w / (v * w) + strength v w u / (w * u) + strength w u v / (u * v) = 0 := by
  unfold strength bend
  field_simp
  ring

/-- The three strengths vanish exactly when the three sides are equal. -/
theorem strength_zero_iff (hu : 0 < u) (hv : 0 < v) (hw : 0 < w) : (strength u v w = 0 ∧ strength v w u = 0 ∧ strength w u v = 0) ↔ u = v ∧ v = w := by
  constructor
  · rintro ⟨h0, h1, h2⟩
    have e0 : bend u v w * (v * w) = v ^ 2 + w ^ 2 - u ^ 2 - v * w := by unfold bend; field_simp
    have e1 : bend v w u * (w * u) = w ^ 2 + u ^ 2 - v ^ 2 - w * u := by unfold bend; field_simp
    have e2 : bend w u v * (u * v) = u ^ 2 + v ^ 2 - w ^ 2 - u * v := by unfold bend; field_simp
    unfold strength at h0 h1 h2
    generalize bend u v w = x at *
    generalize bend v w u = y at *
    generalize bend w u v = z at *
    have hx : x ^ 2 = y ^ 2 := by linear_combination (-x) * h0 + y * h1
    have hy : y ^ 2 = z ^ 2 := by linear_combination (-y) * h1 + z * h2
    have p1 : 0 < u * v := by positivity
    have p2 : 0 < v * w := by positivity
    have p3 : 0 < w * u := by positivity
    have round : x = 0 → y = 0 → z = 0 → u = v ∧ v = w := by
      intro x0 y0 z0
      rw [x0] at e0
      rw [y0] at e1
      rw [z0] at e2
      have q : (u - v) ^ 2 + (v - w) ^ 2 + (w - u) ^ 2 = 0 := by linear_combination (-2) * (e0 + e1 + e2)
      have a1 : (u - v) ^ 2 = 0 := by nlinarith [sq_nonneg (u - v), sq_nonneg (v - w), sq_nonneg (w - u)]
      have a2 : (v - w) ^ 2 = 0 := by nlinarith [sq_nonneg (u - v), sq_nonneg (v - w), sq_nonneg (w - u)]
      exact ⟨sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 a1), sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 a2)⟩
    have pu : 0 < u ^ 2 := by positivity
    have pv : 0 < v ^ 2 := by positivity
    have pw : 0 < w ^ 2 := by positivity
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 hx with r1 | r1 <;> rcases sq_eq_sq_iff_eq_or_eq_neg.1 hy with r2 | r2
    · have k : y * (y - 1) = 0 := by linear_combination h0 - y * (r2.symm) + r1
      rcases mul_eq_zero.1 k with k | k
      · exact round (by linarith) k (by linarith)
      · have ky : y = 1 := by linarith
        have kx : x = 1 := by linarith
        have kz : z = 1 := by linarith
        rw [kx] at e0
        rw [ky] at e1
        rw [kz] at e2
        have f0 : (v - w - u) * (v - w + u) = 0 := by linear_combination -e0
        have f1 : (w - u - v) * (w - u + v) = 0 := by linear_combination -e1
        have f2 : (u - v - w) * (u - v + w) = 0 := by linear_combination -e2
        rcases mul_eq_zero.1 f0 with f0 | f0 <;> rcases mul_eq_zero.1 f1 with f1 | f1 <;> rcases mul_eq_zero.1 f2 with f2 | f2 <;> exfalso <;> linarith
    · have k : y * (y + 1) = 0 := by linear_combination -h0 + y * r2 - r1
      rcases mul_eq_zero.1 k with k | k
      · exact round (by linarith) k (by linarith)
      · have ky : y = -1 := by linarith
        have kx : x = -1 := by linarith
        rw [kx] at e0
        rw [ky] at e1
        exfalso
        nlinarith
    · have k : y * (y + 1) = 0 := by linear_combination -h1 + z * r1 + y * r2
      rcases mul_eq_zero.1 k with k | k
      · exact round (by linarith) k (by linarith)
      · have ky : y = -1 := by linarith
        have kz : z = -1 := by linarith
        rw [ky] at e1
        rw [kz] at e2
        exfalso
        nlinarith
    · have k : y * (y - 1) = 0 := by linear_combination -h0 + y * r2 - r1
      rcases mul_eq_zero.1 k with k | k
      · exact round (by linarith) k (by linarith)
      · have kx : x = -1 := by linarith
        have kz : z = -1 := by linarith
        rw [kx] at e0
        rw [kz] at e2
        exfalso
        nlinarith
  · rintro ⟨rfl, rfl⟩
    have : bend u u u = 0 := by unfold bend; field_simp; ring
    simp [strength, this]

end Algebra

/-! ## 3. The graviton -/

section Flow

variable {t : ℝ}

/-- The curvature along the flow in the three planes of the universe. -/
theorem curv_space (h : ∀ t ∈ I, ∀ i, HasDerivAt (fun s => c s i) (wallForce (c t) i) t) (ht : t ∈ I) :
    curv c t 2 3 = strength (side c t 0) (side c t 1) (side c t 2) • unitA (side c t 1) (side c t 2) ∧
      curv c t 3 1 = strength (side c t 1) (side c t 2) (side c t 0) • unitB (side c t 2) (side c t 0) ∧
        curv c t 1 2 = strength (side c t 2) (side c t 0) (side c t 1) • unitC (side c t 0) (side c t 1) := by
  have p0 := (side_pos c t 0).ne'
  have p1 := (side_pos c t 1).ne'
  have p2 := (side_pos c t 2).ne'
  refine ⟨?_, ?_, ?_⟩
  · rw [← space_A p0 p1 p2]
    unfold curv frameCurv
    rw [connDE_zero (by decide), connDE_zero (by decide), connE_flow h ht]
    simp [Fin.sum_univ_four, su2]
  · rw [← space_B p0 p1 p2]
    unfold curv frameCurv
    rw [connDE_zero (by decide), connDE_zero (by decide), connE_flow h ht]
    simp [Fin.sum_univ_four, su2]
  · rw [← space_C p0 p1 p2]
    unfold curv frameCurv
    rw [connDE_zero (by decide), connDE_zero (by decide), connE_flow h ht]
    simp [Fin.sum_univ_four, su2]

/-- And in the three planes with the time of the flow. -/
theorem curv_time (hI : IsOpen I) (h : ∀ t ∈ I, ∀ i, HasDerivAt (fun s => c s i) (wallForce (c t) i) t) (ht : t ∈ I) :
    curv c t 0 1 = (2 * side c t 0 ^ 2 * strength (side c t 0) (side c t 1) (side c t 2)) • unitA (side c t 1) (side c t 2) ∧
      curv c t 0 2 = (2 * side c t 1 ^ 2 * strength (side c t 1) (side c t 2) (side c t 0)) • unitB (side c t 2) (side c t 0) ∧
        curv c t 0 3 = (2 * side c t 2 ^ 2 * strength (side c t 2) (side c t 0) (side c t 1)) • unitC (side c t 0) (side c t 1) := by
  have p0 := (side_pos c t 0).ne'
  have p1 := (side_pos c t 1).ne'
  have p2 := (side_pos c t 2).ne'
  have d0 : connDE (lapse c) (fun i t => 2 * c t i) t 0 1 = _ := connDE_flow hI h ht 0
  have d1 : connDE (lapse c) (fun i t => 2 * c t i) t 0 2 = _ := connDE_flow hI h ht 1
  have d2 : connDE (lapse c) (fun i t => 2 * c t i) t 0 3 = _ := connDE_flow hI h ht 2
  refine ⟨?_, ?_, ?_⟩
  · rw [← time_A p0 p1 p2]
    unfold curv frameCurv
    rw [d0, connDE_zero (by decide), connE_flow h ht]
    simp [Fin.sum_univ_four, su2]
  · rw [← time_B p0 p1 p2]
    unfold curv frameCurv
    rw [d1, connDE_zero (by decide), connE_flow h ht]
    simp [Fin.sum_univ_four, su2]
  · rw [← time_C p0 p1 p2]
    unfold curv frameCurv
    rw [d2, connDE_zero (by decide), connE_flow h ht]
    simp [Fin.sum_univ_four, su2]

/-- The curvature at `t` is its own mirror image: per unit of area it is the same in a pair of directions and in the other pair. -/
def SelfDual (c : ℝ → Fin 3 → ℝ) (t : ℝ) : Prop :=
  (1 / (lapse c t * side c t 0)) • curv c t 0 1 = (1 / (side c t 1 * side c t 2)) • curv c t 2 3 ∧
    (1 / (lapse c t * side c t 1)) • curv c t 0 2 = (1 / (side c t 2 * side c t 0)) • curv c t 3 1 ∧
      (1 / (lapse c t * side c t 2)) • curv c t 0 3 = (1 / (side c t 0 * side c t 1)) • curv c t 1 2

/-- **The curvature has only one of its two hands.** -/
theorem self_dual (hI : IsOpen I) (h : ∀ t ∈ I, ∀ i, HasDerivAt (fun s => c s i) (wallForce (c t) i) t) (ht : t ∈ I) : SelfDual c t := by
  have p0 := (side_pos c t 0).ne'
  have p1 := (side_pos c t 1).ne'
  have p2 := (side_pos c t 2).ne'
  obtain ⟨a1, a2, a3⟩ := curv_space h ht
  obtain ⟨b1, b2, b3⟩ := curv_time hI h ht
  unfold SelfDual
  rw [a1, a2, a3, b1, b2, b3, lapse_eq]
  simp only [smul_smul]
  refine ⟨?_, ?_, ?_⟩ <;> congr 1 <;> field_simp

/-- **There is no curvature exactly when the universe is round.** -/
theorem flat_iff_round (hI : IsOpen I) (h : ∀ t ∈ I, ∀ i, HasDerivAt (fun s => c s i) (wallForce (c t) i) t) (ht : t ∈ I) :
    (∀ d e, curv c t d e = 0) ↔ c t 0 = c t 1 ∧ c t 1 = c t 2 := by
  have p0 := side_pos c t 0
  have p1 := side_pos c t 1
  have p2 := side_pos c t 2
  obtain ⟨a1, a2, a3⟩ := curv_space h ht
  obtain ⟨b1, b2, b3⟩ := curv_time hI h ht
  have hs : ∀ i j, side c t i = side c t j ↔ c t i = c t j := fun i j => by
    unfold side
    rw [Real.exp_eq_exp]
    constructor <;> intro k <;> linarith
  rw [← hs, ← hs, ← strength_zero_iff p0 p1 p2]
  constructor
  · intro k
    have k1 := congrFun (congrFun (a1.symm.trans (k 2 3)) 1) 0
    have k2 := congrFun (congrFun (a2.symm.trans (k 3 1)) 2) 0
    have k3 := congrFun (congrFun (a3.symm.trans (k 1 2)) 3) 0
    simp [unitA, unitB, unitC, mA, mB, mC, p0.ne', p1.ne', p2.ne'] at k1 k2 k3
    exact ⟨k1, k2, k3⟩
  · rintro ⟨k1, k2, k3⟩
    rw [k1] at a1 b1
    rw [k2] at a2 b2
    rw [k3] at a3 b3
    rw [zero_smul] at a1 a2 a3
    rw [mul_zero, zero_smul] at b1 b2 b3
    have dd : ∀ d, curv c t d d = 0 := fun d => by
      have e := curv_symm c t d d
      have e2 : (2 : ℝ) • curv c t d d = 0 := by rw [two_smul]; nth_rw 1 [e]; exact neg_add_cancel _
      exact (smul_eq_zero.1 e2).resolve_left two_ne_zero
    have b1' : curv c t 1 0 = 0 := by rw [curv_symm, b1, neg_zero]
    have b2' : curv c t 2 0 = 0 := by rw [curv_symm, b2, neg_zero]
    have b3' : curv c t 3 0 = 0 := by rw [curv_symm, b3, neg_zero]
    have a1' : curv c t 3 2 = 0 := by rw [curv_symm, a1, neg_zero]
    have a2' : curv c t 1 3 = 0 := by rw [curv_symm, a2, neg_zero]
    have a3' : curv c t 2 1 = 0 := by rw [curv_symm, a3, neg_zero]
    intro d e
    match d, e with
    | 0, 0 => exact dd 0
    | 0, 1 => exact b1
    | 0, 2 => exact b2
    | 0, 3 => exact b3
    | 1, 0 => exact b1'
    | 1, 1 => exact dd 1
    | 1, 2 => exact a3
    | 1, 3 => exact a2'
    | 2, 0 => exact b2'
    | 2, 1 => exact a3'
    | 2, 2 => exact dd 2
    | 2, 3 => exact a1
    | 3, 0 => exact b3'
    | 3, 1 => exact a2
    | 3, 2 => exact a1'
    | 3, 3 => exact dd 3

/-- **The life of a closed universe is a nonlinear graviton**: its Ricci flow is a four-dimensional vacuum with curvature of one hand. -/
theorem flow_graviton (hI : IsOpen I) (h : ∀ t ∈ I, ∀ i, HasDerivAt (fun s => c s i) (wallForce (c t) i) t) :
    IsVacuum (instanton c) (eulerSlab I) ∧ ∀ t ∈ I, SelfDual c t := ⟨flow_ricci_flat hI h, fun _ ht => self_dual hI h ht⟩

end Flow

/-- **The universe of `E₂` and the theta functions is a nonlinear graviton**, for all large times. -/
theorem modular_graviton {u₀ m : ℝ} (hu : u₀ < 0) (hm : 0 < m) :
    ∃ T₀ : ℝ, IsVacuum (instanton (uni u₀ m)) (eulerSlab (Set.Ioi T₀)) ∧ ∀ T > T₀, SelfDual (uni u₀ m) T := by
  obtain ⟨c0, c1, c2⟩ := theta_halphen hu
  have h : ∀ᶠ T in atTop, 0 < uniFace th0 u₀ m T ∧ 0 < uniFace th1 u₀ m T ∧ 0 < uniFace th2 u₀ m T ∧ 0 < T := by
    filter_upwards [uniFace_pos (m := m) c0.continuousAt, uniFace_pos (m := m) c1.continuousAt, uniFace_pos (m := m) c2.continuousAt,
      eventually_gt_atTop 0] with T h0 h1 h2 hT
    exact ⟨h0, h1, h2, hT⟩
  obtain ⟨T₀, h0⟩ := eventually_atTop.1 h
  have hf : ∀ T ∈ Set.Ioi T₀, ∀ i, HasDerivAt (fun s => uni u₀ m s i) (wallForce (uni u₀ m T) i) T := fun T hT i => by
    obtain ⟨p0, p1, p2, hT0⟩ := h0 T (le_of_lt hT)
    exact force_of_halphen p0 p1 p2 (uni_halphen hu hm hT0) i
  obtain ⟨g1, g2⟩ := flow_graviton isOpen_Ioi hf
  exact ⟨T₀, g1, fun T hT => g2 T hT⟩

end RH.HalphenFlow

#print axioms RH.HalphenFlow.connE_flow
#print axioms RH.HalphenFlow.connDE_flow
#print axioms RH.HalphenFlow.quiet_half
#print axioms RH.HalphenFlow.strength_sum
#print axioms RH.HalphenFlow.strength_zero_iff
#print axioms RH.HalphenFlow.curv_space
#print axioms RH.HalphenFlow.curv_time
#print axioms RH.HalphenFlow.self_dual
#print axioms RH.HalphenFlow.flat_iff_round
#print axioms RH.HalphenFlow.flow_graviton
#print axioms RH.HalphenFlow.modular_graviton
