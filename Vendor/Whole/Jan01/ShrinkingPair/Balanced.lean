import Vendor.Whole.Jan01.ShrinkingPair.StaticLight
import Vendor.Whole.Jan01.ShrinkingPair.Einstein

/-!
# Bodies that stay at rest by themselves, anywhere in space: the push of their charges is the pull of their masses

Tom, 2027-01-01: "Add charge next". Two black holes at rest without charge need something between them (`TwoHoles.nobody_rests`). Here each body has as much charge as mass. Then nothing is needed, and they need not be on a line: they may be anywhere, any number of them.

One function `V` on space gives everything: the metric `−V⁻² dt² + V² (dx² + dy² + dz²)` and the potential `1/V` of the charges.

* **`balanced_iff`**: this solves Einstein's and Maxwell's equations together, exactly, if and only if `V` solves Laplace's equation.
* **`balanced_bodies`**: so `V = 1 + Σ m_j/|x − x_j|`, with Newton's potentials of any bodies at any places, is an exact solution everywhere off the bodies. **`between_regular`**: also on the line between two of them, where the holes without charge have an angle that does not close: here the metric is smooth there.
* **`hang_iff`**: a small body with the charge `e` for each unit of its mass hangs at rest at a place exactly if `1 − e` times the slope of `V` is zero there. **`hang_anywhere`**: with `e = 1` it hangs at every place; without charge only where the pulls of the bodies cancel.

**What it teaches.** Pull and push are not equal only in Newton's and Coulomb's law: with charge equal to mass they cancel in the exact equations, where nothing is small. And then the equations are linear again, as for bodies at the speed of light (`SideBySide.lean`).

**Triviality check.** Majumdar and Papapetrou, 1947. The Ricci tensor is the tree's `ricci_diagExp`, the field is its gauge field in one colour (`StaticLight.lean`). New in the tree: an exact field of several bodies at rest with nothing between them.

**Not here.** That the places `x_j` are horizons (Hartle and Hawking). Bodies in nature with as much charge as mass: an electron has `2 · 10²¹` times more charge than that, a star almost none. That the rest is stable.
-/

set_option autoImplicit false

noncomputable section

namespace RH.ShrinkingPair.Balanced

open Filter Topology RH.GravityLaw RH.GravityLaw.Calculus RH.GravityLaw.KerrGeodesic RH.GravityLaw.Linearised RH.ColeyProblems RH.ShrinkingPair.Weyl RH.ShrinkingPair.StaticLight

local notation "pd" => coordPartial

/-! ## 1. One function for the metric and the potential -/

/-- The sign with which `log V` enters. -/
def sig (i : Fin 4) : ℝ := if i = 0 then -1 else 1

/-- Half the logarithms of the entries of the metric. -/
def bal (V : Coord 3 → ℝ) (i : Fin 4) : Coord 4 → ℝ := static fun y => sig i * Real.log (V y)

/-- The metric `−V⁻² dt² + V² (dx² + dy² + dz²)`. -/
def rest (V : Coord 3 → ℝ) : MetricField 4 := diagExp sgn (bal V)

/-- The potential `1/V`. -/
def volt (V : Coord 3 → ℝ) : Coord 4 → ℝ := static fun y => (V y)⁻¹

theorem static_static (U : Coord 3 → ℝ) : Static (static U) := fun q t => by
  have h0 : space (Pi.single 0 1 : Coord 4) = 0 := by funext j; simp
  simp only [static, map_add, map_smul, h0, smul_zero, add_zero]

section one
variable {V : Coord 3 → ℝ} {p : Coord 4}

/-- The slope of `log V`, with a zero for the time. -/
def D (V : Coord 3 → ℝ) (p : Coord 4) (l : Fin 4) : ℝ := pd l (static fun y => Real.log (V y)) p

/-- Its second slopes. -/
def DD (V : Coord 3 → ℝ) (p : Coord 4) (k l : Fin 4) : ℝ := pd k (pd l (static fun y => Real.log (V y))) p

theorem smooth_log (hV : ContDiffAt ℝ 2 V (space p)) (h0 : 0 < V (space p)) : ContDiffAt ℝ 2 (fun y => Real.log (V y)) (space p) := hV.log h0.ne'

theorem smooth_bal (hV : ContDiffAt ℝ 2 V (space p)) (h0 : 0 < V (space p)) (i : Fin 4) : ContDiffAt ℝ 2 (bal V i) p := contDiffAt_static (contDiffAt_const.mul (smooth_log hV h0))

theorem bal_eq (i : Fin 4) : bal V i = fun q => sig i * static (fun y => Real.log (V y)) q := rfl

theorem pd_bal (i l : Fin 4) : pd l (bal V i) p = sig i * D V p l := by rw [bal_eq, coordPartial_const_mul]; rfl

theorem pd_pd_bal (i k l : Fin 4) : pd k (pd l (bal V i)) p = sig i * DD V p k l := by
  have e : pd l (bal V i) = fun q => sig i * pd l (static fun y => Real.log (V y)) q := funext fun q => by rw [bal_eq, coordPartial_const_mul]
  rw [e, coordPartial_const_mul]; rfl

theorem D_zero : D V p 0 = 0 := (static_static _).pd_zero p

theorem DD_zero (k : Fin 4) : DD V p 0 k = 0 ∧ DD V p k 0 = 0 := by
  refine ⟨((static_static _).pd k).pd_zero p, ?_⟩
  have e : pd 0 (static fun y => Real.log (V y)) = fun _ => 0 := funext fun q => (static_static _).pd_zero q
  rw [DD, e, coordPartial_const]

theorem DD_symm (hV : ContDiffAt ℝ 2 V (space p)) (h0 : 0 < V (space p)) (k l : Fin 4) : DD V p k l = DD V p l k := coordPartial_comm (contDiffAt_static (smooth_log hV h0)) k l

theorem D_succ (hV : ContDiffAt ℝ 2 V (space p)) (h0 : 0 < V (space p)) (l : Fin 3) : D V p l.succ = pd l V (space p) / V (space p) := by
  have hd := hV.differentiableAt (by norm_num)
  rw [D, coordPartial_static_succ ((smooth_log hV h0).differentiableAt (by norm_num)), coordPartial_real_comp (Real.differentiableAt_log h0.ne') hd, Real.deriv_log]
  ring

theorem DD_succ (hV : ContDiffAt ℝ 2 V (space p)) (h0 : 0 < V (space p)) (l : Fin 3) : DD V p l.succ l.succ + D V p l.succ ^ 2 = pd l (pd l V) (space p) / V (space p) := by
  have hd := hV.differentiableAt (by norm_num)
  have e : pd l (fun y => Real.log (V y)) =ᶠ[𝓝 (space p)] fun y => pd l V y / V y := by
    filter_upwards [eventually_differentiableAt hV, hV.continuousAt.eventually (lt_mem_nhds h0)] with y h1 h2
    rw [coordPartial_real_comp (Real.differentiableAt_log h2.ne') h1, Real.deriv_log]; ring
  have h1 : DD V p l.succ l.succ = pd l (pd l fun y => Real.log (V y)) (space p) := coordPartial_two_static_succ (smooth_log hV h0) l l
  have hn := h0.ne'
  rw [h1, coordPartial_congr e, coordPartial_div (differentiableAt_coordPartial hV l) hd hn, D_succ hV h0]
  field_simp
  ring

/-- Laplace's equation for `V`, in the slopes of `log V`. -/
theorem sum_DD (hV : ContDiffAt ℝ 2 V (space p)) (h0 : 0 < V (space p)) : DD V p 1 1 + DD V p 2 2 + DD V p 3 3 + (D V p 1 ^ 2 + D V p 2 ^ 2 + D V p 3 ^ 2) = laplacian V (space p) / V (space p) := by
  have h1 := DD_succ hV h0 0
  have h2 := DD_succ hV h0 1
  have h3 := DD_succ hV h0 2
  rw [show (Fin.succ 0 : Fin 4) = 1 from rfl] at h1
  rw [show (Fin.succ 1 : Fin 4) = 2 from rfl] at h2
  rw [show (Fin.succ 2 : Fin 4) = 3 from rfl] at h3
  rw [laplacian, Fin.sum_univ_three, add_div, add_div, ← h1, ← h2, ← h3]; ring

theorem pd_volt (hV : ContDiffAt ℝ 2 V (space p)) (h0 : 0 < V (space p)) (l : Fin 4) : pd l (volt V) p = -(D V p l / V (space p)) := by
  refine Fin.cases ?_ (fun l => ?_) l
  · rw [D_zero, volt, (static_static _).pd_zero p]; simp
  · have hd := hV.differentiableAt (by norm_num)
    rw [D_succ hV h0, volt, coordPartial_static_succ (hd.fun_inv h0.ne'), coordPartial_inv hd h0.ne']
    have hn := h0.ne'
    field_simp

theorem exp_two (h0 : 0 < V (space p)) : Real.exp (2 * static (fun y => Real.log (V y)) p) = V (space p) ^ 2 := by
  have : 2 * static (fun y => Real.log (V y)) p = Real.log (V (space p) ^ 2) := by rw [Real.log_pow]; rfl
  rw [this, Real.exp_log (pow_pos h0 2)]

/-- **The Ricci tensor is twice the stress of the charges' field** where `V` solves Laplace's equation. -/
theorem ricci_rest (hV : ContDiffAt ℝ 2 V (space p)) (h0 : 0 < V (space p)) (hl : laplacian V (space p) = 0) (k j : Fin 4) : ricci (rest V) k j p = 2 * load (bal V) (volt V) p k j := by
  have sy := DD_symm hV h0
  have sm := smooth_bal hV h0
  have hS := sum_DD hV h0
  rw [hl, zero_div] at hS
  have hn := h0.ne'
  have pv : ∀ l, pd l (volt V) p = -(D V p l / V (space p)) := pd_volt hV h0
  have ex := exp_two h0
  generalize V (space p) = v at pv ex h0 hn
  set X := static (fun y => Real.log (V y)) p with hX
  have E1 : Real.exp (2 * X) = v ^ 2 := ex
  have E2 : Real.exp (-(2 * X)) = (v ^ 2)⁻¹ := by rw [Real.exp_neg, E1]
  have b : ∀ i, bal V i p = sig i * X := fun i => rfl
  have s0 : sig 0 = -1 := rfl
  have s1 : sig 1 = 1 := rfl
  have s2 : sig 2 = 1 := rfl
  have s3 : sig 3 = 1 := rfl
  have u0 : up (bal V) p 0 = -(v ^ 2) := by rw [up, b, s0, ← E1]; simp [sgn]
  have u1 : up (bal V) p 1 = (v ^ 2)⁻¹ := by rw [up, b, s1, ← E2]; simp [sgn]
  have u2 : up (bal V) p 2 = (v ^ 2)⁻¹ := by rw [up, b, s2, ← E2]; simp [sgn]
  have u3 : up (bal V) p 3 = (v ^ 2)⁻¹ := by rw [up, b, s3, ← E2]; simp [sgn]
  have st : steep (bal V) (volt V) p = (D V p 1 ^ 2 + D V p 2 ^ 2 + D V p 3 ^ 2) / v ^ 4 := by
    simp only [steep, Fin.sum_univ_four, pv, u0, u1, u2, u3, D_zero]
    field_simp; ring
  have z := fun k => (DD_zero (V := V) (p := p) k).1
  have z' := fun k => (DD_zero (V := V) (p := p) k).2
  rw [rest, ricci_diagExp sgn_sq sm, load, st, u0, pv, pv, diagExp_apply, b]
  simp only [pd_bal, pd_pd_bal, Fin.sum_univ_four, s0, s1, s2, s3, D_zero, z]
  have r : ∀ l, ratio sgn (bal V) l j p = sgn l * sgn j * Real.exp (2 * (sig j * X) - 2 * (sig l * X)) := fun l => rfl
  have a : ∀ i : Fin 4, i = 0 ∨ (i ≠ 0 ∧ sig i = 1 ∧ sgn i = 1) := fun i => by fin_cases i <;> simp [sig, sgn]
  have g1 : sgn 1 = 1 := rfl
  have g2 : sgn 2 = 1 := rfl
  have g3 : sgn 3 = 1 := rfl
  rcases a k with rfl | ⟨hk, sk, -⟩ <;> rcases a j with rfl | ⟨hj, sj, gj⟩
  · simp only [if_true, and_self, r, g1, g2, g3, s0, s1, s2, s3, D_zero, z]
    have e4 : Real.exp (2 * (-1 * X) - 2 * (1 * X)) = (v ^ 4)⁻¹ := by
      rw [show 2 * (-1 * X) - 2 * (1 * X) = -(2 * X) + -(2 * X) by ring, Real.exp_add, E2, ← mul_inv]; congr 1; ring
    have e5 : Real.exp (2 * (-1 * X)) = (v ^ 2)⁻¹ := by rw [show 2 * (-1 * X) = -(2 * X) by ring, E2]
    have g0 : sgn 0 = -1 := rfl
    rw [e4, e5, g0]
    field_simp
    linear_combination (-1 : ℝ) * hS
  · simp only [hj, hj.symm, if_false, and_false, D_zero, z, z']; ring
  · simp only [hk, hk.symm, if_false, false_and, D_zero, z, z']; ring
  · by_cases hkj : j = k
    · subst hkj
      simp only [hj, false_and, if_true, if_false, r, sj, gj, g1, g2, g3, s0, s1, s2, s3, D_zero, z]
      have e0 : Real.exp (2 * (1 * X) - 2 * (1 * X)) = 1 := by rw [sub_self, Real.exp_zero]
      have e5 : Real.exp (2 * (1 * X)) = v ^ 2 := by rw [one_mul, E1]
      rw [e0, e5]
      field_simp
      linear_combination (-1 : ℝ) * hS
    · simp only [hkj, Ne.symm hkj, hk, false_and, if_false, sk, sj, sy k j]
      field_simp
      ring

/-- What flows out of a place is minus the slope of `V`. -/
theorem flow_rest {q : Coord 4} (hV : ContDiffAt ℝ 2 V (space q)) (h0 : 0 < V (space q)) (l : Fin 3) : flow (bal V) (volt V) l q = -pd l.succ (static V) q := by
  have hn := h0.ne'
  have b : ∀ i, bal V i q = sig i * static (fun y => Real.log (V y)) q := fun i => rfl
  have sl : sig l.succ = 1 := by rw [sig, if_neg (Fin.succ_ne_zero l)]
  have e : ∑ m, bal V m q - 2 * bal V l.succ q - 2 * bal V 0 q = 2 * static (fun y => Real.log (V y)) q := by
    simp only [b, Fin.sum_univ_four, sl]; simp [sig]; ring
  rw [flow, e, exp_two h0, pd_volt hV h0, D_succ hV h0, coordPartial_static_succ (hV.differentiableAt (by norm_num))]
  field_simp

end one

/-- **Einstein's and Maxwell's equations together are Laplace's equation for `V`.** -/
theorem balanced_iff {V : Coord 3 → ℝ} {W : Set (Coord 3)} (hW : IsOpen W) (hV : ∀ y ∈ W, ContDiffAt ℝ 2 V y) (h0 : ∀ y ∈ W, 0 < V y) :
    IsElectric (rest V) (volt V) (space ⁻¹' W) ↔ ∀ y ∈ W, laplacian V y = 0 := by
  have hM : ∀ p ∈ space ⁻¹' W, ∑ l, pd l.succ (flow (bal V) (volt V) l) p = -laplacian V (space p) := fun p hp => by
    rw [laplacian, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [coordPartial_congr_of_isOpen (hW.preimage space.continuous) (h := fun q => -pd l.succ (static V) q) (fun q hq => flow_rest (hV _ hq) (h0 _ hq) l) hp, coordPartial_neg, coordPartial_two_static_succ (hV _ hp)]
  rw [rest, electric_iff (f := bal V) (Φ := volt V) (fun i => static_static _) (static_static _)]
  constructor
  · intro h y hy
    have hs : space (Fin.cons 0 y : Coord 4) = y := by funext i; simp
    have hy' : (Fin.cons 0 y : Coord 4) ∈ space ⁻¹' W := by show space _ ∈ W; rw [hs]; exact hy
    have h1 := (h _ hy').2
    rw [hM _ hy', hs] at h1; linarith
  · intro h p hp
    exact ⟨ricci_rest (hV _ hp) (h0 _ hp) (h _ hp), by rw [hM p hp, h _ hp, neg_zero]⟩

/-! ## 2. Any number of bodies at any places -/

section bodies
variable {N : ℕ} (m : Fin N → ℝ) (x : Fin N → E3)

/-- `1 + Σ m_j/|y − x_j|`: one minus Newton's potential of the bodies. -/
def well (y : Coord 3) : ℝ := 1 - ∑ j, pointMass (m j) (y - place (x j))

/-- Everywhere off the bodies. -/
def clear : Set (Coord 3) := {y | ∀ j, y - place (x j) ≠ 0}

theorem isOpen_clear : IsOpen (clear x) := by
  have e : clear x = ⋂ j, {y | y - place (x j) ≠ 0} := by ext y; simp [clear]
  rw [e]
  exact isOpen_iInter_of_finite fun j => isOpen_ne_fun (continuous_id.sub continuous_const) continuous_const

variable {m x}

theorem smooth_well {y : Coord 3} (hy : y ∈ clear x) : ContDiffAt ℝ 2 (well m x) y := contDiffAt_const.sub (ContDiffAt.sum fun j _ => contDiffAt_term (hy j))

theorem well_pos (hm : ∀ j, 0 ≤ m j) (y : Coord 3) : 0 < well m x y := by
  have : ∑ j, pointMass (m j) (y - place (x j)) ≤ 0 := Finset.sum_nonpos fun j _ => div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (hm j)) (Real.sqrt_nonneg _)
  unfold well; linarith

theorem well_harmonic {y : Coord 3} (hy : y ∈ clear x) : laplacian (well m x) y = 0 := by
  have hS : ContDiffAt ℝ 2 (fun y => ∑ j, pointMass (m j) (y - place (x j))) y := ContDiffAt.sum fun j _ => contDiffAt_term (hy j)
  have h1 : laplacian (fun y => ∑ j, pointMass (m j) (y - place (x j))) y = 0 := by
    rw [laplacian_sum _ fun j _ => contDiffAt_term (hy j)]
    exact Finset.sum_eq_zero fun j _ => by rw [laplacian_shift, laplacian_pointMass (hy j)]
  have e : ∀ i, pd i (well m x) =ᶠ[𝓝 y] fun y => -pd i (fun y => ∑ j, pointMass (m j) (y - place (x j))) y := fun i => by
    filter_upwards [eventually_differentiableAt hS] with z hz
    have : well m x = fun y => 1 - (fun y => ∑ j, pointMass (m j) (y - place (x j))) y := rfl
    rw [this, coordPartial_sub (differentiableAt_const _) hz, coordPartial_const, zero_sub]
  have h2 : laplacian (well m x) y = -laplacian (fun y => ∑ j, pointMass (m j) (y - place (x j))) y := by
    rw [laplacian, laplacian, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [coordPartial_congr (e i), coordPartial_neg]
  rw [h2, h1, neg_zero]

/-- **Any number of bodies at any places, each with as much charge as mass: an exact solution of Einstein's and Maxwell's equations**, everywhere off the bodies. -/
theorem balanced_bodies (hm : ∀ j, 0 ≤ m j) : IsElectric (rest (well m x)) (volt (well m x)) (space ⁻¹' clear x) :=
  (balanced_iff (isOpen_clear x) (fun _ hy => smooth_well hy) fun y _ => well_pos hm y).2 fun _ hy => well_harmonic hy

theorem regular_rest {V : Coord 3 → ℝ} {p : Coord 4} (hV : ContDiffAt ℝ 2 V (space p)) (h0 : 0 < V (space p)) : RegularAt (rest V) p := by
  have hs := fun i => (smooth_bal hV h0 i).differentiableAt (by norm_num)
  refine ⟨fun q => Matrix.isSymm_diagonal _, ?_, fun i j => ?_⟩
  · rw [rest, diagExp, Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.2 fun i _ => mul_ne_zero (sign_ne_zero sgn_sq i) (Real.exp_ne_zero _)
  · simp only [rest, diagExp_apply]
    by_cases h : i = j
    · simp only [if_pos h]; exact (((hs i).const_mul 2).exp).const_mul _
    · simp only [if_neg h]; exact differentiableAt_const _

/-- **Between two bodies there is nothing**: at every time and every place of the line between them the field is a smooth solution. -/
theorem between_regular {m : Fin 2 → ℝ} {x : Fin 2 → E3} (hm : ∀ j, 0 ≤ m j) (hx : x 0 ≠ x 1) {s : ℝ} (h0 : 0 < s) (h1 : s < 1) {p : Coord 4} (hp : space p = place (x 0) + s • (place (x 1) - place (x 0))) :
    p ∈ space ⁻¹' clear x ∧ RegularAt (rest (well m x)) p := by
  have hd : place (x 1) - place (x 0) ≠ 0 := shift_ne hx.symm
  have hc : space p ∈ clear x := fun j => by
    rw [hp]
    fin_cases j
    · show place (x 0) + s • (place (x 1) - place (x 0)) - place (x 0) ≠ 0
      rw [add_sub_cancel_left]; exact smul_ne_zero h0.ne' hd
    · show place (x 0) + s • (place (x 1) - place (x 0)) - place (x 1) ≠ 0
      have : place (x 0) + s • (place (x 1) - place (x 0)) - place (x 1) = (s - 1) • (place (x 1) - place (x 0)) := by rw [sub_smul, one_smul]; abel
      rw [this]; exact smul_ne_zero (sub_ne_zero.2 h1.ne) hd
  exact ⟨hc, regular_rest (smooth_well hc) (well_pos hm _)⟩

end bodies

/-! ## 3. A small charged body -/

/-- The motion of a small body with the charge `e` for each unit of its mass: free fall, and the push of the field. -/
def ChargedFall (g : MetricField 4) (Φ : Coord 4 → ℝ) (e : ℝ) (γ : ℝ → Coord 4) : Prop :=
  ∀ t l, HasDerivAt (fun u => mom g γ u l) (1 / 2 * pd l (fun q => quad g q (vel γ t)) (γ t) + e * ∑ a, StaticLight.slope Φ (γ t) l a * vel γ t a) t

/-- Without charge it is free fall. -/
theorem charged_zero {g : MetricField 4} {Φ : Coord 4 → ℝ} {γ : ℝ → Coord 4} (hg : ∀ t, RegularAt g (γ t)) (h : ∀ t, TwiceDiffAt γ t) : ChargedFall g Φ 0 γ ↔ IsGeodesic g γ := by
  refine forall_congr' fun t => ?_
  refine Iff.trans ?_ (isGeodesicAt_iff_momentum (hg t) (h t)).symm
  simp only [zero_mul, add_zero]

/-- The line of a body at rest at the place `y`, by its own clock. -/
def stand (V : Coord 3 → ℝ) (y : Coord 3) (t : ℝ) : Coord 4 := Fin.cons (V y * t) y

theorem space_stand (V : Coord 3 → ℝ) (y : Coord 3) (t : ℝ) : space (stand V y t) = y := by funext i; simp [stand]

theorem vel_stand (V : Coord 3 → ℝ) (y : Coord 3) (t : ℝ) : vel (stand V y) t = Fin.cons (V y) 0 := by
  funext i
  refine Fin.cases ?_ (fun i => ?_) i
  · have h : HasDerivAt (fun t : ℝ => V y * t) (V y) t := by simpa using (hasDerivAt_id t).const_mul (V y)
    exact h.deriv
  · exact (hasDerivAt_const t (y i)).deriv

/-- **Where a small charged body hangs at rest**: exactly where `1 − e` times the slope of `V` is zero. -/
theorem hang_iff {V : Coord 3 → ℝ} {y : Coord 3} (hV : ContDiffAt ℝ 2 V y) (h0 : 0 < V y) (e : ℝ) : ChargedFall (rest V) (volt V) e (stand V y) ↔ ∀ l, (1 - e) * pd l V y = 0 := by
  have hn := h0.ne'
  have hq : ∀ q : Coord 4, quad (rest V) q (Fin.cons (V y) 0 : Coord 4) = -(V y ^ 2 * Real.exp (2 * bal V 0 q)) := fun q => by
    have c0 : (Fin.cons (V y) 0 : Coord 4) 0 = V y := rfl
    have c1 : (Fin.cons (V y) 0 : Coord 4) 1 = 0 := rfl
    have c2 : (Fin.cons (V y) 0 : Coord 4) 2 = 0 := rfl
    have c3 : (Fin.cons (V y) 0 : Coord 4) 3 = 0 := rfl
    simp only [quad, rest, diagExp, dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_four, c0, c1, c2, c3]
    simp [sgn]; ring
  have hm : ∀ u l, mom (rest V) (stand V y) u l = mom (rest V) (stand V y) 0 l := fun u l => by
    have hb : ∀ i, bal V i (stand V y u) = bal V i (stand V y 0) := fun i => by simp only [bal, static, space_stand]
    simp only [mom, vel_stand, rest, diagExp, Matrix.mulVec_diagonal, hb]
  have hV' : ∀ t, ContDiffAt ℝ 2 V (space (stand V y t)) := fun t => by rw [space_stand]; exact hV
  have h0' : ∀ t, 0 < V (space (stand V y t)) := fun t => by rw [space_stand]; exact h0
  have key : ∀ t (l : Fin 3), 1 / 2 * pd l.succ (fun q => quad (rest V) q (Fin.cons (V y) 0 : Coord 4)) (stand V y t) + e * ∑ a, StaticLight.slope (volt V) (stand V y t) l.succ a * (Fin.cons (V y) 0 : Coord 4) a = (1 - e) * pd l V y / V y := fun t l => by
    have hd := ((smooth_bal (hV' t) (h0' t) 0).differentiableAt (by norm_num)).const_mul 2
    have e1 : Real.exp (2 * bal V 0 (stand V y t)) = (V y ^ 2)⁻¹ := by
      have h1 := exp_two (V := V) (p := stand V y t) (h0' t)
      rw [space_stand] at h1
      have : 2 * bal V 0 (stand V y t) = -(2 * static (fun y => Real.log (V y)) (stand V y t)) := by rw [bal_eq]; simp [sig]
      rw [this, Real.exp_neg, h1]
    simp only [hq]
    rw [coordPartial_neg, coordPartial_const_mul, coordPartial_exp hd, coordPartial_const_mul, pd_bal, D_succ (hV' t) (h0' t), space_stand, e1, Fin.sum_univ_succ]
    have e2 : StaticLight.slope (volt V) (stand V y t) l.succ 0 = -(pd l V y / V y / V y) := by
      rw [StaticLight.slope, if_pos rfl, if_neg (Fin.succ_ne_zero l), sub_zero, pd_volt (hV' t) (h0' t), D_succ (hV' t) (h0' t), space_stand]
    rw [e2]
    simp [sig]
    field_simp
    ring
  have key0 : ∀ t, 1 / 2 * pd 0 (fun q => quad (rest V) q (Fin.cons (V y) 0 : Coord 4)) (stand V y t) + e * ∑ a, StaticLight.slope (volt V) (stand V y t) 0 a * (Fin.cons (V y) 0 : Coord 4) a = 0 := fun t => by
    have hs : Static fun q => quad (rest V) q (Fin.cons (V y) 0 : Coord 4) := fun q s => by simp only [hq, bal, static_static _ q s]
    have s00 : StaticLight.slope (volt V) (stand V y t) 0 0 = 0 := by rw [StaticLight.slope]; exact sub_self _
    rw [hs.pd_zero, Fin.sum_univ_succ, s00]
    simp
  constructor
  · intro h l
    have h1 := h 0 l.succ
    have ec : (fun u => mom (rest V) (stand V y) u l.succ) = fun _ => mom (rest V) (stand V y) 0 l.succ := funext fun u => hm u _
    rw [ec, vel_stand, key] at h1
    have h2 := h1.unique (hasDerivAt_const (0 : ℝ) _)
    exact (div_eq_zero_iff.1 h2).resolve_right hn
  · intro h t l
    have ec : (fun u => mom (rest V) (stand V y) u l) = fun _ => mom (rest V) (stand V y) 0 l := funext fun u => hm u _
    rw [ec, vel_stand]
    refine (hasDerivAt_const t _).congr_deriv ?_
    refine Fin.cases ?_ (fun l => ?_) l
    · rw [key0]
    · rw [key, h, zero_div]

/-- **With as much charge as mass it hangs at every place**, whatever bodies there are. -/
theorem hang_anywhere {V : Coord 3 → ℝ} {y : Coord 3} (hV : ContDiffAt ℝ 2 V y) (h0 : 0 < V y) : ChargedFall (rest V) (volt V) 1 (stand V y) := (hang_iff hV h0 1).2 fun l => by rw [sub_self, zero_mul]

end RH.ShrinkingPair.Balanced

end

#print axioms RH.ShrinkingPair.Balanced.balanced_iff
#print axioms RH.ShrinkingPair.Balanced.balanced_bodies
#print axioms RH.ShrinkingPair.Balanced.between_regular
#print axioms RH.ShrinkingPair.Balanced.charged_zero
#print axioms RH.ShrinkingPair.Balanced.hang_iff
#print axioms RH.ShrinkingPair.Balanced.hang_anywhere
