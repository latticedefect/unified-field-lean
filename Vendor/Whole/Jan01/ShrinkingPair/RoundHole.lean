import Vendor.Whole.Jan01.ShrinkingPair.DiracRest

/-!
# The charged hole with less charge than mass, and the space at its edge: one family

Tom, 2027-01-02: "Yes, go", to holes with less charge than mass. Such a hole is round, at rest and warm. In the coordinates in which space is flat up to a factor its metric is `−N² dt² + V² (dx² + dy² + dz²)` with

`T = e r² + M r + e s²`, `V = T/r²`, `N = (r² − s²)/T`, and the potential `Q (r² + s²)/(M T)`, `Q² = M² − 4 e² s²`.

* `round_electric`: for a round metric and a round potential Einstein's and Maxwell's equations are four equations in the distance.
* **`hole_exact`**: this family solves them, for every `e` and `s`, outside `r = s`.
* **`hole_is_it`**: at `e = 1` it is the charged hole of mass `M` and charge `Q`: `N² = 1 − 2M/R + Q²/R²`, `R = T/r` the radius that measures areas.
* **`zoom`**: the hole seen `c` times closer is the member `e = c`, with its clock slowed `c` times. So at `e = 0` stands the space at the edge: `V = M/r`, and `N = (r² − s²)/(M r)`. With `s = 0` too it is the cold one of `Throat.lean`.
* **`pull_at_edge`**: the pull at the edge is `2s/(M + 2es)²`, and so its warmth, over `2π`. It is nothing exactly for `s = 0`, where the charge is the mass.

**What it teaches.** The hole and the space at its edge are not two things, one near the other. They are the two ends of one family of exact solutions, and zooming in is going along it.

**Triviality check.** Reissner and Nordström's solution in isotropic coordinates. New in the tree: the family, and the cold and warm edges as its end.
-/

set_option autoImplicit false

noncomputable section

namespace RH.ShrinkingPair.RoundHole

open Filter Topology RH.GravityLaw RH.GravityLaw.Calculus RH.GravityLaw.KerrGeodesic RH.GravityLaw.Linearised RH.ShrinkingPair.Weyl RH.ShrinkingPair.StaticLight RH.ShrinkingPair.Balanced RH.ShrinkingPair.SmallMoves RH.ShrinkingPair.Throat

local notation "pd" => coordPartial

local macro "fsr" : tactic => `(tactic| first | (field_simp; done) | (field_simp; ring))

/-! ## 1. Functions of the distance -/

/-- A function of the distance with its two slopes, on a set of distances. -/
structure Profile (F F₁ F₂ : ℝ → ℝ) (S : Set ℝ) : Prop where
  smooth : ∀ r ∈ S, ContDiffAt ℝ 2 F r
  one : ∀ r ∈ S, HasDerivAt F (F₁ r) r
  two : ∀ r ∈ S, HasDerivAt F₁ (F₂ r) r

/-- The direction of a place. -/
def dir (y : Coord 3) (i : Fin 3) : ℝ := y i / radius y

theorem dir_sq {y : Coord 3} (hy : y ≠ 0) : dir y 0 ^ 2 + dir y 1 ^ 2 + dir y 2 ^ 2 = 1 := by
  have h : radius y ^ 2 = y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 := Real.sq_sqrt (by positivity)
  have r0 := (radius_pos hy).ne'
  simp only [dir, div_pow]
  rw [← add_div, ← add_div, ← h, div_self (pow_ne_zero 2 r0)]

section radial
variable {F F₁ F₂ : ℝ → ℝ} {S : Set ℝ} {y : Coord 3}

theorem radius_diff (hy : y ≠ 0) : DifferentiableAt ℝ radius y := (contDiffAt_radius hy).differentiableAt (by norm_num)

/-- The slopes of an arrow along the direction. -/
theorem arrow {g : ℝ → ℝ} {g₁ : ℝ} (hy : y ≠ 0) (hg : HasDerivAt g g₁ (radius y)) (i j : Fin 3) :
    pd j (fun y => g (radius y) * dir y i) y = g₁ * (dir y i * dir y j) + g (radius y) * (((if i = j then 1 else 0) - dir y i * dir y j) / radius y) := by
  have r0 := (radius_pos hy).ne'
  have dr := radius_diff hy
  have dc : DifferentiableAt ℝ (fun z : Coord 3 => z i) y := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i).differentiableAt
  have dg : DifferentiableAt ℝ (fun z => g (radius z)) y := hg.differentiableAt.comp y dr
  have dq : DifferentiableAt ℝ (fun z => dir z i) y := by
    simp only [dir, div_eq_mul_inv]; exact dc.fun_mul (dr.fun_inv r0)
  have e1 : pd j (fun z => g (radius z)) y = g₁ * dir y j := by rw [coordPartial_real_comp hg.differentiableAt dr, hg.deriv, coordPartial_radius hy, dir]
  have e2 : pd j (fun z => dir z i) y = ((if i = j then 1 else 0) - dir y i * dir y j) / radius y := by
    show pd j (fun z : Coord 3 => z i / radius z) y = _
    have e3 : pd j (fun z : Coord 3 => z i) y = if i = j then 1 else 0 := by rw [coordPartial_coord]; split_ifs <;> simp_all
    rw [coordPartial_div dc dr r0, coordPartial_radius hy, e3, dir, dir]; fsr
  have e4 := coordPartial_mul (f := fun z => g (radius z)) (h := fun z => dir z i) dg dq j
  rw [e4, e1, e2]; ring

theorem Profile.at_rest (h : Profile F F₁ F₂ S) (hy : y ≠ 0) (hr : radius y ∈ S) : ContDiffAt ℝ 2 (fun y => F (radius y)) y := (h.smooth _ hr).comp y (contDiffAt_radius hy)

theorem Profile.slope (h : Profile F F₁ F₂ S) (hy : y ≠ 0) (hr : radius y ∈ S) (i : Fin 3) : pd i (fun y => F (radius y)) y = F₁ (radius y) * dir y i := by
  rw [coordPartial_real_comp (h.one _ hr).differentiableAt (radius_diff hy), (h.one _ hr).deriv, coordPartial_radius hy, dir]

theorem Profile.slopes (h : Profile F F₁ F₂ S) (hS : IsOpen S) (hy : y ≠ 0) (hr : radius y ∈ S) (i j : Fin 3) :
    pd j (pd i fun y => F (radius y)) y = F₂ (radius y) * (dir y i * dir y j) + F₁ (radius y) * (((if i = j then 1 else 0) - dir y i * dir y j) / radius y) := by
  have e : pd i (fun y => F (radius y)) =ᶠ[𝓝 y] fun y => F₁ (radius y) * dir y i := by
    filter_upwards [isOpen_ne.mem_nhds hy, (radius_diff hy).continuousAt.preimage_mem_nhds (hS.mem_nhds hr)] with z hz hz' using h.slope hz hz' i
  rw [coordPartial_congr e, arrow hy (h.two _ hr)]

end radial

/-! ## 2. Round metrics -/

/-- Half the logarithms of the entries: `n` for the time, `v` for space. -/
def pairOf (n v : ℝ → ℝ) (i : Fin 4) : Coord 4 → ℝ := static fun y => if i = 0 then n (radius y) else v (radius y)

/-- **A round metric at rest**: `−e^(2n) dt² + e^(2v) (dx² + dy² + dz²)`. -/
def round (n v : ℝ → ℝ) : MetricField 4 := diagExp sgn (pairOf n v)

/-- A function of the distance, on space and time. -/
def far (φ : ℝ → ℝ) : Coord 4 → ℝ := static fun y => φ (radius y)

/-- Where the distance is in `S`. -/
def shell (S : Set ℝ) : Set (Coord 4) := {p | space p ≠ 0 ∧ radius (space p) ∈ S}

theorem pair_zero (n v : ℝ → ℝ) : pairOf n v 0 = far n := by funext q; rw [pairOf, static, if_pos rfl]; rfl

theorem pair_succ (n v : ℝ → ℝ) (i : Fin 3) : pairOf n v i.succ = far v := by funext q; rw [pairOf, static, if_neg (Fin.succ_ne_zero i)]; rfl

section slopes
variable {F F₁ F₂ : ℝ → ℝ} {S : Set ℝ} {p : Coord 4}

theorem far_time (F : ℝ → ℝ) (p : Coord 4) : pd 0 (far F) p = 0 := (static_static _).pd_zero p

theorem far_time_two (F : ℝ → ℝ) (p : Coord 4) (k : Fin 4) : pd k (pd 0 (far F)) p = 0 ∧ pd 0 (pd k (far F)) p = 0 := by
  constructor
  · have e : pd 0 (far F) = fun _ => 0 := funext fun q => far_time F q
    rw [e, coordPartial_const]
  · exact ((static_static _).pd k).pd_zero p

theorem far_one (h : Profile F F₁ F₂ S) (hp : p ∈ shell S) (i : Fin 3) : pd i.succ (far F) p = F₁ (radius (space p)) * dir (space p) i := by
  rw [far, coordPartial_static_succ ((h.at_rest hp.1 hp.2).differentiableAt (by norm_num)), h.slope hp.1 hp.2]

theorem far_two (h : Profile F F₁ F₂ S) (hS : IsOpen S) (hp : p ∈ shell S) (i j : Fin 3) :
    pd j.succ (pd i.succ (far F)) p = F₂ (radius (space p)) * (dir (space p) i * dir (space p) j) + F₁ (radius (space p)) * (((if i = j then 1 else 0) - dir (space p) i * dir (space p) j) / radius (space p)) := by
  rw [far, coordPartial_two_static_succ (h.at_rest hp.1 hp.2), h.slopes hS hp.1 hp.2]

end slopes

section round
variable {n n₁ n₂ v v₁ v₂ φ φ₁ φ₂ : ℝ → ℝ} {S : Set ℝ}

/-- **Einstein's and Maxwell's equations for a round metric and a round potential at rest.** -/
theorem round_electric (hn : Profile n n₁ n₂ S) (hv : Profile v v₁ v₂ S) (hφ : Profile φ φ₁ φ₂ S) (hS : IsOpen S)
    (E1 : ∀ r ∈ S, n₂ r + 2 * n₁ r / r + n₁ r ^ 2 + n₁ r * v₁ r = Real.exp (-(2 * n r)) * φ₁ r ^ 2)
    (E2 : ∀ r ∈ S, -((n₁ r + v₁ r) / r) - (v₂ r + 2 * v₁ r / r + v₁ r ^ 2 + n₁ r * v₁ r) = Real.exp (-(2 * n r)) * φ₁ r ^ 2)
    (E3 : ∀ r ∈ S, -n₂ r + n₁ r / r - n₁ r ^ 2 + 2 * (n₁ r * v₁ r) - v₂ r + v₁ r / r + v₁ r ^ 2 = -(2 * (Real.exp (-(2 * n r)) * φ₁ r ^ 2)))
    (E4 : ∀ r ∈ S, φ₂ r + (2 / r + v₁ r - n₁ r) * φ₁ r = 0) :
    IsElectric (round n v) (far φ) (shell S) := by
  rw [round, electric_iff (f := pairOf n v) (Φ := far φ) (fun i => static_static _) (static_static _)]
  intro p hp
  have hr := hp.2
  have r0 := (radius_pos hp.1).ne'
  have e1 := E1 _ hr
  have e2 := E2 _ hr
  have e3 := E3 _ hr
  have hx := dir_sq hp.1
  have sm : ∀ i, ContDiffAt ℝ 2 (pairOf n v i) p := fun i => by
    refine Fin.cases ?_ (fun i => ?_) i
    · rw [pair_zero]; exact contDiffAt_static (hn.at_rest hp.1 hp.2)
    · rw [pair_succ]; exact contDiffAt_static (hv.at_rest hp.1 hp.2)
  have p0 : pairOf n v 0 p = n (radius (space p)) := by rw [pair_zero]; rfl
  have p1 : ∀ i : Fin 3, pairOf n v i.succ p = v (radius (space p)) := fun i => by rw [pair_succ]; rfl
  have u0 : up (pairOf n v) p 0 = -Real.exp (-(2 * n (radius (space p)))) := by rw [up, p0]; simp [sgn]
  have u1 : ∀ i : Fin 3, up (pairOf n v) p i.succ = Real.exp (-(2 * v (radius (space p)))) := fun i => by rw [up, p1, sgn_succ, one_mul]
  have o1 := far_one hn hp
  have o2 := far_one hv hp
  have o3 := far_one hφ hp
  have w1 := far_two hn hS hp
  have w2 := far_two hv hS hp
  have st : steep (pairOf n v) (far φ) p = Real.exp (-(2 * v (radius (space p)))) * φ₁ (radius (space p)) ^ 2 := by
    rw [steep, Fin.sum_univ_succ, far_time, Fin.sum_univ_three, u1, u1, u1, o3, o3, o3]
    linear_combination (Real.exp (-(2 * v (radius (space p)))) * φ₁ (radius (space p)) ^ 2) * hx
  constructor
  · intro k j
    rw [ricci_diagExp sgn_sq sm, load, st, u0, diagExp_apply]
    refine Fin.cases ?_ (fun a => ?_) k <;> refine Fin.cases ?_ (fun b => ?_) j
    · -- time and time
      have rt : ∀ l : Fin 3, ratio sgn (pairOf n v) l.succ 0 p = -(Real.exp (2 * n (radius (space p))) * Real.exp (-(2 * v (radius (space p))))) := fun l => by
        rw [ratio, p0, p1, sgn_succ, show sgn 0 = -1 from rfl, ← Real.exp_add]; ring_nf
      have ee : Real.exp (2 * n (radius (space p))) * Real.exp (-(2 * n (radius (space p)))) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      simp only [Fin.sum_univ_succ (n := 3), if_true, and_self, pair_zero, pair_succ, p0, far_time, far_time_two, rt, Fin.sum_univ_three, o1, o2, w1, show sgn 0 = -1 from rfl, if_true]
      generalize Real.exp (2 * n (radius (space p))) = X at *
      generalize Real.exp (-(2 * n (radius (space p)))) = Y at *
      generalize Real.exp (-(2 * v (radius (space p)))) = Z at *
      generalize radius (space p) = r at *
      generalize dir (space p) 0 = x0 at *
      generalize dir (space p) 1 = x1 at *
      generalize dir (space p) 2 = x2 at *
      simp only [div_eq_mul_inv] at *
      linear_combination (X * Z) * e1 + (Z * φ₁ r ^ 2) * ee + (X * Z * (n₂ r - n₁ r * r⁻¹ + n₁ r ^ 2 + n₁ r * v₁ r)) * hx
    · simp only [(Fin.succ_ne_zero b), (Fin.succ_ne_zero b).symm, and_false, if_false, pair_zero, pair_succ, far_time, far_time_two, Fin.sum_univ_succ (n := 3)]; simp
    · simp only [(Fin.succ_ne_zero a), (Fin.succ_ne_zero a).symm, false_and, if_false, pair_zero, pair_succ, far_time, far_time_two, Fin.sum_univ_succ (n := 3)]; simp
    · -- space and space
      have rt : ∀ l : Fin 3, ratio sgn (pairOf n v) l.succ b.succ p = 1 := fun l => by
        rw [ratio, p1, p1, sgn_succ, sgn_succ, sub_self, Real.exp_zero]; ring
      have vv : Real.exp (2 * v (radius (space p))) * Real.exp (-(2 * v (radius (space p)))) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      simp only [Fin.sum_univ_succ (n := 3), (Fin.succ_ne_zero a), (Fin.succ_ne_zero b), false_and, and_false, if_false, pair_zero, pair_succ, p1, far_time, far_time_two, rt, Fin.sum_univ_three, o1, o2, o3, w1, w2, sgn_succ, Fin.succ_inj, if_true]
      generalize Real.exp (2 * v (radius (space p))) = X at *
      generalize Real.exp (-(2 * n (radius (space p)))) = Y at *
      generalize Real.exp (-(2 * v (radius (space p)))) = Z at *
      generalize radius (space p) = r at *
      by_cases hab : a = b
      · subst hab
        simp only [if_true]
        generalize dir (space p) a = x at *
        generalize dir (space p) 0 = x0 at *
        generalize dir (space p) 1 = x1 at *
        generalize dir (space p) 2 = x2 at *
        simp only [div_eq_mul_inv] at *
        linear_combination e2 + x ^ 2 * e3 + (-(v₂ r) + v₁ r * r⁻¹ - v₁ r ^ 2 - n₁ r * v₁ r) * hx - (Y * φ₁ r ^ 2) * vv
      · have hba : b ≠ a := fun h => hab h.symm
        simp only [hab, hba, if_false]
        generalize dir (space p) a = x at *
        generalize dir (space p) b = x' at *
        simp only [div_eq_mul_inv] at *
        linear_combination (x * x') * e3
  · -- Maxwell's
    have fl : ∀ q ∈ shell S, ∀ l, flow (pairOf n v) (far φ) l q = Real.exp (v (radius (space q)) - n (radius (space q))) * φ₁ (radius (space q)) * dir (space q) l := fun q hq l => by
      have q0 : pairOf n v 0 q = n (radius (space q)) := by rw [pair_zero]; rfl
      have q1 : ∀ i : Fin 3, pairOf n v i.succ q = v (radius (space q)) := fun i => by rw [pair_succ]; rfl
      rw [flow, far_one hφ hq, Fin.sum_univ_succ, Fin.sum_univ_three, q0, q1, q1, q1, q1, show n (radius (space q)) + (v (radius (space q)) + v (radius (space q)) + v (radius (space q))) - 2 * v (radius (space q)) - 2 * n (radius (space q)) = v (radius (space q)) - n (radius (space q)) by ring]; ring
    have op : IsOpen (shell S) := by
      have h1 : IsOpen {y : Coord 3 | y ≠ 0 ∧ radius y ∈ S} := by
        have hc : Continuous radius := by unfold radius; fun_prop
        exact isOpen_ne.inter (hS.preimage hc)
      exact h1.preimage space.continuous
    have g1 : HasDerivAt (fun r => Real.exp (v r - n r) * φ₁ r) (Real.exp (v (radius (space p)) - n (radius (space p))) * (v₁ (radius (space p)) - n₁ (radius (space p))) * φ₁ (radius (space p)) + Real.exp (v (radius (space p)) - n (radius (space p))) * φ₂ (radius (space p))) (radius (space p)) := (((hv.one _ hr).sub (hn.one _ hr)).exp).mul (hφ.two _ hr)
    have each : ∀ l : Fin 3, pd l.succ (flow (pairOf n v) (far φ) l) p = pd l (fun y => (fun r => Real.exp (v r - n r) * φ₁ r) (radius y) * dir y l) (space p) := fun l => by
      have da : DifferentiableAt ℝ (fun y => (fun r => Real.exp (v r - n r) * φ₁ r) (radius y) * dir y l) (space p) := by
        have dc : DifferentiableAt ℝ (fun z : Coord 3 => z l) (space p) := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) l).differentiableAt
        have dq : DifferentiableAt ℝ (fun z => dir z l) (space p) := by
          simp only [dir, div_eq_mul_inv]; exact dc.fun_mul ((radius_diff hp.1).fun_inv r0)
        exact (g1.differentiableAt.comp (space p) (radius_diff hp.1)).fun_mul dq
      rw [coordPartial_congr_of_isOpen op (h := static fun y => (fun r => Real.exp (v r - n r) * φ₁ r) (radius y) * dir y l) (fun q hq => by rw [fl q hq]; rfl) hp, coordPartial_static_succ da]
    have e4 := E4 _ hr
    simp only [each, arrow hp.1 g1]
    rw [Fin.sum_univ_three]
    simp only [if_true]
    generalize radius (space p) = r at *
    generalize dir (space p) 0 = x0 at *
    generalize dir (space p) 1 = x1 at *
    generalize dir (space p) 2 = x2 at *
    simp only [div_eq_mul_inv] at *
    linear_combination (Real.exp (v r - n r)) * e4 + (Real.exp (v r - n r) * (v₁ r - n₁ r) * φ₁ r + Real.exp (v r - n r) * φ₂ r - Real.exp (v r - n r) * φ₁ r * r⁻¹) * hx

end round

/-! ## 3. The family -/

section family
variable (e M s : ℝ)

/-- `e r² + M r + e s²`. -/
def tee (r : ℝ) : ℝ := e * r ^ 2 + M * r + e * s ^ 2

/-- The clock and the rods: `N = (r² − s²)/T` and `V = T/r²`. -/
def clock (r : ℝ) : ℝ := (r ^ 2 - s ^ 2) / tee e M s r

def rod (r : ℝ) : ℝ := tee e M s r / r ^ 2

/-- The potential. -/
def push (Q r : ℝ) : ℝ := Q * (r ^ 2 + s ^ 2) / (M * tee e M s r)

def logN (r : ℝ) : ℝ := Real.log (r ^ 2 - s ^ 2) - Real.log (tee e M s r)

def logV (r : ℝ) : ℝ := Real.log (tee e M s r) - 2 * Real.log r

variable {e M s}

theorem tee_pos (he : 0 ≤ e) (hM : 0 < M) {r : ℝ} (hr : 0 < r) : 0 < tee e M s r := by
  have h1 : 0 < M * r := mul_pos hM hr
  have h2 : 0 ≤ e * r ^ 2 := by positivity
  have h3 : 0 ≤ e * s ^ 2 := by positivity
  rw [tee]; linarith

theorem gap_pos (hs : 0 ≤ s) {r : ℝ} (hr : s < r) : 0 < r ^ 2 - s ^ 2 := by nlinarith

theorem tee_deriv (e M s r : ℝ) : HasDerivAt (tee e M s) (2 * e * r + M) r := by
  have h2 : HasDerivAt (fun r : ℝ => r ^ 2) (2 * r) r := by simpa using hasDerivAt_pow 2 r
  refine (((h2.const_mul e).add ((hasDerivAt_id r).const_mul M)).add_const (e * s ^ 2)).congr_deriv ?_
  ring

theorem gap_deriv (s r : ℝ) : HasDerivAt (fun r : ℝ => r ^ 2 - s ^ 2) (2 * r) r := by simpa using (hasDerivAt_pow 2 r).sub_const (s ^ 2)

theorem exp_clock (he : 0 ≤ e) (hM : 0 < M) (hs : 0 ≤ s) {r : ℝ} (hr : s < r) : Real.exp (logN e M s r) = clock e M s r ∧ Real.exp (logV e M s r) = rod e M s r := by
  have r0 := hs.trans_lt hr
  have t0 := tee_pos (s := s) he hM r0
  have g0 := gap_pos hs hr
  constructor
  · rw [logN, Real.exp_sub, Real.exp_log g0, Real.exp_log t0, clock]
  · rw [logV, Real.exp_sub, Real.exp_log t0, two_mul, Real.exp_add, Real.exp_log r0, rod, sq]

theorem logN_profile (he : 0 ≤ e) (hM : 0 < M) (hs : 0 ≤ s) : Profile (logN e M s) (fun r => 2 * r / (r ^ 2 - s ^ 2) - (2 * e * r + M) / tee e M s r)
    (fun r => (2 * (r ^ 2 - s ^ 2) - 2 * r * (2 * r)) / (r ^ 2 - s ^ 2) ^ 2 - (2 * e * tee e M s r - (2 * e * r + M) * (2 * e * r + M)) / tee e M s r ^ 2) (Set.Ioi s) := by
  refine ⟨fun r hr => ?_, fun r hr => ?_, fun r hr => ?_⟩ <;> have r0 := hs.trans_lt (hr : s < r) <;> have t0 := tee_pos (s := s) he hM r0 <;> have g0 := gap_pos hs hr
  · have c1 : ContDiffAt ℝ 2 (fun r : ℝ => r ^ 2 - s ^ 2) r := by fun_prop
    have c2 : ContDiffAt ℝ 2 (tee e M s) r := by unfold tee; fun_prop
    exact (c1.log g0.ne').sub (c2.log t0.ne')
  · exact ((gap_deriv s r).log g0.ne').sub ((tee_deriv e M s r).log t0.ne')
  · have h1 : HasDerivAt (fun r : ℝ => 2 * r) 2 r := by simpa using (hasDerivAt_id r).const_mul 2
    have h2 : HasDerivAt (fun r : ℝ => 2 * e * r + M) (2 * e) r := by simpa using ((hasDerivAt_id r).const_mul (2 * e)).add_const M
    exact (h1.div (gap_deriv s r) g0.ne').sub (h2.div (tee_deriv e M s r) t0.ne')

theorem logV_profile (he : 0 ≤ e) (hM : 0 < M) (hs : 0 ≤ s) : Profile (logV e M s) (fun r => (2 * e * r + M) / tee e M s r - 2 * r⁻¹)
    (fun r => (2 * e * tee e M s r - (2 * e * r + M) * (2 * e * r + M)) / tee e M s r ^ 2 - 2 * (-(r ^ 2)⁻¹)) (Set.Ioi s) := by
  refine ⟨fun r hr => ?_, fun r hr => ?_, fun r hr => ?_⟩ <;> have r0 := hs.trans_lt (hr : s < r) <;> have t0 := tee_pos (s := s) he hM r0
  · have c2 : ContDiffAt ℝ 2 (tee e M s) r := by unfold tee; fun_prop
    exact (c2.log t0.ne').sub (contDiffAt_const.mul (contDiffAt_id.log r0.ne'))
  · exact ((tee_deriv e M s r).log t0.ne').sub ((Real.hasDerivAt_log r0.ne').const_mul 2)
  · have h2 : HasDerivAt (fun r : ℝ => 2 * e * r + M) (2 * e) r := by simpa using ((hasDerivAt_id r).const_mul (2 * e)).add_const M
    exact (h2.div (tee_deriv e M s r) t0.ne').sub ((hasDerivAt_inv r0.ne').const_mul 2)

theorem push_profile (he : 0 ≤ e) (hM : 0 < M) (hs : 0 ≤ s) (Q : ℝ) : Profile (push e M s Q) (fun r => Q * (r ^ 2 - s ^ 2) / tee e M s r ^ 2)
    (fun r => (Q * (2 * r) * tee e M s r ^ 2 - Q * (r ^ 2 - s ^ 2) * (2 * tee e M s r * (2 * e * r + M))) / (tee e M s r ^ 2) ^ 2) (Set.Ioi s) := by
  refine ⟨fun r hr => ?_, fun r hr => ?_, fun r hr => ?_⟩ <;> have r0 := hs.trans_lt (hr : s < r) <;> have t0 := tee_pos (s := s) he hM r0
  · have c2 : ContDiffAt ℝ 2 (tee e M s) r := by unfold tee; fun_prop
    have c1 : ContDiffAt ℝ 2 (fun r : ℝ => Q * (r ^ 2 + s ^ 2)) r := by fun_prop
    exact c1.div (contDiffAt_const.mul c2) (mul_pos hM t0).ne'
  · have h1 : HasDerivAt (fun r : ℝ => Q * (r ^ 2 + s ^ 2)) (Q * (2 * r)) r := by
      have h2 : HasDerivAt (fun r : ℝ => r ^ 2) (2 * r) r := by simpa using hasDerivAt_pow 2 r
      exact (h2.add_const _).const_mul Q
    refine (h1.div ((tee_deriv e M s r).const_mul M) (mul_pos hM t0).ne').congr_deriv ?_
    have t1 := t0.ne'
    have m1 := hM.ne'
    rw [div_eq_div_iff (by positivity) (by positivity)]
    rw [tee]; ring
  · have h3 : HasDerivAt (fun r => tee e M s r ^ 2) (2 * tee e M s r * (2 * e * r + M)) r := by
      have h4 : HasDerivAt (fun r => tee e M s r ^ 2) _ r := (tee_deriv e M s r).pow 2
      refine h4.congr_deriv ?_
      push_cast; ring
    exact (((gap_deriv s r).const_mul Q).div h3 (pow_ne_zero 2 t0.ne'))

/-- **The family solves Einstein's and Maxwell's equations**, for every `e`, outside the edge. -/
theorem hole_exact (he : 0 ≤ e) (hM : 0 < M) (hs : 0 ≤ s) {Q : ℝ} (hQ : Q ^ 2 = M ^ 2 - 4 * e ^ 2 * s ^ 2) : IsElectric (round (logN e M s) (logV e M s)) (far (push e M s Q)) (shell (Set.Ioi s)) := by
  have all : ∀ r ∈ Set.Ioi s, 0 < r ∧ 0 < tee e M s r ∧ 0 < r ^ 2 - s ^ 2 ∧ Real.exp (-(2 * logN e M s r)) * (Q * (r ^ 2 - s ^ 2) / tee e M s r ^ 2) ^ 2 = (M ^ 2 - 4 * e ^ 2 * s ^ 2) / tee e M s r ^ 2 := fun r hr => by
    have r0 := hs.trans_lt (hr : s < r)
    have t0 := tee_pos (s := s) he hM r0
    have g0 := gap_pos hs hr
    refine ⟨r0, t0, g0, ?_⟩
    rw [Real.exp_neg, two_mul, Real.exp_add, (exp_clock he hM hs hr).1, clock, ← hQ]
    have := t0.ne'
    have := g0.ne'
    field_simp
  refine round_electric (logN_profile he hM hs) (logV_profile he hM hs) (push_profile he hM hs Q) isOpen_Ioi ?_ ?_ ?_ ?_ <;> intro r hr <;> obtain ⟨r0, t0, g0, q0⟩ := all r hr <;> have r1 := r0.ne' <;> have t1 := t0.ne' <;> have g1 := g0.ne'
  · rw [q0]
    have ht : tee e M s r = e * r ^ 2 + M * r + e * s ^ 2 := rfl
    rw [ht] at t1 ⊢
    field_simp
    ring
  · rw [q0]
    have ht : tee e M s r = e * r ^ 2 + M * r + e * s ^ 2 := rfl
    rw [ht] at t1 ⊢
    field_simp
    ring
  · rw [q0]
    have ht : tee e M s r = e * r ^ 2 + M * r + e * s ^ 2 := rfl
    rw [ht] at t1 ⊢
    field_simp
    ring
  · field_simp
    ring

/-- **At `e = 1` it is the charged hole** of mass `M` and charge `Q`, `R = T/r` the radius that measures areas. -/
theorem hole_is_it (hM : 0 < M) (hs : 0 ≤ s) {Q r : ℝ} (hQ : Q ^ 2 = M ^ 2 - 4 * s ^ 2) (hr : s < r) :
    clock 1 M s r ^ 2 = 1 - 2 * M / (tee 1 M s r / r) + Q ^ 2 / (tee 1 M s r / r) ^ 2 ∧ r * rod 1 M s r = tee 1 M s r / r := by
  have r0 := hs.trans_lt hr
  have t1 := (tee_pos (e := 1) (s := s) zero_le_one hM r0).ne'
  have r1 := r0.ne'
  constructor
  · rw [hQ, clock]
    have ht : tee 1 M s r = 1 * r ^ 2 + M * r + 1 * s ^ 2 := rfl
    rw [ht] at t1 ⊢
    field_simp
    ring
  · rw [rod]; fsr

/-- **The hole seen `c` times closer is the member `e = c` of the family**, with its clock slowed `c` times. -/
theorem zoom {c : ℝ} (hc : 0 < c) (M s r : ℝ) (hr : r ≠ 0) (h0 : tee c M s r ≠ 0) : c * rod 1 M (c * s) (c * r) = rod c M s r ∧ clock 1 M (c * s) (c * r) = c * clock c M s r := by
  have ht : tee 1 M (c * s) (c * r) = c * tee c M s r := by rw [tee, tee]; ring
  have c0 := hc.ne'
  constructor
  · rw [rod, rod, ht]; fsr
  · rw [clock, clock, ht]; fsr

/-- **At `e = 0` stands the space at the edge.** -/
theorem edge_is (M s : ℝ) {r : ℝ} (hr : r ≠ 0) : rod 0 M s r = M / r ∧ clock 0 M s r = (r ^ 2 - s ^ 2) / (M * r) := by
  constructor
  · rw [rod, tee]; fsr
  · rw [clock, tee]; congr 1; ring

/-- **The pull at the edge**: how fast the clock goes up from nothing, for each length. -/
theorem pull_at_edge (he : 0 ≤ e) (hM : 0 < M) (hs : 0 < s) : HasDerivAt (clock e M s) (2 * s / (M + 2 * e * s) ^ 2 * rod e M s s) s ∧ clock e M s s = 0 := by
  have t0 := tee_pos (e := e) (s := s) he hM hs
  have t1 := t0.ne'
  have s1 := hs.ne'
  have d0 : M + 2 * e * s ≠ 0 := by positivity
  constructor
  · refine ((gap_deriv s s).div (tee_deriv e M s s) t1).congr_deriv ?_
    have ht : tee e M s s = s * (M + 2 * e * s) := by rw [tee]; ring
    rw [rod, ht]
    fsr
  · rw [clock, sub_self, zero_div]

end family

end RH.ShrinkingPair.RoundHole

end

#print axioms RH.ShrinkingPair.RoundHole.round_electric
#print axioms RH.ShrinkingPair.RoundHole.hole_exact
#print axioms RH.ShrinkingPair.RoundHole.hole_is_it
#print axioms RH.ShrinkingPair.RoundHole.zoom
#print axioms RH.ShrinkingPair.RoundHole.edge_is
#print axioms RH.ShrinkingPair.RoundHole.pull_at_edge
