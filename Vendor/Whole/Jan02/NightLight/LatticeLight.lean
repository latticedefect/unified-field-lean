import Vendor.Whole.Jan01.OneLagrangian.Taylor
import Vendor.Whole.Jan01.ClosedSums.Closed

/-!
# Light on any lattice: no closed cell lets light begin or end, what flows out of a region was in it, and the cost of a face is `½a⁴F²`

Tom's derivation chain (`docs/DERIVATION_CHAIN_CLEAN.md`): §6.2, the circulation round small loops gives Maxwell's equations; §8.6.9, a plaquette is `exp(ia²F)`, so `Re(1 − P) ≈ ½a⁴F²` and the sum over the plaquettes becomes the energy of the field.

Light on a lattice is an angle on every step. A lattice is a group of places `S` with a map `d` of the steps to it, in any dimension and with any steps.

**What the tree had.** For `ℤ/2` and `ℤ/q` the rule that a boundary has no boundary (`YangMills.Z2Torus.d2_d1`, ym_gap's `xd2q_xd1q`), and for a pure change of phase that a triangle sees nothing (`RH.ThesisDirac.flux_stays`).
For real angles on the 24 ways the triangles, their action and its equation (`RH.OneLagrangian.round`, `Back`, `lightCost`, `feel_limit`, `maxwell`), and that what spreads into a region comes through its surface (`RH.ThesisDirac.gauss`).
Used here by name: `RH.ClosedSums.sum_mul_div` (the sum by parts on a closed space), `RH.OneLagrangian.along_limit` (the mean along a way to second order).
The files of the 24 ways have too many imports to build on, so `Back` and `tri` are written again; `tri` has the formula of `round`.

**1. Nothing begins in a cell.** `sq`, `tri`: the angle round a square and round a triangle.
* **`cube_closed`**: the angles round the six faces of a cube, each seen from outside, add up to nothing. **`cell_closed`**: so do those of the four triangles of a tetrahedron. This is `dF = 0` on the lattice: no charge of magnetism.
* **`cell_charge`**: if the angle of each face is only known up to whole turns, the six add up to a whole number of turns. That number is what a vortex or a monopole in the cell is counted by.

**2. What flows out was in it.** **`flow_out`**: for a flow that is taken back by the step back, the sum of what every place of a region sends out is what goes over the steps that leave the region.

**3. The cost of a face is the square of the field.** `phase`: a potential `A` summed along a step of the size `a`. `field`: its curl.
* **`tri_limit`**, **`sq_limit`**: the angle round a triangle over `a²` tends to `½F(u, w)`, round a square to `F(u, v)`.
* **`plaquette`**: `(1 − cos(angle))/a⁴ → ½F(u, v)²`: Wilson's cost of a face. **`wilson_limit`**: over all pairs of directions, `½ ∑ F²`, each plane counted twice. **`triangle_cost`**: for triangles, `⅛ ∑ F²` over any finite set of them; on the corners of the 24 ways `RH.ThesisDirac.triangles_are_maxwell` makes of it `6 ∑ F_μν²`.

**What it teaches.** The laws of light without sources need no equation: they say that a boundary has no boundary. The equation with sources comes from a cost, and the cost that Wilson chose is the energy of the field because an angle is `a²F` and a cosine begins with a square.

**Triviality check.** Part 1 is a sum in which every step is taken twice, both ways. Part 3 is Taylor's formula. All of it is known.

**What it is not.** A limit of the whole sum over the lattice, or of any quantum theory: the potential is given and smooth, and the limit is at one place.
-/

set_option autoImplicit false

noncomputable section

namespace RH.NightLight.LatticeLight

open Finset Filter Topology RH.OneLagrangian

/-! ## 1. Nothing begins in a cell -/

section Cells

variable {S W : Type*} [AddCommGroup S] [AddCommGroup W] (d : W →+ S)

/-- The angle of a step taken back is the angle taken away. -/
def Back (θ : S → W → ℝ) : Prop := ∀ x v, θ (x + d v) (-v) = -θ x v

/-- Round the triangle with the sides `u` and `w`. -/
def tri (θ : S → W → ℝ) (x : S) (u w : W) : ℝ := θ x u + θ (x + d u) (w - u) - θ x w

/-- Round the square with the sides `u` and `v`. -/
def sq (θ : S → W → ℝ) (x : S) (u v : W) : ℝ := θ x u + θ (x + d u) v - θ (x + d v) u - θ x v

/-- **Round the six faces of a cube the angles add up to nothing.** -/
theorem cube_closed (θ : S → W → ℝ) (x : S) (u v w : W) :
    (sq d θ (x + d w) u v - sq d θ x u v) + (sq d θ (x + d u) v w - sq d θ x v w) + (sq d θ (x + d v) w u - sq d θ x w u) = 0 := by
  simp only [sq, add_right_comm x (d w) (d u), add_right_comm x (d w) (d v), add_right_comm x (d v) (d u)]; ring

/-- **Round the four triangles of a tetrahedron the angles add up to nothing.** -/
theorem cell_closed {θ : S → W → ℝ} (h : Back d θ) (x : S) (u v w : W) :
    tri d θ x u v + tri d θ x v w + tri d θ x w u - tri d θ (x + d u) (v - u) (w - u) = 0 := by
  have e := h (x + d u) (w - u)
  have s1 : x + d u + d (w - u) = x + d w := by rw [add_assoc, ← map_add, add_sub_cancel]
  have s2 : x + d u + d (v - u) = x + d v := by rw [add_assoc, ← map_add, add_sub_cancel]
  rw [s1, neg_sub] at e
  simp only [tri, s2, sub_sub_sub_cancel_right]
  linarith

/-- **The charge of a cell is whole**: if the angle `f` of each of the six faces is right up to whole turns, they add up to a whole number of turns. -/
theorem cell_charge (θ : S → W → ℝ) (x : S) (u v w : W) {f : Fin 6 → ℝ} {n : Fin 6 → ℤ}
    (h0 : f 0 = sq d θ (x + d w) u v + 2 * Real.pi * n 0) (h1 : f 1 = sq d θ x u v + 2 * Real.pi * n 1)
    (h2 : f 2 = sq d θ (x + d u) v w + 2 * Real.pi * n 2) (h3 : f 3 = sq d θ x v w + 2 * Real.pi * n 3)
    (h4 : f 4 = sq d θ (x + d v) w u + 2 * Real.pi * n 4) (h5 : f 5 = sq d θ x w u + 2 * Real.pi * n 5) :
    ∃ m : ℤ, (f 0 - f 1) + (f 2 - f 3) + (f 4 - f 5) = 2 * Real.pi * m := by
  refine ⟨(n 0 - n 1) + (n 2 - n 3) + (n 4 - n 5), ?_⟩
  have c := cube_closed d θ x u v w
  rw [h0, h1, h2, h3, h4, h5]
  push_cast
  linear_combination c

/-! ## 2. What flows out was in it -/

variable [Fintype S] {T : Finset W}

/-- Every step of a closed lattice is a step back. -/
theorem turn_back (hT : ∀ v ∈ T, -v ∈ T) (G : S → W → ℝ) : ∑ x, ∑ v ∈ T, G (x + d v) (-v) = ∑ x, ∑ v ∈ T, G x v := by
  rw [sum_comm, sum_comm (s := univ) (t := T)]
  refine sum_nbij' (fun v => -v) (fun v => -v) hT hT (fun v _ => neg_neg v) (fun v _ => neg_neg v) fun v _ => ?_
  exact Equiv.sum_comp (Equiv.addRight (d v)) fun x => G x (-v)

open scoped Classical in
/-- **What a region sends out goes over the steps that leave it.** From `RH.ClosedSums.sum_mul_div`. -/
theorem flow_out (hT : ∀ v ∈ T, -v ∈ T) {j : S → W → ℝ} (hj : Back d j) (V : Finset S) :
    ∑ x ∈ V, ∑ v ∈ T, j x v = ∑ x ∈ V, ∑ v ∈ T with x + d v ∉ V, j x v := by
  let src : S × T → S := fun e => e.1
  let tgt : S × T → S := fun e => e.1 + d e.2
  let J : S × T → ℝ := fun e => j e.1 e.2
  let g : S → ℝ := fun x => if x ∈ V then 1 else 0
  have hsum : ∀ G : S → W → ℝ, ∑ e : S × T, G e.1 e.2 = ∑ x, ∑ v ∈ T, G x v := fun G => by
    rw [Fintype.sum_prod_type]
    exact sum_congr rfl fun x _ => sum_coe_sort T fun v => G x v
  have hdiv : ∀ x, RH.ClosedSums.div src tgt J x = 2 * ∑ v ∈ T, j x v := by
    intro x
    rw [RH.ClosedSums.div, sum_sub_distrib]
    have a1 : ∑ e : S × T, (if src e = x then J e else 0) = ∑ v ∈ T, j x v := by
      rw [hsum fun y v => if y = x then j y v else 0, sum_comm]
      exact sum_congr rfl fun v _ => by simp
    have a2 : ∑ e : S × T, (if tgt e = x then J e else 0) = -∑ v ∈ T, j x v := by
      rw [hsum fun y v => if y + d v = x then j y v else 0, ← turn_back d hT, sum_comm, ← sum_neg_distrib]
      refine sum_congr rfl fun v _ => ?_
      have : ∀ y, (if y + d v + d (-v) = x then j (y + d v) (-v) else 0) = if y = x then -j y v else 0 := fun y => by
        rw [map_neg, add_neg_cancel_right, hj y v]
      rw [sum_congr rfl fun y _ => this y, sum_ite_eq' univ x, if_pos (mem_univ x)]
    rw [a1, a2]; ring
  have key := RH.ClosedSums.sum_mul_div (src := src) (tgt := tgt) g J
  rw [sum_congr rfl fun x _ => by rw [hdiv x]] at key
  have l1 : ∑ x, g x * (2 * ∑ v ∈ T, j x v) = 2 * ∑ x ∈ V, ∑ v ∈ T, j x v := by
    simp only [g, ite_mul, one_mul, zero_mul, sum_ite_mem, univ_inter, ← mul_sum]
  have l2 : ∑ e, (g (src e) - g (tgt e)) * J e = 2 * ∑ x, ∑ v ∈ T, g x * (1 - g (x + d v)) * j x v := by
    have b := turn_back d hT fun x v => g x * (1 - g (x + d v)) * j x v
    have b2 : ∑ x, ∑ v ∈ T, g (x + d v) * (1 - g (x + d v + d (-v))) * j (x + d v) (-v) = -∑ x, ∑ v ∈ T, g (x + d v) * (1 - g x) * j x v := by
      rw [← sum_neg_distrib]
      refine sum_congr rfl fun x _ => ?_
      rw [← sum_neg_distrib]
      refine sum_congr rfl fun v _ => ?_
      rw [map_neg, add_neg_cancel_right, hj x v]; ring
    rw [b2] at b
    have c : ∑ e, (g (src e) - g (tgt e)) * J e = ∑ x, ∑ v ∈ T, (g x - g (x + d v)) * j x v := hsum fun x v => (g x - g (x + d v)) * j x v
    have s : ∑ x, ∑ v ∈ T, (g x - g (x + d v)) * j x v = ∑ x, ∑ v ∈ T, g x * (1 - g (x + d v)) * j x v - ∑ x, ∑ v ∈ T, g (x + d v) * (1 - g x) * j x v := by
      rw [← sum_sub_distrib]
      refine sum_congr rfl fun x _ => ?_
      rw [← sum_sub_distrib]
      exact sum_congr rfl fun v _ => by ring
    rw [c, s]; linarith
  have l3 : ∑ x, ∑ v ∈ T, g x * (1 - g (x + d v)) * j x v = ∑ x ∈ V, ∑ v ∈ T with x + d v ∉ V, j x v := by
    have : ∀ x, ∑ v ∈ T, g x * (1 - g (x + d v)) * j x v = if x ∈ V then ∑ v ∈ T with x + d v ∉ V, j x v else 0 := by
      intro x
      by_cases hx : x ∈ V
      · rw [if_pos hx, sum_filter]
        refine sum_congr rfl fun v _ => ?_
        by_cases hv : x + d v ∈ V <;> simp [g, hx, hv]
      · simp [g, hx]
    rw [sum_congr rfl fun x _ => this x, sum_ite_mem, univ_inter]
  rw [l1, l2, l3] at key
  linarith

end Cells

/-! ## 3. The cost of a face is the square of the field -/

section Limit

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (A : E → E →L[ℝ] ℝ)

/-- **The angle of a step**: the potential summed along it, from `y` in the direction `v`, at the spacing `a`. -/
def phase (a : ℝ) (y v : E) : ℝ := a * ∫ s in (0 : ℝ)..1, A (y + (a * s) • v) v

/-- The field of the potential: its curl. -/
def field (x u v : E) : ℝ := fderiv ℝ A x u v - fderiv ℝ A x v u

/-- Round the triangle with the sides `au`, `aw`. -/
def triAngle (a : ℝ) (x u w : E) : ℝ := phase A a x u + phase A a (x + a • u) (w - u) - phase A a x w

/-- Round the square with the sides `au`, `av`. -/
def sqAngle (a : ℝ) (x u v : E) : ℝ := phase A a x u + phase A a (x + a • u) v - phase A a (x + a • v) u - phase A a x v

theorem phase_along (a : ℝ) (x p v : E) : phase A a (x + a • p) v = a * along (fun z => A z v) x a p v := by
  rw [phase, along]
  congr 1
  refine intervalIntegral.integral_congr fun s _ => ?_
  show A _ v = A _ v
  congr 2
  rw [smul_add, smul_smul, add_assoc]

theorem phase_along_zero (a : ℝ) (x v : E) : phase A a x v = a * along (fun z => A z v) x a 0 v := by
  rw [← phase_along, smul_zero, add_zero]

variable {A}

/-- The mean along a way to first order. -/
theorem along_first (hA : ContDiff ℝ 2 A) (x p v : E) :
    Tendsto (fun a : ℝ => (along (fun z => A z v) x a p v - A x v) / a) (𝓝[≠] 0) (𝓝 (fderiv ℝ A x (p + (1 / 2 : ℝ) • v) v)) := by
  have hf : ContDiff ℝ 2 fun z => A z v := hA.clm_apply contDiff_const
  have hd : fderiv ℝ (fun z => A z v) x (p + (1 / 2 : ℝ) • v) = fderiv ℝ A x (p + (1 / 2 : ℝ) • v) v := by
    have h := ((hA.differentiable (by norm_num)) x).hasFDerivAt.clm_apply (hasFDerivAt_const v x)
    rw [h.fderiv]; simp
  have l := along_limit hf x p v
  have i : Tendsto (fun a : ℝ => a) (𝓝[≠] (0 : ℝ)) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have t := (i.mul l).add_const (fderiv ℝ (fun z => A z v) x (p + (1 / 2 : ℝ) • v))
  rw [zero_mul, zero_add, hd] at t
  refine t.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with a ha
  have ha' : a ≠ 0 := ha
  field_simp
  ring

/-- **The angle round a triangle is half the field times its sides**: over `a²` it tends to `½F(u, w)`. -/
theorem tri_limit (hA : ContDiff ℝ 2 A) (x u w : E) : Tendsto (fun a : ℝ => triAngle A a x u w / a ^ 2) (𝓝[≠] 0) (𝓝 (1 / 2 * field A x u w)) := by
  have t := ((along_first hA x 0 u).add (along_first hA x u (w - u))).sub (along_first hA x 0 w)
  have e : fderiv ℝ A x (0 + (1 / 2 : ℝ) • u) u + fderiv ℝ A x (u + (1 / 2 : ℝ) • (w - u)) (w - u) - fderiv ℝ A x (0 + (1 / 2 : ℝ) • w) w = 1 / 2 * field A x u w := by
    simp only [field, zero_add, map_add, map_sub, map_smul, ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]; ring
  rw [e] at t
  refine t.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with a ha
  have ha' : a ≠ 0 := ha
  rw [triAngle, phase_along_zero A a x u, phase_along, phase_along_zero A a x w]
  have s : A x (w - u) = A x w - A x u := map_sub _ _ _
  rw [s]
  field_simp
  ring

/-- **The angle round a square is the field times its sides**: over `a²` it tends to `F(u, v)`. -/
theorem sq_limit (hA : ContDiff ℝ 2 A) (x u v : E) : Tendsto (fun a : ℝ => sqAngle A a x u v / a ^ 2) (𝓝[≠] 0) (𝓝 (field A x u v)) := by
  have t := (((along_first hA x 0 u).add (along_first hA x u v)).sub (along_first hA x v u)).sub (along_first hA x 0 v)
  have e : fderiv ℝ A x (0 + (1 / 2 : ℝ) • u) u + fderiv ℝ A x (u + (1 / 2 : ℝ) • v) v - fderiv ℝ A x (v + (1 / 2 : ℝ) • u) u - fderiv ℝ A x (0 + (1 / 2 : ℝ) • v) v = field A x u v := by
    simp only [field, zero_add, map_add, map_smul, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]; ring
  rw [e] at t
  refine t.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with a ha
  have ha' : a ≠ 0 := ha
  rw [sqAngle, phase_along_zero A a x u, phase_along, phase_along, phase_along_zero A a x v]
  field_simp
  ring

/-- A cosine begins with a square. -/
theorem one_sub_cos (t : ℝ) : 1 - Real.cos t = 1 / 2 * t ^ 2 * Real.sinc (t / 2) ^ 2 := by
  have h : Real.cos t = 1 - 2 * Real.sin (t / 2) ^ 2 := by
    have := Real.cos_two_mul (t / 2)
    rw [mul_div_cancel₀ t two_ne_zero, Real.cos_sq'] at this
    linarith
  by_cases ht : t = 0
  · simp [ht]
  · rw [h, Real.sinc_of_ne_zero (div_ne_zero ht two_ne_zero)]
    field_simp
    ring

/-- **Wilson's cost of a face is `½a⁴F²`**: `(1 − cos(angle round the square))/a⁴ → ½F(u, v)²`. -/
theorem plaquette (hA : ContDiff ℝ 2 A) (x u v : E) : Tendsto (fun a : ℝ => (1 - Real.cos (sqAngle A a x u v)) / a ^ 4) (𝓝[≠] 0) (𝓝 (1 / 2 * field A x u v ^ 2)) := by
  have l := sq_limit hA x u v
  have i : Tendsto (fun a : ℝ => a ^ 2) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
    have : Tendsto (fun a : ℝ => a ^ 2) (𝓝 (0 : ℝ)) (𝓝 (0 ^ 2)) := (continuous_pow 2).tendsto 0
    rw [zero_pow two_ne_zero] at this
    exact tendsto_nhdsWithin_of_tendsto_nhds this
  have z : Tendsto (fun a : ℝ => sqAngle A a x u v) (𝓝[≠] 0) (𝓝 0) := by
    have := l.mul i
    rw [mul_zero] at this
    refine this.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with a ha
    exact div_mul_cancel₀ _ (pow_ne_zero 2 ha)
  have c : Tendsto (fun a : ℝ => Real.sinc (sqAngle A a x u v / 2)) (𝓝[≠] 0) (𝓝 1) := by
    have h := (Real.continuous_sinc.tendsto 0).comp (by simpa using z.div_const 2 : Tendsto (fun a : ℝ => sqAngle A a x u v / 2) (𝓝[≠] 0) (𝓝 0))
    rwa [Real.sinc_zero] at h
  have t := ((l.pow 2).const_mul (1 / 2)).mul (c.pow 2)
  rw [one_pow, mul_one] at t
  refine t.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with a ha
  have ha' : a ≠ 0 := ha
  rw [one_sub_cos]
  field_simp

/-- **Wilson's action at a place is the energy of the field**: over all pairs of directions, each plane twice, `½ ∑ F²`. -/
theorem wilson_limit {ι : Type*} [Fintype ι] (hA : ContDiff ℝ 2 A) (x : E) (e : ι → E) :
    Tendsto (fun a : ℝ => ∑ i, ∑ j, (1 - Real.cos (sqAngle A a x (e i) (e j))) / a ^ 4) (𝓝[≠] 0) (𝓝 (1 / 2 * ∑ i, ∑ j, field A x (e i) (e j) ^ 2)) := by
  rw [mul_sum]
  refine tendsto_finsetSum _ fun i _ => ?_
  rw [mul_sum]
  exact tendsto_finsetSum _ fun j _ => plaquette hA x (e i) (e j)

/-- **The cost of triangles**: half the sum of the squared angles over `a⁴` tends to `⅛ ∑ F²`, over any finite set of them. -/
theorem triangle_cost (hA : ContDiff ℝ 2 A) (x : E) (P : Finset (E × E)) :
    Tendsto (fun a : ℝ => 1 / 2 * ∑ q ∈ P, triAngle A a x q.1 q.2 ^ 2 / a ^ 4) (𝓝[≠] 0) (𝓝 (1 / 8 * ∑ q ∈ P, field A x q.1 q.2 ^ 2)) := by
  have t := (tendsto_finsetSum P fun q _ => (tri_limit hA x q.1 q.2).pow 2).const_mul (1 / 2)
  have e : 1 / 2 * ∑ q ∈ P, (1 / 2 * field A x q.1 q.2) ^ 2 = 1 / 8 * ∑ q ∈ P, field A x q.1 q.2 ^ 2 := by
    rw [mul_sum, mul_sum]; exact sum_congr rfl fun q _ => by ring
  rw [e] at t
  refine t.congr fun a => ?_
  congr 1
  refine sum_congr rfl fun q _ => ?_
  rw [div_pow, ← pow_mul]

end Limit

end RH.NightLight.LatticeLight

#print axioms RH.NightLight.LatticeLight.cube_closed
#print axioms RH.NightLight.LatticeLight.cell_closed
#print axioms RH.NightLight.LatticeLight.cell_charge
#print axioms RH.NightLight.LatticeLight.flow_out
#print axioms RH.NightLight.LatticeLight.tri_limit
#print axioms RH.NightLight.LatticeLight.sq_limit
#print axioms RH.NightLight.LatticeLight.plaquette
#print axioms RH.NightLight.LatticeLight.wilson_limit
#print axioms RH.NightLight.LatticeLight.triangle_cost
