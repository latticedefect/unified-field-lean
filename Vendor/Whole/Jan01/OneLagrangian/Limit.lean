import Vendor.Whole.Jan01.OneLagrangian.Action
import Vendor.Whole.Jan01.OneLagrangian.Taylor
import Vendor.Whole.Dec24.GravityLaw.Defs

/-!
# The spacing goes to zero: Maxwell's equation with the electron's current

`Action.lean` has the equation of the angles on the lattice. Here the lattice has the spacing `a`, and the angle of a way is the potential summed along it, `∫ A · dx`.

* **`feel_limit`**: what the triangles say to the way `v`, over `a³`, tends to `⅔ v_μ ∂_ν F_μν`. All 24 ways say the same four numbers, so no direction of the lattice is seen. In momentum this is Tom's kernel of the triangles, `4 (p² − p pᵀ)` (October's notes); here the potential is any with two continuous derivatives.
* **`flow_limit`**: what the electron sends over the way tends to `⅙ v_μ (η γ_μ χ)`: Dirac's current. Wilson's term is not in it.
* **`maxwell`**: so the equation of the action holds to the leading order on all 24 ways exactly if `4κ ∂_ν F_μν = −(i/6) η γ_μ χ` for the four `μ`. That is Maxwell's equation with the electron as its source.

**What is put in.** The field of the electron in the units of the continuum is the one on the sites over `a^{3/2}`, so its current comes with `a³`. Time is the first of four alike directions; the step to real time is a turn by `i`, which is where the `i` of the source comes from, and it is not made here.
-/

set_option autoImplicit false

noncomputable section

namespace RH.OneLagrangian

open Matrix Filter Topology RH.ThesisDirac RH.GravityLaw
open RH.QuarkPair (eg)
attribute [-instance] Classical.decEq Classical.propDecidable

/-- A way as a vector. -/
def vec (v : Way) : Coord 4 := fun i => (v i : ℝ)

/-- **The lattice with the spacing `a`** in space-time. -/
def spaced (a : ℝ) : Way →+ Coord 4 where
  toFun v := a • vec v
  map_zero' := by funext i; simp [vec]
  map_add' u v := by funext i; simp [vec]; ring

theorem spaced_apply (a : ℝ) (v : Way) : spaced a v = a • vec v := rfl

variable (A : Coord 4 → Coord 4)

/-- **The angle of a way**: the potential summed along it. -/
def phase (a : ℝ) (y : Coord 4) (v : Way) : ℝ := a * ∑ m, (v m : ℝ) * ∫ s in (0 : ℝ)..1, A (y + (s * a) • vec v) m

/-- The field of the potential. -/
def field (μ ν : Fin 4) (y : Coord 4) : ℝ := coordPartial μ (fun z => A z ν) y - coordPartial ν (fun z => A z μ) y

theorem phase_back (a : ℝ) : Back (spaced a) (phase A a) := fun x v => by
  rw [phase, phase, ← mul_neg, ← Finset.sum_neg_distrib]
  congr 1; refine Finset.sum_congr rfl fun m _ => ?_
  have h := intervalIntegral.integral_comp_sub_left (fun s : ℝ => A (x + (s * a) • vec v) m) (a := 0) (b := 1) 1
  rw [sub_self, sub_zero] at h
  rw [← h, Pi.neg_apply, Int.cast_neg, neg_mul]
  congr 2
  refine intervalIntegral.integral_congr fun s _ => ?_
  show A (x + spaced a v + (s * a) • vec (-v)) m = A (x + ((1 - s) * a) • vec v) m
  congr 1; funext i; simp [spaced_apply, vec]; ring

/-- The second derivative of the component `m` of the potential, in the directions `i` and `j`. -/
def hess (x : Coord 4) (m i j : Fin 4) : ℝ := fderiv ℝ (fderiv ℝ fun z => A z m) x (Pi.single i 1) (Pi.single j 1)

variable {A}

theorem comp_smooth (hA : ContDiff ℝ 2 A) (m : Fin 4) : ContDiff ℝ 2 fun z => A z m := contDiff_pi.1 hA m

theorem hess_symm (hA : ContDiff ℝ 2 A) (x : Coord 4) (m i j : Fin 4) : hess A x m i j = hess A x m j i :=
  (comp_smooth hA m).contDiffAt.isSymmSndFDerivAt (by simp) (Pi.single i 1) (Pi.single j 1)

theorem vec_sum (v : Coord 4) : v = ∑ i, v i • (Pi.single i 1 : Coord 4) := by
  funext k; simp [Finset.sum_apply, Pi.single_apply]

theorem hess_form (x : Coord 4) (m : Fin 4) (p q : Coord 4) : fderiv ℝ (fderiv ℝ fun z => A z m) x p q = ∑ i, ∑ j, p i * q j * hess A x m i j := by
  conv_lhs => rw [vec_sum p, vec_sum q]
  simp only [map_sum, map_smul, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply, smul_eq_mul, hess, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem grad_form (x : Coord 4) (m : Fin 4) (p : Coord 4) : fderiv ℝ (fun z => A z m) x p = ∑ i, p i * coordPartial i (fun z => A z m) x := by
  conv_lhs => rw [vec_sum p]
  simp only [map_sum, map_smul, smul_eq_mul, coordPartial]

/-- **The divergence of the field** in second derivatives of the potential. -/
theorem div_field (hA : ContDiff ℝ 2 A) (x : Coord 4) (μ : Fin 4) : ∑ ν, coordPartial ν (field A μ ν) x = ∑ ν, (hess A x ν μ ν - hess A x μ ν ν) := by
  refine Finset.sum_congr rfl fun ν _ => ?_
  have c : ∀ m, DifferentiableAt ℝ (fderiv ℝ fun z => A z m) x := fun m => ((comp_smooth hA m).fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x
  have e : ∀ (m i : Fin 4), HasFDerivAt (fun y => coordPartial i (fun z => A z m) y) ((ContinuousLinearMap.apply ℝ ℝ (Pi.single i 1 : Coord 4)).comp (fderiv ℝ (fderiv ℝ fun z => A z m) x)) x := fun m i =>
    (ContinuousLinearMap.apply ℝ ℝ (Pi.single i 1 : Coord 4)).hasFDerivAt.comp x (c m).hasFDerivAt
  have h := (e ν μ).sub (e μ ν)
  rw [coordPartial, show field A μ ν = (fun y => coordPartial μ (fun z => A z ν) y) - fun y => coordPartial ν (fun z => A z μ) y from rfl, h.fderiv]
  show hess A x ν ν μ - hess A x μ ν ν = _
  rw [hess_symm hA x ν ν μ]

/-! ## The triangles -/

/-- The eight ways that make a triangle with `v`. -/
def eightOf (v : Way) : Finset Way := ways.filter fun w => w - v ∈ ways

theorem eight_sum : ∀ v ∈ ways, ∀ i, ∑ w ∈ eightOf v, w i = 4 * v i := by decide +kernel

theorem eight_cube : ∀ v ∈ ways, ∀ m i j : Fin 4, ∑ w ∈ eightOf v, (2 * (v m * v i * v j) + (w - v) m * (6 * (v i * v j) + 3 * (v i * (w - v) j + (w - v) i * v j) + 2 * ((w - v) i * (w - v) j)) - 2 * (w m * w i * w j)) =
    4 * ((if m = i then v j else 0) + if m = j then v i else 0) - 8 * (if i = j then v m else 0) := by decide +kernel

theorem along_eq (m : Fin 4) (x : Coord 4) (a : ℝ) (u v : Way) : ∫ s in (0 : ℝ)..1, A (x + a • vec u + (s * a) • vec v) m = along (fun z => A z m) x a (vec u) (vec v) := by
  rw [along]; refine intervalIntegral.integral_congr fun s _ => ?_
  show A _ m = A _ m
  congr 1; funext i; simp; ring

/-- **What the triangles say, as the spacing goes to zero**: `⅔ v_μ ∂_ν F_μν`, on each of the 24 ways. -/
theorem feel_limit (hA : ContDiff ℝ 2 A) (x : Coord 4) {v : Way} (hv : v ∈ ways) :
    Tendsto (fun a : ℝ => feel (spaced a) (phase A a) x v / a ^ 3) (𝓝[≠] 0) (𝓝 (2 / 3 * ∑ μ, (v μ : ℝ) * ∑ ν, coordPartial ν (field A μ ν) x)) := by
  let I : ℝ → Fin 4 → Way → Way → ℝ := fun a m p q => along (fun z => A z m) x a (vec p) (vec q)
  let R : ℝ → Fin 4 → Way → Way → ℝ := fun a m p q => (I a m p q - A x m - a * fderiv ℝ (fun z => A z m) x (vec p + (1 / 2 : ℝ) • vec q)) / a ^ 2
  let M : Fin 4 → Way → Way → ℝ := fun m p q => 1 / 2 * meanForm (fderiv ℝ (fderiv ℝ fun z => A z m) x) (vec p) (vec q)
  have lim : ∀ m p q, Tendsto (fun a => R a m p q) (𝓝[≠] 0) (𝓝 (M m p q)) := fun m p q => along_limit (comp_smooth hA m) x (vec p) (vec q)
  have L : Tendsto (fun a : ℝ => ∑ w ∈ eightOf v, ∑ m, ((v m : ℝ) * R a m 0 v + ((w - v) m : ℝ) * R a m v (w - v) - (w m : ℝ) * R a m 0 w)) (𝓝[≠] 0)
      (𝓝 (∑ w ∈ eightOf v, ∑ m, ((v m : ℝ) * M m 0 v + ((w - v) m : ℝ) * M m v (w - v) - (w m : ℝ) * M m 0 w))) :=
    tendsto_finsetSum _ fun w _ => tendsto_finsetSum _ fun m _ => (((lim m 0 v).const_mul _).add ((lim m v (w - v)).const_mul _)).sub ((lim m 0 w).const_mul _)
  have z0 : ∀ y : Coord 4, y + (0 : ℝ) • vec v = y := fun y => by rw [zero_smul, add_zero]
  have V0 : vec 0 = 0 := by funext i; simp [vec]
  -- the value
  have val : ∑ w ∈ eightOf v, ∑ m, ((v m : ℝ) * M m 0 v + ((w - v) m : ℝ) * M m v (w - v) - (w m : ℝ) * M m 0 w) = 2 / 3 * ∑ μ, (v μ : ℝ) * ∑ ν, coordPartial ν (field A μ ν) x := by
    have c : ∀ m i j : Fin 4, ∑ w ∈ eightOf v, (2 * ((v m : ℝ) * v i * v j) + ((w - v) m : ℝ) * (6 * ((v i : ℝ) * v j) + 3 * ((v i : ℝ) * ((w - v) j : ℤ) + ((w - v) i : ℤ) * (v j : ℝ)) + 2 * ((((w - v) i : ℤ) : ℝ) * ((w - v) j : ℤ))) - 2 * ((w m : ℝ) * w i * w j)) =
        4 * ((if m = i then (v j : ℝ) else 0) + if m = j then (v i : ℝ) else 0) - 8 * (if i = j then (v m : ℝ) else 0) := fun m i j => by
      have := eight_cube v hv m i j
      have := congrArg (fun n : ℤ => (n : ℝ)) this
      push_cast at this ⊢
      exact this
    have lhs : ∑ w ∈ eightOf v, ∑ m, ((v m : ℝ) * M m 0 v + ((w - v) m : ℝ) * M m v (w - v) - (w m : ℝ) * M m 0 w) =
        ∑ m, ∑ i, ∑ j, (1 / 12 * (4 * ((if m = i then (v j : ℝ) else 0) + if m = j then (v i : ℝ) else 0) - 8 * (if i = j then (v m : ℝ) else 0))) * hess A x m i j := by
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun m _ => ?_
      simp only [← c, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_congr rfl fun i _ => Finset.sum_comm, Finset.sum_comm]
      refine Finset.sum_congr rfl fun w _ => ?_
      simp only [M, meanForm, V0, map_zero, ContinuousLinearMap.zero_apply, hess_form]
      simp only [vec, Pi.zero_apply, zero_mul, mul_zero, Finset.sum_const_zero, zero_add, add_zero, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [lhs]
    simp only [div_field hA]
    have sy := hess_symm hA x
    simp only [Fin.sum_univ_four, Fin.isValue]
    rw [sy 0 1 0, sy 0 2 0, sy 0 3 0, sy 0 2 1, sy 0 3 1, sy 0 3 2, sy 1 1 0, sy 1 2 0, sy 1 3 0, sy 1 2 1, sy 1 3 1, sy 1 3 2, sy 2 1 0, sy 2 2 0, sy 2 3 0, sy 2 2 1, sy 2 3 1, sy 2 3 2, sy 3 1 0, sy 3 2 0, sy 3 3 0, sy 3 2 1, sy 3 3 1, sy 3 3 2]
    simp
    ring
  rw [← val]
  refine L.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with a ha
  have a0 : a ≠ 0 := ha
  have f : ∀ w, round (spaced a) (phase A a) x v w = a * ∑ m, ((v m : ℝ) * I a m 0 v + ((w - v) m : ℝ) * I a m v (w - v) - (w m : ℝ) * I a m 0 w) := fun w => by
    have p0 : ∀ u : Way, phase A a x u = a * ∑ m, (u m : ℝ) * I a m 0 u := fun u => by
      rw [phase]; congr 1; refine Finset.sum_congr rfl fun m _ => ?_
      have h := along_eq (A := A) m x a 0 u
      rw [show x + a • vec 0 = x by rw [V0, smul_zero, add_zero]] at h
      rw [h]
    have p1 : phase A a (x + spaced a v) (w - v) = a * ∑ m, ((w - v) m : ℝ) * I a m v (w - v) := by
      rw [phase, spaced_apply]; congr 1; exact Finset.sum_congr rfl fun m _ => by rw [along_eq]
    rw [round, p0, p0, p1, ← mul_add, ← mul_sub, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  -- what is taken off adds up to nothing
  have g0 : ∑ w ∈ eightOf v, ∑ m, ((v m : ℝ) * (fderiv ℝ (fun z => A z m) x (vec 0 + (1 / 2 : ℝ) • vec v)) + ((w - v) m : ℝ) * (fderiv ℝ (fun z => A z m) x (vec v + (1 / 2 : ℝ) • vec (w - v))) - (w m : ℝ) * (fderiv ℝ (fun z => A z m) x (vec 0 + (1 / 2 : ℝ) • vec w))) = 0 := by
    have e : ∀ w : Way, ∑ m, ((v m : ℝ) * (fderiv ℝ (fun z => A z m) x (vec 0 + (1 / 2 : ℝ) • vec v)) + ((w - v) m : ℝ) * (fderiv ℝ (fun z => A z m) x (vec v + (1 / 2 : ℝ) • vec (w - v))) - (w m : ℝ) * (fderiv ℝ (fun z => A z m) x (vec 0 + (1 / 2 : ℝ) • vec w))) =
        ∑ m, ∑ i, 1 / 2 * ((w m : ℝ) * v i - v m * w i) * coordPartial i (fun z => A z m) x := fun w => by
      refine Finset.sum_congr rfl fun m _ => ?_
      simp only [grad_form, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [vec, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Pi.zero_apply, smul_eq_mul, Int.cast_sub, Int.cast_zero]; ring
    simp only [e]
    rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun m _ => ?_
    rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun i _ => ?_
    have s : ∀ k, ∑ w ∈ eightOf v, (w k : ℝ) = 4 * v k := fun k => by exact_mod_cast congrArg (fun n : ℤ => (n : ℝ)) (eight_sum v hv k)
    rw [← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum, s, s]; ring
  rw [show feel (spaced a) (phase A a) x v = ∑ w ∈ eightOf v, round (spaced a) (phase A a) x v w from rfl]
  simp only [f]
  rw [← Finset.mul_sum, show a * (∑ w ∈ eightOf v, ∑ m, ((v m : ℝ) * I a m 0 v + ((w - v) m : ℝ) * I a m v (w - v) - (w m : ℝ) * I a m 0 w)) / a ^ 3 =
    (∑ w ∈ eightOf v, ∑ m, ((v m : ℝ) * I a m 0 v + ((w - v) m : ℝ) * I a m v (w - v) - (w m : ℝ) * I a m 0 w) - a * 0) / a ^ 2 by field_simp; ring, ← g0, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp only [R, Pi.sub_apply, Int.cast_sub]
  ring

/-! ## The electron's current -/

theorem phase_zero (hA : Continuous A) (x : Coord 4) (v : Way) : Tendsto (fun a : ℝ => phase A a x v) (𝓝[≠] 0) (𝓝 0) := by
  have c : Continuous fun a : ℝ => phase A a x v := by
    unfold phase
    refine continuous_id.mul (continuous_finsetSum _ fun m _ => continuous_const.mul ?_)
    refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ 0 1
    exact (continuous_apply m).comp (hA.comp (by fun_prop))
  have h := c.tendsto 0
  rw [show phase A 0 x v = 0 by rw [phase, zero_mul]] at h
  exact h.mono_left nhdsWithin_le_nhds

/-- **Dirac's current**, at a point. -/
def current (η χ : Coord 4 → Fin 4 → ℂ) (x : Coord 4) (μ : Fin 4) : ℂ := η x ⬝ᵥ (eg μ *ᵥ χ x)

theorem slash_current (η χ : Coord 4 → Fin 4 → ℂ) (x : Coord 4) (v : Way) : η x ⬝ᵥ (slash v *ᵥ χ x) = ∑ μ, (v μ : ℂ) * current η χ x μ := by
  rw [slash, Matrix.sum_mulVec, dotProduct_sum]
  exact Finset.sum_congr rfl fun μ _ => by rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]; rfl

/-- **What the electron sends over a way, as the spacing goes to zero**: a sixth of Dirac's current along it. Wilson's term is gone. -/
theorem flow_limit (hA : Continuous A) {η χ : Coord 4 → Fin 4 → ℂ} {x : Coord 4} (hη : ContinuousAt η x) (hχ : ContinuousAt χ x) (v : Way) :
    Tendsto (fun a : ℝ => flow (spaced a) η χ (phase A a) x v) (𝓝[≠] 0) (𝓝 (1 / 6 * ∑ μ, (v μ : ℂ) * current η χ x μ)) := by
  have st : Tendsto (fun a : ℝ => x + spaced a v) (𝓝[≠] 0) (𝓝 x) := by
    have c : Continuous fun a : ℝ => x + a • vec v := by fun_prop
    have h := c.tendsto 0
    rw [zero_smul, add_zero] at h
    exact h.mono_left nhdsWithin_le_nhds
  have e1 : Tendsto (fun a : ℝ => Complex.exp (Complex.I * phase A a x v)) (𝓝[≠] 0) (𝓝 1) := by
    have c : Continuous fun t : ℝ => Complex.exp (Complex.I * t) := by fun_prop
    have h := (c.tendsto 0).comp (phase_zero hA x v)
    rwa [Complex.ofReal_zero, mul_zero, Complex.exp_zero] at h
  have e2 : Tendsto (fun a : ℝ => Complex.exp (Complex.I * ((-phase A a x v : ℝ) : ℂ))) (𝓝[≠] 0) (𝓝 1) := by
    have c : Continuous fun t : ℝ => Complex.exp (Complex.I * ((-t : ℝ) : ℂ)) := by fun_prop
    have h := (c.tendsto 0).comp (phase_zero hA x v)
    rwa [neg_zero, Complex.ofReal_zero, mul_zero, Complex.exp_zero] at h
  let M : Matrix (Fin 4) (Fin 4) ℂ := slash v - (3 : ℂ) • 1
  let N : Matrix (Fin 4) (Fin 4) ℂ := slash (-v) - (3 : ℂ) • 1
  have a1 : Tendsto (fun a : ℝ => η x ⬝ᵥ (M *ᵥ χ (x + spaced a v))) (𝓝[≠] 0) (𝓝 (η x ⬝ᵥ (M *ᵥ χ x))) := by
    have c : Continuous fun u : Fin 4 → ℂ => η x ⬝ᵥ (M *ᵥ u) := continuous_const.dotProduct (continuous_const.matrix_mulVec continuous_id)
    exact (c.tendsto _).comp (hχ.tendsto.comp st)
  have a2 : Tendsto (fun a : ℝ => η (x + spaced a v) ⬝ᵥ (N *ᵥ χ x)) (𝓝[≠] 0) (𝓝 (η x ⬝ᵥ (N *ᵥ χ x))) := by
    have c : Continuous fun u : Fin 4 → ℂ => u ⬝ᵥ (N *ᵥ χ x) := continuous_id.dotProduct continuous_const
    exact (c.tendsto _).comp (hη.tendsto.comp st)
  have L := ((e1.const_mul (1 / 12)).mul a1).sub ((e2.const_mul (1 / 12)).mul a2)
  have val : 1 / 12 * 1 * (η x ⬝ᵥ (M *ᵥ χ x)) - 1 / 12 * 1 * (η x ⬝ᵥ (N *ᵥ χ x)) = 1 / 6 * ∑ μ, (v μ : ℂ) * current η χ x μ := by
    rw [← slash_current]
    simp only [M, N, slash_neg, Matrix.sub_mulVec, Matrix.neg_mulVec, dotProduct_sub, dotProduct_neg]; ring
  rw [val] at L
  refine L.congr fun a => ?_
  rw [flow, hop, hop, phase_back A a x v, map_neg, add_neg_cancel_right]

/-! ## Maxwell's equation -/

/-- The ways see all four numbers of a vector. -/
theorem ways_see (c : Fin 4 → ℂ) : (∀ v ∈ ways, ∑ μ, (v μ : ℂ) * c μ = 0) ↔ ∀ μ, c μ = 0 := by
  constructor
  · intro h
    have a := h ![1, 1, 0, 0] (by decide); have b := h ![1, -1, 0, 0] (by decide); have e := h ![1, 0, 1, 0] (by decide); have f := h ![1, 0, 0, 1] (by decide)
    simp [Fin.sum_univ_four] at a b e f
    have c0 : c 0 = 0 := by linear_combination (a + b) / 2
    have c1 : c 1 = 0 := by linear_combination (a - b) / 2
    have c2 : c 2 = 0 := by linear_combination e - c0
    have c3 : c 3 = 0 := by linear_combination f - c0
    intro μ; fin_cases μ <;> assumption
  · intro h v _; simp [h]

/-- **Maxwell's equation, from the action.** With the spacing going to zero the equation of the angles (`maxwell_of_action`) holds to its leading order on all 24 ways exactly if `4κ ∂_ν F_μν = −(i/6) η γ_μ χ`: the field of light with the electron's current as its source. -/
theorem maxwell (κ : ℝ) (hA : ContDiff ℝ 2 A) {η χ : Coord 4 → Fin 4 → ℂ} {x : Coord 4} (hη : ContinuousAt η x) (hχ : ContinuousAt χ x) :
    (∀ v ∈ ways, Tendsto (fun a : ℝ => (((6 * κ * feel (spaced a) (phase A a) x v : ℝ) : ℂ) + Complex.I * ((a : ℂ) ^ 3 * flow (spaced a) η χ (phase A a) x v)) / (a : ℂ) ^ 3) (𝓝[≠] 0) (𝓝 0)) ↔
      ∀ μ, ((4 * κ * ∑ ν, coordPartial ν (field A μ ν) x : ℝ) : ℂ) = -(Complex.I / 6) * current η χ x μ := by
  have L : ∀ v ∈ ways, Tendsto (fun a : ℝ => (((6 * κ * feel (spaced a) (phase A a) x v : ℝ) : ℂ) + Complex.I * ((a : ℂ) ^ 3 * flow (spaced a) η χ (phase A a) x v)) / (a : ℂ) ^ 3) (𝓝[≠] 0)
      (𝓝 (∑ μ, (v μ : ℂ) * (((4 * κ * ∑ ν, coordPartial ν (field A μ ν) x : ℝ) : ℂ) + Complex.I / 6 * current η χ x μ))) := fun v hv => by
    have l1 := (Complex.continuous_ofReal.tendsto _).comp ((feel_limit hA x hv).const_mul (6 * κ))
    have l2 := (flow_limit hA.continuous hη hχ v).const_mul Complex.I
    have l := l1.add l2
    have val : ((6 * κ * (2 / 3 * ∑ μ, (v μ : ℝ) * ∑ ν, coordPartial ν (field A μ ν) x) : ℝ) : ℂ) + Complex.I * (1 / 6 * ∑ μ, (v μ : ℂ) * current η χ x μ) =
        ∑ μ, (v μ : ℂ) * (((4 * κ * ∑ ν, coordPartial ν (field A μ ν) x : ℝ) : ℂ) + Complex.I / 6 * current η χ x μ) := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Complex.ofReal_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun μ _ => ?_
      push_cast; ring
    rw [val] at l
    refine l.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with a ha
    have a0 : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ha
    simp only [Function.comp_apply]
    push_cast; field_simp
  have h := ways_see fun μ => ((4 * κ * ∑ ν, coordPartial ν (field A μ ν) x : ℝ) : ℂ) + Complex.I / 6 * current η χ x μ
  constructor
  · intro H μ
    have := h.1 (fun v hv => tendsto_nhds_unique (L v hv) (H v hv)) μ
    linear_combination this
  · intro H v hv
    have z := h.2 (fun μ => by rw [H μ]; ring) v hv
    have := L v hv
    rwa [z] at this

end RH.OneLagrangian

#print axioms RH.OneLagrangian.feel_limit
#print axioms RH.OneLagrangian.flow_limit
#print axioms RH.OneLagrangian.maxwell
