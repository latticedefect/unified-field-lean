import Vendor.Whole.Dec30.WaysJoins.Crosses

/-!
# The 24 ways are the Frobenius maps at 2, and what is not a metric is a character of the multiplicative group of the field of four elements

Tom, 2026-12-30: "see if we can use the mechanism of number theory frobiewus and get to the physics".

The 24 steps from a site to its neighbours are Frobenius of a curve over the field of two elements, followed by each of the 24 symmetries of the curve.

**Used by name.** `RH.ThesisCh8.hurw`, `dmul`, `d4_eq` (Hurwitz's units; the long roots are the units turned by `1 + i`); `cross`, `even_curv`, `left_over_two`, `left_over_twelve`. The curve `y² + y = x³` is supersingular at 2 and its endomorphisms are Hurwitz's quaternions (Deuring; in words in `ThesisCh8/Octonion.lean`), so a map of degree `n` is a quaternion of norm `n`. It has no point of order 2, so every map of degree 2 is Frobenius and a symmetry.

* **`ways_degree_two`**, **`ways_are_frobenius`**, `frob_sq`: with `π = i + j`, `π² = −2`: the 24 ways are all the maps of degree 2, and they are `π u`, and `u π`, for the 24 units `u`.
* **`way_equation`**, **`curves_at_two`**: a way solves `v² − a v + 2 = 0`, and its trace `a` is twice its step in time: 0 for the twelve ways in space, `±2` for the twelve that go in time. Those are the traces of the three supersingular curves over the field of two elements, with 3, 1 and 5 points.
* **`cross_is_residue`**, `res_add`, `res_zero`, `omegaRes_field`, `omega_residue`: the cross of a way is its class after division by Frobenius, one of the three that are not 0 in the field of four elements. So the three ways of a triangle are in three crosses because `1 + ω + ω² = 0`.
* **`frob_residue`**: on the crosses `v ↦ π v π⁻¹` is `x ↦ x²`: it keeps one and exchanges two.
* **`heavy_omega`**, **`heavy_frobenius`**: what is left over of an even field on the ways beyond its metric is one complex number. The units turn it by cube roots of 1, and Frobenius is complex conjugation on it.

**What it teaches.** Take the mean of a length over each of the three classes at 2. For a metric the three means are equal. How they differ is the two characters of the multiplicative group of the field of four elements that are not trivial, and that is what the curvature multiplies by 12 (`left_over_twelve`).

**Triviality check.** Tables over the 24 units and the 24 ways, decided by the kernel; `ways_are_frobenius` is `d4_eq` with `i + j` in place of `1 + i`. That the degree 2 maps at 2 are Frobenius is known. The join is that these are the ways of Einstein's lattice, and that the residue at 2 is what splits a metric from the rest.
**Readings.** That `π = i + j` is the Frobenius of the curve: Deuring's theorem gives the quaternions, and the choice among the twelve of trace 0 is free, since the units carry one to another. That the real part of the quaternion is time: that is the choice of the folder `ThesisDirac`, where time is the axis 0. The class of a way `u π` is that of the unit `u`, and of `π u` its square (checked, not stated).
-/

set_option autoImplicit false

noncomputable section

namespace RH.WaysJoins

open Matrix RH.ThesisDirac RH.ThesisCh8
attribute [-instance] Classical.decEq Classical.propDecidable

/-! ## 1. The ways are the Frobenius maps at 2 -/

/-- Frobenius of the supersingular curve `y² + y = x³` over the field of two elements, as a Hurwitz quaternion in doubled coordinates: `π = i + j`. -/
def frob : Fin 4 → ℤ := ![0, 2, 2, 0]

/-- `π² = −2`: its trace is 0 and its degree 2. -/
theorem frob_sq : dmul frob frob = ![-4, 0, 0, 0] ∧ nrm frob = 8 := by decide

/-- **The ways are all the maps of degree 2**: a Hurwitz quaternion (doubled: four numbers of one parity) of norm 2 is one of the 24 ways, and every way is one. -/
theorem ways_degree_two (x : Fin 4 → ℤ) : ((∀ i j, x i % 2 = x j % 2) ∧ nrm x = 8) ↔ ∃ v ∈ ways, x = fun i => 2 * v i := by
  constructor
  · rintro ⟨hp, hn⟩
    have b : ∀ i, -2 ≤ x i ∧ x i ≤ 2 := fun i => by
      have : x i ^ 2 ≤ 8 := by rw [← hn, nrm]; exact Finset.single_le_sum (f := fun i => x i ^ 2) (fun j _ => sq_nonneg (x j)) (Finset.mem_univ i)
      constructor <;> nlinarith
    have m : x ∈ (Fintype.piFinset fun _ : Fin 4 => Finset.Icc (-2 : ℤ) 2) := by rw [Fintype.mem_piFinset]; exact fun i => Finset.mem_Icc.2 (b i)
    exact (by decide +kernel : ∀ x ∈ (Fintype.piFinset fun _ : Fin 4 => Finset.Icc (-2 : ℤ) 2), (∀ i j, x i % 2 = x j % 2) ∧ nrm x = 8 → ∃ v ∈ ways, x = fun i => 2 * v i) x m ⟨hp, hn⟩
  · rintro ⟨v, hv, rfl⟩
    exact (by decide +kernel : ∀ v ∈ ways, (∀ i j, (2 * v i) % 2 = (2 * v j) % 2) ∧ nrm (fun i => 2 * v i) = 8) v hv

/-- **Every way is Frobenius after a symmetry of the curve**, and before one: the 24 ways are `π u`, and also `u π`, for the 24 units `u`. -/
theorem ways_are_frobenius : ways.image (fun v i => 2 * v i) = hurw.image (dmul frob) ∧ ways.image (fun v i => 2 * v i) = hurw.image (fun u => dmul u frob) := by constructor <;> decide +kernel

/-- **A way solves Frobenius's equation**, `v² − a v + 2 = 0`, and its trace `a` is twice its step in time: 0 for the twelve ways in space, 2 and −2 for the six that go on in time and the six that go back. -/
theorem way_equation : (∀ v ∈ ways, dmul (fun i => 2 * v i) (fun i => 2 * v i) = fun i => 2 * v 0 * (2 * v i) - if i = 0 then 4 else 0) ∧
    (ways.filter fun v => 2 * v 0 = 0).card = 12 ∧ (ways.filter fun v => 2 * v 0 = 2).card = 6 ∧ (ways.filter fun v => 2 * v 0 = -2).card = 6 := by refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- The three traces are those of the three supersingular curves over the field of two elements: `y² + y = x³`, `x³ + x + 1`, `x³ + x` have 3, 1 and 5 points, so the traces `3 − #` are 0, 2 and −2. -/
theorem curves_at_two : 3 - ((Finset.univ.filter fun p : ZMod 2 × ZMod 2 => p.2 ^ 2 + p.2 = p.1 ^ 3).card + 1 : ℤ) = 0 ∧ 3 - ((Finset.univ.filter fun p : ZMod 2 × ZMod 2 => p.2 ^ 2 + p.2 = p.1 ^ 3 + p.1 + 1).card + 1 : ℤ) = 2 ∧
    3 - ((Finset.univ.filter fun p : ZMod 2 × ZMod 2 => p.2 ^ 2 + p.2 = p.1 ^ 3 + p.1).card + 1 : ℤ) = -2 := by decide

/-! ## 2. The crosses are the residues at 2 -/

/-- The class of a site: what is left of it after dividing by Frobenius, one of four. -/
def res (x : Fin 4 → ℤ) : ZMod 2 × ZMod 2 := (((x 0 + x 1 : ℤ) : ZMod 2), ((x 0 + x 2 : ℤ) : ZMod 2))

theorem res_add (x y : Fin 4 → ℤ) : res (x + y) = res x + res y := by
  simp only [res, Pi.add_apply, Prod.mk_add_mk, ← Int.cast_add]; congr 2 <;> ring

/-- A site has the class 0 exactly if its four numbers are of one parity, that is, if it is twice a Hurwitz quaternion: Frobenius times a site. -/
theorem res_zero {x : Fin 4 → ℤ} (hx : (∑ i, x i) % 2 = 0) : res x = 0 ↔ ∀ i j, x i % 2 = x j % 2 := by
  have e : res x = 0 ↔ (x 0 + x 1) % 2 = 0 ∧ (x 0 + x 2) % 2 = 0 := by
    rw [res, Prod.mk_eq_zero, ZMod.intCast_zmod_eq_zero_iff_dvd, ZMod.intCast_zmod_eq_zero_iff_dvd]; constructor <;> rintro ⟨a, b⟩ <;> constructor <;> omega
  rw [e, Fin.sum_univ_four] at *
  constructor
  · rintro ⟨a, b⟩ i j; fin_cases i <;> fin_cases j <;> simp <;> omega
  · intro h; have := h 0 1; have := h 0 2; constructor <;> omega

/-- **The cross of a way is its class at 2**, one of the three that are not 0. So the three ways of a triangle, of which one is the sum of the others, are in three crosses for the reason that `1 + ω + ω² = 0` in the field of four elements. -/
theorem cross_is_residue : ∀ v ∈ ways, res v = ![(0, 1), (1, 0), (1, 1)] (cross v) := by decide +kernel

/-- Multiplication by `ω` on the four classes. -/
def omegaRes (a : ZMod 2 × ZMod 2) : ZMod 2 × ZMod 2 := (a.1 + a.2, a.1)

/-- The four classes are the field of four elements: `ω² + ω + 1 = 0`. -/
theorem omegaRes_field : ∀ a, omegaRes (omegaRes a) + omegaRes a + a = 0 ∧ (a ≠ 0 → omegaRes a ≠ a) := by decide

/-- The turn of a way by Hurwitz's unit `ω = (−1 + i + j + k)/2`, from the left. -/
def omegaTurn (v : Fin 4 → ℤ) : Fin 4 → ℤ := ![(-v 0 - v 1 - v 2 - v 3) / 2, (v 0 - v 1 + v 3 - v 2) / 2, (v 0 - v 2 + v 1 - v 3) / 2, (v 0 - v 3 + v 2 - v 1) / 2]

/-- Hurwitz's `ω` acts on the classes as the `ω` of the field of four elements. -/
theorem omega_residue : ∀ v ∈ ways, dmul ![-1, 1, 1, 1] (fun i => 2 * v i) = (fun i => 2 * omegaTurn v i) ∧ omegaTurn v ∈ ways ∧ res (omegaTurn v) = omegaRes (res v) := by decide +kernel

/-- What Frobenius does to a site: `π v π⁻¹`. It keeps time and turns space half round. -/
def frobTurn (v : Fin 4 → ℤ) : Fin 4 → ℤ := ![v 0, v 2, v 1, -v 3]

theorem frobTurn_is : ∀ v ∈ ways, dmul frob (fun i => 2 * v i) = dmul (fun i => 2 * frobTurn v i) frob ∧ frobTurn v ∈ ways ∧ frobTurn (frobTurn v) = v := by decide +kernel

/-- **On the classes Frobenius is Frobenius**: it keeps one of the three crosses and exchanges the other two, as `x ↦ x²` does with `1`, `ω`, `ω²`. -/
theorem frob_residue : (∀ v, res (frobTurn v) = (res v).swap) ∧ (∀ a, (omegaRes a).swap = omegaRes (omegaRes a.swap)) ∧ ((1, 1) : ZMod 2 × ZMod 2).swap = (1, 1) := by
  refine ⟨fun v => ?_, by decide, by decide⟩
  simp [res, frobTurn]

/-! ## 3. What is not a metric is a character of that field -/

/-- What is left over of an even field, as one complex number: the curvature on the three crosses against the three cube roots of 1, with 1 at the cross that Frobenius keeps. -/
def heavy (φ : (Fin 4 → ℤ) → ℝ) : ℂ := (wayCurv (fun _ => φ) 0 ![1, 0, 0, 1] : ℂ) + Complex.exp (2 * Real.pi * Complex.I / 3) * wayCurv (fun _ => φ) 0 ![1, 1, 0, 0] + Complex.exp (2 * Real.pi * Complex.I / 3) ^ 2 * wayCurv (fun _ => φ) 0 ![1, 0, 1, 0]

theorem curv_carried {φ : (Fin 4 → ℤ) → ℝ} (hφ : ∀ w ∈ ways, φ (-w) = φ w) {f g : (Fin 4 → ℤ) → Fin 4 → ℤ} (h1 : ∀ v ∈ ways, f v ∈ ways) (h2 : ∀ v ∈ ways, g v ∈ ways) (i1 : ∀ v ∈ ways, g (f v) = v) (i2 : ∀ v ∈ ways, f (g v) = v)
    (hn : ∀ v ∈ ways, f (-v) = -f v) (hc : ∀ v ∈ ways, ∀ w ∈ ways, cross (f w) = cross (f v) ↔ cross w = cross v) {v : Fin 4 → ℤ} (hv : v ∈ ways) :
    wayCurv (fun _ => fun w => φ (f w)) 0 v = wayCurv (fun _ => φ) 0 (f v) := by
  rw [even_curv (φ := fun w => φ (f w)) (fun w hw => by simp only [hn w hw, hφ _ (h1 w hw)]) 0 hv, even_curv hφ 0 (h1 v hv)]
  refine Finset.sum_nbij' f g h1 h2 i1 i2 fun w hw => ?_
  simp only [hc v hv w hw]

/-- **Frobenius is complex conjugation on what is left over.** -/
theorem heavy_frobenius {φ : (Fin 4 → ℤ) → ℝ} (hφ : ∀ w ∈ ways, φ (-w) = φ w) : heavy (fun w => φ (frobTurn w)) = starRingEnd ℂ (heavy φ) := by
  have c : ∀ v ∈ ways, wayCurv (fun _ => fun w => φ (frobTurn w)) 0 v = wayCurv (fun _ => φ) 0 (frobTurn v) := fun v hv =>
    curv_carried hφ (f := frobTurn) (g := frobTurn) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hv
  have s := (left_over_two hφ 0).1
  have e1 : wayCurv (fun _ => fun w => φ (frobTurn w)) 0 ![1, 0, 0, 1] = wayCurv (fun _ => φ) 0 ![1, 0, 0, 1] := by rw [c _ (by decide)]; exact s _ (by decide) _ (by decide) (by decide)
  have e2 : wayCurv (fun _ => fun w => φ (frobTurn w)) 0 ![1, 1, 0, 0] = wayCurv (fun _ => φ) 0 ![1, 0, 1, 0] := by rw [c _ (by decide)]; exact s _ (by decide) _ (by decide) (by decide)
  have e3 : wayCurv (fun _ => fun w => φ (frobTurn w)) 0 ![1, 0, 1, 0] = wayCurv (fun _ => φ) 0 ![1, 1, 0, 0] := by rw [c _ (by decide)]; exact s _ (by decide) _ (by decide) (by decide)
  have z3 : Complex.exp (2 * Real.pi * Complex.I / 3) ^ 3 = 1 := by rw [← Complex.exp_nat_mul]; convert Complex.exp_two_pi_mul_I using 2; push_cast; ring
  have zc : starRingEnd ℂ (Complex.exp (2 * Real.pi * Complex.I / 3)) = Complex.exp (2 * Real.pi * Complex.I / 3) ^ 2 := by
    have n : starRingEnd ℂ (Complex.exp (2 * Real.pi * Complex.I / 3)) * Complex.exp (2 * Real.pi * Complex.I / 3) = 1 := by
      rw [← Complex.exp_conj, ← Complex.exp_add]; convert Complex.exp_zero using 2
      simp only [map_div₀, map_mul, Complex.conj_I, Complex.conj_ofReal, map_ofNat]; ring
    calc _ = starRingEnd ℂ (Complex.exp (2 * Real.pi * Complex.I / 3)) * Complex.exp (2 * Real.pi * Complex.I / 3) ^ 3 := by rw [z3, mul_one]
      _ = (starRingEnd ℂ (Complex.exp (2 * Real.pi * Complex.I / 3)) * Complex.exp (2 * Real.pi * Complex.I / 3)) * Complex.exp (2 * Real.pi * Complex.I / 3) ^ 2 := by ring
      _ = _ := by rw [n, one_mul]
  have zc2 : starRingEnd ℂ (Complex.exp (2 * Real.pi * Complex.I / 3)) ^ 2 = Complex.exp (2 * Real.pi * Complex.I / 3) := by rw [zc, ← pow_mul]; calc _ = Complex.exp (2 * Real.pi * Complex.I / 3) ^ 3 * Complex.exp (2 * Real.pi * Complex.I / 3) := by ring
                                                                                                                                                       _ = _ := by rw [z3, one_mul]
  rw [heavy, heavy, e1, e2, e3, map_add, map_add, map_mul, map_mul, map_pow, Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_ofReal, zc2, zc]; ring

/-- **The field of four elements acts on it by cube roots of 1.** -/
theorem heavy_omega {φ : (Fin 4 → ℤ) → ℝ} (hφ : ∀ w ∈ ways, φ (-w) = φ w) : heavy (fun w => φ (omegaTurn w)) = Complex.exp (2 * Real.pi * Complex.I / 3) ^ 2 * heavy φ := by
  have c : ∀ v ∈ ways, wayCurv (fun _ => fun w => φ (omegaTurn w)) 0 v = wayCurv (fun _ => φ) 0 (omegaTurn v) := fun v hv =>
    curv_carried hφ (f := omegaTurn) (g := fun w => omegaTurn (omegaTurn w)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hv
  have s := (left_over_two hφ 0).1
  have e1 : wayCurv (fun _ => fun w => φ (omegaTurn w)) 0 ![1, 0, 0, 1] = wayCurv (fun _ => φ) 0 ![1, 1, 0, 0] := by rw [c _ (by decide)]; exact s _ (by decide) _ (by decide) (by decide)
  have e2 : wayCurv (fun _ => fun w => φ (omegaTurn w)) 0 ![1, 1, 0, 0] = wayCurv (fun _ => φ) 0 ![1, 0, 1, 0] := by rw [c _ (by decide)]; exact s _ (by decide) _ (by decide) (by decide)
  have e3 : wayCurv (fun _ => fun w => φ (omegaTurn w)) 0 ![1, 0, 1, 0] = wayCurv (fun _ => φ) 0 ![1, 0, 0, 1] := by rw [c _ (by decide)]; exact s _ (by decide) _ (by decide) (by decide)
  have z3 : Complex.exp (2 * Real.pi * Complex.I / 3) ^ 3 = 1 := by rw [← Complex.exp_nat_mul]; convert Complex.exp_two_pi_mul_I using 2; push_cast; ring
  rw [heavy, heavy, e1, e2, e3]; linear_combination (-(wayCurv (fun _ => φ) 0 ![1, 1, 0, 0] : ℂ) - Complex.exp (2 * Real.pi * Complex.I / 3) * wayCurv (fun _ => φ) 0 ![1, 0, 1, 0]) * z3

end RH.WaysJoins
