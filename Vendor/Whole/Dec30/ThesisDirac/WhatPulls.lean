import Vendor.Whole.Dec30.ThesisDirac.NearSites

/-!
# Newton's potential, and which wave makes which one lighter

Twenty-second file of the folder. How a field on the roads falls off in empty space when nothing pulls it back, and what it does to a wave.

**Where it was.** Tom's chapter 11 §11.6.6 derives `1/r` from the hops of the FCC lattice in the limit, says that reading it as gravity "additionally requires a source and coupling", and calls the test on 3,589 sites (receipt 06) "suggestive but not yet clean", its coefficient a quarter of the expected one, with the volume of a cell still to be counted. In Lean the potential of a point mass is harmonic (`RH.GravityLaw.Linearised.laplacian_pointMass`). A source is `electron_and_space`.

* **`newton`**: for small cells the 24 ways see `1/r` as a field without a source, off the middle.
* **`pull_on`**: a weak field on the roads moves the energy of a wave, less its mass times its square, by minus half the sum of the field times the load of the wave. If the field is the load of another wave, the two count alike in this.
* **`own_kind_lighter`**: in the field of its own kind that number falls, for every wave that loads some road.
* **`golden_heavier`**: in the field of the other the same number grows for each of the two golden waves at 167, at first as `16t`. So each makes the other heavier.
* **`full_set`**, **`full_loop`**: the load of one wave of every kind together is only what the loops of the network have. **`full_neutral`**: without loops they do nothing together to any wave.

**What it teaches.** This is no gravity, for two reasons. The sign depends on the two kinds of wave, and gravity has one sign for all. And light, which is the same at all places of the network, neither makes the field nor feels it (`light_no_load`, `light_straight`). So the network inside a cell, coupled in this way, does not carry gravity. What every wave has, light as well, is its motion between the cells, and the 24 ways have the weight 1 here.

**Triviality check.** `pull_on` is the first order of perturbation (Hellmann and Feynman), `own_kind_lighter` a sum of squares, `golden_heavier` one sum over the roads, `−32`, worked out over whole numbers. A field of this kind without a range, with the mass of a wave as its handle, is known: Nordström's gravity of 1913 with one kind of charge, a dilaton with several.
**Put in:** that the field of a wave is its load with its mass taken off. With the mass left in the source the signs are others, and what one wave does to another is no longer what the other does to it; that some pairs make each other heavier stays. **Lighter and heavier** are said of the bare mass on one network. That a wave moves in space because of it is not shown.
**The loops.** The networks at 167 and 197 have loops, three and one, and there the full set is not neutral: computed, what it does to a wave can be as large as what the wave does to itself.
**Tested outside Lean.** The field of matter at one place that stands still, on the endless lattice with nothing pulling back: `1/(24πr)`, to one part in a hundred from two cells on and to two in a thousand from three on. Receipt 06 again, the same 3,589 sites: `−C/r` and a constant from the edge at `R = 5.55` fit it, with `C` at `0.994`, `0.997` and `0.999` of `3/(4π)` for `r` from 1 to 4, 1.5 to 4 and 2 to 4.5; that is the coefficient for `a_nn² = 1/2` and a cell of the volume `1/4`.
All pairs of different massive waves: at 197, 55 make each other lighter and 65 heavier; at 167, 53 and 38. For the electron it is 5 and 10 of the 15 others. An independent reader found the same signs in the true change of the mass for all but one of the 240 ordered pairs at 197 in a weak field.

What is not here: a field on the 24 ways; the rate `1/r` on the lattice as a theorem.
-/

set_option autoImplicit false

noncomputable section

namespace RH.ThesisDirac

open Matrix RH.FillM8 RH.ChemicalPotential RH.MeasurementFrobenius RH.Connect.BrandtGolden Filter Topology
open YangMills (Walk)
attribute [-instance] Classical.decEq Classical.propDecidable

/-! ## Newton's potential -/

section Newton

/-- The square of the distance after the way `v`, at the spacing `a`. -/
def way2 (y : Fin 3 → ℝ) (v : Fin 4 → ℤ) (a : ℝ) : ℝ := (y 0 + a * v 1) ^ 2 + (y 1 + a * v 2) ^ 2 + (y 2 + a * v 3) ^ 2

/-- **Newton's potential is the field in empty space.** For small cells the 24 ways see `1/r` as a field with no source, off the middle: what spreads is smaller than the square of the spacing. -/
theorem newton {y : Fin 3 → ℝ} (hy : 0 < y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2) :
    Tendsto (fun a : ℝ => (∑ v ∈ ways, ((Real.sqrt (way2 y v a))⁻¹ - (Real.sqrt (y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2))⁻¹)) / a ^ 2) (𝓝[≠] 0) (𝓝 0) := by
  set r2 := y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 with hr
  set β : (Fin 4 → ℤ) → ℝ := fun v => y 0 * v 1 + y 1 * v 2 + y 2 * v 3 with hβ
  set n : (Fin 4 → ℤ) → ℝ := fun v => (v 1 : ℝ) ^ 2 + (v 2 : ℝ) ^ 2 + (v 3 : ℝ) ^ 2 with hn
  have q : ∀ v a, way2 y v a = r2 + 2 * a * β v + a ^ 2 * n v := fun v a => by simp only [way2, hr, hβ, hn]; ring
  have q0 : ∀ v, way2 y v 0 = r2 := fun v => by rw [q]; ring
  have dq : ∀ v a, HasDerivAt (way2 y v) (2 * (β v + a * n v)) a := fun v a => by
    have : HasDerivAt (fun a : ℝ => r2 + 2 * a * β v + a ^ 2 * n v) (2 * 1 * β v + 2 * a * n v) a := by
      refine ((((hasDerivAt_id a).const_mul 2).mul_const (β v)).const_add r2 |>.add ((hasDerivAt_pow 2 a).mul_const (n v))).congr_deriv ?_; simp
    rw [show way2 y v = fun a => r2 + 2 * a * β v + a ^ 2 * n v from funext (q v)]
    exact this.congr_deriv (by ring)
  set φ : (Fin 4 → ℤ) → ℝ → ℝ := fun v a => (Real.sqrt (way2 y v a))⁻¹ with hφ
  have dφ : ∀ v a, 0 < way2 y v a → HasDerivAt (φ v) (-((β v + a * n v) * φ v a ^ 3)) a := fun v a h => by
    have s := Real.sqrt_pos.2 h
    refine (((dq v a).sqrt h.ne').inv s.ne').congr_deriv ?_
    simp only [hφ]; field_simp
  have near : ∀ᶠ a in 𝓝 (0 : ℝ), ∀ v ∈ ways, 0 < way2 y v a := (Finset.eventually_all ways).2 fun v _ => (dq v 0).continuousAt.eventually (lt_mem_nhds (by rw [q0]; exact hy))
  have φ0 : ∀ v, φ v 0 = (Real.sqrt r2)⁻¹ := fun v => by simp only [hφ, q0]
  set w := (Real.sqrt r2)⁻¹ with hw
  have w2 : w ^ 2 * r2 = 1 := by rw [hw, inv_pow, Real.sq_sqrt hy.le, inv_mul_cancel₀ hy.ne']
  have s1 : ∑ v ∈ ways, β v = 0 := by rw [ways_sum]; simp [hβ]; ring
  have s2 : ∑ v ∈ ways, β v ^ 2 = 12 * r2 := by rw [ways_sum]; simp [hβ, hr]; ring
  have s3 : ∑ v ∈ ways, n v = 36 := by rw [ways_sum]; simp [hn]; norm_num
  have D : ∀ᶠ a in 𝓝 (0 : ℝ), HasDerivAt (fun a => ∑ v ∈ ways, (φ v a - w)) (∑ v ∈ ways, -((β v + a * n v) * φ v a ^ 3)) a := by
    filter_upwards [near] with a ha; exact HasDerivAt.fun_sum fun v hv => (dφ v a (ha v hv)).sub_const w
  have D2 : HasDerivAt (fun a => ∑ v ∈ ways, -((β v + a * n v) * φ v a ^ 3)) 0 0 := by
    have one : ∀ v ∈ ways, HasDerivAt (fun a => -((β v + a * n v) * φ v a ^ 3)) (-(n v * w ^ 3) + 3 * w ^ 5 * β v ^ 2) 0 := fun v _ => by
      have a1 : HasDerivAt (fun a : ℝ => β v + a * n v) (n v) 0 := by simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (n v)).const_add (β v)
      have a2 := (dφ v 0 (by rw [q0]; exact hy)).pow 3
      refine (a1.mul a2).neg.congr_deriv ?_
      rw [φ0]; push_cast; simp only [Pi.pow_apply, φ0]; ring
    refine (HasDerivAt.fun_sum one).congr_deriv ?_
    rw [Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.sum_mul, ← Finset.mul_sum, s2, s3]
    linear_combination 36 * w ^ 3 * w2
  have g : ∀ t : ℝ, HasDerivAt (fun t : ℝ => t ^ 2) (2 * t) t := fun t => by simpa using hasDerivAt_pow 2 t
  refine HasDerivAt.lhopital_zero_nhdsNE (D.filter_mono nhdsWithin_le_nhds) (Eventually.of_forall g) ?_ ?_ ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with t ht; exact mul_ne_zero two_ne_zero ht
  · have := (D.self_of_nhds).continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
    simpa only [φ0, sub_self, Finset.sum_const_zero] using this
  · have := (g 0).continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ)); simpa using this
  · have s := (hasDerivAt_iff_tendsto_slope.1 D2).const_mul (1 / 2 : ℝ)
    refine (s.congr' ?_).trans (le_of_eq (by rw [mul_zero]))
    filter_upwards [self_mem_nhdsWithin] with t ht
    have t0 : t ≠ 0 := ht
    have z : ∑ v ∈ ways, -((β v + 0 * n v) * φ v 0 ^ 3) = 0 := by simp only [φ0, zero_mul, add_zero, Finset.sum_neg_distrib, ← Finset.sum_mul, s1, neg_zero]
    rw [slope_def_field, z]; field_simp; ring

end Newton

/-! ## What pulls on what -/

section Pulls

variable {ι : Type*} [Fintype ι]

/-- **What a field on the roads does to a wave**: its energy less its mass times its square, on the network with the field `tψ`, is half the sum of its load over the new roads. -/
theorem excess_in_field (w : Walk ι) (f : ι → ℝ) (μ : ℝ) (g : ι → ι → ℝ) (hg : ∀ i j, 0 < g i j) (hs : ∀ i j, g i j = g j i) :
    ∑ i, (weighed w g hg hs).π i * (f i * (3 * f i - 3 * ∑ j, (weighed w g hg hs).P i j * f j)) - μ * ∑ i, (weighed w g hg hs).π i * f i ^ 2 =
      1 / 2 * ∑ i, ∑ j, w.π i * w.P i j * g i j * (3 * (f i - f j) ^ 2 - μ * (f i ^ 2 + f j ^ 2)) := by
  set W := weighed w g hg hs with hW
  have a : ∑ i, ∑ j, W.π i * W.P i j * f i ^ 2 = ∑ i, W.π i * f i ^ 2 := Finset.sum_congr rfl fun i _ => by
    rw [← Finset.sum_mul, ← Finset.mul_sum, W.ward, mul_one]
  have b : ∑ i, ∑ j, W.π i * W.P i j * f j ^ 2 = ∑ i, W.π i * f i ^ 2 := by
    rw [Finset.sum_comm, ← a]; exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by rw [W.balance]
  have q := square_form W f (σ := 1) (by norm_num)
  simp only [one_mul] at q
  have l : ∀ i j, w.π i * w.P i j * g i j * (3 * (f i - f j) ^ 2 - μ * (f i ^ 2 + f j ^ 2)) = 3 * (W.π i * W.P i j * (f i - f j) ^ 2) - μ * (W.π i * W.P i j * f i ^ 2 + W.π i * W.P i j * f j ^ 2) := fun i j => by
    rw [← weighed_road w g hg hs]; ring
  have k : ∑ i, W.π i * (f i * (3 * f i - 3 * ∑ j, W.P i j * f j)) = 3 * ∑ i, W.π i * (f i * (f i - ∑ j, W.P i j * f j)) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
  simp only [l, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_add_distrib, a, b, ← q]
  rw [k]; ring

/-- The network with the field `tψ` on its roads. -/
def inField (w : Walk ι) (ψ : ι → ι → ℝ) (hs : ∀ i j, ψ i j = ψ j i) (t : ℝ) : Walk ι := weighed w (fun i j => Real.exp (-(t * ψ i j))) (fun _ _ => Real.exp_pos _) fun i j => by rw [hs]

/-- **How a weak field moves the energy of a wave, less its mass times its square**: by minus half the sum over the roads of the field times the load of the wave. If the field is the load of another wave, the two waves count alike in this. -/
theorem pull_on (w : Walk ι) (f : ι → ℝ) (μ : ℝ) (ψ : ι → ι → ℝ) (hs : ∀ i j, ψ i j = ψ j i) :
    HasDerivAt (fun t => ∑ i, (inField w ψ hs t).π i * (f i * (3 * f i - 3 * ∑ j, (inField w ψ hs t).P i j * f j)) - μ * ∑ i, (inField w ψ hs t).π i * f i ^ 2)
      (-(1 / 2) * ∑ i, ∑ j, w.π i * w.P i j * (ψ i j * (3 * (f i - f j) ^ 2 - μ * (f i ^ 2 + f j ^ 2)))) 0 := by
  have e : ∀ t, ∑ i, (inField w ψ hs t).π i * (f i * (3 * f i - 3 * ∑ j, (inField w ψ hs t).P i j * f j)) - μ * ∑ i, (inField w ψ hs t).π i * f i ^ 2 =
      1 / 2 * ∑ i, ∑ j, w.π i * w.P i j * Real.exp (-(t * ψ i j)) * (3 * (f i - f j) ^ 2 - μ * (f i ^ 2 + f j ^ 2)) := fun t => excess_in_field w f μ _ _ _
  simp only [e]
  have d : ∀ i j, HasDerivAt (fun t : ℝ => w.π i * w.P i j * Real.exp (-(t * ψ i j)) * (3 * (f i - f j) ^ 2 - μ * (f i ^ 2 + f j ^ 2))) (-(w.π i * w.P i j * (ψ i j * (3 * (f i - f j) ^ 2 - μ * (f i ^ 2 + f j ^ 2))))) 0 := fun i j => by
    refine (((((hasDerivAt_id (0 : ℝ)).mul_const (ψ i j)).neg.exp).const_mul (w.π i * w.P i j)).mul_const _).congr_deriv ?_
    simp; ring
  refine ((HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ => d i j).const_mul (1 / 2 : ℝ)).congr_deriv ?_
  simp only [Finset.sum_neg_distrib]; ring

/-- **In the field of its own kind a wave gets lighter**, unless it loads no road. -/
theorem own_kind_lighter (w : Walk ι) (f : ι → ℝ) (μ : ℝ) (hne : ∃ i j, 0 < w.P i j ∧ 3 * (f i - f j) ^ 2 - μ * (f i ^ 2 + f j ^ 2) ≠ 0) :
    -(1 / 2) * ∑ i, ∑ j, w.π i * w.P i j * ((3 * (f i - f j) ^ 2 - μ * (f i ^ 2 + f j ^ 2)) * (3 * (f i - f j) ^ 2 - μ * (f i ^ 2 + f j ^ 2))) < 0 := by
  obtain ⟨i₀, j₀, hP, hy⟩ := hne
  have n : ∀ i j, 0 ≤ w.π i * w.P i j * ((3 * (f i - f j) ^ 2 - μ * (f i ^ 2 + f j ^ 2)) * (3 * (f i - f j) ^ 2 - μ * (f i ^ 2 + f j ^ 2))) := fun i j => mul_nonneg (mul_nonneg (w.π_pos i).le (w.P_nonneg i j)) (mul_self_nonneg _)
  have : 0 < ∑ i, ∑ j, w.π i * w.P i j * ((3 * (f i - f j) ^ 2 - μ * (f i ^ 2 + f j ^ 2)) * (3 * (f i - f j) ^ 2 - μ * (f i ^ 2 + f j ^ 2))) :=
    Finset.sum_pos' (fun i _ => Finset.sum_nonneg fun j _ => n i j) ⟨i₀, Finset.mem_univ _, Finset.sum_pos' (fun j _ => n i₀ j) ⟨j₀, Finset.mem_univ _, mul_pos (mul_pos (w.π_pos i₀) hP) (mul_self_pos.2 hy)⟩⟩
  linarith

/-- **The load of one wave of every kind together**, on a road between two places: only what the loops at its two ends have. -/
theorem full_set {k : Type*} [Fintype k] [DecidableEq ι] (w : Walk ι) (f : k → ι → ℝ) (μ : k → ℝ) (hf : ∀ n i, 3 * ∑ j, w.P i j * f n j = (3 - μ n) * f n i) (hc : ∀ i j, ∑ n, f n i * f n j = if i = j then (w.π i)⁻¹ else 0) {i j : ι} (hij : i ≠ j) :
    ∑ n, (3 * (f n i - f n j) ^ 2 - μ n * (f n i ^ 2 + f n j ^ 2)) = 3 * (w.P i i / w.π i + w.P j j / w.π j) := by
  have sq : ∀ i, ∑ n, f n i ^ 2 = (w.π i)⁻¹ := fun i => by have := hc i i; rw [if_pos rfl] at this; rw [← this]; exact Finset.sum_congr rfl fun n _ => sq _
  have m : ∀ i, ∑ n, μ n * f n i ^ 2 = 3 * (w.π i)⁻¹ - 3 * (w.P i i / w.π i) := fun i => by
    have e : ∀ n, μ n * f n i ^ 2 = 3 * f n i ^ 2 - 3 * ∑ j, w.P i j * (f n i * f n j) := fun n => by
      have : ∑ j, w.P i j * (f n i * f n j) = f n i * ∑ j, w.P i j * f n j := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
      rw [this]; linear_combination f n i * hf n i
    rw [Finset.sum_congr rfl fun n _ => e n, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, sq, Finset.sum_comm]
    congr 2
    rw [Finset.sum_congr rfl fun j _ => (Finset.mul_sum _ _ _).symm, Finset.sum_congr rfl fun j _ => by rw [hc i j]]
    simp [div_eq_mul_inv]
  have e : ∀ n, 3 * (f n i - f n j) ^ 2 - μ n * (f n i ^ 2 + f n j ^ 2) = 3 * f n i ^ 2 + 3 * f n j ^ 2 - 6 * (f n i * f n j) - μ n * f n i ^ 2 - μ n * f n j ^ 2 := fun n => by ring
  rw [Finset.sum_congr rfl fun n _ => e n, Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, sq, sq, hc, if_neg hij, m, m]
  ring

/-- The same on a loop. -/
theorem full_loop {k : Type*} [Fintype k] [DecidableEq ι] (w : Walk ι) (f : k → ι → ℝ) (μ : k → ℝ) (hf : ∀ n i, 3 * ∑ j, w.P i j * f n j = (3 - μ n) * f n i) (hc : ∀ i j, ∑ n, f n i * f n j = if i = j then (w.π i)⁻¹ else 0) (i : ι) :
    ∑ n, (3 * (f n i - f n i) ^ 2 - μ n * (f n i ^ 2 + f n i ^ 2)) = -(6 * (1 - w.P i i) / w.π i) := by
  have e : ∀ n, 3 * (f n i - f n i) ^ 2 - μ n * (f n i ^ 2 + f n i ^ 2) = 6 * ∑ j, w.P i j * (f n i * f n j) - 6 * (f n i * f n i) := fun n => by
    have : ∑ j, w.P i j * (f n i * f n j) = f n i * ∑ j, w.P i j * f n j := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
    rw [this]; linear_combination (-(2 * f n i)) * hf n i
  rw [Finset.sum_congr rfl fun n _ => e n, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_comm, hc, if_pos rfl]
  rw [Finset.sum_congr rfl fun j _ => (Finset.mul_sum _ _ _).symm, Finset.sum_congr rfl fun j _ => by rw [hc i j]]
  simp [div_eq_mul_inv]; ring

/-- **On a network without loops one wave of every kind together does nothing to any wave**: the field that they make together is zero on every road in use. The networks at 167 and 197 have loops. -/
theorem full_neutral {k : Type*} [Fintype k] [DecidableEq ι] (w : Walk ι) (h0 : ∀ i, w.P i i = 0) (f : k → ι → ℝ) (μ : k → ℝ) (hf : ∀ n i, 3 * ∑ j, w.P i j * f n j = (3 - μ n) * f n i) (hc : ∀ i j, ∑ n, f n i * f n j = if i = j then (w.π i)⁻¹ else 0) (g : ι → ι → ℝ) :
    ∑ i, ∑ j, w.π i * w.P i j * ((∑ n, (3 * (f n i - f n j) ^ 2 - μ n * (f n i ^ 2 + f n j ^ 2))) * g i j) = 0 := by
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
  by_cases hij : i = j
  · rw [hij, h0]; ring
  · rw [full_set w f μ hf hc hij, h0, h0]; ring

/-- The golden load as two whole numbers on every road: `A + Bx`, for `x² = x + 1`. -/
def goldA (i j : Fin 15) : ℤ := 3 * ((gold1 i - gold1 j) ^ 2 + (gold2 i - gold2 j) ^ 2) - (3 * (gold1 i ^ 2 + gold1 j ^ 2 + gold2 i ^ 2 + gold2 j ^ 2) + (2 * (gold1 i * gold2 i + gold1 j * gold2 j) + (gold2 i ^ 2 + gold2 j ^ 2)))

def goldB (i j : Fin 15) : ℤ := 3 * (2 * (gold1 i - gold1 j) * (gold2 i - gold2 j) + (gold2 i - gold2 j) ^ 2) - (6 * (gold1 i * gold2 i + gold1 j * gold2 j) + 3 * (gold2 i ^ 2 + gold2 j ^ 2) + (gold1 i ^ 2 + gold1 j ^ 2) + 2 * (gold1 i * gold2 i + gold1 j * gold2 j) + 2 * (gold2 i ^ 2 + gold2 j ^ 2))

theorem goldLoad_eq {x : ℝ} (hx : x ^ 2 = x + 1) (i j : Fin 15) : goldLoad x i j = goldA i j + goldB i j * x := by
  have h3 : x ^ 3 = 2 * x + 1 := by linear_combination (x + 1) * hx
  simp only [goldLoad, goldWave, goldA, goldB]; push_cast
  linear_combination (3 * ((gold2 i : ℝ) - gold2 j) ^ 2 - 3 * ((gold2 i : ℝ) ^ 2 + (gold2 j : ℝ) ^ 2) - 2 * ((gold1 i : ℝ) * gold2 i + (gold1 j : ℝ) * gold2 j)) * hx - ((gold2 i : ℝ) ^ 2 + (gold2 j : ℝ) ^ 2) * h3

theorem goldLoad_symm (x : ℝ) (i j : Fin 15) : goldLoad x i j = goldLoad x j i := by unfold goldLoad; ring

theorem walk2_road (i j : Fin 15) : walk2.π i * walk2.P i j = ((mass167 i * brandt167 i j : ℤ) : ℝ) / 3 := by
  rw [walk2_P, ← tab_eq]; push_cast
  have m : ∀ i, ((YangMills.mass167 i : ℕ) : ℤ) = mass167 i := by decide +kernel
  have m' : walk2.π i = (mass167 i : ℝ) := by rw [← m i]; push_cast; rfl
  rw [m']; ring

/-- The load of one golden wave times the load of another, over all roads at 167. -/
theorem golden_overlap {x y : ℝ} (hx : x ^ 2 = x + 1) (hy : y ^ 2 = y + 1) :
    ∑ i, ∑ j, walk2.π i * walk2.P i j * (goldLoad y i j * goldLoad x i j) = 80 + 24 * (x + y) + 136 * (x * y) := by
  have a : ∑ i, ∑ j, mass167 i * brandt167 i j * (goldA i j * goldA i j) = 240 := by decide +kernel
  have b : ∑ i, ∑ j, mass167 i * brandt167 i j * (goldA i j * goldB i j) = 72 := by decide +kernel
  have c : ∑ i, ∑ j, mass167 i * brandt167 i j * (goldB i j * goldB i j) = 408 := by decide +kernel
  have a' : ∑ i, ∑ j, (mass167 i : ℝ) * brandt167 i j * (goldA i j * goldA i j) = 240 := by exact_mod_cast a
  have b' : ∑ i, ∑ j, (mass167 i : ℝ) * brandt167 i j * (goldA i j * goldB i j) = 72 := by exact_mod_cast b
  have c' : ∑ i, ∑ j, (mass167 i : ℝ) * brandt167 i j * (goldB i j * goldB i j) = 408 := by exact_mod_cast c
  have e : ∀ i j, walk2.π i * walk2.P i j * (goldLoad y i j * goldLoad x i j) = 1 / 3 * ((mass167 i : ℝ) * brandt167 i j * (goldA i j * goldA i j)) + (x + y) / 3 * ((mass167 i : ℝ) * brandt167 i j * (goldA i j * goldB i j))
      + x * y / 3 * ((mass167 i : ℝ) * brandt167 i j * (goldB i j * goldB i j)) := fun i j => by
    rw [walk2_road, goldLoad_eq hx, goldLoad_eq hy]; push_cast; ring
  simp only [e, Finset.sum_add_distrib, ← Finset.mul_sum, a', b', c']; ring

/-- **The two golden waves make each other heavier.** In a weak field `t` of the other the energy of either, less its mass times its square, starts to grow as `16t`; in the field of its own kind it falls. -/
theorem golden_heavier {x y : ℝ} (hx : x ^ 2 = x + 1) (hy : y ^ 2 = y + 1) (hne : x ≠ y) :
    HasDerivAt (fun t => ∑ i, (inField walk2 (goldLoad y) (goldLoad_symm y) t).π i * (goldWave x i * (3 * goldWave x i - 3 * ∑ j, (inField walk2 (goldLoad y) (goldLoad_symm y) t).P i j * goldWave x j)) - (3 + x) * ∑ i, (inField walk2 (goldLoad y) (goldLoad_symm y) t).π i * goldWave x i ^ 2) 16 0 ∧
      ∃ e < 0, HasDerivAt (fun t => ∑ i, (inField walk2 (goldLoad x) (goldLoad_symm x) t).π i * (goldWave x i * (3 * goldWave x i - 3 * ∑ j, (inField walk2 (goldLoad x) (goldLoad_symm x) t).P i j * goldWave x j)) - (3 + x) * ∑ i, (inField walk2 (goldLoad x) (goldLoad_symm x) t).π i * goldWave x i ^ 2) e 0 := by
  have sum : x + y = 1 := by
    have : (x - y) * (x + y - 1) = 0 := by linear_combination hx - hy
    linarith [(mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 hne)]
  have prod : x * y = -1 := by rw [show y = 1 - x by linarith]; linear_combination -hx
  refine ⟨(pull_on walk2 (goldWave x) (3 + x) (goldLoad y) (goldLoad_symm y)).congr_deriv ?_, _, ?_, pull_on walk2 (goldWave x) (3 + x) (goldLoad x) (goldLoad_symm x)⟩
  · have := golden_overlap hx hy
    simp only [goldLoad] at this ⊢
    rw [this, sum, prod]; norm_num
  · refine own_kind_lighter walk2 (goldWave x) (3 + x) ⟨7, 8, ?_, ?_⟩
    · rw [walk2_P, show tab 7 8 = 1 by decide +kernel]; norm_num
    · have w7 : goldWave x 7 = x := by norm_num [goldWave, show gold1 7 = 0 from rfl, show gold2 7 = 1 from rfl]
      have w8 : goldWave x 8 = -x := by norm_num [goldWave, show gold1 8 = 0 from rfl, show gold2 8 = -1 from rfl]
      rw [w7, w8]
      have : 3 * (x - -x) ^ 2 - (3 + x) * (x ^ 2 + (-x) ^ 2) = 2 * x + 4 := by linear_combination (4 - 2 * x) * hx
      rw [this]; intro h0
      have : x = -2 := by linarith
      rw [this] at hx; norm_num at hx

end Pulls

end RH.ThesisDirac
