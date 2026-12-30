import Vendor.Whole.Dec30.ThesisDirac.NearSites

/-!
# The field that the electron makes in space

Twenty-first file of the folder. The equation of `NearSites.lean` with the electron of 197 as the matter.

* **`field2`**, **`potNet`**: networks at 197 with a field of two numbers, `a` for the square of the difference of the electron's wave along a road and `b` for its squares at the ends. **`pot_wave`**: on each of them the electron's wave is a wave, exactly, with the bare mass `massPot (9a − b)`, where `massPot s = 3 + 6/(2 + e^s)`.
* **`space_step`**: the least of the action of a site with its neighbours and the electron there is again such a network, and `a` and `b` make a step of the heat equation, with the density `|χ|²` and `μ|χ|²` as sources. So the whole field of the network, one number for every road, comes down to two numbers.
* **`electron_and_space`**: all networks rest and the electron obeys the one operator, exactly if `−KΔa = γ|χ|²`, `−KΔb = γ m|χ|²` and Wilson's operator with the mass `m = massPot (9a − b)` of the place gives nothing on `χ`. `Δ` is the sum of the differences over the 24 ways.
* **`field_exists`**, **`electron_field_exists`**: for every density that is bounded and stays within a ball of space there is such a field. It dies out far away, it is positive at every site that can be reached from the electron, and there the electron is lighter than alone.

**What it teaches.** The curvature that the electron makes reaches the whole of space, and still the electron keeps its line everywhere: what it meets at every site is one number, a potential, that takes from its mass. At rest this is Poisson's equation with the electron as its source, so the potential falls as `1/r` (`WhatPulls.lean`).

**Triviality check.** `space_step` is linear because the load of the electron is of the kind `field2`. That a solution exists is not free: over two dimensions of space there is none that stays bounded below. The proof puts a dome `(2000 + r²)^{−1/4}` over it, which is too strong everywhere (`dome_spread`), and takes the least solution under it.
**Put in:** what `NearSites.lean` and `SiteEquation.lean` list, among it the plus sign, the strengths `γ` and `K` and the mass taken off; no cost of the network's own curvature; links that are 1. In `electron_field_exists` the density is given, and that Wilson's operator with that mass has a solution with this density is not shown.

What is not here: the two solved together; that the solution is the only one; the rate `1/r` as a theorem on the lattice.
-/

set_option autoImplicit false

noncomputable section

namespace RH.ThesisDirac

open Matrix RH.FillM8 RH.ChemicalPotential RH.MeasurementFrobenius RH.Connect.BrandtGolden Filter Topology
open YangMills (Walk)
attribute [-instance] Classical.decEq Classical.propDecidable

/-! ## Two numbers at a site -/

section Electron

/-- The field on the roads of the network at 197 that two numbers make: `a` times three times the square of the difference of the electron's wave, less `b` times its squares at the two ends. -/
def field2 (a b : ℝ) (i j : Fin 17) : ℝ := 3 * a * ((eWave i : ℝ) - eWave j) ^ 2 - b * ((eWave i : ℝ) ^ 2 + (eWave j : ℝ) ^ 2)

theorem field2_symm (a b : ℝ) (i j : Fin 17) : field2 a b i j = field2 a b j i := by unfold field2; ring

/-- The network at 197 with that field on its roads. -/
def potNet (a b : ℝ) : Walk (Fin 17) := weighed net197 (fun i j => Real.exp (-(field2 a b i j))) (fun _ _ => Real.exp_pos _) fun i j => by rw [field2_symm]

/-- The bare mass of the electron at a site with the potential `s`. -/
def massPot (s : ℝ) : ℝ := 3 + 6 / (2 + Real.exp s)

theorem massPot_at (μ t : ℝ) : massAt μ t = massPot ((9 - μ) * t) := rfl

theorem massPot_zero : massPot 0 = 5 := by norm_num [massPot]

theorem massPot_floor (s : ℝ) : 3 < massPot s := by have := Real.exp_pos s; unfold massPot; have : 0 < 6 / (2 + Real.exp s) := by positivity
                                                    linarith

theorem massPot_falls : StrictAnti massPot := fun s t h => by
  have a := Real.exp_lt_exp.2 h; have p := Real.exp_pos s
  unfold massPot
  have := div_lt_div_of_pos_left (show (0 : ℝ) < 6 by norm_num) (show 0 < 2 + Real.exp s by positivity) (show 2 + Real.exp s < 2 + Real.exp t by linarith)
  linarith

/-- **On every such network the electron's wave is a wave**, and its mass depends on the one number `9a − b`. -/
theorem pot_wave (a b : ℝ) (i : Fin 17) : 3 * ∑ j, (potNet a b).P i j * (eWave j : ℝ) = (3 - massPot (9 * a - b)) * eWave i := by
  have sq : ∀ i, eWave i ≠ 0 → (eWave i : ℝ) ^ 2 = 1 := fun i hi => by
    have : ∀ i, eWave i ≠ 0 → eWave i ^ 2 = 1 := by decide +kernel
    exact_mod_cast this i hi
  have r := ring_wave (a := Real.exp (-(12 * a - 2 * b))) (b := Real.exp (-(3 * a - b))) (Real.exp_pos _) (Real.exp_pos _) (fun i j => Real.exp (-(field2 a b i j))) (fun _ _ => Real.exp_pos _) (fun i j => by rw [field2_symm])
    (fun i j h => by
      have hi : eWave i ≠ 0 := fun hz => by rw [hz, zero_mul] at h; exact absurd h (by norm_num)
      have hj : eWave j ≠ 0 := fun hz => by rw [hz, mul_zero] at h; exact absurd h (by norm_num)
      have h' : (eWave i : ℝ) * eWave j = -1 := by exact_mod_cast h
      congr 1; rw [field2]; linear_combination (-(3 * a - b)) * sq i hi + (-(3 * a - b)) * sq j hj + 6 * a * h')
    (fun i j hi hj => by congr 1; rw [field2, hj]; push_cast; linear_combination (-(3 * a - b)) * sq i hi) i
  refine r.trans ?_
  congr 1
  rw [massPot]
  have e : Real.exp (-(3 * a - b)) = Real.exp (-(12 * a - 2 * b)) * Real.exp (9 * a - b) := by rw [← Real.exp_add]; congr 1; ring
  have p := Real.exp_pos (-(12 * a - 2 * b)); have q := Real.exp_pos (9 * a - b)
  rw [e, show 2 * Real.exp (-(12 * a - 2 * b)) + Real.exp (-(12 * a - 2 * b)) * Real.exp (9 * a - b) = Real.exp (-(12 * a - 2 * b)) * (2 + Real.exp (9 * a - b)) by ring]
  field_simp; ring

theorem base197 : (∀ e, 0 ≤ edgeLaw net197 e) ∧ ∑ e, edgeLaw net197 e = 1 := by
  have S : 0 < ∑ f : Fin 17 × Fin 17, net197.c f.1 f.2 := by rw [sum_c]; exact Finset.sum_pos (fun i _ => net197.π_pos i) Finset.univ_nonempty
  exact ⟨fun e => div_nonneg (mul_nonneg (net197.π_pos _).le (net197.P_nonneg _ _)) S.le, by unfold edgeLaw; rw [← Finset.sum_div, div_self S.ne']⟩

theorem pot_law (a b : ℝ) : edgeLaw (potNet a b) = bentLaw (edgeLaw net197) fun e => field2 a b e.1 e.2 := by
  have := weighed_is_step (h := 1) net197 (fun _ => 0) (fun e => field2 a b e.1 e.2) (fun i j => Real.exp (-(field2 a b i j))) (fun _ _ => Real.exp_pos _) (fun i j => by rw [field2_symm]) (fun i j => by simp)
  rw [show potNet a b = weighed net197 (fun i j => Real.exp (-(field2 a b i j))) (fun _ _ => Real.exp_pos _) (fun i j => by rw [field2_symm]) from rfl, this, siteLaw_bent (fun _ => by norm_num)]
  simp

/-- The lattice itself as the sites. -/
def here (v : Fin 4 → ℤ) : Fin 4 → ℤ := v

theorem here_neg (v : Fin 4 → ℤ) : here (-v) = -here v := rfl

theorem field2_sum (a b : (Fin 4 → ℤ) → ℝ) (x : Fin 4 → ℤ) (i j : Fin 17) : ∑ v ∈ ways, (field2 (a (x + v)) (b (x + v)) i j - field2 (a x) (b x) i j) = field2 (spread here a x) (spread here b x) i j := by
  simp only [field2, spread, here, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun v _ => by ring

/-- **The electron and the networks of all sites, one step.** Let the network of every site have a field of two numbers `a`, `b`. The least of the site's action, with its neighbours and with the electron there, is again of that kind, and both numbers make a step of the heat equation: `a` with the electron's density as its source, `b` with the density times what is taken off. -/
theorem space_step {h : ℝ} (hh : 0 < h) (K γ μ : ℝ) (χ : Fin 4 → ℂ) (a b : (Fin 4 → ℤ) → ℝ) (x : Fin 4 → ℤ) :
    let A := nearAction h K (fun _ => 0) (fun e : Fin 17 × Fin 17 => γ * load μ (Matrix.vecMulVec χ fun i => (eWave i : ℂ)) e.1 e.2) (edgeLaw (potNet (a x) (b x))) ways fun v => edgeLaw (potNet (a (x + v)) (b (x + v)))
    let new := edgeLaw (potNet (a x + h * (K * spread here a x + γ * much χ)) (b x + h * (K * spread here b x + γ * (μ * much χ))))
    IsLaw (edgeLaw net197) new ∧ ∀ y, IsLaw (edgeLaw net197) y → A new ≤ A y ∧ (A y = A new ↔ y = new) := by
  have g := near_equation (K := K) (κ := fun _ : Fin 17 × Fin 17 => (0 : ℝ)) (m := fun e => γ * load μ (Matrix.vecMulVec χ fun i => (eWave i : ℂ)) e.1 e.2) hh (fun _ => by norm_num) base197.1 base197.2 ways
    (fun e => field2 (a x) (b x) e.1 e.2) fun v e => field2 (a (x + v)) (b (x + v)) e.1 e.2
  have n : (fun e : Fin 17 × Fin 17 => field2 (a x) (b x) e.1 e.2 + h * (K * ∑ v ∈ ways, (field2 (a (x + v)) (b (x + v)) e.1 e.2 - field2 (a x) (b x) e.1 e.2) + γ * load μ (Matrix.vecMulVec χ fun i => (eWave i : ℂ)) e.1 e.2) - Real.log (1 - h * 0)) =
      fun e => field2 (a x + h * (K * spread here a x + γ * much χ)) (b x + h * (K * spread here b x + γ * (μ * much χ))) e.1 e.2 := funext fun e => by
    rw [field2_sum, load_electron]; simp only [mul_zero, sub_zero, Real.log_one, field2, eLoad]; ring
  simp only [pot_law]
  rw [n] at g
  exact g

/-- **When the networks rest.** The step changes nothing at a site exactly if both numbers solve Poisson's equation there. -/
theorem space_rest {h : ℝ} (hh : 0 < h) (a b s t : ℝ) : edgeLaw (potNet (a + h * s) (b + h * t)) = edgeLaw (potNet a b) ↔ s = 0 ∧ t = 0 := by
  rw [pot_law, pot_law, bent_eq_iff base197.1 base197.2]
  constructor
  · rintro ⟨Λ, H⟩
    have S : ∑ f : Fin 17 × Fin 17, net197.c f.1 f.2 ≠ 0 := by rw [sum_c]; exact (Finset.sum_pos (fun i _ => net197.π_pos i) Finset.univ_nonempty).ne'
    have on : ∀ i j, 0 < c197.B i j → edgeLaw net197 (i, j) ≠ 0 := fun i j hb => by
      have b0 : (0 : ℝ) < c197.B i j := by exact_mod_cast hb
      refine div_ne_zero (mul_ne_zero (net197.π_pos i).ne' ?_) S
      rw [net_P]; positivity
    have r1 := H (5, 8) (on 5 8 (by decide +kernel)); have r2 := H (5, 10) (on 5 10 (by decide +kernel)); have r3 := H (3, 10) (on 3 10 (by decide +kernel))
    have e5 : eWave 5 = -1 := by decide +kernel
    have e8 : eWave 8 = 1 := by decide +kernel
    have e10 : eWave 10 = 0 := by decide +kernel
    have e3 : eWave 3 = 0 := by decide +kernel
    simp only [field2, e5, e8, e10, e3] at r1 r2 r3
    push_cast at r1 r2 r3
    have z1 : h * s = 0 := by linarith
    have z2 : h * t = 0 := by linarith
    exact ⟨(mul_eq_zero.1 z1).resolve_left hh.ne', (mul_eq_zero.1 z2).resolve_left hh.ne'⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨0, fun e _ => by rw [mul_zero, add_zero, add_zero, sub_self]⟩

/-- **The electron and the space that it curves, in one system.** With the mass of the place taken off in the load: the networks of all sites rest under the action and the electron obeys the one operator, exactly if two numbers `a`, `b` at every site solve Poisson's equation with the electron's density as the source, and the electron obeys Wilson's operator with the mass `massPot (9a − b)` of the place. -/
theorem electron_and_space {h : ℝ} (hh : 0 < h) (K γ : ℝ) (χ : (Fin 4 → ℤ) → Fin 4 → ℂ) (a b : (Fin 4 → ℤ) → ℝ) :
    ((∀ x, edgeLaw (potNet (a x + h * (K * spread here a x + γ * much (χ x))) (b x + h * (K * spread here b x + γ * (massPot (9 * a x - b x) * much (χ x))))) = edgeLaw (potNet (a x) (b x))) ∧
        ∀ x, curvedWilson (fun y => potNet (a y) (b y)) (fun _ _ => 1) (fun y => Matrix.vecMulVec (χ y) fun i => (eWave i : ℂ)) x = 0) ↔
      (∀ x, K * spread here a x = -(γ * much (χ x))) ∧ (∀ x, K * spread here b x = -(γ * (massPot (9 * a x - b x) * much (χ x)))) ∧ ∀ x, lineWilson (fun y => (massPot (9 * a y - b y) : ℂ)) (fun _ _ => 1) χ x = 0 := by
  have c := fun x => carried (w := fun y => potNet (a y) (b y)) (L := fun _ _ => 1) (a := fun _ i => (eWave i : ℂ)) (l := fun y => 3 - (massPot (9 * a y - b y) : ℂ)) (z := fun _ _ => 1)
    (fun x i => by have := pot_wave (a x) (b x) i; exact_mod_cast this) (fun x v _ => by rw [Matrix.one_mulVec, one_smul]) χ x
  rw [show (fun y => 3 - (3 - (massPot (9 * a y - b y) : ℂ))) = fun y => (massPot (9 * a y - b y) : ℂ) from funext fun y => by ring] at c
  have z : ∀ s : Fin 4 → ℂ, (Matrix.vecMulVec s fun i => (eWave i : ℂ)) = 0 ↔ s = 0 := fun s => by
    refine ⟨fun h => funext fun i => ?_, fun h => by rw [h, Matrix.zero_vecMulVec]⟩
    have := congrFun (congrFun h i) 7
    rwa [Matrix.vecMulVec_apply, show eWave 7 = 1 from rfl, Int.cast_one, mul_one] at this
  simp only [space_rest hh, c, z]
  constructor
  · rintro ⟨H, D⟩; exact ⟨fun x => by linarith [(H x).1], fun x => by linarith [(H x).2], D⟩
  · rintro ⟨A, B, D⟩; exact ⟨fun x => ⟨by linarith [A x], by linarith [B x]⟩, D⟩

end Electron

/-! ## A field around every matter -/

section Exists

/-- The square of the distance from the middle, in space. -/
def far2 (x : Fin 4 → ℤ) : ℝ := (x 1 : ℝ) ^ 2 + (x 2 : ℝ) ^ 2 + (x 3 : ℝ) ^ 2

/-- One over the fourth root. -/
def root4 (s : ℝ) : ℝ := (Real.sqrt (Real.sqrt s))⁻¹

theorem root4_pos {s : ℝ} (hs : 0 < s) : 0 < root4 s := inv_pos.2 (Real.sqrt_pos.2 (Real.sqrt_pos.2 hs))

theorem root4_pow {s : ℝ} (hs : 0 < s) : root4 s ^ 4 = s⁻¹ := by
  rw [root4, inv_pow, show 4 = 2 * 2 from rfl, pow_mul, Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt hs.le]

theorem root4_anti {s t : ℝ} (hs : 0 < s) (h : s ≤ t) : root4 t ≤ root4 s := inv_anti₀ (Real.sqrt_pos.2 (Real.sqrt_pos.2 hs)) (Real.sqrt_le_sqrt (Real.sqrt_le_sqrt h))

theorem root4_step {s τ : ℝ} (hs : 0 < s) (h : |τ| ≤ s / 20) : root4 (s + τ) ≤ root4 s * (1 - τ / s / 4 + 11 / 64 * (τ / s) ^ 2) := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  set t := τ / s with ht
  have e : τ = s * t := by rw [ht]; field_simp
  have t1 : -(1 / 20) ≤ t := by rw [ht, le_div_iff₀ hs]; linarith
  have t2 : t ≤ 1 / 20 := by rw [ht, div_le_iff₀ hs]; linarith
  have pos : 0 < s + τ := by linarith
  have q0 : 0 ≤ 1 - t / 4 + 11 / 64 * t ^ 2 := by nlinarith [sq_nonneg t]
  refine le_of_pow_le_pow_left₀ (n := 4) (by norm_num) (mul_nonneg (root4_pos hs).le q0) ?_
  rw [root4_pow pos, mul_pow, root4_pow hs, e, show s + s * t = s * (1 + t) by ring, mul_inv]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hs.le)
  have p : 0 < 1 + t := by linarith
  rw [inv_le_iff_one_le_mul₀ p]
  have key : (1 - t / 4 + 11 / 64 * t ^ 2) ^ 4 * (1 + t) = 1 + t ^ 2 * (1 / 16 + t * (31 / 64 + t * (-549 / 2048 + t * (863 / 4096 + t * (-4455 / 65536 + t * (6897 / 262144 + t * (-70543 / 16777216 + t * (14641 / 16777216)))))))) := by ring
  have b : ∀ {c y : ℝ}, |y| ≤ c → |t * y| ≤ c / 20 := fun {c y} hy => by
    rw [abs_mul]; have : |t| ≤ 1 / 20 := abs_le.2 ⟨t1, t2⟩
    calc |t| * |y| ≤ 1 / 20 * c := mul_le_mul this hy (abs_nonneg _) (by norm_num)
      _ = c / 20 := by ring
  have s1 : |-70543 / 16777216 + t * (14641 / 16777216)| ≤ 1 := by
    have := b (y := 14641 / 16777216) (c := 1) (by norm_num); obtain ⟨x, y⟩ := abs_le.1 this; exact abs_le.2 ⟨by linarith, by linarith⟩
  have s2 : |6897 / 262144 + t * (-70543 / 16777216 + t * (14641 / 16777216))| ≤ 1 := by obtain ⟨x, y⟩ := abs_le.1 (b s1); exact abs_le.2 ⟨by linarith, by linarith⟩
  have s3 : |-4455 / 65536 + t * (6897 / 262144 + t * (-70543 / 16777216 + t * (14641 / 16777216)))| ≤ 1 := by obtain ⟨x, y⟩ := abs_le.1 (b s2); exact abs_le.2 ⟨by linarith, by linarith⟩
  have s4 : |863 / 4096 + t * (-4455 / 65536 + t * (6897 / 262144 + t * (-70543 / 16777216 + t * (14641 / 16777216))))| ≤ 1 := by obtain ⟨x, y⟩ := abs_le.1 (b s3); exact abs_le.2 ⟨by linarith, by linarith⟩
  have s5 : |-549 / 2048 + t * (863 / 4096 + t * (-4455 / 65536 + t * (6897 / 262144 + t * (-70543 / 16777216 + t * (14641 / 16777216)))))| ≤ 1 := by obtain ⟨x, y⟩ := abs_le.1 (b s4); exact abs_le.2 ⟨by linarith, by linarith⟩
  have s6 : |31 / 64 + t * (-549 / 2048 + t * (863 / 4096 + t * (-4455 / 65536 + t * (6897 / 262144 + t * (-70543 / 16777216 + t * (14641 / 16777216))))))| ≤ 1 := by obtain ⟨x, y⟩ := abs_le.1 (b s5); exact abs_le.2 ⟨by linarith, by linarith⟩
  have s7 := (abs_le.1 (b s6)).1
  first | rw [key] | rw [mul_comm, key]
  have : 0 ≤ t ^ 2 * (1 / 16 + t * (31 / 64 + t * (-549 / 2048 + t * (863 / 4096 + t * (-4455 / 65536 + t * (6897 / 262144 + t * (-70543 / 16777216 + t * (14641 / 16777216)))))))) := mul_nonneg (sq_nonneg _) (by linarith)
  linarith

/-- What the square of the distance gains on the way `v`. -/
def gain (x v : Fin 4 → ℤ) : ℝ := 2 * ((x 1 : ℝ) * v 1 + x 2 * v 2 + x 3 * v 3) + ((v 1 : ℝ) ^ 2 + (v 2 : ℝ) ^ 2 + (v 3 : ℝ) ^ 2)

theorem far2_gain (x v : Fin 4 → ℤ) : far2 (x + v) = far2 x + gain x v := by simp only [far2, gain, Pi.add_apply]; push_cast; ring

theorem gain_sum (x : Fin 4 → ℤ) : ∑ v ∈ ways, gain x v = 36 := by rw [ways_sum]; simp [gain]; ring

theorem gain_sq (x : Fin 4 → ℤ) : ∑ v ∈ ways, gain x v ^ 2 = 48 * far2 x + 60 := by rw [ways_sum]; simp [gain, far2]; ring

theorem gain_small (x : Fin 4 → ℤ) {v : Fin 4 → ℤ} (hv : v ∈ ways) : |gain x v| ≤ (2000 + far2 x) / 20 := by
  have b : ∀ v ∈ ways, ∀ i, v i ^ 2 ≤ 1 := by decide +kernel
  have b1 : (v 1 : ℝ) ^ 2 ≤ 1 := by exact_mod_cast b v hv 1
  have b2 : (v 2 : ℝ) ^ 2 ≤ 1 := by exact_mod_cast b v hv 2
  have b3 : (v 3 : ℝ) ^ 2 ≤ 1 := by exact_mod_cast b v hv 3
  unfold gain far2
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg ((x 1 : ℝ) + 20 * v 1), sq_nonneg ((x 2 : ℝ) + 20 * v 2), sq_nonneg ((x 3 : ℝ) + 20 * v 3), sq_nonneg ((x 1 : ℝ) - 20 * v 1), sq_nonneg ((x 2 : ℝ) - 20 * v 2), sq_nonneg ((x 3 : ℝ) - 20 * v 3), sq_nonneg (v 1 : ℝ), sq_nonneg (v 2 : ℝ), sq_nonneg (v 3 : ℝ)]

/-- A field that is too strong everywhere: one over the fourth root of `2000 + r²`. -/
def dome (x : Fin 4 → ℤ) : ℝ := root4 (2000 + far2 x)

theorem far2_nonneg (x : Fin 4 → ℤ) : 0 ≤ far2 x := by unfold far2; positivity

theorem dome_spread (x : Fin 4 → ℤ) : spread here dome x ≤ -(root4 (2000 + far2 x) / (2 * (2000 + far2 x))) := by
  set s := 2000 + far2 x with hs
  have f0 := far2_nonneg x
  have s0 : 0 < s := by linarith
  have R := root4_pos s0
  have st : ∀ v ∈ ways, dome (x + here v) - dome x ≤ root4 s * (-(1 / (4 * s)) * gain x v + 11 / (64 * s ^ 2) * gain x v ^ 2) := fun v hv => by
    have := root4_step s0 (gain_small x hv)
    have e : dome (x + here v) = root4 (s + gain x v) := by show root4 (2000 + far2 (x + v)) = _; rw [far2_gain, hs]; congr 1; ring
    have d : dome x = root4 s := rfl
    rw [e, d]
    have r : root4 s * (1 - gain x v / s / 4 + 11 / 64 * (gain x v / s) ^ 2) - root4 s = root4 s * (-(1 / (4 * s)) * gain x v + 11 / (64 * s ^ 2) * gain x v ^ 2) := by field_simp; ring
    linarith
  have T := Finset.sum_le_sum st
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, gain_sum, gain_sq] at T
  refine (show spread here dome x ≤ _ from T).trans ?_
  have e : root4 s * (-(1 / (4 * s)) * 36 + 11 / (64 * s ^ 2) * (48 * far2 x + 60)) = root4 s * ((-(9 * s) + 11 / 64 * (48 * far2 x + 60)) / s ^ 2) := by field_simp; ring
  have e2 : -(root4 s / (2 * s)) = root4 s * (-(s / 2) / s ^ 2) := by field_simp
  rw [e, e2]
  refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ?_ (by positivity)) R.le
  nlinarith

/-- **Around every matter there is a field at rest.** Let the source be of the order of a density `D` that is bounded and lies within a ball of space at all times, and let it not fall when the field grows. Then Poisson's equation has a solution that is not negative and dies out far away. -/
theorem field_exists {K C R : ℝ} (hK : 0 < K) {F : (Fin 4 → ℤ) → ℝ → ℝ} (mono : ∀ x, Monotone (F x)) (F0 : ∀ x s, 0 ≤ F x s) (FC : ∀ x s, F x s ≤ C) (FR : ∀ x s, R < far2 x → F x s = 0) :
    ∃ u : (Fin 4 → ℤ) → ℝ, (∃ c, ∀ x, 0 ≤ u x ∧ u x ≤ c * dome x) ∧ ∀ x, K * spread here u x = -F x (u x) := by
  set R' := max R 0
  have R0 : 0 ≤ R' := le_max_right _ _
  have s0 : 0 < 2000 + R' := by linarith
  set δ := root4 (2000 + R') / (2 * (2000 + R')) with hδ
  have d0 : 0 < δ := div_pos (root4_pos s0) (by linarith)
  have C0 : 0 ≤ C := (F0 0 0).trans (FC 0 0)
  set c := C / (K * δ) with hc
  have c0 : 0 ≤ c := div_nonneg C0 (mul_pos hK d0).le
  have G0 : ∀ x, 0 ≤ c * dome x := fun x => mul_nonneg c0 (root4_pos (by linarith [far2_nonneg x])).le
  have lin : ∀ x, spread here (fun y => c * dome y) x = c * spread here dome x := fun x => by
    simp only [spread, Finset.mul_sum]; exact Finset.sum_congr rfl fun v _ => by ring
  obtain ⟨u, h1, h2⟩ := rest_below (d := here) hK (F := F) (fun x => F0 x 0) mono (G := fun x => c * dome x) G0 fun x => by
    have f0 := far2_nonneg x
    have ds := dome_spread x
    rw [lin]
    have n : 0 ≤ root4 (2000 + far2 x) / (2 * (2000 + far2 x)) := div_nonneg (root4_pos (by linarith)).le (by linarith)
    by_cases hx : R < far2 x
    · rw [FR x _ hx, neg_zero]
      have : spread here dome x ≤ 0 := by linarith
      exact mul_nonpos_of_nonneg_of_nonpos hK.le (mul_nonpos_of_nonneg_of_nonpos c0 this)
    · have le : 2000 + far2 x ≤ 2000 + R' := by linarith [le_max_left R 0, not_lt.1 hx]
      have m : δ ≤ root4 (2000 + far2 x) / (2 * (2000 + far2 x)) := div_le_div₀ (root4_pos (by linarith)).le (root4_anti (by linarith) le) (by linarith) (by linarith)
      have a : K * (c * spread here dome x) ≤ K * (c * -δ) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) c0) hK.le
      have b : K * (c * -δ) = -C := by rw [hc]; field_simp
      linarith [FC x (c * dome x)]
  exact ⟨u, ⟨c, h1⟩, h2⟩

/-- **Every electron has its field.** For every density `D` that is bounded and lies within a ball at all times there are the two numbers of `electron_and_space`, with the mass that they make taken off. The potential `9a − b` is not negative, dies out far away, and is positive at every site that can be reached from the electron. So the electron is lighter there than it would be alone. -/
theorem electron_field_exists {K γ C R : ℝ} (hK : 0 < K) (hγ : 0 < γ) {D : (Fin 4 → ℤ) → ℝ} (D0 : ∀ x, 0 ≤ D x) (DC : ∀ x, D x ≤ C) (DR : ∀ x, R < far2 x → D x = 0) :
    ∃ a b : (Fin 4 → ℤ) → ℝ, (∀ x, K * spread here a x = -(γ * D x)) ∧ (∀ x, K * spread here b x = -(γ * (massPot (9 * a x - b x) * D x))) ∧ (∃ c, ∀ x, 0 ≤ 9 * a x - b x ∧ 9 * a x - b x ≤ c * dome x) ∧
      ∀ x₀ x, 0 < D x₀ → Relation.ReflTransGen (fun y z => ∃ v ∈ ways, z = y + here v) x₀ x → 0 < 9 * a x - b x ∧ massPot (9 * a x - b x) < 5 := by
  have C0 : 0 ≤ C := (D0 0).trans (DC 0)
  have up : ∀ s, massPot s < 6 := fun s => by
    have := Real.exp_pos s; unfold massPot
    have : 6 / (2 + Real.exp s) < 3 := by rw [div_lt_iff₀ (by positivity)]; linarith
    linarith
  obtain ⟨a, -, ha⟩ := field_exists (C := γ * C) (R := R) hK (F := fun x _ => γ * D x) (fun x => monotone_const) (fun x _ => mul_nonneg hγ.le (D0 x)) (fun x _ => mul_le_mul_of_nonneg_left (DC x) hγ.le) (fun x _ hx => by rw [DR x hx, mul_zero])
  obtain ⟨s, sb, hs⟩ := field_exists (C := γ * (6 * C)) (R := R) hK (F := fun x s => γ * ((9 - massPot s) * D x))
    (fun x s t h => mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith [massPot_falls.antitone h]) (D0 x)) hγ.le)
    (fun x s => mul_nonneg hγ.le (mul_nonneg (by linarith [up s]) (D0 x)))
    (fun x s => mul_le_mul_of_nonneg_left (mul_le_mul (by linarith [massPot_floor s]) (DC x) (D0 x) (by norm_num)) hγ.le) (fun x s hx => by rw [DR x hx, mul_zero, mul_zero])
  have e : ∀ x, 9 * a x - (9 * a x + -1 * s x) = s x := fun x => by ring
  refine ⟨a, fun x => 9 * a x + -1 * s x, ha, fun x => ?_, ?_, fun x₀ x h0 path => ?_⟩
  · rw [spread_lin here 9 (-1) a s x, e, mul_add, show K * (9 * spread here a x) = 9 * (K * spread here a x) by ring, show K * (-1 * spread here s x) = -(K * spread here s x) by ring, ha, hs]; ring
  · obtain ⟨c, hc⟩ := sb; exact ⟨c, fun x => by rw [e]; exact hc x⟩
  · obtain ⟨c, hc⟩ := sb
    have p : 0 < s x := reaches (d := here) here_neg hK (ρ := fun y => γ * ((9 - massPot (s y)) * D y)) hs (fun y => mul_nonneg hγ.le (mul_nonneg (by linarith [up (s y)]) (D0 y))) (fun y => (hc y).1) (mul_pos hγ (mul_pos (by linarith [up (s x₀)]) h0)) path
    simp only [e]
    exact ⟨p, by have := massPot_falls p; rwa [massPot_zero] at this⟩

end Exists

end RH.ThesisDirac
