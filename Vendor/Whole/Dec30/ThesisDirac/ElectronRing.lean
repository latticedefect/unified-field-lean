import Vendor.Whole.Dec30.ThesisDirac.SiteEquation

/-!
# The electron is a ring of ten places, and in the field that it makes it stays on its line

Tom, 2026-12-30: "What curves a site". Nineteenth file of the folder. The site equation of `SiteEquation.lean` with the electron of 197 as the matter.

* **`electron_ring`**: the electron's wave goes round one closed ring of ten places of the network at 197, `−1, +1, −1, …`, from neighbour to neighbour, and is zero on the other seven. `ring_place`: each place of the ring has two neighbours on it and one off it.
* **`ring_wave`**: whatever the weights, if the roads of the ring have one weight `a` and the roads from the ring outwards one weight `b`, the wave is still a wave, exactly, with the value `−6a/(2a + b)`.
* **`own_field`**: the electron's own load is `2` on the ring, `−2` on the roads outwards and `0` elsewhere (`eLoad`, with the mass taken off). So in the field that it makes itself it stays exactly on its line, for every strength `t`, and its bare mass is `massIn t = 3 + 6/(2 + e^{4t})`: 5 with no field, falling (`massIn_falls`, `massIn_slope` `= −8/3`), never as low as 3 (`massIn_floor`).
* **`self_field`**: put at every site the network that the electron's density there makes. The field stays on the electron's line with nothing on the links to carry it, and what is left is Wilson's operator for one particle with the mass `massIn (τ|χ(x)|²)` of the place, and with any phases. **`self_is_least`**: that network is the least of the site's action.
* **`golden_makes_mass`**: at 167 the golden wave of the value `−φ` loads the middle bond more than the outer ones, by `5 − φ`. So by itself it makes a part along `γ⁰`, with the sign that the network's own curvature makes (`ricci_mass`).

**What it teaches.** `CarriedLine.lean` had to put in that the links carry the electron wherever two networks differ. For the curvature that the electron makes itself nothing has to be put in: its own pull leaves its line where it is, because the pull is the same all round the ring. What is left of the whole network is one number at every site, a mass that is smaller where there is more of the electron: an equation of a field with itself. At 167 the matter and the
curvature pull the same way, so the golden pair's mass does not need the Ricci flow; its own pull is enough.

**Triviality check.** `ring_wave` is one sum for a place of the ring and one for a place off it. What is of the network is the ring. That the mass falls is `matter_attracts`; the formula is new. The electron's equation has the form of a known one, a fermion whose mass depends on its own density (Soler, Gross and Neveu); here the function is fixed by the ring, up to one number.
**Put in:** what `SiteEquation.lean` lists, the plus sign and the strength `τ` first of all; that the source is the density `|χ|²`; the network at 197 as what the step is measured from, with no cost of curvature in `self_field`. **With the network's own Ricci step on top** the line moves a little with the density: computed, between a site with none and one with `t = 0.1`, `0.005` of the electron leaks for a step of `0.3` and `0.014` for `0.6`, and the masses are `5.01` and `4.73`.
**Tested outside Lean:** the line and the formula at three strengths, against the 17 by 17 matrix.

What is not here: solutions of the equation of `self_field`; other matter at 197; the golden waves in the field that they make, which do turn there.
-/

set_option autoImplicit false

noncomputable section

namespace RH.ThesisDirac

open Matrix RH.FillM8 RH.ChemicalPotential RH.MeasurementFrobenius RH.Connect.BrandtGolden
open YangMills (Walk)
attribute [-instance] Classical.decEq Classical.propDecidable

/-! ## The electron is a ring of ten places -/

/-- The ten places of the electron's wave, in the order of the ring. -/
def ring : Fin 10 → Fin 17 := ![5, 8, 6, 7, 14, 15, 13, 16, 12, 9]

/-- **The electron's wave at 197 goes round one ring of ten places**, `−1, +1, −1, …`, from neighbour to neighbour, and is zero elsewhere. -/
theorem electron_ring : Function.Injective ring ∧ (∀ k, c197.B (ring k) (ring (k + 1)) = 1) ∧ (∀ k, eWave (ring k) = if k.val % 2 = 0 then -1 else 1) ∧ ∀ i, eWave i ≠ 0 → ∃ k, ring k = i := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- A place of the ring has two neighbours on the ring, of the other sign, and one where the wave is zero. -/
theorem ring_place : ∀ i, eWave i ≠ 0 → (∑ j, (c197.B i j) * (if eWave i * eWave j = -1 then 1 else 0) = 2) ∧ (∑ j, (c197.B i j) * (if eWave j = 0 then 1 else 0) = 1) ∧ ∀ j, 0 < c197.B i j → eWave i * eWave j = -1 ∨ eWave j = 0 := by decide +kernel

/-- **On a network where all roads of the ring have the weight `a` and all roads from the ring to the hubs the weight `b`, the electron's wave is still a wave, exactly**, with the value `−6a/(2a + b)`, whatever the other roads weigh. -/
theorem ring_wave {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (g : Fin 17 → Fin 17 → ℝ) (hg : ∀ i j, 0 < g i j) (hs : ∀ i j, g i j = g j i) (hr : ∀ i j, eWave i * eWave j = -1 → g i j = a) (hh : ∀ i j, eWave i ≠ 0 → eWave j = 0 → g i j = b) (i : Fin 17) :
    3 * ∑ j, (weighed net197 g hg hs).P i j * (eWave j : ℝ) = -(6 * a / (2 * a + b)) * eWave i := by
  have P : ∀ i j, (weighed net197 g hg hs).P i j = (c197.B i j : ℝ) * g i j / ∑ k, (c197.B i k : ℝ) * g i k := fun i j => by
    show net197.P i j * g i j / ∑ k, net197.P i k * g i k = _
    have : ∀ k, net197.P i k * g i k = (c197.B i k : ℝ) * g i k / 3 := fun k => by rw [net_P]; ring
    rw [this, Finset.sum_congr rfl fun k _ => this k, ← Finset.sum_div, div_div_div_cancel_right₀ (by norm_num)]
  have l : ∑ j, (c197.B i j : ℝ) * (eWave j : ℝ) = -2 * eWave i := by exact_mod_cast electron_line i
  have sum : ∑ j, (weighed net197 g hg hs).P i j * (eWave j : ℝ) = (∑ j, (c197.B i j : ℝ) * g i j * eWave j) / ∑ k, (c197.B i k : ℝ) * g i k := by
    rw [Finset.sum_div]; exact Finset.sum_congr rfl fun j _ => by rw [P]; ring
  rw [sum]
  by_cases hi : eWave i = 0
  · -- a place off the ring sees only roads of the weight `b`
    have e : ∀ j, (c197.B i j : ℝ) * g i j * eWave j = b * ((c197.B i j : ℝ) * eWave j) := fun j => by
      by_cases hj : eWave j = 0
      · rw [hj]; push_cast; ring
      · rw [hs i j, hh j i hj hi]; ring
    rw [Finset.sum_congr rfl fun j _ => e j, ← Finset.mul_sum, l, hi]; simp
  · obtain ⟨n2, n1, n⟩ := ring_place i hi
    have r2 : ∑ j, (c197.B i j : ℝ) * (if eWave i * eWave j = -1 then 1 else 0) = 2 := by exact_mod_cast n2
    have r1 : ∑ j, (c197.B i j : ℝ) * (if eWave j = 0 then 1 else 0) = 1 := by exact_mod_cast n1
    have nn : ∀ j, 0 ≤ c197.B i j := good197_vendored.2.2.2.1 i
    have road : ∀ j, (c197.B i j : ℝ) * g i j = a * ((c197.B i j : ℝ) * (if eWave i * eWave j = -1 then 1 else 0)) + b * ((c197.B i j : ℝ) * (if eWave j = 0 then 1 else 0)) := fun j => by
      rcases (nn j).eq_or_lt with h0 | h0
      · rw [← h0]; push_cast; ring
      · rcases n j h0 with h | h
        · have : eWave j ≠ 0 := fun hz => by rw [hz, mul_zero] at h; exact absurd h (by norm_num)
          rw [hr i j h, if_pos h, if_neg this]; ring
        · rw [hh i j hi h, if_pos h, if_neg (by rw [h, mul_zero]; norm_num)]; ring
    have down : ∑ k, (c197.B i k : ℝ) * g i k = 2 * a + b := by
      rw [Finset.sum_congr rfl fun j _ => road j, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, r2, r1]; ring
    have up : ∑ j, (c197.B i j : ℝ) * g i j * eWave j = a * (-2 * eWave i) := by
      rw [← l, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rcases (nn j).eq_or_lt with h0 | h0
      · rw [← h0]; push_cast; ring
      · rcases n j h0 with h | h
        · rw [hr i j h]; ring
        · rw [h]; push_cast; ring
    have p : 2 * a + b ≠ 0 := by positivity
    rw [up, down]; field_simp; ring

/-! ## The electron in the field that it makes -/

/-- The electron's pull on a road: 2 on the ring, `−2` between the ring and a hub, 0 elsewhere. -/
def eLoad (i j : Fin 17) : ℝ := 3 * ((eWave i : ℝ) - eWave j) ^ 2 - 5 * ((eWave i : ℝ) ^ 2 + (eWave j : ℝ) ^ 2)

theorem eLoad_symm (i j : Fin 17) : eLoad i j = eLoad j i := by unfold eLoad; ring

/-- The network at 197 with the electron on it: the roads of the site equation, `e^{−t·load}`, where `t` is the strength of the source, the electron's density there times the size of the step. -/
def ownNet (t : ℝ) : Walk (Fin 17) := weighed net197 (fun i j => Real.exp (-(t * eLoad i j))) (fun _ _ => Real.exp_pos _) fun i j => by rw [eLoad_symm]

/-- The bare mass of the electron in its own field. -/
def massIn (t : ℝ) : ℝ := 3 + 6 / (2 + Real.exp (4 * t))

/-- **In the field that it makes itself the electron stays exactly on its line**, for every strength `t`, and its bare mass is `3 + 6/(2 + e^{4t})`. -/
theorem own_field (t : ℝ) (i : Fin 17) : 3 * ∑ j, (ownNet t).P i j * (eWave j : ℝ) = (3 - massIn t) * eWave i := by
  have sq : ∀ i, eWave i ≠ 0 → (eWave i : ℝ) ^ 2 = 1 := fun i hi => by
    have : ∀ i, eWave i ≠ 0 → eWave i ^ 2 = 1 := by decide +kernel
    exact_mod_cast this i hi
  have r := ring_wave (a := Real.exp (-(2 * t))) (b := Real.exp (2 * t)) (Real.exp_pos _) (Real.exp_pos _) (fun i j => Real.exp (-(t * eLoad i j))) (fun _ _ => Real.exp_pos _) (fun i j => by rw [eLoad_symm])
    (fun i j h => by
      have hi : eWave i ≠ 0 := fun hz => by rw [hz, zero_mul] at h; exact absurd h (by norm_num)
      have hj : eWave j ≠ 0 := fun hz => by rw [hz, mul_zero] at h; exact absurd h (by norm_num)
      have h' : (eWave i : ℝ) * eWave j = -1 := by exact_mod_cast h
      congr 1; rw [eLoad]; linear_combination (-t) * (-2 * sq i hi - 2 * sq j hj - 6 * h'))
    (fun i j hi hj => by congr 1; rw [eLoad, hj]; push_cast; linear_combination (2 * t) * sq i hi) i
  refine r.trans ?_
  congr 1
  rw [massIn]
  have e : Real.exp (2 * t) = Real.exp (-(2 * t)) * Real.exp (4 * t) := by rw [← Real.exp_add]; congr 1; ring
  have p := Real.exp_pos (-(2 * t)); have q := Real.exp_pos (4 * t)
  rw [e, show 2 * Real.exp (-(2 * t)) + Real.exp (-(2 * t)) * Real.exp (4 * t) = Real.exp (-(2 * t)) * (2 + Real.exp (4 * t)) by ring]
  field_simp; ring

theorem massIn_zero : massIn 0 = 5 := by norm_num [massIn]

/-- **The electron makes itself lighter**: the more of it there is at a place, the smaller its bare mass there, from 5 down towards 3. -/
theorem massIn_falls : StrictAnti massIn := fun s t h => by
  have a := Real.exp_lt_exp.2 (show 4 * s < 4 * t by linarith)
  have p := Real.exp_pos (4 * s)
  unfold massIn
  have := div_lt_div_of_pos_left (show (0 : ℝ) < 6 by norm_num) (show 0 < 2 + Real.exp (4 * s) by positivity) (show 2 + Real.exp (4 * s) < 2 + Real.exp (4 * t) by linarith)
  linarith

theorem massIn_floor (t : ℝ) : 3 < massIn t := by
  have := Real.exp_pos (4 * t); unfold massIn; have : 0 < 6 / (2 + Real.exp (4 * t)) := by positivity
  linarith

theorem massIn_slope : HasDerivAt massIn (-(8 / 3)) 0 := by
  have e : HasDerivAt (fun t : ℝ => 2 + Real.exp (4 * t)) 4 0 := by simpa using (((hasDerivAt_id (0 : ℝ)).const_mul 4).exp).const_add 2
  refine (((hasDerivAt_const (0 : ℝ) (6 : ℝ)).div e (by positivity)).const_add 3).congr_deriv ?_
  norm_num

/-- How much of a spinor there is. -/
def much (χ : Fin 4 → ℂ) : ℝ := ∑ s, ‖χ s‖ ^ 2

/-- The load of the field `χ ⊗ e` is the electron's, `|χ|²` times. -/
theorem load_electron (χ : Fin 4 → ℂ) (i j : Fin 17) : load 5 (Matrix.vecMulVec χ fun i => (eWave i : ℂ)) i j = much χ * eLoad i j := by
  rw [load, much, eLoad, Finset.sum_mul]
  refine Finset.sum_congr rfl fun s _ => ?_
  have r : ∀ x : ℤ, ‖(x : ℂ)‖ ^ 2 = (x : ℝ) ^ 2 := fun x => by rw [Complex.norm_intCast, sq_abs]
  rw [Matrix.vecMulVec_apply, Matrix.vecMulVec_apply, ← mul_sub, norm_mul, norm_mul, norm_mul, mul_pow, mul_pow, mul_pow, r, r, ← Int.cast_sub, r]; push_cast; ring

/-- **The electron and the curvature that it makes, in one equation.** At every site `x` let the network be the one that the electron's own density there makes, with the strength `τ`. Then the field `χ ⊗ e` stays on the electron's line with nothing carrying it, for any phases on the links that act on that line, and `χ` obeys Wilson's operator with the mass `3 + 6/(2 + e^{4τ|χ(x)|²})` of the place. -/
theorem self_field (τ : ℝ) {L : (Fin 4 → ℤ) → (Fin 4 → ℤ) → Matrix (Fin 17) (Fin 17) ℂ} {z : (Fin 4 → ℤ) → (Fin 4 → ℤ) → ℂ} (hL : ∀ x, ∀ v ∈ ways, L x v *ᵥ (fun i => (eWave i : ℂ)) = z x v • fun i => (eWave i : ℂ))
    (χ : (Fin 4 → ℤ) → Fin 4 → ℂ) (x : Fin 4 → ℤ) : curvedWilson (fun y => ownNet (τ * much (χ y))) L (fun y => Matrix.vecMulVec (χ y) fun i => (eWave i : ℂ)) x =
      Matrix.vecMulVec (lineWilson (fun y => (massIn (τ * much (χ y)) : ℂ)) z χ x) fun i => (eWave i : ℂ) := by
  have h := carried (w := fun y => ownNet (τ * much (χ y))) (L := L) (a := fun _ i => (eWave i : ℂ)) (l := fun y => 3 - (massIn (τ * much (χ y)) : ℂ)) (z := z)
    (fun x i => by have := own_field (τ * much (χ x)) i; exact_mod_cast this) hL χ x
  rwa [show (fun y => 3 - (3 - (massIn (τ * much (χ y)) : ℂ))) = fun y => (massIn (τ * much (χ y)) : ℂ) from funext fun y => by ring] at h

/-- **And it is the least of the action**: the roads of that network are the step of the site equation, with no cost of curvature, from the network at 197, for the electron's load. -/
theorem self_is_least (h : ℝ) (χ : Fin 4 → ℂ) : edgeLaw (ownNet (h * much χ)) = siteLaw h (fun _ => 0) (fun e => load 5 (Matrix.vecMulVec χ fun i => (eWave i : ℂ)) e.1 e.2) (edgeLaw net197) :=
  weighed_is_step net197 _ _ _ _ _ fun i j => by rw [load_electron]; simp; ring

/-! ## The golden wave at 167 makes the mass that the curvature makes -/

/-- The golden wave of the value `−φ`: `1` and `−1` on the places 4 and 6, `φ` and `−φ` on 7 and 8. -/
def goldWave (i : Fin 15) : ℝ := gold1 i + Real.goldenRatio * gold2 i

theorem goldWave_value (i : Fin 15) : ∑ j, (brandt167 i j : ℝ) * goldWave j = -Real.goldenRatio * goldWave i := by
  have a : ∀ i, ∑ j, brandt167 i j * gold1 j = -gold2 i := by decide +kernel
  have b : ∀ i, ∑ j, brandt167 i j * gold2 j = -gold1 i - gold2 i := by decide +kernel
  have a' : ∑ j, (brandt167 i j : ℝ) * (gold1 j : ℝ) = -gold2 i := by exact_mod_cast a i
  have b' : ∑ j, (brandt167 i j : ℝ) * (gold2 j : ℝ) = -gold1 i - gold2 i := by exact_mod_cast b i
  have e : ∑ j, (brandt167 i j : ℝ) * goldWave j = ∑ j, (brandt167 i j : ℝ) * (gold1 j : ℝ) + Real.goldenRatio * ∑ j, (brandt167 i j : ℝ) * (gold2 j : ℝ) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun j _ => by rw [goldWave]; ring
  rw [e, a', b', goldWave]; linear_combination (gold2 i : ℝ) * Real.goldenRatio_sq

/-- The golden wave's pull on a road, with its mass `3 + φ` taken off. -/
def goldLoad (i j : Fin 15) : ℝ := 3 * (goldWave i - goldWave j) ^ 2 - (3 + Real.goldenRatio) * (goldWave i ^ 2 + goldWave j ^ 2)

/-- **The golden wave at 167 makes a mass by itself, of the sign that the curvature makes.** Its pull keeps the golden plane closed, it is stronger on the middle bond than on the outer ones, by `5 − φ`, and so the network that it makes with the strength `t > 0` has a part along `γ⁰`, below zero as after a step of the Ricci flow (`ricci_mass`). -/
theorem golden_makes_mass {t : ℝ} (ht : 0 < t) : goldLoad 7 8 - goldLoad 4 8 = 5 - Real.goldenRatio ∧ (Kept fun i j => Real.exp (-(t * goldLoad i j))) ∧
    massShare (bond fun i j => Real.exp (-(t * goldLoad i j))) = (Real.exp (-(t * goldLoad 7 8)) - Real.exp (-(t * goldLoad 4 8))) / Real.sqrt 5 ∧ massShare (bond fun i j => Real.exp (-(t * goldLoad i j))) < 0 := by
  have w4 : goldWave 4 = 1 := by norm_num [goldWave, show gold1 4 = 1 from rfl, show gold2 4 = 0 from rfl]
  have w7 : goldWave 7 = Real.goldenRatio := by norm_num [goldWave, show gold1 7 = 0 from rfl, show gold2 7 = 1 from rfl]
  have w8 : goldWave 8 = -Real.goldenRatio := by norm_num [goldWave, show gold1 8 = 0 from rfl, show gold2 8 = -1 from rfl]
  have d : goldLoad 7 8 - goldLoad 4 8 = 5 - Real.goldenRatio := by
    rw [goldLoad, goldLoad, w4, w7, w8]; linear_combination (5 - Real.goldenRatio) * Real.goldenRatio_sq
  have od : ∀ i, goldWave (frob167 i) = -goldWave i := fun i => by
    have a : ∀ i, gold1 (frob167 i) = -gold1 i := by decide +kernel
    have b : ∀ i, gold2 (frob167 i) = -gold2 i := by decide +kernel
    rw [goldWave, goldWave, a, b]; push_cast; ring
  have k : Kept fun i j => Real.exp (-(t * goldLoad i j)) := ⟨fun i j => by congr 1; unfold goldLoad; ring, fun i j => by congr 1; unfold goldLoad; rw [od, od]; ring⟩
  refine ⟨d, k, kept_mass k, ?_⟩
  rw [kept_mass k]
  refine div_neg_of_neg_of_pos ?_ (by positivity)
  have : Real.exp (-(t * goldLoad 7 8)) < Real.exp (-(t * goldLoad 4 8)) := Real.exp_lt_exp.2 (by nlinarith [Real.goldenRatio_lt_two])
  linarith

end RH.ThesisDirac
