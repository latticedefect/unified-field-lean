import Vendor.Whole.Dec30.ThesisDirac.SiteEquation

/-!
# The electron is a ring of ten places, and in the field that it makes it stays on its line

Tom, 2026-12-30: "What curves a site". Nineteenth file of the folder. The site equation of `SiteEquation.lean` with the electron of 197 as the matter.

* **`electron_ring`**: the electron's wave goes round one closed ring of ten places of the network at 197, `−1, +1, −1, …`, from neighbour to neighbour, and is zero on the other seven. `ring_place`: each place of the ring has two neighbours on it, of the other sign, and one where the wave is zero.
* **`ring_wave`**: if all roads between places of opposite sign have one weight `a`, and all roads from the ring to places where the wave is zero one weight `b`, the wave is still a wave, exactly, with the value `−6a/(2a + b)`, whatever the other roads weigh.
* **`own_field`**: the electron's own load depends only on the kind of road, `12 − 2μ` on the ring and `3 − μ` outwards (`eLoad μ`, with `μ` taken off). So in the field that it makes itself it stays exactly on its line, for every strength `t`, with the bare mass `massAt μ t = 3 + 6/(2 + e^{(9−μ)t})`: 5 with no field, falling for `μ < 9` (`massAt_falls`), never as low as 3 (`massAt_floor`).
* **`joint_mass`**: for every `t ≥ 0` there is exactly one real number that, taken off in the load, is the mass that comes out: `jointMass t`, the root of `m = 3 + 6/(2 + e^{(9−m)t})`. It lies above 3 and at most at 5 (`joint_bounds`), and it falls from 5 with the density (`jointMass_falls`).
* **`self_field`**, **`joint_field`**: put at every site the network that the electron's density there makes. The field stays on the electron's line with nothing on the links, and what is left is Wilson's operator for one particle with the mass `jointMass (τ|χ(x)|²)` of the place. **`self_is_least`**: the law of that network is the only least of the site's action, from the network at 197 with no cost of curvature and with `μ` held fixed; `τ` is the step times the strength.
* **`golden_makes_mass`**: at 167 each of the two golden waves, of the values `−x` with `x² = x + 1`, loads the middle bond more than the outer ones, by `5 − x`. So the roads, each multiplied by its weight, have a part along `γ⁰`, of the sign that the network's own curvature makes (`ricci_mass`); with the rows divided again the sign is the same (computed). That a golden wave's load is greatest on the bond 7–8, the one that the curvature picks out, is in Tom's audit of 2 October, for the value `−φ` and with the mass left in.

**What it teaches.** `CarriedLine.lean` had to put in that the links carry the electron wherever two networks differ. For the curvature that the electron makes itself its line needs no carrying: the load is the same all round the ring, and the same on all ten roads outwards. What is left of the whole network is one number at every site, a mass that is smaller where there is more of the electron: an equation of a field with itself. At 167 the matter and the curvature load the same bond.

**Triviality check.** `ring_wave` is one sum for a place of the ring and one for a place off it; what is of the network is the ring. That the mass is below 5 when 5 is taken off is `matter_attracts`; the formula, and the falling for other `μ` and for the mass that fits, are new. The equation has the form of a known one, a fermion whose mass depends on its own density (Soler, Gross and Neveu), with `|χ|²` in the place of `ψ̄ψ`; the function is fixed by the ring, up to the strength.
**Put in:** what `SiteEquation.lean` lists, the plus sign and the strength first of all. The network and the mass fit each other, but at a fixed square of the field the pair is only a stationary point of a joint action; its least is light on the unchanged network (computed). For the golden waves also that the motion keeps the hands `Z`.
**Two limits.** The line stays, but its length on the network changes, by `(2e^{−2t} + e^{2t})/3` for its square when 5 is taken off; links that keep the product between two networks would have to make up for it, and here the links are 1. **And with the network's own Ricci step on top** the line moves a little with the density: computed, between a site with none and one with `t = 0.1`, `0.005` of the electron leaks for a step of `0.3` and `0.014` for `0.6`; the masses at the two sites are `5.01` and `4.73`, and `5.02` and `4.75` (all with 5 taken off).
**Tested outside Lean:** the line and the formula at three strengths, against the 17 by 17 matrix. An independent reader computed that at 197 the electron is the only wave besides light that keeps its line in its own field, and found 15 such waves at the 58 levels from 11 to 293 that were tried, one each at 15 of them.

What is not here: solutions of the equation of `joint_field`; other matter at 197; the golden waves in the field that they make, which do turn there.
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

/-- **On a network where all roads between places of opposite sign have the weight `a` and all roads from the ring to places where the wave is zero the weight `b`, the electron's wave is still a wave, exactly**, with the value `−6a/(2a + b)`, whatever the other roads weigh. -/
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

/-- The electron's load on a road with `μ` taken off: `12 − 2μ` on the ring, `3 − μ` between the ring and the places off it, 0 elsewhere. -/
def eLoad (μ : ℝ) (i j : Fin 17) : ℝ := 3 * ((eWave i : ℝ) - eWave j) ^ 2 - μ * ((eWave i : ℝ) ^ 2 + (eWave j : ℝ) ^ 2)

theorem eLoad_symm (μ : ℝ) (i j : Fin 17) : eLoad μ i j = eLoad μ j i := by unfold eLoad; ring

/-- The network at 197 with the electron on it: every road times `e^{−t·load}`. `t` is the electron's density there, times the strength of the source, times the size of the step. -/
def ownNet (μ t : ℝ) : Walk (Fin 17) := weighed net197 (fun i j => Real.exp (-(t * eLoad μ i j))) (fun _ _ => Real.exp_pos _) fun i j => by rw [eLoad_symm]

/-- The bare mass of the electron in its own field, if `μ` is taken off in its load. -/
def massAt (μ t : ℝ) : ℝ := 3 + 6 / (2 + Real.exp ((9 - μ) * t))

/-- **In the field that it makes itself the electron stays exactly on its line**, for every strength `t` and whatever is taken off, and its bare mass is `3 + 6/(2 + e^{(9 − μ)t})`. -/
theorem own_field (μ t : ℝ) (i : Fin 17) : 3 * ∑ j, (ownNet μ t).P i j * (eWave j : ℝ) = (3 - massAt μ t) * eWave i := by
  have sq : ∀ i, eWave i ≠ 0 → (eWave i : ℝ) ^ 2 = 1 := fun i hi => by
    have : ∀ i, eWave i ≠ 0 → eWave i ^ 2 = 1 := by decide +kernel
    exact_mod_cast this i hi
  have r := ring_wave (a := Real.exp (-(t * (12 - 2 * μ)))) (b := Real.exp (-(t * (3 - μ)))) (Real.exp_pos _) (Real.exp_pos _) (fun i j => Real.exp (-(t * eLoad μ i j))) (fun _ _ => Real.exp_pos _) (fun i j => by rw [eLoad_symm])
    (fun i j h => by
      have hi : eWave i ≠ 0 := fun hz => by rw [hz, zero_mul] at h; exact absurd h (by norm_num)
      have hj : eWave j ≠ 0 := fun hz => by rw [hz, mul_zero] at h; exact absurd h (by norm_num)
      have h' : (eWave i : ℝ) * eWave j = -1 := by exact_mod_cast h
      congr 1; rw [eLoad]; linear_combination (-t) * ((3 - μ) * sq i hi + (3 - μ) * sq j hj - 6 * h'))
    (fun i j hi hj => by congr 1; rw [eLoad, hj]; push_cast; linear_combination (-t * (3 - μ)) * sq i hi) i
  refine r.trans ?_
  congr 1
  rw [massAt]
  have e : Real.exp (-(t * (3 - μ))) = Real.exp (-(t * (12 - 2 * μ))) * Real.exp ((9 - μ) * t) := by rw [← Real.exp_add]; congr 1; ring
  have p := Real.exp_pos (-(t * (12 - 2 * μ))); have q := Real.exp_pos ((9 - μ) * t)
  rw [e, show 2 * Real.exp (-(t * (12 - 2 * μ))) + Real.exp (-(t * (12 - 2 * μ))) * Real.exp ((9 - μ) * t) = Real.exp (-(t * (12 - 2 * μ))) * (2 + Real.exp ((9 - μ) * t)) by ring]
  field_simp; ring

theorem massAt_zero (μ : ℝ) : massAt μ 0 = 5 := by norm_num [massAt]

/-- **The electron makes itself lighter**: the stronger its own field, the smaller its bare mass, if less than 9 is taken off. -/
theorem massAt_falls {μ : ℝ} (hμ : μ < 9) : StrictAnti (massAt μ) := fun s t h => by
  have a := Real.exp_lt_exp.2 (show (9 - μ) * s < (9 - μ) * t from mul_lt_mul_of_pos_left h (by linarith))
  have p := Real.exp_pos ((9 - μ) * s)
  unfold massAt
  have := div_lt_div_of_pos_left (show (0 : ℝ) < 6 by norm_num) (show 0 < 2 + Real.exp ((9 - μ) * s) by positivity) (show 2 + Real.exp ((9 - μ) * s) < 2 + Real.exp ((9 - μ) * t) by linarith)
  linarith

theorem massAt_floor (μ t : ℝ) : 3 < massAt μ t := by
  have := Real.exp_pos ((9 - μ) * t); unfold massAt; have : 0 < 6 / (2 + Real.exp ((9 - μ) * t)) := by positivity
  linarith

/-! ## The mass that fits -/

/-- A mass that fits lies above 3 and at most at 5. -/
theorem joint_bounds {t m : ℝ} (ht : 0 ≤ t) (h : massAt m t = m) : 3 < m ∧ m ≤ 5 := by
  have lo := massAt_floor m t
  refine ⟨by linarith, not_lt.1 fun hm => ?_⟩
  have p := Real.exp_pos ((9 - m) * t)
  have h2 : 6 = (m - 3) * (2 + Real.exp ((9 - m) * t)) := by
    rw [massAt] at h
    have h3 : 6 / (2 + Real.exp ((9 - m) * t)) = m - 3 := by linarith
    rw [← h3]; field_simp
  rcases le_or_gt m 9 with h9 | h9
  · have : 1 ≤ Real.exp ((9 - m) * t) := Real.one_le_exp (mul_nonneg (by linarith) ht)
    nlinarith
  · nlinarith

/-- **For every strength there is one mass that fits**: taken off in the electron's load it is the mass that comes out. -/
theorem joint_mass {t : ℝ} (ht : 0 ≤ t) : ∃! m : ℝ, massAt m t = m := by
  have key : ∀ {m : ℝ}, 3 < m → m ≤ 5 → massAt m t = m → Real.exp ((9 - m) * t) = (12 - 2 * m) / (m - 3) := fun {m} a b h => by
    have p := Real.exp_pos ((9 - m) * t)
    rw [massAt] at h
    have h2 : 6 = (m - 3) * (2 + Real.exp ((9 - m) * t)) := by
      have h3 : 6 / (2 + Real.exp ((9 - m) * t)) = m - 3 := by linarith
      rw [← h3]; field_simp
    rw [eq_div_iff (by linarith)]; linarith
  -- there is one
  have c : ContinuousOn (fun m => massAt m t - m) (Set.Icc 3 5) := by
    unfold massAt
    refine ContinuousOn.sub (continuousOn_const.add (continuousOn_const.div (by fun_prop) fun m _ => ?_)) continuousOn_id
    have := Real.exp_pos ((9 - m) * t); positivity
  have lo : 0 < massAt 3 t - 3 := by have := massAt_floor 3 t; linarith
  have hi : massAt 5 t - 5 ≤ 0 := by have := (massAt_falls (μ := 5) (by norm_num)).antitone ht; rw [massAt_zero] at this; linarith
  obtain ⟨m, ⟨m1, m2⟩, h⟩ := intermediate_value_Icc' (by norm_num) c ⟨hi, lo.le⟩
  have h : massAt m t = m := by linarith [show massAt m t - m = 0 from h]
  have m3 : 3 < m := by have := massAt_floor m t; linarith
  refine ⟨m, h, ?_⟩
  -- and not two
  have no : ∀ {x y : ℝ}, 3 < x → y ≤ 5 → x < y → massAt x t = x → massAt y t = y → False := fun {x y} a b xy hx hy => by
    have ex := key a (by linarith) hx; have ey := key (by linarith) b hy
    have px : 0 < 12 - 2 * x := by linarith
    have py : 0 < 12 - 2 * y := by linarith
    have qx : 0 < x - 3 := by linarith
    have qy : 0 < y - 3 := by linarith
    -- the logarithm of the smaller one is at most its value less one
    have u : (9 - y) * t ≤ 3 * (5 - y) / (y - 3) := by
      have := Real.add_one_le_exp ((9 - y) * t)
      rw [ey] at this
      have e : (12 - 2 * y) / (y - 3) = 3 * (5 - y) / (y - 3) + 1 := by field_simp; ring
      linarith
    -- and the logarithm of the ratio at least one less its inverse
    have v : 3 * (y - x) / ((6 - x) * (y - 3)) ≤ (y - x) * t := by
      have := Real.add_one_le_exp (-((y - x) * t))
      have r : Real.exp (-((y - x) * t)) = (12 - 2 * y) / (y - 3) / ((12 - 2 * x) / (x - 3)) := by rw [← ex, ← ey, ← Real.exp_sub]; congr 1; ring
      rw [r] at this
      have e : (12 - 2 * y) / (y - 3) / ((12 - 2 * x) / (x - 3)) = 1 - 3 * (y - x) / ((6 - x) * (y - 3)) := by
        have : 6 - x ≠ 0 := by linarith
        have : 12 - 2 * x ≠ 0 := px.ne'
        field_simp; ring
      linarith
    have w : 0 < y - x := by linarith
    have t1 : 3 / ((6 - x) * (y - 3)) ≤ t := by
      have : (y - x) * (3 / ((6 - x) * (y - 3))) ≤ (y - x) * t := by rw [← mul_div_assoc, mul_comm (y - x) 3]; exact v
      exact le_of_mul_le_mul_left this w
    have t2 : (9 - y) * (3 / ((6 - x) * (y - 3))) ≤ 3 * (5 - y) / (y - 3) := (mul_le_mul_of_nonneg_left t1 (by linarith)).trans u
    have p6 : 0 < 6 - x := by linarith
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) qy] at t2
    have : (9 - y) * 3 ≤ 3 * (5 - y) * (6 - x) := le_of_mul_le_mul_right (by linarith [t2]) qy
    nlinarith
  intro y hy
  obtain ⟨y1, y2⟩ := joint_bounds ht hy
  rcases lt_trichotomy y m with g | g | g
  · exact (no y1 m2 g hy h).elim
  · exact g
  · exact (no m3 y2 g h hy).elim

/-- The bare mass of the electron and its field together; for `t < 0`, which has no use here, it is set to 5. -/
def jointMass (t : ℝ) : ℝ := if h : 0 ≤ t then (joint_mass h).choose else 5

theorem jointMass_spec {t : ℝ} (ht : 0 ≤ t) : (3 < jointMass t ∧ jointMass t ≤ 5) ∧ massAt (jointMass t) t = jointMass t := by
  have h : massAt (jointMass t) t = jointMass t := by rw [jointMass, dif_pos ht]; exact (joint_mass ht).choose_spec.1
  exact ⟨joint_bounds ht h, h⟩

theorem jointMass_zero : jointMass 0 = 5 := by
  have := (jointMass_spec le_rfl).2; rw [massAt_zero] at this; exact this.symm

/-- **It falls with the density**, from 5, and stays above 3. -/
theorem jointMass_falls : StrictAntiOn jointMass (Set.Ici 0) := fun s hs t ht h => by
  obtain ⟨⟨a, b⟩, e⟩ := jointMass_spec hs
  obtain ⟨⟨c, d⟩, f⟩ := jointMass_spec ht
  by_contra hn
  have hn := not_lt.1 hn
  -- on the smaller strength the larger mass would give too much, and there is only one that fits
  have g : jointMass t < massAt (jointMass t) s := by
    have := massAt_falls (μ := jointMass t) (by linarith) h; rwa [f] at this
  have cont : ContinuousOn (fun m => massAt m s - m) (Set.Icc (jointMass t) 5) := by
    unfold massAt
    refine ContinuousOn.sub (continuousOn_const.add (continuousOn_const.div (by fun_prop) fun m _ => ?_)) continuousOn_id
    have := Real.exp_pos ((9 - m) * s); positivity
  have hi : massAt 5 s - 5 ≤ 0 := by have := (massAt_falls (μ := 5) (by norm_num)).antitone (show (0 : ℝ) ≤ s from hs); rw [massAt_zero] at this; linarith
  obtain ⟨m, ⟨m1, m2⟩, hm⟩ := intermediate_value_Icc' d cont ⟨hi, by linarith⟩
  have hm : massAt m s = m := by linarith [show massAt m s - m = 0 from hm]
  have same : m = jointMass s := (joint_mass hs).unique hm e
  have eq : jointMass t = jointMass s := le_antisymm (same ▸ m1) hn
  rw [eq, e] at g; exact lt_irrefl _ g

/-! ## The field equation -/

/-- How much of a spinor there is. -/
def much (χ : Fin 4 → ℂ) : ℝ := ∑ s, ‖χ s‖ ^ 2

theorem much_nonneg (χ : Fin 4 → ℂ) : 0 ≤ much χ := by unfold much; positivity

/-- The load of the field `χ ⊗ e` is the electron's, `|χ|²` times. -/
theorem load_electron (μ : ℝ) (χ : Fin 4 → ℂ) (i j : Fin 17) : load μ (Matrix.vecMulVec χ fun i => (eWave i : ℂ)) i j = much χ * eLoad μ i j := by
  rw [load, much, eLoad, Finset.sum_mul]
  refine Finset.sum_congr rfl fun s _ => ?_
  have r : ∀ x : ℤ, ‖(x : ℂ)‖ ^ 2 = (x : ℝ) ^ 2 := fun x => by rw [Complex.norm_intCast, sq_abs]
  rw [Matrix.vecMulVec_apply, Matrix.vecMulVec_apply, ← mul_sub, norm_mul, norm_mul, norm_mul, mul_pow, mul_pow, mul_pow, r, r, ← Int.cast_sub, r]; push_cast; ring

/-- **The electron and the curvature that it makes, in one equation.** At every site `x` let the network be the one that the electron's own density there makes, with the strength `τ` and `μ x` taken off. Then the field `χ ⊗ e` stays on the electron's line with nothing on the links to carry it, and `χ` obeys Wilson's operator with the mass `massAt (μ x) (τ|χ(x)|²)` of the place. The links may multiply that line by numbers `z`. -/
theorem self_field (τ : ℝ) (μ : (Fin 4 → ℤ) → ℝ) {L : (Fin 4 → ℤ) → (Fin 4 → ℤ) → Matrix (Fin 17) (Fin 17) ℂ} {z : (Fin 4 → ℤ) → (Fin 4 → ℤ) → ℂ} (hL : ∀ x, ∀ v ∈ ways, L x v *ᵥ (fun i => (eWave i : ℂ)) = z x v • fun i => (eWave i : ℂ))
    (χ : (Fin 4 → ℤ) → Fin 4 → ℂ) (x : Fin 4 → ℤ) : curvedWilson (fun y => ownNet (μ y) (τ * much (χ y))) L (fun y => Matrix.vecMulVec (χ y) fun i => (eWave i : ℂ)) x =
      Matrix.vecMulVec (lineWilson (fun y => (massAt (μ y) (τ * much (χ y)) : ℂ)) z χ x) fun i => (eWave i : ℂ) := by
  have h := carried (w := fun y => ownNet (μ y) (τ * much (χ y))) (L := L) (a := fun _ i => (eWave i : ℂ)) (l := fun y => 3 - (massAt (μ y) (τ * much (χ y)) : ℂ)) (z := z)
    (fun x i => by have := own_field (μ x) (τ * much (χ x)) i; exact_mod_cast this) hL χ x
  rwa [show (fun y => 3 - (3 - (massAt (μ y) (τ * much (χ y)) : ℂ))) = fun y => (massAt (μ y) (τ * much (χ y)) : ℂ) from funext fun y => by ring] at h

/-- **Field and network fitting each other**: with the mass that comes out taken off in the load, the mass of the place is `jointMass (τ|χ(x)|²)`. -/
theorem joint_field {τ : ℝ} (hτ : 0 ≤ τ) (χ : (Fin 4 → ℤ) → Fin 4 → ℂ) (x : Fin 4 → ℤ) :
    curvedWilson (fun y => ownNet (jointMass (τ * much (χ y))) (τ * much (χ y))) (fun _ _ => 1) (fun y => Matrix.vecMulVec (χ y) fun i => (eWave i : ℂ)) x =
      Matrix.vecMulVec (lineWilson (fun y => (jointMass (τ * much (χ y)) : ℂ)) (fun _ _ => 1) χ x) fun i => (eWave i : ℂ) := by
  have h := self_field τ (fun y => jointMass (τ * much (χ y))) (L := fun _ _ => 1) (z := fun _ _ => 1) (fun x v _ => by rw [Matrix.one_mulVec, one_smul]) χ x
  rwa [show (fun y => (massAt (jointMass (τ * much (χ y))) (τ * much (χ y)) : ℂ)) = fun y => (jointMass (τ * much (χ y)) : ℂ) from funext fun y => by rw [(jointMass_spec (mul_nonneg hτ (much_nonneg _))).2]] at h

/-- **The law of that network is the least of the site's action**, and the only one: with no cost of curvature, from the network at 197, for the electron's load with the strength `γ` and a step `h`. So `τ` is `hγ`. The number `μ` is held fixed; for `joint_field` it is the mass that comes out. -/
theorem self_is_least {h : ℝ} (hh : 0 < h) (γ μ : ℝ) (χ : Fin 4 → ℂ) :
    let m : Fin 17 × Fin 17 → ℝ := fun e => γ * load μ (Matrix.vecMulVec χ fun i => (eWave i : ℂ)) e.1 e.2
    IsLaw (edgeLaw net197) (edgeLaw (ownNet μ (h * γ * much χ))) ∧ ∀ x, IsLaw (edgeLaw net197) x → siteAction h (fun _ => 0) m (edgeLaw net197) (edgeLaw (ownNet μ (h * γ * much χ))) ≤ siteAction h (fun _ => 0) m (edgeLaw net197) x ∧
      (siteAction h (fun _ => 0) m (edgeLaw net197) x = siteAction h (fun _ => 0) m (edgeLaw net197) (edgeLaw (ownNet μ (h * γ * much χ))) ↔ x = edgeLaw (ownNet μ (h * γ * much χ))) := by
  intro m
  have e : edgeLaw (ownNet μ (h * γ * much χ)) = siteLaw h (fun _ => 0) m (edgeLaw net197) :=
    weighed_is_step net197 _ _ _ _ _ fun i j => by simp only [m]; rw [load_electron]; simp; ring
  have S : 0 < ∑ f : Fin 17 × Fin 17, net197.c f.1 f.2 := by rw [sum_c]; exact Finset.sum_pos (fun i _ => net197.π_pos i) Finset.univ_nonempty
  have hp : ∀ e, 0 ≤ edgeLaw net197 e := fun e => div_nonneg (mul_nonneg (net197.π_pos _).le (net197.P_nonneg _ _)) S.le
  have hs : ∑ e, edgeLaw net197 e = 1 := by unfold edgeLaw; rw [← Finset.sum_div, div_self S.ne']
  rw [e]
  exact site_equation hh (fun _ => by norm_num) hp hs

/-! ## Both golden waves at 167 make the mass that the curvature makes -/

/-- The golden wave of the value `−x`, for `x² = x + 1`: `1` and `−1` on the places 4 and 6, `x` and `−x` on 7 and 8. -/
def goldWave (x : ℝ) (i : Fin 15) : ℝ := gold1 i + x * gold2 i

theorem goldWave_value {x : ℝ} (hx : x ^ 2 = x + 1) (i : Fin 15) : ∑ j, (brandt167 i j : ℝ) * goldWave x j = -x * goldWave x i := by
  have a : ∀ i, ∑ j, brandt167 i j * gold1 j = -gold2 i := by decide +kernel
  have b : ∀ i, ∑ j, brandt167 i j * gold2 j = -gold1 i - gold2 i := by decide +kernel
  have a' : ∑ j, (brandt167 i j : ℝ) * (gold1 j : ℝ) = -gold2 i := by exact_mod_cast a i
  have b' : ∑ j, (brandt167 i j : ℝ) * (gold2 j : ℝ) = -gold1 i - gold2 i := by exact_mod_cast b i
  have e : ∑ j, (brandt167 i j : ℝ) * goldWave x j = ∑ j, (brandt167 i j : ℝ) * (gold1 j : ℝ) + x * ∑ j, (brandt167 i j : ℝ) * (gold2 j : ℝ) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun j _ => by rw [goldWave]; ring
  rw [e, a', b', goldWave]; linear_combination (gold2 i : ℝ) * hx

/-- The golden wave's load on a road, with its mass `3 + x` taken off. -/
def goldLoad (x : ℝ) (i j : Fin 15) : ℝ := 3 * (goldWave x i - goldWave x j) ^ 2 - (3 + x) * (goldWave x i ^ 2 + goldWave x j ^ 2)

/-- **Each golden wave at 167 makes a part along `γ⁰` by itself, of the sign that the curvature makes.** Its load keeps the golden plane closed and is stronger on the middle bond than on the outer ones, by `5 − x`. So the network that it makes with any strength `t > 0` has that part below zero, as after a step of the Ricci flow (`ricci_mass`). -/
theorem golden_makes_mass {x : ℝ} (hx : x ^ 2 = x + 1) {t : ℝ} (ht : 0 < t) : goldLoad x 7 8 - goldLoad x 4 8 = 5 - x ∧ (Kept fun i j => Real.exp (-(t * goldLoad x i j))) ∧
    massShare (bond fun i j => Real.exp (-(t * goldLoad x i j))) = (Real.exp (-(t * goldLoad x 7 8)) - Real.exp (-(t * goldLoad x 4 8))) / Real.sqrt 5 ∧ massShare (bond fun i j => Real.exp (-(t * goldLoad x i j))) < 0 := by
  have w4 : goldWave x 4 = 1 := by norm_num [goldWave, show gold1 4 = 1 from rfl, show gold2 4 = 0 from rfl]
  have w7 : goldWave x 7 = x := by norm_num [goldWave, show gold1 7 = 0 from rfl, show gold2 7 = 1 from rfl]
  have w8 : goldWave x 8 = -x := by norm_num [goldWave, show gold1 8 = 0 from rfl, show gold2 8 = -1 from rfl]
  have d : goldLoad x 7 8 - goldLoad x 4 8 = 5 - x := by
    rw [goldLoad, goldLoad, w4, w7, w8]; linear_combination (5 - x) * hx
  have od : ∀ i, goldWave x (frob167 i) = -goldWave x i := fun i => by
    have a : ∀ i, gold1 (frob167 i) = -gold1 i := by decide +kernel
    have b : ∀ i, gold2 (frob167 i) = -gold2 i := by decide +kernel
    rw [goldWave, goldWave, a, b]; push_cast; ring
  have k : Kept fun i j => Real.exp (-(t * goldLoad x i j)) := ⟨fun i j => by congr 1; unfold goldLoad; ring, fun i j => by congr 1; unfold goldLoad; rw [od, od]; ring⟩
  refine ⟨d, k, kept_mass k, ?_⟩
  rw [kept_mass k]
  refine div_neg_of_neg_of_pos ?_ (by positivity)
  have x2 : x < 2 := by nlinarith
  have : Real.exp (-(t * goldLoad x 7 8)) < Real.exp (-(t * goldLoad x 4 8)) := Real.exp_lt_exp.2 (by nlinarith)
  linarith

end RH.ThesisDirac
