import Vendor.Whole.Jan01.PairWaves.Sheet
import Vendor.Whole.Jan01.PairWaves.Pair

/-!
# Kepler's two bodies as a source on the lattice: what each of its two waves gets, and how the circular wave changes hand

Tom, 2027-01-01: "Put them on it". `Rung.lean` says which waves the lattice has at the pair's tone. Here the pair's own stress is put on the links, the equation of the lattice is solved with it, and the strength of each wave is read off.

**The setting.** One pair over each unit of a layer `z = 0`, all in step, seen from straight above. What counts there is the whole stress of a pair, and that is known (`whole_stress`, from `stress_is_moment`): `−p cos 2Ωt` in the shape `+` and `−p sin 2Ωt` in the shape `×`, with `p = m₀m₁/r`. Each link gets `8π T(v, v)` at its middle (`pairLoad`), the load by length of `RH.ThesisDirac.load_by_length` for a stress without trace.

* **`pair_on_lattice`**: a field of lengths, in closed form, whose curvature by the lattice's own rule is that load on every link, and that only runs away from the layer. Nothing is approximated, at every tone `ω` with `cosh ω < 3`.
* **`above_cross`**, **`above_plus`**: from the first layer up it is two pure waves. The slanted one has `cosh ω = 2 − cos q` and the strength `16π i X/ sin q`; the straight one has `cosh ω (1 + 2 cos q) = 4 − cos q` and the strength `strengthP`. These are the two factors of `RH.WaysJoins.axis_two` (`both_free`).
* **`cross_strength`**, **`plus_strength`**: times `ω` the two strengths tend to `16π i X` and `8π i P` as the tone gets low. A length on `± x ± y` is twice the strain, so the pair gives both shapes the same, a quarter turn apart: the circular wave of Einstein's equations.
* **`gap_cube`**: at one tone the two wave numbers differ by `ω³/6` to leading order. **`turn_of_hand`**: so on the way up the `×` turns against the `+` by that angle at every layer. **`hand_length`**: the circular wave is straight, and then circular the other way round, after `3π/(4Ω³)` layers, in the limit of a wide pair; by Kepler's law `Ω³ = ((m₀ + m₁)/r³)^(3/2)`.

**What it teaches.** The pair does not choose between the two shapes. It sends both alike, as Einstein's equations say, and the lattice then parts them: it does to the pair's wave what a plate of quartz does to light.

**Triviality check.** After `cross_curv` and `plus_curv` the equation is a recurrence in `z` with a source at one layer. The content is that the lattice's rule of 29 lengths comes down to it, and that the pair's stress is the right-hand side.

**What it is not.** Here the pairs fill a layer, and only the wave straight up is seen; one pair alone, in every direction, is `one_pair_alone` in `Alone.lean`. Times are turned as everywhere in `WaysJoins`: a field goes as `e^{−ω t}` in the lattice's own time and is read as `e^{−iωt}`. Lengths are in links, so the effect is of the size of the lattice. Not a statement on the world.
-/

set_option autoImplicit false

noncomputable section

namespace RH.PairWaves

open Filter Topology RH.ThesisDirac RH.WaysJoins RH.GravityLaw RH.GravityLaw.Linearised
attribute [-instance] Classical.decEq Classical.propDecidable

/-! ## 1. The whole stress of the pair -/

/-- **The whole stress of Kepler's pair**, added up over space: `p = m₀m₁/r` times minus the cosine and the sine of twice the orbit's angle, and nothing along the axis. -/
theorem whole_stress {m : Fin 2 → ℝ} (hm : ∀ i, 0 < m i) {χ : Coord 3 → ℝ} (hχ : Shape χ) {r Ω : ℝ} (hr : 0 < r) (hk : Ω ^ 2 * r ^ 3 = m 0 + m 1) (t : ℝ) :
    slice (fun q => pairStress m χ r Ω q 1 1) t = -(m 0 * m 1 / r * Real.cos (2 * Ω * t)) ∧ slice (fun q => pairStress m χ r Ω q 2 2) t = m 0 * m 1 / r * Real.cos (2 * Ω * t) ∧
      slice (fun q => pairStress m χ r Ω q 1 2) t = -(m 0 * m 1 / r * Real.sin (2 * Ω * t)) ∧ slice (fun q => pairStress m χ r Ω q 3 3) t = 0 := by
  have hT := pair_stress hm hχ hr hk
  have e : ∀ (c : ℝ) (f : ℝ → ℝ), deriv (fun t => c * f t) = fun t => c * deriv f t := fun c f => funext fun t => deriv_const_mul_field _
  have w : ∀ i j : Fin 3, 2 * slice (fun q => pairStress m χ r Ω q i.succ j.succ) t = m 0 * m 1 / (m 0 + m 1) * r ^ 2 * deriv (deriv (double Ω i j)) t := fun i j => by
    rw [← stress_is_moment hT, pair_moment hm (scaled_shape hχ hr) hr hk, moment_double hm, e, e]
  obtain ⟨d0, d1, d2, d3, -⟩ := deriv2_double Ω t
  have z := kepler_size hm hr hk
  have w0 := w 0 0; have w1 := w 1 1; have w2 := w 0 1; have w3 := w 2 2
  rw [d0] at w0; rw [d1] at w1; rw [d2] at w2; rw [d3] at w3
  rw [show (Fin.succ 0 : Fin 4) = 1 from rfl] at w0 w2
  rw [show (Fin.succ 1 : Fin 4) = 2 from rfl] at w1 w2
  rw [show (Fin.succ 2 : Fin 4) = 3 from rfl] at w3
  rw [← z]
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

/-! ## 2. The load on the links -/

/-- One layer thick. -/
def tent (y : ℝ) : ℝ := max 0 (1 - |y|)

/-- **The load of the pairs on a link**: `8π T(v, v)` at the middle of the link, for the stress `P (xx − yy) + X (xy + yx)` in the layer `z = 0`, going as `e^{−ω t}` in the lattice's time. -/
def pairLoad (P X : ℂ) (ω : ℝ) (x v : V4) : ℂ := 8 * Real.pi * (Complex.exp (-(ω * (x 0 + v 0 / 2))) * tent (x 3 + v 3 / 2) * (P * ((v 1 : ℂ) ^ 2 - (v 2 : ℂ) ^ 2) + 2 * X * ((v 1 : ℂ) * v 2)))

/-- One at 0, and nothing elsewhere. -/
def dl (n : ℤ) : ℂ := if n = 0 then 1 else 0

theorem tent_int (n : ℤ) : ((tent n : ℝ) : ℂ) = dl n := by
  rw [tent, dl]; split_ifs with h
  · subst h; simp
  · have : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs h
    rw [max_eq_left (by linarith)]; simp

theorem tent_half (n : ℤ) : ((tent (n + 1 / 2) : ℝ) : ℂ) = 1 / 2 * (dl n + dl (n + 1)) := by
  rw [tent, dl, dl]
  rcases lt_trichotomy n (-1) with h | h | h
  · have h1 : (n : ℝ) ≤ -2 := by exact_mod_cast (by omega : n ≤ -2)
    rw [if_neg (by omega), if_neg (by omega), abs_of_neg (by linarith), max_eq_left (by linarith)]; simp
  · subst h; norm_num [abs_of_neg]
  · rcases eq_or_lt_of_le (by omega : 0 ≤ n) with h0 | h0
    · subst h0; norm_num
    · have h1 : (1 : ℝ) ≤ n := by exact_mod_cast h0
      rw [if_neg (by omega), if_neg (by omega), abs_of_pos (by linarith), max_eq_left (by linarith)]; simp

/-- The four kinds of ways. -/
theorem four_kinds : ∀ v ∈ ways, (v 0 = 0 ∧ v 3 = 0 ∧ sgX v = v 1 * v 2 ∧ v 1 ^ 2 - v 2 ^ 2 = 0 ∧ sgA v = 0 ∧ sgB v = 0) ∨ ((v 0 = 1 ∧ low (v 0) = 0 ∨ v 0 = -1 ∧ low (v 0) = -1) ∧ v 3 = 0 ∧ sgA v = v 1 ^ 2 - v 2 ^ 2 ∧ v 1 * v 2 = 0 ∧ sgX v = 0 ∧ sgB v = 0) ∨
    (v 0 = 0 ∧ (v 3 = 1 ∧ low (v 3) = 0 ∨ v 3 = -1 ∧ low (v 3) = -1) ∧ sgB v = v 1 ^ 2 - v 2 ^ 2 ∧ v 1 * v 2 = 0 ∧ sgX v = 0 ∧ sgA v = 0) ∨ (v 1 = 0 ∧ v 2 = 0 ∧ sgX v = 0 ∧ sgA v = 0 ∧ sgB v = 0) := by decide +kernel

/-- The step of time of a field that goes as `e^{−ω t}`. -/
def ebb (ω t : ℝ) : ℂ := Complex.exp (-(ω * t : ℝ))

theorem load_parts (P X : ℂ) (ω : ℝ) (x : V4) {v : V4} (hv : v ∈ ways) :
    pairLoad P X ω x v = plusSheet (fun t z => 8 * Real.pi * P * ebb ω (t + 1 / 2) * dl z) (fun t z => 4 * Real.pi * P * ebb ω t * (dl z + dl (z + 1))) x v + crossSheet (fun t z => 16 * Real.pi * X * ebb ω t * dl z) x v := by
  have c1 : ((v 1 : ℂ) ^ 2 - (v 2 : ℂ) ^ 2) = ((v 1 ^ 2 - v 2 ^ 2 : ℤ) : ℂ) := by push_cast; ring
  have c2 : (v 1 : ℂ) * v 2 = ((v 1 * v 2 : ℤ) : ℂ) := by push_cast; ring
  rw [pairLoad, plusSheet, crossSheet, c1, c2]
  rcases four_kinds v hv with ⟨h0, h3, hX, h12, hA, hB⟩ | ⟨h0, h3, hA, h12, hX, hB⟩ | ⟨h0, h3, hB, h12, hX, hA⟩ | ⟨h1, h2, hX, hA, hB⟩
  · rw [h12, hX, hA, hB, h0, h3]
    have t0 := tent_int (x 3)
    simp only [Int.cast_zero, zero_div, add_zero, t0, ebb]; push_cast; ring
  · rw [h12, hA, hX, hB, h3]
    have t0 := tent_int (x 3)
    have e : ((x 0 : ℂ) + (v 0 : ℂ) / 2) = (((x 0 + low (v 0) : ℤ) : ℂ) + 1 / 2) := by rcases h0 with ⟨a, b⟩ | ⟨a, b⟩ <;> rw [b, a] <;> push_cast <;> ring
    simp only [Int.cast_zero, zero_div, add_zero, t0, ebb, e]; push_cast; ring
  · rw [h12, hB, hX, hA, h0]
    have e : ((x 3 : ℝ) + (v 3 : ℝ) / 2) = (((x 3 + low (v 3) : ℤ) : ℝ) + 1 / 2) := by rcases h3 with ⟨a, b⟩ | ⟨a, b⟩ <;> rw [b, a] <;> push_cast <;> ring
    rw [e, tent_half]
    simp only [Int.cast_zero, zero_div, add_zero, ebb]; push_cast; ring
  · rw [hX, hA, hB, h1, h2]; simp

/-! ## 3. Waves that run away from a layer -/

/-- A wave that runs away from the layer `z = 0` on both sides. -/
def away1 (q : ℝ) (z : ℤ) : ℂ := Complex.exp (q * |(z : ℝ)| * Complex.I)

theorem away1_zero (q : ℝ) : away1 q 0 = 1 := by simp [away1]

theorem away1_step (q : ℝ) {n : ℕ} : away1 q (n + 1) = away1 q n * Complex.exp (q * Complex.I) ∧ away1 q (-(n + 1)) = away1 q n * Complex.exp (q * Complex.I) := by
  have a : |((n : ℤ) + 1 : ℝ)| = n + 1 := by rw [Int.cast_natCast]; exact abs_of_nonneg (by positivity)
  have b : |(-((n : ℤ) + 1) : ℝ)| = n + 1 := by rw [abs_neg, a]
  have c : |((n : ℤ) : ℝ)| = n := by rw [Int.cast_natCast]; exact abs_of_nonneg (by positivity)
  constructor
  · rw [away1, away1, ← Complex.exp_add]; push_cast at a c ⊢; rw [a, c]; congr 1; push_cast; ring
  · rw [away1, away1, ← Complex.exp_add]; push_cast at b c ⊢; rw [b, c]; congr 1; push_cast; ring

theorem away1_neg (q : ℝ) (z : ℤ) : away1 q (-z) = away1 q z := by simp [away1]

theorem two_cos (q : ℝ) : Complex.exp (q * Complex.I) + Complex.exp (-(q * Complex.I)) = 2 * (Real.cos q : ℂ) := by
  rw [Complex.ofReal_cos, Complex.cos]; push_cast; ring_nf

theorem exp_cos_sin (q : ℝ) : Complex.exp (q * Complex.I) = (Real.cos q : ℂ) + (Real.sin q : ℂ) * Complex.I := by
  rw [Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]

/-- **The one equation of such a wave**: it goes on as a wave at every layer but the first, and there it has a source. -/
theorem away1_next (q : ℝ) (z : ℤ) : away1 q (z + 1) + away1 q (z - 1) = 2 * (Real.cos q : ℂ) * away1 q z + 2 * (Real.sin q : ℂ) * Complex.I * dl z := by
  have pos : ∀ n : ℕ, away1 q ((n : ℤ) + 1 + 1) + away1 q ((n : ℤ) + 1 - 1) = 2 * (Real.cos q : ℂ) * away1 q ((n : ℤ) + 1) := fun n => by
    have h1 := (away1_step q (n := n)).1
    have h2 := (away1_step q (n := n + 1)).1
    push_cast at h2
    rw [h2, h1, add_sub_cancel_right, ← two_cos]
    have : Complex.exp (q * Complex.I) * Complex.exp (-(q * Complex.I)) = 1 := by rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
    linear_combination (-away1 q n) * this
  rcases lt_trichotomy z 0 with h | h | h
  · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ -z - 1)
    have e : z = -((n : ℤ) + 1) := by omega
    have p := pos n
    rw [dl, if_neg h.ne, mul_zero, add_zero, e, show -((n : ℤ) + 1) + 1 = -((n : ℤ) + 1 - 1) by ring, show -((n : ℤ) + 1) - 1 = -((n : ℤ) + 1 + 1) by ring, away1_neg, away1_neg, away1_neg, ← p]; ring
  · subst h
    have h1 := (away1_step q (n := 0)).1
    have h2 := (away1_step q (n := 0)).2
    simp only [Nat.cast_zero, zero_add, away1_zero, one_mul] at h1 h2
    rw [zero_add, zero_sub, h1, h2, away1_zero, dl, if_pos rfl, exp_cos_sin]; ring
  · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ z - 1)
    have e : z = (n : ℤ) + 1 := by omega
    rw [dl, if_neg h.ne', mul_zero, add_zero, e]; exact pos n

theorem ebb_step (ω t : ℝ) : ebb ω (t + 1) + ebb ω (t - 1) = 2 * (Real.cosh ω : ℂ) * ebb ω t := by
  have a : ebb ω (t + 1) = ebb ω t * Complex.exp (-(ω : ℂ)) := by rw [ebb, ebb, ← Complex.exp_add]; congr 1; push_cast; ring
  have b : ebb ω (t - 1) = ebb ω t * Complex.exp (ω : ℂ) := by rw [ebb, ebb, ← Complex.exp_add]; congr 1; push_cast; ring
  rw [a, b, Complex.ofReal_cosh, Complex.cosh]; ring

theorem ebb_half (ω t : ℝ) : ebb ω (t + 1 / 2) + ebb ω (t - 1 / 2) = 2 * (Real.cosh (ω / 2) : ℂ) * ebb ω t := by
  have a : ebb ω (t + 1 / 2) = ebb ω t * Complex.exp (-((ω / 2 : ℝ) : ℂ)) := by rw [ebb, ebb, ← Complex.exp_add]; congr 1; push_cast; ring
  have b : ebb ω (t - 1 / 2) = ebb ω t * Complex.exp ((ω / 2 : ℝ) : ℂ) := by rw [ebb, ebb, ← Complex.exp_add]; congr 1; push_cast; ring
  rw [a, b, Complex.ofReal_cosh, Complex.cosh]; ring

/-! ## 4. The two wave numbers -/

/-- The wave number of the slanted shape at the tone `ω`: `cos q = 2 − cosh ω`. -/
def waveX (ω : ℝ) : ℝ := Real.arccos (2 - Real.cosh ω)

/-- The wave number of the straight shape: `cos q = (4 − cosh ω)/(1 + 2 cosh ω)`. -/
def waveP (ω : ℝ) : ℝ := Real.arccos ((4 - Real.cosh ω) / (1 + 2 * Real.cosh ω))

section numbers
variable {ω : ℝ}

theorem cos_waveX (h3 : Real.cosh ω < 3) : Real.cos (waveX ω) = 2 - Real.cosh ω := Real.cos_arccos (by linarith) (by linarith [Real.one_le_cosh ω])

theorem cos_waveP (ω : ℝ) : Real.cos (waveP ω) = (4 - Real.cosh ω) / (1 + 2 * Real.cosh ω) := by
  have h1 := Real.one_le_cosh ω
  exact Real.cos_arccos (by rw [le_div_iff₀ (by linarith)]; linarith) (by rw [div_le_iff₀ (by linarith)]; linarith)

theorem sin_waveX_sq (h3 : Real.cosh ω < 3) : Real.sin (waveX ω) ^ 2 = (Real.cosh ω - 1) * (3 - Real.cosh ω) := by
  rw [Real.sin_sq, cos_waveX h3]; ring

theorem sin_waveP_sq (ω : ℝ) : Real.sin (waveP ω) ^ 2 = 3 * (Real.cosh ω - 1) * (5 + Real.cosh ω) / (1 + 2 * Real.cosh ω) ^ 2 := by
  have h1 := Real.one_le_cosh ω
  have : 1 + 2 * Real.cosh ω ≠ 0 := by linarith
  rw [Real.sin_sq, cos_waveP]; field_simp; ring

theorem sin_waveX_pos (h0 : 0 < ω) (h3 : Real.cosh ω < 3) : 0 < Real.sin (waveX ω) := by
  have h1 : 1 < Real.cosh ω := Real.one_lt_cosh.2 h0.ne'
  refine lt_of_le_of_ne (Real.sin_arccos _ ▸ Real.sqrt_nonneg _) fun e => ?_
  have := sin_waveX_sq h3
  rw [← e] at this; nlinarith

theorem sin_waveP_pos (h0 : 0 < ω) : 0 < Real.sin (waveP ω) := by
  have h1 : 1 < Real.cosh ω := Real.one_lt_cosh.2 h0.ne'
  refine lt_of_le_of_ne (Real.sin_arccos _ ▸ Real.sqrt_nonneg _) fun e => ?_
  have := sin_waveP_sq ω
  rw [← e] at this
  have p : 0 < 3 * (Real.cosh ω - 1) * (5 + Real.cosh ω) / (1 + 2 * Real.cosh ω) ^ 2 := by
    have : 0 < Real.cosh ω - 1 := by linarith
    positivity
  rw [← this] at p; norm_num at p

/-- **They are the two free waves of the lattice along the axis**: `RH.WaysJoins.disp` is 0 at both. -/
theorem both_free (h3 : Real.cosh ω < 3) : disp ω ![0, 0, waveX ω] = 0 ∧ disp ω ![0, 0, waveP ω] = 0 := by
  have e : ∀ q, disp ω ![0, 0, q] = (Real.cosh ω - (2 - Real.cos q)) * (Real.cosh ω * (1 + 2 * Real.cos q) - (4 - Real.cos q)) := fun q => by
    simp only [disp, cro, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Real.cos_zero]; ring
  have h1 := Real.one_le_cosh ω
  have : 1 + 2 * Real.cosh ω ≠ 0 := by linarith
  constructor
  · rw [e, cos_waveX h3]; ring
  · rw [e, cos_waveP]; field_simp; ring

end numbers

/-! ## 5. The solution -/

/-- **The strength of the slanted wave.** -/
def strengthX (X : ℂ) (ω : ℝ) : ℂ := 16 * Real.pi * X * Complex.I / Real.sin (waveX ω)

/-- **The strength of the straight wave.** -/
def strengthP (P : ℂ) (ω : ℝ) : ℂ := 2 * Real.pi * P * (5 + Real.cosh ω + 3 * Real.cosh (ω / 2) * (1 + Real.cos (waveP ω)) : ℝ) * Complex.I / ((1 + 2 * Real.cosh ω) * Real.sin (waveP ω) : ℝ)

/-- What stays in the layer itself. -/
def stay (P : ℂ) (ω : ℝ) : ℂ := -(6 * Real.pi * P * (Real.cosh (ω / 2) / (1 + 2 * Real.cosh ω) : ℝ))

/-- The straight shape on the links in time. -/
def upA (P : ℂ) (ω : ℝ) (z : ℤ) : ℂ := strengthP P ω * away1 (waveP ω) z + stay P ω * dl z

/-- The straight shape on the links in height. -/
def upB (P : ℂ) (ω : ℝ) (z : ℤ) : ℂ := (3 * (Real.cosh (ω / 2) : ℂ) * (upA P ω z + upA P ω (z + 1)) + 4 * Real.pi * P * (dl z + dl (z + 1))) / (5 + (Real.cosh ω : ℂ))

/-- **The field of the pairs on the lattice.** -/
def pairField (P X : ℂ) (ω : ℝ) (x v : V4) : ℂ :=
  plusSheet (fun t z => ebb ω (t + 1 / 2) * upA P ω z) (fun t z => ebb ω t * upB P ω z) x v + crossSheet (fun t z => ebb ω t * (strengthX X ω * away1 (waveX ω) z)) x v

section solution
variable {ω : ℝ}

theorem cross_eq (X : ℂ) (h0 : 0 < ω) (h3 : Real.cosh ω < 3) (t z : ℤ) :
    2 * (ebb ω t * (strengthX X ω * away1 (waveX ω) z)) - 1 / 2 * (ebb ω ((t + 1 : ℤ) : ℝ) * (strengthX X ω * away1 (waveX ω) z) + ebb ω ((t - 1 : ℤ) : ℝ) * (strengthX X ω * away1 (waveX ω) z) + ebb ω t * (strengthX X ω * away1 (waveX ω) (z + 1)) + ebb ω t * (strengthX X ω * away1 (waveX ω) (z - 1))) =
      16 * Real.pi * X * ebb ω t * dl z := by
  have s0 : (Real.sin (waveX ω) : ℂ) ≠ 0 := by exact_mod_cast (sin_waveX_pos h0 h3).ne'
  have n := away1_next (waveX ω) z
  have c : (Real.cos (waveX ω) : ℂ) = 2 - (Real.cosh ω : ℂ) := by rw [cos_waveX h3]; push_cast; ring
  rw [c] at n
  have s := ebb_step ω t
  have i2 : Complex.I ^ 2 = -1 := Complex.I_sq
  have sx : strengthX X ω * (Real.sin (waveX ω) : ℂ) = 16 * Real.pi * X * Complex.I := by rw [strengthX, div_mul_cancel₀ _ s0]
  push_cast
  linear_combination (-(1 / 2) * strengthX X ω * away1 (waveX ω) z) * s - (1 / 2 * ebb ω t * strengthX X ω) * n - (ebb ω t * Complex.I * dl z) * sx - (16 * Real.pi * X * ebb ω t * dl z) * i2

theorem plus_eq_b (P : ℂ) (t z : ℤ) :
    5 * (ebb ω t * upB P ω z) + 1 / 2 * (ebb ω ((t + 1 : ℤ) : ℝ) * upB P ω z + ebb ω ((t - 1 : ℤ) : ℝ) * upB P ω z) - 3 / 2 * (ebb ω (((t - 1 : ℤ) : ℝ) + 1 / 2) * upA P ω z + ebb ω (((t - 1 : ℤ) : ℝ) + 1 / 2) * upA P ω (z + 1) + ebb ω (t + 1 / 2) * upA P ω z + ebb ω (t + 1 / 2) * upA P ω (z + 1)) =
      4 * Real.pi * P * ebb ω t * (dl z + dl (z + 1)) := by
  have h1 := Real.one_le_cosh ω
  have d0 : 5 + (Real.cosh ω : ℂ) ≠ 0 := by exact_mod_cast (by linarith : 5 + Real.cosh ω ≠ 0)
  have s := ebb_step ω t
  have k := ebb_half ω t
  have b : upB P ω z * (5 + (Real.cosh ω : ℂ)) = 3 * (Real.cosh (ω / 2) : ℂ) * (upA P ω z + upA P ω (z + 1)) + 4 * Real.pi * P * (dl z + dl (z + 1)) := div_mul_cancel₀ _ d0
  have e : (((t - 1 : ℤ) : ℝ) + 1 / 2) = (t : ℝ) - 1 / 2 := by push_cast; ring
  rw [e]; push_cast
  linear_combination (1 / 2 * upB P ω z) * s - (3 / 2 * (upA P ω z + upA P ω (z + 1))) * k + ebb ω t * b

theorem plus_eq_a (P : ℂ) (h0 : 0 < ω) (t z : ℤ) :
    5 * (ebb ω (t + 1 / 2) * upA P ω z) + 1 / 2 * (ebb ω (t + 1 / 2) * upA P ω (z + 1) + ebb ω (t + 1 / 2) * upA P ω (z - 1)) - 3 / 2 * (ebb ω t * upB P ω (z - 1) + ebb ω t * upB P ω z + ebb ω ((t + 1 : ℤ) : ℝ) * upB P ω (z - 1) + ebb ω ((t + 1 : ℤ) : ℝ) * upB P ω z) =
      8 * Real.pi * P * ebb ω (t + 1 / 2) * dl z := by
  have h1 := Real.one_le_cosh ω
  have d0 : 5 + (Real.cosh ω : ℂ) ≠ 0 := by exact_mod_cast (by linarith : 5 + Real.cosh ω ≠ 0)
  have f0 : 1 + 2 * (Real.cosh ω : ℂ) ≠ 0 := by exact_mod_cast (by linarith : 1 + 2 * Real.cosh ω ≠ 0)
  have s0 : (Real.sin (waveP ω) : ℂ) ≠ 0 := by exact_mod_cast (sin_waveP_pos h0).ne'
  have k := ebb_half ω (t + 1 / 2)
  rw [show (t : ℝ) + 1 / 2 + 1 / 2 = ((t + 1 : ℤ) : ℝ) by push_cast; ring, show (t : ℝ) + 1 / 2 - 1 / 2 = (t : ℝ) by ring] at k
  have kk : 2 * (Real.cosh (ω / 2) : ℂ) ^ 2 = 1 + (Real.cosh ω : ℂ) := by
    have : 2 * Real.cosh (ω / 2) ^ 2 = 1 + Real.cosh ω := by
      have := Real.cosh_two_mul (ω / 2); have q := Real.cosh_sq (ω / 2)
      rw [show 2 * (ω / 2) = ω by ring] at this; linarith
    exact_mod_cast this
  have b : ∀ z, upB P ω z * (5 + (Real.cosh ω : ℂ)) = 3 * (Real.cosh (ω / 2) : ℂ) * (upA P ω z + upA P ω (z + 1)) + 4 * Real.pi * P * (dl z + dl (z + 1)) := fun z => div_mul_cancel₀ _ d0
  have b0 := b z
  have b1 := b (z - 1)
  rw [sub_add_cancel] at b1
  have c : (Real.cos (waveP ω) : ℂ) * (1 + 2 * (Real.cosh ω : ℂ)) = 4 - (Real.cosh ω : ℂ) := by
    have h : Real.cos (waveP ω) * (1 + 2 * Real.cosh ω) = 4 - Real.cosh ω := by rw [cos_waveP, div_mul_cancel₀ _ (by linarith)]
    have := congrArg (fun x : ℝ => (x : ℂ)) h
    simpa only [Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_ofNat] using this
  have n := away1_next (waveP ω) z
  have i2 : Complex.I ^ 2 = -1 := Complex.I_sq
  have sp : strengthP P ω * ((1 + 2 * (Real.cosh ω : ℂ)) * (Real.sin (waveP ω) : ℂ)) = 2 * Real.pi * P * (5 + (Real.cosh ω : ℂ) + 3 * (Real.cosh (ω / 2) : ℂ) * (1 + (Real.cos (waveP ω) : ℂ))) * Complex.I := by
    rw [strengthP]; simp only [Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_ofNat]; exact div_mul_cancel₀ _ (mul_ne_zero f0 s0)
  have st : stay P ω * (1 + 2 * (Real.cosh ω : ℂ)) = -(6 * Real.pi * P * (Real.cosh (ω / 2) : ℂ)) := by
    rw [stay]; simp only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_ofNat]; field_simp
  -- the recurrence of the links in time
  have key : (5 + (Real.cosh ω : ℂ)) * (5 * upA P ω z + 1 / 2 * (upA P ω (z + 1) + upA P ω (z - 1))) - 3 * (Real.cosh (ω / 2) : ℂ) * ((upB P ω (z - 1) + upB P ω z) * (5 + (Real.cosh ω : ℂ))) = (5 + (Real.cosh ω : ℂ)) * (8 * Real.pi * P * dl z) := by
    have mine : (5 + (Real.cosh ω : ℂ)) * (5 * upA P ω z + 1 / 2 * (upA P ω (z + 1) + upA P ω (z - 1))) - 3 * (Real.cosh (ω / 2) : ℂ) * ((upB P ω (z - 1) + upB P ω z) * (5 + (Real.cosh ω : ℂ))) =
        (16 - 4 * (Real.cosh ω : ℂ)) * upA P ω z - 2 * (1 + 2 * (Real.cosh ω : ℂ)) * (upA P ω (z + 1) + upA P ω (z - 1)) - 12 * Real.pi * P * (Real.cosh (ω / 2) : ℂ) * (2 * dl z + dl (z + 1) + dl (z - 1)) := by
      linear_combination (-3 * (Real.cosh (ω / 2) : ℂ)) * (b0 + b1) - (9 / 2 * (2 * upA P ω z + upA P ω (z + 1) + upA P ω (z - 1))) * kk
    rw [mine]; simp only [upA]
    linear_combination (-2 * strengthP P ω * (1 + 2 * (Real.cosh ω : ℂ))) * n - (4 * strengthP P ω * away1 (waveP ω) z) * c - (4 * Complex.I * dl z) * sp - (8 * Real.pi * P * (5 + (Real.cosh ω : ℂ) + 3 * (Real.cosh (ω / 2) : ℂ) * (1 + (Real.cos (waveP ω) : ℂ))) * dl z) * i2
      - (2 * (dl (z + 1) + dl (z - 1)) - 4 * (Real.cos (waveP ω) : ℂ) * dl z) * st - (4 * stay P ω * dl z) * c
  have fin : 5 * upA P ω z + 1 / 2 * (upA P ω (z + 1) + upA P ω (z - 1)) - 3 * (Real.cosh (ω / 2) : ℂ) * (upB P ω (z - 1) + upB P ω z) = 8 * Real.pi * P * dl z := by
    apply mul_left_cancel₀ d0; linear_combination key
  linear_combination ebb ω (t + 1 / 2) * fin - (3 / 2 * (upB P ω (z - 1) + upB P ω z)) * k

/-- **Kepler's pairs on the lattice.** The field `pairField` is the same for a link from either end, and its curvature by the lattice's own rule is the load of the pairs, on every link. -/
theorem pair_on_lattice (P X : ℂ) (h0 : 0 < ω) (h3 : Real.cosh ω < 3) : BothWays (pairField P X ω) ∧ ∀ x, ∀ v ∈ ways, curvC (pairField P X ω) x v = pairLoad P X ω x v := by
  refine ⟨fun x v hv => ?_, fun x v hv => ?_⟩
  · rw [pairField, pairField, plusSheet_back _ _ x v hv, crossSheet_back _ x v hv]
  · have e : curvC (pairField P X ω) x v = curvC (plusSheet (fun t z => ebb ω (t + 1 / 2) * upA P ω z) (fun t z => ebb ω t * upB P ω z)) x v + curvC (crossSheet (fun t z => ebb ω t * (strengthX X ω * away1 (waveX ω) z))) x v := curvC_add _ _ x v
    rw [e, plus_curv _ _ x hv, cross_curv _ x hv, load_parts P X ω x hv]
    congr 1
    · simp only [plusSheet]
      rw [plus_eq_a P h0, plus_eq_b P]
    · simp only [crossSheet]
      rw [cross_eq X h0 h3]

/-- **Above the layer the slanted shape is one pure wave.** -/
theorem above_cross (P X : ℂ) (x : V4) (hz : 0 ≤ x 3) : pairField P X ω x ![0, 1, 1, 0] = ebb ω (x 0) * (strengthX X ω * Complex.exp (waveX ω * x 3 * Complex.I)) := by
  have a : |(x 3 : ℝ)| = x 3 := abs_of_nonneg (by exact_mod_cast hz)
  have sA : sgA ![0, 1, 1, 0] = 0 := by decide
  have sB : sgB ![0, 1, 1, 0] = 0 := by decide
  have sX : sgX ![0, 1, 1, 0] = 1 := by decide
  rw [pairField, plusSheet, crossSheet, sA, sB, sX, away1, a]; push_cast; ring

/-- **Above the layer the straight shape is one pure wave.** -/
theorem above_plus (P X : ℂ) (x : V4) (hz : 1 ≤ x 3) : pairField P X ω x ![1, 1, 0, 0] = ebb ω (x 0 + 1 / 2) * (strengthP P ω * Complex.exp (waveP ω * x 3 * Complex.I)) := by
  have a : |(x 3 : ℝ)| = x 3 := abs_of_nonneg (by exact_mod_cast (by omega : 0 ≤ x 3))
  have sA : sgA ![1, 1, 0, 0] = 1 := by decide
  have sB : sgB ![1, 1, 0, 0] = 0 := by decide
  have sX : sgX ![1, 1, 0, 0] = 0 := by decide
  have l : low ((![1, 1, 0, 0] : V4) 0) = 0 := by decide
  rw [pairField, plusSheet, crossSheet, sA, sB, sX, l, upA, away1, a, dl, if_neg (by omega)]; push_cast; ring_nf

end solution

/-! ## 6. Low tones -/

theorem cosh_low : Tendsto (fun ω : ℝ => (Real.cosh ω - 1) / ω ^ 2) (𝓝[>] 0) (𝓝 (1 / 2)) := by
  have h1 : Tendsto (fun x : ℝ => Real.sinh x / x) (𝓝[≠] 0) (𝓝 1) := by
    have := (Real.hasDerivAt_sinh 0).tendsto_slope_zero
    simp only [zero_add, Real.sinh_zero, sub_zero, Real.cosh_zero, smul_eq_mul] at this
    exact this.congr fun x => by rw [inv_mul_eq_div]
  have h2 : Tendsto (fun ω : ℝ => ω / 2) (𝓝[>] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Tendsto (fun ω : ℝ => ω / 2) (𝓝 0) (𝓝 (0 / 2)) := tendsto_id.div_const 2
      rw [zero_div] at this; exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with ω hω; exact (half_pos hω).ne'
  have h3 := ((h1.comp h2).pow 2).const_mul (1 / 2)
  rw [one_pow, mul_one] at h3
  refine h3.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ω hω
  have hω : 0 < ω := hω
  have c := Real.cosh_two_mul (ω / 2); have q := Real.cosh_sq (ω / 2)
  rw [show 2 * (ω / 2) = ω by ring] at c
  have : Real.cosh ω - 1 = 2 * Real.sinh (ω / 2) ^ 2 := by linarith
  simp only [Function.comp]; rw [this]; field_simp

theorem cosh_to_one : Tendsto Real.cosh (𝓝[>] 0) (𝓝 1) := by
  have := Real.continuous_cosh.tendsto 0; rw [Real.cosh_zero] at this; exact this.mono_left nhdsWithin_le_nhds

theorem low_enough : ∀ᶠ ω : ℝ in 𝓝[>] 0, 0 < ω ∧ Real.cosh ω < 3 := by
  filter_upwards [self_mem_nhdsWithin, cosh_to_one.eventually (Iio_mem_nhds (by norm_num : (1 : ℝ) < 3))] with ω a b using ⟨a, b⟩

theorem root_limit {f : ℝ → ℝ} (h0 : ∀ᶠ ω in 𝓝[>] (0 : ℝ), 0 ≤ f ω) (h : Tendsto (fun ω => f ω ^ 2 / ω ^ 2) (𝓝[>] 0) (𝓝 1)) : Tendsto (fun ω => f ω / ω) (𝓝[>] 0) (𝓝 1) := by
  have s := (Real.continuous_sqrt.tendsto 1).comp h
  rw [Real.sqrt_one] at s
  refine s.congr' ?_
  filter_upwards [h0, self_mem_nhdsWithin] with ω a b
  have b : 0 < ω := b
  simp only [Function.comp]; rw [← div_pow, Real.sqrt_sq (div_nonneg a b.le)]

theorem sinX_low : Tendsto (fun ω => Real.sin (waveX ω) / ω) (𝓝[>] 0) (𝓝 1) := by
  refine root_limit (low_enough.mono fun ω h => (sin_waveX_pos h.1 h.2).le) ?_
  have l := cosh_low.mul (cosh_to_one.const_sub 3)
  norm_num at l
  refine l.congr' ?_
  filter_upwards [low_enough] with ω h
  rw [sin_waveX_sq h.2]; ring

theorem sinP_low : Tendsto (fun ω => Real.sin (waveP ω) / ω) (𝓝[>] 0) (𝓝 1) := by
  refine root_limit (low_enough.mono fun ω h => (sin_waveP_pos h.1).le) ?_
  have d := ((cosh_to_one.const_mul 2).const_add 1).pow 2
  have l := ((cosh_low.const_mul 3).mul (cosh_to_one.const_add 5)).div d (by norm_num)
  norm_num at l
  refine l.congr' (.of_forall fun ω => ?_)
  simp only [Pi.div_apply]
  rw [sin_waveP_sq]; ring

theorem ofReal_lim {f : ℝ → ℝ} {a : ℝ} (h : Tendsto f (𝓝[>] 0) (𝓝 a)) : Tendsto (fun ω => (f ω : ℂ)) (𝓝[>] 0) (𝓝 (a : ℂ)) := (Complex.continuous_ofReal.tendsto a).comp h

/-- **What the slanted wave gets from a low tone**: `16π i X / ω`. -/
theorem cross_strength (X : ℂ) : Tendsto (fun ω : ℝ => (ω : ℂ) * strengthX X ω) (𝓝[>] 0) (𝓝 (16 * Real.pi * X * Complex.I)) := by
  have l := (ofReal_lim sinX_low).inv₀ (by norm_num)
  have := l.const_mul (16 * (Real.pi : ℂ) * X * Complex.I)
  rw [Complex.ofReal_one, inv_one, mul_one] at this
  refine this.congr' ?_
  filter_upwards [low_enough] with ω h
  have a : (ω : ℂ) ≠ 0 := by exact_mod_cast h.1.ne'
  have b : (Real.sin (waveX ω) : ℂ) ≠ 0 := by exact_mod_cast (sin_waveX_pos h.1 h.2).ne'
  rw [strengthX]; push_cast at b ⊢; field_simp

/-- **What the straight wave gets from a low tone**: `8π i P / ω`. A length on `± x ± y` is twice the strain, so the two shapes get the same. -/
theorem plus_strength (P : ℂ) : Tendsto (fun ω : ℝ => (ω : ℂ) * strengthP P ω) (𝓝[>] 0) (𝓝 (8 * Real.pi * P * Complex.I)) := by
  have half : Tendsto (fun ω : ℝ => Real.cosh (ω / 2)) (𝓝[>] 0) (𝓝 1) := by
    have : Tendsto (fun ω : ℝ => Real.cosh (ω / 2)) (𝓝 0) (𝓝 (Real.cosh (0 / 2))) := (Real.continuous_cosh.comp (continuous_id.div_const 2)).tendsto 0
    rw [zero_div, Real.cosh_zero] at this; exact this.mono_left nhdsWithin_le_nhds
  have d := (cosh_to_one.const_mul 2).const_add 1
  have c : Tendsto (fun ω => Real.cos (waveP ω)) (𝓝[>] 0) (𝓝 1) := by
    have := (cosh_to_one.const_sub 4).div d (by norm_num)
    norm_num at this
    exact this.congr fun ω => by rw [Pi.div_apply, cos_waveP]
  have n := (cosh_to_one.const_add 5).add ((half.const_mul 3).mul (c.const_add 1))
  have l := (n.div d (by norm_num)).div sinP_low one_ne_zero
  norm_num at l
  have := (ofReal_lim l).const_mul (2 * (Real.pi : ℂ) * P * Complex.I)
  rw [show 2 * (Real.pi : ℂ) * P * Complex.I * ((4 : ℝ) : ℂ) = 8 * Real.pi * P * Complex.I by push_cast; ring] at this
  refine this.congr' ?_
  filter_upwards [low_enough] with ω h
  have a : (ω : ℂ) ≠ 0 := by exact_mod_cast h.1.ne'
  have b : (Real.sin (waveP ω) : ℂ) ≠ 0 := by exact_mod_cast (sin_waveP_pos h.1).ne'
  have f0 : 1 + 2 * (Real.cosh ω : ℂ) ≠ 0 := by exact_mod_cast (by linarith [Real.one_le_cosh ω] : 1 + 2 * Real.cosh ω ≠ 0)
  simp only [Pi.div_apply]
  rw [strengthP]; push_cast at b f0 ⊢; field_simp

/-! ## 7. The circular wave changes hand -/

/-- By how much the two wave numbers differ at one tone: the angle by which `×` turns against `+` at each layer. -/
def gap2 (ω : ℝ) : ℝ := waveX ω - waveP ω

theorem small_angle {u : ℝ → ℝ} {n : ℕ} {L : ℝ} (h0 : Tendsto u (𝓝[>] 0) (𝓝 0)) (h : Tendsto (fun ω => Real.sin (u ω) / ω ^ n) (𝓝[>] 0) (𝓝 L)) : Tendsto (fun ω => u ω / ω ^ n) (𝓝[>] 0) (𝓝 L) := by
  have s : Tendsto (fun ω => Real.sinc (u ω)) (𝓝[>] 0) (𝓝 1) := by
    have := (Real.continuous_sinc.tendsto 0).comp h0; rwa [Real.sinc_zero] at this
  have d := h.div s one_ne_zero
  rw [div_one] at d
  refine d.congr' ?_
  filter_upwards [s.eventually (Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1))] with ω hω
  have hω : 0 < Real.sinc (u ω) := hω
  have e : Real.sin (u ω) = u ω * Real.sinc (u ω) := by
    by_cases z : u ω = 0
    · rw [z]; simp
    · rw [Real.sinc_of_ne_zero z]; field_simp
  simp only [Pi.div_apply]; rw [e]; field_simp

theorem waveX_zero : Tendsto waveX (𝓝[>] 0) (𝓝 0) := by
  have := (Real.continuous_arccos.tendsto _).comp (cosh_to_one.const_sub 2)
  norm_num at this; exact this

theorem waveP_zero : Tendsto waveP (𝓝[>] 0) (𝓝 0) := by
  have d := (cosh_to_one.const_mul 2).const_add 1
  have := (Real.continuous_arccos.tendsto _).comp ((cosh_to_one.const_sub 4).div d (by norm_num))
  norm_num at this; exact this

/-- **At one tone the two wave numbers differ by `ω³/6`**, to leading order. -/
theorem gap_cube : Tendsto (fun ω => gap2 ω / ω ^ 3) (𝓝[>] 0) (𝓝 (1 / 6)) := by
  have qX : Tendsto (fun ω => waveX ω / ω) (𝓝[>] 0) (𝓝 1) := by simpa using small_angle (n := 1) waveX_zero (by simpa using sinX_low)
  have qP : Tendsto (fun ω => waveP ω / ω) (𝓝[>] 0) (𝓝 1) := by simpa using small_angle (n := 1) waveP_zero (by simpa using sinP_low)
  have mid0 : Tendsto (fun ω => (waveX ω + waveP ω) / 2) (𝓝[>] 0) (𝓝 0) := by simpa using (waveX_zero.add waveP_zero).div_const 2
  have gap0 : Tendsto (fun ω => (waveX ω - waveP ω) / 2) (𝓝[>] 0) (𝓝 0) := by simpa using (waveX_zero.sub waveP_zero).div_const 2
  have mid : Tendsto (fun ω => Real.sin ((waveX ω + waveP ω) / 2) / ω) (𝓝[>] 0) (𝓝 1) := by
    have s : Tendsto (fun ω => Real.sinc ((waveX ω + waveP ω) / 2)) (𝓝[>] 0) (𝓝 1) := by
      have := (Real.continuous_sinc.tendsto 0).comp mid0; rwa [Real.sinc_zero] at this
    have m := ((qX.add qP).div_const 2).mul s
    norm_num at m
    refine m.congr fun ω => ?_
    by_cases z : (waveX ω + waveP ω) / 2 = 0
    · have : waveX ω + waveP ω = 0 := by linarith
      rw [z, Real.sin_zero, zero_div, ← add_div, this]; simp
    · have z' : waveX ω + waveP ω ≠ 0 := fun h => z (by rw [h, zero_div])
      rw [Real.sinc_of_ne_zero z]; field_simp
  have d := (cosh_to_one.const_mul 2).const_add 1
  have top := ((cosh_low.pow 2).div d (by norm_num)).div mid one_ne_zero
  norm_num at top
  have g : Tendsto (fun ω => (waveX ω - waveP ω) / 2 / ω ^ 3) (𝓝[>] 0) (𝓝 (1 / 12)) := by
    refine small_angle gap0 (top.congr' ?_)
    filter_upwards [low_enough, mid.eventually (Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1))] with ω h hm
    have hm : 0 < Real.sin ((waveX ω + waveP ω) / 2) / ω := hm
    have s0 : 0 < Real.sin ((waveX ω + waveP ω) / 2) := by have := mul_pos hm h.1; rwa [div_mul_cancel₀ _ h.1.ne'] at this
    have f0 : 1 + 2 * Real.cosh ω ≠ 0 := by linarith [Real.one_le_cosh ω]
    have c := Real.cos_sub_cos (waveP ω) (waveX ω)
    rw [cos_waveX h.2, cos_waveP] at c
    have e : (waveP ω - waveX ω) / 2 = -((waveX ω - waveP ω) / 2) := by ring
    rw [e, Real.sin_neg, add_comm (waveP ω)] at c
    have c' : Real.sin ((waveX ω + waveP ω) / 2) * Real.sin ((waveX ω - waveP ω) / 2) = (Real.cosh ω - 1) ^ 2 / (1 + 2 * Real.cosh ω) := by
      have : (4 - Real.cosh ω) / (1 + 2 * Real.cosh ω) - (2 - Real.cosh ω) = 2 * ((Real.cosh ω - 1) ^ 2 / (1 + 2 * Real.cosh ω)) := by field_simp; ring
      linarith
    simp only [Pi.div_apply]
    have hω := h.1.ne'
    have s1 := s0.ne'
    rw [div_pow, div_div_eq_mul_div, eq_div_iff (pow_ne_zero 3 hω)]
    rw [show ((Real.cosh ω - 1) ^ 2 / (ω ^ 2) ^ 2 / (1 + 2 * Real.cosh ω) * ω / Real.sin ((waveX ω + waveP ω) / 2)) * ω ^ 3 = (Real.cosh ω - 1) ^ 2 / (1 + 2 * Real.cosh ω) / Real.sin ((waveX ω + waveP ω) / 2) by field_simp, ← c']
    field_simp
  have := g.const_mul 2
  norm_num at this
  exact this.congr fun ω => by rw [gap2]; ring

/-- **On the way up `×` turns against `+`** by `gap2 ω` at every layer: their ratio at the height `z` is that in the layer of the pairs, turned by `z · gap2 ω`. -/
theorem turn_of_hand (A B : ℂ) (ω : ℝ) (z : ℝ) : A * Complex.exp (waveX ω * z * Complex.I) / (B * Complex.exp (waveP ω * z * Complex.I)) = A / B * Complex.exp (gap2 ω * z * Complex.I) := by
  rw [mul_div_mul_comm, ← Complex.exp_sub]; congr 2; rw [gap2]; push_cast; ring

/-- After a half turn the ratio has the other sign: a circular wave goes round the other way. -/
theorem other_hand {ω z : ℝ} (h : gap2 ω * z = Real.pi) : Complex.exp (gap2 ω * z * Complex.I) = -1 := by
  rw [← Complex.ofReal_mul, h, Complex.exp_pi_mul_I]

/-- **How far up the pair's circular wave goes before it is circular the other way round**: `3π/(4Ω³)` layers, in the limit of a wide pair, at its tone `2Ω`. -/
theorem hand_length : Tendsto (fun Ω : ℝ => Ω ^ 3 * (Real.pi / gap2 (2 * Ω))) (𝓝[>] 0) (𝓝 (3 * Real.pi / 4)) := by
  have two : Tendsto (fun Ω : ℝ => 2 * Ω) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Tendsto (fun Ω : ℝ => 2 * Ω) (𝓝 0) (𝓝 (2 * 0)) := tendsto_id.const_mul 2
      rw [mul_zero] at this; exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with Ω hΩ; exact mul_pos two_pos (show 0 < Ω from hΩ)
  have l := ((gap_cube.comp two).inv₀ (by norm_num)).const_mul (Real.pi / 8)
  norm_num at l
  rw [show Real.pi / 8 * 6 = 3 * Real.pi / 4 by ring] at l
  refine l.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with Ω hΩ
  have hΩ : Ω ≠ 0 := (show 0 < Ω from hΩ).ne'
  rw [mul_pow]; ring

/-! ## 8. Kepler's pair -/

/-- The two amplitudes of the pair's whole stress at the tone `2Ω`: `−p` and `−i p`, `p = m₀m₁/r`. -/
def ampP (m : Fin 2 → ℝ) (r : ℝ) : ℂ := -((m 0 * m 1 / r : ℝ) : ℂ)
def ampX (m : Fin 2 → ℝ) (r : ℝ) : ℂ := -(Complex.I * ((m 0 * m 1 / r : ℝ) : ℂ))

/-- **They are the pair's**: read with `e^{−2iΩt}` they are its whole stress, as Einstein's first-order equations have it. -/
theorem amps_are_the_pair {m : Fin 2 → ℝ} (hm : ∀ i, 0 < m i) {χ : Coord 3 → ℝ} (hχ : Shape χ) {r Ω : ℝ} (hr : 0 < r) (hk : Ω ^ 2 * r ^ 3 = m 0 + m 1) (t : ℝ) :
    slice (fun q => pairStress m χ r Ω q 1 1) t = (ampP m r * Complex.exp (-(2 * Ω * t : ℝ) * Complex.I)).re ∧ slice (fun q => pairStress m χ r Ω q 2 2) t = -(ampP m r * Complex.exp (-(2 * Ω * t : ℝ) * Complex.I)).re ∧
      slice (fun q => pairStress m χ r Ω q 1 2) t = (ampX m r * Complex.exp (-(2 * Ω * t : ℝ) * Complex.I)).re := by
  obtain ⟨a, b, c, -⟩ := whole_stress hm hχ hr hk t
  have e : Complex.exp (-(2 * Ω * t : ℝ) * Complex.I) = (Real.cos (2 * Ω * t) : ℂ) - (Real.sin (2 * Ω * t) : ℂ) * Complex.I := by
    rw [← Complex.ofReal_neg, exp_cos_sin, Real.cos_neg, Real.sin_neg]; push_cast; ring
  rw [a, b, c, e, ampP, ampX]
  refine ⟨?_, ?_, ?_⟩ <;> simp only [Complex.neg_re, Complex.mul_re, Complex.sub_re, Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.neg_im] <;> ring

/-- **The pair gives both shapes of the lattice's wave the same strength**, a quarter turn apart, as its tone gets low: the strain `×`, half the length, over the strain `+` tends to `i`. So the wave starts out circular, and `turn_of_hand` does the rest. -/
theorem both_alike {m : Fin 2 → ℝ} (hm : ∀ i, 0 < m i) {r : ℝ} (hr : 0 < r) : Tendsto (fun ω : ℝ => (strengthX (ampX m r) ω / 2) / strengthP (ampP m r) ω) (𝓝[>] 0) (𝓝 Complex.I) := by
  have p0 : ((m 0 * m 1 / r : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (div_pos (mul_pos (hm 0) (hm 1)) hr).ne'
  have pi0 : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have den : 8 * (Real.pi : ℂ) * ampP m r * Complex.I ≠ 0 := by
    rw [ampP]; exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) pi0) (neg_ne_zero.2 p0)) Complex.I_ne_zero
  have l := ((cross_strength (ampX m r)).div_const 2).div (plus_strength (ampP m r)) den
  have e : 16 * (Real.pi : ℂ) * ampX m r * Complex.I / 2 / (8 * Real.pi * ampP m r * Complex.I) = Complex.I := by
    rw [div_eq_iff den, ampX, ampP]; ring
  rw [e] at l
  refine l.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ω hω
  have a : (ω : ℂ) ≠ 0 := by exact_mod_cast (show 0 < ω from hω).ne'
  simp only [Pi.div_apply]
  rw [mul_div_assoc, mul_div_mul_left _ _ a]

end RH.PairWaves

end

#print axioms RH.PairWaves.whole_stress
#print axioms RH.PairWaves.pair_on_lattice
#print axioms RH.PairWaves.above_cross
#print axioms RH.PairWaves.above_plus
#print axioms RH.PairWaves.both_free
#print axioms RH.PairWaves.cross_strength
#print axioms RH.PairWaves.plus_strength
#print axioms RH.PairWaves.gap_cube
#print axioms RH.PairWaves.hand_length
#print axioms RH.PairWaves.amps_are_the_pair
#print axioms RH.PairWaves.both_alike
